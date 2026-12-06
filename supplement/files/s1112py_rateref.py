#!/usr/bin/env python3
r"""s1112py_rateref.py -- lane s1112py: a ruler of a different KIND for the Xi rates (rule 7).  NOT a certificate.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

At a POINT X (no monotonicity bracketing), R^Xi_{ii'}(X) = (1/(5 kappa_5)) ((2-K) J(pi/2) + K int_0^{pi/2} w_2'(x) J(X,x) dx)
(eq:layer-rate) with J^Xi = -(2/3) b + c(x) a(rho, tau_m cos x), rho and tau_m of lem:wall-parts, by mpmath quadrature.
For region leaves and each (triple, pair) it evaluates R at the corner F_T and at the far corner (every cosine at
cos gamma^hi) -- two points of the box over which both the certified lower bound (s1112py_rl) and the generator's
shipped r claim to be lower bounds -- and prints the least of (R(point) - bound) for each.
"""
import argparse
import json
import os
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
mp.mp.dps = 18
d = 5
K = mp.sqrt(mp.pi) * mp.gamma(3) / mp.gamma(mp.mpf(7) / 2)
XM = mp.acos((K / 2) ** (mp.mpf(1) / d))
TRIPAIR = [[3, 4, 5], [1, 2, 5], [0, 2, 4], [0, 1, 3]]
LOCAL = [(0, 1), (0, 2), (1, 2)]


def a_cap(rho, t):
    t = max(-rho, min(rho, t))
    return mp.pi / 3 * (rho - t) ** 2 * (2 * rho + t)


def rate(g, gim, gjm):
    c2 = (1 - g * g - gim * gim - gjm * gjm + 2 * g * gim * gjm) / (1 - g * g)
    tau = (1 - (gim + gjm) / (1 + g)) / mp.sqrt(c2)

    def J(x):
        rho = mp.sqrt(max(0, 1 - 2 * mp.cos(x) ** 2 / (1 + g)))
        b = 4 * mp.pi / 3 * rho ** 3
        a = a_cap(rho, tau * mp.cos(x))
        c = mp.mpf(1) / 2 if x <= XM else (1 if x < mp.pi / 2 - XM else mp.mpf(5) / 4)
        return -mp.mpf(2) / 3 * b + c * a

    def w2p(x):
        return d * mp.sec(x) ** d * mp.tan(x) if x <= mp.pi / 4 else -d * mp.csc(x) ** d * mp.cot(x)
    Jpi2 = -mp.mpf(2) / 3 * (4 * mp.pi / 3) + mp.mpf(1) / 2 * (2 * mp.pi / 3)
    pts = sorted(set([mp.mpf(0), XM, mp.pi / 4, mp.pi / 2 - XM, mp.pi / 2]
                     + [x for x in [mp.acos(mp.sqrt((1 + g) / 2))] if 0 < x < mp.pi / 2]))
    I = mp.quad(lambda x: w2p(x) * J(x), pts)
    return ((2 - K) * Jpi2 + K * I) / (5 * 8 * mp.pi ** 2 / 15)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--rl-in", required=True)
    ap.add_argument("--rl-shard", required=True)
    ap.add_argument("--k", type=int, default=3)
    a = ap.parse_args()
    R = json.load(open(a.rl_in))["R"]
    rows = [json.loads(x) for x in open(a.rl_shard)][1:-1]
    worst_mine, worst_lean = None, None
    print("held: mpmath dps 18; leaves every %d-th of the shard" % max(1, len(rows) // a.k))
    for r in rows[:: max(1, len(rows) // a.k)][: a.k]:
        L = R[r["i"]]
        for m in range(4):
            t = L["rec"]["tri"][m]
            X = [mp.matrix(t["X"][3 * i:3 * i + 3]) for i in range(3)]
            X = [x / mp.norm(x) for x in X]
            G = [[(X[i].T * X[j])[0] for j in range(3)] for i in range(3)]
            for q, (i, j) in enumerate(LOCAL):
                k = 3 - i - j
                pts = {"corner": (G[i][j], G[i][k], G[j][k])}
                hi = L["hi"]
                pp = TRIPAIR[m]
                cos_hi = [mp.cos(mp.mpf(hi[pp[p]]) / 2 ** 48) for p in range(3)]
                ik = LOCAL.index(tuple(sorted((i, k))))
                jk = LOCAL.index(tuple(sorted((j, k))))
                pts["far"] = (cos_hi[q], cos_hi[ik], cos_hi[jk])
                mine = float(r["detail"][m]["rates"][q])
                lean = L["rec"]["r"][m][q] / 2 ** 48
                for name, (g, gi, gj) in pts.items():
                    v = rate(g, gi, gj)
                    dm, dl = float(v) - mine, float(v) - lean
                    worst_mine = dm if worst_mine is None else min(worst_mine, dm)
                    worst_lean = dl if worst_lean is None else min(worst_lean, dl)
                    print("R-leaf #%d triple %d pair %d %-6s R=%.6f  mine %.6f  shipped %.6f" % (r["i"], m, q, name, v, mine,
                                                                                                lean))
    print("least R(point) - my certified bound: %.3e ; least R(point) - shipped r: %.3e  (both must be >= 0)"
          % (worst_mine, worst_lean))
