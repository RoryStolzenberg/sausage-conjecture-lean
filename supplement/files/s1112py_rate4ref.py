#!/usr/bin/env python3
r"""s1112py_rate4ref.py -- lane s1112py: a ruler of a different KIND for the S.12 table hypothesis (rule 7).
NOT a certificate.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

The table claims c(angle(x_i, x_i')) <= R^N_{ii'}(X) for every 4-tuple X of S^4 with independent triples and all
angles >= gamma_min = arccos(3/4 + 2^-22).  This program evaluates R^N at POINTS X (sampled 4-tuples), from the
Gram matrix: lem:wall-parts gives rho, tau_m, tau_m', and the angle of n_m, n_m'; the wall volumes V^0, V^1, V^2 are
computed by SLICING (v2 = int over s of the area of a disc cut by a line), not by the divergence formula used in
s1112py_tab.py; eq:layer-rate by mpmath quadrature over x.  No monotonicity bracket, no partition.  It prints
R - c(angle) for every pair; a negative value would refute the table (up to quadrature error, printed scale 1e-6).
Sampling: for each step, tuples whose pair (0,1) angle is drawn inside the step and whose other angles are drawn
in [gamma_min, gamma_min + spread]; the sample is concentrated near gamma_min, where the tau-floors bind.
"""
import argparse
import math
import random
import re
import subprocess

import mpmath as mp

mp.mp.dps = 15
d = 5
K = mp.sqrt(mp.pi) * mp.gamma(3) / mp.gamma(mp.mpf(7) / 2)
XM = mp.acos((K / 2) ** (mp.mpf(1) / d))
GMIN = mp.acos(mp.mpf(3) / 4 + mp.mpf(2) ** -22)
PIN = "33ead0dd9"


def seg(r, h):
    if h >= r:
        return mp.mpf(0)
    if h <= -r:
        return mp.pi * r * r
    return r * r * mp.acos(h / r) - h * mp.sqrt(r * r - h * h)


def a_cap(rho, t):
    t = max(-rho, min(rho, t))
    return mp.pi / 3 * (rho - t) ** 2 * (2 * rho + t)


def v2_slice(rho, t, tp, ct):
    st = mp.sqrt(1 - ct * ct)
    lo = max(t, -rho)
    if lo >= rho:
        return mp.mpf(0)
    f = lambda s: seg(mp.sqrt(max(rho * rho - s * s, 0)), (tp - s * ct) / st)
    return mp.quad(f, [lo, rho])


def rate(G, i, j):
    m, mm = [k for k in range(4) if k not in (i, j)]
    g = G[i][j]
    def cm(k):
        return mp.sqrt((1 - g * g - G[i][k] ** 2 - G[j][k] ** 2 + 2 * g * G[i][k] * G[j][k]) / (1 - g * g))
    def tau(k):
        return (1 - (G[i][k] + G[j][k]) / (1 + g)) / cm(k)
    pi_ = (G[i][m] * G[i][mm] + G[j][m] * G[j][mm] - g * (G[i][m] * G[j][mm] + G[j][m] * G[i][mm])) / (1 - g * g)
    ct = (G[m][mm] - pi_) / (cm(m) * cm(mm))
    tm, tmm = tau(m), tau(mm)

    def J(x):
        rho = mp.sqrt(max(0, 1 - 2 * mp.cos(x) ** 2 / (1 + g)))
        if rho == 0:
            return mp.mpf(0)
        t, tp = tm * mp.cos(x), tmm * mp.cos(x)
        b = 4 * mp.pi / 3 * rho ** 3
        v2 = v2_slice(rho, t, tp, ct)
        a = a_cap(rho, t) + a_cap(rho, tp)
        V0, V1, V2 = b - a + v2, a - 2 * v2, v2
        if x <= XM or x >= mp.pi / 2 - XM:
            return -mp.mpf(4) / 3 * V0 + mp.mpf(2) / 3 * V1 - V2 / 3
        return -mp.mpf(4) / 3 * V0 + V1 / 3

    def w2p(x):
        return d * mp.sec(x) ** d * mp.tan(x) if x <= mp.pi / 4 else -d * mp.csc(x) ** d * mp.cot(x)
    pts = sorted(set([mp.mpf(0), XM, mp.pi / 4, mp.pi / 2 - XM, mp.pi / 2] +
                     [x for x in [mp.acos(mp.sqrt((1 + g) / 2))] if 0 < x < mp.pi / 2]))
    I = mp.quad(lambda x: w2p(x) * J(x), pts)
    return ((2 - K) * J(mp.pi / 2) + K * I) / (5 * 8 * mp.pi ** 2 / 15)


def gram_from_angles(ang):
    G = [[mp.mpf(1)] * 4 for _ in range(4)]
    for q, (i, j) in enumerate([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]):
        G[i][j] = G[j][i] = mp.cos(ang[q])
    return G


def admissible(G):
    M = mp.matrix(G)
    try:
        ev = mp.eigsy(M)[0]
    except Exception:
        return False
    if min(ev) < 1e-9:
        return False
    for T in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        a, b, c = T
        if 1 - G[a][b] ** 2 - G[a][c] ** 2 - G[b][c] ** 2 + 2 * G[a][b] * G[a][c] * G[b][c] <= 1e-9:
            return False
    return True


def steps(repo):
    pat = re.compile(r"cellG 48 \((-?\d+)\) \((-?\d+)\)\) grid \((-?\d+)\)")
    out, n = [], 0
    while True:
        p = subprocess.run(["git", "-C", repo, "show", "%s:lean/cert-gen-p55/table/out/P55Tab/C%d.lean" % (PIN, n)],
                           capture_output=True)
        if p.returncode != 0:
            return out
        out.append(tuple(int(x) for x in set(pat.findall(p.stdout.decode())).pop()))
        n += 1


def cval(S, gam):
    for lo, hi, v in S:
        if lo / 2 ** 48 <= gam < hi / 2 ** 48:
            return v / 2 ** 48
    return None


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--per-step", type=int, default=4)
    ap.add_argument("--spread", type=float, default=0.35)
    ap.add_argument("--step", type=int, default=None, help="only this step (for parallel runs)")
    a = ap.parse_args()
    S = steps(a.repo)
    rnd = random.Random(20261206 + (0 if a.step is None else a.step))
    print("held: mpmath dps 15; seed 20261206 + step; %d admissible tuples per step; other angles in [gamma_min, gamma_min + %.2f]"
          " (capped at pi); all six pairs evaluated" % (a.per_step, a.spread))
    worst = None
    n = 0
    for k, (lo, hi, v) in enumerate(S):
        if a.step is not None and k != a.step:
            continue
        got = 0
        tries = 0
        while got < a.per_step and tries < 2000:
            tries += 1
            g01 = mp.mpf(rnd.uniform(lo / 2 ** 48, min(hi / 2 ** 48, math.pi - 1e-6)))
            ang = [g01] + [GMIN + mp.mpf(rnd.uniform(0, a.spread)) for _ in range(5)]
            G = gram_from_angles(ang)
            if not admissible(G):
                continue
            got += 1
            r01 = None
            for q, (i, j) in enumerate([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]):
                c = cval(S, float(ang[q]))
                R = rate(G, i, j)
                gap = float(R) - c
                if q == 0:
                    r01 = gap
                n += 1
                if worst is None or gap < worst[0]:
                    worst = (gap, k, q, [float(x) for x in ang])
            print("step %2d tuple %d: pair-(0,1) angle %.4f  R01 - c = %.6f" % (k, got, float(g01), r01), flush=True)
    print("pairs evaluated: %d ; least R - c: %.6e at step %d pair %d angles %s  (must be >= 0)" % (n, *worst[:3], worst[3]))
