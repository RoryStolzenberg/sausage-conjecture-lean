#!/usr/bin/env python3
r"""s1112py_mc12.py -- lane s1112py: Monte Carlo rulers of a different KIND (rule 7) for S.12's N, Xi and lambda.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.  NOT a certificate: float, sampled.

Samples u uniform on S^4 directly in R^5 and averages the paper's integrands of the order statistics
beta_1 <= beta_2 <= ... of the angles to the points (eq:layers):
  N   = -int psi(b1) + (1/3) int psi(b2) - (1/3) int psi^+(b3)            (4 points)
  Xi  = 2/3 int psi(b2) + 1/3 int psi(b3) - int psi^+(b3) + 3/2 int phat(b3) - 3/4 int chat(b3)   (3 points)
  lam = int phat(b2)                                                        (2 points at angle gamma)
each integrand times 1[b < pi/2]; phat = (2-K) + psi^+ 1[x <= x_-], chat = (2-K) - psi^+ 1[x >= pi/2 - x_-].
Prints the mean, its standard error, the certified enclosure from a shard, and how far outside it lies.
"""
import argparse
import json
import math

import numpy as np

d = 5
K = math.sqrt(math.pi) * math.gamma((d + 1) / 2) / math.gamma(d / 2 + 1)
XM = math.acos((K / 2) ** (1 / d))


def psi_of_c(c):
    s = np.sqrt(np.maximum(0.0, 1 - c * c))
    w = np.where(c >= s, 1 / np.maximum(c, 1e-300), 1 / np.maximum(s, 1e-300)) ** d
    return 2 - K * w


def stats(F, n, rng, chunk=500_000):
    k = F.shape[0]
    acc = {}
    m = 0
    while m < n:
        b = min(chunk, n - m)
        g = rng.standard_normal((b, d))
        u = g / np.linalg.norm(g, axis=1)[:, None]
        c = -np.sort(-(u @ F.T), axis=1)          # c[:, j] = cos of the (j+1)-th smallest angle
        out = {}
        for j in range(k):
            cj = c[:, j]
            ps = np.where(cj > 0, psi_of_c(cj), 0.0)
            pp = np.maximum(ps, 0.0)
            x = np.arccos(np.clip(cj, -1, 1))
            ph = np.where(cj > 0, (2 - K) + np.where(x <= XM, pp, 0.0), 0.0)
            ch = np.where(cj > 0, (2 - K) - np.where(x >= math.pi / 2 - XM, pp, 0.0), 0.0)
            out[j] = (ps, pp, ph, ch)
        if k == 4:
            v = -out[0][0] + out[1][0] / 3 - out[2][1] / 3
        elif k == 3:
            v = 2 / 3 * out[1][0] + out[2][0] / 3 - out[2][1] + 1.5 * out[2][2] - 0.75 * out[2][3]
        else:
            v = out[1][2]
        acc.setdefault("s", 0.0)
        acc.setdefault("s2", 0.0)
        acc["s"] += v.sum()
        acc["s2"] += (v * v).sum()
        m += b
    mean = acc["s"] / n
    return mean, math.sqrt(max(acc["s2"] / n - mean * mean, 0) / n)


def emb(X, dim):
    X = np.array(X, dtype=float).reshape(-1, dim)
    F = np.zeros((X.shape[0], d))
    F[:, :dim] = X / np.linalg.norm(X, axis=1)[:, None]
    return F


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--pv-in", required=True)
    ap.add_argument("--pv-shard", required=True)
    ap.add_argument("--rl-in", required=True)
    ap.add_argument("--rl-shard", required=True)
    ap.add_argument("--k", type=int, default=4)
    ap.add_argument("--n", type=int, default=2_000_000)
    a = ap.parse_args()
    rng = np.random.default_rng(20261206)
    print("held: n=%d samples per quantity, seed 20261206, float64, d=5" % a.n)
    P = json.load(open(a.pv_in))["P"]
    rows = [json.loads(x) for x in open(a.pv_shard)][1:-1]
    for r in rows[:: max(1, len(rows) // a.k)][: a.k]:
        mean, se = stats(emb(P[r["i"]]["X"], 4), a.n, rng)
        lo, hi = float(r["lower"]), float(r["upper"])
        out = 0.0 if lo <= mean <= hi else min(abs(mean - lo), abs(mean - hi)) / se
        print("N   P-leaf #%d  MC %.5f +- %.5f  certified [%.5f, %.5f]  outside by %.2f SE" % (r["i"], mean, se, lo, hi, out))
    R = json.load(open(a.rl_in))["R"]
    rows = [json.loads(x) for x in open(a.rl_shard)][1:-1]
    for r in rows[:: max(1, len(rows) // a.k)][: a.k]:
        L = R[r["i"]]
        for dd in r["detail"][:2]:
            mean, se = stats(emb(L["rec"]["tri"][dd["m"]]["X"], 3), a.n, rng)
            lo, hi = float(dd["xi_lower"]), float(dd["xi_upper"])
            out = 0.0 if lo <= mean <= hi else min(abs(mean - lo), abs(mean - hi)) / se
            print("Xi  R-leaf #%d triple %d  MC %.5f +- %.5f  certified [%.5f, %.5f]  outside by %.2f SE"
                  % (r["i"], dd["m"], mean, se, lo, hi, out))
        lam = 0.0
        for q in range(6):
            g = L["lo"][q] / 2 ** 48
            F2 = np.zeros((2, d))
            F2[0, 0] = 1
            F2[1, 0], F2[1, 1] = math.cos(g), math.sin(g)
            lam += stats(F2, a.n // 4, rng)[0]
        print("lam R-leaf #%d  MC sum %.5f  certified upper %.5f  (MC <= upper expected)" % (r["i"], lam, float(r["lam"])))
