#!/usr/bin/env python3
r"""s1112py_mc.py -- lane s1112py: a Monte Carlo ruler of a different KIND (rule 7) for Mfun(F, 2).

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.  NOT a certificate: float, sampled.

Samples u uniform on S^{d-1} directly in R^d (no projection, no S^3 reduction, no layers, no Gauss-Bonnet),
and averages the integrand of eq:Mfun at L = 2:  K w_2(alpha) - 2 if alpha < pi/2, else 0, where
alpha = angle to the nearest f_i.  Prints the mean and its standard error next to the certified enclosure
read from a shard file, and the number of standard errors by which the mean lies outside the enclosure.
"""
import argparse
import json
import math

import numpy as np


def K(d):
    return math.sqrt(math.pi) * math.gamma((d + 1) / 2) / math.gamma(d / 2 + 1)


def mc(F4, d, n, rng, chunk=1_000_000):
    F = np.zeros((4, d))
    F[:, :4] = F4
    tot = tot2 = 0.0
    m = 0
    while m < n:
        k = min(chunk, n - m)
        g = rng.standard_normal((k, d))
        u = g / np.linalg.norm(g, axis=1)[:, None]
        c = (u @ F.T).max(axis=1)
        s = np.sqrt(np.maximum(0.0, 1 - c * c))
        w = np.where(c >= s, 1 / np.maximum(c, 1e-300), 1 / np.maximum(s, 1e-300)) ** d
        v = np.where(c > 0, K(d) * w - 2, 0.0)
        tot += v.sum()
        tot2 += (v * v).sum()
        m += k
    mean = tot / n
    se = math.sqrt(max(tot2 / n - mean * mean, 0) / n)
    return mean, se


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--leaves", required=True)
    ap.add_argument("--shard", required=True)
    ap.add_argument("--k", type=int, default=6)
    ap.add_argument("--n", type=int, default=4_000_000)
    a = ap.parse_args()
    leaves = json.load(open(a.leaves))["leaves"]
    rows = [json.loads(x) for x in open(a.shard)][1:-1]
    rng = np.random.default_rng(20261206)
    pick = rows[:: max(1, len(rows) // a.k)][: a.k]
    print("held: n=%d samples per (leaf, d), seed 20261206, float64" % a.n)
    for r in pick:
        L = leaves[r["i"]]
        X = np.array(L["X"], dtype=float).reshape(4, 4)
        F4 = X / np.linalg.norm(X, axis=1)[:, None]
        for d in (5, 6, 7):
            mean, se = mc(F4, d, a.n, rng)
            lo, hi = float(r["lower"][str(d)]), float(r["upper"][str(d)])
            out = 0.0 if lo <= mean <= hi else min(abs(mean - lo), abs(mean - hi)) / se
            print("leaf #%d d=%d  MC %.5f +- %.5f   certified [%.5f, %.5f]   outside by %.2f SE"
                  % (r["i"], d, mean, se, lo, hi, out))
