#!/usr/bin/env python3
r"""s1112py_lamref.py -- lane s1112py: a ruler of a different KIND for lambda (rule 7).  NOT a certificate.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

lambda(gamma) = (2-K) ell_5(pi/2, gamma) + K int_0^{x_-} w_2'(x) ell_5(x, gamma) dx  (paper, before lem:region3), with
ell_5(x, gamma) = int_gamma^{2x} v_5(x, g) dg (lem:profile-rate's v_d), evaluated by mpmath quadrature (float-like, no
error bound) -- the paper's own formula, no S^3 reduction, no grid.  Compared with the certified upper bounds of
s1112py_rl.lam_upper and with the generator's shipped 'u' at every pair of the region leaves given.
"""
import argparse
import json
import sys
import os

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1112py_rl as RL  # noqa: E402
from s1112py_core import dy  # noqa: E402

mp.mp.dps = 20
d = 5
K = mp.sqrt(mp.pi) * mp.gamma(3) / mp.gamma(mp.mpf(7) / 2)
XM = mp.acos((K / 2) ** (mp.mpf(1) / d))


def v5(x, g):
    z = 1 - mp.cos(x) ** 2 / mp.cos(g / 2) ** 2
    return z ** 1.5 / (2 * mp.pi) if z > 0 else mp.mpf(0)


def ell(x, g):
    return mp.quad(lambda t: v5(x, t), [g, 2 * x]) if g < 2 * x else mp.mpf(0)


def lam(g):
    out = (2 - K) * ell(mp.pi / 2, g)
    if g / 2 < XM:
        out += K * mp.quad(lambda x: d * mp.sec(x) ** d * mp.tan(x) * ell(x, g), [g / 2, XM])
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--rl-in", required=True)
    ap.add_argument("--leaves", default="625,750")
    ap.add_argument("--psi", required=True)
    ap.add_argument("--wk", required=True)
    a = ap.parse_args()
    Wt = RL.Weights(a.psi, a.wk)
    R = json.load(open(a.rl_in))["R"]
    print("held: mpmath dps 20; leaves %s" % a.leaves)
    worst = None
    for i in [int(x) for x in a.leaves.split(",")]:
        L = R[i]
        for q in range(6):
            g = L["lo"][q]
            ref = lam(mp.mpf(g) / 2 ** 48)
            mine = RL.lam_upper(Wt, dy(g))
            gap = float(mine.lower()) - float(ref)
            worst = gap if worst is None else min(worst, gap)
            print("R-leaf #%d pair %d gamma %.6f  lambda(quad) %.8f  my upper %.8f  shipped u %.8f  my upper - quad %.2e"
                  % (i, q, g / 2 ** 48, ref, float(mine.mid()), L["rec"]["u"][q] / 2 ** 48, gap))
    print("least (my upper - quadrature value): %.3e  (must be >= 0 up to quadrature error)" % worst)
