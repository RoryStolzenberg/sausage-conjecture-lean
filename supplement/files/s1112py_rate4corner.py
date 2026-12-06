#!/usr/bin/env python3
r"""s1112py_rate4corner.py -- lane s1112py: a DISCRIMINATING ruler for the table check (rule 7, 19).  NOT a certificate.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

Random tuples sit ~0.08 above the step values (s1112py_rate4ref.py), so they cannot test the certified bound where
it binds.  Here, for each table step, the shipped cover leaf on which MY certified lower bound (s1112py_tab.Rate4) is
least is located, and R^N is evaluated at the finite corners of that box in parameter space (g, tau, tau', cos
theta) by the slicing/quadrature evaluator of s1112py_rate4ref.py (a different method: no brackets, no divergence
formula).  Every point of the box must have R >= my lower bound, and the step's value v must be <= both; the printed
gap R(corner) - my bound is the slack the bracket loses there.
"""
import argparse
import os
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1112py_tab as T  # noqa: E402
import s1112py_rate4ref as RR  # noqa: E402
import s1112py_core as C  # noqa: E402
from s1112py_core import arb  # noqa: E402


def rate_params(g, tm, tmm, ct):
    def J(x):
        rho = mp.sqrt(max(0, 1 - 2 * mp.cos(x) ** 2 / (1 + g)))
        if rho == 0:
            return mp.mpf(0)
        t, tp = tm * mp.cos(x), tmm * mp.cos(x)
        b = 4 * mp.pi / 3 * rho ** 3
        if ct >= 1:
            v2 = RR.a_cap(rho, max(t, tp))
        elif ct <= -1:
            v2 = max(mp.mpf(0), RR.a_cap(rho, t) - RR.a_cap(rho, -tp)) if t <= -tp else mp.mpf(0)
        else:
            v2 = RR.v2_slice(rho, t, tp, ct)
        a = RR.a_cap(rho, t) + RR.a_cap(rho, tp)
        V0, V1, V2 = b - a + v2, a - 2 * v2, v2
        if x <= RR.XM or x >= mp.pi / 2 - RR.XM:
            return -mp.mpf(4) / 3 * V0 + mp.mpf(2) / 3 * V1 - V2 / 3
        return -mp.mpf(4) / 3 * V0 + V1 / 3

    def w2p(x):
        return RR.d * mp.sec(x) ** RR.d * mp.tan(x) if x <= mp.pi / 4 else -RR.d * mp.csc(x) ** RR.d * mp.cot(x)
    pts = sorted(set([mp.mpf(0), RR.XM, mp.pi / 4, mp.pi / 2 - RR.XM, mp.pi / 2] +
                     [x for x in [mp.acos(mp.sqrt((1 + g) / 2))] if 0 < x < mp.pi / 2]))
    I = mp.quad(lambda x: w2p(x) * J(x), pts)
    return ((2 - RR.K) * J(mp.pi / 2) + RR.K * I) / (5 * 8 * mp.pi ** 2 / 15)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--step", type=int, required=True)
    a = ap.parse_args()
    steps = T.read_steps(a.repo)
    lo, hi, v, fl = steps[a.step]
    R4 = T.Rate4()
    tree, shipped = T.read_cover(a.repo, a.step)
    g1 = C.dy(hi).cos().lower() if C.dy(hi) < C.PI else arb(-1)
    g2 = C.dy(lo).cos().upper()
    glo = g1 if g1 > -1 else None
    cv = lambda x: None if x is None else C.dy(x)
    worst = None
    for b in shipped:
        r = R4.lower(glo, g2, cv(b[0]), cv(b[1]), cv(b[2]), cv(b[3]), C.dy(b[4]), C.dy(b[5]))
        if worst is None or r < worst[0]:
            worst = (r, b)
    r, b = worst
    print("held: mpmath dps %d; step %d; leaves scanned %d; corners: g at both ends of the step (g = -1 excluded), finite "
          "tau ends, both cos-theta ends" % (mp.mp.dps, a.step, len(shipped)))
    print("step %d v %.8f  worst leaf %s  my certified lower %s" % (a.step, v / 2 ** 48, b, r.str(10)))
    gs = [mp.mpf(g2.mid().str(30, radius=False))] + ([mp.mpf(g1.mid().str(30, radius=False))] if g1 > -1 else [])
    taus = [mp.mpf(x) / 2 ** 48 for x in (b[0], b[1]) if x is not None]
    taups = [mp.mpf(x) / 2 ** 48 for x in (b[2], b[3]) if x is not None]
    cts = [mp.mpf(b[4]) / 2 ** 48, mp.mpf(b[5]) / 2 ** 48]
    least = None
    for g in gs:
        for t1 in taus:
            for t2 in taups:
                for ct in cts:
                    R = rate_params(g, t1, t2, ct)
                    gap = float(R) - float(r.mid())
                    least = gap if least is None else min(least, gap)
                    print("  g %.6f tau %.6f tau' %.6f cos %.6f : R %.8f  R - my bound %.3e  R - v %.3e"
                          % (g, t1, t2, ct, R, gap, float(R) - v / 2 ** 48))
    print("step %d least R(corner) - my certified lower bound: %.3e (must be >= 0)" % (a.step, least))
