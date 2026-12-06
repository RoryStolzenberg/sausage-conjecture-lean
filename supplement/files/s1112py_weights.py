#!/usr/bin/env python3
r"""s1112py_weights.py -- lane s1112py: the master cell weights of the theta grid, and their signs.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

For kernel kind 'psi' and d in {5, 6, 7}: on the master grid of s1112py_core.grid_nodes(NMAX), per cell
  W_k  = int_cell Phi_psi(cos th) sin^2 th / (2 pi^2) dth          (acb.integral, rigorous ball)
  N_k  >= int_cell (that integrand)^-                             (from a certified sign pattern)
Sign pattern (certified here, printed):
  * th in [pi/4, pi/2]: Phi_psi(cos th) is non-decreasing in th, because for c <= 1/sqrt2 every
    y = r c <= 1/sqrt2 and phi(arccos y) = 2 - K (1-y^2)^{-d/2} is decreasing in y.  So one root, bracketed
    by th_- < th_+ with Phi(cos th_-) < 0 < Phi(cos th_+) (rigorous point values).
  * th in [theta_s, pi/4]: Phi_psi < 0, from s1112py_core.phi_upper_on on c-subintervals.
  * cells meeting [th_-, th_+]: N_k = B int_cell s, B = max|phi| = K 2^{d/2} - 2 >= |Phi|.
Also the identity ruler: the weights over [0, pi/2] sum to 0 (lem:k01: a single cap has M = 0).

Output (JSON, no wall-clock data): weights_<kind>_N<NMAX>.json in the given directory, with the source hash.
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1112py_core as C  # noqa: E402
from s1112py_core import arb, PI  # noqa: E402

SRC = [os.path.join(HERE, "s1112py_weights.py"), os.path.join(HERE, "s1112py_core.py")]


def s_mass(a, b):
    F = lambda t: (t / 2 - (2 * t).sin() / 4)
    return (F(b) - F(a)) / (2 * PI ** 2)


def root_bracket(d, lo=arb(0.8), hi=arb(1.5), steps=40):
    """Bisection on Phi(cos th) over [lo, hi] subset (pi/4, pi/2) (monotone there)."""
    a, b = lo, hi
    if not (C.phi_point(d, a.cos()) < 0 and C.phi_point(d, b.cos()) > 0):
        raise SystemExit("root bracket ends fail at d=%d" % d)
    for _ in range(steps):
        m = (a + b) / 2
        v = C.phi_point(d, m.cos())
        if v < 0:
            a = m
        elif v > 0:
            b = m
        else:
            break
    return a, b


def certify_negative(d, th_lo, th_hi, width=arb(1) / 512):
    """Phi_psi(cos th) < 0 on [th_lo, th_hi] subset [theta_s, pi/4]; returns the number of c-pieces."""
    c_lo, c_hi = th_hi.cos(), th_lo.cos()
    n = 0
    stack = [(c_lo, c_hi)]
    while stack:
        a, b = stack.pop()
        if b - a > width:
            m = (a + b) / 2
            stack += [(a, m), (m, b)]
            continue
        ub = C.phi_upper_on(d, a, b)
        n += 1
        if not ub < 0:
            if b - a < arb(2) ** -16:
                raise SystemExit("cannot certify Phi < 0 near c=%s d=%d" % (a, d))
            m = (a + b) / 2
            stack += [(a, m), (m, b)]
            n -= 1
    return n


def build(kind, NMAX, outdir):
    assert kind == "psi"
    nodes = C.grid_nodes(NMAX)
    out = dict(program="s1112py_weights.py", source_hash=C.src_hash(SRC), kind=kind, NMAX=NMAX,
               theta_s="3/10", grid="theta_k = theta_s + k (pi/2 - theta_s)/NMAX, k = 0..NMAX", d={})
    for d in (5, 6, 7):
        K = C.K_const(d)
        B = K * arb(2) ** (arb(d) / 2) - 2
        tm, tp = root_bracket(d)
        npieces = certify_negative(d, C.THETA_S, PI / 4)
        W, Nn, signs = [], [], []
        first = C.cell_weight(kind, d, None, C.THETA_S)
        total = first
        for k in range(NMAX):
            a, b = nodes[k], nodes[k + 1]
            w = C.cell_weight(kind, d, a, b)
            total += w
            bb = PI / 2 if b is None else b
            if a >= tp:
                n, sg = arb(0), "+"
            elif bb <= tm:
                n, sg = -w, "-"
            else:
                n, sg = B * s_mass(a, bb), "?"
            W.append(w.str(30, radius=True))
            Nn.append(n.str(30, radius=True))
            signs.append(sg)
        if not abs(total) < arb(2) ** -50:
            raise SystemExit("identity ruler FAILED at d=%d: sum W = %s" % (d, total))
        out["d"][str(d)] = dict(W=W, N=Nn, signs="".join(signs), root_lo=tm.str(radius=True),
                                root_hi=tp.str(radius=True), neg_pieces=npieces,
                                identity_sum=total.str(radius=True), first_cell=first.str(radius=True))
        print("d=%d root in [%s, %s]; negativity on [theta_s, pi/4] by %d c-pieces; cells + %d - %d ? %d; "
              "identity sum W over [0, pi/2] = %s" % (d, tm.str(8), tp.str(8), npieces, signs.count("+"),
                                                      signs.count("-"), signs.count("?"), total.str(3, radius=True)),
              flush=True)
    path = os.path.join(outdir, "weights_%s_N%d.json" % (kind, NMAX))
    with open(path + ".tmp", "w") as f:
        json.dump(out, f)
    os.replace(path + ".tmp", path)
    print("wrote", path, "source_hash", out["source_hash"])


def load(path):
    with open(path) as f:
        w = json.load(f)
    res = {}
    for d, v in w["d"].items():
        res[int(d)] = ([arb(s) for s in v["W"]], [arb(s) for s in v["N"]])
    return w, res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--kind", default="psi")
    ap.add_argument("--nmax", type=int, default=4096)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    build(a.kind, a.nmax, a.out)
