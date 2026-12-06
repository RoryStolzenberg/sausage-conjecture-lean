#!/usr/bin/env python3
r"""s1112py_wk.py -- lane s1112py: master weights of NON-NEGATIVE layer kernels (for S.12).

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

Kinds (functions of y = cos x, x the angle on S^{d-1}; psi = 2 - K w_2, x_- as in the paper):
  pp_hi : psi^+ restricted to x <= x_-          (y >= cos x_-)
  pp_lo : psi^+ restricted to x >= pi/2 - x_-   (y <= sin x_-)
  pm    : psi^- = max(-psi, 0)                  (sin x_- <= y <= cos x_-)
so psi^+ = pp_hi + pp_lo and psi = psi^+ - pm; the P-hat and C-hat kernels of lem:region3 are
(2-K) + pp_hi and (2-K) - pp_lo (the constant integrates in closed form).  Every kind is >= 0, so its
cell weight W_k >= 0 needs no sign analysis, and a kernel built from them by a linear combination has an
explicit N_k (the weights of its negative-coefficient kinds).
Ruler (rule 7, kind-different from the per-kind integrals): pp_hi + pp_lo - pm must reproduce the
'psi' weights of s1112py_weights.py cell by cell (printed: the largest discrepancy).

Output: wk_N<NMAX>.json (no wall-clock data), with the source hash.
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1112py_core as C  # noqa: E402
import s1112py_weights as WGT  # noqa: E402
from s1112py_core import arb, acb, PI  # noqa: E402

SRC = [os.path.join(HERE, f) for f in ("s1112py_wk.py", "s1112py_core.py", "s1112py_weights.py")]
KINDS = ("pp_hi", "pp_lo", "pm")


def pieces(kind, d):
    K = C.K_const(d)
    xm = C.x_minus(d)
    r2 = arb(2).sqrt() / 2
    cxm, sxm = xm.cos(), xm.sin()

    def w_hi(y, an):
        return y ** (-d)

    def w_lo(y, an):
        u = 1 - y * y
        if d % 2 == 0:
            return u ** (-(d // 2))
        return u.sqrt(analytic=an) ** (-d)

    if kind == "pp_hi":
        return [(cxm, arb(1), lambda y, an: 2 - K * w_hi(y, an))]
    if kind == "pp_lo":
        return [(arb(0), sxm, lambda y, an: 2 - K * w_lo(y, an))]
    if kind == "pm":
        return [(sxm, r2, lambda y, an: K * w_lo(y, an) - 2), (r2, cxm, lambda y, an: K * w_hi(y, an) - 2)]
    raise ValueError(kind)


def build(NMAX, psi_weights, outdir):
    nodes = C.grid_nodes(NMAX)
    meta, psiW = WGT.load(psi_weights)
    assert meta["NMAX"] == NMAX
    out = dict(program="s1112py_wk.py", source_hash=C.src_hash(SRC), NMAX=NMAX, kinds=KINDS, d={},
               psi_weights_hash=meta["source_hash"])
    for d in (5,):   # S.12 is at d = 5 only
        P = {k: pieces(k, d) for k in KINDS}
        rec = {}
        for k in KINDS:
            first = C.cell_weight(k, d, None, C.THETA_S, pieces=P[k])
            W = [C.cell_weight(k, d, nodes[m], nodes[m + 1], pieces=P[k]) for m in range(NMAX)]
            rec[k] = dict(first=first.str(30, radius=True), W=[w.str(30, radius=True) for w in W])
            rec[k + "_obj"] = (first, W)
        worst = arb(0)
        for m in range(NMAX):
            diff = rec["pp_hi_obj"][1][m] + rec["pp_lo_obj"][1][m] - rec["pm_obj"][1][m] - psiW[d][0][m]
            if abs(diff).upper() > worst.upper():
                worst = abs(diff)
        for k in KINDS:
            del rec[k + "_obj"]
        rec["ruler_psi_max_abs_diff"] = worst.str(5, radius=True)
        out["d"][str(d)] = rec
        print("d=%d: pp_hi + pp_lo - pm vs psi weights, largest cell discrepancy %s" % (d, worst.str(5, radius=True)),
              flush=True)
        if not worst < arb(2) ** -60:
            raise SystemExit("ruler failed at d=%d" % d)
    path = os.path.join(outdir, "wk_N%d.json" % NMAX)
    with open(path + ".tmp", "w") as f:
        json.dump(out, f)
    os.replace(path + ".tmp", path)
    print("wrote", path, "source_hash", out["source_hash"])


def load(path):
    with open(path) as f:
        w = json.load(f)
    res = {}
    for d, v in w["d"].items():
        res[int(d)] = {k: (arb(v[k]["first"]), [arb(s) for s in v[k]["W"]]) for k in KINDS}
    return w, res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmax", type=int, default=4096)
    ap.add_argument("--psi", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    build(a.nmax, a.psi, a.out)
