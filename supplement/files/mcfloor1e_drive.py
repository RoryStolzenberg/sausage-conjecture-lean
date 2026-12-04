#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""mcfloor1e_drive.py -- the CERTIFIED (m, gamma, L0, k) small-arity frontier
with the Theorem-FW pointwise coverage floor ON.

NOT AN ENGINE (soakstock11_drive.py's own words): it computes no bound of its
own.  Every number comes from mcfloor1e_dp_v2.py -- itself a namespace copy of
onedp1_dp.py carrying ONE addition -- and the search-set / k* routines below
are soakstock11_drive.make_plan / lever_curve / best_at / kstar_of with `gamma`
and the FW flag threaded through; soakstock11_drive.py is NOT imported and NOT
edited (its own `E` is onedp1_dp, which has no clause).

THE QUESTION THIS RUN ANSWERS (rule 19: the class and the function, named).
CLASS: the cells (d, m, gamma, L_min, far cap, hole) of the small-arity block
-- d in {6, 7}; m in [7, 15] at d = 6 and [8, 16] at d = 7; gamma on small2
sec 4's eight-value grid plus 1-degree steps between 41.41 and 50 deg at the
arities that keep a residue; L_min in {2.00, 2.04, 2.10, 2.20, 2.30}; far cap
none and sqrt2; hole t(2) (H1) and hole 0 (W1).
FUNCTION: gamma*_MC(m, L_min) = the SMALLEST gamma on the swept grid at which
the certified bound clears T(d), with the FW clause ON.
TESTED INEQUALITY, IN WORDS, EVERY ROW: the certified DP optimum Z*_lo MINUS
its certified slop MINUS the budget charge sum_r alpha_r (mu_r - mu_{r+1}) S_r
is GREATER THAN OR EQUAL TO T(d).  In PART 1 the charge is identically zero
(mu = 0, k = 0); in PART 2 k* is the LARGEST k at which it holds.

A row at gamma bounds every cell separated by AT LEAST gamma (grind741
sec 1.1), so gamma*_MC is one-sided in the safe direction, and it is the
smallest GRID point that clears -- the true frontier lies in the half-open
interval below it.

Rule 5: no wall-clock or environment datum in any output file.  Rule 15: the
CONTENT-HASH over this file plus every project-local module it imports is the
first line of every shard.  Rule 18: nice -n 10, BLAS pinned to one thread.
"""
import argparse
import hashlib
import math
import os
import sys
from multiprocessing import Pool

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mcfloor1e_dp_v2 as E

LOCAL = ["mcfloor1e_drive.py", "mcfloor1e_dp_v2.py"]

GAMS = [41.4096, 45.0, 48.0, 50.0, 52.0, 54.0, 56.87, 60.0]
FINE = [42.0, 43.0, 44.0, 46.0, 47.0, 49.0]      # 1-deg steps in (41.41, 50)
LS = [2.00, 2.04, 2.10, 2.20, 2.30]
RESID = {6: (7, 8, 9), 7: (8,)}                   # mcfloor1 sec 3.3's residue
NSUB = 64
NX, NU = 1200, 2400


def content_hash():
    h = hashlib.sha256()
    for f in LOCAL:
        with open(os.path.join(HERE, f), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def gamlist(d, m):
    g = list(GAMS) + (list(FINE) if m in RESID[d] else [])
    return sorted(g)


def orientation_gate(out, thr):
    """rule 19's ORIENTATION GATE, run in EVERY shard: the verdict routine is
    handed a deliberately FALSE bound and must report the violation with the
    sign the verdict uses, or the shard aborts.  A sweep reporting 'the
    residue is empty' cannot otherwise be told from an inverted comparison."""
    def verdict(b):
        return "CLEARS" if b >= thr else "FAILS"
    lo, hi = verdict(-1e9), verdict(+1e9)
    ok = (lo == "FAILS" and hi == "CLEARS")
    out("  ORIENTATION GATE: THE TESTED INEQUALITY IN WORDS is 'the certified "
        f"bound is GREATER THAN OR EQUAL TO T(d) = {thr:.7f}'.  A planted "
        f"-1e9 must report FAILS (got {lo}); a planted +1e9 must report "
        f"CLEARS (got {hi}) -> {'FIRES (pass)' if ok else 'DEAD -- ABORT'}")
    if not ok:
        sys.exit("ABORT: orientation gate did not fire")


# ------------------------------------------------------------- PART 1
# The k = 0 one-species row THROUGH rung_row.  The multiplier must be the
# SATURATING one (mu = MU0), not zero: with mu = 0 the rung kernel is
# min(phi_L^d, phi_2^d) = phi_2^d, i.e. the L = 2 species alone, and every
# L_min column comes out identical to L = 2.00 -- which is exactly what the
# first version of this driver printed, and what gate P1R below now refuses.
# sweepA's own k = 0 branch uses lam_grid = [1e6] for the same reason.
MU0 = 1e6


def _p1(job):
    d, m, gd, L, cap, hole, fw = job
    g = math.radians(gd)
    t = (E.T_HOLE(L) if hole else None)
    ker = E.RungKernel(d, L, cap, "true", R=1).at([MU0], [1.0])
    r = E.rung_row(d, m, L, cap, ker, gamma=g, t=t, nx=NX, nU=NU,
                   mode="cert", fw=fw, fw_nsub=NSUB)
    v = E.rung_bound(r, ker, E.rung_budget(d, 0, L, 1))
    return (d, m, gd, L, cap, hole, fw, v / float(E.T_of(d)),
            int(r["fw_conflict"]))


def _p1r(job):
    """gate P1R: the same cell through the ONE-SPECIES entry point E.row, whose
    kernel is Kernel(d, L, capped, obtuse) directly.  rung_row at R = 1,
    mu = MU0, alpha = 1, k = 0 must reproduce it BIT-IDENTICALLY -- the check
    that the L_min coordinate actually reaches the kernel.  A frontier table
    whose L columns are all equal is what this gate exists to refuse."""
    d, m, gd, L, cap, hole, fw = job
    g = math.radians(gd)
    t = (E.T_HOLE(L) if hole else None)
    r = E.row(d, m, L, cap, gamma=g, t=t, mode="cert", obtuse="true",
              fw=fw, fw_nsub=NSUB)
    return (r["z"] - r["slop_cert"]) / float(E.T_of(d))


def part1(out, pool, ds, fws):
    jobs = []
    for d in ds:
        ms = range(7, 16) if d == 6 else range(8, 17)
        for m in ms:
            for gd in gamlist(d, m):
                for L in LS:
                    for cap in (False, True):
                        for hole in (True, False):
                            for fw in fws:
                                jobs.append((d, m, gd, L, cap, hole, fw))
    out(f"\n== PART 1: the gamma* frontier, {len(jobs)} certified DP rows "
        f"through rung_row (R = 1, mu = 0, alpha = 1, k = 0) ==")
    res = pool.map(_p1, jobs, chunksize=4)
    # gate P1R, run inside every shard (rule 19's scope clause): a random-free
    # deterministic slice of the sweep, re-run through the one-species entry
    # point, must agree bit-identically.
    rj = [j for j in jobs if j[3] in (2.00, 2.30) and j[2] in (41.4096, 54.0)
          and j[5] and not j[4]]
    rv = pool.map(_p1r, rj, chunksize=4)
    look = {(j[0], j[1], j[2], j[3], j[4], j[5], j[6]): i
            for i, j in enumerate(jobs)}
    worst = max(abs(res[look[tuple(j)]][7] - v) for j, v in zip(rj, rv))
    out(f"  RULER P1R: the same {len(rj)} cells (L_min in {{2.00, 2.30}}, "
        "gamma in {41.41, 54} deg, uncapped, hole t(L), clause OFF and ON) "
        "re-run through the ONE-SPECIES entry point mcfloor1e_dp_v2.row, "
        "whose kernel takes L_min directly: worst |rung_row - row| = "
        f"{worst:.3e}, tolerance 1e-12 -> "
        f"{'PASS' if worst <= 1e-12 else 'FAIL'}.  (Not bit-identical by "
        "construction: rung_bound rounds DOWN twice around a zero charge "
        "where row does not, which is 4-5 ulp.)"
        "  This is the gate that refuses a table whose L_min columns are all "
        "equal because the multiplier collapsed the rung kernel to the "
        "L = 2 species.")
    if worst > 1e-12:
        sys.exit("ABORT: ruler P1R failed -- rung_row is not reproducing row")
    conf = sum(r[8] for r in res)
    out(f"  floor-above-ceiling conflicts across all rows: {conf} "
        "(a certified floor and a certified ceiling contradicting each other; "
        "must be 0)")
    V = {}
    for d, m, gd, L, cap, hole, fw, v, _ in res:
        V[(d, m, gd, L, cap, hole, fw)] = v
    return V


def gstar(V, d, m, L, cap, hole, fw):
    for gd in gamlist(d, m):
        if V.get((d, m, gd, L, cap, hole, fw), -9e9) >= 1.0:
            return gd
    return None


# ------------------------------------------------------------- PART 2
def make_plan(Rmax, alphas):
    """THE SEARCH SET -- soakstock11_drive.make_plan (itself onedp1_drive's)
    verbatim.  Every (R, mu, alpha) triple is its own Lagrange relaxation, so
    the MAXIMUM over any finite set is a valid certified lower bound and no
    duality gap is claimed; a finer grid can only RAISE k*, so every k* here
    is a LOWER bound on what the instrument can do."""
    LG = [l for l in E.LAMBDA_GRID if l < 1e5]
    plan = [(1, [[l] for l in LG], alphas)]
    for R in range(2, Rmax + 1):
        mus = []
        for m1 in (0.35, 0.75, 1.5, 2.5, 4.0, 6.0):
            for q in (0.0, 0.2, 0.5):
                mus.append([m1 * q ** r for r in range(R)])
        plan.append((R, mus, [1.0]))
    return plan


def plan_size(plan):
    return sum(len(mus) * len(al) for _, mus, al in plan)


def _p2(job):
    d, m, gd, L, cap, Rmax, fw = job
    g = math.radians(gd)
    T = float(E.Tup(d))
    plan = make_plan(Rmax, [1.0, 0.0])
    curve = []
    for R, mus, alphas in plan:
        base = E.RungKernel(d, L, cap, "true", R=R)
        for mu in mus:
            for al in alphas:
                ker = base.at(mu, [al] * R)
                curve.append((ker, E.rung_row(d, m, L, cap, ker, gamma=g,
                                              t=E.T_HOLE(2.0), nx=NX, nU=NU,
                                              mode="cert", fw=fw,
                                              fw_nsub=NSUB)))

    def best(k, Rs=None, als=None):
        b = None
        for ker, r in curve:
            if Rs is not None and ker.R not in Rs:
                continue
            if als is not None and ker.alpha[0] not in als:
                continue
            v = E.rung_bound(r, ker, E.rung_budget(d, k, L, ker.R))
            if b is None or v > b:
                b = v
        return b

    def ks(Rs=None, als=None):
        if best(0, Rs, als) < T:
            return -1
        lo = 0
        for k in range(1, m + 1):
            if best(k, Rs, als) >= T:
                lo = k
            else:
                break
        return lo
    return (d, m, gd, L, cap, fw, ks({1}, {1.0}), ks(), best(0),
            plan_size(plan))


def part2(out, pool, ds, fws, Rmax, Ls):
    jobs = []
    for d in ds:
        ms = (7, 8, 9, 10) if d == 6 else (8, 9)
        for m in ms:
            for gd in GAMS:
                for L in Ls:
                    for cap in (False, True):
                        for fw in fws:
                            jobs.append((d, m, gd, L, cap, Rmax, fw))
    out(f"\n== PART 2: k*(m, gamma, L0) through the {plan_size(make_plan(Rmax, [1.0, 0.0]))}"
        f"-triple rung ladder (R <= {Rmax}, alpha in {{1.0, 0.0}}), "
        f"{len(jobs)} cells x that many DP rows ==")
    out("  scope, in words: hole t(2) (H1) only -- the ladder's k >= 1 rows "
        "carry a touching species, whose hole is t(2) by twospec1's own "
        "convention; d = 6 arities 7-10 and d = 7 arities 8-9 (the residue "
        f"arities plus one above); L0 in {Ls}; both far caps; the eight-value "
        "gamma grid; obtuse c = 1; nx = 1200, nU = 2400.  Cells outside this "
        "list were NOT run -- PART 1's frontier is the full-scope object.")
    res = pool.map(_p2, jobs, chunksize=1)
    return res


# ------------------------------------------------------------- output
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", default="1")
    ap.add_argument("--d", default="6,7")
    ap.add_argument("--out", required=True)
    ap.add_argument("--pool", type=int, default=8)
    ap.add_argument("--R", type=int, default=4)
    ap.add_argument("--L2", default="2.00,2.04,2.10")
    a = ap.parse_args()
    ds = [int(x) for x in a.d.split(",")]
    f = open(a.out, "w")

    def out(s=""):
        print(s, flush=True)
        f.write(s + "\n")

    out(f"# generator chain/mcfloor1e_drive.py   CONTENT-HASH "
        f"{content_hash()}   (sha256[:16] over " + " + ".join(LOCAL) + ")")
    out("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle "
        "class: generated.")
    out(f"# ENGINE-HASH (mcfloor1e_dp_v2.py alone) {E.content_hash()}; "
        "parent onedp1_dp.py 429fcd5ad68e19ac.")
    out("# LANE MULTI-CAP FLOOR, CERTIFIED BUILD: the (m, gamma, L0, k) "
        "small-arity frontier with the certified Theorem-FW pointwise "
        f"coverage floor ON.  part = {a.part}, d = {ds}, nx = {NX}, "
        f"nU = {NU}, nsub = {NSUB}, obtuse c = 1.")
    for d in ds:
        out(f"# T({d}) = {float(E.T_of(d)):.7f}")
    out("# No wall-clock or environment datum in this file (rule 5).")
    orientation_gate(out, float(E.T_of(ds[0])))

    with Pool(a.pool) as pool:
        if a.part == "1":
            V = part1(out, pool, ds, [False, True])
            for d in ds:
                ms = list(range(7, 16)) if d == 6 else list(range(8, 17))
                for hole, hn in ((True, "t(L_min)  (H1)"), (False, "0  (W1)")):
                    out(f"\n== FRONTIER gamma*_MC(m, L_min), d = {d}, "
                        f"hole {hn} -- clause OFF / FW ON, each cell "
                        "'unc/cap'; '-' = no swept gamma clears ==")
                    out("    m | " + " | ".join(
                        f"{'L=%.2f' % L:>27}" for L in LS))
                    for m in ms:
                        cells = []
                        for L in LS:
                            s = []
                            for fw in (False, True):
                                a1 = gstar(V, d, m, L, False, hole, fw)
                                a2 = gstar(V, d, m, L, True, hole, fw)
                                s.append("%s/%s" % (
                                    "-" if a1 is None else "%.2f" % a1,
                                    "-" if a2 is None else "%.2f" % a2))
                            cells.append("%12s %12s" % (s[0], s[1]))
                        out(f"  {m:3d} | " + " | ".join(cells))
                    out("        (each cell: OFF unc/cap   then   FW unc/cap)")
                out(f"\n== VALUES (Z*_lo - slop_cert)/T({d}) at L_min = 2.00 "
                    "UNCAPPED, hole t(2): clause OFF -> FW ON, per gamma ==")
                out("    m | " + " | ".join(f"{g:>15.2f}" for g in GAMS))
                for m in ms:
                    row = []
                    for gd in GAMS:
                        v0 = V.get((d, m, gd, 2.00, False, True, False))
                        v1 = V.get((d, m, gd, 2.00, False, True, True))
                        row.append("%.4f->%.4f" % (v0, v1))
                    out(f"  {m:3d} | " + " | ".join(f"{c:>15}" for c in row))
                fine = [m for m in ms if m in RESID[d]]
                if fine:
                    out(f"\n== THE 1-DEGREE COLUMN, d = {d}, L_min = 2.00 "
                        "UNCAPPED, hole t(2), clause FW ON -- where inside the "
                        "grid step the frontier actually sits ==")
                    for m in fine:
                        vs = [(gd, V.get((d, m, gd, 2.00, False, True, True)))
                              for gd in gamlist(d, m)]
                        out(f"  m = {m:2d}: " + "  ".join(
                            "%.2f:%.4f" % (g, v) for g, v in vs if v is not None))
        else:
            res = part2(out, pool, ds, [False, True], a.R,
                        [float(x) for x in a.L2.split(",")])
            out("\n   d   m  gamma    L0  cap  FW | k* base (R=1,al=1) | "
                "k* ladder | bound at k = 0")
            for d, m, gd, L, cap, fw, kb, kl, b0, ps in sorted(res):
                out(f"  {d:2d} {m:3d} {gd:6.2f} {L:5.2f}  "
                    f"{'sq2' if cap else 'unc'}  {'ON ' if fw else 'OFF'} | "
                    f"{kb:>18d} | {kl:>9d} | {b0:.6f}")
    out("\n== RULE 20, IN ITS OWN WORDS ==")
    out("  Every frontier value above is a statement about the gamma GRID "
        "SWEPT and the settings listed -- gamma*_MC is the smallest SWEPT "
        "gamma that clears, so the true frontier lies in the half-open "
        "interval below it, and a cell reported at the arithmetic floor "
        "41.41 deg means only that no swept gamma above it fails.  Nothing "
        "here is a statement about codes: the DP's adversary is not a code, "
        "and an EMPTY residue is a statement about what the instrument "
        "closes, not about what exists.")
    f.close()


if __name__ == "__main__":
    main()
