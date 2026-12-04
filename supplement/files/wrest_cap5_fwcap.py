#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""chain/wrest_cap5_fwcap.py -- helper `cap5` of lane `wrest`.  THE sqrt2-CAPPED
FW FRONTIER AT d = 5, SMALL ARITY, L_min ABOVE 2.10.

NOT AN ENGINE.  A thin DRIVER over the READ-ONLY certified FW engine
`chain/mcfloor1e_dp_v2.py` (imported, neither edited nor copied, rule 2), with
EXACTLY the call shape of `chain/soakstock14_fwdrive.py`'s `cell()`:
    E.row(d, m, L, capped, gamma=radians(g), t=E.T_HOLE(L), mode='cert',
          obtuse='true', nx=1200, nU=2400, lever_b=True, fw=True, fw_nsub=64)
    value = (z - slop_cert) / T(d)
Registered under the lane's shard
`chain/registry.d/w-cell-rest-capped-column-and-m1-reads--wrest.md` item 1
("the committed engine at a parameter value Lemma U / Lemma HL-pointed admit").

THE OBJECT.  farread1 sec 3.1: a W2 cell's NEAR base must satisfy the
sqrt2-CAPPED length-aware floor.  The committed W2-band FW rows
(soakbank16_agg_stk15_W2.txt) cover L_min in {2.00, 2.04, 2.10}; P2
(soakstock13_agg_stk12_P2.txt) shows (5,6) at L0 = 2.20, k = 0, FW OFF:
uncapped 1.0014 clears, capped 0.9862 FAILS.  This driver measures the CAPPED
FW-ON frontier gamma*(m, L) at L in {2.20, 2.25, 2.30} for m = 6 (and m = 7..9
at 2.20 as controls), printing the uncapped value beside every capped one (the
cap's cost, rule 13).

THE TESTED INEQUALITY, IN WORDS: 'the certified DP optimum Z*_lo MINUS its
certified slop, divided by T(5), is GREATER THAN OR EQUAL TO 1'; gamma* is the
SMALLEST SWEPT gamma at which that holds, on the grid {arccos(3/4) = 41.4096,
42, 43, ...} deg.  A row at (L, gamma) bounds every cell with L_min >= L and
gamma_min >= gamma; nothing between grid points is certified.

WORK BUDGET (rule 5): a fixed list of (m, L, gamma) rows; the gamma sweep of a
(m, L) pair stops at its first capped clearance plus ONE further grid point
(a monotonicity probe), or at 60 deg.  No wall-clock budget.
"""

import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mcfloor1e_dp_v2 as E                                     # noqa: E402  READ-ONLY

D = 5
NX, NU, NSUB = 1200, 2400, 64
G0 = math.degrees(math.acos(0.75))          # 41.40962... deg, the arithmetic floor
GRID = [G0] + [float(g) for g in range(42, 61)]


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports (mcfloor1e_dp_v2.py imports none)."""
    h = hashlib.sha256()
    for p in ("wrest_cap5_fwcap.py", "mcfloor1e_dp_v2.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def cell(m, L, cap, gdeg, lb=True):
    r = E.row(D, m, L, cap, gamma=math.radians(gdeg), t=E.T_HOLE(L),
              mode="cert", obtuse="true", nx=NX, nU=NU, lever_b=lb, fw=True,
              fw_nsub=NSUB)
    return (r["z"] - r["slop_cert"]) / float(E.T_of(D))


def verdict(v):
    if v is None or not (v == v):          # rule 11: absence is a FAIL
        return "FAILS"
    return "CLEARS" if v >= 1.0 else "FAILS"


def main():
    out_path = os.path.join(HERE, "wrest_cap5_fwcap.txt")
    f = open(out_path, "w")

    def out(s=""):
        print(s, flush=True)
        f.write(s + "\n")
        f.flush()

    T = float(E.T_of(D))
    out(f"# generator chain/wrest_cap5_fwcap.py CONTENT-HASH {content_hash()} "
        f"(sha256[:16] over wrest_cap5_fwcap.py + mcfloor1e_dp_v2.py; engine file "
        f"mcfloor1e_dp_v2.py is imported READ-ONLY)")
    out("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock or "
        "environment datum in this file (rule 5).")
    out(f"# HELD (rule 19, every setting this run did NOT vary): d = {D}, nx = {NX}, "
        f"nU = {NU}, fw ON (fw_nsub {NSUB}), lever b ON (except where a line says "
        f"b0), lever a OFF (row() default), obtuse 'true' (c = 1), hole t(L_min) "
        f"= (2/sqrt3 - 1)/L_min, mode cert, k = 0 (one species, kernel at L_min). "
        f"VARIED: m, L_min, far cap, gamma.")
    out("# THE TESTED INEQUALITY, IN WORDS: '(Z*_lo - slop_cert)/T(5) is GREATER "
        "THAN OR EQUAL TO 1'; CLEARS iff it holds.  T(5) = %.7f" % T)
    out("")

    # ---------------- orientation gate (rule 19)
    lo, hi = verdict(-1e9), verdict(1e9)
    nan = verdict(float("nan"))
    ok = (lo == "FAILS" and hi == "CLEARS" and nan == "FAILS")
    out(f"ORIENTATION GATE: planted -1e9 -> {lo} (must be FAILS); planted +1e9 -> "
        f"{hi} (must be CLEARS); planted NaN -> {nan} (must be FAILS) -> "
        f"{'FIRES (pass)' if ok else 'DEAD -- ABORT'}")
    if not ok:
        sys.exit("ABORT: orientation gate")
    out("")

    # ---------------- RULER R1 (rule 7): committed W2-band numbers
    out("RULER R1 -- committed soakbank16_agg_stk15_W2.txt values (soakstock14_fwdrive "
        "shards, 4-decimal), at THAT band's gamma = 41.4100 deg")
    r1 = [(6, 2.04, True, 0.9518, "L93"), (6, 2.04, False, 0.9522, "L51"),
          (6, 2.10, True, 0.9845, "L107"), (6, 2.10, False, 0.9883, "L65"),
          (7, 2.10, True, 1.0027, "L109")]
    bad = 0
    for m, L, cap, want, ln in r1:
        v = cell(m, L, cap, 41.41)
        got = round(v, 4)
        okk = abs(got - want) < 1e-9
        bad += (not okk)
        out(f"  (5,{m}) L={L:.2f} cap={'sqrt2' if cap else 'none '} b1 g=41.4100: "
            f"measured {v:.6f} -> {got:.4f}  committed {want:.4f} ({ln})  "
            f"{'MATCH' if okk else 'MISMATCH'}")
    if bad:
        sys.exit("ABORT: ruler R1 mismatch")
    out("  R1 PASS (5 of 5)")
    out("")

    # ---------------- RULER R2 / plant: cap inertness at L = 2.00 and cap action above
    out("RULER R2 -- the far cap at L_min = 2.00 must move NOTHING (min(sec, csc) <= "
        "sqrt2), and at L_min = 2.20 must move the value DOWN (plant: the cap toggle "
        "is a coordinate there)")
    a = cell(6, 2.00, True, G0)
    b = cell(6, 2.00, False, G0)
    out(f"  (5,6) L=2.00 g={G0:.4f}: capped {a!r}  uncapped {b!r}  moved "
        f"{b - a:+.3e} T  -> {'BIT-IDENTICAL (cap inert, as the identity says)' if a == b else 'DIFFER -- ABORT'}")
    if a != b:
        sys.exit("ABORT: cap not inert at L = 2.00")
    a = cell(6, 2.20, True, G0)
    b = cell(6, 2.20, False, G0)
    out(f"  (5,6) L=2.20 g={G0:.4f}: capped {a:.6f}  uncapped {b:.6f}  cap moved "
        f"{b - a:+.6f} T  -> {'DISCRIMINATING (moves, downward)' if b - a > 0 else 'NON-DISCRIMINATING -- ABORT'}")
    if not (b - a > 0):
        sys.exit("ABORT: cap does not move the value at L = 2.20")
    out("")

    # ---------------- RULER R3 (rule 7, threshold-free): committed W2 capped frontiers
    out("RULER R3 -- committed CAPPED FW frontiers gamma* (soakbank16_agg_stk15_W2.txt "
        "L93-99, L106-113, lever b ON column), an INTEGER comparison.  The committed "
        "grid starts at 41.4100; here the first point is 41.4100 too, then 42, 43, ...")
    committed = {(6, 2.04): 51.0, (7, 2.04): 47.0, (8, 2.04): 45.0, (9, 2.04): 43.0,
                 (6, 2.10): 45.0}
    for (m, L), want in sorted(committed.items(), key=lambda t: (t[0][1], t[0][0])):
        got = None
        for g in [41.41] + [float(x) for x in range(42, 61)]:
            v = cell(m, L, True, g)
            if v >= 1.0:
                got = g
                break
        okk = (got is not None and abs(got - want) < 1e-9)
        out(f"  (5,{m}) L={L:.2f} capped: gamma* measured {got}  committed {want}  "
            f"{'MATCH' if okk else 'MISMATCH'}")
        if not okk:
            sys.exit("ABORT: ruler R3 mismatch")
    out("  R3 PASS (5 of 5)")
    out("")

    # ---------------- THE SWEEP
    out("== THE SWEEP: capped (sqrt2) and uncapped side by side; cost = uncapped - capped ==")
    out("   m   L_min   gamma(deg) |   capped    verdict |  uncapped   verdict |  cap cost (T)")
    plan = [(6, 2.20), (6, 2.25), (6, 2.30), (7, 2.20), (8, 2.20), (9, 2.20)]
    front = {}
    for m, L in plan:
        first = None
        extra = 0
        for g in GRID:
            vc = cell(m, L, True, g)
            vu = cell(m, L, False, g)
            out(f"  {m:2d}   {L:.2f}   {g:9.4f}  | {vc:9.6f}  {verdict(vc):6s} | "
                f"{vu:9.6f}  {verdict(vu):6s} | {vu - vc:+.6f}")
            if first is None and vc >= 1.0:
                first = g
            elif first is not None:
                extra += 1
            if first is not None and extra >= 1:
                break
        front[(m, L)] = first
        out(f"  -> (5,{m}) L_min={L:.2f} CAPPED gamma* = "
            f"{('%.4f' % first) if first is not None else 'NOT REACHED by 60 deg'}")
        out("")

    out("== CAPPED FRONTIER SUMMARY (this file) ==")
    for (m, L), g in front.items():
        out(f"  (5,{m}) L_min={L:.2f}: capped gamma* = "
            f"{('%.4f deg' % g) if g is not None else 'NONE on grid'}")
    out("")
    out("RULE 20: every verdict is a statement about the swept grid and the settings "
        "held; nothing between grid points is certified and no member is built.")
    out("DONE -- wrest_cap5_fwcap terminal marker.")
    f.close()


if __name__ == "__main__":
    main()
