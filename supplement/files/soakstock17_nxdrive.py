#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""soakstock17_nxdrive.py -- BAND NX: the `nx` ablation, run from OUTSIDE
every lane that held it.

NOT AN ENGINE.  A thin DRIVER over three READ-ONLY, FROZEN engines imported
byte-identical and neither edited nor copied (rule 2):
`chain/mcfloor1e_dp_v2.py`, `chain/certdp2_certdp.py`, `chain/msandwich1_dp.py`.
IT BUILDS NO BOUND.  Every number printed is one of those engines' own
certified DP optimum `Z*_lo` and its own `slop_cert`; this file's only
arithmetic is the quotient `(Z*_lo - slop_cert)/T(d)` those engines' own
artifacts already print, and the differences printed as rule 13's cost
columns.  Registered at `chain/registry.d/nx-ablation--soakstock17.md` before
the first line of code (rule 12).

THE OBJECT.  `nx` -- the number of x-grid nodes in `dp()`, i.e. the ANGULAR
grid (`xgrid(gh, nx, lever_a)`).  It is 1200 in EVERY DP row on the board.
Rule 19's held-parameter clause: a setting held constant across a whole
published family is invisible in every column of that family, and no ruler,
gate or ablation INSIDE the family can see it, because they all share the
setting.  This driver is the cross-lane variation the clause says is the only
check that can see it.

WHAT THE CORPUS ALREADY HAS ON `nx`, NAMED HERE RATHER THAN LEFT TO A LATER
SURVEY (rule 20's survey form -- "before quoting a corpus absence, enumerate
what could COVER the interval").  `certdp2_certdp.py`'s gate `g5` sweeps
`(nx, nU) in {(600,1200), (1200,2400), (2400,4800)}` at ONE cell
(`d = 6, m = 188, gamma = 42.338 deg, t = 0.0572965`) and asserts that the
certified slop DOMINATES the movement.  That gate is real, it passes, and it
is why this band expects the movement to be bounded.  It is NOT this
ablation, for three checkable reasons: (a) it moves `nx` and `nU` TOGETHER,
so no column in it isolates `nx`; (b) it runs at one non-decision cell and at
no CLOSING cell; (c) it tests slop-dominance, not whether a VERDICT changes.
This driver varies `nx` ALONE, with `nU` pinned per cell to the COMMITTED
row's provenance line.

THE VERDICT THIS BAND EXISTS TO GIVE.  Does any CLOSING cell stop clearing at
`nx = 600` or `nx = 2400`, and by how much does the bound move per halving?
The per-halving movement and a Richardson-type ratio
`(v(600) - v(1200)) / (v(1200) - v(2400))` are printed; a scheme still moving
under its own refinement has not arrived (rule 7).

RULE 20 IN ADVANCE.  A cell that does not clear at some `nx` is the ABSENCE
OF A CERTIFICATE at that grid.  It is never a claim that any cell is
inhabited or that the obligation fails there.
"""

import argparse
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

# ------------------------------------------------------------------ rulers
#
# EVERY ruler below is pinned to the settings that produced the COMMITTED
# number, NOT to the row's own (rule 19).  Each carries the file and the line
# it was read from, and a miss ABORTS the run.
#
# R-LC7  chain/leverc7_d7.txt L83 (far cap none) and L89 (far cap sqrt2),
#        block header "== LEVER (c): d = 7, m = 8 ... ==", columns
#        "m nU C0 b0 C1 b0 C0 b1 C1 b1":
#            8   4800    0.9162    1.0019    0.9184    1.0041
#        settings on that line: gamma = arccos(3/4) (the DECISION gamma),
#        L_min = 2.00, hole t(L_min), nx = 1200, nsub = 64, mode 'cert',
#        obtuse 'true', lever a OFF.
# R-D6C  chain/leverc7_d7.txt L113-L115 (far cap none) and L119-L121
#        (far cap sqrt2), block "== THE NEGATIVE ON RECORD: d = 6's three
#        corner cells at nU = 9600 ==":
#            7   9600    0.9094    0.9662    0.9100    0.9668
#            8   9600    0.9251    0.9821    0.9256    0.9827
#            9   9600    0.9393    0.9967    0.9398    0.9973
# R-FW   chain/soakstock14_fw_d8.txt L47/L53, _d12.txt, _S13_d13.txt,
#        _S13_d20.txt, _S13_d29.txt, each in the block whose header reads
#        "--- hole t(L_min);  far cap none;  L_min = 2.00 ---", columns
#        "m C0 b0 C1 b0 C0 b1 C1 b1"; settings printed in those files:
#        "grid nx = 1200, nU = 2400, FW sub-panels nsub = 64;  obtuse branch
#        at the EXACT rho-hat = 1", gamma = the structural corner.
# R-SAND chain/msandwich1_sand_d9-12.txt L28, the row
#            9    1909   2.00   none   t(L)    14      0     1.1512
#        i.e. the MINIMUM of (Z*-slop)/T over the 14 intervals of
#        `intervals(61, M(9), 1.30)`, at nU = 2400, nx = 1200, obtuse 'true',
#        levers a+b ON, gamma = arccos(3/4), hole t(L).
# R-C1   chain/certdp1_sweep_d6.txt L16, the row
#            6   2.000  False     194     16     48    2.046598    1.0046
#        i.e. Z*_lo - slop_cert = 2.046598 at d = 6, m = m1 = 16, L = 2.00,
#        far cap none, at that file's stated grid nx = 1200, nU = 2400,
#        gamma = arccos(3/4), hole t = (2/sqrt3 - 1)/L_min.
# R-C2   chain/certdp2_residue_d13.txt L10-L11 and the SENTENCE at L20-L21:
#        at d = 13, L_min = 2.00, BOTH far caps, levers a and b ON, the
#        residue is exactly [14,18] and m1 = 19.  This ruler is STRUCTURAL,
#        not digit-for-digit, because no per-arity value is printed in that
#        artifact: m = 18 must NOT clear and m = 19 must clear.  Said in
#        those words in the output (rule 19's scope clause).
#
RULERS = {
    # Keys are (nU, m, fw, lever_b): the ruler must run at the nU that
    # produced the committed number, so a shard at a different nU selects a
    # DIFFERENT ruler row rather than reusing one (rule 19: a ruler runs at
    # the settings that produced the committed number, not at the row's own).
    # A shard whose nU has no committed row REFUSES rather than proceeding
    # unrulered (rule 11: a missing input is a FAIL, never a default).
    "leverc7": dict(
        src="chain/leverc7_d7.txt L82-L84 (cap none) / L88-L90 (cap sqrt2)",
        vals={(2400, 8, True, 0): 0.9949, (2400, 8, True, 1): 0.9993,
              (4800, 8, False, 0): 0.9162, (4800, 8, False, 1): 0.9184,
              (4800, 8, True, 0): 1.0019, (4800, 8, True, 1): 1.0041,
              (9600, 8, True, 0): 1.0058, (9600, 8, True, 1): 1.0069}),
    "d6corner": dict(
        src="chain/leverc7_d7.txt L113-L115 (cap none) / L119-L121 (sqrt2)",
        vals={(9600, 7, True, 0): 0.9662, (9600, 7, True, 1): 0.9668,
              (9600, 8, True, 0): 0.9821, (9600, 8, True, 1): 0.9827,
              (9600, 9, True, 0): 0.9967, (9600, 9, True, 1): 0.9973}),
    # band FW/FWD: key (m, fw, lever_b) -> committed value, far cap NONE,
    # hole t(L_min), L_min = 2.00.  Columns C1 b0 and C1 b1 of the file.
    "fw8": dict(src="chain/soakstock14_fw_d8.txt L47/L53",
                vals={(2400, 9, True, 0): 1.0343, (2400, 9, True, 1): 1.0418,
                      (2400, 15, True, 0): 1.1214,
                      (2400, 15, True, 1): 1.1268}),
    "fw12": dict(src="chain/soakstock14_fw_d12.txt, block "
                     "'hole t(L_min); far cap none; L_min = 2.00'",
                 vals={(2400, 13, True, 0): 1.1843,
                       (2400, 13, True, 1): 1.2358,
                       (2400, 22, True, 0): 1.3231,
                       (2400, 22, True, 1): 1.3665}),
    "fw13": dict(src="chain/soakstock14_fw_S13_d13.txt, same block",
                 vals={(2400, 14, True, 0): 1.2082,
                       (2400, 14, True, 1): 1.2874,
                       (2400, 18, True, 0): 1.2810,
                       (2400, 18, True, 1): 1.3555}),
    "fw20": dict(src="chain/soakstock14_fw_S13_d20.txt, same block",
                 vals={(2400, 21, True, 0): 0.5352,
                       (2400, 21, True, 1): 1.7159,
                       (2400, 27, True, 0): 0.6647,
                       (2400, 27, True, 1): 1.8306}),
    "fw29": dict(src="chain/soakstock14_fw_S13_d29.txt, same block "
                     "(L47 for m = 30, L77 for m = 60)",
                 vals={(2400, 30, True, 0): -26.0707,
                       (2400, 30, True, 1): 2.4420,
                       (2400, 60, True, 0): -25.4362,
                       (2400, 60, True, 1): 2.9500}),
    "sand": dict(src="chain/msandwich1_sand_d9-12.txt L28", vals={"d9min": 1.1512}),
    "certdp6": dict(src="chain/certdp1_sweep_d6.txt L16", vals={"zslop": 2.046598}),
    "certdp13": dict(src="chain/certdp2_residue_d13.txt L10-L11, L20-L21",
                     vals={"residue": (14, 18), "m1": 19}),
}

NXS_DEFAULT = (600, 1200, 2400)
NX_REF = 1200                   # the value every published family held


def content_hash(mods):
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports.  The set is passed in so a shard's header names exactly the
    modules that shard loaded, not a hand-maintained list."""
    h = hashlib.sha256()
    for p in ["soakstock17_nxdrive.py"] + sorted(mods):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def mkout(path):
    fh = open(path, "w")

    def out(s=""):
        print(s)
        fh.write(s + "\n")
        fh.flush()
    return out, fh


# ----------------------------------------------------------- the verdict
#
# THE TESTED INEQUALITY, IN WORDS, AND THE ONLY PLACE THE COMPARISON IS MADE:
#     "the engine's certified lower bound Z*_lo MINUS its own certified slop,
#      divided by T(d), is GREATER THAN OR EQUAL TO ONE"
# A row that does not clear is NOT a claim that the cell is inhabited or that
# the obligation fails: it is the ABSENCE OF A CERTIFICATE at that grid.
def clears(val, thr=1.0):
    return val >= thr


def orientation_gate(out):
    """rule 19's ORIENTATION GATE.  `clears` is handed a deliberately FALSE
    bound in BOTH directions and the run ABORTS unless each is caught with
    the sign the verdict uses.  A sweep reporting 'no cell stopped clearing'
    is otherwise indistinguishable from an inverted comparison -- both
    produce a clean table."""
    out("")
    out("ORIENTATION GATE (rule 19), run BEFORE any decision row.")
    out("  In words: a planted value of -1e9 must be reported as DOES NOT")
    out("  CLEAR, and a planted value of +1e9 as CLEARS.")
    lo, hi = clears(-1e9), clears(+1e9)
    out(f"    planted (Z*-slop)/T = -1e+09 -> "
        f"{'CLEARS' if lo else 'DOES NOT CLEAR'}   (required DOES NOT CLEAR)")
    out(f"    planted (Z*-slop)/T = +1e+09 -> "
        f"{'CLEARS' if hi else 'DOES NOT CLEAR'}   (required CLEARS)")
    if lo or not hi:
        raise SystemExit("ORIENTATION GATE FAILED -- the verdict routine "
                         "does not report a planted violation with the sign "
                         "the verdict uses.  ABORTING before any row.")
    out("  -> FIRES (pass).  The comparison is oriented.")
    out("")


def ruler_fail(out, what, got, want, src, tol):
    out("")
    out("*** PINNED RULER MISS -- ABORTING (rule 7). ***")
    out(f"    quantity : {what}")
    out(f"    committed: {want}   from {src}")
    out(f"    measured : {got}   at nx = {NX_REF}")
    out(f"    tolerance: {tol}")
    out("    A driver whose nx = 1200 row does not reproduce the committed")
    out("    number is not measuring the committed object, so no ablation")
    out("    column below it would mean anything.")
    raise SystemExit(2)


# --------------------------------------------------------------- printing
HELD_HDR = (
    "SETTINGS HELD CONSTANT ACROSS THIS SHARD, PRINTED HERE AND REPEATED IN "
    "EVERY ROW\n"
    "(rule 19(a): a driver prints every setting it did NOT vary, in every "
    "line it emits --\n"
    "a lever held across a family is invisible in every column of it):")


def rowline(out, tag, d, m, nx, nU, cap, fw, lb, hole, obtuse, L, gam,
            la, nsub, val, base):
    cost = "" if base is None else f"{val - base:+.6f}"
    out(f"  {tag:<9} d={d:<3} m={m:<7} nx={nx:<5} nU={nU:<5} "
        f"cap={'sqrt2' if cap else 'none ':<5} FW={'on ' if fw else 'off'} "
        f"b={'on ' if lb else 'off'} a={'on ' if la else 'off'} "
        f"hole={hole:<6} obtuse={obtuse:<9} L={L:.2f} "
        f"gam={gam:.4f} nsub={nsub:<3} | {val:>12.6f} | "
        f"{'CLEARS' if clears(val) else 'does not clear':<14} | "
        f"cost vs nx={NX_REF}: {cost:>10}")


def richardson(out, label, vals):
    """rule 7's refinement-drift discriminator, and rule 13's cost column
    read as a rate: the movement per halving of the grid step, and the ratio
    of consecutive movements.  A scheme still moving under its own refinement
    has not arrived."""
    v6, v12, v24 = vals.get(600), vals.get(1200), vals.get(2400)
    if v6 is None or v12 is None or v24 is None:
        return
    d1, d2 = v12 - v6, v24 - v12
    r = (d1 / d2) if abs(d2) > 1e-15 else float("nan")
    out(f"    {label}: v(600)={v6:.6f}  v(1200)={v12:.6f}  "
        f"v(2400)={v24:.6f}")
    out(f"      movement 600->1200 = {d1:+.6f};  1200->2400 = {d2:+.6f};  "
        f"Richardson ratio = {r:.3f}")
    out(f"      (a ratio near 2 is first-order convergence, near 4 "
        f"second-order; |v(2400)-v(1200)| = {abs(d2):.6f} is what a further "
        f"halving would be expected to cost)")


# =========================================================== the cells
def run_mcfloor(a, out, mods):
    """Cells (i), (ii) and (iii): mcfloor1e_dp_v2, the FW-clause engine."""
    import mcfloor1e_dp_v2 as E
    mods.add("mcfloor1e_dp_v2.py")
    T = float(E.T_of(a.d))
    gam = E.GAMMA_STRUCT
    hole = E.T_HOLE(a.L)
    R = RULERS[a.cell]

    out(HELD_HDR)
    out(f"  engine        : mcfloor1e_dp_v2.py, imported READ-ONLY "
        f"(ENGINE-HASH {E.content_hash()})")
    out(f"  gamma         : arccos(3/4) = {math.degrees(gam):.4f} deg -- "
        f"ONE-SIDED (grind741 sec 1.1: the row bounds every cell separated "
        f"by AT LEAST gamma)")
    out(f"  L_min         : {a.L:.2f}")
    out(f"  hole          : t(L_min) = {hole:.9f}, passed EXPLICITLY and "
        f"never by the t=None sentinel (rule 11)")
    out(f"  obtuse        : 'true' (the EXACT rho-hat = 1 branch)")
    out(f"  mode          : 'cert'")
    out(f"  lever a       : OFF at every row in this shard")
    out(f"  fw_nsub       : 64")
    out(f"  nU            : {a.nU} -- PINNED to the committed row's "
        f"provenance, NOT to a default")
    out(f"  T({a.d})         : {T:.9f}")
    out(f"  VARIED        : nx in {list(a.nxs)}; m in {a.ms}; "
        f"far cap in [none, sqrt2]; lever b in {a.levs}")
    out("")
    out("THE TESTED INEQUALITY, IN WORDS: the engine's certified lower bound")
    out("Z*_lo MINUS its own certified slop, divided by T(d), is GREATER")
    out("THAN OR EQUAL TO ONE.  A row that does not clear is NOT a claim")
    out("that the cell is inhabited -- it is the absence of a certificate.")
    orientation_gate(out)

    def cellval(m, cap, fw, lb, nx):
        r = E.row(a.d, m, a.L, cap, gamma=gam, t=hole, mode="cert",
                  obtuse="true", nx=nx, nU=a.nU, lever_a=False,
                  lever_b=bool(lb), fw=bool(fw), fw_nsub=64)
        return (r["z"] - r["slop_cert"]) / T

    # ---- ruler first, at nx = 1200 and nowhere else -----------------
    pins = {k[1:]: v for k, v in R["vals"].items() if k[0] == a.nU}
    if not pins:
        raise SystemExit(
            f"REFUSING TO RUN: no committed row in {R['src']} at nU = "
            f"{a.nU}, so this shard has no pinned ruler.  A missing ruler is "
            f"a FAIL, never a default that happens to look safe (rule 11). "
            f"Committed nU values for cell {a.cell}: "
            f"{sorted({k[0] for k in R['vals']})}.")
    out(f"PINNED RULER, at nx = {NX_REF} (rule 7).  Source: {R['src']}.")
    out("  The nx = 1200 row must reproduce the committed number to the")
    out("  four decimals that artifact prints.  A miss ABORTS.")
    for (m, fw, lb), want in sorted(pins.items()):
        got = cellval(m, False, fw, lb, NX_REF)
        ok = abs(round(got, 4) - want) <= 5e-5
        out(f"    m={m:<4} FW={'on' if fw else 'off'} b={'on' if lb else 'off'}"
            f"  committed {want:>10.4f}   measured {got:>12.6f} -> "
            f"{round(got, 4):>10.4f}   {'MATCH' if ok else 'MISS'}")
        if not ok:
            ruler_fail(out, f"(Z*-slop)/T at d={a.d}, m={m}", round(got, 4),
                       want, R["src"], "5e-05 on the 4th decimal")
    out(f"  RULER: {len(pins)} of {len(pins)} MATCH.  Scope: "
        f"d = {a.d}, the arities listed, L_min = {a.L:.2f}, far cap none, "
        f"hole t(L_min), nU = {a.nU}, nx = {NX_REF}.")
    out("")

    # ---- the ablation ----------------------------------------------
    out("THE ABLATION.  nx varied; everything above held.")
    out("")
    series = {}
    for m in a.ms:
        for cap in (False, True):
            for lb in a.levs:
                for fw in a.fws:
                    key = (m, cap, fw, lb)
                    vals = {}
                    base = None
                    for nx in a.nxs:
                        v = cellval(m, cap, fw, lb, nx)
                        vals[nx] = v
                        if nx == NX_REF:
                            base = v
                    for nx in a.nxs:
                        rowline(out, a.cell, a.d, m, nx, a.nU, cap, fw, lb,
                                "t(L)", "true", a.L, math.degrees(gam),
                                False, 64, vals[nx], base)
                    series[key] = vals
                    out("")
    out("REFINEMENT DRIFT (rule 7's discriminator):")
    for key, vals in sorted(series.items()):
        m, cap, fw, lb = key
        richardson(out, f"m={m} cap={'sqrt2' if cap else 'none'} "
                        f"FW={'on' if fw else 'off'} b={'on' if lb else 'off'}",
                   vals)
    out("")
    verdict_block(out, series, a)


def run_sand(a, out, mods):
    """Cell (iv): msandwich1's ARITY-INTERVAL relaxation."""
    import certdp2_certdp as C2
    import msandwich1_dp as MS
    mods.update({"certdp2_certdp.py", "msandwich1_dp.py"})
    gam = MS.GAMMA_STRUCT
    hole = MS.T_HOLE(a.L)

    out(HELD_HDR)
    out(f"  engine        : msandwich1_dp.py over certdp2_certdp.py, both "
        f"imported READ-ONLY")
    out(f"  gamma         : arccos(3/4) = {math.degrees(gam):.4f} deg, "
        f"ONE-SIDED")
    out(f"  L_min         : {a.L:.2f};  hole t(L_min) = {hole:.9f} "
        f"(explicit, never the t=None sentinel)")
    out(f"  obtuse        : 'true';  mode 'cert';  lever a ON;  lever b ON;  "
        f"k = 0 (the ONE-SPECIES row)")
    out(f"  nU            : {a.nU};  interval ratio 1.30;  the sweep's lower "
        f"end is m = 61 ([d+1, 60] is certified at every integer)")
    out(f"  far cap       : none")
    out(f"  VARIED        : nx in {list(a.nxs)}; the intervals listed below")
    out("")
    out("THE TESTED INEQUALITY, IN WORDS: the sandwich DP's certified lower")
    out("bound Z*_lo MINUS the certified slop, both taken over the RELAXED")
    out("class C[m_lo, m_hi], divided by T(d), is GREATER THAN OR EQUAL TO")
    out("ONE.  One row bounds EVERY INTEGER arity of [m_lo, m_hi].")
    orientation_gate(out)

    def ival(d, lo, hi, nx):
        T = float(C2.Tup(d)) if hasattr(C2, "Tup") else float(MS.T_of(d))
        r = MS.row_sand(d, lo, hi, a.L, False, gamma=gam, t=hole,
                        mode="cert", obtuse="true", nx=nx, nU=a.nU,
                        lever_a=True, lever_b=True)
        return (r["z"] - r["slop_cert"]) / T

    # ---- ruler: the d = 9 committed MINIMUM over its 14 intervals ----
    R = RULERS["sand"]
    out(f"PINNED RULER, at nx = {NX_REF} (rule 7).  Source: {R['src']}.")
    out("  The committed quantity is the MINIMUM of (Z*-slop)/T over the 14")
    out("  intervals of intervals(61, M(9), 1.30) at d = 9, L_min = 2.00,")
    out("  far cap none, hole t(L), nU = 2400 -- the RANGE the bound is taken")
    out("  over (rule 19's quantifier clause), quoted here because it is not")
    out("  in the sentence that carries the number.")
    ivs9 = MS.intervals(61, MS.M_of(9) if hasattr(MS, "M_of") else
                        C2.M_of(9), 1.30)
    mn = min(ival(9, lo, hi, NX_REF) for lo, hi in ivs9)
    ok = abs(round(mn, 4) - R["vals"]["d9min"]) <= 5e-5
    out(f"    d = 9, {len(ivs9)} intervals: committed "
        f"{R['vals']['d9min']:.4f}   measured {mn:.6f} -> {round(mn, 4):.4f}"
        f"   {'MATCH' if ok else 'MISS'}")
    if not ok:
        ruler_fail(out, "min over intervals of (Z*-slop)/T at d = 9",
                   round(mn, 4), R["vals"]["d9min"], R["src"],
                   "5e-05 on the 4th decimal")
    out("  RULER: MATCH.")
    if a.d != 9:
        out(f"  SCOPE OF THIS RULER, STATED (rule 19's scope clause): it "
            f"pins the CODE PATH and the settings at d = 9.  NO per-interval")
        out(f"  or per-d committed number exists in the corpus at d = {a.d} "
            f"to pin against -- msandwich1's artifacts print only the MINIMUM")
        out(f"  over the whole interval set, and at d = {a.d} that set is too "
            f"large to re-run three times inside this row's budget.  So the")
        out(f"  d = {a.d} columns below are pinned at d = 9 and NOT at "
            f"d = {a.d}, and this sentence is the difference.")
    out("")

    ivs = MS.intervals(61, MS.M_of(a.d) if hasattr(MS, "M_of") else
                       C2.M_of(a.d), 1.30)[:a.niv]
    out(f"THE ABLATION.  d = {a.d}; the first {len(ivs)} intervals of "
        f"intervals(61, M({a.d}), 1.30).")
    out("")
    series = {}
    for lo, hi in ivs:
        vals = {}
        base = None
        for nx in a.nxs:
            v = ival(a.d, lo, hi, nx)
            vals[nx] = v
            if nx == NX_REF:
                base = v
        for nx in a.nxs:
            cost = "" if base is None else f"{vals[nx] - base:+.6f}"
            out(f"  sand      d={a.d:<3} m=[{lo},{hi}]  nx={nx:<5} "
                f"nU={a.nU:<5} cap=none  a=on b=on hole=t(L) obtuse=true "
                f"L={a.L:.2f} | {vals[nx]:>12.6f} | "
                f"{'CLEARS' if clears(vals[nx]) else 'does not clear':<14} | "
                f"cost vs nx={NX_REF}: {cost:>10}")
        series[(lo, hi)] = vals
        out("")
    out("REFINEMENT DRIFT (rule 7's discriminator):")
    for (lo, hi), vals in series.items():
        richardson(out, f"[{lo},{hi}]", vals)
    out("")
    verdict_block(out, series, a)


def run_certdp(a, out, mods):
    """Cell (v): certdp1's m1(6) = 16 cell, and certdp2's d = 13 residue
    boundary."""
    import certdp2_certdp as C2
    mods.add("certdp2_certdp.py")
    gam = C2.GAMMA_STRUCT
    hole = C2.T_HOLE(a.L)
    T = float(C2.Tup(a.d))

    out(HELD_HDR)
    out(f"  engine        : certdp2_certdp.py, imported READ-ONLY "
        f"(ENGINE-HASH {C2.content_hash()})")
    out(f"  gamma         : arccos(3/4) = {math.degrees(gam):.4f} deg, "
        f"ONE-SIDED")
    out(f"  L_min         : {a.L:.2f};  hole t = (2/sqrt3 - 1)/L_min = "
        f"{hole:.9f}, explicit (rule 11)")
    out(f"  nU            : {a.nU};  far cap: none;  mode 'cert'")
    out(f"  T({a.d})        : {T:.9f}")
    out(f"  VARIED        : nx in {list(a.nxs)}; m in {a.ms}")
    out("")
    orientation_gate(out)

    if a.cell == "certdp6":
        # certdp1's sweep carried NO levers and its obtuse convention is the
        # engine default 'committed'; the ruler is the RAW Z*_lo - slop_cert,
        # which is the column certdp1_sweep_d6.txt prints.
        R = RULERS["certdp6"]
        out(f"PINNED RULER, at nx = {NX_REF} (rule 7).  Source: {R['src']}.")
        out("  certdp1's sweep carries NO levers, so levers a and b are OFF")
        out("  here and the obtuse branch is the engine default 'committed'")
        out("  -- the settings that produced the committed number, not this")
        out("  row's convenience (rule 19).")
        out("  The committed column is Z*_lo - slop_cert itself (not the")
        out("  quotient), 2.046598, at d = 6, m = m1 = 16, L_min = 2.000,")
        out("  far cap none.")

        def zs(m, nx):
            r = C2.row(6, m, a.L, False, gamma=gam, t=hole, mode="cert",
                       nx=nx, nU=a.nU)
            return r["z"] - r["slop_cert"]
        got = zs(16, NX_REF)
        ok = abs(round(got, 6) - R["vals"]["zslop"]) <= 5e-7
        out(f"    m = 16: committed {R['vals']['zslop']:.6f}   measured "
            f"{got:.9f} -> {round(got, 6):.6f}   "
            f"{'MATCH' if ok else 'MISS'}")
        if not ok:
            ruler_fail(out, "Z*_lo - slop_cert at d = 6, m = 16",
                       round(got, 6), R["vals"]["zslop"], R["src"], "5e-07")
        out("  RULER: MATCH.")
        out("")
        out("THE ABLATION.")
        out("")
        series = {}
        for m in a.ms:
            vals, base = {}, None
            for nx in a.nxs:
                v = zs(m, nx) / T
                vals[nx] = v
                if nx == NX_REF:
                    base = v
            for nx in a.nxs:
                rowline(out, "certdp6", 6, m, nx, a.nU, False, False, False,
                        "t(L)", "committed", a.L, math.degrees(gam), False,
                        0, vals[nx], base)
            series[m] = vals
            out("")
        out("REFINEMENT DRIFT (rule 7's discriminator):")
        for m, vals in series.items():
            richardson(out, f"m={m}", vals)
        out("")
        verdict_block(out, series, a)
        return

    # --- certdp13: the residue BOUNDARY, levers a and b ON -------------
    R = RULERS["certdp13"]
    out(f"PINNED RULER, at nx = {NX_REF} (rule 7).  Source: {R['src']}.")
    out("  THIS RULER IS STRUCTURAL, NOT DIGIT-FOR-DIGIT, and that is stated")
    out("  rather than hidden: certdp2_residue_d13.txt prints no per-arity")
    out("  value, only the residue set and m1.  The committed content is")
    out("  'at d = 13, L_min = 2.00, both far caps, levers a and b ON, the")
    out("  residue is exactly [14,18] and m1 = 19'.  So the ruler is: at")
    out(f"  nx = {NX_REF}, m = 18 must NOT clear and m = 19 must clear.")
    out("  A structural reproduction is WEAKER than a numeric one -- it can")
    out("  be satisfied by a wrong value on the right side of 1.0.")

    def q(m, nx):
        r = C2.row(13, m, a.L, False, gamma=gam, t=hole, mode="cert",
                   obtuse="true", nx=nx, nU=a.nU, lever_a=True, lever_b=True)
        return (r["z"] - r["slop_cert"]) / T
    v18, v19 = q(18, NX_REF), q(19, NX_REF)
    ok = (not clears(v18)) and clears(v19)
    out(f"    m = 18: {v18:.6f} -> "
        f"{'CLEARS' if clears(v18) else 'does not clear'} (required: does "
        f"not clear)")
    out(f"    m = 19: {v19:.6f} -> "
        f"{'CLEARS' if clears(v19) else 'does not clear'} (required: clears)")
    if not ok:
        ruler_fail(out, "the d = 13 residue boundary [14,18] / m1 = 19",
                   f"m18={v18:.6f}, m19={v19:.6f}", "18 fails, 19 clears",
                   R["src"], "structural")
    out("  RULER: MATCH (the boundary reproduces).")
    out("")
    out("THE ABLATION.")
    out("")
    series = {}
    for m in a.ms:
        vals, base = {}, None
        for nx in a.nxs:
            v = q(m, nx)
            vals[nx] = v
            if nx == NX_REF:
                base = v
        for nx in a.nxs:
            rowline(out, "certdp13", 13, m, nx, a.nU, False, False, True,
                    "t(L)", "true", a.L, math.degrees(gam), True, 0,
                    vals[nx], base)
        series[m] = vals
        out("")
    out("REFINEMENT DRIFT (rule 7's discriminator):")
    for m, vals in series.items():
        richardson(out, f"m={m}", vals)
    out("")
    out("THE BOUNDARY AT EVERY nx -- the question this shard exists for:")
    for nx in a.nxs:
        res = [m for m in a.ms if not clears(series[m][nx])]
        out(f"    nx = {nx:<5}: arities in {a.ms} that do NOT clear: "
            f"{res if res else 'none'}")
    out("    (the committed residue at nx = 1200 is [14,18]; a DIFFERENT set")
    out("     at 600 or 2400 is the finding this band was built to look for)")
    out("")
    verdict_block(out, series, a)


def verdict_block(out, series, a):
    """THE BAND'S OWN VERDICT.  Does any cell that CLEARS at nx = 1200 stop
    clearing at 600 or 2400, and does any cell that does NOT clear at 1200
    start?"""
    out("=" * 78)
    out("THE VERDICT THIS SHARD EXISTS TO GIVE")
    out("=" * 78)
    out("  In words: does any cell's CLEARS/DOES-NOT-CLEAR reading change")
    out("  when nx alone moves?  A change is the finding; no change bounds")
    out("  the exposure (rule 10: the ablation asks how much it would matter")
    out("  if the held setting were wrong, and that question is answerable).")
    flips, worst = [], 0.0
    for key, vals in series.items():
        if NX_REF not in vals:
            continue
        ref = clears(vals[NX_REF])
        for nx, v in vals.items():
            if nx != NX_REF:
                worst = max(worst, abs(v - vals[NX_REF]))
                if clears(v) != ref:
                    flips.append((key, nx, vals[NX_REF], v))
    if flips:
        out(f"  *** {len(flips)} READING(S) CHANGE WITH nx ALONE ***")
        for key, nx, vref, v in flips:
            out(f"      {key}: nx={NX_REF} -> {vref:.6f} "
                f"({'CLEARS' if clears(vref) else 'does not clear'});  "
                f"nx={nx} -> {v:.6f} "
                f"({'CLEARS' if clears(v) else 'does not clear'})")
        out("      A cell whose reading depends on the angular grid is not")
        out("      closed by the grid the family happened to hold.")
    else:
        out(f"  NO reading changes.  Every cell in this shard reads the same")
        out(f"  side of 1.0 at nx in {list(a.nxs)} as it does at nx = "
            f"{NX_REF}.")
    out(f"  LARGEST MOVEMENT of (Z*-slop)/T under an nx change in this "
        f"shard: {worst:.6f}")
    out("  RULE 20: this is a statement about the cells THIS shard ran, at")
    out("  the settings printed above.  It is not a statement about the")
    out("  family, and it is not a statement about cells nobody ran.")
    out("")
    out("DONE -- soakstock17_nxdrive terminal marker.")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cell", required=True,
                   choices=["leverc7", "d6corner", "fw8", "fw12", "fw13",
                            "fw20", "fw29", "sand", "certdp6", "certdp13"])
    p.add_argument("--d", type=int, required=True)
    p.add_argument("--ms", default="", help="comma-separated arities")
    p.add_argument("--nU", type=int, required=True)
    p.add_argument("--L", type=float, default=2.00)
    p.add_argument("--nxs", default="600,1200,2400")
    p.add_argument("--levs", default="0,1", help="lever b settings")
    p.add_argument("--fws", default="1", help="FW clause settings")
    p.add_argument("--niv", type=int, default=3, help="sand: intervals")
    p.add_argument("--tag", required=True)
    a = p.parse_args()
    a.nxs = tuple(int(x) for x in a.nxs.split(","))
    a.ms = [int(x) for x in a.ms.split(",") if x] or []
    a.levs = [int(x) for x in a.levs.split(",")]
    a.fws = [int(x) for x in a.fws.split(",")]

    path = os.path.join(HERE, f"soakstock17_nx_{a.tag}.txt")
    out, fh = mkout(path)
    mods = set()

    # header is written last for the hash, so buffer the run and prepend?
    # No: the hash is over FILES ON DISK, which are fixed for the whole run,
    # so it can be computed up front once the module set is known.  The set
    # is known from the cell, so it is stated here explicitly.
    if a.cell in ("leverc7", "d6corner", "fw8", "fw12", "fw13", "fw20",
                  "fw29"):
        mods = {"mcfloor1e_dp_v2.py"}
    elif a.cell == "sand":
        mods = {"certdp2_certdp.py", "msandwich1_dp.py"}
    else:
        mods = {"certdp2_certdp.py"}

    out(f"### soakstock17_nxdrive  DRIVER CONTENT-HASH {content_hash(mods)}"
        f"  (sha256[:16] over soakstock17_nxdrive.py plus "
        f"{', '.join(sorted(mods))}, the project-local modules this shard "
        f"loads)")
    out("### NOT AN ENGINE: no bound is built here.  Every number is the "
        "imported engine's own certified DP optimum and its own certified "
        "slop.  The engines are READ-ONLY and BYTE-IDENTICAL (rule 2).")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- "
        "lifecycle class: generated.")
    out("### No wall-clock or environment datum appears in this file "
        "(rule 5); the content hash is deterministic provenance.")
    out("### BAND NX -- the `nx` ablation, run from OUTSIDE every lane that "
        "held nx = 1200.  Rule 19's held-parameter clause.")
    out("### THE CAVEAT THAT BINDS EVERY FW-ON COLUMN: Theorem FW's audit is "
        "lane fwread1's and its verdict binds every 'clause ON' column.  The "
        "clause-OFF columns are unaffected either way.")
    out("=" * 78)
    out(f"CELL {a.cell}   tag {a.tag}")
    out("=" * 78)

    if a.cell == "sand":
        run_sand(a, out, mods)
    elif a.cell in ("certdp6", "certdp13"):
        run_certdp(a, out, mods)
    else:
        run_mcfloor(a, out, mods)
    fh.close()


if __name__ == "__main__":
    main()
