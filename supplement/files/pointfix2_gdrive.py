#!/usr/bin/env python3
"""LANE POINTFIX2, piece (A): the (H1)/W1 DP row at the pointed cell's OWN
separation, swept on a 1 degree grid of gamma from 60 deg down to the
arithmetic floor arccos(3/4) = 41.4096 deg.

THIS IS A DRIVER AND NOT AN ENGINE.  It builds no bound.  Every number it
prints is `chain/mcfloor1e_dp_v2.py`'s own certified `Z*_lo` and its own
`slop_cert`; the driver's only arithmetic is `(Z*_lo - slop_cert)/T(d)` and
the difference columns.  The engine is imported READ-ONLY and is
byte-identical after this lane's work (rule 2).

The row assembly (`raw`, `_cellset`, `_cols`, `emit`) is a NAMESPACE COPY of
`chain/gapfill18_drive.py`'s, with exactly one change: gamma is the SWEPT
coordinate here where that lane HELD it at arccos(3/4) (rule 19's held-
parameter clause -- a setting held constant across a published family is
invisible in every column of that family, so this driver PRINTS every setting
it does not vary, in every line it emits).

WHAT A CLEARING ROW BUYS, in words (Lemma U, `chain/bridge1_BRIDGE.md` sec 5,
grepped for the symbol `gamma_min(E)`: that section's LEMMA U statement reads
"Let (E, t) be any vertex cell with theta(E) > 0, gamma_min(E) >= gamma,
L_min >= L, m claimants", the RANGE being every such cell):  a row at class
(m, gamma, L) with hole 0 and obtuse kernel value c in [1, T(d)] that
certifies Z* >= T(d) with its slop charged discharges (E-theta') at EVERY
vertex cell with theta > 0, EXACTLY m claimants, minimal pair angle at
LEAST gamma and every claimant norm at least L.  The gamma hypothesis is
ONE-SIDED, not a coordinate (`chain/grind741_GRIND741.md` sec 1.1, grepped for
the symbol `gamma`: "The DP run at `gamma` is a valid lower bound for every
cell separated by at least `gamma`", the range being every cell of the class).
The EXACT-ARITY qualification is fwread1 sec 4.3's and it binds every row
whose FW clause is ON.

Modes:
  gates   -- the orientation gate (both directions) and the two reproduction
             rulers.  ABORTS on a miss.
  front   -- the gamma frontier for one (d, m, L): the full cellset at every
             gamma of the grid, at both far caps and both nU.
  dec     -- the DECISION column alone (hole NONE, FW ON, lever b ON,
             nU = 2400) over a list of cells; the cheap foreground sweep that
             fixes gamma_1.
"""
import argparse
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mcfloor1e_dp_v2 as E                                     # noqa: E402

# ------------------------------------------------------- the HELD settings
# rule 19's held-parameter clause: every one of these is printed on every row
# this driver emits, whether or not the row varies it.
NX = 1200                       # HELD at the engine/family default
NSUB = 64                       # HELD at the engine/family default (FW sub-panels)
MODE = "cert"                   # HELD: certified rounding path, never 'plain'
LEVER_A = False                 # HELD OFF at every decision row
OBTUSE = "true"                 # HELD: the exact obtuse value c = 1 (Lemma U needs c <= T)
# ------------------------------------------------------- the VARIED settings
LEVER_B = True                  # VARIED: decision columns ON, ablation OFF
FAR_CAPS = (False, True)        # VARIED: both far-cap readings, always
HOLES = ("tL", "NONE")          # VARIED: hole NONE is Lemma U's literal hypothesis
NUS = (2400, 4800)              # VARIED: 2400 decides, 4800 beside it
GAM_FLOOR = math.degrees(E.GAMMA_STRUCT)        # 41.4096 deg = arccos(3/4)
GAMMA_GRID = [float(g) for g in range(60, 41, -1)] + [GAM_FLOOR]
LS = (2.00, 2.04, 2.10)

# the nine OPEN cells of ledger cell d5-29.w1.m4-d at d in {5, 6, 7}
CELLS = [(5, 4), (5, 5),
         (6, 4), (6, 5), (6, 6),
         (7, 4), (7, 5), (7, 6), (7, 7)]

THR = 1.0


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports.  `mcfloor1e_dp_v2.py` imports no project-local module, so the
    scope is exactly these two files."""
    h = hashlib.sha256()
    for p in ("pointfix2_gdrive.py", "mcfloor1e_dp_v2.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ the row

def raw(d, m, L, cap, hole, obtuse, fw, nU, gam_deg, la=None, lb=None,
        ker=None, tab=None):
    """The engine's own certified row.  Byte-for-byte the argument assembly of
    `chain/gapfill18_drive.py`'s `raw()` except that `gam_deg` is REQUIRED
    here (that driver defaults it to arccos(3/4)).

    hole 'tL'   -> `row()` with t passed EXPLICITLY.
    hole 'NONE' -> `dp()` with t=None, the ONLY entry point to that object.
    `t = 0.0` is a THIRD object (a hole clause at theta_0 = 90 deg) and is
    passed nowhere in this lane (rule 11: absence is None, never a number)."""
    gam = math.radians(gam_deg)
    la = LEVER_A if la is None else la
    lb = LEVER_B if lb is None else lb
    ker = E.Kernel(d, L, cap, obtuse) if ker is None else ker
    tab = E.tabof(d) if tab is None else tab
    kw = dict(mode=MODE, nx=NX, nU=nU, lever_a=la, lever_b=lb,
              fw=fw, fw_nsub=NSUB)
    if hole == "tL":
        r = E.row(d, m, L, cap, gamma=gam, t=E.T_HOLE(L), obtuse=obtuse,
                  ker=ker, **kw)
    elif hole == "NONE":
        r = E.dp(d, m, gam, None, ker, tab, **kw)
        r.update(d=d, m=m, L=L, capped=cap, gamma=gam, t=None, obtuse=obtuse)
    else:
        raise ValueError("hole must be 'tL' or 'NONE' -- never a number")
    r["margin"] = (r["z"] - r["slop_cert"]) / float(E.T_of(d))
    return r


def val(*a, **k):
    return raw(*a, **k)["margin"]


def verdict(v, thr=THR):
    """THE tested inequality, and the ONLY place the comparison is made.
    IN WORDS: the certified DP optimum Z*_lo MINUS its certified slop,
    divided by T(d), IS GREATER THAN OR EQUAL TO 1."""
    return v >= thr


# ------------------------------------------------------------ rule-19 gates

def orientation_gate(out):
    """rule 19's ORIENTATION GATE.  The verdict routine is handed a
    deliberately FALSE bound in BOTH directions and must report the violation
    with the sign the verdict uses, or this run ABORTS."""
    out("")
    out("ORIENTATION GATE (rule 19), run before any decision row.")
    out("-" * 78)
    out("THE TESTED INEQUALITY, IN WORDS: the certified DP optimum Z*_lo MINUS")
    out("its certified slop, divided by T(d), IS GREATER THAN OR EQUAL TO 1.")
    lo, hi = verdict(-1e9), verdict(+1e9)
    out(f"  planted FALSE bound -1e9 must report FAILS  -> got "
        f"{'CLEARS' if lo else 'FAILS'}")
    out(f"  planted TRUE  bound +1e9 must report CLEARS -> got "
        f"{'CLEARS' if hi else 'FAILS'}")
    out("  planted FALSE bound  1 - 1e-9 must report FAILS  -> got "
        f"{'CLEARS' if verdict(1.0 - 1e-9) else 'FAILS'}")
    out("  planted TRUE  bound  1 + 1e-9 must report CLEARS -> got "
        f"{'CLEARS' if verdict(1.0 + 1e-9) else 'FAILS'}")
    ok = (not lo) and hi and (not verdict(1.0 - 1e-9)) and verdict(1.0 + 1e-9)
    out(f"  gate: {'FIRES (pass)' if ok else 'DEAD'}")
    if not ok:
        out("ABORT: the verdict routine did not detect the planted violation "
            "with the sign the verdict uses.")
        raise SystemExit("orientation gate DEAD -- aborting")


def _parse_gapfill_rows(d):
    """Every @ROW record of chain/gapfill18_G23_d<dd>.txt, keyed
    (m, L, cap, nU).  Columns, from that driver's own `emit()`:
    @ROW band d m L cap nU t0 t1 n0 n1 gC gH gb z/T slop/T ex fw_floormax
    fw_conflict who -- so the tab-split fields are f[0]='@ROW', f[1]=band, f[2]=d, f[3]=m,
    f[4]=L, f[5]=cap, f[6]=nU, f[7]=t0, f[8]=t1, f[9]=n0, f[10]=n1, f[14]=z/T,
    f[15]=slop/T."""
    p = os.path.join(HERE, "gapfill18_G23_d%02d.txt" % d)
    o = {}
    with open(p) as fh:
        for ln in fh:
            if not ln.startswith("@ROW\t"):
                continue
            f = ln.rstrip("\n").split("\t")
            o[(int(f[3]), float(f[4]), int(f[5]), int(f[6]))] = f
    return o


def ruler_R1(out):
    """RULER R1 (rule 7, a reproduction ruler at a DIFFERENT lane's committed
    numbers).  At gamma = arccos(3/4) this driver's row assembly must
    reproduce chain/gapfill18_G23_d0{5,6,7}.txt's @ROW records DIGIT FOR
    DIGIT, at every column of `emit()`, for the nine cells of this lane.
    SCOPE (rule 19's scope clause): d in {5, 6, 7}; m as CELLS lists per d;
    L in {2.00, 2.04, 2.10}; both far caps; nU in {2400, 4800}; the six
    printed margin columns t0/t1/n0/n1 and z/T, slop/T at 6 decimals, which
    is the precision the reference file carries.  ABORTS on any miss."""
    out("")
    out("RULER R1 (rule 7): reproduce gapfill18's band-G23 @ROW records at")
    out("gamma = arccos(3/4), digit for digit, in the columns named below.")
    out("-" * 78)
    out("SCOPE: d in {5,6,7}; m per cell list; L in {2.00,2.04,2.10}; both far")
    out("caps; nU in {2400,4800}.  COLUMNS COMPARED: t0 (hole t(L), FW off),")
    out("t1 (hole t(L), FW on), n0 (hole NONE, FW off), n1 (hole NONE, FW on),")
    out("z/T and slop/T -- all at the reference file's own 6 decimals.")
    ref = {5: _parse_gapfill_rows(5), 6: _parse_gapfill_rows(6),
           7: _parse_gapfill_rows(7)}
    nchk = nmiss = nabsent = 0
    for (d, m) in CELLS:
        tab = E.tabof(d)
        for L in LS:
            for cap in FAR_CAPS:
                for nU in NUS:
                    key = (m, L, int(cap), nU)
                    if key not in ref[d]:
                        nabsent += 1
                        out(f"  d={d} m={m} L={L:.2f} cap={int(cap)} nU={nU}"
                            f"   NOT IN THE REFERENCE FILE -- not a miss, and"
                            f" not a pass either")
                        continue
                    f = ref[d][key]
                    ker = E.Kernel(d, L, cap, OBTUSE)
                    o = _cellset(d, m, L, cap, nU, ker=ker, tab=tab)
                    got = (o[("tL", False)]["margin"], o[("tL", True)]["margin"],
                           o[("NONE", False)]["margin"], o[("NONE", True)]["margin"],
                           o[("NONE", True)]["z"] / float(E.T_of(d)),
                           o[("NONE", True)]["slop_cert"] / float(E.T_of(d)))
                    want = tuple(float(f[i]) for i in (7, 8, 9, 10, 14, 15))
                    bad = [i for i in range(6)
                           if ("%.6f" % got[i]) != ("%.6f" % want[i])]
                    nchk += 1
                    if bad:
                        nmiss += 1
                        out(f"  MISS d={d} m={m} L={L:.2f} cap={int(cap)} "
                            f"nU={nU} columns {bad}")
                        out(f"       got  {['%.6f' % g for g in got]}")
                        out(f"       want {['%.6f' % w for w in want]}")
    out(f"  cells compared {nchk}, MISSES {nmiss}, absent from the reference "
        f"{nabsent}")
    if nmiss:
        raise SystemExit("RULER R1 MISSED -- aborting")
    if nchk == 0:
        raise SystemExit("RULER R1 compared NOTHING -- a ruler that cannot "
                         "fail is indistinguishable from one that passed "
                         "(rule 19); aborting")
    out("  R1: PASS")


def ruler_R2(out):
    """RULER R2 (rule 7, a reproduction ruler at a DIFFERENT lane's certified
    FRONTIER).  chain/mcfloor1e_FWCERT.md sec 4.1's table -- grepped for the
    symbol `gamma*_MC`, whose defining sentence there is "gamma*_MC is the
    smallest SWEPT gamma that clears", the RANGE being the 1 degree grid this
    driver also uses -- gives at d = 6, L_min = 2.00, the FW-ON certified
    frontier 48 / 45 / 43 degrees at m = 7 / 8 / 9.  This driver must
    reproduce those three INTEGERS.  SCOPE: d = 6 only, m in {7, 8, 9},
    L = 2.00, hole NONE and hole t(L) both reported, uncapped and capped both
    reported, nU = 2400, FW clause ON.  ABORTS on any miss in the column the
    reference names (that table's own reading is "the FW-ON columns are all
    four readings at once").

    THE LEVER-b SETTING IS THE REFERENCE'S, NOT THIS DRIVER'S.  R3 measured it:
    mcfloor1e sec 4.2's four certified corner values reproduce to four
    decimals at lever b OFF and are 0.0022-0.0044 BELOW this driver's decision
    column at lever b ON.  That is the held setting mcfloor1e sec 6a declared
    late, found here from OUTSIDE the family exactly as rule 19's held-
    parameter clause says it must be.  So the ruler runs at lever b OFF, and
    the lever-b-ON frontier is printed beside it as this lane's own column."""
    out("")
    out("RULER R2 (rule 7): reproduce mcfloor1e sec 4.1's certified FW frontier")
    out("at d = 6, L_min = 2.00, m in {7, 8, 9}: 48 / 45 / 43 degrees.")
    out("-" * 78)
    out("SCOPE: d = 6; m in {7,8,9}; L = 2.00; nU = 2400; FW clause ON; both")
    out("far caps and both holes printed.  gamma grid = this driver's own,")
    out("60 deg down to 41.4096 deg by 1 deg.  THE RULER COLUMN IS LEVER b OFF")
    out("(R3 measured that to be the reference's setting); the lever-b-ON")
    out("frontier is printed beside it and is NOT part of the pass criterion.")
    want = {7: 48, 8: 45, 9: 43}
    tab = E.tabof(6)
    nmiss = 0
    for m in (7, 8, 9):
        for cap in FAR_CAPS:
            ker = E.Kernel(6, 2.00, cap, OBTUSE)
            for hole in HOLES:
                gs = {}
                for lb in (False, True):
                    gstar = None
                    for g in GAMMA_GRID:              # descending
                        v = val(6, m, 2.00, cap, hole, OBTUSE, True, 2400, g,
                                ker=ker, tab=tab, lb=lb)
                        if verdict(v):
                            gstar = g
                        else:
                            break
                    gs[lb] = gstar
                ok = (gs[False] is not None
                      and abs(gs[False] - want[m]) < 1e-9)
                f = lambda x: ("%.4f" % x) if x is not None else "NONE"
                out(f"  d=6 m={m} L=2.00 cap={int(cap)} hole={hole:>4}  "
                    f"gamma*(lever b OFF) = {f(gs[False]):>8}   want {want[m]}"
                    f"   {'MATCH' if ok else 'DIFFERS'}"
                    f"   [lever b ON: {f(gs[True])}]")
                if not ok:
                    nmiss += 1
    out(f"  R2: misses {nmiss} of 12 readings (3 arities x 2 caps x 2 holes)")
    if nmiss:
        raise SystemExit("RULER R2 MISSED -- aborting")
    out("  R2: PASS")


def ruler_R3(out):
    """RULER R3: mcfloor1e sec 4.2's certified CORNER values, L_min = 2.00,
    UNCAPPED, hole t(2), gamma = 41.4096 deg, nU = 2400 -- clause OFF and
    clause FW at (6,7) 0.9027/0.9602, (6,8) 0.9184/0.9761, (6,9)
    0.9329/0.9907, (7,8) 0.9093/0.9949.  Four decimals is the precision that
    table carries.  A DIGIT ruler on the value itself, where R2 is a ruler on
    the frontier INDEX; the two can fail independently.

    AND IT IS THE RULER THAT FOUND A HELD SETTING FROM OUTSIDE ITS FAMILY.
    At lever b ON -- this driver's own decision setting, inherited from
    gapfill18 -- all eight readings DIFFER, uniformly HIGH by 0.0022-0.0044.
    At lever b OFF all eight match to four decimals.  mcfloor1e sec 6a is that
    lane's own late declaration of the lever; rule 19's held-parameter clause
    is why this driver prints BOTH columns rather than one."""
    out("")
    out("RULER R3 (rule 7): mcfloor1e sec 4.2's certified corner values.")
    out("-" * 78)
    out("SCOPE: L_min = 2.00, UNCAPPED (far cap 0), hole t(L), gamma = "
        "41.4096 deg,")
    out("nU = 2400, clause OFF and clause FW.  4 decimals, the reference's own.")
    out("BOTH lever-b columns are printed; the PASS CRITERION is the OFF one,")
    out("which is the setting mcfloor1e's table was run at (measured here).")
    want = {(6, 7): (0.9027, 0.9602), (6, 8): (0.9184, 0.9761),
            (6, 9): (0.9329, 0.9907), (7, 8): (0.9093, 0.9949)}
    nmiss = 0
    for (d, m), (woff, won) in sorted(want.items()):
        ker = E.Kernel(d, 2.00, False, OBTUSE)
        tab = E.tabof(d)
        v = {}
        for lb in (False, True):
            for fw in (False, True):
                v[(lb, fw)] = val(d, m, 2.00, False, "tL", OBTUSE, fw, 2400,
                                  GAM_FLOOR, ker=ker, tab=tab, lb=lb)
        ok = (("%.4f" % v[(False, False)]) == ("%.4f" % woff)
              and ("%.4f" % v[(False, True)]) == ("%.4f" % won))
        out(f"  ({d}, {m})  lever b OFF: clause OFF {v[(False, False)]:.4f} "
            f"(want {woff:.4f})  clause FW {v[(False, True)]:.4f} "
            f"(want {won:.4f})   {'MATCH' if ok else 'DIFFERS'}")
        out(f"           lever b  ON: clause OFF {v[(True, False)]:.4f}  "
            f"clause FW {v[(True, True)]:.4f}   [this lane's decision setting;"
            f" the lever is worth {v[(True, True)] - v[(False, True)]:+.4f} "
            f"here]")
        if not ok:
            nmiss += 1
    out(f"  R3: misses {nmiss} of 4 cells (pass criterion = the lever-b-OFF "
        f"column)")
    if nmiss:
        raise SystemExit("RULER R3 MISSED -- aborting")
    out("  R3: PASS")


# --------------------------------------------------------------- the cellset

def _cellset(d, m, L, cap, nU, gam_deg=None, obt=OBTUSE, ker=None, tab=None):
    """One line's cells: the four DECISION columns {hole} x {FW} at lever b
    ON, plus the lever-b-OFF ablation of the nC1 column (rule 13: a
    reduction's cost printed beside the reduced quantity)."""
    g = GAM_FLOOR if gam_deg is None else gam_deg
    o = {}
    for hole in HOLES:
        o[(hole, False)] = raw(d, m, L, cap, hole, obt, False, nU, g,
                               ker=ker, tab=tab)
        o[(hole, True)] = raw(d, m, L, cap, hole, obt, True, nU, g,
                              ker=ker, tab=tab)
    o["ablate_b"] = raw(d, m, L, cap, "NONE", obt, True, nU, g, lb=False,
                        ker=ker, tab=tab)
    return o


def _cols(o):
    t0 = o[("tL", False)]["margin"]
    t1 = o[("tL", True)]["margin"]
    n0 = o[("NONE", False)]["margin"]
    n1 = o[("NONE", True)]["margin"]
    r = o[("NONE", True)]
    return (t0, t1, n0, n1, t1 - t0, t1 - n1,
            n1 - o["ablate_b"]["margin"], r)


def emit(out, d, m, L, cap, nU, gam_deg, cols, TT):
    """A MACHINE-READABLE mirror of the line just printed.  Tab-separated,
    tagged @PG.  EVERY HELD SETTING IS ON THE RECORD (rule 19's held-parameter
    clause (a)): nx, fw_nsub, mode, lever_a, lever_b, obtuse."""
    t0, t1, n0, n1, gC, gH, gb, r = cols
    out("@PG\t" + "\t".join(str(v) for v in (
        "stk26_PG", d, m, "%.2f" % L, int(cap), nU, "%.4f" % gam_deg,
        "%.6f" % t0, "%.6f" % t1, "%.6f" % n0, "%.6f" % n1,
        "%.6f" % gC, "%.6f" % gH, "%.6f" % gb,
        "%.6f" % (r["z"] / TT), "%.6f" % (r["slop_cert"] / TT),
        "CLEARS" if verdict(n1) else "FAILS",
        r["fw_floormax"], r["fw_conflict"],
        NX, NSUB, MODE, int(LEVER_A), int(LEVER_B), OBTUSE)))


def header(out, what):
    out("### chain/pointfix2_gdrive.py -- LANE POINTFIX2 piece (A), wave "
        "stk26_PG.")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle "
        "class: generated.")
    out("### GENERATOR: chain/pointfix2_gdrive.py")
    out("### GENERATOR+ENGINE CONTENT-HASH (rule 15, sha256[:16] over this "
        "driver plus")
    out("###   its only project-local import chain/mcfloor1e_dp_v2.py): "
        + content_hash())
    out("### ENGINE chain/mcfloor1e_dp_v2.py is imported READ-ONLY (rule 2) "
        "and this")
    out("###   driver builds NO bound: every number is that engine's own "
        "certified")
    out("###   Z*_lo and slop_cert.")
    out("### No wall-clock or environment datum appears in this file (rule 5).")
    out("### WHAT: " + what)
    out("###")
    out("### THE HELD SETTINGS, stated because they are held (rule 19's "
        "held-parameter")
    out("### clause -- a setting held constant across a whole family is "
        "invisible in")
    out("### every column of that family, and no ruler inside the family can "
        "see it):")
    out(f"###   nx = {NX}   fw_nsub = {NSUB}   mode = {MODE!r}   "
        f"lever_a = {LEVER_A}   obtuse = {OBTUSE!r} (the exact c = 1)")
    out("###   the arity is EXACT (fwread1 sec 4.3: a row at arity m bounds a "
        "cell")
    out("###   only if that cell has EXACTLY m claimants)")
    out("### THE VARIED SETTINGS: gamma (the point of this driver), L_min, "
        "far cap,")
    out("###   hole (t(L) and NONE), the FW clause, nU, and lever b (ON with "
        "its")
    out("###   OFF ablation printed as column `gb`).")
    out("###")


def scope_block(out):
    out("SCOPE OF THIS RUN, in the same breath as its verdicts (rule 19's "
        "scope clause)")
    out("-" * 78)
    out("  gamma grid : 60, 59, ..., 42 degrees and then 41.4096 = arccos(3/4),")
    out("               the ARITHMETIC FLOOR of the class (two claimants at "
            "2*sqrt(2)")
    out("               cannot separate by less).  20 values.")
    out(f"  L_min      : {list(LS)}")
    out("  far caps   : both readings (0 = uncapped, 1 = capped)")
    out(f"  nU         : {list(NUS)}   nx = {NX} at every row")
    out("  hole       : t(L) and NONE.  Hole NONE is `dp(t=None)` and is "
        "Lemma U's")
    out("               literal hypothesis (hole 0).  `t = 0.0` is a THIRD "
        "object")
    out("               and is passed NOWHERE in this lane (rule 11).")
    out("  obtuse     : the EXACT value c = 1.  Lemma U needs c <= T(d); the")
    out("               committed c = 2^(d/2) FAILS the transfer and is never "
        "used.")
    out("  THE VERDICT COLUMN is n1: hole NONE, FW clause ON, lever b ON, "
        "nU = 2400.")
    out("  gamma_1(d, m, L) := the SMALLEST gamma of this grid at which the "
        "verdict")
    out("               column CLEARS, with every larger gamma of the grid "
        "also")
    out("               clearing.  It is a fact about THIS GRID and THIS "
        "COLUMN.")
    out("")


TERMINAL = "# TERMINAL RECORD -- pointfix2_gdrive completed normally."


def mode_gates(args, out):
    header(out, "the rule-19 gates and the three reproduction rulers")
    scope_block(out)
    orientation_gate(out)
    ruler_R3(out)
    ruler_R2(out)
    ruler_R1(out)
    out("")
    out("ALL GATES AND RULERS PASSED.")


def mode_front(args, out):
    """The full cellset at every gamma of the grid for one (d, m, L)."""
    d, m, L = args.d, args.m, args.L
    header(out, f"the gamma frontier at (d = {d}, m = {m}, L_min = {L:.2f}), "
                f"far cap {args.cap}")
    scope_block(out)
    orientation_gate(out)
    TT = float(E.T_of(d))
    tab = E.tabof(d)
    caps = FAR_CAPS if args.cap is None else (bool(args.cap),)
    for cap in caps:
        ker = E.Kernel(d, L, cap, OBTUSE)
        out("")
        out(f"--- d = {d}, m = {m}, L_min = {L:.2f}, far cap {int(cap)}, "
            f"obtuse c = 1, hole t(L) and NONE, nx = {NX} ---")
        out(f"  {'gamma':>8} {'nU':>6} {'tC0':>9} {'tC1':>9} {'nC0':>9} "
            f"{'nC1':>9} {'FWgain':>9} {'hole g':>8} {'lever b':>8} "
            f"{'verdict':>8}")
        for g in GAMMA_GRID:
            for nU in NUS:
                o = _cellset(d, m, L, cap, nU, gam_deg=g, ker=ker, tab=tab)
                c = _cols(o)
                t0, t1, n0, n1, gC, gH, gb, r = c
                out(f"  {g:8.4f} {nU:6d} {t0:9.4f} {t1:9.4f} {n0:9.4f} "
                    f"{n1:9.4f} {gC:9.4f} {gH:8.4f} {gb:8.4f} "
                    f"{'CLEARS' if verdict(n1) else 'FAILS':>8}")
                emit(out, d, m, L, cap, nU, g, c, TT)
    out("")
    out(TERMINAL)


def mode_dec(args, out):
    """The DECISION column alone -- hole NONE, FW ON, lever b ON, nU = 2400 --
    over every (cell, L, cap) named.  This is the cheap sweep that fixes
    gamma_1; the `front` mode is the full-column wave."""
    header(out, "the DECISION column (hole NONE, FW clause ON, lever b ON, "
                "nU = 2400) over the gamma grid")
    scope_block(out)
    orientation_gate(out)
    cells = CELLS if args.d is None else [(args.d, mm) for (dd, mm) in CELLS
                                          if dd == args.d]
    if args.m is not None:
        cells = [(dd, mm) for (dd, mm) in cells if mm == args.m]
    out("")
    out("  THE TESTED INEQUALITY, IN WORDS: (Z*_lo - slop_cert)/T(d) >= 1.")
    out(f"  {'d':>3} {'m':>3} {'L':>6} {'cap':>4} {'gamma_1':>9} "
        f"{'margin@g1':>10} {'margin@floor':>13} {'reading':>34}")
    for (d, m) in cells:
        TT = float(E.T_of(d))
        tab = E.tabof(d)
        for L in LS:
            for cap in FAR_CAPS:
                ker = E.Kernel(d, L, cap, OBTUSE)
                g1 = None
                v1 = None
                vals = {}
                for g in GAMMA_GRID:                  # descending
                    v = val(d, m, L, cap, "NONE", OBTUSE, True, 2400, g,
                            ker=ker, tab=tab)
                    vals[g] = v
                    out("@DEC\t" + "\t".join(str(x) for x in (
                        d, m, "%.2f" % L, int(cap), "%.4f" % g, "%.6f" % v,
                        "CLEARS" if verdict(v) else "FAILS",
                        NX, 2400, NSUB, MODE, int(LEVER_A), int(LEVER_B),
                        OBTUSE, "NONE", "FWon")))
                    if verdict(v):
                        g1 = g
                        v1 = v
                    else:
                        break
                vf = vals.get(GAM_FLOOR)
                if g1 is None:
                    reading = "FAILS AT 60 deg -- no wedge on this grid"
                elif abs(g1 - GAM_FLOOR) < 1e-9:
                    reading = "CLEARS TO THE FLOOR -- cell closed by (A)"
                else:
                    reading = "wedge [gamma_1, 60) covered; below it owed (B)"
                out(f"  {d:3d} {m:3d} {L:6.2f} {int(cap):4d} "
                    f"{('%.4f' % g1) if g1 is not None else 'NONE':>9} "
                    f"{('%.6f' % v1) if v1 is not None else '-':>10} "
                    f"{('%.6f' % vf) if vf is not None else '(not reached)':>13} "
                    f"  {reading}")
    out("")
    out(TERMINAL)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True,
                    choices=("gates", "front", "dec"))
    ap.add_argument("--d", type=int, default=None)
    ap.add_argument("--m", type=int, default=None)
    ap.add_argument("--L", type=float, default=2.00)
    ap.add_argument("--cap", type=int, default=None)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    fh = open(args.out, "w") if args.out else None

    def out(s=""):
        print(s, flush=True)
        if fh:
            fh.write(s + "\n")
            fh.flush()
    try:
        {"gates": mode_gates, "front": mode_front, "dec": mode_dec}[args.mode](
            args, out)
    finally:
        if fh:
            fh.close()


if __name__ == "__main__":
    main()
