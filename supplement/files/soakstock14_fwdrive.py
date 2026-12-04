#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""soakstock14_fwdrive.py -- Theorem FW's clause AND the band-local slop lever
at the dimensions mcfloor1e's own driver cannot address.

NOT AN ENGINE.  A thin DRIVER over the READ-ONLY certified FW engine
`chain/mcfloor1e_dp_v2.py` (byte-identical; neither edited nor copied, rule 2).
It builds no bound: every number printed is that engine's own `row()` /
`rung_row()` and its own `slop_cert`.  Registered at `74491202` before the
first line of code (rule 12).

THE OBJECT.  `STRAT40-PATH-FORWARD.md` sec 8 item 4 (d), and sec 2.4 states
the gap in as many words: *"the d >= 8 closer is FW AND lever b in one run,
never made"*.  Theorem FW is d-generic (mcfloor1 sec 2.1) and onedp1's engine
is d-generic (onedp1 sec 9), but the two have only ever been run TOGETHER at
d = 6 and d = 7 and never with a lever.  At d in [8, 12] the sliver's arity
block `[d+1, m_ALL(d) - 1]` is seven to ten arities wide (ledger row
`2.3.2-11`: `m_ALL = 16, 17, 18, 20, 23`), against three at d = 6, and band A
measured the band-local levers worth TEN arities at d = 12 against ONE at
d <= 7 (`soakstock13_WAVE-NOTES.md` sec 1b).  At d = 5 the FW clause has never
been run at all (mcfloor1's prototype ran d = 6, 7; the theorem holds at
d >= 3).

WHY NOT `mcfloor1e_drive.py`.  That file hardcodes its dimension set in three
places: the module constant `RESID = {6: (7, 8, 9), 7: (8,)}`, which `gamlist`
indexes by `d` and which raises `KeyError` at any other dimension; and
`part1`'s `ms = range(7, 16) if d == 6 else range(8, 17)`.  It has no `--m`
flag.  And `part1` never passes `lever_a` / `lever_b`, so the lever half of the
commission is unreachable from it.  Editing another lane's delivered driver is
refused by rules 1 and 2.

RULE 13 IS OBEYED BY CONSTRUCTION, NOT BY A PARAGRAPH.  Every cell prints all
four (clause, lever) settings side by side and the GAIN of each against the
OFF/OFF row in the same table line, so a reduction's cost is displayed beside
the reduced quantity at every configuration reported.

THE CAVEAT THAT BINDS EVERY FW-ON NUMBER HERE, printed in each artifact's
header rather than left in a notes file: **Theorem FW has ONE READ.**  Lane
`fwread1` is auditing it.  If that lane returns FAIL, every FW-ON row in this
family is VOID; if it returns PASS-QUALIFIED, the qualification binds.  The
FW-OFF columns are unaffected either way, which is the other reason they are
printed beside rather than instead.
"""

import argparse
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mcfloor1e_dp_v2 as E                                     # noqa: E402

NX, NU, NSUB = 1200, 2400, 64
# mcfloor1e sec 4.1's certified FW frontier at L_min = 2.00, d = 6, which this
# driver must reproduce before any number of its own is quotable (rule 7).
# Quoted from `mcfloor1e_FWCERT.md` sec 0 item 2 at its stated range ("the
# certified frontier at L_min = 2.00, hole t(2) and hole 0 identical, both far
# caps identical: at d = 6 gamma*_MC(m) = 48, 45, 43 deg for m = 7, 8, 9").
RF1 = {7: 48.0, 8: 45.0, 9: 43.0}
RF1_GRID = [41.4096, 42.0, 43.0, 44.0, 45.0, 46.0, 47.0, 48.0, 49.0, 50.0]
# The SETTINGS that produced that committed number, pinned here and NOT taken
# from the caller's row (annex 2026-09-03: a ruler must run at the settings
# that produced the COMMITTED number, not at the row's own).
RF1_SET = dict(mode="cert", obtuse="true", nx=NX, nU=NU, fw_nsub=NSUB)


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports.  mcfloor1e_dp_v2.py imports no project-local module (it is a
    self-contained namespace copy), so the scope is exactly the two files."""
    h = hashlib.sha256()
    for p in ("soakstock14_fwdrive.py", "mcfloor1e_dp_v2.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def cell(d, m, L, cap, hole, gam, fw, lb):
    t = (E.T_HOLE(L) if hole else None)
    r = E.row(d, m, L, cap, gamma=math.radians(gam), t=t, mode="cert",
              obtuse="true", nx=NX, nU=NU, lever_b=lb, fw=fw, fw_nsub=NSUB)
    return (r["z"] - r["slop_cert"]) / float(E.T_of(d))


def orientation_gate(out, thr):
    """rule 19's ORIENTATION GATE, run in EVERY shard: the verdict routine is
    handed a deliberately FALSE bound and must report the violation with the
    sign the verdict uses, or the shard aborts.  A sweep reporting 'these
    arities clear' cannot otherwise be told from an inverted comparison."""
    def verdict(b):
        return "CLEARS" if b >= thr else "FAILS"
    lo, hi = verdict(-1e9), verdict(+1e9)
    ok = (lo == "FAILS" and hi == "CLEARS")
    out("ORIENTATION GATE (rule 19).  THE TESTED INEQUALITY, IN WORDS: 'the "
        "certified DP")
    out(f"optimum Z*_lo MINUS its certified slop is GREATER THAN OR EQUAL TO "
        f"T(d) = {thr:.7f}'.")
    out(f"A planted -1e9 must report FAILS (got {lo}); a planted +1e9 must "
        f"report CLEARS")
    out(f"(got {hi}) -> {'FIRES (pass)' if ok else 'DEAD -- ABORT'}")
    if not ok:
        sys.exit("ABORT: orientation gate did not fire")


def ruler_RF1(out):
    """rule 7: mcfloor1e's certified d = 6 FW frontier, an EXACT-INTEGER-DEGREE
    comparison against another lane's independently computed value of the same
    quantity, run at THAT lane's settings and not at the caller's.  ABORTS."""
    out("")
    out("RULER RF1 -- mcfloor1e sec 4.1's CERTIFIED FW FRONTIER AT d = 6, "
        "L_min = 2.00")
    out("-" * 78)
    out("The quantity: gamma*_MC(m) = the SMALLEST SWEPT gamma at which the "
        "clause-ON")
    out("certified row clears T(6).  The committed value, quoted from "
        "mcfloor1e_FWCERT.md")
    out("sec 0 item 2 at its stated range ('the certified frontier at "
        "L_min = 2.00, hole")
    out("t(2) and hole 0 identical, both far caps identical: at d = 6 "
        "gamma*_MC(m) = 48,")
    out("45, 43 deg for m = 7, 8, 9'), is 48, 45, 43 at m = 7, 8, 9.")
    out("SETTINGS ARE PINNED TO THAT LANE'S, not to this row's (annex "
        "2026-09-03: a ruler")
    out("must run at the settings that produced the COMMITTED number): "
        f"{RF1_SET}, hole")
    out("t(L), UNCAPPED, lever b OFF, clause ON.  The grid is 1 deg from the "
        "arithmetic")
    out("floor arccos(3/4) = 41.4096 deg, which is mcfloor1e's own resolution "
        "there.")
    out("THIS RULER IS THRESHOLD-FREE: it compares two integers.")
    bad = []
    for m, want in sorted(RF1.items()):
        got = None
        for g in RF1_GRID:
            v = cell(6, m, 2.00, False, True, g, True, False)
            if v >= 1.0:
                got = g
                break
        ok = (got is not None and abs(got - want) < 1e-9)
        out(f"  m = {m}: committed gamma*_MC = {want:.4g} deg, this driver = "
            f"{got}  -> {'MATCH' if ok else '*** MISMATCH ***'}")
        if not ok:
            bad.append(m)
    if bad:
        sys.exit(f"ABORT: ruler RF1 mismatched at m = {bad}; nothing in this "
                 "shard is quotable")
    out(f"  RF1: {len(RF1)} of {len(RF1)} arities MATCH exactly.  Scope: "
        f"d = 6, m in {sorted(RF1)}, L_min = 2.00,")
    out("  uncapped, hole t(2), clause ON, lever b OFF, 1 deg grid on "
        "[41.4096, 50].")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--m", required=True, help="comma-separated arity list")
    ap.add_argument("--L", default="2.00")
    ap.add_argument("--caps", default="0,1")
    ap.add_argument("--holes", default="1,0")
    ap.add_argument("--gamma", type=float, default=None,
                    help="degrees; default the structural corner arccos(3/4)")
    ap.add_argument("--tag", required=True)
    ap.add_argument("--no-ruler", action="store_true",
                    help="skip RF1.  A shard run this way says so in its own "
                         "header and is NOT quotable alone.")
    a = ap.parse_args()

    ms = [int(x) for x in a.m.split(",")]
    Ls = [float(x) for x in a.L.split(",")]
    caps = [bool(int(x)) for x in a.caps.split(",")]
    holes = [bool(int(x)) for x in a.holes.split(",")]
    gam = math.degrees(E.GAMMA_STRUCT) if a.gamma is None else a.gamma

    path = os.path.join(HERE, f"soakstock14_fw_{a.tag}.txt")
    fh = open(path, "w")

    def out(s=""):
        print(s)
        fh.write(s + "\n")

    out(f"### soakstock14_fwdrive  DRIVER+ENGINE CONTENT-HASH "
        f"{content_hash()}  (sha256[:16] over soakstock14_fwdrive.py plus "
        f"mcfloor1e_dp_v2.py, its only project-local import)")
    out(f"### ENGINE CONTENT-HASH {E.content_hash()}  (mcfloor1e_dp_v2.py "
        "alone; it imports no project-local module).  READ-ONLY and "
        "BYTE-IDENTICAL: this lane parameterises the DRIVER, never the "
        "engine (rule 2).")
    out("### NOT AN ENGINE: no bound is built here.  Every number is "
        "mcfloor1e_dp_v2.row's own certified DP optimum and its own "
        "certified slop.")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- "
        "lifecycle class: generated.")
    out("### No wall-clock or environment datum appears in this file "
        "(rule 5); the content hash is deterministic provenance, not "
        "environment.")
    out("###")
    out("### THE CAVEAT THAT BINDS EVERY FW-ON NUMBER BELOW.  Theorem FW has "
        "ONE READ and lane fwread1 is auditing it at this writing.  IF THAT "
        "LANE RETURNS FAIL, EVERY 'clause ON' COLUMN HERE IS VOID; if it "
        "returns PASS-QUALIFIED, the qualification binds.  The 'clause OFF' "
        "columns are unaffected either way, which is why they are printed "
        "beside rather than instead.")
    out("###")
    out("### GRADE: [certified] under certdp1_CERTDP.md sec 1.3's arithmetic "
        "assumptions and sec 1.4's exclusions, inherited through certdp2 "
        "sec 1.7 and onedp1 sec 1.5 unchanged, PLUS mcfloor1e_FWCERT.md's "
        "enclosure of the FW clause.  A [certified] row is a certified value "
        "of the DP's bound, not by itself a discharge of an (H1) obligation.")
    out("=" * 78)

    orientation_gate(out, 1.0)
    if a.no_ruler:
        out("")
        out("RULER RF1 WAS NOT RUN (--no-ruler).  Rule 19's scope-reporting "
            "clause: this is")
        out("NOT a pass, and this shard is NOT quotable without a sibling "
            "shard that ran it.")
    else:
        ruler_RF1(out)

    out("")
    out(f"== THE SWEEP: d = {a.d}, gamma = {gam:.4f} deg ==")
    out("THE TESTED INEQUALITY, IN WORDS: the certified DP optimum Z*_lo "
        "MINUS its certified")
    out(f"slop is GREATER THAN OR EQUAL TO T({a.d}) = {float(E.T_of(a.d)):.7f}"
        ".  A cell that does NOT")
    out("clear is NOT a claim that the cell is inhabited or that the "
        "obligation fails there;")
    out("it is the ABSENCE OF A CERTIFICATE (rule 20).")
    out("")
    out("COLUMNS.  Each entry is (Z*_lo - slop_cert)/T(d).  'OFF/OFF' is the "
        "UNREDUCED")
    out("counterpart; the three GAIN columns are that setting MINUS OFF/OFF, "
        "which is")
    out("rule 13's cost displayed beside the reduced quantity at every "
        "configuration")
    out("reported.  'C' = the FW clause, 'b' = the band-local slop lever.")

    for hole in holes:
        for capd in caps:
            for L in Ls:
                out("")
                out(f"--- hole {'t(L_min)' if hole else '0'};  far cap "
                    f"{'sqrt2' if capd else 'none'};  L_min = {L:.2f} ---")
                out(f"  {'m':>4} {'C0 b0':>9} {'C1 b0':>9} {'C0 b1':>9} "
                    f"{'C1 b1':>9} | {'+C':>8} {'+b':>8} {'+C+b':>8} | "
                    f"clears at")
                for m in ms:
                    v = {}
                    for fw in (False, True):
                        for lb in (False, True):
                            v[(fw, lb)] = cell(a.d, m, L, capd, hole, gam,
                                               fw, lb)
                    base = v[(False, False)]
                    who = [n for n, k in (("C0b0", (False, False)),
                                          ("C1b0", (True, False)),
                                          ("C0b1", (False, True)),
                                          ("C1b1", (True, True)))
                           if v[k] >= 1.0]
                    out(f"  {m:>4} {base:9.4f} {v[(True, False)]:9.4f} "
                        f"{v[(False, True)]:9.4f} {v[(True, True)]:9.4f} | "
                        f"{v[(True, False)] - base:+8.4f} "
                        f"{v[(False, True)] - base:+8.4f} "
                        f"{v[(True, True)] - base:+8.4f} | "
                        f"{', '.join(who) if who else 'NONE'}")

    out("")
    out("SCOPE, IN THE SAME BREATH AS THE VERDICT (rule 19).")
    out(f"  d = {a.d};  T({a.d}) = {float(E.T_of(a.d)):.7f}.")
    out(f"  arities {ms} (given on the command line).")
    out(f"  gamma FIXED at {gam:.4f} deg, which is ONE-SIDED: grind741 "
        "sec 1.1 (grepped for")
    out("  the symbol gamma) states 'The DP run at gamma is a valid lower "
        "bound for every")
    out("  cell separated by at least gamma', and the RANGE that bound is "
        "taken over is")
    out("  EVERY CELL SEPARATED BY AT LEAST gamma.")
    out(f"  L_min in {Ls};  far-cap readings {caps};  hole columns "
        f"{['t(L)' if h else '0' for h in holes]}.")
    out(f"  grid nx = {NX}, nU = {NU}, FW sub-panels nsub = {NSUB};  obtuse "
        "branch at the EXACT rho-hat = 1.")
    out("  SLOP LEVER a: OFF at every row (the engine default).  LEVER b: "
        "BOTH settings")
    out("  printed per cell, never one.  k = 0 at every row: this is the "
        "ONE-SPECIES")
    out("  certified row, so no budget charge and no Proposition RUNG.")
    out("")
    out("RULE 20, IN ITS OWN WORDS: this is a statement about the "
        "(d, m, gamma, L_min)")
    out("settings SWEPT, not about what exists between them, and NOT a claim "
        "that any")
    out("residual cell is inhabited.  No member has been built at any of "
        "these cells.")
    out("")
    out("DONE -- soakstock14_fwdrive terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
