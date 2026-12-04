#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""soakstock21_nx56drive.py -- BANDS NX5 and NX6: the JOINT (nx, nU)
refinement at the `d = 5` corner and inside the two `d = 6` gamma windows,
run from OUTSIDE every lane that held `nx = 1200, nU = 2400`.

NOT AN ENGINE.  A thin DRIVER over ONE READ-ONLY, FROZEN engine imported
byte-identical and neither edited nor copied (rule 2):
`chain/mcfloor1e_dp_v2.py`.  It also imports `chain/soakstock17_nxdrive.py`
and `chain/soakstock20_nx3drive.py` READ-ONLY, for their verdict routine
`clears`, their orientation gate, their row printer and their arbitrary-chain
Richardson printer, so that these bands make THE SAME COMPARISON bands NX and
NX3 made rather than a re-implementation of it.  IT BUILDS NO BOUND: every
number printed is the engine's own certified DP optimum `Z*_lo` minus the
engine's own `slop_cert`, divided by `T(d)`.  Registered at
`chain/registry.d/wave-stk21--soakstock21.md` before the first line of code
(rule 12).

WHY THIS FILE EXISTS RATHER THAN A FLAG ON `soakstock20_nx3drive.py`, WHICH
IS THE DRIVER THE BRIEF NAMED.  Two settings these bands must reach are not
reachable there without editing it, and editing another lane's committed file
is refused by workspace rules 1-3:

  (a) ITS RULER ANCHOR IS THE MODULE CONSTANT `NU_ANCHOR = 9600` and its
      `RULERS` table is a two-entry literal covering `d = 6`'s corner and the
      `d = 7` LEVERC7 cell.  Band NX5's committed number lives at
      `nU = 2400` (band W2 held `nx = 1200, nU = 2400`), and band NX6's lives
      at `nU = 2400` too.  There is no `--nU-anchor` flag and no `d = 5`
      entry.
  (b) IT HAS NO GAMMA FLAG.  `soakstock20_nx3drive.main` reads
      `gam = E.GAMMA_STRUCT` unconditionally, so every row it can emit is at
      `arccos(3/4)`.  Band NX6's whole question is what happens at
      `gamma in {42, 43, 44, 45, 46}` degrees.

Its output path `soakstock20_nx3_<tag>.txt` is a third reason (workspace
rule 3), and it is the least of the three.

THE TWO QUESTIONS, IN WORDS.

  BAND NX5.  Band W2 (`chain/soakbank16_agg_stk15_W2.txt`) certified the
  `d = 5` FW frontier across gamma at `nx = 1200, nU = 2400`, and at the
  corner `gamma = arccos(3/4) = 41.4096 deg` -- which that band prints as
  `41.41` -- NO arity in `[6, 12]` clears at `L_min = 2.00`: `m = 12` reads
  `0.9971` and is 29 parts in ten thousand short, `m = 6` reads `0.9286`.
  Does the joint refinement of the two grids carry any of them across 1.0?

  BAND NX6.  Band W1b (`chain/soakstock14_fw_S15_W1b_g<gamma>.txt`) leaves
  two windows open at `d = 6, L_min = 2.00`: `m = 7` clears first at
  `47 deg` and `m = 8` first at `45 deg`, so `[41.41, 47)` and `[41.41, 45)`
  carry no certificate on that band's 1-degree grid at that grid pair.  Does
  any gamma inside those windows clear at a finer `(nx, nU)`, narrowing them?

THE VERDICT'S DIRECTION, WHICH IS ONE-SIDED.  `Z*_lo - slop_cert` is a
CERTIFIED LOWER BOUND on the true infimum at whatever grid it was computed
on.  A cell that CLEARS at any grid is certified and closes that window; a
cell that does NOT clear is the ABSENCE OF A CERTIFICATE at that grid, and is
never a claim that the cell is inhabited or that the obligation fails there
(rule 20).

RULE 19(a): every setting this driver does not vary is printed in the header
AND repeated in every row it emits.

RULE 19's HELD-PARAMETER CLAUSE, POINTED AT THIS DRIVER'S OWN BLIND SPOTS.
Held at every row of both bands and therefore invisible in every column of
them: `L_min = 2.00`, hole `t(L_min)` passed EXPLICITLY and never by the
`t = None` sentinel (rule 11), `obtuse = 'true'`, `mode = 'cert'`, slop lever
a OFF (the engine exposes no flag for it -- soakstock15 sec 9.2),
`fw_nsub = 64`, one species (`k = 0`), and the FW clause ON.  Band NX5 holds
`gamma = arccos(3/4)` as well; band NX6 is precisely the cross-lane run that
varies THAT setting from outside, which is the only kind of check that can
see it.
"""

import argparse
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import soakstock17_nxdrive as NXD       # READ-ONLY: clears, gate, rowline
import soakstock20_nx3drive as NX3      # READ-ONLY: richardson_chain

NX_ANCHOR = 1200        # the nx every published DP family held
NU_ANCHOR = 2400        # the nU bands W2 and W1b held

# ------------------------------------------------------------------ rulers
#
# PINNED TO THE SETTINGS THAT PRODUCED THE COMMITTED NUMBER (rule 19), NOT TO
# THE ROW'S OWN.  Every entry below is at nx = 1200, nU = 2400, L_min = 2.00,
# hole t(L_min), obtuse 'true', mode 'cert', lever a OFF, fw_nsub = 64, FW
# clause ON.  Keys are (far_cap, lever_b); values are the committed 4-decimal
# readings of (Z*_lo - slop_cert)/T(d).
#
# R-W2 (band NX5).  chain/soakbank16_agg_stk15_W2.txt, the block headed
#   "THE FRONTIER AT d = 5.", column "value at corner", rows with
#   `hole = t(L_min)` and `L_min = 2.00`; the far-cap-none rows are L36-L49
#   and the far-cap-sqrt2 rows L78-L91, and they are BYTE-IDENTICAL at every
#   arity, which is why both are pinned: it costs nothing, leaves no column
#   of a shard unrulered, and makes the far cap a setting this driver can be
#   WRONG about.
#   RULE 19's CITATION CLAUSE, DISCHARGED BY A STATED GREP:
#     grep -n 'value at corner' chain/soakbank16_agg_stk15_W2.txt   -> L35
#     grep -n '^   t(L_min)   none   2.00' chain/soakbank16_agg_stk15_W2.txt
#   -- the symbol in the sentence here is "(Z*_lo - slop_cert)/T", and that
#   file states it in its own words on L29-L31: "the certified DP optimum
#   Z*_lo MINUS its certified slop, divided by T(d), IS GREATER THAN OR EQUAL
#   TO 1".
#   RULE 19's QUANTIFIER CLAUSE.  "value at corner" is NOT a max or a min: it
#   is the value at the SMALLEST gamma of that band's sweep.  The RANGE lives
#   in the file's own held-settings block (L21-L26): d = 5, nx = 1200,
#   nU = 2400, fw_nsub = 64, obtuse 'true', lever a OFF, k = 0, and a
#   1-degree gamma grid starting at 41.41 deg.  The "corner" gamma is
#   arccos(3/4) = 41.4096 deg -- the STRUCTURAL corner, printed rounded --
#   and it is ONE-SIDED: a DP row at gamma bounds every cell separated by AT
#   LEAST gamma (grind741 sec 1.1).
#
# R-W1b (band NX6).  chain/soakstock14_fw_S15_W1b_g<gggg>.txt, the block
#   "--- hole t(L_min);  far cap none;  L_min = 2.00 ---" at L45 of each
#   file, whose m = 7 row is L47 and m = 8 row is L48, columns "C1 b0" and
#   "C1 b1" (the third and fifth fields).  The far-cap-sqrt2 block of the
#   same file carries byte-identical numbers at L_min = 2.00 and is pinned
#   too.  Each file's sweep header (L34) reads
#   "== THE SWEEP: d = 6, gamma = <g> deg ==", which is the RANGE clause: one
#   gamma per file, one cell per line, not a max over anything.
RULERS_NX5 = {                   # (m) -> {(cap, lever_b): committed value}
    6:  {(0, 0): 0.9273, (0, 1): 0.9286, (1, 0): 0.9273, (1, 1): 0.9286},
    7:  {(0, 0): 0.9420, (0, 1): 0.9431, (1, 0): 0.9420, (1, 1): 0.9431},
    8:  {(0, 0): 0.9547, (0, 1): 0.9558, (1, 0): 0.9547, (1, 1): 0.9558},
    9:  {(0, 0): 0.9665, (0, 1): 0.9675, (1, 0): 0.9665, (1, 1): 0.9675},
    10: {(0, 0): 0.9774, (0, 1): 0.9783, (1, 0): 0.9774, (1, 1): 0.9783},
    11: {(0, 0): 0.9873, (0, 1): 0.9882, (1, 0): 0.9873, (1, 1): 0.9882},
    12: {(0, 0): 0.9963, (0, 1): 0.9971, (1, 0): 0.9963, (1, 1): 0.9971},
}
# (m, gamma_deg) -> {(cap, lever_b): committed value}; source file per key.
RULERS_NX6 = {
    (7, 42.0): {(0, 0): 0.9643, (0, 1): 0.9668, (1, 0): 0.9643, (1, 1): 0.9668},
    (7, 43.0): {(0, 0): 0.9712, (0, 1): 0.9736, (1, 0): 0.9712, (1, 1): 0.9736},
    (7, 44.0): {(0, 0): 0.9781, (0, 1): 0.9805, (1, 0): 0.9781, (1, 1): 0.9805},
    (7, 45.0): {(0, 0): 0.9852, (0, 1): 0.9876, (1, 0): 0.9852, (1, 1): 0.9876},
    (7, 46.0): {(0, 0): 0.9922, (0, 1): 0.9946, (1, 0): 0.9922, (1, 1): 0.9946},
    (8, 42.0): {(0, 0): 0.9803, (0, 1): 0.9825, (1, 0): 0.9803, (1, 1): 0.9825},
    (8, 43.0): {(0, 0): 0.9872, (0, 1): 0.9894, (1, 0): 0.9872, (1, 1): 0.9894},
    (8, 44.0): {(0, 0): 0.9955, (0, 1): 0.9977, (1, 0): 0.9955, (1, 1): 0.9977},
}
# The committed frontier these windows come from, quoted so that a reader of
# one shard does not have to open the aggregate: band W1b's smallest SWEPT
# gamma at which the cell clears, at nx = 1200, nU = 2400, L_min = 2.00
# (chain/soakbank16_agg_stk15_W1b.txt L36-L41, column "gamma* (deg)").
GAMMA_STAR_W1B = {7: 47.0, 8: 45.0}

MODS = ["mcfloor1e_dp_v2.py", "soakstock17_nxdrive.py",
        "soakstock20_nx3drive.py"]


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports, computed by the driver itself at run start."""
    h = hashlib.sha256()
    for p in ["soakstock21_nx56drive.py"] + sorted(MODS):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--band", required=True, choices=["nx5", "nx6"])
    p.add_argument("--m", type=int, required=True)
    p.add_argument("--gamma", type=float, default=None,
                   help="gamma in DEGREES; omit for the structural corner "
                        "arccos(3/4), which is what band NX5 runs")
    p.add_argument("--nU", type=int, required=True)
    p.add_argument("--nxs", required=True)
    p.add_argument("--L", type=float, default=2.00)
    p.add_argument("--tag", required=True)
    a = p.parse_args()
    nxs = tuple(int(x) for x in a.nxs.split(","))
    caps, levs = (0, 1), (0, 1)

    import mcfloor1e_dp_v2 as E
    d = 5 if a.band == "nx5" else 6
    T = float(E.T_of(d))
    corner_deg = math.degrees(E.GAMMA_STRUCT)
    gam_deg = corner_deg if a.gamma is None else a.gamma
    gam = E.GAMMA_STRUCT if a.gamma is None else math.radians(a.gamma)
    hole = E.T_HOLE(a.L)

    if a.band == "nx5":
        want = RULERS_NX5.get(a.m)
        rsrc = ("chain/soakbank16_agg_stk15_W2.txt, block 'THE FRONTIER AT "
                "d = 5.', column 'value at corner', rows hole t(L_min), "
                "L_min = 2.00, far cap none (L36-L49) and far cap sqrt2 "
                "(L78-L91)")
    else:
        want = RULERS_NX6.get((a.m, gam_deg))
        rsrc = (f"chain/soakstock14_fw_S15_W1b_g"
                f"{int(round(gam_deg*100)):04d}.txt L47 (m = 7) / L48 "
                f"(m = 8) of the block at L45 "
                f"'--- hole t(L_min);  far cap none;  L_min = 2.00 ---', "
                f"columns C1 b0 and C1 b1; sweep header L34 "
                f"'== THE SWEEP: d = 6, gamma = {gam_deg:.4f} deg =='")

    path = os.path.join(HERE, f"soakstock21_nx56_{a.tag}.txt")
    out, fh = NXD.mkout(path)

    out(f"### soakstock21_nx56drive  DRIVER CONTENT-HASH {content_hash()}  "
        f"(sha256[:16] over soakstock21_nx56drive.py plus "
        f"{', '.join(sorted(MODS))}, the project-local modules this shard "
        f"loads)")
    out(f"### ENGINE-HASH mcfloor1e_dp_v2.py = {E.content_hash()}  (the "
        f"engine's own, imported READ-ONLY and BYTE-IDENTICAL, rule 2)")
    out("### NOT AN ENGINE: no bound is built here.  Every number is the "
        "imported engine's own certified DP optimum minus its own certified "
        "slop, divided by T(d).")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- "
        "lifecycle class: generated.")
    out("### No wall-clock or environment datum appears in this file "
        "(rule 5); the content hash is deterministic provenance.")
    out(f"### BAND {a.band.upper()} -- the JOINT (nx, nU) refinement past "
        f"every committed grid.")
    out("### THE CAVEAT THAT BINDS EVERY FW-ON COLUMN, AND EVERY COLUMN "
        "HERE IS FW-ON: Theorem FW's audit is lane fwread1's and its verdict "
        "binds all of them.")
    out("=" * 78)
    out(f"BAND {a.band.upper()}   tag {a.tag}   d = {d}   m = {a.m}   "
        f"gamma = {gam_deg:.4f} deg   nU = {a.nU}")
    out("=" * 78)

    if want is None:
        out("*** REFUSING: this shard's (m, gamma) has NO committed ruler "
            "entry in this driver, and a shard with no anchor is an "
            "ablation departing from nothing (rule 7).  A missing ruler is "
            "an ABSENCE and is refused, never defaulted to a number "
            "(rule 11). ***")
        fh.close()
        raise SystemExit(2)

    out(NXD.HELD_HDR)
    out(f"  engine        : mcfloor1e_dp_v2.py, imported READ-ONLY")
    out(f"  d             : {d}")
    out(f"  m             : {a.m}")
    out(f"  gamma         : {gam_deg:.4f} deg"
        + ("  = arccos(3/4), the STRUCTURAL corner"
           if a.gamma is None else
           f"  (the structural corner is {corner_deg:.4f} deg; this shard "
           f"runs ABOVE it)")
        + " -- ONE-SIDED: a DP row at gamma bounds every cell separated by "
          "AT LEAST gamma (grind741 sec 1.1)")
    out(f"  L_min         : {a.L:.2f}")
    out(f"  hole          : t(L_min) = {hole:.9f}, passed EXPLICITLY and "
        f"never by the t=None sentinel (rule 11)")
    out(f"  obtuse        : 'true' (the EXACT rho-hat = 1 branch)")
    out(f"  mode          : 'cert'")
    out(f"  lever a       : OFF at every row (the engine exposes no flag)")
    out(f"  FW clause     : ON at every row of this shard")
    out(f"  fw_nsub       : 64")
    out(f"  species k     : 0 (one species)")
    out(f"  T({d})         : {T:.9f}")
    out(f"  VARIED        : nx in {list(nxs)}; far cap in [none, sqrt2]; "
        f"lever b in [off, on]")
    out(f"  NOT VARIED WITHIN THIS SHARD, VARIED ACROSS THE BAND : nU (this "
        f"shard is at nU = {a.nU}), m, and -- band NX6 only -- gamma")
    out("")
    out("THE TESTED INEQUALITY, IN WORDS: the engine's certified lower bound")
    out("Z*_lo MINUS its own certified slop, divided by T(d), is GREATER")
    out("THAN OR EQUAL TO ONE.  A row that does not clear is NOT a claim")
    out("that the cell is inhabited -- it is the ABSENCE OF A CERTIFICATE")
    out("at that grid (rule 20).")
    if a.band == "nx6":
        out("")
        out(f"THE WINDOW THIS SHARD IS INSIDE.  Band W1b's committed "
            f"frontier at")
        out(f"nx = 1200, nU = 2400, L_min = 2.00 puts the smallest SWEPT "
            f"gamma at which")
        out(f"m = {a.m} clears at {GAMMA_STAR_W1B[a.m]:.2f} deg "
            f"(chain/soakbank16_agg_stk15_W1b.txt L36-L41, column "
            f"'gamma* (deg)'),")
        out(f"so the window [41.41, {GAMMA_STAR_W1B[a.m]:.2f}) carries no "
            f"certificate on that")
        out(f"band's 1-degree grid at that grid pair.  This shard sits at "
            f"gamma = {gam_deg:.2f} deg,")
        out(f"INSIDE that window, and asks whether a finer (nx, nU) closes "
            f"it there.")
    NXD.orientation_gate(out)

    def cellval(cap, lb, nx, nU):
        r = E.row(d, a.m, a.L, bool(cap), gamma=gam, t=hole, mode="cert",
                  obtuse="true", nx=nx, nU=nU, lever_a=False,
                  lever_b=bool(lb), fw=True, fw_nsub=64)
        return (r["z"] - r["slop_cert"]) / T

    # ---- the ruler: ANCHORED at the committed cell, not at this shard's ---
    out(f"PINNED RULER (rule 7).  Source: {rsrc}.")
    out(f"  ANCHORED at nx = {NX_ANCHOR} AND nU = {NU_ANCHOR} -- the "
        f"settings that")
    out(f"  produced the COMMITTED number, NOT this shard's own "
        f"(nU = {a.nU}).  Both")
    out(f"  bands push nU past every committed value, so a ruler keyed by "
        f"the shard's")
    out(f"  own nU would have nothing to run against; anchoring it is what "
        f"keeps it")
    out(f"  able to FAIL.  The anchor row must reproduce the committed "
        f"number to the")
    out(f"  four decimals that artifact prints.  A MISS ABORTS.")
    for (cap, lb), w in sorted(want.items()):
        got = cellval(cap, lb, NX_ANCHOR, NU_ANCHOR)
        ok = abs(round(got, 4) - w) <= 5e-5
        out(f"    m={a.m:<4} gamma={gam_deg:7.4f}  "
            f"cap={'sqrt2' if cap else 'none ':<5} FW=on  "
            f"b={'on ' if lb else 'off'}  committed {w:>10.4f}   "
            f"measured {got:>12.6f} -> {round(got, 4):>10.4f}   "
            f"{'MATCH' if ok else 'MISS'}")
        if not ok:
            out("")
            out("*** PINNED RULER MISS -- ABORTING (rule 7). ***")
            out(f"    quantity : (Z*_lo - slop_cert)/T at d = {d}, "
                f"m = {a.m}, gamma = {gam_deg:.4f} deg, "
                f"cap {'sqrt2' if cap else 'none'}, FW on, "
                f"b {'on' if lb else 'off'}")
            out(f"    committed: {w}   from {rsrc}")
            out(f"    measured : {round(got, 4)}   at nx = {NX_ANCHOR}, "
                f"nU = {NU_ANCHOR}")
            out(f"    tolerance: 5e-05 on the 4th decimal")
            out("    A driver whose anchor row does not reproduce the")
            out("    committed number is not measuring the committed "
                "object, so no")
            out("    ablation column below it would mean anything.")
            fh.close()
            raise SystemExit(2)
    out(f"  RULER: {len(want)} of {len(want)} MATCH.")
    out(f"  SCOPE OF THAT VERDICT (rule 19's scope-reporting clause): it "
        f"ranged over")
    out(f"  d = {d}, m = {a.m} ONLY, gamma = {gam_deg:.4f} deg ONLY, far cap "
        f"in [none, sqrt2],")
    out(f"  lever b in [off, on], FW ON only, L_min = {a.L:.2f}, hole "
        f"t(L_min), nx = {NX_ANCHOR},")
    out(f"  nU = {NU_ANCHOR} -- {len(want)} rows.")
    out(f"  IT DID NOT RANGE OVER: the FW-clause-OFF columns (this shard "
        f"runs FW ON")
    out(f"  only), nor any nx but {NX_ANCHOR}, nor any nU but {NU_ANCHOR}, "
        f"nor any other")
    out(f"  arity, nor any other gamma.  Those are exactly the axes the "
        f"ablation below")
    out(f"  moves, which is why the ruler can fail: it is a fixed point the "
        f"ablation")
    out(f"  departs FROM, not a restatement of it.")
    out("")

    # ---- the ablation -------------------------------------------------
    out(f"THE ABLATION.  nx varied over {list(nxs)} at nU = {a.nU}; every "
        f"setting in the")
    out(f"header above held.  The cost column is measured against "
        f"nx = {NX_ANCHOR} AT THIS")
    out(f"SHARD'S OWN nU (rule 13: a reduction's cost is printed beside the "
        f"reduced")
    out(f"quantity, at every configuration reported).")
    out("")
    series = {}
    for cap in caps:
        for lb in levs:
            vals, base = {}, None
            for nx in nxs:
                vals[nx] = cellval(cap, lb, nx, a.nU)
            base = vals.get(NX_ANCHOR)
            for nx in nxs:
                NXD.rowline(out, a.band, d, a.m, nx, a.nU, bool(cap), 1, lb,
                            "t(L)", "true", a.L, gam_deg, False, 64,
                            vals[nx], base)
            series[(cap, lb)] = vals
            out("")

    out("REFINEMENT DRIFT (rule 7's discriminator).  A scheme still moving "
        "under its")
    out("own refinement has not arrived, so a value here is a FLOOR on what "
        "a finer")
    out("grid would give, never a converged one.")
    for (cap, lb), vals in sorted(series.items()):
        NX3.richardson_chain(
            out, f"m={a.m} gamma={gam_deg:.2f} "
                 f"cap={'sqrt2' if cap else 'none'} FW=on "
                 f"b={'on' if lb else 'off'}", vals, nxs)
    out("")

    # ---- the verdict ---------------------------------------------------
    out("=" * 78)
    out("THE VERDICT THIS SHARD EXISTS TO GIVE")
    out("=" * 78)
    out(f"  In words: at nU = {a.nU}, does (Z*_lo - slop_cert)/T reach 1.0 "
        f"at any nx")
    out(f"  on this grid, for d = {d}, m = {a.m}, gamma = {gam_deg:.4f} deg?")
    anyclear, flips, worst = [], [], 0.0
    for (cap, lb), vals in sorted(series.items()):
        lab = (f"m={a.m} gamma={gam_deg:.2f} "
               f"cap={'sqrt2' if cap else 'none'} FW=on "
               f"b={'on' if lb else 'off'}")
        for nx, v in sorted(vals.items()):
            if NXD.clears(v):
                anyclear.append((lab, nx, v))
        if NX_ANCHOR in vals:
            ref = NXD.clears(vals[NX_ANCHOR])
            for nx, v in vals.items():
                if nx != NX_ANCHOR:
                    worst = max(worst, abs(v - vals[NX_ANCHOR]))
                    if NXD.clears(v) != ref:
                        flips.append((lab, nx, vals[NX_ANCHOR], v))
    if anyclear:
        out(f"  *** {len(anyclear)} ROW(S) CLEAR AT THIS nU ***")
        for lab, nx, v in anyclear:
            out(f"      {lab}  at nx = {nx}:  {v:.6f} >= 1.0  CLEARS")
        out("      A cell that clears is CERTIFIED at that grid: the bound "
            "is a")
        out("      lower bound on the true infimum at the grid it was "
            "computed on,")
        out("      so a finer grid clearing is a real closure and not an "
            "artefact")
        out("      of refinement.  Nothing about the coarser grids is "
            "invalidated:")
        out("      a coarser grid giving a weaker bound is expected "
            "behaviour.")
        if a.band == "nx6":
            out(f"      WHAT IT DOES TO THE WINDOW: band W1b's frontier put "
                f"m = {a.m}'s")
            out(f"      smallest clearing gamma at "
                f"{GAMMA_STAR_W1B[a.m]:.2f} deg at nx = 1200, nU = 2400.  "
                f"This shard")
            out(f"      clears at {gam_deg:.2f} deg, so the open window "
                f"NARROWS to [41.41, {gam_deg:.2f})")
            out(f"      AT THIS GRID PAIR.  It says nothing about any gamma "
                f"this shard did")
            out(f"      not run, and nothing about the 1-degree grid's own "
                f"gaps.")
    else:
        out(f"  NO row clears at nU = {a.nU} on this nx grid.  That is the "
            f"ABSENCE OF A")
        out("  CERTIFICATE at these grids, and it is NOT a claim that any "
            "cell is")
        out("  inhabited or that the obligation fails there (rule 20).")
        best = max((max(v.values()), k) for k, v in series.items())
        out(f"  Closest approach in this shard: {best[0]:.6f} at "
            f"cap={'sqrt2' if best[1][0] else 'none'} "
            f"b={'on' if best[1][1] else 'off'}  "
            f"(short of 1.0 by {1.0 - best[0]:.6f})")
    if flips:
        out(f"  {len(flips)} READING(S) CHANGE WITH nx ALONE at this nU:")
        for lab, nx, vref, v in flips:
            out(f"      {lab}: nx={NX_ANCHOR} -> {vref:.6f}; nx={nx} -> "
                f"{v:.6f}")
    else:
        out(f"  No reading changes with nx alone at this nU.")
    out(f"  LARGEST MOVEMENT of (Z*_lo - slop_cert)/T under an nx change in "
        f"this shard: {worst:.6f}")
    out("  RULE 20: every sentence above is about the cells THIS shard ran, "
        "at the")
    out("  settings printed on every line.  It is not a statement about the "
        "family,")
    out("  and it is not a statement about cells nobody ran.")
    out("")
    out("DONE -- soakstock21_nx56drive terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
