#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""soakstock20_nx3drive.py -- BAND NX3: the (nx, nU) JOINT refinement at the
`d = 6` corner, run from OUTSIDE every lane that held nx = 1200.

NOT AN ENGINE.  A thin DRIVER over ONE READ-ONLY, FROZEN engine imported
byte-identical and neither edited nor copied (rule 2):
`chain/mcfloor1e_dp_v2.py`.  It also imports `chain/soakstock17_nxdrive.py`
READ-ONLY for its verdict routine `clears`, its orientation gate, its row
printer and its Richardson printer, so that this band's comparison is the
SAME COMPARISON band NX made rather than a re-implementation of it.
IT BUILDS NO BOUND.  Every number printed is the engine's own certified DP
optimum `Z*_lo` minus its own `slop_cert`, divided by `T(d)`.  Registered at
`chain/registry.d/wave-stk20--soakstock20.md` before the first line of code
(rule 12).

WHY THIS FILE EXISTS RATHER THAN A FLAG ON `soakstock17_nxdrive.py`.  Three
reasons, all checkable in that file:

  (a) ITS RULER IS KEYED BY THE SHARD'S OWN `nU`.  `run_mcfloor` selects
      `pins = {k[1:] for k in R["vals"] if k[0] == a.nU}` and REFUSES when
      that set is empty.  So a shard at `nU = 19200` -- a value no committed
      artifact carries -- cannot run there at all.  This band's whole point
      is to push `nU` PAST every committed value, so its ruler must be
      ANCHORED at the committed cell (`nU = 9600`, `nx = 1200`) and left
      there while the ablation moves.  That is rule 19 read literally: a
      ruler runs at the settings that produced the COMMITTED number, not at
      the row's own.
  (b) ITS OUTPUT PATH IS `soakstock17_nx_<tag>.txt`, i.e. another agent's
      namespace (workspace rule 3).
  (c) ITS RICHARDSON PRINTER IS HARD-WIRED TO `{600, 1200, 2400}` and
      returns silently on any other grid set; this band's grid is
      `{1200, 2400, 4800, 9600}`.

WHAT THE CORPUS ALREADY HAS ON THIS QUESTION, NAMED HERE RATHER THAN LEFT TO
A LATER SURVEY (rule 20's survey form).  Band NX
(`soakstock17_WAVE-NOTES.md` sec 3a.1) varied `nx` over {600, 1200, 2400} at
`nU` PINNED per cell to its committed value, and found three readings that
change with `nx` alone.  `certdp2_certdp.py`'s gate `g5` sweeps `(nx, nU)`
TOGETHER over {(600,1200), (1200,2400), (2400,4800)} at one non-decision
cell.  Neither reaches `nx > 2400` and neither reaches `nU > 9600`.  The
`d = 6` corner at `nU = 9600` is the campaign's closest MISS -- `0.9668`,
`0.9827`, `0.9973` against the 1.0 the verdict needs -- and `0.9973` is
27 parts in ten thousand short.  Band NX measured the `nx` movement at other
cells as `+0.030` then `+0.016` per doubling, first-order and still
descending.  THE QUESTION THIS BAND ASKS: does the joint refinement of the
two grids carry `m = 9` (and possibly `m = 8`, `m = 7`) across 1.0?

THE VERDICT, AND ITS DIRECTION, WHICH IS ONE-SIDED.  `Z*_lo - slop_cert` is
a CERTIFIED LOWER BOUND on the true infimum at whatever grid it was computed
on.  So a cell that CLEARS at any grid is certified and closes that window;
a cell that does NOT clear is the ABSENCE OF A CERTIFICATE at that grid, and
is never a claim that the cell is inhabited or that the obligation fails.

RULE 19(a): every setting this driver does not vary is printed in the header
AND repeated in every row it emits.
"""

import argparse
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import soakstock17_nxdrive as NXD      # READ-ONLY: clears, gate, printers

NX_REF = 1200          # the value every published DP family held
NU_ANCHOR = 9600       # the nU the d = 6 corner's committed row was run at

# ------------------------------------------------------------------ rulers
#
# Pinned to the settings that produced the COMMITTED number (rule 19), NOT to
# the shard's own.  Keys are (m, far_cap, fw, lever_b); every entry is at
# hole t(L_min), L_min = 2.00, gamma = arccos(3/4), obtuse 'true', mode
# 'cert', lever a OFF, fw_nsub = 64, nx = NX_REF, nU = NU_ANCHOR.
#
# BOTH FAR-CAP BLOCKS ARE PINNED, and the reason is worth stating: in
# `leverc7_d7.txt` the far-cap-none block (L113-L115) and the far-cap-sqrt2
# block (L119-L121) carry BYTE-IDENTICAL numbers at this cell, and the same
# is true of the d = 7 cell (L84 against L90).  Pinning both therefore costs
# nothing and leaves no column of this shard unrulered.  It also makes the
# cap a variable this driver can be WRONG about: if the engine's cap branch
# ever stops agreeing with itself at these cells, the anchor catches it.
#
# R-D6C  chain/leverc7_d7.txt L113-L115, block header
#        "== THE NEGATIVE ON RECORD: d = 6's three corner cells at
#        nU = 9600 ==", columns "m nU C0 b0 C1 b0 C0 b1 C1 b1" -- the two
#        values taken here are the far-cap-NONE pair (C0 b0, C0 b1):
#            7   9600    0.9094    0.9662    0.9100    0.9668
#            8   9600    0.9251    0.9821    0.9256    0.9827
#            9   9600    0.9393    0.9967    0.9398    0.9973
#        and L119-L121, the far-cap-sqrt2 block of the same cell, identical.
#        The columns used are C1 b0 and C1 b1 (FW clause ON).
#        RULE 19's QUANTIFIER CLAUSE: the RANGE these are taken over is not
#        in the sentence carrying them.  It is the block header plus that
#        file's settings line -- d = 6, gamma = arccos(3/4) (the DECISION
#        gamma, one-sided: the row bounds every cell separated by AT LEAST
#        gamma), L_min = 2.00, hole t(L_min), nx = 1200, nsub = 64, mode
#        'cert', obtuse 'true', lever a OFF.  The number is a single cell's
#        value, not a max or min over anything.
# R-LC7  chain/leverc7_d7.txt L84 (far cap none) / L90 (far cap sqrt2), block
#        "== LEVER (c): d = 7, m = 8 ... ==":
#            8   9600    1.0029    1.0058    1.0031    1.0069
#        the columns used being C1 b0 = 1.0058 and C1 b1 = 1.0069 (FW clause
#        ON); L90, the far-cap-sqrt2 block, is identical and is pinned too.
#        This cell is the REGRESSION against band NX, which ran it at
#        nx in {600, 1200, 2400}.
RULERS = {
    "d6corner": dict(
        src="chain/leverc7_d7.txt L113-L115, block 'THE NEGATIVE ON RECORD: "
            "d = 6's three corner cells at nU = 9600', far-cap-none columns",
        d=6, nU=NU_ANCHOR,
        vals={(7, 0, 1, 0): 0.9662, (7, 0, 1, 1): 0.9668,
              (8, 0, 1, 0): 0.9821, (8, 0, 1, 1): 0.9827,
              (9, 0, 1, 0): 0.9967, (9, 0, 1, 1): 0.9973,
              (7, 1, 1, 0): 0.9662, (7, 1, 1, 1): 0.9668,
              (8, 1, 1, 0): 0.9821, (8, 1, 1, 1): 0.9827,
              (9, 1, 1, 0): 0.9967, (9, 1, 1, 1): 0.9973}),
    "lc7": dict(
        src="chain/leverc7_d7.txt L84, block 'LEVER (c): d = 7, m = 8', "
            "far-cap-none columns at nU = 9600",
        d=7, nU=NU_ANCHOR,
        vals={(8, 0, 1, 0): 1.0058, (8, 0, 1, 1): 1.0069,
              (8, 1, 1, 0): 1.0058, (8, 1, 1, 1): 1.0069}),
}

MODS = ["mcfloor1e_dp_v2.py", "soakstock17_nxdrive.py"]


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports, computed by the engine itself at run start."""
    h = hashlib.sha256()
    for p in ["soakstock20_nx3drive.py"] + sorted(MODS):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def richardson_chain(out, label, vals, grid):
    """rule 7's refinement-drift discriminator on an ARBITRARY doubling
    chain, and rule 13's cost column read as a rate.  A scheme still moving
    under its own refinement has not arrived."""
    g = [n for n in grid if n in vals]
    if len(g) < 3:
        return
    out(f"    {label}: " + "  ".join(f"v({n})={vals[n]:.6f}" for n in g))
    deltas = [vals[g[i + 1]] - vals[g[i]] for i in range(len(g) - 1)]
    for i, dv in enumerate(deltas):
        out(f"      movement {g[i]}->{g[i+1]} = {dv:+.6f}")
    for i in range(len(deltas) - 1):
        r = (deltas[i] / deltas[i + 1]) if abs(deltas[i + 1]) > 1e-15 \
            else float("nan")
        out(f"      Richardson ratio ({g[i]}->{g[i+1]} over "
            f"{g[i+1]}->{g[i+2]}) = {r:.3f}   (near 2 = first order, "
            f"near 4 = second order)")
    out(f"      |last movement| = {abs(deltas[-1]):.6f} is what one further "
        f"halving of the step would be expected to cost; the EXTRAPOLATED "
        f"limit under a first-order model is "
        f"{vals[g[-1]] + deltas[-1]:.6f} (DIAGNOSTIC ONLY -- an "
        f"extrapolation is not a certificate and no verdict below uses it)")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cell", required=True, choices=sorted(RULERS))
    p.add_argument("--ms", default="", help="comma-separated arities")
    p.add_argument("--nU", type=int, required=True)
    p.add_argument("--L", type=float, default=2.00)
    p.add_argument("--nxs", default="1200,2400,4800,9600")
    p.add_argument("--levs", default="0,1", help="lever b settings")
    p.add_argument("--fws", default="1", help="FW clause settings")
    p.add_argument("--caps", default="0,1",
                   help="far cap: 0 = none, 1 = sqrt2")
    p.add_argument("--tag", required=True)
    a = p.parse_args()
    a.nxs = tuple(int(x) for x in a.nxs.split(","))
    a.levs = [int(x) for x in a.levs.split(",")]
    a.fws = [int(x) for x in a.fws.split(",")]
    a.caps = [int(x) for x in a.caps.split(",")]
    R = RULERS[a.cell]
    a.d = R["d"]
    a.ms = [int(x) for x in a.ms.split(",") if x] or \
        sorted({k[0] for k in R["vals"]})

    import mcfloor1e_dp_v2 as E
    T = float(E.T_of(a.d))
    gam = E.GAMMA_STRUCT
    hole = E.T_HOLE(a.L)

    path = os.path.join(HERE, f"soakstock20_nx3_{a.tag}.txt")
    out, fh = NXD.mkout(path)

    out(f"### soakstock20_nx3drive  DRIVER CONTENT-HASH {content_hash()}"
        f"  (sha256[:16] over soakstock20_nx3drive.py plus "
        f"{', '.join(sorted(MODS))}, the project-local modules this shard "
        f"loads)")
    out(f"### ENGINE-HASH mcfloor1e_dp_v2.py = {E.content_hash()}  "
        f"(the engine's own, imported READ-ONLY and BYTE-IDENTICAL, rule 2)")
    out("### NOT AN ENGINE: no bound is built here.  Every number is the "
        "imported engine's own certified DP optimum minus its own certified "
        "slop.")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- "
        "lifecycle class: generated.")
    out("### No wall-clock or environment datum appears in this file "
        "(rule 5); the content hash is deterministic provenance.")
    out("### BAND NX3 -- the JOINT (nx, nU) refinement at the d = 6 corner, "
        "past every committed grid.  Rule 19's held-parameter clause.")
    out("### THE CAVEAT THAT BINDS EVERY FW-ON COLUMN: Theorem FW's audit is "
        "lane fwread1's and its verdict binds every 'clause ON' column.  The "
        "clause-OFF columns are unaffected either way.")
    out("=" * 78)
    out(f"CELL {a.cell}   tag {a.tag}   d = {a.d}   nU = {a.nU}")
    out("=" * 78)

    out(NXD.HELD_HDR)
    out(f"  engine        : mcfloor1e_dp_v2.py, imported READ-ONLY")
    out(f"  gamma         : arccos(3/4) = {math.degrees(gam):.4f} deg -- "
        f"ONE-SIDED (the row bounds every cell separated by AT LEAST gamma)")
    out(f"  L_min         : {a.L:.2f}")
    out(f"  hole          : t(L_min) = {hole:.9f}, passed EXPLICITLY and "
        f"never by the t=None sentinel (rule 11)")
    out(f"  obtuse        : 'true' (the EXACT rho-hat = 1 branch)")
    out(f"  mode          : 'cert'")
    out(f"  lever a       : OFF at every row in this shard")
    out(f"  lever c       : LEVER (c) IS nU ITSELF in leverc7_d7.txt's own "
        f"naming -- that file's header reads 'VARIED: nU (the lever under "
        f"test)'.  This band EXTENDS that lever past its committed top "
        f"({NU_ANCHOR}) and varies nx jointly with it.")
    out(f"  fw_nsub       : 64")
    out(f"  T({a.d})         : {T:.9f}")
    out(f"  VARIED        : nx in {list(a.nxs)}; m in {a.ms}; "
        f"far cap in {['none' if c == 0 else 'sqrt2' for c in a.caps]}; "
        f"lever b in {a.levs}; FW in {a.fws}")
    out(f"  NOT VARIED WITHIN THIS SHARD, VARIED ACROSS THE BAND : nU "
        f"(this shard is at nU = {a.nU}; the band runs "
        f"nU in [9600, 19200])")
    out("")
    out("THE TESTED INEQUALITY, IN WORDS: the engine's certified lower bound")
    out("Z*_lo MINUS its own certified slop, divided by T(d), is GREATER")
    out("THAN OR EQUAL TO ONE.  A row that does not clear is NOT a claim")
    out("that the cell is inhabited -- it is the absence of a certificate")
    out("at that grid.")
    NXD.orientation_gate(out)

    def cellval(m, cap, fw, lb, nx, nU):
        r = E.row(a.d, m, a.L, bool(cap), gamma=gam, t=hole, mode="cert",
                  obtuse="true", nx=nx, nU=nU, lever_a=False,
                  lever_b=bool(lb), fw=bool(fw), fw_nsub=64)
        return (r["z"] - r["slop_cert"]) / T

    # ---- ruler first: ANCHORED at the committed cell, not at this shard's
    out(f"PINNED RULER (rule 7).  Source: {R['src']}.")
    out(f"  ANCHORED at nx = {NX_REF} AND nU = {R['nU']} -- the settings")
    out(f"  that produced the COMMITTED number, NOT this shard's own")
    out(f"  (nU = {a.nU}).  The band pushes nU past every committed value,")
    out(f"  so a ruler keyed by the shard's nU would have nothing to run")
    out(f"  against; anchoring it is what keeps it able to fail.")
    out(f"  The anchor row must reproduce the committed number to the four")
    out(f"  decimals that artifact prints.  A miss ABORTS.")
    nmiss = 0
    for (m, cap, fw, lb), want in sorted(R["vals"].items()):
        got = cellval(m, cap, fw, lb, NX_REF, R["nU"])
        ok = abs(round(got, 4) - want) <= 5e-5
        out(f"    m={m:<4} cap={'sqrt2' if cap else 'none ':<5} "
            f"FW={'on' if fw else 'off'} "
            f"b={'on' if lb else 'off'}  committed {want:>10.4f}   "
            f"measured {got:>12.6f} -> {round(got, 4):>10.4f}   "
            f"{'MATCH' if ok else 'MISS'}")
        if not ok:
            nmiss += 1
            out("")
            out("*** PINNED RULER MISS -- ABORTING (rule 7). ***")
            out(f"    quantity : (Z*-slop)/T at d = {a.d}, m = {m}, "
                f"cap {'sqrt2' if cap else 'none'}, "
                f"FW {'on' if fw else 'off'}, "
                f"b {'on' if lb else 'off'}")
            out(f"    committed: {want}   from {R['src']}")
            out(f"    measured : {round(got, 4)}   at nx = {NX_REF}, "
                f"nU = {R['nU']}")
            out(f"    tolerance: 5e-05 on the 4th decimal")
            out("    A driver whose anchor row does not reproduce the")
            out("    committed number is not measuring the committed object,")
            out("    so no ablation column below it would mean anything.")
            fh.close()
            raise SystemExit(2)
    out(f"  RULER: {len(R['vals'])} of {len(R['vals'])} MATCH.")
    out(f"  SCOPE OF THAT VERDICT (rule 19's scope-reporting clause): it")
    out(f"  ranged over d = {a.d}, m in {sorted({k[0] for k in R['vals']})},")
    out(f"  far cap in [none, sqrt2], FW ON only, lever b in [off, on],")
    out(f"  L_min = {a.L:.2f}, hole t(L_min), nx = {NX_REF}, "
        f"nU = {R['nU']} -- {len(R['vals'])} rows.")
    out(f"  IT DID NOT RANGE OVER: the FW-clause-OFF columns (no FW-off row")
    out(f"  of this shard is pinned -- the committed C0 columns exist in")
    out(f"  that artifact but this shard runs FW in {a.fws} only), nor over")
    out(f"  any nx but {NX_REF}, nor over any nU but {R['nU']}.  Those are")
    out(f"  exactly the axes the ablation below moves, which is why the")
    out(f"  ruler can fail: it is a fixed point the ablation departs FROM.")
    out("")

    # ---- the ablation ----------------------------------------------
    out(f"THE ABLATION.  nx varied over {list(a.nxs)} at nU = {a.nU}; every")
    out("setting in the header above held.  The cost column is measured")
    out(f"against nx = {NX_REF} AT THIS SHARD'S OWN nU (rule 13: a")
    out("reduction's cost is printed beside the reduced quantity).")
    out("")
    series = {}
    for m in a.ms:
        for cap in a.caps:
            for lb in a.levs:
                for fw in a.fws:
                    vals, base = {}, None
                    for nx in a.nxs:
                        v = cellval(m, cap, fw, lb, nx, a.nU)
                        vals[nx] = v
                        if nx == NX_REF:
                            base = v
                    for nx in a.nxs:
                        NXD.rowline(out, a.cell, a.d, m, nx, a.nU, bool(cap),
                                    fw, lb, "t(L)", "true", a.L,
                                    math.degrees(gam), False, 64, vals[nx],
                                    base)
                    series[(m, cap, fw, lb)] = vals
                    out("")

    out("REFINEMENT DRIFT (rule 7's discriminator):")
    for key, vals in sorted(series.items()):
        m, cap, fw, lb = key
        richardson_chain(out, f"m={m} cap={'sqrt2' if cap else 'none'} "
                              f"FW={'on' if fw else 'off'} "
                              f"b={'on' if lb else 'off'}", vals, a.nxs)
    out("")

    # ---- the verdict ------------------------------------------------
    out("=" * 78)
    out("THE VERDICT THIS SHARD EXISTS TO GIVE")
    out("=" * 78)
    out("  In words: at this shard's nU, does any cell CLEAR -- i.e. does")
    out("  (Z*_lo - slop_cert)/T reach 1.0 -- at any nx on the grid, and")
    out("  does any cell's reading change when nx alone moves?")
    anyclear, flips, worst = [], [], 0.0
    for key, vals in sorted(series.items()):
        m, cap, fw, lb = key
        lab = (f"m={m} cap={'sqrt2' if cap else 'none'} "
               f"FW={'on' if fw else 'off'} b={'on' if lb else 'off'}"
               )
        for nx, v in sorted(vals.items()):
            if NXD.clears(v):
                anyclear.append((lab, nx, v))
        if NX_REF in vals:
            ref = NXD.clears(vals[NX_REF])
            for nx, v in vals.items():
                if nx != NX_REF:
                    worst = max(worst, abs(v - vals[NX_REF]))
                    if NXD.clears(v) != ref:
                        flips.append((lab, nx, vals[NX_REF], v))
    if anyclear:
        out(f"  *** {len(anyclear)} ROW(S) CLEAR AT THIS nU ***")
        for lab, nx, v in anyclear:
            out(f"      {lab}  at nx = {nx}:  {v:.6f} >= 1.0  CLEARS")
        out("      A cell that clears is CERTIFIED at that grid: the bound")
        out("      is a lower bound on the true infimum at the grid it was")
        out("      computed on, so a finer grid clearing is a real closure.")
    else:
        out("  NO row clears at this nU on this nx grid.  That is the")
        out("  ABSENCE OF A CERTIFICATE at these grids, and it is NOT a")
        out("  claim that any cell is inhabited or that the obligation")
        out("  fails there.")
        best = max((max(v.values()), k) for k, v in series.items())
        out(f"  Closest approach in this shard: {best[0]:.6f} at "
            f"m={best[1][0]} cap={'sqrt2' if best[1][1] else 'none'} "
            f"FW={'on' if best[1][2] else 'off'} "
            f"b={'on' if best[1][3] else 'off'}  "
            f"(short of 1.0 by {1.0 - best[0]:.6f})")
    if flips:
        out(f"  {len(flips)} READING(S) CHANGE WITH nx ALONE at this nU:")
        for lab, nx, vref, v in flips:
            out(f"      {lab}: nx={NX_REF} -> {vref:.6f}; nx={nx} -> "
                f"{v:.6f}")
    else:
        out(f"  No reading changes with nx alone at this nU (every cell")
        out(f"  reads the same side of 1.0 at every nx in {list(a.nxs)}).")
    out(f"  LARGEST MOVEMENT of (Z*-slop)/T under an nx change in this "
        f"shard: {worst:.6f}")
    out("  RULE 20: this is a statement about the cells THIS shard ran, at")
    out("  the settings printed above.  It is not a statement about the")
    out("  family, and it is not a statement about cells nobody ran.")
    out("")
    out("DONE -- soakstock20_nx3drive terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
