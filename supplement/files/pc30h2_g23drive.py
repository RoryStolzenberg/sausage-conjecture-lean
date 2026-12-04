#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""pc30h2_g23drive.py -- helper pc30h2 (lane pc30), 2026-10-02: a COPY of
chain/gapfill18_drive.py (band G23 only is used) extended to d >= 30.
Registry shard chain/registry.d/flat-nonspanning-ladder-d30--pc30h2.md.
CHANGES FROM THE ORIGINAL, AND NOTHING ELSE:
  (1) content_hash covers THIS file plus mcfloor1e_dp_v2.py (engine READ-ONLY,
      byte-identical, rule 2).
  (2) raw(): the dp2_REPORT.md sec 1.7 rule-11 guard.  A DP admitting no path
      returns the engine's BIG = 1e300 sentinel, which reads CLEARS through
      (z - slop)/T >= 1.  The copy REFUSES (raises ValueError, which the G23
      block prints as ENGINE REFUSED and emits NO @ROW; the aggregator
      pc30h2_agg.py counts a missing row as FAIL) when z or slop_cert >= 1e200.
  (3) ruler(): at d with no chain/certdp2_residue_d<d>.txt (every d >= 30) the
      pinned ruler becomes (a) a VALUE reproduction of committed
      gapfill18_G23_d29.txt @ROW numbers at d = 29 and (b) the original d = 29
      boundary ruler.  Both are engine-path checks at d = 29; the rule-7 ruler
      of a different KIND at the run's own d is chain/pc30h2_dp2ruler.py
      (dp2_engine.py, an independent implementation), run separately.
  (4) --Ls option (default: the original four L_min values) and --noesc
      (skip the nU 4800/9600 ladder), both printed in the SCOPE block.
  (5) the terminal marker names this file.

ORIGINAL DOCSTRING FOLLOWS.

gapfill18_drive.py -- the three arity classes chain/ledger3_AUDIT.md sec 1.3
found on NO ledger row at any d, run as certified DP rows.

NOT AN ENGINE.  A thin DRIVER over the READ-ONLY, FROZEN certified engine
`chain/mcfloor1e_dp_v2.py` (rule 2: imported byte-identical, neither edited
nor copied).  IT BUILDS NO BOUND.  Every number printed is that engine's own
certified DP optimum `Z*_lo` and that engine's own `slop_cert`; this file's
only arithmetic is the quotient `(Z*_lo - slop_cert)/T(d)` and the
differences printed as rule 13's cost columns.  Registry shard
`chain/registry.d/arity-gaps-g1g2g3--gapfill18.md`, committed before the
first line of this file (rule 12).  Report: `chain/gapfill18_GAPFILL.md`.

THE THREE OBJECTS (ledger3_AUDIT.md sec 1.3, read in full).

  (G1)  W1(7) at m in [17, 60] and W1(6) at m in [16, 60].  The only rows on
        the record at those arities are certdp1's COMMITTED-c rows
        (c = 2^(d/2) = 11.3 at d = 7 against T(7) = 2.1875), and Lemma U
        (bridge1_BRIDGE.md sec 5, read in full) transfers a clearing (H1) row
        to a pointed cell ONLY for an obtuse value c in [1, T(d)]: "With
        c > T(d) -- in particular the committed 2^(d/2) -- no such conclusion
        follows."  What is owed is the SAME cells at the exact obtuse value
        c = 1 (lencert1 Remark N0 / twospec1 sec 8), which is what band G1
        below runs.

  (G2)  W1(d) at m in [4, d], at every d in [5, 29] -- a pointed cell with
        4..d claimants.  On no row at any d.

  (G3)  the (H1) obligation class's NON-SPANNING flat cells at m in [3, d]
        (prover1_NOTES.md sec 1.3, verdict GS-a(ii): "the (H1) obligation
        class DOES include non-spanning cells (those escaping within their
        flat), and the subspace arm of (P-A deg) carries real discharge
        weight").  A cell with m <= d claimants whose directions have
        0 in their convex hull is necessarily linearly dependent, hence
        non-spanning, so EVERY (H1) cell of arity 3 <= m <= d is in this
        class.  On no row at any d.

  Bands G2 and G3 are run as ONE grid, m in [3, d], because the DP row at
  (d, m, gamma, L_min, hole) is the SAME object for both: the pointed cell
  (G2) and the flat non-spanning cell (G3) differ in which hypotheses they
  supply to the row, not in which row bounds them.  The G23 block prints
  which of the two each arity serves.

THE MEMBERSHIP GATE THIS DRIVER BYPASSES, AND WHERE IT IS NOT.
prover1_NOTES.md sec 1.1's operational gate
`if m < d + 1: return False, "arity(m<d+1)"` lives in the SEARCH/MEMBERSHIP
layer -- `chain/descent1_slivdesc.py` L230, `chain/smallarity1_smallsearch.py`
L41/L44/L307 -- and is in NO DP engine (`grep -n "arity(m<d+1)" chain/*.py`,
run 2026-09-04: five hits, none in mcfloor1e_dp_v2.py, onedp1_dp.py,
certdp2_certdp.py or certdp1_certdp.py).  So this driver bypasses it by NOT
CONSULTING IT -- it imports no membership battery -- and changes no engine
line.  The DP itself has never had an arity floor; the tables start at d + 1
because the SWEEPS were written to start there.

HOLE 0 IS `dp(t=None)` AND IS UNREACHABLE THROUGH `row()`.
`row()` substitutes `T_HOLE(L)` for `t=None` BEFORE calling `dp()`
(mcfloor1e_dp_v2.py L1125), so the hole-NONE column is taken by calling
`dp()` directly.  `t = 0.0` is a THIRD object -- a hole clause at
theta_0 = arccos(0) = 90 deg -- and is never passed anywhere in this file.
soakstock17_WAVE-NOTES.md sec 4 is the record of that trap and cost band SR
a false 6.6 % "finding".

THE CAVEAT THAT BINDS EVERY FW-ON NUMBER HERE: Theorem FW's audit is lane
fwread1's and its verdict binds every 'clause ON' column below.  fwread1
sec 4.3's QUALIFICATION binds harder at these arities than anywhere else and
is printed on every G23 block: FW is EXACT-ARITY.  A DP row at arity m
bounds a cell only if that cell's coverage is the coverage of EXACTLY m
claimants at separation >= gamma; it does NOT bound a cell with m' > m
claimants.  The clause-OFF columns are unaffected either way, which is why
they are printed beside rather than instead.
"""

import argparse
import hashlib
import re
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mcfloor1e_dp_v2 as E                                     # noqa: E402

NX = 1200                       # HELD at the engine/family default
NSUB = 64                       # HELD at the engine/family default
MODE = "cert"                   # certified rounding path, never 'plain'
LEVER_A = False                 # HELD OFF at every DECISION row (rule 19)
LEVER_B = True                  # VARIED; the DECISION columns run it ON (see below)
GAM = math.degrees(E.GAMMA_STRUCT)      # arccos(3/4) = 41.4096 deg
FAR_CAPS = (False, True)                # both far-cap readings, always
HOLES = ("tL", "NONE")
LS_G23 = (2.00, 2.04, 2.10, 2.30)
INFEASIBLE_ABOVE = 1e200      # dp2_REPORT.md sec 1.7 guard


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports.  `mcfloor1e_dp_v2.py` imports no project-local module, so the
    scope is exactly these two files."""
    h = hashlib.sha256()
    for p in ("pc30h2_g23drive.py", "mcfloor1e_dp_v2.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ the cell

def raw(d, m, L, cap, hole, obtuse, fw, nU, gam_deg=None, la=None, lb=None):
    """The engine's own certified row.  Returns the engine's dict plus the
    normalised margin.  hole 'tL' goes through `row()` with t passed
    EXPLICITLY (never by the t=None sentinel, rule 11); hole 'NONE' calls
    `dp()` directly with t=None, which is the ONLY entry point to that
    object."""
    gam = math.radians(GAM if gam_deg is None else gam_deg)
    la = LEVER_A if la is None else la
    lb = LEVER_B if lb is None else lb
    ker = E.Kernel(d, L, cap, obtuse)
    kw = dict(mode=MODE, nx=NX, nU=nU, lever_a=la, lever_b=lb,
              fw=fw, fw_nsub=NSUB)
    if hole == "tL":
        r = E.row(d, m, L, cap, gamma=gam, t=E.T_HOLE(L), obtuse=obtuse,
                  ker=ker, **kw)
    elif hole == "NONE":
        r = E.dp(d, m, gam, None, ker, E.tabof(d), **kw)
        r.update(d=d, m=m, L=L, capped=cap, gamma=gam, t=None, obtuse=obtuse)
    else:
        raise ValueError("hole must be 'tL' or 'NONE' -- never a number")
    if not (r["z"] < INFEASIBLE_ABOVE) or not (r["slop_cert"] < INFEASIBLE_ABOVE):
        # rule 11 (dp2_REPORT.md sec 1.7): the BIG sentinel is not a value.
        raise ValueError("REFUSED-INFEASIBLE: z=%r slop=%r (BIG sentinel)"
                         % (r["z"], r["slop_cert"]))
    r["margin"] = (r["z"] - r["slop_cert"]) / float(E.T_of(d))
    return r


def val(*a, **k):
    return raw(*a, **k)["margin"]


def verdict(v, thr=1.0):
    """THE tested inequality, and the ONLY place the comparison is made."""
    return v >= thr


# ------------------------------------------------------------ rule-19 gates

def orientation_gate(out):
    """rule 19's ORIENTATION GATE.  The verdict routine is handed a
    deliberately FALSE bound in BOTH directions and must report the violation
    with the sign the verdict uses, or this run ABORTS."""
    out("")
    out("ORIENTATION GATE (rule 19), run before any decision row.")
    out("-" * 78)
    out("THE TESTED INEQUALITY, IN WORDS: the certified DP optimum Z*_lo "
        "MINUS its")
    out("certified slop, divided by T(d), IS GREATER THAN OR EQUAL TO 1.")
    lo, hi = verdict(-1e9), verdict(+1e9)
    out(f"  planted FALSE bound -1e9 must report FAILS  -> got "
        f"{'CLEARS' if lo else 'FAILS'}")
    out(f"  planted TRUE  bound +1e9 must report CLEARS -> got "
        f"{'CLEARS' if hi else 'FAILS'}")
    ok = (not lo) and hi
    out(f"  gate: {'FIRES (pass)' if ok else 'DEAD'}")
    if not ok:
        out("ABORT: the verdict routine did not detect the planted violation "
            "with the sign the verdict uses.")
        raise SystemExit("orientation gate DEAD -- aborting")


def _certdp1_row(d, L, cap):
    """Parse chain/certdp1_sweep_d<d>.txt's L_min = <L> row at this far cap.
    Returns (lineno, text, m1, Zslop).  Columns, from that file's own header
    line: d  L_min  cap  M(d)  m1  #cert  Z-slop@m1  /T(d)  cert-float
    residue."""
    p = os.path.join(HERE, "certdp1_sweep_d%d.txt" % d)
    with open(p) as fh:
        for i, ln in enumerate(fh, 1):
            f = ln.split()
            if len(f) >= 9 and f[0] == str(d) and f[2] == str(cap):
                try:
                    if abs(float(f[1]) - L) < 1e-9:
                        return i, ln.rstrip(), int(f[4]), float(f[6])
                except ValueError:
                    continue
    raise SystemExit("RULER SOURCE MISSING: %s L_min=%.3f cap=%s" % (p, L, cap))


def _residue_ints(txt, cap_at=60):
    """Parse a certdp1/certdp2 residue cell -- tokens joined by ' U ', each
    either an integer or '[a,b]' -- into the sorted set of swept integers it
    names that are <= cap_at.  Above 60 the sweeps are a 1.30-geometric
    ladder, so consecutive integers there are NOT swept and no boundary
    statement about them exists; cap_at keeps every check inside the
    every-integer range [d+1, 60]."""
    out = set()
    if txt.strip() in ("-", ""):
        return out
    for tok in txt.split(" U "):
        tok = tok.strip()
        mm = re.match(r"^\[(\d+),\s*(\d+)\]$", tok)
        if mm:
            a, b = int(mm.group(1)), int(mm.group(2))
            out |= {v for v in range(a, min(b, cap_at) + 1)}
        elif tok.isdigit() and int(tok) <= cap_at:
            out.add(int(tok))
    return out


def _certdp2_rows(d, cap):
    """Every L_min row of chain/certdp2_residue_d<d>.txt at this far cap.
    Columns, from that file's own header line: d  L_min  cap  M(d)  m1  m2
    #clear  residue.  That file prints NO Z value, so the ruler it supports
    is a BOUNDARY reproduction (an arity that must clear and one that must
    not), never a value."""
    p = os.path.join(HERE, "certdp2_residue_d%d.txt" % d)
    got = []
    with open(p) as fh:
        for i, ln in enumerate(fh, 1):
            f = ln.split()
            if len(f) >= 7 and f[0] == str(d) and f[2] == str(cap):
                try:
                    L = float(f[1])
                    m1 = int(f[4])
                except ValueError:
                    continue
                res = ln.split(None, 7)[7].rstrip() if len(f) >= 8 else "-"
                got.append((i, ln.rstrip(), L, m1, res))
    if not got:
        raise SystemExit("RULER SOURCE MISSING: %s cap=%s" % (p, cap))
    return got


def _g23_d29_rows():
    """Committed @ROW records of chain/gapfill18_G23_d29.txt, keyed
    (m, L, cap, nU) -> (lineno, fields)."""
    p = os.path.join(HERE, "gapfill18_G23_d29.txt")
    got = {}
    with open(p) as fh:
        for i, ln in enumerate(fh, 1):
            if ln.startswith("@ROW\t"):
                f = ln.rstrip("\n").split("\t")
                got[(int(f[3]), float(f[4]), bool(int(f[5])), int(f[6]))] = (i, f)
    if not got:
        raise SystemExit("RULER SOURCE MISSING: %s" % p)
    return got


def ruler_d29_values(out):
    """VALUE reproduction of committed gapfill18_G23_d29.txt rows, at d = 29,
    with THIS copy.  ABORTS on a miss.  Columns compared: tC0, tC1, nC0, nC1
    (all four decision columns), to the record's 6 printed decimals."""
    out("")
    out("PINNED VALUE RULER at d = 29 -- ABORTS ON A MISS (rule 7; engine-path check)")
    out("-" * 78)
    out("SOURCE: chain/gapfill18_G23_d29.txt @ROW records (generator hash "
        "1a26c520c479cb74),")
    out("quoted by line number.  Same engine file, so this checks the COPY's "
        "call path, not")
    out("the engine; the kind-different ruler at the run's own d is "
        "chain/pc30h2_dp2ruler.py.")
    rows = _g23_d29_rows()
    ok = True
    for cap in FAR_CAPS:
        for m in (3, 16, 29):
            i, f = rows[(m, 2.00, cap, 2400)]
            want = [float(x) for x in f[7:11]]
            o = _cellset(29, m, 2.00, cap, 2400)
            got = list(_cols(o)[:4])
            hit = all(abs(round(g, 6) - w) <= 1.5e-6 for g, w in zip(got, want))
            ok = ok and hit
            out(f"  committed L{i}: m={m} cap={'sqrt2' if cap else 'none'} "
                f"tC0/tC1/nC0/nC1 = {' '.join(f[7:11])}")
            out(f"    -> this copy: {' '.join('%.6f' % g for g in got)}"
                f"  -> {'MATCH' if hit else 'MISS'}")
    out(f"  VALUE RULER: {'MATCH' if ok else 'MISS'}.  SCOPE: d = 29 ALONE, "
        "L_min = 2.00, m in {3, 16, 29},")
    out("  both caps, nU = 2400, both holes, FW ON and OFF, lever b ON, lever "
        "a OFF, c = 1.")
    if not ok:
        raise SystemExit("VALUE RULER MISS at d = 29 -- aborting")


def ruler(out, d):
    if d > 12 and not os.path.exists(
            os.path.join(HERE, "certdp2_residue_d%d.txt" % d)):
        out("")
        out(f"NO chain/certdp2_residue_d{d}.txt EXISTS: the pinned ruler at "
            f"d = {d} is replaced by")
        out("the d = 29 VALUE ruler and the d = 29 BOUNDARY ruler below "
            "(pc30h2 change (3)).")
        ruler_d29_values(out)
        return ruler_orig(out, 29)
    return ruler_orig(out, d)


def ruler_orig(out, d):
    """THE PINNED RULER, per dimension.  ABORTS on a miss.  It is pinned to
    the SETTINGS THAT PRODUCED THE COMMITTED NUMBER, not to this run's --
    including the COMMITTED obtuse value, which is a value that could differ
    from this driver's own and is exactly what the commission asks be
    reproduced before any c = 1 number here is quotable (rule 7)."""
    out("")
    out(f"PINNED RULER for d = {d} -- ABORTS ON A MISS (rule 7)")
    out("-" * 78)
    ok = True
    if d <= 12:
        out("SOURCE: chain/certdp1_sweep_d%d.txt, the L_min = 2.000 rows, "
            "quoted verbatim" % d)
        out("with their line numbers.  Its own SCOPE line (L9 of that file) "
            "reads: gamma =")
        out("arccos(3/4) held at the structural corner; hole t = "
            "(2/sqrt3 - 1)/L_min; nx = 1200,")
        out("nU = 2400; LEVERS a AND b OFF (certdp1 predates both).  Its "
            "obtuse convention is")
        out("certdp1's ONLY one, the COMMITTED 2^(d/2).")
        out("THE RULER RUNS AT THE COMMITTED OBTUSE VALUE.  Every decision "
            "row below runs at")
        out("c = 1, so this is a check on the ENGINE PATH and the driver's "
            "call shape, at a")
        out("setting that differs from the rows it licenses -- it can fail "
            "and says nothing")
        out("about any c = 1 number's correctness.")
        out("")
        for cap in FAR_CAPS:
            i, txt, m1, want = _certdp1_row(d, 2.00, cap)
            out(f"  committed L{i}: {txt}")
            r = raw(d, m1, 2.00, cap, "tL", "committed", False, 2400,
                    la=False, lb=False)
            got = r["z"] - r["slop_cert"]
            hit = (round(got, 6) == round(want, 6))
            ok = ok and hit
            out(f"    -> m1 = {m1}, far cap {'sqrt2' if cap else 'none '}: "
                f"committed Z-slop {want:.6f}   this driver {got:.6f}"
                f"  -> {'MATCH' if hit else 'MISS'}")
    else:
        out("SOURCE: chain/certdp2_residue_d%d.txt, the L_min = 2.000 rows, "
            "quoted verbatim" % d)
        out("with their line numbers.  That file prints NO Z value, so this "
            "ruler is a")
        out("BOUNDARY reproduction and NOT a value: m1 must CLEAR and m1 - 1 "
            "must NOT.  Its")
        out("own scope line (L3 of that file) reads: gamma = arccos(3/4); "
            "hole t(L_min);")
        out("nx = 1200, nU = 2400; obtuse = the EXACT rho-hat = 1; LEVERS a "
            "AND b ON.")
        out("THE RULER RUNS WITH LEVERS a AND b ON.  Every decision row "
            "below runs with both")
        out("OFF, so this is a check on the engine path and the call shape "
            "at settings that")
        out("differ from the rows it licenses.")
        out("")
        for cap in FAR_CAPS:
            rows = _certdp2_rows(d, cap)
            checks = []
            for i, txt, L, m1, res in rows:
                bad = _residue_ints(res)
                if m1 <= 60:
                    checks.append(("CLEAR", L, m1, i, txt))
                if bad:
                    checks.append(("FAIL", L, max(bad), i, txt))
            if not checks:
                out("  ABORT: no boundary inside the every-integer range "
                    "[d+1, 60] exists in that")
                out("  file at this far cap, so no ruler can be built from "
                    "it.")
                raise SystemExit("RULER UNBUILDABLE at d = %d" % d)
            for kind, L, m, i, txt in checks:
                out(f"  committed L{i}: {txt[:150]}")
                v = val(d, m, L, cap, "tL", "true", False, 2400,
                        la=True, lb=True)
                hit = verdict(v) if kind == "CLEAR" else not verdict(v)
                ok = ok and hit
                out(f"    -> L_min = {L:.3f}, far cap "
                    f"{'sqrt2' if cap else 'none '}, m = {m}: must {kind}; "
                    f"margin {v:.6f} "
                    f"({'CLEARS' if verdict(v) else 'FAILS'})"
                    f"  -> {'MATCH' if hit else 'MISS'}")
    out("")
    out(f"  RULER: {'MATCH' if ok else 'MISS'}.  SCOPE OF THIS RULER, in the "
        "same breath as its")
    out(f"  verdict (rule 19): d = {d} ALONE, L_min = 2.00 ALONE, both far "
        "cap readings, hole")
    out("  t(L_min), nx = 1200, nU = 2400, FW clause OFF, one arity per cap. "
        " It says NOTHING")
    out("  about any other d, arity, L_min, nU, hole, obtuse value or the FW "
        "clause.")
    if not ok:
        out("")
        out("ABORT: this driver does not reproduce the committed row at this "
            "dimension.")
        out("No number below it would be quotable, so none is computed.")
        raise SystemExit("RULER MISS at d = %d -- aborting" % d)


# --------------------------------------------------------------- the blocks

def _hdr_common(out, d, label, varied):
    out("")
    out("=" * 78)
    out(f"== {label} ==")
    out(f"d = {d};  T({d}) = {float(E.T_of(d)):.7f}")
    out("THE TESTED INEQUALITY, IN WORDS: the certified DP optimum Z*_lo "
        "MINUS its certified")
    out("slop, DIVIDED BY T(d), IS GREATER THAN OR EQUAL TO 1.  A cell that "
        "does not clear")
    out("is NOT a claim that the cell is inhabited or that the obligation "
        "fails there; it")
    out("is the ABSENCE OF A CERTIFICATE at these settings (rule 20).")
    out("")
    out("HELD AT EVERY LINE OF THIS BLOCK, PRINTED BECAUSE THEY WERE NOT "
        "VARIED (rule 19's")
    out("held-parameter clause -- a setting held across a whole family is "
        "invisible in")
    out("every column of it and no ruler inside the family can see it):")
    out(f"  gamma      = {GAM:.4f} deg = arccos(3/4), the structural corner. "
        " ONE-SIDED:")
    out("               grind741 sec 1.1 states 'The DP run at gamma is a "
        "valid lower bound")
    out("               for every cell separated by AT LEAST gamma', and the "
        "RANGE that")
    out("               bound is taken over is EVERY CELL SEPARATED BY AT "
        "LEAST gamma.")
    out(f"  nx         = {NX}         (the angular grid; band NX varied it "
        "from outside and")
    out("               found three readings that move with it -- "
        "soakstock17 sec 3a.1)")
    out(f"  fw_nsub    = {NSUB}")
    out(f"  mode       = '{MODE}'")
    out("  lever a    = OFF at EVERY row of this file, and the reason is "
        "SOUNDNESS, not")
    out("               convention: lever a imposes G(90 deg) = 1, whose "
        "one-line proof")
    out("               (certdp2's docstring item (iv)(a)) is that "
        "ADMISSIBILITY puts 0 in")
    out("               conv{yhat_j}, forcing A(u) >= 0 for every u.  A "
        "POINTED cell -- the")
    out("               (G1)/(G2) object -- has theta(E) > 0, i.e. a polar "
        "cone where")
    out("               A(u) < 0, so the hypothesis FAILS there and the "
        "lever may not be")
    out("               used.  Holding it off costs the flat (G3) cells "
        "something and is")
    out("               the price of one table serving both classes.")
    out("  lever b    = VARIED.  The DECISION columns run it ON; the '+b' "
        "column is the")
    out("               ABLATION.  Lever b replaces (S3)'s GLOBAL "
        "dU * sup sigma' by the")
    out("               per-band bound from the DP's own ceilings, and the "
        "engine takes")
    out("               slop_cert = min(global, band-local), so ON is a "
        "certified")
    out("               refinement and never a weakening.  It is ON in the "
        "campaign's own")
    out("               committed d >= 13 rows (certdp2_residue_d*.txt "
        "scope line).")
    out("  L1/L2/L3   = OFF  (onedp1's Bonferroni, coverage-linked budget, "
        "multi-rung)")
    out("  oracle     = NONE;  bonf = NONE;  fw_scale = 1.0 (never a plant)")
    out("  k          = 0 (one species): no budget charge, no Proposition "
        "RUNG")
    out(f"VARIED: {varied}")
    out("")


def _colnote(out):
    out("COLUMN KEY.  'C0' = FW clause OFF, 'C1' = FW clause ON.  '+C' = C1 "
        "MINUS C0, which")
    out("is rule 13's cost of that reduction displayed beside the reduced "
        "quantity at every")
    out("configuration reported.  'EX' = m*sigma_cap(gamma/2), the (EX) "
        "disjoint-caps")
    out("identity's own quantity: (EX) is an IDENTITY for every code at "
        "separation >= gamma")
    out("and is APPLIED at every row here; the engine REFUSES the cell when "
        "EX >= 1 (it")
    out("raises 'degenerate cell'), so EX < 1 on a printed line is the "
        "statement that (EX)")
    out("applied.  'FWb' = the largest U-index the FW floor forced "
        "(engine field")
    out("`fw_floormax`): FWb = 0 means THE FW FLOOR NEVER BOUND ON THIS ROW "
        "and the C1")
    out("column is then the C0 column by another name -- a tautology in the "
        "format of a")
    out("result (rule 19), flagged rather than quoted.  'cf' = "
        "`fw_conflict`, the count of")
    out("nodes where the certified floor EXCEEDED the certified ceiling; "
        "with a true floor")
    out("it cannot happen and a non-zero value is reported, never clipped "
        "away silently.")
    out("'tC0/tC1' are hole t(L_min), 'nC0/nC1' are hole NONE; all four run "
        "LEVER b ON.")
    out("'+C' = tC1 - tC0 (the FW clause).  '+H' = tC1 - nC1 (what the hole "
        "hypothesis buys).")
    out("'+b' = nC1 MINUS the same cell with LEVER b OFF (what the "
        "band-local slop bound")
    out("buys over (S3)'s global one).  All three are rule 13's cost "
        "columns, displayed")
    out("beside the reduced quantity at EVERY configuration reported.  "
        "'zT' and 'sT' are")
    out("the nC1 cell's own Z*_lo / T(d) and slop_cert / T(d): a row whose "
        "sT exceeds its")
    out("deficit failed on the INSTRUMENT and not on the object, and that "
        "distinction is")
    out("not visible from the margin alone.")
    out("")


RH_SRC = "soakstock15_h0_SMOKE.txt"
RH = ((47, 1.004948, "hole 0, cap none , m = 47: ratio = 1.004948"),
      (48, 0.997248, "hole 0, cap none , m = 48: ratio = 0.997248"))
RH_T = (48, 1.967421, "hole t(2), cap none , m = 48: Z-slop = 1.967421")


def ruler_hole(out):
    """RULER RH -- THE HOLE TOGGLE, REPRODUCED ACROSS ENGINES AND LANES.
    ABORTS on a miss.

    Why this ruler and not an internal one.  This driver's hole-NONE column
    is `dp(t=None)`, a call shape nothing else in this file exercises, and
    at every arity m <= d the toggle turns out to move the answer by
    EXACTLY ZERO -- which is rule 19's own worst case: a probe whose
    parameter is not a coordinate reports a tautology in the format of a
    result.  So the toggle is pinned where ANOTHER LANE has already
    published both of its columns: chain/soakstock15_h0_SMOKE.txt, band D5A's
    reproduction, computed by chain/soakstock15_h0drive.py over
    chain/certdp2_certdp.py -- a DIFFERENT driver over a DIFFERENT engine
    file.  Its settings, quoted from its own RULER R1 scope block: d = 5,
    gamma = arccos(3/4), L0 = 2.00, obtuse = 'true' (c = 1), nx = 1200,
    nU = 2400, levers a and b OFF, far cap none.  THE RULER RUNS AT THOSE
    SETTINGS, NOT AT THIS SHARD'S.

    It can fail in three ways and each is a different defect: a hole-0
    number that misses (the dp(t=None) call shape), a hole-t number that
    misses (the row() call shape), or the two agreeing at m = 48 (the
    toggle dead)."""
    out("")
    out("RULER RH -- THE HOLE TOGGLE, ACROSS ENGINES AND LANES (rule 7, "
        "rule 19)")
    out("-" * 78)
    out(f"SOURCE: chain/{RH_SRC}, its RULER R1 block, quoted verbatim by "
        "line.  Generator")
    out("chain/soakstock15_h0drive.py over chain/certdp2_certdp.py -- a "
        "DIFFERENT driver over")
    out("a DIFFERENT engine file from this shard's mcfloor1e_dp_v2.py.  "
        "PINNED to that")
    out("block's settings and not to this shard's: d = 5, gamma = "
        "arccos(3/4), L0 = 2.00,")
    out("obtuse 'true' (c = 1), nx = 1200, nU = 2400, levers a and b OFF, "
        "far cap none.")
    out("")
    src = os.path.join(HERE, RH_SRC)
    txt = open(src).read().splitlines()
    ok = True
    for m, want, quote in RH:
        ln = next((i + 1 for i, l in enumerate(txt) if quote in l), None)
        out(f"  committed L{ln}: {quote}")
        got = val(5, m, 2.00, False, "NONE", "true", False, 2400,
                  la=False, lb=False)
        hit = (round(got, 6) == want)
        ok = ok and hit
        out(f"    -> this driver, hole NONE via dp(t=None): {got:.6f}  "
            f"-> {'MATCH' if hit else 'MISS'}")
    m, want, quote = RH_T
    ln = next((i + 1 for i, l in enumerate(txt) if quote in l), None)
    out(f"  committed L{ln}: {quote}")
    r = raw(5, m, 2.00, False, "tL", "true", False, 2400,
            la=False, lb=False)
    got = r["z"] - r["slop_cert"]
    hit = (round(got, 6) == want)
    ok = ok and hit
    out(f"    -> this driver, hole t(2) via row(): Z-slop = {got:.6f}  "
        f"-> {'MATCH' if hit else 'MISS'}")
    mv = r["margin"] - val(5, m, 2.00, False, "NONE", "true", False,
                           2400, la=False, lb=False)
    live = mv > 0.0
    out(f"    -> THE TOGGLE MOVED THE OBJECT BY {mv:+.6f} of T(5) at "
        f"d = 5, m = 48 "
        f"-> {'LIVE' if live else 'DEAD'}")
    ok = ok and live
    out("")
    out(f"  RULER RH: {'ALL 4 CHECKS MATCH' if ok else 'MISS'}.  SCOPE: "
        "d = 5 ALONE, m = 47 and 48")
    out("  ALONE, L_min = 2.00, far cap none, obtuse c = 1, FW clause OFF, "
        "nx = 1200,")
    out("  nU = 2400, levers a and b OFF.  It says NOTHING about any other "
        "d, arity, cap,")
    out("  L_min or the FW clause -- it establishes only that BOTH hole "
        "call shapes in this")
    out("  file compute what another lane's engine computes, and that the "
        "toggle between")
    out("  them is a live coordinate somewhere.")
    if not ok:
        out("")
        out("ABORT: the hole toggle does not reproduce the committed "
            "cross-lane columns, or")
        out("it is dead where that lane measured it moving.  No hole column "
            "below would be")
        out("quotable, so none is computed.")
        raise SystemExit("RULER RH MISS -- aborting")


def hole_liveness(out, d):
    """Where the hole starts biting AT THIS DIMENSION.  RULER RH shows the
    toggle is live at d = 5, m = 48; this block bounds the statement 'the
    hole buys nothing at m <= d' by measuring the same toggle at arities
    ABOVE the block, at this shard's own d.  It is a DIAGNOSTIC: no verdict
    uses it."""
    out("")
    out(f"HOLE-LIVENESS SCAN at d = {d} (diagnostic; no verdict uses it) -- "
        "rule 19's")
    out("requirement that a probe print how much its perturbation actually "
        "moved the")
    out("object.  L_min = 2.00, far cap none, obtuse c = 1, FW clause OFF, "
        "nU = 2400,")
    out("lever b ON (this file's decision setting), lever a OFF.")
    out(f"  {'m':>6} {'hole t(L)':>11} {'hole NONE':>11} {'+H':>10}  "
        "verdict on the toggle")
    for m in sorted({d, d + 1, 20, 40, 60}):
        if m < 3:
            continue
        try:
            a = val(d, m, 2.00, False, "tL", "true", False, 2400)
            b = val(d, m, 2.00, False, "NONE", "true", False, 2400)
        except ValueError as e:
            out(f"  {m:>6}   ENGINE REFUSED: {e}")
            continue
        out(f"  {m:>6} {a:11.6f} {b:11.6f} {a - b:+10.6f}  "
            f"{'MOVES' if a - b > 0 else 'moves NOTHING at this cell'}")
    out("")


def emit(out, band, d, m, L, cap, nU, cols, ex, who, TT):
    """A MACHINE-READABLE mirror of the line just printed, so the aggregator
    parses a delimited record and never a formatted table.  Tab-separated,
    tagged @ROW; the human table above it is the same numbers at display
    precision."""
    t0, t1, n0, n1, gC, gH, gb, r = cols
    out("@ROW\t" + "\t".join(str(v) for v in (
        band, d, m, "%.2f" % L, int(cap), nU,
        "%.6f" % t0, "%.6f" % t1, "%.6f" % n0, "%.6f" % n1,
        "%.6f" % gC, "%.6f" % gH, "%.6f" % gb,
        "%.6f" % (r["z"] / TT), "%.6f" % (r["slop_cert"] / TT),
        "%.6e" % ex, r["fw_floormax"], r["fw_conflict"],
        ("+".join(who) if who else "NONE"))))


def _cellset(d, m, L, cap, nU, obt="true"):
    """One line's cells: the four DECISION columns {hole} x {FW} at lever b
    ON, plus the lever-b-OFF ablation of the nC1 column."""
    o = {}
    for hole in HOLES:
        o[(hole, False)] = raw(d, m, L, cap, hole, obt, False, nU)
        o[(hole, True)] = raw(d, m, L, cap, hole, obt, True, nU)
    o["ablate_b"] = raw(d, m, L, cap, "NONE", obt, True, nU, lb=False)
    return o


def _cols(o):
    t0 = o[("tL", False)]["margin"]
    t1 = o[("tL", True)]["margin"]
    n0 = o[("NONE", False)]["margin"]
    n1 = o[("NONE", True)]["margin"]
    r = o[("NONE", True)]
    return (t0, t1, n0, n1, t1 - t0, t1 - n1,
            n1 - o["ablate_b"]["margin"], r)


def block_G1(out, d, ms, nU_esc):
    _hdr_common(out, d, f"BAND G1: W1({d}) at the arities Lemma U does not "
                "reach -- the c = 1 rows", "m, the far cap, the HOLE "
                "(t(L_min) and NONE), the FW clause, and (where 2400 fails) "
                "nU.")
    out("THE OBJECT.  ledger3_AUDIT.md sec 1.3 (G1): at these arities the "
        "only rows on the")
    out("record are certdp1's COMMITTED-c rows, and bridge1_BRIDGE.md sec "
        "5's Lemma U --")
    out("grepped for the SYMBOL c and for its RANGE (rule 19's citation and "
        "quantifier")
    out("clauses; `grep -n \"c in \\[1, T(d)\\]\\|c > T(d)\" "
        "chain/bridge1_BRIDGE.md` run 2026-09-04)")
    out("-- states 'obtuse kernel value c in [1, T(d)]' in the boxed LEMMA U "
        "itself, the")
    out("RANGE being every vertex cell with theta(E) > 0, gamma_min(E) >= "
        "gamma, L_min >= L and")
    out("m claimants; and its Step 4 reads 'With c > T(d) -- in particular "
        "the committed")
    out("2^(d/2) -- no such conclusion follows'.  So the transfer needs the "
        "row AT c = 1,")
    out("which every decision column below is.  The '+O' column is what the "
        "COMMITTED value")
    out("was buying and is a DIAGNOSTIC ONLY: no verdict on this page uses "
        "it.")
    out("")
    out("THE HOLE, AND WHY BOTH COLUMNS.  Lemma U's boxed statement names "
        "the row 'with hole")
    out("0'.  Its Step 3 also states that for a pointed cell every direction "
        "of the polar")
    out("cone has x_u >= 90 deg, so (HL) at any hole depth <= 90 deg is "
        "IMPLIED, which makes")
    out("the hole-t row available too -- but the hole-NONE column is the "
        "lemma's own literal")
    out("hypothesis and is the one the verdict below is taken on.  Hole NONE "
        "is reached ONLY")
    out("by dp(t=None); t = 0.0 is a THIRD object and is never passed.")
    out("")
    _colnote(out)
    out("'tC0/tC1' are hole t(L_min); 'nC0/nC1' are hole NONE.  "
        "'+H' = tC1 MINUS nC1, the")
    out("value the hole hypothesis buys at this cell -- rule 13's cost "
        "column for the")
    out("hypothesis, displayed beside the reduced quantity at every "
        "configuration reported.")
    out("")
    fails = []
    for cap in FAR_CAPS:
        out(f"--- far cap {'sqrt2' if cap else 'none'};  L_min = 2.00;  "
            f"obtuse c = 1 ('true');  gamma = {GAM:.4f} deg ---")
        out(f"  {'m':>4} {'nU':>6} {'tC0':>9} {'tC1':>9} {'nC0':>9} "
            f"{'nC1':>9} | {'+C':>8} {'+H':>8} {'+b':>8} {'+O':>8} | "
            f"{'zT':>8} {'sT':>9} | {'EX':>10} {'FWb':>6} {'cf':>4} | "
            "clears (hole NONE)")
        for m in ms:
            done = False
            for nU in [2400] + list(nU_esc):
                o = _cellset(d, m, 2.00, cap, nU)
                t0, t1, n0, n1, gC, gH, gb, r = _cols(o)
                vo = (val(d, m, 2.00, cap, "tL", "committed", False, nU)
                      if nU == 2400 else float("nan"))
                ex = m * float(E.tabof(d).sigma_mp(E.GAMMA_STRUCT / 2.0))
                TT = float(E.T_of(d))
                who = [n for n, v in (("nC0", n0), ("nC1", n1))
                       if verdict(v)]
                out(f"  {m:>4} {nU:>6} {t0:9.4f} {t1:9.4f} {n0:9.4f} "
                    f"{n1:9.4f} | {gC:+8.4f} {gH:+8.4f} {gb:+8.4f} "
                    f"{vo - t0:+8.4f} | {r['z'] / TT:8.4f} "
                    f"{r['slop_cert'] / TT:9.4f} | {ex:10.3e} "
                    f"{r['fw_floormax']:>6} {r['fw_conflict']:>4} | "
                    f"{', '.join(who) if who else 'NONE'}")
                emit(out, "G1", d, m, 2.00, cap, nU,
                     (t0, t1, n0, n1, gC, gH, gb, r), ex, who, TT)
                if who:
                    done = True
                    break
            if not done:
                fails.append((m, cap))
        out("")
    out("THE VERDICT THIS SHARD EXISTS TO GIVE")
    out("-" * 78)
    out("The verdict is taken on the HOLE-NONE columns, which are Lemma U's "
        "own literal")
    out("hypothesis ('hole 0').")
    if not fails:
        out(f"  d = {d}: EVERY arity in [{ms[0]}, {ms[-1]}] CLEARS at "
            "c = 1, hole NONE, at BOTH far")
        out("  cap readings, L_min = 2.00, gamma = arccos(3/4).  The (G1) "
            "gap at this dimension")
        out(f"  is CLOSED as a set of certified rows: W1({d}) on "
            f"[{ms[0]}, {ms[-1]}] is discharged by Lemma U")
        out("  at [certified], the FW-ON columns carrying fwread1's audit "
            "and its sec 4.3")
        out("  exact-arity qualification as their caveat, and the FW-OFF "
            "columns standing")
        out("  without either wherever nC0 clears on its own.")
    else:
        out(f"  d = {d}: {len(fails)} (arity, far cap) cells DO NOT clear at "
            "hole NONE.  In full:")
        for m, cap in fails:
            out(f"    m = {m}, far cap {'sqrt2' if cap else 'none'}")
        out("  Each is the ABSENCE OF A CERTIFICATE at these settings "
            "(rule 20), not a claim")
        out("  that the cell is inhabited.")
    out("")


def block_G23(out, d, nU_esc):
    ms = list(range(3, d + 1))
    _hdr_common(out, d, f"BANDS G2+G3: arities m in [3, {d}] at d = {d} -- "
                "the cells below the DP tables' floor",
                "m, L_min, the far cap, the HOLE (t(L_min) and NONE), the FW "
                "clause, and nU.")
    out("THE OBJECT.  ledger3_AUDIT.md sec 1.3 (G2) and (G3).  (G2) is "
        "W1(d) at m in [4, d]:")
    out("a pointed cell with 4..d claimants, a sub-60 deg facet-defining "
        "pair, norms in")
    out("[2, 2 sqrt 2].  (G3) is the (H1) obligation class's NON-SPANNING "
        "flat cells at")
    out("m in [3, d]: 0 in conv of m <= d unit vectors forces linear "
        "dependence, so every")
    out("(H1) cell of arity 3 <= m <= d is non-spanning, and "
        "prover1_NOTES.md sec 1.3's")
    out("verdict GS-a(ii) puts exactly those in the obligation class.  ONE "
        "grid serves both")
    out("because the DP row at (d, m, gamma, L_min, hole) is the same "
        "object; the classes")
    out("differ in which hypotheses they supply to it, and the 'serves' "
        "column says which")
    out("each arity serves.  m = 3 is (G3) only -- (G2)'s window is "
        "[4, d].")
    out("")
    out("WHAT THE HOLE COLUMNS MEAN.  Hole t(L_min) is the (H1) column: the "
        "row may assume")
    out("the cell has a hole of depth theta_0 = arccos t.  Hole NONE is the "
        "row with NO (HL)")
    out("clause at all -- the WEAKEST hypothesis, the one Lemma U's boxed "
        "statement names,")
    out("and the one a (G2) verdict is taken on -- reached ONLY by "
        "dp(t=None), because row()")
    out("substitutes T_HOLE(L) first.  t = 0.0 is a THIRD object (a hole "
        "clause at 90 deg)")
    out("and is NEVER passed here.  A hole-NONE row that clears bounds "
        "strictly more cells")
    out("than a hole-t row that clears.")
    out("")
    out("fwread1_FWREAD.md sec 4.3, THE QUALIFICATION THAT BINDS HARDEST "
        "HERE.  Grepped for")
    out("the symbol m and for the RANGE the qualification is taken over "
        "(rule 19's citation")
    out("and quantifier clauses; `grep -n \"exact-arity\\|EXACTLY m "
        "claimants\" chain/fwread1_FWREAD.md`,")
    out("run 2026-09-04, hits sec 4.3's heading and its body): 'a DP row at "
        "arity m bounds a")
    out("cell only if that cell's coverage G is the coverage of EXACTLY m "
        "claimants at")
    out("separation >= gamma; it does NOT bound a cell with m' > m "
        "claimants', the range")
    out("being every cell of the class (m, gamma, L_min).  So every C1 line "
        "below is an")
    out("EXACT-ARITY statement and a consumer must not read it as 'at least "
        "m'.  The C0")
    out("lines carry (EX)'s own exact arity and nothing more.")
    out("")
    _colnote(out)
    out("'tC0/tC1' are hole t(L_min); 'nC0/nC1' are hole NONE.  "
        "'+H' = tC1 MINUS nC1.")
    out("")
    worst = {}
    for L in LS_G23:
        for cap in FAR_CAPS:
            out(f"--- L_min = {L:.2f};  far cap "
                f"{'sqrt2' if cap else 'none'};  obtuse c = 1 ('true');  "
                f"gamma = {GAM:.4f} deg ---")
            out(f"  {'m':>4} {'serves':>7} {'nU':>6} {'tC0':>9} {'tC1':>9} "
                f"{'nC0':>9} {'nC1':>9} | {'+C':>8} {'+H':>8} {'+b':>8} | "
                f"{'zT':>8} {'sT':>9} | {'EX':>10} {'FWb':>6} {'cf':>4} | "
                "clears")
            for m in ms:
                serves = "G3" if m == 3 else "G2+G3"
                prev = None
                ladder = [2400]
                if nU_esc[0] and m in nU_esc[1]:
                    ladder = [2400] + list(nU_esc[0])
                for nU in ladder:
                    try:
                        o = _cellset(d, m, L, cap, nU)
                    except ValueError as ex_:
                        out(f"  {m:>4} {serves:>7} {nU:>6}   ENGINE "
                            f"REFUSED: {ex_}")
                        break
                    t0, t1, n0, n1, gC, gH, gb, r = _cols(o)
                    TT = float(E.T_of(d))
                    ex = m * float(E.tabof(d).sigma_mp(E.GAMMA_STRUCT / 2.0))
                    who = [n for n, v in (("tC0", t0), ("tC1", t1),
                                          ("nC0", n0), ("nC1", n1))
                           if verdict(v)]
                    best = max(t0, t1, n0, n1)
                    mv = ("" if prev is None else
                          f"   [nU ladder: best moved {best - prev:+.6f} "
                          "from the previous nU]")
                    out(f"  {m:>4} {serves:>7} {nU:>6} {t0:9.4f} {t1:9.4f} "
                        f"{n0:9.4f} {n1:9.4f} | {gC:+8.4f} {gH:+8.4f} "
                        f"{gb:+8.4f} | {r['z'] / TT:8.4f} "
                        f"{r['slop_cert'] / TT:9.4f} | {ex:10.3e} "
                        f"{r['fw_floormax']:>6} {r['fw_conflict']:>4} | "
                        f"{', '.join(who) if who else 'NONE'}{mv}")
                    emit(out, "G23", d, m, L, cap, nU,
                         (t0, t1, n0, n1, gC, gH, gb, r), ex, who, TT)
                    prev = best
                    key = (L, cap)
                    if key not in worst or best > worst[key][1]:
                        worst[key] = (m, best)
                    if who:
                        break
            out("")
    out("THE VERDICT THIS SHARD EXISTS TO GIVE")
    out("-" * 78)
    out(f"  d = {d}, arities m in [3, {d}], L_min in {list(LS_G23)}, both "
        "far caps, both holes,")
    out("  FW clause ON and OFF, obtuse c = 1, gamma = arccos(3/4), "
        "nx = 1200, nU = 2400")
    out("  (with the 4800/9600 ladder at the probe arities named in this "
        "file's SCOPE block).")
    out("  Best margin over the whole arity range, per (L_min, far cap):")
    for (L, cap), (m, best) in sorted(worst.items()):
        tag = ("SOME ARITY CLEARS" if best >= 1.0
               else "NO ARITY OF [3, d] CLEARS")
        out(f"    L = {L:.2f}, cap {'sqrt2' if cap else 'none ':>5}: {tag}; "
            f"best margin {best:.4f} at m = {m} "
            f"(deficit {1.0 - best:+.4f})")
    out("")


# ---------------------------------------------------------------- the shell

def scope(out, d, band, ms, nU_esc, probes):
    out("")
    out("=" * 78)
    out("SCOPE, IN THE SAME BREATH AS THE VERDICT (rule 19).")
    out(f"  Dimension swept: {d} ALONE.  Band: {band}.")
    out(f"  Arities: {ms[0]} .. {ms[-1]} (every integer).")
    if band == "G1":
        out("  L_min = 2.00 ALONE (a single value, not a range).  Hole "
            "t(L_min) ALONE.")
    else:
        out(f"  L_min in {list(LS_G23)}.  Holes: t(L_min) AND NONE "
            "(dp(t=None)).")
    out("  Far cap readings: BOTH (none and sqrt2).")
    out("  Obtuse value: c = 1 ('true') on every DECISION row.  The '+O' "
        "diagnostic column")
    out("  and the d <= 12 ruler are the ONLY places the committed 2^(d/2) "
        "appears.")
    out(f"  FW clause: BOTH ON and OFF at every decision row.  fw_nsub = "
        f"{NSUB}, fw_scale = 1.0.")
    out(f"  nU = 2400 at every row; the ladder {list(nU_esc[0]) if band != 'G1' else list(nU_esc)} "
        "is run where 2400 does not clear")
    if band != "G1":
        out(f"  AND the arity is one of the probe arities {sorted(probes)} "
            "-- NOT at every failing")
        out("  cell, which would be a four-fold cost for a column whose "
            "movement is already")
        out("  measured at the probes.  Stated so the absence is a scope "
            "and not a silence.")
    out(f"  nx = {NX} at EVERY row of this file, never varied here.  mode "
        f"'{MODE}'.")
    out("  LEVER a OFF at EVERY row (soundness, not convention -- see the "
        "block header).")
    out("  LEVER b: the four decision columns run it ON; the '+b' column is "
        "its ablation,")
    out("  so both settings appear on every line.  The d <= 12 ruler runs "
        "it OFF (certdp1's")
    out("  own setting) and the d >= 13 ruler runs a AND b ON (certdp2's "
        "own); each says so.")
    out("")
    out("RULE 20, IN ITS OWN WORDS: every line above is a statement about "
        "the settings")
    out("SWEPT, not about what exists between them, and NOT a claim that "
        "any residual cell")
    out("is inhabited.  No member has been built at any of these cells.  A "
        "cell that fails")
    out("to clear is the absence of a certificate at these settings, "
        "nothing more.  In")
    out("particular 'no row covers m <= d' remains a fact about the ROWS "
        "and the files")
    out("ledger3_AUDIT.md sec 1.3 swept, and this file changes that fact by "
        "ADDING rows,")
    out("not by proving anything about what other constructions could "
        "cover them.")
    out("")
    out("DONE -- pc30h2_g23drive terminal marker.")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--band", required=True, choices=("G1", "G23"))
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--mlo", type=int)
    ap.add_argument("--mhi", type=int)
    ap.add_argument("--out", required=True)
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--Ls", default=None, help="comma list of L_min (default: the original four)")
    ap.add_argument("--noesc", action="store_true", help="skip the nU 4800/9600 ladder")
    a = ap.parse_args()
    global LS_G23
    if a.Ls:
        LS_G23 = tuple(float(x) for x in a.Ls.split(","))

    fh = open(a.out, "w")

    def out(s=""):
        print(s)
        fh.write(s + "\n")

    out(f"### pc30h2_g23drive (copy of gapfill18_drive)  DRIVER+ENGINE CONTENT-HASH {content_hash()}  "
        "(sha256[:16] over")
    out("### pc30h2_g23drive.py plus mcfloor1e_dp_v2.py, its only "
        "project-local import)")
    out(f"### ENGINE CONTENT-HASH {E.content_hash()}  (mcfloor1e_dp_v2.py "
        "alone; it imports no")
    out("### project-local module).  READ-ONLY and BYTE-IDENTICAL: this lane "
        "parameterises")
    out("### the DRIVER, never the engine (rule 2).")
    out("### NOT AN ENGINE: no bound is built here.  Every number is "
        "mcfloor1e_dp_v2's own")
    out("### certified DP optimum and its own certified slop.")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- "
        "lifecycle class: generated.")
    out("### No wall-clock or environment datum appears in this file "
        "(rule 5); the content")
    out("### hash is deterministic provenance, not environment.")
    out("###")
    out("### THE OBJECT: the arity classes chain/ledger3_AUDIT.md sec 1.3 "
        "found on NO ledger")
    out("### row at any d -- (G1) W1(7) on [17, 60] and W1(6) on [16, 60] "
        "at obtuse c = 1;")
    out("### (G2) W1(d) at m in [4, d]; (G3) the (H1) class's non-spanning "
        "flat cells at")
    out("### m in [3, d].  Commission: the coordinator's LANE GAPFILL18 "
        "brief, 2026-09-04.")
    out("###")
    out("### THE CAVEAT THAT BINDS EVERY FW-ON NUMBER BELOW: Theorem FW's "
        "audit is lane")
    out("### fwread1's and its verdict binds every 'clause ON' column here, "
        "together with")
    out("### that lane's sec 4.3 EXACT-ARITY qualification.  The clause-OFF "
        "columns are")
    out("### unaffected either way, which is why they are printed beside "
        "rather than instead.")
    out("###")
    out("### GRADE: [certified] under certdp1_CERTDP.md sec 1.3's "
        "arithmetic assumptions and")
    out("### sec 1.4's exclusions, inherited through certdp2 sec 1.7 and "
        "onedp1 sec 1.5")
    out("### unchanged, PLUS mcfloor1e_FWCERT.md's enclosure of the FW "
        "clause on the C1")
    out("### columns.  A [certified] row is a certified value of the DP's "
        "bound, not by")
    out("### itself a discharge of an (H1) obligation.")
    out("=" * 78)

    orientation_gate(out)
    ruler(out, a.d)
    ruler_hole(out)

    if a.band == "G1":
        ms = list(range(a.mlo, a.mhi + 1))
        if a.smoke:
            ms = ms[:2]
        esc = [] if a.smoke else [4800]
        block_G1(out, a.d, ms, esc)
        scope(out, a.d, "G1", ms, esc, set())
    else:
        ms = list(range(3, a.d + 1))
        probes = {3, (3 + a.d) // 2, a.d}
        esc = ([], probes) if (a.smoke or a.noesc) else ([4800, 9600], probes)
        hole_liveness(out, a.d)
        block_G23(out, a.d, esc)
        scope(out, a.d, "G23", ms, esc, probes)
    fh.close()


if __name__ == "__main__":
    main()
