#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""pc30rdh3_gdec.py -- helper pc30rdh3 (lane pc30rd), 2026-10-03.  NOT AN ENGINE.
A copy of pc30rdh3_hpcap.py with TWO differences and nothing else:
  (1) gamma = math.radians(41.4096), the DECIMAL corner, which sits BELOW
      arccos(3/4); a row at gamma bounds every cell separated by AT LEAST gamma
      (grind741 sec 1.1; fwread1 sec 4.3 last paragraph for the FW clause), so
      this row's class CONTAINS the realisable pair at exactly arccos(3/4) that
      the float corner math.acos(0.75) (5.33e-17 rad ABOVE it) formally excludes
      (finalaudit_AUDIT.md sec 4.2, condition C10).  A GAMMA GATE checks the side
      in mpmath at 40 digits and ABORTS if gamma is not strictly below.
  (2) mode is fixed to 'hp' (the precision-fixed recursion); --mode is accepted
      and must be 'hp'.
ORIGINAL DOCSTRING FOLLOWS.
pc30rdh3_hpcap.py -- helper pc30rdh3 (lane pc30rd), 2026-10-03.  NOT AN ENGINE.
Registry shard chain/registry.d/captable-precision-rerun-d30-41--pc30rdh3.md.

QUESTION.  mcfloor1e_dp_v2.py's docstring (A3), inherited verbatim from
certdp1_CERTDP.md sec 1.3, says mpmath at dps 30 evaluates the int_0^th sin^n
recursion `_I_mp` to RELATIVE error below 1e-25, and the cap tables round
outward by 4 ulp.  The recursion is a forward recurrence whose two terms cancel
when th is small; its error is ABSOLUTE ~1e-32, so where sigma_cap is tiny the
relative error is unbounded and the 4-ulp bracket is false.  At d = 41 this
reaches th = gamma/2 (the DP's start node, the segment's end node and the FW
floor's first panel).  Does that move any certified G23 decision row at
d in [30, 41]?

WHAT THIS FILE DOES.  Imports chain/mcfloor1e_dp_v2.py READ-ONLY (byte-identical).
  --mode orig : changes nothing (tables from the engine's default cache).
  --mode hp   : before import, points CERTDP2_CACHE at this helper's scratchpad;
                after import, replaces the module attribute `_I_mp` IN MEMORY by
                the SAME recursion run inside mp.workdps(260) and rounded back
                to the ambient precision.  Every engine path that reaches the
                recursion (CapTable build, sigma_mp, fw_panels) looks the name
                up at call time, so all of them see the patched function.
Then, per m in [3, d] and far cap in {none, sqrt2}, it computes exactly what
pc30h2_g23drive.raw(d, m, 2.00, cap, 'NONE', 'true', True, 2400) computes:
E.dp(d, m, arccos(3/4), None, Kernel(d, 2.0, cap, 'true'), tabof(d), mode='cert',
nx=1200, nU=2400, lever_a=False, lever_b=True, fw=True, fw_nsub=64).
HELD (printed on every record line, rule 19): L_min 2.00, hole NONE, obtuse c = 1,
gamma = arccos(3/4) as the float math.acos(0.75), nx 1200, nU 2400, fw_nsub 64,
lever a OFF, lever b ON, FW ON, mode cert.

TABLE GATE (rule 19: the check must be able to fail).  At 400 sampled table
nodes (log-spaced in index from 1, plus the nodes bracketing gamma/2 and the
start abscissa), the true sigma_cap from the same recursion at workdps(600) must
lie in [cum_lo, cum_hi].  The count of violations is printed for the table in
use; on the orig table it is expected NONZERO (that is the defect), on the hp
table it must be ZERO or the run ABORTS.

rule 11: z or slop >= 1e200 is the BIG sentinel and the row is REFUSED (no
record line).  rule 5: no wall-clock datum in the output.  rule 15: content hash
of this file plus the engine on the first line.
"""
import argparse
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCR = ("/tmp/claude-1000/-home-rory-Documents-GitHub-sandbox-2026-math/"
       "f51f30ff-ccfd-4237-aac1-5ebd8b4e387f/scratchpad/pc30rdh3/hpcache")

ap = argparse.ArgumentParser()
ap.add_argument("--d", type=int, required=True)
ap.add_argument("--mode", choices=("orig", "hp"), required=True)
ap.add_argument("--out", required=True)
args = ap.parse_args()

if args.mode == "hp":
    os.environ["CERTDP2_CACHE"] = SCR
sys.path.insert(0, HERE)
import numpy as np                                              # noqa: E402
import mpmath as mp                                             # noqa: E402
import mcfloor1e_dp_v2 as E                                     # noqa: E402

_I_ORIG = E._I_mp
HP_DPS = 260


def _I_hp(n, th):
    with mp.workdps(HP_DPS):
        v = _I_ORIG(n, th)
    return +v          # rounded to the ambient precision (30 digits)


if args.mode == "hp":
    E._I_mp = _I_hp


def content_hash():
    h = hashlib.sha256()
    for p in ("pc30rdh3_gdec.py", "mcfloor1e_dp_v2.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


INFEASIBLE_ABOVE = 1e200


def main():
    d = args.d
    lines = []

    def out(s=""):
        lines.append(s)
        print(s, flush=True)

    out("### pc30rdh3_gdec  CONTENT-HASH %s (sha256[:16] of pc30rdh3_gdec.py + "
        "mcfloor1e_dp_v2.py)" % content_hash())
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit).  No wall-clock datum (rule 5).")
    out("### mode = %s;  d = %d;  engine CACHE = %s" % (args.mode, d,
        "helper scratchpad (fresh build)" if args.mode == "hp" else "engine default"))
    out("### recursion working precision: %s" % (
        "workdps(%d), rounded to dps 30" % HP_DPS if args.mode == "hp" else "dps 30 (engine as committed)"))
    if args.mode != "hp":
        raise SystemExit("pc30rdh3_gdec runs mode hp only")
    gam = math.radians(41.4096)
    with mp.workdps(40):
        gap = mp.acos(mp.mpf(3) / 4) - mp.mpf(gam)
    out("GAMMA GATE: gamma = math.radians(41.4096) = %r rad;  arccos(3/4) - gamma = %s rad"
        " (tested, in words: gamma IS STRICTLY BELOW arccos(3/4))" % (gam, mp.nstr(gap, 6)))
    if not gap > 0:
        out("ABORT: gamma is not below the corner.")
        raise SystemExit(3)
    gh = gam / 2.0
    tab = E.tabof(d)

    # ---------------- table gate
    n = tab.n
    idx = set(np.unique(np.round(np.logspace(0, math.log10(n - 2), 380)).astype(int)).tolist())
    jg = int(np.searchsorted(tab.th, gh))
    idx.update([jg - 1, jg, jg + 1])
    sg = tab.sigma_mp(gh)
    for m in (3, d):
        s = float(m * sg)
        js = int(np.searchsorted(tab.cum, s))
        idx.update([js - 2, js - 1, js, js + 1])
    idx = sorted(j for j in idx if 1 <= j <= n - 2)
    with mp.workdps(600):
        tot = _I_ORIG(d - 2, mp.pi)
        bad, worst = 0, 0.0
        first_bad_th = None
        for j in idx:
            ref = _I_ORIG(d - 2, mp.mpf(float(tab.th[j]))) / tot
            lo, hi = mp.mpf(float(tab.cum_lo[j])), mp.mpf(float(tab.cum_hi[j]))
            if not (lo <= ref <= hi):
                bad += 1
                if first_bad_th is None or tab.th[j] > first_bad_th:
                    first_bad_th = float(tab.th[j])
                ex = float(max(lo - ref, ref - hi))
                worst = max(worst, ex)
    out("TABLE GATE: %d sampled nodes of CapTable(%d) (log-spaced index 1..%d, plus the nodes at"
        " gamma/2 and at the start abscissa for m = 3 and m = d)." % (len(idx), d, n - 2))
    out("  tested, in words: the true sigma_cap (same recursion at workdps(600)) LIES INSIDE"
        " the table's [cum_lo, cum_hi].")
    out("  violations: %d;  largest absolute excursion outside the bracket: %.3e;"
        "  largest theta with a violation: %s rad"
        % (bad, worst, "none" if first_bad_th is None else "%.6f" % first_bad_th))
    if args.mode == "hp" and bad:
        out("ABORT: the hp table violates its own bracket.")
        raise SystemExit(2)

    # ---------------- the decision column
    out("")
    out("TESTED INEQUALITY, IN WORDS: (Z*_lo - slop_cert)/T(d) IS >= 1  (the nC1 column).")
    TT = float(E.T_of(d))
    out("T(%d) = %.10f" % (d, TT))
    out("HELD on every line: L_min 2.00, hole NONE (dp t=None), obtuse c = 1 ('true'), gamma = "
        "math.radians(41.4096), nx 1200, nU 2400, fw_nsub 64, lever a OFF, lever b ON, FW ON, mode cert.")
    out("@REC fields: d m cap z slop_cert margin jstart j0 fw_floormax fw_conflict "
        "seg U0 floor_idx_sha16")
    for cap in (False, True):
        ker = E.Kernel(d, 2.0, cap, "true")
        for m in range(3, d + 1):
            try:
                r = E.dp(d, m, gam, None, ker, tab, mode="cert", nx=1200, nU=2400,
                         lever_a=False, lever_b=True, fw=True, fw_nsub=64)
            except ValueError as ex:
                out("  m=%d cap=%d ENGINE REFUSED: %s" % (m, int(cap), ex))
                continue
            if not (r["z"] < INFEASIBLE_ABOVE) or not (r["slop_cert"] < INFEASIBLE_ABOVE):
                out("  m=%d cap=%d REFUSED-INFEASIBLE (BIG sentinel) z=%r slop=%r"
                    % (m, int(cap), r["z"], r["slop_cert"]))
                continue
            fi = E.fw_floor_idx(d, m, gam, 1200, 2400, tab, 64)
            fsha = hashlib.sha256(np.ascontiguousarray(fi, dtype=np.int64).tobytes()).hexdigest()[:16]
            mg = (r["z"] - r["slop_cert"]) / TT
            out("@REC\t%d\t%d\t%d\t%r\t%r\t%r\t%d\t%d\t%d\t%d\t%r\t%r\t%s" % (
                d, m, int(cap), r["z"], r["slop_cert"], mg, r["jstart"], r["j0"],
                r["fw_floormax"], r["fw_conflict"], r["seg"], r["U0"], fsha))
    out("SCOPE: d = %d alone; m in [3, %d] every integer; both far caps; the held settings above." % (d, d))
    out("DONE -- pc30rdh3_gdec terminal marker.")
    with open(args.out, "w") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
