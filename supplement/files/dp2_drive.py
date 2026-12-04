#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""dp2_drive.py -- the row driver for lane dp2's independent DP+FW engine.
NOT AN ENGINE: every certified number below is dp2_engine.row()'s own Z*_lo
and slop; this file only chooses cells, looks up the OLD lineage's committed
value for the same cell (from chain/dp2h1_rows.tsv, helper dp2h1's parse of
the committed records -- strings copied, never recomputed) and prints both.

One shard per dimension: `dp2_drive.py --d D` writes chain/dp2_rows_dD.txt.
Blocks (finalaudit_AUDIT.md sec 6 rows C3, C8, C9, C11, plus rulers):
  CERTDP1   certdp1's m1 rows (committed obtuse, levers OFF)           ruler
  S1        certdp2 one-species rows, levers OFF, c = 1                 ruler
  G2GATE    the 17 cells rvw4read compared prover1 vs certdp2          ruler
  G1        gapfill18 G1 nC0 (hole none, b ON, FW OFF)                 C3
  G1_nC1    the same cells with FW ON                                  C3 (display)
  FW_S13_*  band FW at d in [13, 22], sole-cover arities, 4 settings   C8
  FWD_*     band FWD at d in [8, 12], [d+1, m_ALL-1], 4 settings       C9
  FWGAP     gradelift_fwgap: d = 6 [10,14], d = 7 [9,14], 4 settings   C9
  GFRONT    mcfloor1e gfront 41.41 column, d = 6 [7,15], d = 7 [8,16]  C9
  NX3       (6, 9) at nx 4800, nU 38400, FW ON, b ON                   C9 (sole, +3.9e-6 T)
  LEVERAOFF gradelift_leveraoff (cap sqrt2, hole t2, b ON), d = 5, 6, 7  C11 at d = 5 [32, 35]
Work budget (rule 5): the row list is FIXED by this file; no wall-clock stop.
"""

import argparse
import csv
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dp2_engine as E   # noqa: E402  (the lane's own engine; hashed below)

TSV = os.path.join(HERE, "dp2h1_rows.tsv")
M_ALL = {8: 16, 9: 17, 10: 18, 11: 20, 12: 23}          # rvw4read L72 / dp2h1 sec 4.1
M1_LOW = {5: 17, 6: 16, 7: 16, 8: 17, 9: 18, 10: 20, 11: 23, 12: 28}   # certdp1
SOLE_FW = {13: (14, 18), 14: (15, 19), 15: (16, 20), 16: (17, 21), 17: (18, 22),
           18: (19, 23), 19: (20, 25), 20: (21, 24), 21: (22, 24), 22: (23, 24)}
G1_WIN = {6: (16, 38), 7: (17, 38)}
FWGAP = {6: (10, 14), 7: (9, 14)}
GFRONT = {6: (7, 15), 7: (8, 16)}
LEVERAOFF_WIN = {5: (6, 35), 6: (7, 38), 7: (8, 38)}


def driver_hash():
    h = hashlib.sha256()
    for fn in (os.path.abspath(__file__), os.path.join(HERE, "dp2_engine.py")):
        with open(fn, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def load_old():
    """(block, d, m, cap, hole, lever_b, fw, nx, nU) -> (value, z, slop, verdict, file, line)"""
    out = {}
    with open(TSV) as f:
        rows = [r for r in csv.reader((ln for ln in f if not ln.startswith("#")),
                                      delimiter="\t")]
    hdr = rows[0]
    ix = {k: i for i, k in enumerate(hdr)}
    for r in rows[1:]:
        if "hole-0 section" in r[ix["cell"]]:
            continue                      # the doubled half (leverread1 Q3)
        key = (r[ix["block"]], int(r[ix["d"]]), int(r[ix["m"]]), r[ix["cap"]],
               r[ix["hole"]], r[ix["lever_b"]], r[ix["fw"]], int(r[ix["nx"]]),
               int(r[ix["nU"]]), r[ix["L"]])
        if key in out:
            continue
        out[key] = (r[ix["value"]], r[ix["z"]], r[ix["slop"]], r[ix["verdict"]],
                    r[ix["source_file"]], r[ix["source_line"]])
    return out


def jobs_for(d):
    """Each job: (block, d, m, capped, hole, lever_b, fw, nx, nU, obtuse, old_key)."""
    J = []

    def add(block, m, capped, hole, lb, fw, nx=1200, nU=2400, obtuse="true",
            old_block=None):
        cap = "sqrt2" if capped else "none"
        hol = "t2" if hole else "none"
        J.append((block, d, m, capped, hole, lb, fw, nx, nU, obtuse,
                  (old_block or block, d, m, cap, hol, "ON" if lb else "OFF",
                   "ON" if fw else "OFF", nx, nU, "2.00")))

    if d in M1_LOW:
        for capped in (False, True):
            add("CERTDP1", M1_LOW[d], capped, True, False, False, obtuse="committed")
    if d in G1_WIN:
        lo, hi = G1_WIN[d]
        for m in range(lo, hi + 1):
            for capped in (False, True):
                add("G1", m, capped, False, True, False)
                add("G1_nC1", m, capped, False, True, True)
    if d in SOLE_FW:
        lo, hi = SOLE_FW[d]
        for m in range(lo, hi + 1):
            for capped in (False, True):
                for fw in (False, True):
                    for lb in (False, True):
                        blk = "FW_S13_C%db%d" % (int(fw), int(lb))
                        add(blk, m, capped, True, lb, fw)
    if d in M_ALL:
        for m in range(d + 1, M_ALL[d]):
            for capped in (False, True):
                for fw in (False, True):
                    for lb in (False, True):
                        blk = "FWD_C%db%d" % (int(fw), int(lb))
                        add(blk, m, capped, True, lb, fw)
    if d in FWGAP:
        lo, hi = FWGAP[d]
        for m in range(lo, hi + 1):
            for fw in (False, True):
                for lb in (False, True):
                    add("FWGAP", m, True, True, lb, fw)
    if d in GFRONT:
        lo, hi = GFRONT[d]
        for m in range(lo, hi + 1):
            for fw in (False, True):
                add("GFRONT", m, False, True, False, fw)
    if d in LEVERAOFF_WIN:
        lo, hi = LEVERAOFF_WIN[d]
        for m in range(lo, hi + 1):
            add("LEVERAOFF", m, True, True, True, False)
    if d == 6:
        add("NX3", 9, False, True, True, True, nx=4800, nU=38400,
            old_block="NX3_read")
    # rulers from the parsed table: S1 and G2GATE cells at this d
    old = load_old()
    for key in sorted(old):
        if key[0] in ("S1", "G2GATE_c2") and key[1] == d:
            _, dd, m, cap, hol, lb, fw, nx, nU, L = key
            add(key[0], m, cap == "sqrt2", hol == "t2", lb == "ON", fw == "ON",
                nx, nU)
    return J


def fmt_old(o):
    return "NA" if o is None else o[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--out", default=None)
    ap.add_argument("--only", default=None, help="comma list of blocks")
    a = ap.parse_args()
    d = a.d
    out = a.out or os.path.join(HERE, f"dp2_rows_d{d}.txt")
    old = load_old()
    jobs = jobs_for(d)
    if a.only:
        keep = set(a.only.split(","))
        jobs = [j for j in jobs if j[0] in keep]
    f = open(out, "w")

    def say(s=""):
        print(s, flush=True)
        f.write(s + "\n")
        f.flush()

    say("### dp2_drive  DRIVER+ENGINE CONTENT-HASH %s  (sha256[:16] over dp2_drive.py + dp2_engine.py)"
        % driver_hash())
    say("### ENGINE CONTENT-HASH %s  (dp2_engine.py alone; it imports no project-local module)"
        % E.content_hash())
    say("### OLD values: chain/dp2h1_rows.tsv (helper dp2h1, generator 550116d952590a3c), strings copied from the committed records.")
    say("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: generated.")
    say("### No wall-clock or environment datum in this file (rule 5).")
    say("### GRADE: every 'new' number is [certified] under dp2_engine.py's (A1)-(A4) and the validity of the")
    say("###        constraint set (EX)/(UB)/(LV)/(HL)/(FW) and Lemma LEN, which dp2_REPORT.md reads; a [certified]")
    say("###        row is a certified value of the DP's bound, not by itself a discharge of an obligation.")
    say("=" * 78)
    say("TESTED INEQUALITY, IN WORDS, EVERY ROW: the certified DP optimum Z*_lo MINUS its certified slop IS GREATER")
    say("THAN OR EQUAL TO T(d) (T taken at its upper float); CLEARS iff the rounded-down margin is >= 0.")
    ok, lines = E.orientation_gate(d)
    for ln in lines:
        say("  gate: " + ln)
    say("  ORIENTATION GATE: %s" % ("FIRES (pass)" if ok else "DID NOT FIRE -- ABORT"))
    if not ok:
        say("ABORT")
        sys.exit(2)
    tab = E.tabof(d)
    say("  cap-measure rulers at d = %d (rule 7, two kinds): |betainc - sin^n recursion @dps200| max %.3e; "
        "|betainc - quadrature| max %.3e  (threshold 1e-30, else the build aborts)"
        % (d, tab.verified[0], tab.verified[1]))
    say("  T(%d) upper float = %.17g;  gh_lo = %.17g (float64 <= arccos(3/4)/2; the old lineage's gh = %.17g)"
        % (d, E.T_hi(d), E.GH_LO, E.GH_FLOAT_OLD))
    say("HELD AT EVERY ROW (rule 19): L_min = 2.00; gamma = 2*gh_lo; lever a OFF (not implemented: no load-bearing row uses it);")
    say("  ceil_mode 'up' (the old lineage's ceiling rounding, so values are comparable); cap table n = 200001 at dps 40;")
    say("  FW nsub = 64 where FW is ON; obtuse c = 1 except block CERTDP1 (committed 2^(d/2), a ruler on certdp1's own terms).")
    say("VARIED: block, m, far cap, hole (t(2) / none), lever b, FW, (nx, nU) at NX3.")
    say("COLUMNS: block d m cap hole b FW nx nU | NEW (Z-slop)/T [this engine: exact first-band gap]  NEWoldform [the same z with the")
    say("  slop in the OLD first-band form, dU at band 0 -- the like-for-like column]  OLD value  (NEWoldform - OLD) | NEW verdict / OLD verdict |")
    say("  z slop slopOF seg(method) TV b0 gap0 dU q1om(what the dU form omits when gap0 > dU) j0 jstart fwconf floormax | old source")
    say("  The verdict is this engine's own (slop with the exact gap).  NEWoldform - OLD is expected = +seg(exact) - seg(old lower sum)")
    say("  over T, i.e. a few 1e-7 .. 1e-5, POSITIVE; any other size or sign is a finding.")
    say("=" * 78)
    n_agree = n_cmp = n_verd_mismatch = 0
    worst = 0.0
    for (block, dd, m, capped, hole, lb, fw, nx, nU, obtuse, okey) in jobs:
        r = E.row(dd, m, 2.0, capped, hole, nx, nU, lb, fw, 64, obtuse)
        o = old.get(okey)
        oldv = fmt_old(o)
        diff = "NA"
        flag = ""
        if o is not None and oldv not in ("NA", ""):
            dv = r["ratio_oldform"] - float(oldv)
            diff = "%+.3e" % dv
            n_cmp += 1
            dp_old = len(oldv.split(".")[1]) if "." in oldv else 6
            tol = 0.5 * 10 ** (-dp_old) + 2e-5
            if abs(dv) <= tol:
                n_agree += 1
            else:
                flag = " **DIFF>%.0e" % tol
            worst = max(worst, abs(dv))
            ov = o[3]
            oc = ("?" if ov.startswith("Zcmp") else
                  ("CLEARS" if ov.startswith("CLEARS") else
                   ("FAILS" if ("not" in ov.lower() or ov.startswith("DOES NOT")) else "?")))
            if oc in ("CLEARS", "FAILS") and oc != r["verdict"]:
                n_verd_mismatch += 1
                flag += " **VERDICT-MISMATCH"
        say("%-12s %2d %3d %-5s %-4s %-3s %-3s %5d %6d | NEW %.9f  NEWoldform %.9f  OLD %-12s %s%s | %s / %s | z=%.12f slop=%.6e slopOF=%.6e seg=%.12f(%s) TV=%.6f b0=%.6f gap0=%.4e dU=%.4e q1om=%.2e j0=%d jstart=%d fwconf=%d floormax=%d | %s"
            % (block, dd, m, "sqrt2" if capped else "none", "t2" if hole else "none",
               "ON" if lb else "OFF", "ON" if fw else "OFF", nx, nU, r["ratio"],
               r["ratio_oldform"], oldv,
               diff, flag, r["verdict"], (o[3] if o else "NA"), r["z"], r["slop_cert"], r["slop_oldform"],
               r["seg"], r["seg_method"], r["TV"], r["b0"], r["gap0"], r["dU"],
               r["q1_omitted_term"], r["j0"], r["jstart"], r["fw_conflict"],
               r["floor_max"], ("%s:%s" % (o[4], o[5]) if o else "no old row")))
    say("=" * 78)
    say("SHARD SUMMARY d = %d: %d rows run; %d compared with an OLD value (NEWoldform vs OLD); %d agree within the record's rounding + 2e-5; "
        "worst |new - old| = %.3e; verdict mismatches: %d.  Range: the blocks and arities listed in dp2_drive.jobs_for(%d)."
        % (d, len(jobs), n_cmp, n_agree, worst, n_verd_mismatch, d))
    say("DONE -- dp2_drive terminal marker, d = %d." % d)
    f.close()


if __name__ == "__main__":
    main()
