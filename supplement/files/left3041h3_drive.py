#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""left3041h3_drive.py -- the row driver for helper left3041h3 (lane left3041).
NOT AN ENGINE: every certified number below is chain/dp2_engine.py's own
row() (Z*_lo and slop), imported READ-ONLY and UNMODIFIED (its content hash is
printed on line 2 and must read 16fda0e3093b5fc5).  This file chooses cells,
reads the OLD lineage's committed value/verdict for the same cell straight from
the committed record (strings copied, never recomputed) and prints both.

Object: the DP rows that paper/OUTLINE-v2.md L246 and paper/paperolh2_REPORT.md
R14-2 name as ONE lineage at d in [8, 18]:
  FLAT    d in [8, 12], m in [m1+1, m*_d - 1];  d in [13, 18], m in [m1, m*_d - 1]   (93 cells)
  POINTED the same windows from FWmax(d)+1 (gradelift_leveraoff alone)               (110 cells)
Blocks, each at the settings of the OLD record it is compared with:
  LVOFF  gradelift_leveraoff.txt: L 2.00, cap sqrt2, hole t(2), c = 1, lever a OFF,
         lever b ON, FW OFF, nx 1200, nU 2400.  OLD value (6 dp) and verdict per m.
         Run on the record's WHOLE window [d+1, m*_d - 1] (so FAILING rows are
         compared too); the in-scope flags mark the 110 / 93 cells.
  CD1    certdp1_sweep_d{8..12}.txt: committed obtuse c (2^(d/2)), levers OFF,
         hole t(2), FW OFF, both far caps, nx 1200, nU 2400.  The record prints a
         VALUE only at m1 (4 dp) and a VERDICT at every m in [d+1, 60] through its
         residue string; run on [d+1, m*_d - 1].
  CD2R   certdp2_residue_d{13..18}.txt runs lever a ON, which dp2_engine does NOT
         implement.  This block runs the SAME cell with lever a OFF (cap none,
         hole t(2), c = 1, b ON) -- a DIFFERENT OBJECT, one constraint weaker, so
         a lever-a-OFF bound is <= the lever-a-ON one (a CLEARS here implies a
         CLEARS there, not conversely).  Compared at VERDICT grade only (the
         record prints no per-m value); gradelift_leveraoff's own ablation
         prices lever a at <= 4.5e-14 T on these windows.
Work budget (rule 5): the row list is FIXED by this file; no wall-clock stop.
Usage: python3 -u left3041h3_drive.py --d D   ->  chain/left3041h3_rows_dD.txt
"""

import argparse
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dp2_engine as E   # noqa: E402  (READ-ONLY; hashed below)

ENGINE_HASH_EXPECTED = "16fda0e3093b5fc5"

# m*_d: polkproof_levy.txt L42-66 (column m*_d at gamma = 41.41 deg)
MSTAR = {8: 37, 9: 35, 10: 34, 11: 32, 12: 31, 13: 29, 14: 28, 15: 28, 16: 27,
         17: 26, 18: 26}
# m1 at L_min = 2.000: certdp1_sweep_d{8..12}.txt L16-17, certdp2_residue_d{13..18}.txt L10-11
M1 = {8: 17, 9: 18, 10: 20, 11: 23, 12: 28, 13: 19, 14: 20, 15: 21, 16: 22,
      17: 23, 18: 24}
# FWmax(d): the largest sole-cover FW arity -- FWD [d+1, m_ALL-1] at d in [8, 12]
# (m_ALL = 16, 17, 18, 20, 23: rvw4read L72), band FW S13 at d in [13, 18]
# (fah3_REPORT.md sec 4 table; dp2_drive.SOLE_FW)
FWMAX = {8: 15, 9: 16, 10: 17, 11: 19, 12: 22, 13: 18, 14: 19, 15: 20, 16: 21,
         17: 22, 18: 23}


def flat_in(d, m):
    lo = M1[d] + 1 if d <= 12 else M1[d]
    return lo <= m <= MSTAR[d] - 1


def pointed_in(d, m):
    return FWMAX[d] + 1 <= m <= MSTAR[d] - 1


def driver_hash():
    h = hashlib.sha256()
    for fn in (os.path.abspath(__file__), os.path.join(HERE, "dp2_engine.py")):
        with open(fn, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------- OLD records

def old_leveraoff(d):
    """{m: (value_string, verdict, 'file:line')} from gradelift_leveraoff.txt."""
    fn = "gradelift_leveraoff.txt"
    out = {}
    cur = None
    with open(os.path.join(HERE, fn)) as f:
        for i, ln in enumerate(f, 1):
            mh = re.match(r"## d = (\d+)\.", ln)
            if mh:
                cur = int(mh.group(1))
                if cur == d:
                    assert "cap sqrt2, hole t(2), obtuse 'true', lever b ON, lever a OFF, nx 1200, nU 2400" in ln, \
                        "OLD record header settings differ from the block's settings"
                continue
            if cur != d:
                continue
            mk = re.match(r"\s+k =\s+(\d+)\s+\(Z\*_lo - slop\)/T = ([0-9.]+)\s+(CLEARS|does not clear)", ln)
            if mk:
                out[int(mk.group(1))] = (mk.group(2),
                                         "CLEARS" if mk.group(3) == "CLEARS" else "FAILS",
                                         "%s:%d" % (fn, i))
    return out


def parse_residue(s):
    """'[9,16]' / '-' / '9' / '[9,11] 14' -> set of ints."""
    s = s.strip()
    out = set()
    if s in ("-", "EMPTY"):
        return out
    for a, b in re.findall(r"\[(\d+),(\d+)\]", s):
        out.update(range(int(a), int(b) + 1))
    for tok in re.sub(r"\[\d+,\d+\]", " ", s).replace(",", " ").split():
        out.add(int(tok))
    return out


def old_certdp1(d, capped):
    """(m1, value_at_m1 string, residue set, 'file:line') from certdp1_sweep_dD.txt, L_min 2.000."""
    fn = "certdp1_sweep_d%d.txt" % d
    with open(os.path.join(HERE, fn)) as f:
        for i, ln in enumerate(f, 1):
            p = ln.split()
            if len(p) >= 10 and p[0] == str(d) and p[1] == "2.000" and p[2] == str(capped):
                return int(p[4]), p[7], parse_residue(" ".join(p[9:])), "%s:%d" % (fn, i)
    raise KeyError(fn)


def old_certdp2r(d, capped):
    fn = "certdp2_residue_d%d.txt" % d
    with open(os.path.join(HERE, fn)) as f:
        for i, ln in enumerate(f, 1):
            p = ln.split()
            if len(p) >= 8 and p[0] == str(d) and p[1] == "2.000" and p[2] == str(capped):
                return int(p[4]), parse_residue(" ".join(p[7:])), "%s:%d" % (fn, i)
    raise KeyError(fn)


# ------------------------------------------------------------------- jobs

def jobs_for(d):
    """(block, m, capped, lever_b, obtuse, old_value, old_verdict, old_src)."""
    J = []
    lo, hi = d + 1, MSTAR[d] - 1
    lv = old_leveraoff(d)
    for m in range(lo, hi + 1):
        o = lv.get(m)
        J.append(("LVOFF", m, True, True, "true",
                  o[0] if o else None, o[1] if o else None, o[2] if o else "no old row"))
    if d <= 12:
        for capped in (False, True):
            m1, v1, res, src = old_certdp1(d, capped)
            for m in range(lo, hi + 1):
                J.append(("CD1", m, capped, False, "committed",
                          v1 if m == m1 else None,
                          "FAILS" if m in res else "CLEARS", src + " (residue %s, m1 %d)" % (
                              "-" if not res else "[%d..%d]" % (min(res), max(res)), m1)))
    else:
        m1, res, src = old_certdp2r(d, False)
        for m in range(lo, hi + 1):
            J.append(("CD2R", m, False, True, "true", None,
                      "FAILS" if m in res else "CLEARS",
                      src + " (residue %s, m1 %d; OLD lever a ON, NEW lever a OFF)" % (
                          "-" if not res else "[%d..%d]" % (min(res), max(res)), m1)))
    return J


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    d = a.d
    out = a.out or os.path.join(HERE, "left3041h3_rows_d%d.txt" % d)
    eh = E.content_hash()
    jobs = jobs_for(d)
    f = open(out, "w")

    def say(s=""):
        print(s, flush=True)
        f.write(s + "\n")
        f.flush()

    say("### left3041h3_drive  DRIVER+ENGINE CONTENT-HASH %s  (sha256[:16] over left3041h3_drive.py + dp2_engine.py)"
        % driver_hash())
    say("### ENGINE CONTENT-HASH %s  (dp2_engine.py alone; it imports no project-local module; expected %s)"
        % (eh, ENGINE_HASH_EXPECTED))
    if eh != ENGINE_HASH_EXPECTED:
        say("ABORT: engine hash is not the one dp2 committed")
        f.close()
        sys.exit(3)
    say("### OLD values/verdicts: read by this driver from the committed records named on each row (strings copied).")
    say("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: generated.")
    say("### No wall-clock or environment datum in this file (rule 5).")
    say("### GRADE: every NEW number is [certified] under dp2_engine.py's (A1)-(A4) and the validity of the constraint set")
    say("###        and Lemma LEN (dp2_REPORT.md sec 1); a certified row is a certified value of the DP's bound.")
    say("=" * 78)
    say("TESTED INEQUALITY, IN WORDS, EVERY ROW: the certified DP optimum Z*_lo MINUS its certified slop IS GREATER")
    say("THAN OR EQUAL TO T(d) (T at its upper float); CLEARS iff the rounded-down margin is >= 0.")
    ok, lines = E.orientation_gate(d)
    for ln in lines:
        say("  gate: " + ln)
    say("  ORIENTATION GATE: %s" % ("FIRES (pass)" if ok else "DID NOT FIRE -- ABORT"))
    if not ok:
        say("ABORT")
        f.close()
        sys.exit(2)
    tab = E.tabof(d)
    say("  cap-measure rulers at d = %d (two kinds): |betainc - sin^n recursion @dps200| max %.3e; |betainc - quadrature| max %.3e"
        % (d, tab.verified[0], tab.verified[1]))
    say("  T(%d) upper float = %.17g;  gh_lo = %.17g" % (d, E.T_hi(d), E.GH_LO))
    say("WINDOWS at d = %d: record window [%d, %d]; m1 = %d; FWmax = %d; m*_d = %d; FLAT in-scope [%d, %d]; POINTED in-scope [%d, %d]"
        % (d, d + 1, MSTAR[d] - 1, M1[d], FWMAX[d], MSTAR[d], M1[d] + 1 if d <= 12 else M1[d],
           MSTAR[d] - 1, FWMAX[d] + 1, MSTAR[d] - 1))
    say("HELD AT EVERY ROW (rule 19): L_min = 2.00; gamma = 2*gh_lo; lever a OFF (dp2_engine has none); FW OFF; ceil_mode 'up';")
    say("  cap table n = 200001 at dps 40; nx = 1200; nU = 2400; hole t(2) = (2/sqrt3 - 1)/2.")
    say("VARIED: block (LVOFF: cap sqrt2, c = 1, b ON | CD1: committed c, b OFF, both caps | CD2R: cap none, c = 1, b ON), m.")
    say("COLUMNS: block d m cap obtuse b | inF inP (in-scope flat / pointed) | NEW (own slop, exact first-band gap)  NEWoldform")
    say("  (the slop with dU at band 0, the OLD form: the like-for-like column) | OLD value | NEWoldform - OLD | NEW / OLD verdict |")
    say("  z slop slopOF seg(method) TV b0 gap0 dU q1om j0 jstart | old source")
    say("=" * 78)
    for (block, m, capped, lb, obt, ov, overd, src) in jobs:
        r = E.row(d, m, 2.0, capped, True, 1200, 2400, lb, False, 64, obt)
        diff = "NA"
        if ov is not None:
            diff = "%+.3e" % (r["ratio_oldform"] - float(ov))
        say("ROW %-5s %2d %3d %-5s %-9s %-3s | inF=%d inP=%d | NEW %.9f  NEWoldform %.9f | OLD %-9s | %s | %s / %s | "
            "z=%.12f slop=%.6e slopOF=%.6e seg=%.12f(%s) TV=%.6f b0=%.6f gap0=%.4e dU=%.4e q1om=%.2e j0=%d jstart=%d | %s"
            % (block, d, m, "sqrt2" if capped else "none", obt, "ON" if lb else "OFF",
               int(flat_in(d, m)), int(pointed_in(d, m)), r["ratio"], r["ratio_oldform"],
               ov if ov is not None else "NA", diff, r["verdict"], overd or "NA",
               r["z"], r["slop_cert"], r["slop_oldform"], r["seg"], r["seg_method"], r["TV"],
               r["b0"], r["gap0"], r["dU"], r["q1_omitted_term"], r["j0"], r["jstart"], src))
    say("=" * 78)
    say("SHARD SUMMARY d = %d: %d rows run (blocks and arities: left3041h3_drive.jobs_for(%d))." % (d, len(jobs), d))
    say("DONE -- left3041h3_drive terminal marker, d = %d." % d)
    f.close()


if __name__ == "__main__":
    main()
