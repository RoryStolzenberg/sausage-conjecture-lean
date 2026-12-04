#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""mcleanh3_drive.py -- dp2_engine.py at gamma_dec on the float-gamma primary
rows of the paper's Table tab:rows at d <= 29 (items D6 and D7 of
paper/tex/draft2-decisions.md sec B).  Helper mcleanh3 of lane mclean.
Registry shard chain/registry.d/dp2-gdec-float-gamma-rows-d5-29--mcleanh3.md
(committed before this file, rule 12).

NOT AN ENGINE.  Every certified number below is dp2_engine.row()'s own Z*_lo
and its own certified slop (chain/dp2_engine.py, imported READ-ONLY and
UNMODIFIED; its content hash is checked at start and the run ABORTS on any
other).  This file chooses the rows, passes gh = gamma_dec / 2, reads the OLD
committed value of each row from the record named on the row (strings copied),
and prints both.

WHY gamma_dec.  The old rows ran at gamma_f = math.acos(0.75), which is
5.3e-17 rad ABOVE arccos(3/4).  gamma_dec = math.radians(41.4096) is 3.86e-7 rad
BELOW it.  A row at separation 2*gh bounds every code separated by at least
2*gh (dp2_REPORT.md sec 1.3, sec 1.8), so a row at gh <= arccos(3/4)/2 bounds
every arccos(3/4)-code with no rounding-absorption argument.  The driver checks
gh <= arccos(3/4)/2 in mpmath at 40 digits and REFUSES otherwise; the check is
fed the old float gh (acos(0.75)/2, which is ABOVE the corner by 2.7e-17) as a
plant on every shard and must refuse it.

WHY dp2.  dp2_engine charges the EXACT start gap u_0 - U_{j_start} at node 0
(dp2_REPORT.md sec 1.5), which is what Lemma B.3 (lem:dp-sound) charges; the
first-lineage engines charged dU there.

Families (one shard each; the row list is FIXED here -- rule 5, work budget):
  G23   --d D   gapfill18_G23_dDD.txt nC1 column: L 2.00, hole NONE, FW ON,
                lever b ON, nx 1200, nU 2400, both far caps.  Arities: the
                paper's G23 ranges (G23_RANGE below).
  D5S1          soakstock14_fw_d5.txt C1b1 column: (5, 13..15) L 2.00 both
                caps; (5, 10..11) L 2.04 and (5, 7..9) L 2.10, both caps (the
                paper's kernel is the CAPPED one at L > 2), hole t(L);
                wrest_cap5_fwcap.txt (5, 6) L 2.20 hole t(2.20), both caps.
  NX5           soakstock21_nx56_NX5_d5_m12_nU9600.txt: (5, 12) nU 9600,
                hole t(2), FW ON; nx 9600 b ON, nx 1200 b OFF, nx 1200 b ON;
                both caps.
  NX3           soakstock20_nx3_d6_nU38400.txt L125: (6, 9) nx 9600, nU 38400,
                hole t(2), FW ON, b ON, cap none.
With --gshift every row is ALSO run at dp2's default gh_lo = f_down(gamma*/2)
(the float just below the corner), and NEW(gamma_dec) - NEW(gh_lo) is printed:
the gamma shift alone, displayed beside the reduced quantity (rule 13).
"""

import argparse
import hashlib
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCR = ("/tmp/claude-1000/-home-rory-Documents-GitHub-sandbox-2026-math/"
       "f51f30ff-ccfd-4237-aac1-5ebd8b4e387f/scratchpad/mcleanh3/dp2_cache")
os.environ.setdefault("DP2_CACHE", SCR)          # private cache (rule 3)
sys.path.insert(0, HERE)
import mpmath as mp                               # noqa: E402
import dp2_engine as E                            # noqa: E402  READ-ONLY

ENGINE_HASH_EXPECTED = "16fda0e3093b5fc5"
GH_DEC = math.radians(41.4096) / 2.0              # gamma_dec / 2, exact halving
GH_OLD = math.acos(0.75) / 2.0                    # the old lineage's gh (plant)

# the paper's G23 ranges (tab:rows; draft2h3_ROWS.md sec 1)
G23_RANGE = {}
for _d in range(23, 30):
    G23_RANGE[_d] = (4, 23)
for _d in range(14, 23):
    G23_RANGE[_d] = (4, _d)
for _d in (11, 12, 13):
    G23_RANGE[_d] = (5, _d)
G23_RANGE[10] = (6, 10)
G23_RANGE[8] = (7, 8)
G23_RANGE[9] = (7, 9)


def driver_hash():
    """rule 15: sha256[:16] over this file plus dp2_engine.py, the only
    project-local module it imports (dp2_engine imports none)."""
    h = hashlib.sha256()
    for fn in (os.path.abspath(__file__), os.path.join(HERE, "dp2_engine.py")):
        with open(fn, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def gh_ok(gh):
    """True iff the float gh satisfies 2*gh <= arccos(3/4) EXACTLY (mpmath,
    40 digits; the float is exact in mpmath).  Returns (ok, 2*gh - gamma0)."""
    with mp.workdps(40):
        g0 = mp.acos(mp.mpf(3) / 4)
        diff = 2 * mp.mpf(gh) - g0
        return bool(diff <= 0), diff


# ------------------------------------------------------------ OLD-record parsers
# Each returns {key: (value_string, verdict_string, "file:line", extra)} with the
# strings COPIED from the record.  A missing key is absence (None), never a number.

def old_g23(d):
    fn = "chain/gapfill18_G23_d%02d.txt" % d
    out = {}
    with open(os.path.join(HERE, os.path.basename(fn))) as f:
        for ln, line in enumerate(f, 1):
            if not line.startswith("@ROW\tG23\t"):
                continue
            p = line.rstrip("\n").split("\t")
            # @ROW G23 d m L cap nU tC0 tC1 nC0 nC1 +C +H +b zT sT EX FWb cf clears
            if int(p[2]) != d or p[4] != "2.00" or p[6] != "2400":
                continue
            key = (int(p[3]), p[5] == "1")
            if key in out:
                continue
            verdict = "CLEARS" if "nC1" in p[19] else "FAILS"
            out[key] = (p[10], verdict, "%s:%d" % (fn, ln),
                        "zT=%s sT=%s FWb=%s cf=%s" % (p[14], p[15], p[17], p[18]))
    return out


def old_s1_d5():
    fn = "chain/soakstock14_fw_d5.txt"
    out = {}
    hdr = re.compile(r"^--- hole t\(L_min\);\s+far cap (none|sqrt2);\s+L_min = ([0-9.]+) ---")
    sec = None
    with open(os.path.join(HERE, os.path.basename(fn))) as f:
        for ln, line in enumerate(f, 1):
            m = hdr.match(line)
            if m:
                sec = (m.group(1) == "sqrt2", m.group(2))
                continue
            if line.startswith("---") or line.startswith("=="):
                sec = None
                continue
            if sec is None:
                continue
            t = line.split()
            if len(t) >= 6 and t[0].isdigit():
                mm = int(t[0])
                c1b1 = t[4]
                clears = line.split("|")[-1]
                verdict = "CLEARS" if "C1b1" in clears else "FAILS"
                key = (mm, sec[1], sec[0])
                if key not in out:
                    out[key] = (c1b1, verdict, "%s:%d" % (fn, ln), "C1b1 column")
    return out


def old_wrest():
    fn = "chain/wrest_cap5_fwcap.txt"
    out = {}
    pat = re.compile(r"^\s+6\s+2\.20\s+41\.4096\s+\|\s+([0-9.]+)\s+(\S+)\s+\|\s+([0-9.]+)\s+(\S+)")
    with open(os.path.join(HERE, os.path.basename(fn))) as f:
        for ln, line in enumerate(f, 1):
            m = pat.match(line)
            if m and (6, "2.20", True) not in out:
                out[(6, "2.20", True)] = (m.group(1), m.group(2), "%s:%d" % (fn, ln),
                                          "capped column")
                out[(6, "2.20", False)] = (m.group(3), m.group(4), "%s:%d" % (fn, ln),
                                           "uncapped column")
    return out


def _nxline(fn, tag, d, m):
    pat = re.compile(r"^\s+%s\s+d=%d\s+m=%d\s+nx=(\d+)\s+nU=(\d+)\s+cap=(none|sqrt2)\s+FW=on\s+"
                     r"b=(on|off)\s+a=off\s+hole=t\(L\).*\|\s+([0-9.]+)\s+\|\s+(CLEARS|does not clear)"
                     % (tag, d, m))
    out = {}
    with open(os.path.join(HERE, os.path.basename(fn))) as f:
        for ln, line in enumerate(f, 1):
            mm = pat.match(line)
            if mm:
                key = (int(mm.group(1)), int(mm.group(2)), mm.group(3) == "sqrt2",
                       mm.group(4) == "on")
                if key not in out:
                    out[key] = (mm.group(5), "CLEARS" if mm.group(6) == "CLEARS" else "FAILS",
                                "%s:%d" % (fn, ln), "")
    return out


def old_nx5():
    return _nxline("chain/soakstock21_nx56_NX5_d5_m12_nU9600.txt", "nx5", 5, 12)


def old_nx3():
    return _nxline("chain/soakstock20_nx3_d6_nU38400.txt", "d6corner", 6, 9)


# ------------------------------------------------------------------- the jobs

def jobs(fam, d):
    """(label, d, m, L, capped, hole, nx, nU, lever_b, fw, oldkey, oldtable)"""
    J = []
    if fam == "G23":
        lo, hi = G23_RANGE[d]
        old = old_g23(d)
        for m in range(lo, hi + 1):
            for cap in (False, True):
                J.append(("G23", d, m, 2.0, cap, False, 1200, 2400, True, True,
                          (m, cap), old))
    elif fam == "D5S1":
        old = old_s1_d5()
        oldw = old_wrest()
        for (L, Ls, ms) in ((2.00, "2.00", (13, 14, 15)), (2.04, "2.04", (10, 11)),
                            (2.10, "2.10", (7, 8, 9))):
            for m in ms:
                for cap in (True, False):
                    J.append(("S1FW", 5, m, L, cap, True, 1200, 2400, True, True,
                              (m, Ls, cap), old))
        for cap in (True, False):
            J.append(("WREST", 5, 6, 2.20, cap, True, 1200, 2400, True, True,
                      (6, "2.20", cap), oldw))
    elif fam == "NX5":
        old = old_nx5()
        for (nx, lb) in ((9600, True), (1200, False), (1200, True)):
            for cap in (False, True):
                J.append(("NX5", 5, 12, 2.0, cap, True, nx, 9600, lb, True,
                          (nx, 9600, cap, lb), old))
    elif fam == "NX3":
        old = old_nx3()
        J.append(("NX3", 6, 9, 2.0, False, True, 9600, 38400, True, True,
                  (9600, 38400, False, True), old))
    else:
        raise SystemExit("unknown family %r" % fam)
    return J


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fam", required=True, choices=["G23", "D5S1", "NX5", "NX3"])
    ap.add_argument("--d", type=int, default=None)
    ap.add_argument("--gshift", action="store_true")
    ap.add_argument("--out", default=None)
    ap.add_argument("--limit", type=int, default=None, help="timing probe only")
    a = ap.parse_args()
    if a.fam == "G23" and a.d not in G23_RANGE:
        raise SystemExit("G23 needs --d in %s" % sorted(G23_RANGE))
    d = a.d if a.fam == "G23" else {"D5S1": 5, "NX5": 5, "NX3": 6}[a.fam]
    tag = "%s_d%d" % (a.fam, d) if a.fam == "G23" else a.fam
    out = a.out or os.path.join(HERE, "mcleanh3_rows_%s.txt" % tag)
    f = open(out, "w")

    def say(s=""):
        print(s, flush=True)
        f.write(s + "\n")
        f.flush()

    eh = E.content_hash()
    say("### mcleanh3_drive  DRIVER+ENGINE CONTENT-HASH %s  (sha256[:16] over mcleanh3_drive.py + dp2_engine.py)"
        % driver_hash())
    say("### ENGINE CONTENT-HASH %s  (dp2_engine.py alone; it imports no project-local module; expected %s)"
        % (eh, ENGINE_HASH_EXPECTED))
    if eh != ENGINE_HASH_EXPECTED:
        say("ABORT: engine hash mismatch")
        sys.exit(3)
    say("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: generated.")
    say("### No wall-clock or environment datum in this file (rule 5).  Family %s, d = %d." % (a.fam, d))
    say("### GRADE: every NEW number is [certified] under dp2_engine.py's (A1)-(A4) and the validity of the constraint")
    say("###        set and Lemma LEN (dp2_REPORT.md sec 1).  OLD numbers are strings copied from the record named on")
    say("###        each row.  A certified row is a certified value of the DP's bound.")
    say("=" * 78)
    # --- the gamma gate, with its plant
    ok_dec, diff_dec = gh_ok(GH_DEC)
    ok_old, diff_old = gh_ok(GH_OLD)
    say("GAMMA GATE (tested in words: 2*gh is LESS THAN OR EQUAL TO arccos(3/4), exactly, at 40 digits):")
    say("  gh passed      = %r  (= math.radians(41.4096)/2)  2*gh - arccos(3/4) = %s -> %s"
        % (GH_DEC, mp.nstr(diff_dec, 6), "ADMITTED" if ok_dec else "REFUSED"))
    say("  PLANT: old gh  = %r  (= math.acos(0.75)/2)      2*gh - arccos(3/4) = %s -> %s (must be REFUSED)"
        % (GH_OLD, mp.nstr(diff_old, 6), "ADMITTED" if ok_old else "REFUSED"))
    say("  dp2 gh_lo      = %r  (f_down(arccos(3/4)/2), used by dp2_rows_d* and left3041h3_rows_d*): %s"
        % (E.GH_LO, "ADMITTED" if gh_ok(E.GH_LO)[0] else "REFUSED"))
    if not ok_dec or ok_old:
        say("ABORT: gamma gate did not fire as required")
        sys.exit(4)
    say("  GAMMA GATE: FIRES (pass)")
    # --- the verdict orientation gate (dp2's own, BIG and NaN included)
    say("TESTED INEQUALITY, IN WORDS, EVERY ROW: the certified DP optimum Z*_lo MINUS its certified slop IS GREATER")
    say("THAN OR EQUAL TO T(d) (T at its upper float); CLEARS iff the rounded-down margin is >= 0.")
    ok, lines = E.orientation_gate(d)
    for ln in lines:
        say("  gate: " + ln)
    say("  ORIENTATION GATE: %s" % ("FIRES (pass)" if ok else "DID NOT FIRE -- ABORT"))
    if not ok:
        say("ABORT")
        sys.exit(2)
    tab = E.tabof(d)
    say("  cap-measure rulers at d = %d (two kinds; the build ABORTS above 1e-30 and on a table node outside its"
        " bracket vs the dps-200 recursion at 16 nodes): |betainc - sin^n recursion @dps200| max %.3e;"
        " |betainc - quadrature| max %.3e  -> PASSED" % (d, tab.verified[0], tab.verified[1]))
    say("  T(%d) upper float = %.17g" % (d, E.T_hi(d)))
    say("HELD AT EVERY ROW (rule 19; also printed in [...] on every row): obtuse c = 1 ('true'); lever a OFF (dp2_engine")
    say("  has none); ceil_mode 'up'; cap table n = 200001 at dps 40; FW nsub = 64; gh = gamma_dec/2 (above).")
    say("VARIED in this shard: m, far cap%s." % {"G23": "", "D5S1": ", L_min (2.00/2.04/2.10/2.20) and with it t(L)",
                                                 "NX5": ", nx, lever b", "NX3": ""}[a.fam])
    say("COLUMNS: label d m L cap | NEW (Z-slop)/T at gamma_dec [exact first-band gap]  eps=NEW-1  margin/T | NEWoldform"
        " [slop with dU at band 0] | OLD (copied) | NEW-OLD  NEWoldform-OLD | gshift = NEW(gamma_dec) - NEW(gh_lo) |"
        " NEW verdict / OLD verdict | z slop seg gap0 dU q1om j0 jstart floormax fwconf | old source [held]")
    say("=" * 78)
    J = jobs(a.fam, d)
    if a.limit:
        J = J[:a.limit]
    n = n_fail = n_find = n_missing_old = 0
    for (lab, dd, m, L, cap, hole, nx, nU, lb, fw, okey, otab) in J:
        r = E.row(dd, m, L, cap, hole, nx, nU, lb, fw, 64, "true", gh=GH_DEC)
        gs = "NA"
        if a.gshift:
            r2 = E.row(dd, m, L, cap, hole, nx, nU, lb, fw, 64, "true", gh=E.GH_LO)
            gs = "%+.3e" % (r["ratio"] - r2["ratio"])
        o = otab.get(okey)
        n += 1
        flag = ""
        if r["verdict"] != "CLEARS":
            n_fail += 1
        if o is None:
            n_missing_old += 1
            ov, overd, osrc, oex = "NA", "NA", "no old row", ""
            dnew = dof = "NA"
        else:
            ov, overd, osrc, oex = o
            dnew = "%+.3e" % (r["ratio"] - float(ov))
            dof = "%+.3e" % (r["ratio_oldform"] - float(ov))
        # rule-11 / STOP rule: a dp2 row that fails where the original cleared,
        # or any margin <= 0 on a row the paper uses, is a FINDING.
        if not (r["margin"] > 0.0):
            flag += " **MARGIN<=0"
        if o is not None and overd == "CLEARS" and r["verdict"] != "CLEARS":
            flag += " **FINDING:VERDICT-CHANGE"
        if flag:
            n_find += 1
        say("ROW %-5s %2d %3d %.2f %-5s | NEW %.9f eps=%+.6f margin/T=%+.3e | NEWoldform %.9f | OLD %-9s | %s %s |"
            " gshift %s | %s / %s%s | z=%.12f slop=%.6e seg=%.12f(%s) gap0=%.4e dU=%.4e q1om=%.2e j0=%d jstart=%d"
            " floormax=%d fwconf=%d | %s %s | %s"
            % (lab, dd, m, L, "sqrt2" if cap else "none", r["ratio"], r["ratio"] - 1.0,
               r["margin"] / r["T_hi"], r["ratio_oldform"], ov, dnew, dof, gs, r["verdict"], overd, flag,
               r["z"], r["slop_cert"], r["seg"], r["seg_method"], r["gap0"], r["dU"], r["q1_omitted_term"],
               r["j0"], r["jstart"], r["floor_max"], r["fw_conflict"], osrc, oex, E.settings_line(r)))
    say("=" * 78)
    say("SHARD SUMMARY %s: %d rows run (the fixed list mcleanh3_drive.jobs(%r, %d)%s); %d not CLEARS; %d flagged"
        " (margin <= 0 or verdict change); %d without an OLD row."
        % (tag, n, a.fam, d, (" LIMITED to %d (probe)" % a.limit) if a.limit else "", n_fail, n_find,
           n_missing_old))
    say("DONE -- mcleanh3_drive terminal marker, %s." % tag)
    f.close()


if __name__ == "__main__":
    main()
