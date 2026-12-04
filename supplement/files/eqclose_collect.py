#!/usr/bin/env python3
"""STATUS: LIVE -- lane eqclose collector, 2026-10-02.  Reads chain/eqclose_logs/eqclose_*.log (written
by chain/eqclose_drive.py at the leaf-slack engines of chain/eqclose_mkengine.py) and writes
chain/eqclose_slack.txt: per record, the reproduction against the banked closure and the minimum leaf
slack per branch; per cell, the minimum; and the E1 verdict.

Which EQCLOSE-SLACK line is the record's: the engine also builds ruler trees (R-ORIENT's planted
targets and its same-target twin) BEFORE the main tree, and each prints its own line.  The main tree
is the LAST EQCLOSE-SLACK line in the log; the collector REFUSES a log in which that line's plant is
not 1.0 or in which an EQCLOSE-SLACK line follows the ROW line.

Reproduction ruler (rule 7, against other lanes' independently banked values):
  tree indices  depth and boxes on the TERMINAL RECORD == the r1x55_rederive_d5m5_L20{0,4}.txt row
  L204 [0]      depth and boxes == chain/cplbox_d5m5_L204_k9-0.txt's TERMINAL RECORD (43, 107698)
Engine hashes: every tree log must carry ONE enginehash, the cplbox log its own; the set is printed
and a mixed set REFUSES (rule 15).

Error bound against which a slack is judged (the brief: 'within its error bound is the finding'):
  tree engine   TOL_TREE = 1e-13 T: the float evaluation of tgt = (1 - th)(T - 1) is one product and
                one subtraction (<= 2 ulp ~ 4e-16); 1e-13 T is a 250x allowance.
  cplbox        TOL_CPL = 4.6e-8 T: cplread_READ.md sec 1.4's per-box bound on the GHI-corner defect
                (snapped inward, the unsound direction), which the old instrument still carries.
"""
import glob
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, "eqclose_logs")
TOL_TREE = 1e-13
TOL_CPL = 4.6e-8
GEN = ["eqclose_collect.py", "eqclose_drive.py", "eqclose_mkengine.py", "eqclose_t6tree_slack.py",
       "eqclose_cplbox_slack.py"]


def chash():
    h = hashlib.sha256()
    for f in sorted(GEN):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def banked():
    out = {}
    for L, f in (("L200", "r1x55_rederive_d5m5_L200.txt"), ("L204", "r1x55_rederive_d5m5_L204.txt")):
        for ln in open(os.path.join(HERE, f)):
            m = re.match(r"^9:(\d+)\s+\[\S+\]\s+CERTIFIED\s+depth=(\d+) boxes=(\d+)", ln)
            if m:
                out[(L, int(m.group(1)))] = (int(m.group(2)), int(m.group(3)))
    for ln in open(os.path.join(HERE, "cplbox_d5m5_L204_k9-0.txt")):
        m = re.search(r"TERMINAL RECORD .*verdict=CERTIFIED .*depth=(\d+) boxes=(\d+)", ln)
        if m:
            out[("L204", "cpl0")] = (int(m.group(1)), int(m.group(2)))
    return out


def parse_T(s):
    return None if s == "NONE" else float(s.rstrip("T"))


def parse_log(path):
    lines = open(path).read().splitlines()
    term = [ln for ln in lines if "TERMINAL RECORD" in ln]
    slack = [(i, ln) for i, ln in enumerate(lines) if ln.startswith("# EQCLOSE-SLACK")]
    rows = [i for i, ln in enumerate(lines) if ln.startswith("ROW ")]
    if not term:
        return {"status": "NO TERMINAL RECORD (still running or died)"}
    t = term[-1]
    m = re.search(r"verdict=(\S+) .*depth=(\d+) boxes=(\d+) .*enginehash=(\w+)", t)
    if not m:
        return {"status": "UNPARSEABLE TERMINAL: " + t[:120]}
    rec = {"verdict": m.group(1), "depth": int(m.group(2)), "boxes": int(m.group(3)),
           "hash": m.group(4), "status": "ok"}
    if not slack:
        rec["status"] = "REFUSED: no EQCLOSE-SLACK line (rule 23: ABSENT, not clean)"
        return rec
    i, s = slack[-1]
    if rows and i > rows[-1]:
        rec["status"] = "REFUSED: an EQCLOSE-SLACK line follows the ROW line"
        return rec
    if "plant=1.0 " not in s:
        rec["status"] = "REFUSED: the last EQCLOSE-SLACK line is not at plant=1.0"
        return rec
    g = lambda pat: re.search(pat, s)  # noqa: E731
    rec["cf_n"] = int(g(r"credit-free leaves=(\d+)").group(1))
    rec["cf_min"] = parse_T(g(r"min\(val-\(T-1\)\)=(\S+)").group(1))
    rec["up_n"] = int(g(r"U-prime leaves=(\d+)").group(1))
    um = g(r"min\(theta_lo-theta_A\)=(\S+)").group(1)
    rec["up_min"] = None if um == "NONE" else float(um)
    rec["p_n"] = int(g(r"POINTED leaves=(\d+)").group(1))
    rec["p_min"] = parse_T(g(r"MIN SLACK min\(val-tgt\)=(\S+)").group(1))
    rec["p_th0"] = int(g(r"of which theta_lo==0: (\d+)").group(1))
    rec["p_thpos_min"] = parse_T(g(r"min slack over theta_lo>0 leaves=(\S+?);").group(1))
    rec["p_neg"] = int(g(r"NEGATIVE computed slack \(must be 0\): (\d+)").group(1))
    rec["gate"] = g(r"ORIENT-GATE (\S+)").group(1)
    rec["thetaA"] = g(r"theta_A=(\S+)").group(1)
    am = g(r"argmin leaf: (.*?) \| tested")
    rec["argmin"] = am.group(1) if am else "?"
    rec["resumed"] = g(r"resumed_from=(\S+)").group(1) if g(r"resumed_from=(\S+)") else "n/a"
    return rec


def fmt(x):
    return "NONE" if x is None else f"{x:+.6e}"


def main():
    out = []
    P = out.append
    P(f"# chain/eqclose_slack.txt -- GENERATED by chain/eqclose_collect.py; CONTENT-HASH {chash()} "
      f"(sha256[:16] of {', '.join(GEN)}).  STATUS: GENERATED-ARTIFACT (regenerate, do not edit).")
    P("# THE TESTED INEQUALITY, IN WORDS: 'at every leaf the re-run tree CLEARED by the pointed comparison, "
      "val - (1 - theta_lo)(T - 1) EXCEEDS the error bound' (TOL_TREE = 1e-13 T at the tree engine, "
      "TOL_CPL = 4.6e-8 T at cplbox); slacks in units of T.  Credit-free leaves are strict anyway (margin >= "
      "B*theta > 0) and are listed for completeness; Lemma U' leaves need min(theta_lo - theta_A) beyond the "
      "theta_A rounding window of chain/eqclose_dpsweep.txt.")
    bk = banked()
    logs = sorted(glob.glob(os.path.join(LOGS, "eqclose_*.log")))
    recs = {}
    for p in logs:
        name = os.path.basename(p)[:-4]
        m = re.match(r"eqclose_(?:cpl_)?d5m5_(L20[04])_k9-(\d+)$", name)
        if not m:
            continue
        L, i = m.group(1), int(m.group(2))
        key = (L, "cpl0") if "_cpl_" in name else (L, i)
        r = parse_log(p)
        r["name"] = name
        recs[key] = r
    hashes = {}
    for k, r in recs.items():
        if "hash" in r:
            hashes.setdefault("cpl" if k[1] == "cpl0" else "tree", set()).add(r["hash"])
    P(f"# ENGINE HASH SET: {dict((k, sorted(v)) for k, v in hashes.items())}")
    for k, v in hashes.items():
        if len(v) != 1:
            P(f"# REFUSED: the {k} logs carry {len(v)} engine hashes; nothing is pooled")
            print("\n".join(out))
            return
    # orientation gate on THIS file's verdict comparison (rule 19)
    planted = -1e-15
    if planted > TOL_TREE:
        P("# ABORT: orientation gate -- a planted negative slack PASSED the comparison")
        print("\n".join(out))
        return
    P(f"# ORIENT-GATE PASS: a planted slack {planted:+.0e} T is judged NOT above TOL_TREE (the comparison is "
      f"'slack > tol', never 'slack >= 0')")
    P("")
    P("record\trepro(depth,boxes) vs banked\tverdict\tcf_leaves\tUprime_leaves\tmin(theta_lo-theta_A)\t"
      "pointed_leaves\tMIN_POINTED_SLACK_T\tth0_leaves\tmin_slack_thpos_T\tneg\tgate\tstatus")
    cells = {}
    missing = []
    for key in sorted(bk, key=lambda k: (k[0], -1 if k[1] == "cpl0" else k[1])):
        if key not in recs:
            missing.append(key)
            continue
        r = recs[key]
        b = bk[key]
        rep = "n/a"
        if "depth" in r:
            rep = "MATCH" if (r["depth"], r["boxes"]) == b else f"DIFFER {(r['depth'], r['boxes'])} vs {b}"
        P(f"{r['name']}\t{rep} {b}\t{r.get('verdict', '-')}\t{r.get('cf_n', '-')}\t{r.get('up_n', '-')}\t"
          f"{fmt(r.get('up_min'))}\t{r.get('p_n', '-')}\t{fmt(r.get('p_min'))}\t{r.get('p_th0', '-')}\t"
          f"{fmt(r.get('p_thpos_min'))}\t{r.get('p_neg', '-')}\t{r.get('gate', '-')}\t{r['status']}")
        cells.setdefault(key[0], []).append((key, r, rep))
    P("")
    ok_all = True
    for L in sorted(cells):
        rs = cells[L]
        good = [x for x in rs if x[1]["status"] == "ok" and x[2] == "MATCH" and x[1]["verdict"] == "CERTIFIED"]
        bad = [x for x in rs if x not in good]
        pm = [(x[1]["p_min"], x[0], x[1]) for x in good if x[1].get("p_min") is not None]
        um = [(x[1]["up_min"], x[0]) for x in good if x[1].get("up_min") is not None]
        P(f"CELL (5,5)@{'2.00' if L == 'L200' else '2.04'}: {len(rs)} records collected, {len(good)} reproduce the "
          f"banked closure and carry a slack line, {len(bad)} do not "
          f"{[x[1]['name'] for x in bad]}")
        P(f"  pointed leaves {sum(x[1]['p_n'] for x in good)}, credit-free leaves {sum(x[1]['cf_n'] for x in good)}, "
          f"U-prime leaves {sum(x[1]['up_n'] for x in good)}, negative computed slacks {sum(x[1]['p_neg'] for x in good)}")
        if pm:
            v, k, r = min(pm, key=lambda t: t[0])
            tol = TOL_CPL if k[1] == "cpl0" else TOL_TREE
            P(f"  MIN POINTED SLACK over the cell = {v:+.6e} T at {r['name']} (tol {tol:.1e} T) -> "
              f"{'STRICT (exceeds its error bound)' if v > tol else 'NOT STRICT AT THIS RESOLUTION -- THE FINDING'}")
            P(f"    argmin leaf: {r['argmin']}")
            for x in good:
                if x[1].get("p_min") is not None:
                    t2 = TOL_CPL if x[0][1] == "cpl0" else TOL_TREE
                    if x[1]["p_min"] <= t2:
                        ok_all = False
                        P(f"    AT OR BELOW TOL: {x[1]['name']} {x[1]['p_min']:+.6e} T")
        else:
            P("  no pointed leaf in any collected record of this cell")
        if um:
            v, k = min(um, key=lambda t: t[0])
            P(f"  MIN U-prime (theta_lo - theta_A) = {v:+.6e} at {k}")
        if bad:
            ok_all = False
    P("")
    w1 = os.path.join(LOGS, "eqclose_w1_d5m4_L200_k9-0.log")
    if os.path.exists(w1):
        r = parse_log(w1)
        rep = "n/a" if "depth" not in r else \
            ("MATCH" if (r["depth"], r["boxes"]) == (30, 1912) else f"DIFFER {(r['depth'], r['boxes'])}")
        P(f"SIDE CHECK (5,4)@2.00 [0], width1 K = 8 tree (r1x55 r1w: depth 30, boxes 1912): repro {rep}; "
          f"verdict {r.get('verdict', '-')}; U-prime leaves {r.get('up_n', '-')}, min(theta_lo - theta_A) = "
          f"{fmt(r.get('up_min'))} against the theta_A shortfall 6.525e-07 at this cell (eqclose_dpsweep.txt) -> "
          + ("n/a" if r.get("up_min") is None else
             ("every U' discharge clears the shortfall window" if r["up_min"] > 6.525e-7
              else "A U' DISCHARGE LIES INSIDE THE SHORTFALL WINDOW -- the inequality's own certificate is exposed there"))
          + f"; pointed min slack {fmt(r.get('p_min'))} T; status {r['status']}")
    P(f"NOT COLLECTED (banked indices with no log here): {['%s:%s' % k for k in missing]}")
    P("NOT RUN BY DESIGN (no slack measured; covered by Lemma E1-D of chain/eqclose_REPORT.md alone): "
      "(5,5)@2.00 9:1 and 9:2 (the r1x55 fan-outs, 1 299 794 + 1 388 524 sub-root boxes) and (5,5)@2.00 9:0 "
      "(cplbox's 65-record sharded chain, 433 825 boxes)")
    P(f"E1 SLACK VERDICT over the collected records: {'EVERY pointed leaf strictly above its error bound' if ok_all else 'SEE ABOVE -- at least one record is missing, unreproduced, or at/below its bound'}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
