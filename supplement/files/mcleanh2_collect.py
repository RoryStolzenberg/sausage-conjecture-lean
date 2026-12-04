#!/usr/bin/env python3
"""STATUS: LIVE -- helper mcleanh2 (lane mclean) collector, 2026-10-06.  Reads chain/mcleanh2_logs/*.log (written by
chain/mcleanh2_drive.py at the v2 leaf-slack engines of chain/mcleanh2_mkengine.py) and prints, per k = 4 tree record
Supplement S.9 consumes, the reproduction against the banked closure and the EXACT certified minimum pointed-leaf
slack; per cell, the minimum; and the strictness verdict.  Usage: python3 chain/mcleanh2_collect.py > <file>

Which slack line is the record's: the engines build ruler trees (R-ORIENT's planted targets) BEFORE the main tree, each
printing its own `# EQCLOSE-SLACK` line; the main tree's is the LAST one, and it must sit before the ROW line and carry
plant=1.0, else the record is REFUSED (eqclose_collect.py's rule, reimplemented here).

Reproduction rulers (rule 7: values banked by OTHER runs; depth and box count of the TERMINAL RECORD must match):
  (5,4)@2.00 9:1-64   chain/ptinst_rederive_d5m4_L200.txt rows (route-1, fda15d40), which carry derive1's numbers too
  (5,4)@2.00 9:0      r1x55's r1w width1 K = 8 re-derivation (30, 1912); eqclose's float slack +1.784522e-06 T
  (6,4)@2.00 (B)      chain/stk27read_rerun_d6m4_L200.txt [5a-UprimeON] rows; eqclose's float slack per index from
                      chain/eqclose_logs/eqclose_pf2_d6m4_L200_k9-<i>.log (untracked; printed where present)
  (7,4)@2.00 (B)      chain/stk27read_rerun_d7m4_L200.txt [5a-UprimeON] rows; the banked shards
                      chain/pointfix2_stk27_PS_d7m4_L200_k9-<i>.txt (engine a074f583, printed beside)
  (5,5)@2.00 9:10     eqclose_slack.txt: MATCH (21, 119), MIN_POINTED_SLACK +4.629239e-04 T (object-identity ruler)
Cross-engine ruler: v4e1_d5m4 (derive1's own engine d9e377a8) against t6_d5m4 (route-1): exact slack per index.

Tolerance: the EXACT slack is a certified lower bound on margin/K over every configuration of every pointed leaf
(rational arithmetic on the engine's own outward-rounded floats), so a record is STRICT iff it is > 0 (TOL = 0).
"""
import glob
import hashlib
import os
import re
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, "mcleanh2_logs")
GEN = ["mcleanh2_collect.py", "mcleanh2_drive.py", "mcleanh2_mkengine.py", "mcleanh2_t6tree_slack2.py",
       "mcleanh2_v4e1tree_slack2.py", "mcleanh2_pf2tree_slack2.py", "mcleanh2_w1tree_slack2.py"]
TOL = 0.0


def chash():
    h = hashlib.sha256()
    for f in sorted(GEN):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def parse_T(s):
    return None if s == "NONE" else float(s.rstrip("T"))


def parse_log(path):
    if not os.path.exists(path):
        return {"status": "NO LOG"}
    lines = open(path).read().splitlines()
    term = [ln for ln in lines if ln.startswith("# TERMINAL RECORD")]
    slack = [(i, ln) for i, ln in enumerate(lines) if ln.startswith("# EQCLOSE-SLACK")]
    rows = [i for i, ln in enumerate(lines) if ln.startswith("ROW ")]
    if not term:
        return {"status": "NO TERMINAL RECORD (running or died)"}
    m = re.search(r"verdict=(\S+) .*depth=(\d+) boxes=(\d+) .*enginehash=(\w+)", term[-1])
    if not m:
        return {"status": "UNPARSEABLE TERMINAL"}
    rec = {"verdict": m.group(1), "depth": int(m.group(2)), "boxes": int(m.group(3)), "hash": m.group(4),
           "status": "ok"}
    if not slack:
        rec["status"] = "REFUSED: no EQCLOSE-SLACK line (ABSENT, not clean)"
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
    rec["up_n"] = int(g(r"U-prime leaves=(\d+)").group(1))
    um = g(r"min\(theta_lo-theta_A\)=(\S+)").group(1)
    rec["up_min"] = None if um == "NONE" else float(um)
    rec["p_n"] = int(g(r"POINTED leaves=(\d+)").group(1))
    rec["p_min"] = parse_T(g(r"MIN SLACK min\(val-tgt\)=(\S+)").group(1))
    rec["p_neg"] = int(g(r"NEGATIVE computed slack \(must be 0\): (\d+)").group(1))
    rec["gate"] = g(r"ORIENT-GATE (\S+)").group(1)
    rec["T_lo"] = g(r"slack in units of T_lo=(?:np\.float64\()?([0-9.eE+-]+)").group(1)
    am = g(r"argmin leaf: (.*?) \| tested")
    rec["argmin"] = am.group(1) if am else "?"
    ex = g(r"EXACT SLACK \(certified lower bound.*?>= (\S+) = (\S+) T_lo \(rounded DOWN\); argmin \(val, theta_lo, "
           r"T_hi - 1\) as float\.hex = \('(\S+)', '(\S+)', '(\S+)'\)")
    if ex:
        rec["ex_abs"], rec["ex_T"] = float(ex.group(1)), float(ex.group(2))
        rec["ex_hex"] = (ex.group(3), ex.group(4), ex.group(5))
    elif "EXACT SLACK: NONE (no pointed leaf)" in s:
        rec["ex_abs"] = rec["ex_T"] = None
        rec["ex_hex"] = None
    else:
        rec["status"] = "REFUSED: no EXACT SLACK clause (v2 hunk ABSENT)"
    return rec


def ex_check(rec):
    """Recompute the argmin's exact slack from its float.hex triple (an independent evaluation of the clause)."""
    if not rec.get("ex_hex"):
        return "n/a"
    v, th, tm1 = (float.fromhex(x) for x in rec["ex_hex"])
    x = Fraction(v) - (1 - Fraction(th)) * Fraction(tm1)
    return "AGREES" if float(x) >= rec["ex_abs"] and float(x) - rec["ex_abs"] <= 1e-15 * max(1.0, abs(float(x))) \
        else f"DISAGREES (recomputed {float(x)!r})"


def banked_ptinst():
    out = {}
    for ln in open(os.path.join(HERE, "ptinst_rederive_d5m4_L200.txt")):
        m = re.match(r"^9:(\d+)\s+(\S+)\s+depth=(\d+)\s+boxes=(\d+).*\| derive1: (\S+) depth=(\d+) boxes=(\d+)", ln)
        if m:
            out[int(m.group(1))] = ((m.group(2), int(m.group(3)), int(m.group(4))),
                                   (m.group(5), int(m.group(6)), int(m.group(7))))
    return out


def banked_stk27read(cell):
    out = {}
    for ln in open(os.path.join(HERE, f"stk27read_rerun_{cell}.txt")):
        m = re.search(r"\[5a-UprimeON\] subtree 9:(\d+)/\d+ -> (\S+) depth=(\d+) boxes=(\d+)", ln)
        if m:
            out[int(m.group(1))] = (m.group(2), int(m.group(3)), int(m.group(4)))
    return out


def banked_shard(path):
    if not os.path.exists(path):
        return None
    for ln in open(path):
        m = re.search(r"TERMINAL RECORD .*verdict=(\S+) .*depth=(\d+) boxes=(\d+) .*enginehash=(\w+)", ln)
        if m:
            return (m.group(1), int(m.group(2)), int(m.group(3)), m.group(4))
    return None


def fmt(x):
    return "NONE" if x is None else f"{x:+.6e}"


def main():
    out = []
    P = out.append
    P(f"# chain/mcleanh2_slack.txt -- GENERATED by chain/mcleanh2_collect.py; CONTENT-HASH {chash()} (sha256[:16] of "
      f"{', '.join(sorted(GEN))}).  STATUS: GENERATED-ARTIFACT (regenerate, do not edit).")
    P("# THE TESTED INEQUALITY, IN WORDS: 'the EXACT minimum, over every leaf the re-run tree cleared by the POINTED "
      "comparison, of val - (1 - theta_lo)(T_hi - 1) is strictly above 0' (val = the certified I_lo enclosure at the box, "
      "theta_lo the certified Plackett lower bound, T_hi the certified upper bound on T(d)); slacks also printed in units "
      "of T_lo.  Credit-free and Lemma U' leaves are listed (strict by E1-D's other branches / U' margin).")
    planted = [Fraction(0), Fraction(-1, 10 ** 15)]
    if any(p > TOL for p in planted) or not (Fraction(1, 10 ** 12) > TOL):
        P("# ABORT: ORIENT-GATE -- the comparison accepted a planted 0 / negative slack, or refused 1e-12")
        print("\n".join(out))
        return
    P("# ORIENT-GATE PASS: planted exact slacks 0 and -1e-15 are NOT accepted at TOL = 0 (comparison 'slack > 0'); "
      "a planted +1e-12 is accepted")
    hashes = {}
    cells = {}

    def emit(cellkey, label, name, target, extra=""):
        r = parse_log(os.path.join(LOGS, name + ".log"))
        rep = "n/a"
        if "depth" in r and target is not None:
            rep = "MATCH" if (r["verdict"], r["depth"], r["boxes"]) == tuple(target) else \
                f"DIFFER {(r['verdict'], r['depth'], r['boxes'])} vs {tuple(target)}"
        if "hash" in r:
            hashes.setdefault(name.split("_")[0], set()).add(r["hash"])
        exa = r.get("ex_abs")
        P(f"{label}\t{name}\t{rep} {tuple(target) if target else '-'}\t{r.get('verdict', '-')}\t{r.get('cf_n', '-')}\t"
          f"{r.get('up_n', '-')}\t{fmt(r.get('up_min'))}\t{r.get('p_n', '-')}\t{fmt(r.get('p_min'))}\t"
          f"{'NONE' if exa is None else repr(exa)}\t{fmt(r.get('ex_T'))}\t{ex_check(r)}\t{r.get('p_neg', '-')}\t"
          f"{(r.get('gate') or '-')[:4]}\t{r['status']}{extra}")
        cells.setdefault(cellkey, []).append((name, r, rep))
        return r

    hdr = ("cell\trecord\trepro(verdict,depth,boxes) vs banked\tverdict\tcf_leaves\tUprime_leaves\tmin(theta_lo-theta_A)\t"
           "pointed_leaves\tfloat_min_slack_T\tEXACT_min_slack_abs\tEXACT_min_slack_T\targmin_recheck\tneg\tgate\tstatus")

    P("")
    P("== REPRODUCTION RULER (object identity): (5,5)@2.00 9:10 at mcleanh2_t6tree_slack2.py against eqclose_slack.txt "
      "(MATCH (21, 119), float MIN_POINTED_SLACK +4.629239e-04 T)")
    P(hdr)
    r = emit("ruler", "(5,5)@2.00", "t6_d5m5_L200_k9-10", ("CERTIFIED", 21, 119))
    P(f"  float slack reproduces eqclose's +4.629239e-04 T: "
      f"{'YES' if r.get('p_min') is not None and format(r['p_min'], '+.6e') == '+4.629239e-04' else 'NO -- THE FINDING'}")

    P("")
    P("== (5,4)@2.00 [0]: width1 K = 8 tree (r1x55 r1w: CERTIFIED depth 30, boxes 1912; eqclose float slack +1.784522e-06 T, "
      "U' min +6.659539e-05)")
    P(hdr)
    r = emit("(5,4)@2.00", "(5,4)@2.00", "w1_d5m4_L200_k9-0", ("CERTIFIED", 30, 1912))
    P(f"  float slack reproduces eqclose's +1.784522e-06 T: "
      f"{'YES' if r.get('p_min') is not None and format(r['p_min'], '+.6e') == '+1.784522e-06' else 'NO -- THE FINDING'}; "
      f"U' min reproduces +6.659539e-05: "
      f"{'YES' if r.get('up_min') is not None and format(r['up_min'], '+.6e') == '+6.659539e-05' else 'NO'}")

    P("")
    P("== (5,4)@2.00 9:1-9:64: derive1 queue rows at the route-1 slack copy (t6_) and at derive1's own engine copy (v4e1_); "
      "banked = ptinst_rederive_d5m4_L200.txt (route-1) | derive1 numbers on the same row")
    P(hdr)
    bp = banked_ptinst()
    xeng = []
    for i in range(1, 65):
        b = bp.get(i)
        rt = emit("(5,4)@2.00", "(5,4)@2.00", f"t6_d5m4_L200_k9-{i}", b[0] if b else None,
                  extra=f"\tderive1={b[1] if b else '-'}")
        rv = emit("x-v4e1", "(5,4)@2.00", f"v4e1_d5m4_L200_k9-{i}", b[1] if b else None)
        if "ex_abs" in rt and "ex_abs" in rv:
            xeng.append((i, rt.get("ex_abs"), rv.get("ex_abs"), rt.get("p_n"), rv.get("p_n")))
    nsame = sum(1 for x in xeng if x[1] == x[2] and x[3] == x[4])
    P(f"  CROSS-ENGINE (route-1 vs derive1's own v4e1): {len(xeng)} index pairs with both slack lines; identical exact "
      f"min slack AND pointed-leaf count at {nsame}; differing at {[x[0] for x in xeng if not (x[1] == x[2] and x[3] == x[4])]}")

    for cell, n, gam in (("d6m4_L200", 33, 58), ("d7m4_L200", 19, 54)):
        d = cell[1]
        P("")
        P(f"== ({d},4)@2.00 Lemma SPLIT half (B) (gamma_1 = {gam} deg), {n} subtrees: banked = stk27read_rerun_{cell}.txt "
          f"[5a-UprimeON]; the committed shard pointfix2_stk27_PS_{cell}_k9-<i>.txt printed beside")
        P(hdr)
        bs = banked_stk27read(cell)
        for i in range(n):
            sh = banked_shard(os.path.join(HERE, f"pointfix2_stk27_PS_{cell}_k9-{i}.txt"))
            extra = f"\tshard={sh}"
            if cell == "d6m4_L200":
                eq = parse_log(os.path.join(HERE, "eqclose_logs", f"eqclose_pf2_{cell}_k9-{i}.log"))
                if "p_n" in eq:
                    r0 = parse_log(os.path.join(LOGS, f"pf2_{cell}_k9-{i}.log"))
                    same = (r0.get("p_n"), fmt(r0.get("p_min")), r0.get("up_n")) == (eq["p_n"], fmt(eq["p_min"]), eq["up_n"])
                    extra += (f"\teqclose(p_n={eq['p_n']}, float_min={fmt(eq['p_min'])}, up_n={eq['up_n']}) -> "
                              f"{'SAME' if same else 'DIFFERENT -- THE FINDING' if 'p_n' in r0 else 'pending'}")
            emit(f"({d},4)@2.00(B)", f"({d},4)@2.00(B)", f"pf2_{cell}_k9-{i}", bs.get(i), extra=extra)

    P("")
    P(f"# ENGINE HASH SET (per engine family): {dict((k, sorted(v)) for k, v in hashes.items())}")
    bad_hash = [k for k, v in hashes.items() if len(v) != 1]
    if bad_hash:
        P(f"# REFUSED: mixed engine hashes in {bad_hash}; nothing below is pooled")
        print("\n".join(out))
        return
    P("")
    verdict_ok = True
    for ck in ("(5,4)@2.00", "(6,4)@2.00(B)", "(7,4)@2.00(B)", "x-v4e1", "ruler"):
        rs = cells.get(ck, [])
        good = [x for x in rs if x[1]["status"] == "ok" and x[2] == "MATCH" and x[1]["verdict"] == "CERTIFIED"]
        bad = [x[0] for x in rs if x not in good]
        exs = [(x[1]["ex_abs"], x[1]["ex_T"], x[0], x[1]) for x in good if x[1].get("ex_abs") is not None]
        ups = [(x[1]["up_min"], x[0]) for x in good if x[1].get("up_min") is not None]
        P(f"CELL {ck}: {len(rs)} records, {len(good)} reproduce their banked closure and carry an exact slack clause, "
          f"{len(bad)} do not {bad}")
        if good:
            P(f"  leaves: pointed {sum(x[1]['p_n'] for x in good)}, credit-free {sum(x[1]['cf_n'] for x in good)}, "
              f"U-prime {sum(x[1]['up_n'] for x in good)}; negative computed float slacks "
              f"{sum(x[1]['p_neg'] for x in good)}; records with no pointed leaf "
              f"{sum(1 for x in good if x[1].get('ex_abs') is None)}")
        if exs:
            a, t, nm, r = min(exs, key=lambda z: z[0])
            strict = Fraction(a) > TOL
            P(f"  EXACT MIN POINTED SLACK over the cell = {a!r} (abs) = {t:+.6e} T_lo at {nm} -> "
              f"{'STRICT (> 0)' if strict else 'NOT STRICT -- THE FINDING'}")
            P(f"    argmin leaf (float line): {r['argmin']}")
            if ck in ("(5,4)@2.00", "(6,4)@2.00(B)", "(7,4)@2.00(B)") and (not strict):
                verdict_ok = False
        if ups:
            v, nm = min(ups)
            P(f"  MIN U-prime (theta_lo - theta_A_used) = {v:+.6e} at {nm}")
        if bad and ck in ("(5,4)@2.00", "(6,4)@2.00(B)", "(7,4)@2.00(B)"):
            verdict_ok = False
    P("")
    P("S.9 STRICTNESS VERDICT over the k = 4 cells (5,4)@2.00, (6,4)@2.00 (B), (7,4)@2.00 (B): " +
      ("EVERY pointed leaf of every record clears strictly (exact slack > 0), every record reproduced"
       if verdict_ok else "INCOMPLETE OR NOT STRICT -- see above"))
    print("\n".join(out))


if __name__ == "__main__":
    main()
