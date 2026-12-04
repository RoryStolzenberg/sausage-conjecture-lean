#!/usr/bin/env python3
r"""m5pass_check.py -- LANE M5PASS.  Coverage verdict and the engine-level rulers of the m = 5 interval pass
(chain/m5pass_PASS.md).  Reads records; writes nothing but its own stdout.

STATUS: LIVE -- checker of chain/m5pass_PASS.md.

Modes:
  check    -> per in-scope slab: the slab record (frontier rebuilt EQUAL, every above-K leaf certified, table sha) and the
              row records (every frontier INDEX exactly once, at the seed-5 permutation position its line names, verdict OK,
              tree MATCH against cert3's record, orientation gate PASS, header naming this engine hash, the frontier's sha and
              the slab's table sha); totals; "VERDICT: COVERED" or "VERDICT: NOT_COVERED".  ORIENTATION GATE of the checker
              itself: two planted defects (an index removed; one OK verdict turned FAIL) must each turn the verdict
              NOT_COVERED, or the checker aborts.  Each slab line carries "records sha": sha256[:16] over (name, sha256[:16])
              of the slab record and every row record read (the row records are untracked: 6.5e6 lines).
  wruler   -> S7 (iv): the interval W_{Q_4} table (m5pass_ivk.w_table_iv) against the engine's own float evaluator
              6 L - 4 T + Q (r1m5b_caplib.Caps, cert3's gate G3) at every grid node in [29.5, 46.5] deg, d = 5, 6, 7;
              |diff| <= 2e-5 required; PLANT: the table + 1e-3 must fail.
  anchor   -> S7 (v): the tight family (angle faces exact gamma and pi inside the box) discharged by the interval B234 chain at
              BOTH x faces of every in-scope slab, with the margin printed; the false reference W' = B - (W - B)/2 refused.
"""
import os, sys, re, glob, math, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np


def sha_self():
    h = hashlib.sha256(open(os.path.abspath(__file__), "rb").read())
    return h.hexdigest()[:16]


HDR = re.compile(r"^# generator chain/(m5pass_eng2?)\.py \(row\)   CONTENT-HASH ([0-9a-f]{16})   (.*)   FRONTIER (\S+) sha ([0-9a-f]{16})   "
                 r"d=(\d) x0=([0-9.]+)   seed (\d+) start (\d+) count (\d+)   LENS-TABLE (\S+) sha ([0-9a-f]{16})$")
LINE = re.compile(r"^PASS pos (\d+) idx (\d+) nodes (\d+) leaves ((?:\d+ ){8}\d+) attempts (\d+) calls (\d+) undischarged (\d+) capped (\d+) "
                  r"\| cert3 (.*) \| tree (MATCH|MISMATCH|NOREC) \| leaves certified direct (\d+) alt (\d+) repaired (\d+) repnodes (\d+) "
                  r"UNREPAIRED (\d+) face (\d+) evals (\d+) fallbacks (\d+) ownfail (\S+) \| (OK|FAIL)$")
SHDR = re.compile(r"^# generator chain/m5pass_eng\.py \(slab\)   CONTENT-HASH ([0-9a-f]{16})   .*   FRONTIER (\S+) sha ([0-9a-f]{16})   d=(\d) x0=([0-9.]+)$")
STAB = re.compile(r"^TABLE (\S+) sha ([0-9a-f]{16}): ")
SFR = re.compile(r"^FRONTIER K=(\d+) rebuilt: (\d+) boxes vs file (\d+); boxes EQUAL (True|False); above-K counts EQUAL (True|False); above-K leaves (\d+): "
                 r"certified directly (\d+), by another interval test (\d+), repaired (\d+) \(repair nodes (\d+)\), UNREPAIRED (\d+);")


def parse_slab(p):
    L = open(p).read().splitlines()
    r = dict(ok=False, why="")
    m = SHDR.match(L[0]) if L else None
    if not m:
        r["why"] = "header"; return r
    r.update(eh=m.group(1), fsha=m.group(3), d=int(m.group(4)), x0=float(m.group(5)))
    for l in L:
        mt = STAB.match(l)
        if mt:
            r["tsha"] = mt.group(2)
        mf = SFR.match(l)
        if mf:
            r.update(nf=int(mf.group(2)), nfile=int(mf.group(3)), equal=(mf.group(4) == "True" and mf.group(5) == "True"),
                     leaves=int(mf.group(6)), direct=int(mf.group(7)), alt=int(mf.group(8)), rep=int(mf.group(9)), unrep=int(mf.group(11)))
        if l.startswith("FAILED-LEAF"):
            r["why"] += "failed leaf; "
    term = [l for l in L if l.startswith("# TERMINAL RECORD")]
    r["term"] = term[-1] if term else None
    r["ok"] = (r["term"] is not None and "SLAB PASS" in r["term"] and r.get("equal") is True and r.get("unrep") == 0
               and r.get("direct", 0) + r.get("alt", 0) + r.get("rep", 0) == r.get("leaves", -1) and "tsha" in r)
    return r


def parse_row(p):
    """strict: one header, one gate line, PASS (+ FAILED-LEAF) lines, one terminal line; anything else is a defect."""
    L = open(p).read().splitlines()
    r = dict(lines=[], gate=None, term=None, defect=None)
    if not L:
        r["defect"] = "empty"; return r
    m = HDR.match(L[0])
    if not m:
        r["defect"] = "header does not match"; return r
    r.update(gen=m.group(1), eh=m.group(2), mid=m.group(3), fsha=m.group(5), d=int(m.group(6)), x0=float(m.group(7)), seed=int(m.group(8)),
             start=int(m.group(9)), count=int(m.group(10)), tsha=m.group(12))
    for k, l in enumerate(L[1:], start=2):
        if l.startswith("# generator"):
            r["defect"] = "second header at line %d" % k; return r
        if l.startswith("# STATUS") or l.startswith("# TESTED") or l.startswith("# HELD"):
            continue
        if l.startswith("# ORIENTATION GATE"):
            if r["gate"] is not None:
                r["defect"] = "two gate lines"; return r
            r["gate"] = l; continue
        if l.startswith("# TERMINAL RECORD"):
            if r["term"] is not None:
                r["defect"] = "two terminal lines"; return r
            r["term"] = l; continue
        if l.startswith("FAILED-LEAF"):
            r.setdefault("failed", []).append(l); continue
        if l.startswith("PASS "):
            b = LINE.match(l)
            if not b:
                r["defect"] = "malformed PASS line %d" % k; return r
            lv = [int(v) for v in b.group(4).split()]
            r["lines"].append(dict(pos=int(b.group(1)), idx=int(b.group(2)), nodes=int(b.group(3)), leaves=lv, tree=b.group(10),
                                   direct=int(b.group(11)), alt=int(b.group(12)), rep=int(b.group(13)), repnodes=int(b.group(14)),
                                   unrep=int(b.group(15)), face=int(b.group(16)), evals=int(b.group(17)), fb=int(b.group(18)),
                                   verdict=b.group(20), und=int(b.group(7)), capped=int(b.group(8))))
            continue
        r["defect"] = "unrecognised line %d" % k; return r
    return r


def slab_cover(d, x0, eh, eh2, fz, fsha, perm, slabrec, rows):
    """coverage of one slab; rows = list of parsed row records.  Returns (ok, stats dict, problems list)."""
    nf = fz["FL"].shape[0]
    prob = []
    if not slabrec["ok"]:
        prob.append("slab record not PASS (%s)" % (slabrec.get("why") or slabrec.get("term")))
    if slabrec.get("eh") != eh or slabrec.get("fsha") != fsha:
        prob.append("slab record names engine %s / frontier %s" % (slabrec.get("eh"), slabrec.get("fsha")))
    seen = {}
    st = dict(boxes=0, nodes=0, leaves=np.zeros(9, dtype=np.int64), direct=0, alt=0, rep=0, repnodes=0, unrep=0, face=0, evals=0, fb=0,
              match=0, gates=0, rows=len(rows))
    for r in rows:
        if r["defect"]:
            prob.append("row record defect: %s" % r["defect"]); continue
        # the walk engine is m5pass_eng (eh); a row may come from m5pass_eng2 (eh2), which imports it unchanged and differs only in
        # the orientation gate: its header must then also name the walk engine's hash
        eng_ok = (r["gen"] == "m5pass_eng" and r["eh"] == eh) or (r["gen"] == "m5pass_eng2" and r["eh"] == eh2 and ("WALK-ENGINE m5pass_eng %s" % eh) in r["mid"])
        st.setdefault("hashes", set()).add("%s %s" % (r["gen"], r["eh"]))
        if not eng_ok or r["fsha"] != fsha or r["seed"] != 5 or r["tsha"] != slabrec.get("tsha"):
            prob.append("row start %d names engine %s / frontier %s / seed %d / table %s" % (r["start"], r["eh"], r["fsha"], r["seed"], r["tsha"])); continue
        if r["gate"] is None or not r["gate"].endswith("-> PASS"):
            prob.append("row start %d: orientation gate missing or not PASS" % r["start"]); continue
        st["gates"] += 1
        if r["term"] is None or "ROW COMPLETE" not in r["term"]:
            prob.append("row start %d: no ROW COMPLETE terminal" % r["start"])
        if r.get("failed"):
            prob.append("row start %d: %d FAILED-LEAF lines" % (r["start"], len(r["failed"])))
        pos_expected = r["start"]
        for b in r["lines"]:
            if b["pos"] != pos_expected:
                prob.append("row start %d: position %d out of order" % (r["start"], b["pos"]))
            pos_expected = b["pos"] + 1
            if not (r["start"] <= b["pos"] < r["start"] + r["count"]):
                prob.append("position %d outside its row" % b["pos"]); continue
            if perm[b["pos"]] != b["idx"]:
                prob.append("position %d carries index %d, permutation says %d" % (b["pos"], b["idx"], perm[b["pos"]])); continue
            if b["idx"] in seen:
                prob.append("index %d appears twice" % b["idx"]); continue
            seen[b["idx"]] = b
            if b["verdict"] != "OK" or b["tree"] != "MATCH" or b["unrep"] != 0 or b["und"] != 0 or b["capped"] != 0 \
                    or b["direct"] + b["alt"] + b["rep"] != sum(b["leaves"]):
                prob.append("index %d: verdict %s tree %s unrepaired %d" % (b["idx"], b["verdict"], b["tree"], b["unrep"]))
            st["boxes"] += 1; st["nodes"] += b["nodes"]; st["leaves"] += np.array(b["leaves"])
            for k in ("direct", "alt", "rep", "repnodes", "unrep", "face", "evals", "fb"):
                st[k] += b[k]
            st["match"] += b["tree"] == "MATCH"
    missing = nf - len(seen)
    if missing:
        prob.append("%d frontier indices never certified" % missing)
    return (len(prob) == 0), st, prob


def mode_check():
    import m5pass_eng as P
    import m5pass_eng2 as P2
    eh = P.content_hash(); eh2 = P2.content_hash()
    print("# generator chain/m5pass_check.py (check) sha %s   PASS-ENGINE CONTENT-HASH %s   ROW-RUNNER v2 (m5pass_eng2, gate only) %s"
          % (sha_self(), eh, eh2), flush=True)
    allhashes = set()
    print("# STATUS: GENERATED-ARTIFACT -- coverage verdict of the m = 5 interval pass, chain/m5pass_PASS.md", flush=True)
    print("# SCOPE: slabs x0 = 30.0 .. %.1f / %.1f / %.1f at d = 5 / 6 / 7 (every frontier index of each slab; the frontier itself "
          "rebuilt and compared)" % (P.TOP[5], P.TOP[6], P.TOP[7]), flush=True)
    allok = True; T = None; nsl = 0; planted_ok = None
    for d in (5, 6, 7):
        for x0 in P.slabs(d):
            fp, fz = P.load_frontier(d, x0)
            fsha = P.sha_file(fp)
            perm = np.random.default_rng(P.SEED).permutation(fz["FL"].shape[0])
            sp = os.path.join(P.LOGS, "slab", "slab_d%d_x%.1f.txt" % (d, x0))
            slabrec = parse_slab(sp) if os.path.exists(sp) else dict(ok=False, why="no slab record")
            rpaths = sorted(glob.glob(os.path.join(P.LOGS, "rows", "d%d_x%.1f" % (d, x0), "row_*.txt")))
            rows = [parse_row(p) for p in rpaths]
            hh = hashlib.sha256()
            for p in [sp] + rpaths:
                if os.path.exists(p):
                    hh.update(os.path.basename(p).encode()); hh.update(P.sha_file(p).encode())
            rsha = hh.hexdigest()[:16]
            ok, st, prob = slab_cover(d, x0, eh, eh2, fz, fsha, perm, slabrec, rows)
            if planted_ok is None and ok and rows and rows[0]["lines"]:
                # ORIENTATION GATE of the checker: two planted defects must each flip this slab to NOT covered
                import copy
                r1 = copy.deepcopy(rows); r1[0]["lines"] = r1[0]["lines"][1:]
                r2 = copy.deepcopy(rows); r2[0]["lines"][0]["verdict"] = "FAIL"
                o1 = slab_cover(d, x0, eh, eh2, fz, fsha, perm, slabrec, r1)[0]
                o2 = slab_cover(d, x0, eh, eh2, fz, fsha, perm, slabrec, r2)[0]
                planted_ok = (not o1) and (not o2)
                print("# CHECKER ORIENTATION GATE on slab d=%d x0=%.1f: index removed -> covered %s (must be False); one verdict FAIL -> "
                      "covered %s (must be False) -> %s" % (d, x0, o1, o2, "PASS" if planted_ok else "FAIL"), flush=True)
                if not planted_ok:
                    print("CHECKER GATE FAIL"); sys.exit(4)
            nsl += 1
            allok &= ok
            print("SLAB d=%d x0=%.1f: frontier %d boxes (rebuilt EQUAL %s; above-K leaves %s certified: direct %s alt %s repaired %s); rows %d "
                  "(gates PASS %d); indices certified %d; tree MATCH %d; nodes %d; leaves %s; leaves certified direct %d alt %d repaired %d "
                  "(repair nodes %d) UNREPAIRED %d; root-face leaves %d; kernel evals %d fallbacks %d; records sha %s -> %s"
                  % (d, x0, fz["FL"].shape[0], slabrec.get("equal"), slabrec.get("leaves"), slabrec.get("direct"), slabrec.get("alt"),
                     slabrec.get("rep"), st["rows"], st["gates"], st["boxes"], st["match"], st["nodes"], " ".join(str(int(v)) for v in st["leaves"]),
                     st["direct"], st["alt"], st["rep"], st["repnodes"], st["unrep"], st["face"], st["evals"], st["fb"], rsha,
                     "SLAB_CERTIFIED" if ok else "slab_not_certified"), flush=True)
            for q in prob[:20]:
                print("  PROBLEM: %s" % q, flush=True)
            allhashes |= st.get("hashes", set())
            st.pop("hashes", None)
            if T is None:
                T = {k: (v.copy() if isinstance(v, np.ndarray) else v) for k, v in st.items()}
                T["above"] = slabrec.get("leaves", 0) or 0; T["above_rep"] = slabrec.get("rep", 0) or 0; T["above_alt"] = slabrec.get("alt", 0) or 0
                T["frontier"] = fz["FL"].shape[0]
            else:
                for k, v in st.items():
                    T[k] = T[k] + v
                T["above"] += slabrec.get("leaves", 0) or 0; T["above_rep"] += slabrec.get("rep", 0) or 0; T["above_alt"] += slabrec.get("alt", 0) or 0
                T["frontier"] += fz["FL"].shape[0]
    print("TOTAL %d slabs: frontier boxes %d, certified %d, tree MATCH %d; nodes %d; leaves by code %s; certified direct %d alt %d repaired %d "
          "(repair nodes %d) UNREPAIRED %d; above-K leaves %d (alt %d repaired %d); root-face leaves %d; kernel evals %d fallbacks %d; row gates "
          "PASS %d of %d rows" % (nsl, T["frontier"], T["boxes"], T["match"], T["nodes"], " ".join(str(int(v)) for v in T["leaves"]), T["direct"],
                                  T["alt"], T["rep"], T["repnodes"], T["unrep"], T["above"], T["above_alt"], T["above_rep"], T["face"], T["evals"],
                                  T["fb"], T["gates"], T["rows"]), flush=True)
    print("# ROW-RECORD GENERATOR HASHES POOLED (rule 15): %s" % ", ".join(sorted(allhashes)), flush=True)
    print("VERDICT: %s" % ("COVERED" if allok else "NOT_COVERED"), flush=True)


def mode_wruler():
    import r1m5b_caplib as CL
    import m5pass_ivk as K
    import m5pass_eng as P
    print("# generator chain/m5pass_check.py (wruler) sha %s   PASS-ENGINE CONTENT-HASH %s" % (sha_self(), P.content_hash()), flush=True)
    print("# STATUS: GENERATED-ARTIFACT -- S7 (iv) ruler, chain/m5pass_PASS.md", flush=True)
    print("# TESTED, IN WORDS: |interval W_lo - float(6 L - 4 T + Q)| <= 2e-5 at every grid node in [29.5, 46.5] deg (the float evaluator "
          "is r1m5b_caplib.Caps, cert3's gate G3, a different code path: quadrature in the S^3 / S^2 / Gram parametrisation, not the "
          "subm1 / r1prove1 certified tables); PLANT: interval table + 1e-3 must FAIL the same test", flush=True)
    GAM = math.acos(0.75)
    G3m = np.full((3, 3), .75); np.fill_diagonal(G3m, 1); G4m = np.full((4, 4), .75); np.fill_diagonal(G4m, 1)
    allok = True
    for d in (5, 6, 7):
        XG, WI = K.w_table_iv(d)
        cp = CL.Caps(d)
        sel = np.where((XG >= math.radians(29.5)) & (XG <= math.radians(46.5)))[0]
        fl = np.array([6 * cp.pair(GAM, XG[i]) - 4 * cp.triple(G3m, XG[i]) + cp.quad(G4m, XG[i]) for i in sel])
        diff = fl - WI[sel]
        ok = bool(np.all(np.abs(diff) <= 2e-5)); caught = not bool(np.all(np.abs(fl - (WI[sel] + 1e-3)) <= 2e-5))
        allok &= ok and caught
        print("WRULER d=%d: %d grid nodes in [%.3f, %.3f] deg; float - interval in [%.2e, %.2e], max |diff| %.2e (<= 2e-5: %s); PLANT "
              "+1e-3 caught %s (moved the test quantity by 1e-3 = %.0f x the tolerance) -> %s"
              % (d, len(sel), math.degrees(XG[sel[0]]), math.degrees(XG[sel[-1]]), diff.min(), diff.max(), np.abs(diff).max(), ok, caught,
                 1e-3 / 2e-5, "PASS" if ok and caught else "FAIL"), flush=True)
    print("# TERMINAL RECORD: wruler %s" % ("PASS" if allok else "FAIL"), flush=True)


def mode_anchor():
    import m5pass_ivk as K
    import m5pass_eng as P
    import m5pass_eng2 as P2
    print("# generator chain/m5pass_check.py (anchor) sha %s   PASS-ENGINE CONTENT-HASH %s" % (sha_self(), P.content_hash()), flush=True)
    print("# STATUS: GENERATED-ARTIFACT -- S7 (v) anchor, chain/m5pass_PASS.md", flush=True)
    print("# TESTED, IN WORDS: the tight family Q_3 u {-q_1} u {eta_5} (pairs at EXACTLY gamma and pi inside the closed box) is discharged "
          "by the interval B234 chain (B_hi < W_lo) at both x faces of every in-scope slab, on the pass's own interval lens table; a "
          "false reference placed below the engine's own latest bound (m5pass_eng2.tight_gate2) is finally refused", flush=True)
    SMPN = np.zeros(256, dtype=np.int64); SMP = np.zeros((256, K.NSMP, 8))
    allok = True; n = 0; worst = math.inf
    for d in (5, 6, 7):
        XG, WI = K.w_table_iv(d)
        for x0 in P.slabs(d):
            fp, fz = P.load_frontier(d, x0)
            X0 = float(fz["X0"]); X1 = float(fz["X1"])
            LTI = np.load(P.lens_table_path(d, x0))["LTI"]
            cache = K.new_lift_cache()
            for x in (X0, X1):
                ok, code, B, W, steps, Wf, Bf = P2.tight_gate2(d, x, LTI, X0, X1, XG, WI, cache, SMPN, SMP)
                n += 1; allok &= ok; worst = min(worst, W - B)
                print("ANCHOR d=%d slab %.1f x=%.4f deg: code %d B_hi %.9f W_lo %.9f margin %.3e; false references %s; refused at W' %.9f "
                      "(its own finest bound %.9f) -> %s" % (d, x0, math.degrees(x), code, B, W, W - B,
                                                            "; ".join("%.9f->%d" % (a, c) for a, c, b in steps), Wf, Bf, "PASS" if ok else "FAIL"), flush=True)
    print("ANCHOR TOTAL %d points: %s; least margin %.3e" % (n, "all PASS" if allok else "FAILURES", worst), flush=True)
    print("# TERMINAL RECORD: anchor %s" % ("PASS" if allok else "FAIL"), flush=True)


if __name__ == "__main__":
    m = sys.argv[1]
    {"check": mode_check, "wruler": mode_wruler, "anchor": mode_anchor}[m]()
