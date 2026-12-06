#!/usr/bin/env python3
r"""s1112py_collect12.py -- lane s1112py: pool the S.12 walk, point-value shards, region shards and table run.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

Refuses mixed source hashes within a stage; requires every P and R leaf index exactly once, every shard DONE, every
orientation gate refused, all 22 table steps ok.  The cross-checks against the generator's recorded numbers are
formed after the verdict and do not enter it:
  (p1) Lean lower end of N(F) <= my upper end;   (p2) Lean charge vs mine (same step integral: |difference|)
  (r1) Lean Xi lower ends <= my Xi upper ends (per triple)
  (r2) Lean lambda upper bounds (u) vs mine (largest difference, both are upper bounds of one number)
"""
import argparse
import glob
import json
import os

from flint import arb


def self_hash():
    """sha256 (16 hex) of this collector's own source: the writer of the record names itself (rule 15)."""
    import hashlib
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def pool(dirpath, prefix):
    hashes, gates, held, got, bad = set(), [], set(), {}, []
    extra = {}
    for p in sorted(glob.glob(os.path.join(dirpath, prefix + "_*.jsonl"))):
        with open(p) as f:
            lines = [json.loads(x) for x in f]
        hd, tm = lines[0], lines[-1]
        if not (tm.get("terminal") and tm.get("status") == "DONE"):
            bad.append(os.path.basename(p))
            continue
        hashes.add(hd["source_hash"])
        held.add(hd["held"])
        gates.append(hd["orientation_gate"])
        for k in ("psi_hash", "wk_hash"):
            extra.setdefault(k, set()).add(hd.get(k))
        for r in lines[1:-1]:
            if r["i"] in got:
                raise SystemExit("%s leaf %d twice" % (prefix, r["i"]))
            got[r["i"]] = r
    return dict(hashes=hashes, gates=gates, held=held, got=got, bad=bad, extra=extra)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--walk", required=True)
    ap.add_argument("--pv", required=True)
    ap.add_argument("--rl", required=True)
    ap.add_argument("--tab", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    with open(a.walk) as f:
        WR = json.load(f)
    P, R = WR["P"], WR["R"]
    pv = pool(a.pv, "pv")
    rl = pool(a.rl, "rl")
    for st, nm in ((pv, "pv"), (rl, "rl")):
        if len(st["hashes"]) > 1 or any(len(v) > 1 for v in st["extra"].values()):
            raise SystemExit("REFUSE: mixed hashes in %s: %s %s" % (nm, st["hashes"], st["extra"]))
    with open(a.tab) as f:
        TL = [json.loads(x) for x in f]
    th = TL[0]
    tgate = [x for x in TL if x.get("gate")]
    tsteps = [x for x in TL if "step" in x]
    tdone = TL[-1].get("status") == "DONE"
    S = 2 ** 48
    # point-value leaves
    pmiss = [i for i in range(len(P)) if i not in pv["got"]]
    pfail = [r for r in pv["got"].values() if not r.get("ok")]
    pmin = None
    p1 = 0
    p2 = arb(0)
    Ns = {}
    for i, r in pv["got"].items():
        if not r.get("ok"):
            continue
        Ns[r["N"]] = Ns.get(r["N"], 0) + 1
        m = arb(r["margin"])
        if pmin is None or m < pmin[0]:
            pmin = (m, i)
        L = P[i]
        if L.get("lean_lower") is not None:
            if not arb(L["lean_lower"]) / S <= arb(r["upper"]) + arb(10) ** -11:
                p1 += 1
            d = abs(arb(L["lean_charge"]) / S - arb(r["charge"]))
            p2 = p2.max(d)
    # region leaves
    rmiss = [i for i in range(len(R)) if i not in rl["got"]]
    rfail = [r for r in rl["got"].values() if not r.get("ok")]
    rmin = None
    r1 = 0
    r2 = arb(0)
    eff = {}
    for i, r in rl["got"].items():
        if not r.get("ok"):
            continue
        eff[str(r["effort"])] = eff.get(str(r["effort"]), 0) + 1
        m = arb(r["margin"])
        if rmin is None or m < rmin[0]:
            rmin = (m, i)
        L = R[i]["rec"]
        for m_, dd in enumerate(r["detail"]):
            if not arb(L["xiLow"][m_]) / S <= arb(dd["xi_upper"]) + arb(10) ** -11:
                r1 += 1
        r2 = r2.max(abs(arb(sum(L["u"])) / S - arb(r["lam"])))
    tab_ok = tdone and len(tsteps) == th["nsteps"] == 22 and all(x["ok"] for x in tsteps) and all(
        g["refused"] for g in tgate) and th["domain"]["start_le_gamma_min"] and th["domain"]["end_ge_pi"]
    walk_ok = WR["coverage_plant"]["result"].startswith("detected")
    verdict = (walk_ok and not pmiss and not pfail and not pv["bad"] and all(g["refused"] for g in pv["gates"])
               and not rmiss and not rfail and not rl["bad"] and all(g["refused"] for g in rl["gates"]) and tab_ok)
    o = []
    o.append("# S.12 record -- independent interval-arithmetic check (lane s1112py)")
    o.append("")
    o.append("STATUS: GENERATED-ARTIFACT (regenerate with chain/s1112py/s1112py_run_s12.sh, s1112py_tab.py and "
             "s1112py_collect12.py; do not edit)")
    o.append("programs: s1112py_s12.py (walk + point values) source_hash %s; s1112py_rl.py (region boxes) source_hash %s; "
             "s1112py_tab.py (table hypothesis) source_hash %s" % (WR["source_hash"], "/".join(rl["hashes"]),
                                                                  th["source_hash"]))
    o.append("written by: s1112py_collect12.py sha256-16 %s (this collector)" % self_hash())
    o.append("weights: psi %s, kernels %s (s1112py_weights.py, s1112py_wk.py)" % (
        "/".join(x for x in pv["extra"].get("psi_hash", []) if x), "/".join(x for x in pv["extra"].get("wk_hash", []) if x)))
    o.append("input: sausage-conjecture-certs commit %s: lean/cert-gen-p55/work/units/U*.json (54961 units, streamed), "
             "lean/cert-gen-p55/table/out/P55Tab/C<n>.lean, C<n>D.lean (22 steps)" % WR["pin"])
    o.append("")
    o.append("statement: d = 5; for every 4-code E' of S^4 at separation gamma_0 (angles in [a0, b0]^6), "
             "N(E') >= 2^-48 (paper ssec:four-point, item S.12; cor:five-from-four then gives Mfun(Q) >= (5/4) 2^-48 "
             "for admissible Q in R^5 with five vectors).  Leaves: SYMM, EMPTY, point-value (lem:layer-box (a) with the "
             "22-step c, whose hypothesis is checked separately on the shipped parameter cover), region "
             "(lem:region3 with lem:layer-box (b) and lambda).")
    o.append("held: walk/pv: %s" % "; ".join(sorted(pv["held"])))
    o.append("held: region: %s" % "; ".join(sorted(rl["held"])))
    o.append("held: table: %s" % th["held"])
    o.append("")
    o.append("coverage (re-derived from the tree code): %s" % WR["counts"])
    o.append("coverage plant (delete leaf #%d): %s" % (WR["coverage_plant"]["deleted_leaf"], WR["coverage_plant"]["result"]))
    o.append("point-value leaves: %d of %d evaluated; missing %d; failed %d; shards not DONE %d; orientation gates "
             "%d run, %d refused; grid levels %s" % (len(pv["got"]), len(P), len(pmiss), len(pfail), len(pv["bad"]),
                                                    len(pv["gates"]), sum(1 for g in pv["gates"] if g["refused"]),
                                                    dict(sorted(Ns.items()))))
    if pmin:
        L = P[pmin[1]]
        o.append("  min certified margin (N lower - step charge - 2^-48): %s at P-leaf #%d unit %d id %s box %s"
                 % (pmin[0].str(10, radius=False), pmin[1], L["unit"], L["id"], L["lo"] + L["hi"]))
    o.append("region leaves: %d of %d evaluated; missing %d; failed %d; shards not DONE %d; orientation gates %d run, "
             "%d refused; effort levels used %s" % (len(rl["got"]), len(R), len(rmiss), len(rfail), len(rl["bad"]),
                                                   len(rl["gates"]), sum(1 for g in rl["gates"] if g["refused"]), eff))
    if rmin:
        L = R[rmin[1]]
        o.append("  min certified margin (sum Xi lower - rate charges - lambda/2 - 2^-48): %s at R-leaf #%d unit %d id %s "
                 "box %s" % (rmin[0].str(10, radius=False), rmin[1], L["unit"], L["id"], L["lo"] + L["hi"]))
    o.append("table hypothesis: steps %d of 22 ok; domain %s; gate %s; boxes %d; my tau floor >= shipped floor on every "
             "floored step; least (rate lower bound - v) per step: %s" % (
                 sum(1 for x in tsteps if x["ok"]), th["domain"], [(g["planted"], g["refused"]) for g in tgate],
                 sum(x["boxes"] or 0 for x in tsteps), [x["worst_minus_v"] for x in tsteps]))
    o.append("")
    o.append("cross-checks vs the generator's recorded numbers (rule 7; not used by the verdict):")
    o.append("  (p1) Lean lower end of N <= my upper end: violations %d" % p1)
    o.append("  (p2) largest |Lean step charge - my step charge|: %s" % p2.str(5, radius=False))
    o.append("  (r1) Lean Xi lower ends <= my Xi upper ends: violations %d" % r1)
    o.append("  (r2) largest |Lean sum of lambda upper bounds - mine|: %s" % r2.str(5, radius=False))
    o.append("")
    o.append("VERDICT: %s" % ("PASS -- every leaf certified, the table hypothesis certified, coverage complete" if verdict
                              else "NOT PASSED"))
    if pfail:
        o.append("failed P leaves (first 30): %s" % [(r["i"], r.get("why")) for r in pfail[:30]])
    if rfail:
        o.append("failed R leaves (first 30): %s" % [(r["i"], r.get("why")) for r in rfail[:30]])
    txt = "\n".join(o) + "\n"
    with open(a.out + ".tmp", "w") as f:
        f.write(txt)
    os.replace(a.out + ".tmp", a.out)
    print(txt)


if __name__ == "__main__":
    main()
