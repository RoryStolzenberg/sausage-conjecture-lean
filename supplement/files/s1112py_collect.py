#!/usr/bin/env python3
r"""s1112py_collect.py -- lane s1112py: pool the S.11 shards into the item's record (and cross-check).

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

Refuses to pool shards whose source hashes or weights hashes differ (rule 15).  Requires every leaf index
0..n-1 exactly once and every shard's terminal line DONE.  The cross-check (rule 7) is formed AFTER the
verdict, against the generator's recorded per-leaf numbers (k4gen.py's 'lower' = the Lean evaluator's lower
end of Mfun(F,2), and 'loss' = its charge upper bound, both at scale 2^48):
  (x1) Lean lower <= my upper bound of Mfun(F,2)  [two enclosures of one number must meet]
  (x2) Lean charge (an upper bound) >= my lower end of the charge
Disagreement counts are printed; the verdict does not use these numbers.
"""
import argparse
import glob
import json
import os
import sys

from flint import arb

HERE = os.path.dirname(os.path.abspath(__file__))


def self_hash():
    """sha256 (16 hex) of this collector's own source: the writer of the record names itself (rule 15)."""
    import hashlib
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]
sys.path.insert(0, HERE)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--leaves", required=True)
    ap.add_argument("--shards", required=True)
    ap.add_argument("--walk-record", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    with open(a.leaves) as f:
        LV = json.load(f)
    leaves = LV["leaves"]
    n = len(leaves)
    hashes, whashes, gates, held = set(), set(), [], set()
    got = {}
    bad_term = []
    for p in sorted(glob.glob(os.path.join(a.shards, "s11_*.jsonl"))):
        with open(p) as f:
            lines = [json.loads(x) for x in f]
        hd, tm = lines[0], lines[-1]
        if not (tm.get("terminal") and tm.get("status") == "DONE"):
            bad_term.append(os.path.basename(p))
            continue
        hashes.add(hd["source_hash"])
        whashes.add(hd["weights_hash"])
        held.add(hd["held"])
        gates.append(hd["orientation_gate"])
        for r in lines[1:-1]:
            if r["i"] in got:
                raise SystemExit("leaf %d twice" % r["i"])
            got[r["i"]] = r
    if len(hashes) != 1 or len(whashes) != 1:
        raise SystemExit("REFUSE: mixed hashes %s %s" % (hashes, whashes))
    missing = [i for i in range(n) if i not in got]
    fails = [r for r in got.values() if not r.get("ok")]
    gate_ok = all(g["refused"] for g in gates)
    S = 2 ** 48
    mins = {}
    x1 = x2 = 0
    x1_worst = None
    Ns = {}
    for i, r in got.items():
        if not r.get("ok"):
            continue
        Ns[r["N"]] = Ns.get(r["N"], 0) + 1
        L = leaves[i]
        for d in ("5", "6", "7"):
            m = arb(r["margin"][d])
            if d not in mins or m < mins[d][0]:
                mins[d] = (m, i)
            if L.get("lean_lower") is not None:
                ll = arb(L["lean_lower"][d]) / S
                up = arb(r["upper"][d])
                if not ll <= up + arb(10) ** -11:
                    x1 += 1
                gap = up - ll
                if x1_worst is None or gap < x1_worst[0]:
                    x1_worst = (gap, i, d)
                lq = arb(L["lean_loss"][d]) / S
                if not lq >= arb(r["charge"][d]) - arb(10) ** -11:
                    x2 += 1
    with open(a.walk_record) as f:
        WR = json.load(f)
    verdict = (not missing and not fails and not bad_term and gate_ok
               and WR["coverage_plant"]["result"].startswith("detected"))
    out = []
    out.append("# S.11 record -- independent interval-arithmetic check (lane s1112py)")
    out.append("")
    out.append("STATUS: GENERATED-ARTIFACT (regenerate with chain/s1112py/s1112py_run_s11.sh + s1112py_collect.py; do not edit)")
    out.append("program: chain/s1112py/s1112py_s11.py  source_hash %s (sha256 16-hex of s1112py_s11.py, s1112py_core.py, "
               "s1112py_weights.py)" % list(hashes)[0])
    out.append("written by: s1112py_collect.py sha256-16 %s (this collector)" % self_hash())
    out.append("walk: source_hash %s ; weights: %s source_hash %s" % (WR["source_hash"], "weights_psi_N4096.json", list(whashes)[0]))
    out.append("input: sausage-conjecture-certs commit %s, lean/cert-gen-k4/work/units/U*.json (1228 units)" % WR["pin"])
    out.append("")
    out.append("statement: for d = 5, 6, 7 and every 4-tuple E of S^{d-1} with its six angles in [a0, b0]^6, "
               "a0 = 203431605571274*2^-48, b0 = 884279719003556*2^-48: Mfun(E,2) >= 2^-48 (paper ssec:four-point, "
               "item S.11; rem:box-ineq; lem:box-ineq (b)).")
    out.append("held: %s" % "; ".join(sorted(held)))
    out.append("")
    out.append("coverage (re-derived from the tree code, every split strictly inside, every unit reached once): %s" % WR["counts"])
    out.append("coverage plant (delete discharged leaf #%d): %s" % (WR["coverage_plant"]["deleted_leaf"], WR["coverage_plant"]["result"]))
    out.append("discharged leaves evaluated: %d of %d; missing %d; failed %d; shards without terminal DONE: %d"
               % (len(got), n, len(missing), len(fails), len(bad_term)))
    out.append("orientation gates (one per shard, false floor above the true value at d=5 must be refused): %d run, %d refused"
               % (len(gates), sum(1 for g in gates if g["refused"])))
    out.append("grid levels used (cells): %s" % dict(sorted(Ns.items())))
    for d in ("5", "6", "7"):
        if d in mins:
            m, i = mins[d]
            L = leaves[i]
            out.append("min certified margin d=%s: %s (Mfun lower - charge upper - 2^-48), at leaf #%d unit %d node %s box %s"
                       % (d, m.str(10, radius=False), i, L["unit"], L["node"], L["box"]))
    out.append("")
    out.append("cross-check vs the generator's recorded per-leaf numbers (rule 7; not used by the verdict):")
    out.append("  (x1) Lean lower end of Mfun <= my upper end: violations %d (smallest gap %s at leaf #%s d=%s)"
               % (x1, x1_worst[0].str(6, radius=False) if x1_worst else "-", x1_worst[1] if x1_worst else "-",
                  x1_worst[2] if x1_worst else "-"))
    out.append("  (x2) Lean charge upper bound >= my charge lower end: violations %d" % x2)
    out.append("")
    out.append("VERDICT: %s" % ("PASS -- every leaf certified; coverage complete" if verdict else "NOT PASSED"))
    if fails:
        out.append("failed leaves: %s" % [(r["i"], r.get("why")) for r in fails[:50]])
    if missing:
        out.append("missing leaves (first 50): %s" % missing[:50])
    txt = "\n".join(out) + "\n"
    with open(a.out + ".tmp", "w") as f:
        f.write(txt)
    os.replace(a.out + ".tmp", a.out)
    print(txt)


if __name__ == "__main__":
    main()
