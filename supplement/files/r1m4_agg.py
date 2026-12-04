#!/usr/bin/env python3
r"""r1m4_agg.py -- LANE R1M4.  Aggregate r1m4_bnb.py shard records into ONE verdict on the S^2 form of R1.

REFUSES (exit 3) unless ALL of:
  * every shard record is TERMINAL (a VERDICT line), its orientation gate printed PASS, and its
    VERDICT is PASS with FAILURES 0;
  * every shard carries the SAME generator CONTENT-HASH, and it equals the hash of r1m4_bnb.py (+ its
    imports) ON DISK now (rule 15: shards of different engines are never pooled);
  * the shards' domains PARTITION the target domain: for every y-slab the slabs tile
    [YLO, 55 deg] with no gap or overlap, and within a slab the (a, b, c, e, f) boxes -- a clipped to
    [gamma, min(2 Y1, pi)] exactly as the engine clips it -- have pairwise-disjoint interiors and
    total volume equal to the domain's (so they cover it up to a null set, and each box is closed).
Prints the pooled discharge counts and the per-y-bin minimum certified LB (rule 13).
Usage: python3 -u r1m4_agg.py YLO_deg MANIFEST     (MANIFEST: one shard record path per line)
"""
import os, sys, re, math, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r1m4_bnb as B

GAMD = math.degrees(B.GAM - B.GUARD_ANG)     # the engine starts the a-domain a guard below float gamma


def parse(path):
    t = open(path).read()
    r = {"path": path}
    m = re.search(r"CONTENT-HASH ([0-9a-f]{16})", t); r["hash"] = m.group(1) if m else None
    m = re.search(r"slab y in \[([0-9.]+), ([0-9.]+)\] deg; a in \[([0-9.]+), ([0-9.]+)\] deg", t)
    r["Y0"], r["Y1"], r["A0"], r["A1"] = (float(v) for v in m.groups()) if m else (None,) * 4
    m = re.search(r"SUB-BOX \(b, c, e, f\) deg: \[([-0-9.]+), ([-0-9.]+)\] \[([-0-9.]+), ([-0-9.]+)\] \[([-0-9.]+), ([-0-9.]+)\] \[([-0-9.]+), ([-0-9.]+)\]", t)
    r["bcef"] = [float(v) for v in m.groups()] if m else [0.0, 180.0, 0.0, 180.0, 0.0, 180.0, 0.0, 360.0]
    r["gate"] = "; PASS" in (re.search(r"ORIENTATION GATE.*", t).group(0) if re.search(r"ORIENTATION GATE.*", t) else "")
    m = re.search(r"^VERDICT (\w+)", t, re.M); r["verdict"] = m.group(1) if m else None
    m = re.search(r"^FAILURES (\d+)", t, re.M); r["fails"] = int(m.group(1)) if m else None
    r["vacuous"] = "VERDICT PASS (vacuous)" in t
    if r["vacuous"]:
        r["verdict"] = "PASS"
    m = re.search(r"boxes by discharge: (.*?)  total=(\d+)", t)
    r["counts"] = dict((k, int(v)) for k, v in re.findall(r"([\w-]+)=(\d+)", m.group(1))) if m else {}
    r["bins"] = [(float(a), float(b), (None if v.startswith("no") else float(v)))
                 for a, b, v in re.findall(r"#   y in \[([0-9.]+), ([0-9.]+)\]: (\S+(?: MARGIN box)?)", t)]
    return r


def main():
    ylo = float(sys.argv[1]); man = sys.argv[2]
    paths = [l.strip() for l in open(man) if l.strip() and not l.startswith("#")]
    disk = B.content_hash()
    print("# generator chain/r1m4_agg.py (imports r1m4_bnb.py READ-ONLY); r1m4_bnb.py CONTENT-HASH on disk %s" % disk)
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); dossier chain/r1m4_R1M4.md")
    print("# TESTED: all %d shard records terminal, gate PASS, VERDICT PASS, one engine hash equal to disk, and the shards "
          "PARTITION y in [%.4f, 55] x a in [gamma - 1e-7 rad, min(2 Y1, 180)] x b,c,e in [0,180] x f in [0,360] (degrees)" % (len(paths), ylo))
    R = [parse(os.path.join(HERE, p) if not os.path.isabs(p) else p) for p in paths]
    bad = []
    hashes = sorted(set(r["hash"] for r in R))
    print("# engine hashes pooled: %s" % hashes)
    if hashes != [disk]:
        bad.append("engine hash set %s != disk %s" % (hashes, disk))
    for r in R:
        if not r["gate"]: bad.append("gate not PASS: %s" % r["path"])
        if r["verdict"] != "PASS": bad.append("verdict %s: %s" % (r["verdict"], r["path"]))
        if not r["vacuous"] and r["fails"] != 0: bad.append("failures %s: %s" % (r["fails"], r["path"]))
    # ---- partition check
    slabs = sorted(set((r["Y0"], r["Y1"]) for r in R))
    ycur = ylo
    for (y0, y1) in slabs:
        if abs(y0 - ycur) > 1e-9: bad.append("y-slab gap/overlap at %.6f (next slab starts %.6f)" % (ycur, y0))
        ycur = y1
    if abs(ycur - 55.0) > 1e-9: bad.append("y-slabs end at %.6f, not 55" % ycur)
    for (y0, y1) in slabs:
        S = [r for r in R if (r["Y0"], r["Y1"]) == (y0, y1)]
        amax = min(2 * y1, 180.0)
        boxes = []
        for r in S:
            if r["vacuous"] and r["A0"] is None:
                continue
            bx = [(max(r["A0"], GAMD), min(r["A1"], amax))] + [(r["bcef"][2 * t], r["bcef"][2 * t + 1]) for t in range(4)]
            if all(h > l for l, h in bx):
                boxes.append(bx)
        vol = sum(math.prod(h - l for l, h in bx) for bx in boxes)
        dom = (amax - GAMD) * 180.0 ** 3 * 360.0
        if abs(vol - dom) > 1e-9 * dom:
            bad.append("slab [%.4f, %.4f]: shard volume %.6e != domain %.6e" % (y0, y1, vol, dom))
        for b1, b2 in itertools.combinations(boxes, 2):
            if all(min(h1, h2) - max(l1, l2) > 1e-12 for (l1, h1), (l2, h2) in zip(b1, b2)):
                bad.append("slab [%.4f, %.4f]: overlapping shards" % (y0, y1))
    tot = {}
    for r in R:
        for k, v in r["counts"].items():
            tot[k] = tot.get(k, 0) + v
    print("# pooled boxes by discharge: %s  total=%d" % (", ".join("%s=%d" % kv for kv in sorted(tot.items())), sum(tot.values())))
    print("# minimum certified LB of MARGIN-discharged boxes, by y (rule 13):")
    per = {}
    for r in R:
        for a, b, v in r["bins"]:
            if v is not None:
                per[(a, b)] = min(per.get((a, b), math.inf), v)
    for (a, b) in sorted(per):
        print("#   y in [%.3f, %.3f]: %+.6e" % (a, b, per[(a, b)]))
    if bad:
        for b in bad:
            print("REFUSED: " + b)
        print("AGGREGATE VERDICT: REFUSED (%d problem(s))" % len(bad))
        sys.exit(3)
    print("AGGREGATE VERDICT: PASS -- every 4-point gamma-code on S^2 with 0 in conv is, at every y in [%.4f, 55] deg, "
          "either not in case (c) or has certified M_2 > 0" % ylo)


if __name__ == "__main__":
    main()
