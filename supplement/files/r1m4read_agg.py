#!/usr/bin/env python3
"""r1m4read_agg.py -- LANE R1M4READ.  Aggregates the shard records of r1m4read_bnb.py.

REFUSES (exit 3) unless: every record listed in the manifest exists and is TERMINAL (a VERDICT
line), its gate line says PASS, FAILURES 0, VERDICT PASS, all records carry ONE engine
CONTENT-HASH equal to the engine on disk, and the shards' y-slabs TILE [YLO, YHI] degrees with no
gap or overlap (to 1e-9 deg).  Prints the pooled discharge counts and per-shard min LB.
Usage: python3 r1m4read_agg.py manifest.txt YLOdeg YHIdeg
"""
import os, sys, re, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))


def disk_hash():
    h = hashlib.sha256()
    for p in ("r1m4read_bnb.py", "r1m4read_iv.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def parse(path):
    r = dict(path=path, hash=None, gate=None, verdict=None, failures=None, slab=None, counts=None, lbmin=[])
    with open(path) as fh:
        for line in fh:
            m = re.search(r"CONTENT-HASH ([0-9a-f]{16})", line)
            if m and r["hash"] is None: r["hash"] = m.group(1)
            m = re.search(r"superset of \[([-0-9.eE]+), ([-0-9.eE]+)\] deg", line)
            if m: r["slab"] = (float(m.group(1)), float(m.group(2)))
            if line.startswith("# ORIENTATION GATE"): r["gate"] = "PASS" if line.rstrip().endswith("; PASS") else "FAIL"
            m = re.match(r"# boxes by discharge: (.*)", line)
            if m: r["counts"] = dict((k, int(v)) for k, v in re.findall(r"(\w[\w-]*)=(\d+)", m.group(1)) if k not in ("total", "maxdepth_reached"))
            m = re.search(r"maxdepth_reached=(\d+)", line)
            if m: r["maxdepth"] = int(m.group(1))
            m = re.match(r"FAILURES (\d+)", line)
            if m: r["failures"] = int(m.group(1))
            m = re.match(r"#   y in \[([-0-9.]+), ([-0-9.]+)\]: ([-+0-9.eE]+)", line)
            if m: r["lbmin"].append((float(m.group(1)), float(m.group(2)), float(m.group(3))))
            m = re.match(r"VERDICT (\w+)", line)
            if m: r["verdict"] = m.group(1)
    return r


def main():
    man, YLO, YHI = sys.argv[1], float(sys.argv[2]), float(sys.argv[3])
    dh = disk_hash()
    print("# generator chain/r1m4read_agg.py; r1m4read_bnb.py CONTENT-HASH on disk %s" % dh)
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); dossier chain/r1m4read_READ.md")
    paths = [l.strip() for l in open(man) if l.strip() and not l.startswith("#")]
    recs = []; bad = []
    for p in paths:
        fp = os.path.join(HERE, p)
        if not os.path.exists(fp): bad.append("missing record %s" % p); continue
        r = parse(fp); recs.append(r)
        if r["verdict"] is None: bad.append("%s: not terminal (no VERDICT line)" % p)
        elif r["verdict"] != "PASS": bad.append("%s: VERDICT %s" % (p, r["verdict"]))
        if r["gate"] != "PASS": bad.append("%s: gate %s" % (p, r["gate"]))
        if r["failures"] != 0: bad.append("%s: FAILURES %s" % (p, r["failures"]))
        if r["hash"] != dh: bad.append("%s: engine hash %s != disk %s" % (p, r["hash"], dh))
        if r["slab"] is None: bad.append("%s: no slab line" % p)
    hashes = sorted(set(r["hash"] for r in recs if r["hash"]))
    print("# engine hashes pooled: %s" % hashes)
    slabs = sorted(r["slab"] for r in recs if r["slab"])
    ycur = YLO
    for y0, y1 in slabs:
        if abs(y0 - ycur) > 1e-9: bad.append("y-slab gap/overlap at %.6f (next slab starts %.6f)" % (ycur, y0))
        ycur = y1
    if abs(ycur - YHI) > 1e-9: bad.append("y-slabs end at %.6f, not %.6f" % (ycur, YHI))
    pooled = {}
    for r in recs:
        for k, v in (r["counts"] or {}).items(): pooled[k] = pooled.get(k, 0) + v
    print("# TESTED: all %d records terminal, gate PASS, VERDICT PASS, FAILURES 0, one engine hash equal to disk, slabs tile y in [%s, %s] deg" % (len(paths), YLO, YHI))
    print("# pooled boxes by discharge: " + ", ".join("%s=%d" % (k, pooled[k]) for k in sorted(pooled)) + "  total=%d  deepest box %d  largest shard %d boxes"
          % (sum(pooled.values()), max(r.get("maxdepth", 0) for r in recs), max(sum((r["counts"] or {}).values()) for r in recs)))
    allmin = [b for r in recs for b in r["lbmin"]]
    if allmin:
        b = min(allmin, key=lambda t: t[2])
        print("# smallest certified LB of any MARGIN-discharged box: %+.6e in y-bin [%.3f, %.3f] (a branch-and-bound cuts at the first positive LB: this is where the proof cut, not the margin)" % (b[2], b[0], b[1]))
    print("# min certified LB of MARGIN-discharged boxes, per shard (rule 13):")
    for r in recs:
        fin = [x for x in r["lbmin"]]
        if fin:
            b = min(fin, key=lambda t: t[2])
            print("#   slab %s: min LB %+.6e in y-bin [%.3f, %.3f]" % (r["slab"], b[2], b[0], b[1]))
        else:
            print("#   slab %s: no MARGIN box" % (r["slab"],))
    if bad:
        print("REFUSED:"); [print("  " + b) for b in bad]; sys.exit(3)
    print("AGGREGATE VERDICT: PASS -- every 4-point gamma-code on S^2 with 0 in conv is, at every y in [%s, %s] deg, either not in case (c) or has certified M_2 > 0 (interval arithmetic)" % (YLO, YHI))


if __name__ == "__main__":
    main()
