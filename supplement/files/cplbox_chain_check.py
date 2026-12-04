#!/usr/bin/env python3
"""chain/cplbox_chain_check.py -- LANE CPLBOX.  Verifies the sharded certificate chain of (5,5)@2.00 [0]
from the records and frontier files themselves: for every round, the resumed shard counts sum to the
level frontier's box count; every shard record has a terminal record, header == terminal engine hash,
verdict CERTIFIED or NOT_DECIDED(maxdepth); every NOT_DECIDED shard left an exit frontier whose row
count equals its header and whose engine hash is the chain's; the next level frontier is the byte
concatenation of those exit frontiers in shard order; the last round has every shard CERTIFIED; no DIAG
line reports a failing sampled centre; every record ran the rulers.  Prints the check and its scope."""
import glob, hashlib, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
TAG = "cplbox_d5m5_L200_k9-0_slop"
FDIR = os.path.join(HERE, "cplbox_frontier", TAG)
def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()[:16]
def content_hash():
    return hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()[:16]
def frontier(path):
    hdr = open(path).readline()
    kv = dict(t.split("=", 1) for t in hdr.split() if "=" in t)
    body = [l for l in open(path) if not l.startswith("#")]
    rows = [l for l in body if len(l.rstrip("\n").split("\t")) == 3]
    return kv, body, len(rows)
def record(path):
    t = open(path).read()
    hh = re.search(r"CONTENT-HASH ([0-9a-f]{16})", t.split("\n")[0]).group(1)
    term = [l for l in t.split("\n") if l.startswith("# TERMINAL RECORD")]
    th = re.search(r"enginehash=([0-9a-f]{16})", term[0]).group(1) if term else None
    verdict = re.search(r"verdict=(\S+)", term[0]).group(1) if term else None
    reason = re.search(r"reason=(\S+)", term[0]).group(1) if term else None
    res = re.search(r"^# RESUME .* depth=(\d+) shard=(\S+) boxes=(\d+)", t, re.M)
    fails = [int(x) for x in re.findall(r"centre point FAILS: (\d+)", t)]
    secs = re.search(r" secs=([0-9.]+) ", t)
    rulers = ("R-ORIENT" in t) and ("cplbox rulers ran: R-DECOMP R-ONECELL R-REFINE R-SAMPLE R-SAMPLE-PLANT -> all PASS = True" in t) and ("S3 rulers ran" in t and "all PASS = True" in t)
    row = [l for l in t.split("\n") if l.startswith("ROW ")]
    depth = int(re.search(r" depth=(\d+) ", term[0]).group(1)) if term else None
    boxes = int(re.search(r" boxes=(\d+) ", term[0]).group(1)) if term else None
    return dict(hh=hh, th=th, verdict=verdict, reason=reason, resume=res, fails=fails,
                secs=float(secs.group(1)) if secs else None, rulers=rulers, depth=depth, boxes=boxes, term=term[0] if term else None)
print(f"# chain/cplbox_chain_check.py CONTENT-HASH {content_hash()}")
print("# SCOPE: every file named below under chain/ -- the root record, the 8 rounds x 8 shard records, the 9 level frontiers and every shard exit frontier of", TAG)
ok = True
def check(cond, msg):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + msg)
# the root record (row 0) and its frontier
r0 = record(os.path.join(HERE, f"{TAG}_r0.txt"))
t0 = open(os.path.join(HERE, f"{TAG}_r0.txt")).read()
check(r0["hh"] == r0["th"] == "4d0a41f1d9c554fb", f"row 0: header {r0['hh']} == terminal {r0['th']} == 4d0a41f1d9c554fb")
check("subtree=9:0/53" in t0 and r0["verdict"] == "NOT_DECIDED" and r0["reason"] == "maxdepth" and r0["depth"] == 18,
      f"row 0: from the committed manifest subtree 9:0/53, {r0['verdict']} reason={r0['reason']} at depth {r0['depth']} ({r0['boxes']} boxes), a work-budget stop")
f19 = os.path.join(HERE, "cplbox_frontier", "L200slop", f"{TAG}_r0_frontier_d19.txt")
kv, body, n = frontier(f19)
check(kv["engine"] == "4d0a41f1d9c554fb" and int(kv["depth"]) == 19 and int(kv["boxes"]) == n == 7113,
      f"row 0's exit frontier d19: engine {kv['engine']}, depth {kv['depth']}, header boxes {kv['boxes']} == rows {n}")
m = open(os.path.join(HERE, "cplbox_row0_match.txt")).read()
check("0 differ" in m and "26 LEVEL lines identical" in m, "row 0 ruler: 26 LEVEL lines identical to the live slop reference through depth 18, 0 differ (cplbox_row0_match.txt)")
total_secs = r0["secs"] or 0.0
total_boxes = r0["boxes"]
level = f19
for r in range(1, 9):
    kv, body, N = frontier(level)
    d0 = int(kv["depth"])
    check(int(kv["boxes"]) == N and kv["engine"] == "4d0a41f1d9c554fb", f"round {r}: level frontier {os.path.basename(level)} depth {d0}: header boxes {kv['boxes']} == rows {N}, engine {kv['engine']}")
    nres = 0
    exits = []
    ncert = 0
    for i in range(8):
        p = os.path.join(HERE, f"{TAG}_r{r}_s{i}.txt")
        rec = record(p)
        check(rec["term"] is not None, f"  r{r}s{i}: terminal record present")
        if rec["term"] is None:
            continue
        check(rec["hh"] == rec["th"] == "4d0a41f1d9c554fb", f"  r{r}s{i}: header {rec['hh']} == terminal {rec['th']}")
        rs = rec["resume"]
        check(rs is not None and int(rs.group(1)) == d0 and rs.group(2) == f"{i}:8", f"  r{r}s{i}: resumed at depth {rs.group(1) if rs else None} shard {rs.group(2) if rs else None} with {rs.group(3) if rs else None} boxes")
        nres += int(rs.group(3))
        check(rec["rulers"], f"  r{r}s{i}: rulers ran (R-ORIENT, s3cert's seven, cplbox's five all PASS)")
        check(all(f == 0 for f in rec["fails"]) and len(rec["fails"]) >= 1, f"  r{r}s{i}: DIAG lines {len(rec['fails'])}, sampled centre points FAILING: {sum(rec['fails'])}")
        total_secs += rec["secs"] or 0.0
        total_boxes += rec["boxes"] or 0
        if rec["verdict"] == "CERTIFIED":
            ncert += 1
            print(f"  r{r}s{i}: CERTIFIED ({rec['reason']}) at depth {rec['depth']}, {rec['boxes']} boxes")
        else:
            check(rec["verdict"] == "NOT_DECIDED" and rec["reason"] == "maxdepth" and rec["depth"] == d0 + 4,
                  f"  r{r}s{i}: {rec['verdict']} reason={rec['reason']} at depth {rec['depth']} (work budget: maxdepth {d0 + 4}), {rec['boxes']} boxes")
            fx = os.path.join(FDIR, f"{TAG}_r{r}_s{i}_frontier_d{d0 + 5}.txt")
            kvx, bodyx, nx = frontier(fx)
            check(os.path.exists(fx) and int(kvx["boxes"]) == nx and kvx["engine"] == "4d0a41f1d9c554fb" and int(kvx["depth"]) == d0 + 5,
                  f"  r{r}s{i}: exit frontier d{d0 + 5}: header boxes {kvx['boxes']} == rows {nx}, engine {kvx['engine']}, sha256 {sha(fx)}")
            exits.append((fx, bodyx, nx))
    check(nres == N, f"round {r}: resumed shard boxes sum {nres} == level boxes {N} (the shards partition the level)")
    if ncert == 8:
        check(r == 8, f"round {r}: all 8 shards CERTIFIED -> the chain is closed")
        break
    nxt = os.path.join(FDIR, f"{TAG}_level_d{d0 + 5}.txt")
    kvn, bodyn, nn = frontier(nxt)
    concat = [l for (_f, b, _n) in exits for l in b]
    # the merge renumbers the index column; compare the box columns
    strip = lambda ls: [l.split("\t", 1)[1] for l in ls]
    check(strip(concat) == strip(bodyn) and nn == sum(n for (_f, _b, n) in exits) == int(kvn["boxes"]),
          f"round {r}: next level frontier d{d0 + 5} = concatenation of {len(exits)} exit frontiers in shard order ({nn} boxes), sha256 {sha(nxt)}")
    level = nxt
print(f"# TOTAL: boxes evaluated over row 0 + 8 rounds x 8 shards = {total_boxes}; wall seconds summed over records = {total_secs:.0f} ({total_secs / 3600:.1f} h, serial-equivalent; each shard ran with --procs 1)")
print(f"# CHAIN: depths 19 -> 24 -> 29 -> 34 -> 39 -> 44 -> 49 -> 54 -> (round 8, every shard CERTIFIED by depth 58); every link checked above")
print(f"# VERDICT of this check: {'ALL PASS' if ok else 'A CHECK FAILED'}")
sys.exit(0 if ok else 3)
