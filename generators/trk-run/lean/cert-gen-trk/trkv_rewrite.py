#!/usr/bin/env python3
"""trkv_rewrite.py -- lane leanperf (2026-10-09). Move the UNBUILT trkcert run files
(lean/cert-gen-trk/run/s<k>/s<k>_<j>.lean) to the vertex form: insert ONE line,
`import SausageLean.Cert.LeanperfTrkV`, after the file's first line `import SausageLean.Cert.TrkLeaf`.
Nothing else in the file changes; the module's priority Decidable instances make every chunk
theorem's `decide +kernel` evaluate the proved-equal `chunkCheckV` (gen_trkv.py).

A file is rewritten only if ALL hold, checked while holding the soak fleet's claim lock
(chain/soak_claim.lock, the lock soak_worker_v3.sh takes around check-and-claim, so no worker
can claim a file mid-rewrite):
  * its soak row leanscope_tf_<s>_<j> has neither chain/soak_ckpt/<row>.done nor <row>.claim;
  * trk_file.sh's own per-file claim run/<s>/claims/<j> does not exist;
  * STATUS.txt / STATUS.redo.txt has no line for it at all (no rc-0, and no failed attempt);
  * it has no .olean (.lake/build/lib/lean/<s>/<j>.olean);
  * its first line is the old import and it does not already carry the new one.
Each rewrite is atomic (temp file + os.replace) and is checked by re-parsing: trk2_parse.parse_file
must return the identical leaves (ids, boxes, routes, Sb/Qb, statements) before and after.
Every rewritten file gets a manifest line: <shard>/<file> <sha256 before> <sha256 after>.
Every skipped file is counted by reason; the manifest header records the scope and the counts.

Usage: python3 -u trkv_rewrite.py [--dry-run] [--limit N] [--shards s0,s1,...] [--files s0/s0_5,...]
"""
import fcntl, hashlib, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
CHAIN = os.path.join(os.path.dirname(LEAN), "chain")
RUN = os.path.join(HERE, "run")
OLEAN = os.path.join(LEAN, ".lake/build/lib/lean")
CK = os.path.join(CHAIN, "soak_ckpt")
LOCK = os.path.join(CHAIN, "soak_claim.lock")
OLD = "import SausageLean.Cert.TrkLeaf"
NEW = "import SausageLean.Cert.LeanperfTrkV"
sys.path.insert(0, os.path.join(LEAN, "cert-gen-trk2"))
import trk2_parse  # noqa: E402  (read-only use; its HEAD list accepts NEW)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def tool_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(LEAN, "cert-gen-trk2/trk2_parse.py")):
        h.update(open(f, "rb").read())
    return h.hexdigest()[:16]


def status_names(s):
    names = set()
    for f in ("STATUS.txt", "STATUS.redo.txt"):
        p = os.path.join(RUN, s, f)
        if os.path.exists(p):
            for line in open(p):
                w = line.split()
                if len(w) >= 2 and not line.startswith("trk_run"):
                    names.add(w[1])
    return names


def main():
    a = sys.argv[1:]; dry = False; limit = None; shards = ["s%d" % k for k in range(8)]; only = None
    while a:
        if a[0] == "--dry-run": dry = True; a = a[1:]
        elif a[0] == "--limit": limit = int(a[1]); a = a[2:]
        elif a[0] == "--shards": shards = a[1].split(","); a = a[2:]
        elif a[0] == "--files": only = set(a[1].split(",")); a = a[2:]
        else: sys.exit(__doc__)
    stamp = time.strftime("%Y%m%d-%H%M")
    man = os.path.join(HERE, "trkv_manifest_%s.txt" % stamp)
    skip = {"row-done": 0, "row-claimed": 0, "file-claim": 0, "status-line": 0, "olean": 0,
            "already-new": 0, "bad-head": 0, "limit": 0, "not-selected": 0}
    rows = []
    lk = open(LOCK, "a")
    fcntl.flock(lk, fcntl.LOCK_EX)
    try:
        t0 = time.time()
        for s in shards:
            st = status_names(s)
            files = sorted((f[:-5] for f in os.listdir(os.path.join(RUN, s)) if f.endswith(".lean")),
                           key=lambda b: int(b.split("_")[1]))
            for b in files:
                key = "%s/%s" % (s, b)
                if only is not None and key not in only: skip["not-selected"] += 1; continue
                row = "leanscope_tf_%s_%s" % (s, b.split("_")[1])
                if os.path.exists(os.path.join(CK, row + ".done")): skip["row-done"] += 1; continue
                if os.path.exists(os.path.join(CK, row + ".claim")): skip["row-claimed"] += 1; continue
                if os.path.exists(os.path.join(RUN, s, "claims", b)): skip["file-claim"] += 1; continue
                if b in st: skip["status-line"] += 1; continue
                if os.path.exists(os.path.join(OLEAN, s, b + ".olean")): skip["olean"] += 1; continue
                path = os.path.join(RUN, s, b + ".lean")
                raw = open(path, "rb").read()
                lines = raw.decode("utf-8").split("\n")
                if NEW in lines: skip["already-new"] += 1; continue
                if lines[0] != OLD: skip["bad-head"] += 1; continue
                if limit is not None and len(rows) >= limit: skip["limit"] += 1; continue
                new = "\n".join([lines[0], NEW] + lines[1:]).encode("utf-8")
                before = trk2_parse.parse_file(path)
                if not dry:
                    tmp = path + ".trkv.tmp"
                    with open(tmp, "wb") as fh:
                        fh.write(new)
                    os.replace(tmp, path)
                    after = trk2_parse.parse_file(path)
                    if after != before:
                        os.replace(path, path + ".trkv.bad")   # never leave a changed-leaf file live
                        open(path, "wb").write(raw)
                        sys.exit("ABORT: %s parses differently after the rewrite (restored)" % key)
                rows.append("%s %s %s" % (key, sha(raw), sha(new)))
        held = time.time() - t0
    finally:
        fcntl.flock(lk, fcntl.LOCK_UN)
    hdr = ["# trkv_manifest -- run files moved to the vertex form (one added import line) by",
           "# lean/cert-gen-trk/trkv_rewrite.py  CONTENT-HASH sha256[:16] = %s (tool + trk2_parse.py)" % tool_hash(),
           "# clock %s; %s; claim lock chain/soak_claim.lock held %.1f s" % (stamp, "DRY RUN" if dry else "LIVE", held),
           "# scope: shards %s under lean/cert-gen-trk/run; rewritten %d; skipped %s" % (
               ",".join(shards), len(rows), " ".join("%s=%d" % kv for kv in skip.items())),
           "# line: <shard>/<file> <sha256 of the file before> <sha256 after>"]
    if not dry:
        open(man, "w").write("\n".join(hdr + rows) + "\n")
    print("\n".join(hdr))
    print("manifest: %s" % (man if not dry else "(dry run, none written)"))


main()
