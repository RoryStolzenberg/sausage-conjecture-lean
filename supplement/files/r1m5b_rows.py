#!/usr/bin/env python3
r"""r1m5b_rows.py -- LANE R1M5B.  The TIME-BOXED SHARD RUNNER for the certified m = 5 engine (r1m5b_cert.py).

STATUS: LIVE -- runner of chain/r1m5b_CERT.md sec 4.  Nothing is queued by this lane; a second reader of
r1m5b_cert.py comes first.

A ROW is (frontier file, permutation seed, start, count).  The ENGINE module is the one the frontier file names
(key "engine"; absent = r1m5b_cert, the held v1) and the row is pinned to that module's content hash.  The frontier file is r1m5b_cert.py's exact DFS of one
(d, x-slab) root to depth K; its boxes are shuffled by the seed (so no row inherits one region's heavy tail) and
the row walks positions [start, start + count) in order, each box EXACTLY (walk_cert) with a node cap.  After
every box it appends one line to its record and flushes -- the CHECKPOINT.  It stops when the CPU budget is
spent; its last line then says where the remainder begins.  A box that hits the node cap is NOT credited:
it is listed RESPLIT and must be re-rooted (mode resplit) and its sub-frontier queued as rows.
Every record names the engine hash (cert engine + its imports + the certified data files) and the frontier
file's sha256; mode `check` REFUSES records with a different engine hash or a different frontier sha, and
reports coverage: every frontier position walked exactly once with undischarged 0, or what is missing.

Modes:
  row     FRONTIER.npz SEED START COUNT BUDGET_S NODECAP EXPECT_HASH  -> one row (stdout = the record);
          REFUSES (exit 3, no box walked) unless r1m5b_cert.py's content hash equals EXPECT_HASH (the row is PINNED)
  plan    FRONTIER.npz SEED COUNT                               -> the row list for a frontier
  check   FRONTIER.npz SEED RECORD...                           -> coverage verdict, keyed on the frontier INDEX; the only
          COVERED verdict line is the literal "VERDICT: COVERED" (the other is "VERDICT: NOT_COVERED"); records are parsed
          strictly (exact header, one header, no truncated line)
  resplit FRONTIER.npz POS SEED K2 OUT.npz                      -> sub-frontier of the box at shuffled position POS
"""
import os, sys, re, math, time, hashlib, resource
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()[:16]


HDR_RE = re.compile(r"^# generator chain/r1m5b_rows\.py \(row, sha ([0-9a-f]{16})\)   ENGINE (\S+)   ENGINE-HASH ([0-9a-f]{16})   "
                    r"FRONTIER (\S+) sha ([0-9a-f]{16})   d=(\d+) x=\[([0-9.]+), ([0-9.]+)\] deg BOX=(\d+)   seed (\d+) start (\d+) "
                    r"count (\d+) budget (\d+) cpu-s node cap (\d+)$")
BOX_RE = re.compile(r"^(BOX|RESPLIT) pos (\d+) idx (\d+) nodes (\d+) undischarged (\d+) maxdepth (-?\d+) leaves ((?:\d+ ){8}\d+) "
                    r"attempts (\d+) refusals (\d+)(?: fallbacks (\d+) calls (\d+))?$")


def parse_row_record(path):
    """STRICT parse of one row record (m5cread_READ sec 3: P1b/P2b substring headers, P9 truncation, P13 second header).
    Returns dict(header fields, lines=[(kind, pos, idx, undischarged)], terminal) or raises ValueError naming the defect."""
    L = open(path).read().splitlines()
    if not L:
        raise ValueError("empty record")
    m = HDR_RE.match(L[0])
    if not m:
        raise ValueError("header does not match the exact row-header format")
    rec = dict(rows_sha=m.group(1), engine=m.group(2), engine_hash=m.group(3), frontier=m.group(4), fsha=m.group(5), d=int(m.group(6)),
               box=int(m.group(9)), seed=int(m.group(10)), start=int(m.group(11)), count=int(m.group(12)), lines=[], terminal=None)
    for k, l in enumerate(L[1:], start=2):
        if l.startswith("# generator"):
            raise ValueError("a second header at line %d" % k)
        if l.startswith("# TERMINAL RECORD"):
            if rec["terminal"] is not None:
                raise ValueError("two terminal lines")
            rec["terminal"] = l
            continue
        if l.startswith("BOX") or l.startswith("RESPLIT"):
            b = BOX_RE.match(l)
            if not b:
                raise ValueError("malformed or truncated box line %d" % k)
            rec["lines"].append((b.group(1), int(b.group(2)), int(b.group(3)), int(b.group(5))))
            continue
        raise ValueError("unrecognised line %d" % k)
    return rec


def coverage(fp, fz, fsha, eh, seed, paths):
    """coverage keyed on the frontier INDEX (the box actually walked is FL[idx]; m5cread P8), with every line's idx required
    to equal the seed's permutation at its position (a changed numpy stream is caught, not trusted).  Returns a dict."""
    nf = fz["FL"].shape[0]
    perm = np.random.default_rng(seed).permutation(nf)
    done = {}; resplit = {}; bad = []; partial = []
    for r in paths:
        try:
            rec = parse_row_record(r)
        except Exception as ex:
            bad.append((r, "UNPARSEABLE: %s" % ex)); continue
        if rec["engine_hash"] != eh or rec["fsha"] != fsha or rec["seed"] != seed:
            bad.append((r, "names engine %s / frontier %s / seed %d, not %s / %s / %d" % (rec["engine_hash"], rec["fsha"], rec["seed"], eh, fsha, seed)))
            continue
        for kind, pos, idx, und in rec["lines"]:
            if not (0 <= pos < nf) or not (0 <= idx < nf):
                bad.append((r, "position %d / index %d out of range" % (pos, idx))); continue
            if perm[pos] != idx:
                bad.append((r, "position %d carries index %d, the seed's permutation says %d" % (pos, idx, perm[pos]))); continue
            if idx in done or idx in resplit:
                bad.append((r, "index %d appears twice" % idx)); continue
            if kind == "RESPLIT":
                resplit[idx] = pos
            else:
                done[idx] = und
        if rec["terminal"] and "PARTIAL" in rec["terminal"]:
            mm = re.search(r"REMAINDER starts at (\d+) \(count (\d+)\)", rec["terminal"])
            partial.append((r, int(mm.group(1)), int(mm.group(2))))
    missing = sorted(set(range(nf)) - set(done) - set(resplit))
    undis = sum(1 for v in done.values() if v != 0)
    return dict(nf=nf, done=done, resplit=resplit, bad=bad, partial=partial, missing=missing, undis=undis)


def cpu():
    r = resource.getrusage(resource.RUSAGE_SELF)
    return r.ru_utime + r.ru_stime


def tables(C, d, X0, X1):
    """the outward lens table and the certified W table, cached on disk keyed by the engine hash."""
    key = "%s_d%d_%.6f_%.6f" % (C.content_hash(), d, X0, X1)   # the engine hash keys the cache: v1 and v2 tables never mix
    p = os.path.join(HERE, "r1m5b_cert_logs", "tables", key + ".npz")
    if os.path.exists(p):
        z = np.load(p)
        return z["LT"], z["XG"], z["WLO"]
    LT, XG, WLO = C.setup(d, X0, X1)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    tmp = p + ".tmp.npz"
    np.savez(tmp, LT=LT, XG=XG, WLO=WLO)
    os.replace(tmp, p)
    return LT, XG, WLO


def main():
    mode = sys.argv[1]
    fp = sys.argv[2]
    fz = np.load(fp)
    fsha = sha_file(fp)
    import importlib
    # the engine module is named by the frontier file (v2 frontiers carry engine="r1m5b_cert2"); v1 files carry none
    engine = str(fz["engine"]) if "engine" in fz.files else "r1m5b_cert"
    C = importlib.import_module(engine)
    eh = C.content_hash()
    nf = fz["FL"].shape[0]
    d = int(fz["d"]); X0 = float(fz["X0"]); X1 = float(fz["X1"]); box = int(fz["box"])
    if mode == "plan":
        seed = int(sys.argv[3]); cnt = int(sys.argv[4])
        for st in range(0, nf, cnt):
            print("row %s %d %d %d" % (fp, seed, st, min(cnt, nf - st)))
        return
    if mode == "row":
        seed, start, count, budget, cap = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), int(float(sys.argv[7]))
        expect = sys.argv[8] if len(sys.argv) > 8 else None
        if expect is None or expect != eh:
            print("REFUSED: row pinned to engine %s, the engine on disk is %s" % (expect, eh)); sys.exit(3)
        if str(fz["hash"]) != eh:
            print("REFUSED: frontier built by engine %s, this engine is %s" % (str(fz["hash"]), eh)); sys.exit(3)
        perm = np.random.default_rng(seed).permutation(nf)
        print("# generator chain/r1m5b_rows.py (row, sha %s)   ENGINE %s   ENGINE-HASH %s   FRONTIER %s sha %s   d=%d x=[%.4f, %.4f] deg BOX=%d   seed %d start %d count %d "
              "budget %.0f cpu-s node cap %d" % (sha_file(os.path.abspath(__file__)), engine, eh, os.path.basename(fp), fsha, d, math.degrees(X0), math.degrees(X1), box, seed, start, count, budget, cap), flush=True)
        LT, XG, WLO = tables(C, d, X0, X1)
        t0 = cpu()
        pos = start
        while pos < start + count:
            if cpu() - t0 > budget:
                break
            i = int(perm[pos])
            out = np.zeros(17); stats = np.zeros(8, dtype=np.int64)
            C.walk_cert(fz["FL"][i].copy(), fz["FH"][i].copy(), LT, X0, X1, XG, WLO, d, box, 100, cap, out, stats)
            tag = "RESPLIT" if out[14] else "BOX"
            print("%s pos %d idx %d nodes %d undischarged %d maxdepth %d leaves %s attempts %d refusals %d fallbacks %d calls %d"
                  % (tag, pos, i, out[0], out[10], out[11], " ".join("%d" % out[c] for c in range(1, 10)), out[12], stats[0], out[15], out[16]),
                  flush=True)
            pos += 1
        if pos >= start + count:
            print("# TERMINAL RECORD: ROW COMPLETE positions [%d, %d)" % (start, start + count), flush=True)
        else:
            print("# TERMINAL RECORD: ROW PARTIAL positions [%d, %d) done; REMAINDER starts at %d (count %d)" % (start, pos, pos, start + count - pos), flush=True)
        sys.stderr.write("cpu %.1f s; maxrss %.0f MB\n" % (cpu() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024))
        return
    if mode == "check":
        seed = int(sys.argv[3]); recs = sys.argv[4:]
        cv = coverage(fp, fz, fsha, eh, seed, recs)
        for b in cv["bad"]:
            print("BAD %s: %s" % b)
        print("# check: engine %s frontier sha %s: %d of %d frontier INDICES walked to completion, %d RESPLIT, %d with undischarged boxes, "
              "%d never walked, %d bad records/lines" % (eh, fsha, len(cv["done"]), cv["nf"], len(cv["resplit"]), cv["undis"], len(cv["missing"]), len(cv["bad"])))
        ok = not cv["resplit"] and not cv["undis"] and not cv["missing"] and not cv["bad"]
        print("VERDICT: %s" % ("COVERED" if ok else "NOT_COVERED"))
        return
    if mode == "resplit":
        pos, seed, K2, outp = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
        perm = np.random.default_rng(seed).permutation(nf)
        i = int(perm[pos])
        LT, XG, WLO = tables(C, d, X0, X1)
        cap = 4_000_000
        FL = np.empty((cap, 11)); FH = np.empty((cap, 11)); above = np.zeros(13); stats = np.zeros(8, dtype=np.int64)
        n2 = C.frontier_cert(fz["FL"][i].copy(), fz["FH"][i].copy(), LT, X0, X1, XG, WLO, d, box, K2, FL, FH, above, stats)
        np.savez_compressed(outp, FL=FL[:n2], FH=FH[:n2], above=above, K=K2, d=d, X0=X0, X1=X1, box=box, hash=eh, grade="cert",
                            parent=fsha, parent_pos=pos, parent_seed=seed, parent_idx=i, engine=getattr(C, "ENGINE", "r1m5b_cert"))
        print("RESPLIT position %d (index %d) of %s: %d sub-boxes at depth %d; leaves above: %d" % (pos, i, fsha, n2, K2, int(above[1:10].sum())))
        return


if __name__ == "__main__":
    main()
