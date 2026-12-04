#!/usr/bin/env python3
"""STATUS: LIVE -- lane eqclose, 2026-10-02.  Fan-out runner for the (5,5)@2.00 subtrees 9:1 and 9:2 at the
v2 leaf-slack engine chain/eqclose_t6tree_slack2.py (EXACT certified slack), mirroring r1x55_liftprobe.py's
run_pool (read, not imported): every sub-root of r1x55's committed dump r1x55_subroots_d5m5_L200_k9-<i>_D11.txt
is run as the root of its own tree with stall OFF, exactly as the banked pool did.  Differences from that pool:
no lift probe (the route-1 engine's own numbers, which the probe left unchanged), a STATIC shard split
(sub-root j belongs to shard j % N) instead of lock-claiming, and a safety --maxsec only (rule 5).

usage: eqclose_pool.py --index 1|2 --shard k --nshard N   (engine argv is the queue row's, built here)
Writes chain/eqclose_logs/pool_k9-<i>_s<k>of<N>.results (one tab line per finished sub-root, append) and the
engine's own output on stdout.  Ends with '# EQCLOSE POOL END ...' as its terminal record.
Reproduction target per sub-root: the banked r1x55_pool_d5m5_L200_k9-<i>.results line (verdict, depth, boxes).
"""
import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r1x55_drive  # noqa: E402  READ-ONLY: queue_argv / drop

ap = argparse.ArgumentParser()
ap.add_argument("--index", type=int, required=True, choices=[1, 2])
ap.add_argument("--shard", type=int, required=True)
ap.add_argument("--nshard", type=int, required=True)
A = ap.parse_args()

DUMP = os.path.join(HERE, f"r1x55_subroots_d5m5_L200_k9-{A.index}_D11.txt")
RES = os.path.join(HERE, "eqclose_logs", f"pool_k9-{A.index}_s{A.shard}of{A.nshard}.results")
CKDIR = os.path.join(HERE, "eqclose_ckpt")


def read_boxes(path):
    boxes, parent = [], None
    for ln in open(path):
        f = ln.rstrip("\n").split("\t")
        if ln.startswith("# PARENT\t"):
            parent = (tuple(float(x) for x in f[1].split(",")), tuple(float(x) for x in f[2].split(",")))
            continue
        if ln.startswith("#"):
            continue
        if len(f) == 3:
            boxes.append((int(f[0]), (tuple(float(x) for x in f[1].split(",")),
                                      tuple(float(x) for x in f[2].split(",")))))
    return boxes, parent


def same_box(x, y):
    return all(abs(p - q) <= 1e-12 for p, q in zip(x[0] + x[1], y[0] + y[1]))


def done():
    out = set()
    if os.path.exists(RES):
        for ln in open(RES):
            f = ln.split("\t")
            if f and f[0].isdigit():
                out.add(int(f[0]))
    return out


import eqclose_t6tree_slack2 as E  # noqa: E402
_run_tree = E.run_tree
SUBS, PARENT = read_boxes(DUMP)


def run_tree(*a, **kw):
    if kw.get("root") is None:          # ruler trees: untouched
        return _run_tree(*a, **kw)
    if PARENT is None or not same_box(PARENT, kw["root"]):
        print(f"# EQCLOSE POOL REFUSED: the dump's PARENT box is not the root main() read for --subtree 9:{A.index}")
        sys.exit(3)
    mine = [(j, b) for (j, b) in SUBS if j % A.nshard == A.shard]
    have = done()
    ran = 0
    for j, sub in mine:
        if j in have:
            continue
        kw2 = dict(kw)
        kw2["root"] = sub
        kw2["stall"] = False
        ck = kw2.get("ckpt")
        if isinstance(ck, dict):
            ck = dict(ck)
            ck["path"] = os.path.join(CKDIR, f"pool_k9-{A.index}_sub{j}.ckpt")
            kw2["ckpt"] = ck
        print(f"# EQCLOSE POOL SUB-ROOT {j}/{len(SUBS)} of {os.path.basename(DUMP)} (shard {A.shard}/{A.nshard})")
        sys.stdout.flush()
        r = _run_tree(*a, **kw2)
        S = E.EQSLACK
        x = S.get("p_exact")
        line = "\t".join(str(v) for v in (
            j, r["verdict"], r["depth"], sum(s[1] for s in r["stats"]), r["reason"], E.content_hash(),
            S["cf_n"], S["up_n"], repr(S["up_min"]), S["p_n"], repr(S["p_min"]), S["p_neg"],
            "NONE" if x is None else repr(x.numerator / x.denominator),
            "NONE" if x is None else f"{x.numerator}/{x.denominator}", r.get("resumed_from")))
        fd = os.open(RES, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o664)
        try:
            os.write(fd, (line + "\n").encode())
        finally:
            os.close(fd)
        ran += 1
    print(f"# EQCLOSE POOL END index=9:{A.index} shard={A.shard}/{A.nshard} ran={ran} "
          f"done_in_shard={len([j for j, _ in mine if j in done()])}/{len(mine)} enginehash={E.content_hash()}")
    sys.stdout.flush()
    sys.exit(0)


E.run_tree = run_tree
argv = r1x55_drive.drop(r1x55_drive.queue_argv("d5m5_L200", A.index), ("--maxsec",))
argv += ["--tag", f"eqclose_pool_k9-{A.index}_s{A.shard}of{A.nshard}",
         "--ckpt", os.path.join(CKDIR, f"pool_k9-{A.index}_main_s{A.shard}.ckpt"), "--maxsec", "1000000"]
print("# EQCLOSE POOL ARGV " + " ".join(argv))
sys.argv = [E.__file__] + argv
E.main()
