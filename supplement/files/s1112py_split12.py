#!/usr/bin/env python3
r"""s1112py_split12.py -- lane s1112py: split the S.12 walk output into the per-shard inputs of s1112py_run_s12.sh.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.  Writes no result: it only prepares inputs.

Each shard file <outdir>/<kind>_<start>.json holds the leaf list padded with nulls before <start>, so a shard reads
only its own leaves and reports the global leaf indices.  pv shards also carry the table steps.
"""
import argparse
import json
import os

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--walk", required=True)
    ap.add_argument("--pv-out", required=True)
    ap.add_argument("--rl-out", required=True)
    ap.add_argument("--per", type=int, default=500)
    a = ap.parse_args()
    LV = json.load(open(a.walk))
    P, R, steps = LV["P"], LV["R"], LV["table_steps"]
    os.makedirs(a.pv_out, exist_ok=True)
    os.makedirs(a.rl_out, exist_ok=True)
    for s in range(0, len(P), a.per):
        json.dump(dict(P=[None] * s + P[s:s + a.per], table_steps=steps, source_walk=LV["source_hash"]),
                  open(os.path.join(a.pv_out, "pv_%06d.json" % s), "w"))
    for s in range(0, len(R), a.per):
        json.dump(dict(R=[None] * s + R[s:s + a.per], source_walk=LV["source_hash"]),
                  open(os.path.join(a.rl_out, "rl_%06d.json" % s), "w"))
    print("P %d leaves in %d shards; R %d leaves in %d shards" % (len(P), -(-len(P) // a.per), len(R), -(-len(R) // a.per)))
