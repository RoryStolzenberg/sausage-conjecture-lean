#!/usr/bin/env python3
"""STATUS: LIVE -- ptinst driver, 2026-09-25.  Re-runs derive1_DC_ (5,4) subtree rows
under a chosen engine, by reading derive1's OWN queue row out of chain/soak_jobs.tsv and
changing only: the engine path, --tag, --ckpt (into ptinst_logs/ckpt/), --gate-artifact
(kept / dropped), and any --set overrides named on the command line.  Everything else is
the queue row's argv verbatim, so a held setting cannot drift silently (rule 19).

One segment per subtree (derive1's rows allowed two 1800 s segments; every derive1
(5,4) subtree except L200 9:0 finished inside the first).

usage: ptinst_r1drive.py --engine PATH --cell d5m4_L200 --idx 1 [2 ...] [--jobs N]
       [--gate keep|drop] [--set --maxdepth=60 ...] [--label r1]
Logs: chain/ptinst_logs/<label>_<cell>_k9-<i>.log (first line is the exact argv).
"""
import argparse
import os
import shlex
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, "ptinst_logs")
CKPT = os.path.join(LOGS, "ckpt")


def queue_argv(cell, idx):
    tag = f"derive1_DC_{cell}_k9-{idx}_K8"
    with open(os.path.join(HERE, "soak_jobs.tsv")) as fh:
        rows = [ln for ln in fh if ln.split("\t", 1)[0] == tag]
    if len(rows) != 1:
        raise SystemExit(f"REFUSED: {len(rows)} queue rows named {tag}")
    cmd = rows[0].split("\t")[1]
    toks = shlex.split(cmd)
    i = toks.index("python3")
    j = toks.index(">>")
    argv = toks[i:j]
    assert argv[1] == "-u" and argv[2].endswith("v4e1_t6tree_v4e.py"), argv[:3]
    return argv


def build(engine, cell, idx, gate, sets, label):
    argv = queue_argv(cell, idx)
    argv[2] = os.path.abspath(engine)

    def setopt(opt, val):
        k = argv.index(opt)
        argv[k + 1] = val

    setopt("--tag", f"ptinst_{label}_{cell}_k9-{idx}")
    setopt("--ckpt", os.path.join(CKPT, f"{label}_{cell}_k9-{idx}.ckpt"))
    if gate == "drop":
        k = argv.index("--gate-artifact")
        del argv[k:k + 2]
    for s in sets:
        opt, val = s.split("=", 1)
        if val == "@DROP":
            k = argv.index(opt)
            del argv[k:k + 2]
        elif opt in argv:
            setopt(opt, val)
        else:
            argv += [opt, val]
    return argv


def run(argv, log):
    ck = argv[argv.index("--ckpt") + 1]
    if os.path.exists(ck):
        raise SystemExit(f"REFUSED: checkpoint {ck} exists; this driver starts clean only")
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
               MKL_NUM_THREADS="1")
    with open(log, "w") as fh:
        fh.write("# PTINST ARGV: " + shlex.join(argv) + "\n")
        fh.flush()
        rc = subprocess.call(argv, stdout=fh, stderr=subprocess.STDOUT, env=env, cwd=HERE)
        fh.write(f"# PTINST RC: {rc}\n")
    return rc


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--engine", required=True)
    p.add_argument("--cell", required=True)
    p.add_argument("--idx", nargs="+", required=True)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--gate", choices=("keep", "drop"), default="keep")
    p.add_argument("--set", action="append", default=[])
    p.add_argument("--label", required=True)
    a = p.parse_args()
    os.makedirs(CKPT, exist_ok=True)
    idxs = []
    for s in a.idx:
        if "-" in s:
            lo, hi = s.split("-")
            idxs += list(range(int(lo), int(hi) + 1))
        else:
            idxs.append(int(s))
    jobs = []
    for i in idxs:
        argv = build(a.engine, a.cell, i, a.gate, a.set, a.label)
        jobs.append((argv, os.path.join(LOGS, f"{a.label}_{a.cell}_k9-{i}.log")))

    def one(j):
        rc = run(*j)
        print(f"{os.path.basename(j[1])} rc={rc}", flush=True)
        return rc

    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        rcs = list(ex.map(one, jobs))
    print(f"# PTINST DONE {len(rcs)} runs, rc set {sorted(set(rcs))}", flush=True)


if __name__ == "__main__":
    main()
