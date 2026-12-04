#!/usr/bin/env python3
"""STATUS: LIVE -- lane r1x55 row driver, 2026-09-25.  Runs certified subtrees again at a
ROUTE-1 engine under chain/r1x55_liftprobe.py, one after another inside ONE soak row, with
the ORIGINAL certifying command line taken from the original queue row in
chain/soak_jobs.tsv and changed ONLY in: engine path (the route-1 copy, run through the
probe), --tag, --ckpt (into chain/r1x55_ckpt/), --gate-artifact DROPPED (the engines
refuse the d9e377a8 artifact at a new hash, so the rulers run in-process, as in ptinst's
route-1 runs), and --maxsec (this row's remaining wall budget).  Everything else is the
queue row's argv verbatim, so a held setting cannot drift silently (rule 19).

cells:
  d5m5_L200  original rows coordE_TF_d5m5_L200_k9-<i>_K8  (engine d9e377a828deaaa6)
  d5m5_L204  original rows bankF1_DC_d5m5_L204_k9-<i>_K8  (engine d9e377a828deaaa6)
  d5m4_L200w1  the width1 K = 8 record width1v2_d5m4_L200_k9-0_K8.txt (engine
             d966a3cf270845e8): no queue row exists; the argv is rebuilt from the record's
             HELD line and is VALIDATED by the --plain run, which must reproduce the record.

usage: r1x55_drive.py --cell C --idx 3 5-9 ... --label L [--plant EPS] [--budget SECS]
                      [--plain] [--print-argv]
Logs (append; the first line of each run is the exact argv):
  chain/r1x55_logs/<label>_<cell>_k9-<i>.log
A subtree whose log already carries a CERTIFIED/REFUTED terminal record is SKIPPED, so a
re-claimed row does not redo finished work; an unfinished one RESUMES from its checkpoint.
"""
import argparse
import os
import re
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, "r1x55_logs")
CKPT = os.path.join(HERE, "r1x55_ckpt")
TAGS = {"d5m5_L200": "coordE_TF_d5m5_L200_k9-{i}_K8",
        "d5m5_L204": "bankF1_DC_d5m5_L204_k9-{i}_K8"}
V4E1 = ("ptinst_t6tree_r1", "v4e1_t6tree_v4e")
W1 = ("r1x55_w1tree_r1", "width1_t6tree_v2")
# The width1 K = 8 record's settings, from its HELD line (width1v2_d5m4_L200_k9-0_K8.txt
# line 46): capgamma NONE, maxdepth 60, maxbox 2000000, inlevel_chunk 256, probe_every 0,
# couple_K 8, exact on, theta_tree full, split THRESHOLD at 60 deg, lipmode both, empty on,
# filter on, NO gate artifact (in-process rulers only: the record prints R-UPRIME-ORIENT,
# R-BOX, R-INV, R-INV-PLANT, R-ORIENT and no parent battery, i.e. --skip-parent-battery),
# R-BOX over 60 boxes.  maxsec 14400
# there; here the row budget.
W1_ARGV = ("--mode tree --cells 5:4 --lmins 2.00 --subtree 9:0 --cellroot on --exact on "
           "--empty on --lipmode both --filter on --theta-tree full --couple-K 8 --split on "
           "--split-deg 60.0 --split-plant off --maxdepth 60 --maxbox 2000000 "
           "--inlevel-chunk 256 --probe-every 0 --stall off --nbox 60 --skip-parent-battery").split()


def queue_argv(cell, i):
    tag = TAGS[cell].format(i=i)
    rows = []
    with open(os.path.join(HERE, "soak_jobs.tsv")) as fh:
        for ln in fh:
            f = ln.rstrip("\n").split("\t")
            if f[0] == tag or f[0].startswith(tag + "_"):
                rows.append(f[1])
    argvs = set()
    for cmd in rows:
        toks = shlex.split(cmd.replace(";", " ; "))
        k = toks.index("python3")
        assert toks[k + 1] == "-u" and toks[k + 2].endswith("v4e1_t6tree_v4e.py"), toks[k:k + 3]
        j = k + 3
        out = []
        while j < len(toks) and toks[j] not in (">>", ">", ";"):
            out.append(toks[j])
            j += 1
        argvs.add(tuple(drop(out, ("--tag", "--ckpt", "--gate-artifact", "--maxsec"))))
    if len(argvs) != 1:
        raise SystemExit(f"REFUSED: {len(rows)} queue rows named {tag}* carry {len(argvs)} "
                         f"distinct engine argvs (after dropping tag/ckpt/gate/maxsec)")
    return list(argvs.pop())


def drop(argv, opts):
    out = []
    j = 0
    while j < len(argv):
        if argv[j] in opts:
            j += 2
            continue
        out.append(argv[j])
        j += 1
    return out


def build(cell, i, label, plant, plain):
    if cell == "d5m4_L200w1":
        if i != 0:
            raise SystemExit("REFUSED: the width1 record is subtree 9:0 only")
        eng = W1
        argv = list(W1_ARGV)
        tcell = "d5m4_L200"
    else:
        eng = V4E1
        argv = queue_argv(cell, i)
        tcell = cell
    name = f"{label}_{cell}_k9-{i}"
    argv += ["--tag", f"r1x55_{name}"]
    if cell != "d5m4_L200w1":
        # the width1 engine has no checkpoint flags; the v4e1 rows carry --ckpt-every 0
        # --resume already, and only the checkpoint PATH is ours
        if "--resume" not in argv:
            raise SystemExit(f"REFUSED: the queue argv for {name} has no --resume")
        argv += ["--ckpt", os.path.join(CKPT, name + ".ckpt")]
    if plain:
        # the UNMODIFIED engine, no probe: the reproduction ruler
        return ["python3", "-u", os.path.join(HERE, eng[1] + ".py")] + argv, name, tcell
    pre = ["python3", "-u", os.path.join(HERE, "r1x55_liftprobe.py"), "--r1x55-new", eng[0],
           "--r1x55-old", eng[1]]
    if plant:
        pre += ["--r1x55-plant", repr(plant)]
    return pre + argv, name, tcell


def finished(log):
    if not os.path.exists(log):
        return False
    t = [ln for ln in open(log, errors="replace") if ln.startswith("# TERMINAL RECORD")]
    return bool(t) and re.search(r"verdict=(CERTIFIED|REFUTED)", t[-1]) is not None


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cell", required=True, choices=list(TAGS) + ["d5m4_L200w1"])
    p.add_argument("--idx", nargs="+", required=True)
    p.add_argument("--label", required=True)
    p.add_argument("--plant", type=float, default=0.0)
    p.add_argument("--plain", action="store_true")
    p.add_argument("--budget", type=float, default=6600.0,
                   help="wall seconds for the WHOLE row; each run gets what is left")
    p.add_argument("--print-argv", action="store_true")
    a = p.parse_args()
    idxs = []
    for s in a.idx:
        if "-" in s:
            lo, hi = s.split("-")
            idxs += list(range(int(lo), int(hi) + 1))
        else:
            idxs.append(int(s))
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(CKPT, exist_ok=True)
    if a.print_argv:
        for i in idxs:
            print(shlex.join(build(a.cell, i, a.label, a.plant, a.plain)[0]))
        return
    t0 = time.time()
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    for i in idxs:
        argv, name, _ = build(a.cell, i, a.label, a.plant, a.plain)
        log = os.path.join(LOGS, name + ".log")
        if finished(log):
            print(f"{name}: already finished, skipped", flush=True)
            continue
        left = a.budget - (time.time() - t0)
        if left < 120:
            print(f"{name}: row budget exhausted ({a.budget:.0f} s); NOT RUN -- re-queue",
                  flush=True)
            continue
        argv = argv + ["--maxsec", f"{left - 60:.0f}"]
        with open(log, "a") as fh:
            fh.write("# R1X55 ARGV: " + shlex.join(argv) + "\n")
            fh.flush()
            rc = subprocess.call(argv, stdout=fh, stderr=subprocess.STDOUT, env=env, cwd=HERE)
            fh.write(f"# R1X55 RC: {rc}\n")
        print(f"{name}: rc={rc} finished={finished(log)}", flush=True)
    print(f"# R1X55 ROW DONE cell={a.cell} idx={a.idx} label={a.label}", flush=True)


if __name__ == "__main__":
    main()
