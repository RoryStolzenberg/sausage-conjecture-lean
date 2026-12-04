#!/usr/bin/env python3
"""STATUS: LIVE -- lane eqclose driver, 2026-10-02.  Re-runs the (5,5)@2.00 / (5,5)@2.04 W1 tree
closures of d5-29.w1.m4-d at the LEAF-SLACK engines (chain/eqclose_mkengine.py), to log the minimum
leaf slack the original records never printed (item E1 of chain/eqproof_THEOREM.md sec 2.6).

  tree jobs    cell d5m5_L200 | d5m5_L204, index i: the ORIGINAL certifying queue row's argv
               (r1x55_drive.queue_argv, read-only import: chain/soak_jobs.tsv rows
               coordE_TF_d5m5_L200_k9-<i>_K8 / bankF1_DC_d5m5_L204_k9-<i>_K8), changed ONLY in the
               engine path (chain/eqclose_t6tree_slack.py), --tag, --ckpt (chain/eqclose_ckpt/) and
               --maxsec (a SAFETY CAP, rule 5; the budget is the tree itself).
  cplbox job   L204 [0]: the committed stk27_PS_d5m5_L204_k9-0 queue line plus cplbox_CPLBOX.md sec 4's
               additions (--s3 on --cpl on --cpl-table chain/cplbox_lam3_N256.npz --split widest
               --diag-every 4 --slop-every 4 --probe-every 4 --maxbox 3000000), engine path
               chain/eqclose_cplbox_slack.py.

Each job writes chain/eqclose_logs/<name>.log (first line: the exact argv).  A job whose log already
carries a TERMINAL RECORD is skipped.  At most --par jobs run at once, longest first.  The driver
writes chain/eqclose_logs/drive_<label>.done as its own terminal record when every job has exited.
Launch it ONCE, detached, under `nice -n 10` (rules 18, 22); children inherit the nice value.

usage: eqclose_drive.py --label L --par N [--only NAME ...] [--print]
"""
import argparse
import os
import re
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r1x55_drive  # noqa: E402  READ-ONLY: queue_argv / drop only

LOGS = os.path.join(HERE, "eqclose_logs")
CKPT = os.path.join(HERE, "eqclose_ckpt")
TREE = os.path.join(HERE, "eqclose_t6tree_slack.py")
CPL = os.path.join(HERE, "eqclose_cplbox_slack.py")
W1T = os.path.join(HERE, "eqclose_w1tree_slack.py")
PF2 = os.path.join(HERE, "eqclose_pf2tree_slack.py")
CPL2 = os.path.join(HERE, "eqclose_cplbox_slack2.py")
CHAIN_FDIR = "chain/eqclose_frontier"   # this lane's frontier dumps; the committed ones are only READ


def chain_jobs():
    """(5,5)@2.00 [0]: cplbox's 65-record sharded chain, record by record, at the v2 (exact-slack) cplbox copy.
    Row 0 re-runs from the manifest to its depth-18 work stop; every round-r shard resumes the COMMITTED level
    frontier its own record names on its `# RESUME` line (so all 65 run independently), with the argv of
    chain/cplbox_rounds.sh and the record's own maxdepth.  Reproduction target: each record's TERMINAL
    verdict, depth and boxes."""
    import glob as _g
    out = []
    base = ("--mode tree --cells 5:5 --lmins 2.00 --subtree 9:0 --capgamma 59.0000 --skip-parent-battery "
            "--s3 on --cpl on --cpl-table chain/cplbox_lam3_N256.npz --split slop --maxbox 3000000 "
            "--slop-every 4 --probe-every 4").split()
    out.append(("eqclose_chain_d5m5_L200_k9-0_r0",
                [CPL2] + base + ["--procs", "3", "--diag-every", "4", "--maxdepth", "18",
                                 "--frontier-dir", CHAIN_FDIR + "/r0", "--maxsec", SAFETY_MAXSEC,
                                 "--tag", "eqclose_chain_d5m5_L200_k9-0_r0"], 3))
    for rec in sorted(_g.glob(os.path.join(HERE, "cplbox_d5m5_L200_k9-0_slop_r[1-9]_s[0-9].txt"))):
        txt = open(rec).read()
        mres = re.search(r"^# RESUME (\S+) depth=\d+ shard=(\d+):(\d+)", txt, re.M)
        mdep = re.search(r"maxdepth=(\d+)", txt)
        name = "eqclose_chain_" + os.path.basename(rec)[len("cplbox_"):-4].replace("_slop", "")
        out.append((name, [CPL2] + base + ["--procs", "1", "--diag-every", "2", "--s3-mc", "200000",
                                           "--maxdepth", mdep.group(1), "--frontier-dir", CHAIN_FDIR + "/" + name,
                                           "--resume", mres.group(1), "--shard", f"{mres.group(2)}:{mres.group(3)}",
                                           "--maxsec", SAFETY_MAXSEC, "--tag", name], 1))
    return out


def pf2_argv(cell, i):
    tag = f"stk27_PS_{cell}_k9-{i}"
    rows = [ln.rstrip("\n").split("\t")[1] for ln in open(os.path.join(HERE, "soak_jobs.tsv"))
            if ln.split("\t")[0] == tag]
    if len(rows) != 1:
        raise SystemExit(f"REFUSED: {len(rows)} queue rows named {tag}")
    toks = shlex.split(rows[0])
    k = toks.index("python3")
    assert toks[k + 2].endswith("pointfix2_pltree.py"), toks[k + 2]
    out = []
    for t in toks[k + 3:]:
        if t in (">", ">>", "2>&1"):
            break
        out.append(t)
    out = r1x55_drive.drop(out, ("--tag", "--maxsec"))
    return out + ["--maxsec", SAFETY_MAXSEC, "--tag", f"eqclose_pf2_{cell}_k9-{i}"]
SAFETY_MAXSEC = "250000"

# Index sets: every in-scope tree index of the two cells EXCEPT the (5,5)@2.00 fan-outs 9:1 and 9:2
# (1.3 M boxes each, ~10^2 core-h each: priced, not run here) and the two [0] indices (cplbox).
# Expected cost order from the r1x55 logs' run_secs (longest first; unknowns last).
L200 = [4, 3, 6, 5, 12, 13, 11, 9, 10, 14, 15, 16, 17, 28, 29, 30, 7, 8] + \
    list(range(18, 28)) + list(range(31, 53))
L204 = [2, 1, 4, 3, 6, 12, 5] + [i for i in range(7, 37) if i not in (12,)]

CPL_L204 = ("--cells 5:5 --lmins 2.04 --subtree 9:0 --cellroot on --exact on --capgamma 54.0000 "
            "--empty on --lipmode both --filter on --maxdepth 60 --maxbox 3000000 --probe-every 4 "
            "--slop-every 4 --stall on --nbox 60 --skip-parent-battery --s3 on --cpl on "
            "--cpl-table chain/cplbox_lam3_N256.npz --split widest --diag-every 4").split()


def jobs(par_cpl):
    out = []
    if True:
        argv = list(CPL_L204) + ["--procs", str(par_cpl), "--maxsec", SAFETY_MAXSEC,
                                 "--tag", "eqclose_cpl_d5m5_L204_k9-0"]
        out.append(("eqclose_cpl_d5m5_L204_k9-0", [CPL] + argv, par_cpl))
    # (5,4)@2.00 [0]: the width1 K = 8 tree (r1x55's r1w), argv = r1x55_drive.W1_ARGV verbatim; run for its
    # Lemma U' minimum (theta_A there is on the unsound side of its certified value, eqclose_dpsweep.txt)
    out.append(("eqclose_w1_d5m4_L200_k9-0",
                [W1T] + list(r1x55_drive.W1_ARGV) + ["--maxsec", SAFETY_MAXSEC,
                                                     "--tag", "eqclose_w1_d5m4_L200_k9-0"], 1))
    # F-theta_A sweep: the Lemma SPLIT half-(B) trees at the two UNSOUND-SIDE cells, each committed queue row's
    # argv (stk27_PS_*) at the repaired engine's slack copy; --maxsec raised to the safety cap
    for cell, n in (("d5m4_L210", 23), ("d6m4_L200", 33)):
        for i in range(n):
            argv = pf2_argv(cell, i)
            out.append((f"eqclose_pf2_{cell}_k9-{i}", [PF2] + argv, 1))
    for cell, idx in (("d5m5_L200", L200), ("d5m5_L204", L204)):
        for i in idx:
            name = f"eqclose_{cell}_k9-{i}"
            argv = r1x55_drive.queue_argv(cell, i)
            argv = r1x55_drive.drop(argv, ("--maxsec",))
            argv += ["--tag", name, "--ckpt", os.path.join(CKPT, name + ".ckpt"),
                     "--maxsec", SAFETY_MAXSEC]
            out.append((name, [TREE] + argv, 1))
    return out


def finished(log):
    if not os.path.exists(log):
        return False
    with open(log) as fh:
        return any(ln.startswith("# TERMINAL RECORD") or ln.startswith("TERMINAL RECORD")
                   for ln in fh)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--label", required=True)
    ap.add_argument("--par", type=int, default=8, help="CPU slots (the cplbox job takes --cpl-procs)")
    ap.add_argument("--cpl-procs", type=int, default=6)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--print", action="store_true")
    a = ap.parse_args()
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(CKPT, exist_ok=True)
    todo = jobs(a.cpl_procs)
    if a.label == "chain":
        todo = chain_jobs()
    if a.only:
        todo = [j for j in todo if j[0] in a.only]
    if a.print:
        for name, cmd, w in todo:
            print(name, w, shlex.join(cmd))
        return
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    running = {}
    queue = [j for j in todo if not finished(os.path.join(LOGS, j[0] + ".log"))]
    print(f"# eqclose_drive label={a.label} jobs={len(todo)} to_run={len(queue)} par={a.par} "
          f"cpl_procs={a.cpl_procs} safety_maxsec={SAFETY_MAXSEC} "
          f"r1x55_drive={os.path.join(HERE, 'r1x55_drive.py')}", flush=True)
    used = 0
    while queue or running:
        started = True
        while queue and started:
            started = False
            for k, (name, cmd, w) in enumerate(queue):
                if used + w <= a.par or not running:
                    log = os.path.join(LOGS, name + ".log")
                    with open(log, "a") as fh:
                        fh.write("# ARGV " + shlex.join(["python3", "-u"] + cmd) + "\n")
                    fh = open(log, "a")
                    p = subprocess.Popen(["python3", "-u"] + cmd, stdout=fh, stderr=subprocess.STDOUT,
                                         cwd=os.path.dirname(HERE), env=env)
                    running[p.pid] = (p, name, w, fh)
                    used += w
                    print(f"# START pid={p.pid} {name} slots={w} used={used}", flush=True)
                    queue.pop(k)
                    started = True
                    break
        time.sleep(5)
        for pid in list(running):
            p, name, w, fh = running[pid]
            rc = p.poll()
            if rc is not None:
                fh.close()
                used -= w
                del running[pid]
                term = finished(os.path.join(LOGS, name + ".log"))
                print(f"# EXIT pid={pid} {name} rc={rc} terminal_record={'YES' if term else 'NO'}",
                      flush=True)
    with open(os.path.join(LOGS, f"drive_{a.label}.done"), "w") as fh:
        fh.write(f"# eqclose_drive label={a.label} ALL JOBS EXITED; per-job terminal records are in "
                 f"the logs; collect with chain/eqclose_collect.py\n")
    print("# DRIVER DONE", flush=True)


if __name__ == "__main__":
    main()
