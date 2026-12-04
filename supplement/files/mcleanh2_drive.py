#!/usr/bin/env python3
"""STATUS: LIVE -- helper mcleanh2 (lane mclean) driver, 2026-10-06.  Re-runs the k = 4 pointed-list tree records
that Supplement S.9 consumes, at the v2 LEAF-SLACK engines of chain/mcleanh2_mkengine.py (EXACT certified
pointed-leaf slack), each with the ORIGINAL certifying argv:

  t6_d5m4_L200_k9-<i>    i = 1..64  derive1's queue row derive1_DC_d5m4_L200_k9-<i>_K8 (via ptinst_r1drive.queue_argv,
                                    READ-ONLY import) at mcleanh2_t6tree_slack2.py (route-1, = eqclose_t6tree_slack2.py)
  v4e1_d5m4_L200_k9-<i>  i = 1..64  the same argv at mcleanh2_v4e1tree_slack2.py (derive1's own engine; cross-check)
  w1_d5m4_L200_k9-0                 r1x55_drive.W1_ARGV verbatim (READ-ONLY import) at mcleanh2_w1tree_slack2.py
  pf2_d6m4_L200_k9-<i>   i = 0..32  queue row stk27_PS_d6m4_L200_k9-<i> (eqclose_drive.pf2_argv, READ-ONLY import)
  pf2_d7m4_L200_k9-<i>   i = 0..18  queue row stk27_PS_d7m4_L200_k9-<i>               at mcleanh2_pf2tree_slack2.py
  t6_d5m5_L200_k9-10                REPRODUCTION RULER: an index eqclose already measured (eqclose_slack.txt:
                                    MATCH (21, 119), min pointed slack +4.629239e-04 T), via r1x55_drive.queue_argv

Changed from each original argv ONLY: the engine path, --tag, --ckpt (into chain/mcleanh2_ckpt/; tree engines
only), --gate-artifact DROPPED (the d9e377a8 artifact is refused at a new hash; the rulers run in-process, as in
ptinst's route-1 runs) and --maxsec (a SAFETY cap, rule 5: the budget is the tree itself).  Every other flag is
the queue row's, printed as the first line of each log.

Logs: chain/mcleanh2_logs/<name>.log; a job whose log carries a TERMINAL RECORD is skipped.  At most --par jobs at
once.  Terminal record of the driver: chain/mcleanh2_logs/drive_<label>.done.  Launch detached under nice -n 10.

usage: mcleanh2_drive.py --label L --par N [--only NAME ...] [--group G ...] [--print]
"""
import argparse
import os
import shlex
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ptinst_r1drive  # noqa: E402  READ-ONLY: queue_argv only
import r1x55_drive     # noqa: E402  READ-ONLY: W1_ARGV, queue_argv, drop
import eqclose_drive   # noqa: E402  READ-ONLY: pf2_argv only

LOGS = os.path.join(HERE, "mcleanh2_logs")
CKPT = os.path.join(HERE, "mcleanh2_ckpt")
T6 = os.path.join(HERE, "mcleanh2_t6tree_slack2.py")
V4E1 = os.path.join(HERE, "mcleanh2_v4e1tree_slack2.py")
W1T = os.path.join(HERE, "mcleanh2_w1tree_slack2.py")
PF2 = os.path.join(HERE, "mcleanh2_pf2tree_slack2.py")
SAFETY_MAXSEC = "250000"
drop = r1x55_drive.drop


def derive1_argv(i, name):
    full = ptinst_r1drive.queue_argv("d5m4_L200", i)       # ['python3', '-u', <v4e1 engine>, ...]
    argv = drop(full[3:], ("--tag", "--ckpt", "--gate-artifact", "--maxsec"))
    return argv + ["--tag", name, "--ckpt", os.path.join(CKPT, name + ".ckpt"), "--maxsec", SAFETY_MAXSEC]


def jobs():
    out = []
    name = "t6_d5m5_L200_k9-10"
    argv = drop(r1x55_drive.queue_argv("d5m5_L200", 10), ("--maxsec", "--tag", "--ckpt"))
    out.append(("repro", name, [T6] + argv + ["--tag", name, "--ckpt", os.path.join(CKPT, name + ".ckpt"),
                                              "--maxsec", SAFETY_MAXSEC]))
    name = "w1_d5m4_L200_k9-0"
    out.append(("w1", name, [W1T] + list(r1x55_drive.W1_ARGV) + ["--maxsec", SAFETY_MAXSEC, "--tag", name]))
    for cell, n in (("d6m4_L200", 33), ("d7m4_L200", 19)):
        for i in range(n):
            name = f"pf2_{cell}_k9-{i}"
            argv = drop(eqclose_drive.pf2_argv(cell, i), ("--tag", "--maxsec"))
            out.append(("pf2_" + cell, name, [PF2] + argv + ["--maxsec", SAFETY_MAXSEC, "--tag", name]))
    for i in range(1, 65):
        name = f"t6_d5m4_L200_k9-{i}"
        out.append(("t6_d5m4", name, [T6] + derive1_argv(i, name)))
    for i in range(1, 65):
        name = f"v4e1_d5m4_L200_k9-{i}"
        out.append(("v4e1_d5m4", name, [V4E1] + derive1_argv(i, name)))
    return out


def finished(log):
    if not os.path.exists(log):
        return False
    with open(log) as fh:
        return any(ln.startswith("# TERMINAL RECORD") or ln.startswith("TERMINAL RECORD") for ln in fh)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--label", required=True)
    ap.add_argument("--par", type=int, default=8)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--group", nargs="*")
    ap.add_argument("--print", action="store_true")
    a = ap.parse_args()
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(CKPT, exist_ok=True)
    todo = jobs()
    if a.group:
        todo = [j for j in todo if j[0] in a.group]
    if a.only:
        todo = [j for j in todo if j[1] in a.only]
    if a.print:
        for g, name, cmd in todo:
            print(g, name, shlex.join(cmd))
        return
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    queue = [j for j in todo if not finished(os.path.join(LOGS, j[1] + ".log"))]
    print(f"# mcleanh2_drive label={a.label} jobs={len(todo)} to_run={len(queue)} par={a.par} "
          f"safety_maxsec={SAFETY_MAXSEC}", flush=True)
    running = {}
    while queue or running:
        while queue and len(running) < a.par:
            g, name, cmd = queue.pop(0)
            log = os.path.join(LOGS, name + ".log")
            with open(log, "a") as fh:
                fh.write("# ARGV " + shlex.join(["python3", "-u"] + cmd) + "\n")
            fh = open(log, "a")
            p = subprocess.Popen(["python3", "-u"] + cmd, stdout=fh, stderr=subprocess.STDOUT,
                                 cwd=os.path.dirname(HERE), env=env)
            running[p.pid] = (p, name, fh)
            print(f"# START pid={p.pid} {name}", flush=True)
        time.sleep(2)
        for pid in list(running):
            p, name, fh = running[pid]
            rc = p.poll()
            if rc is not None:
                fh.close()
                del running[pid]
                term = finished(os.path.join(LOGS, name + ".log"))
                print(f"# EXIT pid={pid} {name} rc={rc} terminal_record={'YES' if term else 'NO'}", flush=True)
    with open(os.path.join(LOGS, f"drive_{a.label}.done"), "w") as fh:
        fh.write(f"# mcleanh2_drive label={a.label} ALL JOBS EXITED; per-job terminal records are in the logs; "
                 f"collect with chain/mcleanh2_collect.py\n")
    print("# DRIVER DONE", flush=True)


if __name__ == "__main__":
    main()
