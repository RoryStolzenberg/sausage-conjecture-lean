#!/usr/bin/env python3
r"""m5pass_launch.py -- LANE M5PASS.  Detached job runner for the m = 5 interval pass: the 97 slab jobs (interval lens
table + frontier rebuild), then the rows of chain/m5pass_logs/plan.txt, on NW worker processes.  A row starts only once
its slab's record ends `TERMINAL RECORD: SLAB PASS` (it needs that slab's interval table).  A job whose record already
ends in a TERMINAL RECORD line is skipped, so a relaunch resumes.  Records: chain/m5pass_logs/slab/slab_d<D>_x<X0>.txt,
chain/m5pass_logs/rows/d<D>_x<X0>/row_<START>.txt (stderr beside each as .err).  It never kills anything.

STATUS: LIVE -- launcher of chain/m5pass_PASS.md's pass.

Usage: nice -n 10 setsid python3 -u m5pass_launch.py NW > m5pass_logs/launch.txt 2>&1 &
"""
import os, sys, time, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, "m5pass_logs")


def terminal(p):
    if not os.path.exists(p):
        return None
    with open(p, "rb") as f:
        try:
            f.seek(-600, 2)
        except OSError:
            f.seek(0)
        tail = f.read().decode(errors="replace")
    for l in tail.splitlines()[::-1]:
        if l.startswith("# TERMINAL RECORD"):
            return l
    return None


def main():
    nw = int(sys.argv[1])
    plan = [l.split() for l in open(os.path.join(LOGS, "plan.txt")) if l.startswith("row ")]
    slabs = sorted({(int(r[1]), r[2]) for r in plan}, key=lambda s: -float(s[1]))      # heavy (high x) first
    jobs = []
    for d, x in slabs:
        out = os.path.join(LOGS, "slab", "slab_d%d_x%s.txt" % (d, x))
        jobs.append(dict(kind="slab", d=d, x=x, out=out, cmd=["python3", "-u", "m5pass_eng.py", "slab", str(d), x], dep=None))
    for r in sorted(plan, key=lambda r: -int(r[5])):                                  # big rows first
        d, x, st, cnt = int(r[1]), r[2], int(r[3]), int(r[4])
        out = os.path.join(LOGS, "rows", "d%d_x%s" % (d, x), "row_%07d.txt" % st)
        dep = os.path.join(LOGS, "slab", "slab_d%d_x%s.txt" % (d, x))
        jobs.append(dict(kind="row", d=d, x=x, out=out, cmd=["python3", "-u", "m5pass_eng.py", "row", str(d), x, str(st), str(cnt)], dep=dep))
    todo = [j for j in jobs if terminal(j["out"]) is None]
    print("launcher pid %d: %d jobs, %d already terminal, %d to run on %d workers" % (os.getpid(), len(jobs), len(jobs) - len(todo), len(todo), nw), flush=True)
    running = []
    while todo or running:
        for j in running[:]:
            if j["p"].poll() is not None:
                running.remove(j)
                print("DONE rc %d %s: %s" % (j["p"].returncode, " ".join(j["cmd"][3:]), terminal(j["out"])), flush=True)
        while len(running) < nw:
            pick = None
            for j in todo:
                if j["dep"] is None:
                    pick = j; break
                t = terminal(j["dep"])
                if t is not None and "SLAB PASS" in t:
                    pick = j; break
            if pick is None:
                break
            todo.remove(pick)
            os.makedirs(os.path.dirname(pick["out"]), exist_ok=True)
            fo = open(pick["out"], "w"); fe = open(pick["out"][:-4] + ".err", "w")
            pick["p"] = subprocess.Popen(pick["cmd"], cwd=HERE, stdout=fo, stderr=fe)
            fo.close(); fe.close()
            running.append(pick)
            print("START pid %d %s" % (pick["p"].pid, " ".join(pick["cmd"][3:])), flush=True)
        blocked = [j for j in todo if j["dep"] is not None and (terminal(j["dep"]) or "").find("SLAB FAIL") >= 0]
        for j in blocked:
            todo.remove(j)
            print("BLOCKED (its slab record says SLAB FAIL): %s" % " ".join(j["cmd"][3:]), flush=True)
        if not running and todo and not any(j["dep"] is None or terminal(j["dep"]) is not None for j in todo):
            print("STALLED: %d jobs wait on slab records that no running job will write" % len(todo), flush=True)
            break
        time.sleep(5)
    print("# TERMINAL RECORD: launcher finished; jobs not run: %d" % len(todo), flush=True)


if __name__ == "__main__":
    main()
