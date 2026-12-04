#!/usr/bin/env python3
"""Re-run programs of the Supplement and compare their output with the shipped records.

    python3 rerun.py --list                   the units, with their cost
    python3 rerun.py S.1 S.5                  every unit of these items
    python3 rerun.py --unit s01-shard0        one unit
    python3 rerun.py --all                    every unit

A unit is one command line of TIES' programs (UNITS.tsv), chosen so that it runs on a laptop. It runs in a
fresh work directory under rerun-work/: the programs (*.py, *.sh) are copied there, every other file of
files/ is linked, and the unit's output files are left out so that the program writes them anew. The
programs write next to themselves, so nothing under files/ is written; the files check of the item is run
again afterwards to confirm it.

Every file under files/ is made read-only first, so that a program writing anywhere other than its work
directory fails instead of changing a shipped file.

Comparison: each output is compared with the shipped record line by line, after every match of the unit's
`mask` pattern is replaced by <masked> in both (the pattern matches only run times and paths; `-` = none);
a line the pattern matches whole is left out, since the launcher, not the program, wrote it.
The verdict is IDENTICAL or DIFFERENT, with the first differing line.
"""
import os
import re
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = os.path.join(HERE, "files")
WORK = os.path.join(HERE, "rerun-work")
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import check  # noqa: E402


def units():
    return check.table("UNITS.tsv")


def farm(dest, skip):
    for dirpath, dirnames, filenames in os.walk(FILES):
        rel = os.path.relpath(dirpath, FILES)
        os.makedirs(os.path.join(dest, rel), exist_ok=True)
        for fn in filenames:
            r = os.path.normpath(os.path.join(rel, fn))
            if r in skip:
                continue
            src, dst = os.path.join(dirpath, fn), os.path.join(dest, r)
            if fn.endswith((".py", ".sh")):
                shutil.copyfile(src, dst)
            else:
                os.symlink(src, dst)


def lines(path, mask):
    with open(path, "rb") as f:
        out = f.read().decode("utf-8", "replace").splitlines()
    if mask == "-":
        return out
    rx = re.compile(mask)
    out = [rx.sub("<masked>", ln) for ln in out]
    return [ln for ln in out if ln != "<masked>"]


def read_only():
    for dirpath, _, filenames in os.walk(FILES):
        for fn in filenames:
            p = os.path.join(dirpath, fn)
            m = os.stat(p).st_mode
            if m & 0o222:
                os.chmod(p, m & ~0o222)


def run(u):
    outs = u["outputs"].split()
    dest = os.path.join(WORK, u["unit"])
    shutil.rmtree(dest, ignore_errors=True)
    farm(dest, set(outs))
    cmd = u["command"].replace("{py}", sys.executable)
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               NUMBA_NUM_THREADS="1", PYTHONUNBUFFERED="1")
    print("[%s] %s  (expected cost %s core-min)" % (u["unit"], cmd, u["cost_core_min"]), flush=True)
    t0 = time.time()
    with open(os.path.join(dest, "rerun.log"), "wb") as log:
        rc = subprocess.run(["bash", "-c", cmd], cwd=dest, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
    secs = time.time() - t0
    ok = rc == 0
    if rc:
        print("[%s] EXIT %d (see %s)" % (u["unit"], rc, os.path.relpath(os.path.join(dest, "rerun.log"), HERE)))
    for o in outs:
        new, old = os.path.join(dest, o), os.path.join(FILES, o)
        if not os.path.isfile(new):
            print("[%s] %s: NOT WRITTEN" % (u["unit"], o))
            ok = False
            continue
        a, b = lines(new, u["mask"]), lines(old, u["mask"])
        if a == b:
            print("[%s] %s: IDENTICAL (%d lines compared)" % (u["unit"], o, len(a)))
            continue
        ok = False
        k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        print("[%s] %s: DIFFERENT at line %d of %d/%d compared" % (u["unit"], o, k + 1, len(a), len(b)))
        print("    shipped: %s" % (b[k][:200] if k < len(b) else "<end>"))
        print("    rerun:   %s" % (a[k][:200] if k < len(a) else "<end>"))
    print("[%s] %s in %.0f s wall" % (u["unit"], "PASS" if ok else "FAIL", secs), flush=True)
    return ok


def main(argv):
    us = units()
    if "--list" in argv or not argv:
        for u in us:
            print("%-5s %-24s %8s core-min  %s" % (u["item"], u["unit"], u["cost_core_min"], u["command"]))
        return 0
    if "--all" in argv:
        sel = us
    elif "--unit" in argv:
        names = argv[argv.index("--unit") + 1:]
        sel = [u for u in us if u["unit"] in names]
    else:
        sel = [u for u in us if u["item"] in argv]
    if not sel:
        print("no unit selected")
        return 1
    read_only()
    res = [(u, run(u)) for u in sel]
    manifest = check.table("MANIFEST.tsv")
    partial = any(not os.path.isfile(os.path.join(FILES, r["file"])) for r in manifest if r["place"] != "tree")
    intact = all(check.check_files(it, manifest, partial) for it in sorted({u["item"] for u in sel}))
    bad = [u["unit"] for u, ok in res if not ok]
    print("RESULT: %d units, %d pass%s; shipped files %s"
          % (len(res), len(res) - len(bad), (", FAIL " + " ".join(bad)) if bad else "",
             "unchanged" if intact else "CHANGED"))
    return 0 if not bad and intact else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
