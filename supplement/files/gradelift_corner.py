#!/usr/bin/env python3
"""gradelift_corner.py -- NOT AN ENGINE.  Re-runs the corner rows that close
d5-29.h1-sliver.farclaim's gap (b) at d = 6, 7 and at (5, 12), through the SAME
instruments as the cells' own closures, with the far cap OFF and ON side by side.

  (6,7), (6,8), (7,8): subcert1's Lemma SUB-d rows -- mcfloor1e_dp_v2.row with the
      certified floor subcert1_qdfloor.npz wired as ext_floor through
      subcert1_consumer.exact_floor (both READ-ONLY), dp_value's keyword set:
      gamma 41.4096 deg, L_min 2.00, hole t(2), obtuse 'true', nx 1200, nU 2400,
      FW ON nsub 64, lever a OFF, lever b OFF.
  (6, 9): NX3 -- gamma = GAMMA_STRUCT, L_min 2.00, hole t(2), obtuse 'true',
      nx 4800, nU 38400, FW ON nsub 64, lever a OFF, lever b ON.
  (5, 12): NX5 -- gamma = GAMMA_STRUCT, L_min 2.00, hole t(2), obtuse 'true',
      nx 1200, nU 9600, FW ON nsub 64, lever a OFF, lever b OFF and ON.

Each row prints (Z*_lo - slop_cert)/T(d) uncapped and sqrt2-capped and their
difference.  RULERS: the uncapped values must reproduce the committed numbers
(subcert1_consumer.txt / subcert1_SUBCERT.md sec 5; nx3read_nx4800.txt;
slread_nx5row.txt) to the printed digits.
TESTED INEQUALITY, IN WORDS: (Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL
TO 1 -> CLEARS.  Budgets are WORK (the enumerated rows); no clock is read.
Run (nice 10):  python3 -u gradelift_corner.py <procs>
"""
import hashlib
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
IMPORTS = ["mcfloor1e_dp_v2.py", "subcert1_consumer.py"]

# (label, d, m, kind, committed uncapped value at the printed digits, source)
JOBS = [("SUB-d (6,7)", 6, 7, "subd", None, "1.016444", "subcert1_SUBCERT.md sec 5"),
        ("SUB-d (6,8)", 6, 8, "subd", None, "1.015362", "subcert1_SUBCERT.md sec 5"),
        ("SUB-d (7,8)", 7, 8, "subd", None, "1.087609", "subcert1_SUBCERT.md sec 5"),
        ("NX3 (6,9)", 6, 9, "nx3", True, "1.000004", "nx3read_nx4800.txt L19"),
        ("NX5 (5,12) b off", 5, 12, "nx5", False, "1.000707", "slread_nx5row.txt L5"),
        ("NX5 (5,12) b on", 5, 12, "nx5", True, "1.000915", "slread_nx5row.txt L6")]


def content_hash():
    h = hashlib.sha256()
    for name in [os.path.basename(__file__)] + IMPORTS:
        with open(os.path.join(HERE, name), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def job(spec):
    import mcfloor1e_dp_v2 as E
    import subcert1_consumer as SC
    label, d, m, kind, lb, committed, src = spec
    out = {}
    for capped in (False, True):
        if kind == "subd":
            Z = np.load(os.path.join(HERE, "subcert1_qdfloor.npz"))
            xg = Z["xg"]
            if not np.array_equal(xg, E.xgrid(SC.GAMMA_DEG * SC.DEG / 2.0, SC.NX)):
                raise RuntimeError("the floor's grid is not the engine's grid")
            ef = SC.exact_floor(xg, Z["glo_d%d" % d], "SUBd_cert_d%d" % d)
            r = E.row(d, m, SC.L_MIN, capped, gamma=SC.GAMMA_DEG * SC.DEG, t=E.T_HOLE(SC.L_MIN),
                      mode="cert", obtuse=SC.OBTUSE, nx=SC.NX, nU=SC.NU, fw=True, fw_nsub=SC.NSUB,
                      ext_floor=ef)
            held = "gamma 41.4096 deg, L_min 2.00, hole t(2), obtuse 'true', nx 1200, nU 2400, FW ON nsub 64, lever a OFF, lever b OFF, SUB-d floor ON"
        elif kind == "nx3":
            r = E.row(d, m, 2.0, capped, gamma=E.GAMMA_STRUCT, t=E.T_HOLE(2.0), mode="cert", obtuse="true",
                      nx=4800, nU=38400, fw=True, fw_nsub=64, lever_b=True)
            held = "gamma = arccos(3/4), L_min 2.00, hole t(2), obtuse 'true', nx 4800, nU 38400, FW ON nsub 64, lever a OFF, lever b ON"
        else:
            r = E.row(d, m, 2.0, capped, gamma=E.GAMMA_STRUCT, t=E.T_HOLE(2.0), mode="cert", obtuse="true",
                      nx=1200, nU=9600, fw=True, fw_nsub=64, lever_b=lb)
            held = "gamma = arccos(3/4), L_min 2.00, hole t(2), obtuse 'true', nx 1200, nU 9600, FW ON nsub 64, lever a OFF, lever b %s" % ("ON" if lb else "OFF")
        out[capped] = (r["z"] - r["slop_cert"]) / float(E.T_of(d))
    return label, d, m, held, committed, src, out


def main():
    import mcfloor1e_dp_v2 as E
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    print(f"# gradelift_corner.py  CONTENT-HASH {content_hash()}  (this file + mcfloor1e_dp_v2.py + subcert1_consumer.py, "
          f"both READ-ONLY; engine's own CONTENT-HASH {E.content_hash()}); floor file subcert1_qdfloor.npz", flush=True)
    print("# TESTED INEQUALITY, IN WORDS: (Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL TO 1 -> CLEARS", flush=True)
    bad = (-1e9 >= 1.0) or not (1e9 >= 1.0)
    print(f"# ORIENTATION: planted -1e9 -> {'CLEARS' if -1e9 >= 1.0 else 'FAILS'} (must FAIL); planted +1e9 -> "
          f"{'CLEARS' if 1e9 >= 1.0 else 'FAILS'} (must CLEAR) -> {'DEAD' if bad else 'FIRES'}", flush=True)
    fails = []
    import multiprocessing as mp_
    with mp_.get_context("fork").Pool(procs) as pool:
        for label, d, m, held, committed, src, out in pool.imap(job, JOBS):
            unc, cap = out[False], out[True]
            ruler = f"{unc:.6f}" == committed
            if not ruler:
                fails.append(f"ruler {label}")
            print(f"\n## {label}  (d = {d}, k = {m})\n  HELD: {held}", flush=True)
            print(f"  uncapped {unc:.9f}   sqrt2-capped {cap:.9f}   capped - uncapped = {cap - unc:+.3e} T", flush=True)
            print(f"  RULER: uncapped {unc:.6f} vs committed {committed} ({src}) -> {'REPRODUCED' if ruler else 'MISMATCH'}", flush=True)
            print(f"  VERDICT (capped): {'CLEARS' if cap >= 1.0 else 'FAILS'} by {cap - 1.0:+.6e} T", flush=True)
    print(f"\n# GATE FAILURES: {len(fails)} {fails if fails else ''}", flush=True)
    print("# END", flush=True)


if __name__ == "__main__":
    main()
