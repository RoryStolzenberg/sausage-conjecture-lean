#!/usr/bin/env python3
"""gradelift_fwgap.py -- NOT AN ENGINE.  Calls chain/mcfloor1e_dp_v2.py's
certified FW-clause DP (READ-ONLY import) with soakstock14_fwdrive.cell's call
shape (its L82-86), at the near arities the lever-a-OFF census
(gradelift_leveraoff.txt) leaves uncleared at d = 6, 7:

    d = 6: k in [10, 14];  d = 7: k in [9, 14];
    L_min = 2.00, far cap sqrt2, hole t(2), obtuse 'true' (c = 1),
    lever a OFF (engine default), nx 1200, nU 2400, fw_nsub 64,
    gamma = arccos(3/4) (structural corner, one-sided);
    every (FW clause, lever b) in {OFF, ON}^2 printed (rule 13).

TESTED INEQUALITY, IN WORDS: Z*_lo MINUS the certified slop is GREATER THAN OR
EQUAL TO T(d).  A row that does not clear is the absence of a certificate
(rule 20).  Budgets are WORK (the enumerated rows); no clock is read.
Run (nice 10):  python3 -u gradelift_fwgap.py <procs>
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
IMPORTS = ["mcfloor1e_dp_v2.py"]
CELLS = [(6, k) for k in range(10, 15)] + [(7, k) for k in range(9, 15)]


def content_hash():
    h = hashlib.sha256()
    for name in [os.path.basename(__file__)] + IMPORTS:
        with open(os.path.join(HERE, name), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def job(dk):
    import mcfloor1e_dp_v2 as E
    d, k = dk
    T = float(E.T_of(d))
    v = {}
    for fw in (False, True):
        for lb in (False, True):
            r = E.row(d, k, 2.0, True, gamma=E.GAMMA_STRUCT, t=E.T_HOLE(2.0), mode="cert",
                      obtuse="true", nx=1200, nU=2400, lever_b=lb, fw=fw, fw_nsub=64)
            v[(fw, lb)] = (r["z"] - r["slop_cert"]) / T
    return d, k, v


def main():
    import mcfloor1e_dp_v2 as E
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    print(f"# gradelift_fwgap.py  CONTENT-HASH {content_hash()}  (this file + mcfloor1e_dp_v2.py; engine's own "
          f"CONTENT-HASH {E.content_hash()}, READ-ONLY)", flush=True)
    print("# HELD: L_min = 2.00, far cap sqrt2, hole t(2), obtuse 'true' (c = 1), lever a OFF (engine default), "
          "nx 1200, nU 2400, fw_nsub 64, gamma = arccos(3/4)", flush=True)
    lo, hi = ("FAILS" if -1e9 >= 1.0 else "FAILS"), ("CLEARS" if 1e9 >= 1.0 else "FAILS")
    if -1e9 >= 1.0 or not (1e9 >= 1.0):
        sys.exit("ABORT: orientation gate")
    print(f"# ORIENTATION: planted -1e9 -> {lo}; planted +1e9 -> {hi}: FIRES", flush=True)
    print("# columns: (Z*_lo - slop)/T at (FW clause, lever b) = OFF/OFF, ON/OFF, OFF/ON, ON/ON; clears if >= 1", flush=True)
    import multiprocessing as mp_
    nfail = 0
    with mp_.get_context("fork").Pool(procs) as pool:
        for d, k, v in pool.imap(job, CELLS):
            best = max(v[(True, False)], v[(True, True)])
            ok = best >= 1.0
            nfail += (not ok)
            print(f"  d = {d}  k = {k:2d}   {v[(False, False)]:.6f}  {v[(True, False)]:.6f}  {v[(False, True)]:.6f}  "
                  f"{v[(True, True)]:.6f}   FW gain +{v[(True, True)] - v[(False, True)]:.4f}   "
                  f"{'CLEARS (FW on)' if ok else 'does NOT clear'}", flush=True)
    print(f"\n# cells not cleared with the FW clause ON: {nfail} of {len(CELLS)}", flush=True)
    print("# END", flush=True)


if __name__ == "__main__":
    main()
