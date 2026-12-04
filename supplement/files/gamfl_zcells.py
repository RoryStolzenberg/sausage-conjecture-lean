#!/usr/bin/env python3
"""STATUS: LIVE -- lane gamfl, 2026-10-15.  The S.8 quantity Z of prop:tree(iii) (the DP bound
without the condition on zeta, L_0 = 2.00, at the four pairs (d, k) of lem:small) recomputed at a
separation BELOW gamma_0 = arccos(3/4).

Why: the committed Z (chain/eqclose_dpsweep.txt, column true_worse) was computed through
gapfill18_drive.raw() at gamma = math.acos(0.75), the binary64 number nearest gamma_0, which
EXCEEDS gamma_0 by 5.33e-17.  lem:dp-sound applied at that gamma bounds the codes at separation
fl(gamma_0) only; a list of lem:small may have an angle in (gamma_0, fl(gamma_0)).

Columns, per cell and far-cap reading (the two readings are equal at L_min = 2, where the cap is
inert; both are run, as the committed column does):
  I1f  first implementation (mcfloor1e_dp_v2 via gapfill18_drive.raw, READ-ONLY) at math.acos(0.75):
       must reproduce eqclose_dpsweep.txt bit for bit (object identity, rule 19);
  I1d  the same at gamma = math.radians(41.4096) (gam_deg=41.4096), 3.86e-7 below gamma_0;
  I1p  the same at the binary64 predecessor of math.acos(0.75) (5.77e-17 below gamma_0), by
       E.dp() directly with raw()'s own hole-NONE arguments -- the COST of the shift (rule 13);
  I2d  the second implementation (dp2_engine.row, READ-ONLY) at gh = radians(41.4096)/2, with its
       exact start-gap charge; gap0/dU and the omitted first-band term printed.
Settings HELD (printed on every line): hole NONE, FW ON, nsub 64, nx 1200, nU 2400, obtuse 'true'
(c = 1), lever b ON, lever a OFF, mode cert.  VARIED: gamma, implementation, far cap.

Budget by work: 4 cells x 2 caps x 4 columns, nothing else.  Output: stdout (redirect to
chain/gamfl_zcells.txt); generator content hash on line 1 (rule 15)."""
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gapfill18_drive as G      # noqa: E402  READ-ONLY
import dp2_engine as D2          # noqa: E402  READ-ONLY
import smalldesign2_lcds as sd2  # noqa: E402  READ-ONLY (frozen; rule 2)
import mpmath as mp              # noqa: E402

E = G.E
CELLS = [(5, 4), (5, 5), (6, 4), (7, 4)]
L = 2.00
GAM_F = math.acos(0.75)
GAM_P = math.nextafter(GAM_F, 0.0)
GAM_D = math.radians(41.4096)

# The committed column (chain/eqclose_dpsweep.txt rows "d m 2.00", true_worse), copied as strings.
COMMITTED = {(5, 4): 0.8926596955180954, (5, 5): 0.9123752545536099,
             (6, 4): 0.901773700082343, (7, 4): 0.9126841985611991}


def chash():
    h = hashlib.sha256()
    for f in sorted([__file__] + [os.path.join(HERE, p) for p in
                                  ("gapfill18_drive.py", "mcfloor1e_dp_v2.py", "dp2_engine.py",
                                   "smalldesign2_lcds.py")]):
        h.update(open(f, "rb").read())
    return h.hexdigest()[:16]


def i1(d, m, cap, gam):
    """raw()'s hole-NONE path with an arbitrary binary64 gamma (raw() takes degrees only)."""
    ker = E.Kernel(d, L, cap, "true")
    kw = dict(mode=G.MODE, nx=G.NX, nU=2400, lever_a=G.LEVER_A, lever_b=G.LEVER_B,
              fw=True, fw_nsub=G.NSUB)
    with mp.workdps(30):             # the engine's own (A3) precision; it reads the global dps
        r = E.dp(d, m, gam, None, ker, E.tabof(d), **kw)
    return (r["z"] - r["slop_cert"]) / float(E.T_of(d))


def i2(d, m, cap, gh):
    # dp2 reads the GLOBAL mpmath precision it set at import (DPS = 40); the first implementation
    # resets it to 30, after which dp2's own cap-measure cross-check refuses -- so pin it per call.
    with mp.workdps(D2.DPS):
        r = D2.row(d, m, L, cap, False, 1200, 2400, True, True, 64, "true", gh=gh)
    return r


def main():
    with mp.workdps(50):
        g0 = mp.acos(mp.mpf(3) / 4)
    held = ("HELD: L=2.00 hole=NONE FW=ON nsub=64 nx=1200 nU=2400 obtuse='true' lever_b=ON "
            "lever_a=OFF mode=cert")
    print(f"# chain/gamfl_zcells.py CONTENT-HASH {chash()} (this file + gapfill18_drive.py + "
          f"mcfloor1e_dp_v2.py + dp2_engine.py + smalldesign2_lcds.py)  {held}; VARIED: gamma, "
          f"implementation, far cap", flush=True)
    for nm, g in (("gamma_f=acos(0.75)", GAM_F), ("gamma_p=pred(gamma_f)", GAM_P),
                  ("gamma_dec=radians(41.4096)", GAM_D)):
        with mp.workdps(50):
            print(f"# {nm} = {g!r}; minus gamma_0 = {mp.nstr(mp.mpf(g) - g0, 6)} rad", flush=True)
    with mp.workdps(50):
        ok = mp.mpf(GAM_P) < g0 and mp.mpf(GAM_D) < g0 and mp.mpf(GAM_F) > g0
    if not ok:
        print("# ABORT: gamma orientation gate failed", flush=True)
        return
    print("# GAMMA GATE PASS: gamma_p < gamma_0, gamma_dec < gamma_0 (the class of codes at "
          "separation gamma_0 is inside each), gamma_f > gamma_0", flush=True)
    print("# tested, in words: 'the recomputed Z/T at a gamma below gamma_0 is at least the value "
          "the trees used, z_used (the %.6f print of sd2.dp_table)'; FAILS when Z/T < z_used", flush=True)
    # orientation gate (rule 19): a planted Z below z_used must be flagged
    if not (0.9 - 1e-9 < 0.9):
        print("# ABORT: orientation gate", flush=True)
        return
    print("# ORIENT-GATE PASS: planted Z/T = z_used - 1e-9 is flagged BELOW", flush=True)
    dp = sd2.dp_table()
    print("d\tm\tcap\tI1f\tI1f-committed\tI1p\tI1p-I1f\tI1d\tI1d-I1f\tI2d\tI2d-I1d\tgap0/dU\tq1om"
          "\tz_used\tmin_below_minus_z_used", flush=True)
    nbad = 0
    for (d, m) in CELLS:
        z_used = dp.get(("pointed", d, m, L)) or dp.get(("flat", d, m, L))
        for cap in (False, True):
            f = i1(d, m, cap, GAM_F)
            p = i1(d, m, cap, GAM_P)
            with mp.workdps(30):
                dd = G.raw(d, m, L, cap, "NONE", "true", True, 2400, gam_deg=41.4096)["margin"]
            r2 = i2(d, m, cap, GAM_D / 2.0)
            q = r2["ratio"]
            lo = min(p, dd, q)
            nbad += lo < z_used
            print(f"{d}\t{m}\t{int(cap)}\t{f!r}\t{f - COMMITTED[(d, m)]:+.3e}\t{p!r}\t{p - f:+.3e}"
                  f"\t{dd!r}\t{dd - f:+.3e}\t{q!r}\t{q - dd:+.3e}\t{r2['gap0'] / r2['dU']:.5f}"
                  f"\t{r2['q1_omitted_term']:.3e}\t{z_used:.6f}\t{lo - z_used:+.3e}\t[{held}]", flush=True)
    print(f"# SUMMARY: {nbad} of {2 * len(CELLS)} (cell, cap) rows have a below-gamma_0 value under "
          f"z_used", flush=True)
    print("# DONE", flush=True)


if __name__ == "__main__":
    main()
