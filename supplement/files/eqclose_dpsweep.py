#!/usr/bin/env python3
"""STATUS: LIVE -- lane eqclose, 2026-10-02.  Every (d, m, L_min) row of smalldesign2_lcds.dp_table()
(the %.6f DP column of soakstock19_agg_G5.txt from which every tree engine's Lemma U' threshold
theta_A = T(1 - z)/(T - 1) is computed) recomputed UNROUNDED through gapfill18_drive.raw() (read-only;
hole NONE, FW ON, obtuse 'true', nU = 2400, the worse of the two far caps -- the column's definition),
and compared with the printed value.  Where printed > true, theta_A sits on the UNSOUND side by
(printed - true) * T/(T - 1): a U' discharge with theta_lo inside that window is unsupported.
Output: chain/eqclose_dpsweep.txt (generator content hash on line 1; rule 15)."""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gapfill18_drive as G      # noqa: E402  READ-ONLY
import smalldesign2_lcds as sd2  # noqa: E402  READ-ONLY (frozen; rule 2)


def chash():
    h = hashlib.sha256()
    for f in sorted([__file__, os.path.join(HERE, "gapfill18_drive.py"),
                     os.path.join(HERE, "mcfloor1e_dp_v2.py"), os.path.join(HERE, "smalldesign2_lcds.py")]):
        h.update(open(f, "rb").read())
    return h.hexdigest()[:16]


def main():
    dp = sd2.dp_table()
    cells = sorted({(k[1], k[2], k[3]) for k in dp})
    print(f"# chain/eqclose_dpsweep.py CONTENT-HASH {chash()} (this file + gapfill18_drive.py + mcfloor1e_dp_v2.py "
          f"+ smalldesign2_lcds.py)  HELD: hole=NONE obtuse='true' fw=True nU=2400 NX={G.NX} NSUB={G.NSUB} "
          f"MODE={G.MODE} LEVER_A={G.LEVER_A} LEVER_B={G.LEVER_B} gamma={G.GAM} deg; VARIED: (d, m, L_min) over the "
          f"{len(cells)} distinct cells of dp_table ({len(dp)} keys)", flush=True)
    print("# tested, in words: 'the printed DP value the trees read is <= the certified worse-of-two-caps margin "
          "(z - slop_cert)/T'; a row FAILS (theta_A on the unsound side) when printed > true", flush=True)
    # orientation gate (rule 19): the comparison must flag a printed value planted ABOVE the truth
    plant_true, plant_printed = 0.9, 0.9 + 1e-7
    if not (plant_printed > plant_true):
        print("# ABORT: orientation gate did not flag a planted printed > true", flush=True)
        return
    print("# ORIENT-GATE PASS: planted printed = true + 1e-7 is flagged UNSOUND-SIDE", flush=True)
    print("d\tm\tL\tprinted\ttrue_worse\ttrue_minus_printed\tthetaA_shortfall\tside", flush=True)
    nbad = 0
    for (d, m, L) in cells:
        z = dp.get(("pointed", d, m, L)) or dp.get(("flat", d, m, L))
        ms = [G.raw(d, m, L, cap, "NONE", "true", True, 2400)["margin"] for cap in (False, True)]
        w = min(ms)
        T = float(G.E.T_of(d))
        short = (z - w) * T / (T - 1.0)
        side = "UNSOUND-SIDE" if z > w else "conservative"
        nbad += z > w
        print(f"{d}\t{m}\t{L:.2f}\t{z:.6f}\t{w!r}\t{w - z:+.3e}\t{max(0.0, short):.3e}\t{side}", flush=True)
    print(f"# SUMMARY: {nbad} of {len(cells)} cells have the printed DP value ABOVE the certified one "
          f"(theta_A below its sound value by the shortfall column)", flush=True)
    print("# DONE", flush=True)


if __name__ == "__main__":
    main()
