"""pc30h2_dp2ruler.py -- helper pc30h2 (lane pc30), 2026-10-02.

RULE-7 RULER OF A DIFFERENT KIND for the G23 shard pc30h2_G23_d<d>.txt
(generator pc30h2_g23drive.py over mcfloor1e_dp_v2.py).  Every decision cell
of that shard at L_min = 2.00, nU = 2400, hole NONE, FW clause ON, lever b ON,
lever a OFF, obtuse c = 1, both far caps (the 'nC1' column, the one leaf (d)'s
verdict is taken on) is RECOMPUTED by chain/dp2_engine.py -- the dp2 lane's
independent second implementation (incomplete-beta cap measure at 40 digits,
closed-form exact segment, start node enclosed, FW s_cap pointwise in mpmath;
dp2_REPORT.md sec 2) -- imported READ-ONLY.  Compared like for like:
dp2's 'ratio_oldform' (its z with the slop in the OLD first-band form) against
the shard's nC1, expected difference = +(seg_exact - seg_lowersum)/T in
[+1e-7, +1e-5] (dp2_REPORT.md sec 0 item 4).  Tolerance printed, never used to
hide: every difference is printed.  dp2's own VERDICT (its exact-gap slop,
T at its upper float, the BIG/NaN refusal) is printed beside the shard's.

Plants (rule 23): one cell per cap is re-run with dp2's plant
{'binf_scale': 0.99} (a deliberately UNSOUND-direction-for-the-bound scaling
DOWN of the band infima, i.e. a weaker kernel) and the amount it MOVED the
ratio is printed; a plant that moves 0 is reported NON-DISCRIMINATING.

usage: python3 -u pc30h2_dp2ruler.py --d 30 --shard pc30h2_G23_d30.txt --out pc30h2_dp2ruler_d30.txt [--procs 16]
"""
import argparse
import hashlib
import math
import os
import sys
import multiprocessing as mp_

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dp2_engine as E2                                          # noqa: E402

L0 = 2.00
NU = 2400


def content_hash():
    h = hashlib.sha256()
    for p in ("pc30h2_dp2ruler.py", "dp2_engine.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def shard_rows(path, d):
    """(m, cap) -> (lineno, nC1 string) for the L = 2.00, nU = 2400 records."""
    got = {}
    gen = None
    term = False
    with open(path) as fh:
        for i, ln in enumerate(fh, 1):
            if "DRIVER+ENGINE CONTENT-HASH" in ln and gen is None:
                gen = ln.split("CONTENT-HASH")[1].split()[0]
            if "pc30h2_g23drive terminal marker" in ln:
                term = True
            if ln.startswith("@ROW\t"):
                f = ln.rstrip("\n").split("\t")
                if int(f[2]) == d and float(f[4]) == L0 and int(f[6]) == NU:
                    got[(int(f[3]), bool(int(f[5])))] = (i, f[10])
    return got, gen, term


def one(args):
    d, m, cap, plant = args
    r = E2.row(d, m, L0, cap, False, 1200, NU, True, True, 64, "true",
               plant=plant)
    return (m, cap, bool(plant), r["ratio"], r["ratio_oldform"], r["verdict"],
            r["fw_conflict"], r["floor_max"], r["z"], r["slop_cert"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--shard", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--procs", type=int, default=16)
    a = ap.parse_args()
    fh = open(a.out, "w")

    def out(s=""):
        print(s, flush=True)
        fh.write(s + "\n")

    d = a.d
    out(f"### pc30h2_dp2ruler  CONTENT-HASH {content_hash()}  (sha256[:16] over "
        "pc30h2_dp2ruler.py + dp2_engine.py)")
    out(f"### dp2_engine CONTENT-HASH {E2.content_hash()}  (imported READ-ONLY)")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock "
        "datum here (rule 5).")
    rows, gen, term = shard_rows(os.path.join(HERE, a.shard), d)
    out(f"### shard compared: chain/{a.shard}  generator hash {gen}  "
        f"terminal marker {'PRESENT' if term else 'ABSENT'}  "
        f"({len(rows)} L=2.00 nU=2400 records)")
    if not term:
        raise SystemExit("shard has no terminal marker -- refusing")
    ok, txt = E2.orientation_gate(d)
    out("")
    out("ORIENTATION GATE (dp2_engine's own, at this d; rule 19).  TESTED "
        "INEQUALITY, IN WORDS:")
    out("Z*_lo MINUS slop IS GREATER THAN OR EQUAL TO T(d) at its upper float; "
        "BIG and NaN must be REFUSED.")
    for t in txt:
        out("  " + t)
    out(f"  gate: {'FIRES (pass)' if ok else 'DEAD'}")
    if not ok:
        raise SystemExit("orientation gate DEAD")
    E2.tabof(d)                    # build once in the parent; children fork it
    one((d, 3, False, None))       # warm the per-d caches (FW panels, band infima) before forking
    jobs = [(d, m, cap, None) for m in range(3, d + 1) for cap in (False, True)]
    jobs += [(d, 3, cap, {"binf_scale": 0.99}) for cap in (False, True)]
    jobs += [(d, d, cap, {"binf_scale": 0.99}) for cap in (False, True)]
    with mp_.get_context("fork").Pool(a.procs) as pool:
        res = pool.map(one, jobs, chunksize=1)
    base = {(r[0], r[1]): r for r in res if not r[2]}
    out("")
    out(f"d = {d}; T(d) = {float(E2.T_of(d)):.7f}.  CELLS: L_min = 2.00, nU = 2400, "
        "nx = 1200, hole NONE, FW ON (nsub 64),")
    out("lever b ON, lever a OFF, obtuse c = 1, gamma/2 = dp2 GH_LO "
        "(<= arccos(3/4)/2), ceil 'up'.")
    out("COLUMNS: m cap | shard nC1 (mcfloor1e) | dp2 oldform | diff | dp2 "
        "exact-gap ratio | dp2 verdict | shard verdict | fwconf floormax")
    tol = 0.5e-6 + 2e-5
    nmiss = nver = 0
    worst = {}
    for cap in (False, True):
        for m in range(3, d + 1):
            r = base[(m, cap)]
            if (m, cap) not in rows:
                out(f"  {m:3d} {'sqrt2' if cap else 'none '} | SHARD ROW ABSENT"
                    f" | dp2 {r[4]:.9f} | {r[5]}")
                nmiss += 1
                continue
            i, s = rows[(m, cap)]
            old = float(s)
            diff = r[4] - old
            sv = "CLEARS" if old >= 1.0 else "FAILS"
            agree = abs(diff) <= tol
            if not agree:
                nmiss += 1
            if sv != r[5]:
                nver += 1
            w = worst.get(cap)
            if w is None or r[3] < w[1]:
                worst[cap] = (m, r[3])
            out(f"  {m:3d} {'sqrt2' if cap else 'none '} | L{i} {s} | "
                f"{r[4]:.9f} | {diff:+.2e}{'' if agree else ' **DIFF>tol'} | "
                f"{r[3]:.9f} | {r[5]} | {sv} | {r[6]} {r[7]}")
    out("")
    out("PLANTS (rule 23): dp2 plant binf_scale = 0.99 (band infima scaled "
        "DOWN by 1%); amount MOVED in units of T(d):")
    for r in res:
        if r[2]:
            b = base[(r[0], r[1])]
            mv = r[4] - b[4]
            out(f"  m = {r[0]:3d} cap {'sqrt2' if r[1] else 'none '}: base "
                f"{b[4]:.9f} -> planted {r[4]:.9f}  MOVED {mv:+.3e} "
                f"{'(NON-DISCRIMINATING)' if mv == 0 else ''}")
    out("")
    out(f"RULER SUMMARY d = {d}: {2 * (d - 2)} cells; tolerance {tol:.2e} "
        f"(record rounding 5e-7 + 2e-5); value disagreements/absent "
        f"{nmiss}; verdict mismatches {nver}.")
    for cap in (False, True):
        m, v = worst[cap]
        out(f"  worst dp2 exact-gap ratio, cap {'sqrt2' if cap else 'none'}: "
            f"{v:.9f} at m = {m}")
    out("SCOPE (rule 19): d = %d ALONE; m in [3, %d] every integer; L_min = 2.00 "
        "ALONE; hole NONE ALONE; FW ON ALONE;" % (d, d))
    out("  lever b ON; nx 1200, nU 2400 HELD; both caps.  Says nothing about "
        "other L_min, holes or the FW-OFF columns.")
    out("DONE -- pc30h2_dp2ruler terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
