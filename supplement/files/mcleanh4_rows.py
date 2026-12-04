#!/usr/bin/env python3
r"""mcleanh4_rows.py -- helper `mcleanh4` of lane `mclean`.  NOT AN ENGINE.  A DRIVER over the
READ-ONLY, FROZEN certified engine chain/mcfloor1e_dp_v2.py (rule 2), re-running the FLOOR rows of
paper/tex/draft2h3_ROWS.md sec 1 / sec 3 in each original driver's EXACT call shape with gamma the
ONLY change:

  SUBM   subm1_dprows.raw()'s column B: Kernel(d, L, cap, 'true'), dp(d, m, gamma, None, ...,
         mode cert, nx 1200, nU 2400, lever_a OFF, lever_b ON, fw ON, fw_nsub 64,
         ext_floor = Glo_{Q_m} exact node lookup) at (6,6), (7,5-7), (8,4-6), (9,4-6), (10,4-5),
         (11-13,4), L in {2.00, 2.04, 2.10}, cap in {none, sqrt2}.
  NXR    subm1_nxrung.dp_job: the same at (6,5), L 2.00, nx 4800, nU 19200, floor re-tabulated at nx 4800.
  R1     r1prove1_consume.row: Kernel(d, 2.00, "none" [sic: a truthy string, i.e. capped; inert at
         L = 2.00], 'committed'), floor F = Glo_{Q_{m-1}} + sigma_lo on x <= 55 deg, zero above, one
         ulp down; at (5,4), (6,4), (7,4).
  M5     m5free_capcol.row: Kernel(5, 2.00, cap, obtuse), floor as R1 at x0 = 46 deg, (5,5), both
         caps, obtuse in {committed, true}.
  SUBD   gradelift_corner.job 'subd': E.row(d, m, 2.00, cap, gamma = 41.4096 deg, t = t(2), obtuse
         'true', nx 1200, nU 2400, fw ON nsub 64, lever_b OFF, ext_floor = subcert1_qdfloor.npz) --
         ALREADY at gamma_dec: re-run for the D7 start-node quantities only.

gamma in {gf = radians(degrees(GAMMA_STRUCT)) (the originals' float), gdec = radians(41.4096)}.
At gf the floors are the ORIGINAL npz files; at gdec they are chain/mcleanh4_floor_gdec.npz
(mcleanh4_floors.py: the same recipe on the gdec grid, rho_0 = 3/4 exactly, reproduced bit-for-bit
at gf).

ADDED BEYOND THE ORIGINALS (and nothing else):
  * rule 11 BIG guard (dp2_REPORT sec 1.7; template pc30h2_g23drive.py L117/L154): a row whose z or
    slop_cert is >= 1e200 or non-finite is REFUSED -- no verdict, no number;
  * a FIRST-BAND REPLICA rebuilt from the engine's own objects by the engine's own lines (the
    cla1_startnode.first_band pattern): U0, j0, dU, b0, slop_glob, slop_loc, slop_cert must equal
    dp()'s returned fields bit-for-bit, and it yields the band-0 sup sigma' the slop actually used
    (local, lever b ON; global, lever b OFF) -- the D7 pricing's input (mcleanh4_price.py);
  * the rule-10 ablation (no floor) at L 2.00 / cap none, gdec, per SUBM pair and R1 cell.

TESTED INEQUALITY, IN WORDS, on every verdict: (Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL
TO 1 -> CLEARS; otherwise FAILS; a guarded row is REFUSED.
Budget: WORK (the enumerated rows); no clock is read into any results file (rule 5).
"""
import argparse
import hashlib
import json
import math
import os
import re
import sys
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import mcfloor1e_dp_v2 as E                      # READ-ONLY, FROZEN (rule 2)
mp = E.mp

GAMS = {"gf": math.radians(math.degrees(E.GAMMA_STRUCT)), "gdec": math.radians(41.4096)}
DEG = math.pi / 180.0                            # subcert1_consumer.DEG
SUBD_GAMMA = 41.4096 * DEG                       # subcert1_consumer's gamma expression
INFEASIBLE_ABOVE = 1e200
SUBM_PAIRS = [(6, 6), (7, 5), (7, 6), (7, 7), (8, 4), (8, 5), (8, 6), (9, 4), (9, 5), (9, 6),
              (10, 4), (10, 5), (11, 4), (12, 4), (13, 4)]
LS = (2.00, 2.04, 2.10)
R1_CELLS = [(5, 4), (6, 4), (7, 4)]
SUBD_CELLS = [(6, 7), (6, 8), (7, 8)]
IMPORTS = ("mcleanh4_rows.py", "mcfloor1e_dp_v2.py")
KEEP = []


def content_hash():
    h = hashlib.sha256()
    for fn in IMPORTS:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def exact_floor(xg, F, name):
    """EXACT node lookup; REFUSES off-grid arguments and non-finite values (rule 11)."""
    tab = {float(x): float(v) for x, v in zip(xg, F)}
    assert len(tab) == len(xg), "duplicate x node"

    def ef(x):
        v = tab.get(float(x))
        if v is None:
            raise KeyError("%s: ext_floor called off its grid at x = %r" % (name, x))
        if not np.isfinite(v):
            raise ValueError("%s: non-finite floor at x = %r" % (name, x))
        return v
    ef.__name__ = name
    KEEP.append(ef)
    return ef


_NPZ = {}


def npz(name):
    if name not in _NPZ:
        _NPZ[name] = dict(np.load(os.path.join(HERE, name)))
    return _NPZ[name]


def floor_for(job):
    """The ext_floor exactly as the original driver built it; None for the ablation."""
    fam, g, d, m, nx = job["fam"], job["g"], job["d"], job["m"], job["nx"]
    gam = GAMS[g]
    if job["floor"] == "none":
        return None
    if fam == "SUBD":
        Z = npz("subcert1_qdfloor.npz")
        if not np.array_equal(Z["xg"], E.xgrid(SUBD_GAMMA / 2.0, 1200)):
            raise RuntimeError("SUB-d floor grid is not the engine's grid")
        return exact_floor(Z["xg"], Z["glo_d%d" % d], "SUBd_cert_d%d" % d)
    if fam in ("SUBM", "NXR"):
        if g == "gf":
            z = npz("subm1_qmfloor.npz") if nx == 1200 else npz("subm1_nxfloor.npz")
            xg = z["xg"] if nx == 1200 else z["xg_nx4800"]
            F = z["glo_d%d_m%d" % (d, m)] if nx == 1200 else z["glo_d%d_m%d_nx4800" % (d, m)]
        else:
            z = npz("mcleanh4_floor_gdec.npz")
            xg = z["xg"] if nx == 1200 else z["xg_nx4800"]
            F = z["glo_d%d_m%d%s" % (d, m, "" if nx == 1200 else "_nx4800")]
        if float(z["gam"]) != gam or not np.array_equal(xg, E.xgrid(gam / 2.0, nx)):
            raise ValueError("floor npz gamma/grid differs from the DP's; REFUSING (rule 11)")
        return exact_floor(xg, F, "glo_%s_d%d_m%d_nx%d" % (g, d, m, nx))
    # R1 / M5: comp = Glo_{Q_{m-1}} + sigma_lo, x <= x0, zero above, one ulp down
    if g == "gf":
        zf, zq = npz("r1prove1_floor.npz"), npz("subm1_qmfloor.npz")
        q = zf["q3lo_d%d" % d] if m == 4 else zq["glo_d%d_m4" % d]
        sig, xg = zf["siglo_d%d" % d], zf["xg"]
        if float(zf["gam"]) != gam or float(zq["gam"]) != gam or not np.array_equal(zq["xg"], xg):
            raise ValueError("R1 floor npz gamma/grid mismatch; REFUSING (rule 11)")
    else:
        z = npz("mcleanh4_floor_gdec.npz")
        q = z["glo_d%d_m3" % d] if m == 4 else z["glo_d%d_m4" % d]
        sig, xg = z["siglo_d%d" % d], z["xg"]
        if float(z["gam"]) != gam:
            raise ValueError("gdec floor npz gamma mismatch; REFUSING (rule 11)")
    if not np.array_equal(xg, E.xgrid(gam / 2.0, 1200)):
        raise ValueError("R1 floor grid is not the DP grid; REFUSING")
    comp = q + sig
    inX = xg <= math.radians(job["x0"]) + 1e-15
    F = np.where(inX, comp, 0.0)
    if not np.all(np.isfinite(F)):
        raise ValueError("non-finite floor entry inside x0; REFUSING")
    F = np.clip(np.nextafter(F, -np.inf), 0.0, 1.0)
    return exact_floor(xg, F, "r1_%s_le%g_d%d_m%d" % (g, job["x0"], d, m))


def kernel_for(job):
    if job["fam"] == "R1":
        return E.Kernel(job["d"], 2.00, "none", "committed")     # r1prove1_consume.row, verbatim
    return E.Kernel(job["d"], job["L"], job["cap"], job["obt"])


def replica(d, m, gamma, t, ker, nx, nU, lever_b, r):
    """The engine's first-band quantities and slop, rebuilt by its own lines (dp(), read)."""
    tab = E.tabof(d)
    gh = gamma / 2.0
    xg = E.xgrid(gh, nx, False)
    Ug = np.linspace(0.0, math.pi, nU)
    dU = float(Ug[1] - Ug[0])
    b = ker.binf_vec(xg, ("x", nx, False))
    sg = tab.sigma_mp(gh)
    Gs_lo = E.rdown(m * E.f_down(sg))
    U0 = E.rdown(tab.theta_lo(Gs_lo) - gh)
    j0 = max(int(math.floor(U0 / dU)), 0)
    theta0 = E.f_down(mp.acos(mp.mpf(str(t)))) if t is not None else None
    PI_HI = E.rup(math.pi)
    ms_hi = np.minimum(E.rup(m * tab.sigma_hi(xg)), 1.0)
    thi = tab.theta_hi(ms_hi)
    c = np.where(ms_hi < 1.0, E.rup(thi - xg), np.inf)
    if theta0 is not None:
        c = np.where(xg < theta0, np.minimum(c, E.rup(PI_HI - theta0)), c)
    c = np.maximum(np.minimum(c, E.rup(PI_HI - xg)), 0.0)
    TV = E.rup(float(np.sum(np.abs(np.diff(b)))) * (1.0 + 1e-11))
    gap_eff = E.rup(E.rup(dU * tab.sup_sigma_prime) + tab.eps_cap)
    slop_glob = E.rup(gap_eff * E.rup(TV + abs(b[0])))
    sl0_glob = float(tab.sup_sigma_prime)
    if lever_b:
        top = np.minimum(E.rup(c + xg), math.pi)
        sls = np.array([E._supsig_local(tab, d, xg[i], top[i]) for i in range(len(xg))])
        g = np.array([E.rup(tab.eps_cap + E.rup(dU * sls[i])) for i in range(len(xg))])
        db = np.abs(np.diff(b))
        slop_loc = E.rup(E.rup(abs(b[0]) * g[0])
                         + E.rup(float(np.sum(E.rup(db * g[1:len(b)]))) * (1.0 + 1e-11)))
        slop = min(slop_glob, slop_loc)
        sl0 = float(sls[0])
        used = "local" if slop_loc <= slop_glob else "global"
        if used == "global":
            sl0 = sl0_glob
    else:
        slop_loc = float("nan")
        slop = slop_glob
        sl0 = sl0_glob
        used = "global"
    checks = dict(U0=(float(U0) == r["U0"]), j0=(j0 == r["j0"]), dU=(dU == r["dU"]),
                  b0=(float(b[0]) == r["b0"]), slop_glob=(float(slop_glob) == r["slop_glob"]),
                  slop_cert=(float(slop) == r["slop_cert"]))
    return dict(U0=float(U0), j0=j0, dU=dU, b0=float(b[0]), sl0=sl0, sl0_glob=sl0_glob,
                slop_used=used, slop_glob=float(slop_glob), slop_loc=float(slop_loc),
                Ug_jstart=float(Ug[r["jstart"]]), Ug_jstart_m1=float(Ug[max(r["jstart"] - 1, 0)]),
                gh=gh, eps_cap=float(tab.eps_cap), checks=checks,
                replica_ok=all(checks.values()))


def guard(z, slop):
    """rule 11: BIG = 1e300 is the engine's infeasibility sentinel, not a value."""
    if not (math.isfinite(z) and math.isfinite(slop)):
        return "REFUSED-NONFINITE"
    if z >= INFEASIBLE_ABOVE or slop >= INFEASIBLE_ABOVE:
        return "REFUSED-INFEASIBLE"
    return None


def clears(value, target=1.0):
    """IN WORDS: (Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL TO the target -> CLEARS."""
    return value >= target


def run(job):
    d, m, g = job["d"], job["m"], job["g"]
    gamma = SUBD_GAMMA if job["fam"] == "SUBD" else GAMS[g]
    ef = floor_for(job)
    ker = kernel_for(job)
    if job["fam"] == "SUBD":
        t = E.T_HOLE(2.00)
        r = E.row(d, m, 2.00, job["cap"], gamma=gamma, t=t, mode="cert", obtuse="true",
                  nx=1200, nU=2400, fw=True, fw_nsub=64, ext_floor=ef)
        lever_b = False
    else:
        t = None
        r = E.dp(d, m, gamma, None, ker, E.tabof(d), mode="cert", nx=job["nx"], nU=job["nU"],
                 lever_a=False, lever_b=True, fw=True, fw_nsub=64, ext_floor=ef)
        lever_b = True
    out = dict(job)
    T = float(E.T_of(d))
    gd = guard(r["z"], r["slop_cert"])
    out.update(gamma=gamma, t=t, lever_b=lever_b, z=r["z"], slop=r["slop_cert"], T=T,
               guard=gd, fw_conflict=r["fw_conflict"], jstart=r["jstart"], j0=r["j0"],
               U0=r["U0"], dU=r["dU"], b0=r["b0"], Gstart=r["Gstart"])
    if gd is None:
        out["margin"] = (r["z"] - r["slop_cert"]) / T
        out["verdict"] = "CLEARS" if clears(out["margin"]) else "FAILS"
    else:
        out["margin"] = None
        out["verdict"] = gd
    out["rep"] = replica(d, m, gamma, t, ker, job["nx"], job["nU"], lever_b, r)
    return out


def originals():
    """{(fam, d, m, L, cap, obt): (file, line, value string)} parsed from the original records."""
    O = {}
    with open(os.path.join(HERE, "subm1_dprows.txt")) as f:
        for i, line in enumerate(f, 1):
            if line.startswith("@SUBM\t"):
                c = line.rstrip("\n").split("\t")
                d, m, L, cap, nU = int(c[1]), int(c[2]), float(c[3]), bool(int(c[4])), int(c[5])
                if nU == 2400:
                    O[("SUBM", d, m, L, cap, "true")] = ("chain/subm1_dprows.txt", i, c[7])
    with open(os.path.join(HERE, "subm1_nxrung.txt")) as f:
        for i, line in enumerate(f, 1):
            mm = re.match(r"\s+6\s+5\s+2\.00\s+(none|sqrt2)\s+\|\s+\S+\s+\S+\s+\|\s+\S+\s+(\S+)", line)
            if mm:
                O[("NXR", 6, 5, 2.00, mm.group(1) == "sqrt2", "true")] = ("chain/subm1_nxrung.txt", i, mm.group(2))
    with open(os.path.join(HERE, "r1prove1_consume.txt")) as f:
        for i, line in enumerate(f, 1):
            mm = re.match(r"(\d),(\d)\s+\S+\s+\S+\s+(\S+)\s+\S+\s+\|", line)
            if mm:
                O[("R1", int(mm.group(1)), int(mm.group(2)), 2.00, "none", "committed")] = (
                    "chain/r1prove1_consume.txt", i, mm.group(3))
    with open(os.path.join(HERE, "m5free_capcol.txt")) as f:
        for i, line in enumerate(f, 1):
            mm = re.match(r"5,5\s+46\.0\s+2\.00\s+(none|sqrt2)\s+\|\s+(\S+)\s+(\S+)", line)
            if mm:
                cap = mm.group(1) == "sqrt2"
                O[("M5", 5, 5, 2.00, cap, "committed")] = ("chain/m5free_capcol.txt", i, mm.group(2))
                O[("M5", 5, 5, 2.00, cap, "true")] = ("chain/m5free_capcol.txt", i, mm.group(3))
    cur = None
    with open(os.path.join(HERE, "gradelift_corner.txt")) as f:
        for i, line in enumerate(f, 1):
            mm = re.match(r"## SUB-d \((\d),(\d)\)", line)
            if mm:
                cur = (int(mm.group(1)), int(mm.group(2)))
            mm = re.match(r"\s+uncapped (\S+)\s+sqrt2-capped (\S+)", line)
            if mm and cur:
                O[("SUBD", cur[0], cur[1], 2.00, False, "true")] = ("chain/gradelift_corner.txt", i, mm.group(1))
                O[("SUBD", cur[0], cur[1], 2.00, True, "true")] = ("chain/gradelift_corner.txt", i, mm.group(2))
                cur = None
    return O


def jobs_all():
    J = []
    for g in ("gf", "gdec"):
        for cap in (False, True):
            J.append(dict(fam="NXR", g=g, d=6, m=5, L=2.00, cap=cap, obt="true", nx=4800, nU=19200,
                          floor="glo", x0=None))
        for d, m in SUBM_PAIRS:
            for L in LS:
                for cap in (False, True):
                    J.append(dict(fam="SUBM", g=g, d=d, m=m, L=L, cap=cap, obt="true", nx=1200,
                                  nU=2400, floor="glo", x0=None))
        for d, m in R1_CELLS:
            J.append(dict(fam="R1", g=g, d=d, m=m, L=2.00, cap="none", obt="committed", nx=1200,
                          nU=2400, floor="r1", x0=55.0))
        for cap in (False, True):
            for obt in ("committed", "true"):
                J.append(dict(fam="M5", g=g, d=5, m=5, L=2.00, cap=cap, obt=obt, nx=1200, nU=2400,
                              floor="r1", x0=46.0))
    for d, m in SUBD_CELLS:
        for cap in (False, True):
            J.append(dict(fam="SUBD", g="gdec", d=d, m=m, L=2.00, cap=cap, obt="true", nx=1200,
                          nU=2400, floor="subd", x0=None))
    # rule-10 ablation (floor withheld), gdec, L 2.00, cap none
    for d, m in SUBM_PAIRS:
        J.append(dict(fam="SUBM", g="gdec", d=d, m=m, L=2.00, cap=False, obt="true", nx=1200,
                      nU=2400, floor="none", x0=None))
    for d, m in R1_CELLS:
        J.append(dict(fam="R1", g="gdec", d=d, m=m, L=2.00, cap="none", obt="committed", nx=1200,
                      nU=2400, floor="none", x0=55.0))
    J.append(dict(fam="M5", g="gdec", d=5, m=5, L=2.00, cap=False, obt="committed", nx=1200, nU=2400,
                  floor="none", x0=46.0))
    return J


def key_of(j):
    return (j["fam"], j["d"], j["m"], j["L"], j["cap"], j["obt"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nproc", type=int, default=12)
    ap.add_argument("--only", type=str, default="", help="comma list of families (smoke runs)")
    ap.add_argument("--out", type=str, default="mcleanh4_rows")
    a = ap.parse_args()
    CH = content_hash()
    out = open(os.path.join(HERE, a.out + ".txt"), "w")

    def say(s=""):
        print(s, flush=True)
        out.write(s + "\n")
        out.flush()

    say("# generator chain/mcleanh4_rows.py   CONTENT-HASH %s   (sha256[:16] over %s; engine "
        "mcfloor1e_dp_v2 own CONTENT-HASH %s; floors read as DATA: subm1_qmfloor.npz, subm1_nxfloor.npz, "
        "r1prove1_floor.npz, subcert1_qdfloor.npz [gf / SUB-d], mcleanh4_floor_gdec.npz [gdec], whose "
        "generator line is in chain/mcleanh4_floors.txt)" % (CH, " + ".join(IMPORTS), E.content_hash()))
    say("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). Report: chain/mcleanh4_REPORT.md.")
    say("# No wall-clock or environment datum in this file (rule 5).")
    say("# gamma: gf = %.17g (radians(degrees(GAMMA_STRUCT)), the originals'), gdec = %.17g "
        "(radians(41.4096)); SUB-d rows use 41.4096 * (pi/180) = %.17g (%s gdec)."
        % (GAMS["gf"], GAMS["gdec"], SUBD_GAMMA, "==" if SUBD_GAMMA == GAMS["gdec"] else "!="))
    say("# HELD per family (rule 19): SUBM/NXR: obtuse 'true', hole NONE, lever a OFF, lever b ON, FW ON "
        "nsub 64, mode cert, floor Glo_{Q_m} (rho_0 = 3/4); nx/nU = 1200/2400 (SUBM), 4800/19200 (NXR).  "
        "R1: Kernel(d, 2.00, 'none'->truthy, 'committed'), hole NONE, a OFF, b ON, FW ON nsub 64, nx 1200, "
        "nU 2400, floor Glo_{Q_3}+sigma_lo on x <= 55 deg.  M5: (5,5), L 2.00, hole NONE, a OFF, b ON, FW "
        "ON, nx 1200, nU 2400, floor Glo_{Q_4}+sigma_lo on x <= 46 deg.  SUBD: hole t(2), obtuse 'true', "
        "a OFF, b OFF, FW ON nsub 64, nx 1200, nU 2400, floor subcert1_qdfloor.npz.")
    say("")
    say("== GATE P1 (orientation, rule 19), on the EXACT comparison every verdict uses ==")
    say("   tested inequality, IN WORDS: '(Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL TO 1' -> CLEARS.")
    g1, g2 = clears(1.0 - 1e-12), clears(1.0 + 1e-12)
    say("   planted 1 - 1e-12 -> %s (want FAILS); planted 1 + 1e-12 -> %s (want CLEARS)"
        % ("CLEARS" if g1 else "FAILS", "CLEARS" if g2 else "FAILS"))
    gb = guard(1e300, 1e-3)
    say("   BIG guard: planted z = 1e300 -> %s (want REFUSED-INFEASIBLE); planted z = NaN -> %s (want "
        "REFUSED-NONFINITE)" % (gb, guard(float("nan"), 1e-3)))
    if g1 or not g2 or gb != "REFUSED-INFEASIBLE" or guard(float("nan"), 1e-3) != "REFUSED-NONFINITE":
        sys.exit("ABORT: orientation / guard gate")
    say("   -> PASS")
    say("")

    J = jobs_all()
    if a.only:
        J = [j for j in J if j["fam"] in a.only.split(",")]
    say("== WORK: %d DP rows ==" % len(J))
    with Pool(a.nproc, maxtasksperchild=8) as p:
        res = p.map(run, J, chunksize=1)
    O = originals()

    def fmt(v):
        return "None" if v is None else "%.9f" % v

    R = {}
    for r in res:
        R[(r["g"], r["floor"]) + key_of(r)] = r
    nrep_bad = sum(1 for r in res if not r["rep"]["replica_ok"])
    nguard = sum(1 for r in res if r["guard"])
    say("== REPLICA (object identity of the first-band quantities): %d / %d rows reproduce dp()'s U0, j0, dU, "
        "b0, slop_glob, slop_cert bit-for-bit; %d rows guarded (BIG / non-finite) ==" % (len(res) - nrep_bad, len(res), nguard))
    for r in res:
        if not r["rep"]["replica_ok"]:
            say("   REPLICA MISMATCH %s: %s" % (key_of(r), r["rep"]["checks"]))
    say("")
    say("== THE ROWS.  value = (Z*_lo - slop_cert)/T(d); orig = the original record's printed value "
        "(file:line); 'gf - orig' at the printed digits; 'gdec - gf' unrounded ==")
    say("   %-4s %2s %2s %4s %5s %-9s | %-13s %-13s %-13s | %-11s %-11s | %-7s | %s"
        % ("fam", "d", "m", "L", "cap", "obt", "gf", "gdec", "orig", "gf-orig", "gdec-gf", "verdict", "orig file:line; jstart gf/gdec; fw_conflict"))
    worst_repro = 0.0
    for r in res:
        if r["g"] != "gdec" or r["floor"] == "none":
            continue
        k = key_of(r)
        rf = R.get(("gf", r["floor"]) + k)
        o = O.get(k)
        vf = rf["margin"] if rf else None
        vd = r["margin"]
        dig = len(o[2].split(".")[1]) if o else 6
        repro = (float(o[2]) - float(("%." + str(dig) + "f") % (vf if vf is not None else vd))) if o else None
        if o and (rf or r["fam"] == "SUBD"):
            worst_repro = max(worst_repro, abs(repro))
        diff = (vd - vf) if (vf is not None and vd is not None) else None
        say("   %-4s %2d %2d %4.2f %5s %-9s | %-13s %-13s %-13s | %-11s %-11s | %-7s | %s; %s/%s; %s/%s"
            % (r["fam"], r["d"], r["m"], r["L"], ("sqrt2" if r["cap"] is True else ("none" if r["cap"] is False else repr(r["cap"]))),
               r["obt"], fmt(vf), fmt(vd), o[2] if o else "-",
               ("%+.1e" % repro) if repro is not None else "-", ("%+.2e" % diff) if diff is not None else "-",
               r["verdict"], ("%s:%d" % (o[0], o[1])) if o else "-",
               rf["jstart"] if rf else "-", r["jstart"], rf["fw_conflict"] if rf else "-", r["fw_conflict"]))
    say("   worst |reproduction - original| at the original's printed digits = %.1e (gf rows; SUB-d rows "
        "compared at gdec, their original gamma)" % worst_repro)
    say("")
    say("== RULE 10 ABLATION (gdec, floor withheld, L 2.00, cap none): the floor's worth ==")
    for r in res:
        if r["floor"] != "none":
            continue
        k = key_of(r)
        rb = R.get(("gdec", "glo" if r["fam"] == "SUBM" else "r1") + k)
        say("   %-4s (%d,%d): no floor %s, with floor %s, worth %+.6f T"
            % (r["fam"], r["d"], r["m"], fmt(r["margin"]), fmt(rb["margin"] if rb else None),
               (rb["margin"] - r["margin"]) if (rb and rb["margin"] is not None and r["margin"] is not None) else float("nan")))
    say("")
    with open(os.path.join(HERE, a.out + ".json.tmp"), "w") as f:
        json.dump(dict(content_hash=CH, engine_hash=E.content_hash(),
                       rows=[{k: (v if not isinstance(v, (np.floating, np.integer)) else v.item())
                              for k, v in r.items()} for r in res]), f, indent=0, default=float)
    os.replace(os.path.join(HERE, a.out + ".json.tmp"), os.path.join(HERE, a.out + ".json"))
    say("   machine record: chain/%s.json (every field, every row; input to mcleanh4_price.py)" % a.out)
    say("RULERS THAT RAN: P1 orientation + BIG guard plant; REPLICA (%d rows); reproduction vs the original "
        "records (every gf row and every SUB-d row with an original line); RULE-10 ablation." % len(res))
    say("SCOPE: %d rows = the families above x {gf, gdec} (SUB-d at gdec only) + ablations; nothing else." % len(res))
    say("# TERMINAL RECORD: done")
    out.close()


if __name__ == "__main__":
    main()
