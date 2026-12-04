#!/usr/bin/env python3
r"""mcleanh4_floors.py -- helper `mcleanh4` of lane `mclean`.  NOT AN ENGINE.

Re-tabulates the certified floors the SUB-m and R1 DP rows consume, on the x-grid of a
given gamma, with rho_0 = 3/4 EXACTLY (Fraction(3, 4)):

  G_{Q_m}(x), m <= d     -- subm1_qmcert.enclose_job's / subm1_nxrung.floor_job's recipe:
                            subcert1_qdcert.qd_profile(d, m, rho0, M = 2000001,
                            extra_nodes = the node cosines' float UPPER bounds), then
                            Glo = clip(_DN(1 - Fhi), 0, 1), Ghi = clip(_UP(1 - Flo), 0, 1);
  G_{Q_3}(x), d in 5..7  -- r1prove1_cert.enclose's recipe (the same lines at k = 3);
  sigma_d(x), x <= 90deg -- r1prove1_cert's recipe (subcert1_qdcert.sigma_cap_iv on
                            mpmath.iv sine enclosures); NaN above 90 deg (never consumed:
                            the R1 floor is zero above x0 <= 55 deg).

WHY rho_0 = 3/4 AT EVERY GAMMA.  The floors are THEOREM VALUES at arccos(3/4): Lemma SUB-m
gives G_E >= G_{Q_m(arccos 3/4)} for every arccos(3/4)-code E with m <= d, and R1 is stated
with the same Q.  The DP that consumes them is re-run at gamma_dec = radians(41.4096) < gamma_0,
whose constraints hold for every gamma_dec-code, hence for every gamma_0-code; the floor holds
for every gamma_0-code.  The row is therefore a bound on gamma_0-codes.  Only the x-GRID moves
with gamma (mcfloor1e_dp_v2.xgrid(gamma/2, nx)), so only the nodes change here.

OBJECT IDENTITY (rule 19).  At gamma_f = radians(degrees(GAMMA_STRUCT)) (the originals'
float) the original drivers computed rho0 = Fraction(float64 upper end of iv.cos(gamma_f)),
which is 3/4 exactly (finalaudit#m10).  This file asserts that equality, then compares its
gamma_f tables with subm1_qmfloor.npz, subm1_nxfloor.npz and r1prove1_floor.npz BIT FOR BIT,
and refuses to write the gamma_dec tables unless every comparison is exact.

Imports READ-ONLY (rule 2): subcert1_qdcert, corner1_iv, mcfloor1e_dp_v2 (grid only).
No wall-clock data in the results file (rule 5); budget = the enumerated jobs (WORK).
Run: nice -n 10 python3 -u mcleanh4_floors.py --nproc 10
"""
import argparse
import hashlib
import math
import os
import sys
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import subcert1_qdcert as Q                      # READ-ONLY (rule 2)
from corner1_iv import IV, _DN, _UP              # READ-ONLY
import mcfloor1e_dp_v2 as E                      # READ-ONLY -- xgrid and GAMMA_STRUCT only

M = 2000001
RHO0 = Fraction(3, 4)
GF = math.radians(math.degrees(E.GAMMA_STRUCT))  # the originals' float (subm1_dprows L66)
GD = math.radians(41.4096)                       # gamma_dec
# G_{Q_m} pairs: the SUB-m rows of draft2h3_ROWS sec 1 plus (5,4) (Q_4 at d = 5: R1's m = 5 floor)
QPAIRS = [(5, 4), (6, 6), (7, 5), (7, 6), (7, 7), (8, 4), (8, 5), (8, 6), (9, 4), (9, 5), (9, 6),
          (10, 4), (10, 5), (11, 4), (12, 4), (13, 4)]
Q3DS = (5, 6, 7)
NX4800 = [(6, 5)]                                # subm1_nxrung's (6,5) row at nx = 4800
IMPORTS = ("mcleanh4_floors.py", "subcert1_qdcert.py", "corner1_iv.py", "mcfloor1e_dp_v2.py")


def content_hash():
    h = hashlib.sha256()
    for fn in IMPORTS:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def node_cos_hi(xg):
    return np.array([Q._mp_cos_hi(x) for x in xg])


def q_job(a):
    """One G_{Q_k} enclosure on one grid: the originals' lines, verbatim in substance."""
    import mpmath
    mpmath.mp.dps = 60
    mpmath.iv.dps = 60
    gname, gam, nx, d, k = a
    xg = E.xgrid(gam / 2.0, nx)
    shi = node_cos_hi(xg)
    S, Flo, Fhi = Q.qd_profile(d, k, RHO0, M, extra_nodes=np.unique(shi))
    pos = np.searchsorted(S, shi)
    if not np.all(S[pos] == shi):
        raise RuntimeError("extra node lost")
    glo = np.clip(_DN(1.0 - Fhi[pos]), 0.0, 1.0)
    ghi = np.clip(_UP(1.0 - Flo[pos]), 0.0, 1.0)
    return (gname, nx, d, k), xg, glo, ghi


def sig_job(a):
    import mpmath
    mpmath.mp.dps = 60
    mpmath.iv.dps = 60
    gname, gam, d = a
    xg = E.xgrid(gam / 2.0, 1200)
    sinl = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).a)) for x in xg])
    sinu = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).b)) for x in xg])
    ok90 = xg <= math.pi / 2 + 1e-15
    cp = Q.sigma_cap_iv(IV(sinl[ok90], sinu[ok90]), d)
    lo = np.zeros_like(xg)
    hi = np.zeros_like(xg)
    lo[ok90] = cp.lo
    hi[ok90] = cp.hi
    lo[~ok90] = np.nan                # absent above 90 deg: NaN, never a number (rule 11)
    hi[~ok90] = np.nan
    return (gname, d), lo, hi


def same(a, b):
    """bit-for-bit equality, NaN positions included."""
    a, b = np.asarray(a), np.asarray(b)
    return a.shape == b.shape and np.array_equal(np.isnan(a), np.isnan(b)) and \
        np.array_equal(a[~np.isnan(a)], b[~np.isnan(b)])


def main():
    import mpmath
    ap = argparse.ArgumentParser()
    ap.add_argument("--nproc", type=int, default=10)
    a = ap.parse_args()
    mpmath.iv.dps = 60
    CH = content_hash()
    out = open(os.path.join(HERE, "mcleanh4_floors.txt"), "w")

    def say(s=""):
        print(s, flush=True)
        out.write(s + "\n")
        out.flush()

    say("# generator chain/mcleanh4_floors.py   CONTENT-HASH %s   (sha256[:16] over %s -- this file "
        "plus every project-local module it imports, transitively)" % (CH, " + ".join(IMPORTS)))
    say("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). Report: chain/mcleanh4_REPORT.md.")
    say("# HELD (rule 19): rho_0 = Fraction(3,4) EXACTLY at both gammas; M = %d per recursion level; "
        "x-grid = mcfloor1e_dp_v2.xgrid(gamma/2, nx), nx = 1200 (and 4800 for (6,5)); node cosines = "
        "float64 upper ends of mpmath.iv.cos at iv.dps 60; arithmetic = corner1_iv outward-rounded "
        "float64 intervals.  VARIED: gamma in {gamma_f = %.17g, gamma_dec = %.17g} (the GRID only)."
        % (M, GF, GD))
    say("# No wall-clock or environment datum in this file (rule 5).")
    say("")
    cg = mpmath.iv.cos(mpmath.iv.mpf(GF))
    rho_orig = Fraction(float(mpmath.mpf(cg.b)))
    say("== rho_0 identity: the originals' Fraction(float64 upper end of iv.cos(gamma_f)) = %s; this file's "
        "rho_0 = %s -> %s ==" % (rho_orig, RHO0, "EQUAL" if rho_orig == RHO0 else "DIFFERENT -- ABORT"))
    if rho_orig != RHO0:
        sys.exit("ABORT: rho_0 identity")
    say("== gamma_dec < gamma_0 one-sidedly: cos(gamma_dec) lower end %s > 3/4 -> %s ==" % (
        mpmath.nstr(mpmath.iv.cos(mpmath.iv.mpf(GD)).a, 20),
        "TRUE" if mpmath.mpf(mpmath.iv.cos(mpmath.iv.mpf(GD)).a) > mpmath.mpf(3) / 4 else "FALSE -- ABORT"))
    if not mpmath.mpf(mpmath.iv.cos(mpmath.iv.mpf(GD)).a) > mpmath.mpf(3) / 4:
        sys.exit("ABORT: gamma_dec not below gamma_0")
    say("")

    jobs = []
    for gname, gam in (("gf", GF), ("gdec", GD)):
        for d, k in QPAIRS:
            jobs.append((gname, gam, 1200, d, k))
        for d in Q3DS:
            jobs.append((gname, gam, 1200, d, 3))
        for d, k in NX4800:
            jobs.append((gname, gam, 4800, d, k))
    sjobs = [(gname, gam, d) for gname, gam in (("gf", GF), ("gdec", GD)) for d in Q3DS]
    say("== WORK: %d qd_profile enclosures + %d sigma tables ==" % (len(jobs), len(sjobs)))
    with Pool(a.nproc) as p:
        qres = p.map(q_job, jobs, chunksize=1)
        sres = p.map(sig_job, sjobs, chunksize=1)
    R = {key: (xg, lo, hi) for key, xg, lo, hi in qres}
    SG = {key: (lo, hi) for key, lo, hi in sres}

    # ---------------------------------------------------- the object-identity ruler
    say("")
    say("== RULER R0 (object identity, rule 19): gamma_f tables vs the originals' npz, BIT FOR BIT ==")
    z1 = np.load(os.path.join(HERE, "subm1_qmfloor.npz"))
    zx = np.load(os.path.join(HERE, "subm1_nxfloor.npz"))
    zr = np.load(os.path.join(HERE, "r1prove1_floor.npz"))
    nbad, ncmp = 0, 0
    for nm, z in (("subm1_qmfloor.npz", z1), ("subm1_nxfloor.npz", zx), ("r1prove1_floor.npz", zr)):
        ok = float(z["gam"]) == GF
        say("   %s: gam = %r -> %s" % (nm, float(z["gam"]), "= gamma_f" if ok else "MISMATCH"))
        nbad += (not ok)
    xg_f = E.xgrid(GF / 2.0, 1200)
    for nm, z, key in (("subm1_qmfloor.npz", z1, "xg"), ("r1prove1_floor.npz", zr, "xg"),
                       ("subm1_nxfloor.npz", zx, "xg_nx4800")):
        ref = E.xgrid(GF / 2.0, 4800 if key.endswith("4800") else 1200)
        ok = same(z[key], ref)
        say("   %s[%s] == xgrid(gamma_f/2, %d): %s" % (nm, key, len(ref), ok))
        nbad += (not ok)
    for d, k in QPAIRS:
        xg, lo, hi = R[("gf", 1200, d, k)]
        ok = same(lo, z1["glo_d%d_m%d" % (d, k)]) and same(hi, z1["ghi_d%d_m%d" % (d, k)])
        ncmp += 1
        nbad += (not ok)
        say("   G_Q (d,m)=(%2d,%d) nx 1200 vs subm1_qmfloor.npz glo/ghi: %s" % (d, k, "BIT-IDENTICAL" if ok else "DIFFERENT"))
    for d, k in NX4800:
        xg, lo, hi = R[("gf", 4800, d, k)]
        ok = same(lo, zx["glo_d%d_m%d_nx4800" % (d, k)]) and same(hi, zx["ghi_d%d_m%d_nx4800" % (d, k)])
        ncmp += 1
        nbad += (not ok)
        say("   G_Q (d,m)=(%2d,%d) nx 4800 vs subm1_nxfloor.npz: %s" % (d, k, "BIT-IDENTICAL" if ok else "DIFFERENT"))
    for d in Q3DS:
        xg, lo, hi = R[("gf", 1200, d, 3)]
        ok = same(lo, zr["q3lo_d%d" % d]) and same(hi, zr["q3hi_d%d" % d])
        ncmp += 1
        nbad += (not ok)
        say("   G_Q3 d=%d vs r1prove1_floor.npz q3lo/q3hi: %s" % (d, "BIT-IDENTICAL" if ok else "DIFFERENT"))
        lo, hi = SG[("gf", d)]
        ok = same(lo, zr["siglo_d%d" % d]) and same(hi, zr["sighi_d%d" % d])
        ncmp += 1
        nbad += (not ok)
        say("   sigma d=%d vs r1prove1_floor.npz siglo/sighi: %s" % (d, "BIT-IDENTICAL" if ok else "DIFFERENT"))
    say("   %d tables compared, %d not bit-identical -> %s" % (ncmp, nbad, "PASS" if nbad == 0 else "FAIL -- ABORT"))
    if nbad:
        sys.exit("ABORT: R0 -- the recipe does not reproduce the originals at gamma_f")

    # ---------------------------------------------------- R3: identity at node 0
    say("")
    say("== RULER R3 (kind: IDENTITY): at x_0 = gamma/2 the caps are disjoint, so G_{Q_k}(x_0) = k sigma(x_0); "
        "the enclosure must CONTAIN k * [sigma_lo, sigma_hi] from mcfloor1e_dp_v2's mpmath sigma (30 digits, a "
        "different code path) widened by 1e-25 ==")
    worst = 0.0
    for gname, gam in (("gf", GF), ("gdec", GD)):
        for (gn, nx, d, k), (xg, lo, hi) in sorted(R.items()):
            if gn != gname:
                continue
            import mpmath as _m
            _m.mp.dps = 30
            sg = E._I_mp(d - 2, _m.mpf(gam / 2.0)) / E._I_mp(d - 2, _m.pi)
            v = k * sg
            inside = (_m.mpf(lo[0]) <= v * (1 + _m.mpf("1e-25"))) and (v * (1 - _m.mpf("1e-25")) <= _m.mpf(hi[0]))
            worst = max(worst, float(hi[0] - lo[0]))
            if not inside:
                say("   %s (d,k,nx)=(%d,%d,%d): k sigma(x0) = %s NOT in [%r, %r] -- ABORT" % (gname, d, k, nx, _m.nstr(v, 17), lo[0], hi[0]))
                sys.exit("ABORT: R3")
    say("   every table at both gammas CONTAINS k sigma(x_0); max enclosure width at x_0 = %.2e -> PASS" % worst)

    # ---------------------------------------------------- the gamma_dec tables
    say("")
    say("== THE gamma_dec TABLES (rho_0 = 3/4), max enclosure width per table, and Glo(gdec grid) at three nodes ==")
    for (gn, nx, d, k), (xg, lo, hi) in sorted(R.items()):
        if gn != "gdec":
            continue
        i40 = int(np.argmin(np.abs(xg - math.radians(40))))
        i55 = int(np.argmin(np.abs(xg - math.radians(55))))
        say("   (d,k)=(%2d,%d) nx %4d: width max %.2e; Glo at %.4f / %.4f / %.4f deg = %.9f / %.9f / %.9f"
            % (d, k, nx, float(np.max(hi - lo)), math.degrees(xg[0]), math.degrees(xg[i40]), math.degrees(xg[i55]),
               lo[0], lo[i40], lo[i55]))
    for gname in ("gf", "gdec"):
        arr = {"xg": E.xgrid((GF if gname == "gf" else GD) / 2.0, 1200),
               "xg_nx4800": E.xgrid((GF if gname == "gf" else GD) / 2.0, 4800),
               "gam": np.float64(GF if gname == "gf" else GD), "rho0_num": 3, "rho0_den": 4}
        for (gn, nx, d, k), (xg, lo, hi) in R.items():
            if gn != gname:
                continue
            suf = "" if nx == 1200 else "_nx%d" % nx
            arr["glo_d%d_m%d%s" % (d, k, suf)] = lo
            arr["ghi_d%d_m%d%s" % (d, k, suf)] = hi
        for (gn, d), (lo, hi) in SG.items():
            if gn == gname:
                arr["siglo_d%d" % d] = lo
                arr["sighi_d%d" % d] = hi
        tmp = os.path.join(HERE, "mcleanh4_floor_%s.npz.tmp.npz" % gname)
        np.savez(tmp, **arr)
        os.replace(tmp, os.path.join(HERE, "mcleanh4_floor_%s.npz" % gname))
        say("   npz written: chain/mcleanh4_floor_%s.npz (keys xg, xg_nx4800, gam, glo/ghi_d<d>_m<k>[_nx4800], "
            "siglo/sighi_d<d>; G_{Q_3} is glo_d<d>_m3)" % gname)
    say("")
    say("RULERS THAT RAN: R0 (bit identity vs 3 original npz, %d tables), R3 (identity at x_0, both gammas).  "
        "ABSENT: an independent-kind enclosure of G_Q away from x_0 (subm1_qmcert's R1/R4/R5 ran on the "
        "same code path at gamma_f; the gamma_dec tables differ from those ONLY in the node set)." % ncmp)
    say("SCOPE: gammas {gamma_f, gamma_dec}; G_Q pairs %s at nx 1200; G_Q3 at d in %s; (6,5) at nx 4800; "
        "sigma at d in %s; nothing else." % (QPAIRS, Q3DS, Q3DS))
    say("# TERMINAL RECORD: done")
    out.close()


if __name__ == "__main__":
    main()
