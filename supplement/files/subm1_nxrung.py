#!/usr/bin/env python3
r"""subm1_nxrung.py -- LANE SUBM1.  The nx axis on the four BORDERLINE dead records -- (5,4) at
L_min = 2.10 (both caps) and (6,5) at 2.00 (both caps), which at nU = 19200, nx = 1200 sit
0.0028 / 0.0071 / 0.0011 / 0.0011 T below the obligation, inside the +0.007 T nx-plus-nU effect
soakstock21 measured at (5,6).  nx was HELD at 1200 by every table in this lane (the floor is
tabulated on that grid), so it is structurally unfindable from inside them (rule 19); this file
varies it from outside: G_{Q_m} re-tabulated by subcert1_qdcert.qd_profile at the nx = 2400 and
4800 grids (M = 2000001, the residue's exact gamma float), then the DP at gapfill18's call shape
with nU in {9600, 19200}.  The W1-row ceiling is this row (Glo floor, lever a OFF).
"""
import hashlib, math, os, sys, time
from fractions import Fraction
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import subcert1_qdcert as Q
from corner1_iv import _DN, _UP
import mcfloor1e_dp_v2 as E
import subm1_dprows as D

GAM = D.GAM
REC = [(5, 4, 2.10, False), (5, 4, 2.10, True), (6, 5, 2.00, False), (6, 5, 2.00, True)]
NXS = (2400, 4800)
NUS = (9600, 19200)

def content_hash():
    h = hashlib.sha256()
    for fn in ("subm1_nxrung.py", "subm1_dprows.py", "subcert1_qdcert.py", "corner1_iv.py", "mcfloor1e_dp_v2.py"):
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]

def floor_job(a):
    d, m, nx, rho_n, rho_d = a
    rho0 = Fraction(rho_n, rho_d)
    xg = E.xgrid(GAM / 2.0, nx)
    shi = np.array([Q._mp_cos_hi(x) for x in xg])
    S, Flo, Fhi = Q.qd_profile(d, m, rho0, 2000001, extra_nodes=np.unique(shi))
    pos = np.searchsorted(S, shi); assert np.all(S[pos] == shi)
    return (d, m, nx), xg, np.clip(_DN(1.0 - Fhi[pos]), 0, 1), np.clip(_UP(1.0 - Flo[pos]), 0, 1)

def dp_job(a):
    d, m, L, cap, nx, nU, xg, F = a
    ef = D.exact_floor(xg, F, "glo_%d_%d_nx%d" % (d, m, nx))
    ker = E.Kernel(d, L, cap, D.OBTUSE)
    t0 = time.time()
    r = E.dp(d, m, GAM, None, ker, E.tabof(d), mode=D.MODE, nx=nx, nU=nU, lever_a=False,
             lever_b=D.LEVER_B, fw=True, fw_nsub=D.NSUB, ext_floor=ef)
    return (d, m, L, cap, nx, nU), (r["z"] - r["slop_cert"]) / float(E.T_of(d)), time.time() - t0

def main():
    import mpmath
    mpmath.iv.dps = 60
    cg = mpmath.iv.cos(mpmath.iv.mpf(GAM)); rho0 = Fraction(float(mpmath.mpf(cg.b)))
    pairs = sorted({(d, m) for d, m, L, c in REC})
    with Pool(4) as p:
        fl = p.map(floor_job, [(d, m, nx, rho0.numerator, rho0.denominator) for d, m in pairs for nx in NXS])
    F = {k: (xg, glo, ghi) for k, xg, glo, ghi in fl}
    np.savez(os.path.join(HERE, "subm1_nxfloor.npz"), gam=np.float64(GAM),
             **{"xg_nx%d" % nx: F[(pairs[0][0], pairs[0][1], nx)][0] for nx in NXS},
             **{"glo_d%d_m%d_nx%d" % (d, m, nx): F[(d, m, nx)][1] for d, m in pairs for nx in NXS},
             **{"ghi_d%d_m%d_nx%d" % (d, m, nx): F[(d, m, nx)][2] for d, m in pairs for nx in NXS})
    jobs = [(d, m, L, cap, nx, nU, F[(d, m, nx)][0], F[(d, m, nx)][1]) for d, m, L, cap in REC for nx in NXS for nU in NUS]
    with Pool(4) as p:
        res = p.map(dp_job, jobs, chunksize=1)
    R = {k: v for k, v, s in res}
    out = open(os.path.join(HERE, "subm1_nxrung.txt"), "w")
    def say(s=""):
        print(s, flush=True); out.write(s + "\n")
    say("# generator chain/subm1_nxrung.py   CONTENT-HASH %s   (sha256[:16] over subm1_nxrung.py + subm1_dprows.py + subcert1_qdcert.py + corner1_iv.py + mcfloor1e_dp_v2.py)" % content_hash())
    say("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: generated.  Dossier: chain/subm1_SUBM.md.")
    say("# HELD: gamma = %.17g (the residue's float), hole NONE, lever b ON, lever a OFF, FW ON, fw_nsub = 64, mode cert, obtuse c = 1, floor = Glo_{Q_m} re-tabulated at each nx (M = 2000001); VARIED: nx in %s, nU in %s, the four records." % (GAM, NXS, NUS))
    say("# Tested inequality, in words: (Z*_lo - slop_cert)/T(d) >= 1 -> CLEARS; this row IS the W1-row ceiling (C_ALL's pointwise infimum is G_{Q_m}).")
    say("")
    for d, m in pairs:
        for nx in NXS:
            w = F[(d, m, nx)][2] - F[(d, m, nx)][1]
            say("   floor (d, m) = (%d, %d) at nx = %d: %d nodes, max enclosure width %.2e" % (d, m, nx, len(w), w.max()))
    say("")
    say("   %2s %2s %5s %5s | %10s %10s | %10s %10s | %s" % ("d", "m", "L", "cap", "nx2400/9600", "nx2400/19200", "nx4800/9600", "nx4800/19200", "verdict at the finest (nx, nU) run"))
    for d, m, L, cap in REC:
        v = [R[(d, m, L, cap, nx, nU)] for nx in NXS for nU in NUS]
        fin = v[-1]
        say("   %2d %2d %5.2f %5s | %10.6f %10.6f | %10.6f %10.6f | %s"
            % (d, m, L, "sqrt2" if cap else "none", *v,
               ("STILL DEAD at (nx, nU) = (4800, 19200): %.4f T short" % (1 - fin)) if fin < 1 else
               "CLEARS at (nx, nU) = (4800, 19200) -- the (1200, 2400) kill was a GRID artefact at this record"))
    say("")
    say("   For comparison, the nx = 1200 rungs at the same records (subm1_nurung.txt): read there.")
    say("SCOPE: the four records above; nx in %s; nU in %s; nothing else." % (NXS, NUS))
    out.close()

if __name__ == "__main__":
    main()
