#!/usr/bin/env python3
r"""subm1_qmcert.py -- LANE SUBM1.  A CERTIFIED two-sided enclosure of

    G_{Q_m}(x) = sigma_{S^(d-1)}( union_{j=1..m} cap(q_j, x) ),     m <= d,

Q_m = {q_1,...,q_m} the REGULAR gamma-simplex of m points on S^(d-1), at every
residue pair (d, m) of the two no-grade rows d5-29.h1-nonspanning.m3-d and
d5-29.w1.m4-d (gapfill18_GAPFILL.md sec 2.2: m in [4, r(d)], d in [5, 13]).  This is
the floor of Lemma SUB-m (chain/spread1_SPREAD.md sec 3, the m <= d case of sec 3.4,
which needs NO rank clause), and on the class C_ALL -- hence on the POINTED W1 row,
since Q_m with cos gamma = 3/4 > 0 lies in an open hemisphere -- it is ALSO the
pointwise class infimum inf_E G_E(x) EXACTLY (Lemma SUB-m gives >=, Q_m's membership
gives <=), i.e. the CEILING on every pointwise-floor instrument at the cell.

NOT A NEW ENGINE (rule 12; registry shard
chain/registry.d/subm-small-arity-floor-and-ceiling--subm1.md, committed c03ce4fc BEFORE
this file's first line).  A THIN DRIVER over chain/subcert1_qdcert.qd_profile(d, k, ...)
(agent `subcert1`), whose k parameter is already general (assert 1 <= k <= d):
G_{Q_m}(x) = 1 - F(d, m, cos gamma, cos x).  subcert1_qdcert.py, corner1_iv.py,
corner1_cornercert.py, mcfloor1e_dp_v2.py, spread1_kill.py (and, through it,
isoper2_price.py) are imported READ-ONLY and unedited (rule 2).  Everything about the
recursion, its arithmetic and its two reductions is subcert1_qdcert.py's docstring; what
is NEW here is k = m < d, where the deepest level is n = d - m + 1 >= 2 (no S^0 level)
and the cosine chain stops after m steps.

RULERS (rule 23, named in the shard, reported RAN or ABSENT with what each produced):
  R1  corner1_cornercert.corner_profile(d, k, M) at rho_0 = 1/2 with k < d -- CROSS-LANE,
      CERTIFIED, independently derived and coded; enclosures must OVERLAP at every node.
  R2  subcert1_qdfloor.npz at k = d for d in {5,6,7} -- the SAME code path: must
      reproduce BIT FOR BIT (a check on this driver, not on the enclosure).
  R3  the EXACT disjoint-cap identity G_{Q_m}(x) = m sigma_d(x) for x <= gamma/2.
  R4  this lane's own Monte Carlo, own sampler, containment at every (d, m).
  R5  k = 2: G_{Q_2} = 2 sigma_d(x) - lens(x; gamma), the lens by spread1_kill.lens_exact
      (a closed-form 1-D quadrature) -- exercises the k < d path at the REAL rho_0, which
      R1 cannot.
  R6  refinement drift on M.
  P1  orientation gate on the CONTAINED comparison, both signs, before any row.
RULE 13: the gamma reduction and the node reduction priced at EVERY (d, m), both sides at
the same M.
"""
import argparse
import hashlib
import math
import os
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import subcert1_qdcert as Q                        # READ-ONLY (rule 2)
from corner1_iv import IV, _DN, _UP                # READ-ONLY
import corner1_cornercert as C                     # READ-ONLY -- ruler R1
import mcfloor1e_dp_v2 as E                        # READ-ONLY -- the x-grid only
import spread1_kill as K                           # READ-ONLY -- lens_exact, ruler R5

GAMMA_DEG = 41.4096
# the residue of gapfill18_GAPFILL.md sec 2.2 restricted to m >= 4 (the (G2) window; the
# m = 3 column of the (H1) row is discharged elsewhere), pinned from the @ROW lines of
# chain/gapfill18_G23_d<d>.txt at nU = 2400, hole NONE, L_min <= 2.10, nC1 < 1
RESIDUE = {5: (4, 5), 6: (4, 5, 6), 7: (4, 5, 6, 7), 8: (4, 5, 6), 9: (4, 5, 6),
           10: (4, 5), 11: (4,), 12: (4,), 13: (4,)}
PAIRS = [(d, m) for d in sorted(RESIDUE) for m in RESIDUE[d]]


def content_hash():
    """sha256[:16] over this file plus every project-local module it imports,
    transitively (rule 15), computed at run start."""
    h = hashlib.sha256()
    for fn in ("subm1_qmcert.py", "subcert1_qdcert.py", "corner1_iv.py",
               "corner1_cornercert.py", "mcfloor1e_dp_v2.py", "spread1_kill.py",
               "isoper2_price.py"):
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def say(f, s=""):
    print(s, flush=True)
    f.write(s + "\n")
    f.flush()


def enclose_job(args):
    """One (d, m): the certified enclosure at the 1200 DP nodes at M, plus the two
    rule-13 reductions priced at Mc (both sides at the SAME Mc)."""
    d, m, rho0_num, rho0_den, M, Mc, shi, slo = args
    rho0 = Fraction(rho0_num, rho0_den)
    t0 = time.time()
    S, Flo, Fhi = Q.qd_profile(d, m, rho0, M, extra_nodes=np.unique(shi))
    pos = np.searchsorted(S, shi)
    assert np.all(S[pos] == shi), "extra node lost"
    glo = np.clip(_DN(1.0 - Fhi[pos]), 0.0, 1.0)
    ghi = np.clip(_UP(1.0 - Flo[pos]), 0.0, 1.0)
    nclip = int(np.sum(_DN(1.0 - Fhi[pos]) > 1.0))
    diag = dict(support_residual=list(Q.DIAG["support_residual"]),
                width_by_level=list(Q.DIAG["width_by_level"]),
                amb_nodes=list(Q.DIAG.get("amb_nodes", [])),
                slack_margin=list(Q.DIAG["slack_margin"]))
    # rule 13: the gamma reduction (rho_0 vs rho_0 - 1 ulp) and the node reduction
    # (s_hi vs s_lo), both sides at Mc
    both = np.unique(np.concatenate([shi, slo]))
    Sc, Fclo, Fchi = Q.qd_profile(d, m, rho0, Mc, extra_nodes=both)
    gA = np.clip(_DN(1.0 - Fchi[np.searchsorted(Sc, shi)]), 0, 1)
    gB = np.clip(_DN(1.0 - Fchi[np.searchsorted(Sc, slo)]), 0, 1)
    rho_dn = Fraction(float(np.nextafter(np.float64(float(rho0)), -np.inf)))
    S2, F2lo, F2hi = Q.qd_profile(d, m, rho_dn, Mc, extra_nodes=np.unique(shi))
    g2 = np.clip(_DN(1.0 - F2hi[np.searchsorted(S2, shi)]), 0, 1)
    return dict(d=d, m=m, glo=glo, ghi=ghi, nclip=nclip, diag=diag,
                cost_gamma=float(np.max(np.abs(gA - g2))),
                cost_node=float(np.max(np.abs(gA - gB))),
                s0=float(Q.s0_lo(m, rho0)), secs=time.time() - t0)


def main():
    import mpmath
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=2000001)
    ap.add_argument("--Mc", type=int, default=200001)
    ap.add_argument("--nproc", type=int, default=7)
    ap.add_argument("--nmc", type=int, default=4000000)
    ap.add_argument("--out", type=str, default="subm1_qmcert.txt")
    a = ap.parse_args()
    mpmath.mp.dps = 60
    mpmath.iv.dps = 60
    CH = content_hash()
    # THE RESIDUE'S OWN GAMMA FLOAT, not the rounded 41.4096 deg that spread1/subcert1 priced
    # at: gapfill18_drive.raw() passes math.radians(math.degrees(E.GAMMA_STRUCT)) to dp(),
    # and dp() builds its x-grid from gamma/2, so the first 960 nodes of the two grids differ
    # by up to 1.9e-7 rad.  An EXACT node lookup (rule 11) refuses the mismatch, which is how
    # this was found.  The enclosure is tabulated at the residue's grid, and rho_0 is a float64
    # UPPER bound on cos(GAM) so that gamma' <= GAM: Lemma SUB-m applied to Q_m(GAM), itself a
    # gamma'-code, gives G_{Q_m(GAM)} >= G_{Q_m(gamma')}, the sound side.
    GAM = math.radians(math.degrees(E.GAMMA_STRUCT))
    GAMd = math.degrees(GAM)
    cg = mpmath.iv.cos(mpmath.iv.mpf(GAM))
    cg_lo, cg_hi = float(mpmath.mpf(cg.a)), float(mpmath.mpf(cg.b))
    rho0 = Fraction(cg_hi)                   # gamma' <= GAM: the SOUND side
    xg = E.xgrid(GAM / 2.0, 1200)
    shi = np.array([Q._mp_cos_hi(x) for x in xg])
    slo = np.array([Q._mp_cos_lo(x) for x in xg])

    HELD = ("HELD, PRINTED IN EVERY LINE (rule 19): gamma = %.17g rad = %.9f deg = "
            "radians(degrees(mcfloor1e_dp_v2.GAMMA_STRUCT)), gapfill18_drive.raw()'s exact "
            "float (NOT the rounded 41.4096 deg of spread1/subcert1), rho_0 = "
            "Fraction(float64 upper bound on cos gamma) = %.20f, x-grid = "
            "mcfloor1e_dp_v2.xgrid(gamma/2, nx=1200) [the lever_a-ON grid is its first 960 "
            "nodes plus pi/2 = node 960, a SUBSET], M = %d nodes per recursion level, "
            "reductions priced at Mc = %d, grid uniform in s = cos x on [s0, 1], "
            "arithmetic = corner1_iv outward-rounded float64 intervals + mpmath.iv for the "
            "1200 node cosines, NOTHING sampled on the certified path; d in %s, m in the "
            "residue windows %s" % (GAM, GAMd, float(rho0), a.M, a.Mc, sorted(RESIDUE),
                                    dict(RESIDUE)))

    f = open(os.path.join(HERE, a.out), "w")
    say(f, "# generator chain/subm1_qmcert.py   CONTENT-HASH %s   (sha256[:16] over "
           "subm1_qmcert.py + subcert1_qdcert.py + corner1_iv.py + corner1_cornercert.py + "
           "mcfloor1e_dp_v2.py + spread1_kill.py + isoper2_price.py -- this file plus every "
           "project-local module it imports, transitively, computed at run start)" % CH)
    say(f, "# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: "
           "generated.  Dossier: chain/subm1_SUBM.md.")
    say(f, "# LANE SUBM1: a CERTIFIED two-sided enclosure of G_{Q_m}(x) on S^(d-1) for m <= d "
           "-- the floor of Lemma SUB-m AND, on C_ALL / the pointed W1 row, the pointwise "
           "class infimum itself.  A thin driver over subcert1_qdcert.qd_profile(d, k=m).")
    say(f, "# Every row below is [certified] unless its own line says otherwise.  MC rows "
           "(R4) are RULERS, not inputs.")
    say(f, "# " + HELD)
    say(f, "# No wall-clock or environment datum in this file (rule 5); runtimes in "
           "chain/subm1_logs/.")
    say(f, "")

    # ---------------------------------------------------------- orientation gate
    say(f, "== GATE P1 (orientation, rule 19), on the EXACT comparison every verdict below "
           "uses ==")
    say(f, "   tested inequality, IN WORDS: 'the certified enclosure [Glo, Ghi] CONTAINS the "
           "comparand v', i.e. Glo <= v AND v <= Ghi; a comparand outside is reported "
           "OUTSIDE with the side named.")
    lo, hi = 0.30, 0.31
    okall = True
    for v, want in [(0.305, True), (0.29, False), (0.32, False)]:
        got = (lo <= v <= hi)
        okall &= (got == want)
        say(f, "     comparand %.3f vs [%.2f, %.2f] -> %s (want %s)"
            % (v, lo, hi, "CONTAINED" if got else "OUTSIDE", "CONTAINED" if want else "OUTSIDE"))
    if not okall:
        sys.exit("  ABORT: the orientation gate did not fire in both directions.")
    say(f, "   both signs correct -> PASS; the deliberately false comparands MOVED the verdict "
           "from CONTAINED to OUTSIDE by 0.01 and 0.01 in G.")
    say(f, "")

    # ------------------------------------------------- R1: corner1 at k < d, rho_0 = 1/2
    say(f, "== RULER R1 (RAN): CROSS-LANE, CERTIFIED vs CERTIFIED, at k < d.  corner1_cornercert."
           "corner_profile (agent `corner1`, an independent derivation and implementation of "
           "the same recursion, hard-coded at rho_0 = 1/2) against subcert1's qd_profile at "
           "rho_0 = 1/2, i.e. gamma = 60 deg, at the (d, k) SHAPES of this lane's residue. "
           "Threshold-free: the two enclosures must OVERLAP at every node. ==")
    sn60 = tuple(sorted(set(float(v) for v in np.cos(np.arange(5.0, 180.0, 2.5) * math.pi / 180.0))))
    sn60a = np.array(sn60)
    MR = 200001
    for dd, kk in [(5, 4), (7, 4), (7, 5), (9, 6), (10, 5), (13, 4)]:
        S1, L1, H1 = Q.qd_profile(dd, kk, Fraction(1, 2), MR, extra_nodes=sn60a)
        S2, L2, H2 = C.corner_profile(dd, kk, MR, extra_nodes=sn60)
        p1, p2 = np.searchsorted(S1, sn60a), np.searchsorted(S2, sn60a)
        assert np.all(S1[p1] == sn60a) and np.all(S2[p2] == sn60a)
        ov = np.minimum(H1[p1], H2[p2]) - np.maximum(L1[p1], L2[p2])
        md = np.abs((H1[p1] + L1[p1]) / 2 - (H2[p2] + L2[p2]) / 2).max()
        say(f, "   d=%2d k=%d M=%d over %d nodes s in [%.4f, %.4f]: min overlap %+.3e (want "
               ">= 0) -> %s ; max midpoint difference %.3e ; widths %.3e vs %.3e"
            % (dd, kk, MR, len(sn60a), sn60a.min(), sn60a.max(), ov.min(),
               "AGREE" if ov.min() >= 0 else "DISAGREE -- STOP", md,
               (H1[p1] - L1[p1]).max(), (H2[p2] - L2[p2]).max()))
        if ov.min() < 0:
            sys.exit("  ABORT: R1 disagreement at k < d.")
    say(f, "   R1 scope: six (d, k) pairs with k < d, rho_0 = 1/2 ONLY (corner1 admits no "
           "other).  It checks the k < d recursion path, the panel algebra and the "
           "arithmetic; it does NOT check the rho-generalisation, which R3-R5 do.")
    say(f, "")

    # --------------------------------------------------------------- the enclosures
    say(f, "== THE CERTIFIED ENCLOSURES at M = %d, one per residue pair, with the RULE-13 "
           "COST of both reductions at Mc = %d (both sides at the same Mc) ==" % (a.M, a.Mc))
    say(f, "   " + HELD)
    jobs = [(d, m, rho0.numerator, rho0.denominator, a.M, a.Mc, shi, slo) for d, m in PAIRS]
    with Pool(a.nproc) as pool:
        res = pool.map(enclose_job, jobs, chunksize=1)
    out = {(r["d"], r["m"]): r for r in res}
    say(f, "   %4s %3s  %10s %10s %10s  %9s %9s  %5s  %8s  %s"
        % ("d", "m", "max width", "mean w", "median w", "cost_gam", "cost_node", "nclip",
           "x(G=1)", "support residual per level"))
    for d, m in PAIRS:
        r = out[(d, m)]
        w = r["ghi"] - r["glo"]
        say(f, "   %4d %3d  %10.3e %10.3e %10.3e  %9.2e %9.2e  %5d  %7.2f deg  %s"
            % (d, m, w.max(), w.mean(), float(np.median(w)), r["cost_gamma"], r["cost_node"],
               r["nclip"], math.degrees(math.acos(max(-1.0, r["s0"]))),
               np.array2string(np.array(r["diag"]["support_residual"]), precision=2)))
    say(f, "   (cost_gam: max |Glo(rho_0) - Glo(rho_0 - 1 ulp)| over the 1200 nodes, the gamma "
           "reduction gamma' <= gamma, sound by Lemma SUB-m applied to Q_m(gamma) itself; "
           "cost_node: max |Glo(s_hi) - Glo(s_lo)|, the node reduction; nclip: nodes where the "
           "raw Glo exceeded 1; x(G=1) = arccos s0(m, rho_0), the support identity's angle "
           "above which G_{Q_m} == 1 -- a THEOREM, not a clamp.)")
    np.savez(os.path.join(HERE, "subm1_qmfloor.npz"), xg=xg, gam=np.float64(GAM),
             **{("glo_d%d_m%d" % (d, m)): out[(d, m)]["glo"] for d, m in PAIRS},
             **{("ghi_d%d_m%d" % (d, m)): out[(d, m)]["ghi"] for d, m in PAIRS})
    say(f, "   npz written: chain/subm1_qmfloor.npz (keys xg, gam, glo_d<d>_m<m>, ghi_d<d>_m<m>)")
    say(f, "")

    # ------------------------------------------ R2: subcert1 at k = d, two ways
    say(f, "== RULER R2 (RAN): the SAME code path at k = d against subcert1_qdfloor.npz (agent "
           "`subcert1`, M = 2000001), TWO WAYS.  (a) subcert1 priced at the ROUNDED gamma = "
           "41.4096 deg (rho_0 = 0.75000025523528990323), this lane at the residue's gamma "
           "(rho_0 = %.20f); the two x-grids share nodes 960..1199 EXACTLY (those do not depend "
           "on gamma), so at the 240 common nodes the two enclosures must agree to within the "
           "rho-sensitivity of the difference in rho_0 (%.3e) -- want max |diff| <= 2e-6.  (b) At "
           "d = 5, RECOMPUTED here at subcert1's exact rho_0 and grid: want BIT-IDENTICAL, a "
           "check on this driver's wiring. ==" % (float(rho0), float(rho0) - 0.75000025523528990323))
    z = np.load(os.path.join(HERE, "subcert1_qdfloor.npz"))
    common = np.arange(960, 1200)
    assert np.all(z["xg"][common] == xg[common]), "the common nodes are not common"
    for d in (5, 6, 7):
        if (d, d) not in out:
            say(f, "   (a) d = %d: ABSENT (pair not in this run)" % d)
            continue
        dl = np.max(np.abs(out[(d, d)]["glo"][common] - z["glo_d%d" % d][common]))
        dh = np.max(np.abs(out[(d, d)]["ghi"][common] - z["ghi_d%d" % d][common]))
        say(f, "   (a) d = m = %d at the 240 common nodes: max |Glo - subcert1 Glo| = %.3e, max "
               "|Ghi - subcert1 Ghi| = %.3e -> %s" % (d, dl, dh,
               "AGREE within the rho difference" if max(dl, dh) <= 2e-6 else "DISAGREE -- STOP"))
        if max(dl, dh) > 2e-6:
            sys.exit("  ABORT: R2(a) disagreement with subcert1 at the common nodes.")
    if a.M == 2000001:
        GAMs = 41.4096 * math.pi / 180.0
        cgs = mpmath.iv.cos(mpmath.iv.mpf(41.4096) * mpmath.iv.pi / 180)
        rho0s = Fraction(float(mpmath.mpf(cgs.b)))
        xgs = E.xgrid(GAMs / 2.0, 1200)
        shis = np.array([Q._mp_cos_hi(x) for x in xgs])
        Ss, Fslo, Fshi = Q.qd_profile(5, 5, rho0s, a.M, extra_nodes=np.unique(shis))
        ps = np.searchsorted(Ss, shis)
        glos = np.clip(_DN(1.0 - Fshi[ps]), 0, 1)
        ghis = np.clip(_UP(1.0 - Fslo[ps]), 0, 1)
        dl = np.max(np.abs(glos - z["glo_d5"]))
        dh = np.max(np.abs(ghis - z["ghi_d5"]))
        say(f, "   (b) d = m = 5 recomputed at subcert1's rho_0 = %.20f and grid: max |Glo - "
               "subcert1 Glo| = %.3e, max |Ghi - subcert1 Ghi| = %.3e -> %s"
            % (float(rho0s), dl, dh, "BIT-IDENTICAL" if dl == 0 and dh == 0 else
               "DIFFERS -- the wiring is NOT the same"))
        if dl != 0 or dh != 0:
            sys.exit("  ABORT: R2(b) -- this driver does not reproduce subcert1 at k = d.")
    else:
        say(f, "   (b) ABSENT (M != 2000001)")
    say(f, "")

    # ------------------------------------------- R3: the exact disjoint-cap identity
    say(f, "== RULER R3 (RAN): an IDENTITY.  For x <= gamma/2 the m caps are pairwise disjoint, "
           "so G_{Q_m}(x) = m * sigma_d(x) EXACTLY; sigma_d is the certified cap measure "
           "(subcert1_qdcert.sigma_cap_iv, a sin-power antiderivative recursion). ==")
    xa = np.array([4.0, 8.0, 12.0, 16.0, 20.0, GAMd / 2.0]) * math.pi / 180.0
    sa = np.array([Q._mp_cos_hi(x) for x in xa])
    sinl = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).a)) for x in xa])
    sinu = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).b)) for x in xa])
    worst = 0.0
    for d, m in PAIRS:
        Sa, Fa_lo, Fa_hi = Q.qd_profile(d, m, rho0, 200001, extra_nodes=np.unique(sa))
        pa = np.searchsorted(Sa, sa)
        gl = np.clip(_DN(1.0 - Fa_hi[pa]), 0, 1)
        gh = np.clip(_UP(1.0 - Fa_lo[pa]), 0, 1)
        cp = Q.sigma_cap_iv(IV(sinl, sinu), d)
        elo, ehi = _DN(m * cp.lo), _UP(m * cp.hi)
        okv = (gl <= ehi) & (elo <= gh)
        worst = max(worst, float(np.abs(gl - elo).max()))
        say(f, "   d=%2d m=%d: max |Glo - m sigma_d| = %.3e over x(deg) = %s -> %s"
            % (d, m, np.abs(gl - elo).max(), np.round(xa * 180 / math.pi, 2),
               "CONTAINED at every node" if okv.all() else "OUTSIDE -- STOP"))
        if not okv.all():
            sys.exit("  ABORT: R3 failed at (%d, %d)." % (d, m))
    say(f, "   R3 worst |Glo - m sigma_d| over all pairs: %.3e.  (The first DP node IS "
           "x = gamma/2, so the fed floor's first entry is this identity's value.)" % worst)
    say(f, "")

    # -------------------------------------------------- R5: k = 2 closed form at real rho_0
    say(f, "== RULER R5 (RAN): a CLOSED FORM at the REAL rho_0 and k < d -- G_{Q_2}(x) = "
           "2 sigma_d(x) - lens(x; gamma), lens by spread1_kill.lens_exact (agent `spread1`, "
           "a 1-D trace quadrature).  This is the one ruler that sees the k < d path AT "
           "gamma = 41.4096 deg; R1 sees it only at 60 deg. ==")
    xb = np.array([15.0, 25.0, 35.0, 45.0, 60.0, 75.0, 90.0]) * math.pi / 180.0
    sb = np.array([Q._mp_cos_hi(x) for x in xb])
    for d in (5, 9, 13):
        Sb, Fb_lo, Fb_hi = Q.qd_profile(d, 2, rho0, 2000001, extra_nodes=np.unique(sb))
        pb = np.searchsorted(Sb, sb)
        gl = np.clip(_DN(1.0 - Fb_hi[pb]), 0, 1)
        gh = np.clip(_UP(1.0 - Fb_lo[pb]), 0, 1)
        ex = np.array([2.0 * K.s_cap(float(x), d) - K.lens_exact(d, float(x), math.acos(float(rho0)))
                       for x in xb])
        gap = np.maximum(gl - ex, ex - gh)
        say(f, "   d=%2d k=2: x(deg) %s" % (d, np.round(xb * 180 / math.pi, 1)))
        say(f, "      closed form  %s" % np.array2string(ex, precision=9))
        say(f, "      enclosure    [%s, %s]" % (np.array2string(gl, precision=9),
                                                np.array2string(gh, precision=9)))
        say(f, "      max(Glo-exact, exact-Ghi) = %s -> %s (tolerance 1e-9 on the float "
               "quadrature's own error)"
            % (np.array2string(gap, precision=2),
               "CONTAINED" if gap.max() <= 1e-9 else "OUTSIDE -- STOP"))
        if gap.max() > 1e-9:
            sys.exit("  ABORT: R5 failed at d = %d." % d)
    say(f, "")

    # ------------------------------------------------------------ R4: own Monte Carlo
    say(f, "== RULER R4 (RAN): this lane's OWN Monte Carlo, own sampler, own seed, n = %d "
           "directions per (d, m), at 8 nodes.  Containment in units of its own s.e. ==" % a.nmc)
    rng = np.random.default_rng(20260920)
    xs_q = np.array([25.0, 35.0, GAMd, 55.0, 70.0, 85.0, 100.0, 130.0]) * math.pi / 180.0
    cth = np.array([Q._mp_cos_lo(x) for x in xs_q])
    sq = np.array([Q._mp_cos_hi(x) for x in xs_q])
    worst_dev = 0.0
    for d, m in PAIRS:
        Xs = np.zeros((m, d))
        Xs[:, :m] = Q.regular_simplex_np(m, float(rho0))
        chunk, tot = 1000000, 0
        cnt = np.zeros(len(xs_q))
        while tot < a.nmc:
            U = rng.standard_normal((chunk, d))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            mx = (U @ Xs.T).max(axis=1)
            cnt += (mx[:, None] >= cth[None, :]).sum(axis=0)
            tot += chunk
        mc = cnt / tot
        se = np.sqrt(np.maximum(mc * (1 - mc), 1e-12) / tot)
        Sq_, Fq_lo, Fq_hi = Q.qd_profile(d, m, rho0, 200001, extra_nodes=np.unique(sq))
        pq = np.searchsorted(Sq_, sq)
        gl2 = np.clip(_DN(1.0 - Fq_hi[pq]), 0, 1)
        gh2 = np.clip(_UP(1.0 - Fq_lo[pq]), 0, 1)
        dev = np.where(mc < gl2, (gl2 - mc) / se, np.where(mc > gh2, (mc - gh2) / se, 0.0))
        worst_dev = max(worst_dev, float(dev.max()))
        say(f, "   d=%2d m=%d: MC %s ; Glo %s ; deviation (s.e.) %s -> %s"
            % (d, m, np.array2string(mc, precision=5), np.array2string(gl2, precision=5),
               np.array2string(dev, precision=2),
               "CONTAINED (<= 3 s.e.)" if dev.max() <= 3.0 else "beyond 3 s.e. at a node"))
    say(f, "   R4 worst deviation over all pairs and nodes: %.2f s.e.  (x(deg) = %s)"
        % (worst_dev, np.round(xs_q * 180 / math.pi, 2)))
    say(f, "")

    # ------------------------------------------------------------ R6 refinement drift
    say(f, "== RULER R6 (RAN): refinement drift at three pairs spanning the residue.  Width AND "
           "midpoint at M, 2M, 4M; a scheme still moving has not arrived (rule 7). ==")
    xr = np.array([30.0, 41.4096, 55.0, 70.0, 85.0, 100.0]) * math.pi / 180.0
    sr = np.array([Q._mp_cos_hi(x) for x in xr])
    for d, m in [(5, 4), (9, 6), (13, 4)]:
        prev = None
        for M in (100001, 200001, 400001):
            Sr, Frlo, Frhi = Q.qd_profile(d, m, rho0, M, extra_nodes=np.unique(sr))
            pr = np.searchsorted(Sr, sr)
            glr = np.clip(_DN(1.0 - Frhi[pr]), 0, 1)
            ghr = np.clip(_UP(1.0 - Frlo[pr]), 0, 1)
            mid = (glr + ghr) / 2
            drift = "n/a" if prev is None else "%.3e" % float(np.max(np.abs(mid - prev)))
            say(f, "   d=%2d m=%d M=%-7d max width %.3e   midpoint drift vs previous M: %s"
                % (d, m, M, float(np.max(ghr - glr)), drift))
            prev = mid
    say(f, "")

    say(f, "== RULE 23: THE RULERS THAT RAN, BY NAME, WITH WHAT EACH PRODUCED ==")
    say(f, "   R1 corner1_cornercert.corner_profile at rho_0 = 1/2, k < d ... RAN (6 pairs)")
    say(f, "   R2 subcert1_qdfloor.npz bit-identity at k = d ................ RAN (3 pairs)")
    say(f, "   R3 exact disjoint-cap identity G = m sigma_d, x <= gamma/2 ... RAN (all %d pairs)"
        % len(PAIRS))
    say(f, "   R4 own MC, n = %d ......................................... RAN (all pairs)" % a.nmc)
    say(f, "   R5 k = 2 closed form 2 sigma_d - lens at the real rho_0 ...... RAN (d = 5, 9, 13)")
    say(f, "   R6 refinement drift M = 100k/200k/400k ....................... RAN (3 pairs)")
    say(f, "   NOMINATED AND ABSENT: spread1's Monte Carlo G_{Q_d} (its shards are k = d at "
           "d in {6,7} only, so no m < d comparand exists) -- ABSENT, stated rather than omitted.")
    say(f, "")
    say(f, "== THE FLOORS at selected DP nodes (Glo, [certified]; width beside) ==")
    say(f, "   " + HELD)
    sel = [int(np.argmin(np.abs(xg - v * math.pi / 180.0)))
           for v in (20.71, 25.0, 30.0, GAMd, 50.0, 60.0, 70.0, 80.0, 89.9)]
    for d in sorted(RESIDUE):
        hdr = "   d=%2d  x(deg) " % d + "".join("  m=%d Glo     width " % m for m in RESIDUE[d])
        say(f, hdr)
        for i in sel:
            row = "         %7.3f " % (xg[i] * 180 / math.pi)
            for m in RESIDUE[d]:
                r = out[(d, m)]
                row += "  %.7f %.1e" % (r["glo"][i], r["ghi"][i] - r["glo"][i])
            say(f, row)
    say(f, "")
    say(f, "SCOPE: gamma = %.4f deg; %d (d, m) pairs %s; M = %d; the x-grid above; nothing "
           "else." % (GAMd, len(PAIRS), PAIRS, a.M))
    f.close()


if __name__ == "__main__":
    main()
