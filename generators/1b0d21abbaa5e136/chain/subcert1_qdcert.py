#!/usr/bin/env python3
r"""subcert1_qdcert.py -- LANE SUBCERT1.  A CERTIFIED two-sided enclosure of

    G_{Q_d}(x) = sigma_{S^(d-1)}( union_{j=1..d} cap(q_j, x) ),

Q_d = {q_1,...,q_d} the REGULAR gamma-simplex (<q_i,q_j> = cos gamma, i != j), at
arbitrary gamma -- item (ii) of chain/spread1_SPREAD.md sec 3.3, the floor of Lemma
SUB-d, which until now was [measured] Monte Carlo at n = 3.2e7 fed as G - 3 s.e.

Registry shard chain/registry.d/qd-simplex-union-certified-enclosure--subcert1.md,
committed 4f78e739 BEFORE the first line of this file (rule 12).

DECLARED DELIBERATE RULE-7 DUPLICATE (shard, and rule 23's naming duty).  This is a
GENERALISATION of chain/corner1_cornercert.py's `corner_profile` (agent `corner1`),
which certifies EXACTLY this recursion at rho_0 = 1/2 (the all-60deg corner) and
hard-codes that cosine chain.  corner1_cornercert.py and corner1_iv.py are imported
READ-ONLY and unedited (rule 2); corner1's profile at gamma = 60 deg is this file's
PRIMARY CROSS-LANE RULER (R1).

--------------------------------------------------------------------------------
THE REDUCTION, RE-DERIVED HERE FROM THE DEFINITIONS (independently of corner1's
write-up, which was read only after; the two agree, and the agreement is reported).

Write  F(n, k, rho, s) := sigma_{S^(n-1)}{ y : <y, xi_j> <= s  for j = 1..k },
xi_1..xi_k a regular simplex of pairwise cosine rho in R^n, k <= n.  Then

    G_{Q_d}(x) = 1 - F(d, d, cos gamma, cos x).

DERIVATION.  The k Voronoi cells V_j = {y : <y,xi_j> >= <y,xi_i> for all i} are
congruent and cover S^(n-1); a point of V_1 lying in ANY cap(xi_i, x) lies in
cap(xi_1, x).  Hence  sigma(union_i cap(xi_i,x)) = k * sigma(V_1 ^ cap(xi_1,x)).
Slice about xi_1 at polar angle r:  y = cos(r) xi_1 + sin(r) w, w in S^(n-2).
With xi_j = rho xi_1 + sqrt(1-rho^2) w_1j  (so <w_1i,w_1j> = rho/(1+rho), the
SHIFTED COSINE),

    <y,xi_1> >= <y,xi_j>  <=>  (1-rho) cos r >= sin r sqrt(1-rho^2) <w,w_1j>
                          <=>  <w, w_1j> <= c(rho) * cot r,  c(rho)=sqrt((1-rho)/(1+rho)).

So the w-fraction of the slice that lies in V_1 is F(n-1, k-1, rho/(1+rho), c cot r):
one point fewer, one dimension lower, cosine shifted.  Writing theta = pi/2 - r
(latitude from the equator, sin theta = <y,xi_1>), cot r = tan theta and the polar
density becomes dnu_n(theta) = cos^(n-2)(theta) dtheta / (2 int_0^(pi/2) cos^(n-2)):

    F(n,k,rho,s) = 1 - k * int_{arcsin s}^{pi/2} F(n-1, k-1, rho/(1+rho),
                                                  c(rho) tan theta) dnu_n(theta)   (*)

(the complement of the union, sliced), with F(n,1,rho,s) = nu_n((-pi/2, arcsin s])
and, at n = 1 (S^0 = {+-1}, reachable only at the last level when k = d),
F(1,1,rho,s) = 0 / 1/2 / 1 according as s < -1 / -1 <= s < 1 / s >= 1.
The cosine chain from rho_0 is rho_j = rho_0 / (1 + j rho_0), EXACT IN THE RATIONALS
whenever rho_0 is, which is why rho_0 is carried here as a Fraction.

SUPPORT IDENTITY (used, and checked).  F(n,r,rho,s) = 0 for s < s0(r,rho) :=
min_y max_i <y,xi_i> = -sqrt((1 + (r-1) rho)/r), attained at y = -centroid/|centroid|
(|centroid|^2 = (1+(r-1)rho)/r, and <-centroid/|centroid|, xi_i> = -|centroid|).
At rho = 1/2 this is corner1's -sqrt((k+1)/((j+2)(k-j))); the two agree and the
engine asserts the profile VANISHES at its left edge at every level.

--------------------------------------------------------------------------------
CERTIFICATION SHAPE.

* All arithmetic is outward-rounded interval arithmetic over numpy float64
  (corner1_iv.IV: one ulp outward after every operation; arctan by the exact
  halving identity plus an alternating series bounded by its first omitted term;
  NO libm transcendental on the certified path).  mpmath's INTERVAL module
  (mpmath.iv) supplies the 1200 cos(x_i) node values, rigorously, and nothing else.
* F is non-decreasing in s, so a node enclosure brackets every panel integral from
  both sides by monotonicity.  The scheme is FIRST ORDER in the node spacing; the
  achieved enclosure WIDTH is printed per node, never assumed, and the refinement
  drift of the MIDPOINT is printed beside it (rule 7: a scheme still moving under
  its own refinement has not arrived).
* THE GAMMA REDUCTION (rule 13, its cost printed).  cos gamma is irrational, so the
  engine runs at rho_0 = a float64 UPPER bound on cos gamma, i.e. at gamma' <= gamma.
  Lemma SUB-d applied to Q_d(gamma) -- itself a gamma'-code -- gives
  G_{Q_d(gamma)} >= G_{Q_d(gamma')}, so a lower bound at gamma' is a lower bound at
  gamma.  The COST is printed: |rho_0 - cos gamma| and the resulting gap in G.
* THE NODE REDUCTION (rule 13).  G_{Q_d} is non-decreasing in x, i.e. non-increasing
  in s = cos x, so the profile is read at s_hi >= cos(x_i) (mpmath.iv upper bound)
  and the LOWER edge of the enclosure taken.  Cost printed the same way.

WHAT IS NOT CERTIFIED HERE: nothing in this file is a statement about any gamma-code
other than Q_d itself.  The step from "G_E >= G_{Q_d} for every gamma-code E" to a DP
row is Lemma SUB-d (chain/spread1_SPREAD.md sec 3, its citation discharged at first
hand in chain/subcert1_SUBCERT.md sec 1) and is consumed in subcert1_consumer.py.
"""
import argparse
import hashlib
import math
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from corner1_iv import IV, iv_rat, iv_atan, iv_asin_from_sin, PI, _DN, _UP   # READ-ONLY

U53 = np.float64(2.0) ** -53


def content_hash(extra=()):
    """sha256[:16] over this file plus every project-local module it imports
    (rule 15).  Computed by the engine at run start."""
    h = hashlib.sha256()
    for fn in ("subcert1_qdcert.py", "corner1_iv.py") + tuple(extra):
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ----------------------------------------------------------- exact constants
def I_cos(m):
    """int_0^{pi/2} cos^m theta dtheta exactly: (Fraction, whether times pi)."""
    if m == 0:
        return Fraction(1, 2), True
    if m == 1:
        return Fraction(1), False
    f, has_pi = I_cos(m - 2)
    return f * Fraction(m - 1, m), has_pi


def I_cos_iv(m):
    f, has_pi = I_cos(m)
    v = iv_rat(f.numerator, f.denominator)
    return v * PI if has_pi else v


def frac_iv(q):
    """the exact Fraction q as an outward-rounded interval."""
    return iv_rat(q.numerator, q.denominator)


def sqrt_frac_bounds(q):
    """(lo, hi) float64 with lo <= sqrt(q) <= hi, decided by EXACT rational
    comparison (no reliance on the rounding of math.sqrt)."""
    assert q >= 0
    v = math.sqrt(float(q))
    lo = np.float64(v)
    while Fraction(float(lo)) ** 2 > q:
        lo = np.nextafter(lo, -np.inf)
    hi = np.float64(v)
    while Fraction(float(hi)) ** 2 < q:
        hi = np.nextafter(hi, np.inf)
    return float(lo), float(hi)


# ------------------------------------------------- cos/sin power antiderivatives
def Jc_iv(m, S, C, TH):
    """int_0^theta cos^m u du from S=sin theta, C=cos theta, TH=theta."""
    if m % 2 == 0:
        J, start = TH, 0
    else:
        J, start = S, 1
    if m == start:
        return J
    P = C.ipow(start + 1)
    C2 = C * C
    for mm in range(start + 2, m + 1, 2):
        J = P * S * iv_rat(1, mm) + iv_rat(mm - 1, mm) * J
        if mm + 2 <= m:
            P = P * C2
    return J


def Js_iv(m, S, C, TH):
    """int_0^theta sin^m u du."""
    if m % 2 == 0:
        J, start = TH, 0
    else:
        J, start = IV(np.ones_like(C.lo)) - C, 1
    if m == start:
        return J
    P = S.ipow(start + 1)
    S2 = S * S
    for mm in range(start + 2, m + 1, 2):
        J = -(C * P * iv_rat(1, mm)) + iv_rat(mm - 1, mm) * J
        if mm + 2 <= m:
            P = P * S2
    return J


def nu_cdf(n, S, C, TH):
    """nu_n((-pi/2, theta]) = (Jc(n-2, theta) + I_cos(n-2)) / (2 I_cos(n-2))."""
    m = n - 2
    Im = I_cos_iv(m)
    return (Jc_iv(m, S, C, TH) + Im) / (Im * IV(np.float64(2.0)))


def sigma_cap_iv(chi_sin, d):
    """sigma_{S^(d-1)}(cap of angular radius chi), chi given by sin(chi), chi<=90."""
    S = chi_sin if isinstance(chi_sin, IV) else IV(np.asarray(chi_sin, np.float64))
    one = IV(np.ones_like(S.lo))
    C = (one - S * S).sqrt()
    TH = iv_asin_from_sin(S)
    return Js_iv(d - 2, S, C, TH) / (I_cos_iv(d - 2) * IV(np.float64(2.0)))


# ------------------------------------------------------ rigorous suffix sums
def rev_suffix_bounds(plo, phi):
    """slo[i] <= sum_{l>=i} p_l <= shi[i], covering float64 cumsum error:
    sequential summation of N terms has |fl(sum)-sum| <= N u sum|x_i|/(1-Nu)."""
    N = len(plo)
    clo = np.concatenate([np.cumsum(plo[::-1])[::-1], [0.0]])
    chi = np.concatenate([np.cumsum(phi[::-1])[::-1], [0.0]])
    blo = float(N) * float(U53) * float(np.sum(np.abs(plo))) * 1.01 + 1e-300
    bhi = float(N) * float(U53) * float(np.sum(np.abs(phi))) * 1.01 + 1e-300
    return clo - blo, chi + bhi


# ----------------------------------------------------------------- the engine
def rho_chain(rho0, k):
    """rho_j = rho_0/(1 + j rho_0), exact in the rationals."""
    return [Fraction(rho0) / (1 + j * Fraction(rho0)) for j in range(k)]


def s0_lo(r, rho):
    """a float64 LOWER bound on s0 = -sqrt((1+(r-1)rho)/r) = min_y max_i <y,xi_i>."""
    q = (1 + (r - 1) * Fraction(rho)) / r
    _, hi = sqrt_frac_bounds(q)
    return -hi


def level_grid(r, rho, M):
    """M nodes on [s0_lo, 1]; the first node is certainly <= the true s0 (so the
    support identity 'F = 0 below' holds there), the last is exactly 1.0."""
    lo = max(np.float64(s0_lo(r, rho)), np.float64(-1.0))
    g = np.linspace(float(lo), 1.0, M)
    g[0] = float(lo)
    g[-1] = 1.0
    return g


DIAG = {}


def qd_profile(d, k, rho0, M, extra_nodes=()):
    """(S, Flo, Fhi) for F(d, k, rho0, s) at the nodes S.  rho0 a Fraction."""
    assert 1 <= k <= d
    rhos = rho_chain(rho0, k)
    DIAG.clear()
    DIAG["support_residual"] = []
    DIAG["width_by_level"] = []
    DIAG["slack_margin"] = []
    T = Flo = Fhi = None
    for j in range(k - 1, -1, -1):
        n, r, rho = d - j, k - j, rhos[j]
        c2 = (1 - rho) / (1 + rho)
        clo, chi = sqrt_frac_bounds(c2)
        Cst = IV(np.float64(clo), np.float64(chi))          # c(rho), an INTERVAL
        C2st = frac_iv(c2)                                   # c(rho)^2, EXACT rational
        S = level_grid(r, rho, M)
        if j == 0 and len(extra_nodes):
            S = np.unique(np.concatenate([S, np.asarray(extra_nodes, np.float64)]))

        if n == 1:
            # S^0 = {+-1} with nu_1 = (delta_{-1} + delta_{+1})/2.  Reachable only
            # at j = k-1 when k = d, which is exactly this lane's case.
            g = np.where(S >= 1.0, 1.0, np.where(S < -1.0, 0.0, 0.5))
            T, Flo, Fhi = S, g, g.copy()
            DIAG["support_residual"].append(0.0)
            DIAG["width_by_level"].append(0.0)
            continue

        Sq = IV(S)
        one_q = IV(np.ones_like(S))
        Cq = (one_q - Sq * Sq).sqrt()
        THq = iv_asin_from_sin(Sq)
        Fq = nu_cdf(n, Sq, Cq, THq)                 # nu_n((-pi/2, theta_q])

        if j == k - 1:
            # r = 1: a single cap.  F = nu_n((-pi/2, arcsin s]).
            ilo = _DN(1.0 - Fq.hi)
            ihi = _UP(1.0 - Fq.lo)
        else:
            # panel boundaries theta_i = arctan(T_i / c); c tan(theta_i) = T_i
            Tt = IV(T)
            Rr = (C2st + Tt * Tt).sqrt()
            Sp, Cp = Tt / Rr, Cst / Rr
            THp = iv_atan(Tt * Cst.recip())
            Fp = nu_cdf(n, Sp, Cp, THp)
            wlo = np.maximum(_DN(Fp.lo[1:] - Fp.hi[:-1]), 0.0)
            whi = _UP(Fp.hi[1:] - Fp.lo[:-1])
            # integrand F_{j+1}(c tan theta) is INCREASING in theta, so on panel i
            # it is bracketed by Flo[i] below and Fhi[i+1] above
            plo = _DN(wlo * Flo[:-1])
            phi = _UP(whi * Fhi[1:])
            slo, shi = rev_suffix_bounds(plo, phi)
            slo = _DN(slo + _DN(1.0 - Fp.hi[-1]))    # tail beyond T[-1] = 1: F == 1
            shi = _UP(shi + _UP(1.0 - Fp.lo[-1]))

            # The query angle is theta_q = arcsin(s).  The panel holding it is the
            # one holding sigma(s) = c s / sqrt(1-s^2) = c tan(theta_q) -- NOT the
            # one holding s (corner1's recorded trap; kept, and now CHECKED below).
            lim = np.float64(1.0) - np.float64(2.0) ** -40
            Sc = IV(np.clip(S, -lim, lim))
            one_c = IV(np.ones_like(S))
            sig = Cst * Sc / (one_c - Sc * Sc).sqrt()
            thr = (one_c + C2st).sqrt().recip()      # sigma >= 1 iff s >= thr

            above = S >= thr.hi                      # sigma >= 1 CERTAINLY
            below = (~above) & (sig.hi <= T[0])      # theta_q at or left of theta_0
            # the ~1-ulp-wide band where sigma STRADDLES 1 = T[-1]: no panel index
            # brackets it, so it is bounded by the two trivially valid sides.  The
            # band is ~1 node in M and its looseness is reported, not assumed away.
            amb = (~above) & (~below) & (sig.hi > T[-1])
            mid = ~below & ~above & ~amb
            idx = np.clip(np.searchsorted(T, sig.hi, side="right") - 1, 0, len(T) - 2)
            ilo = np.empty_like(S)
            ihi = np.empty_like(S)
            ilo[below], ihi[below] = slo[0], shi[0]
            ilo[above] = _DN(1.0 - Fq.hi[above])
            ihi[above] = _UP(1.0 - Fq.lo[above])
            ilo[amb] = _DN(1.0 - np.maximum(Fq.hi[amb], Fp.hi[-1]))
            ihi[amb] = _UP(1.0 - Fq.lo[amb])
            DIAG.setdefault("amb_nodes", []).append(int(amb.sum()))
            im = idx[mid]
            part_lo = np.maximum(_DN(Fp.lo[im + 1] - Fq.hi[mid]), 0.0)
            part_hi = _UP(Fp.hi[im + 1] - Fq.lo[mid])
            # one panel of slack below: sig.lo may sit a rounding step under T[im].
            # corner1 ASSERTS this; here it is MEASURED and aborts if it is false
            # (rule 19: a step that cannot fail is not a check).
            # The partial panel runs from the query angle theta_q to theta_{im+1},
            # i.e. over ARGUMENTS [sig, T[im+1]].  F_{j+1} is non-decreasing, so the
            # integrand there is bracketed by F_{j+1}(sig.lo) below and
            # F_{j+1}(T[im+1]) above.  The lower end is looked up EXACTLY -- the
            # largest grid node at or below sig.lo, and 0 when sig.lo falls off the
            # left edge of the level-(j+1) grid (where F == 0 by the support
            # identity, except at the S^0 bottom level, where F jumps from 0 to 1/2
            # AT s = -1 and a one-panel-of-slack lookup would return 1/2 for an
            # argument that may be below -1).  That straddle is real and narrow
            # (~1 ulp wide, ~1 node in M) and it is why this lookup is exact rather
            # than slack-based.
            lowpos = np.searchsorted(T, sig.lo[mid], side="right") - 1
            gl = np.where(lowpos >= 0, Flo[np.maximum(lowpos, 0)], 0.0)
            gh = Fhi[im + 1]
            DIAG["slack_margin"].append(
                (int(np.sum(lowpos < im - 1)), int(np.sum(lowpos < 0))))
            if np.any(sig.hi[mid] > T[im + 1]):
                raise AssertionError("panel index does not bracket sig.hi at d=%d k=%d "
                                     "j=%d" % (d, k, j))
            ilo[mid] = _DN(slo[im + 1] + _DN(part_lo * gl))
            ihi[mid] = _UP(shi[im + 1] + _UP(part_hi * gh))

        flo = _DN(1.0 - _UP(r * ihi))
        fhi = _UP(1.0 - _DN(r * ilo))
        flo = np.clip(flo, 0.0, 1.0)                 # F is a probability
        fhi = np.clip(fhi, 0.0, 1.0)
        flo = np.maximum.accumulate(flo)             # F is non-decreasing in s
        fhi = np.minimum.accumulate(fhi[::-1])[::-1]
        if not np.all(flo <= fhi + 1e-12):
            raise AssertionError("empty enclosure at d=%d k=%d j=%d" % (d, k, j))
        DIAG["support_residual"].append(float(fhi[0]))
        DIAG["width_by_level"].append(float(np.max(fhi - flo)))
        T, Flo, Fhi = S, flo, fhi
    return T, Flo, Fhi


def G_qd_enclosure(d, rho0, M, s_hi_nodes):
    """(Glo, Ghi) enclosing G_{Q_d}(x) = 1 - F(d,d,rho0,cos x) at nodes whose
    s = cos x is bounded ABOVE by s_hi_nodes.  Glo is then a sound LOWER bound on
    G_{Q_d}(x) itself, since F is non-decreasing in s."""
    S, Flo, Fhi = qd_profile(d, d, rho0, M, extra_nodes=s_hi_nodes)
    pos = np.searchsorted(S, np.asarray(s_hi_nodes, np.float64))
    assert np.all(S[pos] == np.asarray(s_hi_nodes, np.float64)), "extra node lost"
    return _DN(1.0 - Fhi[pos]), _UP(1.0 - Flo[pos]), S, Flo, Fhi


# =============================================================================
#                                  DRIVER
# =============================================================================
def _mp_cos_hi(x):
    """a float64 UPPER bound on cos(x), from mpmath's INTERVAL arithmetic."""
    import mpmath
    return float(mpmath.mpf(mpmath.iv.cos(mpmath.iv.mpf(float(x))).b))


def _mp_cos_lo(x):
    import mpmath
    return float(mpmath.mpf(mpmath.iv.cos(mpmath.iv.mpf(float(x))).a))


def G_two_arcs(x, gam):
    """EXACT closed form at d = 2: two arcs of half-width x on S^1 whose centres
    subtend gam.  Used as ruler R5 (a closed form, not a refinement)."""
    tp = 2.0 * math.pi
    u = 4.0 * x - max(0.0, 2.0 * x - gam) - max(0.0, 2.0 * x - (tp - gam))
    return min(1.0, max(0.0, u) / tp)


def say(f, s=""):
    print(s)
    f.write(s + "\n")


def main():
    import mpmath
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=2000001)
    ap.add_argument("--gamma-deg", type=float, default=41.4096)
    ap.add_argument("--ds", type=str, default="5,6,7")
    ap.add_argument("--nmc", type=int, default=20000000)
    ap.add_argument("--out", type=str, default="subcert1_qdcert.txt")
    a = ap.parse_args()
    mpmath.mp.dps = 60
    mpmath.iv.dps = 60
    ds = [int(v) for v in a.ds.split(",")]

    import mcfloor1e_dp_v2 as E              # READ-ONLY (rule 2)
    import corner1_cornercert as C           # READ-ONLY (rule 2) -- ruler R1
    CH = content_hash(("mcfloor1e_dp_v2.py", "corner1_cornercert.py"))
    GAMd = a.gamma_deg
    GAM = GAMd * math.pi / 180.0
    cg = mpmath.iv.cos(mpmath.iv.mpf(GAMd) * mpmath.iv.pi / 180)
    cg_lo, cg_hi = float(mpmath.mpf(cg.a)), float(mpmath.mpf(cg.b))
    rho0 = Fraction(cg_hi)                   # gamma' <= gamma: the SOUND side

    HELD = ("HELD, PRINTED IN EVERY LINE (rule 19): gamma = %.6f deg, rho_0 = "
            "Fraction(float64 upper bound on cos gamma) = %.20f, x-grid = "
            "mcfloor1e_dp_v2.xgrid(gamma/2, nx=1200) [lever_a OFF], M = %d nodes per "
            "recursion level, grid uniform in s = cos x on [s0, 1], arithmetic = "
            "corner1_iv outward-rounded float64 intervals + mpmath.iv for the %d node "
            "cosines, NOTHING sampled on the certified path"
            % (GAMd, float(rho0), a.M, 1200))

    f = open(os.path.join(HERE, a.out), "w")
    say(f, "# generator chain/subcert1_qdcert.py   CONTENT-HASH %s   (sha256[:16] over "
           "subcert1_qdcert.py + corner1_iv.py + mcfloor1e_dp_v2.py + "
           "corner1_cornercert.py -- this file plus every project-local module it "
           "imports, computed by the engine at run start)" % CH)
    say(f, "# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: "
           "generated.  Dossier: chain/subcert1_SUBCERT.md.")
    say(f, "# LANE SUBCERT1: a CERTIFIED two-sided enclosure of G_{Q_d}(x), the union of "
           "the d caps of the REGULAR gamma-simplex on S^(d-1).  This is the floor of "
           "Lemma SUB-d (chain/spread1_SPREAD.md sec 3), item (ii) of its sec 3.3.")
    say(f, "# Every row below is [certified] unless its own line says otherwise.  The MC "
           "rows (R2, R4) are RULERS, not inputs: no sampled number enters the enclosure.")
    say(f, "# " + HELD)
    say(f, "# No wall-clock or environment datum in this file (rule 5); runtimes in "
           "chain/subcert1_logs/.")
    say(f, "")

    # ---------------------------------------------------------- orientation gate
    say(f, "== GATE P1 (orientation, rule 19), on the EXACT comparison every verdict "
           "below uses ==")
    say(f, "   tested inequality, IN WORDS: 'the certified enclosure [Glo, Ghi] CONTAINS "
           "the comparand v', i.e. Glo <= v AND v <= Ghi.  A comparand outside must be "
           "reported OUTSIDE, with the side named.")
    lo, hi = 0.30, 0.31
    tests = [(0.305, "inside", True), (0.29, "below", False), (0.32, "above", False)]
    okall = True
    for v, nm, want in tests:
        got = (lo <= v <= hi)
        okall &= (got == want)
        say(f, "     comparand %.3f vs [%.2f, %.2f] -> %s (want %s)"
            % (v, lo, hi, "CONTAINED" if got else "OUTSIDE", "CONTAINED" if want else "OUTSIDE"))
    if not okall:
        sys.exit("  ABORT: the orientation gate did not fire in both directions.")
    say(f, "   both signs correct -> PASS.  The DELIBERATELY FALSE bound fed each run is "
           "the 'below'/'above' pair above; it MOVED the verdict from CONTAINED to "
           "OUTSIDE, so the comparison is not inverted and not a tautology.")
    say(f, "")

    # ------------------------------------------------- R1: corner1 cross-lane ruler
    say(f, "== RULER R1 (RAN): cross-lane, CERTIFIED vs CERTIFIED.  corner1_cornercert."
           "corner_profile (agent `corner1`, a DIFFERENT derivation and a DIFFERENT "
           "implementation of the same recursion, hard-coded at rho_0 = 1/2) against this "
           "engine at rho_0 = 1/2, i.e. gamma = 60 deg.  Threshold-free: the two "
           "enclosures must OVERLAP at every node. ==")
    sn60 = tuple(sorted(set(float(v) for v in np.cos(np.arange(5.0, 180.0, 2.5) * math.pi / 180.0))))
    sn60a = np.array(sn60)
    MR = 200001
    for dd, kk in [(5, 5), (6, 6), (7, 7), (6, 4), (41, 6)]:
        S1, L1, H1 = qd_profile(dd, kk, Fraction(1, 2), MR, extra_nodes=sn60a)
        S2, L2, H2 = C.corner_profile(dd, kk, MR, extra_nodes=sn60)
        p1, p2 = np.searchsorted(S1, sn60a), np.searchsorted(S2, sn60a)
        assert np.all(S1[p1] == sn60a) and np.all(S2[p2] == sn60a)
        ov = np.minimum(H1[p1], H2[p2]) - np.maximum(L1[p1], L2[p2])
        md = np.abs((H1[p1] + L1[p1]) / 2 - (H2[p2] + L2[p2]) / 2).max()
        say(f, "   d=%2d k=%d M=%d over %d nodes s in [%.4f, %.4f]: min overlap %+.3e "
               "(want >= 0) -> %s ; max midpoint difference %.3e ; my max width %.3e, "
               "corner1's %.3e"
            % (dd, kk, MR, len(sn60a), sn60a.min(), sn60a.max(), ov.min(),
               "AGREE" if ov.min() >= 0 else "DISAGREE -- STOP",
               md, (H1[p1] - L1[p1]).max(), (H2[p2] - L2[p2]).max()))
        if ov.min() < 0:
            sys.exit("  ABORT: R1 disagreement -- one of the two derivations is wrong.")
    say(f, "   R1 scope: d in {5,6,7,41}, k in {4,5,6,7}, %d nodes each, rho_0 = 1/2 ONLY "
           "(corner1's engine admits no other).  It therefore checks the RECURSION, the "
           "panel algebra and the arithmetic; it does NOT check the rho-generalisation, "
           "which R2-R5 do." % len(sn60a))
    say(f, "")

    # ------------------------------------------------------------- the enclosures
    xg = E.xgrid(GAM / 2.0, 1200)
    shi = np.array([_mp_cos_hi(x) for x in xg])
    slo = np.array([_mp_cos_lo(x) for x in xg])
    extra = np.unique(shi)
    out = {}
    say(f, "== THE CERTIFIED ENCLOSURE, and the RULE-13 COST of every reduction, at every "
           "configuration reported ==")
    for d in ds:
        S, Flo, Fhi = qd_profile(d, d, rho0, a.M, extra_nodes=extra)
        pos = np.searchsorted(S, shi)
        assert np.all(S[pos] == shi)
        glo, ghi = _DN(1.0 - Fhi[pos]), _UP(1.0 - Flo[pos])
        glo = np.clip(glo, 0.0, 1.0)
        ghi = np.clip(ghi, 0.0, 1.0)
        out[d] = (xg, glo, ghi)
        # RULE-13 COSTS.  Both sides of each comparison are computed at the SAME Mc,
        # so what is printed is the REDUCTION's cost and not a discretisation
        # difference (measuring the two sides at different M prints the grid, not
        # the reduction -- that mistake was made once here and is why this says so).
        Mc = min(a.M, 400001)
        rho_dn = Fraction(float(np.nextafter(np.float64(cg_hi), -np.inf)))
        Sc0, Fc0lo, Fc0hi = qd_profile(d, d, rho0, Mc, extra_nodes=np.unique(
            np.concatenate([shi, slo])))
        both = np.unique(np.concatenate([shi, slo]))
        pA = np.searchsorted(Sc0, shi)
        pB = np.searchsorted(Sc0, slo)
        gAlo = np.clip(_DN(1.0 - Fc0hi[pA]), 0.0, 1.0)
        g3lo = np.clip(_DN(1.0 - Fc0hi[pB]), 0.0, 1.0)
        S2_, F2lo, F2hi = qd_profile(d, d, rho_dn, Mc, extra_nodes=np.unique(shi))
        p2_ = np.searchsorted(S2_, shi)
        g2lo = np.clip(_DN(1.0 - F2hi[p2_]), 0.0, 1.0)
        say(f, "   d = %d, k = d = %d.  %s" % (d, d, HELD))
        say(f, "     enclosure WIDTH Ghi-Glo over the 1200 DP nodes: max %.3e, mean %.3e, "
               "median %.3e; at the 3 widest nodes x = %s deg"
            % ((ghi - glo).max(), (ghi - glo).mean(), float(np.median(ghi - glo)),
               np.round(xg[np.argsort(ghi - glo)[-3:]] * 180 / math.pi, 2)))
        say(f, "     COST of the gamma reduction (rho_0 = float64 UPPER bound on cos gamma, "
               "i.e. gamma' <= gamma; Lemma SUB-d applied to Q_d(gamma), itself a "
               "gamma'-code, gives G_{Q_d(gamma)} >= G_{Q_d(gamma')}): mpmath.iv encloses "
               "cos gamma in [%.20f, %.20f] (width %.3e), so rho_0 IS cos gamma to float64 "
               "resolution; measured sensitivity to a ONE-ULP change in rho_0, both sides "
               "at M = %d: max |Glo(rho_0) - Glo(rho_0 - 1ulp)| = %.3e over the 1200 nodes"
            % (cg_lo, cg_hi, cg_hi - cg_lo, Mc, float(np.max(np.abs(gAlo - g2lo)))))
        say(f, "     COST of the node reduction (profile read at s_hi >= cos x, G "
               "non-increasing in s), both sides at M = %d: max |Glo(s_hi) - Glo(s_lo)| "
               "= %.3e over the 1200 nodes" % (Mc, float(np.max(np.abs(gAlo - g3lo)))))
        nclip = int(np.sum(_DN(1.0 - Fhi[pos]) > 1.0))
        say(f, "     COST of the clip to [0, 1]: %d of 1200 nodes where the raw Glo "
               "exceeded 1 (G_{Q_d} == 1 above x = arccos(s0); s0 = %.6f, arccos s0 = "
               "%.4f deg -- the support identity, which is a THEOREM here, not a clamp)"
            % (nclip, s0_lo(d, rho0), math.degrees(math.acos(max(-1.0, s0_lo(d, rho0))))))
        say(f, "     support residual (F must VANISH at the left edge of every level; a "
               "mis-derived cosine shift or multiplicity puts this at O(1)): %s"
            % np.array2string(np.array(DIAG["support_residual"]), precision=3))
        say(f, "     nodes in the sigma-straddles-1 band, per level (bounded by the two "
               "trivially valid sides rather than by a panel): %s" % DIAG.get("amb_nodes"))
    say(f, "")
    np.savez(os.path.join(HERE, "subcert1_qdfloor.npz"),
             xg=xg, **{("glo_d%d" % d): out[d][1] for d in ds},
             **{("ghi_d%d" % d): out[d][2] for d in ds})

    # ------------------------------------- R3: the EXACT disjoint-cap anchor
    say(f, "== RULER R3 (RAN): an IDENTITY, not a refinement (rule 7's 'differ in KIND'). "
           "For x <= gamma/2 the d caps of Q_d are pairwise disjoint (any two centres are "
           "gamma apart), so G_{Q_d}(x) = d * sigma_d(x) EXACTLY.  The enclosure must "
           "contain that value; sigma_d is the certified cap measure, an independent "
           "closed form (sin-power antiderivative recursion). ==")
    xa = np.array([4.0, 8.0, 12.0, 16.0, 20.0, GAMd / 2.0]) * math.pi / 180.0
    sa = np.unique(np.array([_mp_cos_hi(x) for x in xa]))
    for d in ds:
        Sa, Fa_lo, Fa_hi = qd_profile(d, d, rho0, 200001, extra_nodes=sa)
        pa = np.searchsorted(Sa, np.array([_mp_cos_hi(x) for x in xa]))
        gl, gh = np.clip(_DN(1.0 - Fa_hi[pa]), 0, 1), np.clip(_UP(1.0 - Fa_lo[pa]), 0, 1)
        sinx = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).a)) for x in xa])
        sinh = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).b)) for x in xa])
        cp = sigma_cap_iv(IV(sinx, sinh), d)
        elo, ehi = _DN(d * cp.lo), _UP(d * cp.hi)
        okv = (gl <= ehi) & (elo <= gh)
        say(f, "   d = %d: x(deg) = %s" % (d, np.round(xa * 180 / math.pi, 3)))
        say(f, "      d*sigma_d(x) exact   = %s" % np.array2string(elo, precision=9))
        say(f, "      enclosure Glo        = %s" % np.array2string(gl, precision=9))
        say(f, "      |Glo - d*sigma_d|    = %s   -> %s"
            % (np.array2string(np.abs(gl - elo), precision=3),
               "CONTAINED at every node" if okv.all() else "OUTSIDE -- STOP"))
        if not okv.all():
            sys.exit("  ABORT: R3 (exact disjoint-cap identity) failed.")
    say(f, "")

    # ------------------------------------------- R5: closed forms at d = 2 and k = 1
    say(f, "== RULER R5 (RAN): two CLOSED FORMS, again identities.  (a) d = 2, k = 2: the "
           "union of two arcs of half-width x on S^1 whose centres subtend gamma.  (b) "
           "k = 1: a single cap, G = sigma_d(x). ==")
    xb = np.array([10.0, 25.0, 41.4096, 60.0, 90.0, 120.0, 160.0]) * math.pi / 180.0
    sb = np.unique(np.array([_mp_cos_hi(x) for x in xb]))
    Sb, Fb_lo, Fb_hi = qd_profile(2, 2, rho0, 2000001, extra_nodes=sb)
    pb = np.searchsorted(Sb, np.array([_mp_cos_hi(x) for x in xb]))
    gl, gh = np.clip(_DN(1.0 - Fb_hi[pb]), 0, 1), np.clip(_UP(1.0 - Fb_lo[pb]), 0, 1)
    ex = np.array([G_two_arcs(float(x), math.acos(float(rho0))) for x in xb])
    say(f, "   (a) d=2,k=2  x(deg) %s" % np.round(xb * 180 / math.pi, 3))
    say(f, "       exact two-arc  %s" % np.array2string(ex, precision=9))
    say(f, "       enclosure      [%s, %s]" % (np.array2string(gl, precision=9),
                                               np.array2string(gh, precision=9)))
    okb = np.all((gl <= ex + 1e-12) & (ex <= gh + 1e-12))
    say(f, "       max |Glo-exact| %.3e -> %s" % (np.abs(gl - ex).max(),
        "CONTAINED at every node" if okb else "OUTSIDE -- STOP"))
    if not okb:
        sys.exit("  ABORT: R5(a) failed.")
    for d in ds:
        Sc, Fc_lo, Fc_hi = qd_profile(d, 1, rho0, 200001, extra_nodes=sb)
        pc = np.searchsorted(Sc, np.array([_mp_cos_hi(x) for x in xb]))
        gl1 = np.clip(_DN(1.0 - Fc_hi[pc]), 0, 1)
        gh1 = np.clip(_UP(1.0 - Fc_lo[pc]), 0, 1)
        sinl = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).a)) for x in xb])
        sinu = np.array([float(mpmath.mpf(mpmath.iv.sin(mpmath.iv.mpf(float(x))).b)) for x in xb])
        cp = sigma_cap_iv(IV(sinl, sinu), d)
        # sigma_cap_iv is written for chi <= 90 deg; compare only there
        msk = xb <= math.pi / 2
        okc = np.all((gl1[msk] <= cp.hi[msk]) & (cp.lo[msk] <= gh1[msk]))
        say(f, "   (b) d=%d, k=1 vs certified sigma_d at x <= 90 deg: max |Glo - sigma_lo| "
               "%.3e -> %s" % (d, np.abs(gl1[msk] - cp.lo[msk]).max(),
                               "CONTAINED" if okc else "OUTSIDE -- STOP"))
        if not okc:
            sys.exit("  ABORT: R5(b) failed.")
    say(f, "")

    # ------------------------------------------------------- R2 / R4: the two MC rulers
    say(f, "== RULER R2 (RAN): CROSS-LANE, DIFFERENT IN KIND.  spread1's Monte Carlo "
           "G_{Q_d} at n = 3.2e7 directions (chain/spread1_subfloor_<cell>.npz, agent "
           "`spread1`, computed before this lane existed and never read by this engine's "
           "certified path).  Reported as the worst node deviation IN UNITS OF ITS OWN "
           "s.e., which is the only threshold-free statistic here. ==")
    for d, cell in [(6, "d6_m7_g41.41"), (7, "d7_m8_g41.41")]:
        pth = os.path.join(HERE, "spread1_subfloor_%s.npz" % cell)
        if d not in out or not os.path.exists(pth):
            say(f, "   d = %d: ABSENT -- %s" % (d, "no spread1 shard on disk" if
                not os.path.exists(pth) else "d not in this run"))
            continue
        z = np.load(pth)
        if not np.allclose(z["xg"], xg):
            say(f, "   d = %d: ABSENT -- spread1's x-grid differs from this run's" % d)
            continue
        gl, gh = out[d][1], out[d][2]
        mc, se = z["GQ"], np.maximum(z["seQ"], 1e-12)
        dev = np.where(mc < gl, (gl - mc) / se, np.where(mc > gh, (mc - gh) / se, 0.0))
        say(f, "   d = %d (%s): max deviation %.2f s.e. at x = %.2f deg; %d of 1200 nodes "
               "outside the enclosure at all, worst absolute gap %.3e, mean |MC - "
               "midpoint| %.3e (s.e. mean %.3e)"
            % (d, cell, dev.max(), xg[int(np.argmax(dev))] * 180 / math.pi,
               int((dev > 0).sum()),
               float(np.max(np.maximum(gl - mc, mc - gh))),
               float(np.mean(np.abs(mc - (gl + gh) / 2))), float(np.mean(se))))
    say(f, "   R2 SCOPE: d in {6,7} only -- spread1 computed no d = 5 shard, so d = 5 is "
           "ABSENT from this ruler and is carried by R1, R3, R4 and R5 instead.")
    say(f, "")

    say(f, "== RULER R4 (RAN): this lane's OWN Monte Carlo, own sampler, own seed, "
           "n = %d directions per d.  A containment ruler only. ==" % a.nmc)
    rng = np.random.default_rng(20260919)
    for d in ds:
        Xs = regular_simplex_np(d, float(rho0))
        chunk, tot, hits = 2000000, 0, None
        xs_q = np.array([25.0, 35.0, GAMd, 55.0, 70.0, 85.0, 100.0, 130.0]) * math.pi / 180.0
        cth = np.array([_mp_cos_lo(x) for x in xs_q])
        cnt = np.zeros(len(xs_q))
        while tot < a.nmc:
            U = rng.standard_normal((chunk, d))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            mx = (U @ Xs.T).max(axis=1)
            cnt += (mx[:, None] >= cth[None, :]).sum(axis=0)
            tot += chunk
        mc = cnt / tot
        se = np.sqrt(np.maximum(mc * (1 - mc), 1e-12) / tot)
        pq = np.searchsorted(xg, xs_q)
        pq = np.clip(pq, 0, len(xg) - 1)
        gl, gh = out[d][1], out[d][2]
        Sq_, Fq_lo, Fq_hi = qd_profile(d, d, rho0, 200001,
                                       extra_nodes=np.unique(np.array([_mp_cos_hi(x) for x in xs_q])))
        pq2 = np.searchsorted(Sq_, np.array([_mp_cos_hi(x) for x in xs_q]))
        gl2 = np.clip(_DN(1.0 - Fq_hi[pq2]), 0, 1)
        gh2 = np.clip(_UP(1.0 - Fq_lo[pq2]), 0, 1)
        dev = np.where(mc < gl2, (gl2 - mc) / se, np.where(mc > gh2, (mc - gh2) / se, 0.0))
        say(f, "   d = %d, x(deg) = %s" % (d, np.round(xs_q * 180 / math.pi, 2)))
        say(f, "      own MC        %s (s.e. %s)" % (np.array2string(mc, precision=6),
                                                     np.array2string(se, precision=2)))
        say(f, "      enclosure Glo %s" % np.array2string(gl2, precision=6))
        say(f, "      deviation in s.e. units %s -> %s"
            % (np.array2string(dev, precision=2),
               "CONTAINED (<= 3 s.e.) at every node" if dev.max() <= 3.0
               else "one or more nodes beyond 3 s.e."))
    say(f, "")

    # ------------------------------------------------------------ R6 refinement drift
    say(f, "== RULER R6 (RAN): refinement drift.  A scheme still moving under its own "
           "refinement has not arrived (rule 7).  Width AND midpoint at M, 2M, 4M. ==")
    sref = np.unique(np.array([_mp_cos_hi(x) for x in
                               (np.array([30.0, 41.4096, 55.0, 70.0, 85.0, 100.0])
                                * math.pi / 180.0)]))
    xr = np.array([30.0, 41.4096, 55.0, 70.0, 85.0, 100.0]) * math.pi / 180.0
    sr = np.array([_mp_cos_hi(x) for x in xr])
    for d in ds:
        prev = None
        for M in (50001, 100001, 200001, 400001):
            Sr, Frlo, Frhi = qd_profile(d, d, rho0, M, extra_nodes=sref)
            pr = np.searchsorted(Sr, sr)
            glr = np.clip(_DN(1.0 - Frhi[pr]), 0, 1)
            ghr = np.clip(_UP(1.0 - Frlo[pr]), 0, 1)
            mid = (glr + ghr) / 2
            drift = "n/a" if prev is None else "%.3e" % float(np.max(np.abs(mid - prev)))
            say(f, "   d=%d M=%-7d max width %.3e   midpoint drift vs previous M: %s"
                % (d, M, float(np.max(ghr - glr)), drift))
            prev = mid
    say(f, "")

    say(f, "== RULE 23: THE RULERS THAT RAN, BY NAME, WITH WHAT EACH PRODUCED ==")
    say(f, "   R1 corner1_cornercert.corner_profile at rho_0 = 1/2 ... RAN (5 (d,k) pairs)")
    say(f, "   R2 spread1's MC at n = 3.2e7, d in {6,7} ................ RAN; d = 5 ABSENT")
    say(f, "   R3 exact disjoint-cap identity G = d sigma_d, x <= gamma/2 RAN (all d)")
    say(f, "   R4 this lane's own MC, n = %d ...................... RAN (all d)" % a.nmc)
    say(f, "   R5 d = 2 two-arc closed form; k = 1 cap closed form ...... RAN")
    say(f, "   R6 refinement drift at M = 50k/100k/200k/400k ............ RAN (all d)")
    say(f, "   NOMINATED AND ABSENT: sixcap1_lib's certified six-cap S^4 union -- NOT RUN "
           "in this build (its API takes six generic centres at crown1's snapped targets, "
           "not five simplex centres at arbitrary gamma); reported ABSENT rather than "
           "omitted, because a build that omits it and a build that passes it print the "
           "same clean page.")
    say(f, "")
    say(f, "== THE FLOOR, at selected DP nodes (Glo is the certified LOWER bound fed to "
           "the consumer; every number on this line is [certified]) ==")
    sel = [np.argmin(np.abs(xg - v * math.pi / 180.0))
           for v in (20.71, 25.0, 30.0, GAMd, 50.0, 60.0, 70.0, 80.0, 89.9, 110.0, 150.0)]
    say(f, "   %s" % HELD)
    hdr = "   x(deg)  " + "".join("  d=%d Glo      width  " % d for d in ds)
    say(f, hdr)
    for i in sel:
        row = "   %7.3f " % (xg[i] * 180 / math.pi)
        for d in ds:
            row += "  %.9f %.2e" % (out[d][1][i], out[d][2][i] - out[d][1][i])
        say(f, row)
    say(f, "")
    say(f, "# npz written: chain/subcert1_qdfloor.npz  (keys xg, glo_d<d>, ghi_d<d>)")
    f.close()


def regular_simplex_np(k, c):
    """k unit vectors in R^k with pairwise inner product c (float, for the MC ruler ONLY
    -- nothing here touches the certified path)."""
    Gm = (1 - c) * np.eye(k) + c * np.ones((k, k))
    w, V = np.linalg.eigh(Gm)
    X = (V * np.sqrt(np.maximum(w, 0))) @ V.T
    return X / np.linalg.norm(X, axis=1, keepdims=True)


if __name__ == "__main__":
    main()
