#!/usr/bin/env python3
"""thetacert1_theta_cert_v2.py -- the THETA-CERT certified engine, v2.

V2 (2026-08-21): repairs the second read's findings
(`thetaread1_THETA-VERDICT.md`), rule-3 versioned beside the reviewed
v1 (`thetacert1_theta_cert.py`, reviewed at 67862f5, untouched):
  * GAP-1: `theta6_point`'s Lipschitz transport no longer caps `amax`
    at 0.9999 (the cap narrowed the widening when it fired — unsound
    direction).  V2 gates instead: the transport is USED only where the
    midpoint is PD-certified AND the uncapped hull bound
    `amax_raw <= 0.999`; every other row takes the sound crude
    enclosure [0, min-pair th2].  Both the v2 gate count and the count
    of rows where v1's cap WOULD have fired are PRINTED per phase, so
    the check can fail (thetaread1's requirement).
  * The clamp-census siblings: `_cond_corr`'s 1e-300 floors and
    `margin_box_cert`'s deCaen-denominator floor are replaced by
    asserts that they cannot bind (the guarded/positive quantities they
    floored), so a binding would ABORT rather than narrow.
  * GAP-2: the two libm-on-certified-path sites are removed — the
    m = 2 boundary certificate's angle is derived from the pi interval
    (421*pi/3600 = 21.05 deg, proving delta0(6) > 42.1 deg, so the
    stratum boundary 180 - delta0 < 137.9 deg sits 0.1 deg below the
    sweep top), and the sweep's lower endpoint starts below a
    pi/3-derived lower bound.  The header claim is re-worded to exactly
    what holds.
  * Coverage wording: the guarantee is the DRAINED STACK with zero
    residual boxes; volume shares are a display (thetaread1's reading,
    adopted).
Results go to *_v2.txt/.log; the v1 results stay committed as the
record of the v1 run (rule 3: append-new, never rewrite).

Original v1 docstring follows.

thetacert1_theta_cert.py -- the THETA-CERT certified engine (d = 6).

Agent `thetacert1`, 2026-08-17.  Registry shard
`chain/registry.d/theta-cert-core-m2to6--thetacert1.md` (committed 72ee0c3
BEFORE this file, rule 12; declared successor of specprice1's shard).
Deliverable context: `chain/thetacert1_THETA-CERT.md` (STRAT24 SS2.2's
charter).  Self-contained: no project-local imports (rule 2: the prototype
`specprice1_corem_price.py` was read, never imported).

WHAT THIS ENGINE IS.  A deterministic, certified evaluator for
  (a) theta(G) -- the Gaussian orthant probability P(Z <= 0), Z ~ N(0, G),
      equal (Lemma T1 of the deliverable) to the normalised polar-cone
      solid angle of any direction set with Gram G -- at m <= 6, with
      RIGOROUS two-sided enclosures;
  (b) the assembled (CORE) margin at d = 6 kissing cells (t == 1),
      M(E) = K*(1 + INT_1^sqrt2 S(r) 6 r^5 dr) - 2 + B*theta(E),
      S = max{0, U - m*scap(alpha)}  (seam1 SS2's statistic; branch floors
      A1 / deCaen / Bonferroni / m=2 exact pair union, as in the
      prototype), lower-bounded over Gram boxes.

ARITHMETIC DISCIPLINE (the [certified] claim rests on exactly this):
  * Base interval ops (+ - * / sqrt) in float64 with OUTWARD rounding via
    np.nextafter around each correctly-rounded hardware operation.  The
    two hardware assumptions, stated: (H1) IEEE-754 correct rounding
    (error <= 1/2 ulp) of double + - * / sqrt; (H2) nextafter moves to
    the adjacent representable double.  Under H1+H2 every enclosure
    below is rigorous.
  * Elementary functions sin / cos / asin / acos by argument reduction +
    truncated series with EXPLICIT remainder enclosures evaluated in the
    same directed arithmetic.  NO libm accuracy assumption anywhere: the
    numpy sin/asin/etc appear ONLY in the demoted MC ruler and in
    diagnostics, never in a certified path.
  * Interval sin/cos on non-thin intervals: endpoint series values
    widened by the Lipschitz-1 bound |sin(a)-sin(b)| <= |a-b| -- sound
    for every interval, tight for thin ones.
  * Sums of arrays in certified paths carry the standard float-sum error
    inflation (n * eps * sum|x|), applied in the outward direction.
  * Exact rational steps (equicorrelated PSD test) run in
    fractions.Fraction with TYPES ASSERTED at the boundary (the
    handoff's overflowing-arithmetic entry: "An EXACT certificate
    computed in silently overflowing arithmetic"); stderr is part of the
    certificate -- np.seterr raises on overflow/invalid/divide in
    certified paths (guarded where a division is legitimately screened).

THETA EVALUATORS.
  m = 1: 1/2 exactly.       m = 2: th2(rho) = 1/4 + asin(rho)/(2 pi).
  m = 3: th3 = 1/8 + (asin r12 + asin r13 + asin r23)/(4 pi)
         (specprice1 SS2.2's linear form, rewritten in asin).
  m = 4, 5: Plackett path integral from G0 = I (theta(I) = 2^-m):
         theta(G) = 2^-m + INT_0^1 SUM_{i<j} rho_ij phi2(0,0; t rho_ij)
                    theta_{m-2}(condGram_ij(t)) dt,
         with the (m-2)-conditionals EXACT (th2 at m=4, th3 at m=5); the
         t-integral enclosed by an interval Riemann sum over an adaptive
         uniform partition (doubling until the enclosure width meets
         tol).  The derivative identity is Lemma T3 (Plackett 1954 =
         the Schlaefli differential formula); the path (1-t)I + tG stays
         PD for t < 1 by convexity, and theta is continuous at t = 1.
  m = 6: same outer path integral; the inner theta_4 of the (interval)
         conditional Gram is enclosed as theta4(midpoint matrix) +/-
         SUM_e halfwidth_e * Lip_e with Lip_e = sup phi2(entry range)/2
         (mean-value theorem along the PD segment between the midpoint
         matrix and the true conditional -- both PD, segment PD by
         convexity; |dtheta4/dg_e| = phi2(g_e) theta2(cond) <= phi2/2).
         Midpoint PD is certified by interval Cholesky; elements where
         it fails fall back to the sound crude enclosure
         [0, min_pairs th2(entry hi)].
  BOX enclosures (Lemma T4 = Slepian): a Gram box's theta is bounded by
  the two corner evaluations when the corner matrices are PSD (certified
  per use by interval Cholesky); fallbacks: equicorrelated envelope
  (exact eigenvalue test in Fraction) and the subset bound
  theta <= min_pairs th2(g_hi) (the prototype's crude bound); floor 0.

IN-RUN RULERS (rule 7; each could fail; none is an MC threshold):
  * the even-m Gram-Euler identity (T5): at m = 4 exact forms only,
    at m = 6 constraining th4 AND th5 quadratures against an identity;
  * the odd-m linear reduction vs the direct quadrature at m = 3 and 5
    (identity vs quadrature -- differing in KIND, the charter's check);
  * block-diagonal product anchors theta(G1 (+) G2) = theta(G1) theta(G2);
  * Delta_m anchors: theta = 1/(m+1) at the all-60-deg simplex -- proved
    in-file (equicorrelated rho = 1/2: Z_i = (W + X_i)/sqrt2 with W, X_i
    iid N(0,1), so P(all Z <= 0) = E[Phi(-W)^m] = E[U^m] = 1/(m+1) with
    U = Phi(-W) uniform on [0,1]);
  * gscope1's matching theta: theta(4,2) = 1/6, theta(6,3) = 1/8;
  * Hoeffding-MC (numpy RNG + libm): DEMOTED to in-run ruler per
    STRAT24's posture ruling -- printed, never a verdict input.

RULE 19 ORIENTATION GATE (both plants, EVERY run, any phase):
  verdict inequality in words: "a box CERTIFIES when M_lo(box) > 0"; a
  floor claim F is VIOLATED when the two-sided bracket sits strictly
  below F.  Plant (i): the m = 2 antipodal cell (exact M = 0) must NOT
  certify.  Plant (ii): a deliberately FALSE floor +0.5 at the committed
  census-worst m = 10 cell (exact matching theta 1/12) must be detected
  VIOLATED.  The run ABORTS on either plant failing.  (The m = 10 plant
  is the charter's own mandated exception to the m >= 7 scope fence: a
  gate, not scope -- no theta engine call is made there, theta is exact.)
  Evaluator width gates: every exact anchor's enclosure must CONTAIN the
  exact value AND EXCLUDE value +/- 0.02 -- a false theta must fall
  outside (both halves can fail).

RULE 5: no wall-clock in results files; timings go to the .log.
Run:  nice -n 10 python3 -u thetacert1_theta_cert.py --phase eval [--quick]
      phases: eval | m23 | m456 | all
"""

import fractions
import hashlib
import itertools
import math
import sys
import time

import numpy as np

np.seterr(over="raise", invalid="raise", divide="raise", under="ignore")

QUICK = "--quick" in sys.argv
PHASE = "all"
for a in sys.argv[1:]:
    if a == "--phase":
        PHASE = sys.argv[sys.argv.index(a) + 1]

# ------------------------------------------------------------------ rounding
_INF = np.inf


def up(x):
    return np.nextafter(x, _INF)


def dn(x):
    return np.nextafter(x, -_INF)


def iadd(al, ah, bl, bh):
    return dn(al + bl), up(ah + bh)


def isub(al, ah, bl, bh):
    return dn(al - bh), up(ah - bl)


def imul(al, ah, bl, bh):
    p1, p2, p3, p4 = al * bl, al * bh, ah * bl, ah * bh
    lo = dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)))
    hi = up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))
    return lo, hi


def idiv(al, ah, bl, bh):
    """Interval division; caller must guarantee 0 not in [bl, bh]."""
    if not (np.all(bl > 0.0) or np.all(bh < 0.0)):
        raise FloatingPointError("idiv: denominator straddles 0")
    p1, p2, p3, p4 = al / bl, al / bh, ah / bl, ah / bh
    lo = dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)))
    hi = up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))
    return lo, hi


def isqrt(al, ah):
    al = np.maximum(al, 0.0)
    if np.any(ah < -1e-12):
        raise FloatingPointError("isqrt: clearly negative input")
    ah = np.maximum(ah, 0.0)
    return dn(np.sqrt(al)), up(np.sqrt(ah))


def ineg(al, ah):
    return -ah, -al


def dirsum_lo(x):
    """Rigorous lower bound on sum(x) for a 1-D float array (H1)."""
    s = float(np.sum(x))
    e = len(x) * 1.1102230246251565e-16 * float(np.sum(np.abs(x)))
    return dn(dn(s - e) - abs(s) * 1e-15)


def dirsum_hi(x):
    s = float(np.sum(x))
    e = len(x) * 1.1102230246251565e-16 * float(np.sum(np.abs(x)))
    return up(up(s + e) + abs(s) * 1e-15)


# --------------------------------------------------------------- constants
PI_L, PI_H = dn(math.pi), up(math.pi)                    # pi (correctly
# rounded double, so the true pi lies within 1/2 ulp -- inside this pair)
TWO_PI_L, TWO_PI_H = imul(np.float64(2.0), np.float64(2.0), PI_L, PI_H)
HPI_L, HPI_H = imul(np.float64(0.5), np.float64(0.5), PI_L, PI_H)
INV2PI_L, INV2PI_H = idiv(np.float64(1.0), np.float64(1.0), TWO_PI_L,
                          TWO_PI_H)
INV4PI_L, INV4PI_H = idiv(np.float64(1.0), np.float64(1.0),
                          *imul(np.float64(2.0), np.float64(2.0), TWO_PI_L,
                                TWO_PI_H))
K6_L, K6_H = imul(np.float64(5.0 / 16.0), np.float64(5.0 / 16.0), PI_L,
                  PI_H)                                   # K = 5 pi/16
B6_L, B6_H = isub(np.float64(2.0), np.float64(2.0), K6_L, K6_H)
I6_L, I6_H = imul(np.float64(3.0 / 8.0), np.float64(3.0 / 8.0), PI_L, PI_H)
SQRT2 = math.sqrt(2.0)
EPSM = 1.1102230246251565e-16


def _ratio_iv(p, q):
    """Enclosure of the exact rational p/q (Python ints) in doubles."""
    assert isinstance(p, int) and isinstance(q, int) and q != 0
    v = np.float64(p / q)          # Python int/int -> correctly rounded
    return dn(v), up(v)


# ----------------------------------------------- series sin / cos / asin
_SIN_C = [_ratio_iv((-1) ** k, math.factorial(2 * k + 1)) for k in range(10)]
_COS_C = [_ratio_iv((-1) ** k, math.factorial(2 * k)) for k in range(10)]
_SIN_R = _ratio_iv(1, math.factorial(21))     # |y|^21/21! remainder scale
_COS_R = _ratio_iv(1, math.factorial(20))
_ASIN_C = []
for k in range(60):
    num = math.factorial(2 * k)
    den = (4 ** k) * math.factorial(k) ** 2 * (2 * k + 1)
    _ASIN_C.append(_ratio_iv(num, den))


def _poly_iv(coeffs, sl, sh):
    """Interval Horner for sum c_k s^k over interval s (arrays ok)."""
    rl = np.zeros_like(sl) + coeffs[-1][0]
    rh = np.zeros_like(sh) + coeffs[-1][1]
    for cl, ch in reversed(coeffs[:-1]):
        rl, rh = imul(rl, rh, sl, sh)
        rl, rh = iadd(rl, rh, np.float64(cl), np.float64(ch))
    return rl, rh


def _sincos_core(yl, yh, K=10):
    """(sin, cos) enclosures for thin-ish y with |y| <= pi/4 + tiny.
    K series terms; remainders |y|^(2K+1)/(2K+1)! and |y|^(2K)/(2K)!."""
    s2l, s2h = imul(yl, yh, yl, yh)
    pl, ph = _poly_iv(_SIN_C[:K], s2l, s2h)
    sl, sh = imul(yl, yh, pl, ph)
    ay = np.maximum(np.abs(yl), np.abs(yh))
    rem = up(ay ** (2 * K + 1) * _ratio_iv(1, math.factorial(2 * K + 1))[1])
    sl, sh = dn(sl - rem), up(sh + rem)
    pl, ph = _poly_iv(_COS_C[:K], s2l, s2h)
    remc = up(ay ** (2 * K) * _ratio_iv(1, math.factorial(2 * K))[1])
    cl, ch = dn(pl - remc), up(ph + remc)
    return (np.maximum(sl, -1.0), np.minimum(sh, 1.0),
            np.maximum(cl, -1.0), np.minimum(ch, 1.0))


def ipos_mul(al, ah, bl, bh):
    """Interval product when BOTH operands are nonnegative (al, bl >= 0):
    2 products instead of 4."""
    return dn(al * bl), up(ah * bh)


def sincos_pt_iv(xl, xh, K=10):
    """(sin_lo, sin_hi, cos_lo, cos_hi) enclosing sin/cos over THIN
    intervals [xl, xh] (width ~ulps): hull of the two endpoint
    enclosures, plus Lipschitz-1 widening by the interval width."""
    a = sincos_pt(xl, K=K)
    b = sincos_pt(xh, K=K)
    w = up(xh - xl)
    return (np.maximum(dn(np.minimum(a[0], b[0]) - w), -1.0),
            np.minimum(up(np.maximum(a[1], b[1]) + w), 1.0),
            np.maximum(dn(np.minimum(a[2], b[2]) - w), -1.0),
            np.minimum(up(np.maximum(a[3], b[3]) + w), 1.0))


def sincos_pt(x, K=10):
    """(sin_lo, sin_hi, cos_lo, cos_hi) for float array x (any real)."""
    x = np.asarray(x, dtype=np.float64)
    q = np.floor(x / (math.pi / 2.0) + 0.5)
    # y = x - q*pi/2, as an interval (q exact small int, pi/2 interval)
    ql, qh = imul(q, q, HPI_L, HPI_H)
    yl, yh = isub(x, x, ql, qh)
    # |y| <= pi/4 + q*ulp slack; assert the slack is tiny
    if np.any(np.abs(yl) > 0.7855) or np.any(np.abs(yh) > 0.7855):
        raise FloatingPointError("sincos_pt: reduction out of range")
    sl, sh, cl, ch = _sincos_core(yl, yh, K=K)
    qm = np.mod(q, 4.0)
    SL = np.where(qm == 0, sl, np.where(qm == 1, cl,
                  np.where(qm == 2, -sh, -ch)))
    SH = np.where(qm == 0, sh, np.where(qm == 1, ch,
                  np.where(qm == 2, -sl, -cl)))
    CL = np.where(qm == 0, cl, np.where(qm == 1, -sh,
                  np.where(qm == 2, -ch, sl)))
    CH = np.where(qm == 0, ch, np.where(qm == 1, -sl,
                  np.where(qm == 2, -cl, sh)))
    return SL, SH, CL, CH


def isin_iv(xl, xh):
    """sin over interval [xl, xh]: endpoint series + Lipschitz-1 widening."""
    s1l, s1h, _, _ = sincos_pt(xl)
    s2l, s2h, _, _ = sincos_pt(xh)
    w = up(xh - xl)
    lo = np.maximum(dn(np.minimum(s1l, s2l) - w), -1.0)
    hi = np.minimum(up(np.maximum(s1h, s2h) + w), 1.0)
    return lo, hi


def icos_iv(xl, xh):
    c1 = sincos_pt(xl)
    c2 = sincos_pt(xh)
    w = up(xh - xl)
    lo = np.maximum(dn(np.minimum(c1[2], c2[2]) - w), -1.0)
    hi = np.minimum(up(np.maximum(c1[3], c2[3]) + w), 1.0)
    return lo, hi


def _asin_core(xl, xh, K=None):
    """asin enclosure for 0 <= x <= 0.7072 (series, positive terms).

    With K terms the tail is bounded rigorously: term ratio
    t_{k+1}/t_k <= x^2 <= 0.50012, so tail <= t_K / (1 - 0.50012)
    <= 2.001 * c_K * 0.50012^K * 0.7072 (c_K the first omitted coeff)."""
    coeffs = _ASIN_C if K is None else _ASIN_C[:K]
    s2l, s2h = imul(xl, xh, xl, xh)
    rl, rh = _poly_iv(coeffs, s2l, s2h)
    rl, rh = imul(xl, xh, rl, rh)
    nK = len(coeffs)
    cK = _ASIN_C[nK][1] if nK < len(_ASIN_C) else _ASIN_C[-1][1]
    tail = up(2.001 * cK * (0.50012 ** nK) * 0.7072)
    return rl, up(rh + tail)


def asin_pt(x, K=None):
    """asin enclosure for float array x in [-1, 1] (clamped at 1e-14).
    K: series terms (None = full table, ~1e-17; K = 16 gives ~4e-7
    enclosure width at a quarter of the cost -- used only where the
    consumer's tolerance dwarfs it)."""
    x = np.asarray(x, dtype=np.float64)
    if np.any(np.abs(x) > 1.0 + 1e-14):
        raise FloatingPointError("asin_pt: out of domain")
    x = np.clip(x, -1.0, 1.0)
    ax = np.abs(x)
    big = ax > 0.7071
    # core branch
    cl, ch = _asin_core(np.where(big, 0.0, ax), np.where(big, 0.0, ax), K)
    # reduction branch: asin(a) = pi/2 - 2*asin(sqrt((1-a)/2)), a in (.7071, 1]
    tl, th = isub(np.float64(1.0), np.float64(1.0),
                  np.where(big, ax, 0.0), np.where(big, ax, 0.0))
    tl, th = imul(tl, th, np.float64(0.5), np.float64(0.5))
    sl, sh = isqrt(tl, th)
    il, ih = _asin_core(sl, sh, K)
    il, ih = imul(il, ih, np.float64(2.0), np.float64(2.0))
    bl, bh = isub(HPI_L, HPI_H, il, ih)
    lo = np.where(big, bl, cl)
    hi = np.where(big, bh, ch)
    lo, hi = np.where(x < 0, -hi, lo), np.where(x < 0, -lo, hi)
    return lo, hi


def iasin_iv(xl, xh, K=None):
    """asin over an interval: monotone, endpoint evaluation."""
    l1, _ = asin_pt(np.clip(xl, -1.0, 1.0), K)
    _, h2 = asin_pt(np.clip(xh, -1.0, 1.0), K)
    return l1, h2


def iacos_iv(xl, xh):
    al, ah = iasin_iv(xl, xh)
    return isub(HPI_L, HPI_H, al, ah)


# ------------------------------------------------------------- theta m<=3
def th2_iv(rl, rh, K=None):
    """theta_2 over an interval of correlations: 1/4 + asin(rho)/(2 pi)."""
    al, ah = iasin_iv(rl, rh, K)
    ml, mh = imul(al, ah, INV2PI_L, INV2PI_H)
    return iadd(ml, mh, np.float64(0.25), np.float64(0.25))


def th3_iv(r12, r13, r23, K=None):
    """theta_3 over intervals: 1/8 + (asin+asin+asin)/(4 pi).  Each r is
    an (lo, hi) pair (arrays ok)."""
    al, ah = iasin_iv(*r12, K=K)
    bl, bh = iasin_iv(*r13, K=K)
    cl, ch = iasin_iv(*r23, K=K)
    sl, sh = iadd(*iadd(al, ah, bl, bh), cl, ch)
    ml, mh = imul(sl, sh, INV4PI_L, INV4PI_H)
    return iadd(ml, mh, np.float64(0.125), np.float64(0.125))


# ------------------------------------------------- interval Cholesky (PD)
def chol_pd_cert(G):
    """True iff the exact symmetric matrix G (float entries, taken exactly)
    is certified positive definite by interval Cholesky."""
    m = G.shape[0]
    L = [[(np.float64(0.0), np.float64(0.0))] * m for _ in range(m)]
    for j in range(m):
        dl, dh = np.float64(G[j, j]), np.float64(G[j, j])
        for k in range(j):
            sq = imul(*L[j][k], *L[j][k])
            dl, dh = isub(dl, dh, *sq)
        if dl <= 0.0:
            return False
        L[j][j] = isqrt(dl, dh)
        for i in range(j + 1, m):
            sl, sh = np.float64(G[i, j]), np.float64(G[i, j])
            for k in range(j):
                pr = imul(*L[i][k], *L[j][k])
                sl, sh = isub(sl, sh, *pr)
            L[i][j] = idiv(sl, sh, *L[j][j])
    return True


def equi_psd_exact(c, m):
    """Exact PSD test of (1-c)I + cJ: eigenvalues 1-c and 1+(m-1)c.
    c must be a float (an exact binary rational); Fraction is exact."""
    assert isinstance(c, float) and isinstance(m, int)
    fc = fractions.Fraction(c)
    assert isinstance(fc, fractions.Fraction)
    return fractions.Fraction(1) - fc >= 0 and \
        fractions.Fraction(1) + (m - 1) * fc >= 0


# --------------------------------------------------- Plackett integrands
def _pairs(m):
    return list(itertools.combinations(range(m), 2))


def _phi2_iv(al, ah):
    """phi2(0,0;a) = 1/(2 pi sqrt(1-a^2)) over interval a, |a| < 1."""
    s2l, s2h = imul(al, ah, al, ah)
    ol, oh = isub(np.float64(1.0), np.float64(1.0), s2l, s2h)
    if np.any(ol <= 0.0):
        raise FloatingPointError("phi2: |a| reaches 1")
    ql, qh = isqrt(ol, oh)
    return idiv(INV2PI_L, INV2PI_H, ql, qh)


def _schur_entry(Tl, Th, rho_xy, rho_xi, rho_xj, rho_yi, rho_yj,
                 al, ah, Dl, Dh, diag):
    """Interval Schur-complement entry sigma_xy of the conditional Gram
    given the pair (i, j) pinned at 0, along the path G(t):
      off-diag: t*rho_xy - (t^2 rho_xi rho_yi + t^2 rho_xj rho_yj
                 - a t^2 (rho_xi rho_yj + rho_xj rho_yi)) / D
      diag:     1        - (same with y = x).
    a = t*rho_ij, D = 1 - a^2.  All (lo, hi) interval pairs; rho_* floats.
    """
    txl, txh = imul(Tl, Th, np.float64(rho_xi), np.float64(rho_xi))
    tyl, tyh = imul(Tl, Th, np.float64(rho_yi), np.float64(rho_yi))
    p1 = imul(txl, txh, tyl, tyh)
    txl2, txh2 = imul(Tl, Th, np.float64(rho_xj), np.float64(rho_xj))
    tyl2, tyh2 = imul(Tl, Th, np.float64(rho_yj), np.float64(rho_yj))
    p2 = imul(txl2, txh2, tyl2, tyh2)
    c1 = imul(txl, txh, tyl2, tyh2)
    c2 = imul(txl2, txh2, tyl, tyh)
    cs = iadd(*c1, *c2)
    acs = imul(al, ah, *cs)
    num = isub(*iadd(*p1, *p2), *acs)
    q = idiv(*num, Dl, Dh)
    if diag:
        return isub(np.float64(1.0), np.float64(1.0), *q)
    base = imul(Tl, Th, np.float64(rho_xy), np.float64(rho_xy))
    return isub(*base, *q)


def _cond_corr(sxx, syy, sxy):
    """Conditional correlation interval from Schur entries; sound fallback
    to [-1, 1] where a variance interval touches 0 (the true value is a
    correlation, so [-1, 1] always encloses it)."""
    ok = (sxx[0] > 0.0) & (syy[0] > 0.0)
    vl, vh = imul(*sxx, *syy)
    # v2 (clamp census sibling 2): on ok rows the variance product's
    # lower end is a product of two positive lows -- ASSERT rather than
    # silently floor a denominator (a binding floor would narrow)
    if np.any(ok & (vl <= 0.0)):
        raise FloatingPointError("_cond_corr: positive variance product "
                                 "underflowed -- refusing to floor a "
                                 "denominator")
    vl = np.where(ok, vl, 1.0)
    vh = np.where(ok, vh, 1.0)
    ql, qh = isqrt(vl, vh)
    if np.any(ok & (ql <= 0.0)):
        raise FloatingPointError("_cond_corr: sqrt lower end nonpositive")
    ql = np.where(ok, ql, 1.0)
    nl = np.where(ok, sxy[0], 0.0)
    nh = np.where(ok, sxy[1], 0.0)
    rl, rh = idiv(nl, nh, ql, qh)
    rl = np.where(ok, np.maximum(rl, -1.0), -1.0)
    rh = np.where(ok, np.minimum(rh, 1.0), 1.0)
    return rl, rh


def _plackett_sum_m4(R, Tl, Th):
    """SUM over the 6 pairs of rho_ij * phi2 * th2(cond) for m = 4.
    R: (B, 6) pair correlations (order: pairs of range(4) lex).
    Tl, Th: (n,) subinterval ends.  Returns (B, n) interval arrays."""
    pr = _pairs(4)
    pidx = {p: k for k, p in enumerate(pr)}
    B = R.shape[0]
    n = Tl.shape[0]
    outl = np.zeros((B, n))
    outh = np.zeros((B, n))
    Tl2 = Tl[None, :]
    Th2 = Th[None, :]
    for k, (i, j) in enumerate(pr):
        rho = R[:, k][:, None]                      # (B, 1)
        al, ah = imul(Tl2, Th2, rho, rho)
        Dl, Dh = isub(np.float64(1.0), np.float64(1.0), *imul(al, ah, al, ah))
        if np.any(Dl <= 0.0):
            raise FloatingPointError("m4: path correlation reaches 1")
        ph = _phi2_iv(al, ah)
        kk, ll = [x for x in range(4) if x not in (i, j)]
        g = lambda x, y: R[:, pidx[(min(x, y), max(x, y))]][:, None]
        sxx = _schur_entry(Tl2, Th2, None, g(kk, i), g(kk, j), g(kk, i),
                           g(kk, j), al, ah, Dl, Dh, True)
        syy = _schur_entry(Tl2, Th2, None, g(ll, i), g(ll, j), g(ll, i),
                           g(ll, j), al, ah, Dl, Dh, True)
        sxy = _schur_entry(Tl2, Th2, g(kk, ll), g(kk, i), g(kk, j),
                           g(ll, i), g(ll, j), al, ah, Dl, Dh, False)
        rl, rh = _cond_corr(sxx, syy, sxy)
        t2 = th2_iv(rl, rh, K=16)
        term = imul(*imul(rho, rho, *ph), *t2)
        outl, outh = iadd(outl, outh, *term)
    return outl, outh


def _plackett_sum_m5(R, Tl, Th):
    """Same as _plackett_sum_m4 at m = 5 (10 pairs, th3 conditionals)."""
    pr = _pairs(5)
    pidx = {p: k for k, p in enumerate(pr)}
    B = R.shape[0]
    n = Tl.shape[0]
    outl = np.zeros((B, n))
    outh = np.zeros((B, n))
    Tl2 = Tl[None, :]
    Th2 = Th[None, :]
    for k, (i, j) in enumerate(pr):
        rho = R[:, k][:, None]
        al, ah = imul(Tl2, Th2, rho, rho)
        Dl, Dh = isub(np.float64(1.0), np.float64(1.0), *imul(al, ah, al, ah))
        if np.any(Dl <= 0.0):
            raise FloatingPointError("m5: path correlation reaches 1")
        ph = _phi2_iv(al, ah)
        rest = [x for x in range(5) if x not in (i, j)]
        g = lambda x, y: R[:, pidx[(min(x, y), max(x, y))]][:, None]
        sd = {}
        for x in rest:
            sd[x] = _schur_entry(Tl2, Th2, None, g(x, i), g(x, j), g(x, i),
                                 g(x, j), al, ah, Dl, Dh, True)
        cc = {}
        for x, y in itertools.combinations(rest, 2):
            sxy = _schur_entry(Tl2, Th2, g(x, y), g(x, i), g(x, j),
                               g(y, i), g(y, j), al, ah, Dl, Dh, False)
            cc[(x, y)] = _cond_corr(sd[x], sd[y], sxy)
        r3 = list(cc.values())
        t3 = th3_iv(r3[0], r3[1], r3[2], K=16)
        term = imul(*imul(rho, rho, *ph), *t3)
        outl, outh = iadd(outl, outh, *term)
    return outl, outh


def _integrate_adaptive(sumfun, R, tol, n0=64, nmax=1 << 14):
    """Enclose INT_0^1 sumfun(R, t) dt per batch row by uniform interval
    Riemann sums, doubling n until every row's width <= tol or nmax."""
    B = R.shape[0]
    n = n0
    while True:
        ts = np.linspace(0.0, 1.0, n + 1)
        Tl, Th = ts[:-1], ts[1:]
        fl, fh = sumfun(R, Tl, Th)
        w = np.diff(ts)[None, :]
        cl, ch = imul(fl, fh, w, w)
        Il = np.array([dirsum_lo(cl[b]) for b in range(B)])
        Ih = np.array([dirsum_hi(ch[b]) for b in range(B)])
        if np.all(Ih - Il <= tol) or n >= nmax:
            return Il, Ih, n
        n *= 2


_TH_CACHE = {}

# v2: theta6 Lipschitz-gate activity counters (printed per phase so the
# gate's firing is visible and the check can fail -- thetaread1's
# requirement on GAP-1's fix)
CAP_STATS = {"hulls": 0, "v2_gated": 0, "pd_fail": 0, "v1_cap": 0}


def cap_stats_line():
    return (f"theta6 Lipschitz-gate activity: hulls {CAP_STATS['hulls']}, "
            f"sent to crude by the amax<=0.999 gate {CAP_STATS['v2_gated']}"
            f", PD-fail crude rows {CAP_STATS['pd_fail']}, rows where "
            f"v1's 0.9999 cap WOULD have fired {CAP_STATS['v1_cap']}")


def theta_point(G, tol=None):
    """Certified enclosure (lo, hi) of theta(G) for an exact float PSD
    matrix G, m = G.shape[0] <= 6.  Dispatch per m; cached."""
    m = G.shape[0]
    key = (m, G.tobytes(), tol)
    if key in _TH_CACHE:
        return _TH_CACHE[key]
    if m == 1:
        out = (0.5, 0.5)
    elif m == 2:
        r = np.float64(G[0, 1])
        l, h = th2_iv(r, r)
        out = (float(l), float(h))
    elif m == 3:
        r = [(np.float64(G[i, j]), np.float64(G[i, j]))
             for i, j in _pairs(3)]
        l, h = th3_iv(r[0], r[1], r[2])
        out = (float(l), float(h))
    elif m in (4, 5):
        pr = _pairs(m)
        R = np.array([[G[i, j] for i, j in pr]])
        fun = _plackett_sum_m4 if m == 4 else _plackett_sum_m5
        tol = tol or (2e-5 if m == 4 else 5e-5)
        Il, Ih, _ = _integrate_adaptive(fun, R, tol)
        base_l, base_h = _ratio_iv(1, 2 ** m)
        out = (float(max(0.0, dn(base_l + Il[0]))),
               float(min(1.0, up(base_h + Ih[0]))))
    elif m == 6:
        out = theta6_point(G, tol_outer=(tol or 2e-3))
    else:
        raise ValueError("theta_point: m > 6 is out of this lane's scope")
    _TH_CACHE[key] = out
    return out


def th4_batch(Rs, n):
    """Fixed-n enclosures of theta4 for a batch of pair-correlation rows
    Rs (B, 6).  Returns (lo, hi) arrays (B,)."""
    ts = np.linspace(0.0, 1.0, n + 1)
    Tl, Th = ts[:-1], ts[1:]
    fl, fh = _plackett_sum_m4(Rs, Tl, Th)
    w = np.diff(ts)[None, :]
    cl, ch = imul(fl, fh, w, w)
    B = Rs.shape[0]
    Il = np.array([dirsum_lo(cl[b]) for b in range(B)])
    Ih = np.array([dirsum_hi(ch[b]) for b in range(B)])
    bl, bh = _ratio_iv(1, 16)
    return np.maximum(0.0, dn(bl + Il)), np.minimum(1.0, up(bh + Ih))


def theta6_point(G, tol_outer=2e-3, n_inner=128):
    """Certified theta_6 by the outer Plackett path with inner theta4
    midpoint + Lipschitz enclosures (module docstring).  Exact float G."""
    pr = _pairs(6)
    pidx = {p: k for k, p in enumerate(pr)}
    rho_all = np.array([G[i, j] for i, j in pr])
    n = 64 if QUICK else 128
    best = None
    while True:
        ts = np.linspace(0.0, 1.0, n + 1)
        Tl, Th = ts[:-1], ts[1:]
        totl = np.zeros(n)
        toth = np.zeros(n)
        # build all conditional 4x4 interval Grams: (15 pairs x n)
        mids = []
        hws = []
        phis = []
        crude_hi = []
        for k, (i, j) in enumerate(pr):
            rho = np.float64(rho_all[k])
            al, ah = imul(Tl, Th, rho, rho)
            Dl, Dh = isub(np.float64(1.0), np.float64(1.0),
                          *imul(al, ah, al, ah))
            if np.any(Dl <= 0.0):
                raise FloatingPointError("m6: path correlation reaches 1")
            phis.append(_phi2_iv(al, ah))
            rest = [x for x in range(6) if x not in (i, j)]
            g = lambda x, y: np.float64(G[min(x, y), max(x, y)])
            ent_l = np.zeros((n, 4, 4))
            ent_h = np.zeros((n, 4, 4))
            for a2 in range(4):
                x = rest[a2]
                sl, sh = _schur_entry(Tl, Th, None, g(x, i), g(x, j),
                                      g(x, i), g(x, j), al, ah, Dl, Dh,
                                      True)
                ent_l[:, a2, a2] = sl
                ent_h[:, a2, a2] = sh
            for a2, b2 in itertools.combinations(range(4), 2):
                x, y = rest[a2], rest[b2]
                sl, sh = _schur_entry(Tl, Th, g(x, y), g(x, i), g(x, j),
                                      g(y, i), g(y, j), al, ah, Dl, Dh,
                                      False)
                ent_l[:, a2, b2] = ent_l[:, b2, a2] = sl
                ent_h[:, a2, b2] = ent_h[:, b2, a2] = sh
            # correlation-normalise the interval Gram (diag to 1):
            # corr_xy = sigma_xy / sqrt(sigma_xx sigma_yy)
            cl = np.zeros((n, 6))
            ch = np.zeros((n, 6))
            for q2, (a2, b2) in enumerate(_pairs(4)):
                num = (ent_l[:, a2, b2], ent_h[:, a2, b2])
                rl, rh = _cond_corr((ent_l[:, a2, a2], ent_h[:, a2, a2]),
                                    (ent_l[:, b2, b2], ent_h[:, b2, b2]),
                                    num)
                cl[:, q2] = rl
                ch[:, q2] = rh
            mids.append(np.clip(0.5 * (cl + ch), -1.0, 1.0))
            hws.append(up(0.5 * (ch - cl)))
            crude_hi.append(np.minimum(1.0, np.min(
                th2_iv(np.clip(ch, -1, 1), np.clip(ch, -1, 1))[1], axis=1)))
        # batch theta4 at all midpoints
        allmid = np.concatenate(mids, axis=0)           # (15 n, 6)
        t4l, t4h = th4_batch(allmid, n_inner)
        for k, (i, j) in enumerate(pr):
            rho = np.float64(rho_all[k])
            ml = t4l[k * n:(k + 1) * n].copy()
            mh = t4h[k * n:(k + 1) * n].copy()
            # PD-certify midpoints; fall back to crude where not
            hw = hws[k]
            ok = np.ones(n, dtype=bool)
            for row in range(n):
                M = np.eye(4)
                for q2, (a2, b2) in enumerate(_pairs(4)):
                    M[a2, b2] = M[b2, a2] = mids[k][row, q2]
                if not chol_pd_cert(M):
                    ok[row] = False
            # v2 GAP-1 fix: the Lipschitz transport
            # |dtheta4/dg_e| = phi2(g_e) theta2(cond) <= phi2(g_e)/2
            # is USED only where the midpoint is PD-certified AND the
            # UNCAPPED hull bound amax_raw <= 0.999 (so 1 - amax^2 >=
            # 1.998e-3, bounded away from 0 with no clamp needed);
            # every other row takes the sound crude enclosure.  Counts
            # are recorded so the gate's activity is printable (and a
            # v1-cap-would-have-fired count for the record).
            amax_raw = up(np.max(np.abs(mids[k]) + hw, axis=1))
            usable = ok & (amax_raw <= 0.999)
            CAP_STATS["hulls"] += int(n)
            CAP_STATS["v2_gated"] += int(np.sum(ok & (amax_raw > 0.999)))
            CAP_STATS["pd_fail"] += int(np.sum(~ok))
            CAP_STATS["v1_cap"] += int(np.sum(amax_raw > 0.9999))
            am = np.where(usable, amax_raw, 0.0)
            arg = dn(1.0 - up(am * am))
            if np.any(usable & (arg <= 1.9e-3)):
                raise FloatingPointError(
                    "theta6: Lipschitz argument left the gated range")
            root = dn(np.sqrt(np.maximum(arg, 1.9e-3)))
            lip = up(up(float(INV2PI_H) / root) * 0.5)
            spread = up(up(np.sum(hw, axis=1) * (1 + 1e-14)) * lip)
            ml = np.where(usable, np.maximum(0.0, dn(ml - spread)), 0.0)
            mh = np.where(usable, np.minimum(1.0, up(mh + spread)),
                          crude_hi[k])
            term = imul(*imul(np.float64(rho), np.float64(rho),
                              *phis[k]), ml, mh)
            totl, toth = iadd(totl, toth, *term)
        w = np.diff(ts)
        cl2, ch2 = imul(totl, toth, w, w)
        Il = dirsum_lo(cl2)
        Ih = dirsum_hi(ch2)
        bl, bh = _ratio_iv(1, 64)
        out = (float(max(0.0, dn(bl + Il))), float(min(1.0, up(bh + Ih))))
        best = out
        if out[1] - out[0] <= tol_outer or n >= (256 if QUICK else 512):
            return best
        n *= 2


# --------------------------------------------------------- box theta (T4)
def box_theta(m, glo, ghi, tol=None):
    """Certified (lo, hi, src_lo, src_hi) for theta over the Gram box
    {g_p in [glo_p, ghi_p]}, via Lemma T4 (Slepian corners), the
    equicorrelated envelope, and the subset bound.  glo/ghi: (npair,)
    float arrays, pair order lex."""
    npair = m * (m - 1) // 2
    # subset (crude pair) upper bound -- always available
    hi = 1.0
    for p in range(npair):
        _, h = th2_iv(np.float64(ghi[p]), np.float64(ghi[p]))
        hi = min(hi, float(h))
    src_hi = "subset"
    Chi = np.eye(m)
    for q, (i, j) in enumerate(_pairs(m)):
        Chi[i, j] = Chi[j, i] = ghi[q]
    if chol_pd_cert(Chi):
        th = theta_point(Chi, tol)
        if th[1] < hi:
            hi, src_hi = th[1], "corner"
    else:
        c = float(np.max(ghi))
        if equi_psd_exact(c, m) and abs(c) < 0.999:
            Gc = np.full((m, m), c)
            np.fill_diagonal(Gc, 1.0)
            th = theta_point(Gc, tol)
            if th[1] < hi:
                hi, src_hi = th[1], "envelope"
    lo, src_lo = 0.0, "zero"
    Clo = np.eye(m)
    for q, (i, j) in enumerate(_pairs(m)):
        Clo[i, j] = Clo[j, i] = glo[q]
    if chol_pd_cert(Clo):
        th = theta_point(Clo, tol)
        lo, src_lo = th[0], "corner"
    else:
        c = float(np.min(glo))
        if equi_psd_exact(c, m) and abs(c) < 0.999:
            Gc = np.full((m, m), c)
            np.fill_diagonal(Gc, 1.0)
            th = theta_point(Gc, tol)
            lo, src_lo = th[0], "envelope"
    return max(0.0, lo), min(1.0, hi), src_lo, src_hi


# =================================================== margin machinery
def scap_pt(x):
    """sigma_cap at d = 6 for thin float array x in [0, pi]: exact
    antiderivative (3x/8 - sin 2x/4 + sin 4x/32)/I6, interval."""
    x = np.asarray(x, dtype=np.float64)
    t1l, t1h = imul(x, x, np.float64(0.375), np.float64(0.375))
    s2 = sincos_pt(2.0 * x)   # 2x, 4x: power-of-two scalings, exact
    s4 = sincos_pt(4.0 * x)
    t2l, t2h = imul(s2[0], s2[1], np.float64(0.25), np.float64(0.25))
    t3l, t3h = imul(s4[0], s4[1], np.float64(1.0 / 32.0),
                    np.float64(1.0 / 32.0))
    nl, nh = isub(t1l, t1h, t2l, t2h)
    nl, nh = iadd(nl, nh, t3l, t3h)
    rl, rh = idiv(nl, nh, I6_L, I6_H)
    return np.maximum(rl, 0.0), np.minimum(rh, 1.0)


def c5_iv(cl, ch):
    """S^4 cap fraction as a function of c = cos(phi), interval input:
    (2/3 - c + c^3/3)/(4/3), decreasing in c; c in [-1, 1]."""
    cl = np.clip(cl, -1.0, 1.0)
    ch = np.clip(ch, -1.0, 1.0)
    c3 = imul(*imul(cl, ch, cl, ch), cl, ch)
    tl, th = imul(c3[0], c3[1], np.float64(1.0 / 3.0), np.float64(1.0 / 3.0))
    nl, nh = isub(np.float64(2.0 / 3.0), np.float64(2.0 / 3.0), cl, ch)
    nl, nh = iadd(nl, nh, tl, th)
    rl, rh = imul(nl, nh, np.float64(0.75), np.float64(0.75))
    return np.maximum(rl, 0.0), np.minimum(rh, 1.0)


def lens_cert(r_vals, gam, n_u):
    """Certified (lo, hi) arrays of lens(beta(r), gam) for thin floats
    r_vals; gam a thin float angle (radians).  Interval Riemann over
    u = beta * tau, tau in [0, 1] with n_u subintervals; where the
    denominator sin(gam) sin(u) is not bounded away from 0 (only near
    u = 0) the azimuth fraction falls back to the sound [0, 1]."""
    r = np.asarray(r_vals, dtype=np.float64)
    invl, invh = idiv(np.float64(1.0), np.float64(1.0), r, r)
    bl, bh = iasin_iv(np.minimum(invl, 1.0), np.minimum(invh, 1.0))
    cBl, cBh = icos_iv(bl, bh)
    sgl, sgh, cgl, cgh = sincos_pt(np.float64(gam))
    tau = np.linspace(0.0, 1.0, n_u + 1)
    acc_l = np.zeros_like(r)
    acc_h = np.zeros_like(r)
    CH = 4096
    for s0 in range(0, n_u, CH):
        s1 = min(s0 + CH, n_u)
        # node grid for this chunk (s1 - s0 subintervals, +1 nodes);
        # u = beta*tau in [0, pi/2], where sin is INCREASING and cos
        # DECREASING -- so per-subinterval enclosures come from the two
        # node values, with no Lipschitz widening (sound and tight).
        tn = tau[s0:s1 + 1][None, :]
        Unl, Unh = imul(bl[:, None], bh[:, None], tn, tn)
        NSL, NSH, NCL, NCH = sincos_pt_iv(Unl, Unh, K=7)
        sUl = np.maximum(NSL[:, :-1], 0.0)   # sin min at left node
        sUh = NSH[:, 1:]                     # sin max at right node
        cUl = NCL[:, 1:]                     # cos min at right node
        cUh = NCH[:, :-1]                    # cos max at left node
        s2l, s2h = ipos_mul(sUl, sUh, sUl, sUh)
        s4l, s4h = ipos_mul(s2l, s2h, s2l, s2h)
        numl, numh = isub(cBl[:, None], cBh[:, None],
                          *imul(cUl, cUh, cgl, cgh))
        denl, denh = imul(sUl, sUh, sgl, sgh)
        safe = denl > 1e-14
        denl_s = np.where(safe, denl, 1.0)
        denh_s = np.where(safe, denh, 1.0)
        p1, p2 = numl / denl_s, numl / denh_s
        p3, p4 = numh / denl_s, numh / denh_s
        cpl = dn(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)))
        cph = up(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))
        Fl, Fh = c5_iv(np.clip(cpl, -1.0, 1.0), np.clip(cph, -1.0, 1.0))
        Fl = np.where(safe, Fl, 0.0)
        Fh = np.where(safe, Fh, 1.0)
        gl, gh = ipos_mul(s4l, s4h, np.maximum(Fl, 0.0), Fh)
        t0 = tau[s0:s1][None, :]
        t1 = tau[s0 + 1:s1 + 1][None, :]
        wl, wh = ipos_mul(bl[:, None], bh[:, None],
                          *isub(t1, t1, t0, t0))
        cl2, ch2 = ipos_mul(gl, gh, wl, wh)
        nsub = cl2.shape[1]
        sl_row = np.sum(cl2, axis=1)
        el_row = nsub * EPSM * np.sum(np.abs(cl2), axis=1)
        sh_row = np.sum(ch2, axis=1)
        eh_row = nsub * EPSM * np.sum(np.abs(ch2), axis=1)
        acc_l = dn(acc_l + dn(sl_row - el_row))
        acc_h = up(acc_h + up(sh_row + eh_row))
    ll, lh = idiv(acc_l, acc_h, I6_L, I6_H)
    return np.maximum(ll, 0.0), np.minimum(lh, 1.0)


class GridC:
    """Certified r-grid on [1, sqrt2]: thin-float endpoints with interval
    values of s = scap(beta), sub = scap(alpha), w6 = r1^6 - r0^6."""

    def __init__(self, n_r):
        self.n_r = n_r
        self.r = np.linspace(1.0, SQRT2, n_r + 1)
        r0, r1 = self.r[:-1], self.r[1:]
        self.r0, self.r1 = r0, r1

        def r6_iv(x):
            sq = imul(x, x, x, x)
            cu = imul(*sq, x, x)
            return imul(*cu, *cu)

        c6h = r6_iv(r1)
        c6l = r6_iv(r0)
        self.w6 = isub(c6h[0], c6h[1], c6l[0], c6l[1])
        inv1 = idiv(np.float64(1.0), np.float64(1.0), r1, r1)
        inv1 = (np.minimum(inv1[0], 1.0), np.minimum(inv1[1], 1.0))
        inv0 = idiv(np.float64(1.0), np.float64(1.0), r0, r0)
        inv0 = (np.minimum(inv0[0], 1.0), np.minimum(inv0[1], 1.0))
        beta1 = iasin_iv(*inv1)
        beta0 = iasin_iv(*inv0)
        alpha1 = iacos_iv(*inv1)
        alpha0 = iacos_iv(*inv0)
        self.s_right = scap_pt_iv(beta1)     # s at r1 (minimal on cell)
        self.s_left = scap_pt_iv(beta0)      # s at r0 (maximal on cell)
        self.sub_right = scap_pt_iv(alpha1)  # sub at r1 (maximal on cell)
        self.sub_left = scap_pt_iv(alpha0)


def scap_pt_iv(x_iv):
    """scap over a thin interval (xl, xh): monotone increasing, endpoint
    evaluation."""
    xl, xh = x_iv
    l, _ = scap_pt(xl)
    _, h = scap_pt(xh)
    return l, h


_LENSC = {}


def lens_ends_cert(grid, gam, n_u):
    """(lens_hi at cell-left ends, lens_lo at cell-right ends) certified,
    cached by (n_r, gam, n_u).  Monotonicity in r (lens decreasing in r,
    derivation in the deliverable SS4) turns endpoint values into cell
    bounds."""
    key = (grid.n_r, float(gam), n_u)
    if key not in _LENSC:
        lo0, hi0 = lens_cert(grid.r0, gam, n_u)
        lo1, hi1 = lens_cert(grid.r1, gam, n_u)
        _LENSC[key] = (hi0, lo1)
        if len(_LENSC) > 6000:
            _LENSC.clear()
    return _LENSC[key]


BRANCH = {"a1": True, "dc": True, "bonf": True, "pairx": True}


def margin_box_cert(m, gam_lo, gam_hi, th_lo, th_hi, grid, n_u,
                    pair_exact=True, want_hi=False):
    """Certified (M_lo, M_hi | None) over the Gram box at stratum m.
    gam_lo/gam_hi: dicts pair -> radians (floats).  th_lo/th_hi: certified
    theta ends (floats).  Mirrors the prototype's corner-monotone
    structure with rigorous interval ingredients; each monotonicity
    (lens down in gamma and in r; s down, sub up in r; DC up in s, down
    in L) is derived in the deliverable and quoted per use."""
    pairs = _pairs(m)
    LH = {}
    LL = {}
    for p in pairs:
        hi0, _ = lens_ends_cert(grid, gam_lo[p], n_u)
        LH[p] = hi0
        if want_hi:
            _, lo1 = lens_ends_cert(grid, gam_hi[p], n_u)
            LL[p] = lo1
    s1_lo = grid.s_right[0]
    sub1_hi = grid.sub_right[1]
    Lj_hi = [up(sum(LH[p] for p in pairs if j in p) * (1 + 1e-14) +
                1e-300) for j in range(m)]
    u_branches = []
    if BRANCH["a1"]:
        u_branches.append(dn(dn(2.0 * dn((1.0 - th_hi) * s1_lo)) *
                             (1 - 1e-14)))
    if BRANCH["dc"] and m >= 2:
        dc = np.zeros_like(s1_lo)
        for Lj in Lj_hi:
            dc = dn(dc + dn(s1_lo * s1_lo * (1 - 1e-14)) /
                    up(s1_lo + Lj))
        u_branches.append(dc)
    if BRANCH["bonf"]:
        sL = up(sum(LH[p] for p in pairs) * (1 + 1e-14) + 1e-300)
        u_branches.append(dn(dn(m * s1_lo) - sL))
    if pair_exact and m == 2 and BRANCH["pairx"]:
        u_branches.append(dn(dn(2.0 * s1_lo) - LH[pairs[0]]))
    if m == 1:
        u_branches = [s1_lo]
    U_lo = u_branches[0]
    for ub2 in u_branches[1:]:
        U_lo = np.maximum(U_lo, ub2)
    S_lo = np.maximum(0.0, dn(U_lo - up(m * sub1_hi)))
    contrib = dn(S_lo * grid.w6[0] * (1 - 1e-14))
    I_lo = dirsum_lo(contrib)
    # M_lo = K6*(1 + I) - 2 + B6*th_lo, each step down-rounded; th_lo,
    # I_lo >= 0 and 1 + I > 0, so the K6 lower end is the right factor.
    th_lo = max(th_lo, 0.0)
    M_lo = dn(dn(dn(float(K6_L) * dn(1.0 + I_lo)) - 2.0)
              + dn(float(B6_L) * th_lo))
    if not want_hi:
        return float(M_lo), None
    s0_hi = grid.s_left[1]
    sub0_lo = grid.sub_left[0]
    Lj_lo = [dn(sum(LL[p] for p in pairs if j in p) * (1 - 1e-14))
             for j in range(m)]
    ub = [up(up(2.0 * up((1.0 - max(th_lo, 0.0)) * s0_hi)) *
             (1 + 1e-14))]
    if m >= 2:
        dch = np.zeros_like(s0_hi)
        for Lj in Lj_lo:
            den = dn(s0_hi + Lj)
            # v2 (clamp census sibling 3): s0_hi >= scap(beta(sqrt2)) > 0
            # and Lj >= -ulp, so the denominator is positive -- ASSERT
            # rather than floor (a binding floor would raise this upper
            # bound's denominator floor... i.e. narrow illegitimately)
            if np.any(den <= 0.0):
                raise FloatingPointError("margin want_hi: deCaen "
                                         "denominator nonpositive")
            dch = up(dch + up(s0_hi * s0_hi * (1 + 1e-14)) / den)
        ub.append(dch)
    sL2 = dn(sum(LL[p] for p in pairs) * (1 - 1e-14))
    ub.append(up(up(m * s0_hi) - sL2))
    if pair_exact and m == 2:
        ub.append(up(up(2.0 * s0_hi) - LL[pairs[0]]))
    if m == 1:
        ub = [s0_hi]
    U_hi = ub[0]
    for x in ub[1:]:
        U_hi = np.maximum(U_hi, x)
    S_hi = np.maximum(0.0, up(U_hi - dn(m * sub0_lo)))
    contribh = up(S_hi * grid.w6[1] * (1 + 1e-14))
    I_hi = dirsum_hi(contribh)
    M_hi = up(up(up(float(K6_H) * up(1.0 + I_hi)) - 2.0)
              + up(float(B6_H) * th_hi))
    return float(M_lo), float(M_hi)


def wedge_iv(gam):
    """theta_2 = (pi - gamma)/(2 pi) for thin float gam: interval."""
    nl, nh = isub(PI_L, PI_H, np.float64(gam), np.float64(gam))
    return imul(nl, nh, INV2PI_L, INV2PI_H)


def theta_matching_iv(m, k):
    """gscope1's exact matching theta as an exact rational: with
    s = m - 2k, theta = 2^-(s+1) SUM_j C(s,j)/(k+j+1)."""
    s = m - 2 * k
    tot = fractions.Fraction(0)
    for j in range(s + 1):
        tot += fractions.Fraction(math.comb(s, j), k + j + 1)
    v = tot / (2 ** (s + 1))
    assert isinstance(v, fractions.Fraction)
    return v


def census_worst_gram():
    m = 10
    gam = {}
    for i, j in itertools.combinations(range(m), 2):
        gam[(i, j)] = math.radians(90.0) if (i // 2 == j // 2) \
            else math.radians(60.0)
    return m, gam


# ---------------------------------------------------------------- output
RES = None
LOG = None


def out(s=""):
    print(s)
    RES.write(s + "\n")
    RES.flush()


def log(s=""):
    print("[log]", s)
    LOG.write(s + "\n")
    LOG.flush()


def engine_hash():
    return hashlib.sha256(open(__file__, "rb").read()).hexdigest()[:16]


def header(title):
    out(f"# {title}")
    out(f"# generator: chain/thetacert1_theta_cert_v2.py  (v1 reviewed at 67862f5; v2 = the thetaread1-verdict repairs)")
    out(f"# ENGINE-HASH {engine_hash()}  (sha256[:16] of this file; "
        f"self-contained, imports: fractions/hashlib/itertools/math/sys/"
        f"time/numpy{'/mpmath(optional ruler)' if _HAVE_MP else ''})")
    out(f"# QUICK = {QUICK}")
    out("# hardware assumptions (H1) IEEE-754 correct rounding of double "
        "+ - * / sqrt; (H2) nextafter adjacency.  Certified paths are "
        "series/interval-based; libm transcendentals appear only in "
        "MC/diagnostic rulers and in gate-plant/diagnostic point "
        "COORDINATES (where any float is a valid point and the claim "
        "names the float, not the ideal angle).")


try:
    import mpmath  # optional, ruler only
    _HAVE_MP = True
except Exception:
    _HAVE_MP = False


def orientation_gate(grid, n_u):
    """Rule 19, both plants, every run; aborts on failure."""
    out("")
    out("== ORIENTATION GATE (rule 19; every run) ==")
    out("verdict inequality, in words: a box CERTIFIES when M_lo(box) > 0;")
    out("a floor claim F is VIOLATED when the two-sided bracket sits "
        "strictly below F.")
    fails = []
    thl, thh = wedge_iv(math.pi)
    Mlo, Mhi = margin_box_cert(2, {(0, 1): math.pi}, {(0, 1): math.pi},
                               float(max(thl, 0.0)), float(thh), grid,
                               n_u, want_hi=True)
    if Mlo > 0.0:
        fails.append("plant 1: antipodal m=2 cell (exact M = 0) CERTIFIED")
    out(f"plant 1 (m=2 antipodal, exact M = 0): M_lo = {Mlo:+.3e} -> "
        + ("NOT certified (gate fires correctly)" if Mlo <= 0 else
           "CERTIFIED (GATE FAILURE)"))
    m, gam = census_worst_gram()
    thv = theta_matching_iv(10, 5)
    th_l, th_h = _ratio_iv(thv.numerator, thv.denominator)
    _, Mhi2 = margin_box_cert(m, gam, gam, float(th_l), float(th_h),
                              grid, n_u, pair_exact=False, want_hi=True)
    if not (Mhi2 < 0.5):
        fails.append("plant 2: false floor 0.5 at census-worst NOT flagged")
    out(f"plant 2 (false floor +0.5 at census-worst m=10, exact theta "
        f"1/12): M_hi = {Mhi2:+.6f} < 0.5 -> "
        + ("VIOLATION detected" if Mhi2 < 0.5 else "NOT DETECTED "
           "(GATE FAILURE)"))
    if fails:
        out("ORIENTATION GATE FAILED: " + "; ".join(fails))
        out("ABORT.")
        sys.exit(1)
    out("orientation gate PASSED (both plants fired).")
    return Mlo, Mhi, Mhi2


def theta_mc(G, n=400_000, seed=1):
    """DEMOTED in-run ruler (STRAT24 ruling): Hoeffding-MC theta.
    Uses numpy RNG + libm -- never a verdict input."""
    m = G.shape[0]
    w, V = np.linalg.eigh(G)
    w = np.maximum(w, 0.0)
    E = (V * np.sqrt(w)) @ V.T
    rng = np.random.default_rng(seed)
    U = rng.standard_normal((n, m))
    hit = (U @ E.T <= 0.0).all(axis=1)
    p = float(hit.mean())
    eps = math.sqrt(math.log(2.0 / 1e-9) / (2.0 * n))
    return p, eps


def anchor_gate(name, encl, exact_num, exact_den, width_gate=0.02):
    """An exact anchor: the enclosure must CONTAIN the exact rational and
    EXCLUDE it +/- width_gate.  Both halves can fail.  Returns ok."""
    lo, hi = encl
    el, eh = _ratio_iv(exact_num, exact_den)
    contain = (lo <= el) and (hi >= eh)
    excl_up = hi < float(eh) + width_gate
    excl_dn = lo > float(el) - width_gate
    verdict = "PASS" if (contain and excl_up and excl_dn) else "FAIL"
    out(f"  {name}: enclosure [{lo:.9f}, {hi:.9f}] vs exact "
        f"{exact_num}/{exact_den} = {exact_num / exact_den:.9f} "
        f"width {hi - lo:.2e} -> contain={contain} "
        f"reject-false(+/-{width_gate})={excl_up and excl_dn}  {verdict}")
    return contain and excl_up and excl_dn


def gram_from_pairs(m, vals):
    G = np.eye(m)
    for q, (i, j) in enumerate(_pairs(m)):
        G[i, j] = G[j, i] = vals[q]
    return G


# ======================================================= PHASE: eval
def phase_eval():
    global RES, LOG
    RES = open("thetacert1_evaluator_v2.txt", "w")
    LOG = open("thetacert1_evaluator_v2.log", "w")
    t0 = time.time()
    header("thetacert1 evaluator battery -- the certified point-theta "
           "engine (Phase 2)")
    ok_all = True

    grid = GridC(100 if QUICK else 200)
    n_u_gate = 500 if QUICK else 2000
    orientation_gate(grid, n_u_gate)

    if _HAVE_MP:
        out("")
        out("== INTERVAL LIBRARY vs mpmath (50 dps), containment gate ==")
        mpmath.mp.dps = 50
        rng = np.random.default_rng(20260817)
        xs = rng.uniform(0.0, math.pi, 400)
        bad = 0
        wmax = 0.0
        for x in xs:
            sl, sh, cl, ch = sincos_pt(np.float64(x))
            sv = float(mpmath.sin(mpmath.mpf(repr(float(x)))))
            cv = float(mpmath.cos(mpmath.mpf(repr(float(x)))))
            if not (sl - 1e-17 <= sv <= sh + 1e-17):
                bad += 1
            if not (cl - 1e-17 <= cv <= ch + 1e-17):
                bad += 1
            wmax = max(wmax, float(sh - sl), float(ch - cl))
        ys = rng.uniform(-1.0, 1.0, 400)
        for y in ys:
            al, ah = asin_pt(np.float64(y))
            av = float(mpmath.asin(mpmath.mpf(repr(float(y)))))
            if not (al - 1e-17 <= av <= ah + 1e-17):
                bad += 1
            wmax = max(wmax, float(ah - al))
        out(f"scope: 400 sin/cos points on [0, pi] + 400 asin points on "
            f"[-1, 1]; containment failures: {bad}; max enclosure width "
            f"{wmax:.2e}")
        ok_all &= (bad == 0)
    else:
        out("mpmath unavailable: library containment ruler SKIPPED "
            "(stated; series remainders still rigorous by construction)")

    out("")
    out("== EXACT ANCHORS, m = 2..3 (closed forms; width gate 0.02) ==")
    ok_all &= anchor_gate("th2(0) = 1/4", th2_iv(np.float64(0.0),
                                                 np.float64(0.0)), 1, 4)
    ok_all &= anchor_gate("th2(1/2) = 1/3", th2_iv(np.float64(0.5),
                                                   np.float64(0.5)), 1, 3)
    ok_all &= anchor_gate("th2(-1/2) = 1/6", th2_iv(np.float64(-0.5),
                                                    np.float64(-0.5)), 1, 6)
    ok_all &= anchor_gate("th2(-1) = 0", th2_iv(np.float64(-1.0),
                                                np.float64(-1.0)), 0, 1)
    r = (np.float64(0.5), np.float64(0.5))
    ok_all &= anchor_gate("th3(Delta_3) = 1/4", th3_iv(r, r, r), 1, 4)
    ra = (np.float64(-1.0), np.float64(-1.0))
    rb = (np.float64(0.3), np.float64(0.3))
    rc = (np.float64(-0.3), np.float64(-0.3))
    ok_all &= anchor_gate("th3(antipodal pair + any) = 0",
                          th3_iv(ra, rb, rc), 0, 1)

    out("")
    out("== theta_4 (Plackett quadrature; exact th2 conditionals) ==")
    G = gram_from_pairs(4, [0.5] * 6)
    ok_all &= anchor_gate("th4(Delta_4) = 1/5 (equicorr 1/2 proof in "
                          "deliverable)", theta_point(G), 1, 5)
    G = gram_from_pairs(4, [0.0, 0.5, 0.5, 0.5, 0.5, 0.0])
    ok_all &= anchor_gate("th4(matching (4,2)) = 1/6 (gscope1)",
                          theta_point(G), 1, 6)
    # product anchor: block-diag pairs at rho = 0.3, -0.4:
    # exact = th2(0.3)*th2(-0.4) -- quadrature vs product of closed forms
    G = gram_from_pairs(4, [0.3, 0.0, 0.0, 0.0, 0.0, -0.4])
    l4, h4 = theta_point(G)
    a2 = th2_iv(np.float64(0.3), np.float64(0.3))
    b2 = th2_iv(np.float64(-0.4), np.float64(-0.4))
    pl, ph = imul(np.float64(a2[0]), np.float64(a2[1]),
                  np.float64(b2[0]), np.float64(b2[1]))
    okp = (l4 <= ph) and (h4 >= pl)
    out(f"  th4 product anchor th2(.3)*th2(-.4): quadrature "
        f"[{l4:.8f}, {h4:.8f}] vs closed-form product "
        f"[{float(pl):.8f}, {float(ph):.8f}] overlap={okp}")
    ok_all &= okp

    out("")
    out("== m = 3 identity-vs-quadrature (differing in KIND) ==")
    # Plackett quadrature for m=3 (conditional theta_1 = 1/2) vs th3 form
    def _sum_m3(R, Tl, Th):
        outl = np.zeros((R.shape[0], Tl.shape[0]))
        outh = outl.copy()
        for k in range(3):
            rho = R[:, k][:, None]
            al, ah = imul(Tl[None, :], Th[None, :], rho, rho)
            ph2 = _phi2_iv(al, ah)
            hl, hh = imul(*imul(rho, rho, *ph2), np.float64(0.5),
                          np.float64(0.5))
            outl, outh = iadd(outl, outh, hl, hh)
        return outl, outh
    for vals in ([0.5, 0.5, 0.5], [-0.3, 0.1, 0.4]):
        R = np.array([vals])
        Il, Ih, nq = _integrate_adaptive(_sum_m3, R, 2e-5)
        bl, bh = _ratio_iv(1, 8)
        ql, qh = float(dn(bl + Il[0])), float(up(bh + Ih[0]))
        rr = [(np.float64(v), np.float64(v)) for v in vals]
        fl, fh = th3_iv(*rr)
        agree = (ql <= float(fh)) and (qh >= float(fl))
        out(f"  G3{vals}: quadrature [{ql:.8f}, {qh:.8f}] (n={nq}) vs "
            f"linear identity [{float(fl):.8f}, {float(fh):.8f}] "
            f"overlap={agree}")
        ok_all &= agree

    out("")
    out("== theta_5 (Plackett; exact th3 conditionals) + T5 reduction ==")
    G = gram_from_pairs(5, [0.5] * 10)
    ok_all &= anchor_gate("th5(Delta_5) = 1/6", theta_point(G), 1, 6)
    # T5 odd-m linear reduction vs direct, at a generic PD Gram
    rng = np.random.default_rng(7)
    while True:
        V = rng.standard_normal((5, 6))
        V /= np.linalg.norm(V, axis=1, keepdims=True)
        Gr = V @ V.T
        if (Gr[np.triu_indices(5, 1)] <= 0.5).all() and \
                chol_pd_cert(np.asarray(Gr)):
            break
    d5 = theta_point(np.ascontiguousarray(Gr), tol=2e-4)
    accl, acch = np.float64(0.0), np.float64(0.0)
    for T in range(1, 5):
        for sub in itertools.combinations(range(5), T):
            GS = np.ascontiguousarray(np.asarray(Gr)[np.ix_(sub, sub)])
            tl, th = theta_point(GS, tol=2e-4)
            sgn = (-1) ** (T + 1)
            if sgn > 0:
                accl, acch = iadd(accl, acch, np.float64(tl),
                                  np.float64(th))
            else:
                accl, acch = isub(accl, acch, np.float64(tl),
                                  np.float64(th))
    redl = float(dn(0.5 * (1.0 - acch) * (1 - 1e-14)))
    redh = float(up(0.5 * (1.0 - accl) * (1 + 1e-14)))
    agree = (d5[0] <= redh) and (d5[1] >= redl)
    out(f"  th5 generic: direct [{d5[0]:.7f}, {d5[1]:.7f}] vs T5 "
        f"reduction [{redl:.7f}, {redh:.7f}] overlap={agree}")
    ok_all &= agree

    out("")
    out("== theta_6 (outer Plackett; inner th4 mid+Lipschitz) ==")
    G = gram_from_pairs(6, [0.5] * 15)
    t1 = time.time()
    ok_all &= anchor_gate("th6(Delta_6) = 1/7", theta_point(G), 1, 7,
                          width_gate=0.02)
    log(f"th6(Delta_6) wall {time.time() - t1:.1f} s")
    vals = []
    for i, j in _pairs(6):
        vals.append(0.0 if i // 2 == j // 2 else 0.5)
    G = gram_from_pairs(6, vals)
    t1 = time.time()
    ok_all &= anchor_gate("th6(matching (6,3)) = 1/8 (gscope1)",
                          theta_point(G), 1, 8, width_gate=0.02)
    log(f"th6(matching) wall {time.time() - t1:.1f} s")
    vals = []
    for i, j in _pairs(6):
        vals.append(0.5 if (i < 3) == (j < 3) else 0.0)
    G = gram_from_pairs(6, vals)
    ok_all &= anchor_gate("th6(Delta_3 (+) Delta_3) = 1/16 (product)",
                          theta_point(G), 1, 16, width_gate=0.02)

    out("")
    out("== T5 even-m identity at m = 6 (threshold-free ruler over the "
        "quadratures) ==")
    while True:
        V = rng.standard_normal((6, 6))
        V /= np.linalg.norm(V, axis=1, keepdims=True)
        Gr = V @ V.T
        if (Gr[np.triu_indices(6, 1)] <= 0.5).all() and \
                chol_pd_cert(np.asarray(Gr)):
            break
    accl, acch = np.float64(0.0), np.float64(0.0)
    t1 = time.time()
    for T in range(1, 6):
        for sub in itertools.combinations(range(6), T):
            GS = np.ascontiguousarray(np.asarray(Gr)[np.ix_(sub, sub)])
            tl, th = theta_point(GS, tol=(5e-4 if T == 4 else 8e-4))
            if (-1) ** (T + 1) > 0:
                accl, acch = iadd(accl, acch, np.float64(tl),
                                  np.float64(th))
            else:
                accl, acch = isub(accl, acch, np.float64(tl),
                                  np.float64(th))
    okid = (float(accl) <= 1.0) and (float(acch) >= 1.0)
    out(f"  SUM_(proper T) (-1)^(|T|+1) theta(G_T) = 1 exactly; computed "
        f"[{float(accl):.7f}, {float(acch):.7f}] contains 1: {okid} "
        f"(exercises th4 x15 and th5 x6 against an identity)")
    log(f"T5-m6 identity wall {time.time() - t1:.1f} s")
    ok_all &= okid

    out("")
    out("== DEMOTED MC ruler (Hoeffding; reported, never a verdict "
        "input) ==")
    for name, G in (("Delta_4", gram_from_pairs(4, [0.5] * 6)),
                    ("generic m=5", np.asarray(Gr)[np.ix_(range(5),
                                                          range(5))]),
                    ("Delta_6", gram_from_pairs(6, [0.5] * 15))):
        G = np.ascontiguousarray(G)
        p, eps = theta_mc(G, n=200_000 if QUICK else 1_000_000, seed=11)
        lo, hi = theta_point(G)
        overlap = (lo <= p + eps) and (hi >= p - eps)
        out(f"  {name}: certified [{lo:.6f}, {hi:.6f}] vs MC {p:.6f} "
            f"+/- {eps:.6f} (conf 1-1e-9) overlap={overlap}")

    out("")
    out(cap_stats_line())
    out("")
    out(f"== VERDICT: evaluator battery "
        f"{'PASSED -- all gates fired and held' if ok_all else 'FAILED'} ==")
    out("scope of this verdict: the anchors, identities, products, "
        "containment sweeps and MC rows PRINTED ABOVE -- nothing else.")
    log(f"phase eval total wall {time.time() - t0:.1f} s")
    if not ok_all:
        out("ABORT: battery failure.")
        sys.exit(1)
    RES.close()
    LOG.close()


# ======================================================= PHASE: m23
def m2_top_boundary_cert():
    """Certify the sweep top covers the stratum: delta0(6) > 42.1 deg,
    i.e. cos(21.05 deg)^-6 < 1 + B/(2K)  (INTCORE's delta0 =
    2 acos((1 + B/2K)^(-1/6)); cos^-6 increasing on (0, 90) deg), so
    180 - delta0 < 137.9 deg, a full 0.1 deg below the sweep top --
    which swallows every endpoint-rounding quibble.  v2: the angle is
    DERIVED FROM THE PI INTERVAL (21.05 deg = 421 pi/3600), no libm
    call on this certified path; evaluated as a genuine interval."""
    num_l, num_h = imul(np.float64(421.0), np.float64(421.0), PI_L, PI_H)
    xl, xh = idiv(num_l, num_h, np.float64(3600.0), np.float64(3600.0))
    _, _, cl, ch = sincos_pt_iv(xl, xh)
    c2 = imul(cl, ch, cl, ch)
    c3 = imul(*c2, cl, ch)
    c6 = imul(*c3, *c3)
    lhs_l, lhs_h = idiv(np.float64(1.0), np.float64(1.0), *c6)
    tw = imul(np.float64(2.0), np.float64(2.0), K6_L, K6_H)
    rat = idiv(B6_L, B6_H, *tw)
    rhs_l, rhs_h = iadd(np.float64(1.0), np.float64(1.0), *rat)
    ok = float(lhs_h) < float(rhs_l)
    out(f"boundary certificate (v2, angle = 421*pi/3600 = 21.05 deg "
        f"derived from the pi interval): cos(21.05deg)^-6 in "
        f"[{float(lhs_l):.6f}, {float(lhs_h):.6f}] < 1 + B/2K in "
        f"[{float(rhs_l):.6f}, {float(rhs_h):.6f}] -> "
        f"delta0(6) > 42.1deg: {ok}")
    out("hence the m = 2 (CORE) stratum boundary 180 - delta0(6) < "
        "137.9 deg -- a 0.1-deg margin below the sweep top near 138 "
        "deg, so no endpoint rounding can open a gap; certifying "
        "gamma in [60, 138] deg COVERS the stratum (overlap with "
        "(BL)'s wedge is harmless; undercoverage would not be).")
    return ok


def sweep_m2_cert(grid_c, grid_f, n_u_c, n_u_f, depth_max=42):
    # v2: endpoints tied to the pi interval, no libm on this certified
    # path.  Start one ulp below a certified lower bound of pi/3, so
    # the CLOSED stratum end gamma = 60 deg exactly is covered; the top
    # must only exceed 137.9 deg = 1379 pi/1800 (the v2 boundary
    # certificate's bound), checked here explicitly.
    a = float(dn(idiv(PI_L, PI_H, np.float64(3.0), np.float64(3.0))[0]))
    b = math.radians(138.0)
    top_l, top_h = idiv(*imul(np.float64(1379.0), np.float64(1379.0),
                              PI_L, PI_H),
                        np.float64(1800.0), np.float64(1800.0))
    if not (b > float(top_h)):
        raise FloatingPointError("m2 sweep top does not clear 137.9 deg")
    stack = [(a, b, 0)]
    done, evals, residual = [], 0, []
    while stack:
        lo, hi, dep = stack.pop()
        thl = wedge_iv(hi)
        thh = wedge_iv(lo)
        Mlo, _ = margin_box_cert(2, {(0, 1): lo}, {(0, 1): hi},
                                 float(max(thl[0], 0.0)), float(thh[1]),
                                 grid_c, n_u_c)
        evals += 1
        if Mlo <= 0.0:
            Mlo, _ = margin_box_cert(2, {(0, 1): lo}, {(0, 1): hi},
                                     float(max(thl[0], 0.0)),
                                     float(thh[1]), grid_f, n_u_f)
            evals += 1
        if Mlo > 0.0:
            done.append((lo, hi, Mlo))
        elif dep >= depth_max or (hi - lo) < 1e-7:
            residual.append((lo, hi, Mlo))
        else:
            mid = 0.5 * (lo + hi)
            stack.append((lo, mid, dep + 1))
            stack.append((mid, hi, dep + 1))
    return done, evals, residual


def psd3_possible_iv(lo, hi):
    """Sound interval discard: enclosure of det3 = 1 + 2abc - a^2 - b^2
    - c^2 over the box; hi < 0 => no PSD Gram in the box."""
    prods = []
    for a in (lo[0], hi[0]):
        for b in (lo[1], hi[1]):
            for c in (lo[2], hi[2]):
                prods.append(a * b * c)
    abc_hi = up(max(prods))
    sq = 0.0
    for q in range(3):
        if not (lo[q] <= 0.0 <= hi[q]):
            sq = dn(sq + dn(min(lo[q] ** 2, hi[q] ** 2)))
    det_hi = up(1.0 + up(2.0 * abc_hi) - sq)
    return det_hi >= 0.0


def sweep_m3_cert(grid_c, grid_f, n_u_c, n_u_f, depth_max=60,
                  budget=600_000, grid_u=None, n_u_u=None):
    box0 = ((-1.0, -1.0, -1.0), (0.5, 0.5, 0.5))
    stack = [(box0[0], box0[1], 0)]
    n_cert = n_empty = n_sym = evals_c = evals_f = 0
    residual = []
    worst = math.inf
    strip = 0
    maxdep = 0
    pairs = _pairs(3)
    while stack:
        if evals_c + evals_f > budget:
            residual.append(("BUDGET", len(stack)))
            break
        lo, hi, dep = stack.pop()
        maxdep = max(maxdep, dep)
        if lo[0] > hi[1] or lo[1] > hi[2]:
            n_sym += 1
            continue
        if not psd3_possible_iv(lo, hi):
            n_empty += 1
            continue
        gam_lo = {p: float(iacos_iv(np.float64(hi[i]),
                                    np.float64(hi[i]))[0])
                  for i, p in enumerate(pairs)}
        gam_hi = {p: float(iacos_iv(np.float64(lo[i]),
                                    np.float64(lo[i]))[1])
                  for i, p in enumerate(pairs)}
        rlo = [(np.float64(lo[i]), np.float64(lo[i])) for i in range(3)]
        rhi = [(np.float64(hi[i]), np.float64(hi[i])) for i in range(3)]
        th_hi_f = th3_iv(rhi[0], rhi[1], rhi[2])[1]
        crude = min(float(th2_iv(np.float64(hi[i]),
                                 np.float64(hi[i]))[1]) for i in range(3))
        th_hi_v = min(float(th_hi_f), crude, 1.0)
        th_lo_v = max(0.0, float(th3_iv(rlo[0], rlo[1], rlo[2])[0]))
        Mlo, _ = margin_box_cert(3, gam_lo, gam_hi, th_lo_v, th_hi_v,
                                 grid_c, n_u_c)
        evals_c += 1
        if Mlo <= 0.0:
            Mlo, _ = margin_box_cert(3, gam_lo, gam_hi, th_lo_v, th_hi_v,
                                     grid_f, n_u_f)
            evals_f += 1
        if Mlo <= 0.0 and grid_u is not None and dep >= 8:
            Mlo, _ = margin_box_cert(3, gam_lo, gam_hi, th_lo_v, th_hi_v,
                                     grid_u, n_u_u)
            evals_f += 1
        if Mlo > 0.0:
            n_cert += 1
            worst = min(worst, Mlo)
            if lo[0] <= math.cos(math.radians(170.0)):
                strip += 1
        elif dep >= depth_max:
            residual.append((lo, hi, Mlo))
        else:
            i = int(np.argmax([hi[q] - lo[q] for q in range(3)]))
            mid = 0.5 * (lo[i] + hi[i])
            l2, h2 = list(lo), list(hi)
            h2[i] = mid
            stack.append((tuple(lo), tuple(h2), dep + 1))
            l2[i] = mid
            stack.append((tuple(l2), tuple(hi), dep + 1))
    return dict(n_cert=n_cert, n_empty=n_empty, n_sym=n_sym,
                evals_c=evals_c, evals_f=evals_f, residual=residual,
                worst=worst, strip=strip, maxdep=maxdep)


def rulers_r1_to_r4(grid, n_u):
    out("")
    out("== RULE-7 RULERS R1-R4 (specprice1's, re-run certified) ==")
    ok = True
    Ml, Mh = margin_box_cert(1, {}, {}, 0.5, 0.5, grid, n_u,
                             want_hi=True)
    out(f"R1 m=1 sausage identity: M in [{Ml:+.6f}, {Mh:+.6f}] (exact 0; "
        f"bracket must contain it)")
    ok &= (Ml <= 0.0 <= Mh)
    thl, thh = wedge_iv(math.pi)
    Ml, Mh = margin_box_cert(2, {(0, 1): math.pi}, {(0, 1): math.pi},
                             float(max(thl, 0.0)), float(thh), grid,
                             n_u, want_hi=True)
    out(f"R2 m=2 antipodal identity: M in [{Ml:+.6f}, {Mh:+.6f}] "
        f"(exact 0)")
    ok &= (Ml <= 0.0 <= Mh)
    G3 = gram_from_pairs(3, [0.5, 0.5, 0.5])
    tl, th = theta_point(G3)
    p, eps = theta_mc(G3, n=400_000, seed=3)
    out(f"R3 theta(Delta_3): certified [{tl:.6f}, {th:.6f}] (contains "
        f"1/4: {tl <= 0.25 <= th}), MC {p:.6f}+/-{eps:.4f}")
    ok &= (tl <= 0.25 <= th)
    m, gam = census_worst_gram()
    thv = theta_matching_iv(10, 5)
    tl2, th2v = _ratio_iv(thv.numerator, thv.denominator)
    Ml, Mh = margin_box_cert(m, gam, gam, float(tl2), float(th2v), grid,
                             n_u, pair_exact=False, want_hi=True)
    out(f"R4 census-worst e10r6q5m10 (exact theta 1/12): my bracket "
        f"[{Ml:+.6f}, {Mh:+.6f}]")
    out(f"   committed: enum1 +0.054225 | gscope1 +0.053412 | "
        f"soakstock2 +0.052607 (proximity check, reported not "
        f"thresholded: engines differ in quadrature family)")
    out(f"   bracket centre {(Ml + Mh) / 2:+.6f}; distance to enum1 "
        f"{abs((Ml + Mh) / 2 - 0.054225):.6f}")
    return ok


def phase_m23():
    global RES, LOG
    RES = open("thetacert1_m23_cert_v2.txt", "w")
    LOG = open("thetacert1_m23_cert_v2.log", "w")
    t0 = time.time()
    header("thetacert1 m = 2 / m = 3 strata at CERTIFIED grade "
           "(Phase 3; upgrades specprice1's prototype closures)")
    n_r_f, n_u_f = (150, 12000) if QUICK else (300, 40000)
    n_r_c, n_u_c = (100, 3000) if QUICK else (150, 6000)
    grid_f = GridC(n_r_f)
    grid_c = GridC(n_r_c)
    out(f"# grids: fine n_r = {n_r_f}, n_u = {n_u_f}; coarse n_r = "
        f"{n_r_c}, n_u = {n_u_c} (interval Riemann enclosures, O(1/n))")
    orientation_gate(grid_c, n_u_c)
    if not rulers_r1_to_r4(grid_f, n_u_f):
        out("RULER FAILURE -- ABORT.")
        sys.exit(1)

    out("")
    out("== m = 2 STRATUM, gamma in [60, 138] deg ==")
    ok_b = m2_top_boundary_cert()
    if not ok_b:
        out("boundary certificate FAILED -- ABORT")
        sys.exit(1)
    t1 = time.time()
    done, evals, resid = sweep_m2_cert(grid_c, grid_f, n_u_c, n_u_f)
    worst = min((M for _, _, M in done), default=float("nan"))
    out(f"segments certified: {len(done)}, box evaluations: {evals}, "
        f"residual segments: {len(resid)}")
    out(f"worst certified segment floor: {worst:+.6f}")
    for aa, bb, MM in resid[:10]:
        out(f"  RESIDUAL [{math.degrees(aa):.4f}, {math.degrees(bb):.4f}]"
            f" deg: M_lo = {MM:+.4f}")
    out(f"VERDICT m = 2 ('a box CERTIFIES when M_lo > 0'): "
        + ("STRATUM CERTIFIED -- every box floor > 0, gamma in [60, 138]"
           " deg covering [60, 180 - delta0(6)]"
           if not resid else "RESIDUAL REMAINS -- see rows"))
    log(f"[m2] wall {time.time() - t1:.1f} s, {evals} boxes")
    out("m = 2 point margins (two-sided, exact theta):")
    for gd in (60.0, 90.0, 120.0, 137.73, 138.0):
        g = math.radians(gd)
        thl, thh = wedge_iv(g)
        Ml, Mh = margin_box_cert(2, {(0, 1): g}, {(0, 1): g},
                                 float(max(thl, 0.0)), float(thh), grid_f,
                                 n_u_f, want_hi=True)
        out(f"  gamma = {gd:7.2f} deg: M in [{Ml:+.6f}, {Mh:+.6f}]")

    out("")
    out("== m = 3 STRATUM: full closed Gram moduli, quotient g12 <= g13 "
        "<= g23 (margin permutation-invariant), theta EXACT (T5 m=3 "
        "linear form) ==")
    t1 = time.time()
    n_r_u, n_u_u = (200, 30000) if QUICK else (400, 150000)
    grid_u = GridC(n_r_u)
    st = sweep_m3_cert(grid_c, grid_f, n_u_c, n_u_f, grid_u=grid_u,
                       n_u_u=n_u_u)
    out(f"boxes certified: {st['n_cert']}, PSD-empty discarded: "
        f"{st['n_empty']}, symmetry-skipped: {st['n_sym']}")
    out(f"coarse evaluations: {st['evals_c']}, fine retries: "
        f"{st['evals_f']}, max depth: {st['maxdep']}")
    out(f"worst certified box floor: {st['worst']:+.6f}")
    out(f"boxes certified while touching the antipodal locus (g12 <= "
        f"cos 170deg): {st['strip']}")
    nres = len([x for x in st['residual'] if x[0] != 'BUDGET'])
    out(f"residual boxes: {nres}")
    for row in st['residual'][:10]:
        if row[0] == "BUDGET":
            out(f"  BUDGET EXHAUSTED with {row[1]} boxes on stack")
        else:
            lo, hi, MM = row
            out(f"  RESIDUAL g_lo = {tuple(round(x, 4) for x in lo)}, "
                f"g_hi = {tuple(round(x, 4) for x in hi)}: "
                f"M_lo = {MM:+.4f}")
    out(f"VERDICT m = 3 ('a box CERTIFIES when M_lo > 0'): "
        + ("STRATUM CERTIFIED -- every retained box floor > 0"
           if nres == 0 and not any(x[0] == 'BUDGET'
                                    for x in st['residual'])
           else "NOT CLOSED -- see rows"))
    log(f"[m3] wall {time.time() - t1:.1f} s")

    out("")
    out("== BRANCH ABLATION (rule 10): committed U_D1p (A1+DC) alone ==")
    BRANCH.update(dict(a1=True, dc=True, bonf=False, pairx=False))
    d2, e2, r2 = sweep_m2_cert(grid_c, grid_f, n_u_c, n_u_f)
    st2 = sweep_m3_cert(grid_c, grid_f, n_u_c, n_u_f, grid_u=grid_u,
                        n_u_u=n_u_u)
    w2 = min((M for _, _, M in d2), default=float("nan"))
    nr3 = len([x for x in st2["residual"] if x[0] != "BUDGET"])
    out(f"  U_D1p only: m2 -> {len(d2)} segs, {len(r2)} residual, worst "
        f"{w2:+.4f}; m3 -> {st2['n_cert']} boxes, {nr3} residual, worst "
        f"{st2['worst']:+.4f}")
    out("  (the enlarged floor's added branches are accelerators, not "
        "load-bearing, if residuals stay 0 -- matching specprice1's "
        "prototype ablation)")
    BRANCH.update(dict(a1=True, dc=True, bonf=True, pairx=True))
    log(f"phase m23 total wall {time.time() - t0:.1f} s")
    out("")
    out(cap_stats_line())
    out("# END.  Timings in thetacert1_m23_cert_v2.log (rule 5).")
    RES.close()
    LOG.close()


# ======================================================= PHASE: m456
def psd_possible_general_iv(m, lo, hi):
    """Sound interval discard via 3x3 principal minors (as prototype,
    interval arithmetic)."""
    pairs = _pairs(m)
    idx = {p: k for k, p in enumerate(pairs)}
    for tri in itertools.combinations(range(m), 3):
        i, j, k = tri
        e = [idx[(i, j)], idx[(i, k)], idx[(j, k)]]
        lo3 = [lo[q] for q in e]
        hi3 = [hi[q] for q in e]
        if not psd3_possible_iv(lo3, hi3):
            return False
    return True


def sweep_m_cert(m, grid_c, grid_f, n_u_c, n_u_f, budget, depth_max=40,
                 theta_tol=None, grid_u=None, n_u_u=None):
    """Adaptive certified sweep of the full m-stratum Gram box
    [-1, 1/2]^C(m,2): crude subset-bound theta first, Slepian corner
    theta (T4 + the point engine) escalation on failure.  Tracks
    volumes; prints rule-13 cost columns for escalated boxes."""
    npair = m * (m - 1) // 2
    pairs = _pairs(m)
    lo0, hi0 = (-1.0,) * npair, (0.5,) * npair
    vol_tot = 1.5 ** npair
    stack = [(lo0, hi0, 0)]
    vol_cert = vol_empty = vol_resid = 0.0
    n_cert = n_empty = evals_c = evals_f = n_theta = 0
    worst = math.inf
    n_resid = 0
    budget_hit = False
    resid_rows = []
    esc_examples = []
    while stack:
        if evals_c + evals_f >= budget:
            budget_hit = True
            for lo, hi, _ in stack:
                vol_resid += math.prod(hi[q] - lo[q] for q in range(npair))
                n_resid += 1
            break
        lo, hi, dep = stack.pop()
        vol = math.prod(hi[q] - lo[q] for q in range(npair))
        if not psd_possible_general_iv(m, lo, hi):
            n_empty += 1
            vol_empty += vol
            continue
        gam_lo = {p: float(iacos_iv(np.float64(hi[q]),
                                    np.float64(hi[q]))[0])
                  for q, p in enumerate(pairs)}
        gam_hi = {p: float(iacos_iv(np.float64(lo[q]),
                                    np.float64(lo[q]))[1])
                  for q, p in enumerate(pairs)}
        th_hi_crude = min(float(th2_iv(np.float64(hi[q]),
                                       np.float64(hi[q]))[1])
                          for q in range(npair))
        Mlo, _ = margin_box_cert(m, gam_lo, gam_hi, 0.0, th_hi_crude,
                                 grid_c, n_u_c, pair_exact=False)
        evals_c += 1
        certified = Mlo > 0.0
        Mcrude = Mlo
        if not certified:
            Mlo, _ = margin_box_cert(m, gam_lo, gam_hi, 0.0,
                                     th_hi_crude, grid_f, n_u_f,
                                     pair_exact=False)
            evals_f += 1
            certified = Mlo > 0.0
            Mcrude = max(Mcrude, Mlo)
        if not certified:
            # escalate: Slepian corner theta via the point engine
            tl, th, sl, sh = box_theta(m, np.array(lo), np.array(hi),
                                       tol=theta_tol)
            n_theta += 1
            Mlo, _ = margin_box_cert(m, gam_lo, gam_hi, tl, th, grid_c,
                                     n_u_c, pair_exact=False)
            evals_c += 1
            if Mlo <= 0.0:
                Mlo, _ = margin_box_cert(m, gam_lo, gam_hi, tl, th,
                                         grid_f, n_u_f, pair_exact=False)
                evals_f += 1
            if Mlo <= 0.0 and grid_u is not None and dep >= 6:
                Mlo, _ = margin_box_cert(m, gam_lo, gam_hi, tl, th,
                                         grid_u, n_u_u, pair_exact=False)
                evals_f += 1
            certified = Mlo > 0.0
            if certified and len(esc_examples) < 6:
                esc_examples.append((min(lo), Mcrude, Mlo, tl, th, sl,
                                     sh))
        if certified:
            n_cert += 1
            vol_cert += vol
            worst = min(worst, Mlo)
        elif dep >= depth_max:
            n_resid += 1
            vol_resid += vol
            corner60 = all(hi[q] >= 0.5 - 1e-12 for q in range(npair))
            resid_rows.append((min(lo), corner60, Mlo))
        else:
            q = int(np.argmax([hi[k2] - lo[k2] for k2 in range(npair)]))
            midp = 0.5 * (lo[q] + hi[q])
            hi2 = list(hi)
            hi2[q] = midp
            lo2 = list(lo)
            lo2[q] = midp
            stack.append((tuple(lo), tuple(hi2), dep + 1))
            stack.append((tuple(lo2), tuple(hi), dep + 1))
    return dict(vol_tot=vol_tot, vol_cert=vol_cert, vol_empty=vol_empty,
                vol_resid=vol_resid, n_cert=n_cert, n_empty=n_empty,
                n_resid=n_resid, evals_c=evals_c, evals_f=evals_f,
                n_theta=n_theta, worst=worst, budget_hit=budget_hit,
                resid_rows=resid_rows, esc=esc_examples)


def phase_m456():
    global RES, LOG
    RES = open("thetacert1_m456_cert_v2.txt", "w")
    LOG = open("thetacert1_m456_cert_v2.log", "w")
    t0 = time.time()
    header("thetacert1 m = 4/5/6 strata at CERTIFIED grade with the "
           "Slepian-corner theta engine (Phase 4; closes the corner "
           "residuals of specprice1 SS3)")
    n_r_f, n_u_f = (150, 12000) if QUICK else (300, 40000)
    n_r_c, n_u_c = (100, 3000) if QUICK else (150, 6000)
    n_r_u, n_u_u = (200, 30000) if QUICK else (400, 150000)
    grid_f = GridC(n_r_f)
    grid_c = GridC(n_r_c)
    grid_u = GridC(n_r_u)
    out(f"# grids: fine n_r = {n_r_f}, n_u = {n_u_f}; coarse n_r = "
        f"{n_r_c}, n_u = {n_u_c}; ultra n_r = {n_r_u}, n_u = {n_u_u} "
        f"(last-resort tier, used only after theta escalation + fine "
        f"grid fail)")
    orientation_gate(grid_c, n_u_c)
    if not rulers_r1_to_r4(grid_f, n_u_f):
        out("RULER FAILURE -- ABORT.")
        sys.exit(1)
    out("")
    out("== RULE-13 COST COLUMN, per m: the crude-theta reduction's "
        "cost at the all-60 corner POINT (crude interval [0, 1/3] vs "
        "certified corner theta) ==")
    for m in (4, 5, 6):
        pairs = _pairs(m)
        g60 = {p: math.radians(60.0) for p in pairs}
        G = gram_from_pairs(m, [0.5] * len(pairs))
        tl, th = theta_point(G, tol={4: 1e-4, 5: 2e-4, 6: 2e-3}[m])
        Mc, _ = margin_box_cert(m, g60, g60, 0.0, 1.0 / 3.0, grid_c,
                                n_u_c, pair_exact=False)
        Me, _ = margin_box_cert(m, g60, g60, tl, th, grid_c, n_u_c,
                                pair_exact=False)
        out(f"  m = {m}: crude-theta M_lo {Mc:+.4f} | certified-theta "
            f"M_lo {Me:+.4f} (theta in [{tl:.5f}, {th:.5f}], exact "
            f"1/{m + 1}) | cost of crudeness {Me - Mc:+.4f}")
    for m in (4, 5, 6):
        npair = m * (m - 1) // 2
        out("")
        out(f"== m = {m} STRATUM: dim {npair} moduli, crude screen + "
            f"Slepian-corner escalation ==")
        budget = (3000 if QUICK else 300_000)
        t1 = time.time()
        st = sweep_m_cert(m, grid_c, grid_f, n_u_c, n_u_f, budget=budget,
                          depth_max=40,
                          theta_tol={4: 3e-4, 5: 5e-4, 6: 5e-3}[m],
                          grid_u=grid_u, n_u_u=n_u_u)
        vt = st["vol_tot"]
        out(f"budget {budget} margin evaluations; budget hit: "
            f"{st['budget_hit']}")
        out(f"evaluations: {st['evals_c']} coarse + {st['evals_f']} "
            f"fine; theta-engine escalations: {st['n_theta']}")
        out(f"boxes certified {st['n_cert']}, PSD-discarded "
            f"{st['n_empty']}, residual {st['n_resid']}")
        out(f"volume shares of [-1, 1/2]^{npair}: certified "
            f"{st['vol_cert'] / vt:.6%}, PSD-empty "
            f"{st['vol_empty'] / vt:.6%}, residual "
            f"{st['vol_resid'] / vt:.6%}")
        ws = f"{st['worst']:+.6f}" if st["n_cert"] else "--"
        out(f"worst certified box floor: {ws}")
        out("coverage guarantee: the DRAINED STACK with zero residual boxes "
            "(volume shares are a display, not the guarantee)")
        out(f"coverage identity: cert + empty + resid = "
            f"{(st['vol_cert'] + st['vol_empty'] + st['vol_resid']) / vt:.9f}"
            f" of the full box (must be 1 up to float sum)")
        if st["esc"]:
            out("first escalated-and-certified boxes (rule 13's cost "
                "display: crude M_lo vs corner-theta M_lo):")
            for row in st["esc"]:
                out(f"  g_min {row[0]:+.3f}: crude {row[1]:+.4f} -> "
                    f"cert-theta {row[2]:+.4f} (theta [{row[3]:.5f}, "
                    f"{row[4]:.5f}] src {row[5]}/{row[6]})")
        for r in st["resid_rows"][:10]:
            out(f"  RESIDUAL g_min = {r[0]:+.4f} corner60 = {r[1]} "
                f"M_lo = {r[2]:+.4f}")
        out(f"VERDICT m = {m} ('a box CERTIFIES when M_lo > 0'): "
            + ("STRATUM CERTIFIED -- zero residual, coverage identity "
               "holds" if (st['n_resid'] == 0 and not st['budget_hit'])
               else "NOT CLOSED -- residual/budget rows above"))
        log(f"[m{m}] wall {time.time() - t1:.1f} s, thetas "
            f"{st['n_theta']}, cache {len(_TH_CACHE)}")
    log(f"phase m456 total wall {time.time() - t0:.1f} s")
    out("")
    out(cap_stats_line())
    out("# END.  Timings in thetacert1_m456_cert_v2.log (rule 5).")
    RES.close()
    LOG.close()


if __name__ == "__main__":
    if PHASE in ("eval", "all"):
        phase_eval()
    if PHASE in ("m23", "all"):
        phase_m23()
    if PHASE in ("m456", "all"):
        phase_m456()
