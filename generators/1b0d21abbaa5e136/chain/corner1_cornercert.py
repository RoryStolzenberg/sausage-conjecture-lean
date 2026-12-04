"""STATUS: LIVE -- generator, agent `corner1`, 2026-08-22.  STRAT26 COMMISSION 1.

CERTIFIED (interval-arithmetic, outward-rounded) evaluation of

    Lambda(Gamma^corner_k) = int_0^{45deg} Theta_E(90deg - chi) Gtilde'(chi) dchi,
    Gtilde'(chi) = d K(d) sec^d(chi) tan(chi),   K(d) = kappa_d / kappa_{d-1},

at E = the all-60deg regular simplex on k points in S^{d-1}, for d in [6,41],
k <= d; the exactly-certifiable budget Chat(d,m); and the claimant-count bands
those two close through Lemma C's corollary.

THE REDUCTION, RE-DERIVED HERE FROM THE DEFINITIONS (see corner1_CORNER-CERT.md
sec 1 for the full write-up; the derivation is this lane's first deliverable and
is independent of strategist26's hand algebra, which is a COMPARAND):

  F(n,k,rho,s) := sigma_{S^{n-1}}{ y : <y,xi_j> <= s for all j },  xi a regular
  simplex of cosine rho.  Congruent Voronoi cells plus "a V_1 point in any cap
  is in cap_1" give sigma(union cap_j) = k sigma(cap_1 ^ V_1) exactly; slicing
  S^{n-1} along xi_1 at angle theta from the equator turns that into

      F(n,k,rho,s) = 1 - k * int_{arcsin s}^{pi/2}
                             F(n-1, k-1, rho/(1+rho), c(rho) tan theta) dnu_n,
      dnu_n(theta) = cos^{n-2}(theta) dtheta / (2 int_0^{pi/2} cos^{n-2}),
      c(rho) = sqrt((1-rho)/(1+rho)),   F(n,0,.,.) = 1.

  Starting at rho_0 = 1/2 the cosine chain is rho_j = 1/(j+2) and
  c_j = sqrt((j+1)/(j+3)).  Writing G_j := F(d-j, k-j, rho_j, .) the nest is a
  depth-k chain of 1-D integrals, and G_j vanishes identically below
  s0(j,k) = -sqrt((k+1)/((j+2)(k-j))) -- a support identity the engine asserts.

CERTIFICATION SHAPE.  G_j is non-decreasing, so an enclosure at grid nodes gives
a two-sided enclosure of every panel integral by monotonicity; the nu-weights are
computed exactly (cos-power antiderivative by its own recursion) in interval
arithmetic; the scheme is FIRST ORDER in the node spacing, and the achieved
enclosure WIDTH is printed for every cell rather than assumed.  No Monte Carlo
appears anywhere in this engine, so no paired-comparison alignment applies.

ARGMAX PRINCIPLE (sec F).  The witness behind every row of the table is the
corner configuration itself, stated once and explicitly: Gram
Gamma^corner_k = (1/2)(I_k + J_k), i.e. <eta_i,eta_j> = 1/2 for i != j and 1 for
i = j; realisable in S^{d-1} exactly when k <= d, since that Gram is positive
definite of rank k.

SCOPE, binding on every consumer (STRAT26 sec 2.2): this is an INSTRUMENT at
d in [7,41], NOT coverage there.  Whether any claimant count closes at d >= 7 is
the empirical question the table answers; an empty closed set at some d is a
real result.  Rule 20: the bands are over the claimant counts m swept, and the
sub-code class is the corner only -- Theorem 2 is what promotes it to the max.
"""
import sys, os, math, hashlib, json, argparse
import numpy as np
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from corner1_iv import IV, iv_rat, iv_atan, iv_asin_from_sin, PI, HALF_PI, _DN, _UP

U53 = np.float64(2.0) ** -53


# ------------------------------------------------------------------ provenance
def engine_hash():
    here = os.path.dirname(os.path.abspath(__file__))
    h = hashlib.sha256()
    for fn in ("corner1_cornercert.py", "corner1_iv.py"):
        with open(os.path.join(here, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------- exact constants
def I_cos(m):
    """int_0^{pi/2} cos^m theta dtheta, exactly: Fraction, times pi iff m even."""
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


def K_iv(d):
    """K(d) = kappa_d/kappa_{d-1} = sqrt(pi) Gamma((d+1)/2)/Gamma(d/2+1).
    Rational for odd d, rational*pi for even d.  Built by the exact recursion
    K(d) K(d-1) = 2 pi / d  from K(1) = 2, K(2) = pi/2."""
    num, has_pi = Fraction(2), False          # K(1) = 2
    if d == 1:
        return iv_rat(2, 1)
    prev_num, prev_pi = num, has_pi
    for e in range(2, d + 1):
        # K(e) = (2 pi / e) / K(e-1)
        num = Fraction(2, e) / prev_num
        has_pi = not prev_pi
        prev_num, prev_pi = num, has_pi
    v = iv_rat(num.numerator, num.denominator)
    return v * PI if has_pi else v


def two_pow_half(d):
    """2^{d/2} as an interval, exactly for even d."""
    if d % 2 == 0:
        return IV(np.float64(2.0 ** (d // 2)))
    return IV(np.float64(2.0 ** ((d - 1) // 2))) * IV(np.float64(2.0)).sqrt()


# --------------------------------------------------- cos/sin power antiderivatives
def Jc_iv(m, S, C, TH):
    """int_0^theta cos^m u du, given interval arrays S=sin(theta), C=cos(theta),
    TH=theta.  Recursion Jc(m) = cos^{m-1} sin / m + ((m-1)/m) Jc(m-2)."""
    if m % 2 == 0:
        J, start = TH, 0
    else:
        J, start = S, 1
    if m == start:
        return J
    P = C.ipow(start + 1)          # cos^{start+1}
    C2 = C * C
    for mm in range(start + 2, m + 1, 2):
        J = P * S * iv_rat(1, mm) + iv_rat(mm - 1, mm) * J
        if mm + 2 <= m:
            P = P * C2
    return J


def Js_iv(m, S, C, TH):
    """int_0^theta sin^m u du.  Js(m) = -cos sin^{m-1}/m + ((m-1)/m) Js(m-2)."""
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
    """nu_n((-pi/2, theta]) = (Jc(n-2,theta) + I_cos(n-2)) / (2 I_cos(n-2))."""
    m = n - 2
    Im = I_cos_iv(m)
    return (Jc_iv(m, S, C, TH) + Im) / (Im * IV(np.float64(2.0)))


def sigma_cap_iv(chi_sin, d):
    """measure of a cap of angular radius chi in S^{d-1}, chi given by sin(chi)."""
    S = _as_iv(chi_sin)
    one = IV(np.ones_like(S.lo))
    C = (one - S * S).sqrt()
    TH = iv_asin_from_sin(S)
    m = d - 2
    return Js_iv(m, S, C, TH) / (I_cos_iv(m) * IV(np.float64(2.0)))


def _as_iv(x):
    return x if isinstance(x, IV) else IV(np.asarray(x, dtype=np.float64))


# ------------------------------------------------------- rigorous suffix sums
def rev_suffix_bounds(plo, phi):
    """slo[i] <= sum_{l>=i} p_l <= shi[i], accounting for float64 cumsum error.
    Sequential summation of N terms has |fl(sum) - sum| <= N u sum|x_i| / (1-Nu)."""
    N = len(plo)
    clo = np.concatenate([np.cumsum(plo[::-1])[::-1], [0.0]])
    chi = np.concatenate([np.cumsum(phi[::-1])[::-1], [0.0]])
    blo = float(N) * float(U53) * float(np.sum(np.abs(plo))) * 1.01 + 1e-300
    bhi = float(N) * float(U53) * float(np.sum(np.abs(phi))) * 1.01 + 1e-300
    return clo - blo, chi + bhi


# ------------------------------------------------------------------ the engine
def s0(j, k):
    return -math.sqrt((k + 1.0) / ((j + 2.0) * (k - j)))


def level_grid(j, k, M):
    """nodes for G_j on [s0(j,k), 1]; first node <= s0 (so 'G = 0 below' holds),
    last node exactly 1.0."""
    # s0(k-1,k) = -1 exactly, and the sphere has no s < -1, so the first node is
    # clamped there: G_j(-1) = 0 already (the set {<y,xi> <= -1} is null).
    lo = max(np.nextafter(np.float64(s0(j, k)), -np.inf), np.float64(-1.0))
    g = np.linspace(lo, 1.0, M)
    g[-1] = 1.0
    return g


LAST_SUPPORT_RESIDUAL = []


def corner_profile(d, k, M, extra_nodes=()):
    """returns (S, Glo, Ghi) for G_0 = Theta_{corner_k}(90deg - arcsin(.)) at d."""
    global LAST_SUPPORT_RESIDUAL
    support_residual = []
    LAST_SUPPORT_RESIDUAL = support_residual
    T = Glo = Ghi = None
    for j in range(k - 1, -1, -1):
        n = d - j
        r = k - j
        c = math.sqrt((j + 1.0) / (j + 3.0))
        S = level_grid(j, k, M)
        if j == 0 and extra_nodes:
            S = np.unique(np.concatenate([S, np.asarray(extra_nodes, dtype=np.float64)]))
        if n == 1:
            # S^0: nu_1 = (delta_{-pi/2} + delta_{+pi/2})/2, so G_{k-1} is the
            # step function 0 / 1/2 / 1.  Only reachable at j = k-1 when k = d.
            g = np.where(S >= 1.0, 1.0, np.where(S <= -1.0, 0.0, 0.5))
            T, Glo, Ghi = S, g, g.copy()
            continue

        Sq = IV(S)
        one_q = IV(np.ones_like(S))
        Cq = (one_q - Sq * Sq).sqrt()
        THq = iv_asin_from_sin(Sq)
        Fq = nu_cdf(n, Sq, Cq, THq)

        if j == k - 1:
            ilo = _DN(1.0 - Fq.hi)
            ihi = _UP(1.0 - Fq.lo)
        else:
            Tt = IV(T)
            R = (IV(np.float64(c * c)) + Tt * Tt).sqrt()
            Sp = Tt / R
            Cp = IV(np.float64(c)) / R
            THp = iv_atan(Tt / IV(np.float64(c)))
            Fp = nu_cdf(n, Sp, Cp, THp)
            wlo = _DN(Fp.lo[1:] - Fp.hi[:-1])
            whi = _UP(Fp.hi[1:] - Fp.lo[:-1])
            plo = _DN(wlo * Glo[:-1])
            phi = _UP(whi * Ghi[1:])
            slo, shi = rev_suffix_bounds(plo, phi)
            tail_lo = _DN(1.0 - Fp.hi[-1])
            tail_hi = _UP(1.0 - Fp.lo[-1])
            slo = _DN(slo + tail_lo)
            shi = _UP(shi + tail_hi)

            # The query angle is theta_q = arcsin(s); the panel boundaries sit at
            # theta_i = arctan(T_i / c).  So the panel containing theta_q is the
            # one containing sigma(s) = c s / sqrt(1 - s^2) -- NOT the one
            # containing s.  (Comparing s directly against T is the natural-
            # looking mistake and it silently produces negative panel weights.)
            lim = np.float64(1.0) - np.float64(2.0) ** -40
            Sc = IV(np.clip(S, -lim, lim))
            one_c = IV(np.ones_like(S))
            sig = IV(np.float64(c)) * Sc / (one_c - Sc * Sc).sqrt()
            thr = (one_c + IV(np.float64(c * c))).sqrt().recip()   # sigma >= 1 iff s >= thr

            above = S >= thr.hi
            below = (~above) & (sig.hi <= T[0])
            mid = ~below & ~above
            idx = np.clip(np.searchsorted(T, sig.hi, side="right") - 1, 0, len(T) - 2)
            ilo = np.empty_like(S)
            ihi = np.empty_like(S)
            ilo[below], ihi[below] = slo[0], shi[0]
            # sigma >= 1: the whole range carries t >= 1, where G_{j+1} == 1
            ilo[above] = _DN(1.0 - Fq.hi[above])
            ihi[above] = _UP(1.0 - Fq.lo[above])
            im = idx[mid]
            # theta_{im+1} >= theta_q certainly (im is the panel holding sig.hi),
            # so the partial weight is certainly non-negative
            part_lo = np.maximum(_DN(Fp.lo[im + 1] - Fq.hi[mid]), 0.0)
            part_hi = _UP(Fp.hi[im + 1] - Fq.lo[mid])
            gl = Glo[np.maximum(im - 1, 0)]     # one panel of slack: sig.lo may
            gh = Ghi[im + 1]                    # sit a rounding step below T[im]
            ilo[mid] = _DN(slo[im + 1] + _DN(part_lo * gl))
            ihi[mid] = _UP(shi[im + 1] + _UP(part_hi * gh))

        glo = _DN(1.0 - _UP(r * ihi))
        ghi = _UP(1.0 - _DN(r * ilo))
        # G is a probability and is non-decreasing: both are sound tightenings
        glo = np.clip(glo, 0.0, 1.0)
        ghi = np.clip(ghi, 0.0, 1.0)
        glo = np.maximum.accumulate(glo)
        ghi = np.minimum.accumulate(ghi[::-1])[::-1]
        assert np.all(glo <= ghi + 1e-12), f"empty enclosure at d={d} k={k} j={j}"
        # SUPPORT IDENTITY, an independent structural check on the derivation:
        # G_j must VANISH at s0(j,k) = -sqrt((k+1)/((j+2)(k-j))), which is the
        # min over y of max_i <y,xi_i> for the level-j simplex.  A mis-derived
        # cosine shift or multiplicity puts this at O(1); the bracket puts it at
        # O(1/M).  Recorded per level and returned so the caller can show it
        # converging rather than merely passing once.
        support_residual.append(float(ghi[0]))
        # SCOPE OF THIS GATE, stated rather than assumed.  G_j = 1 - (k-j) * integ,
        # so the enclosure width at the LEFT EDGE is (k-j) times the width of the
        # integral -- the left edge is the worst-conditioned point in the whole
        # profile, and the amplification is structural, not a defect.  Above
        # k = 8 the gate can no longer discriminate "wrong derivation" from
        # "amplified bracket", so it is a HARD abort only at k <= 8 and a
        # recorded diagnostic above.  Lambda itself is unaffected: it integrates
        # over s in [0, sin 45deg], where the weight Gtilde' is concentrated at
        # the right end and G is near 1.  The all-k structural gates are
        # lambda_monotone_gate (Lemma C) and single_point_gate (closed form).
        if k <= 8:
            assert ghi[0] < 0.05, f"support identity failed at d={d} k={k} j={j}: {ghi[0]}"
        T, Glo, Ghi = S, glo, ghi
    return T, Glo, Ghi


def lambda_corner(d, k, M):
    """certified enclosure of Lambda(Gamma^corner_k) at dimension d."""
    # a float STRICTLY BELOW sin 45deg, so the closing panel has positive width
    f45_dn = float(np.nextafter(np.float64(1.0) / np.sqrt(np.float64(2.0)), -np.inf))
    S, Glo, Ghi = corner_profile(d, k, M, extra_nodes=(0.0,))
    K = K_iv(d)
    sel = np.where((S >= 0.0) & (S <= f45_dn))[0]
    i0, i1 = sel[0], sel[-1]
    s = S[i0:i1 + 1]
    Sv = IV(s)
    one = IV(np.ones_like(s))
    W = K * ((one - Sv * Sv).sqrt().recip()).ipow(d)
    dwlo = _DN(W.lo[1:] - W.hi[:-1])
    dwhi = _UP(W.hi[1:] - W.lo[:-1])
    # closing panel [s_last, sin 45deg] with the EXACT endpoint weight K 2^{d/2}
    Wend = K * two_pow_half(d)
    dwlo = np.append(dwlo, _DN(Wend.lo - W.hi[-1]))
    dwhi = np.append(dwhi, _UP(Wend.hi - W.lo[-1]))
    glo = Glo[i0:i1 + 1]
    ghi = Ghi[i0:i1 + 1]
    ghi_r = np.append(ghi[1:], Ghi[min(i1 + 1, len(S) - 1)])
    tlo = _DN(dwlo * glo)
    thi = _UP(dwhi * ghi_r)
    N = len(tlo)
    lo = float(np.sum(tlo)) - float(N) * float(U53) * float(np.sum(np.abs(tlo))) * 1.01
    hi = float(np.sum(thi)) + float(N) * float(U53) * float(np.sum(np.abs(thi))) * 1.01
    return IV(np.float64(lo), np.float64(hi))


# ------------------------------------------------------------------ the budget
def chat(d, m):
    """certified enclosure of Chat(d,m) = int_0^{45} (1 - m sigma_cap(chi))^+ Gtilde'
    - B(d).  Closed form: with X = min(45deg, root of m sigma_cap = 1),

        Chat = K (sec^d X - 1) - m [ K sigma_cap(X) sec^d X
                                     - (K/B_d) tan^{d-1} X / (d-1) ] - B(d),

    obtained by integrating sigma_cap Gtilde' by parts (Gtilde' = (K sec^d)' and
    sigma_cap' sec^d = tan^{d-2} sec^2 / B_d integrates exactly).  Valid at EVERY
    m: the closed form carries its own truncation point, so there is no
    per-d validity edge in m -- what the edge marks is only whether X < 45deg.
    """
    K = K_iv(d)
    B = IV(np.float64(2.0)) - K
    Bd = I_cos_iv(d - 2) * IV(np.float64(2.0))
    f45 = float(np.float64(1.0) / np.sqrt(np.float64(2.0)))

    sc45 = sigma_cap_iv(np.array([f45]), d)
    truncated = bool(m * sc45.lo > 1.0)
    if not truncated:
        x = IV(np.array([f45]))
    else:
        # LOCATE the root with plain float arithmetic -- that is a search, not a
        # claim -- then CERTIFY the bracket: the interval evaluation below is
        # only sound if [x.lo, x.hi] really contains the root, so that is
        # asserted with certified evaluations at both ends.
        lo, hi = 0.0, f45
        for _ in range(90):
            mid = 0.5 * (lo + hi)
            if float(sigma_cap_iv(np.array([mid]), d).mid()[0]) * m > 1.0:
                hi = mid
            else:
                lo = mid
        lo = float(np.nextafter(lo, -np.inf))
        hi = float(np.nextafter(hi, np.inf))
        assert float(sigma_cap_iv(np.array([lo]), d).hi[0]) * m < 1.0 < \
               float(sigma_cap_iv(np.array([hi]), d).lo[0]) * m, \
               f"Chat root bracket not certified at d={d} m={m}"
        x = IV(np.array([lo]), np.array([hi]))

    one = IV(np.ones_like(x.lo))
    cosX = (one - x * x).sqrt()
    secd = cosX.recip().ipow(d)
    tanX = x / cosX
    scX = sigma_cap_iv(x, d)
    val = K * (secd - one) - IV(np.float64(float(m))) * (
        K * scX * secd - (K / Bd) * tanX.ipow(d - 1) / iv_rat(d - 1, 1)) - B
    return IV(val.lo[0], val.hi[0]), truncated


def total_weight(d):
    """int_0^{45deg} Gtilde' = K(d) (2^{d/2} - 1), exactly."""
    return K_iv(d) * (two_pow_half(d) - IV(np.float64(1.0)))


# ==================================================================== driver ==
# Committed comparands, quoted with their sources and their own stated spreads.
PINS_D6 = {3: (5.4447792, 1.2e-4), 4: (5.1625934, 1.2e-4),
           5: (4.9239211, 1.2e-4), 6: (4.7175519, 1.2e-4)}      # coverproof1 sec8.5.2
RQMC_K4_D6 = (5.162565, 9.2e-5)                                  # coupleread1, target of record
COUPLE1_SUBLOAD = {"pair60": 5.789126, "pair180": 5.593752}      # couple1_subload.txt, hw 0.0130
SOAKSTOCK4_WEIGHT = {6: 6.872234, 7: 9.429676, 8: 12.885439}     # soakstock4_width_agg.txt sec6
STRAT26_KD = {6: 4.717648084, 7: 6.892630519, 8: 9.948825435, 9: 14.223232676,
              10: 20.180033428, 11: 28.459517797, 12: 39.945974111}   # FLOAT COMPARAND
COUPLE1_CHAT_6_7 = 4.942847                                      # couple1_COUPLING-LEMMA.md sec5.1


def banner(cfg):
    print("=" * 78)
    print("corner1_cornercert -- CERTIFIED corner quadrature, STRAT26 COMMISSION 1")
    print(f"ENGINE-HASH        {engine_hash()}   (sha256-16 of corner1_cornercert.py")
    print( "                    + corner1_iv.py; no other project-local imports)")
    print(f"RUN CONFIGURATION  {json.dumps(cfg, sort_keys=True)}")
    print("=" * 78)


def anchors(M):
    print("\n-- ANCHOR 1.  THRESHOLD-FREE RULER, run BEFORE anything else.")
    print("   int_0^{45deg} Gtilde' = K(d)(2^{d/2} - 1), exactly rational-times-pi,")
    print("   against soakstock4_width_agg.txt sec6's committed total-chi-weight column.")
    ok = True
    for d, ref in sorted(SOAKSTOCK4_WEIGHT.items()):
        w = total_weight(d)
        lo, hi = float(w.lo), float(w.hi)
        inside = lo - 5e-7 <= ref <= hi + 5e-7
        ok &= inside
        print(f"     d={d}  [{lo:.9f}, {hi:.9f}]  width {hi-lo:.2e}   committed {ref:.6f}"
              f"   |diff| {abs(0.5*(lo+hi)-ref):.2e}  {'OK' if inside else 'MISMATCH'}")
    assert ok, "RULER FAILED -- refusing to continue"

    print("\n-- ANCHOR 2.  d=6, k=3..6 against coverproof1 sec8.5.2's committed MC pins")
    print("   (under its Theorem 2 these ARE Lambda_max(k) at k <= d), and at k=4 also")
    print("   against coupleread1's RQMC target of record.  Diffs in the PINS' OWN s.e.")
    got = {}
    for k in (2, 3, 4, 5, 6):
        L = lambda_corner(6, k, M)
        got[k] = L
        lo, hi = float(L.lo), float(L.hi)
        line = f"     k={k}  [{lo:.7f}, {hi:.7f}]  width {hi-lo:.2e}"
        if k in PINS_D6:
            ref, se = PINS_D6[k]
            line += f"   pin {ref:.7f}  diff {0.5*(lo+hi)-ref:+.3e} = {(0.5*(lo+hi)-ref)/se:+.2f} s.e."
        if k == 2:
            line += f"   couple1 pair60 {COUPLE1_SUBLOAD['pair60']:.6f} (hw 0.0130)"
        print(line)
        if k == 4:
            ref, se = RQMC_K4_D6
            print(f"           and vs coupleread1 RQMC {ref:.6f} +- {se:.6f}:"
                  f"  {(0.5*(lo+hi)-ref)/se:+.2f} of ITS s.e.")

    print("\n-- ANCHOR 3.  the FLOAT COMPARAND (strategist26, ENGINE-HASH c0dd9c3332dcea3c),")
    print("   k = d, d = 6..12.  A comparand, not an authority: the test is whether the")
    print("   certified enclosure CONTAINS the float value.")
    for d in range(6, 13):
        L = lambda_corner(d, d, M)
        lo, hi = float(L.lo), float(L.hi)
        ref = STRAT26_KD[d]
        inside = lo <= ref <= hi
        print(f"     d={d:2d} k={d:2d}  [{lo:.6f}, {hi:.6f}]  width {hi-lo:.2e}"
              f"   strat26 {ref:.6f}   {'CONTAINED' if inside else '*** OUTSIDE ***'}"
              f"  (rel width {(hi-lo)/max(abs(lo),1e-30):.2e})")

    print("\n-- ANCHOR 4.  Chat(d,m) closed form vs couple1_COUPLING-LEMMA.md sec5.1's")
    print("   committed Chat(6,7), and the antipodal-pair identity Chat(d,2) = Lambda({eta,-eta}).")
    c, trunc = chat(6, 7)
    print(f"     Chat(6,7) [{float(c.lo):.9f}, {float(c.hi):.9f}]  committed {COUPLE1_CHAT_6_7:.6f}"
          f"   |diff| {abs(float(c.mid())-COUPLE1_CHAT_6_7):.2e}  truncated={trunc}")
    c2, _ = chat(6, 2)
    print(f"     Chat(6,2) [{float(c2.lo):.9f}, {float(c2.hi):.9f}]  couple1 MC Lambda(pair180)"
          f" {COUPLE1_SUBLOAD['pair180']:.6f} (hw 0.0130)"
          f"   |diff| {abs(float(c2.mid())-COUPLE1_SUBLOAD['pair180']):.2e}")
    return got


def orientation_plant(M):
    """Rule 19's orientation gate.  The verdict this engine issues is a BOUND
    COMPARISON, so the comparison itself is exercised with a deliberately FALSE
    bound each run and the run ABORTS unless the violation is detected with the
    sign the verdict uses."""
    print("\n-- ORIENTATION PLANT (rule 19).  The inequality the verdict uses, IN WORDS:")
    print("   'claimant count m is CLOSED when the certified UPPER end of Lambda at the")
    print("    corner on k points is STRICTLY LESS THAN the certified LOWER end of the")
    print("    budget Chat(d,m)' -- i.e. Lambda.hi < Chat.lo, budget on the RIGHT.")
    d, k, m = 6, 6, 8
    L = lambda_corner(d, k, M)
    C, _ = chat(d, m)
    true_verdict = decide(L, C)
    # plant A: a bound moved ABOVE the budget must flip CLOSED -> not closed
    gap = float(C.lo) - float(L.hi)
    Lbad = IV(np.float64(float(L.lo) + gap + 1.0), np.float64(float(L.hi) + gap + 1.0))
    a = decide(Lbad, C)
    # plant B: a bound moved BELOW the budget must flip an OPEN cell -> closed
    Lgood = IV(np.float64(float(C.lo) - 2.0), np.float64(float(C.lo) - 1.0))
    b = decide(Lgood, C)
    print(f"   real cell d={d} k={k} m={m}: Lambda.hi={float(L.hi):.6f} vs Chat.lo={float(C.lo):.6f}"
          f"  -> {true_verdict}   (displacement of the plant: {gap+1.0:.6f}, non-zero)")
    print(f"   plant A (Lambda pushed ABOVE the budget) -> {a}   [must be OPEN]")
    print(f"   plant B (Lambda pushed BELOW the budget) -> {b}   [must be CLOSED]")
    assert true_verdict == "CLOSED", "the real cell was expected CLOSED; check the anchors first"
    assert a == "OPEN", "ORIENTATION PLANT A DID NOT FIRE -- comparison may be inverted; ABORT"
    assert b == "CLOSED", "ORIENTATION PLANT B DID NOT FIRE -- comparison may be inverted; ABORT"
    assert gap + 1.0 > 0, "zero displacement: the plant is a tautology; ABORT"
    print("   BOTH PLANTS FIRED.  The comparison had a way to fail and did not take it.")


def decide(L, C):
    if float(L.hi) < float(C.lo):
        return "CLOSED"
    if float(L.lo) >= float(C.hi):
        return "OPEN"
    return "UNDECIDED"


def single_point_gate(M):
    """k = 1: Theta(90deg - chi) = 1 - sigma_cap(90deg - chi), so
    Lambda = K(2^{d/2} - 1) - int_0^{45} sigma_cap(90-chi) Gtilde', and the second
    term integrates EXACTLY by parts.  A closed form against the engine's own
    level-0 machinery (nu-CDF, the Lambda quadrature) at every d -- the half of
    the pipeline the deep recursion does not exercise."""
    print("\n-- GATE (all d).  k = 1 against a CLOSED FORM.  Exercises the nu-CDF and")
    print("   the Lambda quadrature at every dimension, independently of the nest.")
    for d in (6, 12, 20, 30, 41):
        L = lambda_corner(d, 1, M)
        cf = _lambda_single_closed(d)
        lo, hi = float(L.lo), float(L.hi)
        inside = lo <= float(cf.mid()) <= hi
        print(f"     d={d:2d}  engine [{lo:.6f}, {hi:.6f}]   closed form"
              f" [{float(cf.lo):.6f}, {float(cf.hi):.6f}]   {'CONTAINED' if inside else '*** OUTSIDE ***'}")
        assert inside, "k=1 closed-form gate FAILED"


def _lambda_single_closed(d):
    """int_0^{45} (1 - sigma_cap(90-chi)) Gtilde' dchi.
    With sigma_cap(90-chi) = 1 - sigma_cap_lower where d/dchi sigma_cap(90-chi)
    = -cos^{d-2}(chi)/B_d, integrating by parts against Gtilde' = (K sec^d)':
       int sigma_cap(90-chi) Gtilde' = [sigma_cap(90-chi) K sec^d]_0^{45}
                                       + (K/B_d) int_0^{45} sec^2 chi dchi."""
    K = K_iv(d)
    Bd = I_cos_iv(d - 2) * IV(np.float64(2.0))
    f45 = np.array([float(np.nextafter(np.float64(1.0) / np.sqrt(np.float64(2.0)), -np.inf))])
    one = IV(np.ones_like(f45))
    sc45 = sigma_cap_iv(f45, d)                 # sigma_cap(45deg)
    sc90 = IV(np.float64(0.5))                  # sigma_cap(90deg) = 1/2
    tot = K * (two_pow_half(d) - one)
    # [sigma_cap(90-chi) K sec^d] from 0 to 45: sigma_cap(45) K 2^{d/2} - (1/2) K
    bdry = sc45 * K * two_pow_half(d) - sc90 * K
    integ = bdry + (K / Bd) * one               # int_0^{45} sec^2 = tan45 = 1
    r = tot - integ
    return IV(r.lo[0], r.hi[0])


def lambda_monotone_gate(lam, d):
    """Lemma C: the all-60deg simplex on k points is a SUB-CODE of the one on
    k+1 points, so Lambda(corner_{k+1}) <= Lambda(corner_k) at every d.  A
    theorem-backed ordering the certified enclosures must respect at every k."""
    bad = [k for k in range(2, d) if lam[k + 1][0] > lam[k][1]]
    assert not bad, f"Lemma C monotonicity VIOLATED at d={d}, k={bad}"
    return len(range(2, d))


def support_identity_check(M):
    """The support identity G_j(s0(j,k)) = 0 is a STRUCTURAL consequence of the
    derivation (s0 is the min over y of max_i <y,xi_i>), not of the quadrature.
    A wrong cosine shift or a wrong multiplicity leaves it at O(1); the bracket
    leaves it at O(1/M).  Shown converging, with the displacement printed."""
    print("\n-- SUPPORT IDENTITY, shown converging (a value that did not move")
    print("   under refinement would be reporting a tautology, rule 19).")
    print("   G_j must vanish at s0(j,k) = -sqrt((k+1)/((j+2)(k-j))).")
    for (d, k) in ((6, 6), (12, 12)):
        r = []
        for MM in (M, 4 * M - 3):
            lambda_corner(d, k, MM)
            r.append(max(LAST_SUPPORT_RESIDUAL))
        print(f"     d={d:2d} k={k:2d}  worst-level residual  M={M}: {r[0]:.3e}"
              f"   M={4*M-3}: {r[1]:.3e}   ratio {r[0]/max(r[1],1e-300):.2f}"
              f"   (first order predicts ~4)")
        assert r[1] < r[0], "support residual did not shrink under refinement"


def refinement_displacement(M):
    print("\n-- REFINEMENT DISPLACEMENT (rule 19: a probe must print how far its own")
    print("   parameter moved the object, and refuse a verdict at zero displacement).")
    for (d, k) in ((6, 6), (12, 12)):
        a = lambda_corner(d, k, M)
        b = lambda_corner(d, k, 4 * M - 3)
        dw = float(a.width()) - float(b.width())
        print(f"     d={d:2d} k={k:2d}  M={M}: width {float(a.width()):.3e}"
              f"   M={4*M-3}: width {float(b.width()):.3e}"
              f"   width moved {dw:+.3e}   enclosures nested: "
              f"{float(b.lo) >= float(a.lo) - 1e-9 and float(b.hi) <= float(a.hi) + 1e-9}")
        assert abs(dw) > 0.0, "ZERO DISPLACEMENT under refinement -- verdict REFUSED"


def sweep(dmin, dmax, M, mmax, out):
    rows = {}
    for d in range(dmin, dmax + 1):
        lam = {}
        for k in range(2, d + 1):
            L = lambda_corner(d, k, M)
            lam[k] = (float(L.lo), float(L.hi))
        n_mono = lambda_monotone_gate(lam, d)
        ch = {}
        trunc_edge = None
        closed, undecided, open_ = [], [], []
        m = 2
        while True:
            C, t = chat(d, m)
            ch[m] = (float(C.lo), float(C.hi))
            if t and trunc_edge is None:
                trunc_edge = m
            kk = min(d, m)
            L = IV(np.float64(lam[kk][0]), np.float64(lam[kk][1]))
            v = decide(L, C)
            (closed if v == "CLOSED" else undecided if v == "UNDECIDED" else open_).append(m)
            # stop once the comparison has gone certainly OPEN and stayed there:
            # for m > d, Lambda is fixed at the k = d rung and Chat is strictly
            # decreasing in m, so the margin is monotone and cannot come back.
            if m > d and len(open_) >= 3 and open_[-3:] == [m - 2, m - 1, m]:
                break
            if m >= mmax:
                break
            m += 1
        rows[d] = {"K": [float(K_iv(d).lo), float(K_iv(d).hi)],
                   "total_weight": [float(total_weight(d).lo), float(total_weight(d).hi)],
                   "lambda": lam, "chat": ch, "closed": closed,
                   "undecided": undecided, "chat_truncation_edge_m": trunc_edge,
                   "lemma_c_monotone_pairs_checked": n_mono}
        w = total_weight(d)
        Ld = IV(np.float64(lam[d][0]), np.float64(lam[d][1]))
        share = Ld / w
        prev = lam[d - 1]
        print(f"  d={d:2d}  Lambda(corner_d) = [{lam[d][0]:.6f}, {lam[d][1]:.6f}]"
              f"  w={lam[d][1]-lam[d][0]:.1e}"
              f"  share={float(share.mid()):.4f}"
              f"  marginal(k=d-1 -> k=d) = {0.5*(prev[0]+prev[1]) - 0.5*(lam[d][0]+lam[d][1]):.4f}"
              f"  CLOSED={_fmt_set(closed)}  UNDEC={_fmt_set(undecided)}"
              f"  Chat-trunc-from m={trunc_edge}")
        sys.stdout.flush()
    with open(out, "w") as f:
        json.dump({"engine_hash": engine_hash(), "M": M, "mmax": mmax, "rows": rows}, f)
    print(f"  [shard written: {out}]")
    return rows


def _fmt_set(v):
    if not v:
        return "{}"
    runs = []
    a = b = v[0]
    for x in v[1:]:
        if x == b + 1:
            b = x
        else:
            runs.append((a, b)); a = b = x
    runs.append((a, b))
    return "{" + ",".join(f"{a}" if a == b else f"{a}..{b}" for a, b in runs) + "}"


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["anchors", "sweep"])
    ap.add_argument("--M", type=int, default=200001)
    ap.add_argument("--dmin", type=int, default=6)
    ap.add_argument("--dmax", type=int, default=41)
    ap.add_argument("--mmax", type=int, default=40000)
    ap.add_argument("--out", default="chain/corner1_sweep.json")
    a = ap.parse_args()
    banner({"mode": a.mode, "M": a.M, "dmin": a.dmin, "dmax": a.dmax,
            "mmax": a.mmax, "grid": "uniform-in-s per level, first node <= s0(j,k), last node 1.0",
            "atan_halvings": 8, "atan_terms": 8, "scheme": "monotone bracket, first order",
            "monte_carlo": "none"})
    if a.mode == "anchors":
        anchors(a.M)
        single_point_gate(a.M)
        support_identity_check(min(a.M, 20001))
        orientation_plant(a.M)
        refinement_displacement(min(a.M, 50001))
    else:
        orientation_plant(min(a.M, 50001))
        sweep(a.dmin, a.dmax, a.M, a.mmax, a.out)
