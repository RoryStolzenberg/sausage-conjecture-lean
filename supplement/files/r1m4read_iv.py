#!/usr/bin/env python3
r"""r1m4read_iv.py -- LANE R1M4READ.  Interval arithmetic and a kind-different enclosure of the
union area of <= 4 caps on S^2, importing nothing of r1m4_ or sixcap1_lib.

INTERVALS.  A pair (lo, hi) of float64.  + - * / sqrt are IEEE correctly rounded, so the exact
result of an operation on the endpoints lies within one ulp of the computed one: every bound is
pushed outward by math.nextafter.  cos/sin: argument reduced to |r| <= pi/2 (+ the width of the
pi enclosure) by an integer multiple of the pi enclosure, then the Taylor polynomial of degree 24
evaluated in interval arithmetic plus the Lagrange remainder |r|^26/26! (all derivatives of cos
are bounded by 1), so no libm transcendental enters any bound.  acos: bisection on that cos.
No guard constant anywhere; the only assumptions are IEEE-754 correct rounding of + - * / sqrt
and the enclosure PI_LO < pi < PI_HI (float64 pi rounds DOWN: 3.141592653589793 < 3.14159265358979323...).

THE AREA (meridian slicing, Archimedes).  On S^2 the area element is dz dphi.  For the
half-meridian at azimuth phi, parametrised by z = cos(theta) in [-1, 1] (theta in [0, pi]), the
cap {<u, eta> >= C} meets it where  a sin(theta) + b cos(theta) >= C  with a = eta_x cos(phi) +
eta_y sin(phi) and b = eta_z.  Writing r = sqrt(a^2 + b^2), s = sqrt(r^2 - C^2):
  * empty if C > r; the whole half-meridian if C <= -r;
  * otherwise the two roots of  a sin(theta) + b cos(theta) = C  have
        z_+ = (b C - a s) / r^2,   z_- = (b C + a s) / r^2
    (cos of theta_0 +- beta with cos theta_0 = b/r, sin theta_0 = a/r, cos beta = C/r);
  * a >= 0: the set is ONE interval [z_lo, z_hi] with z_hi = 1 if the north pole is in the cap
    (b >= C) else z_-, and z_lo = -1 if the south pole is in the cap (-b >= C) else z_+;
  * a < 0:  the set is [z_+, 1] (present iff b >= C) union [-1, z_-] (present iff -b >= C).
  (a >= 0 makes  a sqrt(1 - z^2) + b z  concave in z, a < 0 convex; the pole tests decide which
  ends are present; the derivation is in chain/r1m4read_READ.md sec 3.)
The z-measure of the union of the caps' sets along one half-meridian is monotone in every set, so
with every endpoint an interval the INNER sets (endpoints moved inward) give a lower bound and the
OUTER sets an upper bound; where a case test (sign of a, a pole test, empty/full) is undecidable
for the interval inputs, the inner set is the intersection and the outer the union over the
undecided cases.  Integrating over phi in [0, 2 pi): panels are dyadic subdivisions of a uniform
grid of N0 (a power of two, multiple of four) panels; over a panel cos(phi), sin(phi) are enclosed
by the interval cos/sin of the panel's closed hull; a panel is refined until its measure
enclosure is narrower than tol or the depth limit is reached.  The area fraction is
(1/4 pi) * sum(lambda * 2 pi / (N0 2^depth)) = sum(lambda * w) / 2 with w an exact power of two.

Public: union_area(cx, cy, cz, C, k, tol, maxdepth, N0) -> (lo, hi, panels), the enclosure of
the area FRACTION of the union of the k caps with interval centres (cx, cy, cz)[i] = (lo, hi)
and interval thresholds C[i] = (cos radius lo, hi).
"""
import math
import numpy as np
from numba import njit

INF = math.inf
PI_LO = 3.141592653589793          # float64(pi) < pi
PI_HI = math.nextafter(PI_LO, INF)


# Outward rounding.  For a normal float x > 0, x * (1 + 2^-51) has exact value >= x + 2 ulp(x)
# (ulp(x) <= x 2^-52), so its round-to-nearest is >= x + ulp(x): strictly above x, within 3 ulp.
# The same for x < 0 with (1 - 2^-51).  Zero maps to the smallest subnormal.  This is cheaper than
# a libm nextafter call and, unlike it, needs no assumption beyond IEEE round-to-nearest.
_UPF = 1.0 + 2.0 ** -51
_DNF = 1.0 - 2.0 ** -51
_TINY = 5e-324


_MINNORM = 2.2250738585072014e-308


@njit(cache=True)
def dn(x):
    if x > _MINNORM:
        return x * _DNF
    if x < -_MINNORM:
        return x * _UPF
    return math.nextafter(x, -INF)     # zero and subnormals: the relative step is not an ulp there


@njit(cache=True)
def up(x):
    if x > _MINNORM:
        return x * _UPF
    if x < -_MINNORM:
        return x * _DNF
    return math.nextafter(x, INF)


@njit(cache=True)
def iadd(a0, a1, b0, b1):
    return dn(a0 + b0), up(a1 + b1)


@njit(cache=True)
def isub(a0, a1, b0, b1):
    return dn(a0 - b1), up(a1 - b0)


@njit(cache=True)
def imul(a0, a1, b0, b1):
    p1 = a0 * b0; p2 = a0 * b1; p3 = a1 * b0; p4 = a1 * b1
    return dn(min(min(p1, p2), min(p3, p4))), up(max(max(p1, p2), max(p3, p4)))


@njit(cache=True)
def isqr(a0, a1):
    if a0 >= 0.0:
        return dn(a0 * a0), up(a1 * a1)
    if a1 <= 0.0:
        return dn(a1 * a1), up(a0 * a0)
    return 0.0, up(max(a0 * a0, a1 * a1))


@njit(cache=True)
def idiv(a0, a1, b0, b1):
    """[a]/[b]; (-inf, inf) when [b] contains 0."""
    if b0 <= 0.0 <= b1:
        return -INF, INF
    q1 = a0 / b0; q2 = a0 / b1; q3 = a1 / b0; q4 = a1 / b1
    return dn(min(min(q1, q2), min(q3, q4))), up(max(max(q1, q2), max(q3, q4)))


@njit(cache=True)
def isqrt(a0, a1):
    """sqrt of [a] intersected with [0, inf): the caller has established the true value is >= 0."""
    if a1 < 0.0:
        return 0.0, 0.0
    if a0 < 0.0:
        a0 = 0.0
    return dn(math.sqrt(a0)), up(math.sqrt(a1))


@njit(cache=True)
def _cos_reduced(r0, r1):
    """cos on an interval [r0, r1] with |r| <= pi/2 + 1e-12: Taylor degree 24 in interval
    arithmetic + Lagrange remainder |r|^26 / 26!  (valid for ANY r; the bound on |r| only makes
    the remainder tiny)."""
    x2_0, x2_1 = isqr(r0, r1)
    s0 = 1.0; s1 = 1.0
    t0 = 1.0; t1 = 1.0
    for j in range(1, 13):
        t0, t1 = imul(t0, t1, x2_0, x2_1)
        d = float((2 * j - 1) * (2 * j))
        t0, t1 = idiv(t0, t1, d, d)
        if j % 2 == 1:
            s0, s1 = isub(s0, s1, t0, t1)
        else:
            s0, s1 = iadd(s0, s1, t0, t1)
    # remainder: |r|^26 / 26!
    m = max(abs(r0), abs(r1))
    p0 = 1.0; p1 = 1.0
    for _ in range(26):
        p0, p1 = imul(p0, p1, m, m)
    fac = 403291461126605635584000000.0     # 26!  (exactly representable? no: use its float, rounded DOWN below)
    R = up(p1 / dn(fac))
    s0 = dn(s0 - R); s1 = up(s1 + R)
    return max(s0, -1.0), min(s1, 1.0)


@njit(cache=True)
def cos_pt(x):
    """cos at an exact float x, as an interval.  Reduce by k * pi with pi the enclosure."""
    k = math.floor(x / PI_LO + 0.5)        # nearest integer to x / pi (any integer is valid)
    kp0 = dn(k * PI_LO); kp1 = up(k * PI_HI)
    if k < 0:
        kp0 = dn(k * PI_HI); kp1 = up(k * PI_LO)
    r0, r1 = isub(x, x, kp0, kp1)          # r = x - k pi, |r| <= pi/2 + tiny
    c0, c1 = _cos_reduced(r0, r1)
    if k % 2 == 0:
        return c0, c1
    return -c1, -c0


@njit(cache=True)
def _crit_inside(x0, x1, off):
    """is some  off + 2 pi m  (m integer) possibly inside [x0, x1]?  off in {0, pi} given as a
    multiple (0 or 1) of the pi enclosure."""
    mc = math.floor((0.5 * (x0 + x1) - off * PI_LO) / (2.0 * PI_LO) + 0.5)
    for m in range(mc - 2, mc + 3):
        q = 2 * m + off
        if q >= 0:
            lo = dn(q * PI_LO); hi = up(q * PI_HI)
        else:
            lo = dn(q * PI_HI); hi = up(q * PI_LO)
        if hi >= x0 and lo <= x1:
            return True
    return False


@njit(cache=True)
def icos(x0, x1):
    """cos over the closed interval [x0, x1]."""
    if x1 - x0 >= 2.0 * PI_LO:
        return -1.0, 1.0
    a0, a1 = cos_pt(x0)
    b0, b1 = cos_pt(x1)
    lo = min(a0, b0); hi = max(a1, b1)
    if _crit_inside(x0, x1, 0):
        hi = 1.0
    if _crit_inside(x0, x1, 1):
        lo = -1.0
    return lo, hi


@njit(cache=True)
def isin(x0, x1):
    """sin x = cos(x - pi/2)."""
    y0, y1 = isub(x0, x1, 0.5 * PI_LO, 0.5 * PI_HI)
    return icos(y0, y1)


@njit(cache=True)
def iacos(x0, x1):
    """acos over [x0, x1] (intersected with [-1, 1]) by bisection on the interval cos."""
    if x1 > 1.0:
        x1 = 1.0
    if x0 < -1.0:
        x0 = -1.0
    if x0 > x1:
        return 0.0, PI_HI
    # theta_lo: cos_lo(theta_lo) >= x1 ; theta_hi: cos_hi(theta_hi) <= x0
    tlo = 0.0; thi = PI_HI
    # lower end
    a = 0.0; b = PI_HI
    for _ in range(64):
        m = 0.5 * (a + b)
        c0, c1 = cos_pt(m)
        if c0 >= x1:
            a = m
        else:
            b = m
    tlo = a
    a = 0.0; b = PI_HI
    for _ in range(64):
        m = 0.5 * (a + b)
        c0, c1 = cos_pt(m)
        if c1 <= x0:
            b = m
        else:
            a = m
    thi = b
    if thi < tlo:
        thi = tlo
    return tlo, thi


# ------------------------------------------------------------------ the meridian kernel
@njit(cache=True)
def _cap_pieces(a0, a1, b0, b1, C0, C1, inn, ninn, out, nout):
    """append to inn[ninn:] (inner, subset) and out[nout:] (outer, superset) the z-intervals of
    {theta in [0, pi] : a sin theta + b cos theta >= C} for every (a, b, C) in the input intervals.
    Returns the new counts."""
    a2_0, a2_1 = isqr(a0, a1)
    b2_0, b2_1 = isqr(b0, b1)
    r2_0, r2_1 = iadd(a2_0, a2_1, b2_0, b2_1)
    r0, r1 = isqrt(r2_0, r2_1)
    if r1 > 1.0:
        r1 = 1.0
    if C0 > r1:                        # certainly empty
        return ninn, nout
    if C1 <= -r1:                      # certainly the whole half-meridian: min g = -r >= C for every r <= r1
        inn[ninn, 0] = -1.0; inn[ninn, 1] = 1.0; ninn += 1
        out[nout, 0] = -1.0; out[nout, 1] = 1.0; nout += 1
        return ninn, nout
    NPc = b0 >= C1; NPp = b1 >= C0             # north pole in the cap: certain / possible
    SPc = b1 <= -C1; SPp = b0 <= -C0           # south pole in the cap: certain / possible
    if r2_0 <= 0.0:                    # cannot divide: trivial enclosure (no inner piece)
        out[nout, 0] = -1.0; out[nout, 1] = 1.0; nout += 1
        return ninn, nout
    C2_0, C2_1 = isqr(C0, C1)
    d0, d1 = isub(r2_0, r2_1, C2_0, C2_1)
    s0, s1 = isqrt(d0, d1)
    bC0, bC1 = imul(b0, b1, C0, C1)
    aS0, aS1 = imul(a0, a1, s0, s1)
    n0, n1 = isub(bC0, bC1, aS0, aS1)
    zp0, zp1 = idiv(n0, n1, r2_0, r2_1)        # z_+ = (bC - a s)/r^2
    n0, n1 = iadd(bC0, bC1, aS0, aS1)
    zm0, zm1 = idiv(n0, n1, r2_0, r2_1)        # z_- = (bC + a s)/r^2
    zp0 = max(zp0, -1.0); zp1 = min(zp1, 1.0); zm0 = max(zm0, -1.0); zm1 = min(zm1, 1.0)
    APOSc = a0 >= 0.0; ANEGc = a1 < 0.0
    emptyp = C1 > r0                   # possibly empty
    # ---- OUTER (union over the undecided cases)
    if not ANEGc:                      # a >= 0 possible: one interval
        lo = -1.0 if SPp else zp0
        hi = 1.0 if NPp else zm1
        if lo <= hi:
            out[nout, 0] = lo; out[nout, 1] = hi; nout += 1
    if not APOSc:                      # a < 0 possible: north and/or south piece
        if NPp:
            out[nout, 0] = zp0; out[nout, 1] = 1.0; nout += 1
        if SPp:
            out[nout, 0] = -1.0; out[nout, 1] = zm1; nout += 1
    # ---- INNER (intersection over the undecided cases)
    if APOSc:
        if emptyp and not (NPc or SPc):
            return ninn, nout
        lo = -1.0 if SPc else zp1
        hi = 1.0 if NPc else zm0
        if lo < hi:
            inn[ninn, 0] = lo; inn[ninn, 1] = hi; ninn += 1
    elif ANEGc:
        if NPc and zp1 < 1.0:
            inn[ninn, 0] = zp1; inn[ninn, 1] = 1.0; ninn += 1
        if SPc and zm0 > -1.0:
            inn[ninn, 0] = -1.0; inn[ninn, 1] = zm0; ninn += 1
    else:
        Ilo = -1.0 if SPc else zp1
        Ihi = 1.0 if NPc else zm0
        if NPc:
            lo = max(zp1, Ilo); hi = min(1.0, Ihi)
            if lo < hi:
                inn[ninn, 0] = lo; inn[ninn, 1] = hi; ninn += 1
        if SPc:
            lo = max(-1.0, Ilo); hi = min(zm0, Ihi)
            if lo < hi:
                inn[ninn, 0] = lo; inn[ninn, 1] = hi; ninn += 1
    return ninn, nout


@njit(cache=True)
def _umeasure(P, n, roundup):
    """measure of the union of the n intervals P[:n] (clipped to [-1, 1]); the sum is rounded
    up or down as asked."""
    if n == 0:
        return 0.0
    # insertion sort by start
    for i in range(1, n):
        a0 = P[i, 0]; a1 = P[i, 1]
        j = i - 1
        while j >= 0 and P[j, 0] > a0:
            P[j + 1, 0] = P[j, 0]; P[j + 1, 1] = P[j, 1]
            j -= 1
        P[j + 1, 0] = a0; P[j + 1, 1] = a1
    tot = 0.0
    cs = max(P[0, 0], -1.0); ce = min(P[0, 1], 1.0)
    for i in range(1, n):
        s = max(P[i, 0], -1.0); e = min(P[i, 1], 1.0)
        if s <= ce:
            if e > ce:
                ce = e
        else:
            if ce > cs:
                tot = up(tot + up(ce - cs)) if roundup else dn(tot + dn(ce - cs))
            cs = s; ce = e
    if ce > cs:
        tot = up(tot + up(ce - cs)) if roundup else dn(tot + dn(ce - cs))
    return tot


@njit(cache=True)
def _panel(cx, cy, cz, C, k, c0, c1, s0, s1, inn, out):
    """(lambda_lo, lambda_hi) for the half-meridians of a panel whose cos(phi) in [c0, c1] and
    sin(phi) in [s0, s1]."""
    ninn = 0; nout = 0
    for i in range(k):
        p0, p1 = imul(cx[i, 0], cx[i, 1], c0, c1)
        q0, q1 = imul(cy[i, 0], cy[i, 1], s0, s1)
        a0, a1 = iadd(p0, p1, q0, q1)
        ninn, nout = _cap_pieces(a0, a1, cz[i, 0], cz[i, 1], C[i, 0], C[i, 1], inn, ninn, out, nout)
    lo = _umeasure(inn, ninn, False)
    hi = _umeasure(out, nout, True)
    if hi > 2.0:
        hi = 2.0
    if lo < 0.0:
        lo = 0.0
    return lo, hi


@njit(cache=True)
def sincos_t(t):
    """(cos, sin) of 2 pi t at an exact float t, as intervals.  2 pi t = k pi + r with k = round(2t)
    and r = (2t - k) pi, 2t - k exact, |r| <= pi/2; Taylor for cos r and sin r (degree 24 / 25) in
    interval arithmetic with Lagrange remainders |r|^26/26! and |r|^27/27! (both < 2e-21 for
    |r| <= pi/2 + 1e-12, the constant used); the sign (-1)^k applies to both."""
    k = math.floor(2.0 * t + 0.5)
    dl = 2.0 * t - k                       # exact
    if dl >= 0.0:
        r0 = dn(dl * PI_LO); r1 = up(dl * PI_HI)
    else:
        r0 = dn(dl * PI_HI); r1 = up(dl * PI_LO)
    x2_0, x2_1 = isqr(r0, r1)
    c0 = 1.0; c1 = 1.0; s0 = r0; s1 = r1
    tc0 = 1.0; tc1 = 1.0; ts0 = r0; ts1 = r1
    for j in range(1, 13):
        tc0, tc1 = imul(tc0, tc1, x2_0, x2_1)
        d = float((2 * j - 1) * (2 * j))
        tc0, tc1 = idiv(tc0, tc1, d, d)
        ts0, ts1 = imul(ts0, ts1, x2_0, x2_1)
        d = float((2 * j) * (2 * j + 1))
        ts0, ts1 = idiv(ts0, ts1, d, d)
        if j % 2 == 1:
            c0, c1 = isub(c0, c1, tc0, tc1); s0, s1 = isub(s0, s1, ts0, ts1)
        else:
            c0, c1 = iadd(c0, c1, tc0, tc1); s0, s1 = iadd(s0, s1, ts0, ts1)
    if max(abs(r0), abs(r1)) > 1.5707963267949:
        return -1.0, 1.0, -1.0, 1.0          # never for |dl| <= 1/2; trivial enclosure if it were
    R = 2e-21
    c0 = max(dn(c0 - R), -1.0); c1 = min(up(c1 + R), 1.0)
    s0 = max(dn(s0 - R), -1.0); s1 = min(up(s1 + R), 1.0)
    if k % 2 == 0:
        return c0, c1, s0, s1
    return -c1, -c0, -s1, -s0


@njit(cache=True)
def union_area(cx, cy, cz, C, k, tol, maxdepth, N0):
    """enclosure (lo, hi) of the area FRACTION of the union of k caps; also the panel count.
    Azimuth phi = 2 pi t, t in [0, 1]; panels are dyadic subdivisions of N0 (a power of two,
    multiple of 4) uniform t-panels, so every critical point of cos/sin (4t integer) is a panel
    ENDPOINT and the hull of the endpoint enclosures is a rigorous enclosure over the panel."""
    inn = np.empty((2 * k + 2, 2)); out = np.empty((3 * k + 2, 2))
    NS = maxdepth + 2 + N0
    SJ = np.empty(NS, dtype=np.int64); SD = np.empty(NS, dtype=np.int64)
    ST = np.empty((NS, 8))                   # c0lo c0hi s0lo s0hi c1lo c1hi s1lo s1hi at the two endpoints
    top = 0
    # endpoint trig of the uniform grid
    G = np.empty((N0 + 1, 4))
    for j in range(N0 + 1):
        a, b, c, d = sincos_t(j / N0)
        G[j, 0] = a; G[j, 1] = b; G[j, 2] = c; G[j, 3] = d
    for j in range(N0 - 1, -1, -1):
        SJ[top] = j; SD[top] = 0
        for q in range(4):
            ST[top, q] = G[j, q]; ST[top, 4 + q] = G[j + 1, q]
        top += 1
    Slo = 0.0; Shi = 0.0; npan = 0
    while top > 0:
        top -= 1
        j = SJ[top]; d = SD[top]
        p0 = ST[top, 0]; p1 = ST[top, 1]; p2 = ST[top, 2]; p3 = ST[top, 3]
        p4 = ST[top, 4]; p5 = ST[top, 5]; p6 = ST[top, 6]; p7 = ST[top, 7]
        c0 = min(p0, p4); c1 = max(p1, p5)
        s0 = min(p2, p6); s1 = max(p3, p7)
        lo, hi = _panel(cx, cy, cz, C, k, c0, c1, s0, s1, inn, out)
        n = N0 * (1 << d)
        if hi - lo > tol and d < maxdepth:
            tm = (2 * j + 1) / (2 * n)       # exact dyadic midpoint
            ma, mb, mc, md = sincos_t(tm)
            # right child [tm, t1]: near endpoint = mid, far endpoint = parent's far endpoint
            SJ[top] = 2 * j + 1; SD[top] = d + 1
            ST[top, 0] = ma; ST[top, 1] = mb; ST[top, 2] = mc; ST[top, 3] = md
            ST[top, 4] = p4; ST[top, 5] = p5; ST[top, 6] = p6; ST[top, 7] = p7
            top += 1
            # left child [t0, tm]: near endpoint = parent's near endpoint, far endpoint = mid
            SJ[top] = 2 * j; SD[top] = d + 1
            ST[top, 0] = p0; ST[top, 1] = p1; ST[top, 2] = p2; ST[top, 3] = p3
            ST[top, 4] = ma; ST[top, 5] = mb; ST[top, 6] = mc; ST[top, 7] = md
            top += 1
            continue
        w = 1.0 / n
        Slo = dn(Slo + lo * w); Shi = up(Shi + hi * w)
        npan += 1
    return 0.5 * Slo, min(1.0, 0.5 * Shi), npan


def centres_iv(E):
    """helper for callers with EXACT float centres: interval arrays (k, 2) per coordinate."""
    E = np.asarray(E, dtype=float)
    k = E.shape[0]
    cx = np.empty((k, 2)); cy = np.empty((k, 2)); cz = np.empty((k, 2))
    for i in range(k):
        cx[i] = E[i, 0]; cy[i] = E[i, 1]; cz[i] = E[i, 2]
    return cx, cy, cz


def q3_iv():
    """Q_3 with EXACT pairwise inner product 3/4, as interval centres: q_i = (rho cos(2 pi i/3),
    rho sin(2 pi i/3), t) with t^2 = 5/6, rho^2 = 1/6: <q_i, q_j> = rho^2 (-1/2) + t^2 = 3/4."""
    t0, t1 = isqrt(dn(5.0 / 6.0), up(5.0 / 6.0))
    r0, r1 = isqrt(dn(1.0 / 6.0), up(1.0 / 6.0))
    h0, h1 = isqrt(dn(0.75), up(0.75))            # sqrt(3)/2 = sqrt(3/4)
    rh0, rh1 = imul(r0, r1, h0, h1)               # rho sqrt(3)/2
    cx = np.empty((3, 2)); cy = np.empty((3, 2)); cz = np.empty((3, 2))
    cx[0] = (r0, r1); cy[0] = (0.0, 0.0); cz[0] = (t0, t1)
    cx[1] = (-0.5 * r1, -0.5 * r0); cy[1] = (rh0, rh1); cz[1] = (t0, t1)
    cx[2] = (-0.5 * r1, -0.5 * r0); cy[2] = (-rh1, -rh0); cz[2] = (t0, t1)
    return cx, cy, cz


GAMMA = iacos(0.75, 0.75)      # enclosure of arccos(3/4)
