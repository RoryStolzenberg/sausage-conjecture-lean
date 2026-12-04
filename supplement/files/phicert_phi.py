#!/usr/bin/env python3
"""phicert_phi.py -- interval-arithmetic CERTIFICATE of the continuum-rim
function Phi_d (polkproof_POLK.md sec 2.3 / sec 4; levyread_READ.md sec 5).

    Phi_d(R) = (2^{d/2} - T(d)) C_d(R - 45deg) - int_{45deg}^{90deg} w_d(t) C_d(R - t) dt,
    w_d(t)   = d csc^d t cot t,
    C_d(x)   = int_0^x sin^{d-2} / int_0^pi sin^{d-2}   (0 for x <= 0),
    T(d)     = 2 kappa_{d-1} / kappa_d = 2 Gamma(d/2 + 1) / (sqrt(pi) Gamma((d + 1)/2)).

Every number below is an mpmath `iv` interval (directed rounding).  Method:

  * C_d at a point by the exact recurrence I_n = -sin^{n-1} cos / n + (n-1)/n I_{n-2};
    C_d on an interval by its monotonicity (endpoint evaluation).
  * int w_d(t) g(R - t) dt by TAYLOR-MODEL quadrature in t: the interval
    [45deg, min(90deg, R)] is cut into N pieces; on each piece the integrand's
    Taylor jet of order K is computed at the midpoint (coefficients 0..K-1)
    and over the whole piece (coefficient K, the Lagrange remainder), K even,
    so  int = sum_{k even < K} c_k(mid) 2r^{k+1}/(k+1) + c_K(piece) 2r^{K+1}/(K+1)
    exactly (h^K >= 0 is a nonnegative weight).
  * R-boxes by MONOTONE DECOMPOSITION: C_d(R - 45) and C_d(R - t) are both
    nondecreasing in R, so on [R1, R2]
        Phi_d(R) >= (2^{d/2} - T) C_d(R1 - 45) - I(R2)            (VALUE test)
    and, for R2 <= 135deg (where sin^{d-2}(R - t) is nondecreasing in R),
        Phi_d'(R) >= (2^{d/2} - T) C_d'(R1 - 45) - J(R2)           (SLOPE test)
    with I(R) = int w C(R - t), J(R) = int w C'(R - t), C' = sin^{d-2}/Z.
    A chain of boxes from the left end, each passing VALUE (>= the target) or
    SLOPE (> 0), proves Phi_d(R) >= Phi_d(left end) on the union: induction
    along the chain.

Budgets are WORK counts (rule 5): boxes per interval, minimum box width.
No wall clock is read.  Run:  python3 -u phicert_phi.py 5   |   python3 -u phicert_phi.py 6 29 [procs]
"""
import hashlib
import os
import sys
from fractions import Fraction

from mpmath import iv

iv.prec = 113

HERE = os.path.dirname(os.path.abspath(__file__))


def content_hash():
    """sha256[:16] of this file (no project-local imports)."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


PI = iv.pi
ZERO = iv.mpf(0)
ONE = iv.mpf(1)


def ivq(q):
    """Exact rational -> enclosing interval."""
    q = Fraction(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def rad(deg_q):
    """Degrees (exact Fraction) -> radians (interval)."""
    return ivq(deg_q) * PI / 180


def todeg(x):
    return x * 180 / PI


def lo(x):
    return x.a.a if hasattr(x.a, "a") else x.a


def flo(x):
    return float(iv.mpf(x).a)


def fhi(x):
    return float(iv.mpf(x).b)


def hull(x, y):
    return iv.mpf([iv.mpf(x).a, iv.mpf(y).b])


# ----------------------------------------------------------------- dimension


def gamma_half(n):
    """Gamma(n/2) = (rational, has_sqrt_pi)."""
    if n % 2 == 0:
        k = n // 2
        f = Fraction(1)
        for j in range(1, k):
            f *= j
        return f, False
    # Gamma(1/2) = sqrt(pi); Gamma(x + 1) = x Gamma(x)
    f = Fraction(1)
    x = Fraction(1, 2)
    while x < Fraction(n, 2):
        f *= x
        x += 1
    return f, True


def T_exact(d):
    """T(d) = 2 Gamma(d/2 + 1) / (sqrt(pi) Gamma((d + 1)/2)), as an interval
    from the exact rational part and one power of pi."""
    g1, s1 = gamma_half(d + 2)
    g2, s2 = gamma_half(d + 1)
    q = 2 * g1 / g2
    # sqrt(pi) powers: numerator s1, denominator 1 + s2
    p = (1 if s1 else 0) - 1 - (1 if s2 else 0)   # in units of sqrt(pi); always even
    if not (p % 2 == 0):
        raise RuntimeError("check failed: p % 2 == 0")
    return ivq(q) * PI ** (p // 2), q, p // 2


class Dim:
    def __init__(self, d, T_override=None):
        self.d = d
        self.n = d - 2
        T, self.Tq, self.Tpi = T_exact(d)
        self.T = T if T_override is None else T_override
        self.two_half = iv.mpf(2) ** (d // 2) * (iv.sqrt(2) if d % 2 else ONE)   # 2^{d/2}
        self.A = self.two_half - self.T
        # Z_n = int_0^pi sin^n: Z_0 = pi, Z_1 = 2, Z_n = (n-1)/n Z_{n-2}
        Z = [PI, iv.mpf(2)]
        for k in range(2, self.n + 1):
            Z.append(Z[k - 2] * (k - 1) / k)
        self.Z = Z[self.n]
        self._cache_I = {}
        self._cache_J = {}
        self._wjets = {}

    # --- C_d and C_d' ---------------------------------------------------
    def Ipt(self, x):
        """int_0^x sin^n, x a (thin) interval, by the exact recurrence."""
        s, c = iv.sin(x), iv.cos(x)
        n = self.n
        if n % 2 == 0:
            I = x
            k0 = 2
        else:
            I = 1 - c
            k0 = 3
        sp = s if n % 2 == 0 else s * s    # sin^{k-1} for k = k0
        for k in range(k0, n + 1, 2):
            I = -sp * c / k + I * (k - 1) / k
            sp = sp * s * s
        return I

    def C(self, x):
        """C_d on an interval x (radians), by monotonicity; 0 for x <= 0, 1 for x >= pi."""
        x = iv.mpf(x)
        a, b = x.a, x.b
        if b <= 0:
            return ZERO
        if a >= PI.b:
            return ONE
        lo_ = ZERO if a <= 0 else (self.Ipt(a) / self.Z).a
        hi_ = ONE if b >= PI.a else (self.Ipt(b) / self.Z).b
        return iv.mpf([iv.mpf(lo_).a, iv.mpf(hi_).b])

    def Cp(self, x):
        """C_d'(x) = sin^n x / Z for x in [0, pi/2] (nondecreasing there), by endpoints."""
        x = iv.mpf(x)
        if not (x.b <= (PI / 2).a):
            raise RuntimeError("C' monotone only on [0, pi/2]")
        a = ZERO if x.a <= 0 else iv.sin(x.a) ** self.n / self.Z
        b = iv.sin(x.b) ** self.n / self.Z
        return iv.mpf([iv.mpf(a).a, iv.mpf(b).b])

    def Cinv_enclose(self, y, steps=140):
        """rho with C(rho) = y (y an interval inside (0, 1)): returns an interval
        [ra, rb] with C(ra).b < y.a and C(rb).a > y.b (so ra < rho < rb)."""
        # lower end: largest ra with C(ra).b < y.a
        ra_lo, ra_hi = ZERO.a, PI.a
        for _ in range(steps):
            mid = (iv.mpf(ra_lo) + iv.mpf(ra_hi)) / 2
            mid = mid.a
            if (self.Ipt(iv.mpf(mid)) / self.Z).b < iv.mpf(y).a:
                ra_lo = mid
            else:
                ra_hi = mid
        rb_lo, rb_hi = ZERO.a, PI.a
        for _ in range(steps):
            mid = ((iv.mpf(rb_lo) + iv.mpf(rb_hi)) / 2).b
            if (self.Ipt(iv.mpf(mid)) / self.Z).a > iv.mpf(y).b:
                rb_hi = mid
            else:
                rb_lo = mid
        if not ((self.Ipt(iv.mpf(ra_lo)) / self.Z).b < iv.mpf(y).a):
            raise RuntimeError("check failed: (self.Ipt(iv.mpf(ra_lo)) / self.Z).b < iv.mpf(y).a")
        if not ((self.Ipt(iv.mpf(rb_hi)) / self.Z).a > iv.mpf(y).b):
            raise RuntimeError("check failed: (self.Ipt(iv.mpf(rb_hi)) / self.Z).a > iv.mpf(y).b")
        return iv.mpf([ra_lo, rb_hi])

    # --- jets ------------------------------------------------------------
    @staticmethod
    def jmul(a, b, K):
        out = []
        for k in range(K + 1):
            s = a[0] * b[k]
            for i in range(1, k + 1):
                s = s + a[i] * b[k - i]
            out.append(s)
        return out

    @staticmethod
    def jrecip(a, K):
        inv0 = 1 / a[0]
        out = [inv0]
        for k in range(1, K + 1):
            s = a[1] * out[k - 1]
            for i in range(2, k + 1):
                s = s + a[i] * out[k - i]
            out.append(-s * inv0)
        return out

    def jpow(self, a, e, K):
        res = None
        base = a
        while e:
            if e & 1:
                res = base if res is None else self.jmul(res, base, K)
            e >>= 1
            if e:
                base = self.jmul(base, base, K)
        return res

    @staticmethod
    def sincos_jets(c, K, sign):
        """Jets in h of sin(c + sign h) and cos(c + sign h)."""
        s, co = iv.sin(c), iv.cos(c)
        cs = [s, co, -s, -co]
        cc = [co, -s, -co, s]
        S, Cc = [], []
        fact = 1
        for k in range(K + 1):
            if k:
                fact *= k
            sg = 1 if (sign > 0 or k % 2 == 0) else -1
            S.append(cs[k % 4] * sg / fact)
            Cc.append(cc[k % 4] * sg / fact)
        return S, Cc

    def wjet(self, c, K):
        """jet of w_d(t) = d cos t sin^{-(d+1)} t at t = c + h."""
        S, Cc = self.sincos_jets(c, K, +1)
        rs = self.jrecip(S, K)
        p = self.jpow(rs, self.d + 1, K)
        return [self.d * x for x in self.jmul(Cc, p, K)]

    def cscd_minus_T_jet(self, c, K):
        S, _ = self.sincos_jets(c, K, +1)
        rs = self.jrecip(S, K)
        p = self.jpow(rs, self.d, K)
        p[0] = p[0] - self.T
        return p

    def sinpow_jet(self, Rr, c, K):
        """jet of sin^n(R - t) at t = c + h (h -> R - c - h)."""
        S, _ = self.sincos_jets(Rr - c, K, -1)
        if self.n == 0:
            return [ONE] + [ZERO] * K
        return self.jpow(S, self.n, K)

    def Cjet(self, Rr, c, K):
        """jet of C_d(R - t) at t = c + h: c_0 = C(R - c), c_k = -(1/k)[sin^n(R - t)/Z]_{k-1}."""
        P = self.sinpow_jet(Rr, c, K)
        out = [self.C(Rr - c)]
        for k in range(1, K + 1):
            out.append(-P[k - 1] / (self.Z * k))
        return out

    # --- Taylor-model quadrature ----------------------------------------
    def pieces(self, a, b, N):
        out = []
        for j in range(N):
            t0 = a + (b - a) * j / N
            t1 = a + (b - a) * (j + 1) / N
            out.append(((t0 + t1) / 2, (t1 - t0) / 2, hull(t0, t1)))
        return out

    @staticmethod
    def integrate_jets(mid, rem, r, K):
        tot = ZERO
        for k in range(0, K, 2):
            tot = tot + mid[k] * 2 * r ** (k + 1) / (k + 1)
        tot = tot + rem[K] * 2 * r ** (K + 1) / (K + 1)
        return tot

    def _w_pieces(self, a, b, N, K, key):
        if key is not None and key in self._wjets:
            return self._wjets[key]
        out = []
        for m, r, H in self.pieces(a, b, N):
            out.append((m, r, H, self.wjet(m, K), self.wjet(H, K)))
        if key is not None:
            self._wjets[key] = out
        return out

    def upper_limit(self, Rq):
        """(interval upper limit, key) of the t-integral for R (exact degrees)."""
        if Rq <= 45:
            return None, None
        if Rq >= 90:
            return PI / 2, "full"
        return rad(Rq), None

    def I(self, Rq, N, K, kind="value"):
        """int_{45}^{min(90, R)} w(t) g(R - t) dt, g = C (value) or C' (slope)."""
        cache = self._cache_I if kind == "value" else self._cache_J
        if (Rq, N, K) in cache:
            return cache[(Rq, N, K)]
        b, key = self.upper_limit(Rq)
        if b is None:
            return ZERO
        a = PI / 4
        Rr = rad(Rq)
        tot = ZERO
        for m, r, H, wm, wh in self._w_pieces(a, b, N, K, key and (key, N, K)):
            if kind == "value":
                gm, gh = self.Cjet(Rr, m, K), self.Cjet(Rr, H, K)
            else:
                gm = [x / self.Z for x in self.sinpow_jet(Rr, m, K)]
                gh = [x / self.Z for x in self.sinpow_jet(Rr, H, K)]
            fm = self.jmul(wm, gm, K)
            fh = self.jmul(wh, gh, K)
            tot = tot + self.integrate_jets(fm, fh, r, K)
        cache[(Rq, N, K)] = tot
        return tot

    def Phi(self, Rq, N, K):
        """Phi_d(R) at an exact R (degrees), as an interval (w form)."""
        return self.A * self.C(rad(Rq) - PI / 4) - self.I(Rq, N, K)

    def Phi_rim(self, Rq, N, K):
        """RULER of a different expression: the direct rim integral
        (1 - T) C(R - 90) [R > 90] + (1/Z) int_{45}^{min(90,R)} (csc^d b - T) sin^n(R - b) db."""
        b, _ = self.upper_limit(Rq)
        if b is None:
            return ZERO
        Rr = rad(Rq)
        tot = ZERO
        for m, r, H in self.pieces(PI / 4, b, N):
            fm = self.jmul(self.cscd_minus_T_jet(m, K), self.sinpow_jet(Rr, m, K), K)
            fh = self.jmul(self.cscd_minus_T_jet(H, K), self.sinpow_jet(Rr, H, K), K)
            tot = tot + self.integrate_jets(fm, fh, r, K)
        tot = tot / self.Z
        if Rq > 90:
            tot = tot + (1 - self.T) * self.C(Rr - PI / 2)
        return tot

    def one_point(self):
        """Phi_d(180) closed form (the one-point code): 1/Z - T (1/2 - C(45)) + (1 - T)/2."""
        return 1 / self.Z - self.T * (ONE / 2 - self.C(PI / 4)) + (1 - self.T) / 2

    # --- box tests -------------------------------------------------------
    def value_lower(self, R1, R2, N, K):
        return self.A * self.C(rad(R1) - PI / 4) - self.I(R2, N, K, "value")

    def slope_lower(self, R1, R2, N, K):
        if not (R2 <= 135):
            raise RuntimeError("check failed: R2 <= 135")
        return self.A * self.Cp(rad(R1) - PI / 4) - self.I(R2, N, K, "slope")


# ---------------------------------------------------------------- the prover


def NK_for(d):
    """Quadrature resolution per d (HELD; printed).  Remainder ~ C(K+d, K)(r/0.785)^K."""
    K = 16
    N = 12 + d // 2
    return N, K


def certify(D, Rlo, Rhi, N, K, target=None, breaks=(90,), max_boxes=4000,
            min_width=Fraction(1, 10 ** 7)):
    """Two modes, both a left-to-right cover of [Rlo, Rhi] (exact degrees).

    target is None -- CLAIM: Phi_d(R) >= Phi_d(Rlo) for every R in [Rlo, Rhi].
        A box passes as VALUE if its decomposition lower bound exceeds Phi(Rlo).b,
        or as SLOPE (only when R2 <= 135 and the box continues an unbroken chain
        from Rlo) if Phi' > 0 on it.  Induction along the chain: on a SLOPE box
        Phi >= Phi(its left end), which lies in the previous box (or is Rlo).
    target = tau -- CLAIM: Phi_d(R) > tau on [Rlo, Rhi], VALUE boxes only.

    Returns dict(ok, boxes, n_value, n_slope, min_value_lower, argmin, tested)."""
    if target is None:
        thr = D.Phi(Rlo, N, K).b
        allow_slope = True
    else:
        thr = iv.mpf(target).b
        allow_slope = False
    pts = [Rlo] + [b for b in breaks if Rlo < b < Rhi] + [Rhi]
    stack = [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)][::-1]
    boxes = []
    tested = 0
    minv, argmin = None, None
    while stack:
        a, b = stack.pop()
        tested += 1
        if tested > max_boxes:
            return dict(ok=False, boxes=boxes, fail_at=(a, b), reason="box budget exhausted", tested=tested)
        v = D.value_lower(a, b, N, K)
        if v.a > thr:
            boxes.append((a, b, "V", v))
            if minv is None or v.a < minv:
                minv, argmin = v.a, (a, b)
            continue
        chained = (a == Rlo) if not boxes else (boxes[-1][1] == a)
        if allow_slope and b <= 135 and chained:
            sl = D.slope_lower(a, b, N, K)
            if sl.a > 0:
                boxes.append((a, b, "S", sl))
                continue
        if b - a < min_width:
            return dict(ok=False, boxes=boxes, fail_at=(a, b), reason="min box width reached", tested=tested,
                        last_value=v)
        mid = (a + b) / 2
        stack.append((mid, b))
        stack.append((a, mid))
    nV = sum(1 for x in boxes if x[2] == "V")
    return dict(ok=True, boxes=boxes, n_value=nV, n_slope=len(boxes) - nV, min_value_lower=minv,
                argmin=argmin, tested=tested, thr=thr)


def fq(q, nd=4):
    return f"{float(q):.{nd}f}"


def sci(x, nd=10):
    x = iv.mpf(x)
    return f"[{float(x.a):+.{nd}e}, {float(x.b):+.{nd}e}]"


def dec(x, nd=10):
    x = iv.mpf(x)
    return f"[{float(x.a):+.{nd}f}, {float(x.b):+.{nd}f}]"


def ceil_q(x, places=4):
    """Smallest decimal with `places` digits >= the interval's upper end (as Fraction)."""
    from mpmath import mpf, ceil
    u = iv.mpf(x).b
    k = int(ceil(mpf(u) * 10 ** places))
    q = Fraction(k, 10 ** places)
    if not (iv.mpf(ivq(q)).a >= u):
        raise RuntimeError("check failed: iv.mpf(ivq(q)).a >= u")
    return q


def floor_q(x, places=4):
    from mpmath import mpf, floor
    u = iv.mpf(x).a
    k = int(floor(mpf(u) * 10 ** places))
    q = Fraction(k, 10 ** places)
    if not (ivq(q).b <= u):
        raise RuntimeError("check failed: ivq(q).b <= u")
    return q


# ---------------------------------------------------------------- constants


def gamma_enclosure(steps=130):
    """gamma = arccos(3/4), by bisection with interval cos (decreasing on [0, pi])."""
    a, b = iv.mpf(0).a, (PI / 2).a
    for _ in range(steps):
        m = ((iv.mpf(a) + iv.mpf(b)) / 2).a
        if iv.cos(iv.mpf(m)).a > iv.mpf(3) / 4:
            a = m
        else:
            b = m
    lo_ = a
    a, b = iv.mpf(0).b, (PI / 2).a
    for _ in range(steps):
        m = ((iv.mpf(a) + iv.mpf(b)) / 2).b
        if iv.cos(iv.mpf(m)).b < iv.mpf(3) / 4:
            b = m
        else:
            a = m
    hi_ = b
    if not (iv.cos(iv.mpf(lo_)).a > iv.mpf(3) / 4 and iv.cos(iv.mpf(hi_)).b < iv.mpf(3) / 4):
        raise RuntimeError("check failed: iv.cos(iv.mpf(lo_)).a > iv.mpf(3) / 4 and iv.cos(iv.mpf(hi_)).b < iv.mpf(3) / 4")
    return iv.mpf([lo_, hi_])


def Rmax_enclosure(D, m, g):
    """R_max(m, gamma) = 180 + gamma/2 - C^{-1}(m C(gamma/2)), degrees, enclosed.
    Returns (interval, y = m C(gamma/2)) or (None, y) when y >= 1 (no such code)."""
    y = m * D.C(g / 2)
    if iv.mpf(y).b >= 1:
        return None, y
    rho = D.Cinv_enclose(y)
    R = PI + g / 2 - rho
    return todeg(R), y


def M_flat(D, g):
    """(ESC-Q) cap at the flat corner L = 2 sqrt 2 in CLOSED FORM:
    prover1_g2prime.esc_q_arity_cap (L561-567) with 6 -> d (grind741 sec 4.1 L485-487):
    M = T(d) / ((L/2)^d w),  w = int_0^r sin^{d-2}/cos^d / Z_d,  r = min(gamma/2, atan(2/L)).
    At L = 2 sqrt 2: gamma = arccos(3/4), atan(1/sqrt2) = 35.26 deg > gamma/2, so r = gamma/2,
    int_0^r tan^{d-2} sec^2 = tan^{d-1}(gamma/2)/(d-1), tan(gamma/2) = 7^{-1/2}:
    M = T(d) (d - 1) Z_d 7^{(d-1)/2} / 2^{d/2}."""
    d = D.d
    seven = iv.mpf(7) ** ((d - 1) // 2) * (iv.sqrt(7) if (d - 1) % 2 else ONE)
    return D.T * (d - 1) * D.Z * seven / D.two_half


# ---------------------------------------------------------------- rulers (quoted)

# levyread_phi.txt (engine c5ec46883d53ad6d), "## d = 5" block, the rim column at 9 decimals.
LEVY_D5 = [("46", "0.000000064"), ("50", "0.000036155"), ("60", "0.002271933"),
           ("85.5637", "0.059816193"), ("88", "0.069950682"), ("90", "0.078640759"),
           ("100", "0.123537757"), ("118.7", "0.171952695"), ("130", "0.145055637"),
           ("137.953", "0.091683986"), ("146", "0.008692047"), ("146.7167", "-0.000000598"),
           ("150", "-0.042255735"), ("180", "-0.516140759")]
# levyread_phi.txt, "## d in [5, 29]" table: T(d) (6 decimals) and Phi_d(R_h) by mpmath at 30 digits.
LEVY_T = {5: "1.875000", 6: "2.037183", 7: "2.187500", 8: "2.328209", 9: "2.460938", 10: "2.586899",
          11: "2.707031", 12: "2.822072", 13: "2.932617", 14: "3.039155", 15: "3.142090", 16: "3.241765",
          17: "3.338470", 18: "3.432457", 19: "3.523941", 20: "3.613113", 21: "3.700138", 22: "3.785165",
          23: "3.868326", 24: "3.949738", 25: "4.029506", 26: "4.107727", 27: "4.184487", 28: "4.259865",
          29: "4.333933"}
LEVY_PHIH = {5: "0.0598161926573", 6: "0.063587605311", 7: "0.0633744316191", 8: "0.0607768170938",
             9: "0.0568878262122", 10: "0.0524146015184", 11: "0.0477949140661", 12: "0.043286852739",
             13: "0.0390323241963", 14: "0.0351001311559", 15: "0.0315144177406", 16: "0.0282730694015",
             17: "0.0253593934691", 18: "0.0227493865296", 19: "0.0204161460543", 20: "0.0183324595815",
             21: "0.0164722479118", 22: "0.0148113001628", 23: "0.0133275810475", 24: "0.0120012878577",
             25: "0.0108147680296", 26: "0.00975236542703", 27: "0.00880023629439", 28: "0.00794615872764",
             29: "0.00717934888429"}
# levyread_phi.txt "## shape" block: Phi_d(180) one-point ruler at 6 decimals.
LEVY_180 = {5: "-0.516141", 6: "-0.611365", 8: "-0.771033", 12: "-1.018925", 20: "-1.396274", 29: "-1.741663"}

# M(d) quotations (the cell floors).  lencert1_LENCERT.md sec 8 table (L527-541, column `M(d)`);
# certdp2_gate2.txt G7 (L61-71, column `mine`); arityfree_ARITYFREE.md sec 4 (L129: d = 6 range
# `[199, 515]`; L135/L143: d = 7 `[427, 1249]`, `M(8)` is `1226`); grind741_GRIND741.md sec 4.1
# table (class cap: 198.8, 426.5, 907.5, 1910 at d = 6, 7, 8, 9; 1.67e+04 at d = 12; 4.17e+06 at d = 20).
M_LENCERT1 = {5: 86, 6: 194, 7: 424, 8: 907, 9: 1909, 10: 3970, 11: 8170, 12: 16675, 13: 33795,
              14: 68090, 15: 136483}
M_CERTDP2 = {5: 86, 6: 194, 7: 424, 8: 907, 9: 1909, 10: 3970, 11: 8170, 12: 16675, 13: 33796,
             14: 68090, 15: 136484}
M_ARITYFREE = {6: 199, 7: 427, 8: 1226}
M_GRIND741 = {6: "198.8", 7: "426.5", 8: "907.5", 9: "1910", 12: "1.67e+04", 20: "4.17e+06"}

R_H = Fraction("85.5637")


def within(x, s):
    """Does the interval x meet the printed decimal s (+- half a unit in its last place)?"""
    nd = len(s.split(".")[1]) if "." in s else 0
    tol = Fraction(1, 2 * 10 ** nd)
    v = Fraction(s)
    x = iv.mpf(x)
    return x.a <= ivq(v + tol).b and x.b >= ivq(v - tol).a


class Out:
    def __init__(self):
        self.lines = []

    def __call__(self, *a):
        s = " ".join(str(x) for x in a)
        print(s, flush=True)


P = Out()
FAILS = []


def gate(ok, what):
    P(f"  [{'PASS' if ok else 'FAIL'}] {what}")
    if not ok:
        FAILS.append(what)


def run_interval(D, Rlo, Rhi, N, K, label, list_boxes=False):
    res = certify(D, Rlo, Rhi, N, K)
    PhiL = D.Phi(Rlo, N, K)
    if not res["ok"]:
        P(f"  {label}: NOT CERTIFIED -- {res['reason']} at box [{fq(res['fail_at'][0], 7)}, {fq(res['fail_at'][1], 7)}] after {res['tested']} box tests")
        FAILS.append(label)
        return res, PhiL
    P(f"  {label}: CERTIFIED  Phi_{D.d}(R) >= Phi_{D.d}({fq(Rlo)}) for every R in [{fq(Rlo)}, {fq(Rhi)}] deg")
    P(f"    tested inequality in words: on each VALUE box the decomposition lower bound of Phi_{D.d} is GREATER THAN the upper end of the enclosure of Phi_{D.d}({fq(Rlo)}); on each SLOPE box the lower bound of Phi_{D.d}' is GREATER THAN 0")
    P(f"    Phi_{D.d}({fq(Rlo)}) in {dec(PhiL, 13)}  ->  certified lower bound on the interval: {float(PhiL.a):.13f} (binding point R = {fq(Rlo)} deg, the left end)")
    mv = res["min_value_lower"]
    P(f"    boxes: {len(res['boxes'])} accepted ({res['n_slope']} SLOPE, {res['n_value']} VALUE), {res['tested']} tested; "
      f"smallest VALUE-box lower bound {float(mv):+.6f} on [{fq(res['argmin'][0])}, {fq(res['argmin'][1])}]; "
      f"slope chain reaches {fq(max([b[1] for b in res['boxes'] if b[2] == 'S'] or [Rlo]))} deg; quadrature N = {N} pieces x order K = {K}")
    if list_boxes:
        for a, b, kind, v in res["boxes"]:
            P(f"      [{fq(a, 7):>12}, {fq(b, 7):>12}] {kind}  lower {float(v.a):+.9e}")
    return res, PhiL


def main_d5():
    d = 5
    D = Dim(d)
    N, K = NK_for(d)
    P(f"## d = 5 -- band D5H (d5.h1-sliver).  HELD: T = 15/8 exact; hole end R_h = 85.5637 deg; arity floor m = 59 (cell d5.h1-sliver, marker text 'D5H is therefore m in [59, 211]'); gamma = arccos(3/4); quadrature N = {N}, K = {K}; iv.prec = {iv.prec} bits; box budget 4000, min box width 1e-7 deg; breakpoint 90 deg")
    P(f"  T(5) = {D.T}  (exact rational {D.Tq} x pi^{D.Tpi});  2^(5/2) - T = {dec(D.A, 12)};  Z_5 = int_0^pi sin^3 = {dec(D.Z, 12)} (= 4/3)")
    gate(within(D.T, LEVY_T[5]), f"RULER T(5) vs levyread {LEVY_T[5]}")

    P("\n### constants")
    g = gamma_enclosure()
    P(f"  gamma = arccos(3/4) in {dec(todeg(g), 12)} deg  (= {dec(g, 15)} rad; bisection with interval cos)")
    Cg = D.C(g / 2)
    P(f"  C_5(gamma/2) in {sci(Cg, 12)}   (levyread 0.0030611; polkproof 0.0030600...)")
    gate(within(Cg, "0.0030611"), "RULER C_5(gamma/2) vs levyread 0.0030611")
    Rm59, y59 = Rmax_enclosure(D, 59, g)
    rho59 = PI + g / 2 - Rm59 * PI / 180
    P(f"  59 C_5(gamma/2) in {sci(y59, 12)};  C_5^-1(59 C_5(gamma/2)) in {dec(todeg(rho59), 9)} deg (levyread 62.752)")
    P(f"  R_max(59) = 180 + gamma/2 - C_5^-1(59 C_5(gamma/2)) in {dec(Rm59, 9)} deg")
    R_hi = ceil_q(Rm59, 4)
    P(f"  certification right end: R_max(59) rounded UP to 1e-4 deg = {fq(R_hi)} deg (no further slack taken)")
    t2 = (2 / iv.sqrt(3) - 1) / 2
    cRh = iv.cos(rad(R_H))
    P(f"  t(2) = (2/sqrt3 - 1)/2 in {dec(t2, 15)};  cos(85.5637 deg) in {dec(cRh, 15)}")
    gate(cRh.a > t2.b, "arccos t(2) >= 85.5637 deg  [cos(85.5637 deg) >= t(2), cos decreasing on [0, 180]]")
    P(f"    margin: cos(85.5637 deg) - t(2) >= {float((cRh - t2).a):.3e}")
    P(f"  C_5(R_h - 45) in {dec(D.C(rad(R_H) - PI / 4), 12)}  (not load-bearing; levyread 0.03984)")
    gate(within(D.C(rad(R_H) - PI / 4), "0.03984"), "RULER C_5(R_h - 45) vs levyread 0.03984")
    Mf = M_flat(D, g)
    P(f"  (ESC-Q) flat-corner cap in closed form M_flat(5) in {dec(Mf, 6)}  (lencert1 sec 8: 86)")
    gate(int(Mf.a) == int(Mf.b) == M_LENCERT1[5], "RULER floor M_flat(5) = lencert1's 86")

    P("\n### rulers (rule 7): w-form vs rim form (different expression, same engine), vs levyread's float record (different evaluator)")
    for Rs, vs in LEVY_D5:
        Rq = Fraction(Rs)
        pw = D.Phi(Rq, N, K)
        pr = D.Phi_rim(Rq, N, K)
        meet = pw.a <= pr.b and pr.a <= pw.b
        ok = within(pw, vs) and meet
        P(f"  R = {Rs:>9}: w-form {dec(pw, 13)}  rim {dec(pr, 13)}  levyread {vs:>13}  {'ok' if ok else 'MISMATCH'}")
        if not ok:
            FAILS.append(f"ruler d=5 R={Rs}")
    # levyread's mpmath values were taken at R given as a Python float (the binary double nearest
    # the decimal), printed to 15 significant digits; the ruler evaluates at that same double.
    pa, pb = D.Phi(Fraction(85.5637), N, K), D.Phi(Fraction(137.953), N, K)
    gate(within(pa, "0.0598161926573135") and within(pb, "0.0916839858898739"),
         f"RULER mpmath-30 values (levyread, R as the double nearest the decimal): Phi_5(85.5637) = 0.0598161926573135 vs {dec(pa, 17)}; Phi_5(137.953) = 0.0916839858898739 vs {dec(pb, 17)}")

    P("\n### plants (rule 23)")
    for Rs in ("85.5637", "120", "170"):
        Rq = Fraction(Rs)
        D11 = Dim(d, T_override=D.T * iv.mpf("1.1"))
        moved = D11.Phi(Rq, N, K) - D.Phi(Rq, N, K)
        req = -D.T * iv.mpf("0.1") * D.C(rad(Rq) - PI / 4)
        ok = moved.a <= req.b and req.a <= moved.b and abs(float(moved.mid)) > 1e-6
        P(f"  T' = 1.1T at R = {Rs}: moved {dec(moved, 12)}, required -0.1 T C_5(R - 45) = {dec(req, 12)}  {'FIRED (meets)' if ok else 'FAIL'}")
        if not ok:
            FAILS.append(f"T plant {Rs}")
    p180, op = D.Phi(Fraction(180), N, K), D.one_point()
    gate(p180.a <= op.b and op.a <= p180.b and within(p180, "-0.516141"),
         f"R = 180: Phi_5(180) in {dec(p180, 12)} vs one-point closed form 1/Z - T(1/2 - C(45)) + (1 - T)/2 in {dec(op, 12)} (polkproof/levyread -0.516141)")
    p45 = D.Phi(Fraction(45), N, K)
    P(f"  R = 45: Phi_5(45) = {dec(p45, 12)} -- NON-DISCRIMINATING in this engine (empty t-range and C(0) = 0 by construction), reported, not counted")
    eps = Fraction(1, 1000)
    pe = D.Phi(45 + eps, N, K)
    e_r = rad(eps)
    hand = (D.A - d * D.two_half * e_r) * D.C(e_r)
    gate(pe.a >= hand.b and pe.b <= (D.A * D.C(e_r)).a,
         f"R = 45.001: hand floor (2^(d/2) - T - d 2^(d/2) eps) C(eps) = {sci(hand, 6)} <= Phi_5 {sci(pe, 6)} <= (2^(d/2) - T) C(eps) = {sci(D.A * D.C(e_r), 6)} (moved by 1e-3 deg from the degenerate end)")

    P("\n### orientation gates (rule 19): each FALSE claim must be caught with the sign the verdict uses")
    PhiH = D.Phi(R_H, N, K)
    false_tau = Fraction("0.0599")
    caught = PhiH.b < ivq(false_tau).a
    gate(caught, f"FALSE bound 'Phi_5 >= 0.0599 on the interval': Phi_5(85.5637) <= {float(PhiH.b):.10f} < 0.0599 -> VIOLATION certified (verdict compares Phi_5(R_h).a >= bound)")
    if not caught:
        P("ABORT: orientation gate 1 did not fire"); sys.exit(2)
    rf = certify(D, Fraction(80), Fraction(86), N, K, target=PhiH, max_boxes=60)
    gate(not rf["ok"], f"FALSE claim 'Phi_5 > Phi_5(R_h) on [80, 86]' (VALUE mode): prover returns NOT CERTIFIED ({rf.get('reason')}); Phi_5(80) <= {float(D.Phi(Fraction(80), N, K).b):.6f} < Phi_5(R_h)")
    if rf["ok"]:
        P("ABORT: orientation gate 2 did not fire"); sys.exit(2)
    rs = certify(D, Fraction(125), Fraction(135), N, K, max_boxes=60)
    gate(not rs["ok"], f"FALSE claim 'Phi_5 >= Phi_5(125) on [125, 135]' (Phi_5 DEcreases past 118.5): SLOPE test must refuse -> prover returns NOT CERTIFIED ({rs.get('reason')})")
    if rs["ok"]:
        P("ABORT: orientation gate 3 did not fire"); sys.exit(2)

    P("\n### THE BAND: Phi_5 on [85.5637, R_max(59)]")
    res, PhiL = run_interval(D, R_H, R_hi, N, K, "D5H", list_boxes=True)
    verdict = PhiL.a >= ivq(Fraction("0.0598")).b
    gate(verdict, f"VERDICT Phi_5(R) >= 0.0598 for every R in [85.5637, {fq(R_hi)}] deg: Phi_5(85.5637).a = {float(PhiL.a):.13f} >= 0.0598 (tested inequality in words: the LOWER end of the enclosure of the minimum is GREATER THAN OR EQUAL TO 0.0598)")

    P("\n### no-hole classes (levyread sec 5 item 3): corner hand bound + interval arithmetic")
    epsd = D.A / (d * D.two_half)
    P(f"  eps_5 = (2^(5/2) - T)/(5 2^(5/2)) in {dec(todeg(epsd), 9)} deg: Phi_5(45 + eps) >= (2^(5/2) - T - 5 2^(5/2) eps) C_5(eps) > 0 for 0 < eps < eps_5 (hand bound, sec 3 of the CERT)")
    left = floor_q(45 + todeg(epsd) / 2, 4)
    for m in (60, 36):
        Rm, ym = Rmax_enclosure(D, m, g)
        Rr = ceil_q(Rm, 4)
        P(f"  m = {m}: R_max({m}) in {dec(Rm, 9)} deg -> right end {fq(Rr)}; interval [{fq(left)}, {fq(Rr)}] (left end = 45 + eps_5/2 rounded down)")
        rr = certify(D, left, Rr, N, K, target=0)
        if rr["ok"]:
            P(f"    CERTIFIED Phi_5(R) > 0 on [{fq(left)}, {fq(Rr)}]: {len(rr['boxes'])} VALUE boxes ({rr['tested']} tested); smallest lower bound {float(rr['min_value_lower']):+.3e} on [{fq(rr['argmin'][0])}, {fq(rr['argmin'][1])}]")
            P(f"    tested inequality in words: on each box the decomposition lower bound of Phi_5 is GREATER THAN 0")
            P(f"    Phi_5(R_max({m}) rounded up) in {dec(D.Phi(Rr, N, K), 9)}")
        else:
            P(f"    NOT CERTIFIED: {rr['reason']} at {rr['fail_at']}")
            FAILS.append(f"no-hole m={m}")
    return D


def verdict(PhiL, bound):
    """The verdict comparison: the LOWER end of the enclosure of the minimum >= bound."""
    return iv.mpf(PhiL).a >= ivq(bound).b if isinstance(bound, Fraction) else iv.mpf(PhiL).a >= iv.mpf(bound).b


def job_d(d):
    """One dimension d in [6, 29]: returns (lines, fails)."""
    global P, FAILS
    lines, fails = [], []

    class Collect:
        def __call__(self, *a):
            lines.append(" ".join(str(x) for x in a))
    P, FAILS = Collect(), fails
    D = Dim(d)
    N, K = NK_for(d)
    g = gamma_enclosure()
    P(f"\n## d = {d}.  HELD: hole end R_h = 85.5637 deg; gamma = arccos(3/4); T(d) = 2 kappa_(d-1)/kappa_d exact; quadrature N = {N}, K = {K}; iv.prec = {iv.prec}; box budget 4000; min box width 1e-7 deg; breakpoint 90 deg")
    P(f"  T({d}) in {dec(D.T, 12)}  (exact: {D.Tq} x pi^{D.Tpi});  2^(d/2) - T in {dec(D.A, 9)};  Z_d in {dec(D.Z, 12)}")
    gate(within(D.T, LEVY_T[d]), f"RULER T({d}) vs levyread {LEVY_T[d]}")
    Mf = M_flat(D, g)
    fl = int(Mf.a) if int(Mf.a) == int(Mf.b) else None
    P(f"  (ESC-Q) flat-corner cap, CLOSED FORM T(d)(d-1)Z_d 7^((d-1)/2)/2^(d/2): M_flat({d}) in {dec(Mf, 4)} -> floor {fl}")
    srcs = {"floor M_flat (closed form, this engine)": fl}
    if d in M_LENCERT1:
        srcs["lencert1 sec 8"] = M_LENCERT1[d]
        srcs["certdp2 G7"] = M_CERTDP2[d]
        agree = [k for k in ("lencert1 sec 8", "certdp2 G7") if srcs[k] == fl]
        P(f"    RULER (rule 7, a scheme with no discretisation vs two quadratures): lencert1 {M_LENCERT1[d]}, certdp2 {M_CERTDP2[d]}; floor of the closed form agrees with: {agree or 'NEITHER'}")
        if not agree:
            fails.append(f"M ruler d={d}")
    if d in M_ARITYFREE:
        srcs["arityfree sec 4"] = M_ARITYFREE[d]
    if d in M_GRIND741:
        P(f"    grind741 sec 4.1 class cap (max over profile) quoted: {M_GRIND741[d]}")
    m0 = min(v for v in srcs.values() if v is not None)
    P(f"  quoted floors: " + "; ".join(f"{k} = {v}" for k, v in srcs.items()) + f"  ->  m0 = {m0} (the SMALLEST: widest interval, safe)")
    Rm, y = Rmax_enclosure(D, m0, g)
    if Rm is None:
        P(f"  m0 C_d(gamma/2) in {sci(y, 6)} >= 1: no code of m0 points at pairwise >= gamma exists; the cell is EMPTY at this floor")
        return lines, fails
    R_hi = ceil_q(Rm, 4)
    P(f"  m0 C_d(gamma/2) in {sci(y, 6)};  R_max(m0) in {dec(Rm, 9)} deg -> certification right end {fq(R_hi)} deg")
    PhiH = D.Phi(R_H, N, K)
    prim = D.Phi_rim(R_H, N, K)
    pdbl = D.Phi(Fraction(85.5637), N, K)
    gate(PhiH.a <= prim.b and prim.a <= PhiH.b, f"RULER w-form {dec(PhiH, 14)} meets rim form {dec(prim, 14)} at R_h")
    gate(within(pdbl, LEVY_PHIH[d]), f"RULER levyread mpmath-30 Phi_{d}(85.5637) = {LEVY_PHIH[d]} vs {dec(pdbl, 15)} (R as the double)")
    p180, op = D.Phi(Fraction(180), N, K), D.one_point()
    ok180 = p180.a <= op.b and op.a <= p180.b and (d not in LEVY_180 or within(p180, LEVY_180[d]))
    gate(ok180, f"PLANT R = 180: Phi_{d}(180) in {dec(p180, 9)} vs one-point closed form {dec(op, 9)}" + (f" (levyread {LEVY_180[d]})" if d in LEVY_180 else ""))
    D11 = Dim(d, T_override=D.T * iv.mpf("1.1"))
    moved = D11.Phi(R_H, N, K) - PhiH
    req = -D.T * iv.mpf("0.1") * D.C(rad(R_H) - PI / 4)
    gate(moved.a <= req.b and req.a <= moved.b and abs(float(moved.mid)) > 1e-9,
         f"PLANT T' = 1.1T at R_h: moved {dec(moved, 12)}, required -0.1 T C_d(R_h - 45) = {dec(req, 12)}")
    fb = PhiH.b * iv.mpf("1.0001")
    gate((not verdict(PhiH, fb)) and PhiH.b < iv.mpf(fb).a,
         f"ORIENTATION: FALSE bound 'Phi_{d} >= {float(fb.b):.8f}' (1.0001 x the enclosure's top) -> verdict FALSE and violation certified at R_h")
    if R_hi <= R_H:
        P(f"  R_max(m0) <= R_h: no code of the cell has a hole >= 85.5637 deg; the interval is EMPTY")
        return lines, fails
    res, PhiL = run_interval(D, R_H, R_hi, N, K, f"d = {d}")
    if res["ok"]:
        P(f"    Phi_{d}(right end {fq(R_hi)}) in {dec(D.Phi(R_hi, N, K), 6)}")
    return lines, fails


def main_high(lo_d, hi_d, procs):
    import multiprocessing as mp_
    P(f"## d in [{lo_d}, {hi_d}] -- d6-29.h1-sliver.above-escq, deep residue.  Tested inequality in words, per d: Phi_d(R) is GREATER THAN OR EQUAL TO Phi_d(85.5637) on [85.5637, R_max(m0)], and the LOWER end of the enclosure of Phi_d(85.5637) is the certified margin.")
    with mp_.get_context("fork").Pool(procs) as pool:
        for lines, fails in pool.imap(job_d, range(lo_d, hi_d + 1)):
            for ln in lines:
                print(ln, flush=True)
            FAILS.extend(fails)


def main():
    P(f"# phicert_phi.py  CONTENT-HASH {content_hash()}  (sha256[:16] of this file; no project-local import; mpmath {__import__('mpmath').__version__} iv)")
    P("# Object: Phi_d(R) = (2^{d/2} - T(d)) C_d(R - 45) - int_45^90 d csc^d t cot t C_d(R - t) dt (polkproof sec 2.3), T(d) = 2 kappa_{d-1}/kappa_d.")
    P("# Every bracket [a, b] below is a rigorous enclosure (mpmath iv, directed rounding); decimals printed are rounded for display only, the gates compare the intervals.")
    args = sys.argv[1:]
    if args and args[0] == "5":
        main_d5()
    else:
        lo_d, hi_d = int(args[0]), int(args[1])
        procs = int(args[2]) if len(args) > 2 else 1
        main_high(lo_d, hi_d, procs)
    P(f"\n# GATE FAILURES: {len(FAILS)} {FAILS if FAILS else ''}")
    P("# END")


if __name__ == "__main__":
    main()
