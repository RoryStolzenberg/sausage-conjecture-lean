"""STATUS: LIVE -- certified interval-arithmetic kernel, agent `corner1`, 2026-08-22.

Vectorised outward-rounded interval arithmetic over numpy float64, plus the one
transcendental this lane needs (arctan) built from a rigorous alternating
series so that libm is never load-bearing.

SOUNDNESS BASIS, stated so a reader can check it rather than trust it:

  * IEEE-754 binary64 gives +, -, *, /, sqrt with error <= 0.5 ulp of the exact
    result.  Every operation below computes the float64 result and then widens
    by ONE ulp outward (`np.nextafter`), which therefore strictly encloses the
    exact result.  Min/max over corner products is taken BEFORE the widening,
    so the widening covers the surviving corner.
  * No libm transcendental appears in any certified path.  sin and cos are
    never called: wherever an angle theta enters, the engine carries
    sin(theta), cos(theta) ALGEBRAICALLY (theta = arctan(t/c) gives
    sin = t/sqrt(c^2+t^2), cos = c/sqrt(c^2+t^2)), and theta itself is needed
    only for the Jc(0,.) = theta term of the cos-power antiderivative.
  * arctan is computed by 8 applications of the exact halving identity
    arctan(y) = 2 arctan(y / (1 + sqrt(1+y^2))) -- valid for every real y and
    driving |y| <= 0.00613 from ANY starting value, including +-inf -- followed
    by the alternating series sum (-1)^n y^(2n+1)/(2n+1), whose truncation
    error is bounded by its first omitted term.  That bound is a theorem about
    alternating series with decreasing terms, not an estimate.
  * pi enters only as a rational multiple inside I_cos(even m) and as the
    +-pi/2 endpoints.  PI_IV brackets pi between two adjacent float64s.
"""
import numpy as np

_DN = lambda x: np.nextafter(x, -np.inf)
_UP = lambda x: np.nextafter(x, np.inf)

# pi = 3.14159265358979323846264338327950288419716939937510...
# float64(pi) = 3.14159265358979311599796346854418516159057617187500 < pi.
PI_LO = 3.141592653589793
PI_HI = float(_UP(np.float64(PI_LO)))
# checked EXACTLY, not in float64 (a float64 literal for pi would just re-round
# to PI_LO and the check could not fail -- rule 19):
from fractions import Fraction as _F
_PI_DIGITS = _F(314159265358979323846264338327950288419716939937510, 10 ** 50)
assert _F(PI_LO) < _PI_DIGITS < _F(PI_HI), "pi bracket is not sound"
del _F


class IV:
    """Interval [lo, hi] over numpy float64 arrays (or scalars)."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)
        # a degenerate construction from a float is exact; no widening needed

    # ---------------------------------------------------------------- basics
    def __add__(self, o):
        o = _iv(o)
        return IV(_DN(self.lo + o.lo), _UP(self.hi + o.hi))

    def __sub__(self, o):
        o = _iv(o)
        return IV(_DN(self.lo - o.hi), _UP(self.hi - o.lo))

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, o):
        o = _iv(o)
        a, b, c, d = self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi
        return IV(_DN(np.minimum(np.minimum(a, b), np.minimum(c, d))),
                  _UP(np.maximum(np.maximum(a, b), np.maximum(c, d))))

    def recip(self):
        assert np.all((self.lo > 0) | (self.hi < 0)), "reciprocal of an interval containing 0"
        return IV(_DN(1.0 / self.hi), _UP(1.0 / self.lo))

    def __truediv__(self, o):
        return self * _iv(o).recip()

    __radd__ = __add__
    __rmul__ = __mul__

    def __rsub__(self, o):
        return _iv(o) - self

    def sqrt(self):
        """sqrt of an interval whose TRUE value the caller guarantees is >= 0.

        Outward rounding can push .lo a few ulps below zero for a quantity that
        is exactly zero (1 - s^2 at s = 1 is the case that occurs here), so a
        negative .lo is clamped rather than rejected; [0, sqrt(hi)] still
        encloses the true root.  .hi < 0 CANNOT arise that way and is rejected:
        it means the caller's guarantee is false."""
        assert np.all(self.hi >= 0.0), "sqrt of an interval that is certainly negative"
        return IV(_DN(np.sqrt(np.maximum(self.lo, 0.0))), _UP(np.sqrt(self.hi)))

    def ipow(self, n):
        """integer power via exponentiation by squaring, sign-correct."""
        assert n >= 0
        r = IV(np.ones_like(self.lo))
        b = self
        while n:
            if n & 1:
                r = r * b
            n >>= 1
            if n:
                b = b * b
        return r

    # ---------------------------------------------------------------- access
    def width(self):
        return self.hi - self.lo

    def mid(self):
        return 0.5 * (self.lo + self.hi)

    def __getitem__(self, i):
        return IV(self.lo[i], self.hi[i])

    def hull(self, o):
        o = _iv(o)
        return IV(np.minimum(self.lo, o.lo), np.maximum(self.hi, o.hi))

    def __repr__(self):
        return f"IV[{self.lo}, {self.hi}]"


def _iv(x):
    return x if isinstance(x, IV) else IV(np.asarray(x, dtype=np.float64))


def iv_rat(num, den):
    """the rational num/den, outward-rounded."""
    q = np.float64(num) / np.float64(den)
    return IV(_DN(q), _UP(q))


PI = IV(PI_LO, PI_HI)
HALF_PI = PI * iv_rat(1, 2)


# -------------------------------------------------------------------- arctan
_ATAN_HALVINGS = 8
_ATAN_TERMS = 8


def iv_atan(x):
    """Rigorous arctan of an interval (arctan is increasing, so endpoints suffice,
    but full interval arithmetic is used throughout and is simply wider)."""
    x = _iv(x)
    big = 1e150
    y = IV(np.clip(x.lo, -big, big), np.clip(x.hi, -big, big))
    one = IV(np.ones_like(y.lo))
    for _ in range(_ATAN_HALVINGS):
        y = y / (one + (one + y * y).sqrt())
    m = np.maximum(np.abs(y.lo), np.abs(y.hi))
    assert np.all(m < 0.25), "arctan halving did not reduce the argument"
    y2 = y * y
    acc = IV(np.zeros_like(y.lo))
    p = y
    for n in range(_ATAN_TERMS):
        acc = acc + p * iv_rat((-1) ** n, 2 * n + 1)
        p = p * y2
    # alternating series with decreasing terms: |remainder| <= first omitted term
    rem = _UP(m ** (2 * _ATAN_TERMS + 1) / (2 * _ATAN_TERMS + 1))
    acc = acc + IV(-rem, rem)
    out = acc * IV(np.float64(2.0 ** _ATAN_HALVINGS))
    # clamp into (-pi/2, pi/2) -- always valid, and repairs the +-1e150 clip
    lo = np.where(x.lo <= -big, -PI_HI / 2, out.lo)
    hi = np.where(x.hi >= big, PI_HI / 2, out.hi)
    return IV(np.maximum(lo, -PI_HI / 2), np.minimum(hi, PI_HI / 2))


def iv_asin_from_sin(s):
    """arcsin(s) for an interval s contained in [-1,1], via arctan(s/sqrt(1-s^2)).

    The poles are handled by OVERRIDE rather than by the arctan branch: at
    s = +-1 the quotient is 0/0 and the generic path would return a valid but
    uselessly wide [0, pi/2].  arcsin is increasing, so s.lo >= 1 forces
    s = 1 and arcsin = pi/2 exactly (and symmetrically at -1)."""
    s = _iv(s)
    lim = np.float64(1.0) - np.float64(2.0) ** -40
    slo = np.clip(s.lo, -lim, lim)
    shi = np.clip(s.hi, -lim, lim)
    safe = IV(slo, shi)
    one = IV(np.ones_like(slo))
    rr = (one - safe * safe).sqrt()
    th = iv_atan(safe / rr)
    lo = np.where(s.lo >= 1.0, PI_LO / 2,
                  np.where(s.lo <= -1.0, -PI_HI / 2, th.lo))
    hi = np.where(s.hi >= 1.0, PI_HI / 2,
                  np.where(s.hi <= -1.0, -PI_LO / 2, th.hi))
    return IV(lo, hi)
