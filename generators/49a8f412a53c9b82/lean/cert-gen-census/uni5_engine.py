#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""uni5_engine.py -- lane uni5 (Fable 5.1, coordinator coordL), 2026-10-09.  STATUS: LIVE (v2: precision pin, ruler-B endpoints, escalating floor plant, decimal mu; the 24 sweep shards ran v1 = c618b69a0b3134ca).

ONE UNIFORM RE-CERTIFICATION OF THE d = 5 CENSUS (lem:five-norms, S.9: the 402 classes of rem:class-count), written
from the paper's statements only, emitting certificates in the Lean checker's format (DPCert, lean/SausageLean/Small/
DP.lean; C-bar + per-band offsets, lean/SausageLean/Small/DPRowCheck.lean `bandG`).  Registry shard (rule 12, before
code): chain/registry.d/census-uniform-recert-all-402--uni5.md.  Brief: chain/mailbox/briefs/20261009-1210-uni5-brief.md.

PROVENANCE (rule 7).  Nothing below is imported or copied from the record engines (species1_dp_v3, gapcol_b3,
cover5a, extremal*, sixcap*, route14, sub7, sixext1, wrest_cap5_*), nor from census2 / fin1 / dpgen.  Every formula is
taken from paper/tex/appB-lemmas.tex at 0e516a05 (line numbers in brackets) and sec6-keyprop.tex, re-derived where
the paper gives only a proof.  species1_dp_v3.lens_hi is imported READ-ONLY, as a RULER for the lens only.

THE CERTIFICATE, per class (block, m, (k1, k2, k3)) of lem:norm-classes [L1054]:
    int_{S^4} w_Q domega  >=  int phi(alpha_E) domega  -  CHARGE  >=  Z - Delta - CHARGE  >=  (1 + eps) T_5,
where
  * E = E_Q is an m-code whose pairwise angles are at least g_ij = arccos((rho_i^2 + rho_j^2 - 4)/(2 rho_i rho_j))
    with rho the UPPER end of each endpoint's norm class (lem:ds (iii) [L881], lem:norm-classes), zeta(E) <= t(L1),
    t(L) = (2/sqrt3 - 1)/L (sec3-bounds.tex:192), i.e. some u* has alpha_E(u*) >= theta_0 = arccos t(L1);
  * phi = Kern_mu - nu 1_[0, pi/4) is prop:norm-kernel (iii) [L929-1010] with the ONE generalisation cmap5 G5 proposes:
    norms are at least L1 (not 2), and phi_2(x) = min{(L1/2) sec x, csc x, sqrt2}.  Its proof is the paper's: a wall
    term of y in Q^< is at least (L1/2) sec alpha^<(u) >= (L1/2) sec alpha, every other wall is at least c sec alpha,
    c = L0/2 >= L1/2, so w_Q^{1/d} >= min{(L1/2) sec alpha^<, c sec alpha, csc alpha, sqrt2} >= phi_2(alpha); on D_r,
    (L1/2) sec alpha^< >= sec a_{r-1}, which is the paper's K_r unchanged.  With mu = 0 the kernel is phi_2^5 = w_{L1}
    (the one-species kernel of lem:norm-classes' last clause, sqrt2 cap ON), so ONE kernel covers every class.
    CHARGE = sum_r tau_r (mu_r - mu_{r+1}) min{1, k^< C_5(a_r)}, nu = sum_r (1 - tau_r)(mu_r - mu_{r+1}); k^< is the
    number of points with norm < L0: k1 at L0 = L2, k1 + k2 at L0 = L3.
  * Z - Delta is lem:dp-sound [L163] with (D1)-(D6) [L120-145]: nodes ON the U-grid, x_i = m_i h, h = pi/J,
    x_0 = m_0 h <= gamma/2 (the weakened (D1) that lean/SausageLean/Small/Discharge.lean `Valid.x0` now states; the
    proof only uses G = k C_d on [0, x_0], lem:constraints (i)), gamma = the least g_ij present in the class (any bound
    at separation gamma holds at gamma' >= gamma, rem:dp-remarks (d) [L212]);
    (D2) b_i <= inf_band phi, s <= k int_[0, x_0] phi dC_5 (a lower Riemann sum over NSEG panels);
    (D3) C~ = C_5 itself, eps = 0, shipped as enclosures Cbar[q] of C_5(q h) = (2 - 3 cos + cos^3)/4 at q h;
    (D4) chat_i = min{pi - x_i, C_5^{-1}(k C_5(x_i)) - x_i [k C_5(x_i) < 1], pi - theta_0 [x_i < theta_0]}, the smallest
         allowed, certified on the grid; D = {i >= 1 : NOT certified x_i < theta_0, and k Cbar[m_i].hi >= 1} (a superset);
    (D5) f_i = max(FW, DS, Bonferroni, running max) with a_i the largest a with Cbar[m_i + a].hi <= f_i;
    (D6) j_s the largest j with Cbar[m_0 + j].hi <= k Cbar[m_0].lo, ubar_0 = (j_s + 2) h certified by
         k Cbar[m_0].hi <= Cbar[m_0 + j_s + 2].lo;
    Delta = |b_0| g_0 + sum |b_{i-1} - b_i| g_i, g_0 = 2h sup_[x_0, x_0 + ubar_0] C_5', g_i = h sup_[x_i, x_i + chat_i] C_5',
    C_5' = (3/4) sin^3, its sup at the point of the window nearest pi/2.
  * THE FLOORS (D5), all from lem:contraction-bound [L1011] at A = EMPTY (then G_{f_A} = 0, B = everything):
      (ii) lambda = DS(S1', S2') with S1' = m C_5(x), S2' = sum_{i<j} ell_5(x, g_ij)  -- this IS lem:ds (ii);
      (i)  lambda = sum_s (C - sum_{r<s} ell_{i_s i_r})_+ for an enumeration of the points (the sequential Bonferroni);
           the engine tries every ordering of the three CLASSES (6) plus round-robin interleavings;
      and eq:fw-pointwise (sec6-keyprop.tex:327) at separation gamma:
           G(x) >= k C_5(gamma/2) + int_{gamma/2}^x k C_5'(s) [1 - (k-1) C_4(beta(s))]_+ ds, beta(s) = arccos(tan(gamma/2)/tan s),
           as a lower Riemann sum: C_5' is increasing and C_4(beta(.)) increasing on [0, pi/2], so on a piece [t_a, t_b]
           the integrand is at least C_5'(t_a)[1 - (k-1) C_4(beta(t_b))]_+.
      G_E is non-decreasing, so f_i := max_{i' <= i} f_{i'} (the lemma's last clause).
    DS(S1, S2) = max_{kappa >= 1} (2 S1 kappa - 2 S2)/(kappa (kappa + 1)) [L885], evaluated at every kappa in 1..m
    in exact rational arithmetic (every kappa is a valid bound; the max over 1..m contains the paper's optimum since
    kappa* = 1 + floor(2 S2/S1) <= m when S2 <= S1 (m-1)/2, and larger kappa only lowers the bound).
  * THE LENS ell_5(x, g) = omega(cap(eta, x) n cap(eta', x)), angle(eta, eta') = g.  lem:app-lens's proof [L95-108]
    gives ell_d = E[(2 beta(|Pu|) - g)_+]/(2 pi), beta(rho) = arccos(cos x / rho), P the projection onto the plane of the
    two centres.  For d = 5 the law of rho = |Pu| has density 3 rho sqrt(1 - rho^2) on [0, 1], so, with c = cos x,
    s = sin x, integrating by parts and substituting rho = c sec psi,
        ell_5(x, g) = (1/pi) int_{g/2}^{x} (1 - c^2 sec^2 psi)^{3/2} dpsi           (0 if g >= 2x),
    and with t = tan psi the integrand is (s^2 - c^2 t^2)^{3/2}/(1 + t^2) = sqrt(s^2 - c^2 t^2) (1/(1 + t^2) - c^2), whence
    the CLOSED FORM (t0 = tan(g/2), R = sqrt(s^2 - c^2 t0^2), u0 = arcsin(c t0 / s)):
        ell_5(x, g) = (1 - c)/2 - c s^2/4 + (1/pi) [ (c^2 t0 / 2) R + c u0 (1 + s^2/2) - arctan(t0 / R) ].
    (Checks: g = 0 gives C_5(x); x = pi/2 gives (pi - g)/(2 pi), the lune of two hemispheres.)
    At g = 0 this is (2 - 3c + c^3)/4 = C_5(x), as it must be.  RULER L1 compares it with mpmath quadrature of the
    E-form (different in kind: an integral against the Beta law, no substitution); RULER L2 with the record's
    left-endpoint sum species1_dp_v3.lens_hi (an upper bound; the closed form must sit at or below it, within its
    printed excess).
  * BAND INFIMA (D2) by QUASI-CONCAVITY.  On [0, pi/2]: phi_2 and phi_L are each a minimum of an increasing, a decreasing
    and a constant function, hence quasi-concave (every upper level set is an interval); phi_L >= phi_2 (c >= L1/2);
    for a level v <= sec a_{r-1}, {K_r >= v} = {phi_L >= v} (it contains {phi_2 >= v}), and for v > sec a_{r-1},
    {K_r >= v} = {phi_2 >= v}: K_r is quasi-concave, so is K_r^5 + mu_r, and a minimum of quasi-concave functions is
    quasi-concave.  Hence inf over a closed band inside [0, pi/2] is the smaller ENDPOINT value, with Kern(pi/2) = 1.
    phi = Kern - nu on [0, pi/4): a band is split at pi/4 and each part takes its endpoint minimum.  Every function
    is >= 1 on [0, pi/2) and = 1 on [pi/2, pi] when nu = 0, so a band reaching past pi/2 has infimum 1.
    RULER B: interior samples of every band against the returned infimum, with a PLANT (the endpoint MAXIMUM) that
    must be caught on every band where the kernel is not constant.

ARITHMETIC.  Every analytic quantity is evaluated in mpmath at 40 digits and rounded OUTWARD to an Int at scale 2^P
(P = 40) with an extra ULP = 4 units (A3); the DP recursion is EXACT in int64 (a split multiply, floor rounding, cf.
`mul_floor`), the emitted P_i, S_i satisfy (E), (S1), (S2), (B) of the checker by construction, and `check_cert`
re-verifies them with Python big integers (a second code path) before anything is written.  Nothing on the soundness
path is a float: floats drive the SEARCH (which (L0, R, a, mu, tau) and which grid) and nothing else.

GATES (rules 19, 23): the orientation gate feeds the verdict routine a planted target +-1e9 on every row (must FAIL /
CLEAR); PLANT FLOOR-UP (+1e-3, a false floor) and PLANT BUDGET (k^< - 1, a false charge) must MOVE the value, printed
in T units; every setting not varied is printed in every result header.  TESTED INEQUALITY, IN WORDS: the row CLEARS
when the certified integer  s + P_0(j_s) - Delta - CHARGE  is at least the target  ceil((1 + eps) T_5 2^P) + 1, with
eps = 5.0e-5 (lem:five-norms: M(Q) >= 1.0e-4 = 2 eps); the printed margin is (value - charge)/T_5 - 1.

BUDGET (rule 5): by J, node count and panel counts; no wall clock anywhere in a result file.
"""
import argparse, hashlib, itertools, json, math, os, sys
from fractions import Fraction
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.realpath(__file__))
CHAIN = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'chain')   # campaign data and READ-ONLY rulers
mp.mp.dps = 40
D = 5
P = 40
TWO_P = 1 << P
ULP = 4
NSEG = 4096        # panels for s on [0, x_0] (left-endpoint lower sum; cost printed)
NSUB = 64          # FW pieces per band
BIG = 1 << (P + 8) # a potential literal standing for "no step possible" (never a bound on a reachable cell)
T5 = Fraction(15, 8)
EPS_PAPER = Fraction(5, 100000)
Z5 = mp.mpf(4) / 3               # int_0^pi sin^3
SQRT2 = mp.sqrt(2)
PI = mp.pi
DEG = PI / 180

BLOCKS = {  # block: (L1, L2, L3, hole L, k range)
    'W':   (Fraction(2), Fraction('2.04'), Fraction('2.20'), range(6, 12)),
    'B3a': (Fraction('2.04'), Fraction('2.10'), Fraction('2.20'), range(6, 10)),
    'B3b': (Fraction('2.10'), Fraction('2.20'), Fraction('2.40'), range(6, 7)),
}
PAIR_TYPES = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (none)."""
    h = hashlib.sha256()
    with open(os.path.abspath(__file__), 'rb') as f:
        h.update(f.read())
    return h.hexdigest()[:16]


def mpf(x):
    if isinstance(x, Fraction):
        return mp.mpf(x.numerator) / x.denominator
    return mp.mpf(x)


# ---------------------------------------------------------------- analytic objects (mpmath) ---------------------
def cap5(t):
    """C_5(t) = int_0^t sin^3 / (4/3) = (2 - 3 cos t + cos^3 t)/4."""
    c = mp.cos(t)
    return (2 - 3 * c + c ** 3) / 4


def cap5_density(t):
    return mp.sin(t) ** 3 / Z5


def cap4(t):
    """C_4(t) = int_0^t sin^2 / (pi/2) = (2t - sin 2t)/(2 pi)."""
    return (2 * t - mp.sin(2 * t)) / (2 * PI)


def t_hole(L):
    return (2 / mp.sqrt(3) - 1) / mpf(L)


def sep_angle(r1, r2):
    """lem:ds (iii): angle(y_i, y_j) >= arccos((r1^2 + r2^2 - 4)/(2 r1 r2)) for norms at most r1, r2 <= 2 sqrt2."""
    r1, r2 = mpf(r1), mpf(r2)
    return mp.acos((r1 ** 2 + r2 ** 2 - 4) / (2 * r1 * r2))


def lens5(x, g):
    """ell_5(x, g), closed form (docstring).  x in [0, pi/2], g in [0, pi]."""
    x, g = mpf(x), mpf(g)
    if g >= 2 * x or x <= 0:
        return mp.mpf(0)
    if x >= PI / 2:
        x = PI / 2
    c, s = mp.cos(x), mp.sin(x)
    t0 = mp.tan(g / 2)
    if c == 0:
        return (PI - g) / (2 * PI)   # x = pi/2: two hemispheres at angle g
    R2 = s ** 2 - c ** 2 * t0 ** 2
    if R2 <= 0:
        return mp.mpf(0)
    R = mp.sqrt(R2)
    u0 = mp.asin(c * t0 / s)
    return (1 - c) / 2 - c * s ** 2 / 4 + (c ** 2 * t0 / 2 * R + c * u0 * (1 + s ** 2 / 2) - mp.atan(t0 / R)) / PI


def lens5_quad(x, g):
    """RULER L1: the E-form of lem:app-lens's proof, E[(2 beta(rho) - g)_+]/(2 pi) with rho ~ 3 rho sqrt(1 - rho^2)."""
    x, g = mpf(x), mpf(g)
    c = mp.cos(x)
    if g >= 2 * x:
        return mp.mpf(0)
    rho0 = c / mp.cos(g / 2)
    f = lambda r: (2 * mp.acos(c / r) - g) * 3 * r * mp.sqrt(1 - r ** 2)
    return mp.quad(f, [rho0, 1]) / (2 * PI)


# ---------------------------------------------------------------- rounding to Int at 2^P ------------------------
def lo_int(v):
    return int(mp.floor(mpf(v) * TWO_P)) - ULP


def hi_int(v):
    return int(mp.ceil(mpf(v) * TWO_P)) + ULP


def encl(v, clamp01=False):
    lo, hi = lo_int(v), hi_int(v)
    if clamp01:
        lo, hi = max(lo, 0), min(hi, TWO_P)
    return lo, hi


# ---------------------------------------------------------------- exact int64 products ---------------------------
_M22 = (1 << 22) - 1
_M18 = (1 << 18) - 1
_M40 = (1 << 40) - 1


def mul_floor_nn(B, g):
    """floor(B g / 2^40) for a scalar int 0 <= B < 2^44 and an int64 array 0 <= g < 2^41, exactly in int64."""
    assert 0 <= B < (1 << 44)
    bh, bl = B >> 22, B & _M22
    X = bh * g
    Y = bl * g
    q = X >> 18
    r = X & _M18
    return q + (((r << 22) + Y) >> 40)


def mul_ceil_nn(B, g):
    assert 0 <= B < (1 << 44)
    bh, bl = B >> 22, B & _M22
    X = bh * g
    Y = bl * g
    q = X >> 18
    r = X & _M18
    Z = (r << 22) + Y
    return q + (Z >> 40) + ((Z & _M40) != 0)


def mul_floor(b, g):
    """floor(b g / 2^P) for a signed scalar b and non-negative int64 g."""
    return mul_floor_nn(b, g) if b >= 0 else -mul_ceil_nn(-b, g)


def mul_ceil(b, g):
    return mul_ceil_nn(b, g) if b >= 0 else -mul_floor_nn(-b, g)


# ---------------------------------------------------------------- the grid ----------------------------------------
class Grid:
    """J, h = pi/J, the tables Cbar/cosT/sinT at the grid, and a node layout m_0 < ... < m_n = J.
    layout: nodes every `step`-th grid point from m_0 to J/2, except every `fine`-th point below `dense_deg`."""
    _cache = {}

    def __init__(self, J, step, gamma, overrides=()):
        self.J, self.step, self.gamma = J, step, mpf(gamma)
        self.overrides = tuple(overrides)   # (lo_deg, hi_deg, step): a finer node step on [lo, hi]
        self.h = PI / J
        self.m0 = int(mp.floor(self.gamma / (2 * self.h)))
        assert self.m0 >= 1
        assert 2 * self.m0 * self.h <= self.gamma  # x_0 <= gamma/2, certified in mp
        half = J // 2
        assert 2 * half == J
        tabs = Grid._cache.get(J)
        if tabs is None:
            Cbar = [encl(cap5(q * self.h), clamp01=True) for q in range(J + 1)]
            Cbar[J] = (TWO_P - ULP, TWO_P)
            Cbar[0] = (0, ULP)
            cosT = [encl(mp.cos(q * self.h)) for q in range(J + 1)]
            sinT = [encl(mp.sin(q * self.h)) for q in range(J + 1)]
            tabs = Grid._cache[J] = (Cbar, cosT, sinT)
        self.Cbar, self.cosT, self.sinT = tabs
        self.Clo = np.array([c[0] for c in self.Cbar], dtype=np.int64)
        self.Chi = np.array([c[1] for c in self.Cbar], dtype=np.int64)
        ov = [(int(math.floor(lo * J / 180.0)), int(math.ceil(hi * J / 180.0)), st) for (lo, hi, st) in self.overrides]
        nodes = []
        q = self.m0
        while q < half:
            nodes.append(q)
            st = step
            for (qlo, qhi, s_) in ov:
                if qlo <= q < qhi:
                    st = min(st, s_)
            q += st
        nodes.append(half)
        nodes.append(J)
        self.m = nodes
        self.n = len(nodes) - 1
        self.x = [q * self.h for q in nodes]
        self.name = 'J%d_s%d' % (J, step) + ''.join('_%g-%gs%d' % (lo, hi, st) for (lo, hi, st) in self.overrides)

    def G_lo(self, i):
        q = self.m[i]
        return np.concatenate([self.Clo[q:], np.full(q, self.Clo[-1], dtype=np.int64)])

    def G_hi(self, i):
        q = self.m[i]
        return np.concatenate([self.Chi[q:], np.full(q, self.Chi[-1], dtype=np.int64)])

    def G_mid(self, i):
        q = self.m[i]
        mid = (self.Clo.astype(float) + self.Chi.astype(float)) / (2 * TWO_P)
        return np.concatenate([mid[q:], np.full(q, mid[-1])])


# ---------------------------------------------------------------- the kernel ---------------------------------------
class Kernel:
    """prop:norm-kernel (iii), generalised (G5): norms >= L1.  L0 = None means the one-species kernel w_{L1} (mu = 0).
    rungs: grid indices q_1 < ... < q_R with q_R h >= x_th = arctan(L0/2) (a_r = q_r h); mu, tau tuples of length R."""

    def __init__(self, L1, L0=None, rungs=(), mu=(), tau=(), grid=None):
        self.L1, self.L0 = Fraction(L1), (None if L0 is None else Fraction(L0))
        self.c1 = mpf(self.L1) / 2
        self.c = self.c1 if L0 is None else mpf(self.L0) / 2
        assert self.c >= self.c1 and self.c <= SQRT2
        self.R = len(rungs)
        self.rungs = tuple(rungs)
        self.mu = tuple(Fraction(v) for v in mu)
        self.tau = tuple(Fraction(v) for v in tau)
        assert len(self.mu) == self.R == len(self.tau)
        assert all(self.mu[r] >= self.mu[r + 1] for r in range(self.R - 1)) and all(v >= 0 for v in self.mu)
        assert all(0 <= v <= 1 for v in self.tau)
        self.h = None if grid is None else grid.h
        if self.R:
            self.x_th = mp.atan(self.c)
            assert rungs[-1] * self.h >= self.x_th   # a_R >= x_th: off Sigma_R, sec alpha^< >= sec x_th
            self.a = [mp.mpf(0)] + [q * self.h for q in rungs]
            self.sec_a = [mp.mpf(1)] + [1 / mp.cos(q * self.h) for q in rungs]   # sec a_{r-1}, r = 1..R
        mus = list(self.mu) + [Fraction(0)]
        self.nu = sum((1 - self.tau[r]) * (mus[r] - mus[r + 1]) for r in range(self.R))
        self.name = ('w_%s' % self.L1) if L0 is None else ('L0=%s R=%d a=%s mu=%s tau=%s' % (
            self.L0, self.R, ','.join(str(q) for q in rungs), ','.join(str(v) for v in self.mu),
            ','.join(str(v) for v in self.tau)))

    # -- mpmath, pointwise
    def phi_L(self, x):
        if x >= PI / 2:
            return mp.mpf(1)
        return min(self.c / mp.cos(x), (1 / mp.sin(x)) if x > 0 else mp.inf, SQRT2)

    def phi_2(self, x):
        if x >= PI / 2:
            return mp.mpf(1)
        return min(self.c1 / mp.cos(x), (1 / mp.sin(x)) if x > 0 else mp.inf, SQRT2)

    def kern(self, x):
        """Kern_mu(x) (without the nu term)."""
        x = mpf(x)
        if x >= PI / 2:
            return mp.mpf(1)
        pL, p2 = self.phi_L(x), self.phi_2(x)
        v = pL ** D
        for r in range(self.R):
            Kr = max(p2, min(self.sec_a[r], pL))
            v = min(v, Kr ** D + mpf(self.mu[r]))
        return v

    def phi(self, x):
        x = mpf(x)
        return self.kern(x) - (mpf(self.nu) if x < PI / 4 else 0)

    def band_inf(self, A, B):
        """inf of phi over [A, B] by quasi-concavity (docstring), A < B.  Exact in mp."""
        A, B = mpf(A), mpf(B)
        assert A < B
        nu = mpf(self.nu)
        parts = []
        if A < PI / 4:                                     # phi = Kern - nu on [A, min(B, pi/4)]
            parts.append(min(self.kern(A), self.kern(min(B, PI / 4))) - nu)
        if B > PI / 4:                                     # phi = Kern on [max(A, pi/4), min(B, pi/2)]
            lo = max(A, PI / 4)
            parts.append(min(self.kern(lo), self.kern(min(B, PI / 2))))
        return min(parts)

    # -- numpy, vectorised (floats, SEARCH only)
    def kern_np(self, x):
        x = np.asarray(x, dtype=float)
        out = np.ones_like(x)
        m = x < math.pi / 2
        xm = x[m]
        with np.errstate(divide='ignore'):
            csc = np.where(xm > 0, 1 / np.sin(np.maximum(xm, 1e-300)), np.inf)
        sec = 1 / np.cos(xm)
        c, c1 = float(self.c), float(self.c1)
        pL = np.minimum(np.minimum(c * sec, csc), math.sqrt(2))
        p2 = np.minimum(np.minimum(c1 * sec, csc), math.sqrt(2))
        v = pL ** D
        for r in range(self.R):
            Kr = np.maximum(p2, np.minimum(float(self.sec_a[r]), pL))
            v = np.minimum(v, Kr ** D + float(self.mu[r]))
        out[m] = v
        return out

    def band_inf_np(self, A, B):
        """Vectorised band infima of phi over [A_i, B_i] (floats), same rule as band_inf."""
        A, B = np.asarray(A, float), np.asarray(B, float)
        nu = float(self.nu)
        q = math.pi / 4
        res = np.full(len(A), np.inf)
        m1 = A < q
        if m1.any():
            res[m1] = np.minimum(self.kern_np(A[m1]), self.kern_np(np.minimum(B[m1], q))) - nu
        m2 = B > q
        if m2.any():
            lo = np.maximum(A[m2], q)
            res[m2] = np.minimum(res[m2], np.minimum(self.kern_np(lo), self.kern_np(np.minimum(B[m2], math.pi / 2))))
        return res

    def charge_hi(self, k_less, grid):
        """CHARGE = sum_r tau_r (mu_r - mu_{r+1}) min{1, k^< C_5(a_r)} as an Int at 2^P, rounded UP."""
        if not self.R:
            return 0
        mus = list(self.mu) + [Fraction(0)]
        tot = Fraction(0)
        for r in range(self.R):
            S = min(Fraction(TWO_P), k_less * Fraction(grid.Cbar[self.rungs[r]][1]))  # C_5(a_r) up
            tot += self.tau[r] * (mus[r] - mus[r + 1]) * S
        return int(math.ceil(tot)) + ULP


# ---------------------------------------------------------------- a class ----------------------------------------
class Census:
    def __init__(self, block, m, counts):
        self.block, self.m, self.counts = block, m, tuple(counts)
        L1, L2, L3, krange = BLOCKS[block]
        assert m in krange and sum(counts) == m and counts[0] >= 1
        self.L1, self.L2, self.L3 = L1, L2, L3
        self.rho = [mpf(L2), mpf(L3), 2 * SQRT2]
        self.t = t_hole(L1)
        self.theta0 = mp.acos(self.t)
        # pair types present and their counts
        self.pairs = {}
        for (a, b) in PAIR_TYPES:
            if a == b:
                n = counts[a] * (counts[a] - 1) // 2
            else:
                n = counts[a] * counts[b]
            if n:
                self.pairs[(a, b)] = n
        self.g = {pt: sep_angle(self.rho[pt[0]], self.rho[pt[1]]) for pt in PAIR_TYPES}
        self.gamma = min(self.g[pt] for pt in self.pairs)
        self.name = '%s_m%d_c%d-%d-%d' % (block, m, *counts)

    def k_less(self, L0):
        if L0 == self.L2:
            return self.counts[0]
        if L0 == self.L3:
            return self.counts[0] + self.counts[1]
        raise ValueError(L0)

    def point_classes(self):
        return [0] * self.counts[0] + [1] * self.counts[1] + [2] * self.counts[2]


# ---------------------------------------------------------------- floors --------------------------------------------
_floor_cache = {}


def floors(cls, grid):
    """f_i (Int at 2^P) for i = 0..n and the per-node ingredient table (for the certificate)."""
    key = (cls.name, grid.name)
    if key in _floor_cache:
        return _floor_cache[key]
    m, n = cls.m, grid.n
    half = grid.J // 2
    # lens upper bounds per pair type at every node <= pi/2
    lens_hi = {}
    for pt in cls.pairs:
        lens_hi[pt] = [max(0, hi_int(lens5(grid.x[i], cls.g[pt]))) if grid.m[i] <= half else None
                       for i in range(n + 1)]
    # FW pieces: per band below pi/2, NSUB pieces of [max(x_i, gamma/2), x_{i+1}]
    tg = mp.tan(cls.gamma / 2)
    fw_pieces = []   # (i, [(len_lo, A_lo, B_hi), ...])
    for i in range(n):
        if grid.m[i + 1] > half:
            break
        lo, hi = max(grid.x[i], cls.gamma / 2), grid.x[i + 1]
        if hi <= lo:
            fw_pieces.append([])
            continue
        w = (hi - lo) / NSUB
        pcs = []
        for l in range(NSUB):
            ta, tb = lo + l * w, lo + (l + 1) * w
            z = tg / mp.tan(tb)
            Bv = cap4(mp.acos(z)) if z < 1 else mp.mpf(0)
            pcs.append((max(0, lo_int(w)), max(0, lo_int(cap5_density(ta))), max(0, hi_int(Bv))))
        fw_pieces.append(pcs)
    nfw = len(fw_pieces)
    # FW floor by the exact integer recursion: node 0 has G(x_0) = k C_5(x_0) (lem:constraints (i), x_0 <= gamma/2);
    # the integral from gamma/2 starts at k C_5(gamma/2), shipped as one lower enclosure `Cg2_lo`
    Cg2_lo = max(0, lo_int(cap5(cls.gamma / 2)))
    f_fw = [m * grid.Cbar[grid.m0][0]]
    acc = m * Cg2_lo
    for i in range(nfw):
        for (w, A, B) in fw_pieces[i]:
            acc += (w * m * A * max(0, TWO_P - (m - 1) * B)) // (TWO_P * TWO_P)
        f_fw.append(min(acc, TWO_P))
    while len(f_fw) < n + 1:
        f_fw.append(f_fw[-1])
    # DS and Bonferroni at every node <= pi/2
    pc = cls.point_classes()
    orders = set()
    for perm in itertools.permutations(range(3)):
        orders.add(tuple(c for c in perm for _ in range(cls.counts[c])))
    rr = []
    rem = list(cls.counts)
    while sum(rem):
        for c in range(3):
            if rem[c]:
                rr.append(c); rem[c] -= 1
    orders.add(tuple(rr))
    f_ds, f_bf, S1S2 = [], [], []
    for i in range(n + 1):
        if grid.m[i] > half:
            f_ds.append(0); f_bf.append(0); S1S2.append(None)
            continue
        C = grid.Cbar[grid.m[i]][0]
        S1 = m * C
        S2 = sum(cnt * lens_hi[pt][i] for pt, cnt in cls.pairs.items())
        best = 0
        for kappa in range(1, m + 1):
            best = max(best, (2 * S1 * kappa - 2 * S2) // (kappa * (kappa + 1)))
        f_ds.append(min(best, TWO_P))
        bf = 0
        for order in orders:
            tot = 0
            for s_, cs in enumerate(order):
                sub = 0
                for r_ in range(s_):
                    pt = (min(cs, order[r_]), max(cs, order[r_]))
                    sub += lens_hi[pt][i]
                tot += max(0, C - sub)
            bf = max(bf, tot)
        f_bf.append(min(bf, TWO_P))
        S1S2.append((S1, S2))
    f = []
    run = 0
    for i in range(n + 1):
        v = max(f_fw[i], f_ds[i], f_bf[i])
        run = max(run, v)
        f.append(min(run, TWO_P))
    f[n] = TWO_P   # x_n = pi: G = 1
    out = {'f': f, 'f_fw': f_fw, 'f_ds': f_ds, 'f_bf': f_bf, 'lens_hi': {str(k): v for k, v in lens_hi.items()},
           'fw_pieces': fw_pieces, 'nfw': nfw, 'S1S2': S1S2, 'Cg2_lo': Cg2_lo, 'gamma_deg': float(cls.gamma / DEG)}
    _floor_cache[key] = out
    return out


def a_from_f(grid, f):
    """a_i = the largest a with Cbar[min(m_i + a, J)].hi <= f_i (then C_5(x_i + a h) <= f_i <= G_E(x_i))."""
    a = []
    for i in range(grid.n + 1):
        q = grid.m[i]
        # Chi is non-decreasing in the index: binary search for the last index <= J with Chi <= f_i
        lo, hi = q, grid.J
        if grid.Chi[q] > f[i]:
            a.append(0); continue
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if grid.Chi[mid] <= f[i]:
                lo = mid
            else:
                hi = mid - 1
        a.append(lo - q)
    return a


# ---------------------------------------------------------------- the row data (D4), (D6), Delta -------------------
def row_structure(cls, grid, kern):
    """Everything of the row except b, s: a, c, inD, js, g_i (as Ints), and the floors."""
    m, n, J = cls.m, grid.n, grid.J
    fl = floors(cls, grid)
    a = a_from_f(grid, fl['f'])
    # theta_0 on the grid: q_theta = the largest q with cosT[q].lo >= t.hi  (q h <= theta_0 certified)
    tI = encl(cls.t)
    q_theta = max(q for q in range(J + 1) if grid.cosT[q][0] >= tI[1])
    c, M = [J] * (n + 1), [J] * (n + 1)
    for i in range(n + 1):
        q = grid.m[i]
        kC = m * grid.Cbar[q][1]
        ci = J
        if kC < TWO_P:  # Boole: M_i the least index with Cbar[M_i].lo >= k Cbar[m_i].hi
            Mi = int(np.searchsorted(grid.Clo, kC, side='left'))
            Mi = max(Mi, q)
            M[i] = Mi
            ci = min(ci, Mi - q)
        if grid.cosT[q][0] > tI[1]:  # x_i < theta_0 certified: chat_i >= pi - theta_0 suffices, c = J - q_theta
            ci = min(ci, J - q_theta)
        c[i] = ci
    inD = [False] + [(grid.cosT[grid.m[i]][0] <= tI[1]) and (m * grid.Cbar[grid.m[i]][1] >= TWO_P)
                     for i in range(1, n + 1)]
    assert inD[n]
    # (D6)
    kClo = m * grid.Cbar[grid.m0][0]
    js = 0
    while grid.m0 + js + 1 <= J and grid.Cbar[grid.m0 + js + 1][1] <= kClo:
        js += 1
    assert grid.m0 + js + 2 <= J and m * grid.Cbar[grid.m0][1] <= grid.Cbar[grid.m0 + js + 2][0]
    assert a[0] <= js
    # g_i (upper): h sup C_5' over [x_i, x_i + chat_i] -> sin^3 at the window point nearest pi/2
    half = J // 2
    g = []
    for i in range(n + 1):
        top = min(grid.m0 + js + 2, half) if i == 0 else min(grid.m[i] + c[i], half)
        top = max(top, grid.m[i]) if i else top
        if grid.m[i] >= half:
            s3 = mp.sin(grid.m[i] * grid.h) ** 3
        else:
            s3 = mp.sin(top * grid.h) ** 3
        mult = 2 if i == 0 else 1
        g.append(hi_int(mult * grid.h * s3 / Z5))
    return {'a': a, 'c': c, 'M': M, 'inD': inD, 'js': js, 'g': g, 'q_theta': q_theta, 'floors': fl}


def band_b_exact(kern, grid):
    """b_i (Int at 2^P, rounded DOWN) = band infima of phi, by quasi-concavity (mp)."""
    b = []
    for i in range(grid.n):
        A, B = grid.x[i], grid.x[i + 1]
        if A >= PI / 2:
            b.append(TWO_P)
        else:
            v = kern.band_inf(A, B)
            b.append(lo_int(v) if v != 1 else TWO_P)
    return b


def band_b_float(kern, grid):
    A = np.array([float(v) for v in grid.x[:-1]])
    B = np.array([float(v) for v in grid.x[1:]])
    b = kern.band_inf_np(A, B)
    b[A >= math.pi / 2] = 1.0
    return b


def segment_exact(kern, grid, m):
    """s <= m int_[0, x_0] phi dC_5 as a lower Riemann sum over NSEG panels, Int at 2^P rounded down.
    On [0, x_0] (x_0 <= gamma/2 < pi/4, inside the sec regime of every piece) phi is NON-DECREASING: c sec x and
    max{c1 sec x, min{sec a_{r-1}, c sec x}} are, a minimum of non-decreasing functions is, and nu is a constant.  So
    the panel infimum is the LEFT endpoint value; the monotonicity is CHECKED along the panels (refuse if it fails).
    Cost of the reduction (rule 13): at most (phi(x_0) - phi(0)) max_j (C(t_{j+1}) - C(t_j)), printed by the driver."""
    x0 = grid.x[0]
    tot = Fraction(0)
    vals = [kern.phi(x0 * j / NSEG) for j in range(NSEG + 1)]
    for j in range(NSEG):
        assert vals[j] <= vals[j + 1] + mp.mpf(10) ** -30, 'phi not non-decreasing on [0, x_0]: REFUSE'
    for j in range(NSEG):
        ta, tb = x0 * j / NSEG, x0 * (j + 1) / NSEG
        inf = vals[j]
        w = Fraction(lo_int(cap5(tb) - cap5(ta)) if inf >= 0 else hi_int(cap5(tb) - cap5(ta)), TWO_P)
        tot += Fraction(lo_int(inf), TWO_P) * w
    return int(math.floor(m * tot * TWO_P)) - ULP


def segment_cost(kern, grid, m):
    """The reduction cost of segment_exact's lower sum (rule 13): m * sum_j (phi(t_{j+1}) - phi(t_j)) (C(t_{j+1}) - C(t_j))."""
    x0 = grid.x[0]
    vals = [kern.phi(x0 * j / NSEG) for j in range(NSEG + 1)]
    return float(m * sum((vals[j + 1] - vals[j]) * (cap5(x0 * (j + 1) / NSEG) - cap5(x0 * j / NSEG)) for j in range(NSEG)))


def segment_float(kern, grid, m):
    x0 = float(grid.x[0])
    ta = np.arange(NSEG) * x0 / NSEG
    tb = ta + x0 / NSEG
    inf = kern.kern_np(np.maximum(ta, 1e-12)) - float(kern.nu)
    C = lambda t: (2 - 3 * np.cos(t) + np.cos(t) ** 3) / 4
    return m * float(np.sum(inf * (C(tb) - C(ta))))


def delta_hi(b, g):
    """Delta = |b_0| g_0 + sum_{i>=1} |b_{i-1} - b_i| g_i, Ints at 2^P -> Int at 2^P (rounded up)."""
    n = len(b)
    tot = abs(b[0]) * g[0] + sum(abs(b[i - 1] - b[i]) * g[i] for i in range(1, n))
    return -((-tot) // TWO_P) + ULP


def delta_float(b, g):
    n = len(b)
    gf = [v / TWO_P for v in g]
    return abs(b[0]) * gf[0] + sum(abs(b[i - 1] - b[i]) * gf[i] for i in range(1, n))


def target_int(charge):
    return int(math.ceil((1 + EPS_PAPER) * T5 * TWO_P)) + 1 + charge


# ---------------------------------------------------------------- the DP, float (SEARCH) ---------------------------
def dp_float(grid, b, st, s, delta):
    """The backward recursion in binary64 on Cbar midpoints: returns (s + V_0(j_s) - delta)/T5 (a SEARCH value)."""
    n, J = grid.n, grid.J
    a, c, inD = st['a'], st['c'], st['inD']
    Gn = grid.G_mid(n - 1)
    Pn = b[n - 1] * (1 - Gn)
    Pnext = Pn
    Gnext = Gn
    for i in range(n - 2, -1, -1):
        a1, c1 = a[i + 1], c[i + 1]
        S = np.full(J + 1, np.inf)
        if a1 <= c1:
            T = b[i] * Gnext[a1:c1 + 1] + Pnext[a1:c1 + 1]
            Smin = np.minimum.accumulate(T[::-1])[::-1]
            S[a1:c1 + 1] = Smin
            S[:a1] = Smin[0]
        Gi = grid.G_mid(i)
        Pi = S - b[i] * Gi
        if inD[i + 1]:
            Pi = np.minimum(Pi, b[i] * (1 - Gi))
        Pnext, Gnext = Pi, Gi
    return (s + Pnext[st['js']] - delta) / float(T5)


# ---------------------------------------------------------------- the DP, exact int64 ------------------------------
def dp_exact(grid, b, st):
    """P_i, S_i (Ints at 2^P) by the backward recursion with floor rounding; exact int64 (split multiply)."""
    n, J = grid.n, grid.J
    a, c, inD = st['a'], st['c'], st['inD']
    Pt, St = [None] * n, [None] * n
    i = n - 1
    Ghi = grid.G_hi(i)
    Glo = grid.G_lo(i)
    bi = int(b[i])
    E = bi - (mul_ceil(bi, Ghi) if bi >= 0 else mul_ceil(bi, Glo))   # b - ceil(mulHi(b, g)/2^P)
    Pt[i] = E.copy()
    St[i] = None
    for i in range(n - 2, -1, -1):
        bi = int(b[i])
        a1, c1, inD1 = a[i + 1], c[i + 1], inD[i + 1]
        Glo1, Ghi1 = grid.G_lo(i + 1), grid.G_hi(i + 1)
        gl = Glo1 if bi >= 0 else Ghi1   # mulLo picks lo if b >= 0 else hi
        S = np.full(J + 1, BIG, dtype=np.int64)
        if a1 <= c1:   # otherwise band i + 1 has no admissible cell (only a planted floor produces this): no step
            T = Pt[i + 1][a1:c1 + 1] + mul_floor(bi, gl[a1:c1 + 1])
            Smin = np.minimum.accumulate(T[::-1])[::-1]
            S[a1:c1 + 1] = Smin
            S[:a1] = Smin[0]
        Glo, Ghi = grid.G_lo(i), grid.G_hi(i)
        gh = Ghi if bi >= 0 else Glo      # mulHi picks hi if b >= 0 else lo
        Pi = S - mul_ceil(bi, gh)
        if inD1:
            Pi = np.minimum(Pi, bi - mul_ceil(bi, gh))
        Pt[i], St[i] = Pi, S
    return Pt, St


def check_cert(grid, b, st, Pt, St, s, deltaHi, target):
    """An INDEPENDENT re-verification of the checker's inequalities with Python big integers (rule 19)."""
    n, J = grid.n, grid.J
    a, c, inD = st['a'], st['c'], st['inD']
    tp = TWO_P
    if len(Pt[0]) != J + 1 or not (0 <= st['js'] <= J):
        return False, 'shape'
    if not (target <= s + int(Pt[0][st['js']]) - deltaHi):
        return False, 'verdict'
    # mulLo(b, g) = b g.lo if b >= 0 else b g.hi; mulHi the other end -- in Python big integers (object arrays),
    # a different code path from the int64 split multiply of dp_exact
    for i in range(n):
        bi = int(b[i])
        last = (i == n - 1)
        inDn = inD[n] if last else inD[i + 1]
        Glo, Ghi = grid.G_lo(i).astype(object), grid.G_hi(i).astype(object)
        mh = bi * (Ghi if bi >= 0 else Glo)
        Pi = Pt[i].astype(object)
        if inDn:
            bad = np.nonzero(Pi * tp > bi * tp - mh)[0]
            if len(bad):
                return False, 'E %d %d' % (i, bad[0])
        if last:
            continue
        Si = St[i].astype(object)
        Glo1, Ghi1 = grid.G_lo(i + 1).astype(object), grid.G_hi(i + 1).astype(object)
        P1 = Pt[i + 1].astype(object)
        a1, c1 = a[i + 1], c[i + 1]
        if a1 <= c1:
            rng = slice(a1, c1 + 1)
            ml = bi * (Glo1[rng] if bi >= 0 else Ghi1[rng])
            bad = np.nonzero(Si[rng] * tp > ml + P1[rng] * tp)[0]
            if len(bad):
                return False, 'S1 %d %d' % (i, a1 + bad[0])
        bad = np.nonzero(Si[:-1] > Si[1:])[0]
        if len(bad):
            return False, 'S2 %d %d' % (i, bad[0])
        bad = np.nonzero(Pi * tp > Si * tp - mh)[0]
        if len(bad):
            return False, 'B %d %d' % (i, bad[0])
    return True, 'ok'


# ---------------------------------------------------------------- assembling a row ---------------------------------
def kernel_for(cls, grid, spec):
    """spec: None (one-species) or dict(L0, rungs, mu, tau) with rungs as grid indices."""
    if spec is None:
        return Kernel(cls.L1)
    return Kernel(cls.L1, spec['L0'], spec['rungs'], spec['mu'], spec['tau'], grid)


def search_value(cls, grid, st, spec):
    """Float value (T units), charge subtracted, for an instrument spec on this grid."""
    kern = kernel_for(cls, grid, spec)
    b = band_b_float(kern, grid)
    s = segment_float(kern, grid, cls.m)
    dl = delta_float(b, st['g'])
    v = dp_float(grid, b, st, s, dl)
    ch = kern.charge_hi(cls.k_less(kern.L0), grid) / TWO_P / float(T5) if spec is not None else 0.0
    return v - ch, v, ch


def certify(cls, grid, st, spec, plant_floor=None, plant_budget=False, quiet=False):
    """The exact certificate for an instrument on a grid.  Returns a dict with the row and its verdict."""
    kern = kernel_for(cls, grid, spec)
    b = band_b_exact(kern, grid)
    s = segment_exact(kern, grid, cls.m)
    dH = delta_hi(b, st['g'])
    k_less = cls.k_less(kern.L0) if spec is not None else 0
    if plant_budget:
        assert spec is not None and k_less >= 1
        k_less -= 1
    charge = kern.charge_hi(k_less, grid)
    st2 = dict(st)
    if plant_floor is not None:
        f2 = [min(TWO_P, v + int(plant_floor * TWO_P)) for v in st['floors']['f']]
        st2['a'] = a_from_f(grid, f2)
    Pt, St = dp_exact(grid, b, st2)
    value = s + int(Pt[0][st2['js']]) - dH
    tgt = target_int(charge)
    clears = value >= tgt
    out = {'class': cls.name, 'grid': grid.name, 'instrument': kern.name, 'L1': str(cls.L1),
           'L0': None if spec is None else str(kern.L0), 'k_less': k_less, 'charge': charge, 's': s,
           'deltaHi': dH, 'P0js': int(Pt[0][st2['js']]), 'value': value, 'target': tgt, 'clears': bool(clears),
           'margin_T': float(Fraction(value - charge, TWO_P) / T5 - 1), 'nu': str(kern.nu),
           'b': b, 'Pt': Pt, 'St': St, 'st': st2, 'kern': kern}
    return out


# ---------------------------------------------------------------- the instrument search ----------------------------
def instrument_grid(cls, grid, which):
    """The finite search set of ladder instruments (each is its own valid bound; the choice is not on the
    soundness path).  which: 'coarse' or 'fine'."""
    specs = []
    for L0 in (cls.L2, cls.L3):
        c = float(L0) / 2
        x_th = math.atan(c)
        qR = int(math.ceil(x_th / float(grid.h)))     # a_R = q_R h >= x_th
        mus = np.arange(0.1, 2.45, 0.1) if which == 'coarse' else np.arange(0.05, 2.45, 0.05)
        for mu in mus:
            for tau in (1, 0):
                specs.append({'L0': L0, 'rungs': (qR,), 'mu': (Fraction(str(round(float(mu), 4))),), 'tau': (tau,)})
        if which == 'fine':
            for a1_deg in (20, 25, 30, 35, 40):
                q1 = int(round(a1_deg * math.pi / 180 / float(grid.h)))
                if q1 >= qR:
                    continue
                for mu1 in np.arange(0.2, 2.45, 0.2):
                    for mu2 in np.arange(0.0, mu1 + 1e-9, 0.2):
                        for tau in ((1, 1), (0, 0), (1, 0)):
                            specs.append({'L0': L0, 'rungs': (q1, qR),
                                          'mu': (Fraction(str(round(float(mu1), 4))), Fraction(str(round(float(mu2), 4)))),
                                          'tau': tau})
    return specs


def spec_key(spec):
    if spec is None:
        return 'one-species'
    return json.dumps({'L0': str(spec['L0']), 'rungs': list(spec['rungs']), 'mu': [str(v) for v in spec['mu']],
                       'tau': list(spec['tau'])})


def spec_on_grid(spec, grid_from, grid_to):
    """Re-express rung grid indices on another grid (same angles, rounded up to the new grid)."""
    if spec is None:
        return None
    ratio = grid_to.J / grid_from.J
    rungs = tuple(int(math.ceil(q * ratio - 1e-9)) for q in spec['rungs'])
    return {'L0': spec['L0'], 'rungs': rungs, 'mu': spec['mu'], 'tau': spec['tau']}


# ---------------------------------------------------------------- rulers (rule 7 / 19) ------------------------------
def rulers(out):
    lines = []
    # L1: lens closed form vs quadrature of the E-form
    worst = mp.mpf(0)
    for xd in (25, 35, 45, 60, 80, 89):
        for gd in (41.4096, 45, 54.07, 58.7, 70, 100):
            x, g = xd * DEG, gd * DEG
            a, q = lens5(x, g), lens5_quad(x, g)
            worst = max(worst, abs(a - q))
    lines.append('RULER L1 lens closed form vs E-form quadrature at 36 (x, g): max |diff| = %.2e' % float(worst))
    # L1b: at g = 0 the lens is C_5
    worst = max(abs(lens5(x * DEG, 0) - cap5(x * DEG)) for x in (10, 30, 60, 89))
    lines.append('RULER L1b lens(x, 0) vs C_5(x): max |diff| = %.2e' % float(worst))
    # L2: the record's lens_hi (READ-ONLY import) -- an upper bound; mine must be <= it, within its excess
    try:
        sys.path.insert(0, CHAIN)
        saved_dps = mp.mp.dps
        import species1_dp_v3 as rec   # sets mp.mp.dps = 30 at import; restored below (v2 fix: the v1 shards ran at 30)
        mp.mp.dps = saved_dps
        g = float(math.acos(0.75))
        bs = np.array([v * math.pi / 180 for v in (25, 35, 45, 60, 80)])
        vals, exc = rec.lens_hi(5, bs, g)
        mine = [float(lens5(mp.mpf(float(bb)), mp.mpf(g))) for bb in bs]
        gaps = [v - mm for v, mm in zip(vals, mine)]
        ok = all(0 <= gp <= e + 1e-9 for gp, e in zip(gaps, exc))
        lines.append('RULER L2 record lens_hi (species1_dp_v3, read-only) minus closed form at gamma0, x = 25..80 deg: '
                     '%s (each in [0, excess]: %s)' % (', '.join('%.2e' % gp for gp in gaps), 'PASS' if ok else 'FAIL'))
    except Exception as e:  # noqa
        lines.append('RULER L2 ABSENT (species1_dp_v3 import failed: %s)' % e)
    mp.mp.dps = 40
    lines.append('mpmath precision after the rulers: %d digits (held)' % mp.mp.dps)
    # C: closed-form C_5 vs quadrature
    worst = max(abs(cap5(t) - mp.quad(lambda u: mp.sin(u) ** 3, [0, t]) / Z5) for t in (0.5, 1, 2))
    lines.append('RULER C C_5 closed form vs quadrature: max |diff| = %.2e' % float(worst))
    # T: sep angle FF = gamma0 = arccos 3/4
    lines.append('RULER S sep(2sqrt2, 2sqrt2) = %.6f deg (arccos 3/4 = %.6f)' % (float(sep_angle(2 * SQRT2, 2 * SQRT2) / DEG),
                                                                             float(mp.acos(mp.mpf(3) / 4) / DEG)))
    for ln in lines:
        out(ln)


def ruler_band_inf(kern, grid, out, nsamp=7):
    """RULER B: sampled interior points of every band against the returned infimum; plant = endpoint max."""
    viol = 0
    caught = 0
    nonconst = 0
    for i in range(grid.n):
        A, B = grid.x[i], grid.x[i + 1]
        if A >= PI / 2:
            continue
        inf = kern.band_inf(A, B)
        samples = [A] + [A + (B - A) * (j + 0.5) / nsamp for j in range(nsamp)] + [B]
        vals = [kern.phi(t) for t in samples]
        if min(vals) < inf - mp.mpf(10) ** -30:
            viol += 1
        plant = max(kern.phi(A), kern.phi(B))
        if plant > inf + mp.mpf(10) ** -12:
            nonconst += 1
            if min(vals) < plant:
                caught += 1
    out('RULER B band infima (%s, %d bands, %d interior samples + both endpoints each): violations %d; PLANT '
        'endpoint-max on %d non-constant bands caught %d -> %s' % (kern.name, grid.n, nsamp, viol, nonconst, caught,
                                   'PASS' if viol == 0 and caught == nonconst else 'FAIL'))
    return viol == 0 and caught == nonconst


# ---------------------------------------------------------------- class list ---------------------------------------
def load_classes(path=os.path.join(CHAIN, 'mcleanh1_census_margin.txt')):
    """The 402 classes with their committed capped value and winning instrument (a RULER input, not a bound)."""
    import re
    rows = []
    started = False
    pat = re.compile(r'^\s+(W|B3a|B3b)\s+\(5,\s*(\d+)\)\s+\((\d+),\s*(\d+),\s*(\d+)\)\s+(DIRECT|CLOSURE)\s+([\d.]+)\s+\[(.*)\]\s*$')
    with open(path) as f:
        for ln in f:
            if ln.startswith('== FULL TABLE'):
                started = True
                continue
            if not started:
                continue
            mm = pat.match(ln)
            if mm:
                rows.append({'block': mm.group(1), 'm': int(mm.group(2)),
                             'counts': (int(mm.group(3)), int(mm.group(4)), int(mm.group(5))),
                             'status': mm.group(6), 'committed': float(mm.group(7)), 'instr': mm.group(8)})
    assert len(rows) == 402, len(rows)
    return rows


# ---------------------------------------------------------------- emission (Lean) ----------------------------------
def lean_list(xs, per_line=24):
    out = []
    for i in range(0, len(xs), per_line):
        out.append('  ' + ', '.join(str(int(v)) for v in xs[i:i + per_line]))
    return '[\n' + ',\n'.join(out) + ']'


def lean_pairs(xs, per_line=8):
    out = []
    for i in range(0, len(xs), per_line):
        out.append('  ' + ', '.join('(%d, %d)' % (int(v[0]), int(v[1])) for v in xs[i:i + per_line]))
    return '[\n' + ',\n'.join(out) + ']'


def emit_lean(cert, grid, outdir, lean=True):
    """A DPCert row in the shape lean/cert-gen-small/dpgen.py emits (C-bar + offsets via `bandG`), plus the per-J
    C-bar family file.  SMALL TEST EMISSIONS ONLY until leansmall5's format shard is read (coordL's annotation)."""
    os.makedirs(os.path.join(outdir, 'UniFam'), exist_ok=True)
    os.makedirs(os.path.join(outdir, 'UniRow'), exist_ok=True)
    fam = 'Cbar_J%d' % grid.J
    fp = os.path.join(outdir, 'UniFam', fam + '.lean')
    if lean and not os.path.exists(fp):
        with open(fp, 'w') as f:
            f.write('import SausageLean.Small.DPRowCheck\n\n')
            f.write('/-! Generated by chain/uni5_engine.py (CONTENT-HASH %s): enclosures Cbar[q] of C_5(q pi/%d), '
                    'q = 0..%d, Int at 2^%d, outward by %d units. Do not edit. -/\n\n' % (content_hash(), grid.J, grid.J, P, ULP))
            f.write('set_option maxHeartbeats 0\n\nnamespace Sausage.Small.DP.UniFam.%s\n\n' % fam)
            f.write('def J : Nat := %d\n' % grid.J)
            f.write('def Cbar : List (Int × Int) := %s\n\n' % lean_pairs(grid.Cbar))
            f.write('end Sausage.Small.DP.UniFam.%s\n' % fam)
    name = 'R_%s_%s' % (cert['class'], grid.name)
    st, b, Pt, St = cert['st'], cert['b'], cert['Pt'], cert['St']
    n = grid.n
    rp = os.path.join(outdir, 'UniRow', name + '.lean')
    if not lean:
        rp = None
    with (open(rp, 'w') if lean else open(os.devnull, 'w')) as f:
        f.write('import UniFam.%s\n\n' % fam)
        f.write('/-! Generated by chain/uni5_engine.py (CONTENT-HASH %s): census class %s on grid %s (n = %d bands, '
                'J = %d), kernel %s, k^< = %d, charge %d, s %d, Delta %d, target %d (= ceil((1 + 5e-5) 15/8 2^40) + 1 + '
                'charge). Nodes m_i, floors f_i, a_i, c_i, D, g_i and the semantic data are in the JSON sidecar '
                '%s.json. Do not edit. -/\n\n' % (content_hash(), cert['class'], grid.name, n, grid.J, cert['instrument'],
                                                  cert['k_less'], cert['charge'], cert['s'], cert['deltaHi'],
                                                  cert['target'], name))
        f.write('set_option maxHeartbeats 0\n\nnamespace Sausage.Small.DP.UniRow.%s\nopen Sausage.Small.DP UniFam.%s\n\n'
                % (name, fam))
        f.write('def js : Nat := %d\ndef sL : Int := %d\ndef deltaHi : Int := %d\ndef target : Int := %d\n'
                % (st['js'], cert['s'], cert['deltaHi'], cert['target']))
        f.write('def nodes : List Nat := %s\n' % lean_list(grid.m, 32))
        f.write('def bL : List Int := %s\n' % lean_list(b, 12))
        f.write('def aL : List Nat := %s\ndef cL : List Nat := %s\n' % (lean_list(st['a'], 32), lean_list(st['c'], 32)))
        for i in range(n):
            f.write('def P%d : List Int := %s\n' % (i, lean_list(Pt[i])))
            if i < n - 1:
                f.write('def S%d : List Int := %s\n' % (i, lean_list(St[i])))
        for i in range(n):
            f.write('def B%d : Band := ⟨%d, bandG Cbar %d, P%d, %s, %d, %d, %s⟩\n'
                    % (i, b[i], grid.m[i], i, ('S%d' % i) if i < n - 1 else '[]', st['a'][i], st['c'][i],
                       'true' if st['inD'][i] else 'false'))
        f.write('def cert : DPCert := ⟨%d, %d, js, sL, deltaHi, target, [%s], %s⟩\n'
                % (P, grid.J, ', '.join('B%d' % i for i in range(n)), 'true' if st['inD'][n] else 'false'))
        f.write('def tp : Int := ((2 ^ %d : Nat) : Int)\n' % P)
        for i in range(n - 1):
            f.write('theorem w%d : cellsFull tp B%d.b B%d.a B%d.c B%d.inD 0 B%d.G B%d.P B%d.S B%d.G B%d.P = true := by\n'
                    '  decide +kernel\n' % (i, i, i + 1, i + 1, i + 1, i, i, i, i + 1, i + 1))
        f.write('theorem wEnd : cellsEnd tp B%d.b %s B%d.G B%d.P = true := by\n  decide +kernel\n'
                % (n - 1, 'true' if st['inD'][n] else 'false', n - 1, n - 1))
        f.write('theorem walk_ok : walk tp %s B0 [%s] = true := by\n'
                % ('true' if st['inD'][n] else 'false', ', '.join('B%d' % i for i in range(1, n))))
        for i in range(n - 1):
            f.write('  refine (walk_cons_iff ..).2 ⟨w%d, ?_⟩\n' % i)
        f.write('  exact wEnd\n')
        f.write('theorem dpCheck_ok : dpCheck cert = true := by\n  refine dpCheck_of_walk cert rfl ?_ ?_ walk_ok\n'
                '  · decide +kernel\n  · decide +kernel\n\nend Sausage.Small.DP.UniRow.%s\n' % name)
    # the JSON sidecar: every semantic literal
    sidecar = {'generator': 'chain/uni5_engine.py', 'content_hash': content_hash(), 'P': P, 'ULP': ULP,
               'class': cert['class'], 'grid': grid.name, 'J': grid.J, 'nodes': grid.m, 'n': n,
               'kernel': cert['instrument'], 'L1': cert['L1'], 'L0': cert['L0'], 'k_less': cert['k_less'],
               'rungs': list(cert['kern'].rungs), 'mu': [str(v) for v in cert['kern'].mu],
               'tau': [str(v) for v in cert['kern'].tau], 'nu': cert['nu'], 'charge': cert['charge'],
               's': cert['s'], 'NSEG': NSEG, 'deltaHi': cert['deltaHi'], 'target': cert['target'],
               'value': cert['value'], 'clears': cert['clears'], 'margin_T': cert['margin_T'],
               'b': [int(v) for v in b], 'a': st['a'], 'c': st['c'], 'M': st['M'], 'inD': st['inD'], 'js': st['js'],
               'g': st['g'], 'q_theta': st['q_theta'], 'f': st['floors']['f'], 'f_fw': st['floors']['f_fw'],
               'f_ds': st['floors']['f_ds'], 'f_bf': st['floors']['f_bf'], 'lens_hi': st['floors']['lens_hi'],
               'NSUB': NSUB, 'nfw': st['floors']['nfw'], 'fw_pieces': st['floors']['fw_pieces'],
               'S1S2': st['floors']['S1S2']}
    with open(os.path.join(outdir, 'UniRow', name + '.json'), 'w') as f:
        json.dump(sidecar, f)
    return rp


# ---------------------------------------------------------------- drivers --------------------------------------------
# the grid ladder, ordered by DP cell count (n x (J + 1)): (J, base step, overrides); the dense-window layouts put a
# finer node step on [15, 60] deg, where the kernel's variation weighted by G's increments is largest (measured on
# W (5,9)(4,1,4): at J = 38400 the uniform step-16 layout reads -5.8e-5 T, 10-90:8 +8.4e-4, 15-60:4 +1.08e-3,
# 20-50:2 +9.1e-4, 25-45:1 +5.8e-4 -- the loss sits in [15, 60] deg, not in the node COUNT)
LADDER = [(600, 1, ()), (1200, 1, ()), (2400, 1, ()), (4800, 2, ()), (4800, 2, ((15, 60, 1),)), (9600, 4, ()),
          (9600, 4, ((15, 60, 1),)), (38400, 16, ()), (38400, 16, ((15, 60, 4),))]


def parse_overrides(spec):
    out = []
    for part in (spec or '').split(','):
        part = part.strip()
        if not part:
            continue
        rng, st = part.split(':')
        lo, hi = rng.split('-')
        out.append((float(lo), float(hi), int(st)))
    return tuple(out)


def header(out, extra=''):
    out('# generator chain/uni5_engine.py CONTENT-HASH %s (sha256[:16] over uni5_engine.py; no project-local imports '
        'on the soundness path; species1_dp_v3 read-only as a lens ruler)' % content_hash())
    out('# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock or environment datum (rule 5).')
    out('# HELD (not varied): d = 5; P = %d; ULP = %d; NSEG = %d; NSUB = %d; T_5 = 15/8; eps = 5.0e-5 (lem:five-norms); '
        'blocks W (2, 2.04, 2.20) k 6..11, B3a (2.04, 2.10, 2.20) k 6..9, B3b (2.10, 2.20, 2.40) k 6; hole t(L1); '
        'gamma = least pair separation PRESENT in the class (lem:ds (iii) at the class upper ends); kernel = generalised '
        'prop:norm-kernel (iii) with phi_2 = min{(L1/2) sec, csc, sqrt2}, sqrt2 cap ON everywhere; floors = max(FW at '
        'gamma, DS, sequential Bonferroni over class orders, running max), A = EMPTY only (no union evaluator); nodes ON '
        'the U-grid; (D4) ceiling = min(Boole, pi - theta_0); D = superset; b_i by quasi-concavity endpoint minima; '
        'rungs on the grid, a_R = ceil(x_th/h) h; search set = instrument_grid() (choice only). %s' % (P, ULP, NSEG, NSUB, extra))
    out('# TESTED INEQUALITY, IN WORDS: the row CLEARS when the certified integer s + P_0(j_s) - Delta - CHARGE is '
        'AT LEAST the target ceil((1 + 5e-5) (15/8) 2^40) + 1; margin printed = (value - charge)/T_5 - 1 (T units).')


def orientation_gate(grid, cert, out):
    """Planted targets +-1e9 (at scale) through the SAME check routine the verdict uses."""
    ok1, _ = check_cert(grid, cert['b'], cert['st'], cert['Pt'], cert['St'], cert['s'], cert['deltaHi'],
                        cert['target'] + 10 ** 9 * TWO_P)
    ok2, _ = check_cert(grid, cert['b'], cert['st'], cert['Pt'], cert['St'], cert['s'], cert['deltaHi'],
                        cert['target'] - 10 ** 9 * TWO_P)
    fires = (not ok1) and ok2
    out('  ORIENTATION GATE: planted target +1e9 -> %s, -1e9 -> %s => %s' % (
        'FAILS' if not ok1 else 'clears (DEAD)', 'CLEARS' if ok2 else 'fails (DEAD)', 'FIRES' if fires else 'DEAD -- REFUSE'))
    return fires


def run_class(cls, args, out, committed=None):
    """Search the instrument on the search grid, climb the ladder, certify at the coarsest clearing grid."""
    gs = Grid(args.search_J, args.search_step, cls.gamma)
    st = row_structure(cls, gs, None)
    specs = [None]
    v0, _, _ = search_value(cls, gs, st, None)
    out('class %s  gamma %.4f deg  theta0 %.3f deg  committed %s' % (
        cls.name, float(cls.gamma / DEG), float(cls.theta0 / DEG), '%.6f' % committed if committed else '-'))
    out('  search grid %s (n = %d): one-species value %.6f T (margin %+.6f)' % (gs.name, gs.n, v0, v0 - 1))
    best_spec, best_v = None, v0
    if v0 - 1 < args.easy:
        cand = instrument_grid(cls, gs, 'coarse')
        vals = []
        for sp in cand:
            v, raw, ch = search_value(cls, gs, st, sp)
            vals.append((v, sp))
            if v > best_v:
                best_v, best_spec = v, sp
        vals.sort(key=lambda t: -t[0])
        top = vals[:3]
        out('  ladder search (%d instruments, coarse): best %s -> %.6f T; next %s' % (
            len(cand), spec_key(best_spec), best_v, '; '.join('%s %.6f' % (spec_key(sp), v) for v, sp in top[1:])))
        if args.fine and best_v - 1 < args.easy:
            cand = instrument_grid(cls, gs, 'fine')
            for sp in cand:
                v, raw, ch = search_value(cls, gs, st, sp)
                if v > best_v:
                    best_v, best_spec = v, sp
            out('  ladder search (%d instruments, fine): best %s -> %.6f T' % (len(cand), spec_key(best_spec), best_v))
    # the grid ladder: float value at each rung with the chosen instrument; certify at the coarsest that clears
    ladder = []
    cert = None
    cert_grid = None
    rung_set = set(int(v) for v in args.rungs.split(',')) if args.rungs else None
    for (J, step, ov) in LADDER:
        if J < args.search_J or (rung_set is not None and J not in rung_set):
            continue
        if args.layout:
            if ov:
                continue
            ov = parse_overrides(args.layout) if step > 1 else ()
        g = Grid(J, step, cls.gamma, overrides=ov)
        stg = row_structure(cls, g, None)
        sp = spec_on_grid(best_spec, gs, g)
        v, raw, ch = search_value(cls, g, stg, sp)
        ladder.append((g.name, g.n, v))
        out('  ladder %-26s n = %4d  cells %.2e  value %.6f T  margin %+.6f  (charge %.6f)' % (
            g.name, g.n, g.n * (J + 1.0), v, v - 1, ch))
        if v - 1 >= float(EPS_PAPER) + args.slack and cert is None and not args.no_certify:
            c = certify(cls, g, stg, sp)
            ok, why = check_cert(g, c['b'], c['st'], c['Pt'], c['St'], c['s'], c['deltaHi'], c['target'])
            out('  CERTIFY %s on %s: value %d  target %d  margin %+.6f T  clears %s  recheck %s  [Delta %.3e T, '
                'charge %.3e T, s-sum cost %.2e T]' % (cls.name, g.name, c['value'], c['target'], c['margin_T'],
                                                       c['clears'], why, c['deltaHi'] / TWO_P / float(T5),
                                                       c['charge'] / TWO_P / float(T5),
                                                       segment_cost(c['kern'], g, cls.m) / float(T5)))
            if c['clears'] and ok:
                cert, cert_grid = c, g
                gate = orientation_gate(g, c, out)
                # plants (rule 23): what each moved
                for pl in (1e-3, 1e-2, 5e-2):
                    pf = certify(cls, g, stg, sp, plant_floor=pl)
                    moved = pf['margin_T'] != c['margin_T']
                    out('  PLANT FLOOR-UP +%.0e (a FALSE floor): margin %+.6f T, moved %+.3e T -> %s' % (
                        pl, pf['margin_T'], pf['margin_T'] - c['margin_T'],
                        'moves' if moved else 'NON-DISCRIMINATING at this grid (quantised below one a_i step)'))
                    if moved:
                        break
                if sp is not None and c['k_less'] >= 1:
                    pb = certify(cls, g, stg, sp, plant_budget=True)
                    out('  PLANT BUDGET k^< - 1 (a FALSE charge): margin %+.6f T, moved %+.3e T -> %s' % (
                        pb['margin_T'], pb['margin_T'] - c['margin_T'], 'moves' if pb['margin_T'] != c['margin_T'] else 'NON-DISCRIMINATING'))
                ruler_band_inf(c['kern'], g, out)
                if not gate:
                    cert = None
                if not args.full_ladder:
                    break
    if cert is None:
        out('  RESULT %s: NOT CLEARED uniformly at the ladder grids (best float margin %+.6f T)' % (
            cls.name, max(v for _, _, v in ladder) - 1 if ladder else float('nan')))
    else:
        out('  RESULT %s: CLEARS on %s (n = %d) at margin %+.6f T with %s; committed %s' % (
            cls.name, cert_grid.name, cert_grid.n, cert['margin_T'], cert['instrument'], committed))
        if args.emit:
            emit_lean(cert, cert_grid, args.emit, lean=args.emit_lean)
    return cert, cert_grid, ladder, best_spec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['rulers', 'class', 'sweep'])
    ap.add_argument('--block', default='W')
    ap.add_argument('--m', type=int, default=9)
    ap.add_argument('--counts', default='4,1,4')
    ap.add_argument('--search-J', type=int, default=600)
    ap.add_argument('--search-step', type=int, default=1)
    ap.add_argument('--easy', type=float, default=0.02, help='one-species margin above which no ladder search')
    ap.add_argument('--fine', action='store_true', help='also the fine (R = 2) instrument set')
    ap.add_argument('--layout', default='', help='node-step overrides on the step > 1 rungs, e.g. "20-50:4,50-70:8"')
    ap.add_argument('--full-ladder', action='store_true', help='print every rung even after the first clears')
    ap.add_argument('--no-certify', action='store_true', help='float ladder only (no exact certificate)')
    ap.add_argument('--rungs', default='', help='restrict the ladder to these J values, e.g. "2400,38400"')
    ap.add_argument('--slack', type=float, default=1e-5, help='float margin over eps before an exact certify is tried')
    ap.add_argument('--emit', default=None, help='directory for the JSON sidecars (and Lean rows with --emit-lean)')
    ap.add_argument('--emit-lean', action='store_true', help='(v1 DPCert-shaped rows; SUPERSEDED by uni5_emit.py, '
                    'which writes leansmall5 DPCertBar rows from the sidecars)')
    ap.add_argument('--out', default=None, help='results file (append-new)')
    ap.add_argument('--shard', default='0/1', help='i/N: process classes with index = i mod N')
    args = ap.parse_args()
    lines = []
    fout = open(args.out, 'a') if args.out else None

    def out(s):
        print(s); sys.stdout.flush()
        if fout:
            fout.write(s + '\n'); fout.flush()

    header(out, 'search grid J%d s%d; easy %.3f; fine %s; layout "%s"; slack %g; rungs %s' % (
        args.search_J, args.search_step, args.easy, args.fine, args.layout, args.slack, args.rungs or 'all'))
    rulers(out)
    if args.mode == 'rulers':
        return
    rows = load_classes()
    if args.mode == 'class':
        counts = tuple(int(v) for v in args.counts.split(','))
        rows = [r for r in rows if r['block'] == args.block and r['m'] == args.m and r['counts'] == counts]
        assert len(rows) == 1
    i_sh, n_sh = (int(v) for v in args.shard.split('/'))
    summary = []
    for idx, r in enumerate(rows):
        if idx % n_sh != i_sh:
            continue
        cls = Census(r['block'], r['m'], r['counts'])
        cert, g, ladder, spec = run_class(cls, args, out, committed=r['committed'])
        summary.append((cls.name, r['status'], r['committed'], None if cert is None else cert['margin_T'],
                        None if g is None else g.name, spec_key(spec)))
    out('== SUMMARY (class, record status, committed capped value, uniform margin, grid, instrument) ==')
    for s in summary:
        out('  %-22s %-8s %.6f  %s  %s  %s' % (s[0], s[1], s[2], 'NOT CLEARED' if s[3] is None else '%+.6f' % s[3], s[4], s[5]))
    if fout:
        fout.close()


if __name__ == '__main__':
    main()
