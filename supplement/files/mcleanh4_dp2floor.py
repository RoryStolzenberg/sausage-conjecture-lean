# mcleanh4_dp2floor.py -- helper `mcleanh4` of lane `mclean`, 2026-10-06.  A COPY of
# chain/dp2_engine.py (CONTENT-HASH 16fda0e3093b5fc5 is the committed dp2 engine; this copy's own
# hash is printed by content_hash()) with ONE addition: dp()/row() accept `ext_floor`, an extra
# certified pointwise floor on G (array form), maxed with F_FW.  Registered in
# chain/registry.d/gdec-startnode-floor-rows--mcleanh4.md.  Everything else is dp2's, verbatim.
#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""dp2_engine.py -- an INDEPENDENT second implementation of the certified
G2' DP (one species, obtuse value c = 1) with the Theorem-FW pointwise
coverage floor and the band-local slop.  LANE dp2 (Fable 5.1), registry shard
chain/registry.d/independent-dp-fw-second-implementation--dp2.md, committed
BEFORE this file (rule 12).  Report: chain/dp2_REPORT.md.

PROVENANCE (rule 2 / the brief).  NOTHING in this file is copied or imported
from certdp1_certdp.py, certdp2_certdp.py, onedp1_dp.py, mcfloor1e_dp_v2.py
or species1_dp_v3.py.  The MATHEMATICS is taken from the write-ups
(prover1_NOTES.md sec 5.1 for (EX)/(UB)/(LV)/(HL); lencert1_LENCERT.md sec 2-3
for Lemma LEN; grind741_GRIND741.md sec 1 for the gamma/t reductions;
certdp1_CERTDP.md sec 1.2 for the shadow argument (S1)-(S5); certdp2_CERTDP2.md
sec 1.5 for lever b; leverread1_LEVERREAD.md sec 1.3 for the start-node term;
mcfloor1_MCFLOOR.md Theorem FW as re-derived in fwread1_FWREAD.md sec 1).  The
DISCRETE PROGRAM's grid placement (the x-grid's 80/14/6 split and the uniform
U-grid) is taken from prover1_g2prime.py (the float original, the one file the
brief permits as a ruler), so that the numbers are comparable with the
committed rows at the 1e-5 quotation grade.  This file imports NO project-local
module; its content hash is over itself alone.

THE OBJECT.  For a feasible code E = {eta_1..eta_m} on S^{d-1} with pairwise
angles >= gamma, beta(u) = min_j angle(u, eta_j), G(x) = sigma{beta <= x}.  The
cell's obligation is bounded below by  F := int_0^pi phi(x) dG(x)  with
phi(x) = rho(x)^d, rho(x) = min((L/2) sec x, [sqrt2 if capped], csc x) on
[0, 90deg) and rho = 1 (exact, Remark N0) on [90deg, pi] -- Lemma LEN (i)/(ii)
with x = beta(u).  The constraints every real G satisfies (prover1 sec 5.1):
  (EX)  G(x) = m sigma_cap(x) on [0, gamma/2]        (disjoint caps)
  (UB)  G(x) <= min(1, m sigma_cap(x))               (union bound)
  (LV)  U(x) := theta(G(x)) - x is non-decreasing while G < 1   (Levy)
  (HL)  U(x) <= pi - theta0 for x < theta0, theta0 = arccos t  (the hole)
  (FW)  G(x) >= F_FW(x) := m sigma_cap(gamma/2) + int_{gamma/2}^x w_FW,
        w_FW = m sigma'_cap(x) [1 - (m-1) s_cap(alpha(x))]_+ ,
        alpha(x) = arccos(tan(gamma/2)/tan x), s_cap the cap measure on S^{d-2}
and the DP minimises the band-infimum cost over grid paths that satisfy the
grid versions of these.  See the report for the second read of each.

THE SOUNDNESS CHAIN, in this lane's words.
  (S1)  F >= seg + sum_i b_i (G(x_{i+1}) - G(x_i)),  b_i <= inf of phi on
        band i (float64 LOWER bounds), seg = int_0^{gamma/2} phi dG EXACT by
        (EX): at the structural corner the kernel is the sec branch on the
        whole segment and  seg = m (L/2)^d tan^{d-1}(gamma/2) / ((d-1) total)
        in CLOSED FORM (int sec^d sin^{d-2} = int tan^{d-2} sec^2).
  (S2)  the code's own trajectory u_i = theta(G(x_i)) - x_i has a grid shadow
        j_i := max{j : U_j <= u_i} which is non-decreasing (LV), at or below
        every ceiling (UB/HL rounded outward) and at or above every floor
        (FW rounded inward); the path (j_start, j_1, j_2, ...) with
        j_start <= j_0 is therefore a feasible DP path, so Z* <= its cost.
        THE START NODE (leverread1 Q1): the DP's value is V_0[j_start], a min
        over paths whose FIRST index is j_start, so the shadow must be taken
        from j_start itself and its first-band gap is u_0 - U_{j_start}, NOT
        bounded by dU a priori.  This engine ENCLOSES u_0 (G_0 = m sigma(gh)
        exactly, theta by rigorous bisection), sets j_start from the lower end,
        and charges the EXACT gap  gap0 := u_0^hi - U_{j_start}  in the slop.
  (S3)  delta_i := Ghat_i - G_i with Ghat_i = sigmatilde(U_{j_i} + x_i):
        |delta_i| <= eps_cap + (U-gap at node i) * sup sigma' over the
        interval [x_i, min(pi, c_i + x_i)]  (lever b; the global form takes
        sup sigma' = 1/total).  eps_cap bounds |sigmatilde - sigma|.
  (S4)  summation by parts with delta := 0 after the DONE node:
        |sum_i b_i (delta_{i+1} - delta_i)| <= |b_0| g_0 + sum_k |b_{k-1}-b_k| g_k.
  (S5)  the boundary constant is |b_0| (the first band's infimum), and
        g_0 carries gap0 in place of dU.
Hence  Z*_lo - SLOP <= F  for every feasible code of the cell.

ARITHMETIC ASSUMPTIONS (stated, not implied).
  (A1) IEEE-754 binary64 round-to-nearest for + - * / sqrt; np.nextafter and
       math.nextafter correct.  Only pred(fl(a op b)) <= a op b <= succ(...)
       is used.
  (A2) numpy elementwise ops are those IEEE ops (no FMA, no x87).
  (A3') mpmath at mp.dps = 40 evaluates sin, cos, tan, acos, atan, gamma and
       the REGULARISED INCOMPLETE BETA (which is how every cap measure here is
       computed -- no sin^n recursion, hence no cancellation at small theta,
       crc10 O1) to a relative error below 1e-30; every such value is pushed
       OUTWARD by a relative 1e-28 before conversion to float64, i.e. a margin
       of 100x over the assumption, then rounded outward once more.  The cap
       table is cross-checked at build time against the sin^n recursion at
       dps 200 and against mpmath quadrature (two kinds), and the build ABORTS
       on a disagreement above 1e-30.
  (A4) the x-grid, the U-grid, the piecewise-linear sigmatilde and the band
       coefficients are DEFINITIONS of the discrete program.

Every mpmath transcendental that reaches a certified number goes through
f_down/f_up with the margin; no libm transcendental does.
"""

import argparse
import hashlib
import json
import math
import os
import sys

import numpy as np
import mpmath as mp

DPS = 40
mp.mp.dps = DPS
MARGIN = mp.mpf("1e-28")          # outward relative margin on every mpmath value
BIG = 1e300
CACHE = os.environ.get(
    "DP2_CACHE",
    "/tmp/claude-1000/-home-rory-Documents-GitHub-sandbox-2026-math/"
    "a823bb53-6640-4bef-988d-f52e6a12b375/scratchpad/dp2_cache")


def content_hash():
    """rule 15: sha256[:16] over this file; it imports no project-local
    module (numpy and mpmath are not project-local)."""
    h = hashlib.sha256()
    with open(os.path.abspath(__file__), "rb") as f:
        h.update(f.read())
    return h.hexdigest()[:16]


# ----------------------------------------------------------- directed rounding

def rdown(x):
    return np.nextafter(x, -np.inf)


def rup(x):
    return np.nextafter(x, np.inf)


def _widen_lo(v):
    v = mp.mpf(v)
    return v - abs(v) * MARGIN


def _widen_hi(v):
    v = mp.mpf(v)
    return v + abs(v) * MARGIN


def f_down(v):
    """float64 LOWER bound of the mpmath number v, after the outward margin."""
    w = _widen_lo(v)
    x = float(w)
    while mp.mpf(x) > w:
        x = math.nextafter(x, -math.inf)
    return x


def f_up(v):
    w = _widen_hi(v)
    x = float(w)
    while mp.mpf(x) < w:
        x = math.nextafter(x, math.inf)
    return x


def f_down_exact(v):
    """float64 lower bound of an mpmath number WITHOUT the margin (for values
    that are exact in mpmath, e.g. a product of floats)."""
    v = mp.mpf(v)
    x = float(v)
    while mp.mpf(x) > v:
        x = math.nextafter(x, -math.inf)
    return x


def f_up_exact(v):
    v = mp.mpf(v)
    x = float(v)
    while mp.mpf(x) < v:
        x = math.nextafter(x, math.inf)
    return x


def _atomic_savez(path, **arrays):
    """write to a private temp file, then os.replace: several shards may
    build the same cache entry at once, and a reader must never see a
    half-written archive."""
    tmp = "%s.tmp.%d" % (path, os.getpid())
    np.savez(tmp, **arrays)
    os.replace(tmp + ".npz" if not tmp.endswith(".npz") else tmp, path)


# ----------------------------------------------------------------- cap measure

def total_beta(d):
    """int_0^pi sin^{d-2} = B((d-1)/2, 1/2), mpmath."""
    a = mp.mpf(d - 1) / 2
    return mp.beta(a, mp.mpf(1) / 2)


def sigma_mp(d, th):
    """Normalised cap measure on S^{d-1} of angular radius th in [0, pi]:
    sigma(th) = (1/2) I_{sin^2 th}((d-1)/2, 1/2) for th <= pi/2 and
    1 - sigma(pi - th) above.  Regularised incomplete beta -- no recursion."""
    th = mp.mpf(th)
    if th <= 0:
        return mp.mpf(0)
    if th >= mp.pi:
        return mp.mpf(1)
    a = mp.mpf(d - 1) / 2
    half = mp.mpf(1) / 2
    if th <= mp.pi / 2:
        s2 = mp.sin(th) ** 2
        return mp.betainc(a, half, 0, s2, regularized=True) / 2
    s2 = mp.sin(mp.pi - th) ** 2
    return 1 - mp.betainc(a, half, 0, s2, regularized=True) / 2


def theta_mp(d, s, tol=None):
    """Inverse cap measure by rigorous bisection: returns (lo, hi) mpf with
    sigma(lo) <= s <= sigma(hi) and hi - lo <= tol."""
    s = mp.mpf(s)
    tol = mp.mpf(10) ** (-(DPS - 6)) if tol is None else tol
    lo, hi = mp.mpf(0), mp.pi
    if s <= 0:
        return lo, lo
    if s >= 1:
        return hi, hi
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if sigma_mp(d, mid) <= s:
            lo = mid
        else:
            hi = mid
    return lo, hi


def _I_recursion(n, th, dps):
    """int_0^th sin^n, the closed-form recursion at a stated dps -- used ONLY
    as a kind-different cross-check of sigma_mp (it cancels catastrophically
    at small th, which is exactly why it is not the engine's evaluator)."""
    with mp.workdps(dps):
        th = mp.mpf(th)
        c, s = mp.cos(th), mp.sin(th)
        p2, p1 = th, 1 - c
        if n == 0:
            return p2
        if n == 1:
            return p1
        for k in range(2, n + 1):
            cur = -c * mp.power(s, k - 1) / k + mp.mpf(k - 1) / k * p2
            p2, p1 = p1, cur
        return p1


def verify_sigma(d, rng_seed=20261001, n_rec=24, n_quad=6):
    """rule 7 rulers on the cap measure, two kinds: the sin^n recursion at
    dps 200 and direct quadrature at dps 40.  Returns the worst absolute
    discrepancy of each; the caller aborts above 1e-30."""
    rng = np.random.default_rng(rng_seed + d)
    ths = list(rng.uniform(1e-4, math.pi - 1e-4, n_rec)) + [1e-3, 0.3, 1.0,
                                                               1.5707963, 2.0]
    worst_rec = mp.mpf(0)
    tot200 = _I_recursion(d - 2, mp.pi, 200)
    for th in ths:
        a = _I_recursion(d - 2, th, 200) / tot200
        b = sigma_mp(d, th)
        worst_rec = max(worst_rec, abs(a - b))
    worst_quad = mp.mpf(0)
    tot = total_beta(d)
    for th in ths[:n_quad]:
        q = mp.quad(lambda u: mp.sin(u) ** (d - 2), [0, mp.mpf(th)]) / tot
        worst_quad = max(worst_quad, abs(q - sigma_mp(d, th)))
    return worst_rec, worst_quad


class CapTable:
    """sigma_cap on S^{d-1} tabulated at n equispaced float64 nodes on [0, pi]
    (cum = nearest float64 of the 40-digit value), with outward brackets
    cum_lo/cum_hi (4 ulp, which dwarfs the 1e-28 margin), the piecewise-linear
    interpolant sigmatilde (the DP objective's FIXED float function), and the
    rigorous one-sided lookups.  eps_interp = h^2 sup|sigma''|/8 with
    |sigma''| = (d-2)|sin^{d-3} cos|/total <= (d-2)/total."""

    def __init__(self, d, n=200001, verify=True):
        self.d, self.n = d, n
        self.total = total_beta(d)
        self.total_lo, self.total_hi = f_down(self.total), f_up(self.total)
        path = os.path.join(CACHE, f"dp2_captab_d{d}_n{n}_dps{DPS}.npz")
        th = np.linspace(0.0, math.pi, n)
        if os.path.exists(path):
            z = np.load(path)
            assert np.array_equal(z["th"], th)
            cum = z["cum"]
        else:
            cum = np.empty(n)
            for j in range(n):
                cum[j] = float(sigma_mp(d, mp.mpf(float(th[j]))))
            cum[0], cum[-1] = 0.0, 1.0
            os.makedirs(CACHE, exist_ok=True)
            _atomic_savez(path, th=th, cum=cum)
        self.th, self.cum = th, cum
        self.cum_lo = np.maximum(rdown(rdown(rdown(rdown(cum)))), 0.0)
        self.cum_hi = np.minimum(rup(rup(rup(rup(cum)))), 1.0)
        self.h = float(th[1] - th[0])
        self.h_hi = rup(float(np.max(np.diff(th))))
        self.eps_interp = rup(rup(self.h_hi * self.h_hi) * (d - 2)
                              / self.total_lo / 8.0)
        self.eps_cap = rup(self.eps_interp + 1e-15)
        self.sup_sigma_prime = rup(1.0 / self.total_lo)
        self.verified = None
        if verify:
            wr, wq = verify_sigma(d)
            self.verified = (float(wr), float(wq))
            if wr > mp.mpf("1e-30") or wq > mp.mpf("1e-30"):
                raise RuntimeError(
                    f"cap measure cross-check FAILED at d={d}: rec {wr}, quad {wq}")
            # the table itself against the recursion at 16 nodes
            idx = np.linspace(0, n - 1, 16).astype(int)
            tot200 = _I_recursion(d - 2, mp.pi, 200)
            for j in idx:
                a = float(_I_recursion(d - 2, float(th[j]), 200) / tot200)
                if not (self.cum_lo[j] <= a <= self.cum_hi[j]):
                    raise RuntimeError(f"cap table node {j} outside bracket")

    def sigma_tilde(self, x):
        return np.interp(x, self.th, self.cum)

    def sigma_lo(self, x):
        j = np.searchsorted(self.th, x, side="right") - 1
        return self.cum_lo[np.clip(j, 0, self.n - 1)]

    def sigma_hi(self, x):
        j = np.searchsorted(self.th, x, side="left")
        return self.cum_hi[np.clip(j, 0, self.n - 1)]

    def theta_hi(self, s):
        """smallest node th[j] with cum_lo[j] >= s  (>= theta(s))"""
        j = np.searchsorted(self.cum_lo, s, side="left")
        return self.th[np.clip(j, 0, self.n - 1)]

    def theta_lo(self, s):
        """largest node th[j] with cum_hi[j] <= s  (<= theta(s))"""
        j = np.searchsorted(self.cum_hi, s, side="right") - 1
        return self.th[np.clip(j, 0, self.n - 1)]


_TAB = {}


def tabof(d, n=200001):
    if (d, n) not in _TAB:
        _TAB[(d, n)] = CapTable(d, n)
    return _TAB[(d, n)]


# --------------------------------------------------------------------- kernel

class Kernel:
    """phi(x) = rho(x)^d, rho = min((L/2) sec x, C, csc x) on [0, 90deg),
    rho = obt on [90deg, pi]; C = sqrt2 if far-capped else +inf; obt = 1
    (exact, Remark N0) or sqrt2 ('committed', for rulers only)."""

    def __init__(self, d, L=2.0, capped=False, obtuse="true"):
        self.d = d
        self.L = mp.mpf(str(L))
        self.Lf = float(L)
        self.capped = capped
        self.obt_name = obtuse
        self.obt_rho = mp.mpf(1) if obtuse == "true" else mp.sqrt(2)
        self.C = mp.sqrt(2) if capped else mp.inf
        peak = mp.sqrt(1 + (self.L / 2) ** 2)
        if capped:
            peak = min(peak, self.C)
        self.sup_mp = max(mp.power(peak, d), mp.power(self.obt_rho, d))
        self.sup = f_up(self.sup_mp)

    def rho_mp(self, x):
        x = mp.mpf(x)
        if x >= mp.pi / 2:
            return self.obt_rho
        v = (self.L / 2) / mp.cos(x)
        s = mp.sin(x)
        if s > 0:
            v = min(v, 1 / s)
        if self.capped:
            v = min(v, self.C)
        return v

    def band_inf(self, a, b):
        """float64 LOWER bound of inf phi on [a, b].  rho is unimodal on the
        acute branch (a min of an increasing, a constant and a decreasing
        function), so the infimum over a closed sub-interval of [0, 90deg)
        is at an endpoint; csc -> 1 at 90deg-, and the obtuse value is >= 1,
        so a band reaching 90deg has infimum min(rho(a), 1, obt)^d."""
        h = mp.pi / 2
        A, B = mp.mpf(a), mp.mpf(b)
        if A >= h:
            return f_down(mp.power(self.obt_rho, self.d))
        vals = [self.rho_mp(A)]
        if B >= h:
            vals.append(mp.mpf(1))
            vals.append(self.obt_rho)
        elif B > A:
            vals.append(self.rho_mp(B))
        return f_down(mp.power(min(vals), self.d))

    def band_sup(self, a, b):
        """float64 UPPER bound of sup phi on [a, b] (diagnostic widths)."""
        h = mp.pi / 2
        A, B = mp.mpf(a), mp.mpf(b)
        vals = [self.rho_mp(A), self.rho_mp(min(B, h - mp.mpf("1e-30")))]
        xstar = mp.atan(2 / self.L)
        if A <= xstar <= B:
            vals.append(min(mp.sqrt(1 + (self.L / 2) ** 2), self.C))
        if B >= h:
            vals.append(self.obt_rho)
        return f_up(mp.power(max(vals), self.d))

    def phi_float(self, x):
        """plain float64 kernel, for the prover1 ruler harness only."""
        x = np.asarray(x, dtype=float)
        out = np.full(x.shape, float(self.obt_rho) ** self.d)
        ac = x < math.pi / 2
        xa = x[ac]
        v = (self.Lf / 2) / np.cos(xa)
        s = np.sin(xa)
        v = np.minimum(v, np.where(s > 0, 1.0 / np.maximum(s, 1e-300), np.inf))
        if self.capped:
            v = np.minimum(v, math.sqrt(2.0))
        out[ac] = v ** self.d
        return out


_BINF = {}


def binf_vec(ker, xg, tag):
    key = (ker.d, ker.Lf, ker.capped, ker.obt_name, tag)
    if key not in _BINF:
        _BINF[key] = np.array([ker.band_inf(xg[i], xg[i + 1])
                               for i in range(len(xg) - 1)])
    return _BINF[key]


# ------------------------------------------------------------------ the grids

def xgrid(gh, nx):
    """prover1_g2prime.g2prime_dp's placement (read there, cited in the
    report): 80 % of the nodes on [gamma/2, 90deg), 14 % on [90deg, 110deg),
    the rest (at least 10) on [110deg, 180deg] inclusive."""
    x1 = np.linspace(gh, math.pi / 2, int(nx * 0.80), endpoint=False)
    x2 = np.linspace(math.pi / 2, math.radians(110), int(nx * 0.14),
                     endpoint=False)
    x3 = np.linspace(math.radians(110), math.pi, max(int(nx * 0.06), 10))
    return np.concatenate([x1, x2, x3])


def ugrid(nU):
    return np.linspace(0.0, math.pi, nU)


def T_of(d):
    """T(d) = 2 kappa_{d-1}/kappa_d = 2 Gamma(d/2 + 1) / (sqrt(pi) Gamma((d+1)/2))."""
    dd = mp.mpf(d)
    return 2 * mp.gamma(dd / 2 + 1) / (mp.sqrt(mp.pi) * mp.gamma((dd + 1) / 2))


GAMMA_STAR = mp.acos(mp.mpf(3) / 4)                 # the structural corner
GH_LO = f_down(GAMMA_STAR / 2)                      # float64 <= gamma*/2
GH_FLOAT_OLD = math.acos(0.75) / 2.0                # the old lineage's gh


def t_hole(L):
    return (2 / mp.sqrt(3) - 1) / mp.mpf(str(L))


# ------------------------------------------------------------ the exact segment

def segment(d, m, ker, gh, tab, nseg=20001):
    """seg = int_0^{gh} phi dG = m int_0^{gh} phi(x) sigma'(x) dx by (EX).
    Returns (seg_lo, seg_hi, method).  CLOSED FORM when the kernel is the sec
    branch on the whole segment: (L/2) sec x <= csc x iff tan x <= 2/L, and
    (L/2) sec x <= sqrt2 iff cos x >= L/(2 sqrt2); then
        m int_0^{gh} (L/2)^d sec^d x sin^{d-2} x dx / total
      = m (L/2)^d tan^{d-1}(gh) / ((d-1) total).
    Otherwise a lower Riemann sum with band infima on nseg nodes (width
    printed)."""
    GH = mp.mpf(gh)
    sec_branch = (mp.tan(GH) <= 2 / ker.L) and (
        (not ker.capped) or (mp.cos(GH) >= ker.L / (2 * mp.sqrt(2))))
    if sec_branch:
        v = m * mp.power(ker.L / 2, d) * mp.power(mp.tan(GH), d - 1) / (
            (d - 1) * tab.total)
        return f_down(v), f_up(v), "closed-form"
    nodes = np.linspace(0.0, gh, nseg)
    lo = 0.0
    hi = 0.0
    for k in range(nseg - 1):
        a, b = nodes[k], nodes[k + 1]
        sa, sb = sigma_mp(d, a), sigma_mp(d, b)
        dg_lo = max(f_down_exact(_widen_lo(sb) - _widen_hi(sa)), 0.0)
        dg_hi = f_up_exact(_widen_hi(sb) - _widen_lo(sa))
        lo = rdown(lo + rdown(ker.band_inf(a, b) * dg_lo))
        hi = rup(hi + rup(ker.band_sup(a, b) * dg_hi))
    return rdown(m * lo), rup(m * hi), f"riemann-{nseg}"


# ------------------------------------------------------------- the FW floor

_FWPAN = {}


def fw_panels(d, gh, nx, nsub):
    """m-independent half of the floor.  For every sub-panel [a, b] of every
    x-band below 90deg:  dsig_lo = certified lower bound on sigma(b) - sigma(a)
    (S^{d-1}); scap_hi = certified UPPER bound on s_cap(alpha(b)) on S^{d-2},
    alpha(b) = arccos(tan(gh)/tan b), evaluated POINTWISE in mpmath (no
    sub-table).  Rounding directions: the floor needs a LOWER bound on
    [1 - (m-1) s_cap(alpha)]_+, hence an UPPER bound on s_cap(alpha), hence
    (s_cap increasing, arccos decreasing) alpha from the LOWER end of the ratio
    -- all of which the outward mpmath enclosure gives directly."""
    key = (d, float(gh), nx, nsub)
    if key in _FWPAN:
        return _FWPAN[key]
    path = os.path.join(CACHE, "dp2_fwpan_d%d_gh%.17g_nx%d_ns%d_dps%d.npz"
                        % (d, gh, nx, nsub, DPS))
    if os.path.exists(path):
        z = np.load(path)
        out = (z["dsig_lo"], z["scap_hi"], z["band_of"], int(z["nb"]))
        _FWPAN[key] = out
        return out
    xg = xgrid(gh, nx)
    H = math.pi / 2
    nb = int(np.searchsorted(xg, H, side="left"))
    nodes = [float(xg[0])]
    band_of = []
    for i in range(nb):
        a, b = float(xg[i]), min(float(xg[i + 1]), H)
        if b <= a:
            continue
        for q in range(1, nsub + 1):
            nodes.append(b if q == nsub else a + q * (b - a) / nsub)
            band_of.append(i)
    nodes = np.array(nodes)
    band_of = np.array(band_of, dtype=int)
    sig = [sigma_mp(d, mp.mpf(float(x))) for x in nodes]
    # the difference of two enclosed values: each end widened by its own
    # relative margin BEFORE subtracting (a relative margin on the difference
    # would be smaller than the absolute error of either term)
    dsig_lo = np.array([max(f_down_exact(_widen_lo(sig[k + 1]) - _widen_hi(sig[k])), 0.0)
                        for k in range(len(nodes) - 1)])
    GH = mp.mpf(float(gh))
    tg = mp.tan(GH)
    a_sub = mp.mpf(d - 2) / 2           # S^{d-2}: exponent d-3, beta a = (d-2)/2
    half = mp.mpf(1) / 2
    scap_hi = np.empty(len(nodes) - 1)
    for k, xv in enumerate(nodes[1:]):
        X = mp.mpf(float(xv))
        if X <= GH:
            scap_hi[k] = 0.0
            continue
        if X >= mp.pi / 2:
            scap_hi[k] = 0.5
            continue
        ratio = tg / mp.tan(X)
        ratio_lo = ratio - abs(ratio) * MARGIN
        if ratio_lo >= 1:
            scap_hi[k] = 0.0
            continue
        ratio_lo = max(ratio_lo, mp.mpf(0))
        alpha_hi = mp.acos(ratio_lo)              # alpha <= pi/2
        alpha_hi = min(alpha_hi * (1 + MARGIN), mp.pi / 2)
        s = mp.betainc(a_sub, half, 0, mp.sin(alpha_hi) ** 2,
                       regularized=True) / 2
        scap_hi[k] = min(f_up(s), 0.5)
    out = (dsig_lo, scap_hi, band_of, nb)
    os.makedirs(CACHE, exist_ok=True)
    _atomic_savez(path, dsig_lo=dsig_lo, scap_hi=scap_hi, band_of=band_of,
                  nb=np.array(nb))
    _FWPAN[key] = out
    return out


def fw_floor(d, m, gh, nx, nsub, Gs_lo, scale=1.0):
    """F_FW at every x-node, a certified lower bound on G(x_i) for every
    gamma-code of arity EXACTLY m (fwread1 sec 4.3).  scale != 1 is the rule-19
    PLANT and nothing else."""
    xg = xgrid(gh, nx)
    dsig_lo, scap_hi, band_of, nb = fw_panels(d, gh, nx, nsub)
    fac = np.maximum(rdown(1.0 - rup((m - 1) * scap_hi)), 0.0)
    dw = rdown(m * rdown(dsig_lo * fac))
    if scale != 1.0:
        dw = dw * float(scale)
    F = np.empty(len(xg))
    F[0] = Gs_lo
    acc = Gs_lo
    k = 0
    for i in range(len(xg) - 1):
        while k < len(band_of) and band_of[k] == i:
            acc = rdown(acc + dw[k])
            k += 1
        F[i + 1] = acc
    return np.minimum(F, 1.0 - 1e-15)


# ------------------------------------------------------------------ the DP

def supsig(tab, d, lo, hi):
    """UPPER bound on sup{sigma'(th) = sin^{d-2} th / total : th in [lo, hi]}:
    sin^{d-2} is unimodal with its peak at 90deg."""
    h = mp.pi / 2
    LO, HI = mp.mpf(float(lo)), mp.mpf(float(hi))
    if LO <= h <= HI:
        return tab.sup_sigma_prime
    s = mp.sin(HI) if HI < h else mp.sin(LO)
    return rup(f_up(mp.power(s, d - 2)) / tab.total_lo)


def dp(d, m, gh, t, ker, tab, nx=1200, nU=2400, lever_b=True, fw=False,
       fw_nsub=64, ceil_mode="up", plant=None, ext_floor=None):
    """The certified DP at one cell.  gh = gamma/2 as an exact float64 (the
    row then bounds every code with pairwise separation >= 2*gh); t = the hole
    threshold (mpf or None); ceil_mode 'up' rounds the U-ceiling UP to the
    grid as the old lineage does (comparable values), 'tight' takes the
    largest grid state at or below the ceiling (also sound, sharper).
    plant: None, or a dict naming ONE deliberately false soundness term; a
    planted row is labelled and is never a bound."""
    plant = plant or {}
    xg = xgrid(gh, nx)
    Ug = ugrid(nU)
    dU_hi = rup(float(np.max(np.diff(Ug))))
    n = len(xg)

    b = binf_vec(ker, xg, ("x", nx, float(gh))).copy()
    if "binf_scale" in plant:
        b = b * plant["binf_scale"]

    # --- the start: G_0 = m sigma(gh) exactly, u_0 = theta(G_0) - gh enclosed
    GH = mp.mpf(float(gh))
    sg = sigma_mp(d, GH)
    G0 = m * sg
    if G0 * (1 + MARGIN) >= 1:
        raise ValueError("degenerate cell: m sigma(gamma/2) >= 1")
    Gs_lo, Gs_hi = f_down(G0), f_up(G0)
    th_lo, th_hi = theta_mp(d, G0 * (1 - MARGIN))
    th_lo2, th_hi2 = theta_mp(d, G0 * (1 + MARGIN))
    u0_lo = f_down_exact(min(th_lo, th_lo2) - GH)
    u0_hi = f_up_exact(max(th_hi, th_hi2) - GH)
    j0 = int(np.searchsorted(Ug, u0_lo, side="right") - 1)
    j0 = max(j0, 0)
    if "start_shift" in plant:
        j0 = max(j0 + int(plant["start_shift"]), 0)

    # --- the exact segment
    seg_lo, seg_hi, seg_method = segment(d, m, ker, float(gh), tab)

    # --- ceilings (UB, HL) rounded OUTWARD, and the DONE set
    PI_HI = rup(math.pi)
    theta0 = None
    if t is not None:
        theta0 = f_down(mp.acos(mp.mpf(t)))
    ms_hi = np.minimum(rup(m * tab.sigma_hi(xg)), 1.0)
    thi = tab.theta_hi(ms_hi)
    c = np.where(ms_hi < 1.0, rup(thi - xg), np.inf)
    if theta0 is not None:
        c = np.where(xg < theta0, np.minimum(c, rup(PI_HI - theta0)), c)
    c = np.maximum(np.minimum(c, rup(PI_HI - xg)), 0.0)
    if "ceiling_shift" in plant:
        c = c + plant["ceiling_shift"] * dU_hi
    if ceil_mode == "up":
        ceil_idx = np.minimum(np.ceil(rup(np.minimum(c, math.pi) / dU_hi))
                              .astype(int), nU - 1)
        # 'up': the smallest grid multiple at or above c, in the old
        # lineage's convention ceil(c/dU) with dU the grid step rounded up
        # -- a state index >= every shadow index, so the shadow is feasible.
    else:
        ceil_idx = np.minimum(np.searchsorted(Ug, c, side="right") - 1, nU - 1)
        ceil_idx = np.maximum(ceil_idx, 0)
    done_ok = (ms_hi >= 1.0)
    if theta0 is not None:
        done_ok &= (xg >= theta0)

    # --- the FW floor (a restriction of the feasible set only)
    floor_idx = np.zeros(n, dtype=int)
    fw_conflict = 0
    if fw:
        F = fw_floor(d, m, gh, nx, fw_nsub, Gs_lo,
                     scale=plant.get("fw_scale", 1.0))
        # mcleanh4 ADDITION (the ONLY change to dp2_engine.py's arithmetic): an extra
        # CERTIFIED pointwise floor on G at the x-nodes -- an array (xg_floor, G_floor) whose
        # nodes must equal this grid BIT FOR BIT (an absent or non-finite entry REFUSES, rule 11).
        # It is maxed with F_FW before the same theta_lo / floor() rounding, so it only
        # RESTRICTS the feasible set; a real code's shadow stays feasible iff the floor holds
        # for every code of the class (Lemma SUB-m / R1: the caller's theorem, not this file's).
        if ext_floor is not None:
            xgF, GF_ = ext_floor
            if not np.array_equal(np.asarray(xgF), xg):
                raise ValueError("ext_floor grid differs from the DP grid; REFUSING")
            GF_ = np.asarray(GF_, dtype=float)
            if not np.all(np.isfinite(GF_)):
                raise ValueError("non-finite ext_floor entry; REFUSING")
            F = np.maximum(F, np.clip(GF_, 0.0, 1.0 - 1e-15))
        thF = tab.theta_lo(F)
        fi = np.floor(np.maximum(rdown(thF - xg), 0.0) / dU_hi).astype(int)
        fi = np.minimum(np.maximum(fi, 0), nU - 1)
        fw_conflict = int(np.sum(fi > ceil_idx))
        floor_idx = np.minimum(fi, ceil_idx)
    jstart = min(max(j0, int(floor_idx[0])), nU - 1)

    # --- backward recursion, every float op pushed DOWN (V is a lower bound
    #     on the exact-arithmetic cost-to-go of the discrete program)
    def sc_at(i):
        return tab.sigma_tilde(np.minimum(Ug + xg[i], math.pi))

    V = np.zeros(nU)
    sc = sc_at(n - 1)
    for i in range(n - 2, -1, -1):
        sc_next = sc
        sc = sc_at(i)
        W = rdown(V + rdown(b[i] * sc_next))
        hi, lo = ceil_idx[i + 1], floor_idx[i + 1]
        if hi + 1 < nU:
            W[hi + 1:] = BIG
        if lo > 0:
            W[:lo] = BIG
        W = np.minimum.accumulate(W[::-1])[::-1]
        V = rdown(W - rup(b[i] * sc))
        if done_ok[i + 1]:
            V = np.minimum(V, rdown(b[i] * rdown(1.0 - sc)))
        if ceil_idx[i] + 1 < nU:
            V[ceil_idx[i] + 1:] = BIG
        if floor_idx[i] > 0:
            V[:floor_idx[i]] = BIG
        V = np.minimum(V, BIG)
    z = rdown(seg_lo + V[jstart])

    # --- the slop: (S3)-(S5) with the EXACT first-band gap
    gap0 = rup(u0_hi - float(Ug[jstart]))          # >= u_0 - U_{jstart} >= 0
    gap0 = max(gap0, 0.0)
    if "g0_scale" in plant:
        gap0 = gap0 * plant["g0_scale"]
    eps_cap = tab.eps_cap
    if "eps_cap" in plant:
        eps_cap = plant["eps_cap"]
    gaps = np.full(n, dU_hi)
    gaps[0] = gap0
    thi_int = np.minimum(rup(c + xg), math.pi)
    sup_glob = tab.sup_sigma_prime
    db = np.abs(np.diff(b))
    TV = rup(math.fsum(db))
    # global form (lever b OFF): sup sigma' = 1/total at every band
    # per-band gap bounds g_k, k = 0..n-1 (node k); the k-th summation-by-parts
    # term pairs |b_{k-1} - b_k| = db[k-1] with g_k, k = 1..n-2.
    g_glob = rup(eps_cap + rup(gaps * sup_glob))
    slop_glob = rup(rup(abs(b[0]) * g_glob[0])
                    + rup(math.fsum(rup(db * g_glob[1:1 + len(db)]))))
    slop_cert = slop_glob
    sl0 = sup_glob
    if lever_b:
        sl = np.array([supsig(tab, d, xg[i], thi_int[i]) for i in range(n)])
        sl0 = float(sl[0])
        g_loc = rup(eps_cap + rup(gaps * sl))
        slop_loc = rup(rup(abs(b[0]) * g_loc[0])
                       + rup(math.fsum(rup(db * g_loc[1:1 + len(db)]))))
        slop_cert = min(slop_glob, slop_loc)
    # what the committed first-band form (dU in place of gap0) would OMIT:
    omitted = max(gap0 - dU_hi, 0.0) * abs(b[0]) * sl0
    # the slop in the OLD lineage's first-band form (dU at band 0, every
    # other term identical) -- printed beside slop_cert so the old-vs-new
    # comparison is like for like and the exact-gap repair is displayed as
    # its own column (rule 13):
    slop_oldform = rup(rup(slop_cert - rup(abs(b[0]) * rup(gap0 * sl0)))
                       + rup(abs(b[0]) * rup(dU_hi * sl0)))

    g0_used = float(g_loc[0]) if lever_b else float(g_glob[0])
    return dict(z=float(z), seg=float(seg_lo), g0=g0_used,
                first_band_charge=float(abs(b[0]) * g0_used), sup_sigma_prime_band0=float(sl0), seg_hi=float(seg_hi), seg_method=seg_method,
                slop_cert=float(slop_cert), slop_glob=float(slop_glob),
                slop_oldform=float(slop_oldform),
                slop_loc=float(slop_cert if lever_b else float("nan")),
                TV=float(TV), b0=float(b[0]), gap0=float(gap0),
                dU=float(dU_hi), q1_omitted_term=float(omitted),
                j0=int(j0), jstart=int(jstart), u0_lo=float(u0_lo),
                u0_hi=float(u0_hi), G0=float(Gs_hi),
                fw=bool(fw), fw_nsub=int(fw_nsub), fw_conflict=int(fw_conflict),
                floor_max=int(np.max(floor_idx)), eps_cap=float(eps_cap),
                nx=int(n), nU=int(nU), lever_b=bool(lever_b),
                ceil_mode=ceil_mode, plant=dict(plant), gh=float(gh),
                theta0=(None if theta0 is None else float(theta0)))


# ---------------------------------------------------------------- verdicts

def T_hi(d):
    return f_up(T_of(d))


INFEASIBLE_ABOVE = 1e200     # a DP value at or above this is BIG, i.e. no feasible path


def margin_T(z, slop, Th):
    """(z - slop - T_hi), rounded DOWN: the quantity whose SIGN is the verdict.
    An INFEASIBLE program (z >= INFEASIBLE_ABOVE, the BIG sentinel) has NO
    margin: -inf is returned so that no comparison can read it as a pass
    (rule 11: a sentinel is a value and gets the admission question)."""
    if not (z < INFEASIBLE_ABOVE) or not (slop < INFEASIBLE_ABOVE):
        return float("-inf")
    return float(rdown(rdown(z - slop) - Th))


def verdict(z, slop, Th):
    """TESTED INEQUALITY, IN WORDS: the certified DP optimum Z*_lo MINUS its
    certified slop IS GREATER THAN OR EQUAL TO T(d) (taken at its upper
    float).  CLEARS iff the rounded-down margin is >= 0.  A program whose
    value is the BIG sentinel (no feasible path -- only a planted or
    contradictory constraint set can produce it) is REFUSED, never CLEARS."""
    if not (z < INFEASIBLE_ABOVE) or not (slop < INFEASIBLE_ABOVE):
        return "REFUSED-INFEASIBLE"
    return "CLEARS" if margin_T(z, slop, Th) >= 0.0 else "FAILS"


def ratio_of(z, slop, Th):
    """(z - slop)/T_hi for display; NaN (never a number) when the program is
    infeasible, so a sentinel cannot be tabulated as a value."""
    if not (z < INFEASIBLE_ABOVE) or not (slop < INFEASIBLE_ABOVE):
        return float("nan")
    return float((z - slop) / Th)


def orientation_gate(d):
    """rule 19: the verdict routine fed deliberately false bounds, both signs,
    at 1e9 and at 1e-9 relative to T.  Returns (ok, text)."""
    Th = T_hi(d)
    tests = [(-1e9, 0.0, "FAILS"), (1e9, 0.0, "CLEARS"),
             (Th * (1 - 1e-9), 0.0, "FAILS"), (Th * (1 + 1e-9), 0.0, "CLEARS"),
             (Th, 1e-12, "FAILS"), (BIG, 0.0, "REFUSED-INFEASIBLE"),
             (float("nan"), 0.0, "REFUSED-INFEASIBLE")]
    out = []
    ok = True
    for z, s, want in tests:
        got = verdict(z, s, Th)
        ok &= (got == want)
        out.append(f"planted z-slop={z - s:+.10g} must read {want} -> {got}")
    # the ratio printed beside a verdict must also refuse a sentinel
    ok &= not (ratio_of(BIG, 0.0, Th) == ratio_of(BIG, 0.0, Th))   # NaN
    return ok, out


def row(d, m, L=2.0, capped=False, hole=True, nx=1200, nU=2400, lever_b=True,
        fw=False, fw_nsub=64, obtuse="true", gh=None, ceil_mode="up",
        plant=None, tab_n=200001, ext_floor=None):
    gh = GH_LO if gh is None else gh
    t = t_hole(L) if hole else None
    ker = Kernel(d, L, capped, obtuse)
    tab = tabof(d, tab_n)
    r = dp(d, m, gh, t, ker, tab, nx=nx, nU=nU, lever_b=lever_b, fw=fw,
           fw_nsub=fw_nsub, ceil_mode=ceil_mode, plant=plant, ext_floor=ext_floor)
    Th = T_hi(d)
    r.update(d=d, m=m, L=float(L), capped=bool(capped), hole=bool(hole),
             obtuse=obtuse, T_hi=Th, margin=margin_T(r["z"], r["slop_cert"], Th),
             ratio=ratio_of(r["z"], r["slop_cert"], Th),
             ratio_oldform=ratio_of(r["z"], r["slop_oldform"], Th),
             verdict=("PLANTED" if plant else verdict(r["z"], r["slop_cert"], Th)),
             sigma_verified=tab.verified)
    return r


def settings_line(r):
    return ("[d=%d m=%d L=%.2f cap=%s hole=%s obtuse=%s gh=%.17g nx=%d nU=%d "
            "lever_a=OFF lever_b=%s FW=%s nsub=%d ceil=%s tabn=%d plant=%s]"
            % (r["d"], r["m"], r["L"], "sqrt2" if r["capped"] else "none",
               "t(L)" if r["hole"] else "none", r["obtuse"], r["gh"], r["nx"],
               r["nU"], "ON" if r["lever_b"] else "OFF",
               "ON" if r["fw"] else "OFF", r["fw_nsub"], r["ceil_mode"],
               200001, json.dumps(r["plant"]) if r["plant"] else "none"))


def fmt_row(r):
    return ("%s  (Z-slop)/T=%.9f  margin=%+.3e  z=%.12f  slop=%.6e  seg=%.12f(%s)  "
            "TV=%.6g  b0=%.6g  gap0=%.4e  dU=%.4e  q1om=%.2e  j0=%d  jstart=%d  "
            "fwconf=%d  floormax=%d  %s"
            % (r["verdict"], r["ratio"], r["margin"], r["z"], r["slop_cert"],
               r["seg"], r["seg_method"], r["TV"], r["b0"], r["gap0"], r["dU"],
               r["q1_omitted_term"], r["j0"], r["jstart"], r["fw_conflict"],
               r["floor_max"], settings_line(r)))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--L", type=float, default=2.0)
    ap.add_argument("--cap", action="store_true")
    ap.add_argument("--nohole", action="store_true")
    ap.add_argument("--nx", type=int, default=1200)
    ap.add_argument("--nU", type=int, default=2400)
    ap.add_argument("--noleverb", action="store_true")
    ap.add_argument("--fw", action="store_true")
    ap.add_argument("--nsub", type=int, default=64)
    ap.add_argument("--obtuse", default="true")
    ap.add_argument("--ceil", default="up")
    a = ap.parse_args()
    print("### dp2_engine CONTENT-HASH", content_hash())
    ok, lines = orientation_gate(a.d)
    for ln in lines:
        print("  gate:", ln)
    print("  orientation gate:", "FIRES (pass)" if ok else "DID NOT FIRE -- ABORT")
    if not ok:
        sys.exit(2)
    r = row(a.d, a.m, a.L, a.cap, not a.nohole, a.nx, a.nU, not a.noleverb,
            a.fw, a.nsub, a.obtuse, ceil_mode=a.ceil)
    print(fmt_row(r))
