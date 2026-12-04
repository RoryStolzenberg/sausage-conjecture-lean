#!/usr/bin/env python3
"""species1_dp_v3.py -- LANE SPECIES (agent species1, 2026-09-06).

A NAMESPACE COPY of chain/mcfloor1e_dp_v2.py (READ-ONLY under workspace rule
2) carrying ONE ADDITION, exactly the pattern mcfloor1e used to add Theorem FW
to onedp1's engine: a CERTIFIED, SPECIES-AWARE DAWSON-SANKOFF POINTWISE FLOOR
on the coverage G(x), composed with the FW floor by `np.maximum` inside
`fw_floor_idx`.  Everything else in this file is mcfloor1e_dp_v2's verbatim;
with the addition switched OFF (`ds_floor=None`) every routine here is
bit-identical to the parent's -- gate O0.

THE ADDITION, in one block below the FW section and marked
`SPECIES1 ADDITION`, plus a `ds_floor=` keyword threaded (defaulting to None)
through `dp`, `fw_floor_idx`, `fw_shadow_feasible` and `rung_row`:

    lens_hi(d, b, gamma, n)        certified UPPER bound on the two-cap lens
    ds_lo(S1_lo, S2_hi, jmax)      certified LOWER bound on Dawson-Sankoff
    species_pair_floors(...)       the exact gamma^min per species pair
    ds_floor_G(...)                the floor array over the DP's x-grid

WHY THE FLOOR IS PASSED AS AN ARRAY AND NOT AS A CALLABLE.  The parent's
`ext_floor` hook -- which it documents as "gate O6's plant; never a certified
input" -- is cached inside `fw_floor_idx` on `id(ext_floor)`, and CPython
reuses the id of a freed closure: windows1 sec 6 records a whole table read at
the wrong count that way.  This addition takes `ds_floor = (key, F)` with
`key` a hashable tuple that DETERMINES `F`, so the cache cannot alias.  The
`ext_floor` hook itself is untouched and stays a plant.

SOUNDNESS is argued at `ds_floor_G`; every rounding direction is stated at the
operation that performs it.  Run with OMP_NUM_THREADS=1, nice -n 10.
"""

import argparse
import hashlib
import json
import math
import os
import sys

import numpy as np
import mpmath as mp

mp.mp.dps = 30

BIG = 1e300                      # stands in for +inf; avoids inf-inf = nan
CACHE = os.environ.get(
    "CERTDP2_CACHE",
    "/tmp/claude-1000/-home-rory-Documents-GitHub-sandbox-2026-math/"
    "34d1940d-b7a5-41db-b942-a2a25c67b65a/scratchpad/certdp2_cache")


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports.  It imports NONE -- numpy and mpmath are not project-local -- so
    the hash is over this file alone, and this docstring says so.  (species1:
    the addition imports nothing either, so this stays a one-file hash.)"""
    h = hashlib.sha256()
    with open(os.path.abspath(__file__), "rb") as f:
        h.update(f.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------- directed rounding


def rdown(x):
    return np.nextafter(x, -np.inf)


def rup(x):
    return np.nextafter(x, np.inf)


def f_down(x):
    """float64 lower bound of an mpmath number."""
    v = float(x)
    if mp.mpf(v) > x:
        v = math.nextafter(v, -math.inf)
    return v


def f_up(x):
    v = float(x)
    if mp.mpf(v) < x:
        v = math.nextafter(v, math.inf)
    return v


# ------------------------------------------------------------ cap measure


def _I_mp(n, th):
    """int_0^th sin^n t dt, exact closed-form recursion, mpmath."""
    c, s = mp.cos(th), mp.sin(th)
    prev2, prev1 = th, 1 - c                       # n = 0, n = 1
    if n == 0:
        return prev2
    if n == 1:
        return prev1
    for k in range(2, n + 1):
        cur = -c * mp.power(s, k - 1) / k + mp.mpf(k - 1) / k * prev2
        prev2, prev1 = prev1, cur
    return prev1


class CapTable:
    """sigma_cap on S^{d-1} and its inverse, at CERTIFIED grade.

    th[j] are exact float64 nodes.  cum[j] is sigma_cap(th[j]) to 30 digits,
    rounded to nearest float64; cum_lo/cum_hi bracket it outward by 4 ulp,
    which covers the mpmath truncation (< 1e-25 relative) with 9 orders to
    spare.  sigma_tilde is the piecewise-linear interpolant through cum --
    a FIXED float-valued function, which is all soundness needs (S3).
    """

    def __init__(self, d, n=200001):
        self.d = d
        self.n = n
        path = os.path.join(CACHE, f"certdp2_captab_d{d}_n{n}.npz")
        if os.path.exists(path):
            z = np.load(path)
            self.th, self.cum = z["th"], z["cum"]
            self.total = mp.mpf(z["total_str"].item())
        else:
            th = np.linspace(0.0, math.pi, n)
            nn = d - 2
            total = _I_mp(nn, mp.pi)
            cum = np.empty(n)
            for j in range(n):
                cum[j] = float(_I_mp(nn, mp.mpf(float(th[j]))) / total)
            cum[0], cum[-1] = 0.0, 1.0
            cum = np.maximum.accumulate(cum)
            self.th, self.cum, self.total = th, cum, total
            os.makedirs(CACHE, exist_ok=True)
            np.savez(path, th=th, cum=cum,
                     total_str=np.array(mp.nstr(total, 25)))
        self.cum_lo = np.maximum(rdown(rdown(rdown(rdown(self.cum)))), 0.0)
        self.cum_hi = np.minimum(rup(rup(rup(rup(self.cum)))), 1.0)
        self.h = float(self.th[1] - self.th[0])
        self.total_lo = f_down(self.total)
        self.total_hi = f_up(self.total)
        # sup |sigma''| <= (d-2)/total  =>  linear-interpolation error bound
        self.eps_interp = rup(rup(self.h * self.h) * (d - 2)
                              / self.total_lo / 8.0)
        self.eps_cap = rup(self.eps_interp + 1e-15)
        # sup sigma' = 1/total  (sin^{d-2} peaks at 1)
        self.sup_sigma_prime = rup(1.0 / self.total_lo)

    # --- the objective's fixed float function
    def sigma_tilde(self, x):
        return np.interp(x, self.th, self.cum)

    # --- rigorous one-sided values
    def sigma_lo(self, x):
        j = np.searchsorted(self.th, x, side="right") - 1
        return self.cum_lo[np.clip(j, 0, self.n - 1)]

    def sigma_hi(self, x):
        j = np.searchsorted(self.th, x, side="left")
        return self.cum_hi[np.clip(j, 0, self.n - 1)]

    def theta_hi(self, s):
        j = np.searchsorted(self.cum_lo, s, side="left")
        return self.th[np.clip(j, 0, self.n - 1)]

    def theta_lo(self, s):
        j = np.searchsorted(self.cum_hi, s, side="right") - 1
        return self.th[np.clip(j, 0, self.n - 1)]

    def sigma_mp(self, x):
        return _I_mp(self.d - 2, mp.mpf(float(x))) / self.total


class TrapSphere:
    """prover1's Sphere, re-implemented verbatim in arithmetic (mode 'plain'
    only, and as gate g3's subject)."""

    def __init__(self, dim, ngrid=400001):
        from scipy import integrate
        self.dim = dim
        th = np.linspace(0.0, math.pi, ngrid)
        cum = integrate.cumulative_trapezoid(np.sin(th) ** (dim - 2), th,
                                             initial=0.0)
        self.total = cum[-1]
        self._th, self._cum = th, cum / cum[-1]

    def cap(self, t):
        return np.interp(t, self._th, self._cum)

    def theta(self, s):
        return np.interp(s, self._cum, self._th)


# ----------------------------------------------------------- the kernels


class Kernel:
    """phi(x) = rho(x)^d with rho(x) = min((L/2) sec x, C, csc x) on
    [0, 90deg) and rho = sqrt2 on [90deg, 180deg]; C = sqrt2 if far-capped,
    else +inf.  L = 2 and C = inf reproduces prover1's phi6 / grind741's
    phi_d exactly (ruler R1)."""

    def __init__(self, d, L=2.0, capped=False, obtuse="committed"):
        # certdp2 ADDITION: `obtuse`.  'committed' = prover1's 2^(d/2) on
        # {x >= 90deg} (certdp1's only convention); 'true' = the EXACT
        # rho-hat = 1 of lencert1_LENCERT.md Remark N0 / twospec1 sec 8.
        self.d, self.L, self.capped = d, mp.mpf(str(L)), capped
        self.Lf = float(L)
        self.obt_name = obtuse
        self.obt_rho = mp.sqrt(2) if obtuse == "committed" else mp.mpf(1)
        self.C = mp.sqrt(2) if capped else mp.inf
        self.obtuse = mp.power(self.obt_rho, d)
        # peak of the acute branch: tan x* = 2/L
        self.peak_rho = min(mp.sqrt(1 + (self.L / 2) ** 2),
                            self.C if capped else mp.inf)
        self.sup = max(mp.power(self.peak_rho, d), self.obtuse)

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

    def phi_mp(self, x):
        return mp.power(self.rho_mp(x), self.d)

    def phi_float(self, x):
        """vectorised float64 evaluation (mode 'plain' and the segment's
        integrand only)."""
        x = np.asarray(x, dtype=float)
        out = np.full(x.shape, float(self.obtuse))
        ac = x < math.pi / 2
        xa = x[ac]
        v = (self.Lf / 2) / np.cos(xa)
        s = np.sin(xa)
        v = np.minimum(v, np.where(s > 0, 1.0 / np.maximum(s, 1e-300), np.inf))
        if self.capped:
            v = np.minimum(v, math.sqrt(2.0))
        out[ac] = v ** self.d
        return out

    def band_sup(self, a, b):
        """EXACT supremum of phi on [a, b] (diagnostic: the segment's
        enclosure width).  rho is unimodal on the acute branch with peak
        rho_peak at tan x = 2/L, so the supremum is an endpoint value unless
        the peak is interior."""
        h = mp.pi / 2
        A, B = mp.mpf(a), mp.mpf(b)
        vals = [self.rho_mp(A), self.rho_mp(B)]
        xstar = mp.atan(2 / self.L)
        if A <= xstar <= B:
            vals.append(self.peak_rho)
        if B >= h:
            vals.append(self.obt_rho)
        return f_up(mp.power(max(vals), self.d))

    def band_inf(self, a, b):
        """EXACT infimum of phi on [a, b), returned as a float64 LOWER bound.
        rho is unimodal on the acute branch (increasing (L/2)sec, decreasing
        csc), so the infimum over a subinterval is at an endpoint; the obtuse
        constant enters only for bands reaching past 90deg, where it is never
        the minimum because csc -> 1 there."""
        h = mp.pi / 2
        A, B = mp.mpf(a), mp.mpf(b)
        if A >= h:
            return f_down(self.obtuse)
        vals = [self.rho_mp(A)]
        top = min(B, h)
        if top > A:
            vals.append(self.rho_mp(top) if top < h else mp.mpf(1))
        if B > h:
            vals.append(self.obt_rho)
        return f_down(mp.power(min(vals), self.d))


    # ------------------------------------------- certdp2 ADDITIONS
    def key(self):
        return ("K", self.d, self.Lf, self.capped, self.obt_name)

    def binf_vec(self, nodes, tag):
        return _binf_memo(self, nodes, tag)

    def phi_arr(self, x):
        return self.phi_float(x)


def _binf_memo(ker, nodes, tag):
    """certdp2 ADDITION.  The vector of EXACT band infima of `ker` on the
    consecutive intervals of `nodes`, as float64 LOWER bounds, memoised on
    (kernel key, tag, blake2b of the node bytes).  Pure caching: the value is
    a function of its key alone.  It exists because the two-species lambda
    grid re-uses the SAME nodes with the SAME two branch kernels ~21 times per
    cell, and because gamma is held at the structural corner across arities."""
    key = (ker.key(), tag,
           hashlib.blake2b(np.ascontiguousarray(nodes, dtype=float).tobytes(),
                           digest_size=8).digest())
    v = _BINF_MEMO.get(key)
    if v is None:
        v = np.array([ker.band_inf(nodes[i], nodes[i + 1])
                      for i in range(len(nodes) - 1)])
        _BINF_MEMO[key] = v
    return v


_BINF_MEMO = {}


class TwoSpec:
    """certdp2 ADDITION.  twospec1_TWOSPEC.md sec 2's Lagrange kernel

        K_lam(x) = min( phi_L(x)^d , phi_2(x)^d + lam ),

    phi_L = LENCERT's length-aware radius at L_min = L0, phi_2 = the committed
    radius.  EXACTNESS OF THE BAND INFIMUM: inf over a band of a MIN of two
    functions is the MIN of their infima, and each branch is one of certdp1's
    Kernel objects whose band_inf is already exact -- so no sampling enters.
    lam = 0 gives exactly the committed kernel and lam -> inf exactly
    LENCERT's, which is what makes the two acceptance rulers run through THIS
    code path rather than through a special case."""

    def __init__(self, d, L0, capped=False, obtuse="committed", far2=False):
        self.d, self.L0, self.capped, self.obt_name = d, L0, capped, obtuse
        self.KL = Kernel(d, L0, capped, obtuse)
        # phi_2 is the COMMITTED kernel: L = 2.  Its own far cap is a reading
        # choice; twospec1 uses the uncapped phi_2 in both readings (its
        # sec 1 far-cap paragraph caps only the LONG species' wall), and
        # far2=True is provided as the alternative for the ablation.
        self.K2 = Kernel(d, 2.0, capped and far2, obtuse)
        self.lam = 0.0

    def at(self, lam):
        v = TwoSpec.__new__(TwoSpec)
        v.__dict__.update(self.__dict__)
        v.lam = float(lam)
        return v

    # -- the interface certdp1's dp() reads
    @property
    def sup(self):
        # sup of a MIN is <= the MIN of the sups; an upper bound is all the
        # slop_lencert DIAGNOSTIC needs, and it is stated as an upper bound.
        return min(float(self.KL.sup), float(self.K2.sup) + self.lam)

    def band_inf(self, a, b):
        return min(self.KL.band_inf(a, b),
                   rdown(self.K2.band_inf(a, b) + self.lam))

    def band_sup(self, a, b):
        return min(self.KL.band_sup(a, b),
                   rup(self.K2.band_sup(a, b) + self.lam))

    def binf_vec(self, nodes, tag):
        return np.minimum(_binf_memo(self.KL, nodes, tag),
                          rdown(_binf_memo(self.K2, nodes, tag) + self.lam))

    def phi_float(self, x):
        return np.minimum(self.KL.phi_float(x), self.K2.phi_float(x)
                          + self.lam)


def T_of(d):
    """T(d) = 2 kappa_{d-1} / kappa_d, kappa_d = pi^{d/2}/Gamma(d/2+1)."""
    k = lambda n: mp.power(mp.pi, mp.mpf(n) / 2) / mp.gamma(mp.mpf(n) / 2 + 1)
    return 2 * k(d - 1) / k(d)


# ----------------------------------------------------------------- the DP


def xgrid(gh, nx, lever_a=False):
    x1 = np.linspace(gh, math.pi / 2, int(nx * 0.80), endpoint=False)
    if lever_a:
        # certdp2 ADDITION (lever a).  The SAME nodes below 90deg plus the
        # terminal 90deg, so the ablation changes the CONSTRAINT and not the
        # discretisation.
        return np.append(x1, math.pi / 2)
    x2 = np.linspace(math.pi / 2, math.radians(110), int(nx * 0.14),
                     endpoint=False)
    x3 = np.linspace(math.radians(110), math.pi, max(int(nx * 0.06), 10))
    return np.concatenate([x1, x2, x3])


_SHIFT_MEMO = {}


def _shift_matrix(src, cert, xg, Ug, key):
    """certdp2 ADDITION.  SC[i, j] = sigmatilde(min(U_j + x_i, pi)), built in
    one vectorised interpolation and memoised on a key that determines it.
    Working set 8*nx*nU bytes (23 MB at nx = 1200, nU = 2400); above 2e7
    entries only the newest matrix is kept."""
    M = _SHIFT_MEMO.get(key)
    if M is None:
        A = np.minimum(Ug[None, :] + np.asarray(xg)[:, None], math.pi)
        if len(xg) * len(Ug) > 2e7:
            _SHIFT_MEMO.clear()
        M = src.sigma_tilde(A) if cert else src.cap(A)
        _SHIFT_MEMO[key] = M
    return M


def _supsig_local(tab, d, lo, hi):
    """certdp2 ADDITION (lever b).  A rigorous UPPER bound on
    sup{ sigma'(th) = sin^{d-2}(th)/total : th in [lo, hi] }.  sin^{d-2} is
    unimodal with its peak at 90deg, so the supremum is at 90deg if that is
    interior and at the endpoint nearest 90deg otherwise.  mpmath throughout
    (A3); total_lo is a LOWER bound on the normaliser, so dividing by it
    rounds the result UP."""
    h = mp.pi / 2
    LO, HI = mp.mpf(float(lo)), mp.mpf(float(hi))
    if LO <= h <= HI:
        s = mp.mpf(1)
    elif HI < h:
        s = mp.sin(HI)
    else:
        s = mp.sin(LO)
    return rup(f_up(mp.power(s, d - 2)) / tab.total_lo)


def dp(d, m, gamma, t, ker, tab, mode="cert", nx=1200, nU=2400, sph=None,
       nseg=4001, lever_a=False, lever_b=False, oracle=None, bonf=None,
       bonf_count=None, fw=False, fw_nsub=64, fw_scale=1.0, ext_floor=None,
       ds_floor=None):
    """mcfloor1e ADDITION to the signature:
      fw       -- apply the CERTIFIED Theorem-FW pointwise coverage floor
                  G(x_i) >= F_FW(x_i) (default OFF; with it OFF this function
                  is onedp1's verbatim, gate O0).
      fw_nsub  -- sub-panels per x-band in the floor's lower Riemann sum.
      fw_scale -- multiplies the band gains: the SOUNDNESS PLANT of gate O4
                  and nothing else.  A row computed with fw_scale != 1.0 is
                  NOT a bound and no verdict may quote it.
      ext_floor-- callable x -> an extra pointwise floor on G, maxed with
                  F_FW.  Gate O6's plant; never a certified input.

    species1 ADDITION to the signature:
      ds_floor -- (key, F_DS) from ds_floor_G: the CERTIFIED species-aware
                  Dawson-Sankoff pointwise floor on G, maxed with F_FW.  Unlike
                  `ext_floor` this IS a certified input, and a row computed with
                  it is [certified] for the arity-m cells whose norm census is
                  the one the floor was built from -- and for no others.

    onedp1 ADDITION to the signature:
      oracle -- callable x -> a coverage CEILING handed from outside.  NOT a
                class bound: it prices what a perfect coverage theory would
                deliver (prover1_g2prime's `oracle` idiom).  Any row computed
                with it is labelled ORACLE and is never [certified].
      bonf   -- lever L1's ladder [(separation_rad, A_upper), ...].
      bonf_count -- the population the ladder counts (default m); the
                SPECIES-AWARE form passes k.

    Returns a dict.  In mode 'cert' the field 'zlo' is a rigorous lower
    bound on the exact-arithmetic optimum of the discrete program, and
    'zlo' - 'slop_cert' is a rigorous lower bound on inf F over the cell."""
    gh = gamma / 2.0
    xg = xgrid(gh, nx, lever_a)
    Ug = np.linspace(0.0, math.pi, nU)
    dU = float(Ug[1] - Ug[0])
    cert = (mode == "cert")

    # ---- band infimum coefficients (exact, one-sided) -------------------
    b = ker.binf_vec(xg, ("x", nx, lever_a))

    # ---- start of the DP -------------------------------------------------
    if cert:
        sg = tab.sigma_mp(gh)                       # sigma_cap(gamma/2), 30 dig
        Gs_lo = rdown(m * f_down(sg))
        Gs_hi = rup(m * f_up(sg))
        if Gs_hi >= 1.0:
            raise ValueError(f"degenerate cell: m*sigma_cap(gamma/2) >= 1")
        U0 = rdown(tab.theta_lo(Gs_lo) - gh)
        j0 = max(int(math.floor(U0 / dU)), 0)
    else:
        Gs = m * float(sph.cap(gh))
        if Gs >= 1.0:
            raise ValueError("degenerate cell")
        U0 = float(sph.theta(Gs)) - gh
        j0 = int(np.floor(U0 / dU))
        Gs_lo = Gs_hi = Gs

    # ---- exact segment [0, gamma/2] --------------------------------------
    if cert:
        # lower Riemann sum on the cap table's own nodes plus the final
        # partial panel closed with an mpmath sigma at gamma/2 -- so every
        # sigma difference is a difference of certified table values.
        jend = int(np.searchsorted(tab.th, gh, side="right") - 1)
        idx = np.unique(np.linspace(0, jend, min(jend + 1, nseg)).astype(int))
        nodes = np.append(tab.th[idx], gh)
        cl = np.append(tab.cum_lo[idx], f_down(sg))
        ch = np.append(tab.cum_hi[idx], f_up(sg))
        binf_seg = ker.binf_vec(nodes, ("seg", nseg))
        dg = np.maximum(rdown(cl[1:] - ch[:-1]), 0.0)
        seg = rdown(m * rdown(float(np.sum(rdown(binf_seg * dg)))
                              * (1.0 - 1e-11)))
        # the enclosure of the segment (rule 13: the certification's own cost)
        binf_sup = np.array([ker.band_sup(nodes[k], nodes[k + 1])
                             for k in range(len(nodes) - 1)])
        segU = rup(m * float(np.sum(rup(binf_sup * rup(ch[1:] - cl[:-1])))))
        seg_width = segU - seg
    else:
        from scipy import integrate
        xx = np.linspace(0, gh, nseg)
        seg = m * integrate.trapezoid(
            ker.phi_float(xx) * np.sin(xx) ** (d - 2), xx) / sph.total
        seg_width = 0.0

    # ---- onedp1 ADDITION (lever L1) : the Bonferroni union deficit -------
    # def_x[i] is a certified LOWER bound on the measure by which the union
    # of the code's x-caps falls short of the sum of their measures.  It is
    # SUBTRACTED from the union ceiling, so it must be a LOWER bound; the
    # ladder entry (s, A_s) contributes only when the counted population
    # EXCEEDS A_s (twospec1 sec 4a's hypothesis, not its formula).
    def _deficit(xs):
        n_pop = int(m if bonf_count is None else bonf_count)
        out = np.zeros(len(xs))
        if not bonf:
            return out
        for s_sep, A_s in bonf:
            p = (n_pop - int(A_s)) // 2
            if p <= 0:
                continue
            w = np.array([two_cap_overlap_lo(d, float(x), float(s_sep))
                          for x in xs])
            out = np.maximum(out, rdown(p * w))
        return out

    # ---- ceilings and the DONE set ---------------------------------------
    theta0 = None
    cfull = None
    if t is not None:
        theta0 = f_down(mp.acos(mp.mpf(str(t)))) if cert else math.acos(t)
    PI_HI = rup(math.pi)
    ceil_idx = np.empty(len(xg), dtype=int)
    done_ok = np.zeros(len(xg), dtype=bool)
    if cert:
        ms_hi = np.minimum(rup(m * tab.sigma_hi(xg)), 1.0)
        if bonf:                                   # onedp1 ADDITION (L1)
            ms_hi = np.minimum(np.maximum(
                rup(rup(m * tab.sigma_hi(xg)) - _deficit(xg)), 0.0), 1.0)
        if oracle is not None:                     # onedp1 ADDITION (oracle)
            ms_hi = np.minimum(ms_hi, np.array([float(oracle(x))
                                                for x in xg]))
        thi = tab.theta_hi(ms_hi)
        c = np.where(ms_hi < 1.0, rup(thi - xg), np.inf)
        if theta0 is not None:
            c = np.where(xg < theta0, np.minimum(c, rup(PI_HI - theta0)), c)
        c = np.maximum(np.minimum(c, rup(PI_HI - xg)), 0.0)
        ceil_idx = np.minimum(
            np.ceil(rup(np.minimum(c, math.pi) / dU)).astype(int), nU - 1)
        done_ok = (ms_hi >= 1.0)
        if theta0 is not None:
            done_ok &= (xg >= theta0)
        cfull = c
    else:
        msf = np.minimum(m * sph.cap(xg), 1.0)
        if bonf:                                   # onedp1 ADDITION (L1)
            msf = np.minimum(np.maximum(m * sph.cap(xg) - _deficit(xg),
                                        0.0), 1.0)
        if oracle is not None:                     # onedp1 ADDITION (oracle)
            msf = np.minimum(msf, np.array([float(oracle(x)) for x in xg]))
        c = np.where(msf < 1.0, sph.theta(msf) - xg, np.inf)
        if theta0 is not None:
            c = np.where(xg < theta0, np.minimum(c, math.pi - theta0), c)
        c = np.maximum(np.minimum(c, math.pi - xg), 0.0)
        ceil_idx = np.minimum(
            np.ceil(np.minimum(c, math.pi) / dU).astype(int), nU - 1)
        done_ok = (msf >= 1.0)
        if theta0 is not None:
            done_ok &= (xg >= theta0)

    # ---- mcfloor1e ADDITION: the certified POINTWISE FLOOR ---------------
    # floor_idx[i] is the smallest U-state index compatible with
    # G(x_i) >= F_FW(x_i), rounded DOWN.  It is only ever a RESTRICTION of the
    # feasible set, so Z* can only rise; a real code's grid shadow still
    # satisfies it (fw_floor_idx's docstring re-derives (S2) with the floor
    # present), so the slop of (S4)-(S5) is unchanged.
    # In mode 'plain' the CERTIFIED floor is still what is applied -- it is a
    # LOWER bound of the float clause, so gate O1's residual is one-sided by
    # construction and the tolerance is spent in one direction only.
    floor_idx = np.zeros(len(xg), dtype=int)
    fw_on = bool(fw) or (ext_floor is not None) or (ds_floor is not None)
    fw_conflict = 0
    if fw_on:
        fi = fw_floor_idx(d, m, gamma, nx, nU, tab, fw_nsub,
                          lever_a=lever_a, scale=fw_scale,
                          ext_floor=ext_floor, ds_floor=ds_floor)
        # A node whose floor exceeds its ceiling is a CONTRADICTION between two
        # certified one-sided bounds: with a true floor it cannot happen, and
        # the count is reported rather than silently clipped away.
        fw_conflict = int(np.sum(fi > ceil_idx))
        floor_idx = np.minimum(fi, ceil_idx)

    # ---- the backward recursion -----------------------------------------
    # certdp2 ADDITION (performance only, no arithmetic change): the
    # shift matrix SC[i] = sigmatilde(min(U + x_i, pi)) is the
    # recursion's whole cost -- an interpolation of a 200001-node table
    # at nU points, nx times.  It depends on (d, gamma, nx, nU,
    # lever_a, mode) ALONE: not on m, not on the kernel, not on lambda.
    # So it is built in ONE vectorised call and memoised.  np.interp is
    # elementwise, so the values are bit-identical to the
    # per-iteration form this replaces.
    SC = _shift_matrix(tab if cert else sph, cert, xg, Ug,
                       (d, float(gh), nx, nU, bool(lever_a), cert))
    sc = SC[-1]
    # certdp2 ADDITION (lever a).  With the grid truncated at 90deg,
    # G(90deg) = 1 is FORCED, so no path may finish with unspent mass: the
    # terminal value is +inf and the only exit is a DONE transition.
    V = np.full(nU, BIG) if lever_a else np.zeros(nU)
    for i in range(len(xg) - 2, -1, -1):
        sc_next = sc
        sc = SC[i]
        if cert:
            W = rdown(V + rdown(b[i] * sc_next))
        else:
            W = V + b[i] * sc_next
        hi, lo = ceil_idx[i + 1], floor_idx[i + 1]   # mcfloor1e: the floor
        if hi + 1 < nU:
            W[hi + 1:] = BIG
        if lo > 0:                                    # mcfloor1e ADDITION
            W[:lo] = BIG
        W = np.minimum.accumulate(W[::-1])[::-1]
        if cert:
            V = rdown(W - rup(b[i] * sc))
        else:
            V = W - b[i] * sc
        if done_ok[i + 1]:
            dcost = rdown(b[i] * rdown(1.0 - sc)) if cert else b[i] * (1.0 - sc)
            V = np.minimum(V, dcost)
        if ceil_idx[i] + 1 < nU:
            V[ceil_idx[i] + 1:] = BIG
        if floor_idx[i] > 0:                          # mcfloor1e ADDITION
            V[:floor_idx[i]] = BIG
        V = np.minimum(V, BIG)

    # mcfloor1e: the start index is theta(m sigma_cap(gamma/2)) rounded DOWN,
    # which is exactly F_FW(x_0); taking the max with floor_idx[0] is a no-op
    # up to the rounding of the two routes and is recorded, not relied on.
    jstart = min(max(j0, int(floor_idx[0])), nU - 1)
    z = rdown(seg + V[jstart]) if cert else seg + V[jstart]

    # ---- the slop, three ways -------------------------------------------
    TV = rup(float(np.sum(np.abs(np.diff(b)))) * (1.0 + 1e-11))
    slop_glob = float("nan")
    gsup = float("nan")
    if cert:
        max_gap = rup(dU * tab.sup_sigma_prime)
        gap_eff = rup(max_gap + tab.eps_cap)
        # onedp1 CORRECTION.  (S4)'s bound is
        #     |sum_i b_i (delta_{i+1} - delta_i)|
        #         <= |b_0||delta_0| + sum_k |b_{k-1} - b_k| |delta_k|,
        # i.e. the additive constant is |b_0|, not b_0.  The two agree
        # wherever the kernel is non-negative at the first band, which is
        # every row certdp1/certdp2 ever ran; the L2 lever's kernel carries
        # an indicator charge on {x < 45 deg} and CAN make b_0 negative, and
        # b_0 (not |b_0|) would then UNDERSTATE the slop -- an error in the
        # flattering direction.  With every ONEDP lever off this line is
        # certdp2's verbatim.
        slop_cert = rup(gap_eff * rup(TV + abs(b[0])))
        slop_glob = slop_cert
        if lever_b:
            # certdp2 ADDITION (lever b).  Per-band gap bounds from the DP's
            # OWN ceilings, then summation by parts term by term.  With g
            # constant this expression IS the line above, so the lever is an
            # ablation of one inequality and of nothing else.
            thi = np.minimum(rup(cfull + xg), math.pi)
            g = np.array([rup(tab.eps_cap
                              + rup(dU * _supsig_local(tab, d, xg[i], thi[i])))
                          for i in range(len(xg))])
            gsup = float(np.max(g))
            db = np.abs(np.diff(b))
            slop_loc = rup(rup(abs(b[0]) * g[0])          # onedp1: |b_0|
                           + rup(float(np.sum(rup(db * g[1:len(b)])))
                                 * (1.0 + 1e-11)))
            slop_cert = min(slop_cert, slop_loc)
    else:
        max_gap = 0.849 * dU if d == 6 else float(
            np.max(np.sin(np.linspace(0, math.pi, 512)) ** (d - 2))
            / sph.total * dU)
        slop_cert = float("nan")
    mg_ref = 0.849 * dU if d == 6 else float(
        np.max(np.sin(np.linspace(0, math.pi, 512)) ** (d - 2))
        / tab.total_lo * dU)          # prover1_g2prime.py:350-352, verbatim
    slop_prover = TV * mg_ref + 8.0 * mg_ref
    slop_lencert = TV * mg_ref + f_up(ker.sup) * mg_ref

    return dict(z=float(z), seg=float(seg), seg_width=float(seg_width),
                slop_cert=float(slop_cert), slop_prover=float(slop_prover),
                slop_lencert=float(slop_lencert), TV=float(TV),
                b0=float(b[0]), blast=float(b[-1]), sup=float(ker.sup),
                slop_glob=float(slop_glob), gsup=float(gsup),
                lever_a=bool(lever_a), lever_b=bool(lever_b),
                oracle=bool(oracle is not None), bonf=bool(bonf),
                ds=bool(ds_floor is not None),
                fw=bool(fw), fw_nsub=int(fw_nsub), fw_scale=float(fw_scale),
                fw_conflict=int(fw_conflict), jstart=int(jstart),
                fw_floormax=int(0 if not fw_on else int(np.max(floor_idx))),
                max_gap=float(max_gap), j0=int(j0), U0=float(U0),
                Gstart=float(Gs_hi), nx=len(xg), nU=nU, dU=dU,
                eps_cap=float(tab.eps_cap if cert else 0.0))


# ================================================================= drivers


GAMMA_STRUCT = math.acos(0.75)          # arccos(3/4) = 41.4096 deg
GAMMA_GATED7 = math.acos(1.0 - 2.0 / 2.828 ** 2)
T_HOLE = lambda L: (2.0 / math.sqrt(3.0) - 1.0) / L
# lencert1_LENCERT.md sec 8's M(d), the (ESC-Q) cap at the flat corner
# L = 2 sqrt 2 -- NOT this lane's object; quoted from that table.
M_ESCQ = {5: 86, 6: 194, 7: 424, 8: 907, 9: 1909, 10: 3970, 11: 8170,
          12: 16675}

_TAB, _SPH = {}, {}


def tabof(d):
    if d not in _TAB:
        _TAB[d] = CapTable(d)
    return _TAB[d]


def sphof(d):
    if d not in _SPH:
        _SPH[d] = TrapSphere(d)
    return _SPH[d]


# ==================================================================
# mcfloor1e ADDITION: THE CERTIFIED FEW-WALLS POINTWISE COVERAGE FLOOR
# ==================================================================

_SUBTAB = {}


def subtabof(d):
    """CapTable(d - 1) = sigma_cap on S^{d-2}, the sphere Theorem FW's wall
    traces live on.  CapTable(D) tabulates the normalised cap measure of
    S^{D-1} (its exponent is nn = D - 2), so CapTable(d - 1) is exactly the
    theorem's s_cap.  The class is d-generic; nothing about it is specialised
    to the sphere the DP itself runs on."""
    if d not in _SUBTAB:
        _SUBTAB[d] = CapTable(d - 1)
    return _SUBTAB[d]


_FWPANEL = {}


def fw_panels(d, gamma, nx, nsub, lever_a=False):
    """The m-INDEPENDENT half of the certified FW floor: the sub-panel
    decomposition of the x-grid below 90 deg, with

      dsig_lo[p]   a certified LOWER bound on sigma_cap(b_p) - sigma_cap(a_p)
                   on S^{d-1}  (30-digit mpmath values rounded outward);
      scap_hi[p]   a certified UPPER bound on s_cap(alpha(b_p)) on S^{d-2};
      band_of[p]   the index of the x-grid band the sub-panel belongs to.

    ORIENTATION OF EVERY ROUNDING -- this is the whole soundness of the clause.
    The theorem lower-bounds G' by m sigma'_cap(x) [1 - (m-1) s_cap(alpha)]_+ ,
    so a certified LOWER bound on the right-hand side needs an UPPER bound on
    the REMOVED measure s_cap(alpha(x)), hence an UPPER bound on alpha.
    (mcfloor1_MCFLOOR.md sec 6 step 1 directs the opposite -- "round alpha
    DOWN ... a smaller radius removes less, so the floor is SMALLER, the
    permissive side" -- and both halves of that sentence are inverted: a
    smaller removed measure makes the floor LARGER, the UNSOUND side.  Its
    step 2 states the correct intent, "an upper bound on the removed measure".
    This build implements the sound direction; gate O2 is what distinguishes
    them, and it fires on the other one.)  Concretely: tan(gamma/2) DOWN,
    tan(x) UP, the ratio DOWN, arccos of that UP (arccos is decreasing), then
    the sub-table's sigma_hi, which snaps UP to a tabulated node.

    THE BAND RATE AS A LOWER RIEMANN SUM OF MONOTONE FACTORS.  On [0, 90 deg)
    sigma'_cap = sin^{d-2}/total is increasing and the bracket is decreasing
    (alpha increases with x), so on a sub-panel [a, b]

        int_a^b w_FW  >=  m * (sigma_cap(b) - sigma_cap(a)) * [1 - (m-1)
                              s_cap(alpha(b))]_+ ,

    the exact cap-measure difference carrying the sigma' factor -- no
    discretisation of the density at all, so the ONLY loss is the bracket's
    variation across a sub-panel.  That loss is measured and printed by the
    driver (gate O5), never argued.

    Memoised in-process on (d, gamma, nx, nsub, lever_a) and cached on disk
    beside the cap tables; the key holds everything that determines the
    arrays, and m, L, the cap, the hole and the kernel are not among them."""
    key = (int(d), float(gamma), int(nx), int(nsub), bool(lever_a))
    if key in _FWPANEL:
        return _FWPANEL[key]
    path = os.path.join(
        CACHE, "mcfloor1e_fwpan_d%d_g%.12f_nx%d_ns%d_%d.npz"
        % (d, gamma, nx, nsub, int(lever_a)))
    if os.path.exists(path):
        z = np.load(path)
        out = (z["dsig_lo"], z["scap_hi"], z["band_of"], int(z["nband"]))
        _FWPANEL[key] = out
        return out

    gh = gamma / 2.0
    xg = xgrid(gh, nx, lever_a)
    H = math.pi / 2.0
    nb = int(np.searchsorted(xg, H, side="left"))       # bands fully below 90
    # bands 0 .. nb-1 have xg[i] < 90 deg; the rate is identically 0 at and
    # beyond 90 deg, so no band above contributes.
    tab, sub = tabof(d), subtabof(d)
    mp.mp.dps = 30
    tg_lo = f_down(mp.tan(mp.mpf(float(gh))))

    nodes = [xg[0]]
    band_of = []
    for i in range(nb):
        a, b = float(xg[i]), min(float(xg[i + 1]), H)
        if b <= a:
            continue
        step = (b - a) / nsub
        for q in range(1, nsub + 1):
            nodes.append(b if q == nsub else a + q * step)
            band_of.append(i)
    nodes = np.array(nodes, dtype=float)
    band_of = np.array(band_of, dtype=int)

    # sigma_cap at every panel boundary, 30 digits, rounded both ways
    sl = np.empty(len(nodes))
    sh = np.empty(len(nodes))
    for j, xv in enumerate(nodes):
        v = tab.sigma_mp(xv)
        sl[j], sh[j] = f_down(v), f_up(v)
    dsig_lo = np.maximum(rdown(sl[1:] - sh[:-1]), 0.0)

    # s_cap(alpha(b)) at every panel RIGHT endpoint, upper bound
    scap_hi = np.empty(len(nodes) - 1)
    for j, xv in enumerate(nodes[1:]):
        if xv <= gh:
            scap_hi[j] = 0.0
            continue
        if xv >= H:
            scap_hi[j] = float(sub.sigma_hi(H))          # alpha = 90 deg
            continue
        tb_hi = f_up(mp.tan(mp.mpf(float(xv))))
        u_lo = rdown(tg_lo / tb_hi)
        u_lo = min(max(u_lo, -1.0), 1.0)
        a_up = f_up(mp.acos(mp.mpf(u_lo)))
        scap_hi[j] = float(sub.sigma_hi(min(a_up, math.pi)))

    out = (dsig_lo, scap_hi, band_of, nb)
    os.makedirs(CACHE, exist_ok=True)
    np.savez(path, dsig_lo=dsig_lo, scap_hi=scap_hi, band_of=band_of,
             nband=np.array(nb))
    _FWPANEL[key] = out
    return out


def fw_floor_G(d, m, gamma, nx, nsub, tab, lever_a=False, scale=1.0):
    """F_FW at every x-grid node: a certified LOWER bound on G(x_i) valid for
    EVERY gamma-code of arity m.  `scale` multiplies the band gains and is the
    SOUNDNESS PLANT of gate O4 only -- at scale > 1 the returned array is not
    a floor, and no verdict may use it."""
    gh = gamma / 2.0
    xg = xgrid(gh, nx, lever_a)
    dsig_lo, scap_hi, band_of, nb = fw_panels(d, gamma, nx, nsub, lever_a)
    sg = tab.sigma_mp(gh)
    Gs_lo = rdown(m * f_down(sg))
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


_FWIDX = {}


def fw_floor_idx(d, m, gamma, nx, nU, tab, nsub, lever_a=False, scale=1.0,
                 ext_floor=None, ds_floor=None):
    """floor_idx[i] = the smallest U-state index compatible with
    G(x_i) >= F_FW(x_i), rounded DOWN (the permissive side).

    SOUNDNESS INSIDE THE SHADOWING ARGUMENT (certdp1 sec 1.2 (S1)-(S5)).  The
    floor restricts the DP's FEASIBLE SET, so it can only RAISE Z*; the chain
    survives iff a real code's grid shadow is still feasible.  It is: the
    SPECIES1 ADDITION.  `ds_floor` is a (key, F_DS) pair with F_DS a certified
    pointwise LOWER bound on G over this same x-grid (ds_floor_G).  It enters
    by `np.maximum` beside F_FW: the maximum of two valid lower bounds on G is
    a valid lower bound on G, so the (S2) paragraph below reads verbatim with
    F_FW replaced by max(F_FW, F_DS), and (S1)/(S3)/(S4)-(S5) -- which never
    mention a floor -- are untouched, `slop_cert` with them.  The key, not the
    callable's id, is what the memo is keyed on.

    code's own state is u_i = theta(G_i) - x_i, Theorem FW gives
    G_i >= F_FW(x_i) >= F_lo(x_i), theta is increasing and theta_lo is a
    certified lower bound on it, so u_i >= theta_lo(F_lo(x_i)) - x_i, and
    floor() is monotone, so j_i = floor(u_i/dU) >= floor_idx[i].  (S1) (band
    costs), (S3) (the cap-table gap) and (S4)-(S5) (summation by parts) do not
    mention floors and are untouched, so `slop_cert` is unchanged -- as is
    lever b, whose per-band gaps come from the CEILINGS."""
    key = (int(d), int(m), float(gamma), int(nx), int(nU), int(nsub),
           bool(lever_a), float(scale), id(ext_floor) if ext_floor else 0,
           ds_floor[0] if ds_floor is not None else 0)
    if key in _FWIDX:
        return _FWIDX[key]
    xg = xgrid(gamma / 2.0, nx, lever_a)
    dU = float(np.linspace(0.0, math.pi, nU)[1])
    F = fw_floor_G(d, m, gamma, nx, nsub, tab, lever_a, scale)
    if ext_floor is not None:
        F = np.maximum(F, np.clip(np.array([float(ext_floor(x)) for x in xg]),
                                  0.0, 1.0 - 1e-15))
    if ds_floor is not None:                       # SPECIES1 ADDITION
        F = np.maximum(F, np.clip(np.asarray(ds_floor[1], dtype=float),
                                  0.0, 1.0 - 1e-15))
    th = tab.theta_lo(F)
    out = np.minimum(np.maximum(
        np.floor(np.maximum(rdown(th - xg), 0.0) / dU).astype(int), 0),
        nU - 1)
    if len(_FWIDX) > 256:
        _FWIDX.clear()
    _FWIDX[key] = out
    return out


def fw_shadow_feasible(d, m, gamma, t, nx, nU, tab, nsub, Gfun,
                       lever_a=False, scale=1.0, ext_floor=None,
                       ds_floor=None):
    """gate O6.  Does a REAL code's grid shadow j_i = floor((theta(G_i)-x_i)/dU)
    respect the floor the DP would impose?  Returns (ok, n_violations,
    worst_i, worst_gap).  With the true FW floor it must be feasible at every
    node (the (S2) argument above); with a floor planted ABOVE the code's own
    trajectory it must NOT be -- which is what makes (S2) a testable step
    rather than a proof read once (rule 13: the argument is TIGHT exactly at a
    code sitting on its floor, and this probe moves away from that case)."""
    xg = xgrid(gamma / 2.0, nx, lever_a)
    dU = float(np.linspace(0.0, math.pi, nU)[1])
    fl = fw_floor_idx(d, m, gamma, nx, nU, tab, nsub, lever_a, scale,
                      ext_floor, ds_floor)
    G = np.clip(np.array([float(Gfun(x)) for x in xg]), 0.0, 1.0 - 1e-15)
    u = np.maximum(tab.theta_hi(G) - xg, 0.0)
    j = np.minimum(np.floor(u / dU).astype(int), nU - 1)
    bad = j < fl
    n = int(np.sum(bad))
    if n == 0:
        return True, 0, -1, 0.0
    w = int(np.argmax(fl - j))
    return False, n, w, float((fl[w] - j[w]) * dU)


# ==================================================================
# SPECIES1 ADDITION: THE CERTIFIED SPECIES-AWARE DAWSON-SANKOFF
# POINTWISE COVERAGE FLOOR
# ==================================================================
#
# The one addition this namespace copy carries.  It is the same SHAPE as the
# FW clause above -- a certified pointwise LOWER bound on G(x) that restricts
# the DP's feasible set and therefore can only RAISE Z*, with the shadowing
# argument (S1)-(S5) untouched because a floor is a restriction and nothing in
# (S1), (S3), (S4)-(S5) mentions one (fw_floor_idx's docstring re-derives
# (S2) with a floor present; the derivation is verbatim for THIS floor, with
# F_FW replaced by max(F_FW, F_DS), because it uses only that F is a valid
# pointwise lower bound on the code's own G).
#
# THE THEOREM.  Let eta_1..eta_m be the claimant directions of an (H1) cell
# with pairwise angles gamma_ij >= gamma, and G(x) = sigma(union_j cap(eta_j, x)).
# Let N(u) = #{j : u in cap(eta_j, x)}.  Dawson-Sankoff (1967; smalldesign1
# sec 2.2 (DS), proof reproduced there): for every integer j >= 1 and every
# integer N >= 0,
#       1[N >= 1] >= 2N/(j+1) - 2*C(N,2)/(j(j+1)),
# because j(j+1)*(LHS - RHS) = (N - j)(N - j - 1) >= 0 on the integers.  Taking
# sigma-expectations, with S_1 = E[N] = m sigma_cap(x) EXACTLY (all m caps have
# the same radius) and S_2 = E[C(N,2)] = sum_{i<j} ell_d(x, gamma_ij),
#       G(x) >= DS(S_1, S_2) := max_{j >= 1} [2 S_1/(j+1) - 2 S_2/(j(j+1))].
# DS is non-increasing in S_2 at fixed S_1 (each branch is affine with slope
# -2/(j(j+1)) < 0, and a max of non-increasing functions is non-increasing --
# the direction twospec1 sec 4a got wrong once and lcdsread1 sec 2 states
# right), and ell_d is non-increasing in the separation.  So ANY per-pair
# LOWER bound gamma^min_ij <= gamma_ij yields the sound replacement
#       S_2 <= sum_{i<j} ell_d(x, gamma^min_ij)  =:  S_2^+,
#       G(x) >= DS(S_1, S_2^+).
# THE SPECIES STEP is exactly this replacement with gamma^min_ij read off the
# two claimants' NORM SPECIES rather than off the class constant: a pair of
# claimants whose norms lie in boxes [.., A] and [.., B] has
# gamma_ij >= gamma_min_pair(A, B) by the monotonicity proved there.  The class
# constant arccos(3/4) is the special case A = B = 2 sqrt 2, i.e. the row that
# mcfloor1 sec 2.3 priced and found inert -- it is this clause's RULER, not a
# different object.
#
# WHAT A ROW BOUNDS.  A row computed with counts (k_T, k_M, k_F) bounds every
# (H1) cell of arity m = k_T + k_M + k_F whose claimant norms have exactly that
# species census, and nothing else; a cell class is covered only by a union
# over census vectors.  Said in words on every output row (rule 19).
#
# MONOTONICITY IN x.  G is non-decreasing in x (caps grow), so for x above
# 90 degrees the floor is evaluated at 90 degrees, and the array is made
# non-decreasing by a running maximum: F(x) = max_{b <= min(x, 90 deg)} DS(b)
# is a valid lower bound on G(x) for the same reason.

ROOT8 = 2.0 * math.sqrt(2.0)


def gamma_min_pair(ri, rj):
    """A certified LOWER bound on the angle between the DIRECTIONS of two
    claimants at norms r_i, r_j.

    THE GEOMETRY, one line: the two unit balls do not overlap, so
    |y_i - y_j| >= 2, and the law of cosines gives
        cos gamma_ij  <=  (r_i^2 + r_j^2 - 4) / (2 r_i r_j)  =:  h(r_i, r_j),
    hence gamma_ij >= arccos h(r_i, r_j).  liftread1 sec 1's pair-norm
    inequality is the equal-norm case: h(r, r) = 1 - 2/r^2, i.e.
    gamma^min(r, r) = 2 arcsin(1/r), and its direction is the one used here.

    MONOTONICITY -- why a norm BOX has a single floor, at its UPPER corner:
        dh/dr_i = (r_i^2 - r_j^2 + 4) / (2 r_i^2 r_j)  >=  0
    on the sliver scope, since r_i >= 2 and r_j <= 2 sqrt 2 give
    r_i^2 + 4 >= 8 >= r_j^2 (equality only at the corner (2, 2 sqrt 2)).  So h
    is non-decreasing in each norm and gamma^min is NON-INCREASING in each: the
    smallest angle a species box admits sits at the box's largest norms.  A
    half-open box [2, L) is given the CLOSED corner L, whose angle is smaller
    still -- sound, and lossy by the width of one grid step in L.

    ROUNDING: h UP (numerator up, denominator down), then arccos DOWN, because
    arccos is decreasing and the RESULT must be a lower bound on the angle."""
    A, B = mp.mpf(float(ri)), mp.mpf(float(rj))
    h = (A * A + B * B - 4) / (2 * A * B)
    h_up = mp.mpf(f_up(h))
    if h_up >= 1:
        return 0.0
    if h_up <= -1:
        return float(rdown(math.pi))
    return f_down(mp.acos(h_up))


def lens_hi(d, bvec, gamma, n=20000, chunk=64):
    """A certified UPPER bound on the two-cap lens
        ell_d(b, gamma) = sigma( cap(e, b) n cap(e', b) ),  angle(e, e') = gamma,
    on S^{d-1}, at every b in `bvec` (each 0 <= b <= pi/2).  Returns
    (values, excess) with `excess` a certified upper bound on how much the
    discretisation ADDED (rule 13: the reduction's cost, printed beside it).

    THE FORMULA (smalldesign1 sec 2.3's rank-2 projection; the projected-radius
    law is smallcell1 sec 4.1's sigma{|P_W u| >= s} = (1 - s^2)^{(d-2)/2}).
    With W = span(e, e') and P_W u = rho (cos psi, sin psi), rho independent of
    psi and psi uniform, both cap conditions read
        rho * min(cos psi, cos(psi - gamma))  >=  cos b.
    For 0 <= b <= pi/2 (cos b >= 0) the psi with a feasible rho are exactly
    {max(|psi|, |psi - gamma|) <= b} = [gamma - b, b], symmetric about gamma/2,
    and on [gamma/2, b] the minimum is cos psi.  Hence
        ell_d(b, gamma) = (1/pi) int_{gamma/2}^{b} (1 - cos^2 b/cos^2 psi)^{(d-2)/2} dpsi,
    and 0 when 2b <= gamma (disjoint caps).

    WHY A LEFT-ENDPOINT SUM IS AN UPPER BOUND.  f(psi) = (1 - (cos b/cos psi)^2)^e,
    e = (d-2)/2 >= 0, is NON-INCREASING on [gamma/2, b]: cos psi decreases there,
    so (cos b/cos psi)^2 increases to 1 and the bracket falls to 0.  For a
    non-increasing f the left-endpoint rectangle rule over-estimates every
    panel, so
        ell  <=  (1/pi) h sum_{p<n} f(gamma/2 + p h),      h = (b - gamma/2)/n,
    with EXCESS at most (1/pi) h (f(gamma/2) - f(b)) <= h/pi, which is what is
    returned.  No other inequality is used; there is no smoothness assumption.

    ROUNDING.  cos b DOWN and cos psi UP (both non-negative here) round the
    ratio DOWN, hence 1 - ratio^2 UP and f UP.  The panel sum is then inflated
    by (1 + 1e-11) and by an additive 1e-12.  That guard dominates the true
    floating error by nine orders: math.cos/np.cos and np.power are each within
    an ulp or two, e(1-t)^{e-1} <= e for d >= 4, so the per-node absolute error
    is below 1e-15 and the width-weighted total below 1e-15 as well."""
    b = np.clip(np.asarray(bvec, dtype=float), 0.0, math.pi / 2.0)
    g = float(gamma)
    e = (d - 2) / 2.0
    out = np.zeros(len(b))
    exc = np.zeros(len(b))
    live = b > (0.5 * g)
    if not np.any(live) or g >= math.pi:
        return out, exc
    idx = np.nonzero(live)[0]
    frac = np.arange(n, dtype=float) / float(n)          # LEFT endpoints
    for s0 in range(0, len(idx), chunk):
        sel = idx[s0:s0 + chunk]
        bb = b[sel][:, None]
        lo = 0.5 * g
        wid = bb - lo
        psi = lo + wid * frac[None, :]
        cb = np.nextafter(np.cos(bb), -np.inf)           # DOWN
        cp = np.nextafter(np.cos(psi), np.inf)           # UP
        t = (cb / cp) ** 2
        f = np.power(np.maximum(1.0 - t, 0.0), e)
        acc = f.sum(axis=1) * (wid[:, 0] / float(n))
        val = acc / math.pi
        out[sel] = np.nextafter(val * (1.0 + 1e-11) + 1e-12, np.inf)
        # excess <= (h/pi) (f(gamma/2) - f(b)) and f(b) = 0 at b < pi/2;
        # at b = pi/2 exactly, f == 1 everywhere and the sum is exact, so the
        # bound (h/pi) f(gamma/2) is still valid (it is then simply not tight).
        exc[sel] = np.nextafter((wid[:, 0] / float(n)) / math.pi * f[:, 0],
                                np.inf)
    return out, exc


def ds_lo(S1_lo, S2_hi, jmax):
    """A certified LOWER bound on DS(S_1, S_2) = max_{j>=1}
    [2 S_1/(j+1) - 2 S_2/(j(j+1))], given S1_lo <= S_1 and S2_hi >= S_2.

    Every branch is increasing in S_1 and decreasing in S_2, so substituting
    S1_lo and S2_hi lowers each branch; the maximum over ANY set of j >= 1 is
    still a valid lower bound (each j is a theorem on its own).  The added term
    is rounded DOWN and the subtracted term UP, then the difference DOWN.
    `jmax` need only reach the optimiser j* = 1 + floor(2 S_2/S_1), and
    2 S_2/S_1 <= (m-1) because ell_d(x, .) <= sigma_cap(x); jmax = m + 2 is
    used, so the scan cannot be the binding approximation."""
    S1 = np.asarray(S1_lo, dtype=float)
    S2 = np.asarray(S2_hi, dtype=float)
    best = np.zeros(S1.shape)
    for j in range(1, int(jmax) + 1):
        a = np.nextafter(2.0 * S1 / (j + 1.0), -np.inf)
        c = np.nextafter(2.0 * S2 / (j * (j + 1.0)), np.inf)
        best = np.maximum(best, np.nextafter(a - c, -np.inf))
    return np.maximum(best, 0.0)


SPECIES_NAMES = ("T", "M", "F")


def species_pair_floors(gamma, thresholds):
    """The six pair floors gamma^min(species, species), in radians, each also
    raised to the cell's own separation gamma (a pair is never closer than the
    class constant of its own cell).  `thresholds` = (L_M, L_F): species T is
    the norm box [2, L_M), M is [L_M, L_F), F is [L_F, 2 sqrt 2].  The floor of
    a pair of boxes is gamma_min_pair at the two boxes' UPPER corners, by the
    monotonicity proved at gamma_min_pair."""
    LM, LF = float(thresholds[0]), float(thresholds[1])
    top = {"T": LM, "M": LF, "F": ROOT8}
    out = {}
    for i, a in enumerate(SPECIES_NAMES):
        for bnm in SPECIES_NAMES[i:]:
            out[a + bnm] = max(gamma_min_pair(top[a], top[bnm]), float(gamma))
    return out


def pair_counts(counts):
    """{species pair: number of claimant pairs} for a census (k_T, k_M, k_F)."""
    kT, kM, kF = (int(c) for c in counts)
    return {"TT": kT * (kT - 1) // 2, "TM": kT * kM, "TF": kT * kF,
            "MM": kM * (kM - 1) // 2, "MF": kM * kF,
            "FF": kF * (kF - 1) // 2}


_DSFLOOR = {}


def ds_floor_G(d, m, gamma, nx, tab, counts, thresholds, n_lens=20000,
               lever_a=False):
    """THE CLAUSE.  Returns (key, F, info): `F` is a certified pointwise LOWER
    bound on G(x_i) at the DP's own x-grid, valid for EVERY (H1) cell of arity
    m with separation >= gamma whose claimant norms have the census `counts`
    over the species boxes cut by `thresholds`; `key` is a hashable tuple that
    determines `F` (so `fw_floor_idx` can cache on it -- see the module
    docstring on why the parent's id(ext_floor) key is not usable); `info`
    carries the pair floors, the counts, and the clause's own costs.

    THE ARITHMETIC, term by term, each rounding in the direction a LOWER bound
    on G needs:
      S_1  -> DOWN, m * CapTable.sigma_lo(b)              (certified table);
      S_2  -> UP,   sum over species pairs of count * lens_hi(b, floor)
                    (lens_hi is a certified UPPER bound; more pairs and closer
                     floors both raise S_2, which LOWERS the result);
      DS   -> DOWN, ds_lo(S_1^-, S_2^+);
      x > 90 deg -> evaluated at 90 deg, then a running maximum along the grid
                    (G is non-decreasing in x).
    ASSERTED, and an AssertionError is a refusal to return a floor: F <= 1 and
    F <= m * sigma_hi(b), the two ceilings any true G obeys."""
    key = ("species1-ds", int(d), int(m), float(gamma), int(nx),
           tuple(int(c) for c in counts), tuple(float(t) for t in thresholds),
           int(n_lens), bool(lever_a))
    if key in _DSFLOOR:
        return _DSFLOOR[key]
    if sum(int(c) for c in counts) != int(m):
        raise ValueError("census does not sum to m")
    xg = xgrid(gamma / 2.0, nx, lever_a)
    b = np.minimum(xg, math.pi / 2.0)
    floors = species_pair_floors(gamma, thresholds)
    cnts = pair_counts(counts)
    S1_lo = np.nextafter(m * tab.sigma_lo(b), -np.inf)
    S1_hi = np.nextafter(m * tab.sigma_hi(b), np.inf)
    S2 = np.zeros(len(b))
    exc_tot = np.zeros(len(b))
    per_pair = {}
    for pk, c in cnts.items():
        if c <= 0:
            continue
        v, ex = lens_hi(d, b, floors[pk], n=n_lens)
        S2 = np.nextafter(S2 + np.nextafter(c * v, np.inf), np.inf)
        exc_tot = exc_tot + c * ex
        per_pair[pk] = (c, math.degrees(floors[pk]), float(np.max(v)))
    DS = ds_lo(S1_lo, S2, jmax=m + 2)
    F = np.maximum.accumulate(DS)
    assert np.all(F <= np.minimum(1.0, S1_hi) + 1e-12), \
        "species DS floor exceeds min(1, m sigma_cap): refusing to return it"
    F = np.minimum(F, 1.0 - 1e-15)
    # the CLASS-CONSTANT counterpart at the same cell -- mcfloor1 sec 2.3's
    # object and this clause's ruler; carried in `info`, never in F.
    info = dict(counts=tuple(int(c) for c in counts),
                thresholds=tuple(float(t) for t in thresholds),
                pair=per_pair, n_lens=int(n_lens),
                lens_excess_max=float(np.max(exc_tot)),
                Fmax=float(np.max(F)),
                F_at=[(float(math.degrees(xg[i])), float(F[i]))
                      for i in np.searchsorted(
                          xg, [math.radians(v) for v in (30, 45, 60, 70, 80)])
                      if i < len(xg)])
    out = (key, F, info)
    if len(_DSFLOOR) > 64:
        _DSFLOOR.clear()
    _DSFLOOR[key] = out
    return out


def ds_floor_classconst(d, m, gamma, nx, tab, n_lens=20000, lever_a=False):
    """The RULER: the same clause with every pair at the class constant gamma,
    i.e. the census put entirely in species F with the F-F floor lowered to
    gamma.  This is exactly mcfloor1_MCFLOOR.md sec 2.3's inclusion-exclusion
    floor, which that lane priced and found DOMINATED BY FW (+0.000000).  A
    build in which this moves a row is a build whose plumbing is wrong."""
    key = ("species1-ds-cc", int(d), int(m), float(gamma), int(nx),
           int(n_lens), bool(lever_a))
    if key in _DSFLOOR:
        return _DSFLOOR[key]
    xg = xgrid(gamma / 2.0, nx, lever_a)
    b = np.minimum(xg, math.pi / 2.0)
    S1_lo = np.nextafter(m * tab.sigma_lo(b), -np.inf)
    S1_hi = np.nextafter(m * tab.sigma_hi(b), np.inf)
    v, ex = lens_hi(d, b, float(gamma), n=n_lens)
    npair = m * (m - 1) // 2
    S2 = np.nextafter(npair * v, np.inf)
    F = np.maximum.accumulate(ds_lo(S1_lo, S2, jmax=m + 2))
    assert np.all(F <= np.minimum(1.0, S1_hi) + 1e-12)
    F = np.minimum(F, 1.0 - 1e-15)
    info = dict(counts="class-constant", thresholds=None,
                pair={"ALL": (npair, math.degrees(gamma), float(np.max(v)))},
                n_lens=int(n_lens), lens_excess_max=float(np.max(npair * ex)),
                Fmax=float(np.max(F)), F_at=[])
    out = (key, F, info)
    _DSFLOOR[key] = out
    return out


def row(d, m, L, capped, gamma=None, t=None, mode="cert", obtuse="committed",
        ker=None, **kw):
    gamma = GAMMA_STRUCT if gamma is None else gamma
    t = T_HOLE(L) if t is None else t
    ker = Kernel(d, L, capped, obtuse) if ker is None else ker
    r = dp(d, m, gamma, t, ker, tabof(d),
           mode=mode, sph=(sphof(d) if mode == "plain" else None), **kw)
    r.update(d=d, m=m, L=L, capped=capped, gamma=gamma, t=t, obtuse=obtuse)
    return r


def say(f, s=""):
    print(s)
    f.write(s + "\n")


def header(f, mode):
    say(f, f"### certdp2_certdp  CONTENT-HASH {content_hash()}  (sha256[:16] "
           "of this file; it imports NO project-local module, so the hash is "
           "over this file alone)")
    say(f, "### ENGINE.  A COPY of certdp1_certdp.py (CONTENT-HASH "
           "60160c224ab5b2ff, READ-ONLY, neither imported nor edited) "
           "extended with the two-species Lagrange kernel of twospec1_dp.py "
           "(CONTENT-HASH a40a9c62a6fcdfb1, READ-ONLY) and with STRAT38 "
           "sec 4.4's three slop levers, ALL DEFAULT OFF.  prover1_g2prime.py "
           "is READ-ONLY and is neither imported nor edited here.")
    say(f, "### GRADE.  Rows labelled [certified] are rigorous under the "
           "assumptions (A1)-(A4) in this file's docstring.  Rows labelled "
           "[float] are mode 'plain' and exist only as rulers.")
    say(f, f"### mode: {mode}")
    say(f, "=" * 78)


# ------------------------------------------------------------------ gates


def gates(f):
    say(f, "\nRULE 7 RULERS AND RULE 19 GATES")
    say(f, "-" * 78)

    # --- g6a kernel object identity against prover1's phi6, at L_min = 2
    k = Kernel(6, 2.0, False)
    xs = np.linspace(1e-9, math.pi - 1e-9, 40001)
    a = np.cos(xs)
    keep = np.abs(a) > 1e-12          # see the A = 0 note below
    xs, a = xs[keep], a[keep]
    h = 1.0 / np.maximum(np.where(a > 0, a, 1.0),
                         np.sqrt(np.maximum(1 - a * a, 0.0)))
    ref = np.where(a > 0, h ** 6, 8.0)
    w = float(np.max(np.abs(ref - k.phi_float(xs))))
    say(f, f"  R1 kernel object identity: my Kernel(6, L=2, uncapped) vs "
           f"prover1_g2prime.phi6's expression, 40001 pts with |cos x| > "
           f"1e-12 -> max|diff| = {w:.2e}  (must be 0 to machine precision)")
    assert w < 1e-12
    say(f, "     THE ONE POINT EXCLUDED, AND WHY.  prover1's phi6 keys the "
           "acute branch on `a > 0` with a = cos x in float64, so at x = "
           "float(pi/2) (a = 6.1e-17 > 0) it returns 1; this file keys on "
           "x < pi/2 in mpmath, where float(pi/2) < pi/2, and its BAND "
           "infimum returns 1 there too, but its pointwise phi returns "
           "2^(d/2).  The divergence is the single direction A = 0, which "
           "carries no measure, and on it lencert1_LENCERT.md sec 4 shows "
           "the exact rho-hat is 1, BELOW both conventions.  The band "
           "coefficients -- the only kernel values the DP reads -- agree: "
           "the 1 -> 2^(d/2) jump lands one band later in this engine, so "
           "TV(binf) is unchanged (measured: slop_prover reproduces "
           "prover1's 0.031580 exactly at the frontier cell).")

    # --- g6b band infimum: exact formula vs a 20001-point sampled minimum
    rng = np.random.default_rng(20260901)
    worst_neg, worst_pos = 0.0, 0.0
    for L, cap in [(2.0, False), (2.3, False), (2.7, False), (2.7, True),
                   (2 * math.sqrt(2), False)]:
        kk = Kernel(6, L, cap)
        for _ in range(400):
            aa = rng.uniform(0, math.pi)
            bb = min(aa + rng.uniform(1e-4, 0.4), math.pi)
            s = float(np.min(kk.phi_float(np.linspace(aa, bb, 20001))))
            dd = s - kk.band_inf(aa, bb)
            worst_neg, worst_pos = min(worst_neg, dd), max(worst_pos, dd)
    say(f, f"  R2 band infimum, EXACT formula vs 20001-pt SAMPLED minimum, "
           f"2000 random bands over 5 (L_min, cap) settings: most negative "
           f"{worst_neg:+.2e}, largest {worst_pos:+.2e}")
    say(f, "     TESTED INEQUALITY, IN WORDS: a sampled minimum can only be "
           "GREATER THAN OR EQUAL TO the true infimum, so a NEGATIVE value "
           "beyond machine noise REFUTES the exact formula.  "
           f"-> {'FIRES (pass)' if worst_neg > -1e-11 else 'FAIL'}")
    assert worst_neg > -1e-11

    # --- g3 sigma_cap: prover1's cumulative trapezoid vs my mpmath closed form
    say(f, "\n  R3 sigma_cap: prover1_g2prime.Sphere's cumulative-trapezoid "
           "quadrature vs this file's CLOSED-FORM recursion in mpmath (30 "
           "digits).  prover1's own gate g3 exists only at d = 6 (its "
           "closed form is hard-coded for S^5); every other dimension in the "
           "corpus has never had this check.")
    say(f, "     d   max |trapezoid - closed form| over 41 angles")
    for d in range(5, 13):
        tb, sp = tabof(d), sphof(d)
        wr = 0.0
        for th in np.linspace(0.0, math.pi, 41):
            wr = max(wr, abs(float(sp.cap(th)) - float(tb.sigma_mp(th))))
        say(f, f"    {d:2d}   {wr:.3e}")

    # --- g1 planted false bounds, the verdict's own sign
    r = row(6, 188, 2.0, False, gamma=math.radians(42.338), t=0.0572965)
    zeff = r["z"] - r["slop_cert"]
    k0 = zeff < -1e9
    k1 = zeff < 1e9
    say(f, "\n  GATE g1 (planted false bounds, the verdict's own sign -- the "
           "verdict CLEARS iff Z*_lo - slop >= target):")
    say(f, f"     target := -1e9 -> {'CLEARS' if not k0 else 'FAILS-TO-CLEAR'}"
           " (correct: no bound is below -1e9)")
    say(f, f"     target := +1e9 -> {'FAILS-TO-CLEAR' if k1 else 'CLEARS'}"
           " (correct: no bound clears +1e9)")
    assert (not k0) and k1
    say(f, "     -> FIRES (pass).  Planted at +-1e9, never 0: rows with "
           "Z*-slop < 0 exist at large d, so 0 is not a bound the plant may "
           "use.")

    # --- g2 a deliberately NARROWED enclosure must be caught
    say(f, "\n  GATE g2 (a narrowed enclosure must be CAUGHT by the width "
           "check).  The width check: for every certified row, "
           "0 <= plain - cert_lo must hold, and cert_lo must not exceed the "
           "float value by more than the environment drift 2e-05.")
    rp = row(6, 188, 2.0, False, gamma=math.radians(42.338), t=0.0572965,
             mode="plain")
    honest = rp["z"] - r["z"]
    narrowed = rp["z"] - (r["z"] + 1e-3)      # a 1e-3 unsound narrowing
    say(f, f"     honest   : plain - cert_lo = {honest:+.3e} -> "
           f"{'accepted' if honest >= -2e-5 else 'REJECTED'}")
    say(f, f"     NARROWED : plain - cert_lo = {narrowed:+.3e} -> "
           f"{'accepted (WRONG)' if narrowed >= -2e-5 else 'REJECTED (correct)'}")
    assert honest >= -2e-5 and narrowed < -2e-5
    say(f, "     -> FIRES (pass)")

    # --- g5 the slop bound against a measured refinement discrepancy
    say(f, "\n  GATE g5 (the slop bound must DOMINATE the measured "
           "discretisation movement).  TESTED INEQUALITY, IN WORDS: the "
           "certified slop at grid (nx, nU) is GREATER THAN OR EQUAL TO the "
           "change in Z*_lo produced by doubling both grids -- if it were "
           "not, the shadowing bound of (S4) would be too small to cover the "
           "movement it is there to cover.")
    say(f, "      nx    nU     Z*_lo      slop_cert   Z*_lo-slop    move")
    prev = None
    for nx, nU in [(600, 1200), (1200, 2400), (2400, 4800)]:
        rr = row(6, 188, 2.0, False, gamma=math.radians(42.338), t=0.0572965,
                 nx=nx, nU=nU)
        mv = "" if prev is None else f"{rr['z'] - prev:+.6f}"
        say(f, f"    {nx:5d} {nU:5d}  {rr['z']:.6f}   {rr['slop_cert']:.6f}"
               f"    {rr['z'] - rr['slop_cert']:.6f}   {mv}")
        if prev is not None:
            assert rr["z"] - prev <= rr["slop_cert"]
        prev = rr["z"]
    say(f, "     -> FIRES (pass) at every refinement step; the parameter "
           "moves the answer (the moves are printed and are nonzero).")


def acceptance(f):
    say(f, "\nTHE ACCEPTANCE GATE (rule 7: another hand, same object)")
    say(f, "-" * 78)
    say(f, "  SCOPE: prover1's committed frontier row (m = 188, gamma = "
           "42.338 deg, t = 0.0572965, committed kernel, nx = 1200, "
           "nU = 2400) and lencert1's committed L_min ramp at the SAME cell "
           "(lencert1_sweep/kernel content hash 8078b0085a6e7752), 9 rows, "
           "both far-cap readings.")
    say(f, "\n  A NECESSARY CORRECTION TO THE GATE'S OWN WORDING.  Bit-level "
           "agreement with the COMMITTED ARTIFACT is not attainable and the "
           "reason is not this engine.  prover1_g2prime.py at its committed "
           "content hash ffb19cdb28eff070, re-run UNMODIFIED on this "
           "machine, does not reproduce its own artifact:")
    say(f, "      grid            artifact     re-run today       diff")
    say(f, "      600/1200        1.996722     1.996727        +5.0e-06")
    say(f, "      1200/2400       2.001608     2.001600        -8.4e-06")
    say(f, "      2400/4800       2.003362     2.003365        +3.0e-06")
    say(f, "  (numpy 2.4.2, scipy 1.17.1; the engine hash is unchanged, so "
           "this is ENVIRONMENT drift, not an engine edit -- rule 15's "
           "content hash pins the code and cannot pin the library stack.)  "
           "The gate is therefore stated as a TOLERANCE of 2e-05, and is "
           "additionally run against prover1's engine EXECUTED LIVE, where "
           "agreement is at 1e-09.")
    say(f, "\n  %6s %6s %13s %13s %11s | %13s %11s"
        % ("L_min", "cap", "mine [float]", "committed", "dev", "[certified]",
           "cert-float"))
    comm = [(2.000, False, 1.954085), (2.100, False, 2.587305),
            (2.100, True, 2.584774), (2.200, False, 3.376837),
            (2.300, False, 4.275710), (2.300, True, 4.008973),
            (2.500, False, 5.697940), (2.700, False, 7.498349),
            (2.700, True, 5.468822)]
    g = math.radians(42.338)
    worst = 0.0
    for L, cap, v in comm:
        rp = row(6, 188, L, cap, gamma=g, mode="plain")
        rc = row(6, 188, L, cap, gamma=g)
        z = rp["z"] - rp["slop_prover"]
        zc = rc["z"] - rc["slop_cert"]
        worst = max(worst, abs(z - v))
        say(f, "  %6.3f %6s %13.6f %13.6f %+11.2e | %13.6f %+11.2e"
            % (L, cap, z, v, z - v, zc, zc - z))
    say(f, f"\n  WORST DEVIATION FROM THE COMMITTED RAMP: {worst:.2e} "
           f"(tolerance 2e-05, set by the environment drift measured above) "
           f"-> {'PASS' if worst < 2e-5 else 'FAIL'}")
    assert worst < 2e-5


# ------------------------------------------------- DELIVERABLE A: the slop


def deliverable_A(f):
    say(f, "\nDELIVERABLE A -- THE CORRECTED SLOP, AND WHAT IT MOVES")
    say(f, "=" * 78)
    say(f, "  THREE SLOP CONVENTIONS, ALL THREE PRINTED BESIDE EVERY ROW "
           "(rule 13's display duty):")
    say(f, "    slop_prover  = TV(binf)*max_gap + 8.0*max_gap   "
           "(prover1_g2prime.py:349; 8.0 is the kernel supremum FROZEN at "
           "its d = 6 value)")
    say(f, "    slop_lencert = TV(binf)*max_gap + sup(phi)*max_gap  "
           "(lencert1_LENCERT.md sec 7's proposed correction: the kernel's "
           "actual supremum at the d and L_min in use)")
    say(f, "    slop_cert    = (max_gap + eps_cap)*(TV(binf) + binf[0])  "
           "(THIS FILE, docstring (S4): summation by parts gives the FIRST "
           "BAND'S INFIMUM, not the supremum)")
    say(f, "  binf[0] = phi(gamma/2) <= sup(phi) always, so slop_cert is the "
           "smallest of the three wherever binf[0] < 8.0, and the largest "
           "wherever binf[0] > 8.0 (which happens for the UNCAPPED "
           "length-aware kernel at L_min > 2).")

    say(f, "\n  A.1  gated7's d = 7/8/9 ladder, re-evaluated.")
    say(f, "  SCOPE: gated7_GATED7.md sec 1's adverse-arity cells "
           "(m = 31/41/55), its own cell convention gamma = "
           "arccos(1 - 2/L_max^2) at L_max = 2.828 and t = 0.0773503, "
           "committed kernel (L_min = 2, uncapped), nx = 1200, nU = 2400.")
    say(f, "  TESTED INEQUALITY, IN WORDS: the DP's Z* MINUS ITS SLOP at "
           "this cell is GREATER THAN OR EQUAL TO T(d).")
    say(f, "\n   d    m       Z*    T(d)  |  slop_prov  Z-slop   /T  | "
           "slop_lenc  Z-slop   /T  | slop_cert  Z-slop   /T  verdict")
    for d, m in [(7, 31), (8, 41), (9, 55)]:
        r = row(d, m, 2.0, False, gamma=GAMMA_GATED7, t=0.0773503)
        T = float(T_of(d))
        cols = []
        for key in ("slop_prover", "slop_lencert", "slop_cert"):
            s = r[key]
            cols.append(f"{s:9.6f} {r['z'] - s:8.6f} {(r['z'] - s) / T:6.4f}")
        ok = (r["z"] - r["slop_cert"]) >= T
        say(f, f"  {d:2d} {m:4d} {r['z']:8.6f} {T:7.4f}  | " + " | ".join(cols)
               + f"  {'CLEARS' if ok else 'BELOW'}")

    say(f, "\n  A.2  grind741's window boundary m1(d) at d in [7, 12], "
           "committed kernel.")
    say(f, "  SCOPE: gamma = arccos(3/4) = 41.4096 deg (the structural "
           "corner, grind741 sec 1.2), t = 0.0773503 (L_min = 2, grind741 "
           "sec 1.3), committed kernel, nx = 1200, nU = 2400; m scanned over "
           "EVERY INTEGER from d+1 to 60.  m1 = the smallest arity whose "
           "Z* - slop reaches T(d).  A LARGER m1 means the DP closes LESS.")
    say(f, "\n   d   T(d)   m1(prover)  m1(lencert)  m1(cert)   binf[0]  "
           "sup(phi)   lencert1's committed m1 (L=2.00)")
    lenc_m1 = {7: 17, 8: 17, 9: 19, 10: 21, 11: 24, 12: 28}
    for d in range(7, 13):
        T = float(T_of(d))
        got = {"slop_prover": None, "slop_lencert": None, "slop_cert": None}
        b0 = sup = 0.0
        for m in range(d + 1, 61):
            try:
                r = row(d, m, 2.0, False)
            except ValueError:
                break
            b0, sup = r["b0"], r["sup"]
            for key in got:
                if got[key] is None and (r["z"] - r[key]) >= T:
                    got[key] = m
            if all(v is not None for v in got.values()):
                break
        fmt = lambda v: (">60" if v is None else str(v))
        say(f, f"  {d:2d} {T:7.4f}   {fmt(got['slop_prover']):>9s}  "
               f"{fmt(got['slop_lencert']):>10s}  {fmt(got['slop_cert']):>8s}"
               f"   {b0:7.4f}  {sup:8.3f}       {lenc_m1[d]}")


# --------------------------------- DELIVERABLES B and C: the certified sweep


def ladder(d):
    """Arities swept: every integer in [d+1, 60], then a 1.30-geometric
    ladder to M(d) -- lencert1_LENCERT.md sec 8's own scope, reproduced so the
    two tables are comparable, and carrying its caveat verbatim."""
    ms = list(range(d + 1, 61))
    M = M_ESCQ[d]
    x = 60.0
    while x < M:
        x *= 1.30
        v = int(min(round(x), M))
        if v > ms[-1]:
            ms.append(v)
    if ms[-1] != M:
        ms.append(M)
    return ms


def sweep(f, ds, Ls, caps):
    say(f, "\nDELIVERABLES B and C -- [certified] ROWS AND THE RESIDUE")
    say(f, "=" * 78)
    say(f, "  SCOPE, IN THE SAME BREATH AS THE VERDICT: gamma = arccos(3/4) "
           "= 41.4096 deg held at the structural corner (grind741 sec 1.2 -- "
           "one-sided, so the row is valid for every cell separated by AT "
           "LEAST gamma); hole t = (2/sqrt3 - 1)/L_min (grind741 sec 1.3 -- "
           "the weakest hole hypothesis the class can present); grid "
           "nx = 1200, nU = 2400; arities = EVERY INTEGER in [d+1, 60], then "
           "a 1.30-geometric ladder to M(d), M(d) quoted from "
           "lencert1_LENCERT.md sec 8's (ESC-Q) cap and NOT recomputed here. "
           "Between ladder points nothing is certified: the SINGLE-CROSSING "
           "assumption lencert1 sec 8 states is UNVERIFIED above m = 60 and "
           "is inherited unchanged.")
    say(f, "  TESTED INEQUALITY, IN WORDS: the certified lower bound Z*_lo "
           "MINUS THE CERTIFIED SLOP at this cell is GREATER THAN OR EQUAL "
           "TO T(d).  Every row below is [certified] under (A1)-(A4).")
    say(f, "\n  m1   = smallest swept arity that clears")
    say(f, "  res  = the swept arities that do NOT clear (a row that does "
           "not clear is NOT a claim that the cell is inhabited or that the "
           "obligation fails there -- it is the absence of a certificate)")
    say(f, "\n%4s %7s %6s %7s %6s %6s %11s %9s %11s  %s"
        % ("d", "L_min", "cap", "M(d)", "m1", "#cert", "Z-slop@m1", "/T(d)",
           "cert-float", "residue (swept arities not cleared)"))
    resid = {}
    for d in ds:
        T = float(T_of(d))
        ms = ladder(d)
        for L in Ls:
            for cap in caps:
                bad, ncert, z1, m1, gapmax = [], 0, None, None, 0.0
                for m in ms:
                    try:
                        r = row(d, m, L, cap)
                    except ValueError:
                        break
                    zc = r["z"] - r["slop_cert"]
                    if zc >= T:
                        ncert += 1
                        if m1 is None:
                            m1, z1 = m, zc
                            rp = row(d, m, L, cap, mode="plain")
                            gapmax = zc - (rp["z"] - rp["slop_prover"])
                    else:
                        bad.append(m)
                resid[(d, L, cap)] = bad
                say(f, "%4d %7.3f %6s %7d %6s %6d %11s %9s %11s  %s"
                    % (d, L, cap, M_ESCQ[d],
                       "-" if m1 is None else str(m1), ncert,
                       "-" if z1 is None else f"{z1:.6f}",
                       "-" if z1 is None else f"{z1 / T:.4f}",
                       "-" if m1 is None else f"{gapmax:+.2e}",
                       rngs(bad)))
    say(f, "\n  DELIVERABLE C -- THE RESIDUE SENTENCE PER DIMENSION, AT "
           "CERTIFIED GRADE")
    for d in ds:
        say(f, f"\n  d = {d}:")
        for cap in caps:
            parts = []
            for L in Ls:
                b = resid.get((d, L, cap))
                parts.append(f"L>={L:.2f}: " + (rngs(b) if b else "EMPTY"))
            say(f, f"    far cap {'sqrt2' if cap else 'none '}: "
                   + " | ".join(parts))
        say(f, f"    SENTENCE: touching-neighbour cells at the arities listed "
               f"above are the only (H1) sliver cells at d = {d} that the "
               f"length-aware DP does not certify, AMONG THE ARITIES SWEPT "
               f"(rule 20: this is a statement about the swept ladder, not "
               f"about what exists between its points above m = 60).")


def rngs(v):
    if not v:
        return "-"
    out, s, p = [], v[0], v[0]
    for x in v[1:]:
        if x == p + 1:
            p = x
        else:
            out.append(f"{s}" if s == p else f"[{s},{p}]")
            s = p = x
    out.append(f"{s}" if s == p else f"[{s},{p}]")
    return " U ".join(out)


# ============================================ certdp2 ADDITIONS: drivers


def Tup(d):
    """T(d) rounded UP -- the conservative target for a >= verdict."""
    return f_up(T_of(d))


def _escq_w(L, d):
    """int_0^r sin^{d-2}/cos^d / total, r = min(gamma/2, atan(2/L)),
    gamma = arccos(1 - 2/L^2).  mpmath quadrature; this is grind741's
    escq_cap_generic / lencert1's escq_cap re-derived here (neither file is
    imported)."""
    LL = mp.mpf(str(L))
    gam = mp.acos(1 - 2 / LL ** 2)
    r = min(gam / 2, mp.atan(2 / LL))
    num = mp.quad(lambda x: mp.sin(x) ** (d - 2) / mp.cos(x) ** d, [0, r])
    return num / _I_mp(d - 2, mp.pi)


def escq_cap(L, d):
    """The d-generic (ESC-Q) arity ceiling."""
    return float(T_of(d) / ((mp.mpf(str(L)) / 2) ** d * _escq_w(L, d)))


_MD = {}


def M_of(d):
    """M(d) = min(floor((ESC-Q) cap at the flat corner L = 2 sqrt2),
    the degeneracy arity).  RULED in mode `gate2` against
    lencert1_LENCERT.md sec 8's committed column."""
    if d not in _MD:
        tab = tabof(d)
        sg = tab.sigma_mp(GAMMA_STRUCT / 2.0)
        mdeg = int(mp.floor(1 / sg))
        while mdeg * sg >= 1:
            mdeg -= 1
        _MD[d] = int(min(math.floor(escq_cap(2.0 * math.sqrt(2.0), d)), mdeg))
    return _MD[d]


def ladder2(d, cap_m=None):
    """Every integer in [d+1, 60], then a 1.30-geometric ladder to M(d)."""
    M = M_of(d) if cap_m is None else cap_m
    ms = [m for m in range(d + 1, min(60, M) + 1)]
    if not ms:
        ms = [min(d + 1, M)]
    x = float(ms[-1])
    while x < M:
        x *= 1.30
        v = int(min(round(x), M))
        if v > ms[-1]:
            ms.append(v)
    if ms[-1] != M:
        ms.append(M)
    return ms


X_THR = lambda L0: math.atan(L0 / 2.0)

LAMBDA_GRID = [0.0, 0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.75, 1.0, 1.5, 2.0,
               3.0, 4.5, 6.0, 8.0, 11.0, 15.0, 21.0, 30.0, 45.0, 1e6]


def s_max_hi(d, k, L0, deficit=0.0):
    """A CERTIFIED UPPER BOUND on sigma(Sigma), Sigma = the union of the k
    touching claimants' caps of radius x_thr = arctan(L0/2)
    (twospec1_TWOSPEC.md sec 2).  UNION BOUND ONLY: sigma(Sigma) <=
    k*sigma_cap(x_thr), with sigma_cap taken from the cap table's UPPER
    branch and the product rounded UP.  twospec1's matching deficit is NOT
    inside this number -- it rests on that lane's Delsarte LP at [float], and
    a deficit that is too LARGE makes S_max too small, the charge too small
    and the bound too large, i.e. it fails in the flattering direction.  It is
    passed in only as a DIAGNOSTIC column (rule 13)."""
    if k <= 0:
        return 0.0
    tab = tabof(d)
    ub = rup(k * float(tab.sigma_hi(X_THR(L0))))
    return float(min(1.0, max(ub - deficit, 0.0)))


def lam_curve(d, m, L0, capped, gamma=None, t=None, obtuse="true", nx=1200,
              nU=2400, lever_a=False, lever_b=False, mode="cert",
              lam_grid=None, far2=False):
    """[(lam, row)] over the lambda grid.  The DP does NOT depend on k -- only
    the budget charge lam*S_max does -- so ONE curve serves every k at this
    (m, L0, cap, t), which is twospec1 sec 2's observation and is why the
    k-sweep is a Legendre transform of the curve rather than a second sweep of
    DP runs."""
    gamma = GAMMA_STRUCT if gamma is None else gamma
    t = T_HOLE(2.0) if t is None else t
    fam = TwoSpec(d, L0, capped, obtuse, far2)
    out = []
    for lam in (lam_grid or LAMBDA_GRID):
        r = dp(d, m, gamma, t, fam.at(lam), tabof(d), mode=mode,
               sph=(sphof(d) if mode == "plain" else None), nx=nx, nU=nU,
               lever_a=lever_a, lever_b=lever_b)
        r.update(lam=lam, d=d, m=m, L0=L0, capped=capped, obtuse=obtuse)
        out.append((lam, r))
    return out


def two_spec_bound(curve, S_max, slopkey="slop_cert"):
    """THE TWO-SPECIES BOUND, certified: max over lam of
    [ Z*_lo - SLOP - lam*S_max ].  Every lam is a valid lower bound
    (twospec1 sec 2), so the max over any finite grid is valid; no duality gap
    is claimed and none is needed.  The lam = 1e6 rung is meaningful only at
    S_max = 0 (it is the k = 0 / LENCERT limit) and is dropped otherwise."""
    best, at = None, None
    for i, (lam, r) in enumerate(curve):
        if lam >= 1e5 and S_max > 0:
            continue
        v = rdown(rdown(r["z"] - r[slopkey]) - rup(lam * S_max))
        if best is None or v > best:
            best, at = v, i
    return float(best), curve[at][0], at


def kstar(curve, d, m, L0, T, deficit=0.0, slopkey="slop_cert"):
    """The LARGEST k <= m at which the certified two-species bound reaches
    T(d).  bound(k) is NON-INCREASING in k because S_max(k) is
    non-decreasing, so a bisection is exact; monotonicity is itself gated in
    mode `gate2`.  Returns (kstar, bound_at_kstar, lam_at_kstar) with
    kstar = -1 meaning 'not even k = 0 clears' and kstar = m meaning ALL."""
    f = lambda k: two_spec_bound(curve, s_max_hi(d, k, L0, deficit), slopkey)
    b0 = f(0)
    if b0[0] < T:
        return -1, b0[0], b0[1]
    bm = f(m)
    if bm[0] >= T:
        return m, bm[0], bm[1]
    lo, hi = 0, m                     # f(lo) >= T > f(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if f(mid)[0] >= T:
            lo = mid
        else:
            hi = mid
    bb = f(lo)
    return lo, bb[0], bb[1]



# ==================================================================
# onedp1 ADDITIONS: the three levers
# ==================================================================


def two_cap_overlap_lo(d, x, sep):
    """A CERTIFIED LOWER bound on the measure of the intersection of two
    x-caps whose centres are at angular separation `sep` on S^{d-1}.

    ONE LINE OF GEOMETRY, and it is why no quadrature is needed: let `mid`
    bisect the two centres, so mid is at sep/2 from each.  For any u with
    angle(u, mid) <= x - sep/2 the triangle inequality on the sphere gives
    angle(u, centre) <= (x - sep/2) + sep/2 = x for BOTH centres, so the
    cap of radius x - sep/2 about mid lies inside the lens.  Hence

        w(x; sep) >= sigma_cap(x - sep/2),

    taken from the CapTable's LOWER branch (directed rounding).  It is an
    inner bound and therefore lossy; the loss is displayed wherever the
    lever it feeds is quoted (rule 13), and the lever's verdict does not
    depend on the tightness -- see the report's L1 section, where the
    deficit is three orders of magnitude below the gap it would have to
    close.  Returns 0 when the caps need not meet."""
    r = float(x) - 0.5 * float(sep)
    if r <= 0.0:
        return 0.0
    return float(rdown(tabof(d).sigma_lo(min(r, math.pi))))


def rung_angles(L0, R):
    """The rung ladder 0 = a_0 < a_1 < ... < a_R = x_thr, placed so that the
    CONSTANTS c_r = sec^d(a_{r-1}) the kernel actually sees are spread
    geometrically rather than the angles (the angles crowd at the top
    otherwise, where the kernel is flat).  R = 1 gives [0, x_thr], i.e.
    twospec1's single threshold."""
    xt = X_THR(L0)
    if R <= 1:
        return [0.0, xt]
    top = 1.0 / math.cos(xt)                    # sec x_thr
    return [0.0] + [math.acos(1.0 / (1.0 + (top - 1.0) * (i / float(R))))
                    for i in range(1, R + 1)]


class RungKernel:
    """onedp1 ADDITION -- LEVERS L2 and L3 in one kernel.

        Kern(x) = min( phi_L(x)^d , min_r [ K_r(x)^d + mu_r ] )
                  - [ sum_r (1 - alpha_r)(mu_r - mu_{r+1}) ] * 1{ x < 45deg }

    with K_r^d = max(phi_2^d, min(phi_L^d, c_r)), c_r = sec^d(a_{r-1}),
    mu_1 >= ... >= mu_R >= 0, mu_{R+1} = 0.  The accompanying CONSTANT charge
    (subtracted outside the DP) is

        CHARGE = sum_r alpha_r (mu_r - mu_{r+1}) * S_r,
        S_r = min(1, k sigma_cap(a_r))   [the union bound at rung r]

    so that the full bound is Z*(Kern) - SLOP - CHARGE.

    SOUNDNESS OF THE alpha SPLIT (L2), and WHY THE CUTOFF IS 45deg AND NOT
    x_thr: the charged indicator may be restricted to the set where the
    discount it pays for is non-zero.  gap_r <= gap_1 = phi_L^d - phi_2^d,
    and for x >= 45deg BOTH radii equal csc x (csc <= sec above 45deg, and
    csc <= sqrt2 <= c_L sec there), so gap_1 vanishes identically on
    [45deg, 180deg] in BOTH far-cap readings.  Hence
        sum_r mu_r 1_{D_r} = sum_r mu_r 1_{D_r} 1{x_u < 45deg},
    and Abel summation on the NESTED Sigma_r (mu non-increasing) gives
        sum_r (mu_r - mu_{r+1}) * sigma(Sigma_r n {x_u < 45deg}).
    Sigma_r = {x_s < a_r} is contained in {x_u < a_r} because x_u <= x_s, so
    that measure is at most min(S_r, G(45deg)); for any alpha_r in [0, 1]
    the convex combination alpha_r S_r + (1 - alpha_r) G(45deg) is an upper
    bound on the min, and the G(45deg) half enters as the kernel's indicator
    term because the integral of 1{x < 45deg} dG is G(45deg).  Putting the
    cutoff at x_thr instead would charge the kernel on [45deg, x_thr], where
    there is no discount to pay for.

    BAND INFIMA are composed from the two branch kernels' EXACT infima by
    monotone rules -- inf min(f,g) = min(inf f, inf g) (exact),
    inf max(f,g) >= max(inf f, inf g), inf (f + c) = inf f + c -- so every
    value returned is a valid LOWER bound.  At R = 1, alpha = 1 the
    composition is min(inf phi_L^d, inf phi_2^d + mu) = TwoSpec's own value
    bit-for-bit (gate O3)."""

    def __init__(self, d, L0, capped=False, obtuse="true", far2=False, R=1):
        self.d, self.L0, self.capped, self.obt_name = d, L0, capped, obtuse
        self.R = int(R)
        self.KL = Kernel(d, L0, capped, obtuse)
        self.K2 = Kernel(d, 2.0, capped and far2, obtuse)
        self.a = rung_angles(L0, self.R)                    # length R+1
        self.c = [float(mp.power(1.0 / mp.cos(mp.mpf(str(self.a[r]))), d))
                  for r in range(self.R)]                   # c_r, r = 1..R
        self.mu = [0.0] * self.R
        self.alpha = [1.0] * self.R
        self.xgap = math.pi / 4.0        # gap_1 vanishes at and above 45 deg

    # ---------------------------------------------------------------- set
    def at(self, mu, alpha=None):
        mu = [float(x) for x in (mu if isinstance(mu, (list, tuple))
                                 else [mu])]
        assert len(mu) == self.R
        for i in range(self.R - 1):
            if mu[i] < mu[i + 1] - 1e-15:
                raise ValueError("mu must be non-increasing (Abel summation)")
        v = RungKernel.__new__(RungKernel)
        v.__dict__.update(self.__dict__)
        v.mu = mu
        v.alpha = ([float(x) for x in alpha] if alpha is not None
                   else [1.0] * self.R)
        assert len(v.alpha) == self.R
        return v

    def dmu(self, r):
        """mu_r - mu_{r+1} >= 0, r = 0..R-1 (0-based), mu_R := 0."""
        nxt = self.mu[r + 1] if r + 1 < self.R else 0.0
        return self.mu[r] - nxt

    def charge(self, S_r):
        """The CONSTANT part of the budget charge: sum_r alpha_r
        (mu_r - mu_{r+1}) S_r, rounded UP before it is subtracted."""
        tot = 0.0
        for r in range(self.R):
            tot = rup(tot + rup(self.alpha[r] * rup(self.dmu(r) * S_r[r])))
        return float(tot)

    def kcoef(self):
        """sum_r (1 - alpha_r)(mu_r - mu_{r+1}): the coefficient of the
        kernel's own indicator charge on {x < 45 deg}."""
        return sum((1.0 - self.alpha[r]) * self.dmu(r)
                   for r in range(self.R))

    def _kcharge(self, x):
        return self.kcoef() if x < self.xgap else 0.0

    # ------------------------------------------ the interface dp() reads
    @property
    def sup(self):
        return float(self.KL.sup)

    def _core_inf(self, fl, f2):
        """min( fl , min_r [ max(f2, min(fl, c_r)) + mu_r ] ) from LOWER
        bounds fl, f2 on phi_L^d and phi_2^d over a band."""
        best = fl
        for r in range(self.R):
            kr = max(f2, min(fl, self.c[r]))
            best = min(best, kr + self.mu[r])
        return best

    def band_inf(self, a, b):
        fl = self.KL.band_inf(a, b)
        f2 = self.K2.band_inf(a, b)
        v = self._core_inf(fl, f2)
        # the indicator charge: subtract the LARGEST charge attained on the
        # band, i.e. the one at its left endpoint (the charge is
        # non-increasing in x).  Sound, and exact off the R breakpoints.
        return float(rdown(v - self._kcharge(float(a))))

    def band_sup(self, a, b):
        return float(rup(self.KL.band_sup(a, b)))

    def binf_vec(self, nodes, tag):
        fl = _binf_memo(self.KL, nodes, tag)
        f2 = _binf_memo(self.K2, nodes, tag)
        best = fl.copy()
        for r in range(self.R):
            kr = np.maximum(f2, np.minimum(fl, self.c[r]))
            best = np.minimum(best, kr + self.mu[r])
        ch = np.where(np.asarray(nodes[:-1]) < self.xgap, self.kcoef(), 0.0)
        return rdown(best - ch)

    def phi_float(self, x):
        x = np.asarray(x, dtype=float)
        fl = self.KL.phi_float(x)
        f2 = self.K2.phi_float(x)
        best = fl.copy()
        for r in range(self.R):
            best = np.minimum(best, np.maximum(
                f2, np.minimum(fl, self.c[r])) + self.mu[r])
        return best - np.where(x < self.xgap, self.kcoef(), 0.0)


def rung_row(d, m, L0, capped, ker, gamma=None, t=None, nx=1200, nU=2400,
             lever_a=False, lever_b=False, mode="cert", oracle=None,
             bonf=None, bonf_count=None, fw=False, fw_nsub=64, fw_scale=1.0,
             ext_floor=None, ds_floor=None):
    """ONE DP run at the RungKernel `ker` (already carrying its mu, alpha).
    mcfloor1e ADDITION: `fw` / `fw_nsub` / `fw_scale` / `ext_floor` are passed
    through unchanged -- Theorem FW is a statement about G alone, so the same
    floor is valid under the multi-rung kernel as under the one-species one."""
    gamma = GAMMA_STRUCT if gamma is None else gamma
    r = dp(d, m, gamma, t, ker, tabof(d), mode=mode,
           sph=(sphof(d) if mode == "plain" else None), nx=nx, nU=nU,
           lever_a=lever_a, lever_b=lever_b, oracle=oracle, bonf=bonf,
           bonf_count=bonf_count, fw=fw, fw_nsub=fw_nsub, fw_scale=fw_scale,
           ext_floor=ext_floor, ds_floor=ds_floor)
    r.update(d=d, m=m, L0=L0, capped=capped, mu=list(ker.mu),
             alpha=list(ker.alpha), R=ker.R)
    return r


def rung_bound(r, ker, S_r, slopkey="slop_cert"):
    """THE BOUND, in words: the DP optimum Z*_lo MINUS its certified slop
    MINUS the budget charge sum_r alpha_r (mu_r - mu_{r+1}) S_r, all
    roundings OUTWARD.  Compared against T(d)."""
    return float(rdown(rdown(r["z"] - r[slopkey]) - ker.charge(S_r)))


def rung_budget(d, k, L0, R, oracle_S=None):
    """[S_1, ..., S_R]: certified UPPER bounds on sigma(Sigma_r), the union
    bound k*sigma_cap(a_r) capped at 1.  `oracle_S`, when given, is the
    MEASURED sigma(Sigma_r) of a real member and makes the row an ORACLE
    row (never [certified])."""
    if oracle_S is not None:
        return [float(min(1.0, x)) for x in oracle_S]
    a = rung_angles(L0, R)
    tab = tabof(d)
    if k <= 0:
        return [0.0] * R
    return [float(min(1.0, rup(k * float(tab.sigma_hi(a[r + 1])))))
            for r in range(R)]


# ------------------------------------------------ certdp2: PART A -- gates


FRONTIER = dict(m=188, gamma=math.radians(42.338), t=0.0572965)
CERTDP1_RAMP = [(2.000, False, 1.954085, 1.961225), (2.100, False, 2.587305, 2.593847),
                (2.100, True, 2.584774, 2.591316), (2.200, False, 3.376837, 3.382621),
                (2.300, False, 4.275710, 4.280648), (2.300, True, 4.008973, 4.013909),
                (2.500, False, 5.697940, 5.700307), (2.700, False, 7.498349, 7.496882),
                (2.700, True, 5.468822, 5.468797)]


def gate2(f):
    say(f, "\nPART A -- THE ACCEPTANCE GATE FOR THE TWO-SPECIES KERNEL")
    say(f, "=" * 78)
    say(f, "  Every gate below prints its TESTED INEQUALITY IN WORDS and its "
           "SCOPE in the same breath as its verdict (rule 19).")

    # ---- G0: this copy reproduces its parent
    say(f, "\n  G0  THIS FILE IS A COPY: with every lever OFF and "
           "obtuse='committed' it must reproduce certdp1_certdp.py's own "
           "committed rows.")
    say(f, "  SCOPE: prover1's frontier cell (m = 188, gamma = 42.338 deg, "
           "t = 0.0572965), lencert1's nine-row L_min ramp at that cell, "
           "nx = 1200, nU = 2400, both far-cap readings -- i.e. the whole of "
           "certdp1_CERTDP.md sec 2.2's table.")
    say(f, "  TESTED INEQUALITY, IN WORDS: this file's [float] and "
           "[certified] values at each of those nine rows differ from "
           "certdp1_gate.txt's by LESS THAN 2e-05 (certdp1 sec 2.1's "
           "library-stack drift; DP rows are quotable to 1e-05).")
    say(f, "\n  %6s %6s %13s %13s %10s | %13s %13s %10s"
        % ("L_min", "cap", "mine [float]", "certdp1", "dev", "mine [cert]",
           "certdp1", "dev"))
    w0 = 0.0
    for L, cap, vf, vc in CERTDP1_RAMP:
        # certdp1 sec 2.2's ramp is at gamma read from the frontier blob
        # but at the hole t(L_min) = (2/sqrt3 - 1)/L_min, NOT at the blob's
        # own t -- certdp1_RESUME sec 4 gotcha 4.  Passing the blob's t here
        # gives prover1's frontier row instead and looks like an engine bug.
        rp = row(6, FRONTIER["m"], L, cap, gamma=FRONTIER["gamma"],
                 mode="plain")
        rc = row(6, FRONTIER["m"], L, cap, gamma=FRONTIER["gamma"])
        z, zc = rp["z"] - rp["slop_prover"], rc["z"] - rc["slop_cert"]
        w0 = max(w0, abs(z - vf), abs(zc - vc))
        say(f, "  %6.3f %6s %13.6f %13.6f %+10.2e | %13.6f %13.6f %+10.2e"
            % (L, cap, z, vf, z - vf, zc, vc, zc - vc))
    say(f, f"  WORST DEVIATION {w0:.2e} vs tolerance 2e-05 -> "
           f"{'PASS' if w0 < 2e-5 else 'FAIL'}")
    assert w0 < 2e-5

    # ---- G1: k = m, L0 = 2 -> prover1's committed frontier row
    say(f, "\n  G1  RULER (rule 7, another hand on the same object): the "
           "two-species bound at k = m, L0 = 2.")
    say(f, "  At L0 = 2 the two branch kernels COINCIDE (phi_L = phi_2), so "
           "K_lam = phi_2^d for every lam and the budget charge is maximised "
           "away by lam* = 0; the row must therefore be prover1's committed "
           "frontier row 1.970028 THROUGH THIS CODE PATH, not by a special "
           "case.  SCOPE: prover1's frontier cell, committed kernel, "
           "obtuse='committed', nx = 1200, nU = 2400, mode 'plain' with "
           "prover1's own slop constant.")
    cur = lam_curve(6, FRONTIER["m"], 2.0, False, gamma=FRONTIER["gamma"],
                    t=FRONTIER["t"], obtuse="committed", mode="plain")
    Sm = s_max_hi(6, FRONTIER["m"], 2.0)
    bp, lamp, _ = two_spec_bound(cur, Sm, slopkey="slop_prover")
    say(f, f"     S_max(k = m = 188, L0 = 2) = {Sm:.6f}  (saturated at 1)")
    say(f, f"     bound = {bp:.6f}   committed 1.970028   dev "
           f"{bp - 1.970028:+.2e}   lam* = {lamp:g}")
    say(f, f"     TESTED INEQUALITY, IN WORDS: |mine - 1.970028| < 2e-05 -> "
           f"{'PASS' if abs(bp - 1.970028) < 2e-5 else 'FAIL'}")
    assert abs(bp - 1.970028) < 2e-5

    # ---- G2: k = 0 vs certdp1's certified length-aware rows
    say(f, "\n  G2  RULER: the k = 0 column IS certdp1's certified "
           "length-aware row.")
    say(f, "  At S_max = 0 the lam = 1e6 rung is admissible and "
           "K_lam = phi_L^d exactly (sup phi_L^d < 1e6 at every setting "
           "below), so the two-species bound must equal certdp1's row for "
           "the SAME (d, m, L_min, cap) BIT FOR BIT -- this is an identity "
           "of code paths, so its tolerance is 1e-12, not 1e-05.")
    say(f, "  SCOPE: the structural corner gamma = arccos(3/4), hole "
           "t(L_min), obtuse='committed', nx = 1200, nU = 2400, "
           "d in {5, 6, 7, 12}, m in {16, 30}, L_min in {2.10, 2.30, 2.70}, "
           "both far-cap readings -- 48 rows.")
    w2 = 0.0
    for d in (5, 6, 7, 12):
        for m in (16, 30):
            for L in (2.10, 2.30, 2.70):
                for cap in (False, True):
                    rr = row(d, m, L, cap, t=T_HOLE(L), obtuse="committed")
                    cc = lam_curve(d, m, L, cap, t=T_HOLE(L),
                                   obtuse="committed", lam_grid=[1e6])
                    b, _, _ = two_spec_bound(cc, 0.0)
                    w2 = max(w2, abs(b - (rr["z"] - rr["slop_cert"])))
    say(f, f"     WORST |two-species(k=0) - certdp1 row| over 48 rows = "
           f"{w2:.2e}  -> {'PASS' if w2 < 1e-12 else 'FAIL'}")
    assert w2 < 1e-12

    # ---- G3: the two-species band infimum is EXACT, not sampled
    say(f, "\n  G3  The two-species band infimum, EXACT formula vs a "
           "20001-point SAMPLED minimum.")
    say(f, "  TESTED INEQUALITY, IN WORDS: a sampled minimum can only be "
           "GREATER THAN OR EQUAL TO the true infimum, so a NEGATIVE "
           "(sampled - exact) beyond machine noise REFUTES the formula.  "
           "SCOPE: 1200 random bands over 6 (L0, cap, lam, obtuse) settings "
           "at d = 6.")
    rng = np.random.default_rng(20260901)
    wn, wp = 0.0, 0.0
    for L0, cap, lam, ob in [(2.10, False, 0.0, "true"),
                             (2.30, False, 1.5, "true"),
                             (2.70, False, 8.0, "true"),
                             (2.70, True, 3.0, "true"),
                             (2.30, True, 0.5, "committed"),
                             (2.04, False, 21.0, "committed")]:
        kk = TwoSpec(6, L0, cap, ob).at(lam)
        for _ in range(200):
            aa = rng.uniform(0, math.pi)
            bb = min(aa + rng.uniform(1e-4, 0.4), math.pi)
            sm = float(np.min(kk.phi_float(np.linspace(aa, bb, 20001))))
            dd = sm - kk.band_inf(aa, bb)
            wn, wp = min(wn, dd), max(wp, dd)
    say(f, f"     most negative {wn:+.2e}, largest {wp:+.2e} -> "
           f"{'FIRES (pass)' if wn > -1e-11 else 'FAIL'}")
    assert wn > -1e-11
    say(f, "     PLANT: the same comparison against a deliberately WRONG "
           "band infimum (the phi_L branch only, i.e. the lam term dropped, "
           "which must OVER-state the infimum wherever lam binds):")
    kk = TwoSpec(6, 2.70, False, "true").at(0.2)
    wpl = 0.0
    for _ in range(200):
        aa = rng.uniform(0, math.pi)
        bb = min(aa + rng.uniform(1e-4, 0.4), math.pi)
        sm = float(np.min(kk.phi_float(np.linspace(aa, bb, 20001))))
        wpl = min(wpl, sm - kk.KL.band_inf(aa, bb))
    say(f, f"     planted worst = {wpl:+.3e} -> "
           f"{'CAUGHT' if wpl < -1e-6 else 'PLANT DID NOT FIRE'}")
    assert wpl < -1e-6

    # ---- G4: orientation
    say(f, "\n  G4  ORIENTATION GATE (rule 19).  The margin routine is fed a "
           "deliberately FALSE bound of -1e9 and +1e9 and must report the "
           "violation with the sign the verdict uses.  TESTED INEQUALITY, IN "
           "WORDS: the two-species bound is GREATER THAN OR EQUAL TO T(6).")
    T6 = Tup(6)
    lo, hi = (-1e9) - T6, (1e9) - T6
    say(f, f"     planted -1e9 -> margin {lo:+.3e} (must be NEGATIVE = "
           f"'FAILS to clear'); planted +1e9 -> {hi:+.3e} (must be POSITIVE "
           f"= 'CLEARS') -> {'FIRES (pass)' if lo < 0 < hi else 'DEAD'}")
    assert lo < 0 < hi

    # ---- G5: the budget and its monotonicity
    say(f, "\n  G5  THE CERTIFIED BUDGET S_max, and the monotonicity the "
           "k-bisection rests on.")
    say(f, "  TESTED INEQUALITY, IN WORDS: S_max(k) is NON-DECREASING in k "
           "and the two-species bound is NON-INCREASING in k, so the largest "
           "clearing k is found by bisection without missing a gap.  SCOPE: "
           "m = 170, L0 in {2.04, 2.30}, every k in [0, 40], d = 6, "
           "structural corner, hole t(2).")
    okm = True
    for L0 in (2.04, 2.30):
        cur = lam_curve(6, 170, L0, False, t=T_HOLE(2.0), obtuse="true")
        prev, prevb = -1.0, 1e9
        for k in range(0, 41):
            Sm = s_max_hi(6, k, L0)
            b, _, _ = two_spec_bound(cur, Sm)
            okm &= (Sm >= prev - 1e-15) and (b <= prevb + 1e-12)
            prev, prevb = Sm, b
        say(f, f"     L0 = {L0:.2f}: S_max(0) = 0, S_max(20) = "
               f"{s_max_hi(6, 20, L0):.6f}, S_max(40) = "
               f"{s_max_hi(6, 40, L0):.6f} (saturates at 1); "
               f"bound(0) = {two_spec_bound(cur, 0.0)[0]:.6f} -> bound(40) = "
               f"{two_spec_bound(cur, s_max_hi(6, 40, L0))[0]:.6f}")
    say(f, f"     monotone in both -> {'FIRES (pass)' if okm else 'FAIL'}")
    assert okm
    say(f, "     PLANT: a budget deliberately shrunk 100x (S_max/100) must "
           "raise the bound, i.e. must be visible as a flattering change:")
    cur = lam_curve(6, 170, 2.30, False, t=T_HOLE(2.0), obtuse="true")
    b_h = two_spec_bound(cur, s_max_hi(6, 30, 2.30))[0]
    b_p = two_spec_bound(cur, s_max_hi(6, 30, 2.30) / 100.0)[0]
    say(f, f"     honest S_max -> {b_h:.6f}; shrunk 100x -> {b_p:.6f}; "
           f"movement {b_p - b_h:+.4f} -> "
           f"{'CAUGHT' if b_p - b_h > 1e-3 else 'PLANT DID NOT FIRE'}")
    assert b_p - b_h > 1e-3

    # ---- G6: lambda moves the answer
    say(f, "\n  G6  lam MOVES THE ANSWER (rule 19: a parameter that is not a "
           "coordinate reports a tautology).  SCOPE: m = 188, L0 = 2.30, "
           "d = 6, structural corner, hole t(2), the 21-point lam grid.")
    cur = lam_curve(6, 188, 2.30, False, t=T_HOLE(2.0), obtuse="true")
    vs = [r["z"] - r["slop_cert"] for _, r in cur]
    say(f, f"     Z*-slop over the grid: min {min(vs):.6f}, max {max(vs):.6f}"
           f", SPREAD {max(vs) - min(vs):.6f} -> "
           f"{'FIRES (pass)' if max(vs) - min(vs) > 1e-3 else 'DEAD CHECK'}")
    assert max(vs) - min(vs) > 1e-3
    kk = kstar(cur, 6, 188, 2.30, Tup(6))
    say(f, f"     interior maximiser check at k = {kk[0]}: lam* = {kk[2]:g} "
           f"(grid ends 0 and 1e6)")

    # ---- G7: M(d) against lencert1's committed column
    say(f, "\n  G7  RULER: M(d), the (ESC-Q) arity ceiling at the flat "
           "corner L = 2 sqrt2, recomputed here by mpmath quadrature, "
           "against lencert1_LENCERT.md sec 8's COMMITTED column (a "
           "different quadrature in a different lane).")
    say(f, "  TESTED INEQUALITY, IN WORDS: my M(d) EQUALS lencert1's at "
           "every d it publishes.  SCOPE: d in [5, 15], the eleven rows of "
           "that table.")
    LEN_M = {5: 86, 6: 194, 7: 424, 8: 907, 9: 1909, 10: 3970, 11: 8170,
             12: 16675, 13: 33795, 14: 68090, 15: 136483}
    bad = []
    for d, v in LEN_M.items():
        mm = M_of(d)
        if mm != v:
            bad.append((d, mm, v))
        say(f, f"     d = {d:2d}   mine {mm:8d}   lencert1 {v:8d}   "
               f"{'ok' if mm == v else 'DIFFERS'}")
    say(f, f"     -> {'PASS' if not bad else 'MISMATCH ' + str(bad)}")

    # ---- G8: the levers, and the ablation of each
    say(f, "\n  G8  THE THREE LEVERS, EACH AS AN ABLATION AT ONE CELL.")
    say(f, "  TESTED INEQUALITY, IN WORDS: lever b's band-local slop is LESS "
           "THAN OR EQUAL TO the global slop it replaces (it is the same "
           "summation by parts with a per-band gap bound in place of a "
           "global one), and the certified value with a lever ON is a lower "
           "bound of the same object, so Z*-slop may move either way and its "
           "movement is the lever's value.  SCOPE: d in {6, 15, 19, 25}, "
           "m = 40, L_min = 2, uncapped, obtuse='true', nx = 1200, "
           "nU = 2400.")
    say(f, "\n  %3s %10s %12s %12s %12s %12s  %s"
        % ("d", "T(d)", "base Z-slop", "+a", "+b", "+a+b", "slop base / +b"))
    for d in (6, 15, 19, 25):
        T = float(T_of(d))
        out, sl = [], []
        for la, lb in [(False, False), (True, False), (False, True),
                       (True, True)]:
            r = row(d, 40, 2.0, False, obtuse="true", lever_a=la, lever_b=lb)
            out.append(r["z"] - r["slop_cert"])
            sl.append(r["slop_cert"])
        say(f, "  %3d %10.4f %12.4f %12.4f %12.4f %12.4f  %.4g / %.4g"
            % (d, T, out[0], out[1], out[2], out[3], sl[0], sl[2]))
        assert sl[2] <= sl[0] * (1 + 1e-12)
    say(f, "     lever b's slop <= lever-off slop at every row -> "
           "FIRES (pass)")
    say(f, "     SOUNDNESS OF LEVER a, IN ONE LINE: admissibility gives "
           "0 in conv{yhat_j}; writing 0 = sum_j lam_j <u, yhat_j> with "
           "lam >= 0 and sum lam = 1 forces some <u, yhat_j> >= 0, so "
           "A(u) >= 0 and x_u <= 90 deg for EVERY u, i.e. G(90 deg) = 1.")


# --------------------------------------- certdp2: PART A -- the (m,k,L0) sweep


def sweepA(f, ms, L0s, caps, obtuse="true", nx=1200, nU=2400,
           lever_a=False, lever_b=False, deficit=0.0):
    d = 6
    T = Tup(d)
    say(f, "\nPART A -- THE CERTIFIED (m, k, L0) TABLE AT d = 6")
    say(f, "=" * 78)
    say(f, "  TESTED INEQUALITY, IN WORDS, EVERY ROW: the two-species bound "
           "-- the certified DP optimum Z*_lo MINUS the certified slop MINUS "
           "the budget charge lam*S_max -- is GREATER THAN OR EQUAL TO "
           f"T(6) = {float(T_of(6)):.7f}.  k* is the LARGEST k at which that "
           "holds; every k <= k* CLEARS and every k > k* is RESIDUAL.")
    say(f, "  SCOPE, IN THE SAME BREATH AS THE VERDICT: d = 6; gamma fixed "
           "at the STRUCTURAL CORNER arccos(3/4) = 41.4096 deg, which is "
           "ONE-SIDED (grind741 sec 1.1: the DP run at gamma is a valid "
           "lower bound for every cell separated by at least gamma); hole "
           "t(2) = 0.0773503 for k >= 1 and t(L0) for k = 0 (twospec1's own "
           f"convention); arities as listed; L0 as listed; grid nx = {nx}, "
           f"nU = {nU}; obtuse branch = {obtuse!r}; budget = the UNION BOUND "
           "k*sigma_cap(arctan(L0/2)) with NO matching deficit; lam over the "
           "21-point grid.  Rows are [certified] under (A1)-(A4).")
    say(f, "  k* = -  means not even k = 0 clears;  k* = ALL means every "
           "k <= m clears.")
    hdr = "   m  " + "".join(f"{L:>9.2f}" for L in L0s)
    for cap in caps:
        say(f, f"\n  FAR CAP {'sqrt2' if cap else 'none'}   k*(m, L0)")
        say(f, hdr)
        for m in ms:
            cells = []
            for L0 in L0s:
                try:
                    c0 = lam_curve(d, m, L0, cap, t=T_HOLE(L0),
                                   obtuse=obtuse, nx=nx, nU=nU,
                                   lever_a=lever_a, lever_b=lever_b,
                                   lam_grid=[1e6])
                    b0, _, _ = two_spec_bound(c0, 0.0)
                    if b0 < T:
                        cells.append("-")
                        continue
                    cur = lam_curve(d, m, L0, cap, t=T_HOLE(2.0),
                                    obtuse=obtuse, nx=nx, nU=nU,
                                    lever_a=lever_a, lever_b=lever_b)
                    ks, bb, lm = kstar(cur, d, m, L0, T, deficit)
                    if ks < 1:
                        b1, _, _ = two_spec_bound(cur, s_max_hi(d, 1, L0,
                                                                deficit))
                        cells.append("0" if b1 < T else str(ks))
                    else:
                        cells.append("ALL" if ks >= m else str(ks))
                except ValueError:
                    cells.append("deg")
            say(f, f"  {m:3d}  " + "".join(f"{c:>9s}" for c in cells))
    say(f, "\n  RULE 20, IN ITS OWN WORDS: this is a statement about the "
           "(m, k, L0) settings SWEPT, not about what exists between them "
           "and not about the residual cells being inhabited.")


# --------------------------------------- certdp2: PART B -- the slop wall


def wall(f, ds, Ls, caps, obtuse="true", nx=1200, nU=2400, lever_a=False,
         lever_b=False, mmax=None):
    say(f, "\nPART B -- THE SLOP WALL UNDER THE CERTIFIED ENGINE")
    say(f, "=" * 78)
    say(f, "  TESTED INEQUALITY, IN WORDS: the certified lower bound Z*_lo "
           "MINUS THE CERTIFIED SLOP at this cell is GREATER THAN OR EQUAL "
           "TO T(d).  Separately reported (rule 13): the slop ITSELF, beside "
           "the quantity it is subtracted from, as slop/T(d) and slop/Z*.  "
           "The CROSSING is the first d at which the enclosed slop EXCEEDS "
           "Z* at every swept arity.")
    say(f, "  SCOPE, IN THE SAME BREATH AS THE VERDICT: gamma = arccos(3/4) "
           "at the structural corner (one-sided); hole t(L_min); grid "
           f"nx = {nx}, nU = {nU}; obtuse branch = {obtuse!r}; levers "
           f"a = {lever_a}, b = {lever_b}; arities = EVERY INTEGER in "
           "[d+1, 60] then a 1.30-geometric ladder to M(d), M(d) recomputed "
           "here and RULED against lencert1 sec 8 (gate G7).  BETWEEN LADDER "
           "POINTS NOTHING IS CERTIFIED: lencert1 sec 8's single-crossing "
           "assumption above m = 60 is inherited UNVERIFIED.")
    say(f, "\n  m1     = smallest swept arity that clears ('-' = none does)")
    say(f, "  m@best = the swept arity maximising (Z*-slop)/T(d)")
    say(f, "  a row that does not clear is NOT a claim that the cell is "
           "inhabited or that the obligation fails there -- it is the "
           "absence of a certificate")
    say(f, "\n%4s %7s %6s %9s %6s %7s %11s %11s %10s %10s %10s %11s %11s"
        % ("d", "L_min", "cap", "M(d)", "m1", "m@best", "Z*", "slop_cert",
           "Z-slop", "/T(d)", "slop/T", "slop/Z*", "slop_prover"))
    cross = {}
    for d in ds:
        T = float(T_of(d))
        ms = ladder2(d)
        if mmax:
            ms = [m for m in ms if m <= mmax]
        for L in Ls:
            for cap in caps:
                m1, best = None, None
                for m in ms:
                    try:
                        r = row(d, m, L, cap, obtuse=obtuse, nx=nx, nU=nU,
                                lever_a=lever_a, lever_b=lever_b)
                    except ValueError:
                        break
                    zc = r["z"] - r["slop_cert"]
                    if zc >= f_up(T_of(d)) and m1 is None:
                        m1 = m
                    if best is None or zc > best[0]:
                        best = (zc, m, r)
                if best is None:
                    continue
                zc, mb, r = best
                cross[(d, L, cap)] = (r["slop_cert"] > r["z"], m1)
                say(f, "%4d %7.3f %6s %9d %6s %7d %11.4g %11.4g %10.4g "
                       "%10.4f %10.4g %11.4g %11.4g"
                    % (d, L, cap, M_of(d), "-" if m1 is None else str(m1),
                       mb, r["z"], r["slop_cert"], zc, zc / T,
                       r["slop_cert"] / T, r["slop_cert"] / max(r["z"], 1e-300),
                       r["slop_prover"]))
    say(f, "\n  THE CROSSING, per (L_min, far cap): the first swept d at "
           "which the certified slop EXCEEDS Z* at the best arity, and the "
           "first at which NO swept arity clears T(d).")
    for L in Ls:
        for cap in caps:
            c1 = [d for d in ds if cross.get((d, L, cap), (False, 0))[0]]
            c2 = [d for d in ds if cross.get((d, L, cap), (False, None))[1]
                  is None]
            say(f, f"    L_min = {L:.2f}, cap = {'sqrt2' if cap else 'none '}"
                   f": slop > Z* first at d = "
                   f"{min(c1) if c1 else 'never in the swept range'}; "
                   f"nothing clears T(d) first at d = "
                   f"{min(c2) if c2 else 'never in the swept range'}")


# ------------------------------- certdp2: PART C -- the levers, priced


def levers(f, ds, Ls, caps, obtuse="true", nx=1200, nU=2400, nUs=None):
    say(f, "\nPART C -- THE THREE LEVERS OF STRAT38 sec 4.4, PRICED")
    say(f, "=" * 78)
    say(f, "  KILL, IN WORDS, FOR EACH LEVER: if the lever moves the "
           "crossing dimension by LESS THAN ONE DIMENSION, the lever is "
           "DEAD.  Each row prints the lever's COST -- the difference "
           "between the reduced and unreduced slop at the same cell (rule "
           "13) -- beside the reduced quantity.")
    say(f, "  SCOPE: gamma at the structural corner; hole t(L_min); the same "
           f"arity ladder as Part B; obtuse = {obtuse!r}; nx = {nx}.")
    confs = [("base", False, False), ("a", True, False),
             ("b", False, True), ("a+b", True, True)]
    for L in Ls:
        for cap in caps:
            say(f, f"\n  L_min = {L:.2f}, far cap "
                   f"{'sqrt2' if cap else 'none'}, nU = {nU}")
            say(f, "  %4s %9s | %s" % ("d", "T(d)", " | ".join(
                f"{c[0]:>9s}: (Z-slop)/T   slop" for c in confs)))
            for d in ds:
                T = float(T_of(d))
                ms = ladder2(d)
                cols, cl = [], []
                for _, la, lb in confs:
                    best = None
                    for m in ms:
                        try:
                            r = row(d, m, L, cap, obtuse=obtuse, nx=nx,
                                    nU=nU, lever_a=la, lever_b=lb)
                        except ValueError:
                            break
                        zc = r["z"] - r["slop_cert"]
                        if best is None or zc > best[0]:
                            best = (zc, m, r)
                    cols.append(best)
                    cl.append(best[2]["slop_cert"])
                say(f, "  %4d %9.4f | " % (d, T) + " | ".join(
                    f"{c[0] / T:12.4f} {c[2]['slop_cert']:10.4g}"
                    for c in cols))
                say(f, "       lever costs (slop reduced / slop base): "
                       + ", ".join(f"{confs[i][0]} {cl[i] / cl[0]:.4g}x"
                                   for i in range(1, 4)))
    if nUs:
        say(f, "\n  LEVER (c) -- nU, THE ADAPTIVE-GRID LEVER.  The slop is "
               "proportional to dU = pi/nU, so this lever is priced by "
               "running the grid, not by estimating it.  WORKING SET per "
               "cell: the backward recursion holds O(nU) float64 vectors "
               "(V, W, sc, sc_next and two temporaries) plus the O(nx) band "
               "and ceiling arrays and the shared O(200001) cap table -- "
               "about 6*8*nU bytes + 3.2 MB.")
        say(f, "\n  %4s %8s %8s %11s %11s %10s %10s %12s"
            % ("d", "L_min", "nU", "Z*", "slop_cert", "Z-slop", "/T(d)",
               "working set"))
        for d in ds:
            T = float(T_of(d))
            ms = ladder2(d)
            for L in Ls:
                for cap in caps:
                    for nu in nUs:
                        best = None
                        for m in ms:
                            try:
                                r = row(d, m, L, cap, obtuse=obtuse, nx=nx,
                                        nU=nu, lever_a=True, lever_b=True)
                            except ValueError:
                                break
                            zc = r["z"] - r["slop_cert"]
                            if best is None or zc > best[0]:
                                best = (zc, m, r)
                        zc, mb, r = best
                        say(f, "  %4d %8.2f %8d %11.4g %11.4g %10.4g "
                               "%10.4f %9.1f MB"
                            % (d, L, nu, r["z"], r["slop_cert"], zc, zc / T,
                               6 * 8 * nu / 1e6 + 3.2))


def main():
    # mcfloor1e ADDITION.  onedp1's / certdp2's own CLI writes results files in
    # THEIR namespaces (chain/certdp2_*.txt), which this lane may not touch
    # (rule 3).  The inherited drivers below are kept verbatim so the file
    # stays a readable diff against its parent, but the CLI refuses to run
    # them; this file is a LIBRARY here, driven by chain/mcfloor1e_gates.py
    # and chain/mcfloor1e_drive.py.
    sys.exit("mcfloor1e_dp_v2.py is a LIBRARY in this lane; its inherited CLI "
             "writes into onedp1/certdp2 namespaces and is disabled. "
             "Drivers: chain/mcfloor1e_gates.py, chain/mcfloor1e_drive.py.")
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="gate")
    ap.add_argument("--out", default=None)
    ap.add_argument("--d", default="5,6,7,8,9,10,11,12")
    ap.add_argument("--L", default="2.00,2.05,2.10,2.20,2.30,2.50,2.70,2.8284")
    ap.add_argument("--caps", default="0,1")
    ap.add_argument("--m", default=None)
    ap.add_argument("--obtuse", default="true")
    ap.add_argument("--nx", type=int, default=1200)
    ap.add_argument("--nU", type=int, default=2400)
    ap.add_argument("--nUs", default=None)
    ap.add_argument("--lever-a", action="store_true")
    ap.add_argument("--lever-b", action="store_true")
    ap.add_argument("--mmax", type=int, default=None)
    a = ap.parse_args()
    out = a.out or f"chain/certdp2_{a.mode}.txt"
    with open(out, "w") as f:
        header(f, a.mode)
        if a.mode in ("gate", "all"):
            gates(f)
            acceptance(f)
        if a.mode in ("slopA", "all"):
            deliverable_A(f)
        if a.mode in ("sweep", "all"):
            sweep(f, [int(x) for x in a.d.split(",")],
                  [float(x) for x in a.L.split(",")],
                  [bool(int(x)) for x in a.caps.split(",")])
        if a.mode == "gate2":
            gate2(f)
        if a.mode == "sweepA":
            ms = ([int(x) for x in a.m.split(",")] if a.m else
                  list(range(7, 16)) + list(range(155, 199)))
            sweepA(f, ms, [float(x) for x in a.L.split(",")],
                   [bool(int(x)) for x in a.caps.split(",")],
                   obtuse=a.obtuse, nx=a.nx, nU=a.nU,
                   lever_a=a.lever_a, lever_b=a.lever_b)
        if a.mode == "wall":
            wall(f, [int(x) for x in a.d.split(",")],
                 [float(x) for x in a.L.split(",")],
                 [bool(int(x)) for x in a.caps.split(",")],
                 obtuse=a.obtuse, nx=a.nx, nU=a.nU, lever_a=a.lever_a,
                 lever_b=a.lever_b, mmax=a.mmax)
        if a.mode == "lever":
            levers(f, [int(x) for x in a.d.split(",")],
                   [float(x) for x in a.L.split(",")],
                   [bool(int(x)) for x in a.caps.split(",")],
                   obtuse=a.obtuse, nx=a.nx, nU=a.nU,
                   nUs=([int(x) for x in a.nUs.split(",")] if a.nUs else None))


if __name__ == "__main__":
    main()
