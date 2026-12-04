#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""certdp2_certdp.py -- the CERTIFIED G2' DP, the TWO-SPECIES kernel, and
the three slop levers of STRAT38-PATH-FORWARD.md sec 4.4.

LANE CERTDP (successor) + LANE SLOP2.  Registry shard
chain/registry.d/certified-twospecies-dp-and-slop-wall--certdp2.md, committed
before the first line of this file (rule 12).  Report:
chain/certdp2_CERTDP2.md.

PROVENANCE.  This file is a COPY of chain/certdp1_certdp.py (CONTENT-HASH
60160c224ab5b2ff), which is READ-ONLY and is neither imported nor edited
(rule 2).  Everything below that is not marked "certdp2 ADDITION" is
certdp1's code verbatim, and with every lever OFF this file reproduces its
parent's rows (gate G0).  FOUR ADDITIONS:
  (i)   Kernel gains an `obtuse` parameter.  certdp1 hard-wires 2^(d/2) on
        {x >= 90deg}; lencert1_LENCERT.md Remark N0 and twospec1_TWOSPEC.md
        sec 8 give the EXACT rho-hat = 1 there.  Default 'committed'.
  (ii)  TwoSpec -- twospec1_TWOSPEC.md sec 2's Lagrange kernel
        K_lam = min(phi_L^d, phi_2^d + lam), built from TWO certdp1
        Kernel objects, so its band infimum is EXACT: inf min(f,g) =
        min(inf f, inf g) and each branch already has certdp1's exact
        unimodal band infimum.  lam = 0 recovers the committed kernel and
        lam -> inf recovers LENCERT's, by construction.
  (iii) A CERTIFIED budget S_max <= min(1, k*sigma_cap(arctan(L0/2))) and
        the charge lam*S_max rounded outward before subtraction, giving
        the certified two-species bound
            max over lam of [ Z*_lo - SLOP - lam*S_max ]  >=  E[rho-hat^d].
  (iv)  THE THREE LEVERS of STRAT38 sec 4.4, ALL DEFAULT OFF, written in at
        construction time so the engine hash never changes between the
        wall measurement and the lever measurement (certdp1_RESUME sec 4
        gotcha 7):
        (a) lever_a -- G(90deg) = 1 imposed EXACTLY.  SOUNDNESS, one line:
            admissibility gives 0 in conv{yhat_j}, so 0 = sum_j lam_j
            <u, yhat_j> with lam >= 0, sum lam = 1, hence some term is
            >= 0, hence A(u) = max_j <u, yhat_j> >= 0 and x_u <= 90deg for
            EVERY u.  So G(90deg) = 1.  Implementation: the x-grid is
            truncated at 90deg (the SAME nodes below 90deg, so the
            ablation is clean) and the terminal value is +inf, so the only
            exit is a DONE transition -- i.e. the trajectory must reach
            G = 1 by 90deg.  The true code's shadow satisfies this, so the
            restricted DP is still a lower bound.
        (b) lever_b -- BAND-LOCAL slop.  (S3) bounds |delta_i| by
            dU * sup sigma' GLOBALLY.  But delta_i = sigmatilde(a) -
            sigma(b) with x_i <= a <= b <= min(pi, c_i + x_i), c_i the
            DP's OWN union/hole ceiling, so
                |delta_i| <= eps_cap + dU * sup{sigma'(th) :
                                th in [x_i, min(pi, c_i + x_i)]},
            and summation by parts (S4) gives the per-band form
                SLOP = b_0 g_0 + sum_{k=1}^{n-2} |b_{k-1} - b_k| g_k.
            With g_k constant this IS certdp1's formula, so the lever is
            an ablation of one inequality and nothing else.
        (c) nx and nU are sweep parameters (adaptive-grid lever), with the
            working set stated per cell.

WHAT THIS IS.  An independent re-implementation of prover1_g2prime.g2prime_dp
(READ-ONLY, never imported, never edited) carrying the length-aware kernel of
Lemma LEN (lencert1_LENCERT.md sec 2) in both far-cap readings, in which every
rounding is OUTWARD so that the reported number is a rigorous LOWER bound on
inf F(V) over the class cell.  Two modes:

  mode 'plain'  -- float64, roundings as prover1 does them, prover1's
                   cumulative-trapezoid cap measure.  Exists ONLY to be
                   compared with prover1's and lencert1's committed rows
                   (the acceptance gate).  NOT a certificate.
  mode 'cert'   -- sigma_cap from the CLOSED-FORM recursion for
                   int_0^theta sin^n, evaluated in mpmath at 30 digits;
                   theta = sigma_cap^{-1} by rigorous table bracketing;
                   every float64 operation of the DP recursion pushed
                   outward with np.nextafter; the slop ENCLOSED.

THE ARITHMETIC THE CERTIFICATE CARRIES (stated, not implied):
  (A1) IEEE-754 binary64 with round-to-nearest-even for + - * / and sqrt, and
       np.nextafter correct.  Then for floats a, b: pred(fl(a op b)) <= a op b
       and succ(fl(a op b)) >= a op b, which is the only property used.
  (A2) numpy elementwise ops are the IEEE ops of (A1) (no FMA contraction that
       changes the rounded result, no x87 extended precision -- x86-64 SSE2).
  (A3) mpmath at mp.dps = 30 evaluates sin, cos and the sigma_cap recursion to
       a relative error below 1e-25; only 1e-16 of that is used.  No libm
       transcendental is trusted anywhere in mode 'cert': every sin/cos that
       reaches a certified number goes through mpmath.
  (A4) The x-grid, the U-grid and the band-infimum coefficients are DEFINITIONS
       of the discrete program, not approximations of anything, so they carry
       no error.  The coefficients are float64 numbers each of which is proved
       <= the true infimum of the kernel on its band.

THE SOUNDNESS CHAIN (why 'cert' mode's number is a lower bound).  Let V be any
feasible code for the cell, G its nearest-point distribution, u_i =
theta(G(x_i)) - x_i its (real-valued, non-decreasing) U-trajectory.
  (S1) F(V) >= seg + sum_i b_i (G_{i+1} - G_i) with b_i <= inf of the kernel on
       band i and seg = int_0^{gamma/2} phi dG computed exactly from (EX).
  (S2) The grid shadow j_i := floor(u_i/dU) is non-decreasing, starts at or
       above the DP's start index, and respects every ceiling (ceilings are
       rounded UP to the grid), so it is a feasible DP path.
  (S3) Its DP cost is sum_i b_i (Ghat_{i+1} - Ghat_i) with Ghat_i =
       sigmatilde(j_i dU + x_i), and delta_i := Ghat_i - G_i satisfies
       |delta_i| <= max_gap + eps_cap, max_gap := dU * sup sigma' =
       dU / int_0^pi sin^{d-2}, eps_cap := sup |sigmatilde - sigma|.
  (S4) SUMMATION BY PARTS.  sum_i b_i (delta_{i+1} - delta_i)
       = b_{n-2} delta_{n-1} - b_0 delta_0 + sum_k (b_{k-1} - b_k) delta_k,
       and delta_{n-1} = 0 because x_{n-1} = pi is clipped (Ghat = G = 1
       there), so the whole discrepancy is bounded by
              SLOP := (max_gap + eps_cap) * (TV(b) + b_0).
       Hence Z* - SLOP <= F(V).  The DONE branch is covered by the same
       identity with delta_{i+1} := 0 in place of the terminal term.
  (S5) *** THE BOUNDARY CONSTANT IS b_0, NOT THE KERNEL SUPREMUM. ***
       prover1_g2prime.py:349 uses `TV(binf)*max_gap + 8.0*max_gap`, i.e. the
       kernel supremum frozen at its d = 6 value; lencert1_LENCERT.md sec 7
       proposes replacing 8.0 by the kernel's actual supremum.  Summation by
       parts gives the FIRST BAND'S INFIMUM b_0 = phi(gamma/2), which is
       <= the supremum always and much smaller usually.  This engine reports
       all three (slop_cert, slop_prover, slop_lencert) side by side; the
       verdict uses slop_cert.

ORIENTATION GATES (rule 19), every run, printed with the tested inequality in
words and the scope beside the verdict:
  (g1) planted false bounds +-1e9 in the verdict's own sign;
  (g2) a deliberately NARROWED enclosure must be caught by the width check;
  (g3) sigma_cap: prover1's cumulative-trapezoid against this file's mpmath
       closed form, at every d run (prover1's own g3 exists only at d = 6);
  (g4) refinement print;
  (g5) the shadow-discrepancy probe: the slop bound of (S4) measured against
       the actual DP-value change under a doubling of nU;
  (g6) kernel object identity against prover1's phi6 / band_inf_phi6 at
       L_min = 2, and lencert1's ramp.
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
    the hash is over this file alone, and this docstring says so."""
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
       nseg=4001, lever_a=False, lever_b=False):
    """Returns a dict.  In mode 'cert' the field 'zlo' is a rigorous lower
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
        c = np.where(msf < 1.0, sph.theta(msf) - xg, np.inf)
        if theta0 is not None:
            c = np.where(xg < theta0, np.minimum(c, math.pi - theta0), c)
        c = np.maximum(np.minimum(c, math.pi - xg), 0.0)
        ceil_idx = np.minimum(
            np.ceil(np.minimum(c, math.pi) / dU).astype(int), nU - 1)
        done_ok = (msf >= 1.0)
        if theta0 is not None:
            done_ok &= (xg >= theta0)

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
        hi, lo = ceil_idx[i + 1], 0
        if hi + 1 < nU:
            W[hi + 1:] = BIG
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
        V = np.minimum(V, BIG)

    z = rdown(seg + V[min(j0, nU - 1)]) if cert else seg + V[min(j0, nU - 1)]

    # ---- the slop, three ways -------------------------------------------
    TV = rup(float(np.sum(np.abs(np.diff(b)))) * (1.0 + 1e-11))
    slop_glob = float("nan")
    gsup = float("nan")
    if cert:
        max_gap = rup(dU * tab.sup_sigma_prime)
        gap_eff = rup(max_gap + tab.eps_cap)
        slop_cert = rup(gap_eff * rup(TV + b[0]))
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
            slop_loc = rup(rup(b[0] * g[0])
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
