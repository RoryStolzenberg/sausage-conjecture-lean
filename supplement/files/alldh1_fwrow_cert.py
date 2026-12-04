#!/usr/bin/env python3
"""alldh1_fwrow_cert.py -- interval certificate of the FW-only row bound B(d,k) > T_d.

Helper alldh1 of lane alld (coordinator coordK), 2026-10-06. Registry:
chain/registry.d/fw-only-row-bound-interval--alldh1.md.

OBJECT (gamma0 = arccos(3/4), so tan(gamma0/2) = 1/sqrt7 exactly; S^{d-1}; L = 2):
  W_m        = int_0^pi sin^m                      (Z_d = W_{d-2})
  C_d(x)     = int_0^x sin^{d-2} / Z_d             (cap measure on S^{d-1})
  s(a)       = C_{d-1}(a) = int_0^a sin^{d-3} / W_{d-3}   (cap measure on S^{d-2})
  alpha(x)   = arccos(cot(x)/sqrt7)  for x in (gamma0/2, pi/2)
  F_k(x)     = [1 - (k-1) s(alpha(x))]_+ , F_k = 1 on [0, gamma0/2]
  w2(x)      = min(sec x, csc x)^d on [0, pi/2]
  B(d,k)     = 1 + k int_0^{pi/2} (w2 - 1) sigma' F_k dx,   sigma' = sin^{d-2}/Z_d
  T_d        = 2 kappa_{d-1}/kappa_d = 2d / ((d-1) Z_d)    (exact identity T_d Z_d = 2d/(d-1))

METHOD. F_k is non-increasing and (w2-1) sigma' >= 0, so for any partition 0 = x_0 < ... < x_N = pi/2
  B(d,k) >= 1 + k sum_j F_k(x_{j+1}) n_j       (lower staircase: the certificate)
  B(d,k) <= 1 + k sum_j F_k(x_j)     n_j       (upper staircase: a ruler, brackets the true B)
with n_j = int_{x_j}^{x_{j+1}} (w2-1) sigma' dx ELEMENTARY:
  cell in [0, pi/4]:   (tan^{d-1} x_{j+1} - tan^{d-1} x_j)/((d-1) Z_d) - (C_d(x_{j+1}) - C_d(x_j))
  cell in [pi/4,pi/2]: (cot x_j - cot x_{j+1})/Z_d - (C_d(x_{j+1}) - C_d(x_j))
  cell across pi/4:    (1 - tan^{d-1} x_j)/((d-1) Z_d) + (1 - cot x_{j+1})/Z_d - (C_d(x_{j+1}) - C_d(x_j)).
Lower bound per k uses prefix sums: B_lo = 1 + k (sum_{j<p} n_lo_j - (k-1) sum_{j<p} s_hi(x_{j+1}) n_lo_j);
this is a valid lower bound for ANY prefix length p (a dropped cell has F >= 0; a kept cell with
1-(k-1)s_hi < 0 contributes a negative number, below its true value 0). p is taken maximal-contiguous.

BACKENDS (both outward-rounded ball/interval arithmetic):
  arb (python-flint 0.9, primary): int_0^x sin^n by the reduction recursion
      I_n = ((n-1) I_{n-2} - sin^{n-1} x cos x)/n,  I_0 = x, I_1 = 1 - cos x,
    PLUS, at every node, an independent-in-kind enclosure of the same s and C_d by arb's regularised lower
    incomplete beta (hypergeometric series): s = I_{sin^2 a}((d-2)/2, 1/2)/2, C_d = I_{sin^2 x}((d-1)/2, 1/2)/2.
    The two enclosures must OVERLAP at every node or the node is a Refusal; the certificate then uses their
    INTERSECTION (sound: both are rigorous).
  iv (mpmath iv): the recursion only; acos by a verified inverse. Used as a cross-implementation ruler.
Nodes are exact: rationals u = tan x (u-side), t = cot x (t-side), pi/4, pi/2, 0, or exact binary x.
Endpoint extraction to mpf is EXACT (raw mantissa/exponent), so every comparison is exact.

Elementary cap bound (second, weaker s, for the staircase-lemma question):
  s(a) <= sin^{n-1} a / ((n-2) cos a Z_n), n = d-1, Z_n = W_{d-3}.

No project-local imports. Content hash = sha256 of this file (the only project-local code involved).
Wall time: logged to stderr only (rule 5). Budget by WORK: the d list and node counts M1, M2.
"""
import argparse
import glob
import hashlib
import math
import os
import re
import sys
import time
from fractions import Fraction

from mpmath import iv, mp, mpf, libmp
import flint
from flint import arb, fmpq

import numpy as np
from scipy import integrate, optimize, special

ENGINE = os.path.abspath(__file__)
MPF = type(mpf(0))


def content_hash():
    with open(ENGINE, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


class Refusal(Exception):
    """A node or quantity whose enclosure could not be computed. Never replaced by a number."""


def exact_mpf(man, exp):
    return mp.make_mpf(libmp.from_man_exp(int(man), int(exp)))


# ---------------------------------------------------------------- arb backend
def a_lo(x):
    if not x.is_finite():
        raise Refusal("non-finite ball")
    return exact_mpf(*x.lower().man_exp())


def a_hi(x):
    if not x.is_finite():
        raise Refusal("non-finite ball")
    return exact_mpf(*x.upper().man_exp())


def a_W(m):
    q = fmpq(1)
    j = 2 if m % 2 == 0 else 3
    while j <= m:
        q = q * fmpq(j - 1, j)
        j += 2
    return (arb.pi() if m % 2 == 0 else arb(2)) * arb(q)


def a_I(n, X, sn, cs):
    if n % 2 == 0:
        if X is None:
            raise Refusal("even n needs x")
        I, p, m = X, sn, 2
    else:
        I, p, m = 1 - cs, sn * sn, 3
    s2 = sn * sn
    while m <= n:
        I = ((m - 1) * I - p * cs) / m
        p = p * s2
        m += 2
    return I


def a_intersect(x, y, what):
    if not x.overlaps(y):
        raise Refusal(f"{what}: recursion and incomplete-beta enclosures DISJOINT")
    return x.intersection(y)


def q_arb(fr):
    return arb(fmpq(fr.numerator, fr.denominator))


class ArbCtx:
    def __init__(self, d, prec):
        flint.ctx.prec = prec
        self.prec = prec
        self.d = d
        self.Zd = a_W(d - 2)
        self.Wd3 = a_W(d - 3)
        self.sqrt7 = arb(7).sqrt()
        self.T = arb(2 * d) / ((d - 1) * self.Zd)
        self.pi4 = arb.pi() / 4
        self.max_disc_s = mpf(0)  # max |mid_rec - mid_beta| over nodes (s)
        self.max_disc_C = mpf(0)
        self.max_w_rec_s = mpf(0)
        self.max_w_beta_s = mpf(0)
        self.max_w_rec_C = mpf(0)
        self.max_w_beta_C = mpf(0)
        self.nbeta = 0

    def node(self, kind, val=None):
        flint.ctx.prec = self.prec
        d = self.d
        half = arb(1) / 2
        if kind == "zero":
            return dict(side=-1, tp=arb(0), ct=None, C=arb(0), s=arb(0), se=arb(0))
        if kind == "pi2":
            # s(alpha(pi/2)) = s(pi/2) = 1/2 and C_d(pi/2) = 1/2 exactly
            return dict(side=1, tp=None, ct=arb(0), C=half, s=half, se=half)
        ca2 = sa2 = None
        if kind == "pi4":
            X = self.pi4
            sn = cs = arb(2).sqrt() / 2
            tp = ct = arb(1)
            side = 0
            sx2 = half
            ca2, sa2 = q_arb(Fraction(1, 7)), q_arb(Fraction(6, 7))
        elif kind == "u":  # tan x = u (Fraction, 0 < u < 1)
            if not (0 < val < 1):
                raise Refusal("u node out of (0,1)")
            u = q_arb(val)
            r = 1 / (1 + u * u).sqrt()
            sn, cs = u * r, r
            X = u.atan()
            tp = u ** (d - 1)
            ct = 1 / u
            side = -1
            sx2 = q_arb(val * val / (1 + val * val))
            if 7 * val * val > 1:  # exact: cot x < sqrt7
                ca2 = q_arb(1 / (7 * val * val))
                sa2 = q_arb(1 - 1 / (7 * val * val))
        elif kind == "t":  # cot x = t (Fraction, 0 < t < 1)
            if not (0 < val < 1):
                raise Refusal("t node out of (0,1)")
            t = q_arb(val)
            r = 1 / (1 + t * t).sqrt()
            sn, cs = r, t * r
            X = arb.pi() / 2 - t.atan()
            ct = t
            tp = None
            side = 1
            sx2 = q_arb(1 / (1 + val * val))
            ca2 = q_arb(val * val / 7)
            sa2 = q_arb(1 - val * val / 7)
        elif kind == "x":  # exact binary x (mpf)
            m_, e_ = val.man_exp
            X = arb(fmpq(int(m_) * 2 ** max(0, int(e_)), 2 ** max(0, -int(e_))))
            if not X.is_exact():
                raise Refusal("x node not exact")
            sn, cs = X.sin(), X.cos()
            if not (sn > 0 and cs > 0):
                raise Refusal("x node outside (0, pi/2)")
            ct = cs / sn
            tp = (sn / cs) ** (d - 1)
            sx2 = sn * sn
            if X < self.pi4:
                side = -1
            elif X > self.pi4:
                side = 1
            else:
                raise Refusal("x node side of pi/4 undecided")
            if ct > self.sqrt7:
                pass
            elif ct < self.sqrt7:
                ca2 = ct * ct / 7
                sa2 = 1 - ca2
            else:
                raise Refusal("x node straddles gamma0/2")
        else:
            raise Refusal(f"unknown node kind {kind}")
        # C_d(x): recursion AND incomplete beta, intersected
        C_rec = a_I(d - 2, X, sn, cs) / self.Zd
        C_bet = sx2.beta_lower(arb(d - 1) / 2, half, 1) / 2
        self.max_disc_C = max(self.max_disc_C, abs(a_lo(C_rec.mid()) - a_lo(C_bet.mid())))
        self.max_w_rec_C = max(self.max_w_rec_C, a_hi(C_rec) - a_lo(C_rec))
        self.max_w_beta_C = max(self.max_w_beta_C, a_hi(C_bet) - a_lo(C_bet))
        C = a_intersect(C_rec, C_bet, "C_d")
        if ca2 is None:
            s = arb(0)
            se = arb(0)
        else:
            if not (sa2 > 0 and ca2 > 0):
                raise Refusal("alpha out of (0, pi/2)")
            ca, sa = ca2.sqrt(), sa2.sqrt()
            A = ca.acos() if (d - 3) % 2 == 0 else None
            s_rec = a_I(d - 3, A, sa, ca) / self.Wd3
            s_bet = sa2.beta_lower(arb(d - 2) / 2, half, 1) / 2
            self.nbeta += 1
            self.max_disc_s = max(self.max_disc_s, abs(a_lo(s_rec.mid()) - a_lo(s_bet.mid())))
            self.max_w_rec_s = max(self.max_w_rec_s, a_hi(s_rec) - a_lo(s_rec))
            self.max_w_beta_s = max(self.max_w_beta_s, a_hi(s_bet) - a_lo(s_bet))
            s = a_intersect(s_rec, s_bet, "s")
            se = sa ** (d - 2) / ((d - 3) * ca * self.Wd3)
            if s > se:
                raise Refusal("certified s exceeds its elementary upper bound: inconsistent")
        return dict(side=side, tp=tp, ct=ct, C=C, s=s, se=se)

    def mass(self, a, b):
        flint.ctx.prec = self.prec
        d = self.d
        dC = b["C"] - a["C"]
        if a["side"] < 0 and b["side"] <= 0:
            return (b["tp"] - a["tp"]) / ((d - 1) * self.Zd) - dC
        if a["side"] >= 0 and b["side"] > 0:
            return (a["ct"] - b["ct"]) / self.Zd - dC
        if a["side"] < 0 and b["side"] > 0:
            return (1 - a["tp"]) / ((d - 1) * self.Zd) + (1 - b["ct"]) / self.Zd - dC
        raise Refusal("cell order")

    def T_bounds(self):
        return a_lo(self.T), a_hi(self.T)

    lo = staticmethod(a_lo)
    hi = staticmethod(a_hi)


# ---------------------------------------------------------------- mpmath iv backend (ruler)
def i_lo(x):
    return mp.make_mpf(x._mpi_[0])


def i_hi(x):
    return mp.make_mpf(x._mpi_[1])


def i_W(m):
    r = iv.pi if m % 2 == 0 else iv.mpf(2)
    j = 2 if m % 2 == 0 else 3
    while j <= m:
        r = r * (j - 1) / j
        j += 2
    return r


def i_I(n, X, sn, cs):
    if n % 2 == 0:
        if X is None:
            raise Refusal("even n needs x")
        I, p, m = X, sn, 2
    else:
        I, p, m = 1 - cs, sn * sn, 3
    s2 = sn * sn
    while m <= n:
        I = ((m - 1) * I - p * cs) / m
        p = p * s2
        m += 2
    return I


def i_acos(c):
    """verified enclosure of arccos(c), c an interval inside (0, 1): accepted only if iv.cos brackets c."""
    old = mp.prec
    mp.prec = iv.prec
    m = mp.acos(mpf(c.mid))
    delta = mpf(2) ** (-(iv.prec - 24))
    lo_, hi_ = m - delta, m + delta
    mp.prec = old
    if not (i_lo(iv.cos(iv.mpf(lo_))) >= i_hi(c) and i_hi(iv.cos(iv.mpf(hi_))) <= i_lo(c)):
        raise Refusal("acos enclosure not verified")
    return iv.mpf([lo_, hi_])


class IvCtx:
    def __init__(self, d, prec):
        iv.prec = prec
        self.prec = prec
        self.d = d
        self.Zd = i_W(d - 2)
        self.Wd3 = i_W(d - 3)
        self.sqrt7 = iv.sqrt(iv.mpf(7))
        self.T = iv.mpf(2 * d) / ((d - 1) * self.Zd)
        self.pi4 = iv.pi / 4

    def node(self, kind, val=None):
        iv.prec = self.prec
        d = self.d
        half = iv.mpf(1) / 2
        if kind == "zero":
            return dict(side=-1, tp=iv.mpf(0), ct=None, C=iv.mpf(0), s=iv.mpf(0), se=iv.mpf(0))
        if kind == "pi2":
            return dict(side=1, tp=None, ct=iv.mpf(0), C=half, s=half, se=half)
        if kind == "pi4":
            X = self.pi4
            sn = cs = iv.sqrt(iv.mpf(2)) / 2
            tp = ct = iv.mpf(1)
            side = 0
            ca2 = iv.mpf(1) / 7
        elif kind == "u":
            u = iv.mpf(val.numerator) / val.denominator
            r = 1 / iv.sqrt(1 + u * u)
            sn, cs = u * r, r
            X = i_acos(cs)
            tp = u ** (d - 1)
            ct = 1 / u
            side = -1
            ca2 = (iv.mpf(val.denominator) ** 2 / (7 * iv.mpf(val.numerator) ** 2)) if 7 * val * val > 1 else None
        elif kind == "t":
            t = iv.mpf(val.numerator) / val.denominator
            r = 1 / iv.sqrt(1 + t * t)
            sn, cs = r, t * r
            X = i_acos(cs)
            ct = t
            tp = None
            side = 1
            ca2 = t * t / 7
        elif kind == "x":
            X = iv.mpf(val)
            sn, cs = iv.sin(X), iv.cos(X)
            ct = cs / sn
            tp = (sn / cs) ** (d - 1)
            side = -1 if i_hi(X) < i_lo(self.pi4) else (1 if i_lo(X) > i_hi(self.pi4) else None)
            if side is None:
                raise Refusal("x node side of pi/4 undecided")
            if i_lo(ct) > i_hi(self.sqrt7):
                ca2 = None
            elif i_hi(ct) < i_lo(self.sqrt7):
                ca2 = ct * ct / 7
            else:
                raise Refusal("x node straddles gamma0/2")
        else:
            raise Refusal(f"unknown node kind {kind}")
        C = i_I(d - 2, X, sn, cs) / self.Zd
        if ca2 is None:
            s = se = iv.mpf(0)
        else:
            sa2 = 1 - ca2
            if not (i_lo(sa2) > 0 and i_lo(ca2) > 0):
                raise Refusal("alpha out of (0, pi/2)")
            ca, sa = iv.sqrt(ca2), iv.sqrt(sa2)
            A = i_acos(ca) if (d - 3) % 2 == 0 else None
            s = i_I(d - 3, A, sa, ca) / self.Wd3
            se = sa ** (d - 2) / ((d - 3) * ca * self.Wd3)
        return dict(side=side, tp=tp, ct=ct, C=C, s=s, se=se)

    def mass(self, a, b):
        iv.prec = self.prec
        d = self.d
        dC = b["C"] - a["C"]
        if a["side"] < 0 and b["side"] <= 0:
            return (b["tp"] - a["tp"]) / ((d - 1) * self.Zd) - dC
        if a["side"] >= 0 and b["side"] > 0:
            return (a["ct"] - b["ct"]) / self.Zd - dC
        if a["side"] < 0 and b["side"] > 0:
            return (1 - a["tp"]) / ((d - 1) * self.Zd) + (1 - b["ct"]) / self.Zd - dC
        raise Refusal("cell order")

    def T_bounds(self):
        return i_lo(self.T), i_hi(self.T)

    lo = staticmethod(i_lo)
    hi = staticmethod(i_hi)


# ---------------------------------------------------------------- staircase on certified per-node data
SUMPREC = 256  # bits for the prefix sums (mpmath iv, outward); inputs are exact mpf endpoints


class Stair:
    def __init__(self, cx, nodes):
        mp.prec = 256
        nd = [cx.node(k, v) for (k, v) in nodes]
        N = len(nd) - 1
        self.N = N
        ns = [cx.mass(nd[j], nd[j + 1]) for j in range(N)]
        self.n_lo, self.n_hi = [], []
        for j, n in enumerate(ns):
            l, h = cx.lo(n), cx.hi(n)
            if h < 0:
                raise Refusal(f"cell {j}: certified n_j < 0 (impossible; engine defect)")
            self.n_lo.append(max(mpf(0), l))  # n_j >= 0 is a fact (integrand >= 0)
            self.n_hi.append(h)
        self.s_lo = [max(mpf(0), cx.lo(x["s"])) for x in nd]
        self.s_hi = [cx.hi(x["s"]) for x in nd]
        self.se_hi = [cx.hi(x["se"]) for x in nd]
        self.max_wn = max(cx.hi(n) - cx.lo(n) for n in ns)
        self.max_ws = max(cx.hi(x["s"]) - cx.lo(x["s"]) for x in nd)
        self.max_wC = max(cx.hi(x["C"]) - cx.lo(x["C"]) for x in nd)
        self.T_lo, self.T_hi = cx.T_bounds()
        iv.prec = SUMPREC
        z = iv.mpf(0)
        self.A_lo, self.A_hi, self.S_hi, self.S_lo, self.Se_hi = [z], [z], [z], [z], [z]
        for j in range(N):
            nl = iv.mpf(self.n_lo[j])
            self.A_lo.append(self.A_lo[-1] + nl)
            self.A_hi.append(self.A_hi[-1] + iv.mpf(self.n_hi[j]))
            self.S_hi.append(self.S_hi[-1] + iv.mpf(self.s_hi[j + 1]) * nl)
            self.S_lo.append(self.S_lo[-1] + iv.mpf(self.s_lo[j]) * nl)
            self.Se_hi.append(self.Se_hi[-1] + iv.mpf(self.se_hi[j + 1]) * nl)

    def _prefix(self, svals, thr, shift):
        p = 0
        while p < self.N and svals[p + shift] < thr:
            p += 1
        return p

    def B_lo(self, k, which="exact", factor=1):
        iv.prec = SUMPREC
        sv, S = (self.s_hi, self.S_hi) if which == "exact" else (self.se_hi, self.Se_hi)
        p = self.N if k == 1 else self._prefix(sv, mpf(1) / ((k - 1) * mpf(factor)), 1)
        return i_lo(1 + k * (self.A_lo[p] - (k - 1) * iv.mpf(factor) * S[p])), p

    def B_hi(self, k):
        iv.prec = SUMPREC
        q = self.N if k == 1 else self._prefix(self.s_lo, mpf(1) / (k - 1), 0)
        if k >= 2:
            # every cell from q on must have F(x_j) <= 0 at its LEFT node; checked directly
            thr = mpf(1) / (k - 1)
            if any(self.s_lo[j] < thr for j in range(q, self.N)):
                raise Refusal("upper staircase: F(x_j) > 0 after the first zero; refused")
        return i_hi(1 + k * (self.A_hi[q] - (k - 1) * self.S_lo[q]))

    def Q_lo(self, k, k2):
        """Two-endpoint reduction: Q(k) = 1 + k sum_{j in J}(1 - (k-1) s_hi(x_{j+1})) n_lo_j with
        J = leading cells with (k2-1) s_hi(x_{j+1}) <= 1. Concave quadratic in k with J fixed, and <= B(d,k)
        for every k (any prefix is valid), so min over [k1,k2] is at an endpoint."""
        iv.prec = SUMPREC
        thr = mpf(1) / (k2 - 1)
        p = 0
        while p < self.N and self.s_hi[p + 1] <= thr:
            p += 1
        return i_lo(1 + k * (self.A_lo[p] - (k - 1) * self.S_hi[p]))


def E(x):
    """mpf in short exponent form (float() would underflow below 1e-308)."""
    return mp.nstr(mpf(x), 2, min_fixed=0, max_fixed=0)


def verdict(Blo, Tup):
    """B_lo(d,k) > T_d, strict. A missing or non-mpf input is FAIL, never a comparison (rule 11)."""
    if not isinstance(Blo, MPF) or not isinstance(Tup, MPF):
        return "FAIL(absent)"
    return "CLEAR" if Blo > Tup else "FAIL"


def main_nodes(M1, M2, ua=Fraction(3779, 10000)):
    """0; M2 cells uniform in u = tan x on [ua, 1] (7 ua^2 < 1, so F = 1 at ua); pi/4;
    M1 cells uniform in t = cot x on [0, 1]; pi/2."""
    assert 7 * ua * ua < 1
    out = [("zero", None)]
    for i in range(M2):
        out.append(("u", ua + (1 - ua) * Fraction(i, M2)))
    out.append(("pi4", None))
    for i in range(1, M1):
        out.append(("t", 1 - Fraction(i, M1)))
    out.append(("pi2", None))
    return out


# ---------------------------------------------------------------- float ruler: ORIGINAL integral by quadrature
def B_quad(d, k):
    t0 = 1 / math.sqrt(7)
    g2 = math.atan(t0)
    lZ = special.betaln((d - 1) / 2, 0.5)

    def sfl(x):
        a = math.acos(min(1.0, t0 / math.tan(x)))
        return 0.5 * special.betainc((d - 2) / 2, 0.5, math.sin(a) ** 2)

    def h(x):
        if x <= 0:
            return 0.0
        lw = -d * math.log(math.cos(x) if x <= math.pi / 4 else math.sin(x))
        lsp = (d - 2) * math.log(math.sin(x)) - lZ
        v = math.exp(lw + lsp) - math.exp(lsp)
        F = 1.0 if x <= g2 else max(0.0, 1 - (k - 1) * sfl(x))
        return k * v * F

    pts = [0.0, g2, math.pi / 4, math.pi / 2]
    if k >= 4:
        xr = optimize.brentq(lambda x: (k - 1) * sfl(x) - 1, g2 + 1e-14, math.pi / 2 - 1e-14, xtol=1e-15)
        pts = sorted([p for p in pts if p < xr] + [xr])
    tot = 0.0
    for a, b in zip(pts[:-1], pts[1:]):
        if b > a:
            v, _ = integrate.quad(h, a, b, limit=1000, epsabs=1e-15, epsrel=1e-13)
            tot += v
    return 1 + tot


def T_float(d):
    return 2 * d / ((d - 1) * math.exp(special.betaln((d - 1) / 2, 0.5)))


def prec_for(d):
    return 256 + d  # bits; enclosure widths are measured and printed per d


# ---------------------------------------------------------------- main per-d run
def run_d(d, M1, M2, ks, out, held, do_quad=True):
    cx = ArbCtx(d, prec_for(d))
    st = Stair(cx, main_nodes(M1, M2))
    T_hi = st.T_hi
    Tf = T_float(d)
    rows = []
    for k in ks:
        Bl, p = st.B_lo(k)
        Bh = st.B_hi(k)
        Ble, _ = st.B_lo(k, "elem")
        Bq = B_quad(d, k) if do_quad else float("nan")
        v = verdict(Bl, T_hi)
        r_lo, r_hi, r_e = Bl / T_hi, Bh / st.T_lo, Ble / T_hi
        rq = Bq / Tf
        contain = ((float(Bl) <= Bq * (1 + 1e-9)) and (Bq <= float(Bh) * (1 + 1e-9))) if do_quad else None
        rows.append(dict(k=k, Bl=Bl, Bh=Bh, Ble=Ble, Bq=Bq, v=v, r_lo=r_lo, r_hi=r_hi, r_e=r_e, rq=rq,
                         contain=contain, p=p))
        out.write(f"ROW d={d} k={k} Blo/T={float(r_lo):.7f} Bhi/T={float(r_hi):.7f} Bquad/T={rq:.7f} "
                  f"cost(quad-lo)/quad={(Bq - float(Bl)) / Bq:.2e} bracket/T={float(r_hi - r_lo):.2e} "
                  f"Belem_lo/T={float(r_e):.6f} contain={'OK' if contain else ('NA' if contain is None else 'VIOLATED')} "
                  f"p={p} V={v}  [B_lo(d,k) > T_d, strict] {held}\n")
    # ---- plants and gates, every invocation ----
    og_bad = 0
    for r in rows:
        if verdict(r["Bl"], r["Bl"] * (1 + mpf("1e-3"))) != "FAIL":
            og_bad += 1
        if verdict(r["Bl"], r["Bl"] * (1 - mpf("1e-3"))) != "CLEAR":
            og_bad += 1
    if og_bad:
        raise SystemExit(f"ORIENTATION GATE FAILED at d={d}: {og_bad} misreads; ABORT")
    out.write(f"PLANT d={d} orientation: T'=B_lo*(1+1e-3) read FAIL and T'=B_lo*(1-1e-3) read CLEAR on all "
              f"{len(rows)} rows (threshold moved by +-1e-3 B_lo) {held}\n")
    Bh2 = st.B_hi(2)
    r2 = Bh2 / st.T_lo
    Bl2, _ = st.B_lo(2)
    out.write(f"PLANT d={d} k=2: Bhi/T={float(r2):.6f} Blo/T={float(Bl2 / T_hi):.6f} "
              f"{'BELOW-1 (as required)' if r2 < 1 else 'NOT-BELOW-1 (PLANT FAILED)'} {held}\n")
    if not r2 < 1:
        raise SystemExit(f"k=2 plant failed at d={d}; ABORT")
    moves = []
    for r in rows:
        Bi, _ = st.B_lo(r["k"], "exact", factor=mpf("1.01"))
        moves.append(float((r["Bl"] - Bi) / T_hi))
    nonpos = sum(1 for m in moves if not m > 0)
    out.write(f"PLANT d={d} s*1.01: lowered B_lo on {len(moves) - nonpos}/{len(moves)} rows (k>=2); move/T "
              f"min={min(moves):.3e} max={max(moves):.3e} {'OK' if nonpos == 0 else 'PLANT FAILED'} {held}\n")
    if nonpos:
        raise SystemExit(f"inflation plant failed at d={d}; ABORT")
    # absence: an x-node whose interval straddles gamma0/2 must raise Refusal (never return a number);
    # the verdict must read FAIL on None and on NaN
    ivc = IvCtx(d, 128)
    old = mp.prec
    mp.prec = 256
    g2 = mp.atan(1 / mp.sqrt(7))
    mp.prec = old
    try:
        ivc.node("x", iv.mpf([g2 - mpf("1e-12"), g2 + mpf("1e-12")]))
        absent_ok = False
    except Refusal:
        absent_ok = True
    absent_v = verdict(None, T_hi)
    absent_v2 = verdict(float("nan"), T_hi)
    out.write(f"PLANT d={d} absence: node straddling gamma0/2 -> {'Refusal raised' if absent_ok else 'NUMBER RETURNED (FAILED)'}; "
              f"verdict(None) -> {absent_v}; verdict(NaN) -> {absent_v2} {held}\n")
    if not absent_ok or absent_v == "CLEAR" or absent_v2 == "CLEAR":
        raise SystemExit(f"absence plant failed at d={d}; ABORT")
    # ---- two-endpoint reduction: greedy coarsest split of [3, kmax] (feasibility is monotone in k2) ----
    kmax = max(ks)
    split = []
    k1 = 3
    while k1 <= kmax:
        if not (st.Q_lo(k1, k1) > T_hi):
            split.append((k1, None))
            k1 += 1
            continue
        k2 = k1
        while k2 + 1 <= kmax and st.Q_lo(k1, k2 + 1) > T_hi and st.Q_lo(k2 + 1, k2 + 1) > T_hi:
            k2 += 1
        split.append((k1, k2))
        k1 = k2 + 1
    sp_txt = " U ".join(f"[{a},{b}]" if b is not None else f"FAIL@{a}" for a, b in split)
    whole = st.Q_lo(3, kmax) > T_hi and st.Q_lo(kmax, kmax) > T_hi
    whole_d = st.Q_lo(3, d) > T_hi and st.Q_lo(d, d) > T_hi
    out.write(f"SPLIT d={d} certified two-endpoint split of [3,{kmax}]: {sp_txt}  ({len(split)} range(s)); "
              f"[3,{kmax}] alone: {'YES' if whole else 'NO'}; [3,{d}] alone: {'YES' if whole_d else 'NO'} "
              f"[Q(k1) > T_d and Q(k2) > T_d, strict] {held}\n")
    body = [r for r in rows if r["k"] >= 3]
    mn = min(body, key=lambda r: r["r_lo"])
    fails = [r["k"] for r in body if r["v"] != "CLEAR"]
    mne = min(body, key=lambda r: r["r_e"])
    fails_e = [r["k"] for r in body if not r["r_e"] > 1]
    worst_rel = max((r["Bq"] - float(r["Bl"])) / r["Bq"] for r in rows) if do_quad else float("nan")
    rel_k3 = [(r["Bq"] - float(r["Bl"])) / r["Bq"] for r in rows if r["k"] == 3][0] if do_quad else float("nan")
    ncont = sum(1 for r in rows if r["contain"] is False)
    out.write(f"DSUM d={d} kmax={kmax} min_k Blo/T={float(mn['r_lo']):.7f}@k={mn['k']} (quad {mn['rq']:.7f}) "
              f"fails={fails if fails else 'NONE'} allclear_3..d={'YES' if not [k for k in fails if k <= d] else 'NO'} "
              f"elem: min={float(mne['r_e']):.6f}@k={mne['k']} fails_elem={len(fails_e)} "
              f"rel_cost(quad-lo)/quad: k=3 {rel_k3:.2e} worst {worst_rel:.2e} containment_violations={ncont}/{len(rows)} "
              f"max_width n={E(st.max_wn)} s={E(st.max_ws)} C={E(st.max_wC)} "
              f"rec-vs-beta: max|mid diff| s={E(cx.max_disc_s)} C={E(cx.max_disc_C)} "
              f"(max width rec/beta: s {E(cx.max_w_rec_s)}/{E(cx.max_w_beta_s)} "
              f"C {E(cx.max_w_rec_C)}/{E(cx.max_w_beta_C)}; {cx.nbeta} s-nodes, all overlapped) "
              f"N_cells={st.N} {held}\n")
    out.flush()


# ---------------------------------------------------------------- cross-backend ruler
def run_xcheck(ds, M1, M2, out, held):
    for d in ds:
        nodes = main_nodes(M1, M2)
        sa = Stair(ArbCtx(d, prec_for(d)), nodes)
        si = Stair(IvCtx(d, prec_for(d)), nodes)
        worst = mpf(0)
        ks = (2, 3, 4, 10, 27, 45, d)
        for k in ks:
            ba, _ = sa.B_lo(k)
            bi, _ = si.B_lo(k)
            worst = max(worst, abs(ba - bi) / sa.T_hi)
        out.write(f"XCHK d={d} arb(recursion+beta, intersected) vs mpmath-iv(recursion only) on identical nodes: "
                  f"max |B_lo diff|/T over k in {sorted(set(ks))} = {E(worst)}; |T_hi diff|/T = "
                  f"{E(abs(sa.T_hi - si.T_hi) / sa.T_hi)}; max widths n arb {E(sa.max_wn)} iv {E(si.max_wn)} "
                  f"{held}\n")
        out.flush()


# ---------------------------------------------------------------- item 3b: smallest M with B_lo(d,3) > T_d
def float_stair(d, xs, k, elem=False):
    t0 = 1 / math.sqrt(7)
    g2 = math.atan(t0)
    lZ = special.betaln((d - 1) / 2, 0.5)
    Z = math.exp(lZ)
    lW3 = special.betaln((d - 2) / 2, 0.5)

    def C(x):
        return 0.5 * special.betainc((d - 1) / 2, 0.5, math.sin(x) ** 2)

    def s(x):
        if x <= g2:
            return 0.0
        ca = t0 / math.tan(x)
        if elem:
            sa = math.sqrt(max(0.0, 1 - ca * ca))
            return math.exp((d - 2) * math.log(sa) - lW3) / ((d - 3) * ca)
        return 0.5 * special.betainc((d - 2) / 2, 0.5, 1 - ca * ca)

    def P(x):
        if x <= math.pi / 4:
            return math.tan(x) ** (d - 1) / ((d - 1) * Z)
        return 1 / ((d - 1) * Z) + (1 - 1 / math.tan(x)) / Z

    tot, prev = 0.0, 0.0
    for x in xs:
        if not (0 < x < math.pi / 2) or x <= prev:
            return -1e9
        n = P(x) - P(prev) - (C(x) - C(prev))
        tot += max(0.0, 1 - (k - 1) * s(x)) * max(0.0, n)
        prev = x
    return 1 + k * tot


def opt_nodes(d, M, k=3, elem=False, restarts=6):
    best = (-1e9, None)
    rng = np.random.default_rng(12345 + d * 97 + M + (7 if elem else 0))
    for r in range(restarts):
        hi_x = 1.15 + 0.15 * rng.random() if r else 1.25
        lo_x = 0.6 + 0.2 * rng.random() if r else 0.7
        init = np.linspace(lo_x, hi_x, M) if M > 1 else np.array([hi_x])
        z0 = np.log(np.diff(np.concatenate([[0.0], init])))

        def f(z):
            xs = np.cumsum(np.exp(z))
            if xs[-1] >= math.pi / 2:
                return 1e9
            return -float_stair(d, list(xs), k, elem)

        res = optimize.minimize(f, z0, method="Nelder-Mead",
                                options=dict(maxiter=3000 * M, xatol=1e-9, fatol=1e-12))
        if -res.fun > best[0]:
            best = (-res.fun, list(np.cumsum(np.exp(res.x))))
    return best


def certify_nodes(d, xs, k=3):
    """certified B_lo(d,k) on {0} U xs U {pi/2}; the cell ending at pi/2 has F(pi/2) = 0 at k = 3."""
    cx = ArbCtx(d, prec_for(d))
    nodes = [("zero", None)] + [("x", mpf(float(x))) for x in xs] + [("pi2", None)]
    st = Stair(cx, nodes)
    Bl, _ = st.B_lo(k)
    Ble, _ = st.B_lo(k, "elem")
    return Bl / st.T_hi, Ble / st.T_hi


def run_minM(ds, out, held, Mmax=40):
    for d in ds:
        for elem in (False, True):
            found = None
            tag = "elem" if elem else "exact"
            for M in range(1, Mmax + 1):
                fv, xs = opt_nodes(d, M, 3, elem)
                if fv / T_float(d) <= 1:
                    out.write(f"MINM d={d} s={tag} M={M} float-opt B_stair(d,3)/T={fv / T_float(d):.6f} (not above 1; not certified) {held}\n")
                    continue
                try:
                    r, re_ = certify_nodes(d, xs)
                    rr = re_ if elem else r
                    vv = "CLEAR" if rr > 1 else "FAIL"
                except Refusal as e:
                    rr, vv = mpf(0), f"REFUSED({e})"
                out.write(f"MINM d={d} s={tag} M={M} float-opt={fv / T_float(d):.6f} certified Blo(d,3)/T={float(rr):.6f} {vv} "
                          f"nodes_deg=[{', '.join(f'{x * 180 / math.pi:.4f}' for x in xs)}] {held}\n")
                out.flush()
                if vv == "CLEAR":
                    found = M
                    break
            out.write(f"MINMSUM d={d} s={tag} smallest M (steps; the cell ending at pi/2 contributes 0 at k=3) with certified "
                      f"B_lo(d,3) > T_d: {found if found else f'>{Mmax}'} {held}\n")
            out.flush()


# ---------------------------------------------------------------- aggregator
def run_agg(pattern, out):
    files = sorted(glob.glob(pattern))
    hashes, dsum, splits, rows, k2vals, infl = {}, {}, {}, {}, {}, []
    plants = {"orientation": 0, "k=2": 0, "s*1.01": 0, "absence": 0}
    for fn in files:
        txt = open(fn).read().splitlines()
        if not txt or txt[-1].strip() != "# END":
            raise SystemExit(f"REFUSE: {fn} has no '# END' terminal line")
        h = [l for l in txt if l.startswith("# ENGINE-CONTENT-HASH")]
        hashes.setdefault(h[0].split()[-1] if h else "MISSING", []).append(os.path.basename(fn))
        for l in txt:
            if l.startswith("DSUM"):
                dsum[int(re.search(r"d=(\d+)", l).group(1))] = l
            elif l.startswith("SPLIT"):
                splits[int(re.search(r"d=(\d+)", l).group(1))] = l
            elif l.startswith("ROW"):
                m = re.search(r"d=(\d+) k=(\d+) Blo/T=([\d.]+) .*Bquad/T=([\d.]+) .*V=(\w+)", l)
                rows[(int(m.group(1)), int(m.group(2)))] = (float(m.group(3)), float(m.group(4)), m.group(5))
            elif l.startswith("PLANT"):
                for key in plants:
                    if f" {key}" in l:
                        plants[key] += 1
                if " k=2:" in l:
                    k2vals[int(re.search(r"d=(\d+)", l).group(1))] = float(re.search(r"Bhi/T=([\d.]+)", l).group(1))
                if "s*1.01" in l:
                    infl.append(float(re.search(r"min=([\d.e+-]+)", l).group(1)))
    out.write(f"# AGGREGATE over glob {pattern}: {len(files)} files\n")
    for h, fs in hashes.items():
        out.write(f"# ENGINE-CONTENT-HASH SET POOLED: {h}: {len(fs)} file(s)\n")
    if len(hashes) != 1:
        raise SystemExit("REFUSE: shards from differing engine hashes")
    ds = sorted(dsum)
    out.write(f"# d covered: {len(ds)} values, {ds[0]}..{ds[-1]}; missing in [30,200]: "
              f"{[d for d in range(30, 201) if d not in dsum] or 'none'}\n")
    out.write(f"# plant lines present (one of each kind per d expected, {len(ds)} d): {plants}\n")
    out.write(f"# k=2 plant certified Bhi/T over d: {min(k2vals.values()):.4f} .. {max(k2vals.values()):.4f} (every d < 1)\n")
    out.write(f"# s*1.01 inflation: smallest per-d min move/T = {min(infl):.3e} (every row moved down)\n")
    nrows = len(rows)
    fails = sorted((d, k) for (d, k), v in rows.items() if k >= 3 and v[2] != "CLEAR")
    fd = {}
    for d, k in fails:
        fd.setdefault(d, []).append(k)
    out.write(f"# ROW records pooled: {nrows}\n")
    out.write("# FAILING (d,k), k>=3: " + ("; ".join(f"d={d}: k={min(v)}..{max(v)} ({len(v)} values, contiguous={max(v) - min(v) + 1 == len(v)})" for d, v in fd.items()) or "NONE") + "\n")
    for label, top in (("[3, d]", lambda d: d), ("[3, max(d,45)]", lambda d: max(d, 45))):
        allk = set(d for d in ds if all(rows[(d, k)][2] == "CLEAR" for k in range(3, top(d) + 1)))
        first = next((d for d in ds if all(e in allk for e in ds if e >= d)), None)
        out.write(f"# first d from which EVERY k in {label} clears (for every covered d onward): {first}\n")
    out.write("# per-d: min over k in [3, max(d,45)] of certified B_lo/T (arg), elementary-cap variant, staircase cost, split\n")
    for d in ds:
        m = re.search(r"min_k Blo/T=([\d.]+)@k=(\d+) \(quad ([\d.]+)\)", dsum[d])
        sp = re.search(r"split of \[3,\d+\]: (.*?)  \(", splits[d]).group(1)
        el = re.search(r"elem: min=([\d.]+)@k=(\d+) fails_elem=(\d+)", dsum[d])
        cst = re.search(r"k=3 ([\d.e+-]+) worst ([\d.e+-]+)", dsum[d])
        out.write(f"AGG d={d:4d} minBlo/T={m.group(1)}@k={m.group(2):>3s} (quad {m.group(3)})  elem_min={el.group(1)}@k={el.group(2):>3s} "
                  f"elem_fails={el.group(3):>3s}  relcost k=3 {cst.group(1)} worst {cst.group(2)}  split={sp}\n")
    out.write("# END\n")


def parse_ds(s):
    ds = []
    for part in s.split(","):
        if "-" in part:
            x, y = part.split("-")
            ds += list(range(int(x), int(y) + 1))
        elif part:
            ds.append(int(part))
    return ds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="main", choices=["main", "trend", "minM", "xcheck", "agg"])
    ap.add_argument("--ds", default="30")
    ap.add_argument("--M1", type=int, default=12000)
    ap.add_argument("--M2", type=int, default=4000)
    ap.add_argument("--out", required=True)
    ap.add_argument("--glob", default="")
    ap.add_argument("--noquad", action="store_true")
    ap.add_argument("--wallcap", type=float, default=3600.0, help="safety cap (s); logged to stderr only")
    a = ap.parse_args()
    t_start = time.time()
    H = content_hash()
    with open(a.out, "w") as out:
        out.write(f"# alldh1_fwrow_cert.py --mode {a.mode}   ENGINE: chain/alldh1_fwrow_cert.py\n")
        out.write(f"# ENGINE-CONTENT-HASH {H}\n")
        out.write("# (sha256[:16] of the engine file; NO project-local imports -- python-flint 0.9 (arb), mpmath, numpy, scipy)\n")
        out.write("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum (rule 5).\n")
        if a.mode == "agg":
            run_agg(a.glob, out)
            return
        ds = parse_ds(a.ds)
        out.write("# Tested inequality, in words: the certified lower staircase B_lo(d,k) EXCEEDS T_d = 2kappa_{d-1}/kappa_d, "
                  "STRICTLY (V=CLEAR iff the lower end of B_lo > the upper end of the T_d ball).\n")
        out.write(f"# HELD: gamma0=arccos(3/4) (tan(gamma0/2)=1/sqrt7 exact), L=2 (w2=min(sec,csc)^d), c=1; "
                  f"nodes (modes main/trend/xcheck): 0, M2={a.M2} cells uniform in u=tan x on [0.3779,1], pi/4, M1={a.M1} cells "
                  f"uniform in t=cot x on [0,1], pi/2; arb prec bits = 256+d; prefix sums 256-bit iv; d list = {a.ds}\n")
        out.write("# Columns: Blo/T certified lower; Bhi/T certified upper (upper staircase); Bquad/T float scipy quadrature of "
                  "the ORIGINAL integral (ruler, no staircase); cost = (Bquad - B_lo)/Bquad, the staircase reduction's cost; "
                  "Belem_lo/T certified lower with the elementary cap bound in place of s; contain: B_lo <= Bquad <= B_hi.\n")
        if a.mode == "minM":
            held = "|held:g0=acos(3/4),L=2,k=3,prec=256+d,opt=NelderMead-6restarts,cell-ending-at-pi/2-contributes-0"
            run_minM(ds, out, held)
        elif a.mode == "xcheck":
            held = f"|held:g0=acos(3/4),L=2,M1={a.M1},M2={a.M2},ua=0.3779,prec=256+d"
            run_xcheck(ds, a.M1, a.M2, out, held)
        else:
            for d in ds:
                ks = sorted(set([2, 3, 4, 5, 10, 45, d // 2, d])) if a.mode == "trend" else list(range(2, max(d, 45) + 1))
                held = f"|held:g0=acos(3/4),L=2,M1={a.M1},M2={a.M2},ua=0.3779,prec={prec_for(d)}b"
                t0 = time.time()
                run_d(d, a.M1, a.M2, ks, out, held, do_quad=not a.noquad)
                print(f"[log] d={d} done in {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
                if time.time() - t_start > a.wallcap:
                    print(f"[log] SAFETY WALL CAP {a.wallcap}s fired after d={d}; results file left WITHOUT '# END'",
                          file=sys.stderr, flush=True)
                    return
        out.write("# END\n")


if __name__ == "__main__":
    main()
