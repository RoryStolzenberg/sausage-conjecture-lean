#!/usr/bin/env python3
"""chain/smalldesign2_lcds.py -- LANE LCDS, agent smalldesign2.  THE CERTIFICATE ENGINE.

Commissioned by chain/smalldesign1_SMALLDESIGN.md sec 3 (registry shard
chain/registry.d/lcds-engine--smalldesign2.md, written before this file).  It certifies
Theorem LCDS on the small-arity residue m in [4, r(d)], d in [5, 13].

THE OBJECT.  Cell: unit directions eta_1..eta_m, norms r_j >= L_min >= 2,
a_j(u) = <u, eta_j>, A = max_j a_j, K = min(min_j r_j/(2 a_j), (1-A^2)^{-1/2}, sqrt2)
on {A > 0}, obtuse value 1 on {A <= 0}, theta = sigma{A <= 0}.

LEMMA LC (design sec 2.1, an identity):
    E[K^d; A>0] = (1-theta) + Ints,
    Ints = int_1^{sqrt2} d v^{d-1} [ U_big(v) - U_small(v) ] dv,
    U_big(v)   = sigma( union_j cap(eta_j, b(v)) ),   b(v) = arcsin(1/v),
    U_small(v) = sigma( union_j cap(eta_j, a_j(v)) ), a_j(v) = arccos(min(1, r_j/(2v))).

THEOREM LCDS (design sec 2.3): Dawson-Sankoff on U_big from (S1, S2), Boole on U_small.
THE VERDICTS, with (1-theta) CANCELLED (this lane's reading; see the report sec 2):
    FLAT (theta = 0):  Ints_lo >= T(d) - 1.
    POINTED:           Ints_lo >= (1 - theta_lo)(T(d) - 1)   for any certified theta_lo <= theta.
Both are statements about Ints alone.  EQUALITY CASE: the antipodal pair at norms 2 gives
Ints = 2 s_d(2) = T(d) - 1 exactly (ruler R1).

THE THREE CERTIFIED TABLES.  With y := 1 - 1/v^2 in [0, 1/2] (v in [1, sqrt2]),
d v^{d-1} dv = (d/2)(1-y)^{-(d+2)/2} dy, and with p = (d-1)/2, q = 1/2:
    sigma_cap(b(v))       = (1/2) I_{1-y}(p, q),
    sigma_cap(a_r(v))     = (1/2) I_{1-(r/2)^2 (1-y)}(p, q)   ((r/2)^2(1-y) <= 1, else 0),
    lens_d(b(v), gamma)   = (1/pi) int_{gamma/2}^{pi/2} (1 - y/cos^2 psi)_+^{(d-2)/2} dpsi.
Hence, per v-BAND (a y-interval),
    Cb[band]        = int_band d v^{d-1} sigma_cap(b(v)) dv                  (needs a LOWER bound),
    Lam[band](g)    = int_band d v^{d-1} lens_d(b(v), g) dv                  (needs an UPPER bound),
    Ssm[band](r)    = int_band d v^{d-1} sigma_cap(a_r(v)) dv                (needs an UPPER bound),
and Lam[band](g) is a TAIL integral in psi, so ONE psi-sweep gives the whole gamma table by a
suffix sum.  s_d(r) = sum_band (Cb - Ssm(r)).

THE CORNER EVALUATION.  Dawson-Sankoff is applied with an INTEGER k CHOSEN PER BAND (valid:
the pointwise inequality holds at every v for every integer k >= 1), together with the trivial
floor U_big >= sigma_cap(b) (one cap) and U_big >= 0:
    Ints_lo = sum_band [ max( 0, Cb_lo, max_k [ 2 m Cb_lo/(k+1) - 2 SLam_hi/(k(k+1)) ] ) - SSsm_hi ].
k = 1 is Bonferroni-2, i.e. the design's separable form (v): sum_j s_d(r_j) - sum_{i<j} Lam(gamma_ij).
The per-band k and the one-cap floor are this engine's two additions to the design; both are
sound pointwise and both are priced against the global-k value in every result line.

ARITHMETIC (n3r1 sec 3.3's clauses, adapted).  mpmath dps 40 for T(d) and for the betainc
CROSS-CHECK; scipy.special.betainc (float) for the table itself, every elementary result
inflated OUTWARD by INFL_REL relative + INFL_ABS absolute, every array sum by its length times
the same, and every table entry carried as an (lo, hi) PAIR so the enclosure width is printed
rather than assumed.  HELD AND PRINTED IN EVERY RESULT LINE (rule 19): d, m, class, L_min, cap
reading, NB, NS, NPSI, NR, k range, tree width, theta method, DS/one-cap flags, INFL_REL,
INFL_ABS, and the plant flags.

RULERS (rule 7), all run on every row, ABORT on a miss -- see run_rulers().
NOT certified here and stated as such: nothing uses a Monte-Carlo number in a certified path.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import sys
import time

import numpy as np
from scipy import special as sps

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

SQRT2 = math.sqrt(2.0)
SQRT8 = math.sqrt(8.0)

# --- outward inflation (held settings) --------------------------------------------------
INFL_REL = 1e-13     # >> 2^-52; covers a few ulp of every libm/scipy elementary result
INFL_ABS = 1e-25
BETAINC_ASSUMED_REL = 1e-12   # scipy betainc accuracy assumption, CROSS-CHECKED against mpmath


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    files = [os.path.abspath(__file__)]
    for mod in ("smalldesign1_probe", "smalldesign1_ds", "soakstock6_remsearch_v2"):
        p = os.path.join(HERE, mod + ".py")
        if os.path.exists(p):
            files.append(p)
    for f in sorted(files):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def lo_(x, n=1.0):
    x = np.asarray(x, dtype=np.float64)
    return x - np.abs(x) * (n * INFL_REL) - n * INFL_ABS


def hi_(x, n=1.0):
    x = np.asarray(x, dtype=np.float64)
    return x + np.abs(x) * (n * INFL_REL) + n * INFL_ABS


def sum_lo(a, axis=-1):
    n = a.shape[axis]
    return lo_(np.sum(a, axis=axis), n + 2.0)


def sum_hi(a, axis=-1):
    n = a.shape[axis]
    return hi_(np.sum(a, axis=axis), n + 2.0)


def T_of(d):
    """T(d) = 2 kappa_{d-1}/kappa_d = 2 Gamma(d/2+1)/(sqrt(pi) Gamma((d+1)/2)), (lo, hi)."""
    from mpmath import mp, mpf, gamma, sqrt, pi
    mp.dps = 40
    v = 2 * gamma(mpf(d) / 2 + 1) / (sqrt(pi) * gamma((mpf(d) + 1) / 2))
    f = float(v)
    return lo_(f, 4.0), hi_(f, 4.0)


def sigma_cap_cos(s, d):
    """sigma(cap of angular radius arccos(s)) on S^{d-1}, s = cos(radius) in [0, 1]; (lo, hi).

    = (1/2) I_{1-s^2}((d-1)/2, 1/2).  s < 0 (radius > 90 deg) is not used by this engine.
    """
    s = np.asarray(s, dtype=np.float64)
    x = np.clip(1.0 - s * s, 0.0, 1.0)
    val = 0.5 * sps.betainc((d - 1) / 2.0, 0.5, x)
    n = BETAINC_ASSUMED_REL / INFL_REL + 4.0
    return lo_(val, n), hi_(val, n)


def sigma_cap_ang(rho, d):
    """sigma(cap of angular radius rho in RADIANS), rho in [0, pi/2]; (lo, hi)."""
    rho = np.asarray(rho, dtype=np.float64)
    s = np.cos(np.clip(rho, 0.0, math.pi / 2))
    return sigma_cap_cos(lo_(s, 4.0), d)[0], sigma_cap_cos(hi_(s, 4.0), d)[1]


# ============================================================ TABLES
_TABLE_UID = itertools.count(1)          # see Tables.uid


class Tables:
    """Certified (lo, hi) tables for one d.  All quantities are per v-BAND."""

    def __init__(self, d, NB=16, NS=512, NPSI=20000, NR=1201, plant_lens=1.0, plant_cap=1.0,
                 verbose=False):
        # `uid` is a PROCESS-UNIQUE, NEVER-REUSED identity for this table, and it is
        # what every downstream memo keys on.  The obvious candidate, `id(tb)`, is the
        # CPython object ADDRESS, which is reused once a Tables is freed -- so a memo
        # keyed on it does not identify the TABLE, it identifies whatever object
        # currently occupies that address.  Two tables built in one process, the first
        # freed before the second, can therefore share a key, and the second is handed
        # the first's cached vectors.  That is not hypothetical: a d = 6 small-side
        # vector was returned at d = 7, inflating I_lo by +0.007109 T in the UNSOUND
        # direction (the bound is Sigma_b (best[b] - SS[b]), so an SS that is too small
        # makes I_lo too large).
        #
        # A counter is used rather than a tuple of the content parameters because it
        # needs no enumeration to be correct: a content key is only as good as the list
        # of fields someone remembered to put in it, and a field left out reintroduces
        # exactly this defect while looking correct.  The cost is that two tables with
        # identical content no longer share a cache, which is a missed optimisation and
        # never a wrong answer.
        self.uid = next(_TABLE_UID)
        # The content signature, for provenance lines and for anything that needs to
        # ask whether two tables hold the same numbers.  Every array below is derived
        # from exactly these parameters, so equal signature implies equal content.
        # It is DIAGNOSTIC: `uid` alone is what keys the memos.
        self.ident = (d, NB, NS, NPSI, NR, plant_lens, plant_cap)
        self.d = d
        self.NB, self.NS, self.NPSI, self.NR = NB, NS, NPSI, NR
        self.plant_lens, self.plant_cap = plant_lens, plant_cap
        self.T_lo, self.T_hi = T_of(d)
        t0 = time.time()
        self._build_y()
        self._build_cb_ssm()
        self._build_lambda()
        self._build_couplings()
        self.build_seconds = time.time() - t0
        if verbose:
            print(f"# tables d={d} built in {self.build_seconds:.1f}s", flush=True)

    # -- the y grid: y = 1 - 1/v^2 in [0, 1/2], NB bands of NS panels each
    def _build_y(self):
        d = self.d
        NY = self.NB * self.NS
        self.y = np.linspace(0.0, 0.5, NY + 1)
        self.h = 0.5 / NY
        ylo, yhi = self.y[:-1], self.y[1:]
        self.ylo, self.yhi = ylo, yhi
        # w(y) = (d/2)(1-y)^{-(d+2)/2}, increasing in y
        self.w_lo = lo_((self.d / 2.0) * (1.0 - ylo) ** (-(d + 2) / 2.0), 6.0)
        self.w_hi = hi_((self.d / 2.0) * (1.0 - yhi) ** (-(d + 2) / 2.0), 6.0)

    def _band(self, arr):
        """(NY,) -> (NB, NS)."""
        return arr.reshape(self.NB, self.NS)

    def _build_cb_ssm(self):
        d = self.d
        # sigma_cap(b(v)) = (1/2) I_{1-y}(p, q); decreasing in y.  s = cos b = sqrt(y).
        cb_at_lo = sigma_cap_cos(np.sqrt(self.ylo), d)   # value at y_lo  (larger)
        cb_at_hi = sigma_cap_cos(np.sqrt(self.yhi), d)   # value at y_hi  (smaller)
        pc = self.plant_cap
        panel_lo = self.w_lo * (pc * cb_at_hi[0]) * self.h
        panel_hi = self.w_hi * (pc * cb_at_lo[1]) * self.h
        self.Cb_lo = sum_lo(self._band(panel_lo), axis=1)
        self.Cb_hi = sum_hi(self._band(panel_hi), axis=1)
        # Ssm(r): sigma_cap(a_r(v)) = (1/2) I_{1-(r/2)^2(1-y)}(p,q), increasing in y.
        self.rgrid = np.linspace(2.0, SQRT8, self.NR)
        Ssm_lo = np.zeros((self.NB, self.NR))
        Ssm_hi = np.zeros((self.NB, self.NR))
        for i, r in enumerate(self.rgrid):
            c = (r / 2.0) ** 2
            s_lo = np.sqrt(np.clip(c * (1.0 - self.yhi), 0.0, None))   # cos radius at y_hi (small)
            s_hi = np.sqrt(np.clip(c * (1.0 - self.ylo), 0.0, None))
            v_hi = np.where(s_lo >= 1.0, 0.0, sigma_cap_cos(np.minimum(s_lo, 1.0), d)[1])
            v_lo = np.where(s_hi >= 1.0, 0.0, sigma_cap_cos(np.minimum(s_hi, 1.0), d)[0])
            Ssm_hi[:, i] = sum_hi(self._band(self.w_hi * (pc * v_hi) * self.h), axis=1)
            Ssm_lo[:, i] = sum_lo(self._band(self.w_lo * (pc * v_lo) * self.h), axis=1)
        self.Ssm_lo, self.Ssm_hi = Ssm_lo, Ssm_hi
        self.Ssm_col = Ssm_hi.sum(axis=0)

    def _build_lambda(self):
        """Lam[band](gamma) as a suffix sum over psi-panels; gamma_j = 2 psi_j."""
        d, NP = self.d, self.NPSI
        self.hpsi = (math.pi / 2.0) / NP
        self.dgam = 2.0 * self.hpsi
        pe = (d - 2) / 2.0
        Lhi = np.zeros((self.NB, NP))
        Llo = np.zeros((self.NB, NP))
        CH = 400
        for a in range(0, NP, CH):
            b = min(NP, a + CH)
            psi_lo = np.arange(a, b) * self.hpsi
            psi_hi = psi_lo + self.hpsi
            c_hi = np.cos(psi_lo) ** 2          # largest c on the panel  -> upper bound
            c_lo = np.cos(psi_hi) ** 2
            # upper: y at panel LOW end, weight at panel HIGH end
            z_hi = np.clip(1.0 - self.ylo[None, :] / np.maximum(c_hi[:, None], 1e-300), 0.0, None)
            g_hi = z_hi ** pe
            ph = (self.w_hi[None, :] * g_hi) * self.h
            z_lo = np.clip(1.0 - self.yhi[None, :] / np.maximum(c_lo[:, None], 1e-300), 0.0, None)
            g_lo = z_lo ** pe
            pl = (self.w_lo[None, :] * g_lo) * self.h
            ph = hi_(ph, 8.0).reshape(b - a, self.NB, self.NS)
            pl = lo_(pl, 8.0).reshape(b - a, self.NB, self.NS)
            Lhi[:, a:b] = (sum_hi(ph, axis=2) * (self.hpsi / math.pi)).T
            Llo[:, a:b] = (sum_lo(pl, axis=2) * (self.hpsi / math.pi)).T
        pl_ = self.plant_lens
        # suffix sums: Lam[b, j] = sum_{p >= j} panel[b, p]; index NP == 0 (gamma >= 180 deg)
        self.Lam_hi = np.zeros((self.NB, NP + 1))
        self.Lam_lo = np.zeros((self.NB, NP + 1))
        self.Lam_hi[:, :NP] = hi_(np.cumsum(Lhi[:, ::-1], axis=1)[:, ::-1] * pl_, NP + 2.0)
        self.Lam_lo[:, :NP] = lo_(np.cumsum(Llo[:, ::-1], axis=1)[:, ::-1] * pl_, NP + 2.0)

    # -- gamma lookups -----------------------------------------------------------------
    def r_idx(self, r):
        i = int(math.floor((min(max(r, 2.0), SQRT8) - 2.0) / (self.rgrid[1] - self.rgrid[0])))
        return max(0, min(i, self.NR - 1))

    def lam_hi(self, gamma):
        """UPPER bound on Lam[band](g) for every g >= gamma (radians).  -> (NB,)"""
        j = int(math.floor(max(0.0, gamma) / self.dgam))
        j = min(j, self.NPSI)
        return self.Lam_hi[:, j]

    def lam_idx(self, gamma):
        return min(int(math.floor(max(0.0, gamma) / self.dgam)), self.NPSI)

    def ssm_hi(self, r):
        """UPPER bound on Ssm[band](r') for every r' >= r.  -> (NB,)"""
        i = int(math.floor((min(max(r, 2.0), SQRT8) - 2.0) / (self.rgrid[1] - self.rgrid[0])))
        i = max(0, min(i, self.NR - 1))
        return self.Ssm_hi[:, i]

    # -- the two circuit couplings (design sec 2.7), precomputed as functions of g0 ------
    def _build_couplings(self):
        """M2[band](g0) = max_{g in [g0, pi-g0]} (Lam(g) + Lam(pi-g))     (antipodal circuit)
           M3[band](g0) = max over g1+g2+g3 = 2pi, g_i in [g0, pi] of sum Lam(g_i)  (planar triple)
        Both are computed on the fine gamma grid with a ONE-CELL outward shift, and both are
        non-increasing in g0, so they are stored as running maxima indexed by the g0 cell."""
        NP = self.NPSI
        jpi = self.lam_idx(math.pi)          # index of gamma = 180 deg
        # ---- M2: h(g) = Lam(g) + Lam(pi - g), symmetric about 90 deg; max over [g0, 90 deg]
        j = np.arange(0, jpi + 1)
        jc = np.clip(jpi - j - 1, 0, NP)     # index of (pi - g) shifted one cell DOWN (outward)
        H = self.Lam_hi[:, np.clip(j, 0, NP)] + self.Lam_hi[:, jc]
        half = jpi // 2
        M2 = np.zeros((self.NB, jpi + 1))
        run = H[:, half].copy()
        for i in range(half, -1, -1):
            run = np.maximum(run, H[:, i])
            M2[:, i] = run
        M2[:, half:] = M2[:, half][:, None]
        self.M2 = hi_(M2, 4.0)
        self.M2_jmax = jpi
        # ---- PG[Gc]: the SPHERICAL TRIANGLE INEQUALITY coupling for a FREE claimant.  If a
        # circuit pair (a, b) has gamma_ab >= Gc, then every other claimant j has
        # gamma_ja + gamma_jb >= gamma_ab >= Gc, so Lam(gamma_ja) + Lam(gamma_jb) is at most
        #     PG(Gc, g0) = max_{gamma in [g0, Gc - g0]} [ Lam(gamma) + Lam(Gc - gamma) ]
        # (non-increasing in Gc because Lam is non-increasing, so the WEAKEST admissible Gc is
        # the sound one), and 2 Lam(g0) when g0 > Gc/2.  Same running-max construction as M2.
        # ---- M3(S): max of Lam(g1)+Lam(g2)+Lam(g3) over g_i in [g0, 180 deg] with sum g_i = S.
        # S = 360 deg is the COPLANAR TRIPLE ITSELF (its three planar gaps sum to 360 deg and each
        # pair angle equals a gap).  S = 180 deg is a FREE CLAIMANT against that triple: the three
        # spherical triangle inequalities gamma_ja + gamma_jb >= gamma_ab, summed, give
        # gamma_j1 + gamma_j2 + gamma_j3 >= (360 deg)/2 = 180 deg.  Lam is non-increasing, so the
        # maximum sits on the smallest admissible sum and enlarging S only lowers it.
        self.M3S = {}
        for S in (2 * math.pi, math.pi):
            self.M3S[round(S, 9)] = self._couple3(S)
        self.PG = {}
        for Gc in (math.pi, math.radians(120.0), math.pi / 2) + tuple(
                math.acos(-1.0 / (ss - 1.0)) for ss in range(4, 9)):
            self.PG[round(Gc, 9)] = self._couple2(Gc)

    def _couple3(self, S):
        NP = self.NPSI
        step = math.radians(0.25)
        gs = np.arange(0.0, math.pi + 1e-12, step)
        n = len(gs)
        I1, I2 = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
        g1, g2 = gs[I1], gs[I2]
        g3 = S - g1 - g2
        ok = (g3 >= 0.0) & (g3 <= math.pi + 1e-12)
        mn = np.minimum(np.minimum(g1, g2), np.where(ok, g3, math.pi))
        idx = lambda g: np.clip(((g - step) / self.dgam).astype(np.int64), 0, NP)
        vals = (self.Lam_hi[:, idx(g1)] + self.Lam_hi[:, idx(g2)]
                + self.Lam_hi[:, idx(np.where(ok, g3, math.pi))])
        mnf, valsf = mn[ok].ravel(), vals[:, ok].reshape(self.NB, -1)
        order = np.argsort(mnf)
        mns, vs = mnf[order], valsf[:, order]
        suf = np.maximum.accumulate(vs[:, ::-1], axis=1)[:, ::-1]
        return mns, hi_(suf, 4.0)

    def _couple2(self, Gc):
        NP = self.NPSI
        jG = self.lam_idx(Gc)
        j = np.arange(0, jG + 1)
        jc = np.clip(jG - j - 1, 0, NP)
        H = self.Lam_hi[:, np.clip(j, 0, NP)] + self.Lam_hi[:, jc]
        half = jG // 2
        M = np.zeros((self.NB, jG + 1))
        run = H[:, half].copy()
        for i in range(half, -1, -1):
            run = np.maximum(run, H[:, i])
            M[:, i] = run
        M[:, half:] = M[:, half][:, None]
        return hi_(M, 4.0), jG

    def pg(self, Gc, g0):
        M, jG = self.PG[round(Gc, 9)]
        if g0 > Gc / 2.0:
            return hi_(2.0 * self.lam_hi(g0), 2.0)
        return M[:, min(self.lam_idx(g0), jG)]

    def m2(self, g0):
        j = min(self.lam_idx(g0), self.M2_jmax)
        return self.M2[:, j]

    def m3(self, g0, S=2 * math.pi):
        mns, val = self.M3S[round(S, 9)]
        k = int(np.searchsorted(mns, g0 - math.radians(0.25), side="left"))
        k = min(max(k, 0), len(mns) - 1)
        if 3.0 * g0 > S:                       # the sum constraint is slack: all three at g0
            return hi_(3.0 * self.lam_hi(g0), 3.0)
        return val[:, k]


# ============================================================ THE CORNER EVALUATION
def ints_lo_from(tb, m, SLam_hi, SSsm_hi, kmax=None, onecap=True, global_k=False, zero=True):
    """Ints_lo from the per-band pair-sum upper bound SLam_hi (NB,) and small-side sum (NB,).

    Returns (Ints_lo, kvec).  Sound for ANY configuration whose per-band pair sum is <= SLam_hi
    and whose per-band Boole small sum is <= SSsm_hi.
    """
    Cb = tb.Cb_lo
    kmax = kmax or (m + 3)
    ks = np.arange(1, kmax + 1, dtype=np.float64)
    cand = (2.0 * m / (ks[:, None] + 1.0)) * Cb[None, :] \
        - (2.0 / (ks[:, None] * (ks[:, None] + 1.0))) * SLam_hi[None, :]
    cand = lo_(cand, 8.0)
    opts = [cand]
    if onecap:
        opts.append(Cb[None, :])
    if zero:
        opts.append(np.zeros((1, tb.NB)))
    allc = np.vstack(opts)
    if global_k:
        tot = allc.sum(axis=1)
        best = allc[int(np.argmax(tot))]
        kvec = np.full(tb.NB, int(np.argmax(tot)) + 1)
    else:
        jj = np.argmax(allc, axis=0)
        best = allc[jj, np.arange(tb.NB)]
        kvec = jj + 1
    return float(lo_(np.sum(best - SSsm_hi), 2 * tb.NB + 4.0)), kvec


def gamma_min(ri, rj):
    """Packing limit: cos gamma <= (ri^2 + rj^2 - 4)/(2 ri rj).  Non-increasing in each norm."""
    c = (ri * ri + rj * rj - 4.0) / (2.0 * ri * rj)
    return math.acos(max(-1.0, min(1.0, c)))


def slam_pairs(tb, gammas):
    """sum over the given pair angles of the UPPER Lam table.  gammas: iterable of radians."""
    out = np.zeros(tb.NB)
    for g in gammas:
        out = out + tb.lam_hi(g)
    return hi_(out, len(list(gammas)) + 2.0) if False else out


def ints_lo_config(tb, r, G, kmax=None, onecap=True, global_k=False, zero=True):
    """Ints_lo at an EXACT configuration: norms r (m,), pair-angle matrix G (m,m) in radians."""
    m = len(r)
    SL = np.zeros(tb.NB)
    for i in range(m):
        for j in range(i + 1, m):
            SL = SL + tb.lam_hi(G[i, j])
    SL = hi_(SL, m * m)
    SS = np.zeros(tb.NB)
    for j in range(m):
        SS = SS + tb.ssm_hi(r[j])
    SS = hi_(SS, m + 2.0)
    return ints_lo_from(tb, m, SL, SS, kmax=kmax, onecap=onecap, global_k=global_k, zero=zero)


# ============================================================ THE FLAT DRIVER (design 2.7)
def _gmat(m, r):
    G = np.zeros((m, m))
    for i in range(m):
        for j in range(i + 1, m):
            G[i, j] = G[j, i] = gamma_min(r[i], r[j])
    return G


def flat_parts(tb, m, rhi, s):
    """Decompose the per-band pair-sum bound into a PINNED part and a per-claimant OWNED part.

    Every pair of a flat cell of arity m containing a circuit of size s falls in exactly one of:
      * CIRCUIT-INTERNAL -- both ends in the circuit and the constraint used is the circuit's own
        (s = 2: gamma_01 = 180 deg; s = 3: the three planar gaps sum to 360 deg, table M3;
         s >= 4: one pair at >= arccos(-1/(s-1)) and ceil(s/2)-1 more at >= 90 deg);
      * A FREE CLAIMANT'S COUPLING to the circuit, OWNED by that claimant -- the spherical
        triangle inequality (s = 2: gamma_0j + gamma_1j = 180 deg exactly, table PG(180 deg);
         s = 3: gamma_0j + gamma_1j + gamma_2j >= 180 deg, table M3(180 deg), or the largest-gap
         pair bound; s >= 4: PG(arccos(-1/(s-1))));
      * PLAIN -- only the packing limit, split half to each end.
    Returns (owner_of_pairs, is_free_owner) as two closures used by the bound below.
    """
    return None


def flat_owned(tb, m, rhi, s, j, rv):
    """The per-band terms OWNED by claimant j, with r_j = rv and every other norm at r_hi.

    Sound because every table used is non-increasing in its angle argument and every angle used
    is non-increasing in the norms, so pinning the other claimants at r_hi can only raise it."""
    r = list(rhi); r[j] = rv
    G = _gmat(m, r)
    out = np.zeros(tb.NB)
    if s == 0:
        for i in range(m):
            if i != j:
                out = out + 0.5 * tb.lam_hi(G[i, j])
        return out
    if s == 2:
        if j >= 2:
            out = out + tb.pg(math.pi, min(G[0, j], G[1, j]))
            for i in range(2, m):
                if i != j:
                    out = out + 0.5 * tb.lam_hi(G[i, j])
        return out
    if s == 3:
        if j >= 3:
            g0j = min(G[0, j], G[1, j], G[2, j])
            Gc = math.radians(120.0)
            opts = [tb.pg(Gc, min(G[a, j], G[b, j])) + tb.lam_hi(G[c, j])
                    for (a, b, c) in ((0, 1, 2), (0, 2, 1), (1, 2, 0))]
            cands = [opts[int(np.argmax([o.sum() for o in opts]))], tb.m3(g0j, S=math.pi)]
            # A CIRCUIT FORCES AN OBTUSE ANGLE.  sum_i lambda_i eta_i = 0 with lambda > 0 gives
            # sum_i lambda_i cos gamma_ji = 0 for EVERY direction eta_j, so at least one circuit
            # vertex has gamma_ji >= 90 deg.  With that vertex at its floor and the other two
            # carrying the summed triangle inequality (their sum is at least
            # 180 deg - max(90 deg, g0)), the free claimant's three-term bound drops from
            # 0.654 to 0.626 at g0 = 41.41 deg and from 0.579 to 0.454 at g0 = 60 deg.
            gb = max(math.pi / 2, g0j)
            S2 = max(2.0 * g0j, math.pi - gb)
            rest = tb.pg(math.pi / 2, g0j) if (S2 <= math.pi / 2 + 1e-12 and g0j <= math.pi / 4) \
                else (tb.pg(S2, g0j) if round(S2, 9) in tb.PG else hi_(2.0 * tb.lam_hi(
                    max(g0j, S2 / 2.0)), 2.0))
            cands.append(tb.lam_hi(gb) + rest)
            # PER-VERTEX packing floors.  g0j above is the MINIMUM over the three circuit
            # vertices, which throws away the fact that a norm-2 claimant is at 60 deg from
            # another norm-2 vertex and only 45 deg from a 2sqrt2 one.  Keeping the three floors
            # separate: whichever vertex carries the forced obtuse angle, if the three floors
            # already sum past 180 deg the summed triangle inequality is slack and the bound is
            # exactly the floors.  This is what closes (d, m, s) = (5, 5, 3) at norms
            # (2, 2, 2sqrt2 | 2, 2), where the min-floor reading is short by 0.012 T.
            gv = [G[0, j], G[1, j], G[2, j]]
            per = None
            for c in range(3):
                gc = list(gv); gc[c] = max(gc[c], math.pi / 2)
                if sum(gc) >= math.pi:
                    v = tb.lam_hi(gc[0]) + tb.lam_hi(gc[1]) + tb.lam_hi(gc[2])
                else:
                    v = tb.m3(min(gc), S=math.pi)
                if per is None or v.sum() > per.sum():
                    per = v
            cands.append(per)
            out = out + cands[int(np.argmin([c.sum() for c in cands]))]
            for i in range(3, m):
                if i != j:
                    out = out + 0.5 * tb.lam_hi(G[i, j])
        return out
    gcirc = math.acos(-1.0 / (s - 1.0))
    bp = _circ_pairs(tb, m, rhi, s)[1]
    if j >= s:
        # A free claimant OWNS all s of its circuit pairs, and gets the better of two sound
        # readings: (A) the triangle inequality against the pair known to be at least
        # arccos(-1/(s-1)); (B) the forced obtuse angle -- sum_i lambda_i cos gamma_ji = 0, so
        # at least one circuit vertex is at 90 deg or more -- with PER-VERTEX packing floors.
        gA = tb.pg(gcirc, min(G[bp[0], j], G[bp[1], j]))
        for i in range(s):
            if i not in bp:
                gA = gA + tb.lam_hi(G[i, j])
        gB = None
        for c in range(s):
            v = tb.lam_hi(max(G[c, j], math.pi / 2))
            for i in range(s):
                if i != c:
                    v = v + tb.lam_hi(G[i, j])
            if gB is None or v.sum() > gB.sum():
                gB = v
        out = out + (gA if gA.sum() < gB.sum() else gB)
        for i in range(s, m):
            if i != j:
                out = out + 0.5 * tb.lam_hi(G[i, j])
    else:
        for i in range(s):
            if i != j and (min(i, j), max(i, j)) not in _circ_used(tb, m, rhi, s):
                out = out + 0.5 * tb.lam_hi(G[i, j])
    return out


_CIRC_CACHE = {}


def _circ_pairs(tb, m, rhi, s):
    """(pinned per-band circuit-internal sum, the >= arccos(-1/(s-1)) pair, the used-pair set)."""
    key = (tb.uid, m, s, tuple(round(x, 12) for x in rhi))
    if key in _CIRC_CACHE:
        return _CIRC_CACHE[key]
    gmin = _gmat(m, rhi)
    gcirc = math.acos(-1.0 / (s - 1.0))
    bestv, bp = None, None
    for i in range(s):
        for j in range(i + 1, s):
            cand = (tb.lam_hi(gmin[i, j]) - tb.lam_hi(max(gmin[i, j], gcirc))).sum()
            if bestv is None or cand < bestv:
                bestv, bp = cand, (i, j)
    used = {bp}
    SL = tb.lam_hi(max(gmin[bp[0], bp[1]], gcirc))
    gains = sorted(((tb.lam_hi(gmin[i, j])
                     - tb.lam_hi(max(gmin[i, j], math.pi / 2))).sum(), (i, j))
                   for i in range(s) for j in range(i + 1, s))
    nobt = (s + 1) // 2 - 1
    for _, pr in gains:
        if nobt <= 0:
            break
        if pr in used:
            continue
        SL = SL + tb.lam_hi(max(gmin[pr[0], pr[1]], math.pi / 2))
        used.add(pr)
        nobt -= 1
    if len(_CIRC_CACHE) > 40000:
        _CIRC_CACHE.clear()
    _CIRC_CACHE[key] = (SL, bp, used)
    return SL, bp, used


def _circ_used(tb, m, rhi, s):
    return _circ_pairs(tb, m, rhi, s)[2]


def flat_pinned(tb, m, rhi, s):
    """The per-band CIRCUIT-INTERNAL sum, plus the plain circuit-circuit pairs at s >= 4."""
    gmin = _gmat(m, rhi)
    if s == 0:
        return np.zeros(tb.NB)
    if s == 2:
        return tb.lam_hi(math.pi)
    if s == 3:
        return tb.m3(min(gmin[0, 1], gmin[0, 2], gmin[1, 2]))
    return _circ_pairs(tb, m, rhi, s)[0]


def flat_slam(tb, m, rhi, s):
    """UPPER bound on the per-band pair sum with EVERY norm at r_hi (the corner)."""
    SL = flat_pinned(tb, m, rhi, s).copy()
    for j in range(m):
        SL = SL + flat_owned(tb, m, rhi, s, j, rhi[j])
    return hi_(SL, m * m), _gmat(m, rhi)


def flat_bound(tb, m, rlo, rhi, s, onecap=True, global_k=False, refine=20):
    """Two sound bounds, the larger returned.

    (a) THE CORNER: every pair angle at the packing limit computed at r_hi (the smallest angles
        the box allows), every small-cap term at r_lo (the largest the box allows).
    (b) THE PER-CLAIMANT REFINEMENT.  Fix the k-vector chosen by (a); the objective is then
        LINEAR in the per-band quantities, so with w_b the k-vector's DS coefficients it reads
        const(k) - sum_b w_b (pinned_b + sum_j owned_bj(r_j)) - sum_j u(r_j), and every owned
        term is a function of ITS OWN claimant's norm alone once the others are pinned at r_hi.
        Each claimant may then be maximised over its own interval.  (a) forces the small-cap term
        and the packing angles to opposite ends of the SAME interval; (b) does not, which is the
        whole gain: at (d, m, s) = (5, 5, 2) it cut the tree from 62 boxes at margin -0.014 T to
        37 at -0.003 T.
    """
    SL, gmin = flat_slam(tb, m, rhi, s)
    SS = np.zeros(tb.NB)
    for j in range(m):
        SS = SS + tb.ssm_hi(rlo[j])
    SS = hi_(SS, m + 2.0)
    val, kvec = ints_lo_from(tb, m, SL, SS, onecap=onecap, global_k=global_k)
    if refine and any(h - l > 1e-9 for l, h in zip(rlo, rhi)):
        kmaxi = m + 3
        coefB = np.zeros(tb.NB); base = np.zeros(tb.NB)
        for b in range(tb.NB):
            kk = int(kvec[b])
            if kk <= kmaxi:
                base[b] = (2.0 * m / (kk + 1.0)) * tb.Cb_lo[b]
                coefB[b] = 2.0 / (kk * (kk + 1.0))
            elif kk == kmaxi + 1 and onecap:
                base[b] = tb.Cb_lo[b]
        const = float(np.sum(base) - np.dot(coefB, flat_pinned(tb, m, rhi, s)))
        rg = np.linspace(0.0, 1.0, refine)
        tot = 0.0
        for j in range(m):
            best = -1e18
            for t in rg:
                rv = rlo[j] + (rhi[j] - rlo[j]) * t
                phi = float(tb.Ssm_col[tb.r_idx(rv)]) \
                    + float(np.dot(coefB, flat_owned(tb, m, rhi, s, j, rv)))
                best = max(best, phi)
            tot += best
        val2 = float(lo_(const - tot, 4.0 * m * tb.NB))
        if val2 > val:
            val = val2
    return val, kvec, gmin


def orbits_flat(m, s):
    return [list(range(s)), list(range(s, m))] if s < m else [list(range(m))]


def _canonical(rlo, rhi, orbs):
    for orb in orbs:
        for a, b in zip(orb, orb[1:]):
            if rlo[a] > rhi[b]:
                return False
    return True


def bnb(bound_fn, box0, target_fn, orbs, maxbox=400000, maxdepth=40, tag="", maxsec=1e9):
    """Breadth-first bisection.  bound_fn(box) -> (value, info); target_fn(box, info) -> target.
    A box CLEARS when value >= target.  Returns a verdict dict with per-depth statistics."""
    live = [box0]
    stats = []
    worst = None
    t_start = time.time()
    for depth in range(maxdepth + 1):
        nxt, minval = [], None
        for box in live:
            val, info = bound_fn(box)
            tgt = target_fn(box, info)
            if tgt is None:            # box discarded (infeasible / closed by another route)
                continue
            if val >= tgt:
                continue
            marg = val - tgt
            if minval is None or marg < minval[0]:
                minval = (marg, val, tgt, box)
            nxt.append(box)
        stats.append((depth, len(live), None if minval is None else minval[0]))
        if not nxt:
            return {"verdict": "CERTIFIED", "depth": depth, "stats": stats,
                    "worst": worst, "boxes": sum(s[1] for s in stats)}
        worst = minval
        over = time.time() - t_start > maxsec
        if depth == maxdepth or len(nxt) * 2 > maxbox or over:
            return {"verdict": "NOT_DECIDED", "depth": depth, "stats": stats,
                    "worst": worst, "boxes": sum(s[1] for s in stats),
                    "reason": "budget(seconds)" if over else
                              ("maxdepth" if depth == maxdepth else "maxbox")}
        live = []
        for box in nxt:
            lo, hi = box
            w = [h - l for l, h in zip(lo, hi)]
            k = int(np.argmax(w))
            mid = 0.5 * (lo[k] + hi[k])
            a = (tuple(lo), tuple(hi[:k]) + (mid,) + tuple(hi[k + 1:]))
            b = (tuple(lo[:k]) + (mid,) + tuple(lo[k + 1:]), tuple(hi))
            for bx in (a, b):
                if orbs is None or _canonical(bx[0], bx[1], orbs):
                    live.append(bx)
    return {"verdict": "NOT_DECIDED", "depth": maxdepth, "stats": stats, "worst": worst,
            "boxes": sum(s[1] for s in stats), "reason": "maxdepth"}


def certify_flat(tb, m, L_min, s, maxbox=400000, maxdepth=40, onecap=True, maxsec=1e9):
    Tt = tb.T_hi
    orbs = orbits_flat(m, s)

    def bound_fn(box):
        rlo, rhi = box
        val, kvec, gmin = flat_bound(tb, m, rlo, rhi, s, onecap=onecap)
        return val, (kvec, gmin)

    def target_fn(box, info):
        return Tt - 1.0

    box0 = (tuple([L_min] * m), tuple([SQRT8] * m))
    res = bnb(bound_fn, box0, target_fn, orbs, maxbox=maxbox, maxdepth=maxdepth, maxsec=maxsec)
    res["target"] = Tt - 1.0
    return res


# ============================================================ THE POINTED DRIVER (design 2.8)
def pointed_bound(tb, m, rlo, rhi, psi_lo, psi_hi, onecap=True):
    """UPPER bound on the pair sum and a certified LOWER bound on theta, for a POINTED cell
    whose norms lie in [rlo, rhi] and whose smallest enclosing cap has radius psi in
    [psi_lo, psi_hi].  The polar cone contains cap(-c, 90 deg - psi), which is the theta floor.
    At least one pair has gamma >= psi_lo (psi <= max pair angle), which is the pair credit."""
    gmin = np.zeros((m, m))
    for i in range(m):
        for j in range(i + 1, m):
            gmin[i, j] = gmin[j, i] = gamma_min(rhi[i], rhi[j])
    SL = np.zeros(tb.NB)
    for i in range(m):
        for j in range(i + 1, m):
            SL = SL + tb.lam_hi(gmin[i, j])
    save = None
    for i in range(m):
        for j in range(i + 1, m):
            cand = tb.lam_hi(gmin[i, j]) - tb.lam_hi(max(gmin[i, j], psi_lo))
            if save is None or cand.sum() < savev:
                save, savev = cand, cand.sum()
    SL = hi_(SL - save, m * m)
    SS = np.zeros(tb.NB)
    for j in range(m):
        SS = SS + tb.ssm_hi(rlo[j])
    SS = hi_(SS, m + 2.0)
    val, kvec = ints_lo_from(tb, m, SL, SS, onecap=onecap)
    th_lo = 0.0 if psi_hi >= math.pi / 2 else float(sigma_cap_ang(math.pi / 2 - psi_hi, tb.d)[0])
    gmax = float(np.max(gmin))
    return val, kvec, th_lo, gmax


def certify_pointed_creditfree(tb, m, L_min, maxbox=400000, maxdepth=40, onecap=True, maxsec=1e9):
    """The POINTED class with NO polar-cone credit: theta >= 0 makes (1 - theta_lo)(T - 1) at most
    T - 1, so 'Ints_lo >= T - 1' over the class with every pair at its packing limit certifies
    every pointed cell of the class outright, and needs no theta at all.  This is the design's
    regime-B reading with theta_A dropped, and it is the cheapest route where it works."""
    Tt = tb.T_hi

    def bound_fn(box):
        rlo, rhi = box
        val, kvec, gmin = flat_bound(tb, m, rlo, rhi, 0, onecap=onecap)
        return val, (kvec, gmin)

    box0 = (tuple([L_min] * m), tuple([SQRT8] * m))
    res = bnb(bound_fn, box0, lambda b, i: Tt - 1.0, [list(range(m))],
              maxbox=maxbox, maxdepth=maxdepth, maxsec=maxsec)
    res["target"] = Tt - 1.0
    res["route"] = "credit-free"
    return res


def certify_pointed(tb, m, L_min, theta_A=None, maxbox=400000, maxdepth=40, onecap=True, maxsec=1e9):
    """theta_A = (T - Z*)/(T - 1) from the committed c = 1 DP row (Lemma U', design sec 1.3):
    a box whose certified theta_lo already reaches theta_A is closed by that committed row."""
    Tt = tb.T_hi

    def bound_fn(box):
        lo, hi = box
        rlo, rhi = list(lo[:-1]), list(hi[:-1])
        val, kvec, th_lo, gmax = pointed_bound(tb, m, rlo, rhi, lo[-1], hi[-1], onecap=onecap)
        return val, (kvec, th_lo, gmax, hi[-1])

    def target_fn(box, info):
        kvec, th_lo, gmax, psi_hi = info
        if psi_hi < gmax / 2.0:                      # psi >= (max pair angle)/2: box is empty
            return None
        if theta_A is not None and th_lo >= theta_A:  # Lemma U': closed by the committed DP row
            return None
        return (1.0 - th_lo) * (Tt - 1.0)

    box0 = (tuple([L_min] * m + [0.0]), tuple([SQRT8] * m + [math.pi / 2]))
    res = bnb(bound_fn, box0, target_fn, None, maxbox=maxbox, maxdepth=maxdepth, maxsec=maxsec)
    res["target"] = Tt - 1.0
    res["route"] = "cap-floor theta + Lemma U'"
    return res


# ============================================================ CONFIGURATIONS AND THE FLOAT SIDE
def cfg_antipodal(d, r=2.0):
    Y = np.zeros((2, d)); Y[0, 0] = 1.0; Y[1, 0] = -1.0
    return Y, np.array([r, r])


def cfg_m3_flat(d, gamma_deg, r=2.0):
    g = math.radians(gamma_deg)
    Y = np.zeros((3, d)); Y[0, 0] = 1.0; Y[1, 0] = -1.0
    Y[2, 0], Y[2, 1] = math.cos(g), math.sin(g)
    return Y, np.full(3, r)


def cfg_simplex(d, m, gamma_deg, r):
    """m unit vectors with all pairwise angles = gamma (a regular simplex code), m <= d."""
    c = math.cos(math.radians(gamma_deg))
    G = np.full((m, m), c); np.fill_diagonal(G, 1.0)
    w, V = np.linalg.eigh(G)
    Y = np.zeros((m, d))
    Y[:, :m] = V @ np.diag(np.sqrt(np.maximum(w, 0.0)))
    Y /= np.linalg.norm(Y, axis=1, keepdims=True)
    return Y, np.full(m, float(r))


def cfg_anticluster(d, m, gamma_deg, r):
    """The design's flat anti-cluster: an antipodal pair plus m-2 claimants at gamma from e1 and
    from each other (sec 2.4)."""
    g = math.radians(gamma_deg)
    Y = np.zeros((m, d)); Y[0, 0] = 1.0; Y[1, 0] = -1.0
    k = m - 2
    if k > 0:
        Yc, _ = cfg_simplex(d - 1, max(k, 1), gamma_deg, r)
        for i in range(k):
            Y[2 + i, 0] = math.cos(g)
            Y[2 + i, 1:] = math.sin(g) * Yc[i][:d - 1]
    Y /= np.linalg.norm(Y, axis=1, keepdims=True)
    return Y, np.full(m, float(r))


def gram_angles(Y):
    G = np.clip(Y @ Y.T, -1.0, 1.0)
    return np.arccos(G)


def float_ref(Y, r, d, nfin=200000, nv=256, seed=20260905):
    """The harness's own float layer cake at this configuration (READ-ONLY import)."""
    import smalldesign1_probe as P
    import smalldesign1_ds as D
    U = P.usample(d, nfin, seed)
    A = U @ Y.T
    E_pos, theta = P.phi_direct(A, r, d)
    o1 = P.layer_cake(A, r, d, nv, want=("EX", "B2B1", "EXbB1"))
    o2 = D.layer_cake2(A, r, d, nv, want=("DS", "G3"))
    p_pos = 1.0 - theta
    return {"theta": theta, "Ints_truth": E_pos - p_pos, "Ints_EX": o1["EX"] - p_pos,
            "Ints_B2B1": o1["B2B1"] - p_pos, "Ints_DS": o2["DS"] - p_pos,
            "Ints_G3": o2["G3"] - p_pos, "E_pos": E_pos}


def float_ref_multi(Y, r, d, nfin=200000, nseed=6, seed0=11):
    """The harness's float layer cake averaged over nseed INDEPENDENT samples, with the sample
    standard error.  Needed because K^d near sqrt2 is heavy-tailed: at d = 9 the single-seed
    estimate has sd 7.5e-3 at n = 2e5 (0.003 relative), not the 2e-3 relative the design states,
    and it is right-skewed, so a single seed sits LOW more often than not."""
    keys = ("Ints_truth", "Ints_B2B1", "Ints_DS", "Ints_EX", "theta")
    acc = {k: [] for k in keys}
    for i in range(nseed):
        o = float_ref(Y, r, d, nfin=nfin, seed=seed0 + 7919 * i)
        for k in keys:
            acc[k].append(o[k])
    out = {k: float(np.mean(v)) for k, v in acc.items()}
    out["se"] = {k: float(np.std(acc[k], ddof=1) / math.sqrt(nseed)) for k in keys}
    return out


def truth_chunked(Y, r, d, n_total, seed=4242, chunk=500000):
    """E[K^d; A > 0] - P(A > 0) by a CHUNKED direct Monte Carlo, with the standard error taken
    over chunks.  K^d reaches 2^(d/2) -- 90.5 at d = 13 -- so the estimator is heavy-tailed and
    strongly RIGHT-skewed: at d = 13 the design's stated error (2e-3 relative at 3e5 samples,
    §4 item 6) understates it by four times, and a 1.2e6-sample read of the m = 3 flat triple at
    gamma = 90 deg sits 0.023 BELOW the true value -- fourteen standard errors, and in exactly the
    direction that makes a correct LOWER bound look violated.  Measured at 2e7 samples the value
    is 2.7655 +/- 0.0016 against this engine's certified 2.760983.  So the ruler's reference is
    taken here with the sample size scaled by dimension, not at the harness's default."""
    import smalldesign1_probe as P
    rng = np.random.default_rng(seed)
    vals = []
    done = 0
    while done < n_total:
        k = min(chunk, n_total - done)
        U = rng.standard_normal((k, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        E, th = P.phi_direct(U @ Y.T, r, d)
        vals.append(E - (1.0 - th))
        done += k
    v = np.array(vals)
    se = float(v.std(ddof=1) / math.sqrt(len(v))) if len(v) > 1 else 1e-3
    return float(v.mean()), se, done


def packing_ok(Y, r, tol=1e-9):
    G = np.clip(Y @ Y.T, -1.0, 1.0)
    m = len(r)
    worst = -9.0
    for i in range(m):
        for j in range(i + 1, m):
            worst = max(worst, G[i, j] - (r[i] ** 2 + r[j] ** 2 - 4.0) / (2 * r[i] * r[j]))
    return worst


# ============================================================ RULERS AND GATES
def dp_table(path=None):
    """The committed c = 1 DP values (soakstock19_agg_G5.txt), in units of T."""
    path = path or os.path.join(HERE, "soakstock19_agg_G5.txt")
    out = {}
    if not os.path.exists(path):
        return out
    for line in open(path):
        f = line.split()
        if len(f) >= 13 and f[0] in ("flat", "pointed"):
            try:
                out[(f[0], int(f[1]), int(f[2]), float(f[3]))] = float(f[12])
            except (ValueError, IndexError):
                pass
    return out


def theta_A(tb, m, L_min, dp):
    z = dp.get(("pointed", tb.d, m, L_min)) or dp.get(("flat", tb.d, m, L_min))
    if z is None:
        return None
    T = tb.T_lo
    return T * (1.0 - z) / (T - 1.0)


def run_rulers(d, tb, nfin=200000, verbose=True, out=print):
    """R1, R2, R3, R4 and the orientation gate.  Returns (ok, lines)."""
    ok = True
    L = []
    T_lo, T_hi = tb.T_lo, tb.T_hi
    # ---- R1: the sausage identity.  Ints(antipodal pair, norms 2) = T - 1 EXACTLY.
    Y, r = cfg_antipodal(d, 2.0)
    v, kv = ints_lo_config(tb, r, gram_angles(Y))
    w = (tb.Cb_hi - tb.Cb_lo).sum() * 2 + (tb.Ssm_hi[:, 0] - tb.Ssm_lo[:, 0]).sum() * 2
    r1 = (v <= T_hi - 1.0 + 1e-12) and (v >= T_lo - 1.0 - w)
    ok &= r1
    L.append(f"R1 sausage identity  d={d:2d}  Ints_lo(antipodal pair, norms 2) = {v:.8f}  "
             f"T-1 = {T_lo - 1.0:.8f}  table width = {w:.2e}  "
             f"tested: 'T-1-width <= Ints_lo <= T-1' -> {'PASS' if r1 else 'FAIL'}")
    # ---- R1b: the SECOND equality case (lcdsread1_LCDSREAD.md sec 2.3, which the design does not
    #           name).  ONE claimant at norm 2: theta = 1/2 and the pointed test
    #           'Ints_lo >= (1 - theta)(T - 1)' holds with EQUALITY, Ints = s_d(2) = (T-1)/2.
    #           This is the sharp ruler for the POINTED arm's arithmetic, which R1 does not touch.
    Y1 = np.zeros((1, d)); Y1[0, 0] = 1.0
    v1b, _ = ints_lo_config(tb, np.array([2.0]), np.zeros((1, 1)))
    tgt1b = 0.5 * (T_lo - 1.0)
    w1b = (tb.Cb_hi - tb.Cb_lo).sum() + (tb.Ssm_hi[:, 0] - tb.Ssm_lo[:, 0]).sum()
    g1b = (v1b <= tgt1b + 1e-12) and (v1b >= tgt1b - w1b)
    ok &= g1b
    L.append(f"R1b one-claimant equality d={d:2d}  Ints_lo(m=1, norm 2) = {v1b:.8f}  "
             f"(1-theta)(T-1) at theta=1/2 = {tgt1b:.8f}  table width = {w1b:.2e}  "
             f"tested: 'target-width <= Ints_lo <= target' -> {'PASS' if g1b else 'FAIL'}")
    # ---- R2: the m = 3 flat identity.  N_big <= 2 at every flat triple, so k = 1 is EXACT on the
    #          big side and the only loss is Boole on the small side.  At gamma = 90 deg the
    #          triple's three planar gaps are 90/90/180 deg, EVERY gap is at least 90 deg, the
    #          small caps are pairwise disjoint and Boole is exact too: the bound EQUALS the
    #          object (lcdsread1 sec 2.4).  That row is therefore tested as an IDENTITY, to the
    #          Monte-Carlo error plus the table's own enclosure width -- NOT to the 0.02 T
    #          slack the other two rows carry.  The slack version PASSES a 1.02x plant on the
    #          lens table (measured, chain/smalldesign2_plant.txt); the identity version does not.
    for gdeg in (60.0, 90.0, 120.0):
        Y, r = cfg_m3_flat(d, gdeg, 2.0)
        G3g = gram_angles(Y)
        v1, _ = ints_lo_config(tb, r, G3g, kmax=1, onecap=False, global_k=True, zero=False)
        ntot = min(20000000, nfin * 6 * 2 ** max(0, (d - 5) // 2))
        tr, tse, nused = truth_chunked(Y, r, d, ntot)
        fr = {"Ints_truth": tr, "se": {"Ints_truth": tse}}
        gap = fr["Ints_truth"] - v1
        exact = abs(gdeg - 90.0) < 1e-9
        wid = 3.0 * ((tb.Cb_hi - tb.Cb_lo).sum() + (tb.Ssm_hi[:, 0] - tb.Ssm_lo[:, 0]).sum())
        for (i, j) in ((0, 1), (0, 2), (1, 2)):
            k = tb.lam_idx(G3g[i, j])
            wid += (tb.Lam_hi[:, k] - tb.Lam_lo[:, k]).sum()
        tol = (3.0 * fr["se"]["Ints_truth"] + wid) if exact else (0.02 * T_lo)
        good = (gap >= -3.0 * fr["se"]["Ints_truth"]) and (gap <= tol)
        ok &= good
        L.append(f"R2 m=3 flat {'IDENTITY' if exact else 'bound  '} d={d:2d} gamma={gdeg:5.1f}  "
                 f"Ints_lo(k=1) = {v1:.6f}  "
                 f"float truth = {fr['Ints_truth']:.6f} (se {fr['se']['Ints_truth']:.1e}, "
                 f"n = {nused:.3g})  "
                 f"Boole cost = {gap:.6f} = {gap / T_lo:.4f} T  "
                 f"tested: '-3 se <= truth - Ints_lo(k=1) <= "
                 f"{'3 se + table width' if exact else '0.02 T'}' ({tol:.2e}) "
                 f"-> {'PASS' if good else 'FAIL'}")
    # ---- R2b: THE LENS TABLE AGAINST AN INDEPENDENT CONSTRUCTION (rule 7, different in KIND).
    #          chain/smalldesign1_lambda.py computes Lambda_d(gamma) as an OUTER v-quadrature of an
    #          INNER Cartesian psi-quadrature of the rank-2 lens, by trapezoid, in float; this
    #          engine computes it as a psi-TAIL integral with the v-integral inside, by monotone
    #          panel bounds, outward rounded.  Different order of integration, different
    #          quadrature, different arithmetic.  The harness's own refinement spread at
    #          Lambda_5(41.41 deg) is 2.3e-4 over nv 100 -> 400 (smalldesign1_probe.txt L25-L27),
    #          so 3e-3 RELATIVE is a tolerance the check can fail: a 1.02x plant moves it 6x that.
    import smalldesign1_lambda as LAM
    worst_rel, worst_g, worst_abs, drift = -1e9, None, 0.0, 0.0
    for gdeg in (41.4096, 45, 50, 55, 60, 70, 80, 90, 100, 110, 120, 130, 138.59, 150, 165):
        g = math.radians(gdeg)
        k = tb.lam_idx(g)
        lo_v, hi_v = float(tb.Lam_lo[:, k].sum()), float(tb.Lam_hi[:, k].sum())
        # REFINEMENT DRIFT DISCRIMINATES (rule 7).  The harness integrates v on a UNIFORM
        # [1, sqrt2] grid, but the lens is non-zero only for v <= 1/sin(gamma/2) -- at
        # gamma = 150 deg that is v <= 1.035, one fortieth of the interval -- so at nv = 200 the
        # harness has about five nodes on the whole support and its value is still moving.  The
        # reference is therefore taken at nv = 2000 and the harness's OWN drift 200 -> 2000 is
        # printed beside the comparison: the scheme still moving under its own refinement has not
        # arrived, and it is not this engine's (its enclosure width does not move at all).
        ref = LAM.Lambda(g, d, nv=2000)
        drift = max(drift, abs(ref - LAM.Lambda(g, d, nv=200)))
        gap = max(0.0, (lo_v - ref), (ref - hi_v))
        # tolerance = 3e-3 relative PLUS 2e-4 absolute.  The absolute floor is needed because
        # Lambda_5(165 deg) = 3.3e-4, where the harness's own trapezoid carries a relative error
        # of order 1 and a relative test would fail on the HARNESS.  A 1.02x plant moves
        # Lambda_d(41.41 deg) by 6e-3 -- thirty times the absolute floor -- so the floor does not
        # blind the check where the check is meant to bite (measured: the plant gate CATCHES).
        excess = gap - (3e-3 * ref + 2e-4)
        if excess > worst_rel:
            worst_rel, worst_g, worst_abs = excess, gdeg, gap
    good = worst_rel <= 0.0
    ok &= good
    L.append(f"R2b lens table vs harness d={d:2d}  worst EXCESS over tolerance between the "
             f"certified [Lam_lo, Lam_hi] enclosure and chain/smalldesign1_lambda.py's "
             f"independent float Lambda_d = {worst_rel:+.2e} (absolute gap {worst_abs:.2e}) at "
             f"gamma = {worst_g} deg, over 15 angles ranging [41.41, 165] deg  "
             f"tested: 'the float value lies within the certified enclosure to "
             f"3e-3 relative + 2e-4 absolute at every one of the 15 angles' "
             f"| harness's own nv 200 -> 2000 drift over the same angles: {drift:.2e}  "
             f"-> {'PASS' if good else 'FAIL'}")
    # ---- R3: the lower-bound ordering at built members (the direction a lower bound needs).
    # ---- R4: the committed DP value is a lower bound on the SAME E_full, so it too must sit
    #          below the float truth; see the report for why R4 does NOT bound Phi.
    dp = dp_table()
    for (m, gd, rr, kind) in ((4, 41.4096, SQRT8, "pointed simplex"),
                              (4, 41.4096, SQRT8, "flat anti-cluster"),
                              (5, 41.4096, SQRT8, "pointed simplex")):
        if m > d:
            continue
        if kind.startswith("pointed"):
            Y, r = cfg_simplex(d, m, gd, rr)
        else:
            Y, r = cfg_anticluster(d, m, gd, rr)
        G = gram_angles(Y)
        v, _ = ints_lo_config(tb, r, G)
        ntot = min(20000000, nfin * 6 * 2 ** max(0, (d - 5) // 2))
        tr, tse, nused = truth_chunked(Y, r, d, ntot, seed=97)
        fr = {"Ints_truth": tr, "se": {"Ints_truth": tse}, "theta": 0.0}
        fr["theta"] = float_ref(Y, r, d, nfin=50000)["theta"]
        good = v <= fr["Ints_truth"] + 3.0 * fr["se"]["Ints_truth"]
        ok &= good
        line = (f"R3 lower-bound order d={d:2d} m={m} {kind:16s}  Ints_lo = {v:.6f}  "
                f"float truth = {fr['Ints_truth']:.6f} (se {fr['se']['Ints_truth']:.1e}, "
                f"n = {nused:.3g})  theta = {fr['theta']:.4f}  "
                f"tested: 'Ints_lo <= float truth' -> {'PASS' if good else 'FAIL'}")
        z = dp.get(("flat" if kind.startswith("flat") else "pointed", d, m, 2.00))
        if z is not None:
            Efull = fr["Ints_truth"] + 1.0
            g4 = (z * T_lo) <= Efull + 3.0 * fr["se"]["Ints_truth"]
            ok &= g4
            line += (f" | R4 DP = {z:.4f} T = {z * T_lo:.6f} vs float E_full = {Efull:.6f}  "
                     f"tested: 'DP <= float E_full' -> {'PASS' if g4 else 'FAIL'}")
        L.append(line)
    # ---- orientation gate: a deliberately FALSE target through the same verdict printer.
    Y, r = cfg_antipodal(d, 2.0)
    v, _ = ints_lo_config(tb, r, gram_angles(Y))
    hi_t, lo_t = 1e6 * T_lo, 1e-6 * T_lo
    g_hi, g_lo = (v >= hi_t), (v >= lo_t)
    good = (not g_hi) and g_lo
    ok &= good
    L.append(f"ORIENTATION GATE     d={d:2d}  target 1e6*T -> {'clears' if g_hi else 'FAILS'} "
             f"(must FAIL); target 1e-6*T -> {'clears' if g_lo else 'FAILS'} (must clear)  "
             f"-> {'PASS' if good else 'FAIL'}")
    if verbose:
        for line in L:
            out(line)
    return ok, L


def run_plant_gate(d, nfin=120000, out=print, NB=16, NS=512, NPSI=8000, NR=401):
    """A 1.02x plant on each table, and WHICH ruler catches it.  The design (sec 2.5) assigns
    the lens plant to R1 and the small-cap plant to R2; at the antipodal pair Lam(180 deg) = 0,
    so the assignment is the other way round.  This gate MEASURES which ruler fires."""
    res = []
    for name, kw in (("lens x1.02", dict(plant_lens=1.02)), ("cap x1.02", dict(plant_cap=1.02))):
        tb = Tables(d, NB=NB, NS=NS, NPSI=NPSI, NR=NR, **kw)
        okall, lines = run_rulers(d, tb, nfin=nfin, verbose=False)
        r1 = all(l.endswith("PASS") for l in lines if l.startswith("R1"))
        r2 = all(l.endswith("PASS") for l in lines if l.startswith("R2"))
        r2b = all(l.endswith("PASS") for l in lines if l.startswith("R2b"))
        res.append((name, r1, r2))
        out(f"PLANT {name:12s} d={d:2d}: R1 {'passes (BLIND)' if r1 else 'CATCHES'}; "
            f"R2 {'passes (BLIND)' if r2 else 'CATCHES'}; "
            f"R2b {'passes (BLIND)' if r2b else 'CATCHES'}")
        res[-1] = (name, r1, r2 and r2b)
    lens_caught_by_r2 = not res[0][2]
    cap_caught_by_r1 = not res[1][1]
    ok = lens_caught_by_r2 and cap_caught_by_r1
    out(f"PLANT GATE d={d:2d}: every plant is caught by at least one ruler -> "
        f"{'PASS' if ok else 'FAIL'}  (lens plant caught by R2, cap plant caught by R1)")
    return ok


def harness_gate(tb, nfin=200000, nconf=20, out=print, seed=4242, nseed=6):
    """OBJECT IDENTITY (rule 19): the engine's certified k = 1 value is the SAME functional as the
    harness's float B2B1 column, and its per-band-k value the same as the harness's per-v DS
    column.  Twenty configurations, z = (float - certified)/se with se the harness's own
    Monte-Carlo error (two independent seeds).  A certified value ABOVE the float by more than
    3 se is a FAIL; below is the enclosure and the per-band-k relaxation, both priced."""
    d = tb.d
    rng = np.random.default_rng(seed)
    cfgs = []
    cfgs.append(("antipodal r=2", *cfg_antipodal(d, 2.0)))
    cfgs.append(("antipodal r=2.5", *cfg_antipodal(d, 2.5)))
    for g in (60.0, 100.0, 150.0):
        cfgs.append((f"m3flat g={g:.0f}", *cfg_m3_flat(d, g, 2.0)))
    for m in (4, 5, 6, 7):
        if m > d:
            continue
        cfgs.append((f"simplex m={m} 41.41 r=2sqrt2", *cfg_simplex(d, m, 41.4096, SQRT8)))
        cfgs.append((f"anticluster m={m} 41.41", *cfg_anticluster(d, m, 41.4096, SQRT8)))
        cfgs.append((f"simplex m={m} 60 r=2", *cfg_simplex(d, m, 60.0, 2.0)))
    while len(cfgs) < nconf:
        m = int(rng.integers(3, min(7, d) + 1))
        Y = rng.standard_normal((m, d)); Y /= np.linalg.norm(Y, axis=1, keepdims=True)
        r = 2.0 + (SQRT8 - 2.0) * rng.random(m)
        if packing_ok(Y, r) <= 0.0:
            cfgs.append((f"random m={m} #{len(cfgs)}", Y, r))
    cfgs = cfgs[:nconf]
    ok = True
    out(f"# HARNESS GATE d={d}: certified tables vs chain/smalldesign1_probe.py + _ds.py "
        f"(READ-ONLY), nfin={nfin}, two seeds")
    out("#  config                          m  theta   float_B2B1  cert_k1     z(k1)   "
        "float_DS    cert_bandk  z(DS)   cert_vs_truth")
    for name, Y, r in cfgs:
        m = len(r)
        G = gram_angles(Y)
        c1, _ = ints_lo_config(tb, r, G, kmax=1, onecap=False, global_k=True, zero=False)
        cb, kv = ints_lo_config(tb, r, G)
        # The DS column must compare LIKE WITH LIKE.  The harness's DS is Dawson-Sankoff alone;
        # this engine's row value also carries the one-cap floor sigma(union) >= sigma_cap(b(v)),
        # which is sound and which DS does not have -- at a tight cluster (the 41.41 deg simplex
        # at m = 4, d = 10) the one-cap floor BEATS DS and the engine's value legitimately exceeds
        # the harness's by 0.015.  So the identity check is run with the floor OFF; the row value
        # with it ON is what the 'cert_vs_truth' column then orders against the truth.
        cb_ds, _ = ints_lo_config(tb, r, G, onecap=False)
        f1 = float_ref_multi(Y, r, d, nfin=nfin, nseed=3)
        # The TRUTH column is re-taken from the dimension-scaled chunked estimator: at d >= 9 the
        # harness's own read of E[K^d] is biased LOW by several standard errors (sec 2.3 of the
        # report; K^d reaches 2^(d/2)), which is the direction that makes a correct lower bound
        # look violated.  The B2B1 and DS columns keep the harness's own sampling, because there
        # the comparison is between two evaluations of the SAME layer-cake functional and the
        # bias is shared -- it is the OBJECT IDENTITY that is being tested, not the value.
        # capped at 4e6 here (the RULERS take the full dimension-scaled count): this column is a
        # loose ORDERING check -- certified <= truth -- not the identity check, and 20
        # configurations per dimension at the ruler's count would be 3.8e8 samples at d = 13.
        tr, tse, _n = truth_chunked(Y, r, d,
                                    min(4000000, nfin * 6 * 2 ** max(0, (d - 5) // 2)), seed=31337)
        f1["Ints_truth"], f1["se"]["Ints_truth"] = tr, tse
        # The harness's OWN v-quadrature drift is added to the tolerance and printed.  Its layer
        # cake is a Gauss-Legendre sum on v in [1, sqrt2] whose integrand carries the weight
        # d v^(d-1) -- a factor 2^(d/2) across the interval, 64 at d = 12 -- and a KINK wherever
        # Dawson-Sankoff's optimal k changes, so the quadrature error is a SYSTEMATIC term that
        # the Monte-Carlo standard error does not see.  Refinement drift discriminates: the
        # scheme still moving under its own refinement has not arrived, and it is not this
        # engine's, whose enclosure width does not move at all.
        g64 = float_ref(Y, r, d, nfin=nfin, seed=11, nv=64)
        drift = max(abs(g64["Ints_B2B1"] - f1["Ints_B2B1"]), abs(g64["Ints_DS"] - f1["Ints_DS"]))
        se = max(f1["se"]["Ints_B2B1"], f1["se"]["Ints_DS"], f1["se"]["Ints_truth"], 1e-5)
        tol = 3.0 * se + drift
        z1 = (f1["Ints_B2B1"] - c1) / se
        z2 = (f1["Ints_DS"] - cb_ds) / se
        good = (f1["Ints_B2B1"] - c1 >= -tol) and (f1["Ints_DS"] - cb_ds >= -tol) \
            and (cb <= f1["Ints_truth"] + tol)
        ok &= good
        out(f"  {name:30s} {m:2d}  {f1['theta']:.4f}  {f1['Ints_B2B1']:10.6f}  {c1:10.6f}  "
            f"{z1:7.2f}  {f1['Ints_DS']:10.6f}  {cb:10.6f}  {z2:7.2f}  "
            f"{f1['Ints_truth'] - cb:+9.6f}  drift {drift:.1e}  "
            f"{'ok' if good else 'FAIL'}")
    out(f"# HARNESS GATE d={d}: tested 'certified <= float + 3 se + the harness's own "
        f"nv 64 -> 256 quadrature drift' at every column over "
        f"{len(cfgs)} configurations -> {'PASS' if ok else 'FAIL'}")
    return ok


# ============================================================ MAIN
def held_line(a, tb):
    return (f"# HELD (rule 19; every setting this run did NOT vary): sqrt2 cap ON (the far cap is "
            f"READ ON: L_min >= 2 makes min(sec,csc) <= sqrt2 pointwise, so the capped and "
            f"uncapped kernels agree -- n3corner1 sec 2.1); NB={tb.NB} v-bands; NS={tb.NS} "
            f"y-panels/band; NPSI={tb.NPSI} psi-panels; NR={tb.NR} norm nodes; k in [1, m+3] "
            f"chosen PER BAND; one-cap floor {'ON' if a.onecap else 'OFF'}; DS (not G3); "
            f"theta method = enclosing-cap floor sigma_cap(90deg - psi_hi) + Lemma U'; "
            f"maxdepth={a.maxdepth}; maxbox={a.maxbox}; INFL_REL={INFL_REL}; INFL_ABS={INFL_ABS}; "
            f"betainc assumed rel {BETAINC_ASSUMED_REL}; plants OFF")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--mode", default="run", choices=["run", "gates", "plant", "tables"])
    p.add_argument("--cells", default="5:4")
    p.add_argument("--lmins", default="2.00,2.04,2.10")
    p.add_argument("--classes", default="flat,pointed")
    p.add_argument("--circuits", default="2,3")
    p.add_argument("--NB", type=int, default=16)
    p.add_argument("--NS", type=int, default=1024)
    p.add_argument("--NPSI", type=int, default=16000)
    p.add_argument("--NR", type=int, default=1201)
    p.add_argument("--maxdepth", type=int, default=34)
    p.add_argument("--maxbox", type=int, default=200000)
    p.add_argument("--onecap", type=int, default=1)
    p.add_argument("--nfin", type=int, default=200000)
    p.add_argument("--maxsec", type=float, default=1500.0)
    p.add_argument("--tag", default="main")
    a = p.parse_args()
    cells = [tuple(int(x) for x in c.split(":")) for c in a.cells.split(",")]
    lmins = [float(x) for x in a.lmins.split(",")]
    classes = a.classes.split(",")
    circuits = [int(x) for x in a.circuits.split(",")]
    ch = content_hash()
    print(f"# chain/smalldesign2_lcds.py  CONTENT-HASH {ch}  tag={a.tag}  mode={a.mode}")
    print(f"# THE TESTED INEQUALITY, IN WORDS.  FLAT: 'the certified lower bound on "
          f"int_1^sqrt2 d v^(d-1) [Dawson-Sankoff(big union) - Boole(small union)] dv is at least "
          f"T(d) - 1'.  POINTED: 'the same certified lower bound is at least (1 - theta_lo)(T(d) - 1)', "
          f"theta_lo the certified enclosing-cap floor on the polar-cone measure.  Both are the "
          f"design's (i)/(ii) with the common (1 - theta) cancelled.")
    dp = dp_table()
    ds = sorted({d for d, m in cells})
    for d in ds:
        tb = Tables(d, NB=a.NB, NS=a.NS, NPSI=a.NPSI, NR=a.NR)
        print(held_line(a, tb))
        print(f"# d={d}  T=[{tb.T_lo:.10f}, {tb.T_hi:.10f}]  tables built in "
              f"{tb.build_seconds:.1f}s  enclosure width of 2 s_d(2): "
              f"{2 * ((tb.Cb_hi - tb.Cb_lo).sum() + (tb.Ssm_hi[:, 0] - tb.Ssm_lo[:, 0]).sum()):.3e}")
        if a.mode in ("gates", "tables"):
            okr, _ = run_rulers(d, tb, nfin=a.nfin)
            okh = harness_gate(tb, nfin=a.nfin)
            print(f"# GATES d={d}: rulers {'PASS' if okr else 'FAIL'}, harness "
                  f"{'PASS' if okh else 'FAIL'}")
            if not (okr and okh):
                print("# ABORT: a ruler missed (design sec 2.5: ABORT on a miss).")
                sys.exit(3)
            continue
        if a.mode == "plant":
            run_plant_gate(d, nfin=a.nfin)
            continue
        okr, _ = run_rulers(d, tb, nfin=a.nfin, verbose=True)
        if not okr:
            print("# ABORT: a ruler missed.")
            sys.exit(3)
        for (dd, m) in cells:
            if dd != d:
                continue
            for L in lmins:
                for cls in classes:
                    t0 = time.time()
                    if cls == "flat":
                        best = None
                        for s in circuits:
                            if s > m - 1:
                                continue
                            r = certify_flat(tb, m, L, s, maxbox=a.maxbox,
                                             maxdepth=a.maxdepth, onecap=bool(a.onecap),
                                             maxsec=a.maxsec)
                            r["s"] = s
                            if best is None or (r["verdict"] != "CERTIFIED" and
                                                best["verdict"] == "CERTIFIED"):
                                best = r if best is None else best
                            print(fmt_row(tb, m, L, cls, r, time.time() - t0, s=s))
                        continue
                    thA = theta_A(tb, m, L, dp)
                    r = certify_pointed_creditfree(tb, m, L, maxbox=a.maxbox,
                                                   maxdepth=a.maxdepth, onecap=bool(a.onecap),
                                                   maxsec=a.maxsec)
                    r["theta_A"] = thA
                    print(fmt_row(tb, m, L, cls, r, time.time() - t0))
                    if r["verdict"] != "CERTIFIED":
                        t1 = time.time()
                        r2 = certify_pointed(tb, m, L, theta_A=thA, maxbox=a.maxbox,
                                             maxdepth=a.maxdepth, onecap=bool(a.onecap),
                                             maxsec=a.maxsec)
                        r2["theta_A"] = thA
                        print(fmt_row(tb, m, L, cls, r2, time.time() - t1))
    print("# done")


def fmt_row(tb, m, L, cls, r, secs, s=None):
    w = r.get("worst")
    marg = "" if w is None else f" worst_corner_margin={w[0] / tb.T_lo:+.5f} T"
    growth = []
    for i in range(1, len(r["stats"])):
        a0, b0 = r["stats"][i - 1][1], r["stats"][i][1]
        growth.append(b0 / max(a0, 1))
    gmax = max(growth) if growth else 1.0
    mv = [x[2] for x in r["stats"] if x[2] is not None]
    move = (max(mv) - min(mv)) / tb.T_lo if len(mv) > 1 else 0.0
    verdict = r["verdict"]
    if verdict == "NOT_DECIDED" and gmax > 4.0 and move < 0.01:
        verdict = "NOT_DECIDED(tree not converging: >4x per depth, corner moved <1% of T)"
    circ = f" circuit_s={s}" if s is not None else f" route={r.get('route', '?')}"
    thA = r.get("theta_A")
    extra = "" if thA is None else f" theta_A={thA:.4f}"
    return (f"ROW d={tb.d:2d} m={m} class={cls:8s} L_min={L:.2f}{circ} -> {verdict}"
            f"{marg} target={r['target'] / tb.T_lo:.5f} T depth={r['depth']} boxes={r['boxes']} "
            f"maxgrowth={gmax:.2f}x corner_move={move:.4f} T{extra} secs={secs:.1f} "
            f"| box counts per depth: {[x[1] for x in r['stats']]}")


if __name__ == "__main__":
    main()
