#!/usr/bin/env python3
r"""trkcert_cert.py -- LANE TRKCERT.  A CERTIFIED (interval) proof of (TR-K) on the
innermost 7-parameter family of Rogers simplices at d = 5.

Registry shard chain/registry.d/rogers-cone-truncated-simplex-lemma--trkcert.md,
committed 31df17dd BEFORE the first line of this file (rule 12).  No project-local
import: the content hash below is of this file alone.

--------------------------------------------------------------------------------
THE OBJECT (flatgain_FLATGAIN.md sec 1.4, 2.1; tkread_READ.md sec 1.3, 4.1-4.3).

Wall hyperplane at distance l from 0, foot-centred coordinates p in R^4.  The far
facet of the Rogers simplex is Delta = conv{0, v_2..v_5}, v_k = t_k u_k, u_k unit.
    I(S) = (l/5) * int_{Delta cap B(0,1)} f(|p|) dA,   f(r) = 1 - T (l^2+r^2)^(-5/2),
and (TR-K) is I(S) >= 0.  With Gamma = conv{v_2..v_5} and y = sum beta_k v_k,
    I(S) = (4 l / 5) vol_4(Delta) * G,     G := E_beta[ h_l(|y|^2) ],
beta uniform on the 3-simplex, and the radial kernel (N(rho) = int_0^rho f r^3 dr)
    h_l(q) = N(sqrt q) / q^2 = 1/4 - T J(l^2, q),   J(a,q) = int_0^1 s^3 (a+q s^2)^(-5/2) ds   (q <= 1),
    h_l(q) = N(1) / q^2                                                                     (q >= 1).
G is the SCALE-FREE form (tkread 4.3 item 2): it is continuous through the degenerate
stratum (vol_4(Delta) -> 0), needing only |y| bounded below.  sign(I) = sign(G) when
vol_4 > 0, and degenerate simplices contribute nothing.

Innermost family (tkread 4.2): l in [1, T^(1/5)], and the Gram entries
g_ik = <u_i,u_k> (2 <= i < k <= 5) -- G depends on the directions ONLY through them --
with the radii sequentially minimal under (VI) t_k g_ik >= t_i and (R) l^2+t_k^2 >= r_k^2:
    t_2 = a_2,  t_k = max(a_k, max_{i<k} t_i / g_ik),   a_k = sqrt(r_k^2 - l^2),
    r_k^2 = 4/3, 3/2, 8/5, 5/3.

THE CAP (tkread 4.3 item 1).  t_k -> infinity as g_ik -> 0+.  Replace t_k by
t'_k = min(t_k, tau_k) for any caps tau_k > 0 (v_2 is never capped).  Every point of
the true face is Lambda >= 1 times a point of the capped face on the same ray from the
foot (Lemma M's step (iv)); the integrand along a ray from the foot is f(r) r^3 with
f(r) >= 0 for r >= rho_0 := sqrt(T^(2/5) - l^2).  So I(S) >= I(S') PROVIDED
min_{Gamma'} |y'| >= rho_0 (Lemma C).  The clearance is VERIFIED per box whenever a cap
can be active in it, by either of two rigorous tests: the certified cell minimum of q, or
the analytic bound q >= 1/(1/t_2^2 + sum_{capped k} 1/tau_k^2) (TRKCERT.md sec 2).
Two cap routes are tried per box and the better used: the FIXED cap tau_k = TCAP, and the
BOX cap tau_k = min(TCAP, t_k^lo) for radii not pinned in the box (then t'_k is THIN on
the box, which removes the dependency between a far vertex's radius and its Gram entries).

LEMMA U (TRKCERT.md sec 2): if every t_k <= 1, G(M, l) >= G(M_orth(l), l), M_orth the
regular-at-l orthoscheme; stage 2 certifies G(M_orth(l), l) > 0 on [1, L_HI].  The record
B&B runs with Lemma U DISABLED (it certifies G > 0 directly everywhere), so Lemma U +
stage 2 is an independent second route over the region where the minimum lives.

MONOTONICITY/CURVATURE FACTS used by the quadrature (proved in TRKCERT.md sec 2):
 (K1) h_l(q) is nondecreasing in l for fixed q.
 (K2) on (0,1] h_l is increasing and CONCAVE in q (J is decreasing and convex in q).
 (K3) on [1,inf) h_l = N_l(1)/q^2 with N_l(1) > 0: decreasing and CONVEX.
So on a quadrature cell with q-range [qa,qb]:
    qb <= 1:  E_cell h(q) >= chord_{[qa,qb]}(E_cell q)         (concave above chord)
    qa >= 1:  E_cell h(q) >= h(E_cell q)                         (Jensen)
    else:     E_cell h(q) >= min(h(qa), h(qb))                    (unimodal)
with h evaluated at l = l_lo (K1).  E_cell q is EXACT for a quadratic on a simplex:
    E q = (sum_i q(v_i) + q(sum_i v_i)) / 20.
Cell q-ranges from the vertex values and the identity
    q(sum lam_i v_i) = sum lam_i q(v_i) - (1/2) sum_{i,j} lam_i lam_j (v_i-v_j)^T M (v_i-v_j).

--------------------------------------------------------------------------------
ARITHMETIC.  Small per-box arrays (the family's t, M enclosures, edge quadratics, the
Gram-minor test, the final sums): numpy float64 with ONE ULP OUTWARD (np.nextafter) after
every + - * / sqrt, which are correctly rounded under IEEE 754 (error <= 1/2 ulp), so
each widened result contains the exact one.  The per-cell work (vectorised numpy path
Quad.lower_M and the compiled numba kernel _lower_kernel, which must agree): plain
float64 under an A-PRIORI error model (standard model, |d| <= u = 2^-53), widened by
REL = 2^-46 (sums of <= 20 nonnegative terms) and HERR/q^2, HERR = 2^-40 (the kernel h),
derivation in TRKCERT.md sec 3 and an mpmath ruler in stage 1.  No libm transcendental
is used on the certified path.  Rational constants enter as [nextafter down, nextafter
up] of their float.  Every decision is `lower bound > 0`; a NaN compares False and every
compiled-kernel input is checked finite (python min/max DROP a NaN), so a NaN or an
infinity FAILS a box (rule 11).
"""
import hashlib
import itertools
import math
import sys
import time
from fractions import Fraction

import numpy as np

with open(__file__, 'rb') as _f:
    ENGINE_HASH = hashlib.sha256(_f.read()).hexdigest()[:16]

np.seterr(divide='ignore', invalid='ignore', over='ignore')

INF = np.inf
T_F = Fraction(15, 8)
T = 15.0 / 8.0                     # exact in binary
L_LO = 1.0
L_HI = 1.134                       # >= T^(1/5); checked exactly below
TCAP = 3.0

def dn(x):
    return np.nextafter(x, -INF)

def up(x):
    return np.nextafter(x, INF)

def cst(fr):
    """a rational constant as an outward interval (lo, hi) of floats."""
    x = float(fr)
    return dn(np.float64(x)), up(np.float64(x))

R2 = [cst(Fraction(4, 3)), cst(Fraction(3, 2)), cst(Fraction(8, 5)), cst(Fraction(5, 3))]
THIRD = cst(Fraction(1, 3))
TWOTHIRDS = cst(Fraction(2, 3))

# T^(2/5) upper bound (the sign-change radius^2 + l^2), and L_HI >= T^(1/5), exactly.
T25_HI = 1.2859
if not Fraction(T25_HI) ** 5 >= T_F ** 2:
    raise SystemExit("T25_HI is not an upper bound of T^(2/5)")
if not Fraction(L_HI) ** 5 >= T_F:
    raise SystemExit("L_HI is not >= T^(1/5)")

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
PIDX = {p: m for m, p in enumerate(PAIRS)}

# ------------------------------------------------------------------ the beta grid
def build_grid(n):
    """Freudenthal subdivision of the 3-simplex into n^3 equal cells.
    Returns integer grid points B (V,4) with sum n, cells (C,4) vertex indices,
    and the 7 edge types (7,4) in integer beta units."""
    if n & (n - 1):
        raise ValueError("n must be a power of 2 (exact beta = b/n)")
    pts = {}
    B = []
    def pid(z):
        z = tuple(z)
        if z not in pts:
            pts[z] = len(B)
            B.append((n - z[0], z[0] - z[1], z[1] - z[2], z[2]))
        return pts[z]
    cells = []
    for a in itertools.product(range(n), repeat=3):
        for perm in itertools.permutations(range(3)):
            vs = [np.array(a)]
            for k in perm:
                v = vs[-1].copy(); v[k] += 1; vs.append(v)
            if all(n >= v[0] >= v[1] >= v[2] >= 0 for v in vs):
                cells.append([pid(v) for v in vs])
    if len(cells) != n ** 3:
        raise RuntimeError("Freudenthal subdivision miscounted")
    ez = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)]
    E = np.array([(-z[0], z[0] - z[1], z[1] - z[2], z[2]) for z in ez], dtype=np.int64)
    return np.array(B, dtype=np.int64), np.array(cells, dtype=np.int64), E

def quad_coefs(Bv):
    """coefficients of q_int(b) = sum_jk b_j b_k M_jk on the 10 independent entries
    (4 diagonal, 6 off-diagonal counted twice), as exact float64 integers."""
    cols = []
    for k in range(4):
        cols.append(Bv[:, k] * Bv[:, k])
    for (i, j) in PAIRS:
        cols.append(2 * Bv[:, i] * Bv[:, j])
    return np.stack(cols, 1).astype(np.float64)       # (V,10), exact (small ints)

# ------------------------------------------------------------------ the kernel h
def h_thin(q, l):
    """outward enclosure (lo, hi) of h_l(q) at float points q > 0, l >= 1 (arrays).
    q <= 1: h = [q^2/4 - T (2/(3l) - w^-1/2 + (l^2/3) w^-3/2)] / q^2, w = l^2 + q.
    q >= 1: h = N_l(1) / q^2 with N_l(1) the same bracket at q = 1."""
    q = np.asarray(q, dtype=np.float64)
    l = np.broadcast_to(np.asarray(l, dtype=np.float64), q.shape)
    qq = np.minimum(q, 1.0)
    l2lo, l2hi = dn(l * l), up(l * l)
    wlo, whi = dn(l2lo + qq), up(l2hi + qq)
    swlo, swhi = dn(np.sqrt(wlo)), up(np.sqrt(whi))
    # w^-1/2 in [1/swhi, 1/swlo]; w^-3/2 in [1/(whi swhi), 1/(wlo swlo)]
    im12lo, im12hi = dn(1.0 / swhi), up(1.0 / swlo)
    w32lo, w32hi = dn(wlo * swlo), up(whi * swhi)
    im32lo, im32hi = dn(1.0 / w32hi), up(1.0 / w32lo)
    # 2/(3l) and l^2/3
    ttl_lo, ttl_hi = dn(TWOTHIRDS[0] / l), up(TWOTHIRDS[1] / l)
    l23lo, l23hi = dn(l2lo * THIRD[0]), up(l2hi * THIRD[1])
    ta_lo, ta_hi = dn(l23lo * im32lo), up(l23hi * im32hi)
    brlo = dn(dn(ttl_lo - im12hi) + ta_lo)
    brhi = up(up(ttl_hi - im12lo) + ta_hi)
    q2lo, q2hi = dn(qq * qq), up(qq * qq)
    Nlo = dn(dn(q2lo * 0.25) - up(T * brhi))
    Nhi = up(up(q2hi * 0.25) - dn(T * brlo))
    # divide by q^2 (the true q, not the clipped one)
    Q2lo, Q2hi = dn(q * q), up(q * q)
    hlo = np.where(Nlo >= 0, dn(Nlo / Q2hi), dn(Nlo / Q2lo))
    hhi = np.where(Nhi >= 0, up(Nhi / Q2lo), up(Nhi / Q2hi))
    return hlo, hhi

# ------------------------------------------------------------------ the family
def family_t(box):
    """uncapped innermost radii t_k: outward enclosures (lo, hi), lists of (P,) arrays,
    plus a_k = sqrt(r_k^2 - l^2) enclosures."""
    llo, lhi = box[:, 0, 0], box[:, 0, 1]
    g = box[:, 1:, :]
    l2lo, l2hi = dn(llo * llo), up(lhi * lhi)
    alo = [dn(np.sqrt(np.maximum(dn(R2[k][0] - l2hi), 0.0))) for k in range(4)]
    ahi = [up(np.sqrt(up(R2[k][1] - l2lo))) for k in range(4)]
    tlo, thi = [alo[0]], [ahi[0]]
    for k in range(1, 4):
        lo, hi = alo[k], ahi[k]
        for i in range(k):
            lo = np.maximum(lo, dn(tlo[i] / g[:, PIDX[(i, k)], 1]))
            hi = np.maximum(hi, up(thi[i] / g[:, PIDX[(i, k)], 0]))    # g_lo = 0 -> inf
        tlo.append(lo); thi.append(hi)
    return alo, ahi, tlo, thi

def family_M(box, tcap=TCAP, tau=None):
    """box: (P,7,2) float intervals [l, g23, g24, g25, g34, g35, g45].
    The capped face has t'_k = min(t_k, tau_k); tau (P,4) defaults to tcap for k >= 1
    (v_2 is never capped: t_2 = a_2 < 1).  Any tau_k > 0 is admissible for Lemma C
    provided the clearance is verified.
    Returns M_lo, M_hi (P,10) in quad_coefs order, t (uncapped) lo/hi (P,4),
    and a flag `capped` (P,) -- some t_k may exceed its cap in the box."""
    P = len(box)
    if tau is None:
        tau = np.full((P, 4), float(tcap)); tau[:, 0] = INF
    g = box[:, 1:, :]
    glo = lambda i, k: g[:, PIDX[(i, k)], 0]
    ghi = lambda i, k: g[:, PIDX[(i, k)], 1]
    alo, ahi, tlo, thi = family_t(box)
    tclo = [np.minimum(tlo[k], tau[:, k]) for k in range(4)]
    tchi = [np.minimum(thi[k], tau[:, k]) for k in range(4)]
    Mlo = [dn(x * x) for x in tclo]
    Mhi = [up(x * x) for x in tchi]
    for (j, k) in PAIRS:
        # s_jk = t'_k g_jk = min(tau_k g_jk, max(a_k g_jk, t_j, max_{i<k,i!=j} t_i g_jk/g_ik))
        slo = dn(alo[k] * glo(j, k))
        shi = up(ahi[k] * ghi(j, k))
        slo = np.maximum(slo, tlo[j]); shi = np.maximum(shi, thi[j])
        for i in range(k):
            if i == j:
                continue
            slo = np.maximum(slo, dn(dn(tlo[i] * glo(j, k)) / ghi(i, k)))
            shi = np.maximum(shi, up(up(thi[i] * ghi(j, k)) / glo(i, k)))
        slo = np.minimum(slo, dn(tau[:, k] * glo(j, k)))
        shi = np.minimum(shi, up(tau[:, k] * ghi(j, k)))
        Mlo.append(dn(tclo[j] * slo))
        Mhi.append(up(tchi[j] * shi))
    # every M entry is a product of nonnegatives: clamp the (denormal) dn(0) < 0 to 0
    Mlo = np.maximum(np.stack(Mlo, 1), 0.0); Mhi = np.stack(Mhi, 1)
    capped = np.zeros(P, bool)
    for k in range(4):
        capped |= ~(thi[k] <= tau[:, k])
    return Mlo, Mhi, np.stack(tlo, 1), np.stack(thi, 1), capped

def box_caps(box, ratio=1.25):
    """the adaptive cap: vertex k >= 1 is capped at tau_k = min(TCAP, t_k^lo) when its
    radius is not pinned in the box (t_k^hi > ratio t_k^lo or t_k^hi > TCAP); else TCAP.
    tau_k <= t_k everywhere in the box, so t'_k = tau_k there (a THIN radius)."""
    _, _, tlo, thi = family_t(box)
    tau = np.full((len(box), 4), float(TCAP)); tau[:, 0] = INF
    for k in range(1, 4):
        loose = ~(thi[k] <= ratio * tlo[k]) | ~(thi[k] <= TCAP)
        tau[:, k] = np.where(loose, np.minimum(TCAP, tlo[k]), TCAP)
    return tau

def qsum(coef, M, rnd):
    """sum_m coef[v,m] M[p,m] with directed rounding; coef >= 0, M >= 0. -> (P,V)"""
    acc = np.zeros((M.shape[0], coef.shape[0]))
    for m in range(coef.shape[1]):
        acc = rnd(acc + rnd(M[:, m:m + 1] * coef[None, :, m]))
    return acc

def edge_quad(E, M, direction):
    """e^T M e for each edge type, directed: direction=+1 upper bound, -1 lower bound.
    Mixed-sign coefficients: pick M's endpoint per sign.  M is (lo, hi)."""
    Mlo, Mhi = M
    ce = quad_coefs(E)                                   # (7,10), signed exact ints
    out = np.zeros((Mlo.shape[0], E.shape[0]))
    for m in range(10):
        c = ce[None, :, m]
        if direction > 0:
            term = np.where(c >= 0, up(c * Mhi[:, m:m + 1]), up(c * Mlo[:, m:m + 1]))
            out = up(out + term)
        else:
            term = np.where(c >= 0, dn(c * Mlo[:, m:m + 1]), dn(c * Mhi[:, m:m + 1]))
            out = dn(out + term)
    return out

# A-PRIORI ERROR MODEL for the vectorised path (standard model fl(a op b) = (a op b)(1+d),
# |d| <= u = 2^-53, for + - * / sqrt; derivation in TRKCERT.md sec 3):
#  * a sum of k nonnegative products, any order: relative error <= gamma_k < (k+1) u;
#    widened by the factor (1 -+ REL), REL = 2^-46 = 128 u, for k <= 30.
#  * h_float(q, l): |h_float - h| <= 64 u / q^2 (every intermediate is <= 1 in modulus
#    except 1/q^2); widened by HERR / q^2, HERR = 2^-40 = 8192 u.
REL = 2.0 ** -46
HERR = 2.0 ** -40
U = 2.0 ** -53

def h_float(q, l):
    """plain float64 evaluation of h_l(q) (no widening; see HERR)."""
    qq = np.minimum(q, 1.0)
    w = l * l + qq
    sw = np.sqrt(w)
    br = (2.0 / 3.0) / l - 1.0 / sw + (l * l * (1.0 / 3.0)) * (1.0 / (w * sw))
    return (qq * qq * 0.25 - T * br) / (q * q)

def h_lower(q, l):
    return h_float(q, l) - HERR / (q * q)

def lin_sum(coef, M):
    """sum_m coef[v,m] M[p,m], plain float, fixed order; coef, M >= 0 -> (P,V)."""
    acc = M[:, 0:1] * coef[None, :, 0]
    for m in range(1, coef.shape[1]):
        acc = acc + M[:, m:m + 1] * coef[None, :, m]
    return acc

class Quad:
    def __init__(self, n):
        self.n = n
        self.B, self.cells, self.E = build_grid(n)
        self.cv = quad_coefs(self.B.astype(np.float64))            # (V,10)
        Bs = self.B[self.cells].sum(1)                               # (C,4) sum of vertices
        self.cs = quad_coefs(Bs.astype(np.float64))                  # (C,10)
        self.n2 = float(n * n)
        self.C = len(self.cells)
        Bc = self.B[self.cells]                                      # (C,4,4)
        self.hlo = quad_coefs(Bc.min(1).astype(np.float64))          # (C,10)
        self.hhi = quad_coefs(Bc.max(1).astype(np.float64))

    def lower(self, box, return_detail=False):
        """certified lower bound on min_{box} G, per box, and the cap clearance flag."""
        Mlo, Mhi, tlo, thi, capped = family_M(box)
        lb, qamin, det = self.lower_M(Mlo, Mhi, box[:, 0, 0], return_detail)
        # cap clearance: min_{Gamma'} q >= rho_0^2 = T^(2/5) - l^2, needed iff capped
        rho0sq = up(T25_HI - dn(box[:, 0, 0] * box[:, 0, 0]))
        capok = np.where(capped, (qamin >= rho0sq) | cap_clear_analytic(box), True)
        if return_detail:
            det.update(tlo=tlo, thi=thi, capped=capped)
            return lb, capok, det
        return lb, capok

    def lower_M(self, Mlo, Mhi, llo, return_detail=False):
        """certified lower bound on G(M, l) over every M with Mlo <= M <= Mhi entrywise
        and every l >= llo; also a lower bound of min_beta q (per box)."""
        if not (np.all(Mlo >= 0) and np.all(Mhi >= Mlo)):
            raise RuntimeError("M enclosure is not nonnegative/ordered")
        lo_f, hi_f = 1.0 - REL, 1.0 + REL
        qv_lo = lin_sum(self.cv, Mlo) * lo_f      # (P,V) q_int at grid pts, lower
        qv_hi = lin_sum(self.cv, Mhi) * hi_f
        qs_lo = lin_sum(self.cs, Mlo) * lo_f      # (P,C) q_int(sum of cell vertices)
        qs_hi = lin_sum(self.cs, Mhi) * hi_f
        hq_lo = lin_sum(self.hlo, Mlo) * lo_f     # coordinate-hull bounds
        hq_hi = lin_sum(self.hhi, Mhi) * hi_f
        # edge corrections for the vertex-interpolation identity (global over edge types)
        e_up_lo = edge_quad(self.E, (Mlo, Mlo), +1).max(1)       # upper bound of e^T Mlo e
        e_dn_hi = edge_quad(self.E, (Mhi, Mhi), -1).min(1)       # lower bound of e^T Mhi e
        corr_lo = up(0.375 * np.maximum(e_up_lo, 0.0))[:, None]
        corr_hi = up(0.375 * np.maximum(-e_dn_hi, 0.0))[:, None]
        V = qv_lo[:, self.cells]                 # (P,C,4)
        W = qv_hi[:, self.cells]
        d = V.min(2) - corr_lo                   # fl(d) > 0 implies d > 0; then d >= fl(d)(1-u)
        qa = np.where(d > 0, d * (1.0 - 4 * U), -1.0) / self.n2
        qa = np.maximum(qa, hq_lo / self.n2)
        qb = (W.max(2) + corr_hi) * (1.0 + 4 * U) / self.n2
        qb = np.minimum(qb, hq_hi / self.n2)
        # exact cell mean E q = (sum q(v_i) + q(sum v_i)) / (20 n^2)
        Ea = (V[..., 0] + V[..., 1] + V[..., 2] + V[..., 3] + qs_lo) * lo_f / (20.0 * self.n2) * lo_f
        Eb = (W[..., 0] + W[..., 1] + W[..., 2] + W[..., 3] + qs_hi) * hi_f / (20.0 * self.n2) * hi_f
        Ea = np.maximum(Ea, qa); Eb = np.minimum(Eb, qb)
        L = llo[:, None]
        good = qa > 0
        qa_s = np.where(good, qa, 1.0)
        ha = h_lower(qa_s, L)
        hb = h_lower(qb, L)
        hE = h_lower(Eb, L)
        # chord case (qb <= 1): the chord through (qa, h(qa)), (qb, h(qb)) is increasing
        # (K2) and E q >= Ea, so E h >= chord(Ea) >= ha + lam_lo (hb - ha), lam_lo <= the
        # true (Ea - qa)/(qb - qa), clipped to [0,1].
        den = (qb - qa_s) * hi_f
        lam_lo = np.clip((Ea - qa_s) * lo_f / den * lo_f, 0.0, 1.0)
        c1 = ha + lam_lo * (hb - ha) - 2.0 ** -48
        c1 = np.where(den > 0, c1, np.minimum(ha, hb))
        cell = np.where(qb <= 1.0, c1,
               np.where(qa_s >= 1.0, hE, np.minimum(ha, hb)))
        cell = np.where(good, cell, -INF)
        tot = cell.sum(1)
        err = 2.0 * self.C * U * np.abs(cell).sum(1)
        lb = dn(dn(tot - up(err)) / float(self.C))
        det = dict(qa=qa, qb=qb, Ea=Ea, Eb=Eb) if return_detail else None
        return lb, qa.min(1), det

# ------------------------------------------------------------------ compiled kernel
# The SAME a-priori error model and the SAME formulas as Quad.lower_M, fused per box by
# numba (fastmath OFF: no reassociation, no approximate reciprocal/sqrt; sqrt and / map
# to the IEEE correctly-rounded instructions).  Cross-checked against lower_M in the
# record (the two must agree to rounding on every probe box).
import numba as nb

@nb.njit(cache=False, fastmath=False)
def _h_float(q, l, Tv):
    qq = q if q < 1.0 else 1.0
    w = l * l + qq
    sw = math.sqrt(w)
    br = (2.0 / 3.0) / l - 1.0 / sw + (l * l * (1.0 / 3.0)) * (1.0 / (w * sw))
    return (qq * qq * 0.25 - Tv * br) / (q * q)

@nb.njit(parallel=True, fastmath=False)
def _lower_kernel(Mlo, Mhi, llo, corr_lo, corr_hi, cv, cells, cs, hlo, hhi, n2, Tv, out_lb, out_qamin):
    P = Mlo.shape[0]
    Vn = cv.shape[0]
    C = cells.shape[0]
    lo_f = 1.0 - REL
    hi_f = 1.0 + REL
    for p in nb.prange(P):
        finite = np.isfinite(llo[p]) and np.isfinite(corr_lo[p]) and np.isfinite(corr_hi[p])
        for m in range(10):
            finite = finite and np.isfinite(Mlo[p, m]) and np.isfinite(Mhi[p, m])
        if not finite:
            out_lb[p] = -np.inf
            out_qamin[p] = -np.inf
            continue
        qvl = np.empty(Vn)
        qvh = np.empty(Vn)
        for v in range(Vn):
            a = Mlo[p, 0] * cv[v, 0]
            b = Mhi[p, 0] * cv[v, 0]
            for m in range(1, 10):
                a = a + Mlo[p, m] * cv[v, m]
                b = b + Mhi[p, m] * cv[v, m]
            qvl[v] = a * lo_f
            qvh[v] = b * hi_f
        l = llo[p]
        tot = 0.0
        tabs = 0.0
        qamin = np.inf
        bad = False
        for c in range(C):
            i0 = cells[c, 0]; i1 = cells[c, 1]; i2 = cells[c, 2]; i3 = cells[c, 3]
            v0 = qvl[i0]; v1 = qvl[i1]; v2 = qvl[i2]; v3 = qvl[i3]
            w0 = qvh[i0]; w1 = qvh[i1]; w2 = qvh[i2]; w3 = qvh[i3]
            vmin = min(min(v0, v1), min(v2, v3))
            wmax = max(max(w0, w1), max(w2, w3))
            sl = Mlo[p, 0] * cs[c, 0]
            sh = Mhi[p, 0] * cs[c, 0]
            hl = Mlo[p, 0] * hlo[c, 0]
            hh = Mhi[p, 0] * hhi[c, 0]
            for m in range(1, 10):
                sl = sl + Mlo[p, m] * cs[c, m]
                sh = sh + Mhi[p, m] * cs[c, m]
                hl = hl + Mlo[p, m] * hlo[c, m]
                hh = hh + Mhi[p, m] * hhi[c, m]
            sl = sl * lo_f; sh = sh * hi_f; hl = hl * lo_f; hh = hh * hi_f
            d = vmin - corr_lo[p]
            qa = (d * (1.0 - 4 * U) if d > 0 else -1.0) / n2
            qa = max(qa, hl / n2)
            qb = (wmax + corr_hi[p]) * (1.0 + 4 * U) / n2
            qb = min(qb, hh / n2)
            Ea = (v0 + v1 + v2 + v3 + sl) * lo_f / (20.0 * n2) * lo_f
            Eb = (w0 + w1 + w2 + w3 + sh) * hi_f / (20.0 * n2) * hi_f
            Ea = max(Ea, qa); Eb = min(Eb, qb)
            if qa < qamin:
                qamin = qa
            # rule 11: python min/max DROP a NaN operand, so every input is checked finite
            if not (qa > 0 and np.isfinite(qa) and np.isfinite(qb) and np.isfinite(Ea) and np.isfinite(Eb)):
                bad = True
                continue
            ha = _h_float(qa, l, Tv) - HERR / (qa * qa)
            hb = _h_float(qb, l, Tv) - HERR / (qb * qb)
            if qb <= 1.0:
                den = (qb - qa) * hi_f
                if den > 0:
                    lam = (Ea - qa) * lo_f / den * lo_f
                    lam = min(max(lam, 0.0), 1.0)
                    cval = ha + lam * (hb - ha) - 2.0 ** -48
                else:
                    cval = min(ha, hb)
            elif qa >= 1.0:
                cval = _h_float(Eb, l, Tv) - HERR / (Eb * Eb)
            else:
                cval = min(ha, hb)
            if not (cval == cval):
                bad = True
            tot += cval
            tabs += abs(cval)
        if bad:
            out_lb[p] = -np.inf
        else:
            err = 2.0 * C * U * tabs
            out_lb[p] = np.nextafter(np.nextafter(tot - np.nextafter(err, np.inf), -np.inf) / C, -np.inf)
        out_qamin[p] = qamin

def lower_M_fast(Q, Mlo, Mhi, llo, Tv=T):
    if not (np.all(Mlo >= 0) and np.all(Mhi >= Mlo)):
        raise RuntimeError("M enclosure is not nonnegative/ordered")
    e_up_lo = edge_quad(Q.E, (Mlo, Mlo), +1).max(1)
    e_dn_hi = edge_quad(Q.E, (Mhi, Mhi), -1).min(1)
    corr_lo = up(0.375 * np.maximum(e_up_lo, 0.0))
    corr_hi = up(0.375 * np.maximum(-e_dn_hi, 0.0))
    P = len(Mlo)
    lb = np.empty(P); qamin = np.empty(P)
    _lower_kernel(np.ascontiguousarray(Mlo), np.ascontiguousarray(Mhi), np.ascontiguousarray(llo, dtype=np.float64),
                  corr_lo, corr_hi, Q.cv, Q.cells, Q.cs, Q.hlo, Q.hhi, Q.n2, Tv, lb, qamin)
    return lb, qamin

def cap_clear_analytic(box, tcap=TCAP, tau=None):
    """Lemma C (TRKCERT.md sec 2): on the capped face q >= 1/(1/t_2^2 + sum_{k in C} 1/tau_k^2),
    C = the vertices that may be capped in the box, since uncapped pairs have
    M_jk >= t_j^2 >= t_2^2 by (VI), a capped diagonal is tau_k^2, and every entry is >= 0
    (v_2 is never capped).  Verified per box against rho_0^2 = T^(2/5) - l^2, with
    t_2 = sqrt(4/3 - l^2) at l = l_hi."""
    P = len(box)
    if tau is None:
        tau = np.full((P, 4), float(tcap)); tau[:, 0] = INF
    _, _, tlo, thi = family_t(box)
    llo, lhi = box[:, 0, 0], box[:, 0, 1]
    t2sq_lo = dn(R2[0][0] - up(lhi * lhi))
    inv = up(1.0 / t2sq_lo)
    for k in range(1, 4):
        mayc = ~(thi[k] <= tau[:, k])
        inv = np.where(mayc, up(inv + up(1.0 / dn(tau[:, k] * tau[:, k]))), inv)
    qlow = dn(1.0 / inv)
    rho0sq = up(T25_HI - dn(llo * llo))
    return (t2sq_lo > 0) & (qlow >= rho0sq)

def lower_two(Q, box, Tv=T):
    """the better of the two cap routes, per box: the fixed cap TCAP and the adaptive
    box cap (box_caps).  Each route is a rigorous lower bound with its own clearance
    flag; a box counts as certified by a route only if that route's bound is > 0 AND
    its clearance holds.  Returns (lb_used, ok, route) with route 0 = fixed, 1 = box cap."""
    a, aok = lower_fast(Q, box, Tv)
    b, bok = lower_fast(Q, box, Tv, tau=box_caps(box))
    av = np.where(aok, np.nan_to_num(a, nan=-INF), -INF)
    bv = np.where(bok, np.nan_to_num(b, nan=-INF), -INF)
    route = (bv > av).astype(np.int8)
    return np.maximum(av, bv), np.ones(len(box), bool), route

def lower_fast(Q, box, Tv=T, tcap=None, tau=None):
    tc_ = TCAP if tcap is None else tcap
    Mlo, Mhi, tlo, thi, capped = family_M(box, tc_, tau)
    lb, qamin = lower_M_fast(Q, Mlo, Mhi, box[:, 0, 0], Tv)
    rho0sq = up(T25_HI - dn(box[:, 0, 0] * box[:, 0, 0]))
    clear = (qamin >= rho0sq) | cap_clear_analytic(box, tc_, tau)
    capok = np.where(capped, clear, True)
    return lb, capok

# ------------------------------------------------------------------ branch and bound
TRIPLES = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

def psd_infeasible(box):
    """True where EVERY Gram matrix in the box has a negative 3x3 principal minor
    (1 + 2abc - a^2 - b^2 - c^2 < 0; upper bound from a,b,c in [lo,hi] subset [0,1])."""
    g = box[:, 1:, :]
    out = np.zeros(len(box), bool)
    for (i, j, k) in TRIPLES:
        a, b, c = PIDX[(i, j)], PIDX[(i, k)], PIDX[(j, k)]
        p = up(up(2.0 * g[:, a, 1] * g[:, b, 1]) * g[:, c, 1])
        s2 = dn(dn(g[:, a, 0] * g[:, a, 0]) + dn(g[:, b, 0] * g[:, b, 0]))
        s2 = dn(s2 + dn(g[:, c, 0] * g[:, c, 0]))
        ub = up(up(1.0 + p) - s2)
        out |= ub < 0
    return out

USE_LEMMA_U = True          # the record run sets this False: the B&B then certifies G > 0 DIRECTLY everywhere,
                            # and Lemma U + stage 2 become an independent second route for the region t <= 1

def classify(box, quads, Tv=T):
    """returns (status, lb, used_n): status 1 = certified by G > 0 (+cap clearance),
    2 = Lemma U (all t_k <= 1 in the box), 3 = Gram infeasible, 0 = open."""
    P = len(box)
    status = np.zeros(P, np.int8)
    lb = np.full(P, np.nan)
    usedn = np.zeros(P, np.int16)
    _, _, _, thi, _ = family_M(box)
    if USE_LEMMA_U:
        status[thi.max(1) <= 1.0] = 2
    status[(status == 0) & psd_infeasible(box)] = 3
    for Q in quads:
        idx = np.nonzero(status == 0)[0]
        if len(idx) == 0:
            break
        l, ok, route = lower_two(Q, box[idx], Tv)
        lb[idx] = l
        usedn[idx] = Q.n + 100 * route           # 4/8/16 fixed cap; 104/108/116 box cap
        status[idx[(l > 0) & ok]] = 1
    return status, lb, usedn

SCALE = np.array([1.0 / (L_HI - L_LO)] + [1.0] * 6)

def split_widest(box, scale=SCALE):
    w = (box[:, :, 1] - box[:, :, 0]) * scale[None, :]
    d = w.argmax(1)
    lo = box.copy(); hi = box.copy()
    r = np.arange(len(box))
    mid = 0.5 * (box[r, d, 0] + box[r, d, 1])
    lo[r, d, 1] = mid; hi[r, d, 0] = mid
    return np.concatenate([lo, hi])

def split_best(box, qprobe, scale=SCALE, k=3):
    """split, among the k dimensions of largest scaled width, the one whose halving most
    raises the probe lower bound (the lower of the two halves' bounds at the probe
    quadrature).  Pure best-of-7 over-splits l (a greedy trap, measured); pure widest is
    blind to where the deficit lives (measured); this hybrid beat both on the l-first-quarter."""
    P = len(box)
    r = np.arange(P)
    w = (box[:, :, 1] - box[:, :, 0]) * scale[None, :]
    cand = np.argsort(-w, axis=1, kind="stable")[:, :k]
    best = np.full(P, -INF); bd = cand[:, 0].copy()
    for j in range(k):
        d = cand[:, j]
        lo = box.copy(); hi = box.copy()
        mid = 0.5 * (box[r, d, 0] + box[r, d, 1])
        lo[r, d, 1] = mid; hi[r, d, 0] = mid
        a, _, _ = lower_two(qprobe, lo); b, _, _ = lower_two(qprobe, hi)
        v = np.minimum(a, b)
        better = v > best
        best[better] = v[better]; bd[better] = d[better]
    lo = box.copy(); hi = box.copy()
    mid = 0.5 * (box[r, bd, 0] + box[r, bd, 1])
    lo[r, bd, 1] = mid; hi[r, bd, 0] = mid
    return np.concatenate([lo, hi]), bd

def orth_M(lint):
    """entrywise enclosure of M_orth(l)_jk = r_min(j,k)^2 - l^2 over l in [l0, l1] (P,2)."""
    l0, l1 = lint[:, 0], lint[:, 1]
    l2lo, l2hi = dn(l0 * l0), up(l1 * l1)
    lo = [dn(R2[k][0] - l2hi) for k in range(4)]
    hi = [up(R2[k][1] - l2lo) for k in range(4)]
    Mlo = lo + [lo[j] for (j, k) in PAIRS]
    Mhi = hi + [hi[j] for (j, k) in PAIRS]
    return np.stack(Mlo, 1), np.stack(Mhi, 1)

# ------------------------------------------------------------------ two-sided point enclosures
def kXY_float(q, l):
    """plain float k_X(q) = min(q,1)^2/(4 q^2) and k_Y(q) = B_l(min(q,1))/q^2, with
    h = k_X - T k_Y;  B_l(r2) = 2/(3l) - w^-1/2 + (l^2/3) w^-3/2, w = l^2 + r2.
    Both are convex and nonincreasing on (0,1] and on [1, inf) (TRKCERT.md sec 2)."""
    qq = np.minimum(q, 1.0)
    w = l * l + qq
    sw = np.sqrt(w)
    br = (2.0 / 3.0) / l - 1.0 / sw + (l * l * (1.0 / 3.0)) * (1.0 / (w * sw))
    return qq * qq * 0.25 / (q * q), br / (q * q)

def enclose_point(Q, l, g, tcap=np.inf, t_explicit=None):
    """two-sided enclosures of X = E k_X, Y = E k_Y, G = X - T Y and A_K = X/Y - T at a
    thin point (l, g) of the innermost family (uncapped by default)."""
    x = np.concatenate([[l], g]).astype(np.float64)
    box = np.stack([x, x], -1)[None]
    if t_explicit is None:
        Mlo, Mhi, tlo, thi, capped = family_M(box, tcap)
    else:
        # an explicit (not necessarily innermost) simplex: M = t t^T o Gram, outward
        t = np.asarray(t_explicit, np.float64)
        Mlo = [dn(t[k] * t[k]) for k in range(4)] + [dn(dn(t[j] * t[k]) * g[m]) for m, (j, k) in enumerate(PAIRS)]
        Mhi = [up(t[k] * t[k]) for k in range(4)] + [up(up(t[j] * t[k]) * g[m]) for m, (j, k) in enumerate(PAIRS)]
        Mlo = np.maximum(np.array(Mlo)[None], 0.0); Mhi = np.array(Mhi)[None]
        tlo = thi = t[None]; capped = np.array([False])
    _, _, det = Q.lower_M(Mlo, Mhi, box[:, 0, 0], return_detail=True)
    qa, qb, Ea, Eb = det['qa'][0], det['qb'][0], det['Ea'][0], det['Eb'][0]
    if not np.all(qa > 0):
        raise RuntimeError("cell q lower bound not positive")
    kXa, kYa = kXY_float(qa, l); kXb, kYb = kXY_float(qb, l); kXE, kYE = kXY_float(Eb, l)
    ea, eb, eE = HERR / (qa * qa), HERR / (qb * qb), HERR / (Eb * Eb)
    side = (qb <= 1.0) | (qa >= 1.0)
    den = (qb - qa) * (1 + REL)
    lam = np.where(den > 0, np.clip((Ea - qa) * (1 - REL) / np.where(den > 0, den, 1.0) * (1 - REL), 0, 1), 0.0)
    out = []
    for ka, kb, kE in ((kXa, kXb, kXE), (kYa, kYb, kYE)):
        lo = np.where(side, kE - eE, kb - eb)
        chord = (ka + ea) + lam * ((kb + eb) - (ka + ea)) + 2.0 ** -48
        hi = np.where(side, np.where(den > 0, chord, ka + ea), ka + ea)
        C = len(lo)
        slo = lo.sum() - 2 * C * U * np.abs(lo).sum()
        shi = hi.sum() + 2 * C * U * np.abs(hi).sum()
        out.append((dn(slo / C), up(shi / C)))
    (Xlo, Xhi), (Ylo, Yhi) = out
    Glo, Ghi = dn(Xlo - up(T * Yhi)), up(Xhi - dn(T * Ylo))
    Alo, Ahi = dn(dn(Xlo / Yhi) - T), up(up(Xhi / Ylo) - T)
    return dict(X=(Xlo, Xhi), Y=(Ylo, Yhi), G=(Glo, Ghi), A=(Alo, Ahi),
                t=(tlo[0], thi[0]), capped=bool(capped[0]))

def orthoscheme_point(l, a):
    """innermost-family coordinates of the orthoscheme with foot-edges a_1..a_4
    (v_k = sum_{m < k} a_m e_m): t_k = |v_k|, g_jk = t_j / t_k."""
    t = np.sqrt(np.cumsum(np.asarray(a, float) ** 2))
    return l, np.array([t[i] / t[j] for (i, j) in PAIRS]), t

# ------------------------------------------------------------------ records
HELD = ("HELD (every line of this record): d = 5; T = T(5) = 15/8; l in [1, %.3f] (>= T^(1/5), exact check); "
        "Gram entries g_ik in [0, 1] (closure; g -> 0 handled by the cap); caps: fixed TCAP = %.1f and the box cap "
        "min(TCAP, t_k^lo) (ratio 1.25), better route per box; root grid 4 (l) x 2^6 (g); beta quadrature: Freudenthal "
        "n^3 cells, cascade n = 4 -> 8 -> 16; split rule = best of the 3 widest (l scaled by 1/(L_HI-1)) halvings probed "
        "at n = 4; FAIL width 2^-24; rounding: 1 ulp outward (small arrays), a-priori REL = 2^-46, HERR = 2^-40 (per-cell "
        "path); NOT varied: the innermost-family reduction (tkread 4.2), the class clause c_1 = foot or |c_1| >= r_2 "
        "(tkread 1.4), Lemma M (tkread 4.1)." % (L_HI, TCAP))

class Rec:
    def __init__(self, path, title):
        self.f = open(path, 'w')
        self.say("GENERATED-ARTIFACT (regenerate, do not edit) -- %s" % title)
        self.say("generator: chain/trkcert_cert.py  CONTENT-HASH sha256[:16] = %s (this file alone; no project-local import)" % ENGINE_HASH)
        self.say(HELD)
    def say(self, *a):
        line = " ".join(str(x) for x in a)
        self.f.write(line + "\n"); self.f.flush()
        print(line, flush=True)
    def close(self):
        self.f.close()

def mp_h(q, l, dps=40):
    import mpmath as mp
    mp.mp.dps = dps
    q = mp.mpf(float(q)); l = mp.mpf(float(l)); T_ = mp.mpf(15) / 8
    qq = min(q, mp.mpf(1)); w = l * l + qq
    br = mp.mpf(2) / (3 * l) - 1 / mp.sqrt(w) + (l * l / 3) / (w * mp.sqrt(w))
    return (qq * qq / 4 - T_ * br) / (q * q)

def lemmaU_1d(Q, K0=64, Tv=T, maxdepth=12):
    """certify G(M_orth(l), l) > 0 for l in [1, L_HI] by adaptive bisection in l.
    Returns (ok, list of (l0, l1, lb))."""
    todo = [(L_LO + (L_HI - L_LO) * i / K0, L_LO + (L_HI - L_LO) * (i + 1) / K0, 0) for i in range(K0)]
    todo[-1] = (todo[-1][0], L_HI, 0)
    done = []; ok = True
    while todo:
        L = np.array([(a, b) for a, b, _ in todo])
        Mlo, Mhi = orth_M(L)
        lb, _ = lower_M_fast(Q, Mlo, Mhi, L[:, 0], Tv)
        nxt = []
        for (a, b, dpt), v in zip(todo, lb):
            if v > 0:
                done.append((a, b, v))
            elif dpt >= maxdepth:
                done.append((a, b, v)); ok = False
            else:
                m = 0.5 * (a + b); nxt += [(a, m, dpt + 1), (m, b, dpt + 1)]
        todo = nxt
    done.sort()
    return ok, done

# ------------------------------------------------------------------ the branch-and-bound driver
WMIN = 2.0 ** -24          # a box whose every scaled width is below this and still open is a FAIL leaf

def roots(nl=4, ng=2):
    """the root grid: l in nl equal pieces (float endpoints shared), each g_ik in ng pieces."""
    le = [L_LO + (L_HI - L_LO) * i / nl for i in range(nl)] + [L_HI]
    ge = [i / ng for i in range(ng + 1)]
    out = []
    for i in range(nl):
        for gi in itertools.product(range(ng), repeat=6):
            b = np.zeros((7, 2))
            b[0] = (le[i], le[i + 1])
            for m in range(6):
                b[1 + m] = (ge[gi[m]], ge[gi[m] + 1])
            out.append(b)
    return np.array(out)

def run_bnb(rootboxes, rec, tag, batch=512):
    quads = [Quad(4), Quad(8), Quad(16)]
    probe = quads[0]
    stack = [rootboxes]
    leaves = np.zeros(4, np.int64)            # open(FAIL), G>0, Lemma U, infeasible
    byn = {4: 0, 8: 0, 16: 0, 104: 0, 108: 0, 116: 0}
    vol = np.zeros(4)
    minlb = INF; argmin = None
    evals = 0; maxdepth_w = 1.0
    fails = []
    t0 = time.time()
    while stack:
        box = stack.pop()
        while len(box) < batch and stack:
            box = np.concatenate([box, stack.pop()])
        st, lb, un = classify(box, quads)
        evals += len(box)
        w = (box[:, :, 1] - box[:, :, 0]) * SCALE[None, :]
        v = np.prod(box[:, :, 1] - box[:, :, 0], axis=1)
        for k in (1, 2, 3):
            sel = st == k
            leaves[k] += sel.sum(); vol[k] += v[sel].sum()
        c1 = st == 1
        if c1.any():
            for nn in byn:
                byn[nn] += int((un[c1] == nn).sum())
            j = np.argmin(np.where(c1, lb, INF))
            if lb[j] < minlb:
                minlb = lb[j]; argmin = box[j].copy()
        op = st == 0
        if not op.any():
            continue
        small = op & (w.max(1) < WMIN)
        for j in np.nonzero(small)[0]:
            fails.append(box[j].copy()); leaves[0] += 1; vol[0] += v[j]
        op = op & ~small
        if op.any():
            maxdepth_w = min(maxdepth_w, w[op].max(1).min())
            ch, _ = split_best(box[op], probe)
            for k in range(0, len(ch), batch):
                stack.append(ch[k:k + batch])
    return dict(leaves=leaves, byn=byn, vol=vol, minlb=minlb, argmin=argmin, evals=evals,
                minw=maxdepth_w, fails=fails, secs=time.time() - t0)

def bnb_shard(shard, nshards, path, nl=4, ng=2):
    rec = Rec(path, "trkcert B&B shard %d of %d over the innermost family (TR-K), scale-free form G" % (shard, nshards))
    R = roots(nl, ng)
    mine = [i for i in range(len(R)) if i % nshards == shard]
    rec.say("ROOT GRID: l in %d pieces x each g in %d pieces = %d roots; this shard takes roots i = %d mod %d (%d roots); "
            "Lemma U dismissal (status 2) %s" % (nl, ng, len(R), shard, nshards, len(mine),
                                                 "ENABLED" if USE_LEMMA_U else "DISABLED -- every leaf is certified by G > 0 directly or is Gram-infeasible"))
    rec.say("VERDICT RULE, IN WORDS: a leaf is CERTIFIED iff (status 1) the certified lower bound of G over the leaf is > 0 "
            "AND the cap clearance holds, or (status 2) every t_k <= 1 on the leaf (Lemma U, certified separately in stage 2), "
            "or (status 3) every Gram matrix in the leaf has a negative 3x3 principal minor. Anything else is a FAIL.")
    tot = np.zeros(4, np.int64); vtot = np.zeros(4); allfails = []; gmin = INF; gargs = None; ev = 0
    for i in mine:
        r = run_bnb(R[i:i + 1], rec, "root%d" % i)
        tot += r['leaves']; vtot += r['vol']; allfails += r['fails']; ev += r['evals']
        if r['minlb'] < gmin:
            gmin = r['minlb']; gargs = r['argmin']
        rv = float(np.prod(R[i][:, 1] - R[i][:, 0]))
        rec.say("root %4d  l=[%.4f,%.4f] g-lo=%s  leaves[FAIL,G>0,U,infeas]=%s  cert-by-n=%s  evals=%d  min lb(G>0 leaves)=%.3e  "
                "vol covered/root=%.15f  smallest open width=%.2e"
                % (i, R[i][0, 0], R[i][0, 1], ''.join('%d' % int(2 * x) for x in R[i][1:, 0]), r['leaves'].tolist(), r['byn'],
                   r['evals'], r['minlb'], r['vol'].sum() / rv, r['minw']))
    rec.say("SHARD TOTAL leaves[FAIL,G>0,U,infeas]=%s evals=%d FAIL-leaves=%d min lb over G>0 leaves=%.6e at box %s"
            % (tot.tolist(), ev, len(allfails), gmin, None if gargs is None else np.round(gargs, 6).tolist()))
    for fb in allfails[:50]:
        rec.say("FAIL leaf:", np.array2string(fb, precision=17))
    rec.say("SHARD DONE shard=%d/%d verdict=%s" % (shard, nshards, "ALL-CERTIFIED" if len(allfails) == 0 else "HAS-FAILS"))
    rec.close()

# ------------------------------------------------------------------ stage 1: points, rulers, plants
FLATGAIN = {"regular": 0.02720, "sqrt2": 0.09180, "fat": 1.23126, "needle-fg": 1.34176, "l=1.05": 0.18361, "degen-fg": 0.05448}
TKREAD = {"regular": 0.027201, "sqrt2": 0.091802, "fat": 1.231288, "needle-tk": 1.354515, "l=1.02": 0.089037,
          "l=1.05": 0.183614, "l=1.1": 0.346123, "l=1.13": 0.446563}
SIGMA5 = (0.5256977505, 0.5257159143)      # certified, eq1_EQUALITY-LEDGER.md L157

def named_points():
    r = np.sqrt([1 / 3, 1 / 2, 3 / 5, 2 / 3]); areg = np.sqrt(np.diff(np.r_[0, r ** 2]))
    def minimal(l):
        tsq = np.array([4 / 3, 1.5, 1.6, 5 / 3]) - l * l
        return np.sqrt(np.diff(np.r_[0, tsq]))
    return {"regular": (1.0, areg), "sqrt2": (1.0, np.r_[areg[:3], np.sqrt(1 - 0.6)]), "fat": (1.0, 1.5 * areg),
            "needle-fg": (1.0, np.array([3, 0.1, 0.1, 0.1])), "needle-tk": (1.0, np.r_[3.0, areg[1:]]),
            "degen-fg": (1.0, np.array([np.sqrt(1 / 3), np.sqrt(1 / 6), np.sqrt(1 / 6), 1e-4])),
            "l=1.02": (1.02, minimal(1.02)), "l=1.05": (1.05, minimal(1.05)), "l=1.1": (1.1, minimal(1.1)),
            "l=1.13": (1.13, minimal(1.13))}

def stage1(path):
    import numba
    rec = Rec(path, "trkcert stage 1 -- point enclosures, rulers, plants, orientation gate, reduction tests")
    rec.say("[1] exact constants: L_HI^5 >= 15/8: %s;  T25_HI^5 >= (15/8)^2: %s"
            % (Fraction(L_HI) ** 5 >= T_F, Fraction(T25_HI) ** 5 >= T_F ** 2))
    hlo, hhi = h_thin(np.array([1.0]), np.array([1.0]))
    rec.say("    N_1(1) = h_1(1) in [%.12f, %.12f] > 0 (K3's hypothesis; N_l(1) is nondecreasing in l by K1): %s"
            % (hlo[0], hhi[0], bool(hlo[0] > 0)))
    # [2] kernel ruler vs mpmath (40 digits), away from and at the kink q = 1
    rng = np.random.default_rng(20260930)
    qs = np.r_[rng.uniform(0.04, 1.0, 3000), rng.uniform(1.0, 9.0, 1000), [1.0, 0.04, 9.0]]
    ls = np.r_[rng.uniform(1.0, L_HI, 4000), [1.0, 1.0, L_HI]]
    hf = h_float(qs, ls)
    err = np.array([abs(float(mp_h(q, l)) - f) * q * q for q, l, f in zip(qs, ls, hf)])
    rec.say("[2] RULER h_float vs mpmath (40 digits) at %d points q in [0.04, 9], l in [1, %.3f]: max |error| * q^2 = %.3e "
            "= %.1f u;  the model's allowance HERR = 2^-40 = 8192 u  -> %s"
            % (len(qs), L_HI, err.max(), err.max() / U, "PASS" if err.max() < HERR else "FAIL"))
    th_lo, th_hi = h_thin(qs, ls)
    inside = np.all((th_lo <= hf + HERR / qs ** 2) & (th_hi >= hf - HERR / qs ** 2))
    mpin = np.all([(a <= float(mp_h(q, l)) <= b) for a, b, q, l in zip(th_lo[:500], th_hi[:500], qs[:500], ls[:500])])
    rec.say("    RULER the ulp-outward h_thin encloses the mpmath value at 500 points: %s; h_thin and h_float +- HERR/q^2 overlap everywhere: %s"
            % ("PASS" if mpin else "FAIL", "PASS" if inside else "FAIL"))
    # [3] exact cell mean: n = 1 (one cell = the whole simplex) against Dirichlet moments E b_i b_j = (1 + d_ij)/20
    Q1 = Quad(1)
    Mr = rng.uniform(0, 1, (1, 10))
    Ex = (np.sum(Mr[0, :4]) * 2 + np.sum(Mr[0, 4:]) * 2) / 20.0     # sum_ij M_ij (1+d_ij)/20, off-diag counted twice
    _, _, det = Q1.lower_M(Mr, Mr, np.array([1.0]), return_detail=True)
    rec.say("[3] RULER exact cell mean E q (n = 1) vs the Dirichlet(1,1,1,1) moments: [%.15f, %.15f] vs %.15f -> %s"
            % (det['Ea'][0, 0], det['Eb'][0, 0], Ex, "PASS" if det['Ea'][0, 0] <= Ex <= det['Eb'][0, 0] else "FAIL"))
    # [4] compiled kernel vs numpy path
    for n in (4, 8, 16):
        Q = Quad(n)
        x = np.concatenate([rng.uniform(1, L_HI, (2000, 1)), rng.uniform(0, 1, (2000, 6))], 1)
        box = np.stack([x, np.minimum(x + rng.uniform(0, 0.05, (2000, 7)), [L_HI] + [1] * 6)], -1)
        a, ao = lower_fast(Q, box); b, bo = Q.lower(box)
        fin = np.isfinite(b)
        rec.say("[4] RULER compiled kernel vs numpy path, n = %d, 2000 random boxes: max |diff| = %.2e, same -inf set: %s, same cap flags: %s, "
                "fraction certified %.3f"
                % (n, np.max(np.abs(a[fin] - b[fin])), bool(np.all(np.isfinite(a) == fin)), bool(np.all(ao == bo)), np.mean((a > 0) & ao)))
    # [5] named points: two-sided enclosures vs flatgain and tkread (untruncated t, uncapped)
    Q = Quad(32)
    rec.say("[5] RULERS named points (explicit radii, uncapped), n = 32; A_K = cone average of rho_H^5 within arctan(1/l) of the wall axis, minus T:")
    for k, (l, a) in named_points().items():
        l, g, t = orthoscheme_point(l, a)
        e = enclose_point(Q, l, g, t_explicit=t)
        chk = []
        for src, D in (("flatgain", FLATGAIN), ("tkread", TKREAD)):
            if k in D:
                chk.append("%s %+.6f %s" % (src, D[k], "INSIDE" if e['A'][0] - 5e-6 <= D[k] <= e['A'][1] + 5e-6 else "OUTSIDE"))
        rec.say("    %-10s l=%.3f t=%s  A_K in [%+.6f, %+.6f]  G in [%.6e, %.6e]  | %s"
                % (k, l, np.round(t, 4).tolist(), e['A'][0], e['A'][1], e['G'][0], e['G'][1], "; ".join(chk)))
        if k == "regular":
            reg = e
    Jb = h_thin(np.array([1.0]), np.array([1.0]))
    # closed form for any simplex whose face lies outside B(foot,1): A_K = 1/(4 J(l^2,1)) - T, J(1,1) = 2/3 - 2^-1/2 + 2^-3/2/3
    J11 = 2 / 3 - 2 ** -0.5 + (2 ** -1.5) / 3
    rec.say("    CLOSED FORM (a ruler of a different kind): a face with every |y| >= 1 has A_K = 1/(4 J(l^2,1)) - T; at l = 1 this is %.6f"
            % (1 / (4 * J11) - T))
    lo_s, hi_s = SIGMA5
    rec.say("[6] RULER Rogers at the regular extremal: 1/sigma_5 - T in [%.6f, %.6f] (certified sigma_5 interval); mine [%.6f, %.6f] -> %s; "
            "my sigma_5 = 1/(A_K + T) in [%.10f, %.10f]"
            % (1 / hi_s - T, 1 / lo_s - T, reg['A'][0], reg['A'][1],
               "INTERSECT" if (reg['A'][0] <= 1 / lo_s - T and reg['A'][1] >= 1 / hi_s - T) else "DISJOINT",
               1 / (reg['A'][1] + T), 1 / (reg['A'][0] + T)))
    # [7] plants and [8] orientation gate at the extremal thin box
    l, g, t = orthoscheme_point(*named_points()["regular"])
    x = np.concatenate([[l], g]); tb = np.stack([x, x], -1)[None]
    for n in (8, 32):
        Qn = Quad(n)
        base, _ = lower_fast(Qn, tb)
        rec.say("[7] PLANT at the regular extremal (thin box), n = %d: verdict comparison 'lower bound of G > 0'; true T gives lb = %+.3e -> %s"
                % (n, base[0], "CERTIFIED" if base[0] > 0 else "not certified"))
        for Tp in (1.9020, 1.9030, 1.9500):
            lbp, _ = lower_fast(Qn, tb, Tv=Tp)
            rec.say("      planted T' = %.4f (%s 1/sigma_5 = 1.9022): lb = %+.3e, moved by %+.3e -> %s"
                    % (Tp, "<" if Tp < 1.9022 else ">", lbp[0], lbp[0] - base[0],
                       "CERTIFIED" if lbp[0] > 0 else "NOT certified (the plant FIRES)" if Tp > 1.9022 else "not certified (resolution)"))
    reduction_tests(rec, rng)
    enclosure_tests(rec, rng)
    # [14] the B&B's own classifier, planted: boxes of half-width 2^-12 about the extremal
    quads = [Quad(4), Quad(8), Quad(16)]
    w = 2.0 ** -12
    bx = np.stack([np.maximum(x - w, [1.0] + [0] * 6), np.minimum(x + w, [L_HI] + [1] * 6)], -1)[None]
    global USE_LEMMA_U
    keep = USE_LEMMA_U
    USE_LEMMA_U = False          # as in the record B&B: Lemma U's dismissal does not see T'
    for Tp in (T, 1.9020, 1.9030):
        st, lbv, un = classify(bx, quads, Tv=Tp)
        if Tp == T:
            verdict = "as required (certified)" if st[0] == 1 else "FAILED: the true T must certify"
        elif Tp > 1.9022:
            verdict = "the plant FIRES (open)" if st[0] == 0 else "PLANT DID NOT FIRE"
        else:
            verdict = "certified" if st[0] == 1 else "open (below 1/sigma_5: resolution, not a failure)"
        rec.say("[14] DRIVER PLANT: the B&B classifier (Lemma U off) on the box of half-width 2^-12 about the regular extremal, "
                "T' = %.4f: status %d (1 = certified, 0 = open), lb = %+.3e -> %s" % (Tp, st[0], lbv[0], verdict))
    USE_LEMMA_U = keep
    Q8 = Quad(8)
    base, _ = lower_fast(Q8, tb)
    for bound in (0.004, 0.003):
        rec.say("[8] ORIENTATION GATE: feed the claim 'G >= %.3f at the extremal' (true G = 0.003575): the comparison 'lb > bound' reads %s -> %s"
                % (bound, bool(base[0] > bound), "correctly REJECTED" if (bound > 0.003575 and not base[0] > bound) else
                   "correctly accepted" if (bound < 0.003575 and base[0] > bound) else "GATE FAILED"))
    rec.close()

def _gram(g):
    G = np.eye(4)
    for m, (i, j) in enumerate(PAIRS):
        G[i, j] = G[j, i] = g[m]
    return G

def reduction_tests(rec, rng):
    """rule 13: the two reductions this certificate adds, tested AWAY from equality, cost printed."""
    R2f = np.array([4 / 3, 1.5, 1.6, 5 / 3])
    Q = Quad(16)
    costs = []; viol = 0; tries = 0
    while len(costs) < 200 and tries < 200000:
        tries += 1
        l = rng.uniform(1, L_HI); g = rng.uniform(0.5, 1, 6); Gm = _gram(g)
        if np.linalg.eigvalsh(Gm)[0] <= 0:
            continue
        a = np.sqrt(R2f - l * l); t = np.zeros(4)
        for k in range(4):
            t[k] = max([a[k]] + [t[i] / Gm[i, k] for i in range(k)]) * (1 + rng.exponential(0.05))
        if t.max() > 1:
            continue
        e = enclose_point(Q, l, g, t_explicit=t)
        eo = enclose_point(Q, l, np.array([a[i] / a[j] for i, j in PAIRS]), t_explicit=a)
        costs.append(e['G'][0] - eo['G'][1])
        viol += e['G'][1] < eo['G'][0]
    c = np.array(costs)
    rec.say("[9] REDUCTION TEST Lemma U (G(M) >= G(M_orth(l)) when every t_k <= 1) on %d random ADMISSIBLE, NON-innermost simplices "
            "(radii inflated by 1 + Exp(0.05) at each step, Gram entries in [0.5,1]): violations %d; certified cost G - G_orth "
            "quantiles (0, .1, .5, .9, 1) = %s" % (len(c), viol, np.round(np.quantile(c, [0, .1, .5, .9, 1]), 5).tolist()))
    from scipy.stats import qmc
    S = qmc.Sobol(4, seed=1).random(2 ** 17) * 2 - 1
    S = S[np.sum(S * S, 1) <= 1]
    r = np.sqrt(np.sum(S * S, 1))
    res = []; tries = 0
    while len(res) < 200 and tries < 100000:
        tries += 1
        l = rng.uniform(1, L_HI); g = rng.uniform(0.02, 1, 6); Gm = _gram(g)
        if np.linalg.eigvalsh(Gm)[0] <= 1e-3:
            continue
        a = np.sqrt(R2f - l * l); t = np.zeros(4)
        for k in range(4):
            t[k] = max([a[k]] + [t[i] / Gm[i, k] for i in range(k)])
        if t.max() <= TCAP:
            continue
        Uv = np.linalg.cholesky(Gm)
        V = t[:, None] * Uv; Vp = np.minimum(t, TCAP)[:, None] * Uv
        c = np.linalg.solve(V.T, S.T).T; cp = np.linalg.solve(Vp.T, S.T).T
        inD = (c >= 0).all(1) & (c.sum(1) <= 1); inDp = (cp >= 0).all(1) & (cp.sum(1) <= 1)
        nest = not (inDp & ~inD).any()
        diff = inD & ~inDp
        rho0 = np.sqrt(max(T ** 0.4 - l * l, 0))
        f = 1 - T * (l * l + r * r) ** -2.5
        res.append(((r[diff].min() if diff.any() else np.inf) - rho0, (f * diff).mean() * np.pi ** 2 / 2 * l / 5, diff.sum(), nest))
    res = np.array(res, dtype=float)
    ne = res[:, 2] > 0
    rec.say("[10] REDUCTION TEST Lemma C (the cap, I(S) >= I(S')) by a Sobol ray/point evaluator of a different kind (2^17 points in B^4, "
            "membership by barycentric solve) on %d random innermost simplices with some t_k > TCAP: capped face nested in the true one: %s; "
            "nonempty difference region in %d; min over them of (min |p| on (Delta minus Delta') cap B(0,1) - rho_0) = %+.4f (must be >= 0); "
            "cost I(S) - I(S') estimates: min %.2e, median %.2e"
            % (len(res), bool(res[:, 3].all()), int(ne.sum()), res[ne, 0].min(), res[ne, 1].min(), np.median(res[ne, 1])))

def enclosure_tests(rec, rng):
    """rule 19: the box enclosures must contain the pointwise objects they claim to enclose."""
    R2f = np.array([4 / 3, 1.5, 1.6, 5 / 3])
    nbad_M = nbad_psd = nbad_clear = nplant_M = 0; nM = npsd = ncl = 0; slack = []
    for it in range(3000):
        lo = np.r_[rng.uniform(1, L_HI), rng.uniform(0, 1, 6)]
        w = np.r_[rng.uniform(0, 0.03), rng.uniform(0, 0.4, 6)]
        hi = np.minimum(lo + w, np.r_[L_HI, np.ones(6)])
        box = np.stack([lo, hi], -1)[None]
        for tau_mode in (0, 1):
            tau = None if tau_mode == 0 else box_caps(box)
            Mlo, Mhi, tlo, thi, capped = family_M(box, TCAP, tau)
            infeas = psd_infeasible(box)[0]
            clear = cap_clear_analytic(box, TCAP, tau)[0]
            for _ in range(5):
                x = lo + rng.uniform(size=7) * (hi - lo)
                l, g = x[0], x[1:]
                Gm = _gram(g)
                a = np.sqrt(R2f - l * l); t = np.zeros(4)
                for k in range(4):
                    t[k] = max([a[k]] + [t[i] / Gm[i, k] if Gm[i, k] > 0 else np.inf for i in range(k)])
                taup = np.r_[np.inf, np.full(3, TCAP)] if tau is None else tau[0]
                tp = np.minimum(t, taup)
                M = np.outer(tp, tp) * Gm
                Mv = np.r_[[M[k, k] for k in range(4)], [M[i, j] for (i, j) in PAIRS]]
                nM += 1
                if not (np.all(Mv >= Mlo[0] * (1 - 1e-12) - 1e-300) and np.all(Mv <= Mhi[0] * (1 + 1e-12) + 1e-300)):
                    nbad_M += 1
                # PLANT: the same test against an enclosure shrunk by 3% on both sides must fire
                mid = 0.5 * (Mlo[0] + Mhi[0]); rad = 0.5 * (Mhi[0] - Mlo[0])
                if not (np.all(Mv >= mid - 0.97 * rad - 1e-15) and np.all(Mv <= mid + 0.97 * rad + 1e-15)):
                    nplant_M += 1
                ev = np.linalg.eigvalsh(Gm)[0]
                if ev >= 0:
                    npsd += 1
                    nbad_psd += bool(infeas)
                    if clear and np.isfinite(tp).all():
                        # true min of q over the capped face by dense sampling of the 3-simplex
                        B = rng.dirichlet(np.ones(4), 4000)
                        B = np.r_[B, np.eye(4)]
                        qmin = np.min(np.einsum('bi,ij,bj->b', B, M, B))
                        ncl += 1
                        nbad_clear += qmin < T25_HI - l * l - 1e-12 and qmin < (T ** 0.4 - l * l)
                        slack.append(qmin - (T ** 0.4 - l * l))
    rec.say("[11] ENCLOSURE TEST (could fail): %d points drawn inside 3000 random boxes x {fixed cap, box cap}: the pointwise M "
            "(from the definition, float) lies in the box's [M_lo, M_hi]: violations %d;  PLANT (the enclosure shrunk to 97%% of its "
            "radius): violations %d (must be > 0)" % (nM, nbad_M, nplant_M))
    rec.say("[12] ENCLOSURE TEST: %d of those points have a PSD Gram; how many sat in a box flagged Gram-infeasible: %d (must be 0)"
            % (npsd, nbad_psd))
    rec.say("[13] ENCLOSURE TEST: at %d PSD points in boxes whose ANALYTIC cap clearance passed, the sampled min of q over the capped "
            "face fell below rho_0^2: %d times (must be 0); smallest sampled slack min q - rho_0^2 = %+.4f (the test's reach)"
            % (ncl, nbad_clear, min(slack) if slack else np.nan))

def main():
    import numba
    numba.set_num_threads(1)
    cmd = sys.argv[1]
    if cmd == "stage1":
        stage1(sys.argv[2])
    elif cmd == "stage2":
        stage2(sys.argv[2])
    elif cmd == "bnb":
        global USE_LEMMA_U
        USE_LEMMA_U = not (len(sys.argv) > 5 and sys.argv[5] == "noU")
        bnb_shard(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    elif cmd == "agg":
        aggregate(sys.argv[2], sys.argv[3:])
    else:
        raise SystemExit("usage: stage1 OUT | stage2 OUT | bnb SHARD NSHARDS OUT | agg OUT SHARDFILES...")

def aggregate(path, files):
    """pool the shard records: REFUSE unless every shard names this engine's hash, every
    shard reached SHARD DONE, and the roots covered are exactly 0..N-1 once each."""
    import re
    rec = Rec(path, "trkcert B&B aggregate over %d shard records" % len(files))
    hashes = set(); roots_seen = []; tot = np.zeros(4, np.int64); ev = 0; mins = []; done = 0; fails = 0; volbad = 0; nodisU = 0
    nroots = len(roots())
    for fn in files:
        txt = open(fn).read().splitlines()
        h = [ln for ln in txt if ln.startswith("generator:")][0].split("= ")[1].split()[0]
        hashes.add(h)
        for ln in txt:
            if ln.startswith("root "):
                roots_seen.append(int(ln.split()[1]))
                m = re.search(r"leaves\[FAIL,G>0,U,infeas\]=\[(\d+), (\d+), (\d+), (\d+)\]", ln)
                tot += np.array([int(x) for x in m.groups()])
                ev += int(re.search(r"evals=(\d+)", ln).group(1))
                mins.append(float(re.search(r"min lb\(G>0 leaves\)=(\S+)", ln).group(1)))
                vc = float(re.search(r"vol covered/root=(\S+)", ln).group(1))
                volbad += abs(vc - 1.0) > 1e-9
            if ln.startswith("SHARD DONE"):
                done += 1
                fails += "HAS-FAILS" in ln
        noU = any(ln.startswith("ROOT GRID") and "DISABLED" in ln for ln in txt)
        nodisU += noU
        rec.say("pooled %s: engine hash %s; Lemma U dismissal %s" % (fn, h, "DISABLED" if noU else "ENABLED"))
    rec.say("engine hashes pooled: %s (this engine: %s)" % (sorted(hashes), ENGINE_HASH))
    cover = sorted(roots_seen) == list(range(nroots))
    rec.say("roots covered exactly once: %s (%d of %d); shards DONE: %d of %d; shards with FAIL leaves: %d; roots whose leaf volumes "
            "do not sum to the root volume (float, 1e-9): %d" % (cover, len(roots_seen), nroots, done, len(files), fails, volbad))
    rec.say("TOTAL leaves [FAIL, G>0, Lemma U, Gram-infeasible] = %s; boxes evaluated = %d; min certified lower bound of G over G>0 leaves = %.3e"
            % (tot.tolist(), ev, min(mins)))
    ok = (hashes == {ENGINE_HASH}) and cover and done == len(files) and fails == 0 and tot[0] == 0 and volbad == 0
    rec.say("shards run with Lemma U DISABLED: %d of %d (then every leaf is G > 0 certified directly or Gram-infeasible)" % (nodisU, len(files)))
    rec.say("AGGREGATE VERDICT: %s" % ("CERTIFIED -- every root of [1, %.3f] x [0,1]^6 is covered by certified leaves" % L_HI if ok
                                        else "NOT CERTIFIED (see the lines above)"))
    rec.close()

def stage2(path):
    rec = Rec(path, "trkcert stage 2 -- the near-regular region: Lemma U and the 1-D certificate of G(M_orth(l), l) > 0")
    rec.say("VERDICT RULE, IN WORDS: every l-interval must carry a certified lower bound of G(M_orth(l), l) that is > 0; "
            "a non-positive bound after 12 bisections is a FAIL.")
    for n in (8, 16):
        Q = Quad(n)
        ok, done = lemmaU_1d(Q)
        lbs = np.array([d[2] for d in done])
        cover = all(done[i][1] == done[i + 1][0] for i in range(len(done) - 1)) and done[0][0] == L_LO and done[-1][1] == L_HI
        rec.say("n = %d: %d l-intervals, all certified: %s; min lb = %.6e on [%.6f, %.6f]; max lb = %.4e; intervals tile [1, %.3f] exactly: %s"
                % (n, len(done), ok, lbs.min(), done[int(lbs.argmin())][0], done[int(lbs.argmin())][1], lbs.max(), L_HI, cover))
        for a, b, v in done[:6]:
            rec.say("   [%.6f, %.6f]  lb = %.6e" % (a, b, v))
    Q = Quad(8)
    for Tp in (1.9020, 1.9030):
        L = np.array([[1.0, 1.0]]); Mlo, Mhi = orth_M(L)
        lb, _ = lower_M_fast(Quad(32), Mlo, Mhi, L[:, 0], Tp)
        base, _ = lower_M_fast(Quad(32), Mlo, Mhi, L[:, 0], T)
        rec.say("PLANT T' = %.4f at l = 1 (n = 32): lb = %+.3e (true T: %+.3e; moved by %+.3e) -> %s"
                % (Tp, lb[0], base[0], lb[0] - base[0], "fires (not certified)" if not lb[0] > 0 else "certified"))
        okp, donep = lemmaU_1d(Q, Tv=Tp, maxdepth=6)
        rec.say("   planted 1-D certificate at T' = %.4f, n = 8: all certified = %s (%s)" % (Tp, okp,
                "must be False: T' > 1/sigma_5 = 1.90220" if Tp > 1.9022 else "T' < 1/sigma_5: False is resolution at n = 8, not a failure"))
    rec.say("STAGE 2 DONE")
    rec.close()

if __name__ == "__main__":
    main()
