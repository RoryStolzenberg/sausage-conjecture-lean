#!/usr/bin/env python3
"""chain/s3cert_triple.py -- LANE S3CERT.  A CERTIFIED DEGREE-3 LOWER BOUND ON THE BIG-CAP UNION
AT d = 5, as a third per-band candidate for the pointed engine's corner evaluation.

Registry shard chain/registry.d/s3-certified-degree3-union-bound--s3cert.md (written before this
file).  chain/smalldesign2_lcds.py is imported READ-ONLY (rule 2) for its tables, its outward
inflation and its `ints_lo_from`, which this file EXTENDS in a function of its own.

=========================================================================================
(1) THE BOUND.  Binomial moments S_j = E[C(N, j)] of the count N in {0..m} of big caps
    containing a direction u.  For every integer i in [1, m-1] the cubic
        f_i(z) = 1 + (z - i)(z - i - 1)(z - m) / (i (i+1) m)
    has f_i(0) = 0 and f_i(z) <= 1 for z in {1, ..., m}: f_i(z) - 1 is c (z-i)(z-i-1)(z-m) with
    c > 0, negative for 1 <= z < i (three negative factors), zero at i, i+1, negative on
    (i+1, m) (two positive factors, one negative) and zero at m.  Hence
        P(N >= 1) = E[1{N >= 1}] >= E[f_i(N)] = y1 S1 + y2 S2 + y3 S3,
    where, expanding in the binomial basis z = C(z,1), z^2 = 2C(z,2) + C(z,1),
    z^3 = 6C(z,3) + 6C(z,2) + C(z,1),
        y1 = (i + 2m - 1) / ((i+1) m) > 0,
        y2 = -2 (2i + m - 2) / (i (i+1) m) < 0,
        y3 = 6 / (i (i+1) m) > 0.
    This is the Boros-Prekopa (1989) dual-feasible basis {i, i+1, m} for the lower bound on
    P(N >= 1) from three binomial moments; the maximum over i is the LP optimum ("sharpest from
    (S1, S2, S3)"), which is only a ruler here (R-LP) -- VALIDITY for each i is the two lines
    above and is all the certificate uses.  The SIGNS fix the input directions: S1 LOWER, S2 UPPER,
    S3 LOWER.  Applied per v-band exactly as the engine applies Dawson-Sankoff (an integer chosen
    per band; the pointwise inequality holds at every v, so it integrates against w(v) >= 0):
        cand_i[band] = y1 * m * Cb_lo[band] + y2 * SLam_hi[band] + y3 * S3_lo[band].
    S1(v) = m sigma_cap(b(v)) because every big cap has the same radius b(v); S2 is the engine's
    pair-lens sum, read at the box's LOWER angles (Lam is non-increasing in the angle); S3 is
    this file's, read at the box's UPPER angles (Theorem M below).

(2) THE TRIPLE INTERSECTION AT d = 5 IS A VOLUME IN B^3.  For u uniform on S^{d-1} and V a
    k-dimensional subspace, the orthogonal projection P_V u has density on the unit ball of V
    proportional to (1 - |x|^2)^{(d-k-2)/2}: over x with |x| < 1 the fibre is a sphere of
    dimension d-k-1 and radius sqrt(1 - |x|^2), area ~ (1-|x|^2)^{(d-k-1)/2}, and the graph
    parametrisation of S^{d-1} over the x-coordinates carries the factor (1 - |x|^2)^{-1/2}.
    At (d, k) = (5, 3) the exponent is 0: P_V u is UNIFORM on B^3.  Three caps
    cap(eta_j, b) = {<u, eta_j> >= c}, c = cos b = sqrt(y), with eta_j in a 3-space V (any V
    containing them; rank 2 is included), depend on u only through P_V u, so
        sigma_5( cap_1 ∩ cap_2 ∩ cap_3 ) = vol{x in B^3 : <x, e_j> >= c, j = 1,2,3} / vol(B^3),
    e_j the eta_j written in V.  The k = 1 check: (2 - 3c + c^3)/4 both from the ball cap and from
    (1/2) I_{1-c^2}(2, 1/2) (ruler R-CB reproduces the engine's Cb table through this route).

(3) THE RADIAL LAYER-CAKE.  Uniform on B^3 = int_0^1 3 rho^2 d rho x uniform on the sphere of
    radius rho; on it the three half-spaces cut caps of angular radius alpha = arccos(c / rho)
    (empty for rho < c).  With A_3(alpha; G) the normalised (÷4 pi) area on S^2 of three caps of
    common radius alpha at the pair angles G, and s = c / rho,
        sigma_3(c; G) = int_c^1 3 rho^2 A_3(arccos(c/rho)) d rho = 3 c^3 int_c^1 s^{-4} A_3(arccos s) ds.
    Phi(s) := s^{-4} A_3(arccos s) is NON-INCREASING in s (both factors are), so on a grid
    s_0 < ... < s_n = 1 the right-endpoint Riemann sum is a LOWER bound of every tail integral
    and the left-endpoint sum an UPPER bound; the grid is geometric so the relative loss is
    uniform in c (~ 4 (r - 1) of the value at ratio r), and both sums are kept so the width is
    PRINTED beside the value (rule 13).  A_3 itself is closed-form by Gauss-Bonnet on S^2: a
    small circle of angular radius alpha has geodesic curvature cot(alpha), arc element
    sin(alpha) d phi, so an arc of azimuthal extent L contributes cos(alpha) L; at a vertex where
    circles A and B meet the exterior turning angle is omega_AB with
    cos(omega_AB) = (cos g_AB - cos^2 alpha) / sin^2 alpha (the angle at the vertex of the
    isosceles spherical triangle e_A, v, e_B); a region that is a disc has
        area = 2 pi - cos(alpha) sum_arcs L - sum_vertices omega.
    Equal radii make the case structure small: the arc of circle A inside cap B is the single
    azimuth interval |phi - phi_B| <= h_AB, h_AB = arccos(cot(alpha) tan(g_AB / 2)) <= pi/2, so
    circle A meets the region in ONE arc (two intervals of extent <= pi meet in one interval),
    the region has 0, 2 or 3 vertices, and the vertex pattern must match the arc pattern (three
    circles each with one vertex per pair, or one pair's two vertices and no third arc).  Any
    node whose pattern does not match is REFUSED by returning 0 for it -- a sound lower bound --
    and COUNTED.  Rulers: R-POLAR, the exact identity A_3(pi/2) = (2 pi - g12 - g13 - g23)/(4 pi)
    (the region for hemispheres is the polar triangle, whose angles are pi minus the sides);
    R-MP, mpmath at 30 digits on random and near-degenerate (alpha, G) to calibrate the float
    inflation; R-MC, direct S^4 Monte Carlo of the triple intersection; R-CB / R-LAM, the
    engine's certified single-cap and lens tables reproduced by the same layer-cake with
    A_1 = (1 - cos alpha)/2 and the lens A_2 (the intervals must overlap).

(4) THEOREM M (monotonicity).  sigma_3 is NON-INCREASING in each pair angle on the realizable
    set R = {gamma_ab <= gamma_ac + gamma_bc (all three), gamma_12 + gamma_13 + gamma_23 <= 2 pi},
    for ANY three radii (equal radii are not needed).  Proof.  Fix e_2, e_3 and rotate e_1 on the
    cone {<e_1, e_3> = cos gamma_13} away from e_2: e_1' ⊥ e_1, e_1' ⊥ e_3, <e_1', e_2> < 0.  The
    region B^3 ∩ {<x, e_j> >= c_j} changes only through its face F_1 on the plane <x, e_1> = c_1,
    and by the first variation  d vol / dt = int_{F_1} <x, e_1'> dA.  Write x = c_1 e_1 + z with
    z in the face plane and coordinates (s, t) along e_1' and along e_3⊥ = e_3 - cos(gamma_13) e_1
    (orthogonal because <e_1', e_3⊥> = 0).  The face is the disc |z| <= sqrt(1 - c_1^2) cut by
    <z, e_3⊥> >= c_3 - c_1 cos gamma_13 -- a condition on t alone -- and by <z, e_2⊥> >= c_2 -
    c_1 cos gamma_12, where e_2⊥ has s-component <e_2, e_1'>/|e_1'| < 0, so this is s <= s*(t)
    for every t.  Hence on every t-slice s runs over [-L(t), min(L(t), s*(t))] and
    int s ds = (min(L, s*)^2 - L^2)/2 <= 0.  So d vol / dt <= 0: each partial derivative is <= 0
    wherever it exists.  R is a convex polytope in angle space; for p <= q coordinatewise in the
    interior the segment is interior and monotone, and p <= q on the boundary is reached from
    interior pairs (1-e)p + e z <= (1-e)q + e z, z the interior point (pi/2, pi/2, pi/2), by
    continuity of sigma_3 in the Gram (e_j = rows of the continuous square root G^{1/2}; the
    indicator converges off the null boundary planes).  QED.  Rule 13, where it is tight: at the
    box's upper corner exactly, and the box slop is the difference from the lower corner's
    value, printed by the engine copy at the worst box.
    CONSEQUENCE for a box: every realizable point of the box lies coordinatewise below the
    CLAMPED upper corner (each hi angle replaced by min(hi, sum of the other two hi's, 2 pi minus
    the other two lo's), iterated; each clamp only removes angle triples no realizable point of
    the box has), so S3_lo(box) = sum over triples of Lambda3_lo[band](clamped corner) when the
    clamped corner is realizable, and 0 (counted) when it is not.

HELD in every result line: d = 5 only (the module REFUSES any other d), NS3 sub-panels per band,
the s-grid (N_SGRID, S_MIN), the float inflation INFL3_REL / INFL3_ABS, and the counts of refused
nodes, non-realizable corners and memo hits.
"""
import hashlib
import itertools
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import smalldesign2_lcds as sd2          # READ-ONLY (rule 2)

INFL3_REL = 1e-10     # outward inflation of every closed-form node (calibrated by ruler R-MP;
INFL3_ABS = 1e-14     #  the engine's own is 1e-13; arccos near +-1 costs digits, hence more)
N_SGRID = 8000        # geometric s-grid on [S_MIN, 1] for the Phi suffix table
S_MIN = 0.03          # below the smallest c any band sub-panel uses (c = sqrt(y_hi) >= sqrt(1/(2 NB NS3)))
NS3 = 32              # y sub-panels per band for the S3 integral (S_MIN must stay below sqrt(1/(2 NB NS3)))
MEMO_MAX = 200000
TWO_PI = 2.0 * math.pi

STATS = {"nodes": 0, "refused_nodes": 0, "triples": 0, "nonreal_corners": 0, "clamped": 0,
         "memo_hits": 0, "memo_clears": 0}
_MEMO = {}


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    files = [os.path.abspath(__file__)]
    for mod in ("smalldesign2_lcds", "smalldesign1_probe", "smalldesign1_ds",
                "soakstock6_remsearch_v2"):
        p = os.path.join(HERE, mod + ".py")
        if os.path.exists(p):
            files.append(p)
    for f in sorted(files):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def lo3(x, n=1.0):
    x = np.asarray(x, dtype=np.float64)
    return x - np.abs(x) * (n * INFL3_REL) - n * INFL3_ABS


def hi3(x, n=1.0):
    x = np.asarray(x, dtype=np.float64)
    return x + np.abs(x) * (n * INFL3_REL) + n * INFL3_ABS


# ============================================================ (1) the cubic family
def poly3_coeffs(m):
    """[(i, y1, y2, y3)] for i = 1..m-1: P(N>=1) >= y1 S1 + y2 S2 + y3 S3, with y1, y3 > 0 > y2."""
    out = []
    for i in range(1, m):
        den = i * (i + 1) * m
        out.append((i, (i + 2 * m - 1) / ((i + 1) * m), -2.0 * (2 * i + m - 2) / den, 6.0 / den))
    return out


def ints_lo_from3(tb, m, SLam_hi, SSsm_hi, S3_lo, kmax=None, onecap=True, zero=True, s3=True):
    """sd2.ints_lo_from with the cubic candidates appended per band.

    Sound for ANY configuration whose per-band pair sum is <= SLam_hi, whose per-band triple
    sum is >= S3_lo, and whose per-band Boole small sum is <= SSsm_hi.  Returns (Ints_lo, kvec):
    kvec[band] in 1..kmax is the Dawson-Sankoff k, kmax+1 the one-cap floor, kmax+2 zero,
    kmax+2+i the cubic with index i."""
    Cb = tb.Cb_lo
    kmax = kmax or (m + 3)
    ks = np.arange(1, kmax + 1, dtype=np.float64)
    cand = (2.0 * m / (ks[:, None] + 1.0)) * Cb[None, :] \
        - (2.0 / (ks[:, None] * (ks[:, None] + 1.0))) * SLam_hi[None, :]
    cand = sd2.lo_(cand, 8.0)
    opts = [cand]
    if onecap:
        opts.append(Cb[None, :])
    if zero:
        opts.append(np.zeros((1, tb.NB)))
    if s3:
        S3_lo = np.asarray(S3_lo, dtype=np.float64)
        if S3_lo.shape != (tb.NB,):
            raise ValueError("S3_lo must be a per-band vector")
        for (i, y1, y2, y3) in poly3_coeffs(m):
            c3 = y1 * m * Cb + y2 * SLam_hi + y3 * S3_lo
            opts.append(sd2.lo_(c3, 8.0)[None, :])
    allc = np.vstack(opts)
    jj = np.argmax(allc, axis=0)
    best = allc[jj, np.arange(tb.NB)]
    kvec = jj + 1
    return float(sd2.lo_(np.sum(best - SSsm_hi), 2 * tb.NB + 4.0)), kvec


# ============================================================ (3) closed forms on S^2
def _tri_angles(g12, g13, g23):
    """Vertex angles (at e1, e2, e3) of the spherical triangle with sides g23, g13, g12."""
    c12, c13, c23 = math.cos(g12), math.cos(g13), math.cos(g23)
    s12, s13, s23 = math.sin(g12), math.sin(g13), math.sin(g23)

    def ang(cx, cy, cz, sy, sz):        # angle opposite side x, adjacent sides y, z
        v = (cx - cy * cz) / (sy * sz)
        return math.acos(max(-1.0, min(1.0, v)))
    return (ang(c23, c12, c13, s12, s13), ang(c13, c12, c23, s12, s23),
            ang(c12, c13, c23, s13, s23))


def _arc_len(hB, hC, sep):
    """Length of the intersection of the azimuth arcs [-hB, hB] and [sep - hC, sep + hC]
    (each of extent <= pi, sep in [0, pi]) on the circle, including the wrap-around piece."""
    L = np.maximum(0.0, np.minimum(hB, sep + hC) - np.maximum(-hB, sep - hC))
    L = L + np.maximum(0.0, (sep + hC) - (TWO_PI - hB))
    return L


def tri_A3(alpha, g12, g13, g23):
    """Normalised area (÷4pi) on S^2 of cap(e1,alpha)∩cap(e2,alpha)∩cap(e3,alpha), alpha an array
    in [0, pi/2], the pair angles scalars in (0, pi] forming a REALIZABLE triple (caller checks).
    Returns (A, n_refused): nodes whose case pattern is inconsistent get 0 (a sound lower bound)
    and are counted.  Every value is a FLOAT closed form; the caller inflates outward."""
    alpha = np.asarray(alpha, dtype=np.float64)
    A = np.zeros_like(alpha)
    live = (alpha > 0.5 * max(g12, g13, g23))          # every pair of caps overlaps
    if not np.any(live):
        return A, 0
    a = alpha[live]
    ca, sa = np.cos(a), np.sin(a)
    c12, c13, c23 = math.cos(g12), math.cos(g13), math.cos(g23)
    s12, s13, s23 = math.sin(g12), math.sin(g13), math.sin(g23)
    ang1, ang2, ang3 = _tri_angles(g12, g13, g23)
    cot = ca / sa
    h12 = np.arccos(np.clip(cot * math.tan(0.5 * g12), -1.0, 1.0))
    h13 = np.arccos(np.clip(cot * math.tan(0.5 * g13), -1.0, 1.0))
    h23 = np.arccos(np.clip(cot * math.tan(0.5 * g23), -1.0, 1.0))
    L1 = _arc_len(h12, h13, ang1)        # circle 1 inside caps 2 and 3
    L2 = _arc_len(h12, h23, ang2)        # circle 2 inside caps 1 and 3
    L3 = _arc_len(h13, h23, ang3)        # circle 3 inside caps 1 and 2
    detG = max(0.0, 1.0 - c12 * c12 - c13 * c13 - c23 * c23 + 2.0 * c12 * c13 * c23)
    sqd = math.sqrt(detG)

    def nvert(cab, sab, cac, cbc):
        lam = ca / (1.0 + cab)
        nu2 = np.maximum(0.0, 1.0 - 2.0 * ca * ca / (1.0 + cab)) / (sab * sab)
        nu = np.sqrt(nu2)
        base = lam * (cac + cbc)
        return (base + nu * sqd >= ca).astype(np.int64) + (base - nu * sqd >= ca).astype(np.int64)
    n12 = nvert(c12, s12, c13, c23)
    n13 = nvert(c13, s13, c12, c23)
    n23 = nvert(c23, s23, c12, c13)
    sa2 = sa * sa
    om12 = np.arccos(np.clip((c12 - ca * ca) / sa2, -1.0, 1.0))
    om13 = np.arccos(np.clip((c13 - ca * ca) / sa2, -1.0, 1.0))
    om23 = np.arccos(np.clip((c23 - ca * ca) / sa2, -1.0, 1.0))
    nV = n12 + n13 + n23
    narc = (L1 > 0).astype(np.int64) + (L2 > 0).astype(np.int64) + (L3 > 0).astype(np.int64)
    area = TWO_PI - ca * (L1 + L2 + L3) - (n12 * om12 + n13 * om13 + n23 * om23)
    ok_empty = (nV == 0) & (narc == 0)
    ok_tri = (nV == 3) & (n12 == 1) & (n13 == 1) & (n23 == 1) & (narc == 3)
    ok_lens = (nV == 2) & (narc == 2) & ((n12 == 2) | (n13 == 2) | (n23 == 2))
    ok_lens = ok_lens & (((n12 == 2) & (L3 == 0)) | ((n13 == 2) & (L2 == 0)) | ((n23 == 2) & (L1 == 0)))
    val = np.where(ok_empty, 0.0, area)
    good = ok_empty | ((ok_tri | ok_lens) & (area >= -1e-9))
    val = np.where(good, np.maximum(val, 0.0), 0.0)
    n_ref = int(np.sum(~good))
    A[live] = val / (4.0 * math.pi)
    STATS["nodes"] += int(a.size)
    STATS["refused_nodes"] += n_ref
    return A, n_ref


def lens_A2(alpha, g):
    """Normalised area on S^2 of two caps of radius alpha at angle g (the same Gauss-Bonnet)."""
    alpha = np.asarray(alpha, dtype=np.float64)
    A = np.zeros_like(alpha)
    live = alpha > 0.5 * g
    a = alpha[live]
    ca, sa = np.cos(a), np.sin(a)
    h = np.arccos(np.clip((ca / sa) * math.tan(0.5 * g), -1.0, 1.0))
    om = np.arccos(np.clip((math.cos(g) - ca * ca) / (sa * sa), -1.0, 1.0))
    A[live] = np.maximum(0.0, TWO_PI - 4.0 * ca * h - 2.0 * om) / (4.0 * math.pi)
    return A


def cap_A1(alpha):
    return 0.5 * (1.0 - np.cos(np.asarray(alpha, dtype=np.float64)))


# ============================================================ (3) the radial layer-cake
_SGRID = None


def sgrid():
    global _SGRID
    if _SGRID is None:
        _SGRID = S_MIN * np.exp(np.linspace(0.0, math.log(1.0 / S_MIN), N_SGRID + 1))
        _SGRID[-1] = 1.0
    return _SGRID


class Sigma:
    """Certified (lo, hi) for sigma(c) = 3 c^3 int_c^1 s^{-4} A(arccos s) ds, A non-decreasing in
    alpha, from the Phi suffix sums on the geometric s-grid."""

    def __init__(self, A_fn):
        s = sgrid()
        alpha = np.arccos(s)
        A = A_fn(alpha)
        if isinstance(A, tuple):
            A = A[0]
        Phi = A / s ** 4
        ds = np.diff(s)
        right = Phi[1:] * ds            # panel j: Phi at s_{j+1}, a lower bound of the panel integral
        left = Phi[:-1] * ds            # Phi at s_j, an upper bound
        self.suf_lo = np.concatenate([np.cumsum(right[::-1])[::-1], [0.0]])   # int_{s_k}^1, lower
        self.suf_hi = np.concatenate([np.cumsum(left[::-1])[::-1], [0.0]])    # upper
        self.s = s
        A0 = A_fn(np.array([math.pi / 2]))
        if isinstance(A0, tuple):
            A0 = A0[0]
        self.A0 = float(A0[0])          # sigma(0) = A(pi/2), the sup of sigma over c

    def lo(self, c):
        c = np.asarray(c, dtype=np.float64)
        if np.any(c < S_MIN):
            raise ValueError(f"c below S_MIN={S_MIN}: the s-grid does not reach it")
        k = np.searchsorted(self.s, c, side="left")          # first s_k >= c
        return lo3(3.0 * c ** 3 * self.suf_lo[k], float(N_SGRID) + 4.0)

    def hi(self, c):
        c = np.asarray(c, dtype=np.float64)
        k = np.clip(np.searchsorted(self.s, c, side="right") - 1, 0, None)   # last s_k <= c
        v = 3.0 * c ** 3 * self.suf_hi[k]
        v = np.where(c < S_MIN, self.A0, v)     # below the grid: sigma(c) <= sigma(0) = A(pi/2)
        return hi3(v, float(N_SGRID) + 4.0)


def band_grid(tb, ns3=None):
    """Sub-panel edges per band (NB, ns3+1) in y, and the weights w(y) = (d/2)(1-y)^{-(d+2)/2}."""
    ns3 = ns3 or NS3
    NB = tb.NB
    edges = np.linspace(0.0, 0.5, NB + 1)
    sub = np.linspace(0.0, 1.0, ns3 + 1)
    Y = edges[:-1, None] + (edges[1:] - edges[:-1])[:, None] * sub[None, :]     # (NB, ns3+1)
    d = tb.d
    W = (d / 2.0) * (1.0 - Y) ** (-(d + 2) / 2.0)
    return Y, W


def band_integral(tb, sig, ns3=None):
    """(Lam_lo, Lam_hi) per band of int_band w(y) sigma(sqrt(y)) dy from a Sigma object.
    sigma is non-increasing in c = sqrt(y) and w is increasing in y."""
    if tb.d != 5:
        raise ValueError("the uniform-B^3 reduction is a d = 5 statement; refusing d != 5")
    Y, W = band_grid(tb, ns3)
    ylo, yhi = Y[:, :-1], Y[:, 1:]
    dy = yhi - ylo
    w_lo = lo3(W[:, :-1], 4.0)
    w_hi = hi3(W[:, 1:], 4.0)
    s_lo = sig.lo(np.sqrt(yhi))
    s_hi = sig.hi(np.sqrt(np.maximum(ylo, S_MIN * S_MIN)))
    Llo = lo3(np.sum(w_lo * s_lo * dy, axis=1), yhi.shape[1] + 4.0)
    Lhi = hi3(np.sum(w_hi * s_hi * dy, axis=1), yhi.shape[1] + 4.0)
    return Llo, Lhi


# ============================================================ (4) boxes: the clamped corner
def realizable(g, tol=1e-12):
    a, b, c = g
    return (a <= b + c + tol and b <= a + c + tol and c <= a + b + tol
            and a + b + c <= TWO_PI + tol and min(g) >= 0.0 and max(g) <= math.pi + tol)


def clamp_corner(hi, lo):
    """The clamped upper corner of a triple's angle box (docstring (4)); None if not realizable."""
    a = [min(math.pi, x) for x in hi]
    l = list(lo)
    changed = False
    for _ in range(6):
        new = [min(a[0], a[1] + a[2], TWO_PI - l[1] - l[2]),
               min(a[1], a[0] + a[2], TWO_PI - l[0] - l[2]),
               min(a[2], a[0] + a[1], TWO_PI - l[0] - l[1])]
        if new == a:
            break
        changed = True
        a = new
    if changed:
        STATS["clamped"] += 1
    if not realizable(a):
        return None
    return tuple(a)


def lambda3_corner(tb, corner, ns3=None):
    """(Lam3_lo, Lam3_hi) per band for one triple at an exact realizable angle triple; memoised."""
    key = (tb.uid, ns3 or NS3) + tuple(sorted(corner))
    v = _MEMO.get(key)
    if v is not None:
        STATS["memo_hits"] += 1
        return v
    g12, g13, g23 = sorted(corner)
    sig = Sigma(lambda al: tri_A3(al, g12, g13, g23))
    v = band_integral(tb, sig, ns3)
    if len(_MEMO) >= MEMO_MAX:
        _MEMO.clear()
        STATS["memo_clears"] += 1
    _MEMO[key] = v
    return v


def s3_box(tb, m, glo, ghi, ns3=None):
    """(S3_lo, S3_hi) per band over an angle box: the sum over the C(m,3) triples of the triple
    intersection, LOWER at the clamped upper corner (Theorem M), UPPER at the lower corner
    (diagnostic only -- the width is the box slop of the S3 term)."""
    pairs = list(itertools.combinations(range(m), 2))
    idx = {p: q for q, p in enumerate(pairs)}
    S3lo = np.zeros(tb.NB)
    S3hi = np.zeros(tb.NB)
    ntrip = 0
    for (a, b, c) in itertools.combinations(range(m), 3):
        ntrip += 1
        STATS["triples"] += 1
        q = (idx[(a, b)], idx[(a, c)], idx[(b, c)])
        hi = (ghi[q[0]], ghi[q[1]], ghi[q[2]])
        lo = (glo[q[0]], glo[q[1]], glo[q[2]])
        corner = clamp_corner(hi, lo)
        if corner is None:
            STATS["nonreal_corners"] += 1
        else:
            S3lo = S3lo + lambda3_corner(tb, corner, ns3)[0]
        lc = tuple(max(x, 1e-9) for x in lo)
        if realizable(lc):
            S3hi = S3hi + lambda3_corner(tb, lc, ns3)[1]
        else:
            S3hi = S3hi + hi3(tb.Cb_hi, 2.0)        # a triple is at most one cap
    return lo3(S3lo, ntrip + 2.0), hi3(S3hi, ntrip + 2.0)


def s3_point(tb, m, g, ns3=None):
    """S3 (lo, hi) per band at an exact Gram (g the pair angles in combinations order)."""
    return s3_box(tb, m, g, g, ns3)


def held_line(ns3=None):
    return (f"S3: d=5-only NS3={ns3 or NS3} N_SGRID={N_SGRID} S_MIN={S_MIN} INFL3_REL={INFL3_REL} "
            f"INFL3_ABS={INFL3_ABS} cubic_i=[1,m-1] S1=m*Cb_lo S2=SLam_hi(lower angles) "
            f"S3=sum_triples Lambda3_lo(clamped upper corner) "
            f"stats={dict(STATS)}")


# ============================================================ RULERS (rule 7), abort on a miss
def _gram_vectors(g12, g13, g23, d=3):
    G = np.array([[1.0, math.cos(g12), math.cos(g13)],
                  [math.cos(g12), 1.0, math.cos(g23)],
                  [math.cos(g13), math.cos(g23), 1.0]])
    w, V = np.linalg.eigh(G)
    E = V * np.sqrt(np.clip(w, 0.0, None))[None, :]
    out = np.zeros((3, d))
    out[:, :3] = E
    return out


def ruler_polar(nrand=300, seed=20260925, out=print):
    """R-POLAR: A_3(pi/2) against the polar-triangle identity (2 pi - sum g)/(4 pi), exact."""
    rng = np.random.default_rng(seed)
    worst = 0.0
    n = 0
    rng_vals = []
    while n < nrand:
        g = rng.uniform(0.3, math.pi, 3)
        if not realizable(g) or max(g) >= math.pi - 1e-3:
            continue
        A, nr = tri_A3(np.array([math.pi / 2]), *g)
        ref = (TWO_PI - sum(g)) / (4.0 * math.pi)
        worst = max(worst, abs(A[0] - ref))
        rng_vals.append(ref)
        n += 1
    ok = worst < 1e-12
    out(f"R-POLAR: A_3 at alpha = 90 deg vs the polar-triangle identity (2pi - sum gamma)/4pi at "
        f"{nrand} random realizable triples; reference RANGES over [{min(rng_vals):.4f}, "
        f"{max(rng_vals):.4f}]; worst |difference| {worst:.3e}; tested: 'the Gauss-Bonnet closed "
        f"form equals the exact identity to 1e-12' -> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_mp(nrand=60, seed=20260925, out=print):
    """R-MP: the float closed form A_3 against an mpmath 30-digit evaluation of the same
    formula, at random and NEAR-DEGENERATE (alpha, G); calibrates INFL3_REL/INFL3_ABS."""
    from mpmath import mp, mpf, acos, cos, sin, tan, sqrt, pi
    mp.dps = 30
    rng = np.random.default_rng(seed)
    worst = 0.0
    n = 0
    tested = 0
    while n < nrand:
        g = rng.uniform(0.6, math.pi - 0.01, 3)
        if not realizable(g):
            continue
        n += 1
        alphas = list(rng.uniform(0.5 * max(g) + 1e-9, math.pi / 2, 4))
        alphas += [0.5 * max(g) + 1e-7, math.pi / 2 - 1e-9]     # near-degenerate
        for al in alphas:
            A, nr = tri_A3(np.array([al]), *g)
            if nr:
                continue
            # mp evaluation of the same case structure
            a = mpf(al)
            ca, sa = cos(a), sin(a)
            G = [mpf(x) for x in g]
            c = [cos(x) for x in G]
            s = [sin(x) for x in G]

            def ang(cx, cy, cz, sy, sz):
                v = (cx - cy * cz) / (sy * sz)
                v = max(mpf(-1), min(mpf(1), v))
                return acos(v)
            an1 = ang(c[2], c[0], c[1], s[0], s[1])
            an2 = ang(c[1], c[0], c[2], s[0], s[2])
            an3 = ang(c[0], c[1], c[2], s[1], s[2])
            cot = ca / sa

            def h(gx):
                v = cot * tan(gx / 2)
                v = max(mpf(-1), min(mpf(1), v))
                return acos(v)
            h12, h13, h23 = h(G[0]), h(G[1]), h(G[2])

            def arc(hB, hC, sep):
                L = max(mpf(0), min(hB, sep + hC) - max(-hB, sep - hC))
                return L + max(mpf(0), (sep + hC) - (2 * pi - hB))
            L1, L2, L3 = arc(h12, h13, an1), arc(h12, h23, an2), arc(h13, h23, an3)
            det = max(mpf(0), 1 - c[0] ** 2 - c[1] ** 2 - c[2] ** 2 + 2 * c[0] * c[1] * c[2])
            sqd = sqrt(det)

            def nv(cab, sab, cac, cbc):
                lam = ca / (1 + cab)
                nu = sqrt(max(mpf(0), 1 - 2 * ca * ca / (1 + cab))) / sab
                base = lam * (cac + cbc)
                return int(base + nu * sqd >= ca) + int(base - nu * sqd >= ca)
            n12, n13, n23 = nv(c[0], s[0], c[1], c[2]), nv(c[1], s[1], c[0], c[2]), nv(c[2], s[2], c[0], c[1])

            def om(cab):
                v = (cab - ca * ca) / (sa * sa)
                v = max(mpf(-1), min(mpf(1), v))
                return acos(v)
            area = 2 * pi - ca * (L1 + L2 + L3) - (n12 * om(c[0]) + n13 * om(c[1]) + n23 * om(c[2]))
            if n12 + n13 + n23 == 0:
                area = mpf(0)
            ref = float(max(mpf(0), area) / (4 * pi))
            worst = max(worst, abs(A[0] - ref))
            tested += 1
    ok = worst < 0.1 * (INFL3_REL + INFL3_ABS)
    out(f"R-MP: float A_3 vs mpmath(30 digits) of the same closed form at {tested} (alpha, G) "
        f"including near-degenerate alpha; worst |difference| {worst:.3e} against the inflation "
        f"INFL3_REL={INFL3_REL} INFL3_ABS={INFL3_ABS} (must be below a tenth of it); tested: "
        f"'the float evaluation is within the outward inflation' -> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_mc(tb, nconf=4, n=2_000_000, seed=20260925, out=print):
    """R-MC: direct S^4 Monte Carlo of sigma(cap∩cap∩cap) at random (c, G) against the certified
    (lo, hi) of Sigma -- sampling vs closed form + layer-cake (rule 7, different in kind)."""
    rng = np.random.default_rng(seed)
    ok = True
    k = 0
    worst_z = 0.0
    while k < nconf:
        g = rng.uniform(0.7, 2.0, 3)
        if not realizable(g):
            continue
        k += 1
        E = _gram_vectors(*g, d=5)
        sig = Sigma(lambda al: tri_A3(al, *sorted(g)))
        cs = [0.05, 0.2, 0.4, 0.6]
        u = rng.standard_normal((n, 5))
        u /= np.linalg.norm(u, axis=1)[:, None]
        a = u @ E.T
        for c in cs:
            p = float(np.mean(np.all(a >= c, axis=1)))
            se = math.sqrt(max(p * (1 - p), 1e-12) / n)
            lo, hi = float(sig.lo(c)), float(sig.hi(c))
            z = max(lo - p, p - hi, 0.0) / max(se, 1e-12)
            worst_z = max(worst_z, z)
            inside = (p >= lo - 4 * se) and (p <= hi + 4 * se)
            ok = ok and inside
            out(f"  R-MC gamma_deg={[round(math.degrees(x), 2) for x in g]} c={c:.2f}: MC "
                f"{p:.6f} +- {se:.1e} vs certified [{lo:.6f}, {hi:.6f}] width {hi - lo:.1e} "
                f"-> {'inside(4 s.e.)' if inside else 'OUTSIDE'}")
    out(f"R-MC: S^4 Monte Carlo of the triple intersection at {nconf} Grams x 4 radii, n={n}; "
        f"worst excursion {worst_z:.2f} s.e. beyond the enclosure; tested: 'the sampled measure "
        f"lies inside the certified enclosure to 4 s.e.' -> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_tables(tb, out=print):
    """R-CB / R-LAM: the engine's certified Cb and Lam tables reproduced through THIS file's
    layer-cake with A_1 and A_2 in place of A_3.  Two certified enclosures of one number must
    overlap; the width of each is printed."""
    ok = True
    sig1 = Sigma(cap_A1)
    lo, hi = band_integral(tb, sig1)
    over = np.all(hi >= tb.Cb_lo) and np.all(lo <= tb.Cb_hi)
    ok = ok and over
    out(f"R-CB: single cap through the layer-cake vs tb.Cb per band: mine [{lo.min():.6f}.."
        f"{hi.max():.6f}] width max {np.max(hi - lo):.2e}; engine width max "
        f"{np.max(tb.Cb_hi - tb.Cb_lo):.2e}; max |mid diff| {np.max(np.abs((lo + hi) / 2 - (tb.Cb_lo + tb.Cb_hi) / 2)):.2e}; "
        f"tested: 'the two enclosures overlap in every band' -> {'PASS' if over else 'FAIL'}")
    worst = 0.0
    for gdeg in (45.0, 60.0, 90.0, 120.0, 150.0):
        g = math.radians(gdeg)
        j = tb.lam_idx(g)
        gj = j * tb.dgam                       # the exact grid angle of column j
        sig2 = Sigma(lambda al: lens_A2(al, gj))
        lo, hi = band_integral(tb, sig2)
        Llo, Lhi = tb.Lam_lo[:, j], tb.Lam_hi[:, j]
        over = np.all(hi >= Llo) and np.all(lo <= Lhi)
        ok = ok and over
        worst = max(worst, float(np.max(np.abs((lo + hi) / 2 - (Llo + Lhi) / 2))))
        out(f"R-LAM gamma={math.degrees(gj):.4f} deg: lens through the layer-cake vs tb.Lam column "
            f"{j}: max |mid diff| {np.max(np.abs((lo + hi) / 2 - (Llo + Lhi) / 2)):.2e}, my width max "
            f"{np.max(hi - lo):.2e}, engine width max {np.max(Lhi - Llo):.2e} -> "
            f"{'overlap' if over else 'DISJOINT'}")
    out(f"R-LAM: tested: 'my lens enclosure overlaps the engine's Lam enclosure in every band at "
        f"5 angles' (worst mid diff {worst:.2e}) -> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_lp(m=5, nrand=200, seed=20260925, out=print):
    """R-LP: the cubic family's max over i against the LP optimum (scipy) at random feasible
    moment vectors; and its validity against the exact P(N>=1) of the sampled distribution."""
    from scipy.optimize import linprog
    from math import comb
    rng = np.random.default_rng(seed)
    worst_gap = 0.0
    worst_viol = -1.0
    for _ in range(nrand):
        q = rng.dirichlet(np.ones(m + 1) * rng.uniform(0.2, 2.0))
        S = [sum(comb(n, j) * q[n] for n in range(m + 1)) for j in (1, 2, 3)]
        P = 1.0 - q[0]
        fam = max(y1 * S[0] + y2 * S[1] + y3 * S[2] for (_, y1, y2, y3) in poly3_coeffs(m))
        worst_viol = max(worst_viol, fam - P)
        A = np.array([[comb(n, j) for n in range(m + 1)] for j in (1, 2, 3)], dtype=float)
        res = linprog(np.array([0.0] + [1.0] * m), A_eq=A, b_eq=np.array(S),
                      bounds=[(0, 1)] * (m + 1), method="highs")
        if res.success:
            worst_gap = max(worst_gap, abs(res.fun - fam))
    ok = worst_viol < 1e-12 and worst_gap < 1e-8
    out(f"R-LP: m={m}, {nrand} random distributions on {{0..m}}: max over i of the cubic bound "
        f"minus the TRUE P(N>=1) is at most {worst_viol:+.2e} (must be <= 0: validity), and it "
        f"differs from the scipy LP optimum from (S1,S2,S3) by at most {worst_gap:.2e} "
        f"(sharpness, a ruler only); tested: 'valid for every i and equal to the LP optimum' -> "
        f"{'PASS' if ok else 'FAIL'}")
    return ok


def ruler_monotone(nrand=200, seed=20260925, out=print):
    """R-MONO: Theorem M checked numerically: sigma_3 at a random realizable triple against the
    same triple with ONE angle raised (still realizable), at four radii; must not increase."""
    rng = np.random.default_rng(seed)
    worst = -1.0
    n = 0
    moved = 0.0
    while n < nrand:
        g = rng.uniform(0.7, 2.4, 3)
        if not realizable(g):
            continue
        j = rng.integers(0, 3)
        g2 = list(g)
        g2[j] = g2[j] + rng.uniform(0.01, 0.4)
        if not realizable(g2):
            continue
        n += 1
        s1 = Sigma(lambda al: tri_A3(al, *sorted(g)))
        s2 = Sigma(lambda al: tri_A3(al, *sorted(g2)))
        for c in (0.05, 0.2, 0.4, 0.6):
            a, b = float(s1.lo(c)), float(s2.hi(c))
            worst = max(worst, float(s2.lo(c)) - float(s1.hi(c)))
            moved = max(moved, a - b)
    ok = worst <= 0.0
    out(f"R-MONO: {nrand} random realizable triples, one angle raised by 0.01-0.4 rad, 4 radii: "
        f"max of (raised lo - original hi) = {worst:+.2e} (must be <= 0), largest decrease seen "
        f"{moved:.4f}; tested: 'raising a pair angle never raises sigma_3' -> {'PASS' if ok else 'FAIL'}")
    return ok


def run_rulers(tb, out=print, mc_n=2_000_000):
    out(f"# chain/s3cert_triple.py CONTENT-HASH {content_hash()}  {held_line()}")
    oks = [ruler_polar(out=out), ruler_mp(out=out), ruler_tables(tb, out=out),
           ruler_lp(out=out), ruler_monotone(out=out), ruler_mc(tb, n=mc_n, out=out)]
    out(f"# S3 rulers ran: R-POLAR R-MP R-CB R-LAM R-LP R-MONO R-MC -> all PASS = {all(oks)}; "
        f"refused nodes so far {STATS['refused_nodes']} of {STATS['nodes']}")
    return all(oks)


if __name__ == "__main__":
    tb = sd2.Tables(5, NB=16, NS=1024, NPSI=16000, NR=1201)
    ok = run_rulers(tb)
    sys.exit(0 if ok else 3)
