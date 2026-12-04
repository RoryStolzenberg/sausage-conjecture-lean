#!/usr/bin/env python3
r"""m5pass_ivk.py -- LANE M5PASS.  The directed-rounding INTERVAL LAYER of the m = 5 interval pass (chain/m5pass_PASS.md):
every discharge test of the v3 certified engine (r1m5b_cert3, hash 227431e632f9b52b) re-derived in interval arithmetic.

STATUS: LIVE -- interval layer of the pass engine chain/m5pass_eng.py (registry shard
chain/registry.d/r1-m5-interval-pass-engine--m5pass.md).

PROVENANCE.  Started from chain/m5ival_ivk.py (lane m5ival's PROTOTYPE; COPIED, not imported, so every edit is this
lane's).  Changes from that prototype:
 (D1) tri_area_iv's last subtraction had its operands swapped (helper m5gbrd, chain/m5gbrd_READ.md: r1m4read_iv.isub
      takes [b0, b1] and returns [a0 - b1, a1 - b0], so the old line gave [a0 - ex0/2, a1 - ex1/2], not an enclosure).
      FIXED: isub(a0, a1, 0.5 ex0, 0.5 ex1), each half rounded outward.
 (K)  tri_area_iv also returns a BRANCH MASK (which arc-intersection branches its circles took), and the lift
      reservoir-samples evaluations per mask for the kind-different ruler (chain/m5pass_ruler.py).
 (L)  the lift (which depends only on x, d, N) is cached per x.
 (T)  the S^3 lens table is BUILT here (interval upper Riemann sum on cert3's own nodes; S5), and the certified W_{Q_4}
      table is re-formed with the subtraction rounded down.
 (M)  the B234-MIXED branch, ported from r1m5b_cert3.box_cert (the prototype had none).
 (B)  the box-level tests take an EXTENDED box (root faces pushed outward by the caller) and their cosine bounds come
      from the interval cos over the box (r1m4read_iv.icos: -1 when pi is inside, +1 when 0 is).

ARITHMETIC.  r1m4read_iv's primitives (imported READ-ONLY; read by r1m4read, rulered there as K0): + - * / sqrt outward
(IEEE round-to-nearest is the only assumption), cos/sin by interval Taylor + Lagrange remainder, pi enclosed by
PI_LO < pi < PI_HI.  acos / asin VERIFIED (a libm value is only a candidate, accepted when the interval cos / sin at
its two ends proves the enclosure; bisection fallback).  No libm transcendental enters a bound.

THE KERNEL (tri_area_iv).  Gauss-Bonnet for the intersection of three caps of EQUAL cosine radius c, intrinsic (Gram
entries, law of cosines; no frame, no atan2), every decision taken only when its interval clears s2_inter3's margin
(ETA_R on divisors, ETA_A on angle comparisons), else the branch-free fallback (upper = one cap, lower = 0).  The
formula's second read is chain/m5gbrd_READ.md (G1-G6, (a)-(c) VERIFIED; D1 fixed here).
"""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from numba import njit
from r1m4read_iv import dn, up, iadd, isub, imul, isqr, idiv, isqrt, cos_pt, icos, isin, iacos, PI_LO, PI_HI
from r1m5b_eng import PAIRS, TRI, TRIP, QDP, QT, QD, gram_cos, worst_corner_q, geom_tests
import r1m5b_cert3 as C

ETA_A = 1e-4
ETA_R = 1e-2
TWOPI_LO = 2.0 * PI_LO
TWOPI_HI = up(2.0 * PI_HI)
INF = math.inf
NTRI = np.array(C.NTRI, dtype=np.int64)
DELTA = C.DELTA
PDY = C.PDY
WMAX = C.WMAX
GAMMA_LO = iacos(0.75, 0.75)[0]          # <= arccos(3/4): the outward lower root face
NSMP = 4                                  # reservoir samples per branch mask (kind-different ruler)


# ------------------------------------------------------------------------------------------ verified acos / asin
@njit(cache=True)
def iacos_v(z0, z1):
    """enclosure of acos over [z0, z1] (clipped to [-1, 1]), verified by the interval cos."""
    if z1 > 1.0:
        z1 = 1.0
    if z0 < -1.0:
        z0 = -1.0
    a_lo = math.acos(z1); a_hi = math.acos(z0)
    dl = 3e-14 * (1.0 + a_lo); dh = 3e-14 * (1.0 + a_hi)
    lo = -1.0; hi = -1.0
    for it in range(5):
        t = max(0.0, a_lo - dl)
        if t == 0.0:
            lo = 0.0; break
        c0, c1 = cos_pt(t)
        if c0 >= z1:
            lo = t; break
        dl *= 16.0
    for it in range(5):
        t = min(PI_HI, a_hi + dh)
        if t >= PI_HI:
            hi = PI_HI; break
        c0, c1 = cos_pt(t)
        if c1 <= z0:
            hi = t; break
        dh *= 16.0
    if lo < 0.0 or hi < 0.0:
        b0, b1 = iacos(z0, z1)
        if lo < 0.0:
            lo = b0
        if hi < 0.0:
            hi = b1
    return lo, hi


@njit(cache=True)
def _sin_pt(t):
    return isin(t, t)


@njit(cache=True)
def iasin_v(z0, z1):
    """enclosure of asin over [z0, z1] within [-1, 1], verified by the interval sin (increasing on [-pi/2, pi/2]; a
    candidate outside that range is outside asin's range too, so it is a valid bound either way)."""
    if z1 > 1.0:
        z1 = 1.0
    if z0 < -1.0:
        z0 = -1.0
    a_lo = math.asin(z0); a_hi = math.asin(z1)
    dl = 3e-14 * (1.0 + abs(a_lo)); dh = 3e-14 * (1.0 + abs(a_hi))
    lo = -INF; hi = INF
    ok_lo = False; ok_hi = False
    for it in range(5):
        t = a_lo - dl
        s0, s1 = _sin_pt(t)
        if s1 <= z0:
            lo = t; ok_lo = True; break
        dl *= 16.0
    for it in range(5):
        t = a_hi + dh
        s0, s1 = _sin_pt(t)
        if s0 >= z1:
            hi = t; ok_hi = True; break
        dh *= 16.0
    if not ok_lo:
        lo = -0.5 * PI_HI
    if not ok_hi:
        hi = 0.5 * PI_HI
    return lo, hi


@njit(cache=True)
def iacos_t(z0, z1):
    """acos, tight at both ends: |z| <= 0.7 by iacos_v; z > 0.7 by asin(sqrt((1 - z)(1 + z))); z < -0.7 by pi - that."""
    if z0 >= -0.7 and z1 <= 0.7:
        return iacos_v(z0, z1)
    if z0 > 0.7:
        a0, a1 = isub(1.0, 1.0, z0, z1)
        b0, b1 = iadd(1.0, 1.0, z0, z1)
        p0, p1 = imul(max(a0, 0.0), max(a1, 0.0), b0, b1)
        q0, q1 = isqrt(p0, p1)
        return iasin_v(q0, min(q1, 1.0))
    if z1 < -0.7:
        a0, a1 = iacos_t(-z1, -z0)
        return isub(PI_LO, PI_HI, a0, a1)
    return iacos_v(z0, z1)


# ------------------------------------------------------------------------------------------ the S^2 triple kernel
@njit(cache=True)
def _imod2pi(a0, a1):
    """reduce [a0, a1] by an integer multiple of the 2 pi enclosure chosen at the midpoint (any multiple is valid)."""
    k = math.floor(0.5 * (a0 + a1) / (2.0 * PI_LO))
    if k == 0:
        return a0, a1
    if k > 0:
        return isub(a0, a1, dn(k * TWOPI_LO), up(k * TWOPI_HI))
    return isub(a0, a1, dn(k * TWOPI_HI), up(k * TWOPI_LO))


@njit(cache=True)
def _dist_lo(a0, a1, t0, t1):
    """certified lower bound of |a - t| over the intervals."""
    if a0 > t1:
        return dn(a0 - t1)
    if t0 > a1:
        return dn(t0 - a1)
    return 0.0


@njit(cache=True)
def tri_dihedral(g):
    """D_i (i = 0, 1, 2): the angle of the spherical triangle at c_i, from the Gram entries g = (g01, g02, g12).
    Returns (D (3,2), r (3 pairs, 2), ok).  ok False if a needed divisor is not certified >= ETA_R."""
    D = np.empty((3, 2)); r = np.empty((3, 2))
    for p in range(3):
        a0, a1 = isqr(g[p], g[p])
        r[p, 0], r[p, 1] = isqrt(*isub(1.0, 1.0, a0, a1))
        if r[p, 0] < ETA_R:
            return D, r, False
    for i in range(3):
        if i == 0:
            pa = 0; pb = 1; po = 2
        elif i == 1:
            pa = 0; pb = 2; po = 1
        else:
            pa = 1; pb = 2; po = 0
        n0, n1 = isub(g[po], g[po], *imul(g[pa], g[pa], g[pb], g[pb]))
        d0, d1 = imul(r[pa, 0], r[pa, 1], r[pb, 0], r[pb, 1])
        q0, q1 = idiv(n0, n1, d0, d1)
        D[i, 0], D[i, 1] = iacos_t(q0, q1)
    return D, r, True


# branch-mask bits (OR over the three circles): which arc-intersection branch each circle took
BR_DEAD = 1        # a pair dead (circle outside that cap): the circle contributes nothing
BR_FULL = 2        # both other caps contain the whole circle (unreachable at equal radii: m5gbrd G4)
BR_ONE = 4         # one cap contains the whole circle, one arc (unreachable at equal radii)
BR_BINA = 8        # two arcs, B inside A
BR_PART = 16       # two arcs, B starts inside A and ends past it
BR_WRAP = 32       # B wraps past 2 pi, ends inside A (unreachable with D >= 0: m5gbrd (a))
BR_AINB = 64       # A inside B
BR_DISJ = 128      # two arcs, disjoint: the circle contributes nothing


@njit(cache=True)
def tri_area_iv(g, D, r, c0, c1):
    """(lo, hi, why, mask): why = 0 when every decision cleared its margin, else the number of the failing test (then
    lo, hi are meaningless and the caller must use the branch-free fallback); enclosure, in steradians, of the area of
    the intersection of three caps of cosine radius in [c0, c1] (0 < c0 <= c1 < 1) with Gram entries g; D, r from
    tri_dihedral."""
    mask = 0
    s0, s1 = isqrt(*isub(1.0, 1.0, *isqr(c0, c1)))
    if s0 < ETA_R:
        return 0.0, 0.0, 1, mask
    kap = np.empty((3, 2)); bet = np.empty((3, 2))
    dok = np.zeros(3, dtype=np.bool_); kok = np.zeros(3, dtype=np.bool_)
    stat = np.zeros(3, dtype=np.int64)      # per pair: 0 = arc, -1 = circle inside the other cap (no constraint), 1 = dead
    for p in range(3):
        d0, d1 = imul(s0, s1, r[p, 0], r[p, 1])
        dok[p] = d0 >= ETA_R
        if not dok[p]:
            continue
        n0, n1 = imul(c0, c1, *isub(1.0, 1.0, g[p], g[p]))
        k0, k1 = idiv(n0, n1, d0, d1)
        kap[p, 0] = k0; kap[p, 1] = k1
        kok[p] = _dist_lo(k0, k1, 1.0, 1.0) >= ETA_A and _dist_lo(k0, k1, -1.0, -1.0) >= ETA_A
        if kok[p]:
            if k1 < -1.0:
                stat[p] = -1
            elif k0 > 1.0:
                stat[p] = 1
            else:
                bet[p, 0], bet[p, 1] = iacos_t(k0, k1)
    ext = np.empty((3, 2)); eok = np.zeros(3, dtype=np.int64)       # 0 not computed, 1 ok, -1 margin failed
    c20, c21 = isqr(c0, c1)
    curv0 = 0.0; curv1 = 0.0; ex0 = 0.0; ex1 = 0.0; narcs = 0
    for i in range(3):
        if i == 0:
            pa = 0; pb = 1
        elif i == 1:
            pa = 0; pb = 2
        else:
            pa = 1; pb = 2
        dead = False
        for q in (pa, pb):
            if not dok[q]:
                return 0.0, 0.0, 2, mask
            if not kok[q]:
                return 0.0, 0.0, 3, mask
            if stat[q] == 1:
                dead = True
                break
        if dead:
            mask |= BR_DEAD
            continue
        for q in (pa, pb):
            if stat[q] == 0 and eok[q] == 0:
                e0, e1 = idiv(*isub(g[q], g[q], c20, c21), *isub(1.0, 1.0, c20, c21))
                if _dist_lo(e0, e1, 1.0, 1.0) < ETA_A or _dist_lo(e0, e1, -1.0, -1.0) < ETA_A:
                    eok[q] = -1
                else:
                    eok[q] = 1
                    ext[q, 0], ext[q, 1] = iacos_t(max(e0, -1.0), min(e1, 1.0))
        if stat[pa] == -1 and stat[pb] == -1:
            curv0, curv1 = iadd(curv0, curv1, *imul(TWOPI_LO, TWOPI_HI, c0, c1)); narcs += 1
            mask |= BR_FULL
            continue
        if stat[pa] == -1 or stat[pb] == -1:
            q = pb if stat[pa] == -1 else pa
            l0, l1 = iadd(bet[q, 0], bet[q, 1], bet[q, 0], bet[q, 1])
            if _dist_lo(l0, l1, 0.0, 0.0) < ETA_A:
                return 0.0, 0.0, 5, mask
            if eok[q] < 0:
                return 0.0, 0.0, 4, mask
            curv0, curv1 = iadd(curv0, curv1, *imul(l0, l1, c0, c1)); narcs += 1
            ex0, ex1 = iadd(ex0, ex1, *iadd(ext[q, 0], ext[q, 1], ext[q, 0], ext[q, 1]))
            mask |= BR_ONE
            continue
        # two arcs on circle i: A = [-b_a, b_a] (length la), B = [D - b_b, D + b_b] (length lb); S0 = start of A,
        # rr = start of B - S0 mod 2 pi
        la0, la1 = iadd(bet[pa, 0], bet[pa, 1], bet[pa, 0], bet[pa, 1])
        lb0, lb1 = iadd(bet[pb, 0], bet[pb, 1], bet[pb, 0], bet[pb, 1])
        rr0, rr1 = iadd(*isub(D[i, 0], D[i, 1], bet[pb, 0], bet[pb, 1]), bet[pa, 0], bet[pa, 1])
        if rr0 < 0.0 and rr1 > 0.0:
            return 0.0, 0.0, 6, mask
        if rr1 <= 0.0:
            rr0, rr1 = iadd(rr0, rr1, TWOPI_LO, TWOPI_HI)
        rr0, rr1 = _imod2pi(rr0, rr1)
        e_0, e_1 = iadd(rr0, rr1, lb0, lb1)
        m = _dist_lo(rr0, rr1, 0.0, 0.0)
        m = min(m, _dist_lo(rr0, rr1, TWOPI_LO, TWOPI_HI))
        m = min(m, _dist_lo(rr0, rr1, la0, la1))
        m = min(m, _dist_lo(e_0, e_1, la0, la1))
        m = min(m, _dist_lo(e_0, e_1, TWOPI_LO, TWOPI_HI))
        m = min(m, _dist_lo(*isub(e_0, e_1, TWOPI_LO, TWOPI_HI), la0, la1))
        if m < ETA_A:
            return 0.0, 0.0, 7, mask
        npieces = 0
        if rr1 < la0:                                   # B starts inside A
            if e_1 < la0:                               # B inside A
                p0, p1 = lb0, lb1; nb_a = 2             # both ends on circle pb's cap boundary
            else:
                p0, p1 = isub(la0, la1, rr0, rr1); nb_a = 1
            if _dist_lo(p0, p1, 0.0, 0.0) < ETA_A:
                return 0.0, 0.0, 8, mask
            if eok[pb] < 0 or (nb_a == 1 and eok[pa] < 0):
                return 0.0, 0.0, 4, mask
            curv0, curv1 = iadd(curv0, curv1, *imul(p0, p1, c0, c1)); narcs += 1; npieces += 1
            if nb_a == 2:
                ex0, ex1 = iadd(ex0, ex1, *iadd(ext[pb, 0], ext[pb, 1], ext[pb, 0], ext[pb, 1]))
                mask |= BR_BINA
            else:
                ex0, ex1 = iadd(ex0, ex1, *iadd(ext[pb, 0], ext[pb, 1], ext[pa, 0], ext[pa, 1]))
                mask |= BR_PART
        if e_0 > TWOPI_HI:                              # B wraps past 2 pi into the start of A
            w0, w1 = isub(e_0, e_1, TWOPI_LO, TWOPI_HI)
            if w1 < la0:
                p0, p1 = w0, w1; same = False
            else:
                p0, p1 = la0, la1; same = True          # A inside B
            if _dist_lo(p0, p1, 0.0, 0.0) < ETA_A:
                return 0.0, 0.0, 9, mask
            if eok[pa] < 0 or (not same and eok[pb] < 0):
                return 0.0, 0.0, 4, mask
            curv0, curv1 = iadd(curv0, curv1, *imul(p0, p1, c0, c1)); narcs += 1; npieces += 1
            if same:
                ex0, ex1 = iadd(ex0, ex1, *iadd(ext[pa, 0], ext[pa, 1], ext[pa, 0], ext[pa, 1]))
                mask |= BR_AINB
            else:
                ex0, ex1 = iadd(ex0, ex1, *iadd(ext[pa, 0], ext[pa, 1], ext[pb, 0], ext[pb, 1]))
                mask |= BR_WRAP
        if npieces == 0:
            mask |= BR_DISJ
            continue                                     # arcs disjoint: circle i contributes nothing
    if narcs == 0:
        return 0.0, 0.0, 0, mask
    a0, a1 = isub(TWOPI_LO, TWOPI_HI, curv0, curv1)
    # D1 FIX (m5gbrd_READ.md): subtract the interval [ex0/2, ex1/2]; isub(a, b) = [a0 - b1, a1 - b0]
    a0, a1 = isub(a0, a1, dn(0.5 * ex0), up(0.5 * ex1))
    return max(0.0, dn(a0)), up(a1), 0, mask


# ------------------------------------------------------------------------------------------ Beta CDFs and the lift
@njit(cache=True)
def _ipow15(s0, s1):
    q0, q1 = isqrt(s0, s1)
    return imul(s0, s1, q0, q1)


@njit(cache=True)
def betacdf_iv(s, r, d):
    """enclosure of the CDF of Beta(r/2, (d-r)/2) at the exact float s (r1m5b_cert3.betacdf's closed forms)."""
    if s <= 0.0:
        return 0.0, 0.0
    if s >= 1.0:
        return 1.0, 1.0
    q0, q1 = isqrt(*isub(1.0, 1.0, s, s))
    if r == 4:
        if d == 5:
            a0, a1 = isub(1.0, 1.0, *imul(1.5, 1.5, q0, q1))
            c0, c1 = imul(*imul(q0, q1, q0, q1), q0, q1)
            return iadd(a0, a1, *imul(0.5, 0.5, c0, c1))
        if d == 6:
            return isqr(s, s)
        c0, c1 = imul(*isqr(q0, q1), q0, q1)
        c5_0, c5_1 = imul(c0, c1, *isqr(q0, q1))
        a0, a1 = isub(1.0, 1.0, *imul(2.5, 2.5, c0, c1))
        return iadd(a0, a1, *imul(1.5, 1.5, c5_0, c5_1))
    if d == 5:
        return _ipow15(s, s)
    if d == 6:
        w0, w1 = isqrt(*imul(s, s, *isub(1.0, 1.0, s, s)))
        t0, t1 = isub(*imul(2.0, 2.0, s, s), 1.0, 1.0)
        # atan2(2s - 1, 2w) = asin(2s - 1) since (2s - 1)^2 + 4 s (1 - s) = 1 and 2w >= 0
        as0, as1 = iasin_v(t0, t1)
        u0, u1 = idiv(*imul(t0, t1, w0, w1), 4.0, 4.0)
        u0, u1 = iadd(u0, u1, *idiv(as0, as1, 8.0, 8.0))
        u0, u1 = iadd(u0, u1, *idiv(PI_LO, PI_HI, 16.0, 16.0))
        return idiv(u0, u1, *idiv(PI_LO, PI_HI, 8.0, 8.0))
    p0, p1 = _ipow15(s, s)
    p5_0, p5_1 = imul(p0, p1, s, s)
    return isub(*imul(2.5, 2.5, p0, p1), *imul(1.5, 1.5, p5_0, p5_1))


@njit(cache=True)
def lift_iv(x, r, d, N):
    """N cells; returns (c (N+1, 2) cap-cosine enclosures at the nodes, mlo (N), mup (N)).  Node 0 is s0 = the LOWER end
    of the cos^2 x enclosure, so the cells cover [cos^2 x, 1] (the upper sum needs that); nodes uniform as cert3's (any
    grid is valid: the masses are CDF differences at the floats actually used, and the cosines are taken there too)."""
    cx0, cx1 = cos_pt(x)
    s0lo, s0hi = isqr(cx0, cx1)
    Cc = np.empty((N + 1, 2)); mlo = np.empty(N); mup = np.empty(N)
    q0 = math.sqrt(1.0 - s0lo)
    F0 = 0.0; F1 = 0.0
    for i in range(N + 1):
        if r == 4 and d == 5:
            q = q0 * (1.0 - i / N)
            s = 1.0 - q * q
        else:
            s = s0lo + (1.0 - s0lo) * i / N
        if i == 0:
            s = s0lo
        elif i == N:
            s = 1.0
        if i == N:
            Cc[i, 0] = cx0; Cc[i, 1] = cx1
        else:
            sq0, sq1 = isqrt(s, s)
            Cc[i, 0], Cc[i, 1] = idiv(cx0, cx1, sq0, sq1)
        G0, G1 = betacdf_iv(s, r, d)
        if i > 0:
            m0, m1 = isub(G0, G1, F0, F1)
            mlo[i - 1] = max(0.0, m0); mup[i - 1] = m1
        F0 = G0; F1 = G1
    return Cc, mlo, mup


NCACHE = 32


def new_lift_cache():
    """per-level caches of lift_iv(x, 3, d, NTRI[level]) keyed by x (round-robin replacement)."""
    nl = NTRI.shape[0]; nmax = int(NTRI.max())
    return dict(X=np.full((nl, NCACHE), np.nan), C=np.zeros((nl, NCACHE, nmax + 1, 2)), MLO=np.zeros((nl, NCACHE, nmax)),
                MUP=np.zeros((nl, NCACHE, nmax)), NXT=np.zeros(nl, dtype=np.int64))


@njit(cache=True)
def lift_cached(x, d, level, CX, CC, CMLO, CMUP, CNXT):
    """slot index holding lift_iv(x, 3, d, NTRI[level]); computed on a miss (exact float key)."""
    for k in range(CX.shape[1]):
        if CX[level, k] == x:
            return k
    k = CNXT[level]
    CNXT[level] = (k + 1) % CX.shape[1]
    N = NTRI[level]
    Cc, mlo, mup = lift_iv(x, 3, d, N)
    CC[level, k, :N + 1, :] = Cc
    CMLO[level, k, :N] = mlo
    CMUP[level, k, :N] = mup
    CX[level, k] = x
    return k


@njit(cache=True)
def tri_bracket_lift(g, Cc, mlo, mup, N, cnt, SMPN, SMP):
    """(lower, upper) normalised bounds of the triple-intersection measure on S^{d-1}, Gram entries g, from a lift
    (Cc, mlo, mup) of N cells; ONE interval kernel evaluation per lift node serves both sums.  cnt[0] evaluations,
    cnt[1] fallbacks; SMPN[mask] counts clear evaluations per branch mask and SMP[mask] holds a reservoir sample of them
    (g01, g02, g12, c0, c1, lo, hi, mask) for the kind-different ruler."""
    D, r, okD = tri_dihedral(g)
    flo = np.empty(N + 1); fhi = np.empty(N + 1)
    for i in range(N + 1):
        c0 = Cc[i, 0]; c1 = Cc[i, 1]
        if c0 >= 1.0:
            flo[i] = 0.0; fhi[i] = 0.0; continue
        cnt[0] += 1
        lo = 0.0; hi = -1.0
        if okD:
            a0, a1, why, mask = tri_area_iv(g, D, r, c0, min(c1, 1.0))
            if why == 0:
                lo = dn(a0 / (4.0 * PI_HI)); hi = up(a1 / (4.0 * PI_LO))
                SMPN[mask] += 1
                n = SMPN[mask]
                slot = n - 1 if n <= SMP.shape[1] else np.random.randint(0, n)
                if slot < SMP.shape[1]:
                    SMP[mask, slot, 0] = g[0]; SMP[mask, slot, 1] = g[1]; SMP[mask, slot, 2] = g[2]
                    SMP[mask, slot, 3] = c0; SMP[mask, slot, 4] = min(c1, 1.0); SMP[mask, slot, 5] = a0; SMP[mask, slot, 6] = a1
                    SMP[mask, slot, 7] = mask
        if hi < 0.0:
            cnt[1] += 1
            lo = 0.0; hi = up(up(TWOPI_HI * up(1.0 - c0)) / (4.0 * PI_LO))
        flo[i] = lo; fhi[i] = hi
    L = 0.0; U = 0.0
    for i in range(N):
        U = up(U + up(fhi[i + 1] * mup[i]))
        if i >= 1:
            L = dn(L + dn(flo[i] * mlo[i]))
    return L, U


# ------------------------------------------------------------------------------------------ S^3 lens and its table
@njit(cache=True)
def lens3_iv_g(cg0, cg1, sg0, sg1, c0, c1):
    """enclosure of r1m5b_caplib.lens3(theta, y) (normalised S^3 lens of two radius-y caps at centre angle theta) over
    cos y in [c0, c1], given cos / sin of g = theta/2 as intervals, by the same closed form; decisions only when
    certain (else (0, 1), a valid enclosure of a normalised measure)."""
    if c0 >= cg1:
        return 0.0, 0.0
    if c1 >= cg0:
        return 0.0, 1.0                                 # undecided at the threshold y = theta/2
    sy0, sy1 = isqrt(*isub(1.0, 1.0, *isqr(c0, c1)))
    xP0, xP1 = idiv(c0, c1, cg0, cg1)
    t0, t1 = isub(sy0, sy1, *imul(xP0, xP1, sg0, sg1))
    xB0, xB1 = iadd(xP0, xP1, *imul(t0, t1, sg0, sg1))
    yB0, yB1 = imul(t0, t1, cg0, cg1)
    if xB0 <= 0.0:
        return 0.0, 1.0
    h0, h1 = isqrt(*iadd(*isqr(xB0, xB1), *isqr(yB0, yB1)))
    at0, at1 = iasin_v(*idiv(yB0, yB1, h0, h1))          # atan2(yB, xB) = asin(yB / h) for xB > 0
    v0, v1 = isub(at0, at1, *imul(xP0, xP1, yB0, yB1))
    v0, v1 = idiv(v0, v1, PI_LO, PI_HI)
    return max(0.0, v0), v1


@njit(cache=True)
def build_lens_table_iv(d, X0, X1, nth, nx, N, LT_H, out):
    """out[i, j] = certified UPPER bound of lens_d(theta_i, x_j) at EXACTLY r1m5b_cert3.build_lens_table's float nodes
    theta_i = i * LT_H, x_j = X0 + (X1 - X0) * j / nx, by the interval upper Riemann sum on cert3's own lift grid
    (S5: built, not verified).  theta_i >= 2 x_j: 0 (exact; the caps of every lifted radius y <= x_j are disjoint)."""
    for j in range(nx + 1):
        x = X0 + (X1 - X0) * j / nx
        Cc, mlo, mup = lift_iv(x, 4, d, N)
        for i in range(nth):
            th = i * LT_H
            if th >= 2.0 * x:
                out[i, j] = 0.0
                continue
            g = 0.5 * th
            cg0, cg1 = cos_pt(g)
            sg0, sg1 = isin(g, g)
            U = 0.0
            for k in range(N):
                c0 = Cc[k + 1, 0]; c1 = Cc[k + 1, 1]
                if c0 >= 1.0:
                    continue
                v0, v1 = lens3_iv_g(cg0, cg1, sg0, sg1, c0, min(c1, 1.0))
                U = up(U + up(v1 * mup[k]))
            out[i, j] = U


def w_table_iv(d):
    """the certified W_{Q_4} lower table: 4 siglo - ghi with the subtraction rounded DOWN (r1prove1 siglo, subm1 ghi);
    the same grid and the same xg <= 56 deg cut as r1m5b_cert3.load_W."""
    z = np.load(os.path.join(HERE, "subm1_qmfloor.npz")); z1 = np.load(os.path.join(HERE, "r1prove1_floor.npz"))
    xg = z["xg"]
    if not np.array_equal(xg, z1["xg"]):
        raise ValueError("subm1 / r1prove1 grids differ")
    keep = xg <= math.radians(56.0)
    s = z1["siglo_d%d" % d][keep]; gh = z["ghi_d%d_m4" % d][keep]
    if not (np.all(np.isfinite(s)) and np.all(np.isfinite(gh))):
        raise ValueError("non-finite W data in the kept range")
    W = np.array([dn(4.0 * float(a) - float(b)) for a, b in zip(s, gh)])
    return xg[keep].copy(), W


# ------------------------------------------------------------------------------------------ box-level interval tests
@njit(cache=True)
def cos_bounds(lo, hi, cd, cu):
    """cd[k] <= cos <= cu[k] over [lo_k, hi_k], k < 10 (interval cos; pi inside -> -1)."""
    for k in range(10):
        a, b = icos(lo[k], hi[k])
        cd[k] = a; cu[k] = min(1.0, b)


@njit(cache=True)
def b2_iv(lo, hi, LTI, X0, X1, W):
    """B2: the ten tabled lens uppers (interval table, theta node <= lo_k, x node >= x_hi) summed upward, < W."""
    if not (W >= 0.0):
        return False
    S2 = 0.0
    for k in range(10):
        S2 = up(S2 + C.lens_up(LTI, X0, X1, lo[k], hi[10]))
    return S2 < W


@njit(cache=True)
def noconv_A(A):
    """r1m5b_cert3.noconv_exact's exact integer KKT enumeration on a GIVEN integer corner A (5x5, diagonal 2^PDY):
    True iff PROVED that min over the simplex of lam^T A lam > 0."""
    for mask in range(1, 32):
        idx = np.empty(5, dtype=np.int64); k = 0
        for i in range(5):
            if (mask >> i) & 1:
                idx[k] = i; k += 1
        if k == 1:
            continue
        n = k + 1
        M = np.zeros((n, n), dtype=np.int64)
        for a in range(k):
            for b in range(k):
                M[a, b] = A[idx[a], idx[b]]
            M[a, k] = -1
            M[k, a] = 1
        Dd = C.det_int(M, n)
        if Dd == 0:
            continue
        sD = 1 if Dd > 0 else -1
        allpos = True
        for j in range(k):
            Mj = M.copy()
            for a in range(n):
                Mj[a, j] = 0
            Mj[k, j] = 1
            if C.det_int(Mj, n) * sD <= 0:
                allpos = False
                break
        if not allpos:
            continue
        Mt = M.copy()
        for a in range(n):
            Mt[a, k] = 0
        Mt[k, k] = 1
        if C.det_int(Mt, n) * sD <= 0:
            return False
    return True


@njit(cache=True)
def noconv_iv(cd):
    """NOCONV: the integer corner floor(2^PDY * cd_k) (cd = certified minimum of cos over the box, so every Gram matrix of
    the box dominates the corner entrywise), then the exact integer routine."""
    one = 1 << PDY
    A = np.zeros((5, 5), dtype=np.int64)
    for i in range(5):
        A[i, i] = one
    for k in range(10):
        c = cd[k] * one                                  # exact: a power-of-two scaling of a normal float
        v = int(math.floor(c))
        if v * 1.0 > c:
            v -= 1
        A[PAIRS[k, 0], PAIRS[k, 1]] = v; A[PAIRS[k, 1], PAIRS[k, 0]] = v
    return noconv_A(A)


@njit(cache=True)
def _q_iv(v, cu, cd):
    """certified upper bound of max over the box of v^T G v (v a float vector, entries cd <= g <= cu)."""
    q0 = 0.0; q1 = 0.0
    for i in range(5):
        a0, a1 = imul(v[i], v[i], v[i], v[i])
        q0, q1 = iadd(q0, q1, a0, a1)
    for k in range(10):
        s0, s1 = imul(v[PAIRS[k, 0]], v[PAIRS[k, 0]], v[PAIRS[k, 1]], v[PAIRS[k, 1]])
        s0, s1 = imul(s0, s1, 2.0, 2.0)
        if s0 >= 0.0:
            a0, a1 = imul(s0, s1, cu[k], cu[k])
        elif s1 <= 0.0:
            a0, a1 = imul(s0, s1, cd[k], cd[k])
        else:
            a0, a1 = imul(s0, s1, cd[k], cu[k])
        q0, q1 = iadd(q0, q1, a0, a1)
    return q1


@njit(cache=True)
def nonpsd_iv(lo, hi, cd, cu):
    """NONPSD: r1m5b_cert3.nonpsd_cert's float candidate search (not load-bearing; run on the float cosines of the box
    bounds exactly as the engine does), each candidate's box maximum of v^T G v bounded in interval arithmetic over the
    certified cosine bounds; discharge iff some candidate's bound is < 0."""
    clo = np.empty(10); chi = np.empty(10)
    for k in range(10):
        clo[k] = math.cos(lo[k]); chi[k] = math.cos(hi[k])
    Gm = gram_cos(0.5 * (clo + chi))
    w, V = np.linalg.eigh(Gm)
    for s0 in range(2):
        v = V[:, s0].copy()
        for it in range(4):
            if _q_iv(v, cu, cd) < 0.0:
                return True
            q, cc = worst_corner_q(v, clo, chi)
            w2, V2 = np.linalg.eigh(gram_cos(cc))
            v = V2[:, 0].copy()
    for o in range(5):
        idx = QD[o]
        M = np.empty((4, 4))
        for a in range(4):
            for b in range(4):
                M[a, b] = Gm[idx[a], idx[b]]
        w3, V3 = np.linalg.eigh(M)
        v = np.zeros(5)
        for a in range(4):
            v[idx[a]] = V3[a, 0]
        for it in range(3):
            if _q_iv(v, cu, cd) < 0.0:
                return True
            q, cc = worst_corner_q(v, clo, chi)
            G2 = gram_cos(cc)
            for a in range(4):
                for b in range(4):
                    M[a, b] = G2[idx[a], idx[b]]
            w3, V3 = np.linalg.eigh(M)
            v = np.zeros(5)
            for a in range(4):
                v[idx[a]] = V3[a, 0]
    return False


@njit(cache=True)
def certify_pd_iv(G, delta):
    """lambda_min(G) >= delta/2 - ||R||_F > 0 with G - (delta/2) I = L L^T + R, L the float Cholesky factor and the
    residual R ENCLOSED in interval arithmetic."""
    n = G.shape[0]
    H = G.copy()
    for i in range(n):
        H[i, i] = H[i, i] - 0.5 * delta
    hd0 = np.empty(n); hd1 = np.empty(n)
    for i in range(n):
        hd0[i], hd1[i] = isub(G[i, i], G[i, i], 0.5 * delta, 0.5 * delta)
    L = np.zeros((n, n))
    for j in range(n):
        s = H[j, j]
        for k in range(j):
            s -= L[j, k] * L[j, k]
        if not (s > 0.0):
            return False
        L[j, j] = math.sqrt(s)
        for i in range(j + 1, n):
            t = H[i, j]
            for k in range(j):
                t -= L[i, k] * L[j, k]
            L[i, j] = t / L[j, j]
    f = 0.0
    for i in range(n):
        for j in range(n):
            if i == j:
                r0 = hd0[i]; r1 = hd1[i]
            else:
                r0 = G[i, j]; r1 = G[i, j]
            for k in range(n):
                p0, p1 = imul(L[i, k], L[i, k], L[j, k], L[j, k])
                r0, r1 = isub(r0, r1, p0, p1)
            m = max(abs(r0), abs(r1))
            f = up(f + up(m * m))
    f0, f1 = isqrt(f, f)
    return f1 < dn(0.5 * delta)


@njit(cache=True)
def _sub3g(G, t, g3):
    i0 = TRI[t, 0]; i1 = TRI[t, 1]; i2 = TRI[t, 2]
    g3[0] = G[i0, i1]; g3[1] = G[i0, i2]; g3[2] = G[i1, i2]


@njit(cache=True)
def _sub3m(G, t):
    M = np.empty((3, 3))
    for a in range(3):
        for b in range(3):
            M[a, b] = G[TRI[t, a], TRI[t, b]]
    return M


@njit(cache=True)
def bound_at_target_iv(Gt, Gfloor, x1, W, LTI, X0, X1, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
    """r1m5b_cert3.bound_at_target in interval arithmetic.  True iff B_hi < W.  res[0] = B_hi at the last level run,
    res[1] = level.  Gt must dominate Gfloor entrywise (exact compare), be <= 1, and be CERTIFIED PD here."""
    res[0] = INF; res[1] = -1.0
    for i in range(5):
        for j in range(5):
            if i != j and (Gt[i, j] < Gfloor[i, j] or Gt[i, j] > 1.0):
                return False
    if not certify_pd_iv(Gt, DELTA):
        res[1] = -2.0
        return False
    th = np.empty(10)
    S2 = 0.0
    for k in range(10):
        g = Gt[PAIRS[k, 0], PAIRS[k, 1]]
        a0, a1 = iacos_t(g, g)
        th[k] = a0                                       # certified LOWER bound of the target's angle
        S2 = up(S2 + C.lens_up(LTI, X0, X1, th[k], x1))
    g3 = np.empty(3)
    for level in range(NTRI.shape[0]):
        N = NTRI[level]
        slot = lift_cached(x1, d, level, CX, CC, CMLO, CMUP, CNXT)
        S3 = 0.0; S3opt = 0.0
        tup = np.zeros(10)
        for t in range(10):
            if th[TRIP[t, 0]] >= 2 * x1 or th[TRIP[t, 1]] >= 2 * x1 or th[TRIP[t, 2]] >= 2 * x1:
                continue
            _sub3g(Gt, t, g3)
            lo_, up_ = tri_bracket_lift(g3, CC[level, slot], CMLO[level, slot], CMUP[level, slot], N, cnt, SMPN, SMP)
            S3 = dn(S3 + lo_); S3opt = up(S3opt + up_); tup[t] = up_
        S4 = 0.0
        for q in range(5):
            dis = False
            for e in range(6):
                if th[QDP[q, e]] >= 2 * x1:
                    dis = True
            if dis:
                continue
            m = INF
            for e in range(4):
                m = min(m, tup[QT[q, e]])
            S4 = up(S4 + m)
        B = up(up(S2 - S3) + S4)
        res[0] = B; res[1] = level
        if B < W:
            return True
        if dn(S2 - S3opt) >= W:
            return False
    return False


@njit(cache=True)
def mixed_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
    """r1m5b_cert3.box_cert's MIXED branch in interval arithmetic: S_2 from the lens table at theta_lo; S_3 from BELOW at
    the hi corner (certified cosine MINIMA, radius x_lo), a triple counted only if every hi angle < 2 x_lo and its 3x3
    block is CERTIFIED PD; S_4 <= sum over quadruples of the least triple UPPER at the lo corner (certified cosine
    MAXIMA, radius x_hi, block certified PD) or the least lens of its pairs.  True iff B_hi < W."""
    x0 = lo[10]; x1 = hi[10]
    res[0] = INF; res[1] = 7.0
    S2 = 0.0
    for k in range(10):
        S2 = up(S2 + C.lens_up(LTI, X0, X1, lo[k], x1))
    Gh = gram_cos(cd); Gc = gram_cos(cu)
    lv = 1
    N = NTRI[lv]
    sl0 = lift_cached(x0, d, lv, CX, CC, CMLO, CMUP, CNXT)
    sl1 = lift_cached(x1, d, lv, CX, CC, CMLO, CMUP, CNXT)
    if CX[lv, sl0] != x0:                                # x0's slot evicted by x1's miss (only if the cache is size 1)
        sl0 = lift_cached(x0, d, lv, CX, CC, CMLO, CMUP, CNXT)
    S3 = 0.0
    tup = np.zeros(10)
    g3 = np.empty(3)
    for t in range(10):
        if lo[TRIP[t, 0]] >= 2 * x1 or lo[TRIP[t, 1]] >= 2 * x1 or lo[TRIP[t, 2]] >= 2 * x1:
            continue
        if hi[TRIP[t, 0]] < 2 * x0 and hi[TRIP[t, 1]] < 2 * x0 and hi[TRIP[t, 2]] < 2 * x0 and certify_pd_iv(_sub3m(Gh, t), DELTA):
            _sub3g(Gh, t, g3)
            v, vu = tri_bracket_lift(g3, CC[lv, sl0], CMLO[lv, sl0], CMUP[lv, sl0], N, cnt, SMPN, SMP)
            if v > 0:
                S3 = dn(S3 + v)
        m = INF
        if certify_pd_iv(_sub3m(Gc, t), DELTA):
            _sub3g(Gc, t, g3)
            vl, vv = tri_bracket_lift(g3, CC[lv, sl1], CMLO[lv, sl1], CMUP[lv, sl1], N, cnt, SMPN, SMP)
            m = vv
        for e in range(3):
            m = min(m, C.lens_up(LTI, X0, X1, lo[TRIP[t, e]], x1))
        tup[t] = m
    S4 = 0.0
    for q in range(5):
        dis = False
        for e in range(6):
            if lo[QDP[q, e]] >= 2 * x1:
                dis = True
        if dis:
            continue
        m = INF
        for e in range(4):
            m = min(m, tup[QT[q, e]])
        S4 = up(S4 + m)
    B = up(up(S2 - S3) + S4)
    res[0] = B
    return B < W


@njit(cache=True)
def b234_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, which, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
    """which = 6 CORNER (the certified corner, entries = cosine MAXIMA over the box, as the target), 8 DOM (a dominating
    target found by r1m5b_cert3.dominate_to's float search from that corner; certified inside bound_at_target_iv),
    7 MIXED.  True iff discharged.  No width gate here: WMAX is a cost heuristic of the engine, not a soundness
    condition, and a root-face extension may widen a box by ~1e-16; the repair chain applies the gate."""
    if not (W >= 0.0):
        return False
    if which == 7:
        return mixed_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res)
    Gfl = gram_cos(cu)
    if which == 6:
        return bound_at_target_iv(Gfl, Gfl, hi[10], W, LTI, X0, X1, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res)
    Gd, ok = C.dominate_to(Gfl, 2.0 * DELTA)
    if not ok:
        return False
    return bound_at_target_iv(Gd, Gfl, hi[10], W, LTI, X0, X1, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res)
