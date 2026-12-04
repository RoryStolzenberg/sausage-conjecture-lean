#!/usr/bin/env python3
r"""r1m5b_cert.py -- LANE R1M5B.  CERTIFIED-GRADE (guard-float) Gram-space branch-and-bound for R1 at m = 5,
case (c), x in (30, 55] deg, d in {5, 6, 7} (per d; the S^3 form is NOT used), on the (H1) row
d5-29.h1-nonspanning.m3-d.  Grade: [guard-float] (the grade r1m4's certification carries): IEEE float64
with every computed bound widened outward by explicit guards, every monotone integral bracketed by
Riemann sums with exact masses, every PSD claim certified, NOCONV in exact integer arithmetic.

STATUS: LIVE -- engine of chain/r1m5b_CERT.md (registry shard chain/registry.d/r1-m5-cert-engine--r1m5b.md,
committed before this file).  NOT YET RUN AS A CERTIFICATE: a second reader precedes any full run.
Imports read-only: r1m5b_caplib (s2_inter, the S^2 Gauss-Bonnet kernel; lens3, the S^3 lens closed form),
r1m5b_eng (the gauge / NOTC comparisons geom_tests -- pure comparisons of box bounds, exact in float --,
split_dim, gram_cos, PAIRS/TRI/QD tables, the float NONPSD candidate generator worst_corner_q).

EVERY ITEM OF MARKER #m11, AND WHERE IT IS MET
 (q1) PSD target provably PSD: certify_pd(G, delta) = float Cholesky of G - (delta/2) I plus an outward
      bound on the residual's Frobenius norm; accepted only if that bound < delta/2, which gives
      lambda_min(G) >= delta/2 - bound > 0 (Weyl).  Dominance: the corner is cos(theta_lo) rounded UP by
      CUP; DOM only ever adds non-negative amounts to it (checked entrywise after construction).
      The certificate is INSIDE the evaluation (bound_at_target), not in the target's selection, so a
      target handed over as PSD that is not is refused there (plant P2).
 (q2) B = S_2 - S_3 + S_4 outward at the target: S_2 from the OUTWARD LENS TABLE (upper), S_3 from lower
      Riemann brackets, S_4 <= sum over quadruples of their least triple's UPPER bracket (the quadruple's
      region lies inside each of its triples, so this is an upper bound -- sound in B's direction), plus a
      summation guard.
 (F1) NOCONV: the corner cos(theta_hi) rounded DOWN (every Gram matrix of the box dominates it
      entrywise; lam^T G lam is non-decreasing in every entry for lam >= 0), then rounded DOWN to the
      dyadic grid 2^-P (P = 10) and scaled to INTEGERS; the 31-face enumeration of the bordered KKT
      systems is done by exact integer determinants (a subset DP; all intermediates are minors, bounded
      by Hadamard below 2^58 -- no overflow); a face with zero determinant is skipped (m5read_READ2:
      its value is attained on a smaller face).
 (F2) B2 lens values from an outward table: upper brackets at theta nodes <= theta and x nodes >= x.
 (F3) NONPSD: for each float candidate v, max over the box of v^T G v with the corner entries rounded
      outward and a guard on the float sum; discharge only if that upper bound is < 0.
 (H)  W_{Q_4}(x_lo) = 4 sigma - G_{Q_4} from r1prove1's CERTIFIED sigma (siglo) and subm1's CERTIFIED
      G_{Q_4} (ghi) at the grid node <= x_lo (W_{Q_4} is non-decreasing in x); no floor fudge (the node
      index is found by exact float comparison).  The engine's own float evaluator is used ONLY as the
      rule-7 ruler of that table (gate G3).
 (q3) per d in {5, 6, 7}: every lift is from the sub-configuration's own rank (S^2 for triples, S^3 for
      lenses) with that d's Beta law; nothing uses R1's S^3 form.
LIFT BRACKETS.  For a code of rank r in an r-space and u uniform on S^{d-1}, s = R^2 ~ Beta(r/2, (d-r)/2) and
the measure of radius-x caps is E_s[f(y(s))], y(s) = arccos(cos x / sqrt s), f the S^{r-1} measure,
non-decreasing in y, y non-decreasing in s.  Cells uniform in y (y_i = i x / N); masses from the CLOSED-FORM
Beta CDFs below (exact formulas, guarded); lower sum = sum f_lo(y_i) m_lo, upper = sum f_up(y_{i+1}) m_up.
f_up / f_lo evaluate the kernel at caps enlarged / shrunk by EPS_C in cosine and at a Gram matrix moved
by EPS_G towards closer / farther centres, and widen the value by GUARD_R relative + GUARD_A absolute.

Usage:
  gate    D X0 X1                      -> gates G1-G4 only
  frontier D X0 X1 BOX K OUT.npz       -> exact DFS to depth K (certified tests), surviving boxes saved
  walkf   D X0 X1 BOX FRONTIER.npz i0 [i1 ...]   -> exact certified walks of chosen frontier boxes
          (the float engine's walkf argument mis-parse is not repeated here: this parser is mode-specific)
  compare D X0 X1 BOX FRONTIER.npz NBOX SEED OUT.npz -> float vs certified exact walks of the same boxes
"""
import os, sys, math, time, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from numba import njit
import r1m5b_eng as E
from r1m5b_caplib import s2_inter, lens3

_HASHED = ("r1m5b_cert.py", "r1m5b_eng.py", "r1m5b_caplib.py", "r1m5pave_gram_pilot.py", "spread1_kill.py")
_DATA = ("subm1_qmfloor.npz", "r1prove1_floor.npz")
GAM = math.acos(0.75)
GUARD_R = 1e-12      # relative widening of every kernel value
GUARD_A = 1e-13      # absolute widening of every kernel value (normalised measures)
EPS_C = 1e-13        # cosine perturbation of every cap
EPS_G = 1e-12        # Gram-entry perturbation before embedding (towards closer / farther centres)
CUP = 1e-15          # outward rounding of cos() of a box bound
DELTA = 1e-6         # PSD margin demanded of a target
PDY = 10             # NOCONV dyadic resolution 2^-PDY
LT_H = math.radians(0.02)   # outward lens table: theta step
LT_NX = 64                  # outward lens table: x nodes per slab
LT_N = 1024                 # outward lens table: lift cells
NTRI = (64, 256, 1024)      # adaptive lift cells for triples
WMAX = math.radians(8.0)
TWO_PI = 2.0 * math.pi


def content_hash():
    h = hashlib.sha256()
    for fn in _HASHED + _DATA:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------------------------------ Beta CDFs
@njit(cache=True)
def betacdf(s, r, d):
    """closed-form CDF of s = R^2 ~ Beta(r/2, (d - r)/2), r in {3, 4}, d in {5, 6, 7}."""
    if s <= 0.0:
        return 0.0
    if s >= 1.0:
        return 1.0
    q = math.sqrt(1.0 - s)
    if r == 4:
        if d == 5:
            return 1.0 - 1.5 * q + 0.5 * q ** 3
        if d == 6:
            return s * s
        return 1.0 - 2.5 * q ** 3 + 1.5 * q ** 5
    if d == 5:
        return s ** 1.5
    if d == 6:
        w = math.sqrt(s * (1.0 - s))
        return ((2 * s - 1) * w / 4 + math.atan2(2 * s - 1, 2 * w) / 8 + math.pi / 16) / (math.pi / 8)
    return 2.5 * s ** 1.5 - 1.5 * s ** 2.5


@njit(cache=True)
def lift_grid(x, r, d, N):
    """N cells on s in [cos^2 x, 1]: uniform in s, except (r, d) = (4, 5), whose density (1-s)^(-1/2) is
    singular at s = 1, uniform in q = sqrt(1 - s).  ANY grid is valid for the bracket (the masses are exact
    CDF differences at the grid actually used); the choice only sets the bracket's width.  Returns the
    radii y at the N+1 nodes and outward (lower, upper) masses per cell."""
    ys = np.empty(N + 1); mlo = np.empty(N); mup = np.empty(N)
    cx = math.cos(x)
    s0 = cx * cx
    q0 = math.sqrt(1.0 - s0)
    Fprev = 0.0
    for i in range(N + 1):
        if r == 4 and d == 5:
            q = q0 * (1.0 - i / N)
            s = 1.0 - q * q
        else:
            s = s0 + (1.0 - s0) * i / N
        if i == 0:
            s = s0
            y = 0.0
        elif i == N:
            s = 1.0
            y = x
        else:
            c = min(1.0, cx / math.sqrt(s))
            y = math.acos(c)
        ys[i] = y
        F = betacdf(s, r, d)
        if i > 0:
            m = F - Fprev
            mlo[i - 1] = max(0.0, m - 4e-15)
            mup[i - 1] = m + 4e-15
        Fprev = F
    return ys, mlo, mup


# ------------------------------------------------------------------------------------------ guarded kernels
@njit(cache=True)
def lens3_bound(theta, y, up):
    if up:
        v = lens3(max(0.0, theta - 1e-12), y + 1e-13)
        return v * (1 + GUARD_R) + GUARD_A
    v = lens3(theta + 1e-12, max(0.0, y - 1e-13))
    return max(0.0, v * (1 - GUARD_R) - GUARD_A)


@njit(cache=True)
def tri_kernel_bound(X, y, up):
    cr = np.empty(3)
    c = math.cos(y)
    c = c - EPS_C if up else c + EPS_C
    if c >= 1.0:
        return GUARD_A if up else 0.0
    for i in range(3):
        cr[i] = c
    v = s2_inter(X, cr, 3) / (4.0 * math.pi)
    if up:
        return v * (1 + GUARD_R) + GUARD_A
    return max(0.0, v * (1 - GUARD_R) - GUARD_A)


@njit(cache=True)
def chol(G):
    n = G.shape[0]
    L = np.zeros((n, n))
    for j in range(n):
        s = G[j, j]
        for k in range(j):
            s -= L[j, k] * L[j, k]
        if not (s > 0.0):
            return L, False
        L[j, j] = math.sqrt(s)
        for i in range(j + 1, n):
            t = G[i, j]
            for k in range(j):
                t -= L[i, k] * L[j, k]
            L[i, j] = t / L[j, j]
    return L, True


@njit(cache=True)
def certify_pd(G, delta):
    """True only if lambda_min(G) >= delta/2 - (outward residual bound) > 0 is PROVED:
    G - (delta/2) I = L L^T + R, ||R||_2 <= ||R||_F <= outward bound; lambda_min(L L^T) >= 0 (Weyl)."""
    n = G.shape[0]
    H = G.copy()
    for i in range(n):
        H[i, i] -= 0.5 * delta
    L, ok = chol(H)
    if not ok:
        return False
    fro = 0.0
    for i in range(n):
        for j in range(n):
            s = H[i, j]; a = abs(H[i, j])
            for k in range(n):
                s -= L[i, k] * L[j, k]; a += abs(L[i, k] * L[j, k])
            e = abs(s) + 4.0 * (n + 2) * 1.2e-16 * a + 1e-300
            fro += e * e
    fro = math.sqrt(fro) * (1 + 1e-12)
    return fro < 0.5 * delta


@njit(cache=True)
def embed_chol(G):
    """rows realising G (PD) by Cholesky, each row renormalised to unit length."""
    L, ok = chol(G)
    k = G.shape[0]
    for i in range(k):
        n = 0.0
        for j in range(k):
            n += L[i, j] ** 2
        n = math.sqrt(n)
        for j in range(k):
            L[i, j] /= n
    return L, ok


@njit(cache=True)
def tri_bracket(G3, x, d, N, up):
    """outward bound of the triple intersection at the 3x3 Gram G3 (certified PD by the caller) on S^{d-1}:
    up=True an upper bound (centres moved CLOSER by EPS_G, upper Riemann sum), else a lower bound."""
    M = G3.copy()
    for a in range(3):
        for b in range(3):
            if a != b:
                M[a, b] = M[a, b] + EPS_G if up else M[a, b] - EPS_G
    X, ok = embed_chol(M)
    if not ok:
        return -1.0
    ys, mlo, mup = lift_grid(x, 3, d, N)
    t = 0.0
    if up:
        for i in range(N):
            t += tri_kernel_bound(X, ys[i + 1], True) * mup[i]
        return t * (1 + 1e-13) + 1e-15
    for i in range(1, N):
        t += tri_kernel_bound(X, ys[i], False) * mlo[i]
    return max(0.0, t * (1 - 1e-13) - 1e-15)


# ------------------------------------------------------------------------------------------ tables
@njit(cache=True)
def build_lens_table(d, X0, X1, nth, nx, N, out):
    """out[i, j] = UPPER bound of lens_d(theta_i, x_j), theta_i = i*LT_H, x_j = X0 + j (X1-X0)/nx."""
    for j in range(nx + 1):
        x = X0 + (X1 - X0) * j / nx
        ys, mlo, mup = lift_grid(x, 4, d, N)
        for i in range(nth):
            th = i * LT_H
            if th >= 2.0 * x + 1e-9:
                out[i, j] = 0.0
                continue
            t = 0.0
            for k in range(N):
                t += lens3_bound(th, ys[k + 1], True) * mup[k]
            out[i, j] = t * (1 + 1e-13) + 1e-15


@njit(cache=True)
def lens_up(LT, X0, X1, th, x):
    """table lookup rounded OUTWARD: theta node <= th (lens is non-increasing in theta), x node >= x."""
    if th >= 2.0 * x:
        return 0.0
    i = int(math.floor(th / LT_H))
    while i > 0 and i * LT_H > th:
        i -= 1
    if i < 0:
        i = 0
    nx = LT.shape[1] - 1
    j = int(math.ceil((x - X0) / (X1 - X0) * nx))
    while j < nx and X0 + (X1 - X0) * j / nx < x:
        j += 1
    if j > nx:
        j = nx
    if j < 0:
        j = 0
    if i >= LT.shape[0]:
        return 0.0
    return LT[i, j]


@njit(cache=True)
def wq_lo(XG, WLO, x):
    """certified LOWER bound of W_{Q_4}(x): the table value at the largest grid node <= x (exact compare)."""
    j = np.searchsorted(XG, x, side="right") - 1
    if j < 0:
        return -1.0
    return WLO[j]


# ------------------------------------------------------------------------------------------ NOCONV exact
@njit(cache=True)
def det_int(M, n):
    """exact integer determinant by the row-by-row subset DP (intermediates are minors)."""
    size = 1 << n
    dp = np.zeros(size, dtype=np.int64)
    dp[0] = 1
    for r in range(n):
        nd = np.zeros(size, dtype=np.int64)
        for mask in range(size):
            if dp[mask] == 0:
                continue
            # popcount(mask) must equal r
            pc = 0; mm = mask
            while mm:
                pc += mm & 1; mm >>= 1
            if pc != r:
                continue
            for c in range(n):
                if (mask >> c) & 1:
                    continue
                if M[r, c] == 0:
                    continue
                # sign: number of chosen columns greater than c
                above = 0; mm = mask >> (c + 1)
                while mm:
                    above += mm & 1; mm >>= 1
                sgn = -1 if (above & 1) else 1
                nd[mask | (1 << c)] += sgn * M[r, c] * dp[mask]
        dp = nd
    return dp[size - 1]


@njit(cache=True)
def noconv_exact(hi):
    """True iff PROVED: no Gram matrix of the box has a non-negative null vector (0 notin conv for every code)."""
    one = 1 << PDY
    A = np.zeros((5, 5), dtype=np.int64)
    for i in range(5):
        A[i, i] = one
    for k in range(10):
        c = math.cos(hi[k]) - CUP * 4
        v = int(math.floor(c * one))
        if v * 1.0 > c * one:
            v -= 1
        A[E.PAIRS[k, 0], E.PAIRS[k, 1]] = v; A[E.PAIRS[k, 1], E.PAIRS[k, 0]] = v
    for mask in range(1, 32):
        idx = np.empty(5, dtype=np.int64); k = 0
        for i in range(5):
            if (mask >> i) & 1:
                idx[k] = i; k += 1
        if k == 1:
            continue                     # a vertex: value A_ii = 1 > 0
        n = k + 1
        M = np.zeros((n, n), dtype=np.int64)
        for a in range(k):
            for b in range(k):
                M[a, b] = A[idx[a], idx[b]]
            M[a, k] = -1
            M[k, a] = 1
        D = det_int(M, n)
        if D == 0:
            continue
        sD = 1 if D > 0 else -1
        allpos = True
        for j in range(k):
            Mj = M.copy()
            for a in range(n):
                Mj[a, j] = 0
            Mj[k, j] = 1
            if det_int(Mj, n) * sD <= 0:
                allpos = False
                break
        if not allpos:
            continue
        Mt = M.copy()
        for a in range(n):
            Mt[a, k] = 0
        Mt[k, k] = 1
        if det_int(Mt, n) * sD <= 0:
            return False                 # an interior stationary point with value t <= 0 on this face
    return True


# ------------------------------------------------------------------------------------------ NONPSD guarded
@njit(cache=True)
def q_up(v, clo_up, chi_dn):
    q = 0.0; a = 0.0
    for i in range(5):
        q += v[i] * v[i]; a += v[i] * v[i]
    for k in range(10):
        s = v[E.PAIRS[k, 0]] * v[E.PAIRS[k, 1]]
        g = clo_up[k] if s > 0 else chi_dn[k]
        q += 2.0 * s * g; a += abs(2.0 * s * g)
    return q + 64 * 1.2e-16 * a + 1e-300


@njit(cache=True)
def nonpsd_cert(lo, hi):
    clo = np.empty(10); chi = np.empty(10); clo_up = np.empty(10); chi_dn = np.empty(10)
    for k in range(10):
        clo[k] = math.cos(lo[k]); chi[k] = math.cos(hi[k])
        clo_up[k] = min(1.0, clo[k] + CUP); chi_dn[k] = chi[k] - CUP
    Gm = E.gram_cos(0.5 * (clo + chi))
    w, V = np.linalg.eigh(Gm)
    for s0 in range(2):
        v = V[:, s0].copy()
        for it in range(4):
            if q_up(v, clo_up, chi_dn) < 0.0:
                return True
            q, cc = E.worst_corner_q(v, clo, chi)
            w2, V2 = np.linalg.eigh(E.gram_cos(cc))
            v = V2[:, 0].copy()
    for o in range(5):
        idx = E.QD[o]
        M = np.empty((4, 4))
        for a in range(4):
            for b in range(4):
                M[a, b] = Gm[idx[a], idx[b]]
        w3, V3 = np.linalg.eigh(M)
        v = np.zeros(5)
        for a in range(4):
            v[idx[a]] = V3[a, 0]
        for it in range(3):
            if q_up(v, clo_up, chi_dn) < 0.0:
                return True
            q, cc = E.worst_corner_q(v, clo, chi)
            G2 = E.gram_cos(cc)
            for a in range(4):
                for b in range(4):
                    M[a, b] = G2[idx[a], idx[b]]
            w3, V3 = np.linalg.eigh(M)
            v = np.zeros(5)
            for a in range(4):
                v[idx[a]] = V3[a, 0]
    return False


# ------------------------------------------------------------------------------------------ box tests
@njit(cache=True)
def dominate_to(G, target):
    """float search for a matrix dominating G entrywise with lambda_min >= target (only ADDS to entries)."""
    Gd = G.copy()
    for it in range(60):
        w, V = np.linalg.eigh(Gd)
        if w[0] >= target:
            return Gd, True
        v = V[:, 0]
        q = 0.0
        for i in range(5):
            for j in range(5):
                if i != j and v[i] * v[j] > 0:
                    q += (v[i] * v[j]) ** 2
        if q <= 1e-14:
            return Gd, False
        t = 1.1 * (target - w[0]) / q
        for i in range(5):
            for j in range(5):
                if i != j and v[i] * v[j] > 0:
                    Gd[i, j] = min(1.0, Gd[i, j] + t * v[i] * v[j])
    w, V = np.linalg.eigh(Gd)
    return Gd, w[0] >= target


@njit(cache=True)
def sub3(G, t):
    M = np.empty((3, 3))
    for a in range(3):
        for b in range(3):
            M[a, b] = G[E.TRI[t, a], E.TRI[t, b]]
    return M


@njit(cache=True)
def bound_at_target(Gt, Gfloor, x1, W, LT, X0, X1, d, cnt, stats):
    """B = S_2 - S_3 + S_4 at the target Gt, OUTWARD (upper).  Gfloor = the box's rounded-up corner: Gt must
    dominate it entrywise.  Gt's PD is CERTIFIED HERE (q1): an uncertified target is refused (returns 0,
    stats[0] += 1).  Returns 1 if B < W (discharge), else 0."""
    for i in range(5):
        for j in range(5):
            if i != j and Gt[i, j] < Gfloor[i, j]:
                stats[1] += 1
                return 0
            if Gt[i, j] > 1.0:
                stats[1] += 1
                return 0
    if not certify_pd(Gt, DELTA):
        stats[0] += 1
        return 0
    th = np.empty(10)
    S2 = 0.0; a2 = 0.0
    for k in range(10):
        g = min(1.0, Gt[E.PAIRS[k, 0], E.PAIRS[k, 1]] + CUP)
        th[k] = max(0.0, math.acos(g) - 1e-15)          # a LOWER bound of the target's angle
        v = lens_up(LT, X0, X1, th[k], x1)
        S2 += v; a2 += v
    S2 = S2 + 1e-14 * a2 + 1e-15
    for level in range(3):
        N = NTRI[level]
        S3 = 0.0; S3opt = 0.0
        tup = np.zeros(10)
        for t in range(10):
            if th[E.TRIP[t, 0]] >= 2 * x1 or th[E.TRIP[t, 1]] >= 2 * x1 or th[E.TRIP[t, 2]] >= 2 * x1:
                continue
            M = sub3(Gt, t)
            lo_ = tri_bracket(M, x1, d, N, False); up_ = tri_bracket(M, x1, d, N, True)
            cnt[1] += 2
            if lo_ < 0 or up_ < 0:
                stats[0] += 1
                return 0
            S3 += lo_; S3opt += up_; tup[t] = up_
        S4 = 0.0
        for q in range(5):
            dis = False
            for e in range(6):
                if th[E.QDP[q, e]] >= 2 * x1:
                    dis = True
            if dis:
                continue
            m = 1e9
            for e in range(4):
                m = min(m, tup[E.QT[q, e]])
            S4 += m
        B = S2 - S3 + S4
        B = B + 1e-13 * (S2 + S3 + S4) + 1e-14
        if B < W:
            stats[2 + level] += 1
            return 1
        # optimistic value (S_3 at its upper end, S_4 >= 0): if even that fails, refining cannot help
        if S2 - S3opt - 1e-12 >= W:
            return 0
    return 0


@njit(cache=True)
def box_cert(lo, hi, LT, X0, X1, XG, WLO, d, box, plant, cnt, stats):
    """certified B2, then the swappable B234 (box 1 NODOM: corner if certified, else mixed; box 2 DOM: corner,
    else a dominating certified target, else mixed).  plant == 2: the corner is handed to bound_at_target
    as the target WITHOUT the float PSD search (a non-PSD target passed as PSD) -- must be refused there."""
    x0 = lo[10]; x1 = hi[10]
    W = wq_lo(XG, WLO, x0)
    if W < 0:
        return 0
    S2 = 0.0; a2 = 0.0
    for k in range(10):
        v = lens_up(LT, X0, X1, lo[k], x1)
        S2 += v; a2 += v
    if S2 + 1e-14 * a2 + 1e-15 < W:
        return 5
    if box == 0:
        return 0
    wm = 0.0
    for k in range(10):
        wm = max(wm, hi[k] - lo[k])
    if wm > WMAX:
        return 0
    cnt[0] += 1
    cup = np.empty(10)
    for k in range(10):
        cup[k] = min(1.0, math.cos(lo[k]) + CUP)
    Gc = E.gram_cos(cup)
    if plant == 2:
        return 6 if bound_at_target(Gc, Gc, x1, W, LT, X0, X1, d, cnt, stats) else 0
    if certify_pd(Gc, DELTA):
        return 6 if bound_at_target(Gc, Gc, x1, W, LT, X0, X1, d, cnt, stats) else 0
    if box == 2:
        Gd, ok = dominate_to(Gc, 2.0 * DELTA)
        if ok:
            if bound_at_target(Gd, Gc, x1, W, LT, X0, X1, d, cnt, stats):
                return 8
            return 0
    # MIXED: S_2 at theta_lo (above); S_3 from BELOW at the hi corner (entries rounded down, x_lo), a triple
    # counted only if its 3x3 block is CERTIFIED PD; S_4 <= least triple UPPER at the lo corner (certified)
    # or, failing certification, the least lens of its pairs.
    cdn = np.empty(10)
    for k in range(10):
        cdn[k] = math.cos(hi[k]) - CUP
    Gh = E.gram_cos(cdn)
    S3 = 0.0
    tup = np.zeros(10)
    for t in range(10):
        if lo[E.TRIP[t, 0]] >= 2 * x1 or lo[E.TRIP[t, 1]] >= 2 * x1 or lo[E.TRIP[t, 2]] >= 2 * x1:
            continue
        Mh = sub3(Gh, t)
        if hi[E.TRIP[t, 0]] < 2 * x0 and hi[E.TRIP[t, 1]] < 2 * x0 and hi[E.TRIP[t, 2]] < 2 * x0 and certify_pd(Mh, DELTA):
            v = tri_bracket(Mh, x0, d, NTRI[1], False); cnt[1] += 1
            if v > 0:
                S3 += v
        Ml = sub3(Gc, t)
        m = 1e9
        if certify_pd(Ml, DELTA):
            m = tri_bracket(Ml, x1, d, NTRI[1], True); cnt[1] += 1
        for e in range(3):
            m = min(m, lens_up(LT, X0, X1, lo[E.TRIP[t, e]], x1))
        tup[t] = m
    S4 = 0.0
    for q in range(5):
        dis = False
        for e in range(6):
            if lo[E.QDP[q, e]] >= 2 * x1:
                dis = True
        if dis:
            continue
        m = 1e9
        for e in range(4):
            m = min(m, tup[E.QT[q, e]])
        S4 += m
    B = S2 - S3 + S4 + 1e-13 * (S2 + S3 + S4) + 1e-14
    if B < W:
        return 7
    return 0


@njit(cache=True)
def test_cert(lo, hi, LT, X0, X1, XG, WLO, d, box, plant, cnt, stats):
    """cheapest first: CLOSE / GAUGE / NOTC (exact comparisons), B2 (table), NOCONV (exact integers),
    NONPSD (guarded), then the swappable box test."""
    c = E.geom_tests(lo, hi, 1)
    if c:
        return c
    x0 = lo[10]; x1 = hi[10]
    W = wq_lo(XG, WLO, x0)
    S2 = 0.0; a2 = 0.0
    for k in range(10):
        v = lens_up(LT, X0, X1, lo[k], x1)
        S2 += v; a2 += v
    if W >= 0 and S2 + 1e-14 * a2 + 1e-15 < W:
        return 5
    if noconv_exact(hi):
        return 3
    if nonpsd_cert(lo, hi):
        return 4
    if box == 0:
        return 0
    return box_cert(lo, hi, LT, X0, X1, XG, WLO, d, box, plant, cnt, stats)


@njit(cache=True)
def walk_cert(lo0, hi0, LT, X0, X1, XG, WLO, d, box, maxdepth, maxnodes, out, stats):
    """exact certified DFS of one box.  out[0] nodes, out[1..9] leaves by code, out[10] undischarged at
    maxdepth, out[11] max depth, out[12] B234 attempts, out[13] triple brackets, out[14] 1 if the node cap
    was hit (walk INCOMPLETE: the box must be re-split)."""
    cnt = np.zeros(4, dtype=np.int64)
    stk_lo = np.empty((maxdepth + 2, 11)); stk_hi = np.empty((maxdepth + 2, 11)); stk_d = np.empty(maxdepth + 2, dtype=np.int64)
    stk_lo[0] = lo0; stk_hi[0] = hi0; stk_d[0] = 0; sp = 1
    while sp > 0:
        if out[0] >= maxnodes:
            out[14] = 1
            break
        sp -= 1
        lo = stk_lo[sp].copy(); hi = stk_hi[sp].copy(); dd = stk_d[sp]
        out[0] += 1
        if dd > out[11]:
            out[11] = dd
        c = test_cert(lo, hi, LT, X0, X1, XG, WLO, d, box, 0, cnt, stats)
        if c > 0:
            out[c] += 1
            continue
        if dd >= maxdepth:
            out[10] += 1
            continue
        kb = E.split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_hi[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_lo[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
    out[12] += cnt[0]; out[13] += cnt[1]


@njit(cache=True)
def frontier_cert(lo0, hi0, LT, X0, X1, XG, WLO, d, box, K, FL, FH, above, stats):
    cnt = np.zeros(4, dtype=np.int64)
    stk_lo = np.empty((K + 2, 11)); stk_hi = np.empty((K + 2, 11)); stk_d = np.empty(K + 2, dtype=np.int64)
    stk_lo[0] = lo0; stk_hi[0] = hi0; stk_d[0] = 0; sp = 1; nf = 0
    while sp > 0:
        sp -= 1
        lo = stk_lo[sp].copy(); hi = stk_hi[sp].copy(); dd = stk_d[sp]
        if dd == K:
            if nf >= FL.shape[0]:
                return -1
            FL[nf] = lo; FH[nf] = hi; nf += 1
            continue
        above[0] += 1
        c = test_cert(lo, hi, LT, X0, X1, XG, WLO, d, box, 0, cnt, stats)
        if c > 0:
            above[c] += 1
            continue
        kb = E.split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_hi[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_lo[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
    above[10] += cnt[0]; above[11] += cnt[1]
    return nf


# ------------------------------------------------------------------------------------------ setup + gates
def load_W(d):
    z = np.load(os.path.join(HERE, "subm1_qmfloor.npz")); z1 = np.load(os.path.join(HERE, "r1prove1_floor.npz"))
    xg = z["xg"]; assert np.array_equal(xg, z1["xg"])
    W = 4.0 * z1["siglo_d%d" % d] - z["ghi_d%d_m4" % d]
    W = W - 1e-15 * np.abs(W) - 1e-16
    keep = xg <= math.radians(56.0)
    assert np.all(np.isfinite(W[keep]))
    return xg[keep].copy(), W[keep].copy()


def setup(d, X0, X1):
    nth = int(math.ceil(2 * X1 / LT_H)) + 2
    LT = np.zeros((nth, LT_NX + 1))
    build_lens_table(d, X0, X1, nth, LT_NX, LT_N, LT)
    XG, WLO = load_W(d)
    return LT, XG, WLO


def gates(d, X0, X1, LT, XG, WLO, log, plant_w=0.0):
    """G1 orientation (tight family discharged by the box test, not by B2; NOT discharged against W_Q4 - 0.02;
    pentagon B2-discharged).  G2 PLANT: a non-PSD target passed as PSD must be REFUSED by the certificate.
    G3 PLANT + RULER: the certified W_Q4 table against this engine's own float evaluator at every grid node of
    the slab (|diff| <= 2e-5 required); the same ruler with the table shifted by +1e-3 must FAIL.
    G4 rulers: Beta CDFs vs scipy; lens table vs float lens (upper, and within 2e-4); triple brackets contain
    the float triple.  Returns False on any failure."""
    import r1m5b_caplib as CL
    from scipy.special import betainc
    ok = True
    cnt = np.zeros(4, dtype=np.int64); stats = np.zeros(8, dtype=np.int64)
    # G1
    x = min(X1, math.radians(55.0))
    a = np.r_[E.canon(np.array(E.TIGHT)), x]
    lo = a - 1e-9; hi = a + 1e-9; hi[:10] = np.minimum(hi[:10], math.pi); lo[10] = x; hi[10] = x
    geo = E.geom_tests(lo, hi, 1)
    c_true = box_cert(lo, hi, LT, X0, X1, XG, WLO, d, 2, 0, cnt, stats)
    c_false = box_cert(lo, hi, LT, X0, X1, XG, WLO - 0.02, d, 2, 0, cnt, stats)
    xp = math.radians(36.6)
    LTp, XGp, WLp = setup(d, xp - 1e-3, xp + 1e-3)
    pent = np.radians([72.0, 144.0, 144.0, 72.0, 72.0, 144.0, 144.0, 72.0, 144.0, 72.0])
    ap = np.r_[E.canon(pent), xp]
    c_pent = box_cert(ap - 1e-9, ap + 1e-9, LTp, xp - 1e-3, xp + 1e-3, XGp, WLp, d, 0, 0, cnt, stats)
    g1 = geo == 0 and c_true in (6, 8) and c_false == 0 and c_pent == 5
    log("# G1 ORIENTATION: tight family @%.2f deg: geometry %d (must be 0), certified box code %d (must be 6 or 8, not 5), vs FALSE "
        "reference W_Q4 - 0.02: code %d (must be 0; the plant moved the reference by -0.02); pentagon @36.6: code %d (must be 5)  -> %s"
        % (math.degrees(x), geo, c_true, c_false, c_pent, "PASS" if g1 else "FAIL"))
    ok &= g1
    # G2: a box around the tight family wide enough that its rounded-up corner is NOT PSD
    lo2 = a.copy(); hi2 = a.copy()
    lo2[:10] = np.maximum(a[:10] - math.radians(3.0), GAM); hi2[:10] = np.minimum(a[:10] + math.radians(3.0), math.pi)
    lo2[10] = x - math.radians(0.05); hi2[10] = x
    cup = np.minimum(1.0, np.cos(lo2[:10]) + CUP)
    lam = float(np.linalg.eigvalsh(E.gram_cos(cup))[0])
    st2 = np.zeros(8, dtype=np.int64)
    c_plant = box_cert(lo2, hi2, LT, X0, X1, XG, WLO, d, 2, 2, cnt, st2)
    refused = int(st2[0])
    st3 = np.zeros(8, dtype=np.int64)
    c_norm = box_cert(lo2, hi2, LT, X0, X1, XG, WLO, d, 2, 0, cnt, st3)
    g2 = lam < 0 and c_plant == 0 and refused >= 1
    log("# G2 PLANT (non-PSD target passed as PSD): corner lambda_min %.3e (must be < 0); plant result code %d (must be 0), refusals by the "
        "certificate %d (must be >= 1); the same box without the plant: code %d  -> %s" % (lam, c_plant, refused, c_norm, "PASS" if g2 else "FAIL"))
    ok &= g2
    # G3: ruler of the certified W_Q4 table vs own float evaluator, and the planted shift
    cp = CL.Caps(d)
    G3m = np.full((3, 3), .75); np.fill_diagonal(G3m, 1); G4m = np.full((4, 4), .75); np.fill_diagonal(G4m, 1)
    sel = np.where((XG >= X0 - math.radians(0.1)) & (XG <= X1))[0]
    fl = np.array([6 * cp.pair(GAM, XG[i]) - 4 * cp.triple(G3m, XG[i]) + cp.quad(G4m, XG[i]) for i in sel])
    diff = fl - WLO[sel]
    ruler_ok = bool(np.all(np.abs(diff) <= 2e-5))
    diffp = fl - (WLO[sel] + 1e-3)
    plant_caught = not bool(np.all(np.abs(diffp) <= 2e-5))
    g3 = ruler_ok and plant_caught
    log("# G3 W_Q4 RULER at %d grid nodes of the slab: certified table (lower end) vs own float evaluator: max |diff| %.2e, float - table "
        "in [%.2e, %.2e] (must be within 2e-5: %s); PLANT table + 1e-3: caught %s  -> %s"
        % (len(sel), np.max(np.abs(diff)), diff.min(), diff.max(), ruler_ok, plant_caught, "PASS" if g3 else "FAIL"))
    ok &= g3
    # G4 rulers
    worst = 0.0
    for r_, a_, b_ in ((4, 2.0, (d - 4) / 2), (3, 1.5, (d - 3) / 2)):
        for s in np.linspace(0.01, 0.999, 60):
            worst = max(worst, abs(betacdf(s, r_, d) - betainc(a_, b_, s)))
    xs = [X0, 0.5 * (X0 + X1), X1]
    lw = 0.0; lok = True
    for xx in xs:
        for thd in (41.5, 50.0, 70.0, 90.0, 105.0):
            th = math.radians(thd)
            u = lens_up(LT, X0, X1, th, xx); f = cp.pair(th, xx)
            lok &= u >= f - 1e-12
            lw = max(lw, u - f)
    Gt = E.gram_cos(np.full(10, 0.75))
    tl = tri_bracket(sub3(Gt, 0), X1, d, 1024, False); tu = tri_bracket(sub3(Gt, 0), X1, d, 1024, True)
    tf = cp.triple(G3m, X1)
    g4 = worst < 1e-12 and lok and lw < 1e-4 and tl <= tf <= tu
    log("# G4 RULERS: Beta CDF vs scipy max |diff| %.1e; lens table >= float lens at 15 points: %s, max excess %.2e (table rounding + "
        "bracket); Q_3 triple at x_hi: bracket [%.8f, %.8f] contains float %.8f: %s  -> %s"
        % (worst, lok, lw, tl, tu, tf, tl <= tf <= tu, "PASS" if g4 else "FAIL"))
    ok &= g4
    return ok


def main():
    mode = sys.argv[1]
    d = int(sys.argv[2]); X0 = math.radians(float(sys.argv[3])); X1 = math.radians(float(sys.argv[4]))
    log = lambda s: print(s, flush=True)
    log("# generator chain/r1m5b_cert.py   CONTENT-HASH %s   (sha256[:16] over %s + data %s)" % (content_hash(), " + ".join(_HASHED), " + ".join(_DATA)))
    log("# STATUS: GENERATED-ARTIFACT; grade [guard-float] (see the engine docstring); a PILOT of the certified grade, not a banked certificate")
    log("# TESTED INEQUALITY, IN WORDS: a box is discharged when an OUTWARD upper bound of W_E over the box (B2: ten tabled lens uppers; "
        "B234: S_2 up - S_3 low + S_4 up at a CERTIFIED PD target) is BELOW the certified LOWER bound of W_{Q_4}(x_lo)")
    log("# HELD (rule 19): mode %s, d=%d, x in [%.4f, %.4f] deg, FULL GAUGE, GUARD_R=%g GUARD_A=%g EPS_C=%g EPS_G=%g CUP=%g DELTA=%g, "
        "NOCONV dyadic 2^-%d, lens table dtheta=%.3f deg x %d nodes, %d cells, triple cells %s, WMAX=%.1f deg, QUAD = least triple"
        % (mode, d, math.degrees(X0), math.degrees(X1), GUARD_R, GUARD_A, EPS_C, EPS_G, CUP, DELTA, PDY, math.degrees(LT_H), LT_NX, LT_N,
           NTRI, math.degrees(WMAX)))
    t0 = time.time()
    LT, XG, WLO = setup(d, X0, X1)
    sys.stderr.write("setup %.1f s\n" % (time.time() - t0))
    if not gates(d, X0, X1, LT, XG, WLO, log):
        log("GATE FAIL"); sys.exit(3)
    if mode == "gate":
        log("# TERMINAL RECORD: gates passed")
        return
    box = int(sys.argv[5])
    if mode == "frontier":
        K = int(sys.argv[6]); outp = sys.argv[7]
        cap = 4_000_000
        FL = np.empty((cap, 11)); FH = np.empty((cap, 11)); above = np.zeros(13); stats = np.zeros(8, dtype=np.int64)
        lo0 = np.r_[np.full(10, GAM), X0]; hi0 = np.r_[np.full(10, math.pi), X1]
        t0 = time.time()
        nf = frontier_cert(lo0, hi0, LT, X0, X1, XG, WLO, d, box, K, FL, FH, above, stats)
        sys.stderr.write("frontier elapsed %.1f s\n" % (time.time() - t0))
        if nf < 0:
            log("FRONTIER OVERFLOW"); sys.exit(4)
        np.savez_compressed(outp, FL=FL[:nf], FH=FH[:nf], above=above, K=K, d=d, X0=X0, X1=X1, box=box, hash=content_hash(), grade="cert")
        log("FRONTIER K=%d: %d boxes; above K: nodes %d, leaves %s; B234 attempts %d; stats %s"
            % (K, nf, above[0], ", ".join("%s %d" % (E.NAMES[c], above[c]) for c in range(1, 10)), above[10], stats.tolist()))
        log("# TERMINAL RECORD: frontier written to %s" % outp)
        return
    if mode == "walkf":
        fz = np.load(sys.argv[6]); ids = [int(v) for v in sys.argv[7:]]
        for i in ids:
            out = np.zeros(15); stats = np.zeros(8, dtype=np.int64)
            t0 = time.time()
            walk_cert(fz["FL"][i].copy(), fz["FH"][i].copy(), LT, X0, X1, XG, WLO, d, box, 100, 10 ** 12, out, stats)
            sys.stderr.write("box %d: %.2f s\n" % (i, time.time() - t0))
            log("WALK box %d: nodes %d; leaves %s; UNDISCHARGED at MAXDEPTH %d; max depth %d; B234 attempts %d; stats %s"
                % (i, out[0], ", ".join("%s %d" % (E.NAMES[c], out[c]) for c in range(1, 10)), out[10], out[11], out[12], stats.tolist()))
        log("# TERMINAL RECORD: walkf complete")
        return
    if mode == "compare":
        # float (r1m5b_eng, BOX as given, QUAD=0, SHARP=1) vs certified exact walks of the same frontier boxes, alternating in one process
        fz = np.load(sys.argv[6]); nb = int(sys.argv[7]); seed = int(sys.argv[8]); outp = sys.argv[9]
        extra = [int(v) for v in sys.argv[10:]]
        rng = np.random.default_rng(seed)
        ids = list(rng.choice(fz["FL"].shape[0], nb, replace=False)) + extra
        nd = E.Nodes(d).pack(); WQf, x0g, dxg = E.wq_table(d, X0, X1)
        res = []
        for n_, i in enumerate(ids):
            of = np.zeros(15)
            t0 = time.time(); E.walk(fz["FL"][i].copy(), fz["FH"][i].copy(), WQf, x0g, dxg, nd, box, 0, 1, 100, 0, 0, of); tf = time.time() - t0
            oc = np.zeros(15); st = np.zeros(8, dtype=np.int64)
            t0 = time.time(); walk_cert(fz["FL"][i].copy(), fz["FH"][i].copy(), LT, X0, X1, XG, WLO, d, box, 100, 10 ** 12, oc, st); tc = time.time() - t0
            res.append([i, of[0], oc[0], of[10], oc[10], tf, tc, of[6] + of[7] + of[8], oc[6] + oc[7] + oc[8], oc[3], oc[4], oc[5], st[0], st[1]])
            np.save(outp, np.array(res))
            if n_ < 3 or n_ % 25 == 0:
                sys.stderr.write("%d boxes done\n" % (n_ + 1))
        R = np.array(res)
        log("COMPARE %d boxes (%d uniform, %d named): float nodes %.4e, certified nodes %.4e (ratio %.3f); undischarged at MAXDEPTH: float %d, "
            "certified %d; B234 leaves float %d, certified %d; certified refusals (uncertified targets) %d" %
            (len(R), nb, len(extra), R[:, 1].sum(), R[:, 2].sum(), R[:, 2].sum() / max(R[:, 1].sum(), 1), R[:, 3].sum(), R[:, 4].sum(),
             R[:, 7].sum(), R[:, 8].sum(), R[:, 12].sum()))
        sys.stderr.write("time float %.1f s, certified %.1f s, ratio %.2f\n" % (R[:, 5].sum(), R[:, 6].sum(), R[:, 6].sum() / max(R[:, 5].sum(), 1e-9)))
        log("# per-node time ratio certified / float (same process, alternating; environment data also in .err): %.2f; per-box node ratio median %.2f, "
            "p90 %.2f, max %.2f" % ((R[:, 6].sum() / max(R[:, 2].sum(), 1)) / (R[:, 5].sum() / max(R[:, 1].sum(), 1)),
                                   np.median(R[:, 2] / np.maximum(R[:, 1], 1)), np.percentile(R[:, 2] / np.maximum(R[:, 1], 1), 90),
                                   np.max(R[:, 2] / np.maximum(R[:, 1], 1))))
        log("# TERMINAL RECORD: compare written to %s" % outp)
        return


if __name__ == "__main__":
    main()
