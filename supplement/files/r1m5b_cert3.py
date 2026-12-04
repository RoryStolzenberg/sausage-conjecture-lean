#!/usr/bin/env python3
r"""r1m5b_cert3.py -- LANE R1M5B.  CERTIFIED-GRADE (guard-float, v3) Gram-space branch-and-bound for R1 at m = 5,
case (c), x in (30, 55] deg, d in {5, 6, 7} (per d; the S^3 form is NOT used), on the (H1) row
d5-29.h1-nonspanning.m3-d.

STATUS: LIVE -- engine v3 of chain/r1m5b_FIX.md (registry shard chain/registry.d/r1-m5-cert-engine-v3--r1m5b.md,
committed before this file).  SUPERSEDES r1m5b_cert.py (4dc84746710d9422, rows HELD) and r1m5b_cert2.py
(0e6763fa9188580c, never queued; its fallback took branches, m5cread_READ sec 2.5 condition 2).  NOT YET RE-READ.
CHANGES FROM v1 (r1m5b_CERT.md is the design; these are the only differences):
(i) every S^2 kernel value goes through r1m5b_caplib3: explicit decision margins, a DERIVED error bound under
them (GUARD_A3 = 1e-8 normalised), and a BRANCH-FREE fallback when any margin fails (upper: least cap area;
lower: 0); fallback firings and kernel calls are COUNTED (cnt[4], cnt[5]; walk out[15], out[16]);
(ii) the S^3 lens keeps v1's guarded closed form (its error is O(u) at every input: FIX sec 1.3);
(iii) the MIXED branch's -1 (embedding failure) can no longer reach the S_4 bound (m5cread nit l.592-593);
(iv) gates: G1-G4 at the thinnest slab of the d; GS at the slab; G5 degeneracy plants (exact triple points,
|theta/2 - y| = 1e-10 tangencies, random concurrencies) showing the fallback FIRING and every bound containing a
tie-robust 60-digit value, while v1 fails the same plants; a per-d gate record is reused at the same hash;
(v) frontier files record engine = "r1m5b_cert3" (the runner loads it and pins to its hash).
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
from r1m5b_caplib3 import tri_kernel_bound3, s2_bound3, ETA_A, ETA_R, GUARD_A3

_HASHED = ("r1m5b_cert3.py", "r1m5b_caplib3.py", "r1m5b_eng.py", "r1m5b_caplib.py", "r1m5pave_gram_pilot.py", "spread1_kill.py")
ENGINE = "r1m5b_cert3"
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
def tri_kernel_bound(X, y, up, cnt):
    return tri_kernel_bound3(X, y, up, cnt)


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
def tri_bracket(G3, x, d, N, up, cnt):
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
            t += tri_kernel_bound(X, ys[i + 1], True, cnt) * mup[i]
        return t * (1 + 1e-13) + 1e-15
    for i in range(1, N):
        t += tri_kernel_bound(X, ys[i], False, cnt) * mlo[i]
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
            lo_ = tri_bracket(M, x1, d, N, False, cnt); up_ = tri_bracket(M, x1, d, N, True, cnt)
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
            v = tri_bracket(Mh, x0, d, NTRI[1], False, cnt); cnt[1] += 1
            if v > 0:
                S3 += v
        Ml = sub3(Gc, t)
        m = 1e9
        if certify_pd(Ml, DELTA):
            vv = tri_bracket(Ml, x1, d, NTRI[1], True, cnt); cnt[1] += 1
            if vv >= 0.0:                      # -1 = embedding failed: never an upper bound (m5cread nit l.592-593)
                m = vv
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
    cnt = np.zeros(6, dtype=np.int64)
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
    out[12] += cnt[0]; out[13] += cnt[1]; out[15] += cnt[4]; out[16] += cnt[5]


@njit(cache=True)
def frontier_cert(lo0, hi0, LT, X0, X1, XG, WLO, d, box, K, FL, FH, above, stats):
    cnt = np.zeros(6, dtype=np.int64)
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


def gates_engine(d, X0, X1, LT, XG, WLO, log, plant_w=0.0):
    """G1 orientation (tight family discharged by the box test, not by B2; NOT discharged against W_Q4 - 0.02;
    pentagon B2-discharged).  G2 PLANT: a non-PSD target passed as PSD must be REFUSED by the certificate.
    G3 PLANT + RULER: the certified W_Q4 table against this engine's own float evaluator at every grid node of
    the slab (|diff| <= 2e-5 required); the same ruler with the table shifted by +1e-3 must FAIL.
    G4 rulers: Beta CDFs vs scipy; lens table vs float lens (upper, and within 2e-4); triple brackets contain
    the float triple.  Returns False on any failure."""
    import r1m5b_caplib as CL
    from scipy.special import betainc
    ok = True
    cnt = np.zeros(6, dtype=np.int64); stats = np.zeros(8, dtype=np.int64)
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
    tl = tri_bracket(sub3(Gt, 0), X1, d, 1024, False, cnt); tu = tri_bracket(sub3(Gt, 0), X1, d, 1024, True, cnt)
    tf = cp.triple(G3m, X1)
    g4 = worst < 1e-12 and lok and lw < 1e-4 and tl <= tf <= tu
    log("# G4 RULERS: Beta CDF vs scipy max |diff| %.1e; lens table >= float lens at 15 points: %s, max excess %.2e (table rounding + "
        "bracket); Q_3 triple at x_hi: bracket [%.8f, %.8f] contains float %.8f: %s  -> %s"
        % (worst, lok, lw, tl, tu, tf, tl <= tf <= tu, "PASS" if g4 else "FAIL"))
    ok &= g4
    return ok


def gates_slab(d, X0, X1, LT, XG, WLO, log):
    """GS (from r1m5b_frbuild.py, now inside the engine): (i) five points on a great circle at spacing 1.8 x_hi (every
    adjacent pair meets, S_2 > 0 at every slab) as a point box at x_hi must be B2-discharged, and NOT against the
    false reference S_2 / 2; (ii) for x_hi >= 45 deg, pave_d5_min (case (c) on [45, 55]) as a point box must be
    discharged -- by B234 wherever its own S_2 bound reaches W_Q4 here -- and NOT against W_Q4 - 0.02."""
    import r1m5b_cluster as RC
    cnt = np.zeros(6, dtype=np.int64); st = np.zeros(8, dtype=np.int64)
    sp = 1.8 * X1; pos = np.arange(5) * sp
    chain = np.array([min(abs(pos[i] - pos[j]) % TWO_PI, TWO_PI - abs(pos[i] - pos[j]) % TWO_PI) for i, j in E.PAIRS])
    ap = np.r_[E.canon(chain), X1]
    lo = ap - 1e-9; hi = ap + 1e-9; lo[10] = X1; hi[10] = X1
    S2 = sum(lens_up(LT, X0, X1, t, X1) for t in lo[:10])
    c_p = box_cert(lo, hi, LT, X0, X1, XG, WLO, d, 2, 0, cnt, st)
    c_pf = box_cert(lo, hi, LT, X0, X1, XG, np.full_like(WLO, 0.5 * S2), d, 2, 0, cnt, st)
    ok = c_p == 5 and c_pf == 0
    log("# GS(i) B2 ORIENTATION on this slab: great-circle chain (spacing 1.8 x_hi), S_2 %.3e: code %d (must be 5); vs FALSE reference "
        "S_2 / 2: code %d (must be 0) -> %s" % (S2, c_p, c_pf, "PASS" if ok else "FAIL"))
    if X1 >= math.radians(45.0) - 1e-12:
        a = np.r_[E.canon(np.radians(np.array(RC.REPS["pave_d5_min"][0]))), X1]
        lo = a - 1e-9; hi = np.minimum(a + 1e-9, np.r_[np.full(10, math.pi), X1]); lo[10] = X1; hi[10] = X1
        S2m = sum(lens_up(LT, X0, X1, t, X1) for t in lo[:10]); Wm = wq_lo(XG, WLO, X1)
        need = (6, 7, 8) if S2m >= Wm else (5, 6, 7, 8)
        c_m = box_cert(lo, hi, LT, X0, X1, XG, WLO, d, 2, 0, cnt, st)
        c_mf = box_cert(lo, hi, LT, X0, X1, XG, WLO - 0.02, d, 2, 0, cnt, st)
        ok2 = c_m in need and c_mf == 0
        log("# GS(ii) TEST-CHAIN ORIENTATION on this slab: pave_d5_min (S_2 up %.5f vs W_Q4 %.5f) code %d (must be in %s); vs W_Q4 - 0.02: "
            "code %d (must be 0) -> %s" % (S2m, Wm, c_m, need, c_mf, "PASS" if ok2 else "FAIL"))
        ok = ok and ok2
    return ok


def gates_degeneracy(log):
    """G5: the degeneracies m5cread demonstrated, planted, against a 60-digit ruler (m5cread_s2mp.s2_inter_mp at the SAME
    float configuration; imported read-only).  For every planted configuration and radius, the v2 wrapper's LOWER bound
    must not exceed the 60-digit value at the object's own radius and its UPPER must not fall below it.  The same plants
    are run through v1's wrapper (r1m5b_cert.tri_kernel_bound, placed as m5cread placed it): at least one violation is
    REQUIRED -- otherwise the plants do not discriminate and the gate refuses its verdict."""
    import mpmath as mp
    import r1m5b_cert as C1
    from m5cread_s2mp import s2_inter_mp
    mp.mp.dps = 60
    def truth(X, c):
        # The 60-digit port shares the per-circle endpoint logic, so AT AN EXACT TIE it mis-branches exactly as the float
        # kernel does (seen: 0.0553 at an exact float concurrency where caps moved +-1e-13 give 2.16e-5).  So the ruler
        # BRACKETS the value by monotonicity: area(c + d) <= area(c) <= area(c - d), d = k ulps of c for the first k in
        # 4 .. 2^32 at which both port evaluations are far from the port's own flips and ordered (below); float inputs.
        # accepted only where the port is FAR from its own branch flips (gap > 1e-12 on both sides) AND the two values are
        # ordered as monotonicity requires: the port's algorithm (the kernel's, in exact-ish arithmetic) mis-branches not only
        # AT ties but NEAR them (seen: 0.25 vs 0 at a pair tangency with port gap 4e-17)
        for kk in (4, 64, 1024, 16384, 2 ** 20, 2 ** 26, 2 ** 32):
            dd = kk * 2.0 ** -53 * c
            a1, g1 = s2_inter_mp(X, np.full(3, c + dd), 3, want_gap=True)
            a2, g2 = s2_inter_mp(X, np.full(3, c - dd), 3, want_gap=True)
            if g1 > mp.mpf("1e-12") and g2 > mp.mpf("1e-12") and a1 <= a2 + mp.mpf("1e-40"):
                return a1 / (4 * mp.pi), a2 / (4 * mp.pi)
        return mp.mpf(0), mp.mpf(1)

    def cfg(t12, t13, t23):
        G = np.array([[1, math.cos(t12), math.cos(t13)], [math.cos(t12), 1, math.cos(t23)], [math.cos(t13), math.cos(t23), 1]])
        X, ok = embed_chol(G)
        return X, ok
    def circ(X):
        Xm = mp.matrix([[mp.mpf(X[i, j]) for j in range(3)] for i in range(3)])
        n = mp.lu_solve(Xm, mp.matrix([1, 1, 1])); nn = mp.sqrt(sum(n[i] ** 2 for i in range(3)))
        return mp.acos(sum(Xm[0, j] * n[j] for j in range(3)) / nn)
    v2viol = 0; v1viol = 0; ntest = 0; loose = 0.0
    kc = np.zeros(6, dtype=np.int64)
    fired_exact = 0; n_exact = 0; fired_tan = 0; n_tan = 0
    rng = np.random.default_rng(55)
    cases = []
    for th in (70.0, 82.0, 95.0):
        cases.append(cfg(*([math.radians(th)] * 3)))
    for _ in range(12):
        while True:
            t = np.radians(rng.uniform(42, 100, 3))
            if t[0] < t[1] + t[2] and t[1] < t[0] + t[2] and t[2] < t[0] + t[1]:
                break
        cases.append(cfg(*t))
    for X, okc in cases:
        if not okc:
            continue
        R = circ(X)
        for e in range(12, 18):
            for sgn in (+1, -1):
                cstar = float(mp.cos(R + sgn * mp.mpf(10) ** (-e)))
                for place in ("object", "lo-point", "up-point"):
                    c = cstar if place == "object" else (cstar - EPS_C if place == "lo-point" else cstar + EPS_C)
                    if not (0 < c < 1):
                        continue
                    y = math.acos(c)
                    Tlo, Tup = truth(X, math.cos(y))
                    f0 = kc[4]
                    lo2 = tri_kernel_bound(X, y, False, kc); up2 = tri_kernel_bound(X, y, True, kc)
                    ntest += 1
                    if e == 17 and place == "object":
                        n_exact += 1; fired_exact += int(kc[4] > f0)
                    if mp.mpf(lo2) > Tup + mp.mpf("1e-30") or mp.mpf(up2) < Tlo - mp.mpf("1e-30"):
                        v2viol += 1
                    loose = max(loose, float(mp.mpf(up2) - Tlo))
                    lo1 = C1.tri_kernel_bound(X, y, False); up1 = C1.tri_kernel_bound(X, y, True)
                    Tl = truth(X, math.cos(y) + C1.EPS_C)[1] if math.cos(y) + C1.EPS_C < 1 else mp.mpf(0)
                    Tu = truth(X, math.cos(y) - C1.EPS_C)[0]
                    if mp.mpf(lo1) > Tl + mp.mpf("1e-30") or mp.mpf(up1) < Tu - mp.mpf("1e-30"):
                        v1viol += 1
    # pair tangency: theta12 = 80, theta13 = theta23 = 60; y = 40 deg +- eta
    X, okc = cfg(math.radians(80), math.radians(60), math.radians(60))
    for e in range(8, 16):
        for sgn in (+1, -1):
            y = math.radians(40.0) + sgn * 10.0 ** (-e)
            Tlo, Tup = truth(X, math.cos(y))
            f0 = kc[4]
            lo2 = tri_kernel_bound(X, y, False, kc); up2 = tri_kernel_bound(X, y, True, kc)
            ntest += 1
            if e == 10:
                n_tan += 1; fired_tan += int(kc[4] > f0)
            if mp.mpf(lo2) > Tup + mp.mpf("1e-30") or mp.mpf(up2) < Tlo - mp.mpf("1e-30"):
                v2viol += 1
            loose = max(loose, float(mp.mpf(up2) - Tlo))
    ok = v2viol == 0 and v1viol >= 1 and fired_exact == n_exact and n_exact > 0 and fired_tan == n_tan and n_tan > 0
    log("# G5 FALLBACK FIRING (m5cread condition 4): at the exact (float-rounded) concurrency radius the fallback fired in %d of %d "
        "triples (must be all); at |theta/2 - y| = 1e-10 in %d of %d (must be all); over all G5 kernel calls: %d firings in %d calls"
        % (fired_exact, n_exact, fired_tan, n_tan, kc[4], kc[5]))
    log("# G5 DEGENERACY PLANTS (%d evaluations: 3 equilateral + 12 random triangles at their concurrency radius +- 1e-12..1e-17, each "
        "at the object's radius and at v1's guard points; pair tangency +- 1e-8..1e-15) vs 60-digit m5cread_s2mp: v3 violations %d (must be "
        "0); v1 violations on the same plants %d (must be >= 1: the plants discriminate); worst v3 upper-bound looseness %.2e; ruler = 60-digit value "
        "bracketed by monotonicity at caps moved +-k ulps (port gap > 1e-12 both sides, values ordered; the port mis-branches AT and NEAR ties) -> %s"
        % (ntest, v2viol, v1viol, loose, "PASS" if ok else "FAIL"))
    return ok


def gates(d, X0, X1, LT, XG, WLO, log):
    """G1-G4 at the THINNEST slab of this d (engine-wide; v1's G1 was slab-dependent), GS at this slab, G5 degeneracy."""
    XT0, XT1 = math.radians(54.5), math.radians(55.0)
    if abs(X0 - XT0) < 1e-12 and abs(X1 - XT1) < 1e-12:
        LTt, XGt, WLt = LT, XG, WLO
    else:
        LTt, XGt, WLt = setup(d, XT0, XT1)
    ok = gates_engine(d, XT0, XT1, LTt, XGt, WLt, log)
    ok = gates_slab(d, X0, X1, LT, XG, WLO, log) and ok
    ok = gates_degeneracy(log) and ok
    return ok


def main():
    mode = sys.argv[1]
    d = int(sys.argv[2]); X0 = math.radians(float(sys.argv[3])); X1 = math.radians(float(sys.argv[4]))
    log = lambda s: print(s, flush=True)
    log("# generator chain/r1m5b_cert3.py   CONTENT-HASH %s   (sha256[:16] over %s + data %s)" % (content_hash(), " + ".join(_HASHED), " + ".join(_DATA)))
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
    # The engine-wide gates (G1-G4 at the thinnest slab of this d, G5 degeneracy) are slab-independent: a `gate` run per d
    # writes r1m5b_cert2_logs/gate_d<d>.txt; every other mode re-runs them only if that record is missing or names another
    # engine hash.  The slab gates GS always run.
    rec = os.path.join(HERE, "r1m5b_cert3_logs", "gate_d%d.txt" % d)
    have = False
    if mode != "gate" and os.path.exists(rec):
        txt = open(rec).read()
        have = ("CONTENT-HASH %s" % content_hash()) in txt and "TERMINAL RECORD: gates passed" in txt
    if have:
        log("# engine-wide gates G1-G5: PASSED in %s at this engine hash (not re-run); slab gates GS below" % os.path.relpath(rec, HERE))
        if not gates_slab(d, X0, X1, LT, XG, WLO, log):
            log("GATE FAIL"); sys.exit(3)
    elif not gates(d, X0, X1, LT, XG, WLO, log):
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
        np.savez_compressed(outp, FL=FL[:nf], FH=FH[:nf], above=above, K=K, d=d, X0=X0, X1=X1, box=box, hash=content_hash(), grade="cert2",
                            engine=ENGINE)
        log("FRONTIER K=%d: %d boxes; above K: nodes %d, leaves %s; B234 attempts %d; stats %s"
            % (K, nf, above[0], ", ".join("%s %d" % (E.NAMES[c], above[c]) for c in range(1, 10)), above[10], stats.tolist()))
        log("# TERMINAL RECORD: frontier written to %s" % outp)
        return
    if mode == "walkf":
        fz = np.load(sys.argv[6]); ids = [int(v) for v in sys.argv[7:]]
        for i in ids:
            out = np.zeros(17); stats = np.zeros(8, dtype=np.int64)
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
            oc = np.zeros(17); st = np.zeros(8, dtype=np.int64)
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
