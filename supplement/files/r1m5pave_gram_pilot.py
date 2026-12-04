#!/usr/bin/env python3
r"""r1m5pave_gram_pilot.py -- LANE R1M5PAVE.  FLOAT PILOT branch-and-bound in GRAM space, for PRICING.
[measured]; NOT a certificate; no step here is outward-rounded.

STATUS: LIVE -- pricing instrument of chain/r1m5pave_PAVE.md (registry shard
chain/registry.d/r1-m5-gram-b2-pilot--r1m5pave.md, committed before this file).

THE OBJECT.  R1 at m = 5 on S^{d-1}: W_E(x) <= W_{Q_4}(x), W_F = sum of cap measures - union measure
(the multiplicity excess; R1 is exactly this, chain/r1m4_R1M4.md sec 0), over 5-point gamma-codes with
0 in conv E, in case (c) at x.  A configuration is determined up to isometry by its Gram matrix, so the
pilot branches on the TEN pairwise angles theta_ij in [gamma, pi] and on x in [X0, X1].

DISCHARGES (each valid for every Gram matrix in the box, with float arithmetic):
  CLOSE  gauge: (1,2) is a closest pair -- theta_lo(1,2) > theta_hi(i,j) for some pair.
  NOTC   the graph of POSSIBLE edges (theta_lo < 2 x_hi) is disconnected: cases (a)/(b'), proved
         (chain/r1prove1_R1.md sec 2).
  NOCONV no lambda >= 0 with G lambda = 0: for lambda >= 0, lambda^T G lambda is non-decreasing in every
         entry, so its minimum over the box is at the LOWER corner A = cos(theta_hi); if min over the
         simplex of lambda^T A lambda > 0 (exact: every face's interior stationary point, 31 faces) no
         matrix of the box has a non-negative null vector, i.e. 0 notin conv for every code in it.
         (This also discharges every positive-definite box: rank 5 means 0 notin conv.)
  NONPSD some v has v^T G v < 0 for every G in the box (v = the bottom eigenvector at mid-box; the
         maximum over the box of the linear form is at a corner chosen by the signs of v_i v_j).
  B2     BONFERRONI-2:  W_E <= S_2 = sum over pairs of lens_d(theta_ij, x) (union >= S_1 - S_2), and
         lens is decreasing in theta and increasing in x, so the box bound is
         sum_pairs lens_d(theta_lo, x_hi) < W_{Q_4}(x_lo)   (W_{Q_4} increasing in x).
         Table lookups are rounded in the conservative direction (theta DOWN, x UP for lens; x DOWN
         for W_{Q_4}); tables: lens from spread1_kill.lens_exact (quadrature), W_{Q_4} = 4 sigma - G_{Q_4}
         with G_{Q_4} the UPPER end of subm1's certified enclosure (subm1_qmfloor.npz ghi_d<d>_m4).
A box none of these discharge is split at its widest side (angles weight 1, x weight XW).  The tree is
NOT walked: its size is ESTIMATED by Knuth's unbiased random-descent estimator (NPROBE descents of the
same split rule; each leaf at depth D met by a probe counts 2^D), reporting for depth caps D the
estimated number of discharged leaves by kind and of HANDOFF boxes still undischarged at depth D --
the boxes a union or triple/quadruple kernel would have to take (B2 cannot close a region where
S_2 > W_{Q_4}, e.g. r1prove1's tight family, so without such a kernel the tree is infinite there).

THE EXACT STRUCTURE THIS USES, AND DOES NOT USE.  For an admissible 5-code the five-fold intersection
is EMPTY (a point in all five caps is within x < 90 deg of every centre, an open hemisphere), so
W_E = S_2 - S_3 + S_4 EXACTLY; the pilot uses only W_E <= S_2.

Usage: python3 -u r1m5pave_gram_pilot.py D X0deg X1deg MAXDEPTH NPROBE
"""
import os, sys, math, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from numba import njit

GAM = math.acos(0.75)
XW = 2.0                    # split weight on the x side (HELD; tightness/time only)
NTH, NY = 721, 241          # lens table resolution (HELD)
_HASHED = ("r1m5pave_gram_pilot.py", "spread1_kill.py")


def content_hash():
    h = hashlib.sha256()
    for fn in _HASHED:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def tables(d, x0, x1, ny=NY):
    import spread1_kill as SK
    from scipy.special import betainc
    th = np.linspace(0.0, math.pi, NTH)
    ys = np.linspace(x0 - 0.002, x1 + 0.002, ny)
    LT = np.zeros((NTH, ny))
    for j, y in enumerate(ys):
        sig = 0.5 * betainc((d - 1) / 2, 0.5, math.sin(y) ** 2)
        for i, t in enumerate(th):
            if t >= 2 * y:
                break
            LT[i, j] = 2 * sig if t == 0 else SK.lens_exact(d, y, t)
    z = np.load(os.path.join(HERE, "subm1_qmfloor.npz"))
    xg = z["xg"]; ghi = z["ghi_d%d_m4" % d]
    sg = np.array([0.5 * betainc((d - 1) / 2, 0.5, math.sin(y) ** 2) for y in xg])
    Wq = 4 * sg - ghi                       # uses the UPPER end of G_{Q_4}: W_{Q_4} rounded down
    WQ = np.interp(ys, xg, Wq)
    # interpolation between grid nodes of an increasing function: take the LOWER neighbour's value
    WQlo = np.array([Wq[max(0, np.searchsorted(xg, y, side="right") - 1)] for y in ys])
    return th, ys, LT, np.minimum(WQ, WQlo)


@njit(cache=True)
def lens_up(LT, dth, y0g, dy, t, y):
    if t >= 2.0 * y:
        return 0.0
    i = int(math.floor(t / dth))
    j = int(math.ceil((y - y0g) / dy))
    if j >= LT.shape[1]:
        j = LT.shape[1] - 1
    if i < 0:
        i = 0
    return LT[i, j]


@njit(cache=True)
def wq_lo(WQ, y0g, dy, y):
    j = int(math.floor((y - y0g) / dy))
    if j < 0:
        j = 0
    return WQ[j]


@njit(cache=True)
def simplex_min(A):
    """exact minimum of lam^T A lam over the probability simplex (5 x 5): the minimiser lies in the
    relative interior of some face S and satisfies the BORDERED KKT system A_SS mu = t 1, 1^T mu = 1
    (a face whose bordered matrix is singular carries a line of stationary points that reaches the face
    boundary, so its value is attained on a smaller face)."""
    best = 1e300
    for mask in range(1, 32):
        idx = np.empty(5, dtype=np.int64); k = 0
        for i in range(5):
            if mask >> i & 1:
                idx[k] = i; k += 1
        if k == 1:
            v = A[idx[0], idx[0]]
            if v < best:
                best = v
            continue
        M = np.zeros((k + 1, k + 1))
        for a in range(k):
            for b in range(k):
                M[a, b] = A[idx[a], idx[b]]
            M[a, k] = -1.0; M[k, a] = 1.0
        if abs(np.linalg.det(M)) < 1e-14:
            continue
        rhs = np.zeros(k + 1); rhs[k] = 1.0
        sol = np.linalg.solve(M, rhs)
        ok = True
        for a in range(k):
            if sol[a] <= 0.0:
                ok = False
        if ok:
            val = 0.0
            for a in range(k):
                for b in range(k):
                    val += sol[a] * sol[b] * M[a, b]
            if val < best:
                best = val
    return best


@njit(cache=True)
def test_box(lo, hi, LT, dth, y0g, dy, WQ, gam):
    """0 undischarged, 1 CLOSE, 2 NOTC, 3 NOCONV, 4 NONPSD, 5 B2."""
    P = np.empty((10, 2), dtype=np.int64); k = 0
    for i in range(5):
        for j in range(i + 1, 5):
            P[k, 0] = i; P[k, 1] = j; k += 1
    # CLOSE: pair 0 = (0,1) must be a closest pair
    for k in range(1, 10):
        if lo[0] > hi[k]:
            return 1
    x0 = lo[10]; x1 = hi[10]
    # NOTC
    seen = np.zeros(5, dtype=np.bool_); seen[0] = True
    ch = True
    while ch:
        ch = False
        for k in range(10):
            if lo[k] < 2.0 * x1:
                a = P[k, 0]; b = P[k, 1]
                if seen[a] != seen[b]:
                    seen[a] = True; seen[b] = True; ch = True
    for i in range(5):
        if not seen[i]:
            return 2
    # NOCONV: lower corner of the Gram box
    A = np.eye(5)
    for k in range(10):
        A[P[k, 0], P[k, 1]] = math.cos(hi[k]); A[P[k, 1], P[k, 0]] = math.cos(hi[k])
    if simplex_min(A) > 1e-12:
        return 3
    # NONPSD
    Gm = np.eye(5)
    for k in range(10):
        c = math.cos(0.5 * (lo[k] + hi[k]))
        Gm[P[k, 0], P[k, 1]] = c; Gm[P[k, 1], P[k, 0]] = c
    w, V = np.linalg.eigh(Gm)
    v = V[:, 0]
    q = 0.0
    for i in range(5):
        q += v[i] * v[i]
    for k in range(10):
        a = P[k, 0]; b = P[k, 1]
        s = v[a] * v[b]
        g = math.cos(lo[k]) if s > 0 else math.cos(hi[k])
        q += 2.0 * s * g
    if q < -1e-12:
        return 4
    # B2
    S2 = 0.0
    for k in range(10):
        S2 += lens_up(LT, dth, y0g, dy, lo[k], x1)
    if S2 < wq_lo(WQ, y0g, dy, x0) - 1e-12:
        return 5
    return 0


@njit(cache=True)
def knuth(lo0, hi0, LT, dth, y0g, dy, WQ, gam, maxdepth, nprobe, xw, seed, term_d, term_c):
    """Knuth's unbiased tree-size estimator: nprobe random root-to-leaf descents of the SAME binary
    splitting tree the engine would build (split rule identical), each stopped at the first discharge
    or at maxdepth; records (terminal depth, code); code 0 = undischarged at maxdepth."""
    np.random.seed(seed)
    for pr in range(nprobe):
        lo = lo0.copy(); hi = hi0.copy(); d = 0
        while True:
            c = test_box(lo, hi, LT, dth, y0g, dy, WQ, gam)
            if c > 0 or d >= maxdepth:
                term_d[pr] = d; term_c[pr] = c
                break
            kb = 0; wb = -1.0
            for t in range(11):
                wdt = (hi[t] - lo[t]) * (xw if t == 10 else 1.0)
                if wdt > wb:
                    wb = wdt; kb = t
            mid = 0.5 * (lo[kb] + hi[kb])
            if np.random.random() < 0.5:
                hi[kb] = mid
            else:
                lo[kb] = mid
            d += 1


def main():
    d = int(sys.argv[1]); X0 = math.radians(float(sys.argv[2])); X1 = math.radians(float(sys.argv[3]))
    maxdepth = int(sys.argv[4]); nprobe = int(float(sys.argv[5]))
    print("# generator chain/r1m5pave_gram_pilot.py   CONTENT-HASH %s   (sha256[:16] over %s)" % (content_hash(), " + ".join(_HASHED)))
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); grade [measured] FLOAT PILOT; a PRICE, not a bound")
    print("# TESTED INEQUALITY, IN WORDS: B2 discharges a box when sum over the ten pairs of lens_d(theta_lo, x_hi) is "
          "BELOW W_{Q_4}(x_lo); boxes still undischarged at depth D are HANDOFFS (max D %d)" % maxdepth)
    print("# HELD (rule 19): d=%d, x in [%.4f, %.4f] deg, angles in [gamma, pi]^10, gauge (1,2) closest pair, MAXDEPTH=%d, "
          "NPROBE=%.0e (Knuth random descents, seed 12345), XW=%g, lens table %d x %d (spread1_kill.lens_exact), W_{Q_4} from subm1_qmfloor ghi"
          % (d, math.degrees(X0), math.degrees(X1), maxdepth, nprobe, XW, NTH, NY))
    # ORIENTATION GATE (rule 19), on its own tables: (i) the tight family Q_3 u {-q_1} u {eta_5}, psi = 72 deg,
    # at x = 55 deg is case (c) and its S_2 = 5 L + lens(108 deg) EXCEEDS W_{Q_4} (r1prove1_R1.md sec 3 values)
    # -- a point box there must NOT be B2-discharged; (ii) the regular pentagon on a great circle at x = 36.6
    # deg (edges 72 < 2x) has S_2 = 5 lens(72) far below W_{Q_4} -- it MUST be.
    g = math.degrees(GAM)
    def gate(ang, xd):
        tg = tables(d, math.radians(xd) - 1e-3, math.radians(xd) + 1e-3, 5)
        a = np.r_[np.radians(ang), math.radians(xd)]
        S2 = sum(lens_up(tg[2], tg[0][1] - tg[0][0], tg[1][0], tg[1][1] - tg[1][0], t, math.radians(xd)) for t in np.radians(ang))
        W = wq_lo(tg[3], tg[1][0], tg[1][1] - tg[1][0], math.radians(xd))
        return test_box(a - 1e-9, a + 1e-9, tg[2], tg[0][1] - tg[0][0], tg[1][0], tg[1][1] - tg[1][0], tg[3], GAM), S2, W
    tight = [g, g, 180.0, 72.0, g, 180 - g, g, 180 - g, g, 108.0]         # pairs 12 13 14 15 23 24 25 34 35 45
    pent = [72.0, 144.0, 144.0, 72.0, 72.0, 144.0, 144.0, 72.0, 144.0, 72.0]
    ct, s2t, wt = gate(tight, 55.0)
    cp, s2p, wp = gate(pent, 36.6)
    print("# ORIENTATION GATE: tight family @55: code %d (S_2 %.5f vs W_Q4 %.5f; must be 0 = undischarged: it is admissible, case (c), and B2 cannot hold); pentagon @36.6: code %d "
          "(S_2 %.5f vs W_Q4 %.5f; must be 5)" % (ct, s2t, wt, cp, s2p, wp))
    if ct != 0 or cp != 5 or not (s2t > wt) or not (s2p < wp):
        print("GATE FAIL"); sys.exit(3)
    th, ys, LT, WQ = tables(d, X0, X1)
    dth = th[1] - th[0]; dy = ys[1] - ys[0]
    lo0 = np.r_[np.full(10, GAM), X0]; hi0 = np.r_[np.full(10, math.pi), X1]
    term_d = np.zeros(nprobe, dtype=np.int64); term_c = np.zeros(nprobe, dtype=np.int64)
    knuth(lo0, hi0, LT, dth, ys[0], dy, WQ, GAM, maxdepth, nprobe, XW, 12345, term_d, term_c)
    names = ["UNDISCHARGED@maxdepth", "CLOSE", "NOTC", "NOCONV", "NONPSD", "B2"]
    w = 2.0 ** term_d.astype(float)
    print("probes %d: terminal codes " % nprobe + ", ".join("%s %d" % (n, np.sum(term_c == i)) for i, n in enumerate(names)))
    print("# Knuth estimate of the number of LEAVES of each kind (mean of 2^depth over probes ending there), and of the "
          "HANDOFF boxes -- still undischarged at depth D, the boxes a union / triple-quadruple kernel would receive")
    for D in range(20, maxdepth + 1, 5):
        leaves = {i: float(np.mean(w * ((term_c == i) & (term_d <= D)))) for i in range(1, 6)}
        und = (term_c == 0) | (term_d > D)
        hand = float(np.mean(np.where(und, 2.0 ** D, 0.0)))
        se = float(np.std(np.where(und, 2.0 ** D, 0.0)) / math.sqrt(nprobe))
        print("D=%2d  leaves: B2 %.3e  NOCONV %.3e  NONPSD %.3e  CLOSE %.3e  NOTC %.3e  | handoffs at D: %.3e (+- %.1e)  "
              "| probes undischarged at D: %.4f"
              % (D, leaves[5], leaves[3], leaves[4], leaves[1], leaves[2], hand, se, np.mean(und)))


if __name__ == "__main__":
    main()
