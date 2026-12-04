#!/usr/bin/env python3
r"""r1m5b_eng.py -- LANE R1M5B.  NUMBA Gram-space branch-and-bound for R1 at m = 5, case (c).
FLOAT: a pilot / pricing / sharding instrument, grade [measured].  NO certified run is launched from it.

STATUS: LIVE -- engine of chain/r1m5b_ENGINE.md (registry shard chain/registry.d/r1-m5-gram-engine--r1m5b.md,
committed before this file).  Imports read-only: r1m5b_caplib (numba S^2 kernel, S^3 lens, S^3 quadruple
slice), r1m5pave_gram_pilot.simplex_min (exact simplex minimum of lam^T A lam).

THE OBJECT.  R1 at m = 5 (chain/r1prove1_R1.md sec 0): W_E(x) <= W_{Q_4}(x) for every 5-point gamma-code
with 0 in conv E, in case (c) at x, x in (30, 55] deg (x <= 30 is closed by chain/r1m5b_R1M5B.md sec 1).
Boxes in the TEN pairwise angles (pair order 12 13 14 15 23 24 25 34 35 45) and x.

COMPONENTS (each replaceable without touching the others):
  TREE   split the widest side (angles weight 1, x weight XW); Knuth random descents (pilot) or a DFS
         walker over a prefix shard (the unit of a soak row).
  GAUGE  every code has a labelling with (1,2) a closest pair, theta13 <= theta23 and
         theta13 <= theta14 <= theta15 (label 1 = the end of a closest pair whose nearest other point is
         nearer; 3, 4, 5 by angle to 1) -- a box none of whose points can satisfy it is discharged.
         Code 1 CLOSE (pair 12 not closest), code 9 GAUGE (the three order constraints).
  NOTC   possible-edge graph (theta_lo < 2 x_hi) disconnected: cases (a)/(b'), proved.   code 2
  NOCONV exact simplex minimum of lam^T cos(theta_hi) lam > 0: no code of the box has 0 in conv. code 3
  NONPSD SHARPER than r1m5pave's: vectors v from the bottom two eigenvectors of the mid-box Gram and of
         each 4x4 mid block, each refined by 3 alternations (worst corner for v -> its bottom eigenvector);
         max over the box of v^T G v < 0 => no PSD matrix in the box.   code 4
  B2     sum_pairs lens_d(theta_lo, x_hi) < W_{Q_4}(x_lo), lens by the rank-4 lift (no table).   code 5
  BOX    SWAPPABLE (argument BOX): 0 = none; 1 = NODOM (CORNER if cos(theta_lo) is PSD -- W_E <= W(G_lo)
         <= S_2 - S_3 + S_4 all at G_lo, x_hi -- else per-term MIXED corners); 2 = DOM (as 1, but a
         non-PSD lower corner is first replaced by a PSD target dominating it entrywise, CONTRACT).
         QUAD = 0: exact quadruples when needed; QUAD = 1: quadruple bounded by its least triple only.
         codes 6 CORNER, 7 MIXED, 8 DOM.
W_{Q_4}(x) = 6L - 4T + Qd from the same kernels on a dyadic x-grid of the slab, read at the grid node
<= x_lo (W_{Q_4} is non-decreasing in x).

Usage:
  knuth  D X0 X1 BOX QUAD NPROBE SEED [MAXDEPTH]    -> pilot record (stdout)
  walk   D X0 X1 BOX QUAD PREFIXBITS SHARDID [MAXDEPTH] -> one shard's exact counts
"""
import os, sys, math, hashlib, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from numba import njit
from scipy.special import roots_jacobi, roots_legendre, beta as Beta
import r1m5b_caplib as CL
from r1m5b_caplib import s2_inter, lens3, quad3
from r1m5pave_gram_pilot import simplex_min

_HASHED = ("r1m5b_eng.py", "r1m5b_caplib.py", "r1m5pave_gram_pilot.py", "spread1_kill.py")
GAM = math.acos(0.75)
XW = 2.0
WMAX = math.radians(8.0)
NR = 32; NGL = 8; NSEG = 4
XGRID_BITS = 12
FOURPI = 4.0 * math.pi

PAIRS = np.array([(i, j) for i in range(5) for j in range(i + 1, 5)], dtype=np.int64)
PIDX = -np.ones((5, 5), dtype=np.int64)
for _k, (_i, _j) in enumerate(PAIRS):
    PIDX[_i, _j] = PIDX[_j, _i] = _k
TRI = np.array([(a, b, c) for a in range(5) for b in range(a + 1, 5) for c in range(b + 1, 5)], dtype=np.int64)
TRIP = np.array([[PIDX[a, b], PIDX[a, c], PIDX[b, c]] for a, b, c in TRI], dtype=np.int64)
QD = np.array([[k for k in range(5) if k != o] for o in range(5)], dtype=np.int64)
# the four triples inside each quadruple
QT = np.array([[t for t in range(10) if set(TRI[t]) <= set(QD[q])] for q in range(5)], dtype=np.int64)
QDP = np.array([[PIDX[a, b] for ia, a in enumerate(QD[q]) for b in QD[q][ia + 1:]] for q in range(5)], dtype=np.int64)


def content_hash():
    h = hashlib.sha256()
    for fn in _HASHED:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


class Nodes:
    def __init__(self, d, nr=NR):
        self.a3 = (d - 5) / 2.0; self.a4 = (d - 6) / 2.0
        self.v3, self.w3 = roots_jacobi(nr, self.a3, 0.0)
        self.v4, self.w4 = roots_jacobi(nr, self.a4, 0.0)
        self.B3 = Beta(1.5, (d - 3) / 2.0); self.B4 = Beta(2.0, (d - 4) / 2.0)
        self.gx, self.gw = roots_legendre(NGL)

    def pack(self):
        return (self.v3, self.w3, self.a3, self.B3, self.v4, self.w4, self.a4, self.B4, self.gx, self.gw)


# ------------------------------------------------------------------------------------ lift nodes (numba)
@njit(cache=True)
def lnodes(x, v, w, al, B, pw):
    lo = math.cos(x) ** 2
    n = v.shape[0]
    ys = np.empty(n); ww = np.empty(n)
    for i in range(n):
        s = lo + (1 - lo) * (v[i] + 1) / 2
        ww[i] = w[i] * ((1 - lo) / 2) ** (al + 1) * s ** pw / B
        c = math.cos(x) / math.sqrt(s)
        c = min(1.0, max(-1.0, c))
        ys[i] = math.acos(c)
    return ys, ww


@njit(cache=True)
def lens_d(th, x, ys4, ww4):
    if th >= 2.0 * x:
        return 0.0
    t = 0.0
    for i in range(ys4.shape[0]):
        t += ww4[i] * lens3(th, ys4[i])
    return t


@njit(cache=True)
def embed(G):
    w, V = np.linalg.eigh(G)
    k = G.shape[0]
    X = np.empty((k, k))
    for i in range(k):
        for j in range(k):
            X[i, j] = V[i, j] * math.sqrt(max(w[j], 0.0))
    for i in range(k):
        n = 0.0
        for j in range(k):
            n += X[i, j] ** 2
        n = math.sqrt(n)
        for j in range(k):
            X[i, j] /= n
    return X, w


@njit(cache=True)
def triple_d(G3, ys3, ww3):
    X, w = embed(G3)
    cr = np.empty(3); t = 0.0
    for q in range(ys3.shape[0]):
        c = math.cos(ys3[q])
        cr[0] = c; cr[1] = c; cr[2] = c
        t += ww3[q] * s2_inter(X, cr, 3) / FOURPI
    return t


@njit(cache=True)
def quad_d(G4, ys4, ww4, ys3, ww3, gx, gw):
    X, w = embed(G4)
    if w[0] < 1e-9:
        X3 = np.empty((4, 3))
        for i in range(4):
            n = 0.0
            for j in range(3):
                X3[i, j] = X[i, j + 1]; n += X3[i, j] ** 2
            n = math.sqrt(n)
            for j in range(3):
                X3[i, j] /= n
        cr = np.empty(4); t = 0.0
        for q in range(ys3.shape[0]):
            c = math.cos(ys3[q])
            for i in range(4):
                cr[i] = c
            t += ww3[q] * s2_inter(X3, cr, 4) / FOURPI
        return t
    nv = np.linalg.solve(X, np.ones(4))
    nn = math.sqrt(np.sum(nv * nv))
    nv = nv / nn
    cphi = 0.0
    for j in range(4):
        cphi += X[0, j] * nv[j]
    if cphi < 0:
        nv = -nv; cphi = -cphi
    # orthonormal basis of n-perp by Gram-Schmidt on the unit vectors
    B = np.zeros((3, 4)); nb = 0
    for e in range(4):
        u = np.zeros(4); u[e] = 1.0
        d = u @ nv
        u = u - d * nv
        for b in range(nb):
            u = u - (u @ B[b]) * B[b]
        un = math.sqrt(np.sum(u * u))
        if un > 1e-6 and nb < 3:
            B[nb] = u / un; nb += 1
    U = np.empty((4, 3))
    for i in range(4):
        p = X[i] - (X[i] @ nv) * nv
        n = 0.0
        for b in range(3):
            U[i, b] = p @ B[b]; n += U[i, b] ** 2
        n = math.sqrt(n)
        for b in range(3):
            U[i, b] /= n
    t = 0.0
    for q in range(ys4.shape[0]):
        t += ww4[q] * quad3(U, cphi, ys4[q], gx, gw, NSEG)
    return t


# ------------------------------------------------------------------------------------ geometry tests
@njit(cache=True)
def gram_cos(c):
    G = np.eye(5)
    for k in range(10):
        G[PAIRS[k, 0], PAIRS[k, 1]] = c[k]; G[PAIRS[k, 1], PAIRS[k, 0]] = c[k]
    return G


@njit(cache=True)
def worst_corner_q(v, clo, chi):
    """max over the box of v^T G v and the maximising corner's cosines."""
    q = 0.0
    for i in range(5):
        q += v[i] * v[i]
    cc = np.empty(10)
    for k in range(10):
        s = v[PAIRS[k, 0]] * v[PAIRS[k, 1]]
        g = clo[k] if s > 0 else chi[k]
        cc[k] = g
        q += 2.0 * s * g
    return q, cc


@njit(cache=True)
def nonpsd(clo, chi, sharp):
    """True if no PSD matrix lies in the box.  clo = cos(theta_lo) (upper entries), chi = cos(theta_hi)."""
    cm = 0.5 * (clo + chi)
    Gm = gram_cos(cm)
    w, V = np.linalg.eigh(Gm)
    nstart = 2 if sharp else 1
    for s0 in range(nstart):
        v = V[:, s0].copy()
        for it in range(4 if sharp else 1):
            q, cc = worst_corner_q(v, clo, chi)
            if q < -1e-12:
                return True
            if not sharp:
                break
            w2, V2 = np.linalg.eigh(gram_cos(cc))
            v = V2[:, 0].copy()
    if sharp:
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
                q, cc = worst_corner_q(v, clo, chi)
                if q < -1e-12:
                    return True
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
def geom_tests(lo, hi, sharp):
    """cheap geometry: 0 = none; 1 CLOSE, 9 GAUGE, 2 NOTC.  (NOCONV 3 / NONPSD 4 are geom_heavy.)"""
    for k in range(1, 10):
        if lo[0] > hi[k]:
            return 1
    # theta13 = pair 1, theta23 = pair 4, theta14 = pair 2, theta15 = pair 3
    if lo[1] > hi[4] or lo[1] > hi[2] or lo[2] > hi[3]:
        return 9
    x1 = hi[10]
    seen = np.zeros(5, dtype=np.bool_); seen[0] = True
    ch = True
    while ch:
        ch = False
        for k in range(10):
            if lo[k] < 2.0 * x1:
                a = PAIRS[k, 0]; b = PAIRS[k, 1]
                if seen[a] != seen[b]:
                    seen[a] = True; seen[b] = True; ch = True
    for i in range(5):
        if not seen[i]:
            return 2
    return 0


@njit(cache=True)
def geom_heavy(lo, hi, sharp):
    chi = np.empty(10); clo = np.empty(10)
    for k in range(10):
        chi[k] = math.cos(hi[k]); clo[k] = math.cos(lo[k])
    if simplex_min(gram_cos(chi)) > 1e-12:
        return 3
    if nonpsd(clo, chi, sharp):
        return 4
    return 0


@njit(cache=True)
def wq_at(WQ, x0g, dxg, x):
    j = int(math.floor((x - x0g) / dxg + 1e-9))
    if j < 0:
        j = 0
    if j >= WQ.shape[0]:
        j = WQ.shape[0] - 1
    return WQ[j]


@njit(cache=True)
def dominate(G):
    Gd = G.copy()
    for it in range(40):
        w, V = np.linalg.eigh(Gd)
        if w[0] >= -1e-10:
            return Gd, True
        v = V[:, 0]
        q = 0.0
        for i in range(5):
            for j in range(5):
                if i != j and v[i] * v[j] > 0:
                    q += v[i] * v[j] * v[i] * v[j]
        if q <= 1e-14:
            return Gd, False
        t = 1.05 * (-w[0]) / q
        for i in range(5):
            for j in range(5):
                if i != j and v[i] * v[j] > 0:
                    Gd[i, j] = min(1.0, Gd[i, j] + t * v[i] * v[j])
    w, V = np.linalg.eigh(Gd)
    return Gd, w[0] >= -1e-10


@njit(cache=True)
def sub(G, idx):
    k = idx.shape[0]
    M = np.empty((k, k))
    for a in range(k):
        for b in range(k):
            M[a, b] = G[idx[a], idx[b]]
    return M


@njit(cache=True)
def psd(M):
    return np.linalg.eigvalsh(M)[0] >= -1e-10


@njit(cache=True)
def box_tests(lo, hi, WQ, x0g, dxg, nd, box, quad, cnt):
    """B2 then the swappable B234 test.  Returns 0 or a discharge code; cnt[0] attempts, cnt[1] triples,
    cnt[2] quadruples, cnt[3] discharges that needed exact quadruples."""
    v3, w3, a3, B3, v4, w4, a4, B4, gx, gw = nd
    x0 = lo[10]; x1 = hi[10]
    W = wq_at(WQ, x0g, dxg, x0)
    ys4, ww4 = lnodes(x1, v4, w4, a4, B4, 1.0)
    S2lo = 0.0
    for k in range(10):
        S2lo += lens_d(lo[k], x1, ys4, ww4)
    if box < 0:                      # B2 only
        return 5 if S2lo < W - 1e-12 else 0
    if box == 0 or S2lo < W - 1e-12:
        return 5 if S2lo < W - 1e-12 else 0
    wmax = 0.0
    for k in range(10):
        wmax = max(wmax, hi[k] - lo[k])
    if wmax > WMAX:
        return 0
    cnt[0] += 1
    ys3, ww3 = lnodes(x1, v3, w3, a3, B3, 0.5)
    clo = np.empty(10)
    for k in range(10):
        clo[k] = math.cos(lo[k])
    Glo = gram_cos(clo)
    corner = psd(Glo)
    dom = False
    th = lo.copy()
    S2 = S2lo
    if (not corner) and box == 2:
        Gd, ok = dominate(Glo)
        if ok:
            corner = True; dom = True; Glo = Gd
            S2 = 0.0
            for k in range(10):
                th[k] = math.acos(min(1.0, Gd[PAIRS[k, 0], PAIRS[k, 1]]))
                S2 += lens_d(th[k], x1, ys4, ww4)
    trilo = np.zeros(10)
    S3 = 0.0
    if corner:
        for t in range(10):
            if th[TRIP[t, 0]] < 2 * x1 and th[TRIP[t, 1]] < 2 * x1 and th[TRIP[t, 2]] < 2 * x1:
                v = triple_d(sub(Glo, TRI[t]), ys3, ww3); cnt[1] += 1
                trilo[t] = v; S3 += v
    else:
        ys30, ww30 = lnodes(x0, v3, w3, a3, B3, 0.5)
        chi = np.empty(10)
        for k in range(10):
            chi[k] = math.cos(hi[k])
        Ghi = gram_cos(chi)
        for t in range(10):
            if not (lo[TRIP[t, 0]] < 2 * x1 and lo[TRIP[t, 1]] < 2 * x1 and lo[TRIP[t, 2]] < 2 * x1):
                continue
            if hi[TRIP[t, 0]] < 2 * x0 and hi[TRIP[t, 1]] < 2 * x0 and hi[TRIP[t, 2]] < 2 * x0:
                Mh = sub(Ghi, TRI[t])
                if psd(Mh):
                    S3 += triple_d(Mh, ys30, ww30); cnt[1] += 1
            Ml = sub(Glo, TRI[t])
            if psd(Ml):
                trilo[t] = triple_d(Ml, ys3, ww3); cnt[1] += 1
            else:
                m = 1e9
                for e in range(3):
                    m = min(m, lens_d(lo[TRIP[t, e]], x1, ys4, ww4))
                trilo[t] = m
    if S2 - S3 >= W:
        return 0
    qb = np.empty(5); tot = 0.0
    for q in range(5):
        m = 1e9
        for e in range(4):
            m = min(m, trilo[QT[q, e]])
        qb[q] = m; tot += m
    code = 7
    if corner:
        code = 8 if dom else 6
    if S2 - S3 + tot < W:
        return code
    if quad == 1:
        return 0
    ys30b, ww30b = lnodes(x1, v3, w3, a3, B3, 0.5)
    S4 = 0.0
    for q in range(5):
        if qb[q] == 0.0:
            continue
        M = sub(Glo, QD[q])
        if psd(M):
            S4 += quad_d(M, ys4, ww4, ys30b, ww30b, gx, gw); cnt[2] += 1
        else:
            S4 += qb[q]
    if S2 - S3 + S4 < W:
        cnt[3] += 1
        return code
    return 0


@njit(cache=True)
def test_all(lo, hi, WQ, x0g, dxg, nd, box, quad, sharp, cnt):
    """cheapest first (the ORDER changes leaf labels and cost, never the tree): CLOSE / GAUGE / NOTC, B2,
    NOCONV, NONPSD, then the swappable box test."""
    c = geom_tests(lo, hi, sharp)
    if c:
        return c
    c = box_tests(lo, hi, WQ, x0g, dxg, nd, -1, quad, cnt)
    if c:
        return c
    c = geom_heavy(lo, hi, sharp)
    if c:
        return c
    return box_tests(lo, hi, WQ, x0g, dxg, nd, box, quad, cnt)


@njit(cache=True)
def bench(L, H, WQ, x0g, dxg, nd, box, quad, sharp):
    cnt = np.zeros(4, dtype=np.int64); s = 0
    for i in range(L.shape[0]):
        s += test_all(L[i], H[i], WQ, x0g, dxg, nd, box, quad, sharp, cnt)
    return s


@njit(cache=True)
def split_dim(lo, hi):
    kb = 0; wb = -1.0
    for t in range(11):
        wdt = (hi[t] - lo[t]) * (XW if t == 10 else 1.0)
        if wdt > wb:
            wb = wdt; kb = t
    return kb


NQ = 14   # accumulated quantities per probe


@njit(cache=True)
def knuth(lo0, hi0, WQ, x0g, dxg, nd, box, quad, sharp, maxdepth, nprobe, seed, S1, S2q, MX, HIT, depth_hist, samp, nsamp):
    """Knuth estimator; per probe the vector of 2^depth-weighted quantities
    [nodes, leaves by code 1..9 (9 entries), attempts, triples, quads, needq] is accumulated into sums S1,
    sums of squares S2q, max MX; HIT counts probes with a nonzero entry.  samp stores up to nsamp
    (lo, hi) of B234-attempted boxes for timing."""
    np.random.seed(seed)
    cnt = np.zeros(4, dtype=np.int64)
    ns = 0
    for pr in range(nprobe):
        lo = lo0.copy(); hi = hi0.copy(); d = 0
        acc = np.zeros(NQ)
        while True:
            wt = 2.0 ** d
            acc[0] += wt
            c0 = cnt.copy()
            c = test_all(lo, hi, WQ, x0g, dxg, nd, box, quad, sharp, cnt)
            if cnt[0] > c0[0]:
                acc[10] += wt
                if ns < nsamp:
                    samp[ns, 0, :] = lo; samp[ns, 1, :] = hi; ns += 1
            acc[11] += wt * (cnt[1] - c0[1]); acc[12] += wt * (cnt[2] - c0[2]); acc[13] += wt * (cnt[3] - c0[3])
            if c > 0 or d >= maxdepth:
                if c > 0:
                    acc[c] += wt
                depth_hist[d, c] += 1
                break
            kb = split_dim(lo, hi)
            mid = 0.5 * (lo[kb] + hi[kb])
            if np.random.random() < 0.5:
                hi[kb] = mid
            else:
                lo[kb] = mid
            d += 1
        for q in range(NQ):
            S1[q] += acc[q]; S2q[q] += acc[q] * acc[q]
            if acc[q] > MX[q]:
                MX[q] = acc[q]
            if acc[q] > 0:
                HIT[q] += 1
    return ns


@njit(cache=True)
def walk(lo0, hi0, WQ, x0g, dxg, nd, box, quad, sharp, maxdepth, prefix, nbits, out):
    """exact DFS over the subtree reached from the root by the prefix bits (bit 1 = upper half).
    out[0] nodes, out[1..9] leaves by code, out[10] undischarged at maxdepth, out[11] max depth,
    out[12] attempts, out[13] triples, out[14] quads."""
    lo = lo0.copy(); hi = hi0.copy()
    cnt0 = np.zeros(4, dtype=np.int64)
    for b in range(nbits):
        c = test_all(lo, hi, WQ, x0g, dxg, nd, box, quad, sharp, cnt0)
        if c:
            # an ancestor of this shard is a leaf: counted once, by the shard whose remaining bits are all 0
            if (prefix >> b) == 0:
                out[c] += 1; out[0] += 1
            out[11] = -b - 1
            return
        kb = split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        if (prefix >> b) & 1:
            lo[kb] = mid
        else:
            hi[kb] = mid
    cnt = np.zeros(4, dtype=np.int64)
    stk_lo = np.empty((maxdepth + 2, 11)); stk_hi = np.empty((maxdepth + 2, 11)); stk_d = np.empty(maxdepth + 2, dtype=np.int64)
    sp = 0
    stk_lo[0] = lo; stk_hi[0] = hi; stk_d[0] = nbits; sp = 1
    while sp > 0:
        sp -= 1
        lo = stk_lo[sp].copy(); hi = stk_hi[sp].copy(); d = stk_d[sp]
        out[0] += 1
        if d > out[11]:
            out[11] = d
        c = test_all(lo, hi, WQ, x0g, dxg, nd, box, quad, sharp, cnt)
        if c > 0:
            out[c] += 1
            continue
        if d >= maxdepth:
            out[10] += 1
            continue
        kb = split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_hi[sp, kb] = mid; stk_d[sp] = d + 1; sp += 1
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_lo[sp, kb] = mid; stk_d[sp] = d + 1; sp += 1
    out[12] += cnt[0]; out[13] += cnt[1]; out[14] += cnt[2]


@njit(cache=True)
def frontier(lo0, hi0, WQ, x0g, dxg, nd, box, quad, sharp, K, FL, FH, above):
    """exact DFS to depth K: leaves above K counted by code in above[1..9], nodes above K in above[0];
    the undischarged boxes AT depth K are stored in FL/FH (returns their number; -1 if the cap overflowed)."""
    cnt = np.zeros(4, dtype=np.int64)
    stk_lo = np.empty((K + 2, 11)); stk_hi = np.empty((K + 2, 11)); stk_d = np.empty(K + 2, dtype=np.int64)
    stk_lo[0] = lo0; stk_hi[0] = hi0; stk_d[0] = 0; sp = 1; nf = 0
    while sp > 0:
        sp -= 1
        lo = stk_lo[sp].copy(); hi = stk_hi[sp].copy(); d = stk_d[sp]
        if d == K:
            if nf >= FL.shape[0]:
                return -1
            FL[nf] = lo; FH[nf] = hi; nf += 1
            continue
        above[0] += 1
        c = test_all(lo, hi, WQ, x0g, dxg, nd, box, quad, sharp, cnt)
        if c > 0:
            above[c] += 1
            continue
        kb = split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_hi[sp, kb] = mid; stk_d[sp] = d + 1; sp += 1
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_lo[sp, kb] = mid; stk_d[sp] = d + 1; sp += 1
    above[10] += cnt[0]; above[11] += cnt[1]; above[12] += cnt[2]
    return nf


@njit(cache=True)
def stage2(FL, FH, idx, WQ, x0g, dxg, nd, box, quad, sharp, maxdepth, P, seed, M1, M2, MX, samp, nsamp):
    """P Knuth probes from each frontier box FL[idx[j]]; per box the mean (M1) and mean square (M2) of each
    of the NQ weighted quantities (weights 2^(depth below the frontier box)) and the max (MX)."""
    np.random.seed(seed)
    cnt = np.zeros(4, dtype=np.int64); ns = 0
    for jj in range(idx.shape[0]):
        j = idx[jj]
        for pr in range(P):
            lo = FL[j].copy(); hi = FH[j].copy(); d = 0
            acc = np.zeros(NQ)
            while True:
                wt = 2.0 ** d
                acc[0] += wt
                c0 = cnt.copy()
                c = test_all(lo, hi, WQ, x0g, dxg, nd, box, quad, sharp, cnt)
                if cnt[0] > c0[0]:
                    acc[10] += wt
                    if ns < nsamp:
                        samp[ns, 0, :] = lo; samp[ns, 1, :] = hi; ns += 1
                acc[11] += wt * (cnt[1] - c0[1]); acc[12] += wt * (cnt[2] - c0[2]); acc[13] += wt * (cnt[3] - c0[3])
                if c > 0 or d >= maxdepth:
                    if c > 0:
                        acc[c] += wt
                    else:
                        acc[9] += 0.0
                    break
                kb = split_dim(lo, hi)
                mid = 0.5 * (lo[kb] + hi[kb])
                if np.random.random() < 0.5:
                    hi[kb] = mid
                else:
                    lo[kb] = mid
                d += 1
                if d >= maxdepth:
                    MX[jj, 0] = -1.0          # flags a probe that hit MAXDEPTH
            for q in range(NQ):
                M1[jj, q] += acc[q] / P; M2[jj, q] += acc[q] * acc[q] / P
                if acc[q] > MX[jj, q + 1]:
                    MX[jj, q + 1] = acc[q]
    return ns


# ------------------------------------------------------------------------------------ driver helpers
def wq_table(d, X0, X1, bits=XGRID_BITS):
    cp = CL.Caps(d)
    G3 = np.full((3, 3), .75); np.fill_diagonal(G3, 1); G4 = np.full((4, 4), .75); np.fill_diagonal(G4, 1)
    n = 2 ** bits
    xs = X0 + (X1 - X0) * np.arange(n + 1) / n
    W = np.array([6 * cp.pair(GAM, x) - 4 * cp.triple(G3, x) + cp.quad(G4, x) for x in xs])
    return W, X0, (X1 - X0) / n


def canon(ang):
    """relabel a code (ten angles, radians) into the full gauge."""
    A = np.zeros((5, 5))
    for k, (i, j) in enumerate(PAIRS):
        A[i, j] = A[j, i] = ang[k]
    np.fill_diagonal(A, np.inf)
    a, b = np.unravel_index(np.argmin(A), A.shape)
    rest = [k for k in range(5) if k not in (a, b)]
    ma = min(A[a, k] for k in rest); mb = min(A[b, k] for k in rest)
    one, two = (a, b) if ma <= mb else (b, a)
    rest.sort(key=lambda k: A[one, k])
    perm = [one, two] + rest
    return np.array([A[perm[i], perm[j]] for i, j in PAIRS])


TIGHT = [GAM, GAM, math.pi, math.radians(72.0), GAM, math.pi - GAM, GAM, math.pi - GAM, GAM, math.radians(108.0)]


def gates(d, box, quad, sharp, nd, log):
    """ORIENTATION GATE (rule 19) at x = 55 on this run's own tables and tests: the tight family (true margin
    ~ +0.010 at d = 5) must be discharged by the box test and NOT by B2; against a FALSE reference lowered by
    0.02 it must not be discharged at all; the great-circle pentagon at 36.6 deg must be B2-discharged."""
    x = math.radians(55.0)
    W, x0g, dxg = wq_table(d, x - 1e-3, x + 1e-3, 2)
    a = np.r_[canon(np.array(TIGHT)), x]
    lo = a - 1e-9; hi = a + 1e-9
    hi[:10] = np.minimum(hi[:10], math.pi)
    cnt = np.zeros(4, dtype=np.int64)
    c_geo = max(geom_tests(lo, hi, sharp), geom_heavy(lo, hi, sharp))
    c_true = box_tests(lo, hi, W, x0g, dxg, nd, box if box else 1, quad, cnt)
    c_false = box_tests(lo, hi, W - 0.02, x0g, dxg, nd, box if box else 1, quad, cnt)
    xp = math.radians(36.6)
    Wp, xpg, dxp = wq_table(d, xp - 1e-3, xp + 1e-3, 2)
    pent = np.radians([72.0, 144.0, 144.0, 72.0, 72.0, 144.0, 144.0, 72.0, 144.0, 72.0])
    ap = np.r_[canon(pent), xp]
    c_pent = box_tests(ap - 1e-9, ap + 1e-9, Wp, xpg, dxp, nd, 0, quad, cnt)
    log("# ORIENTATION GATE: tight family @55: geometry code %d (must be 0), box code %d (must be 6/7/8, not 5), vs FALSE reference "
        "W_Q4 - 0.02: code %d (must be 0; the plant moved the reference by -0.02); pentagon @36.6: code %d (must be 5)"
        % (c_geo, c_true, c_false, c_pent))
    ok = c_geo == 0 and c_true in (6, 7, 8) and c_false == 0 and c_pent == 5
    if not ok:
        log("GATE FAIL"); sys.exit(3)


NAMES = {1: "CLOSE", 2: "NOTC", 3: "NOCONV", 4: "NONPSD", 5: "B2", 6: "B234-CORNER", 7: "B234-MIXED", 8: "B234-DOM", 9: "GAUGE"}


def main():
    mode = sys.argv[1]
    d = int(sys.argv[2]); X0 = math.radians(float(sys.argv[3])); X1 = math.radians(float(sys.argv[4]))
    box = int(sys.argv[5]); quad = int(sys.argv[6])
    sharp = int(os.environ.get("R1M5B_SHARP", "1"))
    log = lambda s: print(s, flush=True)
    log("# generator chain/r1m5b_eng.py   CONTENT-HASH %s   (sha256[:16] over %s)" % (content_hash(), " + ".join(_HASHED)))
    log("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); grade [measured] FLOAT; a price / shard measurement, NOT a bound")
    log("# TESTED INEQUALITY, IN WORDS: a box is discharged by the box test when its bound on W_E (B2: sum of ten lenses at theta_lo, x_hi; "
        "B234: S_2 - S_3 + S_4 at a PSD corner / dominating target / mixed corners) is BELOW W_{Q_4}(x_lo)")
    nd = Nodes(d).pack()
    maxdepth = 100
    if mode == "knuth":
        nprobe = int(float(sys.argv[7])); seed = int(sys.argv[8])
        if len(sys.argv) > 9:
            maxdepth = int(sys.argv[9])
    elif mode in ("frontier", "stage2"):
        pass
    else:
        pbits = int(sys.argv[7]); shard = int(sys.argv[8])
        if len(sys.argv) > 9:
            maxdepth = int(sys.argv[9])
    log("# HELD (rule 19): mode %s, d=%d, x in [%.4f, %.4f] deg, angles in [gamma, pi]^10, FULL GAUGE, BOX=%d (0 none, 1 NODOM, 2 DOM), "
        "QUAD=%d (0 exact when needed, 1 least-triple only), SHARP NONPSD=%d, WMAX=%.1f deg, XW=%g, MAXDEPTH=%d, lift NR=%d, quad NGL=%d NSEG=%d, "
        "W_Q4 grid 2^%d per slab"
        % (mode, d, math.degrees(X0), math.degrees(X1), box, quad, sharp, math.degrees(WMAX), XW, maxdepth, NR, NGL, NSEG, XGRID_BITS))
    gates(d, box, quad, sharp, nd, log)
    WQ, x0g, dxg = wq_table(d, X0, X1)
    lo0 = np.r_[np.full(10, GAM), X0]; hi0 = np.r_[np.full(10, math.pi), X1]
    if mode == "frontier":
        # frontier D X0 X1 BOX QUAD K OUT.npz
        K = int(sys.argv[7]); outp = sys.argv[8]
        cap = 4_000_000
        FL = np.empty((cap, 11)); FH = np.empty((cap, 11)); above = np.zeros(13)
        t0 = time.time()
        nf = frontier(lo0, hi0, WQ, x0g, dxg, nd, box, quad, sharp, K, FL, FH, above)
        sys.stderr.write("elapsed %.1f s\n" % (time.time() - t0))
        if nf < 0:
            log("FRONTIER OVERFLOW (cap %d) at K=%d" % (cap, K)); sys.exit(4)
        np.savez_compressed(outp, FL=FL[:nf], FH=FH[:nf], above=above, K=K, d=d, X0=X0, X1=X1, box=box, quad=quad, sharp=sharp, hash=content_hash())
        log("FRONTIER K=%d: %d undischarged boxes at depth K; above K: nodes %d, leaves %s; B234 attempts %d"
            % (K, nf, above[0], ", ".join("%s %d" % (NAMES[c], above[c]) for c in range(1, 10)), above[10]))
        log("# TERMINAL RECORD: frontier written to %s" % outp)
        return
    if mode == "walkf":
        # walkf D X0 X1 BOX QUAD FRONTIER.npz i0 i1 ... : EXACT subtree walks of chosen frontier boxes
        fz = np.load(sys.argv[7])
        assert str(fz["hash"]) == content_hash()
        for i in [int(a) for a in sys.argv[8:]]:
            out = np.zeros(15)
            lo = fz["FL"][i].copy(); hi = fz["FH"][i].copy()
            walk(lo, hi, WQ, x0g, dxg, nd, box, quad, sharp, maxdepth, 0, 0, out)
            log("WALK frontier box %d: nodes %d; B234 leaves %d; attempts %d; undischarged at MAXDEPTH %d; max depth %d"
                % (i, out[0], out[6] + out[7] + out[8], out[12], out[10], out[11]))
        log("# TERMINAL RECORD: walkf complete")
        return
    if mode == "stage2":
        # stage2 D X0 X1 BOX QUAD FRONTIER.npz P SEED WORKER NWORKERS OUT.npz
        fz = np.load(sys.argv[7]); P = int(sys.argv[8]); seed = int(sys.argv[9]); wk = int(sys.argv[10]); nw = int(sys.argv[11]); outp = sys.argv[12]
        assert int(fz["d"]) == d and int(fz["box"]) == box and int(fz["quad"]) == quad and int(fz["sharp"]) == sharp
        assert str(fz["hash"]) == content_hash(), "frontier built by a different engine version"
        FL = fz["FL"]; FH = fz["FH"]
        idx = np.arange(wk, FL.shape[0], nw).astype(np.int64)
        M1 = np.zeros((idx.shape[0], NQ)); M2 = np.zeros((idx.shape[0], NQ)); MX = np.zeros((idx.shape[0], NQ + 1))
        samp = np.zeros((500, 2, 11))
        t0 = time.time()
        ns = stage2(FL, FH, idx, WQ, x0g, dxg, nd, box, quad, sharp, maxdepth, P, seed, M1, M2, MX, samp, 500)
        el = time.time() - t0
        # unit costs on this worker's sampled boxes (timings are environment data; stored in the npz only as
        # the price input, and echoed to .err)
        tbox = float("nan")
        if ns:
            bench(samp[:1, 0], samp[:1, 1], WQ, x0g, dxg, nd, box, quad, sharp)
            tb = time.time(); bench(samp[:ns, 0].copy(), samp[:ns, 1].copy(), WQ, x0g, dxg, nd, box, quad, sharp); tb1 = time.time() - tb
            tb = time.time(); bench(samp[:ns, 0].copy(), samp[:ns, 1].copy(), WQ, x0g, dxg, nd, 0, quad, sharp); tbox = (tb1 - (time.time() - tb)) / ns
        L = FL[idx[: min(4000, idx.shape[0])]]; H = FH[idx[: min(4000, idx.shape[0])]]
        bench(L[:1], H[:1], WQ, x0g, dxg, nd, 0, quad, sharp)
        tg = time.time(); bench(L.copy(), H.copy(), WQ, x0g, dxg, nd, 0, quad, sharp); tgeo = (time.time() - tg) / max(1, L.shape[0])
        sys.stderr.write("elapsed %.1f s; boxes %d x %d probes; unit costs: B234 attempt %.3e s (%d samples), node %.3e s\n"
                         % (el, idx.shape[0], P, tbox, ns, tgeo))
        np.savez_compressed(outp, idx=idx, M1=M1, M2=M2, MX=MX, P=P, tbox=tbox, tgeo=tgeo, nsamp=ns, hash=content_hash(), fhash=str(fz["hash"]))
        hitmax = int(np.sum(MX[:, 0] < 0))
        log("STAGE2 worker %d/%d: %d frontier boxes x %d probes; frontier boxes with a probe at MAXDEPTH: %d; sums: nodes %.4e, attempts %.4e, "
            "B234 leaves %.4e" % (wk, nw, idx.shape[0], P, hitmax, M1[:, 0].sum(), M1[:, 10].sum(), M1[:, 6:9].sum()))
        log("# TERMINAL RECORD: stage2 written to %s" % outp)
        return
    if mode == "knuth":
        S1 = np.zeros(NQ); S2q = np.zeros(NQ); MX = np.zeros(NQ); HIT = np.zeros(NQ, dtype=np.int64)
        dh = np.zeros((maxdepth + 1, 10), dtype=np.int64)
        samp = np.zeros((2000, 2, 11))
        t0 = time.time()
        ns = knuth(lo0, hi0, WQ, x0g, dxg, nd, box, quad, sharp, maxdepth, nprobe, seed, S1, S2q, MX, HIT, dh, samp, 2000)
        el = time.time() - t0
        mean = S1 / nprobe; se = np.sqrt(np.maximum(S2q / nprobe - mean ** 2, 0) / nprobe)
        labels = ["tree nodes"] + ["leaves %s" % NAMES[c] for c in range(1, 10)] + ["B234 attempts", "triple evaluations", "quadruple evaluations", "needed-quad discharges"]
        log("probes %d, seed %d; terminal codes: %s; undischarged at MAXDEPTH: %d"
            % (nprobe, seed, ", ".join("%s %d" % (NAMES[c], dh[:, c].sum()) for c in range(1, 10)), dh[:, 0].sum()))
        log("# Knuth estimates: mean of 2^depth-weighted per-probe quantity, s.e., max single-probe value, probes with a nonzero value")
        for q in range(NQ):
            log("  %-24s %.4e +- %.2e   max %.2e   nonzero %d" % (labels[q], mean[q], se[q], MX[q], HIT[q]))
        dmax = int(np.max(np.nonzero(dh.sum(1))[0]))
        log("  terminal depth max %d; depth histogram of B234 discharges (depth:count) %s"
            % (dmax, " ".join("%d:%d" % (k, dh[k, 6] + dh[k, 7] + dh[k, 8]) for k in range(maxdepth + 1) if dh[k, 6] + dh[k, 7] + dh[k, 8])))
        # unit costs on sampled boxes (timings go to stderr, rule 5)
        nb = min(ns, 2000)
        if nb:
            bench(samp[:1, 0], samp[:1, 1], WQ, x0g, dxg, nd, box, quad, sharp)
            tb = time.time(); bench(samp[:nb, 0].copy(), samp[:nb, 1].copy(), WQ, x0g, dxg, nd, box, quad, sharp)
            tb1 = time.time() - tb
            tb = time.time(); bench(samp[:nb, 0].copy(), samp[:nb, 1].copy(), WQ, x0g, dxg, nd, 0, quad, sharp)
            tbox = (tb1 - (time.time() - tb)) / nb
        else:
            tbox = float("nan")
        rng = np.random.default_rng(seed)
        L = np.empty((4000, 11)); H = np.empty((4000, 11))
        for i in range(4000):
            l = lo0.copy(); h = hi0.copy()
            for dd in range(int(rng.integers(10, 30))):
                kb = split_dim(l, h); mid = 0.5 * (l[kb] + h[kb])
                if rng.random() < 0.5:
                    h[kb] = mid
                else:
                    l[kb] = mid
            L[i] = l; H[i] = h
        bench(L[:2], H[:2], WQ, x0g, dxg, nd, 0, quad, sharp)
        tg = time.time(); bench(L, H, WQ, x0g, dxg, nd, 0, quad, sharp)
        tgeo = (time.time() - tg) / 4000
        sys.stderr.write("elapsed %.1f s for %d probes; unit cost: B234 attempt (its evaluations, net of the node's other tests) %.3e s over %d sampled boxes, "
                         "geometry+B2 node %.3e s\n" % (el, nprobe, tbox, nb, tgeo))
        log("# UNIT COSTS (this machine, this load; also in .err): B234 attempt %.3e s (mean over %d sampled attempted boxes), "
            "geometry+B2 node %.3e s" % (tbox, nb, tgeo))
        core_s = mean[0] * tgeo + mean[10] * tbox
        log("# ESTIMATED CORE-HOURS for this slab at this grade: %.3e  (nodes x node cost + attempts x attempt cost)" % (core_s / 3600))
    else:
        out = np.zeros(15)
        t0 = time.time()
        walk(lo0, hi0, WQ, x0g, dxg, nd, box, quad, sharp, maxdepth, shard, pbits, out)
        el = time.time() - t0
        sys.stderr.write("elapsed %.1f s\n" % el)
        log("SHARD %d of 2^%d: nodes %d; leaves %s; UNDISCHARGED at MAXDEPTH %d; max depth %d; attempts %d, triples %d, quads %d"
            % (shard, pbits, out[0], ", ".join("%s %d" % (NAMES[c], out[c]) for c in range(1, 10)), out[10], out[11], out[12], out[13], out[14]))
        log("# TERMINAL RECORD: shard %d complete" % shard)


if __name__ == "__main__":
    main()
