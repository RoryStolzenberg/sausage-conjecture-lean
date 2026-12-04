#!/usr/bin/env python3
r"""r1m5b_caplib.py -- LANE R1M5B.  FLOAT evaluators of cap-INTERSECTION measures on S^{d-1} at general
angles (pair, triple, quadruple), for the cluster PRICING pilot.  [measured]; never a proof step.

STATUS: LIVE -- kernel of chain/r1m5b_cluster.py (registry shard
chain/registry.d/r1-m5-tree-lemma-cert-and-cluster-pilot--r1m5b.md).

S^2 KERNEL.  s2_inter(C, cr, k): area of the intersection of k caps {v : <v, C_i> >= cr_i} on S^2,
every radius < 90 deg (cr_i > 0), by Gauss-Bonnet: the intersection of convex caps is convex, so
    area = 2 pi - sum_arcs (central angle) cos(rho_i) - sum_vertices ext,
the arcs being the parts of each circle inside every other cap (interval intersection on the circle)
and the exterior angle at a vertex on circles i, j equal to the angle c_i V c_j,
cos = (cos theta_ij - cos rho_i cos rho_j) / (sin rho_i sin rho_j).  No arc anywhere => empty.

LIFTS (the subspace-projection identity).  A code of rank <= r in an r-space V; u uniform on S^{d-1},
u = R p + sqrt(1-R^2) w, p uniform on S^{r-1}(V), s = R^2 ~ Beta(r/2, (d-r)/2);  <u, eta> = R <p, eta>.
So a measure of radius-x caps on S^{d-1} is E_s[ its S^{r-1} value at radius arccos(cos x / sqrt s) ].
Gauss-Jacobi in s on [cos^2 x, 1] (weight (1-s)^((d-r-2)/2), the s^(r/2-1) factor in the integrand).
  pair:      r = 4 (S^3 lens closed form: projection of S^3 to a 2-plane is uniform on the disk)
  triple:    r = 3 (S^2 kernel directly)
  quadruple: r = 4; S^3 sliced in polar coordinates about the CIRCUMCENTRE n (equal inner product
             cos phi with all four centres): p = cos t n + sin t v, v in S^2, measure
             sin^2 t dt dA(v) / (2 pi^2); every slice cap has the SAME threshold
             tau(t) = (cos y - cos t cos phi) / (sin t sin phi); tau >= 0: S^2 kernel; tau < 0: the
             complement of the union of the antipodal caps (radius < 90), by inclusion-exclusion.
             Nonempty t-range (max(0, phi - y), phi + y), whole slice below y - phi; split at tau = 0.
Accuracy is measured (drift at 2x nodes, MC, and the certified T, Qd at Q_3, Q_4), not bounded.
"""
import math
import numpy as np
from numba import njit
from scipy.special import roots_jacobi, roots_legendre, beta as Beta

GAM = math.acos(0.75)
TWO_PI = 2.0 * math.pi


# ------------------------------------------------------------------------------------------ S^2 kernel
@njit(cache=True)
def _frame(c):
    a0 = 1.0; a1 = 0.0; a2 = 0.0
    if abs(c[0]) > 0.6:
        a0 = 0.0; a1 = 1.0
    # e1 = normalise(a - <a,c> c)
    d = a0 * c[0] + a1 * c[1] + a2 * c[2]
    e1 = np.empty(3); e1[0] = a0 - d * c[0]; e1[1] = a1 - d * c[1]; e1[2] = a2 - d * c[2]
    n = math.sqrt(e1[0] ** 2 + e1[1] ** 2 + e1[2] ** 2)
    e1 /= n
    e2 = np.empty(3)
    e2[0] = c[1] * e1[2] - c[2] * e1[1]
    e2[1] = c[2] * e1[0] - c[0] * e1[2]
    e2[2] = c[0] * e1[1] - c[1] * e1[0]
    return e1, e2


@njit(cache=True)
def s2_inter(C, cr, k):
    """area (steradians) of the intersection of k caps on S^2; C (k,3) unit rows, cr cosines of radii (> 0)."""
    sr = np.empty(k)
    for i in range(k):
        sr[i] = math.sqrt(max(0.0, 1.0 - cr[i] * cr[i]))
    curv = 0.0; ext2 = 0.0; narcs = 0
    S = np.empty(8); Lg = np.empty(8); J0 = np.empty(8, dtype=np.int64); J1 = np.empty(8, dtype=np.int64)
    S2 = np.empty(8); L2 = np.empty(8); K0 = np.empty(8, dtype=np.int64); K1 = np.empty(8, dtype=np.int64)
    for i in range(k):
        e1, e2 = _frame(C[i])
        full = True; nA = 0; dead = False
        for j in range(k):
            if j == i:
                continue
            cij = C[i, 0] * C[j, 0] + C[i, 1] * C[j, 1] + C[i, 2] * C[j, 2]
            a = e1[0] * C[j, 0] + e1[1] * C[j, 1] + e1[2] * C[j, 2]
            b = e2[0] * C[j, 0] + e2[1] * C[j, 1] + e2[2] * C[j, 2]
            r = math.sqrt(a * a + b * b)
            num = cr[j] - cr[i] * cij
            if r * sr[i] < 1e-15:
                if num <= 0.0:
                    continue          # whole circle inside cap j
                dead = True; break
            kap = num / (sr[i] * r)
            if kap <= -1.0:
                continue
            if kap >= 1.0:
                dead = True; break
            bet = math.acos(kap)
            ph = math.atan2(b, a)
            sj = ph - bet
            sj = sj - TWO_PI * math.floor(sj / TWO_PI)
            lj = 2.0 * bet
            if full:
                full = False
                nA = 1; S[0] = sj; Lg[0] = lj; J0[0] = j; J1[0] = j
                continue
            nB = 0
            for q in range(nA):
                s0 = S[q]; l0 = Lg[q]
                rr = sj - s0
                rr = rr - TWO_PI * math.floor(rr / TWO_PI)
                if rr < l0:
                    e = rr + lj
                    if e < l0:
                        S2[nB] = s0 + rr; L2[nB] = lj; K0[nB] = j; K1[nB] = j
                    else:
                        S2[nB] = s0 + rr; L2[nB] = l0 - rr; K0[nB] = j; K1[nB] = J1[q]
                    nB += 1
                if rr + lj > TWO_PI:
                    e = rr + lj - TWO_PI
                    if e < l0:
                        S2[nB] = s0; L2[nB] = e; K0[nB] = J0[q]; K1[nB] = j
                    else:
                        S2[nB] = s0; L2[nB] = l0; K0[nB] = J0[q]; K1[nB] = J1[q]
                    nB += 1
            nA = nB
            for q in range(nB):
                S[q] = S2[q]; Lg[q] = L2[q]; J0[q] = K0[q]; J1[q] = K1[q]
            if nA == 0:
                dead = True; break
        if dead:
            continue
        if full:
            curv += TWO_PI * cr[i]; narcs += 1
            continue
        for q in range(nA):
            if Lg[q] <= 0.0:
                continue
            narcs += 1
            curv += Lg[q] * cr[i]
            for jj in (J0[q], J1[q]):
                cij = C[i, 0] * C[jj, 0] + C[i, 1] * C[jj, 1] + C[i, 2] * C[jj, 2]
                cv = (cij - cr[i] * cr[jj]) / (sr[i] * sr[jj])
                cv = min(1.0, max(-1.0, cv))
                ext2 += math.acos(cv)
    if narcs == 0:
        return 0.0
    return max(0.0, TWO_PI - curv - 0.5 * ext2)


@njit(cache=True)
def s2_union(C, cr, k):
    """area of the union of k <= 4 caps (radii < 90 deg) by inclusion-exclusion of s2_inter."""
    tot = 0.0
    Cs = np.empty((4, 3)); cs = np.empty(4)
    for mask in range(1, 1 << k):
        m = 0
        for i in range(k):
            if mask >> i & 1:
                Cs[m] = C[i]; cs[m] = cr[i]; m += 1
        v = s2_inter(Cs[:m], cs[:m], m)
        tot += v if (m % 2 == 1) else -v
    return tot


# ------------------------------------------------------------------------------------------ S^3 pieces
@njit(cache=True)
def lens3(theta, y):
    """normalised S^3 measure of the lens of two radius-y caps at centre angle theta (exact)."""
    c = math.cos(y); g = 0.5 * theta
    if c >= math.cos(g):
        return 0.0
    xP = c / math.cos(g); t = -xP * math.sin(g) + math.sin(y)
    xB = xP + t * math.sin(g); yB = t * math.cos(g)
    return (math.atan2(yB, xB) - xP * yB) / math.pi


@njit(cache=True)
def quad3(U, cphi, y, gx, gw, nseg):
    """normalised S^3 measure of the intersection of 4 radius-y caps whose centres are at angle phi
    (cos phi = cphi) from the pole n; U (4,3) = unit directions of the centres' components orthogonal to n."""
    sphi = math.sqrt(max(0.0, 1.0 - cphi * cphi))
    phi = math.acos(cphi)
    if y <= 0.0:
        return 0.0
    t0 = max(0.0, phi - y); t1 = min(math.pi, phi + y)
    if t1 <= t0:
        return 0.0
    tot = 0.0
    tw = y - phi                       # whole slice for t < tw
    if tw > 0.0:
        tot += 4.0 * math.pi * 0.5 * (tw - math.sin(tw) * math.cos(tw))
        t0 = max(t0, tw)
    cy = math.cos(y)
    # split at tau = 0: cos t = cy / cphi
    brk = np.empty(3); nb = 0
    brk[nb] = t0; nb += 1
    if cy < cphi:
        tz = math.acos(cy / cphi)
        if t0 < tz < t1:
            brk[nb] = tz; nb += 1
    brk[nb] = t1; nb += 1
    Cm = np.empty((4, 3)); cr = np.empty(4)
    for b in range(nb - 1):
        a0 = brk[b]; a1 = brk[b + 1]
        h = (a1 - a0) / nseg
        for sgi in range(nseg):
            lo = a0 + sgi * h
            for q in range(gx.shape[0]):
                t = lo + 0.5 * h * (gx[q] + 1.0)
                st = math.sin(t)
                if st < 1e-15:
                    continue
                tau = (cy - math.cos(t) * cphi) / (st * sphi)
                if tau >= 1.0:
                    A = 0.0
                elif tau <= -1.0:
                    A = 4.0 * math.pi
                elif tau >= 0.0:
                    for i in range(4):
                        cr[i] = tau
                    A = s2_inter(U, cr, 4)
                else:
                    for i in range(4):
                        Cm[i, 0] = -U[i, 0]; Cm[i, 1] = -U[i, 1]; Cm[i, 2] = -U[i, 2]; cr[i] = -tau
                    A = 4.0 * math.pi - s2_union(Cm, cr, 4)
                tot += 0.5 * h * gw[q] * st * st * A
    return tot / (2.0 * math.pi * math.pi)


# ------------------------------------------------------------------------------------------ lifts
class Lifts:
    """Gauss-Jacobi nodes for the rank-3 and rank-4 lifts at dimension d (d >= 5)."""

    def __init__(self, d, nr=32):
        self.d = d
        self.a3 = (d - 5) / 2.0; self.a4 = (d - 6) / 2.0
        self.v3, self.w3 = roots_jacobi(nr, self.a3, 0.0)
        self.v4, self.w4 = roots_jacobi(nr, self.a4, 0.0)
        self.B3 = Beta(1.5, (d - 3) / 2.0); self.B4 = Beta(2.0, (d - 4) / 2.0)

    def nodes(self, x, r):
        lo = math.cos(x) ** 2
        if r == 3:
            v, w, al, B, pw = self.v3, self.w3, self.a3, self.B3, 0.5
        else:
            v, w, al, B, pw = self.v4, self.w4, self.a4, self.B4, 1.0
        s = lo + (1 - lo) * (v + 1) / 2
        ww = w * ((1 - lo) / 2) ** (al + 1) * s ** pw / B
        ys = np.arccos(np.clip(math.cos(x) / np.sqrt(s), -1, 1))
        return ys, ww


def embed(G):
    """rows = unit vectors realising the PSD Gram G (eigen-embedding, dimension = size of G)."""
    w, V = np.linalg.eigh(G)
    X = V * np.sqrt(np.clip(w, 0, None))
    X = X / np.linalg.norm(X, axis=1)[:, None]
    return X


@njit(cache=True)
def _triple_d(X3, ys, ww):
    cr = np.empty(3); tot = 0.0
    for q in range(ys.shape[0]):
        c = math.cos(ys[q])
        for i in range(3):
            cr[i] = c
        tot += ww[q] * s2_inter(X3, cr, 3) / (4.0 * math.pi)
    return tot


@njit(cache=True)
def _quad_d(U, cphi, ys, ww, gx, gw, nseg):
    tot = 0.0
    for q in range(ys.shape[0]):
        tot += ww[q] * quad3(U, cphi, ys[q], gx, gw, nseg)
    return tot


@njit(cache=True)
def _quad_rank3_d(X, ys, ww):
    cr = np.empty(4); tot = 0.0
    for q in range(ys.shape[0]):
        c = math.cos(ys[q])
        for i in range(4):
            cr[i] = c
        tot += ww[q] * s2_inter(X, cr, 4) / (4.0 * math.pi)
    return tot


class Caps:
    """pair / triple / quadruple intersection measures of radius-x caps on S^{d-1}, from Gram blocks."""

    def __init__(self, d, nr=32, ngl=8, nseg=4):
        self.d = d; self.L = Lifts(d, nr)
        self.gx, self.gw = roots_legendre(ngl); self.nseg = nseg

    def pair(self, theta, x):
        if theta >= 2 * x:
            return 0.0
        ys, ww = self.L.nodes(x, 4)
        return float(sum(w * lens3(theta, y) for y, w in zip(ys, ww)))

    def triple(self, G3, x):
        X = embed(G3)
        ys, ww = self.L.nodes(x, 3)
        return float(_triple_d(np.ascontiguousarray(X), ys, ww))

    def quad(self, G4, x):
        w = np.linalg.eigvalsh(G4)
        if w[0] < 1e-9:                                   # rank 3: the S^2 lift with four caps
            X = embed(G4)
            w3, V = np.linalg.eigh(X.T @ X)
            X3 = X @ V[:, 1:]
            X3 = X3 / np.linalg.norm(X3, axis=1)[:, None]
            ys, ww = self.L.nodes(x, 3)
            return float(_quad_rank3_d(np.ascontiguousarray(X3), ys, ww))
        X = embed(G4)
        nvec = np.linalg.solve(X, np.ones(4))
        nvec /= np.linalg.norm(nvec)
        cphi = float(X[0] @ nvec)
        if cphi < 0:
            nvec = -nvec; cphi = -cphi
        P = X - np.outer(X @ nvec, nvec)
        # basis of n-perp
        B = np.linalg.svd(np.eye(4) - np.outer(nvec, nvec))[0][:, :3]
        U = P @ B
        U = U / np.linalg.norm(U, axis=1)[:, None]
        ys, ww = self.L.nodes(x, 4)
        return float(_quad_d(np.ascontiguousarray(U), cphi, ys, ww, self.gx, self.gw, self.nseg))

    def sigma(self, x):
        from scipy.special import betainc
        return 0.5 * betainc((self.d - 1) / 2, 0.5, math.sin(x) ** 2)

    def W_terms(self, G, x):
        """S_2, S_3, S_4 of a code with Gram G (k x k) at radius x; zero terms skipped exactly (a triple or
        quadruple is empty unless every pair in it is closer than 2x)."""
        k = G.shape[0]
        th = np.arccos(np.clip(G, -1, 1))
        S2 = 0.0; S3 = 0.0; S4 = 0.0
        for i in range(k):
            for j in range(i + 1, k):
                S2 += self.pair(th[i, j], x)
        import itertools
        for t in itertools.combinations(range(k), 3):
            if all(th[a, b] < 2 * x for a, b in itertools.combinations(t, 2)):
                S3 += self.triple(G[np.ix_(t, t)], x)
        for t in itertools.combinations(range(k), 4):
            if all(th[a, b] < 2 * x for a, b in itertools.combinations(t, 2)):
                S4 += self.quad(G[np.ix_(t, t)], x)
        return S2, S3, S4
