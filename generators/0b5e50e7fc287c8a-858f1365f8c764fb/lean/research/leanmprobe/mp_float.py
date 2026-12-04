#!/usr/bin/env python3
"""mp_float.py -- lane leanmprobe: FLOAT mirror of the point value M(F, 2) = Mnear d F 2 at a fixed k-code F.

STATUS: LIVE -- research tool of lane leanmprobe (2026-10-11); not certified, not an authority.

The object (Lean `Mnear`, Kernel.lean; paper eq:Mfun):
    M(F, 2) = K_d * int w_2(alpha_F(u)) domega(u) + (2 - K_d) theta(F) - 2
            = int_{alpha_F < pi/2} Phi_d(cos alpha_F(u)) domega(u),   Phi_d(s) = K_d min(s^-d, (1-s^2)^-d/2) - 2,
since w_2 = min(sec, csc, sqrt2)^d = min(sec, csc)^d below 90 deg and theta = omega{alpha_F >= 90 deg}.

Representation used by the probe (derivation in RESULT.md s1):
  * lem:R1-lift: with V = span F (dim k <= d), u -> (R, v), v uniform on S_V = S^{k-1}, R^2 ~ Beta(k/2, (d-k)/2)
    independent of v, and <u, e_i> = R <v, e_i>.  So M = E_v[ PhiT_d(max_i <v, e_i>) ] with the UNIVERSAL
    lifted kernel PhiT_d(s) = E_R[Phi_d(R s)] (PhiT = Phi when d = k).
  * Voronoi cell of e_i in S^{k-1}, sliced by t = <v, e_i> in [0, 1] (density c_k (1-t^2)^{(k-3)/2}):
    v = t e_i + sqrt(1-t^2) w, w in S^{k-2} of e_i-perp, and the cell condition <v,e_i> >= <v,e_j> reads
    <w, n_ij> <= mu(t) b_ij,  mu = t / sqrt(1-t^2),  b_ij = tan(gamma_ij / 2),  n_ij = (e_j - g_ij e_i)/sin gamma_ij.
    So M = sum_i int_0^1 wgt_d(t) S_i(t) dt,  wgt_d(t) = PhiT_d(t) c_k (1-t^2)^{(k-3)/2},
    S_i(t) = normalised measure of that region of S^{k-2}: an S^2 region cut by THREE caps when k = 4;
    an S^3 region cut by FOUR caps when k = 5 (sliced once more along n_i1: S^2 regions, three caps).
  * S_i is non-decreasing in t (every cap shrinks), which is what the monotone bracket uses.

The S^2 region area here is computed by LATITUDE INTEGRATION (arc-union per height, Gauss-Chebyshev panels between
the exact breakpoints): a different KIND from the Gauss-Bonnet formula of Cert/Union3.lean, so it is a ruler on it.
"""
import math
import numpy as np
from numba import njit

GAMMA0 = math.acos(0.75)


def kappa_ratio(d):
    """K_d = kappa_d / kappa_{d-1} (unit-ball volumes)."""
    kap = lambda n: math.pi ** (n / 2) / math.gamma(n / 2 + 1)
    return kap(d) / kap(d - 1)


def zk_gram(k, g=0.75):
    G = np.full((k, k), g)
    np.fill_diagonal(G, 1.0)
    return G


def frame_from_gram(G):
    """unit vectors (rows) in R^k with Gram G (Cholesky)."""
    L = np.linalg.cholesky(G)
    return L  # row i = e_i


# ----------------------------------------------------------------------------------------- S^2 region area
NQ = 40
_gx, _gw = np.polynomial.legendre.leggauss(NQ)
# nodes in theta in [0, pi]; z = mid + half cos(theta); integrand f(z(theta)) sin(theta) is smooth even where f has
# a square-root endpoint (an arc appearing), so Gauss-Legendre in theta converges fast
_th = 0.5 * math.pi * (_gx + 1)
_xc = np.stack([np.cos(_th), 0.5 * math.pi * _gw * np.sin(_th)])


@njit(cache=True)
def _arc_free(z, nz, rho, phn, c):
    """length of {phi : z nz_j + r rho_j cos(phi - phn_j) <= c_j for all j} at height z (r = sqrt(1-z^2))."""
    m = nz.shape[0]
    r = math.sqrt(max(0.0, 1.0 - z * z))
    starts = np.empty(m)
    ends = np.empty(m)
    nf = 0
    for j in range(m):
        if rho[j] * r < 1e-300:
            if z * nz[j] > c[j]:
                return 0.0
            continue
        kap = (c[j] - z * nz[j]) / (r * rho[j])
        if kap >= 1.0:
            continue
        if kap <= -1.0:
            return 0.0
        b = math.acos(kap)
        s = phn[j] - b
        s = s - 2 * math.pi * math.floor(s / (2 * math.pi))
        starts[nf] = s
        ends[nf] = s + 2 * b
        nf += 1
    if nf == 0:
        return 2 * math.pi
    # union of arcs [starts, ends] on the circle; unroll by duplicating shifted copies
    idx = np.argsort(starts[:nf])
    ss = starts[:nf][idx]
    ee = ends[:nf][idx]
    tot = 0.0
    cs = ss[0]
    ce = ee[0]
    for q in range(1, nf):
        if ss[q] <= ce:
            if ee[q] > ce:
                ce = ee[q]
        else:
            tot += ce - cs
            cs = ss[q]
            ce = ee[q]
    tot += ce - cs
    # wrap: an arc ending past 2pi may cover the start of the first arcs
    over = ce - 2 * math.pi  # only the last merged block can wrap
    if over > 0:
        # amount of [0, over] already counted by earlier blocks
        cov = 0.0
        cs2 = ss[0]
        ce2 = ee[0]
        blocks_s = np.empty(nf)
        blocks_e = np.empty(nf)
        nb = 0
        for q in range(1, nf):
            if ss[q] <= ce2:
                if ee[q] > ce2:
                    ce2 = ee[q]
            else:
                blocks_s[nb] = cs2
                blocks_e[nb] = ce2
                nb += 1
                cs2 = ss[q]
                ce2 = ee[q]
        # the final block is the wrapping one; overlap of [0, over] with the earlier blocks
        for q in range(nb):
            lo = blocks_s[q]
            hi = min(blocks_e[q], over)
            if hi > lo:
                cov += hi - lo
        tot -= cov
        if tot > 2 * math.pi:
            tot = 2 * math.pi
    return 2 * math.pi - tot


@njit(cache=True)
def s2_region(N, c, xc):
    """normalised area of {w in S^2 : <w, N_j> <= c_j for all j} (N: m x 3 unit rows), latitude integration."""
    m = N.shape[0]
    # generic axis
    a = np.array([0.3141592653, 0.5772156649, 0.7536113]);
    a = a / math.sqrt((a * a).sum())
    p = np.array([a[1], -a[0], 0.0]); p = p / math.sqrt((p * p).sum())
    q = np.array([a[1] * p[2] - a[2] * p[1], a[2] * p[0] - a[0] * p[2], a[0] * p[1] - a[1] * p[0]])
    nz = np.empty(m); rho = np.empty(m); phn = np.empty(m)
    for j in range(m):
        nz[j] = (N[j] * a).sum()
        px = (N[j] * p).sum(); qy = (N[j] * q).sum()
        rho[j] = math.sqrt(px * px + qy * qy)
        phn[j] = math.atan2(qy, px)
    bp = [-1.0, 1.0]
    for j in range(m):
        if abs(c[j]) < 1.0:
            sq = rho[j] * math.sqrt(1 - c[j] * c[j])
            for sg in (-1.0, 1.0):
                zz = c[j] * nz[j] + sg * sq
                if -1 < zz < 1:
                    bp.append(zz)
    # circle-circle intersection heights
    for i in range(m):
        for j in range(i + 1, m):
            g = (N[i] * N[j]).sum()
            den = 1 - g * g
            if den < 1e-14:
                continue
            al = (c[i] - g * c[j]) / den
            be = (c[j] - g * c[i]) / den
            w0 = al * N[i] + be * N[j]
            r2 = 1 - (w0 * w0).sum()
            if r2 <= 0:
                continue
            cr = np.array([N[i][1] * N[j][2] - N[i][2] * N[j][1], N[i][2] * N[j][0] - N[i][0] * N[j][2],
                           N[i][0] * N[j][1] - N[i][1] * N[j][0]])
            cr = cr / math.sqrt((cr * cr).sum())
            h = math.sqrt(r2)
            for sg in (-1.0, 1.0):
                zz = ((w0 + sg * h * cr) * a).sum()
                if -1 < zz < 1:
                    bp.append(zz)
    bps = np.sort(np.array(bp))
    tot = 0.0
    nq = xc.shape[1]
    for b in range(bps.shape[0] - 1):
        z0 = bps[b]; z1 = bps[b + 1]
        if z1 - z0 < 1e-15:
            continue
        mid = 0.5 * (z0 + z1); half = 0.5 * (z1 - z0)
        acc = 0.0
        for qq in range(nq):
            acc += _arc_free(mid + half * xc[0, qq], nz, rho, phn, c) * xc[1, qq]
        tot += half * acc
    return tot / (4 * math.pi)


# ----------------------------------------------------------------------------------------- the lifted kernel
def phi_d(d, s, K):
    if s <= 0:
        return 0.0
    v = min(s ** (-d), (1 - s * s) ** (-d / 2) if s < 1 else math.inf)
    return K * v - 2.0


def phit(d, k, t, K):
    """PhiT_d(t) = E[Phi_d(R t)], R^2 ~ Beta(k/2, (d-k)/2); = Phi_d(t) if d == k."""
    from scipy import integrate, special
    if d == k:
        return phi_d(d, t, K)
    a, b = k / 2, (d - k) / 2
    B = special.beta(a, b)
    # q = R^2 = 1 - v^2: (1-q)^(b-1) dq = 2 v^(2b-1) dv, smooth for b in {1/2, 1, 3/2}
    f = lambda v: phi_d(d, math.sqrt(1 - v * v) * t, K) * (1 - v * v) ** (a - 1) * 2 * v ** (2 * b - 1) / B
    pts = []
    if t > 0:
        qk = 0.5 / (t * t)
        if 0 < qk < 1:
            pts.append(math.sqrt(1 - qk))
    val, err = integrate.quad(f, 0, 1, points=pts or None, limit=400, epsabs=1e-13, epsrel=1e-12)
    return val


def dens_t(k, t):
    """density of t = <v, e> for v uniform on S^{k-1}."""
    c = math.gamma(k / 2) / (math.sqrt(math.pi) * math.gamma((k - 1) / 2))
    return c * (1 - t * t) ** ((k - 3) / 2)


# ----------------------------------------------------------------------------------------- per-Voronoi-cell data
def cell_data(G, i):
    """for cell i: rows n_ij (in a frame of e_i-perp, dim k-1), b_ij, Gram among n's."""
    k = G.shape[0]
    E = frame_from_gram(G)
    ei = E[i]
    # orthonormal basis of e_i-perp
    M = np.eye(k) - np.outer(ei, ei)
    U, S, Vt = np.linalg.svd(M)
    B = U[:, :k - 1]  # columns span e_i-perp
    ns, bs = [], []
    for j in range(k):
        if j == i:
            continue
        g = G[i, j]
        sg = math.sqrt(1 - g * g)
        n = (E[j] - g * ei) / sg
        ns.append(B.T @ n)
        bs.append((1 - g) / sg)
    return np.array(ns), np.array(bs)


def S_k4(ns, bs, t):
    """S_i(t) for k = 4: S^2 region, three caps."""
    if t <= 0:
        mu = 0.0
    elif t >= 1:
        return 1.0
    else:
        mu = t / math.sqrt(1 - t * t)
    c = mu * bs
    if np.all(c >= 1):
        return 1.0
    return s2_region(ns, c, _xc)


def S_k5(ns, bs, t, ntau=None):
    """S_i(t) for k = 5: S^3 region with four caps, sliced along n_0 (adaptive quad, float)."""
    from scipy import integrate
    if t >= 1:
        return 1.0
    mu = t / math.sqrt(1 - t * t) if t > 0 else 0.0
    c = mu * bs
    if np.all(c >= 1):
        return 1.0
    n0 = ns[0]
    rest = ns[1:]
    g = rest @ n0
    s = np.sqrt(1 - g * g)
    m = (rest - np.outer(g, n0)) / s[:, None]
    # frame of n0-perp (3-dim)
    k1 = ns.shape[1]
    Mp = np.eye(k1) - np.outer(n0, n0)
    U, S_, Vt = np.linalg.svd(Mp)
    B = U[:, :k1 - 1]
    m3 = m @ B
    m3 = m3 / np.linalg.norm(m3, axis=1)[:, None]
    tmax = min(1.0, c[0])

    def f(tau):
        r = math.sqrt(max(0.0, 1 - tau * tau))
        if r < 1e-15:
            return 0.0
        cc = (c[1:] - tau * g) / (r * s)
        return (2 / math.pi) * r * s2_region(m3, cc, _xc)

    # breakpoints: where a slice cap becomes empty/full: cc_l = +-1
    pts = []
    for l in range(3):
        # (c - tau g)^2 = (1-tau^2) s^2  -> tau^2 (g^2 + s^2) - 2 c g tau + c^2 - s^2 = 0 ; g^2+s^2 = 1
        disc = c[1 + l] ** 2 * g[l] ** 2 - (c[1 + l] ** 2 - s[l] ** 2)
        if disc > 0:
            for sg in (-1, 1):
                tt = c[1 + l] * g[l] + sg * math.sqrt(disc)
                if -1 < tt < tmax:
                    pts.append(tt)
    val, err = integrate.quad(f, -1, tmax, points=sorted(pts) or None, limit=400, epsabs=1e-11, epsrel=1e-10)
    return val


if __name__ == "__main__":
    # self-checks of the S^2 region area
    N = np.array([[0, 0, 1.0]])
    for c in (0.3, -0.4, 0.9):
        print("cap", c, s2_region(N, np.array([c]), _xc), (1 + c) / 2)
    # two caps orthogonal hemispheres -> quarter
    N = np.array([[0, 0, 1.0], [1.0, 0, 0]])
    print("2 hemis", s2_region(N, np.array([0.0, 0.0]), _xc), 0.25)
    N = np.array([[0, 0, 1.0], [1.0, 0, 0], [0, 1.0, 0]])
    print("octant", s2_region(N, np.array([0.0, 0.0, 0.0]), _xc), 0.125)
