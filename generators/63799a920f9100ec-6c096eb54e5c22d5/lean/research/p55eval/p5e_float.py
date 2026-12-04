#!/usr/bin/env python3
"""psp_float.py -- lane psiprobe: FLOAT mirror of the three point-value units of small55's (5,5) region-rule route
(chain/small55_REPORT.md sec 10): Psi_B(F) at a 4-code, Xi'(T) at a 3-code, Lambda(gamma) at a pair; d = 5 throughout.

STATUS: LIVE -- research tool of lane psiprobe (2026-10-11); not certified, not an authority.

Representation (derivation in RESULT.md s1).  For a k-code E in S^4, lem:R1-lift maps u to (R, v), v uniform on
S^{k-1} = unit sphere of span E, R^2 ~ Beta(k/2, (5-k)/2) independent, <u, e_m> = R <v, e_m>; the ORDER of the
<u, e_m> is the order of the <v, e_m>.  Slice by t = <v, e_i> (density c_k (1-t^2)^((k-3)/2)), v = t e_i + sqrt(1-t^2) w:
e_m is nearer than e_i iff w lies in the cap {<w, n_im> > mu b_im}, mu = t/sqrt(1-t^2), b = tan(gamma_im/2).  So
"e_i is the j-th nearest" is "w lies in exactly j-1 of the k-1 caps", and every layer functional int f dG_j is
    sum_i int_0^1 fT(t) n^{(i)}_{j-1}(t) c_k (1-t^2)^((k-3)/2) dt,   fT(t) = E_R[f(arccos(R t))]   (f universal).
n_r = A_r - A_{r+1}, A_r(t) = measure of {w in >= r caps} -- each A_r is NON-INCREASING in t (every cap shrinks), which
is what the monotone bracket uses.  k = 4: three caps on S^2 (A_1 = union, A_2 = sum lens - 2 triple, A_3 = triple);
k = 3: two arcs on S^1 (closed form); k = 2: one point of S^0 (the indicator mu b < 1, closed form).

The S^2 layer areas here are LATITUDE INTEGRATION (leanmprobe's mp_float.s2_region, copied, not imported), a different
KIND from Union3's Gauss-Bonnet; the direct Monte Carlo below works in S^4 with no reduction at all.
"""
import math, os, sys
import numpy as np
from scipy import integrate, optimize

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import psp_s2 as S2   # latitude-integration S^2 region area (copy of leanmprobe mp_float.s2_region)

D = 5
K = 16.0 / 15.0                        # kappa_5 / kappa_4
CM = (K / 2) ** (1.0 / D)              # cos x_-, psi(x_-) = 0
XM = math.acos(CM)                     # x_- = 28.13 deg
SM = math.sin(XM)                      # cos(pi/2 - x_-)
GAMMA0 = math.acos(0.75)
R2 = 1 / math.sqrt(2)


# ------------------------------------------------------------------ the angle kernels as functions of s = cos(beta)
def psi_s(s):
    """psi(beta) = 2 - K w2(beta) for beta < pi/2, as a function of s = cos beta in (0, 1]; 0 for s <= 0."""
    if s <= 0:
        return 0.0
    return 2.0 - K * min(s ** (-D), (1 - s * s) ** (-D / 2) if s < 1 else math.inf)


def psip_s(s):
    return max(psi_s(s), 0.0)


def chi_s(s):
    """chi = (2-K) on [0, pi/2 - x_-], (2-K) - psi on [pi/2 - x_-, pi/2] (C_hi = int chi dG)."""
    if s <= 0:
        return 0.0
    return (2 - K) - psi_s(s) if s <= SM else (2 - K)


def plo_s(s):
    """phat-kernel (2-K) + psi 1[beta <= x_-] (Phat_lo = int plo dG; Lambda = int plo dl)."""
    if s <= 0:
        return 0.0
    return (2 - K) + (psi_s(s) if s >= CM else 0.0)


def g3_s(s):
    """the beta_3 integrand of Xi' = (2/3) M_2 + (1/3) M_3 - P_3 + (3/2) Phat_lo - (3/4) C_hi."""
    return psi_s(s) / 3 - psip_s(s) + 1.5 * plo_s(s) - 0.75 * chi_s(s)


BREAKS = (CM, SM, R2)


def lift(f, k, t):
    """fT(t) = E[f(R t)], R^2 ~ Beta(k/2, (5-k)/2) (k = 2, 3, 4), substitutions removing the endpoint singularities."""
    if t <= 0:
        return 0.0
    if k == 4:      # q = 1 - v^2 : (3/2) (1 - v^2) dv
        g = lambda v: f(math.sqrt(1 - v * v) * t) * 1.5 * (1 - v * v)
        vb = [math.sqrt(1 - (b / t) ** 2) for b in BREAKS if b < t]
    elif k == 3:    # q = u^2 : 3 u^2 du
        g = lambda u: f(u * t) * 3 * u * u
        vb = [b / t for b in BREAKS if b < t]
    elif k == 2:    # q = 1 - v^2 : 3 v^2 dv
        g = lambda v: f(math.sqrt(1 - v * v) * t) * 3 * v * v
        vb = [math.sqrt(1 - (b / t) ** 2) for b in BREAKS if b < t]
    else:
        raise ValueError(k)
    vb = sorted(x for x in vb if 0 < x < 1)
    v, e = integrate.quad(g, 0, 1, points=vb or None, limit=400, epsabs=1e-14, epsrel=1e-13)
    return v


def dens(k, t):
    c = math.gamma(k / 2) / (math.sqrt(math.pi) * math.gamma((k - 1) / 2))
    return c * (1 - t * t) ** ((k - 3) / 2)


# ------------------------------------------------------------------ per-unit layer weights (A_r basis)
def weights_psiB():
    """Psi_B = M + M2/3 - P3/3 = sum_i int [PhiT n_0 - (1/3) PhiT n_1 - (1/3) psipT n_2] dens dt, PhiT = -psiT.
    In the A basis: PhiT - (4/3) PhiT A_1 + (1/3)(PhiT - psipT) A_2 + (1/3) psipT A_3."""
    Ph = lambda t: -lift(psi_s, 4, t)
    Pp = lambda t: lift(psip_s, 4, t)
    return {0: lambda t: Ph(t) * dens(4, t),
            1: lambda t: -4 / 3 * Ph(t) * dens(4, t),
            2: lambda t: (Ph(t) - Pp(t)) / 3 * dens(4, t),
            3: lambda t: Pp(t) / 3 * dens(4, t)}


def weights_terms4():
    """the three terms separately (for the targets): M = PhiT n_0; M2 = psiT n_1; P3 = psipT n_2."""
    Ph = lambda t: -lift(psi_s, 4, t)
    Pp = lambda t: lift(psip_s, 4, t)
    return {"M": {0: lambda t: Ph(t) * dens(4, t), 1: lambda t: -Ph(t) * dens(4, t)},
            "M2": {1: lambda t: -Ph(t) * dens(4, t), 2: lambda t: Ph(t) * dens(4, t)},
            "P3": {2: lambda t: Pp(t) * dens(4, t), 3: lambda t: -Pp(t) * dens(4, t)}}


def weights_xi2():
    """Xi' = sum_i int [(2/3) psiT n_1 + g3T n_2] dens dt  =  (2/3) psiT A_1 + (g3T - (2/3) psiT) A_2."""
    ps = lambda t: lift(psi_s, 3, t)
    g3 = lambda t: lift(g3_s, 3, t)
    return {1: lambda t: 2 / 3 * ps(t) * dens(3, t),
            2: lambda t: (g3(t) - 2 / 3 * ps(t)) * dens(3, t)}


# ------------------------------------------------------------------ geometry of a Voronoi cell
def frame(G):
    return np.linalg.cholesky(G)


def cell_data(G, i):
    """rows n_im (unit, in a basis of e_i-perp), b_im = tan(gamma_im/2), for m != i."""
    k = G.shape[0]
    E = frame(G)
    ei = E[i]
    M = np.eye(k) - np.outer(ei, ei)
    U, S, Vt = np.linalg.svd(M)
    B = U[:, :k - 1]
    ns, bs = [], []
    for m in range(k):
        if m == i:
            continue
        g = G[i, m]
        sg = math.sqrt(1 - g * g)
        ns.append(B.T @ ((E[m] - g * ei) / sg))
        bs.append((1 - g) / sg)
    return np.array(ns), np.array(bs)


def layers_k4(ns, bs, mu):
    """(A_1, A_2, A_3) of three caps {<w, n_j> > mu b_j} on S^2, by latitude integration."""
    c = mu * bs
    live = [j for j in range(3) if c[j] < 1]
    if not live:
        return (0.0, 0.0, 0.0)
    u = 1 - S2.s2_region(ns, c, S2._xc)               # union
    lens = 0.0
    for a in range(3):
        for b in range(a + 1, 3):
            if c[a] < 1 and c[b] < 1:
                lens += S2.s2_region(-ns[[a, b]], -c[[a, b]], S2._xc)
    tri = S2.s2_region(-ns, -c, S2._xc) if len(live) == 3 else 0.0
    return (u, lens - 2 * tri, tri)


def layers_k3(ns, bs, mu):
    """(A_1, A_2) of two arcs {<w, n_j> > mu b_j} on S^1 (closed form, normalised by 2 pi)."""
    c = mu * bs
    a = [math.acos(min(1.0, x)) for x in c]
    th = math.acos(max(-1.0, min(1.0, float(ns[0] @ ns[1]))))
    ov = max(0.0, min(2 * a[0], 2 * a[1], a[0] + a[1] - th))
    return ((2 * a[0] + 2 * a[1] - ov) / (2 * math.pi), ov / (2 * math.pi))


def t_of_mu(mu):
    return mu / math.sqrt(1 + mu * mu)


def mu_of_t(t):
    return t / math.sqrt(1 - t * t)


# ------------------------------------------------------------------ "true" values by fine quadrature of the slicing
_TAB = {}


def lift_interp(f, k, n=20000):
    """dense-table interpolant of lift(f, k, .) on [0, 1] (grid contains BREAKS exactly; float reference only)."""
    key = (f.__name__, k, n)
    if key not in _TAB:
        ts = np.unique(np.concatenate([np.linspace(0, 1, n + 1), np.array(BREAKS)]))
        _TAB[key] = (ts, np.array([lift(f, k, t) for t in ts]))
    ts, vs = _TAB[key]
    return lambda t: float(np.interp(t, ts, vs))


def slice_value(G, wts, k, nfine=3000):
    """sum_i int sum_r w_r(t) A_r(t) dt on a fine Gauss-Legendre grid in t (float reference, NOT a bound)."""
    lay = layers_k4 if k == 4 else layers_k3
    gx, gw = np.polynomial.legendre.leggauss(8)
    tot = 0.0
    for i in range(G.shape[0]):
        ns, bs = cell_data(G, i)
        tend = t_of_mu(1 / bs.min())          # all caps empty beyond
        # panels in t with breakpoints at each cap's vanishing point and the kernel kinks
        bpt = sorted(set([0.0, tend] + [t_of_mu(1 / b) for b in bs] + [x for x in BREAKS if x < tend]))
        for t0, t1 in zip(bpt[:-1], bpt[1:]):
            npan = max(4, int(nfine * (t1 - t0)))
            edges = np.linspace(t0, t1, npan + 1)
            for a0, a1 in zip(edges[:-1], edges[1:]):
                for x, w in zip(gx, gw):
                    t = 0.5 * (a0 + a1) + 0.5 * (a1 - a0) * x
                    A = lay(ns, bs, mu_of_t(t))
                    tot += 0.5 * (a1 - a0) * w * sum(wts[r](t) * A[r - 1] for r in wts if r > 0)
        if 0 in wts:
            v, e = integrate.quad(wts[0], 0, 1, points=BREAKS, limit=400, epsabs=1e-13)
            tot += v
    return tot


# ------------------------------------------------------------------ direct Monte Carlo in S^4 (no lift, no slicing)
def embed(G, d=D):
    E = np.linalg.cholesky(G)
    X = np.zeros((G.shape[0], d)); X[:, :G.shape[0]] = E
    return X


def mc_layers(G, n, seed, chunk=2_000_000):
    """E[f(beta_j)] for the needed f's by sampling u uniform on S^4; returns dict of means and sd's."""
    rng = np.random.default_rng(seed)
    X = embed(G)
    k = G.shape[0]
    acc = {}
    done = 0
    vpsi = np.vectorize(psi_s); vpp = np.vectorize(psip_s); vchi = np.vectorize(chi_s); vplo = np.vectorize(plo_s)
    while done < n:
        m = min(chunk, n - done)
        U = rng.standard_normal((m, D)); U /= np.linalg.norm(U, axis=1)[:, None]
        Cs = -np.sort(-(U @ X.T), axis=1)          # cosines, descending: column j-1 = cos beta_j
        out = {}
        ps = lambda c: psi_np(c)
        if k == 4:
            out["M"] = -ps(Cs[:, 0])
            out["M2"] = ps(Cs[:, 1])
            out["P3"] = np.maximum(ps(Cs[:, 2]), 0)
            out["PsiB"] = out["M"] + out["M2"] / 3 - out["P3"] / 3
        elif k == 3:
            c3 = Cs[:, 2]
            out["Xi2"] = 2 / 3 * ps(Cs[:, 1]) + ps(c3) / 3 - np.maximum(ps(c3), 0) \
                + 1.5 * plo_np(c3) - 0.75 * chi_np(c3)
        elif k == 2:
            out["Lambda"] = plo_np(Cs[:, 1])
        for kk, v in out.items():
            s1, s2 = acc.get(kk, (0.0, 0.0))
            acc[kk] = (s1 + v.sum(), s2 + (v * v).sum())
        done += m
    return {kk: (s1 / n, math.sqrt(max(0.0, s2 / n - (s1 / n) ** 2) / n)) for kk, (s1, s2) in acc.items()}


def psi_np(c):
    out = np.zeros_like(c)
    a = c > 0
    s = c[a]
    out[a] = 2.0 - K * np.minimum(s ** (-D), (1 - s * s) ** (-D / 2))
    return out


def plo_np(c):
    out = np.where(c > 0, 2 - K, 0.0)
    a = c >= CM
    out[a] += psi_np(c[a])
    return out


def chi_np(c):
    out = np.where(c > 0, 2 - K, 0.0)
    a = (c > 0) & (c <= SM)
    out[a] -= psi_np(c[a])
    return out


# ------------------------------------------------------------------ Lambda in closed form + one 1-D integral
def lam_exact(gamma):
    """Lambda(gamma) = (2-K)(1/2 - gamma/(2 pi)) + L(cos(gamma/2)),
    L(s) = int_{cos x_-}^{s} 2 (1 - cos^2 x_- / t^2)^{5/2} / (pi sqrt(1 - t^2)) dt  (0 for s <= cos x_-)."""
    s = math.cos(gamma / 2)
    L = 0.0
    if s > CM:
        L, e = integrate.quad(lambda t: 2 * (1 - CM * CM / (t * t)) ** 2.5 / (math.pi * math.sqrt(1 - t * t)), CM, s,
                              epsabs=1e-15, epsrel=1e-13)
    return (2 - K) * (0.5 - gamma / (2 * math.pi)) + L, L


def gram_from_angles(k, angs_deg):
    """angles in the pair order (0,1),(0,2),...; returns the Gram matrix."""
    G = np.eye(k)
    q = 0
    for a in range(k):
        for b in range(a + 1, k):
            G[a, b] = G[b, a] = math.cos(math.radians(angs_deg[q])); q += 1
    return G
