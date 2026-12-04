#!/usr/bin/env python3
r"""small55_wall_v2.py -- LANE SMALL55.  VERSION 2 (2026-10-11): applies small55rd_READ fixes F4 (exact interval range of
n_k when g_ik + g_jk may be negative) and F5 (an x-CELL variant of the parts enclosure, for the certified bracket of the
rate integral); small55_wall.py is kept as the engine the counts of REPORT secs 4, 9, 10 ran on.

small55_wall.py -- LANE SMALL55.  FLOAT library (registry shard
chain/registry.d/layer-removal-4code-reduction-float-probe--small55.md); NOTHING HERE IS A BOUND.

OBJECT.  For a k-code E in S^{d-1} (d = 5) let G_j(x) = omega{u : at least j caps of radius x contain u}, j = 1..k,
psi(x) = 2 - K w_2(x), and the LAYER functionals M_j(E) = int psi dG_j (so the paper's M(E,2) = -M_1 = sum_{j>=2} M_j),
with P_j = int psi_+ dG_j, N_j = int psi_- dG_j.  The 4-SUBCODE functional
    Psi_B(E') = M(E') + M_2(E')/3 - P_3(E')/3
satisfies 4 M(E,2) >= sum_p Psi_B(E minus p) for every 5-code E (chain/small55_REPORT.md, Theorem C), so cell (5,5)
of lem:small follows from Psi_B > 0 over 4-codes at separation gamma0 in S^4.

THE RATE.  Along a Gram path from a more clustered F to E (Theorem A's path), d G_j / ds = sum_{i<j'} gamma'_{ij'}
[V^{(j-1)} - V^{(j-2)}] / |S^4|, where V^{(r)}(x) is the flat 3-volume of the part of the two-cap wall
P_x cap M~ (a 3-ball of radius rho, rho^2 = 1 - cos^2 x / cos^2(gamma_ij/2)) that lies in exactly r of the OTHER caps.
For a 4-code the other caps are two half-spaces {<w, n_k> > t_k}, t_k = tau_k cos x, and
    V2 = vol(B cap H_k cap H_l),  A = cap_k + cap_l,  V^1 = A - 2 V2,  V^0 = vol(B) - A + V2.
This module: the geometry (closed-form caps, quadrature for V2), box-uniform enclosures of (vol, A, V2) from
interval wall parameters, the rate lower bounds of M, Psi_A, Psi_B per pair, and the Monte Carlo layer functionals.
Shared kernel imported read-only from smallpave_onesided.py (T_of, w2, dirs, embed, pairs, gram_from_angles, ...).
"""
import hashlib, math, os
import importlib.util
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("so", os.path.join(HERE, "smallpave_onesided.py"))
so = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(so)

D = 5
K = 2.0 / so.T_of(D)
GAM0 = so.GAM0
S4 = 8 * math.pi ** 2 / 3                                 # |S^4|
XM = math.acos((K / 2) ** (1.0 / D))                      # x_- : psi < 0 exactly on (XM, pi/2 - XM)
NQ = 32                                                    # Gauss-Legendre order inside V2 (HELD)
NX = 120                                                   # x-cells of the rate integral (HELD)


def content_hash(files=("small55_wall_v2.py", "smallpave_onesided.py")):
    h = hashlib.sha256()
    for f in files:
        with open(os.path.join(HERE, f), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ---------------------------------------------------------------- the layer functionals by Monte Carlo (order statistics)
def psi(x):
    out = np.zeros_like(x)
    a = x < math.pi / 2
    out[a] = 2.0 - K * so.w2(x[a], D)
    return out


def tmat(X, U):
    """t_j(u) = psi(beta_j(u)) 1[beta_j < pi/2], columns sorted ascending (j = 1..k)."""
    C = np.clip(U @ X.T, -1.0, 1.0)
    return psi(np.sort(np.arccos(C), axis=1))


def layers(T):
    """M = -E t_1; M_j, P_j, N_j = E[t_j], E[(t_j)_+], E[(t_j)_-] for j >= 2."""
    k = T.shape[1]
    out = {"M": float(-T[:, 0].mean())}
    for j in range(2, k + 1):
        t = T[:, j - 1]
        out[f"M{j}"] = float(t.mean()); out[f"P{j}"] = float(np.maximum(t, 0).mean()); out[f"N{j}"] = float(np.maximum(-t, 0).mean())
    return out


def psi_funcs(L):
    """Psi_A = M - N2/3, Psi_B = M + M2/3 - P3/3, Psi_C = M + M2/3 - M3/3 - N4 (4-code functionals, M units)."""
    return {"PsiA": L["M"] - L["N2"] / 3, "PsiB": L["M"] + L["M2"] / 3 - L["P3"] / 3,
            "PsiC": L["M"] + L["M2"] / 3 - L["M3"] / 3 - L["N4"], "M": L["M"]}


XL = math.radians(float(os.environ.get("SMALL55_XL", "50")))      # x_L of the layer-LP credit term (HELD)
W2PI4 = 2 ** (D / 2)                                                 # w_2(pi/4)

def psiG_value(X, U):
    """Psi_G(E') for a 4-code: the layer-LP functional (chain/small55_REPORT.md, Theorem C'):
       (4/3) M_2 + (2/3) M_3 + 2 M_4 - (2/5)(2-K) [ (1/3) sum_ij l_ij(pi/2) - (3/2) sum_T G_3^T(pi/2) + 6 G_4(pi/2) ]
       - (4K/5) int_0^{pi/4} w_2' G_4 dx + (2K/5) int_{x_L}^{pi/2} |w_2'| (4 G_4 - (1/2) sum_T G_3^T) dx,
    T over the four triples of E', l_ij(pi/2) = 1/2 - gamma_ij/(2 pi) (closed form)."""
    C = np.clip(U @ X.T, -1.0, 1.0)
    Aang = np.arccos(C)
    B = np.sort(Aang, axis=1)
    L = layers(psi(B))
    b4 = B[:, 3]
    G4half = float((b4 < math.pi / 2).mean())
    grow4 = float(np.mean(np.where(b4 < math.pi / 4, K * W2PI4 - K * so.w2(np.minimum(b4, math.pi / 4 - 1e-12), D), 0.0)))
    cred4 = float(np.mean(np.where(b4 < math.pi / 2, K * so.w2(np.maximum(b4, XL), D) - K, 0.0)))
    k = X.shape[0]
    G3half = 0.0; cred3 = 0.0
    for T in [(a, b, c) for a in range(k) for b in range(a + 1, k) for c in range(b + 1, k)]:
        b3 = Aang[:, list(T)].max(axis=1)
        G3half += float((b3 < math.pi / 2).mean())
        cred3 += float(np.mean(np.where(b3 < math.pi / 2, K * so.w2(np.maximum(b3, XL), D) - K, 0.0)))
    Gm = X @ X.T
    lsum = sum(0.5 - math.acos(max(-1.0, min(1.0, Gm[i, j]))) / (2 * math.pi) for (i, j) in so.pairs(k))
    val = (4 / 3) * L["M2"] + (2 / 3) * L["M3"] + 2 * L["M4"] \
        - 0.4 * (2 - K) * (lsum / 3 - 1.5 * G3half + 6 * G4half) - 0.8 * grow4 + 0.4 * (4 * cred4 - 0.5 * cred3)
    return val


def xi_value(X3, U):
    """Xi(T) = (2/3) M_2 + (1/3) M_3 - P_3 of a 3-code T: Psi_B(E') >= sum_{T subset E'} Xi(T) for every 4-code E'
    (the 3-subcode region rule, chain/small55_REPORT.md sec 9)."""
    L = layers(tmat(X3, U))
    return (2 / 3) * L["M2"] + (1 / 3) * L["M3"] - L["P3"]


XHI = math.pi / 2 - XM

def xi2_value(X3, U):
    """Xi'(T) = Xi(T) + (3/2) Phat_lo(T) - (3/4) C_hi(T), with Phat_lo = (2-K) G^T(pi/2) + K int_[0,x_-] w2' G^T dx and
    C_hi = K int_[pi/2-x_-, pi/2] |w2'| G^T dx for the triple's top layer G^T: the sharper 3-subcode rule
    Psi_B(E') >= sum_T Xi'(T) - (1/2) sum_ij Lambda(gamma_ij) (REPORT sec 9), from P_3(E') = sum_T P_3(T) - 3 P_4(E') and
    the layer-LP bound P_4 >= (2-K)(3S_3-S_2)(pi/2)/6 + K int_[0,x_-] w2' (3S_3-S_2)/6 - K int_hi |w2'| S_3/4."""
    C = np.clip(U @ X3.T, -1.0, 1.0)
    b3 = np.arccos(C).max(axis=1)
    L = layers(psi(np.sort(np.arccos(C), axis=1)))
    xi = (2 / 3) * L["M2"] + (1 / 3) * L["M3"] - L["P3"]
    phat = float(np.mean(np.where(b3 < math.pi / 2, 2 - K, 0.0) + np.where(b3 <= XM, psi(np.minimum(b3, XM)), 0.0)))
    chi = float(np.mean(np.where(b3 < math.pi / 2, K * so.w2(np.maximum(b3, XHI), D) - K, 0.0)))
    return xi + 1.5 * phat - 0.75 * chi


def xiG_value(X3, U):
    """Xi_G(T) for a 3-code (Theorem C_3^G, REPORT sec 14):  Psi_G(E') >= sum_T Xi_G(T) - sum_ij Lambda_G(gamma_ij), with
       Xi_G = (2/3) M_2 + (11/15)(2-K) G^T(pi/2) + (14/15) K int_0^{pi/4} w2' G^T - (1/3) K int_{pi/4}^{x_L} |w2'| G^T
              - (2/15) K int_{x_L}^{pi/2} |w2'| G^T,   G^T the top layer (all three caps)."""
    C = np.clip(U @ X3.T, -1.0, 1.0)
    b3 = np.arccos(C).max(axis=1)
    L = layers(psi(np.sort(np.arccos(C), axis=1)))
    w2 = lambda x: so.w2(np.asarray(x, dtype=float), D)
    half = float((b3 < math.pi / 2).mean())
    grow = float(np.mean(np.where(b3 < math.pi / 4, K * W2PI4 - K * w2(np.minimum(b3, math.pi / 4 - 1e-12)), 0.0)))
    mid = float(np.mean(np.where(b3 < XL, K * w2(np.maximum(b3, math.pi / 4)) - K * w2(np.full_like(b3, XL)), 0.0)))
    hi = float(np.mean(np.where(b3 < math.pi / 2, K * w2(np.maximum(b3, XL)) - K, 0.0)))
    return (2 / 3) * L["M2"] + (11 / 15) * (2 - K) * half + (14 / 15) * grow - (1 / 3) * mid - (2 / 15) * hi


def lambdaG_pair(gamma, U):
    """Lambda_G(gamma) = (2/5)(2-K) l(pi/2) + (8/15) K int_0^{pi/4} w2' l dx for the lens of a pair at angle gamma."""
    X2 = so.embed(np.array([[1.0, math.cos(gamma)], [math.cos(gamma), 1.0]]), D)
    b2 = np.arccos(np.clip(U @ X2.T, -1.0, 1.0)).max(axis=1)
    half = float((b2 < math.pi / 2).mean())
    grow = float(np.mean(np.where(b2 < math.pi / 4, K * W2PI4 - K * so.w2(np.minimum(b2, math.pi / 4 - 1e-12), D), 0.0)))
    return 0.4 * (2 - K) * half + (8 / 15) * grow


def lambda_pair(gamma, U):
    """Lambda(gamma) = (2-K) l(pi/2) + K int_[0,x_-] w2' l dx for the lens of a pair at angle gamma (Monte Carlo)."""
    X2 = so.embed(np.array([[1.0, math.cos(gamma)], [math.cos(gamma), 1.0]]), D)
    b2 = np.arccos(np.clip(U @ X2.T, -1.0, 1.0)).max(axis=1)
    return float(np.mean(np.where(b2 < math.pi / 2, 2 - K, 0.0) + np.where(b2 <= XM, psi(np.minimum(b2, XM)), 0.0)))


def psi_value(which, G, U):
    X = so.embed(G, D)
    if X is None:
        return None
    if which == "PsiG":
        return psiG_value(X, U)
    if which == "Xi":
        return xi_value(X, U)
    if which == "Xi2":
        return xi2_value(X, U)
    if which == "XiG":
        return xiG_value(X, U)
    return psi_funcs(layers(tmat(X, U)))[which]


# ---------------------------------------------------------------- tiny interval arithmetic (floats; no directed rounding)
class I:
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi=None):
        self.lo = float(lo); self.hi = float(lo if hi is None else hi)
        if self.lo > self.hi: self.lo, self.hi = self.hi, self.lo
    def __add__(s, o): o = _i(o); return I(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): return s + (-_i(o))
    def __rsub__(s, o): return _i(o) - s
    def __mul__(s, o):
        o = _i(o); p = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]; return I(min(p), max(p))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = _i(o)
        assert o.lo > 0 or o.hi < 0, "division by an interval containing 0"
        return s * I(1 / o.hi, 1 / o.lo)
    def __rtruediv__(s, o): return _i(o) / s
    def sq(s):
        if s.lo >= 0: return I(s.lo ** 2, s.hi ** 2)
        if s.hi <= 0: return I(s.hi ** 2, s.lo ** 2)
        return I(0.0, max(s.lo ** 2, s.hi ** 2))
    def sqrt(s): return I(math.sqrt(max(s.lo, 0.0)), math.sqrt(max(s.hi, 0.0)))
    @property
    def wid(s): return s.hi - s.lo
    def __repr__(s): return f"[{s.lo:.5f},{s.hi:.5f}]"
def _i(o): return o if isinstance(o, I) else I(o)


# ---------------------------------------------------------------- geometry of a flat 3-ball cut by half-spaces
def vol(rho): return 4 * math.pi / 3 * rho ** 3

def cap(rho, t):
    """vol{w in B_rho : <w, n> > t}"""
    if t >= rho: return 0.0
    if t <= -rho: return vol(rho)
    return math.pi / 3 * (rho - t) ** 2 * (2 * rho + t)

_GL = {}
def _gl(n):
    if n not in _GL:
        _GL[n] = np.polynomial.legendre.leggauss(n)
    return _GL[n]

def arc_overlap(a, b, th):
    """length of {|phi| < a} cap {|phi - th| < b} on the circle (a, b, th in [0, pi]; arrays broadcast)."""
    def seg(c1, h1, c2, h2):
        return np.maximum(0.0, np.minimum(c1 + h1, c2 + h2) - np.maximum(c1 - h1, c2 - h2))
    return seg(0.0, a, th, b) + seg(0.0, a, th - 2 * math.pi, b)

def slice_area(r, tk, tl, th):
    """area of {|w| <= r, w_x > tk, cos(th) w_x + sin(th) w_y > tl}: int_0^r overlap(a(r'), b(r'), th) r' dr'."""
    xg, wg = _gl(NQ)
    r = np.asarray(r, dtype=float)
    rr = 0.5 * r[..., None] * (xg + 1.0)
    ww = 0.5 * r[..., None] * wg
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.arccos(np.clip(tk / rr, -1.0, 1.0)); b = np.arccos(np.clip(tl / rr, -1.0, 1.0))
    return np.sum(arc_overlap(a, b, th) * rr * ww, axis=-1)

def V2(rho, tk, tl, th):
    """vol(B_rho cap {<w,n_k> > tk} cap {<w,n_l> > tl}) with angle(n_k, n_l) = th; z-slices are disks cut by two
    half-planes that do not depend on z (both normals lie in the plane z = 0)."""
    if rho <= 0 or tk >= rho or tl >= rho:
        return 0.0
    xg, wg = _gl(NQ)
    z = rho * xg; wz = rho * wg
    r = np.sqrt(np.maximum(rho ** 2 - z ** 2, 0.0))
    return float(np.sum(slice_area(r, tk, tl, th) * wz))


# ---------------------------------------------------------------- wall parameters of a pair from Gram entries
# entry order for pair (i, j) with the other two points k, l:  g = g_ij, g_ik, g_jk, g_il, g_jl, g_kl
def pair_params_float(g, gik, gjk, gil, gjl, gkl):
    """vectorised floats (arrays ok): tau_k, tau_l, cos(theta_kl), 1 + g.  Entries are pulled inside (-1, 1) by EPS so
    that an antipodal or coincident corner evaluates to its one-sided limit (the wall of an antipodal pair is empty
    below x = pi/2 and its tau is +-infinite; |tau| is capped at TAUCAP, which leaves every cap volume unchanged)."""
    g, gik, gjk, gil, gjl, gkl = [np.clip(np.asarray(v, dtype=float), -1 + EPS, 1 - EPS) for v in (g, gik, gjk, gil, gjl, gkl)]
    den2 = 1 - g * g
    ck = np.sqrt(np.maximum((1 - g * g - gik * gik - gjk * gjk + 2 * g * gik * gjk) / den2, 1e-300))
    cl = np.sqrt(np.maximum((1 - g * g - gil * gil - gjl * gjl + 2 * g * gil * gjl) / den2, 1e-300))
    tau_k = np.clip((1 - (gik + gjk) / (1 + g)) / ck, -TAUCAP, TAUCAP)
    tau_l = np.clip((1 - (gil + gjl) / (1 + g)) / cl, -TAUCAP, TAUCAP)
    proj = (gik * gil + gjk * gjl - g * (gik * gjl + gjk * gil)) / den2
    cth = np.clip((gkl - proj) / (ck * cl), -1.0, 1.0)
    return tau_k, tau_l, cth, 1 + g


def pair_params_interval(g, gik, gjk, gil, gjl, gkl):
    """NAIVE interval evaluation (sound up to float rounding, but loose: the 3x3 determinant cancels)."""
    g, gik, gjk, gil, gjl, gkl = [I(max(v.lo, -1 + EPS), min(v.hi, 1 - EPS)) for v in (g, gik, gjk, gil, gjl, gkl)]
    one_g = 1 + g
    den2 = 1 - g.sq()
    def c2(a, b):
        return (1 - g.sq() - a.sq() - b.sq() + 2 * g * a * b) / den2
    ck = c2(gik, gjk).sqrt(); cl = c2(gil, gjl).sqrt()
    def capped(v): return I(max(v.lo, -TAUCAP), min(v.hi, TAUCAP))
    ck = I(max(ck.lo, EPS), max(ck.hi, EPS)); cl = I(max(cl.lo, EPS), max(cl.hi, EPS))
    tau_k = capped((1 - (gik + gjk) / one_g) / ck)
    tau_l = capped((1 - (gil + gjl) / one_g) / cl)
    proj = (gik * gil + gjk * gjl - g * (gik * gjl + gjk * gil)) / den2
    cth = (gkl - proj) / (ck * cl)
    return tau_k, tau_l, I(max(cth.lo, -1.0), min(cth.hi, 1.0)), one_g


EPS = 1e-9
TAUCAP = 1e9
ABSENT = 2.0 * TAUCAP        # tau_l = ABSENT marks "no second point" (3-codes): cap_l = 0 and V2 = 0 at EVERY x, including pi/2
                             # (a real point with tau -> inf still cuts a hemisphere at x = pi/2; an absent point cuts nothing)
_ORACLE_RNG = np.random.default_rng(20261011)
ORACLE_NSAMP = 1500
def pair_params_oracle(lo_c, hi_c):
    """SAMPLED ranges of the wall parameters over the cosine box [lo_c, hi_c] (6 entries): ORACLE, not a sound
    enclosure (it under-covers the true range by the sampling gap).  HELD: ORACLE_NSAMP uniform points + 64 corners."""
    pts = _ORACLE_RNG.uniform(lo_c, hi_c, size=(ORACLE_NSAMP, 6))
    corners = np.array([[lo_c[i] if (c >> i) & 1 else hi_c[i] for i in range(6)] for c in range(64)])
    P = np.vstack([pts, corners])
    tk, tl, cth, og = pair_params_float(*[P[:, c] for c in range(6)])
    return (I(tk.min(), tk.max()), I(tl.min(), tl.max()), I(cth.min(), cth.max()), I(og.min(), og.max()))


def pair_params_mvf(lo_c, hi_c):
    """MEAN-VALUE-FORM enclosure (sound up to float rounding): f(box) ⊆ f(centre) + Σ_a [∂_a f](box)·[-w_a, w_a].
    Two levels: the polynomial sub-expressions Δ_k, Δ_l (3x3 Gram determinants) and proj (<proj_k, proj_l>) are
    enclosed by their own mean-value forms (their gradients are linear/quadratic and naive interval arithmetic on
    them is tight); the partial derivatives of tau and cos(theta) are then evaluated by naive interval arithmetic
    from those tight sub-enclosures and multiplied by the half-widths.  Entries (g, gik, gjk, gil, gjl, gkl)."""
    lo_c = np.clip(np.asarray(lo_c, float), -1 + EPS, 1 - EPS); hi_c = np.clip(np.asarray(hi_c, float), -1 + EPS, 1 - EPS)
    mid = 0.5 * (lo_c + hi_c); half = 0.5 * (hi_c - lo_c)
    B = [I(a, b) for a, b in zip(lo_c, hi_c)]
    g, a, b, a2, b2, gkl = B
    gm, am, bm, a2m, b2m, gklm = [float(v) for v in mid]
    den2 = 1 - g.sq()
    def rad(grad, idxs): return sum(max(abs(gi.lo), abs(gi.hi)) * half[ix] for gi, ix in zip(grad, idxs))
    # Δ(a, b) = 1 - g² - a² - b² + 2 g a b, by mean value form
    def Delta_mvf(a, b, am, bm):
        f0 = 1 - gm * gm - am * am - bm * bm + 2 * gm * am * bm
        grad = [-2 * g + 2 * a * b, -2 * a + 2 * g * b, -2 * b + 2 * g * a]
        return f0, grad
    Dk0, gDk = Delta_mvf(a, b, am, bm); Dl0, gDl = Delta_mvf(a2, b2, a2m, b2m)
    Dk = I(Dk0 - rad(gDk, [0, 1, 2]), Dk0 + rad(gDk, [0, 1, 2])); Dl = I(Dl0 - rad(gDl, [0, 3, 4]), Dl0 + rad(gDl, [0, 3, 4]))
    if Dk.lo <= EPS or Dl.lo <= EPS or den2.lo <= EPS:
        return pair_params_oracle_free(lo_c, hi_c)             # degenerate box: crude bounds
    ck = (Dk / den2).sqrt(); cl = (Dl / den2).sqrt()
    one_g = 1 + g
    # n_k = 1 - (a + b)/(1 + g): each variable occurs once, so interval evaluation is the exact range (F4)
    nk = 1 - (a + b) / one_g; nl = 1 - (a2 + b2) / one_g          # F4 (small55rd): exact interval range, every variable once
    def grads_tau(a, b, c, Dv, n):
        dn_da = -1 / one_g; dn_dg = (a + b) / one_g.sq()
        dc_da = (g * b - a) / (c * den2); dc_db = (g * a - b) / (c * den2)
        dc_dg = ((-2 * g + 2 * a * b) * den2 + 2 * g * Dv) / (2 * c * den2.sq())
        return [dn_dg / c - n * dc_dg / c.sq(), dn_da / c - n * dc_da / c.sq(), dn_da / c - n * dc_db / c.sq()]
    gt_k = grads_tau(a, b, ck, Dk, nk); gt_l = grads_tau(a2, b2, cl, Dl, nl)
    # proj = (a a2 + b b2 - g (a b2 + b a2)) / (1 - g²), by mean value form
    pnum0 = am * a2m + bm * b2m - gm * (am * b2m + bm * a2m)
    proj0 = pnum0 / (1 - gm * gm)
    pnum = a * a2 + b * b2 - g * (a * b2 + b * a2)
    dproj = [(-(a * b2 + b * a2) * den2 + 2 * g * pnum) / den2.sq(), (a2 - g * b2) / den2, (b2 - g * a2) / den2, (a - g * b) / den2, (b - g * a) / den2]
    proj = I(proj0 - rad(dproj, [0, 1, 2, 3, 4]), proj0 + rad(dproj, [0, 1, 2, 3, 4]))
    num = gkl - proj
    dck = [((-2 * g + 2 * a * b) * den2 + 2 * g * Dk) / (2 * ck * den2.sq()), (g * b - a) / (ck * den2), (g * a - b) / (ck * den2)]
    dcl = [((-2 * g + 2 * a2 * b2) * den2 + 2 * g * Dl) / (2 * cl * den2.sq()), (g * b2 - a2) / (cl * den2), (g * a2 - b2) / (cl * den2)]
    cc = ck * cl
    gc = [(-dproj[0]) / cc - num * (dck[0] * cl + ck * dcl[0]) / cc.sq(),
          (-dproj[1]) / cc - num * dck[1] / (ck.sq() * cl),
          (-dproj[2]) / cc - num * dck[2] / (ck.sq() * cl),
          (-dproj[3]) / cc - num * dcl[1] / (ck * cl.sq()),
          (-dproj[4]) / cc - num * dcl[2] / (ck * cl.sq()),
          1 / cc]
    tk0, tl0, cth0, og0 = pair_params_float(*mid)
    tau_k = I(float(tk0) - rad(gt_k, [0, 1, 2]), float(tk0) + rad(gt_k, [0, 1, 2]))
    tau_l = I(float(tl0) - rad(gt_l, [0, 3, 4]), float(tl0) + rad(gt_l, [0, 3, 4]))
    r = rad(gc, [0, 1, 2, 3, 4, 5])
    cth = I(max(float(cth0) - r, -1.0), min(float(cth0) + r, 1.0))
    def capped(v): return I(max(v.lo, -TAUCAP), min(v.hi, TAUCAP))
    return capped(tau_k), capped(tau_l), cth, one_g


MVF_LEVELS = int(os.environ.get("SMALL55_MVF_LEVELS", "1"))
def pair_params_mvf_sub(lo_c, hi_c, levels=None):
    """pair_params_mvf on the 2^(6 levels) sub-boxes of the bisected cosine box, united (sound; the mean-value
    excess is second order in the sub-box width).  HELD: MVF_LEVELS."""
    levels = MVF_LEVELS if levels is None else levels
    lo_c = np.asarray(lo_c, float); hi_c = np.asarray(hi_c, float)
    boxes = [(lo_c, hi_c)]
    for _ in range(levels):
        nb = []
        for lo, hi in boxes:
            mid = 0.5 * (lo + hi)
            for c in range(64):
                l2 = np.array([mid[i] if (c >> i) & 1 else lo[i] for i in range(6)])
                h2 = np.array([hi[i] if (c >> i) & 1 else mid[i] for i in range(6)])
                nb.append((l2, h2))
        boxes = nb
    acc = None
    for lo, hi in boxes:
        r = pair_params_mvf(lo, hi)
        acc = r if acc is None else tuple(I(min(a.lo, b.lo), max(a.hi, b.hi)) for a, b in zip(acc, r))
    return acc


def pair_params_oracle_free(lo_c, hi_c):
    """crude but sound: tau in [-TAUCAP, TAUCAP], cos theta in [-1, 1] (used for degenerate boxes)."""
    return I(-TAUCAP, TAUCAP), I(-TAUCAP, TAUCAP), I(-1.0, 1.0), I(1 + lo_c[0], 1 + hi_c[0])


def V0(rho, tk, tl, th):
    """vol(B_rho minus the two caps) = vol - cap_k - cap_l + V2"""
    return vol(rho) - cap(rho, tk) - cap(rho, tl) + V2(rho, tk, tl, th)


class Parts:
    """box-uniform enclosure of the wall parts at one cap radius x: intervals vol, A, V2, V0 (V1 derived)."""
    __slots__ = ("V", "A", "v2", "v0")
    def __init__(self, V, A, v2, v0):
        self.V, self.A, self.v2, self.v0 = V, A, v2, v0
    @property
    def v1(self):
        lo = max(self.A.lo - 2 * self.v2.hi, self.V.lo - self.v0.hi - self.v2.hi, 0.0)
        hi = min(self.A.hi - 2 * self.v2.lo, self.V.hi - self.v0.lo - self.v2.lo)
        return I(lo, max(lo, hi))


def parts_enclosure_cell(x_lo, x_hi, tau_k, tau_l, cth, one_g):
    """F5 (small55rd): the parts over an x-CELL [x_lo, x_hi]: rho over [rho(x_lo), rho(x_hi)] and t_m = tau_m cos x over
    tau_m * [cos x_hi, cos x_lo], then the set-inclusion monotonicity of every part in (rho, t, theta) brackets the cell
    for every sign of tau (V0 alone is not monotone in x, so endpoint evaluation would not do)."""
    c = I(math.cos(x_hi), math.cos(x_lo))
    rho = I(math.sqrt(max(1 - 2 * c.hi * c.hi / max(one_g.lo, EPS), 0.0)), math.sqrt(max(1 - 2 * c.lo * c.lo / max(one_g.hi, EPS), 0.0)))
    if rho.hi <= 0.0:
        z = I(0.0); return Parts(z, z, z, z)
    return _parts_from(rho, tau_k * c, tau_l * c, tau_l, cth)


def _parts_from(rho, tk, tl, tau_l, cth):
    V = I(vol(rho.lo), vol(rho.hi))
    if tau_l.lo >= 1.5 * TAUCAP:                                # absent second point: one cut only
        A = I(cap(rho.lo, tk.hi), cap(rho.hi, tk.lo))
        z = I(0.0)
        v0 = I(V.lo - A.hi, V.hi - A.lo)
        return Parts(V, A, z, I(max(v0.lo, 0.0), v0.hi))
    A = I(cap(rho.lo, tk.hi) + cap(rho.lo, tl.hi), cap(rho.hi, tk.lo) + cap(rho.hi, tl.lo))
    th = I(math.acos(min(cth.hi, 1.0)), math.acos(max(cth.lo, -1.0)))
    v2 = I(V2(rho.lo, tk.hi, tl.hi, th.hi), V2(rho.hi, tk.lo, tl.lo, th.lo))
    v0 = I(V0(rho.lo, tk.lo, tl.lo, th.hi), V0(rho.hi, tk.hi, tl.hi, th.lo))
    v0 = I(max(v0.lo, V.lo - A.hi + v2.lo, 0.0), min(v0.hi, V.hi - A.lo + v2.hi))
    return Parts(V, A, v2, v0)


XBRACKET = os.environ.get("SMALL55_XBRACKET", "0") == "1"      # HELD: cell brackets (F5) instead of midpoint values

def parts_enclosure(x, tau_k, tau_l, cth, one_g):
    """At cap radius x: intervals for vol(B), A = cap_k + cap_l, V2 and V0 over all configurations whose wall
    parameters lie in the given intervals.  Monotonicity used (set inclusion): vol, caps increase in rho; caps
    decrease in t; V2 increases in rho, decreases in t_k, t_l; V0 = vol - A + V2 increases in rho, t_k, t_l; in theta
    V2 and V0 are non-increasing for every sign of t (reflection argument below).  V0 and V2 are enclosed JOINTLY
    (each evaluated at its own extremal parameter corner), which keeps the correlation that the termwise form
    vol - A + V2 loses."""
    c = math.cos(x)
    rho = I(math.sqrt(max(1 - 2 * c * c / max(one_g.lo, EPS), 0.0)), math.sqrt(max(1 - 2 * c * c / max(one_g.hi, EPS), 0.0)))
    if rho.hi <= 0.0:
        z = I(0.0); return Parts(z, z, z, z)
    tk = tau_k * c; tl = tau_l * c
    V = I(vol(rho.lo), vol(rho.hi))
    if tau_l.lo >= 1.5 * TAUCAP:                                # absent second point: one cut only
        A = I(cap(rho.lo, tk.hi), cap(rho.hi, tk.lo))
        z = I(0.0)
        v0 = I(V.lo - A.hi, V.hi - A.lo)
        return Parts(V, A, z, I(max(v0.lo, 0.0), v0.hi))
    A = I(cap(rho.lo, tk.hi) + cap(rho.lo, tl.hi), cap(rho.hi, tk.lo) + cap(rho.hi, tl.lo))
    th = I(math.acos(min(cth.hi, 1.0)), math.acos(max(cth.lo, -1.0)))
    # V2 is non-increasing in theta for EVERY sign of (t_k, t_l): for t_k, t_l >= 0 the two arcs of a slice have
    # half-widths <= pi/2 and overlap less as their centres separate; for t_l < 0 write B∩H_k∩H_l = (B∩H_k) minus
    # (B∩H_k∩H_l'), H_l' = {<w,-n_l> >= -t_l} (threshold -t_l > 0, normal at angle pi - theta), which is non-decreasing in
    # theta; for both negative, B∩H_k∩H_l = B minus (H_k' ∪ H_l') = vol - cap(-t_k) - cap(-t_l) + V2(-t_k, -t_l, theta).
    # Hence V0 = vol - A + V2 is non-increasing in theta as well, and no Lipschitz fallback is needed.
    v2 = I(V2(rho.lo, tk.hi, tl.hi, th.hi), V2(rho.hi, tk.lo, tl.lo, th.lo))
    v0 = I(V0(rho.lo, tk.lo, tl.lo, th.hi), V0(rho.hi, tk.hi, tl.hi, th.lo))
    v0 = I(max(v0.lo, V.lo - A.hi + v2.lo, 0.0), min(v0.hi, V.hi - A.lo + v2.hi))
    return Parts(V, A, v2, v0)


# ---------------------------------------------------------------- the rate kernels
def w2p(x):
    if x <= math.pi / 4: return D * (1 / math.cos(x)) ** D * math.tan(x)
    if x < math.pi / 2: return -D * (1 / math.sin(x)) ** D / math.tan(x)
    return 0.0

# A kernel is the linear form alpha_V vol + alpha_A A + alpha_2 V2 whose integral against K w2'(x) dx on (0, pi/2)
# plus (2 - K) times its value at pi/2 is d(functional)/d gamma_ij along the path (M units per radian, before /|S^4|).
#   V^0 = vol - A + V2,  V^1 = A - 2 V2,  V^2 = V2;  dG_1 <-> V^0, dG_2 <-> V^1 - V^0, dG_3 <-> V^2 - V^1.
#   M = -M_1                : -V^0 everywhere.
#   Psi_A = M - N_2/3       : band (psi < 0): -V^0 + (V^1 - V^0)/3;  elsewhere -V^0.
#   Psi_B = M + M_2/3 - P_3/3: band: -V^0 + (V^1 - V^0)/3;  supp psi_+ and pi/2: -V^0 + (V^1 - V^0)/3 - (V^2 - V^1)/3.
_V0 = (1.0, -1.0, 1.0); _V1 = (0.0, 1.0, -2.0); _V2 = (0.0, 0.0, 1.0); _VV = (1.0, 0.0, 0.0); _AA = (0.0, 1.0, 0.0)
def _lin(*terms):
    out = [0.0, 0.0, 0.0]
    for c, v in terms:
        for i in range(3): out[i] += c * v[i]
    return tuple(out)
# Each kernel: "half" = the form at pi/2 (weight 2-K), "regions" = list of (x_lo, x_hi, form) covering (0, pi/2)
# with weight K w2'(x) dx.  Forms are linear in (vol, A, V2).
#   Psi_G (layer LP, Theorem C'): kernel of (4/3)M2 + (2/3)M3 + 2M4 is -(4/3)V0 + (2/3)V1 - (4/3)V2 = -(4/3)V + 2A - 4V2;
#   the pair, triple and quadruple top layers add at pi/2: +(2/15)V - (3/5)A + (12/5)V2; on (0,pi/4): +(4/5)V2;
#   on (x_L, pi/2): +(8/5)V2 - (1/5)A  [from (2K/5)|w2'|(-4 V2 + A/2) = K w2' ((8/5) V2 - (1/5) A)].
_BASE_G = _lin((-4 / 3, _VV), (2, _AA), (-4, _V2))
KERNELS = {
    #   Xi (3-codes, one other point k: V0 = vol - cap_k, V1 = cap_k = A, V2 = 0): (2/3)(V1 - V0) + (1/3)(-V1) - (-V1 on S_+)
    #   = -(2/3) vol + A on the band, -(2/3) vol + 2A on S_+ and at pi/2.
    "Xi":   {"half": _lin((-2 / 3, _VV), (2, _AA)), "regions": [(0, XM, _lin((-2 / 3, _VV), (2, _AA))), (XM, math.pi / 2 - XM, _lin((-2 / 3, _VV), (1, _AA))), (math.pi / 2 - XM, math.pi / 2, _lin((-2 / 3, _VV), (2, _AA)))]},
    #   Xi' = Xi + (3/2) Phat_lo - (3/4) C_hi: the triple top layer's kernel is -A, so add -(3/2) A at pi/2 and on
    #   [0, x_-], and -(3/4) A on [pi/2 - x_-, pi/2]:  pi/2 and [0,x_-]: -(2/3) vol + (1/2) A; band: -(2/3) vol + A;
    #   upper window: -(2/3) vol + (5/4) A.
    "Xi2":  {"half": _lin((-2 / 3, _VV), (1 / 2, _AA)), "regions": [(0, XM, _lin((-2 / 3, _VV), (1 / 2, _AA))), (XM, math.pi / 2 - XM, _lin((-2 / 3, _VV), (1, _AA))), (math.pi / 2 - XM, math.pi / 2, _lin((-2 / 3, _VV), (5 / 4, _AA)))]},
    #   Xi_G (3-codes): M_2 part (2/3)(2A - vol) everywhere; the top layer's kernel is -A with coefficients (11/15) at pi/2,
    #   (14/15) on [0,pi/4], -(1/3) on [pi/4,x_L] (as |w2'|, i.e. +(1/3) against w2'), -(2/15) on [x_L,pi/2]:
    #   pi/2: -(2/3)vol + (3/5)A; [0,pi/4]: -(2/3)vol + (2/5)A; [pi/4,x_L]: -(2/3)vol + A; [x_L,pi/2]: -(2/3)vol + (6/5)A.
    "XiG":  {"half": _lin((-2 / 3, _VV), (3 / 5, _AA)), "regions": [(0, math.pi / 4, _lin((-2 / 3, _VV), (2 / 5, _AA))), (math.pi / 4, XL, _lin((-2 / 3, _VV), (1, _AA))), (XL, math.pi / 2, _lin((-2 / 3, _VV), (6 / 5, _AA)))]},
    "M":    {"half": _lin((-1, _V0)), "regions": [(0, math.pi / 2, _lin((-1, _V0)))]},
    "PsiA": {"half": _lin((-1, _V0)), "regions": [(0, XM, _lin((-1, _V0))), (XM, math.pi / 2 - XM, _lin((-4 / 3, _V0), (1 / 3, _V1))), (math.pi / 2 - XM, math.pi / 2, _lin((-1, _V0)))]},
    "PsiB": {"half": _lin((-4 / 3, _V0), (2 / 3, _V1), (-1 / 3, _V2)),
             "regions": [(0, XM, _lin((-4 / 3, _V0), (2 / 3, _V1), (-1 / 3, _V2))), (XM, math.pi / 2 - XM, _lin((-4 / 3, _V0), (1 / 3, _V1))),
                         (math.pi / 2 - XM, math.pi / 2, _lin((-4 / 3, _V0), (2 / 3, _V1), (-1 / 3, _V2)))]},
    "PsiG": {"half": _lin((1, _BASE_G), (2 / 15, _VV), (-3 / 5, _AA), (12 / 5, _V2)),
             "regions": [(0, math.pi / 4, _lin((1, _BASE_G), (4 / 5, _V2))), (math.pi / 4, XL, _BASE_G),
                         (XL, math.pi / 2, _lin((1, _BASE_G), (8 / 5, _V2), (-1 / 5, _AA)))]},
}

def _lin_bounds(coefs, ivs):
    lo = hi = 0.0
    for c, iv in zip(coefs, ivs):
        if c >= 0: lo += c * iv.lo; hi += c * iv.hi
        else: lo += c * iv.hi; hi += c * iv.lo
    return lo, hi

def form_bounds(coef, P):
    """bounds of the form aV vol + aA A + a2 V2 over the parts enclosure P, as the best of three equivalent
    representations: (vol, A, V2); (V0, V1, V2) with V0 = vol - A + V2, V1 = A - 2 V2; (vol, V0, V2) with A = vol - V0 + V2
    ... i.e. aV vol + aA A + a2 V2 = aV V0 + (aV + aA) V1 + (aV + 2 aA + a2) V2 = (aV + aA) vol - aA V0 + (aA + a2) V2."""
    aV, aA, a2 = coef
    b1 = _lin_bounds((aV, aA, a2), (P.V, P.A, P.v2))
    b2 = _lin_bounds((aV, aV + aA, aV + 2 * aA + a2), (P.v0, P.v1, P.v2))
    b3 = _lin_bounds((aV + aA, -aA, aA + a2), (P.V, P.v0, P.v2))
    return max(b1[0], b2[0], b3[0]), min(b1[1], b2[1], b3[1])

_XCELLS = None
def _xcells():
    """NX cells on [0, pi/2] refined so that no cell straddles a kernel-region boundary or pi/4 (where w2' jumps)."""
    global _XCELLS
    if _XCELLS is None or _XCELLS[0] != NX:
        br = {0.0, math.pi / 2, math.pi / 4, XM, math.pi / 2 - XM, XL}
        xs = sorted(set(np.linspace(0.0, math.pi / 2, NX + 1).tolist()) | br)
        _XCELLS = (NX, [(0.5 * (a + b), b - a) for a, b in zip(xs[:-1], xs[1:])])
    return _XCELLS[1]

def rate_lower_bound(which, params):
    """LOWER bound on d(functional)/d gamma_ij (M units per radian) uniformly over the configurations whose wall
    parameters lie in `params` = (tau_k, tau_l, cos theta, 1+g) intervals.  A negative value is a loss rate."""
    tau_k, tau_l, cth, one_g = params
    ker = KERNELS[which]
    P = parts_enclosure(math.pi / 2, tau_k, tau_l, cth, one_g)
    total = (2 - K) * form_bounds(ker["half"], P)[0]
    for xm, dx in _xcells():
        form = next(f for (a, b, f) in ker["regions"] if a <= xm < b)
        if XBRACKET:
            P = parts_enclosure_cell(xm - 0.5 * dx, xm + 0.5 * dx, tau_k, tau_l, cth, one_g)
            w = K * (so.w2(np.array([min(xm + 0.5 * dx, math.pi / 2 - 1e-12)]), D)[0] - so.w2(np.array([xm - 0.5 * dx]), D)[0])   # exact int K w2' over the cell
        else:
            P = parts_enclosure(xm, tau_k, tau_l, cth, one_g)
            w = K * w2p(xm) * dx
        lo, hi = form_bounds(form, P)
        total += w * (lo if w >= 0 else hi)
    return total / S4

PSUB = int(os.environ.get("SMALL55_PSUB", "1"))
def rate_lower_bound_sub(which, params, n=None):
    """min over an n x n x n subdivision of the (tau_k, tau_l, cos theta) parameter box of rate_lower_bound: a
    configuration has ONE value of each wall parameter for every x, so the per-x enclosure loses the correlation
    across x and across terms; subdividing the parameter box recovers it (the bound converges to the true minimum
    over the parameter box as n grows).  HELD: PSUB."""
    n = PSUB if n is None else n
    tau_k, tau_l, cth, one_g = params
    if n <= 1:
        return rate_lower_bound(which, params)
    def cells(iv):
        e = np.linspace(iv.lo, iv.hi, n + 1)
        return [I(a, b) for a, b in zip(e[:-1], e[1:])]
    best = math.inf
    for a in cells(tau_k):
        for b in cells(tau_l):
            for c in cells(cth):
                best = min(best, rate_lower_bound(which, (a, b, c, one_g)))
    return best


def rate_lower_bound_floored(which, params):
    """max of the enclosure bound and the CRUDE bound that frees tau and theta (only the pair's own angle g is used),
    both valid lower bounds; the crude one is Theorem A's q-hat generalised to the layer kernels and wins on wide boxes."""
    crude = rate_lower_bound(which, (I(-TAUCAP, TAUCAP), I(-TAUCAP, TAUCAP), I(-1.0, 1.0), params[3]))
    return max(rate_lower_bound_sub(which, params), crude)


def rate_at(which, entries):
    """the exact derivative at one configuration (degenerate intervals); entries in the pair order above."""
    return rate_lower_bound(which, pair_params_interval(*[I(v) for v in entries]))


def triple_entry_boxes(lo_c, hi_c):
    """for a 3-code (pairs (0,1),(0,2),(1,2)): per pair (i,j) the entry box (g_ij, g_ik, g_jk) with the third point k;
    the 'l' entries are set to a point far away (tau_l = +inf, no second cut): returned in the 6-entry layout with
    g_il = g_jl = -1+EPS placeholders handled by TAU_L_INF."""
    P = so.pairs(3); idx = {p: n for n, p in enumerate(P)}
    def e(a, b): return idx[(min(a, b), max(a, b))]
    out = []
    for (i, j) in P:
        k = [m for m in range(3) if m not in (i, j)][0]
        order = [e(i, j), e(i, k), e(j, k)]
        out.append((lo_c[order], hi_c[order]))
    return out


def params_3code(lo3, hi3, oracle=True):
    """wall parameters of a 3-code pair: (tau_k, tau_l = +inf, cos theta = 0 (irrelevant), 1+g)."""
    lo6 = np.array([lo3[0], lo3[1], lo3[2], -0.5, -0.5, 0.0]); hi6 = np.array([hi3[0], hi3[1], hi3[2], -0.5, -0.5, 0.0])
    tk, tl, cth, og = pair_params_oracle(lo6, hi6) if oracle else pair_params_mvf_sub(lo6, hi6)
    return (tk, I(ABSENT), I(0.0), og)


def pair_entry_boxes(lo_c, hi_c, k=4):
    """for each pair (i,j) of a k-code, the 6-entry cosine box (g_ij, g_ik, g_jk, g_il, g_jl, g_kl) with {k,l} the
    other two points (k = 4 only).  lo_c/hi_c are cosine boxes indexed like so.pairs(k)."""
    P = so.pairs(k); idx = {p: n for n, p in enumerate(P)}
    def e(a, b): return idx[(min(a, b), max(a, b))]
    out = []
    for (i, j) in P:
        kk, ll = [m for m in range(k) if m not in (i, j)]
        order = [e(i, j), e(i, kk), e(j, kk), e(i, ll), e(j, ll), e(kk, ll)]
        out.append((lo_c[order], hi_c[order]))
    return out
