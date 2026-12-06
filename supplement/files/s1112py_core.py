#!/usr/bin/env python3
r"""s1112py_core.py -- lane s1112py: the evaluator core of the independent S.11 / S.12 checker.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06. Brief chain/mailbox/briefs/20261206-1310-s1112py-brief.md.

Independent of the generators (lean/cert-gen-k4, lean/cert-gen-p55) and of the Lean evaluator: nothing is
imported or copied from them. Arithmetic: python-flint arb/acb balls (outward rounding by construction);
no float enters any certified quantity.

THE REDUCTION (paper notation, Appendix B).  F = (f_1..f_4) unit vectors spanning <= R^4 inside R^d.
For u uniform on S^{d-1}, its projection y onto R^4 has density prop. (1-|y|^2)^{(d-6)/2}; write
y = r s, s uniform on S^3, r with density r^3 (1-r^2)^{(d-6)/2} / Z_d.  Then cos angle(u, f_i) =
r <s, f_i>, so for a layer functional  M_j^phi(F) = int phi(beta_{F,j}) 1[beta_{F,j} < pi/2] d omega,
    M_j^phi(F) = E_s[ Phi(c_(j)(s)) ],   Phi(c) = E_r[ phi(arccos(r c)) ] (c > 0), 0 (c <= 0),
c_(j)(s) the j-th largest <s, f_i>.  In the S^3 angle theta of the j-th nearest point,
    d/dtheta sigma{theta_j <= theta} = sum_i s(theta) [a_{i,>=j-1}(theta) - a_{i,>=j}(theta)],
    s(theta) = sin^2 theta / (2 pi^2),
where a_{i,>=m}(theta) is the AREA (of S^2, total 4 pi) of the set of unit w in f_i^perp such that the
point cos(theta) f_i + sin(theta) w lies in at least m of the other three caps of radius theta; that
point lies in cap(f_k, theta) iff <w, fhat_k> >= tau_k = cot(theta) tan(gamma_ik / 2), fhat_k the unit
projection of f_k on f_i^perp.  a_{i,>=0} = 4 pi.  Each a_{i,>=m} is NON-DECREASING in theta (every
tau_k decreases), which is what the bracket below uses.

The areas come from the cap INTERSECTION areas on S^2 (single caps, lenses, the triple) by
inclusion-exclusion; the intersections by Gauss-Bonnet on circle arcs (area = 2 pi [nonempty]
- sum of exterior angles - sum cos(r_k) * central angle of the arcs of circle k).

THE BRACKET.  For a kernel kappa(theta) and non-decreasing a >= 0 on a cell [t_k, t_{k+1}]:
    a(t_k) P_k - a(t_{k+1}) N_k  <=  int_cell kappa a  <=  a(t_{k+1}) P_k - a(t_k) N_k,
for ANY N_k >= int_cell kappa^- with P_k = W_k + N_k, W_k = int_cell kappa.  The weights W_k are
computed once per grid by acb.integral (rigorous) after the substitution y = r cos theta, which makes
the r-integral elementary:  W = (1/(2 pi^2 Z_d)) int_y phi(arccos y) y^{d-3} J_d dy,
J_d = int t^2 (t_y^2 - t^2)^{(d-6)/2} dt over t = tan theta in the cell with t <= t_y = sqrt(1-y^2)/y.
"""
import hashlib
import os

import flint
from flint import arb, acb

PREC = 96
flint.ctx.prec = PREC

PI = arb.pi()
TWO_PI = 2 * PI
FOUR_PI = 4 * PI
TOL = arb(2) ** -70
SCALE = 48  # dyadic data scale: integers mean n * 2^-48


class Ambiguous(Exception):
    """A predicate could not be decided on the balls at hand (the caller shifts the node)."""


def src_hash(paths):
    h = hashlib.sha256()
    for p in sorted(paths):
        with open(p, "rb") as f:
            h.update(os.path.basename(p).encode() + b"\0" + f.read())
    return h.hexdigest()[:16]


def dy(n):
    """The dyadic n * 2^-48 as an exact arb."""
    return arb(n) * arb(2) ** (-SCALE)


def lt(a, b):
    """Decided a < b; raise Ambiguous if the balls do not decide it."""
    if a < b:
        return True
    if a >= b:
        return False
    raise Ambiguous("lt")


def hull(a, b):
    return a.union(b)


def acos_safe(z):
    """arccos of a ball that must lie inside [-1, 1]."""
    if z > 1 or z < -1:
        raise ValueError("acos domain")
    if not (z <= 1 and z >= -1):
        raise Ambiguous("acos")
    return z.acos()


def sqrt_nn(z):
    return z.nonnegative_part().sqrt()


def angle_from_cs(y, x):
    """The angle in [0, pi] with (sin, cos) proportional to (y, x), y >= 0 known."""
    if x > 0:
        return (y / x).atan()
    if x < 0:
        return PI - (y / (-x)).atan()
    if y > 0:
        return PI / 2 - (x / y).atan()
    raise Ambiguous("angle")


# ---------------------------------------------------------------- constants of the paper

def K_const(d):
    """K_d = sqrt(pi) Gamma((d+1)/2) / Gamma(d/2 + 1)  (lem:constants (a))."""
    return PI.sqrt() * (arb(d + 1) / 2).gamma() / (arb(d) / 2 + 1).gamma()


def Z_const(d):
    """Z_d = int_0^1 r^3 (1-r^2)^{(d-6)/2} dr = B(2, (d-4)/2) / 2."""
    a = arb(d - 4) / 2
    return (arb(2).gamma() * a.gamma() / (a + 2).gamma()) / 2


def x_minus(d):
    """x_- in (0, pi/4) with cos x_- = (K_d / 2)^{1/d}."""
    return ((K_const(d) / 2) ** (arb(1) / d)).acos()


# ---------------------------------------------------------------- S^2 cap-intersection areas (Gauss-Bonnet)

EMPTY, FULL, ARC = 0, 1, 2


def arc_inside(ck, sk, cl, sl, cdel, sdel):
    """The set of circle k (cap of radius r_k: cos ck, sin sk) inside cap l (cos cl, sin sl), centres at
    angle del (cos cdel, sin sdel).  Returns (EMPTY|FULL, None) or (ARC, half-angle at c_k)."""
    # caps by cosines: circles cross iff |r_k - r_l| < del < r_k + r_l.
    # cos(r_k + r_l) = ck cl - sk sl ; cos(r_k - r_l) = ck cl + sk sl
    c_sum = ck * cl - sk * sl
    c_dif = ck * cl + sk * sl
    if not lt(c_sum, cdel):          # del >= r_k + r_l : disjoint caps
        return EMPTY, None
    if not lt(cdel, c_dif):          # del <= |r_k - r_l| : one cap inside the other
        # FULL iff cap k inside cap l, i.e. r_k <= r_l  (cos r_k >= cos r_l)
        if lt(cl, ck):
            return FULL, None
        if lt(ck, cl):
            return EMPTY, None
        raise Ambiguous("equal radii nested")
    z = (cl - cdel * ck) / (sdel * sk)
    return ARC, acos_safe(z)


def vertex_angle(ck, sk, cl, sl, cdel):
    """Exterior angle at a crossing of circles k and l (the angle of the triangle c_k c_l p at p)."""
    return acos_safe((cdel - ck * cl) / (sk * sl))


def arcs_meet(a, b, D):
    """Pieces of [-a, a] meet [D-b, D+b] on the circle (0 <= D <= pi, 0 <= a, b < pi): a list of
    (length, left_type, right_type), type 0 = end of the first arc, 1 = of the second."""
    out = []
    for shift in (0, -2):
        lo2 = D - b + shift * PI
        hi2 = D + b + shift * PI
        if shift == -2 and not lt(-a, hi2):
            continue
        if shift == 0 and not lt(lo2, a):
            continue
        if lt(-a, lo2):
            L, lt_ = lo2, 1
        else:
            L, lt_ = -a, 0
        if lt(hi2, a):
            R, rt_ = hi2, 1
        else:
            R, rt_ = a, 0
        if not lt(L, R):
            continue
        out.append((R - L, lt_, rt_))
    return out


def region_area(S, cos_r, sin_r, cdel, sdel, Delta):
    """Area of the intersection of the caps in S (a tuple of indices, |S| <= 3), by Gauss-Bonnet.
    cos_r/sin_r: per cap; cdel/sdel[k][l]: centre separations; Delta[k]: angle at c_k between c_l, c_m
    (the other two of a triple).  Every cap must be non-empty (radius in (0, pi/2])."""
    total_arc = arb(0)
    ext = arb(0)
    nonempty = False
    for k in S:
        others = [l for l in S if l != k]
        sets = []
        for l in others:
            kind, al = arc_inside(cos_r[k], sin_r[k], cos_r[l], sin_r[l], cdel[k][l], sdel[k][l])
            sets.append((kind, al, l))
        if any(s[0] == EMPTY for s in sets):
            continue
        arcs = [s for s in sets if s[0] == ARC]
        if not arcs:                                  # the whole circle k is inside the others
            theta, ends = TWO_PI, []
        elif len(arcs) == 1:
            al, l = arcs[0][1], arcs[0][2]
            theta, ends = 2 * al, [l, l]
        else:
            (_, a, l), (_, b, m) = arcs
            pieces = arcs_meet(a, b, Delta[k])
            theta = arb(0)
            ends = []
            for length, t1, t2 in pieces:
                theta += length
                ends += [(l, m)[t1], (l, m)[t2]]
        if theta > 0:
            nonempty = True
        elif not theta == 0:
            raise Ambiguous("theta sign")
        total_arc += cos_r[k] * theta
        for l in ends:
            ext += vertex_angle(cos_r[k], sin_r[k], cos_r[l], sin_r[l], cdel[k][l]) / 2
    if not nonempty:
        return arb(0)
    return TWO_PI - ext - total_arc


class PointFrame:
    """The S^2 data at point i of a 4-tuple: the three other centres fhat_k on f_i^perp (their
    separations and the triangle angles, theta-independent) and tan(gamma_ik / 2)."""

    def __init__(self, G, i):
        self.others = [k for k in range(4) if k != i]
        o = self.others
        sg = {k: sqrt_nn(1 - G[i][k] ** 2) for k in o}
        if not all(sg[k] > 0 for k in o):
            raise ValueError("coincident points")
        self.tanhalf = [sqrt_nn((1 - G[i][k]) / (1 + G[i][k])) for k in o]
        n = len(o)
        self.cdel = [[None] * n for _ in range(n)]
        self.sdel = [[None] * n for _ in range(n)]
        for a in range(n):
            for b in range(n):
                if a == b:
                    continue
                k, l = o[a], o[b]
                c = (G[k][l] - G[i][k] * G[i][l]) / (sg[k] * sg[l])
                self.cdel[a][b] = c
                self.sdel[a][b] = sqrt_nn(1 - c ** 2)
        c01, c02, c12 = self.cdel[0][1], self.cdel[0][2], self.cdel[1][2]
        det = 1 - c01 ** 2 - c02 ** 2 - c12 ** 2 + 2 * c01 * c02 * c12
        sq = sqrt_nn(det)
        self.Delta = [angle_from_cs(sq, c12 - c01 * c02),
                      angle_from_cs(sq, c02 - c01 * c12),
                      angle_from_cs(sq, c01 - c02 * c12)]

    def layers(self, cot_t):
        """(a_{>=1}, a_{>=2}, a_{>=3}) at the node with cot(theta) = cot_t."""
        tau = [cot_t * th for th in self.tanhalf]
        live = []
        for k in range(3):
            if tau[k] < 1:
                live.append(k)
            elif not tau[k] >= 1:
                raise Ambiguous("tau ~ 1")
        cos_r = tau
        sin_r = [sqrt_nn(1 - t ** 2) if k in live else None for k, t in enumerate(tau)]
        cap = {k: TWO_PI * (1 - tau[k]) for k in live}
        lens = {}
        for x in range(len(live)):
            for y in range(x + 1, len(live)):
                k, l = live[x], live[y]
                lens[(k, l)] = region_area((k, l), cos_r, sin_r, self.cdel, self.sdel, self.Delta)
        tri = region_area((0, 1, 2), cos_r, sin_r, self.cdel, self.sdel, self.Delta) if len(live) == 3 else arb(0)
        S1 = sum(cap.values(), arb(0))
        S2 = sum(lens.values(), arb(0))
        return (S1 - S2 + tri, S2 - 2 * tri, tri)


# ---------------------------------------------------------------- the tuple F from shipped dyadic vectors

def gram_of_rows(X):
    """X: 16 ints (four rows of R^4 at scale 2^48).  Gram of the unit vectors x_i / |x_i| (exact
    integer dot products, one sqrt each)."""
    rows = [X[4 * i:4 * i + 4] for i in range(4)]
    dots = [[sum(rows[i][t] * rows[j][t] for t in range(4)) for j in range(4)] for i in range(4)]
    nrm = [arb(dots[i][i]).sqrt() for i in range(4)]
    G = [[arb(1) if i == j else arb(dots[i][j]) / (nrm[i] * nrm[j]) for j in range(4)] for i in range(4)]
    return G, dots


# ---------------------------------------------------------------- the charge of lem:box-ineq

def qhat_charge(d, a, h):
    """An enclosure of int_a^h qhat_d, qhat_d = [(2-K) + K (2cos g/(1+cos g))_+^{d/2}] / (2 pi), with
    the constant branch continued beyond pi (only raises the charge).  a, h arb with 0 <= a <= h."""
    K = K_const(d)
    base = (2 - K) * (h - a)
    half = PI / 2
    if a < half:
        hh = h if h < half else half
        if not (h < half or h >= half):
            raise Ambiguous("h ~ pi/2")
        # t = tan(g/2) = sin(phi): int (1-t^2)^{d/2} 2/(1+t^2) dt = int 2 cos^{d+1} phi / (1 + sin^2 phi)
        pa = (a / 2).tan().asin()
        ph = (hh / 2).tan().asin() if hh is not half else half
        f = lambda z, _: 2 * z.cos() ** (d + 1) / (1 + z.sin() ** 2)
        I = acb.integral(f, pa, ph).real
        base += K * I
    elif not a >= half:
        raise Ambiguous("a ~ pi/2")
    return base / TWO_PI


# ---------------------------------------------------------------- weights

def _asin_an(z, an):
    """asin, honouring the analytic flag (branch cuts (-inf, -1] and [1, inf))."""
    if an:
        r = z.real
        if r.upper() >= 1 or r.lower() <= -1:
            return acb(arb.nan())
    return z.asin()


def _Jy(d, t1, t2, y, an, upper_is_ty):
    """y^{d-3} * int_{t1}^{t2} t^2 (ty^2 - t^2)^{(d-6)/2} dt with ty = sqrt(1-y^2)/y, written so that it is
    regular at y = 0 (t1 <= t2 <= ty; t2 = ty when upper_is_ty)."""
    one = 1 - y * y
    if d == 6:
        top = one.sqrt(analytic=an) ** 3 / 3 if upper_is_ty else y ** 3 * t2 ** 3 / 3
        return top - y ** 3 * t1 ** 3 / 3
    def sq(t):
        return (1 - y * y * (1 + t * t)).sqrt(analytic=an)
    def asn(t):
        return _asin_an(t * y / one.sqrt(analytic=an), an)
    if d == 5:
        F = lambda t: (one / 2) * asn(t) - (t * y / 2) * sq(t)
        Fty = (PI / 4) * one
    elif d == 7:
        F = lambda t: (t * y / 8) * (2 * t * t * y * y - one) * sq(t) + (one * one / 8) * asn(t)
        Fty = (PI / 16) * one * one
    else:
        raise ValueError(d)
    top = Fty if upper_is_ty else F(t2)
    if t1 == 0:
        return top
    return top - F(t1)


def phi_of_y(kind, d, K, xm):
    """phi(arccos y) for y in (0, 1]: kind 'psi' -> 2 - K w_2, 'psip' -> max(psi, 0).
    Returned as a function on acb with its analytic breakpoints in y."""
    r2 = arb(2).sqrt() / 2
    cxm, sxm = xm.cos(), xm.sin()

    def w_hi(y, an):    # y >= 1/sqrt2 : sec^d
        return y ** (-d)

    def w_lo(y, an):    # y <= 1/sqrt2 : csc^d = (1-y^2)^{-d/2}
        u = 1 - y * y
        if d % 2 == 0:
            return u ** (-(d // 2))
        return u.sqrt(analytic=an) ** (-d)

    if kind == "psi":
        pieces = [(arb(0), r2, lambda y, an: 2 - K * w_lo(y, an)), (r2, arb(1), lambda y, an: 2 - K * w_hi(y, an))]
    elif kind == "psip":
        zero = lambda y, an: acb(0)
        pieces = [(arb(0), sxm, lambda y, an: 2 - K * w_lo(y, an)), (sxm, cxm, zero),
                  (cxm, arb(1), lambda y, an: 2 - K * w_hi(y, an))]
    else:
        raise ValueError(kind)
    return pieces


def cell_weight(kind, d, th_a, th_b, pieces=None):
    """W = int_{th_a}^{th_b} Phi(cos th) sin^2 th / (2 pi^2) d th  (rigorous ball), 0 <= th_a < th_b <= pi/2."""
    K = K_const(d)
    Z = Z_const(d)
    if pieces is None:
        pieces = phi_of_y(kind, d, K, x_minus(d))
    # th_a == 0 and th_b == pi/2 are passed as None (exact ends).
    ta = arb(0) if th_a is None else th_a.tan()
    ca = arb(1) if th_a is None else th_a.cos()
    top = th_b is None
    cb = arb(0) if top else th_b.cos()
    tb = None if top else th_b.tan()
    total = arb(0)
    # y in [0, cb]: t from ta to tb (tb <= ty);  y in [cb, ca]: t from ta to ty.
    for (y0, y1, ph) in pieces:
        for (u0, u1, upper_is_ty) in ((arb(0), cb, False), (cb, ca, True)):
            if top and not upper_is_ty:
                continue
            if not (y0 > u0 or y0 <= u0) or not (y1 < u1 or y1 >= u1):
                raise Ambiguous("weight breakpoints")
            lo = y0 if y0 > u0 else u0
            hi = y1 if y1 < u1 else u1
            if not lt(lo, hi):
                continue

            def f(y, an, ph=ph, upper_is_ty=upper_is_ty):
                t2 = None if upper_is_ty else acb(tb)
                return ph(y, an) * _Jy(d, acb(ta), t2, y, an, upper_is_ty)
            total += acb.integral(f, lo, hi, abs_tol=TOL, rel_tol=TOL).real
    return total / (2 * PI ** 2 * Z)


def phi_point(d, c, kind="psi"):
    """Phi(c) at a ball c with 0 < c < 1/sqrt2 (single branch: every y = r c < 1/sqrt2), u-form."""
    K = K_const(d)
    Z = Z_const(d)
    if not c * c < arb(1) / 2:
        raise ValueError("phi_point needs c < 1/sqrt2")
    def f(u, an):
        s = u.sin()
        v = 1 - c * c * s * s
        w = v ** (-(d // 2)) if d % 2 == 0 else v.sqrt(analytic=an) ** (-d)
        g = 2 - K * w
        if kind == "psip":
            raise ValueError("psip not needed here")
        return g * s ** 3 * u.cos() ** (d - 5)
    return acb.integral(f, 0, PI / 2).real / Z


def q_mass(d, u0, u1):
    """int_{u0}^{u1} sin^3 u cos^{d-5} u du (exact antiderivative in v = cos u)."""
    F = lambda v: v ** (d - 4) / (d - 4) - v ** (d - 2) / (d - 2)
    return F(u0.cos()) - F(u1.cos())


def g_val(d, y, K):
    """phi(arccos y) = 2 - K w_2 for the psi kernel, real ball y in [0, 1]."""
    if y * y >= arb(1) / 2:
        return 2 - K * y ** (-d)
    if y * y <= arb(1) / 2:
        return 2 - K * (1 - y * y).sqrt() ** (-d)
    return hull(2 - K * y ** (-d), 2 - K * (1 - y * y).sqrt() ** (-d))


def phi_upper_on(d, c1, c2, M=256):
    """An upper bound of Phi_psi(c) over c in [c1, c2] (0 < c1 < c2 <= 1): g is decreasing then
    increasing in y, so its max over a y-interval is at an end; sum over M u-pieces."""
    K = K_const(d)
    Z = Z_const(d)
    tot = arb(0)
    for m in range(M):
        u0 = PI / 2 * m / M
        u1 = PI / 2 * (m + 1) / M
        ylo, yhi = c1 * u0.sin(), c2 * u1.sin()
        gm = g_val(d, ylo, K).max(g_val(d, yhi, K))
        tot += gm * q_mass(d, u0, u1)
    return (tot / Z).upper()


# ---------------------------------------------------------------- grids, node runs, the bracket

THETA_S = arb(3) / 10        # below theta_s every a_{i,>=m} vanishes for the tuples of S.11/S.12 (checked per leaf)


def grid_nodes(N):
    """theta_s + k (pi/2 - theta_s) / N, k = 0..N; the last node is pi/2 (None marks it as exact)."""
    return [THETA_S + (PI / 2 - THETA_S) * k / N for k in range(N)] + [None]


def node_cot(th):
    return arb(0) if th is None else th.cot()


def layer_bracket_at(frame, th, eps=arb(2) ** -30):
    """(lo, hi) enclosures of (a1, a2, a3) at node th; on an undecided predicate use monotonicity in
    theta: a(th - eps) <= a(th) <= a(th + eps)."""
    try:
        v = frame.layers(node_cot(th))
        return [x.lower() for x in v], [x.upper() for x in v]
    except Ambiguous:
        pass
    t = PI / 2 if th is None else th
    for k in range(1, 6):
        e = eps * (3 ** k)
        try:
            lo = frame.layers((t - e).cot())
            hi = frame.layers((t + e).cot()) if th is not None else None
        except Ambiguous:
            continue
        L = [x.lower() for x in lo]
        H = [x.upper() for x in hi] if hi is not None else [FOUR_PI.upper()] * 3
        return L, H
    raise Ambiguous("node %s" % t)


def bracket(W, Nn, alo, ahi):
    """Lower and upper bounds of sum_k int_cell kappa a for non-decreasing a >= 0 with node enclosures
    a_k in [alo[k], ahi[k]]; W[k] = int_cell kappa (ball), Nn[k] >= int_cell kappa^- (arb, upper end used)."""
    lo = arb(0)
    hi = arb(0)
    for k in range(len(W)):
        P = W[k] + Nn[k]
        lo += alo[k] * P - ahi[k + 1] * Nn[k]
        hi += ahi[k + 1] * P - alo[k] * Nn[k]
    return lo.lower(), hi.upper()
