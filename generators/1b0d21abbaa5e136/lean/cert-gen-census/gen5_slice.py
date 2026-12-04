#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5_slice.py -- lane gen5, 2026-10-09.  STATUS: LIVE.

The ONE general per-node union evaluator at d = 5: a certified LOWER bound on
    G_F(x) = omega_5( union_i cap(f_i, x) ),   F = (f_1, ..., f_k) in S^4, k <= 7,
written from `lem:slice` (paper/tex/appB-lemmas.tex, pass 6a) applied twice along the coordinate axes e_1, e_2
(S^4 -> S^3 -> S^2), with panel lower bounds and an exact Gauss--Bonnet leaf on S^2.  Consumed by gen5_census.py as
the floor G_{f_A}(x_i) of `lem:contraction-bound` (|A| <= 5 under `lem:Cprime`, |A| in {6, 7} under
`thm:csikos-union`).

Targets are RATIONAL vectors f_i in Q^5 (not unit-normalised); admission <f_i, f_j> >= cos g_ij is checked EXACTLY in Q
(`admit`: cos g_ij = (rho_i^2 + rho_j^2 - 4)/(2 rho_i rho_j), squared form, rho^2 rational), pairwise distinctness too.

Slicing (lem:slice (ii)).  u = s e_1 + sqrt(1 - s^2) v, s = cos t.  cap(f_i/|f_i|, x) = {<u, f_i> >= |f_i| cos x} meets the
slice in {v in S^3 : <v, f_i'> >= T_i(t)},  T_i(t) = (|f_i| cos x - f_i1 cos t)/sin t,  f_i' = (f_i2, .., f_i5).
Second slice, v = s' e_2 + sqrt(1 - s'^2) w:  {w in S^2 : <w, f_i''> >= T_i'(t')},  T_i' = (T_i - f_i2 cos t')/sin t',
f_i'' = (f_i3, f_i4, f_i5); on S^2 this is the cap about f_i''/|f_i''| with cosine threshold tau_i = T_i'/|f_i''|.
A cap SHRINKS as its threshold grows, so over a panel [t_a, t_b] x [t'_a, t'_b] the union of the slice caps with the
LARGEST thresholds is a lower bound for every slice in the panel; the panel's weight is lambda_5 x lambda_4 (lem:slice (i),
lambda_n([cos t_b, cos t_a]) = C_n(t_b) - C_n(t_a)), and the sum over panels is the certified lower bound.
    Threshold maxima: T(t) = (alpha - beta cos t)/sin t has derivative (beta - alpha cos t)/sin^2 t, one critical point
    cos t* = beta/alpha, a MINIMUM when alpha > 0 and a MAXIMUM when alpha < 0, with value sign(alpha) sqrt(alpha^2 - beta^2).
    At level 1 alpha = |f_i| cos x >= 0, so the maximum over a panel is at an endpoint; at level 2 alpha = T_i may be
    negative, and the critical value is added to the candidates whenever alpha < 0 and |beta| < |alpha| (a superset of
    candidates is safe for a maximum).  A panel end where sin t = 0 gives +inf (empty slice cap, sound) unless the
    numerator is certainly negative, in which case that end gives -inf and the other end carries the maximum.
    Panels: an ADAPTIVE quadtree in (t, t') started from N4 x N3 uniform angular panels; the panel with the largest
    weighted gap (hi - lo) x lambda_5 x lambda_4 is bisected along its longer angular side until the total gap is below
    `tol` or the leaf budget is spent (rule 5: the budget is a leaf COUNT).  The upper bound uses the threshold MINIMA
    (the critical point is then a minimum at level 1 when alpha > 0) and the same leaf with the larger caps.

Leaf (Gauss--Bonnet on S^2, K = 1): for the closed region R = union of caps with boundary arcs of the cap circles,
    area(R) = 2 pi chi(R) - sum_arcs (integral of geodesic curvature) - sum_vertices (exterior angle),
    integral of kappa_g over an arc of circle i of azimuthal length phi = phi cos theta_i;  at a vertex where circles i, j
    cross the exterior angle is -angle(n_i, n_j) with n the outward normals, cos angle(n_i,n_j) = (cos d_ij - cos theta_i
    cos theta_j)/(sin theta_i sin theta_j);  chi(R) = 2 #components(R) - #boundary loops (each component is a sphere
    with holes).  So
    area(R) = 2 pi (2 N_comp - N_loops) - sum_arcs phi_a cos theta_a + sum_vertices angle(n_i, n_j).
The combinatorial structure (which circles cross, which caps are contained, the arcs' order) is decided by CERTAIN
ball comparisons; where a comparison is undecided the smaller cap is DROPPED and the leaf is recomputed -- a union
of fewer caps is a lower bound, so the lower bound stays sound (the upper bound is then the trivial 1).  No
"full panel = 1" shortcut: a panel is 1 only when the leaf's structure proves the caps cover S^2 (two caps with
d + theta_i + theta_j >= 2 pi, or a cap with tau <= -1).

Arithmetic: python-flint `arb` balls at PREC_BITS (rigorous, every operation encloses); comparisons between balls are
CERTAIN by construction (False when the balls overlap).  The same code runs on Python floats as the SEARCH path
(never on the soundness path).  Shipped numbers are Ints at 2^P (P = 40) with ULP units of slack beyond the ball.

Rulers (mode `rulers`, rule 7/19): (G) the S^2 leaf against Monte Carlo on S^2 at N = 2e7 for random cap sets, including
sets with caps larger than a hemisphere and sets covering S^2, and the mirror rule for vertex identity; PLANTS: a
vertex-angle sign flip and a loop miscount; (L) a 2-point target through the whole slicing against the identity
G = 2 C_5(x) - ell_5(x, g) (uni5_engine.lens5, read-only; kind-different); (S) the regular 5-simplex target against
gen5h1_simplex.simplex_floor (the recursion of lem:simplex-rec, kind-different); (M) Monte-Carlo containment at N = 4e6;
(R) the record's SixCapDR (sixcap2_lib, read-only; same scheme) on the same target and node; and the adaptive scheme's
convergence (gap against the leaf budget).
"""
import argparse, hashlib, heapq, itertools, json, math, os, sys
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.realpath(__file__))
CHAIN = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'chain')   # campaign data and READ-ONLY rulers
sys.path.insert(0, HERE)
sys.path.append(CHAIN)

PREC_BITS = 100     # arb working precision (30 digits); shipped Ints are at 2^40 with ULP slack
P = 40
TWO_P = 1 << P
ULP = 4


def content_hash(extra=()):
    """sha256[:16] over this file plus the project-local modules the SOUNDNESS path imports (none)."""
    h = hashlib.sha256()
    for fn in (os.path.abspath(__file__),) + tuple(os.path.join(HERE, e) for e in extra):
        with open(fn, 'rb') as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ---------------------------------------------------------------- the arithmetic: arb balls -------------------
from flint import arb, fmpq, ctx as _flint_ctx
_flint_ctx.prec = PREC_BITS


def I(lo, hi=None):
    """A ball from a Fraction (exact rational), int, float (exact), str, or another ball; two arguments give the ball
    containing [lo, hi]."""
    if hi is None:
        if isinstance(lo, arb):
            return lo
        if isinstance(lo, Fraction):
            return arb(fmpq(lo.numerator, lo.denominator))
        if isinstance(lo, (int, float, str)):
            return arb(lo)
        return arb(str(lo))
    return I(lo).union(I(hi))


def _asI(o):
    return o if isinstance(o, arb) else I(o)


def is_iv(x):
    return isinstance(x, arb)


def f_sqrt(x):
    if is_iv(x):
        if x < 0:
            raise ValueError('sqrt of a certainly negative ball')
        if x.contains(0):
            return arb(0).union(x.upper().sqrt())
        return x.sqrt()
    return math.sqrt(max(x, 0.0))


def f_acos(x):
    """acos on [-1, 1]; a ball not certainly inside (-1, 1) is clamped (callers decide certainty FIRST where it matters)."""
    if is_iv(x):
        if x <= -1:
            return arb.pi()
        if x >= 1:
            return arb(0)
        if x.contains(1) or x.contains(-1):
            lo = arb(0) if x.contains(1) else x.upper().acos()
            hi = arb.pi() if x.contains(-1) else x.lower().acos()
            return lo.union(hi)
        return x.acos()
    return math.acos(min(1.0, max(-1.0, x)))


def f_cos(x):
    return x.cos() if is_iv(x) else math.cos(x)


def f_sin(x):
    return x.sin() if is_iv(x) else math.sin(x)


def LO(x):
    return x.lower() if is_iv(x) else x


def HI(x):
    return x.upper() if is_iv(x) else x


def cle(a, b):
    """CERTAINLY a <= b (ball comparisons are certain by construction)."""
    if is_iv(a) or is_iv(b):
        return bool(_asI(a) <= _asI(b))
    return a <= b


def clt(a, b):
    if is_iv(a) or is_iv(b):
        return bool(_asI(a) < _asI(b))
    return a < b


def contains0(x):
    return x.contains(0) if is_iv(x) else (x == 0)


def f_max(a, b):
    if is_iv(a) or is_iv(b):
        return _asI(a).max(_asI(b))
    return max(a, b)


def f_min(a, b):
    if is_iv(a) or is_iv(b):
        return _asI(a).min(_asI(b))
    return min(a, b)


def PI_(iv):
    return arb.pi() if iv else math.pi


def to_lo_int(x):
    """Int at 2^P certainly BELOW x's lower end, minus ULP.  The ball's radius must be far below one unit."""
    if not is_iv(x):
        return int(math.floor(x * TWO_P)) - ULP
    y = x * TWO_P
    assert float(y.rad()) < 0.5, 'ball too wide to ship: rad %s' % y.rad()
    n = int(y.mid().floor().unique_fmpz())
    return n - 1 - ULP


def to_hi_int(x):
    if not is_iv(x):
        return int(math.ceil(x * TWO_P)) + ULP
    y = x * TWO_P
    assert float(y.rad()) < 0.5, 'ball too wide to ship: rad %s' % y.rad()
    n = int(y.mid().ceil().unique_fmpz())
    return n + 1 + ULP


def fl(x):
    """float of a ball's midpoint (printing only)."""
    return float(x.mid()) if is_iv(x) else float(x)


# ---------------------------------------------------------------- C_n at the grid angles -------------------------
def C5_of_cos(c):
    return (2 - 3 * c + c * c * c) / 4


_EDGE_CACHE = {}


def edge(level, num, den, iv):
    """(cos, sin, C_n) at the angle t = pi num/den; level 1 -> C_5(t) = (2 - 3 cos t + cos^3 t)/4, level 2 ->
    C_4(t) = (t - sin t cos t)/pi = num/den - sin t cos t/pi; cached.  Rigorous cos/sin of pi num/den from arb."""
    g = math.gcd(num, den)
    num //= g; den //= g
    key = (level, num, den, iv)
    v = _EDGE_CACHE.get(key)
    if v is None:
        if iv:
            s, c = arb.sin_cos_pi_fmpq(fmpq(num, den))
            Cn = C5_of_cos(c) if level == 1 else arb(fmpq(num, den)) - s * c / arb.pi()
        else:
            t = math.pi * num / den
            c, s = math.cos(t), math.sin(t)
            Cn = C5_of_cos(c) if level == 1 else num / den - s * c / math.pi
        v = _EDGE_CACHE[key] = (c, s, Cn)
    return v


# ---------------------------------------------------------------- the target --------------------------------------
def cos_g_sq(rho2_i, rho2_j):
    """(N, D2): cos g = N / sqrt(D2) with N = rho_i^2 + rho_j^2 - 4 > 0 and D2 = 4 rho_i^2 rho_j^2 (lem:ds (iii))."""
    return rho2_i + rho2_j - 4, 4 * rho2_i * rho2_j


def admit(points, types, rho2):
    """EXACT admission (lem:contraction-bound's hypothesis on f): pairwise distinct directions and
    <f_i, f_j> >= cos g_ij |f_i| |f_j| for every pair, decided in Q.  Returns (ok, least relative slack, why)."""
    k = len(points)
    worst = None
    for i in range(k):
        for j in range(i + 1, k):
            fi, fj = points[i], points[j]
            ip = sum(a * b for a, b in zip(fi, fj))
            ni = sum(a * a for a in fi)
            nj = sum(a * a for a in fj)
            if ip * ip >= ni * nj:
                return False, None, 'pair (%d,%d) not distinct' % (i, j)
            N, D2 = cos_g_sq(rho2[types[i]], rho2[types[j]])
            if ip <= 0:
                return False, None, 'pair (%d,%d) has <f_i,f_j> <= 0 < cos g' % (i, j)
            lhs = ip * ip * D2
            rhs = N * N * ni * nj
            if lhs < rhs:
                return False, float((lhs - rhs) / rhs), 'pair (%d,%d) below cos g_ij' % (i, j)
            sl = float((lhs - rhs) / rhs)
            worst = sl if worst is None else min(worst, sl)
    return True, worst, 'ok'


class Target(object):
    """Rational target points with the slicing constants.  iv=True builds the certified (ball) constants.
    rho2 = None skips the admission (RULERS ONLY; every census use passes the class's rho^2 table)."""

    def __init__(self, points, types, rho2, iv=True):
        self.points = [tuple(Fraction(v) for v in p) for p in points]
        self.types = tuple(types)
        self.k = len(points)
        self.iv = iv
        self.admitted = rho2 is not None
        if rho2 is not None:
            ok, slack, why = admit(self.points, self.types, rho2)
            if not ok:
                raise ValueError('target REFUSED: ' + why)
            self.slack = slack
        else:
            self.slack = None
        cv = (lambda q: I(q)) if iv else (lambda q: float(q))
        self.A, self.B1, self.B2, self.N2 = [], [], [], []
        for p in self.points:
            self.A.append(f_sqrt(cv(sum(v * v for v in p))))
            self.B1.append(cv(p[0]))
            self.B2.append(cv(p[1]))
            self.N2.append(f_sqrt(cv(sum(v * v for v in p[2:]))))
        k = self.k
        self.cosd = [[None] * k for _ in range(k)]
        self.sind = [[None] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                if i == j:
                    continue
                ip = sum(a * b for a, b in zip(self.points[i][2:], self.points[j][2:]))
                ni = sum(a * a for a in self.points[i][2:])
                nj = sum(a * a for a in self.points[j][2:])
                c2 = Fraction(ip * ip, ni * nj)              # cos^2 d_ij, exact
                c = f_sqrt(cv(c2))
                if ip < 0:
                    c = -c
                self.cosd[i][j] = c
                self.sind[i][j] = f_sqrt(cv(1 - c2))
        # azimuth of w_j about the axis w_i relative to a reference w_{j0}: cos(psi_ij - psi_ij0) =
        # (<w_j, w_j0> - <w_i,w_j><w_i,w_j0>)/(sin d_ij sin d_ij0), sign = sign det(w_i, w_j0, w_j) (exact rational)
        self.psi = [[None] * k for _ in range(k)]
        self.ref = [None] * k
        for i in range(k):
            if k < 2:
                break
            j0 = 0 if i != 0 else 1
            self.ref[i] = j0
            self.psi[i][j0] = cv(0)
            for j in range(k):
                if j in (i, j0):
                    continue
                num = self.cosd[j][j0] - self.cosd[i][j] * self.cosd[i][j0]
                den = self.sind[i][j] * self.sind[i][j0]
                ang = f_acos(num / den)
                det = _det3(self.points[i][2:], self.points[j0][2:], self.points[j][2:])
                if det == 0:
                    raise ValueError('target REFUSED: coplanar S^2 centres (w_%d, w_%d, w_%d); perturb the target' % (i, j0, j))
                self.psi[i][j] = ang if det > 0 else -ang

    def float_points(self):
        return np.array([[float(v) for v in p] for p in self.points])

    def unit_float(self):
        X = self.float_points()
        return X / np.linalg.norm(X, axis=1, keepdims=True)

    def to_json(self):
        return {'points': [[str(v) for v in p] for p in self.points], 'types': list(self.types),
                'slack': self.slack, 'admitted_exactly': self.admitted}


def _det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))


# ---------------------------------------------------------------- threshold extrema over panels -------------------
def _crit_in_panel(alpha, beta, cos_a, cos_b):
    """May the critical point cos t* = beta/alpha lie in the panel [t_a, t_b] (cos decreasing: cos t_b <= beta/alpha <=
    cos t_a)?  True unless it is CERTAINLY outside; alpha must not contain 0."""
    if contains0(alpha):
        return True
    r = beta / alpha
    if clt(r, cos_b) or clt(cos_a, r):
        return False
    return True


def thr_max(alpha, beta, cos_a, sin_a, cos_b, sin_b):
    """An upper bound on max_{t in [t_a, t_b]} (alpha - beta cos t)/sin t (docstring rule).  Returns a number or +inf."""
    cands = []
    for (c, s) in ((cos_a, sin_a), (cos_b, sin_b)):
        num = alpha - beta * c
        if contains0(s):
            if clt(num, 0):
                continue            # -inf: never the maximum
            return math.inf         # +inf (or an undecided sign): the slice cap is taken empty here (sound)
        cands.append(num / s)
    if clt(alpha, 0):
        a2, b2 = alpha * alpha, beta * beta
        if clt(b2, a2) and _crit_in_panel(alpha, beta, cos_a, cos_b):
            cands.append(-f_sqrt(a2 - b2))     # the interior MAXIMUM when alpha < 0, only where t* may lie in the panel
        elif not cle(a2, b2) and _crit_in_panel(alpha, beta, cos_a, cos_b):
            cands.append(_asI(0) if is_iv(alpha) else 0.0)   # |beta| < |alpha| undecided: the critical value is <= 0
    elif is_iv(alpha) and contains0(alpha):
        cands.append(_asI(0))
    out = cands[0]
    for c in cands[1:]:
        out = f_max(out, c)
    return out


def thr_min(alpha, beta, cos_a, sin_a, cos_b, sin_b):
    """A lower bound on the panel minimum (for the UPPER bound): endpoints plus, when alpha > 0 and |beta| < |alpha|, the
    critical value sqrt(alpha^2 - beta^2) (a minimum); a pole end with a negative numerator gives -inf."""
    cands = []
    for (c, s) in ((cos_a, sin_a), (cos_b, sin_b)):
        num = alpha - beta * c
        if contains0(s):
            if clt(0, num):
                continue
            return -math.inf
        cands.append(num / s)
    if clt(0, alpha):
        a2, b2 = alpha * alpha, beta * beta
        if clt(b2, a2) and _crit_in_panel(alpha, beta, cos_a, cos_b):
            cands.append(f_sqrt(a2 - b2))      # the interior MINIMUM when alpha > 0, only where t* may lie in the panel
        elif not cle(a2, b2) and _crit_in_panel(alpha, beta, cos_a, cos_b):
            cands.append(_asI(0) if is_iv(alpha) else 0.0)
    elif is_iv(alpha) and contains0(alpha):
        cands.append(_asI(0))
    out = cands[0]
    for c in cands[1:]:
        out = f_min(out, c)
    return out


# ---------------------------------------------------------------- the S^2 Gauss--Bonnet leaf ----------------------
class LeafStructureUndecided(Exception):
    pass


def leaf_area(T, taus, want='lo', depth=0):
    """area(union of caps about w_i = f_i''/|f_i''| with cosine thresholds taus[i]) / (4 pi) on S^2, by Gauss--Bonnet.
    taus are the threshold values to evaluate AT (the caller passes the end it wants).  Returns (value, info); for
    want='lo' the LOWER end of value is sound even when caps had to be dropped; for want='hi' an undecided structure
    returns 1."""
    iv = T.iv
    one = _asI(1) if iv else 1.0
    tau = list(taus)
    act = []
    for i in range(T.k):
        if cle(1, tau[i]):
            continue                          # certainly empty
        if iv and not clt(tau[i], 1):
            if want == 'lo':
                continue                      # undecided emptiness: dropping is sound for a lower bound
            return one, {'undecided': 'empty?'}
        if cle(tau[i], -1):
            return one, {'full': i}
        act.append(i)
    if not act:
        return (_asI(0) if iv else 0.0), {'empty': True}
    theta = {i: f_acos(tau[i]) for i in act}
    try:
        return _gb(T, act, theta)
    except LeafStructureUndecided as e:
        if want != 'lo' or depth > T.k:
            return one, {'undecided': str(e.args[0])}
        i, j = e.args[1]
        drop = i if cle(theta[i], theta[j]) or not clt(theta[j], theta[i]) else j
        taus2 = list(tau)
        taus2[drop] = _asI(2) if iv else 2.0
        v, info = leaf_area(T, taus2, want, depth + 1)
        info['dropped'] = info.get('dropped', []) + [drop]
        return v, info


def _gb(T, act, theta):
    iv = T.iv
    pi = PI_(iv)
    two_pi = 2 * pi
    k = len(act)
    parent = {i: i for i in act}

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    cross = {i: {} for i in act}      # cross[i][j] = phi_ij, half the azimuthal width of circle i's arc inside cap j
    contained = set()
    for ii in range(k):
        for jj in range(ii + 1, k):
            i, j = act[ii], act[jj]
            d = f_acos(T.cosd[i][j])
            ti, tj = theta[i], theta[j]
            if cle(ti + tj, d):
                continue                                  # disjoint (a tangency has measure zero: two components)
            union(i, j)
            if cle(d + tj, ti):
                contained.add(j); continue                # cap j inside cap i
            if cle(d + ti, tj):
                contained.add(i); continue                # cap i inside cap j
            if cle(two_pi, d + ti + tj):
                return (_asI(1) if iv else 1.0), {'full': (i, j)}   # the two caps cover S^2
            if not (clt(d, ti + tj) and clt(ti - tj, d) and clt(tj - ti, d) and clt(d + ti + tj, two_pi)):
                raise LeafStructureUndecided('pair relation undecided', (i, j))
            si, sj = f_sin(ti), f_sin(tj)
            sd = T.sind[i][j]
            ci, cj, cd = f_cos(ti), f_cos(tj), T.cosd[i][j]
            arg_i = (cj - ci * cd) / (si * sd)
            arg_j = (ci - cj * cd) / (sj * sd)
            if not (clt(-1, arg_i) and clt(arg_i, 1) and clt(-1, arg_j) and clt(arg_j, 1)):
                raise LeafStructureUndecided('crossing angle undecided', (i, j))
            cross[i][j] = f_acos(arg_i)
            cross[j][i] = f_acos(arg_j)
    live = [i for i in act if i not in contained]
    comps = len(set(find(i) for i in live))
    arcs = []           # (i, start vertex (i, j, '+'), end vertex (i, j', '-'), phi_arc)
    full_circles = 0
    for i in live:
        cr = {j: cross[i][j] for j in cross[i] if j in live}
        if not cr:
            full_circles += 1
            arcs.append((i, None, None, two_pi))
            continue
        ivs = []
        for j, phi in cr.items():
            psi = (_asI(0) if iv else 0.0) if T.ref[i] == j else T.psi[i][j]
            a = psi - phi
            b = psi + phi
            shift = 0
            while clt(a, 0):
                a = a + two_pi; b = b + two_pi; shift += 1
                if shift > 3:
                    raise LeafStructureUndecided('azimuth normalisation', (i, j))
            while cle(two_pi, a):
                a = a - two_pi; b = b - two_pi
            if not (cle(0, a) and clt(a, two_pi)):
                raise LeafStructureUndecided('azimuth start undecided', (i, j))
            ivs.append([a, b, j])
        for p in range(len(ivs)):
            for q in range(p + 1, len(ivs)):
                if clt(ivs[q][0], ivs[p][0]):
                    ivs[p], ivs[q] = ivs[q], ivs[p]
                elif not clt(ivs[p][0], ivs[q][0]):
                    raise LeafStructureUndecided('coincident arc starts', (ivs[p][2], ivs[q][2]))
        merged = []  # [start, end, j_start, j_end]
        for a, b, j in ivs:
            if merged and not clt(merged[-1][1], a):
                if not clt(a, merged[-1][1]):
                    raise LeafStructureUndecided('arc overlap undecided', (j, merged[-1][3]))
                if clt(merged[-1][1], b):
                    merged[-1][1] = b; merged[-1][3] = j
                elif not clt(b, merged[-1][1]):
                    raise LeafStructureUndecided('arc end undecided', (j, merged[-1][3]))
            else:
                merged.append([a, b, j, j])
        if len(merged) >= 2:
            last, first = merged[-1], merged[0]
            if not clt(last[1], first[0] + two_pi):
                if not clt(first[0] + two_pi, last[1]):
                    raise LeafStructureUndecided('wrap overlap undecided', (last[3], first[2]))
                if clt(last[1], first[1] + two_pi):
                    last[1] = first[1] + two_pi; last[3] = first[3]
                elif not clt(first[1] + two_pi, last[1]):
                    raise LeafStructureUndecided('wrap end undecided', (last[3], first[2]))
                merged = merged[1:]
        if len(merged) == 1:
            span = merged[0][1] - merged[0][0]
            if cle(two_pi, span):
                continue                      # circle i is entirely inside the union of its crossers: no boundary on it
            if not clt(span, two_pi):
                raise LeafStructureUndecided('circle coverage undecided', (i, merged[0][2]))
        n = len(merged)
        for p in range(n):
            s_j = merged[p][3]
            e_j = merged[(p + 1) % n][2]
            start = merged[p][1]
            end = merged[(p + 1) % n][0] + (two_pi if p == n - 1 else 0)
            phi = end - start
            if not clt(0, phi):
                raise LeafStructureUndecided('non-positive arc', (i, e_j))
            arcs.append((i, (i, s_j, '+'), (i, e_j, '-'), phi))
    start_of = {}
    for idx, (i, sv, ev, phi) in enumerate(arcs):
        if sv is not None:
            start_of[sv] = idx
    loops = full_circles
    seen = set()
    for idx, (i, sv, ev, phi) in enumerate(arcs):
        if sv is None or idx in seen:
            continue
        cur = idx
        while cur not in seen:
            seen.add(cur)
            ev2 = arcs[cur][2]
            nxt = (ev2[1], ev2[0], '+')       # mirror rule: (i, j, '-') on circle i is (j, i, '+') on circle j
            if nxt not in start_of:
                raise LeafStructureUndecided('boundary does not close at vertex', (ev2[0], ev2[1]))
            cur = start_of[nxt]
        loops += 1
    total = two_pi * (2 * comps - loops)
    for (i, sv, ev, phi) in arcs:
        total = total - phi * f_cos(theta[i])
        if ev is not None:
            i_, j_, _ = ev
            arg = (T.cosd[i_][j_] - f_cos(theta[i_]) * f_cos(theta[j_])) / (f_sin(theta[i_]) * f_sin(theta[j_]))
            if not (clt(-1, arg) and clt(arg, 1)):
                raise LeafStructureUndecided('vertex angle undecided', (i_, j_))
            total = total + f_acos(arg)
    val = total / (4 * pi)
    if iv:
        if val < 0 or val > 1:
            raise LeafStructureUndecided('area outside [0,1]', (live[0], live[0]))
        val = f_min(f_max(val, 0), 1)
    else:
        val = min(1.0, max(0.0, val))
    return val, {'comps': comps, 'loops': loops, 'arcs': len(arcs), 'live': len(live)}


# ---------------------------------------------------------------- panel evaluation --------------------------------
def _level1(T, cosx, c_a, s_a, c_b, s_b, want_hi):
    Tmax, Tmin = [], []
    for i in range(T.k):
        alpha = T.A[i] * cosx
        Tmax.append(thr_max(alpha, T.B1[i], c_a, s_a, c_b, s_b))
        if want_hi:
            Tmin.append(thr_min(alpha, T.B1[i], c_a, s_a, c_b, s_b))
    return Tmax, Tmin


def _leaf_of_panel(T, Tmax, Tmin, c_a, s_a, c_b, s_b, want_hi):
    """(lo_leaf, hi_leaf, info) for one (t', ) panel given the level-1 threshold extrema of the enclosing t-panel."""
    iv = T.iv
    taus = []
    for i in range(T.k):
        tm = Tmax[i]
        if tm == math.inf:
            taus.append(_asI(2) if iv else 2.0); continue
        tp = thr_max(tm, T.B2[i], c_a, s_a, c_b, s_b)
        if tp == math.inf:
            taus.append(_asI(2) if iv else 2.0); continue
        tau = tp / T.N2[i]
        taus.append(HI(tau) if iv else tau)
    v, info = leaf_area(T, taus, 'lo')
    lo = LO(v)
    hi = None
    if want_hi:
        taus_h = []
        for i in range(T.k):
            tm = Tmin[i]
            if tm == -math.inf:
                taus_h.append(_asI(-2) if iv else -2.0); continue
            tp = thr_min(tm, T.B2[i], c_a, s_a, c_b, s_b)
            if tp == -math.inf:
                taus_h.append(_asI(-2) if iv else -2.0); continue
            tau = tp / T.N2[i]
            taus_h.append(LO(tau) if iv else tau)
        vh, infoh = leaf_area(T, taus_h, 'hi')
        hi = HI(vh)
        if 'undecided' in infoh:
            info['undecided_hi'] = True
    return lo, hi, info


def union_adaptive(T, cosx, N4=16, N3=8, max_leaves=4000, tol=1e-4, want_cert=False):
    """Certified lower bound (and upper bound) on G_F(x), cos x = cosx, by the adaptive quadtree.  Panels are
    (q, dq, r, dr): t in [pi q/dq, pi (q+1)/dq], t' in [pi r/dr, pi (r+1)/dr].  Returns (lo, hi, info[, panels])."""
    iv = T.iv
    zero = _asI(0) if iv else 0.0

    def weights(q, dq, r, dr):
        c_a, s_a, C5a = edge(1, q, dq, iv)
        c_b, s_b, C5b = edge(1, q + 1, dq, iv)
        c2a, s2a, C4a = edge(2, r, dr, iv)
        c2b, s2b, C4b = edge(2, r + 1, dr, iv)
        w5 = C5b - C5a
        w4 = C4b - C4a
        if iv:
            w5 = f_max(w5, 0); w4 = f_max(w4, 0)
        else:
            w5 = max(w5, 0.0); w4 = max(w4, 0.0)
        return (c_a, s_a, c_b, s_b, c2a, s2a, c2b, s2b, w5, w4)

    cache1 = {}

    def level1(q, dq, c_a, s_a, c_b, s_b):
        key = (q, dq)
        v = cache1.get(key)
        if v is None:
            v = cache1[key] = _level1(T, cosx, c_a, s_a, c_b, s_b, True)
        return v

    def evaluate(q, dq, r, dr):
        (c_a, s_a, c_b, s_b, c2a, s2a, c2b, s2b, w5, w4) = weights(q, dq, r, dr)
        Tmax, Tmin = level1(q, dq, c_a, s_a, c_b, s_b)
        lo, hi, info = _leaf_of_panel(T, Tmax, Tmin, c2a, s2a, c2b, s2b, True)
        return lo, hi, w5, w4, info

    heap = []
    panels = {}
    n_eval = 0
    counter = itertools.count()
    for q in range(N4):
        for r in range(N3):
            lo, hi, w5, w4, info = evaluate(q, N4, r, N3)
            n_eval += 1
            key = (q, N4, r, N3)
            panels[key] = (lo, hi, w5, w4, info)
            gap = (fl(hi) - fl(lo)) * fl(w5) * fl(w4)
            heapq.heappush(heap, (-gap, next(counter), key))
    total_gap = sum(-g for g, _, _ in heap)
    while heap and total_gap > tol and n_eval < max_leaves:
        gneg, _, key = heapq.heappop(heap)
        if key not in panels:
            continue
        q, dq, r, dr = key
        del panels[key]
        total_gap += gneg
        # bisect the longer angular side (t-width pi/dq vs t'-width pi/dr); ties go to t
        if dq <= dr:
            children = [(2 * q, 2 * dq, r, dr), (2 * q + 1, 2 * dq, r, dr)]
        else:
            children = [(q, dq, 2 * r, 2 * dr), (q, dq, 2 * r + 1, 2 * dr)]
        for ck in children:
            lo, hi, w5, w4, info = evaluate(*ck)
            n_eval += 1
            panels[ck] = (lo, hi, w5, w4, info)
            gap = (fl(hi) - fl(lo)) * fl(w5) * fl(w4)
            total_gap += gap
            heapq.heappush(heap, (-gap, next(counter), ck))
    # sums with directed rounding (balls: lower ends multiply to a lower end since all factors >= 0)
    lo_sum = zero
    hi_sum = zero
    n_drop = n_full = 0
    plist = []
    for key, (lo, hi, w5, w4, info) in panels.items():
        if iv:
            lo_sum = lo_sum + (lo * LO(w5) * LO(w4)).lower()
            hi_sum = hi_sum + (hi * HI(w5) * HI(w4)).upper()
        else:
            lo_sum += lo * w5 * w4
            hi_sum += hi * w5 * w4
        if 'dropped' in info:
            n_drop += 1
        if 'full' in info:
            n_full += 1
        if want_cert:
            plist.append((key, to_lo_int(lo) if iv else lo))
    if iv:
        lo_out = lo_sum.lower()
        hi_out = hi_sum.upper()
        if lo_out < 0:
            lo_out = arb(0)
        if hi_out > 1:
            hi_out = arb(1)
    else:
        lo_out, hi_out = max(lo_sum, 0.0), min(hi_sum, 1.0)
    info = {'N4': N4, 'N3': N3, 'leaves': n_eval, 'panels': len(panels), 'dropped_leaves': n_drop,
            'full_leaves': n_full, 'gap': float(total_gap), 'tol': tol, 'max_leaves': max_leaves}
    if want_cert:
        return lo_out, hi_out, info, plist
    return lo_out, hi_out, info


def union_on_panels(T, cosx, panel_keys):
    """Rigorous lower bound on G_F(x) over a GIVEN panel list (keys (q, dq, r, dr) covering [0, pi]^2 exactly once; the
    float refinement chooses it, this evaluates it).  Returns (lo ball, [per-panel lo Int at 2^P]).  Coverage of the
    panel list is CHECKED (the measures of the panels must sum to 1 within rounding, and no two overlap)."""
    assert T.iv
    tot = arb(0)
    per = []
    cache1 = {}
    cover = Fraction(0)
    seen = set()
    for (q, dq, r, dr) in panel_keys:
        assert (q, dq, r, dr) not in seen
        seen.add((q, dq, r, dr))
        cover += Fraction(1, dq) * Fraction(1, dr)
        c_a, s_a, C5a = edge(1, q, dq, True)
        c_b, s_b, C5b = edge(1, q + 1, dq, True)
        c2a, s2a, C4a = edge(2, r, dr, True)
        c2b, s2b, C4b = edge(2, r + 1, dr, True)
        w5 = f_max(C5b - C5a, 0)
        w4 = f_max(C4b - C4a, 0)
        key = (q, dq)
        v = cache1.get(key)
        if v is None:
            v = cache1[key] = _level1(T, cosx, c_a, s_a, c_b, s_b, False)
        Tmax, _ = v
        lo, _, info = _leaf_of_panel(T, Tmax, None, c2a, s2a, c2b, s2b, False)
        contrib = (lo * w5.lower() * w4.lower()).lower()
        tot = tot + contrib
        per.append(to_lo_int(lo))
    # the panels are rectangles in (t, t') of angular measure (pi/dq)(pi/dr); disjoint keys of total fraction 1 tile
    # [0, pi]^2 (a dyadic quadtree refinement of a uniform grid cannot overlap without repeating a key's ancestor;
    # the ancestor check is the caller's -- the float refinement deletes a parent when it splits it)
    assert cover == 1, 'panel list does not tile [0, pi]^2: total fraction %s' % cover
    lo_out = tot.lower()
    if lo_out < 0:
        lo_out = arb(0)
    return lo_out, per


def union_lower(T, cosx, N4, N3, want_hi=True):
    """Uniform N4 x N3 panels (rulers and measurements); returns (lo, hi, info)."""
    lo, hi, info = union_adaptive(T, cosx, N4, N3, max_leaves=0, tol=0.0)
    return lo, hi, info


# ---------------------------------------------------------------- float helpers (search only) --------------------
def rationalise(F, bits=24):
    """Float unit vectors -> rational points (dyadic, `bits` bits), rows as tuples of Fractions."""
    den = 1 << bits
    return [tuple(Fraction(int(round(v * den)), den) for v in row) for row in F]


def snap_to_slack(F, cosg, slack=4e-6, iters=400):
    """Move every pair with <f_i,f_j> < cos g_ij + slack towards each other (float) until all pairs clear by `slack`
    (choice only; the rational admission is the sound check)."""
    F = np.array(F, float)
    F /= np.linalg.norm(F, axis=1, keepdims=True)
    k = len(F)
    for _ in range(iters):
        G = F @ F.T
        bad = [(i, j) for i in range(k) for j in range(i + 1, k) if G[i, j] < cosg[i, j] + slack]
        if not bad:
            return F, True
        for i, j in bad:
            need = min(1.0, cosg[i, j] + 1.5 * slack)
            ang = math.acos(max(-1, min(1, G[i, j])))
            tgt = math.acos(max(-1, min(1, need)))
            if ang <= tgt:
                continue
            mid = F[i] + F[j]
            mid /= np.linalg.norm(mid)
            for idx in (i, j):
                v = F[idx]
                a = math.acos(max(-1, min(1, float(v @ mid))))
                if a < 1e-12:
                    continue
                perp = v - float(v @ mid) * mid
                perp /= np.linalg.norm(perp)
                F[idx] = math.cos(tgt / 2) * mid + math.sin(tgt / 2) * perp
        F /= np.linalg.norm(F, axis=1, keepdims=True)
    G = F @ F.T
    ok = all(G[i, j] >= cosg[i, j] for i in range(k) for j in range(i + 1, k))
    return F, ok


def generic_frame(F, seed=20261009):
    """A rotation (choice only) putting e_1 near the centroid direction and e_2 near the centroid of the first-level
    residuals, both perturbed so no point lies within 1e-2 of an axis (the slicing stays non-degenerate)."""
    F = np.asarray(F, float)
    k, d = F.shape
    rng = np.random.default_rng(seed)
    for attempt in range(60):
        c1 = F.mean(axis=0)
        if np.linalg.norm(c1) < 1e-9:
            c1 = np.zeros(d); c1[0] = 1
        c1 = c1 / np.linalg.norm(c1) + 0.15 * (1 + attempt) * rng.standard_normal(d)
        c1 /= np.linalg.norm(c1)
        R1 = F - np.outer(F @ c1, c1)
        c2 = R1.mean(axis=0)
        c2 = c2 - (c2 @ c1) * c1
        if np.linalg.norm(c2) < 1e-9:
            c2 = rng.standard_normal(d); c2 -= (c2 @ c1) * c1
        c2 = c2 / np.linalg.norm(c2) + 0.15 * (1 + attempt) * rng.standard_normal(d)
        c2 -= (c2 @ c1) * c1
        c2 /= np.linalg.norm(c2)
        Q, _ = np.linalg.qr(np.column_stack([c1, c2, rng.standard_normal((d, d - 2))]))
        for col, v in ((0, c1), (1, c2)):
            if Q[:, col] @ v < 0:
                Q[:, col] *= -1
        G = F @ Q
        r1 = np.linalg.norm(G[:, 1:], axis=1)
        r2 = np.linalg.norm(G[:, 2:], axis=1)
        if np.min(1 - np.abs(G[:, 0])) > 1e-2 and np.min(r2) > 1e-2 and np.min(1 - np.abs(G[:, 1]) / np.maximum(r1, 1e-300)) > 1e-2:
            # also no three S^2 centres coplanar with the origin (det = 0 would be refused by Target)
            W = G[:, 2:] / r2[:, None]
            ok = True
            for a, b, c in itertools.combinations(range(k), 3):
                if abs(np.linalg.det(W[[a, b, c]])) < 1e-6:
                    ok = False; break
            if ok:
                return G
    raise RuntimeError('generic_frame: no admissible frame')


def mc_union(F, cosx_list, N, rng, chunk=1_000_000):
    """Monte Carlo G_F at several cos x (float unit rows F).  Returns (G, sigma)."""
    F = np.asarray(F, float)
    cosx = np.asarray(cosx_list, float)
    counts = np.zeros(len(cosx))
    done = 0
    while done < N:
        n = min(chunk, N - done)
        u = rng.standard_normal((n, F.shape[1]))
        u /= np.linalg.norm(u, axis=1, keepdims=True)
        M = np.sort((u @ F.T).max(axis=1))
        counts += n - np.searchsorted(M, cosx, side='left')
        done += n
    G = counts / N
    return G, np.sqrt(np.maximum(G * (1 - G), 1e-12) / N)


def mc_s2(W, taus, N, rng, chunk=2_000_000):
    """Monte Carlo area/(4 pi) of the union of caps {<w, W_i> >= taus_i} on S^2."""
    W = np.asarray(W, float)
    taus = np.asarray(taus, float)
    cnt = 0
    done = 0
    while done < N:
        n = min(chunk, N - done)
        u = rng.standard_normal((n, 3))
        u /= np.linalg.norm(u, axis=1, keepdims=True)
        cnt += int(np.any((u @ W.T) >= taus[None, :], axis=1).sum())
        done += n
    G = cnt / N
    return G, math.sqrt(max(G * (1 - G), 1e-12) / N)


def regular_simplex(k, rho):
    """k unit vectors in R^5 with pairwise inner product rho (k <= 5 needs rho > -1/(k-1))."""
    G = np.full((k, k), rho); np.fill_diagonal(G, 1.0)
    w, V = np.linalg.eigh(G)
    X = V * np.sqrt(np.clip(w, 0, None))
    F = np.zeros((k, 5)); F[:, :k] = X
    return F / np.linalg.norm(F, axis=1, keepdims=True)


def _leaf_target_from_w(W):
    """A Target (admission skipped) whose S^2 centres are the unit rows W: f = (1/3, 1/5, W_i) rationalised."""
    pts = [tuple([Fraction(1, 3), Fraction(1, 5)] + [Fraction(int(round(v * (1 << 24))), 1 << 24) for v in w]) for w in W]
    return Target(pts, (2,) * len(pts), None, iv=True)


def _vertex3(W, taus, i, j, sign):
    """Float 3-vector of the vertex at azimuth psi_ij +- phi_ij on circle i (frame: reference direction = w_{j0})."""
    j0 = 0 if i != 0 else 1
    wi = W[i]
    u = W[j0] - (W[j0] @ wi) * wi; u /= np.linalg.norm(u)
    v = np.cross(wi, u)
    pj = W[j] - (W[j] @ wi) * wi
    psi = math.atan2(pj @ v, pj @ u)
    thi, thj = math.acos(taus[i]), math.acos(taus[j])
    d = math.acos(W[i] @ W[j])
    phi = math.acos((math.cos(thj) - math.cos(thi) * math.cos(d)) / (math.sin(thi) * math.sin(d)))
    a = psi + (phi if sign == '+' else -phi)
    return math.cos(thi) * wi + math.sin(thi) * (math.cos(a) * u + math.sin(a) * v)


# ---------------------------------------------------------------- rulers ------------------------------------------
def rulers(out, N4=16, N3=8, leaves=3000, nmc=4_000_000, skip_leaf=False):
    import mpmath as mp
    import uni5_engine as U     # READ-ONLY: lens5, cap5 (mpmath at 40 digits)
    mp.mp.dps = 40
    rng = np.random.default_rng(20261009)
    out('RULERS (gen5_slice.py CONTENT-HASH %s; PREC_BITS %d, P %d, ULP %d)' % (content_hash(), PREC_BITS, P, ULP))
    out('TESTED INEQUALITY, IN WORDS: lo <= G_F(x) <= hi; lo is the certified LOWER bound shipped to the DP.')
    # (G) the leaf against MC on S^2
    worst_gap = -1.0
    for case in range(0 if skip_leaf else 14):
        k = int(rng.integers(2, 8))
        W = rng.standard_normal((k, 3)); W /= np.linalg.norm(W, axis=1, keepdims=True)
        taus = rng.uniform(-0.9, 0.3, k) if case % 3 == 0 else rng.uniform(-0.2, 0.95, k)
        T = _leaf_target_from_w(W)
        Wf = T.unit_float()[:, 2:]; Wf /= np.linalg.norm(Wf, axis=1, keepdims=True)
        v, info = leaf_area(T, [I(float(t)) for t in taus], 'lo')
        g, se = mc_s2(Wf, taus, 20_000_000, rng)
        lo_, hi_ = float(LO(v)), float(HI(v))
        gap = max(lo_ - (g + 4 * se), (g - 4 * se) - hi_)
        worst_gap = max(worst_gap, gap)
        out('  LEAF G%02d k=%d taus=[%s] -> GB %.9f (rad %.1e)  MC %.6f +- %.6f (4se)  %s  %s' % (
            case, k, ' '.join('%.2f' % t for t in taus), lo_, hi_ - lo_, g, 4 * se, 'CONTAINED' if gap <= 0 else 'VIOLATION %.2e' % gap, info))
    out('  LEAF ruler G: 14 random cap sets, worst (GB - MC band) = %.2e (<= 0: every GB value inside MC +- 4se)' % worst_gap)
    W3 = np.eye(3); taus3 = [0.3, 0.3, 0.3]
    T3 = _leaf_target_from_w(W3)
    val, info = leaf_area(T3, [I(t) for t in taus3], 'lo')
    g3, se3 = mc_s2(W3, taus3, 20_000_000, rng)
    ang = math.acos((0 - 0.09) / 0.91)
    flipped = float(LO(val)) - 2 * 6 * ang / (4 * math.pi)
    out('  LEAF PLANT vertex-sign flip on 3 orthogonal caps (tau 0.3): GB %.6f (MC %.6f +- %.6f), flipped %.6f -> moved %+.3f; '
        'a loop miscount by one moves area/4pi by 2pi/4pi = 0.5 (the term 2pi(2 N_comp - N_loops))' % (
            float(LO(val)), g3, 4 * se3, flipped, flipped - float(LO(val))))
    W = regular_simplex(3, math.cos(math.radians(70)))[:, :3]      # three centres 70 deg apart
    W /= np.linalg.norm(W, axis=1, keepdims=True)
    taus = [0.4, 0.5, 0.45]                                            # radii 66, 60, 63 deg: every pair crosses
    T = _leaf_target_from_w(W)
    Wf = T.unit_float()[:, 2:]; Wf /= np.linalg.norm(Wf, axis=1, keepdims=True)
    worst = max(float(np.linalg.norm(_vertex3(Wf, taus, i, j, '-') - _vertex3(Wf, taus, j, i, '+')))
                for i in range(3) for j in range(3) if i != j)
    out('  MIRROR RULE (i,j,-) == (j,i,+) as 3-vectors on a random triple: max |difference| = %.2e' % worst)
    # (L) the two-point target through the whole slicing, against the lens identity
    for gdeg in (41.4096, 55.0):
        g = math.radians(gdeg)
        F = np.array([[1.0, 0, 0, 0, 0], [math.cos(g), math.sin(g), 0, 0, 0]])
        F = generic_frame(F, seed=7)
        pts = rationalise(F, 24)
        T = Target(pts, (2, 2), None)
        gact = math.acos(float(sum(a * b for a, b in zip(pts[0], pts[1]))) / math.sqrt(float(sum(a * a for a in pts[0]) * sum(a * a for a in pts[1]))))
        for xdeg in (30.0, 45.0, 60.0):
            cx = (arb.pi() * xdeg / 180).cos()
            lo, hi, info = union_adaptive(T, cx, N4, N3, max_leaves=leaves, tol=1e-6)
            ident = float(2 * U.cap5(mp.radians(xdeg)) - U.lens5(mp.radians(xdeg), mp.mpf(gact)))
            ok = float(lo) <= ident <= float(hi)
            out('  LENS g=%.2f x=%.0f: [%.7f, %.7f] width %.1e  identity 2C5-ell5 = %.7f  %s  leaves %d gap %.1e dropped %d' % (
                math.degrees(gact), xdeg, float(lo), float(hi), float(hi) - float(lo), ident, 'CONTAINED' if ok else 'VIOLATION',
                info['leaves'], info['gap'], info['dropped_leaves']))
            assert not (float(lo) <= ident + (float(hi) - float(lo)) + 1e-6 <= float(hi)), 'orientation plant did not fire'
    out('  LENS orientation plant (identity shifted above hi flagged) : FIRES on every row')
    # convergence of the adaptive scheme (gap vs leaf budget) on the lens target at 45 deg
    cx = (arb.pi() * 45 / 180).cos()
    for lv in (200, 800, 3200, 12800):
        lo, hi, info = union_adaptive(T, cx, N4, N3, max_leaves=lv, tol=1e-9)
        out('  ADAPTIVE lens x=45 budget %5d leaves: [%.7f, %.7f] width %.2e (identity %.7f; loss below = %.2e)' % (
            lv, float(lo), float(hi), float(hi) - float(lo), ident if False else float(2 * U.cap5(mp.radians(45)) - U.lens5(mp.radians(45), mp.mpf(gact))),
            float(2 * U.cap5(mp.radians(45)) - U.lens5(mp.radians(45), mp.mpf(gact))) - float(lo)))
    # (S) the regular 5-simplex against gen5h1's recursion
    rho2 = {0: Fraction(8), 1: Fraction(8), 2: Fraction(8)}
    try:
        import gen5h1_simplex as H
        Fs = regular_simplex(5, 0.75)
        Fs, ok = snap_to_slack(Fs, np.full((5, 5), 0.75), slack=4e-6)
        Fs = generic_frame(Fs, seed=3)
        pts = rationalise(Fs, 24)
        T = Target(pts, (2,) * 5, rho2)
        rb = max(Fraction(sum(a * b for a, b in zip(pts[i], pts[j]))) ** 2 / (sum(a * a for a in pts[i]) * sum(a * a for a in pts[j]))
                 for i in range(5) for j in range(i + 1, 5))
        rbar = Fraction(int(mp.ceil(mp.sqrt(mp.mpf(rb.numerator) / rb.denominator) * TWO_P)) + 1, TWO_P)
        for xdeg in (30.0, 45.0, 60.0):
            cx = (arb.pi() * xdeg / 180).cos()
            lo, hi, info = union_adaptive(T, cx, N4, N3, max_leaves=leaves, tol=1e-6)
            tb = Fraction(int(mp.ceil(mp.cos(mp.radians(xdeg)) * TWO_P)) + 1, TWO_P)
            hl, hh, cert = H.simplex_floor(5, rbar, [tb], 8000)
            out('  SIMPLEX x=%.0f: slicing [%.7f, %.7f] (width %.1e, leaves %d); gen5h1 at rho_bar %.6f: [%.7f, %.7f]; '
                'the enclosures meet: %s (targets differ by the snap/rationalisation ~1e-5 in cos)' % (
                    xdeg, float(lo), float(hi), float(hi) - float(lo), info['leaves'], float(rbar), hl[0] / TWO_P, hh[0] / TWO_P,
                    float(lo) <= hh[0] / TWO_P + 2e-5 and float(hi) >= hl[0] / TWO_P - 2e-5))
    except Exception as e:  # noqa
        out('  SIMPLEX ruler ABSENT: %s' % e)
    # (M) MC containment and (R) SixCapDR on a random 6-point target (admission skipped: the ruler is about G_F)
    F = rng.standard_normal((6, 5)); F[:, 0] += 2.0; F /= np.linalg.norm(F, axis=1, keepdims=True)
    F = generic_frame(F, seed=11)
    T = Target(rationalise(F, 24), (2,) * 6, None)
    Ff = T.unit_float()
    try:
        import sixcap2_lib as SC   # READ-ONLY
    except Exception as e:  # noqa
        SC = None
        out('  SIXCAPDR ruler ABSENT: %s' % e)
    for xdeg in (35.0, 50.0):
        cx = (arb.pi() * xdeg / 180).cos()
        lo, hi, info = union_adaptive(T, cx, N4, N3, max_leaves=leaves, tol=1e-6)
        g, se = mc_union(Ff, [math.cos(math.radians(xdeg))], nmc, rng)
        out('  MC k=6 x=%.0f: [%.7f, %.7f] width %.1e (leaves %d)  MC %.6f +- %.6f (4se): %s' % (
            xdeg, float(lo), float(hi), float(hi) - float(lo), info['leaves'], g[0], 4 * se[0],
            'MEETS' if (float(lo) <= g[0] + 4 * se[0] and float(hi) >= g[0] - 4 * se[0]) else 'VIOLATION'))
        if SC is not None:
            r = SC.SixCapDR(Ff).bound(math.cos(math.radians(xdeg)), 64, 32, P4=64, P3=32, want_hi=True)
            out('  SIXCAPDR k=6 x=%.0f: record lo %.7f hi %.7f (64x32 adaptive, %d leaves); mine [%.7f, %.7f] (%d leaves): '
                'enclosures meet %s' % (xdeg, r['lo'], r['hi'], r['n_eval'], float(lo), float(hi), info['leaves'],
                                         (float(lo) <= r['hi'] and float(hi) >= r['lo'])))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['rulers'])
    ap.add_argument('--N4', type=int, default=16)
    ap.add_argument('--N3', type=int, default=8)
    ap.add_argument('--leaves', type=int, default=3000)
    ap.add_argument('--out', default=None)
    ap.add_argument('--skip-leaf', action='store_true')
    args = ap.parse_args()
    fout = open(args.out, 'a') if args.out else None

    def out(s):
        print(s); sys.stdout.flush()
        if fout:
            fout.write(s + '\n'); fout.flush()
    out('# generator lean/cert-gen-census/gen5_slice.py CONTENT-HASH %s' % content_hash())
    out('# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum (rule 5).')
    rulers(out, args.N4, args.N3, args.leaves, skip_leaf=args.skip_leaf)


if __name__ == '__main__':
    main()
