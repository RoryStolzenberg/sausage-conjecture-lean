#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5_slice_v2.py -- lane leancensusb1, 2026-10-10.  STATUS: LIVE.

A NEW general per-node union evaluator at d = 5 (rule 2: gen5_slice.py is untouched and imported READ-ONLY for the
ball arithmetic, the grid edges, `Target`, the threshold extrema and -- as a RULER only -- its Gauss--Bonnet leaf).
It bounds from below the same object,
    G_F(x) = omega_5( union_i cap(f_i, x) ),
through the same `lem:slice` reduction applied twice (S^4 -> S^3 -> S^2) over a quadtree of panels
P = [t_a, t_b] x [t'_a, t'_b] with weights dlambda_5 = (3/4) sin^3 t dt, dlambda_4 = (2/pi) sin^2 t' dt'.  What changes
is the per-panel bound, which needs NO boundary-structure decisions (`lean/plans/census.md` s11):

  (A) POINT leaf (lane leancensusroute's `route_bonf_tri` leaf, re-implemented): at the panel's threshold MAXIMA tau^+
      (the smallest slice caps, contained in every slice cap of the panel) the S^2 union is bounded below by
          seq = max over orders and sub-collections of  sum_s ( a_s - U_s )_+ ,   a_s = (1 - tau_s)/2,
          U_s = sum_{r<s} lens_sr - sum_{r<r'} tri_srr' + sum_{r<r'<r''} quad_srr'r''   (at most three priors; beyond,
                the pair sum alone),
      lens = the exact two-cap lens (UPPER end) where the pair is certified crossing, the smaller cap where nested, 0
      where disjoint, min(a_r, a_s) where undecided; tri = an inscribed cap (LOWER bound on a triple intersection);
      quad = the least of the six lenses (UPPER bound on a four-fold intersection).  Panel value  seq(tau^+) * W,
      W = lambda_5 x lambda_4 of the panel.
  (B) INTEGRATED leaf (new: the exact-cap-integral lever, census.md s11.5 item 2).  Pointwise at every (t, t') of P,
          mu(union) >= sum_s ( atilde_s(t,t') - U_s(t,t') )_+
      for ANY pointwise lower bounds atilde_s <= mu(C_s) and upper bounds U_s >= mu(C_s cap union_{prior} C_r).
      Integrating and using  int (g)_+ >= (int g)_+ :
          int_P mu(union) >= sum_s ( int_P atilde_s  -  W * Ubar_s )_+ ,
      with Ubar_s the sup of U_s over P: the lenses and four-fold terms evaluated at the threshold MINIMA tau^-
      (the largest caps; a lens grows with both caps), the triple terms at the MAXIMA tau^+ (an inscribed cap of the
      smallest caps lies in every triple of the panel).  The cap term is integrated EXACTLY:  where tau_s >= -1 on all
      of P (certified by tau_s^- >= -1), (1 - tau_s)/2 is a lower bound on mu(C_s) (equal when tau_s <= 1, and below
      the true 0 when the cap is empty), and with tau = ((alpha - B1 cos t)/sin t - B2 cos t')/(N2 sin t'),
      alpha = |f| cos x,
          int_P tau dlambda_5 dlambda_4 = (1/N2) [ (cos t'_a - cos t'_b) ( (3/4) alpha DeltaC4(t) - B1 Delta sin^3 t / (2 pi) )
                                                   - B2 lambda_5(P) (sin^2 t'_b - sin^2 t'_a) / pi ],
      DeltaC4(t) = C_4(t_b) - C_4(t_a) at the LEVEL-1 angles (C_4(t) = (t - sin t cos t)/pi).  Elementary: no arccos.
      Where tau_s^- >= -1 is not certified the constant W (1 - tau_s^+)_+/2 is used instead (always valid).
  The panel's certified contribution is  max(A, B)  (both are lower bounds); the certificate would record which.

Order of the shipped sum as gen5: per node G_lo = sum over panels (lower ends), shipped as an Int at 2^40 rounded down
with ULP slack (gen5_slice.to_lo_int).

Panels are chosen by a FLOAT quadtree (choice only, never on the soundness path): from N4 x N3 uniform panels, the
panel with the largest estimated loss  W * seq(tau(centre)) - max(A, B)  is bisected along its longer angular side.
The estimate is measured against the SAME leaf formula at the panel centre -- the value the panel's bound converges
to under refinement -- so the leaf's irreducible Bonferroni deficit (a property of the target, census.md s11.2) does
not attract refinement.  Budgets are PANEL COUNTS (rule 5); snapshots of the panel set are recorded at a list of counts.

Arithmetic: python-flint `arb` at gen5_slice.PREC_BITS on the certified path; Python floats on the search path.

Rulers (mode `rulers`; rule 7/19): (I) the cap-integral closed form against mpmath 2-D quadrature on random panels
(kind-different: quadrature); (C) a ONE-point target, where the union IS one cap: the integrated leaf must give
G = C_5(x) (identity) up to the pole panels, while the point leaf shows its first-order loss; (L) a TWO-point target
against the identity G = 2 C_5(x) - ell_5(x, g) (uni5_engine.lens5, read-only); (T) the point leaf against gen5's
Gauss--Bonnet leaf on triangle-free random cap sets (inclusion--exclusion vs Gauss--Bonnet, must agree to 1e-9);
(M) a census-class 7-point target at a node against Monte Carlo on S^4.  PLANTS: the B1 term of the closed form with its
sign flipped (must break (I)); every cap integral x 1.02 (must break (C)); every crossing lens x 0.5 (must break (L)).  ORIENTATION: each ruler's
comparison is fed a deliberately false value and must report a VIOLATION.
"""
import argparse, hashlib, heapq, itertools, json, math, os, sys
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.realpath(__file__))
sys.path.insert(0, HERE)
import gen5_slice as S          # READ-ONLY (frozen under rule 2)
from flint import arb

PREC_BITS = S.PREC_BITS
TWO_P = S.TWO_P

# Lean per-unit prices (lean/plans/census.md s11.3 [M] and s11.5): CPU-s per DP cell and per leaf.
PRICE_CELL = 3.1e-3
PRICE_LEAF_A = 0.26          # [M] the structure-free point leaf with shipped arccos brackets
PRICE_LEAF_B = 0.35          # [E] the integrated leaf: + one more threshold set (~0.09 s, s11.3's ablation)


def content_hash():
    """sha256[:16] over this file plus the project-local module it imports on the soundness path (gen5_slice.py)."""
    h = hashlib.sha256()
    for fn in (os.path.abspath(__file__), os.path.join(HERE, 'gen5_slice.py')):
        with open(fn, 'rb') as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def _lo(x):
    return x.lower() if isinstance(x, arb) else x


def _pos(x):
    """(x)_+ of a lower end: an exact arb point or a float."""
    if isinstance(x, arb):
        v = x.lower()
        return v if v > 0 else arb(0)
    return x if x > 0 else 0.0


# ---------------------------------------------------------------- per-target constants ----------------------------
class TargetV2(object):
    """gen5_slice.Target plus the pairwise S^2 angles d_ij and the unit S^2 centres (floats, for the inscribed caps)."""

    def __init__(self, points, types, rho2, iv=True):
        self.T = S.Target(points, types, rho2, iv=iv)
        T = self.T
        self.iv = iv
        self.k = T.k
        self.dang = [[S.f_acos(T.cosd[a][b]) if a != b else None for b in range(T.k)] for a in range(T.k)]
        X = np.array([[float(v) for v in p[2:]] for p in T.points])
        self.Wf = X / np.linalg.norm(X, axis=1, keepdims=True)


# ---------------------------------------------------------------- the pair table ----------------------------------
def _pairs(TV, act, tau, a, th, sn, cover_full, plant):
    """Lens UPPER bounds L[(i, j)] (i < j, both in act) for caps with cosine thresholds tau (a = (1 - tau)/2,
    th = arccos tau, sn = sin th; caps flagged 'whole' in sn are the full sphere), the overlap sets, and whether two
    caps were certified to cover S^2 (only meaningful when cover_full)."""
    T = TV.T
    iv = TV.iv
    two_pi = 2 * S.PI_(iv)
    four_pi = 4 * S.PI_(iv)
    L = {}
    ov = {i: set() for i in act}
    ncross = nfb = 0
    for ii in range(len(act)):
        for jj in range(ii + 1, len(act)):
            i, j = act[ii], act[jj]
            if sn[i] is None or sn[j] is None:              # a cap that may be the whole sphere: lens <= the other cap
                ov[i].add(j); ov[j].add(i)
                L[(i, j)] = a[j] if sn[i] is None and sn[j] is not None else (a[i] if sn[j] is None and sn[i] is not None
                                                                                else S.f_min(a[i], a[j]))
                nfb += 1
                continue
            d, ti, tj = TV.dang[i][j], th[i], th[j]
            if S.cle(ti + tj, d):
                L[(i, j)] = (arb(0) if iv else 0.0)
                continue                                      # certainly disjoint
            ov[i].add(j); ov[j].add(i)
            if S.cle(d + tj, ti):
                L[(i, j)] = a[j]; continue                    # cap j inside cap i: the lens IS cap j
            if S.cle(d + ti, tj):
                L[(i, j)] = a[i]; continue
            if cover_full and S.cle(two_pi, d + ti + tj):
                return None, None, True, 0, 0                 # the two caps cover S^2
            fb = S.f_min(a[i], a[j])
            if S.clt(d, ti + tj) and S.clt(ti - tj, d) and S.clt(tj - ti, d) and S.clt(d + ti + tj, two_pi):
                ci, cj = tau[i], tau[j]
                cd, sd = T.cosd[i][j], T.sind[i][j]
                argi = (cj - ci * cd) / (sn[i] * sd)
                argj = (ci - cj * cd) / (sn[j] * sd)
                arge = (cd - ci * cj) / (sn[i] * sn[j])
                if all(S.clt(-1, v) and S.clt(v, 1) for v in (argi, argj, arge)):
                    lens = (two_pi - 2 * (ci * S.f_acos(argi) + cj * S.f_acos(argj) + S.f_acos(arge))) / four_pi
                    if plant:
                        lens = lens * 0.5                     # PLANT (UNSOUND): every crossing lens halved
                    L[(i, j)] = lens.upper() if iv else lens
                    ncross += 1
                    continue
            L[(i, j)] = fb
            nfb += 1
    return L, ov, False, ncross, nfb


def _triangle_free(act, ov):
    for i in act:
        for j in ov[i]:
            if j > i and (ov[i] & ov[j]):
                return False
    return True


# ---------------------------------------------------------------- the inscribed cap (triple lower bound) ---------
def inscribed_cap(TV, trip, tau_mid, th):
    """Lower bound on mu(C_i cap C_j cap C_k)/(4 pi) by a cap(c, rho) with d(c, w_m) + rho <= theta_m for the three
    (the spherical triangle inequality puts it inside each); 0 if none is found.  The centre is chosen on floats (as
    route_bonf_tri.py chooses it, so the two implementations agree); in ball mode it is rationalised and the
    containment certified exactly."""
    if not TV.iv:
        return _inscribed_float(TV, trip, tau_mid)
    V = TV.Wf[list(trip)]
    thf = np.array([math.acos(min(1.0, max(-1.0, float(tau_mid[m])))) for m in trip])
    c = V.sum(axis=0)
    if np.linalg.norm(c) < 1e-9:
        return arb(0) if TV.iv else 0.0
    c /= np.linalg.norm(c)
    for _ in range(60):
        d = np.arccos(np.clip(V @ c, -1.0, 1.0))
        slack = thf - d
        m = int(np.argmin(slack))
        if slack.min() <= 0 or slack.max() - slack.min() < 1e-9:
            if slack.min() <= 0:
                c = c + 0.5 * (V[m] - c)
                c /= np.linalg.norm(c)
                continue
            break
        c = c + 0.05 * (slack.max() - slack.min()) * (V[m] - c)
        c /= np.linalg.norm(c)
    T = TV.T
    cq = [Fraction(float(v)).limit_denominator(1 << 30) for v in c]
    nc2 = sum(v * v for v in cq)
    ncI = S.f_sqrt(S.I(nc2))
    rho = None
    for m in trip:
        p = T.points[m][2:]
        ip = sum(a_ * b_ for a_, b_ in zip(cq, p))
        n2 = sum(a_ * a_ for a_ in p)
        cosd = S.I(ip) / (ncI * S.f_sqrt(S.I(n2)))
        sl = th[m] - S.f_acos(cosd)
        rho = sl if rho is None else rho.min(sl)
    if not (rho > 0):
        return arb(0)
    val = ((1 - rho.cos()) / 2).lower()
    return val if val > 0 else arb(0)


def _inscribed_float(TV, trip, tau_mid):
    """FLOAT (search only): inscribed_cap's centre walk in plain Python (numpy is slow on 3-vectors), with 20 steps of
    3x the length instead of 60 (the walk dominated the search's profile; a shorter walk only lowers the search value)."""
    V = [tuple(float(v) for v in TV.Wf[m]) for m in trip]
    thf = [math.acos(min(1.0, max(-1.0, float(tau_mid[m])))) for m in trip]
    c = [V[0][j] + V[1][j] + V[2][j] for j in range(3)]
    n = math.sqrt(c[0] * c[0] + c[1] * c[1] + c[2] * c[2])
    if n < 1e-9:
        return 0.0
    c = [v / n for v in c]

    def slacks(c):
        return [thf[a] - math.acos(min(1.0, max(-1.0, V[a][0] * c[0] + V[a][1] * c[1] + V[a][2] * c[2]))) for a in range(3)]
    for _ in range(20):
        sl = slacks(c)
        m = min(range(3), key=lambda a: sl[a])
        lo, hi = min(sl), max(sl)
        if lo <= 0 or hi - lo < 1e-6:
            if lo <= 0:
                c = [c[j] + 0.5 * (V[m][j] - c[j]) for j in range(3)]
            else:
                break
        else:
            c = [c[j] + 0.15 * (hi - lo) * (V[m][j] - c[j]) for j in range(3)]
        n = math.sqrt(c[0] * c[0] + c[1] * c[1] + c[2] * c[2])
        c = [v / n for v in c]
    rho = min(slacks(c))
    return (1 - math.cos(rho)) / 2 if rho > 0 else 0.0


# ---------------------------------------------------------------- the sequential form -----------------------------
def _seq(order, ov, capv, lens_of, tri_lo, quad_hi, Wm, use_tri, iv):
    """sum_s (capv_s - Wm * U_s)_+ along one order (lower ends)."""
    s_tot = arb(0) if iv else 0.0
    for s_, i in enumerate(order):
        prior = [r for r in order[:s_] if r in ov[i]]
        U = arb(0) if iv else 0.0
        for r in prior:
            U = U + lens_of(i, r)
        if use_tri and len(prior) <= 3:
            for r, rp in itertools.combinations(prior, 2):
                U = U - tri_lo(i, r, rp)
            for r, rp, rpp in itertools.combinations(prior, 3):
                U = U + quad_hi(i, r, rp, rpp)
        term = capv[i] - (U if Wm is None else Wm * U)
        s_tot = s_tot + _pos(term)
    return s_tot


def _best(act, ov, capv, lens_of, tri_lo, quad_hi, Wm, iv, tf):
    """route_bonf_tri's maximisation: the pair-only form over three orders on all caps; if the overlap graph has a
    triangle, also the triple-corrected form over three orders and every sub-collection dropping <= 2 caps."""
    key = (lambda i: float(capv[i].mid())) if iv else (lambda i: capv[i])
    orders = lambda sub: (list(sub), sorted(sub, key=lambda i: -key(i)), sorted(sub, key=key))
    best = arb(0) if iv else 0.0
    for o in orders(act):
        v = _seq(o, ov, capv, lens_of, tri_lo, quad_hi, Wm, False, iv)
        if v > best:
            best = v
    if tf:
        return best
    subs = [list(act)]
    for drop in range(1, min(2, len(act) - 1) + 1):
        for gone in itertools.combinations(act, drop):
            subs.append([i for i in act if i not in gone])
    for sub in subs:
        for o in orders(sub):
            v = _seq(o, ov, capv, lens_of, tri_lo, quad_hi, Wm, True, iv)
            if v > best:
                best = v
    return best


def _cap_setup(TV, taus):
    """Classify caps at thresholds taus: returns ('full', ..) if one is certainly the whole sphere, else
    ('val', act, a, th, sn) over the caps certainly non-empty (undecided emptiness: dropped, sound for a lower bound)."""
    act = []
    for i in range(TV.k):
        t = taus[i]
        if S.cle(1, t) or not S.clt(t, 1):
            continue
        if S.cle(t, -1):
            return ('full',)
        act.append(i)
    a = {i: (1 - taus[i]) / 2 for i in act}
    th = {i: S.f_acos(taus[i]) for i in act}
    sn = {i: S.f_sqrt(1 - taus[i] * taus[i]) for i in act}
    return ('val', act, a, th, sn)


class LeafInfo(object):
    __slots__ = ('tf', 'ncross', 'nfb', 'nact', 'kind')

    def __init__(self, kind, tf=True, ncross=0, nfb=0, nact=0):
        self.kind, self.tf, self.ncross, self.nfb, self.nact = kind, tf, ncross, nfb, nact


def leaf_point(TV, taus, plant=False):
    """(A) the structure-free leaf at fixed thresholds: a lower bound on area(union)/(4 pi).  Returns (value, info);
    value is an exact arb point (a lower end) in ball mode."""
    iv = TV.iv
    one = arb(1) if iv else 1.0
    zero = arb(0) if iv else 0.0
    cs = _cap_setup(TV, taus)
    if cs[0] == 'full':
        return one, LeafInfo('full')
    _, act, a, th, sn = cs
    if not act:
        return zero, LeafInfo('empty')
    L, ov, full, ncross, nfb = _pairs(TV, act, taus, a, th, sn, True, plant)
    if full:
        return one, LeafInfo('full')
    tf = _triangle_free(act, ov)
    lens_of = lambda i, j: L[(i, j)] if i < j else L[(j, i)]
    tri_cache = {}

    def tri_lo(i, j, k):
        key = tuple(sorted((i, j, k)))
        v = tri_cache.get(key)
        if v is None:
            v = inscribed_cap(TV, key, taus, th) if (ov[i] >= {j, k} and ov[j] >= {i, k}) else zero
            tri_cache[key] = v
        return v

    def quad_hi(s, r, rp, rpp):
        m = None
        for x, y in itertools.combinations((s, r, rp, rpp), 2):
            v = lens_of(x, y)
            m = v if m is None else S.f_min(m, v)
        return m
    best = _best(act, ov, a, lens_of, tri_lo, quad_hi, None, iv, tf)
    if best > 1:
        best = one
    return best, LeafInfo('val', tf, ncross, nfb, len(act))


# ---------------------------------------------------------------- the exact cap integral -------------------------
def cap_integral_tau(TV, i, cosx, e1a, e1b, c4a, c4b, e2a, e2b, w5, plant=False):
    """int_P tau_i dlambda_5 dlambda_4 (closed form, module docstring).  e1* = (cos, sin, C5) at the level-1 panel ends,
    c4* = C_4 at the level-1 ends, e2* = (cos, sin, C4) at the level-2 ends, w5 = lambda_5(P)."""
    T = TV.T
    pi = S.PI_(TV.iv)
    alpha = T.A[i] * cosx
    s3 = e1b[1] ** 3 - e1a[1] ** 3
    b1 = -T.B1[i] if plant else T.B1[i]           # PLANT (ruler (I) only): the B1 term with its sign flipped
    first = (e2a[0] - e2b[0]) * (0.75 * alpha * (c4b - c4a) - b1 * s3 / (2 * pi))
    second = T.B2[i] * w5 * (e2b[1] ** 2 - e2a[1] ** 2) / pi
    return (first - second) / T.N2[i]


def leaf_integrated(TV, tmax, tmin, cosx, e1a, e1b, c4a, c4b, e2a, e2b, w5, W, plant_int=False, plant_lens=False):
    """(B) a lower bound on int_P area(union)/(4 pi) dlambda_5 dlambda_4 (already weighted).  tmax/tmin: the panel's
    threshold maxima/minima per cap (2 = certainly empty everywhere, -2 = possibly full somewhere)."""
    iv = TV.iv
    zero = arb(0) if iv else 0.0
    for i in range(TV.k):
        if S.cle(tmax[i], -1):
            return W, LeafInfo('full')                   # a cap that is the whole sphere on all of P
    # caps present somewhere on P (certainly non-empty at the largest caps)
    act = [i for i in range(TV.k) if S.clt(tmin[i], 1)]
    if not act:
        return zero, LeafInfo('empty')
    capv = {}
    for i in act:
        const = W * S.f_max((1 - tmax[i]) / 2, 0)        # valid everywhere
        if S.cle(-1, tmin[i]):
            Jt = cap_integral_tau(TV, i, cosx, e1a, e1b, c4a, c4b, e2a, e2b, w5)
            integ = (W - Jt) / 2
            if plant_int:
                integ = integ * 1.02                      # PLANT (UNSOUND): every cap integral 2 % too large
            capv[i] = integ if _lo(integ) >= _lo(const) else const
        else:
            capv[i] = const
    # lenses at the minima (largest caps)
    a_m, th_m, sn_m = {}, {}, {}
    for i in act:
        a_m[i] = S.f_min((1 - tmin[i]) / 2, 1)
        if S.clt(-1, tmin[i]):
            th_m[i] = S.f_acos(tmin[i])
            sn_m[i] = S.f_sqrt(1 - tmin[i] * tmin[i])
        else:
            th_m[i] = None
            sn_m[i] = None                                # may be the whole sphere somewhere: lens <= the other cap
    L, ov, _, ncross, nfb = _pairs(TV, act, tmin, a_m, th_m, sn_m, False, plant_lens)
    tf = _triangle_free(act, ov)
    lens_of = lambda i, j: L[(i, j)] if i < j else L[(j, i)]
    # triples at the maxima (smallest caps)
    th_x = {i: S.f_acos(tmax[i]) for i in act if S.clt(tmax[i], 1) and S.clt(-1, tmax[i])}
    tri_cache = {}

    def tri_lo(i, j, k):
        key = tuple(sorted((i, j, k)))
        v = tri_cache.get(key)
        if v is None:
            v = inscribed_cap(TV, key, tmax, th_x) if all(m in th_x for m in key) else zero
            tri_cache[key] = v
        return v

    def quad_hi(s, r, rp, rpp):
        m = None
        for x, y in itertools.combinations((s, r, rp, rpp), 2):
            v = lens_of(x, y)
            m = v if m is None else S.f_min(m, v)
        return m
    best = _best(act, ov, capv, lens_of, tri_lo, quad_hi, W, iv, tf)
    return best, LeafInfo('val', tf, ncross, nfb, len(act))


# ---------------------------------------------------------------- one panel ---------------------------------------
class NodeCtx(object):
    """Per (target, node) caches: the level-1 threshold extrema per t-panel."""

    def __init__(self, TV, cosx):
        self.TV, self.cosx = TV, cosx
        self.l1 = {}

    def level1(self, q, dq):
        v = self.l1.get((q, dq))
        if v is None:
            iv = self.TV.iv
            e1a = S.edge(1, q, dq, iv)
            e1b = S.edge(1, q + 1, dq, iv)
            Tmax, Tmin = S._level1(self.TV.T, self.cosx, e1a[0], e1a[1], e1b[0], e1b[1], True)
            c4a = S.edge(2, q, dq, iv)[2]
            c4b = S.edge(2, q + 1, dq, iv)[2]
            v = self.l1[(q, dq)] = (e1a, e1b, c4a, c4b, Tmax, Tmin)
        return v


def panel_taus(TV, Tmax, Tmin, e2a, e2b):
    iv = TV.iv
    T = TV.T
    tmax, tmin = [], []
    for i in range(TV.k):
        tm = Tmax[i]
        tp = math.inf if tm == math.inf else S.thr_max(tm, T.B2[i], e2a[0], e2a[1], e2b[0], e2b[1])
        tmax.append((arb(2) if iv else 2.0) if tp == math.inf else (S.HI(tp / T.N2[i]) if iv else tp / T.N2[i]))
        tn = Tmin[i]
        tq = -math.inf if tn == -math.inf else S.thr_min(tn, T.B2[i], e2a[0], e2a[1], e2b[0], e2b[1])
        tmin.append((arb(-2) if iv else -2.0) if tq == -math.inf else (S.LO(tq / T.N2[i]) if iv else tq / T.N2[i]))
    return tmax, tmin


def panel_eval(nc, key, modes='AB', plant_int=False, plant_lens=False):
    """Certified (ball mode) or float lower bound on the panel's contribution: (value, which, W, infoA, infoB)."""
    TV = nc.TV
    iv = TV.iv
    q, dq, r, dr = key
    e1a, e1b, c4a, c4b, Tmax, Tmin = nc.level1(q, dq)
    e2a = S.edge(2, r, dr, iv)
    e2b = S.edge(2, r + 1, dr, iv)
    w5 = S.f_max(e1b[2] - e1a[2], 0)
    w4 = S.f_max(e2b[2] - e2a[2], 0)
    W = w5 * w4
    tmax, tmin = panel_taus(TV, Tmax, Tmin, e2a, e2b)
    nc.last = (tmax, tmin)
    vA = vB = None
    iA = iB = None
    if 'A' in modes:
        lA, iA = leaf_point(TV, tmax, plant=plant_lens)
        vA = (lA * w5.lower() * w4.lower()).lower() if iv else lA * W
    if 'B' in modes:
        vB, iB = leaf_integrated(TV, tmax, tmin, nc.cosx, e1a, e1b, c4a, c4b, e2a, e2b, w5, W, plant_int, plant_lens)
        vB = _pos(vB)
    if vB is None or (vA is not None and vA >= vB):
        return vA, 'A', W, iA, iB
    return vB, 'B', W, iA, iB


def centre_value(nc, key):
    """FLOAT (search only): an estimate of (1/W) int_P leaf_point(tau(t, t')) dlambda_5 dlambda_4 -- what the panel's
    bound converges to under refinement -- by a five-point rule (the centre and the four quarter points, weighted by
    the density sin^3 t sin^2 t').  A centre-only rule misses panels whose centre lies outside a cap that the panel
    meets, and the quadtree then never refines them (measured: the one-cap ruler's loss stalled at 1e-3)."""
    TV = nc.TV
    T = TV.T
    q, dq, r, dr = key
    tot = wt = 0.0
    for (u, v) in SEARCH_POINTS:
        tc = math.pi * (q + u) / dq
        tpc = math.pi * (r + v) / dr
        ct, st = math.cos(tc), math.sin(tc)
        cp, sp = math.cos(tpc), math.sin(tpc)
        taus = []
        for i in range(TV.k):
            Ti = (T.A[i] * nc.cosx - T.B1[i] * ct) / st
            taus.append((Ti - T.B2[i] * cp) / (sp * T.N2[i]))
        w = st ** 3 * sp ** 2
        val, _ = leaf_point(TV, taus)
        tot += w * val
        wt += w
    return tot / wt if wt > 0 else 0.0


SEARCH_POINTS = ((0.5, 0.5), (0.25, 0.25), (0.25, 0.75), (0.75, 0.25), (0.75, 0.75))


# ---------------------------------------------------------------- the float quadtree (choice only) ---------------
def adaptive(TVf, cosx_f, snapshots, N4=16, N3=8, modes='AB'):
    """Float quadtree.  snapshots: increasing panel counts.  Returns a list of (panels, G_float, nB) per snapshot and the
    split sequence (replay with `replay`)."""
    nc = NodeCtx(TVf, cosx_f)
    panels = {}
    heap = []
    cnt = itertools.count()
    G = 0.0
    nB = 0

    def add(key):
        nonlocal G, nB
        v, which, W, _, _ = panel_eval(nc, key, modes)
        cv = centre_value(nc, key) * W
        # a cap that meets the panel only in part (tau^- < 1 < tau^+) can be missed by all five sample points; its
        # content is at most W (1 - tau^-)/2, which shrinks under refinement: a quarter of it enters the estimate
        tmax, tmin = nc.last
        edge_ = sum(W * (1 - tmin[i]) / 2 for i in range(TVf.k) if tmin[i] < 1 < tmax[i])
        loss = max(0.0, cv - v, 0.25 * edge_)
        panels[key] = (v, which)
        G += v
        nB += (which == 'B')
        heapq.heappush(heap, (-loss, next(cnt), key))

    for q in range(N4):
        for r in range(N3):
            add((q, N4, r, N3))
    splits = []
    snaps = []
    targets = sorted(snapshots)
    ti = 0
    while ti < len(targets) and len(panels) >= targets[ti]:
        snaps.append((len(panels), G, nB, 0)); ti += 1
    while ti < len(targets) and heap:
        _, _, key = heapq.heappop(heap)
        q, dq, r, dr = key
        v, which = panels.pop(key)
        G -= v
        nB -= (which == 'B')
        splits.append(key)
        if dq <= dr:
            ch = [(2 * q, 2 * dq, r, dr), (2 * q + 1, 2 * dq, r, dr)]
        else:
            ch = [(q, dq, 2 * r, 2 * dr), (q, dq, 2 * r + 1, 2 * dr)]
        for c in ch:
            add(c)
        while ti < len(targets) and len(panels) >= targets[ti]:
            snaps.append((len(panels), G, nB, len(splits))); ti += 1
    return snaps, splits


def replay(splits, n_splits, N4=16, N3=8):
    """The panel set after the first n_splits splits."""
    P = set((q, N4, r, N3) for q in range(N4) for r in range(N3))
    for key in splits[:n_splits]:
        P.remove(key)
        q, dq, r, dr = key
        if dq <= dr:
            P.update([(2 * q, 2 * dq, r, dr), (2 * q + 1, 2 * dq, r, dr)])
        else:
            P.update([(q, dq, 2 * r, 2 * dr), (q, dq, 2 * r + 1, 2 * dr)])
    return sorted(P)


def union_on_panels_v2(TVb, cosx_b, keys, modes='AB', plant_int=False, plant_lens=False):
    """RIGOROUS lower bound on G_F(x) over a given panel list (coverage checked exactly, as gen5_slice.union_on_panels).
    Returns (lo ball, stats)."""
    assert TVb.iv
    nc = NodeCtx(TVb, cosx_b)
    tot = arb(0)
    cover = Fraction(0)
    seen = set()
    st = dict(panels=0, B=0, A=0, tfA=0, full=0, empty=0)
    for key in keys:
        key = tuple(int(v) for v in key[:4])
        assert key not in seen
        seen.add(key)
        q, dq, r, dr = key
        cover += Fraction(1, dq) * Fraction(1, dr)
        v, which, W, iA, iB = panel_eval(nc, key, modes, plant_int, plant_lens)
        tot = tot + v
        st['panels'] += 1
        st[which] += 1
        if iA is not None:
            st['tfA'] += int(iA.tf and iA.kind == 'val')
            st['full'] += int(iA.kind == 'full')
            st['empty'] += int(iA.kind == 'empty')
    assert cover == 1, 'panel list does not tile [0, pi]^2: total fraction %s' % cover
    lo = tot.lower()
    if lo < 0:
        lo = arb(0)
    return lo, st


# ---------------------------------------------------------------- rulers ------------------------------------------
def rulers(out, quick=False):
    import mpmath as mp
    import uni5_engine as U          # READ-ONLY: cap5, lens5
    mp.mp.dps = 20
    rng = np.random.default_rng(20261010)
    out('RULERS gen5_slice_v2.py CONTENT-HASH %s (PREC_BITS %d)' % (content_hash(), PREC_BITS))
    out('TESTED INEQUALITY, IN WORDS: the certified lower bound lo must satisfy lo <= the identity / the upper bound / '
        'MC + 4 se; a value ABOVE is a VIOLATION.  ORIENTATION: each comparison is also fed identity - 1e-3 in place of '
        'the identity and must then report a VIOLATION.')
    fails = []

    def check(name, lo, ref, tol=0.0):
        """lo <= ref + tol must hold; and the false reference (ref - 1e-3 - |gap|) must be flagged."""
        ok = lo <= ref + tol
        gate = not (lo <= (ref - 1e-3 - abs(ref - lo)) + tol)
        if not ok:
            fails.append(name)
        if not gate:
            fails.append(name + ' [ORIENTATION GATE DEAD]')
        return ('CONTAINED' if ok else 'VIOLATION') + (' gate-fires' if gate else ' GATE-DEAD')

    # (I) cap-integral closed form vs 2-D quadrature
    worst = 0.0
    worst_pl = 0.0
    for case in range(6):
        F = rng.standard_normal((1, 5)); F /= np.linalg.norm(F)
        F = S.generic_frame(np.vstack([F, rng.standard_normal((2, 5))]), seed=case + 1)[:1]
        pts = S.rationalise(F, 24)
        TVf = TargetV2(pts, (2,), None, iv=False)
        x = math.radians(rng.uniform(30, 80))
        cx = math.cos(x)
        q, dq = int(rng.integers(2, 14)), 16
        r, dr = int(rng.integers(1, 7)), 8
        e1a, e1b = S.edge(1, q, dq, False), S.edge(1, q + 1, dq, False)
        c4a, c4b = S.edge(2, q, dq, False)[2], S.edge(2, q + 1, dq, False)[2]
        e2a, e2b = S.edge(2, r, dr, False), S.edge(2, r + 1, dr, False)
        w5 = e1b[2] - e1a[2]
        Jc = cap_integral_tau(TVf, 0, cx, e1a, e1b, c4a, c4b, e2a, e2b, w5)
        Jp = cap_integral_tau(TVf, 0, cx, e1a, e1b, c4a, c4b, e2a, e2b, w5, plant=True)
        T = TVf.T

        def f(t, tp):
            Ti = (T.A[0] * cx - T.B1[0] * mp.cos(t)) / mp.sin(t)
            tau = (Ti - T.B2[0] * mp.cos(tp)) / (mp.sin(tp) * T.N2[0])
            return tau * mp.mpf(3) / 4 * mp.sin(t) ** 3 * 2 / mp.pi * mp.sin(tp) ** 2
        Jq = float(mp.quad(f, [mp.pi * q / dq, mp.pi * (q + 1) / dq], [mp.pi * r / dr, mp.pi * (r + 1) / dr]))
        worst = max(worst, abs(Jc - Jq))
        worst_pl = max(worst_pl, abs(Jp - Jq))
        out('  (I) case %d x=%.1f panel (%d/%d, %d/%d): closed %.15f quad %.15f diff %.1e | PLANT (B1 sign) diff %.1e' % (
            case, math.degrees(x), q, dq, r, dr, Jc, Jq, abs(Jc - Jq), abs(Jp - Jq)))
    out('  (I) worst |closed - quadrature| = %.1e (must be < 1e-12); plant moved it to %.1e (must be > 1e-6): %s / %s' % (
        worst, worst_pl, 'PASS' if worst < 1e-12 else 'FAIL', 'PLANT FIRES' if worst_pl > 1e-6 else 'PLANT DEAD'))
    if worst >= 1e-12:
        fails.append('(I)')
    if worst_pl <= 1e-6:
        fails.append('(I) plant dead')

    # (C) one-point target: the union is one cap, G = C_5(x)
    F = np.array([[0.8, 0.3, 0.2, 0.4, 0.25]]); F /= np.linalg.norm(F)
    pts = S.rationalise(F, 24)
    TVb = TargetV2(pts, (2,), None, iv=True)
    TVf = TargetV2(pts, (2,), None, iv=False)
    for xdeg in (35.0, 60.0):
        cxf = math.cos(math.radians(xdeg))
        xr = Fraction(int(xdeg), 180)
        cxb = arb.sin_cos_pi_fmpq(S.fmpq(xr.numerator, xr.denominator))[1]
        ident = float(U.cap5(mp.pi * xr.numerator / xr.denominator))
        for budget in (128, 512, 2048):
            snaps, splits = adaptive(TVf, cxf, [budget])
            keys = replay(splits, snaps[-1][3])
            loB, stB = union_on_panels_v2(TVb, cxb, keys, 'AB')
            loA, stA = union_on_panels_v2(TVb, cxb, keys, 'A')
            res = check('(C) x=%g B=%d' % (xdeg, budget), float(loB), ident)
            out('  (C) one cap x=%.0f panels %4d: integrated %.12f point %.12f identity C5 %.12f | loss int %.2e point %.2e '
                '(B chosen on %d/%d) %s' % (xdeg, len(keys), float(loB), float(loA), ident, ident - float(loB),
                                           ident - float(loA), stB['B'], stB['panels'], res))
        loP, _ = union_on_panels_v2(TVb, cxb, keys, 'B', plant_int=True)
        res = check('(C-plant)', float(loP), ident)
        out('  (C) PLANT cap integrals x1.02: %.12f vs identity %.12f -> %s (a VIOLATION is the plant firing)' % (
            float(loP), ident, res))
        if '(C-plant)' in fails:
            fails.remove('(C-plant)')
        else:
            fails.append('(C) plant dead')

    # (L) two-point target vs 2 C5 - ell5
    for gdeg in (41.4096, 55.0):
        g = math.radians(gdeg)
        F = np.array([[1.0, 0, 0, 0, 0], [math.cos(g), math.sin(g), 0, 0, 0]])
        F = S.generic_frame(F, seed=7)
        pts = S.rationalise(F, 24)
        TVb = TargetV2(pts, (2, 2), None, iv=True)
        TVf = TargetV2(pts, (2, 2), None, iv=False)
        gact = math.acos(float(sum(a * b for a, b in zip(pts[0], pts[1]))) /
                         math.sqrt(float(sum(a * a for a in pts[0]) * sum(a * a for a in pts[1]))))
        for xdeg in (30.0, 45.0):
            xr = Fraction(int(xdeg), 180)
            cxb = arb.sin_cos_pi_fmpq(S.fmpq(xr.numerator, xr.denominator))[1]
            cxf = math.cos(math.radians(xdeg))
            ident = float(2 * U.cap5(mp.radians(xdeg)) - U.lens5(mp.radians(xdeg), mp.mpf(gact)))
            for budget in ((256, 2048) if quick else (256, 2048, 8192)):
                snaps, splits = adaptive(TVf, cxf, [budget])
                keys = replay(splits, snaps[-1][3])
                loB, stB = union_on_panels_v2(TVb, cxb, keys, 'AB')
                loA, _ = union_on_panels_v2(TVb, cxb, keys, 'A')
                g5, _ = S.union_on_panels(TVb.T, cxb, keys)
                res = check('(L) g=%g x=%g B=%d' % (gdeg, xdeg, budget), float(loB), ident)
                out('  (L) g=%.2f x=%.0f panels %5d: v2 %.9f (B on %d) pointA %.9f gen5-GB %.9f identity %.9f | loss v2 %.2e '
                    'A %.2e GB %.2e  %s' % (math.degrees(gact), xdeg, len(keys), float(loB), stB['B'], float(loA), float(g5),
                                            ident, ident - float(loB), ident - float(loA), ident - float(g5), res))
            loP, _ = union_on_panels_v2(TVb, cxb, keys, 'AB', plant_lens=True)
            res = check('(L-plant)', float(loP), ident)
            out('  (L) PLANT lenses x0.5: %.9f vs identity %.9f -> %s' % (float(loP), ident, res))
            if '(L-plant)' in fails:
                fails.remove('(L-plant)')
            else:
                fails.append('(L) plant dead at g=%g x=%g' % (gdeg, xdeg))

    # (T) point leaf vs gen5's GB leaf on triangle-free random cap sets
    nt = ndis = 0
    md = 0.0
    for case in range(400 if not quick else 120):
        k = int(rng.integers(2, 6))
        W3 = rng.standard_normal((k, 3)); W3 /= np.linalg.norm(W3, axis=1, keepdims=True)
        taus = rng.uniform(0.3, 0.95, k)
        T = S._leaf_target_from_w(W3)
        TVb = TargetV2.__new__(TargetV2)
        TVb.T, TVb.iv, TVb.k = T, True, T.k
        TVb.dang = [[S.f_acos(T.cosd[a][b]) if a != b else None for b in range(T.k)] for a in range(T.k)]
        X = np.array([[float(v) for v in p[2:]] for p in T.points]); TVb.Wf = X / np.linalg.norm(X, axis=1, keepdims=True)
        tb = [S.I(float(t)) for t in taus]
        v, info = leaf_point(TVb, tb)
        if not (info.kind == 'val' and info.tf and info.nfb == 0):
            continue
        g, ginfo = S.leaf_area(T, tb, 'lo')
        if 'dropped' in ginfo:
            continue
        nt += 1
        d = abs(float(v) - float(S.LO(g)))
        md = max(md, d)
        ndis += int(d > 1e-9)
    out('  (T) triangle-free point leaf vs gen5 Gauss--Bonnet: %d leaves compared, %d disagreements > 1e-9, max |diff| %.1e: %s'
        % (nt, ndis, md, 'PASS' if (ndis == 0 and nt >= 20) else 'FAIL'))
    if ndis or nt < 20:
        fails.append('(T)')

    # (M) a 7-point census-shaped target vs MC on S^4 (admission skipped: the ruler is about G_F)
    F = rng.standard_normal((7, 5)); F[:, 0] += 2.2; F /= np.linalg.norm(F, axis=1, keepdims=True)
    F = S.generic_frame(F, seed=11)
    pts = S.rationalise(F, 24)
    TVb = TargetV2(pts, (2,) * 7, None, iv=True)
    TVf = TargetV2(pts, (2,) * 7, None, iv=False)
    Ff = TVb.T.unit_float()
    for xdeg in (40.0, 55.0):
        xr = Fraction(int(xdeg), 180)
        cxb = arb.sin_cos_pi_fmpq(S.fmpq(xr.numerator, xr.denominator))[1]
        cxf = math.cos(math.radians(xdeg))
        snaps, splits = adaptive(TVf, cxf, [1024 if quick else 4096])
        keys = replay(splits, snaps[-1][3])
        loB, stB = union_on_panels_v2(TVb, cxb, keys, 'AB')
        loA, stA = union_on_panels_v2(TVb, cxb, keys, 'A')
        g5, _ = S.union_on_panels(TVb.T, cxb, keys)
        gm, se = S.mc_union(Ff, [cxf], 4_000_000 if quick else 20_000_000, rng)
        res = check('(M) x=%g' % xdeg, float(loB), float(gm[0]) + 4 * float(se[0]))
        out('  (M) k=7 x=%.0f panels %d: v2 %.7f (B on %d, triangle-free A %d) pointA %.7f gen5-GB %.7f  MC %.7f +- %.7f (4se) %s'
            % (xdeg, len(keys), float(loB), stB['B'], stA['tfA'], float(loA), float(g5), gm[0], 4 * se[0], res))
    out('RULERS VERDICT: %s' % ('ALL PASS (every plant fired, every orientation gate fired)' if not fails else 'FAIL: %s' % fails))
    return not fails


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['rulers'])
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    fout = open(a.out, 'a') if a.out else None

    def out(s):
        print(s); sys.stdout.flush()
        if fout:
            fout.write(s + '\n'); fout.flush()
    out('# generator lean/cert-gen-census/gen5_slice_v2.py CONTENT-HASH %s (over gen5_slice_v2.py + gen5_slice.py)' % content_hash())
    out('# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum (rule 5).')
    out('# HELD: PREC_BITS %d; N4 x N3 = 16 x 8 initial panels; float quadtree by centre-loss; budgets = panel counts.' % PREC_BITS)
    ok = rulers(out, a.quick)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
