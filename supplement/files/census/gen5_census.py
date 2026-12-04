#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5_census.py -- lane gen5, 2026-10-09.  STATUS: LIVE.

The floor-to-DP pipeline for the d = 5 census closure classes: `lem:contraction-bound` floors from the two union
evaluators -- the regular-simplex recursion (`gen5h1_simplex.simplex_floor`, `lem:simplex-rec`) and the general slicing
evaluator (`gen5_slice.union_adaptive`, `lem:slice` + Gauss--Bonnet) -- combined with uni5's A = EMPTY floors (FW, DS,
Bonferroni) by the running max, then the exact int64 DP of `uni5_engine` (imported READ-ONLY; `lem:dp-sound`,
`prop:norm-kernel` (iii)) at the coarsest grid that clears eps = 5e-5.

Per class (block, m, (k1,k2,k3)):
  MEASURE (float; choice only, never on the soundness path)
    1. the A-type subsets (|A| in {5, 6, 7}, |A| <= m) and for each a MENU of targets: the tight target (all pairs at
       cos g_ij, |A| <= 5), the regular simplex S_5(gamma_A) (|A| = 5; evaluated EXACTLY by gen5h1), and general targets
       hill-climbed on a common-random-number Monte-Carlo union at reference angles x_ref (warm-started along x);
       every target is snapped to strict slack, rotated to a generic frame, rationalised (dyadic, 24 bits) and ADMITTED
       EXACTLY in Q (gen5_slice.admit) before it is used anywhere;
    2. per node x_i of the DP grid the floor f_i = max over the menu of [G_F(x_i) + lambda_DS(B)] (lambda from
       lem:contraction-bound (ii) with the lens closed form), combined with uni5's floors by the running max; the float
       DP value with the instrument re-searched; the best subset kept;
    3. the grid ladder: the coarsest rung whose float value clears eps + slack;
    4. node thinning: the union floor applied at every s-th node of its window (running max carries it), the largest s
       that still clears;
    5. panel budget: the general evaluator's float lower bound at leaf budgets B (adaptive quadtree), the smallest B
       at which the DP still clears with the certified-style floors.
  CERTIFY (exact)
    6. rigorous floors at the chosen nodes: gen5h1 (regular) and gen5_slice rigorous lower bounds over the float-chosen
       panel trees (general), lambda in integers, f_i Ints at 2^40 rounded down; a_i from f_i; uni5's exact DP, big-int
       recheck, orientation gate, floor and budget plants, band ruler; a sidecar JSON per row with the DP data (uni5's
       keys) plus `floor_cert` (targets, nodes, panels, lo Ints, lambda ingredients, the regular tables' certificates).
Verdict in words: the row CLEARS when the certified integer s + P_0(j_s) - Delta - CHARGE is at least the target
ceil((1 + 5e-5)(15/8) 2^40) + 1 (uni5_engine.target_int); margin printed = (value - charge)/T_5 - 1 in T units.
Held settings are printed in every header (rule 19); budgets are node counts, leaf counts and J (rule 5).
"""
import argparse, hashlib, itertools, json, math, os, sys, time
from fractions import Fraction
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.realpath(__file__))
CHAIN = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'chain')   # campaign data and READ-ONLY rulers
sys.path.insert(0, HERE)
import uni5_engine as U        # READ-ONLY (frozen under rule 2)
import gen5_slice as S
import gen5h1_simplex as H
from flint import arb

OUT = os.path.join(CHAIN, 'gen5_out')
EPS = float(U.EPS_PAPER)
T5 = float(U.T5)
TWO_P = U.TWO_P


def content_hash():
    """sha256[:16] over this file and every project-local module on its soundness path."""
    h = hashlib.sha256()
    for fn in ('gen5_census.py', 'gen5_slice.py', 'gen5h1_simplex.py', 'uni5_engine.py'):
        with open(os.path.join(HERE, fn), 'rb') as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ---------------------------------------------------------------- class context -----------------------------------
class Ctx(object):
    def __init__(self, block, m, counts):
        self.cls = U.Census(block, m, counts)
        c = self.cls
        self.rho2 = {0: c.L2 * c.L2, 1: c.L3 * c.L3, 2: Fraction(8)}
        self.pc = c.point_classes()
        self.cosg = {}
        for a in range(3):
            for b in range(3):
                self.cosg[(a, b)] = float(mp.cos(c.g[(min(a, b), max(a, b))]))
        self.name = c.name

    def cosg_matrix(self, types):
        k = len(types)
        M = np.ones((k, k))
        for i in range(k):
            for j in range(k):
                if i != j:
                    M[i, j] = self.cosg[(types[i], types[j])]
        return M

    def type_subsets(self, kA):
        subs = set()
        for combo in itertools.combinations(range(self.cls.m), kA):
            subs.add(tuple(sorted(self.pc[i] for i in combo)))
        return sorted(subs)

    def B_types(self, A_types):
        B = list(self.pc)
        for t in A_types:
            B.remove(t)
        return B


# ---------------------------------------------------------------- the leftover lambda (lem:contraction-bound (ii)) --
def lambda_ds_ints(ctx, grid, fl, A_types, B_types):
    """lambda_i (Int at 2^P) at every node i <= pi/2 for the leftover B: S1' = sum_{b in B}(C - sum_{a in A} ell_ab)_+,
    S2' = sum_{b<b' in B} ell_bb', DS maximised over kappa = 1..|B|; 0 where B is empty or the node is beyond pi/2."""
    half = grid.J // 2
    lam = []
    for i in range(grid.n + 1):
        if grid.m[i] > half or not B_types:
            lam.append(0); continue
        C = grid.Cbar[grid.m[i]][0]
        S1 = 0
        for tb in B_types:
            sub = sum(fl['lens_hi'][str((min(tb, ta), max(tb, ta)))][i] for ta in A_types)
            S1 += max(0, C - sub)
        S2 = 0
        for p in range(len(B_types)):
            for q in range(p + 1, len(B_types)):
                a, b = sorted((B_types[p], B_types[q]))
                S2 += fl['lens_hi'][str((a, b))][i]
        best = 0
        for kappa in range(1, len(B_types) + 1):
            best = max(best, (2 * S1 * kappa - 2 * S2) // (kappa * (kappa + 1)))
        lam.append(best)
    return lam


# ---------------------------------------------------------------- targets (float search) --------------------------
def gram_to_points(Gm):
    w, V = np.linalg.eigh(Gm)
    if w.min() < -1e-9 or (w > 1e-9).sum() > 5:
        return None
    w = np.clip(w, 0, None)
    X = V * np.sqrt(w)
    idx = np.argsort(-w)[:5]
    Pm = np.zeros((Gm.shape[0], 5))
    Pm[:, :len(idx)] = X[:, idx]
    return Pm / np.linalg.norm(Pm, axis=1, keepdims=True)


def tight_init(cosg):
    return gram_to_points(cosg.copy())


def pointed_init(cosg, centre):
    """centre + regular 4-simplex cone at the largest admissible cone angle (uni5_price's P shape)."""
    k = cosg.shape[0]
    if k != 6:
        return None
    cone = [i for i in range(k) if i != centre]
    g_cone = min(math.acos(cosg[i, j]) for i in cone for j in cone if i < j)
    g_cc = min(math.acos(cosg[centre, i]) for i in cone)
    c2 = (math.cos(g_cone) + 0.25) / 1.25
    th = min(math.acos(math.sqrt(c2)), g_cc)
    S_ = np.eye(5) - np.full((5, 5), 1 / 5)
    w, V = np.linalg.eigh(S_)
    Bm = V[:, 1:]
    v = S_ @ Bm; v /= np.linalg.norm(v, axis=1, keepdims=True)
    F = np.zeros((6, 5)); F[centre, 0] = 1.0
    for n_, i in enumerate(cone):
        F[i, 0] = math.cos(th); F[i, 1:] = math.sin(th) * v[n_]
    return F


class CRN(object):
    """Common random numbers for the hill-climb (one fixed sample on S^4)."""

    def __init__(self, N, rng):
        u = rng.standard_normal((N, 5))
        self.u = u / np.linalg.norm(u, axis=1, keepdims=True)

    def value(self, F, cosx):
        return float((((self.u @ F.T).max(axis=1)) >= cosx).mean())


def climb(F0, cosg, cosx, crn, rng, steps=1200, T0=0.06, penalty=30.0):
    k = len(F0)
    F = F0 / np.linalg.norm(F0, axis=1, keepdims=True)

    def score(F):
        G = F @ F.T
        viol = np.clip(cosg - G, 0, None)[np.triu_indices(k, 1)].sum()
        return crn.value(F, cosx) - penalty * viol
    sc = score(F)
    T = T0
    for s in range(steps):
        i = rng.integers(k)
        F2 = F.copy()
        F2[i] = F[i] + T * rng.standard_normal(5)
        F2[i] /= np.linalg.norm(F2[i])
        sc2 = score(F2)
        if sc2 >= sc:
            F, sc = F2, sc2
        if s % 300 == 299:
            T *= 0.6
    return F, sc


def polish_slsqp(F0, cosg, cosx, crn, width=0.012, maxiter=120):
    """Polish a target by SLSQP on a SMOOTHED common-random-number objective, mean sigmoid((max_i <u,f_i> - cos x)/width),
    with the Gram constraints <f_i,f_j> >= cos g_ij and |f_i| = 1 (choice only).  Returns (F, ok)."""
    from scipy.optimize import minimize
    k = len(F0)
    u = crn.u[:100_000]          # a subsample keeps the polish to tens of seconds; the floor is re-measured afterwards
    tri = np.triu_indices(k, 1)

    def unpack(z):
        F = z.reshape(k, 5)
        return F

    def obj(z):
        F = unpack(z)
        Mx = (u @ F.T).max(axis=1)
        s = (Mx - cosx) / width
        return -float(np.mean(1.0 / (1.0 + np.exp(-np.clip(s, -40, 40)))))

    cons = [{'type': 'ineq', 'fun': lambda z: (unpack(z) @ unpack(z).T)[tri] - cosg[tri]},
            {'type': 'eq', 'fun': lambda z: np.sum(unpack(z) ** 2, axis=1) - 1.0}]
    z0 = (F0 / np.linalg.norm(F0, axis=1, keepdims=True)).ravel()
    try:
        res = minimize(obj, z0, method='SLSQP', constraints=cons, options={'maxiter': maxiter, 'ftol': 1e-9})
        F = unpack(res.x)
        F = F / np.linalg.norm(F, axis=1, keepdims=True)
        G = F @ F.T
        viol = float(np.clip(cosg - G, 0, None)[tri].max())
        return F, viol < 2e-4
    except Exception:  # noqa
        return F0, False


def finish_target(ctx, F, types, rng, bits=24):
    """snap to strict slack, rotate to a generic frame, rationalise, ADMIT exactly; returns (points, slack) or None."""
    cosg = ctx.cosg_matrix(types)
    for slack in (4e-6, 2e-5, 1e-4, 5e-4):
        Fs, ok = S.snap_to_slack(F, cosg, slack=slack)
        if not ok:
            continue
        try:
            Fg = S.generic_frame(Fs, seed=int(rng.integers(1 << 30)))
        except RuntimeError:
            continue
        pts = S.rationalise(Fg, bits)
        ok, sl, why = S.admit(pts, types, ctx.rho2)
        if ok:
            return pts, sl
    return None


def build_menu(ctx, A_types, x_refs_deg, rng, crn, restarts=3, log=None, steps=1200):
    """Targets for one A-type subset: a list of dicts {kind, points, types, slack}."""
    cosg = ctx.cosg_matrix(A_types)
    kA = len(A_types)
    menu = []
    inits = []
    if kA <= 5:
        Ft = tight_init(cosg)
        if Ft is not None:
            inits.append(('tight', Ft))
    if kA == 6:
        for ci in sorted(set(range(6)), key=lambda i: A_types[i]):
            if ci > 0 and A_types[ci] == A_types[ci - 1]:
                continue
            Fp = pointed_init(cosg, ci)
            if Fp is not None:
                inits.append(('pointed%d' % A_types[ci], Fp))
    # exact targets straight from the inits (tight is admissible by construction up to the snap)
    for name, F0 in inits:
        r = finish_target(ctx, F0, A_types, rng)
        if r is not None:
            menu.append({'kind': name, 'points': r[0], 'types': A_types, 'slack': r[1]})
    # general targets hill-climbed at each reference angle, warm-started from the previous angle's optimum
    prev = None
    for xd in x_refs_deg:
        cosx = math.cos(math.radians(xd))
        best, bestF = -1, None
        starts = []
        if prev is not None:
            starts.append(prev)
        starts += [F for _, F in inits]
        while len(starts) < restarts + len(inits):
            F = np.full((kA, 5), 0.0) + rng.standard_normal((kA, 5)) * 0.35 + np.array([1, 0, 0, 0, 0])
            starts.append(F / np.linalg.norm(F, axis=1, keepdims=True))
        for F0 in starts:
            F, sc = climb(F0, cosg, cosx, crn, rng, steps=steps)
            if sc > best:
                best, bestF = sc, F
        Fp, okp = polish_slsqp(bestF, cosg, cosx, crn)
        if okp:
            Fp, _ = S.snap_to_slack(Fp, cosg, slack=4e-6)
            vp = crn.value(Fp, cosx)
            if vp >= crn.value(bestF, cosx) - 1e-6:
                bestF = Fp
        prev = bestF
        r = finish_target(ctx, bestF, A_types, rng)
        if r is not None:
            menu.append({'kind': 'general@%g' % xd, 'points': r[0], 'types': A_types, 'slack': r[1]})
        elif log:
            log('    (general target at x_ref %g could not be admitted; skipped)' % xd)
    return menu


def regular_rho_bar(ctx, A_types):
    """rho_bar >= cos gamma_A rational (dyadic, rounded up): the least separation among the pairs of A."""
    cmax = max(ctx.cosg[(min(a, b), max(a, b))] for a, b in itertools.combinations(A_types, 2))
    # exact: cos g = N/sqrt(D2); round up via mpmath at 40 digits
    best = None
    for a, b in itertools.combinations(A_types, 2):
        N, D2 = S.cos_g_sq(ctx.rho2[a], ctx.rho2[b])
        v = mp.mpf(N.numerator) / N.denominator / mp.sqrt(mp.mpf(D2.numerator) / D2.denominator)
        if best is None or v > best:
            best = v
    return Fraction(int(mp.ceil(best * TWO_P)) + 1, TWO_P)


# ---------------------------------------------------------------- float floors ------------------------------------
def mc_floor_targets(ctx, grid, menu, N, rng, sigmas=3.0):
    """Float G_F(x_i) - sigmas*se for every menu target at every node <= pi/2 (one MC pass per target)."""
    half = grid.J // 2
    idx = [i for i in range(grid.n + 1) if grid.m[i] <= half]
    cosx = [math.cos(float(grid.x[i])) for i in idx]
    out = []
    for tgt in menu:
        F = np.array([[float(v) for v in p] for p in tgt['points']])
        F /= np.linalg.norm(F, axis=1, keepdims=True)
        G, se = S.mc_union(F, cosx, N, rng)
        out.append(np.maximum(G - sigmas * se, 0.0))
    return idx, out


def regular_floor_ints(ctx, grid, A_types, M=16000):
    """Exact gen5h1 lower bounds (Ints) for S_5(gamma_A) at every node <= pi/2; returns (idx, lo_ints, rho_bar, cert)."""
    half = grid.J // 2
    idx = [i for i in range(grid.n + 1) if grid.m[i] <= half]
    rb = regular_rho_bar(ctx, A_types)
    tbars = [Fraction(grid.cosT[grid.m[i]][1], TWO_P) for i in idx]     # cos x_i rounded UP (t_bar >= cos x)
    lo, hi, cert = H.simplex_floor(5, rb, tbars, M)
    return idx, lo, rb, cert


def combine_floor(grid, base_f, extra):
    """running max of base_f and extra (both Int lists over all nodes; extra may be shorter), capped at 2^P."""
    f, run = [], 0
    for i in range(grid.n + 1):
        v = max(base_f[i], extra[i] if i < len(extra) else 0)
        run = max(run, v)
        f.append(min(run, TWO_P))
    f[grid.n] = TWO_P
    return f


def cap_floor(grid, st, f):
    """Keep a floor below Boole's ceiling, f_i <= Cbar[m_i + c_i].hi (pricing hygiene; a certified floor never exceeds
    the ceiling for a real code, and uni5's plants rely on an admissible cell in every band)."""
    return [min(v, int(grid.Chi[min(grid.m[i] + st['c'][i], grid.J)])) for i, v in enumerate(f)]


def best_instrument(ctx, gs, st, fine=False):
    best_v, best_sp = U.search_value(ctx.cls, gs, st, None)[0], None
    for sp in U.instrument_grid(ctx.cls, gs, 'coarse'):
        v = U.search_value(ctx.cls, gs, st, sp)[0]
        if v > best_v:
            best_v, best_sp = v, sp
    if fine and best_v - 1 < 0.02:
        for sp in U.instrument_grid(ctx.cls, gs, 'fine'):
            v = U.search_value(ctx.cls, gs, st, sp)[0]
            if v > best_v:
                best_v, best_sp = v, sp
    return best_sp, best_v


def dp_value_with_floor(ctx, grid, st, f, sp):
    st2 = dict(st)
    st2['a'] = U.a_from_f(grid, cap_floor(grid, st, f))
    return U.search_value(ctx.cls, grid, st2, sp)[0]


# ---------------------------------------------------------------- the per-class driver ----------------------------
def header(out, args):
    out('# generator lean/cert-gen-census/gen5_census.py CONTENT-HASH %s (over gen5_census.py + gen5_slice.py + gen5h1_simplex.py + '
        'uni5_engine.py); gen5_slice hash %s' % (content_hash(), S.content_hash()))
    out('# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum in this file (rule 5).')
    out('# HELD (not varied): d = 5; P = 40; ULP = 4; T_5 = 15/8; eps = 5e-5 (lem:five-norms); blocks/thresholds, gamma, '
        'hole, kernel, A = EMPTY floors, DP, (D4) ceiling, D superset: all as uni5_engine (its header); union floors: '
        'lem:contraction-bound with A = the target types, lambda = DS over B (option (ii)); targets rational, admitted '
        'exactly; regular target S_5(gamma_A) via gen5h1 M = %d; general evaluator: adaptive quadtree from %dx%d, float '
        'refinement (choice), rigorous arb lower bounds on the final panels (PREC_BITS %d); MC N = %d (choice only), '
        'sigmas %.1f; x_refs %s deg; search grid J%d; ladder slack %g; node strides tried %s; leaf budgets tried %s.' % (
            args.M, args.N4, args.N3, S.PREC_BITS, args.N, args.sigmas, args.xrefs, args.search_J, args.slack,
            args.strides, args.budgets))
    out('# TESTED INEQUALITY, IN WORDS: the row CLEARS when the certified integer s + P_0(j_s) - Delta - CHARGE is AT '
        'LEAST ceil((1 + 5e-5)(15/8) 2^40) + 1; margin printed = (value - charge)/T_5 - 1 (T units).')


def run_class(ctx, args, out, committed=None):
    t_start = time.time()
    cls = ctx.cls
    rng = np.random.default_rng(args.seed)
    crn = CRN(args.crn, rng)
    gs = U.Grid(args.search_J, 1, cls.gamma)
    st_s = U.row_structure(cls, gs, None)
    base_s = st_s['floors']['f']
    sp0, v0 = best_instrument(ctx, gs, st_s)
    out('class %s  gamma %.4f deg  m %d  committed %s' % (cls.name, float(cls.gamma / U.DEG), cls.m, committed))
    out('  A = EMPTY on %s (n = %d): value %.6f T (instrument %s)' % (gs.name, gs.n, v0, U.spec_key(sp0)))
    sizes = [k for k in (5, 6, 7) if k <= cls.m]
    if args.sizes:
        sizes = [int(v) for v in args.sizes.split(',')]
    xrefs = [float(v) for v in args.xrefs.split(',')]
    # ---- step 1-2: subsets and menus, scored on the search grid
    # ---- step 1a: SCREEN the subsets cheaply (tight + regular for |A| = 5; one short climb at 42 deg for |A| >= 6)
    screen = []
    for kA in sizes:
        for A_types in ctx.type_subsets(kA):
            B_types = ctx.B_types(A_types)
            menu = build_menu(ctx, A_types, [42.0] if kA >= 6 else [], rng, crn, restarts=1, log=out, steps=500)
            idx, Gs = mc_floor_targets(ctx, gs, menu, args.N // 4, rng, args.sigmas)
            lam = lambda_ds_ints(ctx, gs, st_s['floors'], list(A_types), B_types)
            per_target = []
            for tgt, G in zip(menu, Gs):
                extra = [0] * (gs.n + 1)
                for j, i in enumerate(idx):
                    extra[i] = min(TWO_P, int(G[j] * TWO_P) + lam[i])
                per_target.append(extra)
            if kA == 5:
                try:
                    ridx, rlo, rb, rcert = regular_floor_ints(ctx, gs, A_types, 2000)
                    extra = [0] * (gs.n + 1)
                    for j, i in enumerate(ridx):
                        extra[i] = min(TWO_P, max(0, rlo[j]) + lam[i])
                    per_target.append(extra)
                except Exception as e:  # noqa
                    out('    regular target at %s unavailable: %s' % (A_types, e))
            if not per_target:
                continue
            best_each = [max(pt[i] for pt in per_target) for i in range(gs.n + 1)]
            f_comb = combine_floor(gs, base_s, best_each)
            vs = dp_value_with_floor(ctx, gs, st_s, f_comb, sp0)
            screen.append((vs, kA, A_types))
            out('  screen |A| = %d types %s: %.6f T (%d cheap targets)' % (kA, A_types, vs, len(per_target)))
    screen.sort(key=lambda t: -t[0])
    top = screen[:args.top]
    out('  top subsets by the screen: %s' % ', '.join('%s %.5f' % (t[2], t[0]) for t in top))
    cands = []
    for (vs, kA, A_types) in top:
        if True:
            B_types = ctx.B_types(A_types)
            menu = build_menu(ctx, A_types, xrefs, rng, crn, restarts=args.restarts, log=out, steps=args.steps)
            idx, Gs = mc_floor_targets(ctx, gs, menu, args.N, rng, args.sigmas)
            lam = lambda_ds_ints(ctx, gs, st_s['floors'], list(A_types), B_types)
            per_target = []
            for tgt, G in zip(menu, Gs):
                extra = [0] * (gs.n + 1)
                for j, i in enumerate(idx):
                    extra[i] = min(TWO_P, int(G[j] * TWO_P) + lam[i])
                per_target.append(extra)
            # regular simplex (exact) for |A| = 5
            reg = None
            if kA == 5:
                try:
                    ridx, rlo, rb, rcert = regular_floor_ints(ctx, gs, A_types, args.M)
                    extra = [0] * (gs.n + 1)
                    for j, i in enumerate(ridx):
                        extra[i] = min(TWO_P, max(0, rlo[j]) + lam[i])
                    per_target.append(extra)
                    menu.append({'kind': 'regular', 'points': None, 'types': A_types, 'slack': None, 'rho_bar': rb})
                    reg = rb
                except Exception as e:  # noqa
                    out('    regular target at %s unavailable: %s' % (A_types, e))
            if not per_target:
                continue
            best_each = [max(pt[i] for pt in per_target) for i in range(gs.n + 1)]
            f_comb = combine_floor(gs, base_s, best_each)
            st2 = dict(st_s); st2['a'] = U.a_from_f(gs, cap_floor(gs, st_s, f_comb))
            sp, v = best_instrument(ctx, gs, st2, fine=args.fine)   # the R = 2 set too (uni5's instrument grid)
            # per-target solo values (which targets carry the class)
            solo = []
            for tgt, pt in zip(menu, per_target):
                fc = combine_floor(gs, base_s, pt)
                solo.append((tgt['kind'], dp_value_with_floor(ctx, gs, st_s, fc, sp)))
            out('  |A| = %d types %s: menu %d targets -> value %.6f T (%+.6f) instrument %s; solo: %s' % (
                kA, A_types, len(menu), v, v - 1, U.spec_key(sp), ', '.join('%s %.5f' % s for s in solo)))
            cands.append((v, kA, A_types, B_types, menu, per_target, sp))
    if not cands:
        out('  RESULT %s: no admissible target menu' % cls.name)
        return None
    cands.sort(key=lambda t: -t[0])
    out('  subsets carried through the ladder: %s' % ', '.join('%s %.5f' % (c_[2], c_[0]) for c_ in cands[:args.top]))

    def floors_on_grid(g, stg, cand, extra_targets=()):
        """Per-target floor Int lists on grid g for one candidate subset (MC for the point targets, exact for the
        regular one, plus any per-node polished targets {node: points})."""
        v_, kA_, A_types_, B_types_, menu_, _, sp_ = cand
        lam_ = lambda_ds_ints(ctx, g, stg['floors'], list(A_types_), B_types_)
        ptargets = [t for t in menu_ if t['points'] is not None]
        idx_, Gs_ = mc_floor_targets(ctx, g, ptargets, args.N, rng, args.sigmas)
        pts_ = []
        for G in Gs_:
            extra = [0] * (g.n + 1)
            for j, i in enumerate(idx_):
                extra[i] = min(TWO_P, int(G[j] * TWO_P) + lam_[i])
            pts_.append(extra)
        kinds_ = [t['kind'] for t in ptargets]
        if any(t['points'] is None for t in menu_):
            ridx, rlo, rb, rcert = regular_floor_ints(ctx, g, A_types_, args.M)
            extra = [0] * (g.n + 1)
            for j, i in enumerate(ridx):
                extra[i] = min(TWO_P, max(0, rlo[j]) + lam_[i])
            pts_.append(extra); kinds_.append('regular')
        return lam_, pts_, kinds_, ptargets

    chosen = None
    last = None
    for (J, step, ov) in U.LADDER:
        if J < args.search_J:
            continue
        if args.rungs and J not in set(int(x) for x in args.rungs.split(',')):
            continue
        g = U.Grid(J, step, cls.gamma, overrides=ov)
        stg = U.row_structure(cls, g, None)
        base = stg['floors']['f']
        best_rung = None
        for cand in cands[:args.top]:
            lam_, pts_, kinds_, ptargets = floors_on_grid(g, stg, cand)
            best_each_ = [max(pt[i] for pt in pts_) for i in range(g.n + 1)]
            f_comb = combine_floor(g, base, best_each_)
            spg = U.spec_on_grid(cand[6], gs, g)
            vg = dp_value_with_floor(ctx, g, stg, f_comb, spg)
            out('  ladder %-26s n = %4d cells %.2e |A| = %d %s value %.6f T margin %+.6f' % (
                g.name, g.n, g.n * (J + 1.0), cand[1], cand[2], vg, vg - 1))
            if best_rung is None or vg > best_rung[0]:
                best_rung = (vg, cand, lam_, pts_, kinds_, ptargets, best_each_, spg)
        vg, cand, lam, pts, kinds, ptargets, best_each, spg = best_rung
        last = (g, stg, base, best_rung)
        if args.prefer_regular:
            # the brief's footprint order is "fewest classes" first: a class that clears with the REGULAR target
            # alone at this rung takes it, even if the general menu clears at a coarser rung (both are printed)
            for cand_ in cands[:args.top]:
                if not any(t['points'] is None for t in cand_[4]):
                    continue
                lam_r, pts_r, kinds_r, pt_r = floors_on_grid(g, stg, cand_)
                reg_only = pts_r[kinds_r.index('regular')]
                f_r = combine_floor(g, base, reg_only)
                spr = U.spec_on_grid(cand_[6], gs, g)
                vr = dp_value_with_floor(ctx, g, stg, f_r, spr)
                out('  ladder %-26s REGULAR-ONLY |A| = %d %s value %.6f T margin %+.6f' % (g.name, cand_[1], cand_[2], vr, vr - 1))
                if vr - 1 >= EPS + args.slack:
                    # keep only the regular target in the menu for this candidate
                    cand_r = (cand_[0], cand_[1], cand_[2], cand_[3], [t for t in cand_[4] if t['points'] is None], cand_[5], cand_[6])
                    chosen = (g, stg, base, cand_r, lam_r, [reg_only], ['regular'], [], reg_only, spr, vr)
                    break
            if chosen is not None:
                break
        if vg - 1 >= EPS + args.slack:
            chosen = (g, stg, base, cand, lam, pts, kinds, ptargets, best_each, spg, vg)
            break
    if chosen is None and args.intensify and last is not None:
        # per-node polished targets at the finest rung tried, in the window where the union floor matters
        g, stg, base, best_rung = last
        vg, cand, lam, pts, kinds, ptargets, best_each, spg = best_rung
        v_, kA, A_types, B_types, menu, _, sp = cand
        cosg = ctx.cosg_matrix(A_types)
        win = [i for i in range(g.n + 1) if best_each[i] > base[i] and float(g.x[i] / U.DEG) <= args.intensify_max_deg]
        stride_i = max(args.intensify_stride, (len(win) + args.intensify_nodes - 1) // args.intensify_nodes) if win else 1
        sel = win[::stride_i] if win else []
        out('  INTENSIFY on %s: per-node SLSQP targets at %d nodes (every %d-th of the %d-node window below %g deg)' % (
            g.name, len(sel), stride_i, len(win), args.intensify_max_deg))
        new_targets = []
        new_pts = []
        prevF = None
        for i in sel:
            cosx = math.cos(float(g.x[i]))
            # warm start: the menu target with the best float floor at this node, then the previous node's optimum
            t_best = max(range(len(ptargets)), key=lambda t_: pts[t_][i])
            F0 = np.array([[float(v__) for v__ in p] for p in ptargets[t_best]['points']])
            F0 /= np.linalg.norm(F0, axis=1, keepdims=True)
            bestF, bestv = None, -1
            for start in ([F0] + ([prevF] if prevF is not None else [])):
                Fp, okp = polish_slsqp(start, cosg, cosx, crn)
                if okp:
                    Fp, _ = S.snap_to_slack(Fp, cosg, slack=4e-6)
                    vv = crn.value(Fp, cosx)
                    if vv > bestv:
                        bestv, bestF = vv, Fp
            if bestF is None:
                continue
            prevF = bestF
            r = finish_target(ctx, bestF, A_types, rng)
            if r is None:
                continue
            tgt = {'kind': 'node@%.2f' % float(g.x[i] / U.DEG), 'points': r[0], 'types': A_types, 'slack': r[1]}
            idx_, Gs_ = mc_floor_targets(ctx, g, [tgt], args.N, rng, args.sigmas)
            extra = [0] * (g.n + 1)
            for j, ii in enumerate(idx_):
                extra[ii] = min(TWO_P, int(Gs_[0][j] * TWO_P) + lam[ii])
            new_targets.append(tgt); new_pts.append(extra)
            out('    node %6.2f deg: polished floor %.5f (menu best %.5f)' % (float(g.x[i] / U.DEG), extra[i] / TWO_P, pts[t_best][i] / TWO_P))
        if new_targets:
            ptargets = ptargets + new_targets
            pts = pts[:len(kinds) - (1 if 'regular' in kinds else 0)] + new_pts + ([pts[kinds.index('regular')]] if 'regular' in kinds else [])
            kinds = [t['kind'] for t in ptargets] + (['regular'] if 'regular' in kinds else [])
            best_each = [max(pt[i] for pt in pts) for i in range(g.n + 1)]
            f_comb = combine_floor(g, base, best_each)
            vg2 = dp_value_with_floor(ctx, g, stg, f_comb, spg)
            out('  INTENSIFIED value on %s: %.6f T (margin %+.6f; was %+.6f)' % (g.name, vg2, vg2 - 1, vg - 1))
            if vg2 - 1 >= EPS + args.slack:
                chosen = (g, stg, base, cand, lam, pts, kinds, ptargets, best_each, spg, vg2)
                menu = ptargets + [t for t in menu if t['points'] is None]
    if chosen is None:
        out('  RESULT %s: NOT CLEARED with the union menu at the ladder grids (best float margin %+.6f T)' % (cls.name, (last[3][0] - 1) if last else float('nan')))
        return None
    g, stg, base, cand, lam, pts, kinds, ptargets, best_each, spg, vg = chosen
    v_, kA, A_types, B_types, menu, _, sp = cand
    menu = ptargets + [t for t in menu if t['points'] is None]
    # ---- step 4: node thinning on the chosen grid
    win = [i for i in range(g.n + 1) if best_each[i] > base[i]]
    out('  window: %d nodes on [%.1f, %.1f] deg where the union floor beats A = EMPTY' % (
        len(win), float(g.x[win[0]] / U.DEG) if win else float('nan'), float(g.x[win[-1]] / U.DEG) if win else float('nan')))
    stride_chosen, keep = 1, set(win)
    for s_ in [int(v_) for v_ in args.strides.split(',')]:
        kp = set(win[::s_]) | {win[-1]} if win else set()
        fthin = combine_floor(g, base, [best_each[i] if i in kp else 0 for i in range(g.n + 1)])
        vt = dp_value_with_floor(ctx, g, stg, fthin, spg)
        out('    stride %2d (%3d nodes): value %.6f T (%+.6f)' % (s_, len(kp), vt, vt - 1))
        if vt - 1 >= EPS + args.slack:
            stride_chosen, keep = s_, kp
    keep = sorted(keep)
    # which target wins at each kept node -- by the CERTIFIABLE floor, not the MC estimate: a general target's
    # value is its float adaptive lower bound at the base leaf budget (what the rigorous pass will roughly reach),
    # the regular target's is its exact table value; so the general evaluator is used only where it beats the
    # regular simplex after its own panel loss (the brief's "fewest general nodes")
    base_budget = int(args.budgets.split(',')[0])
    ptf = {}
    for t_i, tgt in enumerate(menu):
        if tgt['points'] is not None:
            ptf[t_i] = S.Target(tgt['points'], tgt['types'], None, iv=False)
    wins = {}
    for i in keep:
        best_t, best_v = None, -1
        for t_i, pt in enumerate(pts):
            if pt[i] <= base[i]:
                continue
            if kinds[t_i] == 'regular':
                v_ = pt[i]
            else:
                lo_f, _, _ = S.union_adaptive(ptf[t_i], math.cos(float(g.x[i])), args.N4, args.N3, max_leaves=base_budget, tol=0.0)
                v_ = min(TWO_P, int(lo_f * TWO_P) + lam[i])
            if v_ > best_v:
                best_v, best_t = v_, t_i
        if best_t is None:
            best_t = max(range(len(pts)), key=lambda t_: pts[t_][i])
        wins[i] = best_t
    use = sorted(set(wins.values()))
    out('  nodes kept: %d (stride %d); targets used: %s' % (len(keep), stride_chosen, ', '.join('%s x%d' % (kinds[t], sum(1 for i in keep if wins[i] == t)) for t in use)))
    # ---- step 5: leaf budget for the general evaluator (float adaptive lower bounds at the kept nodes)
    gen_nodes = [i for i in keep if kinds[wins[i]] != 'regular']
    float_targets = {}
    for t_i, tgt in enumerate(menu):
        if tgt['points'] is not None:
            float_targets[t_i] = S.Target(tgt['points'], tgt['types'], None, iv=False)
    budget_chosen = None
    panel_trees = {}
    for B_ in [int(v_) for v_ in args.budgets.split(',')]:
        fl_ints = [0] * (g.n + 1)
        trees = {}
        for i in keep:
            t_i = wins[i]
            if kinds[t_i] == 'regular':
                fl_ints[i] = best_each[i]
                continue
            Tf = float_targets[t_i]
            lo, hi, info, plist = S.union_adaptive(Tf, math.cos(float(g.x[i])), args.N4, args.N3, max_leaves=B_, tol=0.0, want_cert=True)
            trees[i] = [k_ for k_, _ in plist]
            fl_ints[i] = min(TWO_P, int(lo * TWO_P) + lam[i])
        fB = combine_floor(g, base, fl_ints)
        vB = dp_value_with_floor(ctx, g, stg, fB, spg)
        out('    leaf budget %6d (%d general nodes): value %.6f T (%+.6f)' % (B_, len(gen_nodes), vB, vB - 1))
        if vB - 1 >= EPS + args.cert_slack:
            budget_chosen, panel_trees = B_, trees
            break
    if budget_chosen is None and gen_nodes:
        out('  RESULT %s: the general evaluator does not reach the float floor within the leaf budgets tried; NOT CERTIFIED' % cls.name)
        return None
    if not gen_nodes:
        budget_chosen = 0
    # ---- step 6: certify
    out('  CERTIFY on %s with %d nodes (%d general at budget %d, %d regular at M = %d)' % (
        g.name, len(keep), len(gen_nodes), budget_chosen, len(keep) - len(gen_nodes), args.M))
    f_cert = [0] * (g.n + 1)
    floor_cert = {'A_types': list(A_types), 'B_types': list(B_types), 'lambda': {str(i): lam[i] for i in keep},
                  'nodes': {}, 'targets': {}, 'regular': None}
    reg_done = None
    n_leaves = 0
    for i in keep:
        t_i = wins[i]
        if kinds[t_i] == 'regular':
            if reg_done is None:
                ridx, rlo, rb, rcert = regular_floor_ints(ctx, g, A_types, args.M)
                okv, why = H.verify_simplex_cert(rcert)
                assert okv, 'gen5h1 certificate REFUSED by its verifier: %s' % why
                reg_done = (dict(zip(ridx, rlo)), rb, rcert)
                floor_cert['regular'] = {'rho_bar': str(rb), 'M': args.M, 'verified': okv}
            G_lo = max(0, reg_done[0][i])
            f_cert[i] = min(TWO_P, G_lo + lam[i])
            floor_cert['nodes'][str(i)] = {'kind': 'regular', 'G_lo': G_lo}
        else:
            tgt = menu[t_i]
            key = str(t_i)
            if key not in floor_cert['targets']:
                Tb = S.Target(tgt['points'], tgt['types'], ctx.rho2, iv=True)     # admission re-checked here
                floor_cert['targets'][key] = dict(Tb.to_json(), kind=tgt['kind'])
                float_targets[('b', t_i)] = Tb
            Tb = float_targets[('b', t_i)]
            cx = (arb.pi() * g.m[i] / g.J).cos()
            lo_b, panels_lo = S.union_on_panels(Tb, cx, panel_trees[i])
            n_leaves += len(panel_trees[i])
            G_lo = S.to_lo_int(lo_b)
            G_lo = max(0, G_lo)
            f_cert[i] = min(TWO_P, G_lo + lam[i])
            floor_cert['nodes'][str(i)] = {'kind': 'general', 'target': key, 'G_lo': G_lo, 'panels': len(panel_trees[i]),
                                           'panel_list': [[int(a) for a in k_] + [int(v_)] for k_, v_ in zip(panel_trees[i], panels_lo)]}
    f_final = combine_floor(g, base, f_cert)
    st2 = dict(stg)
    st2['floors'] = dict(stg['floors'])
    st2['floors']['f'] = f_final
    st2['a'] = U.a_from_f(g, f_final)
    c = U.certify(cls, g, st2, spg)
    ok, why = U.check_cert(g, c['b'], c['st'], c['Pt'], c['St'], c['s'], c['deltaHi'], c['target'])
    out('  CERTIFY %s on %s: value %d target %d margin %+.6f T clears %s recheck %s [Delta %.3e T, charge %.3e T, '
        'general leaves %d]' % (cls.name, g.name, c['value'], c['target'], c['margin_T'], c['clears'], why,
                                c['deltaHi'] / TWO_P / T5, c['charge'] / TWO_P / T5, n_leaves))
    if not (c['clears'] and ok):
        out('  RESULT %s: exact certificate did NOT clear (float said %+.6f): NOT CERTIFIED' % (cls.name, vg - 1))
        return None
    gate = U.orientation_gate(g, c, out)
    for pl in (1e-3, 1e-2, 5e-2):
        pf = U.certify(cls, g, st2, spg, plant_floor=pl)
        moved = pf['margin_T'] != c['margin_T']
        out('  PLANT FLOOR-UP +%.0e (a FALSE floor): margin %+.6f T, moved %+.3e T -> %s' % (
            pl, pf['margin_T'], pf['margin_T'] - c['margin_T'], 'moves' if moved else 'NON-DISCRIMINATING at this grid'))
        if moved:
            break
    # PLANT UNION-DOWN: withhold the union floors entirely (ablation, rule 10): the value must fall below the target
    c_abl = U.certify(cls, g, stg, spg)
    out('  ABLATION union floors withheld (A = EMPTY only): margin %+.6f T (moved %+.3e T) -> %s' % (
        c_abl['margin_T'], c_abl['margin_T'] - c['margin_T'], 'the union floor is load-bearing' if not c_abl['clears'] else 'NOT load-bearing'))
    if spg is not None and c['k_less'] >= 1:
        pb = U.certify(cls, g, st2, spg, plant_budget=True)
        out('  PLANT BUDGET k^< - 1 (a FALSE charge): margin %+.6f T, moved %+.3e T -> %s' % (
            pb['margin_T'], pb['margin_T'] - c['margin_T'], 'moves' if pb['margin_T'] != c['margin_T'] else 'NON-DISCRIMINATING'))
    U.ruler_band_inf(c['kern'], g, out)
    if not gate:
        out('  RESULT %s: orientation gate DEAD -- REFUSED' % cls.name)
        return None
    out('  RESULT %s: CLEARS on %s (n = %d) at margin %+.6f T with %s; |A| = %d %s; committed %s' % (
        cls.name, g.name, g.n, c['margin_T'], c['instrument'], kA, A_types, committed))
    # sidecar (uni5's keys + floor_cert)
    if args.emit:
        os.makedirs(args.emit, exist_ok=True)
        st = c['st']
        sidecar = {'generator': 'lean/cert-gen-census/gen5_census.py', 'content_hash': content_hash(), 'uni5_engine_hash': U.content_hash(),
                   'gen5_slice_hash': S.content_hash(), 'P': U.P, 'ULP': U.ULP, 'mp_dps': mp.mp.dps,
                   'class': cls.name, 'grid': g.name, 'J': g.J, 'nodes': g.m, 'n': g.n,
                   'kernel': c['instrument'], 'L1': c['L1'], 'L0': c['L0'], 'k_less': c['k_less'],
                   'rungs': list(c['kern'].rungs), 'mu': [str(v_) for v_ in c['kern'].mu], 'tau': [str(v_) for v_ in c['kern'].tau],
                   'nu': c['nu'], 'charge': c['charge'], 's': c['s'], 'NSEG': U.NSEG, 'deltaHi': c['deltaHi'],
                   'target': c['target'], 'value': c['value'], 'clears': c['clears'], 'margin_T': c['margin_T'],
                   'b': [int(v_) for v_ in c['b']], 'a': st['a'], 'c': st['c'], 'M': st['M'], 'inD': st['inD'], 'js': st['js'],
                   'g': st['g'], 'q_theta': st['q_theta'], 'f': f_final, 'f_fw': stg['floors']['f_fw'],
                   'f_ds': stg['floors']['f_ds'], 'f_bf': stg['floors']['f_bf'], 'lens_hi': stg['floors']['lens_hi'],
                   'NSUB': U.NSUB, 'nfw': stg['floors']['nfw'], 'fw_pieces': stg['floors']['fw_pieces'],
                   'S1S2': stg['floors']['S1S2'], 'floor_cert': floor_cert, 'gate_fires': gate,
                   'held': {'N4': args.N4, 'N3': args.N3, 'budget': budget_chosen, 'M': args.M, 'stride': stride_chosen}}
        name = 'R_%s_%s' % (cls.name, g.name)
        with open(os.path.join(args.emit, name + '.json'), 'w') as f:
            json.dump(sidecar, f)
        out('  sidecar %s.json written' % name)
    sys.stderr.write('[log] %s done in %.0f s\n' % (cls.name, time.time() - t_start))
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['class', 'list'])
    ap.add_argument('--block', default='W')
    ap.add_argument('--m', type=int, default=6)
    ap.add_argument('--counts', default='1,1,4')
    ap.add_argument('--only', default='', help='comma list of class names (mode list)')
    ap.add_argument('--search-J', type=int, default=600)
    ap.add_argument('--sizes', default='')
    ap.add_argument('--xrefs', default='32,40,48,58')
    ap.add_argument('--restarts', type=int, default=2)
    ap.add_argument('--steps', type=int, default=800)
    ap.add_argument('--top', type=int, default=2)
    ap.add_argument('--N', type=int, default=8_000_000, help='MC samples per floor (choice only)')
    ap.add_argument('--crn', type=int, default=150_000, help='common-random-number sample for the hill-climb')
    ap.add_argument('--sigmas', type=float, default=2.0)
    ap.add_argument('--fine', action='store_true', default=True)
    ap.add_argument('--no-fine', dest='fine', action='store_false')
    ap.add_argument('--M', type=int, default=16000)
    ap.add_argument('--N4', type=int, default=16)
    ap.add_argument('--N3', type=int, default=8)
    ap.add_argument('--slack', type=float, default=3e-3, help='float margin over eps before a rung is accepted')
    ap.add_argument('--cert-slack', type=float, default=2e-5)
    ap.add_argument('--strides', default='1,2,4,8,16,32')
    ap.add_argument('--budgets', default='2000,8000,32000,128000,512000')
    ap.add_argument('--prefer-regular', action='store_true', default=True)
    ap.add_argument('--no-prefer-regular', dest='prefer_regular', action='store_false')
    ap.add_argument('--intensify', action='store_true', default=True)
    ap.add_argument('--no-intensify', dest='intensify', action='store_false')
    ap.add_argument('--intensify-stride', type=int, default=6)
    ap.add_argument('--intensify-nodes', type=int, default=40)
    ap.add_argument('--intensify-max-deg', type=float, default=62.0)
    ap.add_argument('--rungs', default='')
    ap.add_argument('--seed', type=int, default=20261009)
    ap.add_argument('--emit', default=os.path.join(OUT, 'rows'))
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    fout = open(args.out, 'a') if args.out else None

    def out(s):
        print(s); sys.stdout.flush()
        if fout:
            fout.write(s + '\n'); fout.flush()
    header(out, args)
    rows = U.load_classes()
    committed = {'%s_m%d_c%d-%d-%d' % (r['block'], r['m'], *r['counts']): '%.6f' % r['committed'] for r in rows}
    if args.mode == 'class':
        names = ['%s_m%d_c%s' % (args.block, args.m, args.counts.replace(',', '-'))]
    else:
        names = [v for v in args.only.split(',') if v]
    for name in names:
        r = next(rr for rr in rows if '%s_m%d_c%d-%d-%d' % (rr['block'], rr['m'], *rr['counts']) == name)
        ctx = Ctx(r['block'], r['m'], r['counts'])
        run_class(ctx, args, out, committed.get(name))
    if fout:
        fout.close()


if __name__ == '__main__':
    main()
