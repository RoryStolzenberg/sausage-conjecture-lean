#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5_census_v2.py -- lane leancensusb2, 2026-10-11.  STATUS: LIVE (the census generator for the general rows, v2;
NOT yet run in bulk: the bulk run waits for the Lean checker to pass the pre-freeze gate on this certificate format).

The census generator for the 49 general rows of `lem:five-norms`, on the integrated leaf (`lean/plans/census.md` s12):
lean/research/leancensusb1/b1_select.py's `select` mode, promoted, plus a sidecar per row that carries what a Lean
checker consumes.  Imports READ-ONLY: gen5_slice (ball arithmetic, edges, Target, threshold extrema), gen5_slice_v2
(the two leaves, the float quadtree, the rigorous panel sum), uni5_engine (grids, the exact DP, its gates), gen5_census
(lambda, floor combination).

Per row (a gen5 sidecar chain/gen5_out/rows/R_<class>_<grid>.json supplies the TARGETS -- admission re-checked exactly
-- the subset A / leftover B, and the kernel instrument, re-expressed per grid by uni5_engine.spec_on_grid):
  1. candidate grids: uni5_engine.LADDER rungs from gen5's J up to --max-J; per grid the WINDOW of nodes where the MC
     floor of the best gen5 target plus lambda beats uni5's A = EMPTY floor;
  2. sample quadtrees (gen5_slice_v2.adaptive, float, choice only) at --samples nodes of the finest grid's window, with
     snapshots at the panel budgets; r(b, x) = G_v2 / G_MC interpolated in x;
  3. per (grid, node stride, budget) the predicted DP margin; configurations ranked by the Lean-cost objective
        price_cell x cells + price_leaf_A x (A panels) + price_leaf_B x (B panels)       (CPU-s; prices are ARGUMENTS,
     printed in every header line; the B share per budget is the samples' mean);
  4. the cheapest configuration predicted to clear by >= EPS + slack_pred is CERTIFIED: the float quadtree at every
     kept node, then the RECORDING EVALUATOR (below) at every panel, uni5's exact DP, the orientation gate, a floor
     plant (+1e-3 on every general G); the next-cheapest on failure (at most --tries);
  5. the sidecar (--emit DIR): uni5's DP keys exactly as gen5_census.py writes them, plus `floor_cert_v2`
     (schema in the sidecar itself, field `panel_schema`): per general node its target, lambda, G_sum (the rigorous
     panel sum, Int at 2^40), G_lo = G_sum - npanels x 2^-38 (the per-panel ALLOWANCE for the checker's own coarser
     arithmetic: the checker sums its own panel values and must reach G_lo, not G_sum; the DP is certified with G_lo),
     and per panel [q, dq, r, dr, lo48, flag, kind, order, tri, pairs, caps3]:
        lo48   the panel's certified lower end, Int at 2^48 (already weighted by lambda_5 lambda_4);
        flag   0 = point leaf A (at the threshold MAXIMA, times W), 1 = integrated leaf B -- the larger, as
               gen5_slice_v2.panel_eval chooses;
        kind   0 value, 1 full (a cap is the whole sphere: A gives W, B gives W), 2 empty (no active cap), 3 cover
               (A only: two caps cover S^2, value W);
        order  the cap indices of the WINNING (order, sub-collection) of gen5_slice_v2._best: the checker evaluates
               ONE sequential sum along exactly this list (a sub-collection is the caps listed);
        tri    1 if the winning sum used the triple-corrected form (triple and four-fold terms for <= 3 priors);
        pairs  POSITIONAL arccos brackets: for every pair (i < j in the active order) that the CHECKER's kappa
               decisions (`Union3`'s: kappa_ab = (tau_b - tau_a g)/(s_a r)) certify crossing, in pair order,
               [i, j, ylo_ij, yhi_ij, ylo_ji, yhi_ji, ylo_e, yhi_e]: Ints at 2^lean_p with
               cos(ylo) >= z_hi + 2^-40 and cos(yhi) <= z_lo - 2^-40 for the argument ball z (beta_ij = arccos kappa_ij,
               beta_ji, E = arccos e) -- widened so the checker's own interval argument lies inside without emulating
               its arithmetic; at the MAXIMA for A, at the MINIMA for B;
        caps3  the inscribed caps the winning sum uses (value > 0): [i, j, k, n0, d0, n1, d1, n2, d2, rho48]:
               centre (n0/d0, n1/d1, n2/d2) in the S^2 coordinates of the target points, radius rho >= rho48 / 2^48
               with d(c, w_m) + rho <= theta_m (theta_m = arccos tau_m^+) for m = i, j, k; value (1 - cos rho)/2.
The recording evaluator re-derives each panel's value through gen5_slice_v2's own leaf functions (its maximiser and
inscribed-cap routine wrapped only to RECORD the winner and the centres), and the node sum must equal
gen5_slice_v2.union_on_panels_v2's lower end exactly (IDENTITY GATE, every node; --identity sample checks every 8th).

Rulers (rule 7/19/23), printed per certified row:
  (I) identity gate above;
  (K) kappa-vs-theta decisions: the panels where the checker's kappa decisions find a different number of crossing
      pairs than gen5_slice_v2's theta decisions (a mismatch costs the checker value; counted, never hidden);
  (V) a PYTHON MIRROR OF THE CHECKER (`check_panel`) re-evaluates every panel from the certificate data alone with the
      checker's semantics (kappa decisions, shipped brackets verified by cosines, the shipped order, shipped inscribed
      caps verified by the spherical triangle inequality in cosine form) and must reach lo48 - 2^-40 on every panel
      and G_lo on every node; PLANTS: a bracket shifted by 2^-30 must be REFUSED, a claimed node floor + 1e-3 must FAIL,
      an inscribed radius + 2^-20 must be REFUSED where the cap is tight;
  (D) uni5's orientation gate and the floor plant.
Verdict in words: a row CLEARS when the certified integer s + P_0(j_s) - Delta - CHARGE is at least
ceil((1 + 5e-5)(15/8) 2^40) + 1 (uni5_engine.target_int); margin = (value - charge)/T_5 - 1 in T units.
No wall-clock datum in results or sidecars (rule 5; timings go to stderr).
"""
import argparse, hashlib, itertools, json, math, os, sys, time
from fractions import Fraction
from multiprocessing import Pool
import numpy as np

HERE = os.path.dirname(os.path.realpath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))                          # math/
CHAIN = os.path.join(ROOT, 'chain')
sys.path.insert(0, HERE)
import gen5_slice as S          # READ-ONLY
import gen5_slice_v2 as V       # READ-ONLY
import uni5_engine as U         # READ-ONLY
import gen5_census as GC        # READ-ONLY
from flint import arb, fmpq

TWO_P = U.TWO_P
EPS = float(U.EPS_PAPER)
SIDECARS = os.path.join(CHAIN, 'gen5_out', 'rows')
BUDGETS = [256, 384, 576, 864, 1296, 1944, 2916, 4374, 6561, 9842, 14763, 22144, 33216, 49824, 74736]
LEAN_P = 48
WIDEN = arb(2) ** -40
ALLOW_LOG2 = -38        # per-panel allowance for the checker's own arithmetic: G_lo ships npan x 2^-38 below the sum
PANEL_SCHEMA = ['q', 'dq', 'r', 'dr', 'lo48', 'flag(0=A,1=B)', 'kind(0 value,1 full,2 empty,3 cover)', 'order', 'tri',
                'pairs[i,j,ylo_ij,yhi_ij,ylo_ji,yhi_ji,ylo_e,yhi_e]', 'caps3[i,j,k,n0,d0,n1,d1,n2,d2,rho48]']


def content_hash():
    """sha256[:16] over this file and every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    for fn in ('gen5_census_v2.py', 'gen5_slice_v2.py', 'gen5_slice.py', 'uni5_engine.py', 'gen5_census.py',
               'gen5h1_simplex.py'):
        with open(os.path.join(HERE, fn), 'rb') as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def ints_lo(x, p=LEAN_P):
    return int((arb(x) * (1 << p)).lower().floor().unique_fmpz())


# ---------------------------------------------------------------- the recording evaluator -------------------------
_REC = None
_ORIG_BEST = V._best
_ORIG_INSCRIBED = V.inscribed_cap


def _best_rec(act, ov, capv, lens_of, tri_lo, quad_hi, Wm, iv, tf):
    """gen5_slice_v2._best line for line, also recording the winning (order, triple form) and the triples it uses."""
    key = (lambda i: float(capv[i].mid())) if iv else (lambda i: capv[i])
    orders = lambda sub: (list(sub), sorted(sub, key=lambda i: -key(i)), sorted(sub, key=key))
    best = arb(0) if iv else 0.0
    win = ([], False)
    for o in orders(act):
        v = V._seq(o, ov, capv, lens_of, tri_lo, quad_hi, Wm, False, iv)
        if v > best:
            best, win = v, (o, False)
    if not tf:
        subs = [list(act)]
        for drop in range(1, min(2, len(act) - 1) + 1):
            for gone in itertools.combinations(act, drop):
                subs.append([i for i in act if i not in gone])
        for sub in subs:
            for o in orders(sub):
                v = V._seq(o, ov, capv, lens_of, tri_lo, quad_hi, Wm, True, iv)
                if v > best:
                    best, win = v, (o, True)
    trip = []
    if win[1]:
        o = win[0]
        for s_, i in enumerate(o):
            prior = [r for r in o[:s_] if r in ov[i]]
            if len(prior) <= 3:
                for r, rp in itertools.combinations(prior, 2):
                    k3 = tuple(sorted((i, r, rp)))
                    if k3 not in trip:
                        trip.append(k3)
    if _REC is not None:
        _REC['best'] = (list(win[0]), bool(win[1]), trip)
    return best


def _centre(TV, trip, tau_mid, th):
    """gen5_slice_v2.inscribed_cap (ball branch) line for line, returning (value, rational centre, radius ball)."""
    V_ = TV.Wf[list(trip)]
    thf = np.array([math.acos(min(1.0, max(-1.0, float(tau_mid[m])))) for m in trip])
    c = V_.sum(axis=0)
    if np.linalg.norm(c) < 1e-9:
        return arb(0), None, None
    c /= np.linalg.norm(c)
    for _ in range(60):
        d = np.arccos(np.clip(V_ @ c, -1.0, 1.0))
        slack = thf - d
        m = int(np.argmin(slack))
        if slack.min() <= 0 or slack.max() - slack.min() < 1e-9:
            if slack.min() <= 0:
                c = c + 0.5 * (V_[m] - c)
                c /= np.linalg.norm(c)
                continue
            break
        c = c + 0.05 * (slack.max() - slack.min()) * (V_[m] - c)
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
        return arb(0), cq, rho
    val = ((1 - rho.cos()) / 2).lower()
    return (val if val > 0 else arb(0)), cq, rho


def _inscribed_rec(TV, trip, tau_mid, th):
    val = _ORIG_INSCRIBED(TV, trip, tau_mid, th)
    if _REC is not None and TV.iv:
        v2, cq, rho = _centre(TV, trip, tau_mid, th)
        if not (v2 == val):
            raise AssertionError('inscribed-cap re-derivation differs from gen5_slice_v2: %s vs %s' % (v2, val))
        _REC['tri'][tuple(sorted(trip))] = (val, cq, rho)
    return val


def kappa_pairs(TV, caps, cover_ok, p=LEAN_P):
    """The CHECKER's pair decisions (Union3's kappa form, lean/research/leancensusroute/route_BonfLeaf.lean.in's
    `pairLens`) on the caps [(i, tau point or None = possibly the whole sphere)], in pair order, with the shipped
    brackets for each certified crossing pair.  Returns (entries, ncross, nfb, cover pair or None)."""
    T = TV.T
    ent = []
    ncross = nfb = 0
    for a in range(len(caps)):
        for b in range(a + 1, len(caps)):
            (i, ti), (j, tj) = caps[a], caps[b]
            if ti is None or tj is None:
                nfb += 1
                continue
            g, r = T.cosd[i][j], T.sind[i][j]
            si, sj = S.f_sqrt(1 - ti * ti), S.f_sqrt(1 - tj * tj)
            dA, dB = si * r, sj * r
            if not (dA > 0 and dB > 0):
                nfb += 1
                continue
            kA = (tj - ti * g) / dA
            kB = (ti - tj * g) / dB
            missA, insA = bool(kA >= 1), bool(kA <= -1)
            missB, insB = bool(kB >= 1), bool(kB <= -1)
            if (missA and missB) or (missA and insB) or (insA and missB):
                continue
            if insA and insB:
                if cover_ok:
                    return ent, ncross, nfb, [i, j]
                nfb += 1
                continue
            if not (kA > -1 and kA < 1 and kB > -1 and kB < 1):
                nfb += 1
                continue
            dE = si * sj
            if not (dE > 0):
                nfb += 1
                continue
            e = (g - ti * tj) / dE
            if not (e > -1 and e < 1):
                nfb += 1
                continue
            row = [i, j]
            for z in (kA, kB, e):
                zl = max(arb(-1), arb(z.lower()) - WIDEN)
                zh = min(arb(1), arb(z.upper()) + WIDEN)
                ylo = int((zh.acos() * (1 << p)).lower().floor().unique_fmpz())
                yhi = int((zl.acos() * (1 << p)).upper().ceil().unique_fmpz())
                row += [max(0, ylo), yhi]
            ent.append(row)
            ncross += 1
    return ent, ncross, nfb, None


def panel_eval_rec(nc, key):
    """gen5_slice_v2.panel_eval (modes 'AB') line for line, with the recording wrappers active, plus the checker data
    of the chosen leaf.  Returns (value ball/point, entry list, kappa-vs-theta mismatch flag)."""
    global _REC
    TV = nc.TV
    q, dq, r, dr = key
    e1a, e1b, c4a, c4b, Tmax, Tmin = nc.level1(q, dq)
    e2a = S.edge(2, r, dr, True)
    e2b = S.edge(2, r + 1, dr, True)
    w5 = S.f_max(e1b[2] - e1a[2], 0)
    w4 = S.f_max(e2b[2] - e2a[2], 0)
    W = w5 * w4
    tmax, tmin = V.panel_taus(TV, Tmax, Tmin, e2a, e2b)
    V._best, V.inscribed_cap = _best_rec, _inscribed_rec
    try:
        _REC = {'tri': {}}
        lA, iA = V.leaf_point(TV, tmax)
        recA = _REC
        vA = (lA * w5.lower() * w4.lower()).lower()
        _REC = {'tri': {}}
        vB, iB = V.leaf_integrated(TV, tmax, tmin, nc.cosx, e1a, e1b, c4a, c4b, e2a, e2b, w5, W)
        recB = _REC
        vB = V._pos(vB)
    finally:
        V._best, V.inscribed_cap = _ORIG_BEST, _ORIG_INSCRIBED
        _REC = None
    if vA >= vB:
        v, flag, info, rec = vA, 0, iA, recA
    else:
        v, flag, info, rec = vB, 1, iB, recB
    kind = {'val': 0, 'full': 1, 'empty': 2}[info.kind]
    order, tri, pairs, caps3 = [], 0, [], []
    mismatch = False
    if flag == 0:
        caps = [(i, tmax[i]) for i in range(TV.k) if not (S.cle(1, tmax[i]) or not S.clt(tmax[i], 1))]
    else:
        caps = [(i, tmin[i] if S.clt(-1, tmin[i]) else None) for i in range(TV.k) if S.clt(tmin[i], 1)]
    if kind == 1 and flag == 0 and not any(S.cle(t, -1) for t in tmax):
        # gen5_slice_v2's theta form found two caps covering S^2: the checker needs a kappa-certified cover pair
        _, _, _, cpair = kappa_pairs(TV, caps, True)
        kind = 3
        pairs = [cpair] if cpair is not None else []
        mismatch = cpair is None
    elif kind == 0:
        pairs, ncross, nfb, cpair = kappa_pairs(TV, caps, flag == 0)
        mismatch = (ncross != info.ncross) or (cpair is not None)
        if cpair is not None:
            kind, pairs = 3, [cpair]
        else:
            order, tri_b, trips = rec['best']
            tri = int(tri_b)
            for k3 in trips:
                t = rec['tri'].get(k3)
                if t is None or not (t[0] > 0):
                    continue
                val, cq, rho = t
                caps3.append(list(k3) + [x for f in cq for x in (f.numerator, f.denominator)] +
                             [int((rho * (1 << LEAN_P)).lower().floor().unique_fmpz())])
    return v, [q, dq, r, dr, ints_lo(v), flag, kind, order, tri, pairs, caps3], mismatch


# ---------------------------------------------------------------- the Python mirror of the checker ----------------
def check_panel(TV, cosx, ent, plant=None):
    """Re-evaluate one panel from the certificate entry with the CHECKER's semantics.  Returns (value lower end as an
    Int at 2^48, None) or (None, reason) when the certificate is REFUSED (a bracket or an inscribed cap fails its
    verification, or a positional bracket's tag does not match).  `plant`: 'bracket' shifts the first bracket's ylo up
    by 2^-30; 'rho' raises the first inscribed radius by 2^-20."""
    q, dq, r, dr, lo48, flag, kind, order, tri, pairs, caps3 = ent
    T = TV.T
    e1a, e1b = S.edge(1, q, dq, True), S.edge(1, q + 1, dq, True)
    c4a, c4b = S.edge(2, q, dq, True)[2], S.edge(2, q + 1, dq, True)[2]
    e2a, e2b = S.edge(2, r, dr, True), S.edge(2, r + 1, dr, True)
    Tmax, Tmin = S._level1(T, cosx, e1a[0], e1a[1], e1b[0], e1b[1], True)
    w5 = S.f_max(e1b[2] - e1a[2], 0)
    w4 = S.f_max(e2b[2] - e2a[2], 0)
    W = w5 * w4
    tmax, tmin = V.panel_taus(TV, Tmax, Tmin, e2a, e2b)
    sc = arb(1 << LEAN_P)
    pi = arb.pi()
    if any(S.cle(t, -1) for t in tmax):
        return ints_lo(W.lower()), None                      # a cap is the whole sphere on all of P
    if kind == 1:
        return None, 'kind full without a cap at tau+ <= -1'
    if kind == 3:                                            # a cover pair, verified by kappa at the maxima
        if flag != 0 or len(pairs) != 1:
            return None, 'cover entry malformed'
        i, j = pairs[0][:2]
        ti, tj = tmax[i], tmax[j]
        if not (S.clt(-1, ti) and S.clt(ti, 1) and S.clt(-1, tj) and S.clt(tj, 1)):
            return None, 'cover pair not proper'
        g, rr = T.cosd[i][j], T.sind[i][j]
        si, sj = S.f_sqrt(1 - ti * ti), S.f_sqrt(1 - tj * tj)
        if si * rr > 0 and sj * rr > 0 and ((tj - ti * g) / (si * rr)) <= -1 and ((ti - tj * g) / (sj * rr)) <= -1:
            return ints_lo(W.lower()), None
        return None, 'cover pair not certified by kappa'
    if flag == 0:
        act = [i for i in range(TV.k) if not (S.cle(1, tmax[i]) or not S.clt(tmax[i], 1))]
        tau = {i: tmax[i] for i in act}
        a = {i: (1 - tmax[i]) / 2 for i in act}
        capv = a
    else:
        act = [i for i in range(TV.k) if S.clt(tmin[i], 1)]
        tau = {i: (tmin[i] if S.clt(-1, tmin[i]) else None) for i in act}
        a = {i: S.f_min((1 - tmin[i]) / 2, 1) for i in act}
        capv = {}
        for i in act:
            const = W * S.f_max((1 - tmax[i]) / 2, 0)
            if S.cle(-1, tmin[i]):
                integ = (W - V.cap_integral_tau(TV, i, cosx, e1a, e1b, c4a, c4b, e2a, e2b, w5)) / 2
                capv[i] = integ if integ.lower() >= const.lower() else const
            else:
                capv[i] = const
    if not act:
        return 0, None
    # pair table by the kappa decisions, consuming the shipped brackets positionally
    L = {}
    ov = {i: set() for i in act}
    pos = 0
    plant_done = False
    for x in range(len(act)):
        for y in range(x + 1, len(act)):
            i, j = act[x], act[y]
            ti, tj = tau[i], tau[j]
            fb = S.f_min(a[i], a[j]).upper()
            if ti is None or tj is None:
                L[(i, j)] = (a[j].upper() if (ti is None and tj is not None) else
                             a[i].upper() if (tj is None and ti is not None) else fb)
                ov[i].add(j); ov[j].add(i)
                continue
            g, rr = T.cosd[i][j], T.sind[i][j]
            si, sj = S.f_sqrt(1 - ti * ti), S.f_sqrt(1 - tj * tj)
            if not (si * rr > 0 and sj * rr > 0):
                L[(i, j)] = fb; ov[i].add(j); ov[j].add(i); continue
            kA = (tj - ti * g) / (si * rr)
            kB = (ti - tj * g) / (sj * rr)
            missA, insA, missB, insB = bool(kA >= 1), bool(kA <= -1), bool(kB >= 1), bool(kB <= -1)
            if missA and missB:
                L[(i, j)] = arb(0); continue
            ov[i].add(j); ov[j].add(i)
            if missA and insB:
                L[(i, j)] = a[j].upper(); continue
            if insA and missB:
                L[(i, j)] = a[i].upper(); continue
            if insA and insB:
                if flag == 0:
                    return ints_lo(W.lower()), None              # two caps cover S^2 at the maxima
                L[(i, j)] = fb; continue
            e = (g - ti * tj) / (si * sj) if (si * sj > 0) else None
            if not (kA > -1 and kA < 1 and kB > -1 and kB < 1) or e is None or not (e > -1 and e < 1):
                L[(i, j)] = fb; continue
            if pos >= len(pairs) or pairs[pos][0] != i or pairs[pos][1] != j:
                return None, 'positional bracket tag mismatch at pair (%d, %d)' % (i, j)
            br = list(pairs[pos][2:])
            pos += 1
            if plant == 'bracket' and not plant_done:
                br[0] += 1 << (LEAN_P - 30)
                plant_done = True
            ang = []
            for z, (ylo, yhi) in zip((kA, kB, e), ((br[0], br[1]), (br[2], br[3]), (br[4], br[5]))):
                ok = (0 <= ylo <= yhi and arb(yhi) / sc <= pi and (arb(ylo) / sc).cos() >= z.upper()
                      and (arb(yhi) / sc).cos() <= z.lower())
                if not ok:
                    return None, 'bracket verification failed at pair (%d, %d)' % (i, j)
                ang.append(arb(ylo).union(arb(yhi)) / sc)
            lens = ((2 * pi - 2 * (ti * ang[0] + tj * ang[1] + ang[2])) / (4 * pi)).upper()
            L[(i, j)] = lens if lens < fb else fb
    if pos != len(pairs):
        return None, 'unconsumed brackets (%d of %d used)' % (pos, len(pairs))
    lens_of = lambda i, j: L[(i, j)] if i < j else L[(j, i)]
    # inscribed caps (verified: cos(d + rho) >= tau_m^+ with d + rho <= pi, i.e. d(c, w_m) + rho <= theta_m)
    tri_v = {}
    for n_, c3 in enumerate(caps3):
        i, j, k = c3[:3]
        cq = [Fraction(c3[3], c3[4]), Fraction(c3[5], c3[6]), Fraction(c3[7], c3[8])]
        rho48 = c3[9] + ((1 << (LEAN_P - 20)) if (plant == 'rho' and n_ == 0) else 0)
        rho = arb(rho48) / sc
        cr, sr = rho.cos(), rho.sin()
        ncI = S.f_sqrt(S.I(sum(v * v for v in cq)))
        for m in (i, j, k):
            pm = T.points[m][2:]
            cd = S.I(sum(x_ * y_ for x_, y_ in zip(cq, pm))) / (ncI * S.f_sqrt(S.I(sum(x_ * x_ for x_ in pm))))
            sd = S.f_sqrt(S.f_max(1 - cd * cd, 0))
            if not (S.clt(-1, tmax[m]) and S.clt(tmax[m], 1) and (cd + cr) >= 0 and (cd * cr - sd * sr) >= tmax[m]):
                return None, 'inscribed cap (%d, %d, %d) not contained in cap %d' % (i, j, k, m)
        tri_v[(i, j, k)] = ((1 - cr) / 2).lower()
    tri_lo = lambda i, j, k: tri_v.get(tuple(sorted((i, j, k))), arb(0))

    def quad_hi(s, r_, rp, rpp):
        return min(arb(lens_of(x_, y_)).upper() for x_, y_ in itertools.combinations((s, r_, rp, rpp), 2))
    for i in order:
        if i not in act:
            return None, 'order names an inactive cap %d' % i
    tot = arb(0)
    for s_, i in enumerate(order):
        prior = [r_ for r_ in order[:s_] if r_ in ov[i]]
        U_ = arb(0)
        for r_ in prior:
            U_ += lens_of(i, r_)
        if tri and len(prior) <= 3:
            for r_, rp in itertools.combinations(prior, 2):
                U_ -= tri_lo(i, r_, rp)
            for r_, rp, rpp in itertools.combinations(prior, 3):
                U_ += quad_hi(i, r_, rp, rpp)
        term = (capv[i] - U_) if flag == 0 else (capv[i] - W * U_)
        tl = term.lower()
        if tl > 0:
            tot += tl
    if flag == 0:
        if tot > 1:
            tot = arb(1)
        tot = (tot * w5.lower() * w4.lower()).lower()
    return ints_lo(tot), None


# ---------------------------------------------------------------- workers -----------------------------------------
_TV = {}


def _tv(points, types, iv):
    key = (tuple(tuple(p) for p in points), tuple(types), iv)
    v = _TV.get(key)
    if v is None:
        v = _TV[key] = V.TargetV2(points, types, None, iv=iv)
    return v


def _cosx(m, J):
    g = math.gcd(m, J)
    return arb.sin_cos_pi_fmpq(fmpq(m // g, J // g))[1]


def job_adaptive(args):
    (tag, points, types, m, J, budgets) = args
    t0 = time.time()
    TVf = _tv(points, types, False)
    snaps, splits = V.adaptive(TVf, math.cos(math.pi * m / J), budgets)
    return dict(tag=tag, m=m, J=J, snaps=snaps, splits=splits, t=time.time() - t0)


def job_record(args):
    """The rigorous pass of one kept node: the recording evaluator over its panels, and (if asked) the identity gate
    against gen5_slice_v2.union_on_panels_v2."""
    (tag, points, types, m, J, keys, identity) = args
    t0 = time.time()
    TVb = _tv(points, types, True)
    cx = _cosx(m, J)
    nc = V.NodeCtx(TVb, cx)
    tot = arb(0)
    cover = Fraction(0)
    ents = []
    mism = nB = 0
    for key in keys:
        key = tuple(int(v) for v in key[:4])
        cover += Fraction(1, key[1]) * Fraction(1, key[3])
        v, ent, mm = panel_eval_rec(nc, key)
        tot = tot + v
        ents.append(ent)
        mism += int(mm)
        nB += ent[5]
    assert cover == 1, 'panel list does not tile [0, pi]^2'
    lo = tot.lower()
    if lo < 0:
        lo = arb(0)
    G = max(0, S.to_lo_int(lo))
    G_ship = max(0, G - len(ents) * (1 << (S.P + ALLOW_LOG2)))
    ident = None
    if identity:
        lo2, _ = V.union_on_panels_v2(TVb, cx, keys, 'AB')
        ident = (max(0, S.to_lo_int(lo2)) == G)
    return dict(tag=tag, m=m, J=J, G=G, G_ship=G_ship, ents=ents, mism=mism, B=nB, ident=ident, t=time.time() - t0)


def job_check(args):
    """(V): the checker mirror over every panel of one node, and the node sum against G_lo; plants on request."""
    (tag, points, types, m, J, ents, G_lo, plants) = args
    TVb = _tv(points, types, True)
    cx = _cosx(m, J)
    tot = 0
    short = 0
    worst = 0
    refused = []
    for ent in ents:
        v, why = check_panel(TVb, cx, ent)
        if v is None:
            refused.append((ent[:4], why))
            continue
        tot += v
        d = ent[4] - v
        worst = max(worst, d)
        short += int(d > (1 << (LEAN_P - 40)))
    node_ok = (tot >= G_lo * (1 << (LEAN_P - S.P)))
    node_plant = (tot >= (G_lo + int(1e-3 * TWO_P)) * (1 << (LEAN_P - S.P)))
    pl = {}
    if plants:
        for kind in ('bracket', 'rho'):
            cand = [e for e in ents if e[6] == 0 and (e[9] if kind == 'bracket' else e[10])]   # value panels only
            if not cand:
                pl[kind] = 'ABSENT (no panel with %s data at this node)' % kind
                continue
            refused_n = moved = 0
            for e in cand[:8]:
                v, why = check_panel(TVb, cx, e, plant=kind)
                refused_n += int(v is None)
            pl[kind] = '%d/%d refused' % (refused_n, min(8, len(cand)))
    return dict(tag=tag, n=len(ents), refused=refused, worst=worst, short=short, sum48=tot, node_ok=node_ok,
                node_plant_fails=not node_plant, plants=pl)


# ---------------------------------------------------------------- the row ---------------------------------------
def census_of(name):
    block, mm, cc = name.split('_')
    return U.Census(block, int(mm[1:]), tuple(int(v) for v in cc[1:].split('-')))


def grid_of(d, cls):
    parts = d['grid'].split('_')
    J = int(parts[0][1:]); step = int(parts[1][1:])
    ov = []
    for p_ in parts[2:]:
        rng_, s_ = p_.split('s')
        lo, hi = rng_.split('-')
        ov.append((float(lo), float(hi), int(s_)))
    g = U.Grid(J, step, cls.gamma, overrides=tuple(ov))
    assert g.name == d['grid'] and g.m == d['nodes'], 'grid rebuild differs from the sidecar'
    return g


def cells(g):
    return g.n * (g.J + 1)


class Row(object):
    def __init__(self, sidecar):
        d = json.load(open(sidecar))
        self.d = d
        self.name = os.path.basename(sidecar)[:-5]
        self.cls = census_of(d['class'])
        self.g0 = grid_of(d, self.cls)
        self.spec = None if d['L0'] is None else {'L0': d['L0'], 'rungs': tuple(d['rungs']), 'mu': tuple(d['mu']),
                                                    'tau': tuple(d['tau'])}
        fc = d['floor_cert']
        self.A, self.B = list(fc['A_types']), list(fc['B_types'])
        c = self.cls
        self.ctx = GC.Ctx(c.block, c.m, c.counts)
        self.targets = {}
        for k, t in fc['targets'].items():
            pts = [[Fraction(v) for v in p] for p in t['points']]
            S.Target(pts, t['types'], self.ctx.rho2, iv=False)         # admission re-checked exactly (raises if refused)
            self.targets[k] = (pts, list(t['types']), t['kind'])
        self.fc = fc

    def grid_ctx(self, g):
        stg = U.row_structure(self.cls, g, None)
        base = stg['floors']['f']
        lam = GC.lambda_ds_ints(self.ctx, g, stg['floors'], self.A, self.B)
        spg = U.spec_on_grid(self.spec, self.g0, g)
        return stg, base, lam, spg

    def certify(self, g, stg, base, extra, spg, plant=None):
        f = GC.combine_floor(g, base, extra)
        st2 = dict(stg)
        st2['floors'] = dict(stg['floors']); st2['floors']['f'] = f
        st2['a'] = U.a_from_f(g, f)
        c = U.certify(self.cls, g, st2, spg, plant_floor=plant)
        ok, why = U.check_cert(g, c['b'], c['st'], c['Pt'], c['St'], c['s'], c['deltaHi'], c['target'])
        return c, bool(c['clears'] and ok), f

    def float_value(self, g, stg, base, extra, spg):
        f = GC.combine_floor(g, base, extra)
        st2 = dict(stg)
        st2['a'] = U.a_from_f(g, f)
        return U.search_value(self.cls, g, st2, spg)[0] - 1


def mc_floor(row, g, idx, N, rng):
    """per node index in idx: (G_MC - 2 se, best target key) over gen5's targets (choice only)."""
    cosx = [math.cos(float(g.x[i])) for i in idx]
    best = [(-1.0, None)] * len(idx)
    for k, (pts, types, kind) in row.targets.items():
        F = np.array([[float(v) for v in p] for p in pts])
        F /= np.linalg.norm(F, axis=1, keepdims=True)
        G, se = S.mc_union(F, cosx, N, rng)
        for j in range(len(idx)):
            v = G[j] - 2 * se[j]
            if v > best[j][0]:
                best[j] = (v, k)
    return best


def select_and_certify(row, pool, out, log, args):
    cls = row.cls
    rng = np.random.default_rng(args.seed)
    J0 = row.g0.J
    grids = [U.Grid(J, step, cls.gamma, overrides=ov) for (J, step, ov) in U.LADDER if J0 <= J <= args.max_J]
    out('  candidate grids: %s' % ', '.join('%s (n %d, cells %.2e)' % (g.name, g.n, cells(g)) for g in grids))
    gctx = {}
    for g in grids:
        stg, base, lam, spg = row.grid_ctx(g)
        half = g.J // 2
        idx = [i for i in range(g.n + 1) if g.m[i] <= half]
        mc = mc_floor(row, g, idx, args.N, rng)
        mcd = {i: mc[j] for j, i in enumerate(idx)}
        win = [i for i in idx if int(mcd[i][0] * TWO_P) + lam[i] > base[i]]
        gctx[g.name] = (g, stg, base, lam, spg, mcd, win)
        out('  grid %s: window %d nodes on [%.2f, %.2f] deg; MC-floor float margin (stride 1, no panel loss) %+.6f T' % (
            g.name, len(win), float(g.x[win[0]]) * 180 / math.pi if win else float('nan'),
            float(g.x[win[-1]]) * 180 / math.pi if win else float('nan'),
            row.float_value(g, stg, base, [min(TWO_P, int(mcd[i][0] * TWO_P) + lam[i]) if i in mcd else 0
                                           for i in range(g.n + 1)], spg)))
    gf = grids[-1]
    g_, stg_, base_, lam_, spg_, mcd_, win_ = gctx[gf.name]
    ns = min(args.samples, len(win_))
    pick = sorted(set(win_[int(round(j * (len(win_) - 1) / max(1, ns - 1)))] for j in range(ns)))
    budgets = [b for b in BUDGETS if b <= args.max_budget]
    t0 = time.time()
    jobs = [(('s', i), *row.targets[mcd_[i][1]][:2], gf.m[i], gf.J, budgets) for i in pick]
    res = pool.map(job_adaptive, jobs, chunksize=1)
    log('  sample quadtrees: %d nodes, %.0f s wall' % (len(res), time.time() - t0))
    xs, ratios, fracB = [], {b: [] for b in budgets}, {b: [] for b in budgets}
    for i, r in zip(pick, res):
        x = float(gf.x[i])
        Gmc = mcd_[i][0]
        xs.append(x)
        for (npan, G, nB, nsp), b in zip(r['snaps'], budgets):
            ratios[b].append(G / Gmc if Gmc > 0 else 0.0)
            fracB[b].append(nB / npan)
        out('    sample x=%6.2f deg target %s G_MC %.6f : %s' % (x * 180 / math.pi, mcd_[i][1], Gmc, '  '.join(
            'b%d %.4f(B%.0f%%)' % (b, ratios[b][-1], 100 * fracB[b][-1]) for b in budgets)))
    xs = np.array(xs)

    def ratio(b, x):
        return float(np.interp(x, xs, np.array(ratios[b])))
    fB = {b: float(np.mean(fracB[b])) for b in budgets}
    configs = []
    for gname, (g, stg, base, lam, spg, mcd, win) in gctx.items():
        if not win:
            continue
        for s_ in [int(v) for v in args.strides.split(',')]:
            kept = sorted(set(win[::s_]) | {win[-1]})

            def pred(b):
                ext = [0] * (g.n + 1)
                for i in kept:
                    ext[i] = min(TWO_P, int(mcd[i][0] * ratio(b, float(g.x[i])) * TWO_P) + lam[i])
                return row.float_value(g, stg, base, ext, spg)
            lo_i, hi_i = 0, len(budgets) - 1
            m_hi = pred(budgets[hi_i])
            if m_hi < EPS + args.slack_pred:
                out('    %-22s stride %3d (%3d nodes): max budget %d predicts %+.6f T -> no clearing budget' % (
                    gname, s_, len(kept), budgets[hi_i], m_hi))
                continue
            while lo_i < hi_i:
                mid = (lo_i + hi_i) // 2
                if pred(budgets[mid]) >= EPS + args.slack_pred:
                    hi_i = mid
                else:
                    lo_i = mid + 1
            b = budgets[lo_i]
            mp_ = pred(b)
            leaves = len(kept) * b
            cost = args.price_cell * cells(g) + leaves * (fB[b] * args.price_leaf_b + (1 - fB[b]) * args.price_leaf_a)
            configs.append((cost, gname, s_, b, len(kept), leaves, mp_))
            out('    %-22s stride %3d (%3d nodes): least budget %6d predicts %+.6f T; leaves %9d cells %.2e -> Lean %.1f core-h'
                % (gname, s_, len(kept), b, mp_, leaves, cells(g), cost / 3600))
    configs.sort()
    if not configs:
        out('  RESULT %s: NO configuration predicted to clear (max budget %d)' % (row.name, budgets[-1]))
        return None, None
    out('  cheapest predicted: %s' % '; '.join('%s s%d b%d %.1f core-h' % (c[1], c[2], c[3], c[0] / 3600) for c in configs[:5]))
    for attempt, (cost, gname, s_, b, nk, leaves, mp_) in enumerate(configs[:args.tries]):
        g, stg, base, lam, spg, mcd, win = gctx[gname]
        kept = sorted(set(win[::s_]) | {win[-1]})
        t0 = time.time()
        jobs = [(i, *row.targets[mcd[i][1]][:2], g.m[i], g.J, [b]) for i in kept]
        ares = pool.map(job_adaptive, jobs, chunksize=1)
        t1 = time.time()
        rj = []
        for k_, (i, r) in enumerate(zip(kept, ares)):
            pts, types, _ = row.targets[mcd[i][1]]
            keys = V.replay(r['splits'], r['snaps'][-1][3])
            ident = args.identity == 'all' or (args.identity == 'sample' and k_ % 8 == 0)
            rj.append((i, pts, types, g.m[i], g.J, keys, ident))
        rres = pool.map(job_record, rj, chunksize=1)
        t2 = time.time()
        ext = [0] * (g.n + 1)
        npan = nB = mism = 0
        id_n = id_bad = 0
        for r in rres:
            i = r['tag']
            ext[i] = min(TWO_P, r['G_ship'] + lam[i])
            npan += len(r['ents']); nB += r['B']; mism += r['mism']
            if r['ident'] is not None:
                id_n += 1
                id_bad += int(not r['ident'])
        out('  (I) IDENTITY GATE: recording evaluator vs gen5_slice_v2.union_on_panels_v2, G_lo bit-identical on %d/%d '
            'checked nodes (%d kept; mode %s) -> %s' % (id_n - id_bad, id_n, len(kept), args.identity,
                                                        'PASS' if id_bad == 0 and id_n > 0 else ('ABSENT' if id_n == 0 else 'FAIL')))
        out('  (K) kappa-vs-theta decisions: %d of %d panels where the checker\'s kappa decisions find a different crossing '
            'count than gen5_slice_v2 (or a cover the theta form did not)' % (mism, npan))
        if id_bad:
            out('  REFUSED: identity gate failed'); return None, None
        c, ok, f_final = row.certify(g, stg, base, ext, spg)
        t3 = time.time()
        gate = U.orientation_gate(g, c, out)
        ext_p = list(ext)
        for r in rres:
            ext_p[r['tag']] = min(TWO_P, r['G_ship'] + int(1e-3 * TWO_P) + lam[r['tag']])
        pf, _, _ = row.certify(g, stg, base, ext_p, spg)
        cost_c = args.price_cell * cells(g) + nB * args.price_leaf_b + (npan - nB) * args.price_leaf_a
        out('  CERTIFY %s on %s stride %d budget %d: %d general nodes, %d panels (%d B / %d A), cells %d -> margin %+.6f T '
            'clears %s (predicted %+.6f); PLANT floor +1e-3 moved %+.3e T; Lean cost %.1f core-h (cells %.1f + leaves %.1f)'
            % (row.name, gname, s_, b, len(kept), npan, nB, npan - nB, cells(g), c['margin_T'], ok, mp_,
               pf['margin_T'] - c['margin_T'], cost_c / 3600, args.price_cell * cells(g) / 3600,
               (cost_c - args.price_cell * cells(g)) / 3600))
        log('  certify timings: quadtrees %.0f s, recording+identity %.0f s, DP %.0f s (wall)' % (t1 - t0, t2 - t1, t3 - t2))
        if ok and gate:
            res = dict(row=row.name, grid=gname, stride=s_, budget=b, nodes=len(kept), panels=npan, B=nB, cells=cells(g),
                       margin=c['margin_T'], cost=cost_c, plant=pf['margin_T'] - c['margin_T'], attempt=attempt + 1,
                       kappa_mismatch=mism)
            return res, (g, stg, c, f_final, rres, lam, mcd, kept, b, s_)
    out('  RESULT %s: none of the %d cheapest configurations certified' % (row.name, args.tries))
    return None, None


def emit(row, cert, args, out):
    g, stg, c, f_final, rres, lam, mcd, kept, b, s_ = cert
    fc = {'A_types': row.A, 'B_types': row.B, 'lambda': {str(i): lam[i] for i in kept}, 'nodes': {}, 'targets': {},
          'lean_p': LEAN_P, 'bracket_widen_log2': -40, 'panel_allowance_log2': ALLOW_LOG2, 'panel_schema': PANEL_SCHEMA}
    for r in rres:
        i = r['tag']
        key = mcd[i][1]
        if key not in fc['targets']:
            fc['targets'][key] = row.fc['targets'][key]
        fc['nodes'][str(i)] = {'kind': 'general', 'target': key, 'G_lo': r['G_ship'], 'G_sum': r['G'], 'panels': len(r['ents']),
                               'panel_list': r['ents']}
    st = c['st']
    sidecar = {'generator': 'lean/cert-gen-census/gen5_census_v2.py', 'content_hash': content_hash(),
               'uni5_engine_hash': U.content_hash(), 'gen5_slice_hash': S.content_hash(),
               'gen5_slice_v2_hash': V.content_hash(), 'source_sidecar': 'chain/gen5_out/rows/%s.json' % row.name,
               'P': U.P, 'ULP': U.ULP,
               'class': row.cls.name, 'grid': g.name, 'J': g.J, 'nodes': g.m, 'n': g.n,
               'kernel': c['instrument'], 'L1': c['L1'], 'L0': c['L0'], 'k_less': c['k_less'],
               'rungs': list(c['kern'].rungs), 'mu': [str(v_) for v_ in c['kern'].mu], 'tau': [str(v_) for v_ in c['kern'].tau],
               'nu': c['nu'], 'charge': c['charge'], 's': c['s'], 'NSEG': U.NSEG, 'deltaHi': c['deltaHi'],
               'target': c['target'], 'value': c['value'], 'clears': c['clears'], 'margin_T': c['margin_T'],
               'b': [int(v_) for v_ in c['b']], 'a': st['a'], 'c': st['c'], 'M': st['M'], 'inD': st['inD'], 'js': st['js'],
               'g': st['g'], 'q_theta': st['q_theta'], 'f': f_final, 'f_fw': stg['floors']['f_fw'],
               'f_ds': stg['floors']['f_ds'], 'f_bf': stg['floors']['f_bf'], 'lens_hi': stg['floors']['lens_hi'],
               'NSUB': U.NSUB, 'nfw': stg['floors']['nfw'], 'fw_pieces': stg['floors']['fw_pieces'],
               'S1S2': stg['floors']['S1S2'], 'floor_cert_v2': fc,
               'held': {'N4': 16, 'N3': 8, 'budget': b, 'stride': s_, 'mc_N': args.N, 'seed': args.seed,
                        'samples': args.samples, 'max_J': args.max_J, 'strides': args.strides, 'slack_pred': args.slack_pred,
                        'prices': [args.price_cell, args.price_leaf_a, args.price_leaf_b]}}
    os.makedirs(args.emit, exist_ok=True)
    fn = os.path.join(args.emit, 'R_%s_%s.json' % (row.cls.name, g.name))
    with open(fn + '.tmp', 'w') as f:
        json.dump(sidecar, f)
    os.replace(fn + '.tmp', fn)
    out('  sidecar %s written (%d bytes)' % (os.path.relpath(fn, ROOT), os.path.getsize(fn)))
    return fn


def verify_sidecar(fn, pool, out):
    """(V): re-read the sidecar and run the checker mirror on every panel; plants on the first nodes."""
    d = json.load(open(fn))
    fc = d['floor_cert_v2']
    jobs = []
    for k_, (i, nd) in enumerate(sorted(fc['nodes'].items(), key=lambda kv: int(kv[0]))):
        t = fc['targets'][nd['target']]
        pts = [[Fraction(v) for v in p] for p in t['points']]
        jobs.append((int(i), pts, t['types'], d['nodes'][int(i)], d['J'], nd['panel_list'], nd['G_lo'], k_ < 4))
    res = pool.map(job_check, jobs, chunksize=1)
    npan = sum(r['n'] for r in res)
    nref = sum(len(r['refused']) for r in res)
    nshort = sum(r['short'] for r in res)
    worst = max(r['worst'] for r in res)
    nodes_ok = sum(int(r['node_ok']) for r in res)
    plant_fail = sum(int(r['node_plant_fails']) for r in res)
    out('  (V) CHECKER MIRROR on %s: %d nodes, %d panels; refused %d; panels short of lo48 by > 2^-40: %d (worst %d units '
        'of 2^-48); node sums >= G_lo: %d/%d; ORIENTATION: G_lo + 1e-3 FAILS on %d/%d nodes' % (
            os.path.basename(fn), len(res), npan, nref, nshort, worst, nodes_ok, len(res), plant_fail, len(res)))
    for r in res:
        for k_, why in r['refused'][:3]:
            out('      refused node %d panel %s: %s' % (r['tag'], k_, why))
        if r['plants']:
            out('      plants node %d: bracket ylo + 2^-30 -> %s; inscribed radius + 2^-20 -> %s' % (
                r['tag'], r['plants'].get('bracket'), r['plants'].get('rho')))
    ok = (nref == 0 and nshort == 0 and nodes_ok == len(res) and plant_fail == len(res))
    out('  (V) VERDICT: %s' % ('PASS' if ok else 'FAIL'))
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--rows', default='', help='comma list of gen5 sidecar basenames (chain/gen5_out/rows/<name>.json)')
    ap.add_argument('--emit', default=None, help='directory for the v2 sidecars (required unless --verify-only)')
    ap.add_argument('--out', required=True, help='results file (appended)')
    ap.add_argument('--workers', type=int, default=10)
    ap.add_argument('--N', type=int, default=8_000_000)
    ap.add_argument('--samples', type=int, default=9)
    ap.add_argument('--max-budget', type=int, default=33216)
    ap.add_argument('--max-J', type=int, default=9600)
    ap.add_argument('--strides', default='1,2,4,8,16,32,64,128')
    ap.add_argument('--slack-pred', type=float, default=3e-4)
    ap.add_argument('--tries', type=int, default=3)
    ap.add_argument('--seed', type=int, default=20261010)
    ap.add_argument('--price-cell', type=float, default=V.PRICE_CELL)
    ap.add_argument('--price-leaf-a', type=float, default=V.PRICE_LEAF_A)
    ap.add_argument('--price-leaf-b', type=float, default=V.PRICE_LEAF_B)
    ap.add_argument('--identity', choices=['all', 'sample', 'none'], default='all')
    ap.add_argument('--no-verify', action='store_true')
    ap.add_argument('--verify-only', default=None, help='run only the checker mirror (V) on an existing v2 sidecar')
    a = ap.parse_args()
    fo = open(a.out, 'a')

    def out(s):
        fo.write(s + '\n'); fo.flush()
        sys.stdout.write(s + '\n'); sys.stdout.flush()

    def log(s):
        sys.stderr.write(s + '\n'); sys.stderr.flush()
    out('# generator lean/cert-gen-census/gen5_census_v2.py CONTENT-HASH %s (over gen5_census_v2.py + gen5_slice_v2.py + '
        'gen5_slice.py + uni5_engine.py + gen5_census.py + gen5h1_simplex.py); gen5_slice_v2 hash %s; uni5 hash %s; '
        'STATUS: GENERATED-ARTIFACT (regenerate, do not edit); no wall-clock datum' % (content_hash(), V.content_hash(),
                                                                                       U.content_hash()))
    out('# rows %s; HELD: gen5 targets (admitted exactly), A/B types, lambda option (ii), kernel instrument (spec_on_grid), '
        'uni5 A = EMPTY floors, P = 40, ULP = 4, PREC_BITS %d, quadtree start 16 x 8, MC N = %d (choice), seed %d, samples %d, '
        'budgets %s (panel counts), strides %s, grids LADDER from gen5 J to J%d, slack_pred %g, tries %d; prices cell %.2e s, '
        'leaf A %.3f s, leaf B %.3f s; Lean scale 2^%d, bracket widening 2^-40, per-panel allowance 2^%d; identity %s' % (
            a.rows, S.PREC_BITS, a.N, a.seed, a.samples, ','.join(str(b) for b in BUDGETS if b <= a.max_budget), a.strides,
            a.max_J, a.slack_pred, a.tries, a.price_cell, a.price_leaf_a, a.price_leaf_b, LEAN_P, ALLOW_LOG2, a.identity))
    out('# TESTED INEQUALITY, IN WORDS: a row CLEARS when s + P_0(j_s) - Delta - CHARGE >= ceil((1 + 5e-5)(15/8) 2^40) + 1; '
        'margin = (value - charge)/T_5 - 1 (T units); the checker mirror passes a panel when its value >= lo48 - 2^-40 and a '
        'node when its sum >= G_lo')
    pool = Pool(a.workers)
    if a.verify_only:
        ok = verify_sidecar(a.verify_only, pool, out)
        out('VERIFY-ONLY %s %s' % (os.path.relpath(a.verify_only, ROOT), 'PASS' if ok else 'FAIL'))
        pool.close(); pool.join()
        out('GEN5-CENSUS-V2-DONE')
        return
    for name in a.rows.split(','):
        t0 = time.time()
        row = Row(os.path.join(SIDECARS, name + '.json'))
        out('ROW %s class %s gen5 grid %s margin %+.6f' % (row.name, row.d['class'], row.d['grid'], row.d['margin_T']))
        r, cert = select_and_certify(row, pool, out, log, a)
        if r is not None:
            fn = emit(row, cert, a, out)
            if not a.no_verify:
                t1 = time.time()
                r['checker_mirror'] = verify_sidecar(fn, pool, out)
                log('  checker mirror %.0f s wall' % (time.time() - t1))
            r['sidecar'] = os.path.relpath(fn, ROOT)
        out('RESULT-LINE %s %s' % (row.name, json.dumps(r)))
        log('%s done in %.0f s wall' % (row.name, time.time() - t0))
        del row
    pool.close(); pool.join()
    out('GEN5-CENSUS-V2-DONE')


if __name__ == '__main__':
    main()
