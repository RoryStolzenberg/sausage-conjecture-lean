"""LCDS2 -- the three follow-ups smalldesign2_LCDS.md sec 4 leaves undone.

LANE LCDS2, agent smalldesign3.  This file IMPORTS chain/smalldesign2_lcds.py READ-ONLY
(workspace rule 2: a frozen shared module is imported, never edited) and adds:

  (1) THE POINT-LIMIT PROBE.  The parent's pointed drivers are a branch-and-bound whose
      boxes are norm boxes (credit-free) or norm boxes times the enclosing-cap radius psi
      (cap-floor route).  At a POINT box the parent's bound function has NO box slop left:
      every pair angle is the packing limit gamma_min(r_i, r_j) at the box's own norms and
      every small-cap term is at those same norms.  So the tree's limit as depth -> infinity
      is exactly

          min over r (and psi) of  [ Ints_lo(packing corner at r) - target(r, psi) ]

      and a SINGLE point where that is negative PROVES the row cannot be certified by depth,
      whatever the budget.  This mode searches for such a point.  It is a DIAGNOSTIC that can
      only produce a negative verdict (a witness); it never certifies anything.

  (2) THE s >= 4 CIRCUIT UPGRADE.  See circ_slam_upper() -- the circuit relation
      Gl = 0, l > 0, G >= 0 used as (a) a per-vertex obtuse threshold that binds EVERY vertex
      and (b) a Lagrangian on the scalar relation sum_{i<j} l_i l_j cos g_ij = -sum l_i^2 / 2,
      both over a branch on the normalised l in the simplex.

  (3) PLACKETT'S 1-D REDUCTION at m = 4 for the four-variate orthant probability, in the
      chain/thetacert1_THETA-CERT.md sec 1-2 idiom.  See theta4_lo().

RANGE OF EVERY ROW THIS FILE EMITS (rule 19's scope clause, lcdsread1_LCDSREAD.md sec 1.3):
EXACTLY m claimants; every claimant's norm in [L_min, 2 sqrt 2]; every pair angle at or above
its packing limit arccos((r_i^2 + r_j^2 - 4)/(2 r_i r_j)); hole NONE; obtuse value 1; sqrt2
cap ON.  At L_min = 2 the capped and uncapped kernels agree pointwise so one run covers both
far-cap readings; at L_min > 2 the rows are the CAPPED reading.  A cell with a claimant beyond
2 sqrt 2 is not covered.

THE TESTED INEQUALITY, IN WORDS.  FLAT: 'the certified lower bound on
int_1^sqrt2 d v^(d-1) [Dawson-Sankoff(the large-cap union) - Boole(the small-cap union)] dv is
at least T(d) - 1'.  POINTED: 'the same certified lower bound is at least
(1 - theta_lo)(T(d) - 1)', theta_lo a certified lower bound on the polar-cone measure.  Both
are the design's (i)/(ii) with the common (1 - theta) cancelled; the engine prints the I form
and never a Phi_lo, because (1 - theta_lo) + I_lo is NOT a lower bound on Phi.
"""
import argparse
import hashlib
import itertools
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import smalldesign2_lcds as sd2          # READ-ONLY (rule 2)

SQRT8 = sd2.SQRT8


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    files = [os.path.abspath(__file__)]
    for mod in ("smalldesign2_lcds", "smalldesign1_probe", "smalldesign1_ds",
                "soakstock6_remsearch_v2"):
        p = os.path.join(HERE, mod + ".py")
        if os.path.exists(p):
            files.append(p)
    for f in sorted(files):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ==================================================================== (1) THE POINT LIMIT
def cf_margin(tb, m, r):
    """credit-free route: Ints_lo at the POINT norm vector r, minus (T - 1)."""
    val, _, _ = sd2.flat_bound(tb, m, list(r), list(r), 0, refine=0)
    return val - (tb.T_hi - 1.0)


def cap_margin(tb, m, r, psi, theta_A=None):
    """cap-floor route at the POINT (r, psi).  None where the parent's tree discards the box."""
    val, _, th_lo, gmax = sd2.pointed_bound(tb, m, list(r), list(r), psi, psi)
    if psi < gmax / 2.0 - 1e-12:
        return None
    if theta_A is not None and th_lo >= theta_A:
        return None
    return val - (1.0 - th_lo) * (tb.T_hi - 1.0)


def _clip(r, L):
    return [min(SQRT8, max(L, x)) for x in r]


def probe_point_limit(tb, m, L, route, theta_A=None, nrand=400, seed=20260905, out=print):
    """Search the norm box (x psi) for a point whose margin is NEGATIVE.

    A witness PROVES the row is not certifiable by tree depth under this bound.  Failure to
    find one proves nothing (rule 20: this reports members of the family SEARCHED).
    """
    rng = np.random.default_rng(seed)
    nd = m if route == "cf" else m + 1

    def f(x):
        r = _clip(x[:m], L)
        if route == "cf":
            return cf_margin(tb, m, r)
        psi = float(min(math.pi / 2, max(0.0, x[m])))
        v = cap_margin(tb, m, r, psi, theta_A=theta_A)
        return 1e9 if v is None else v

    starts = []
    for lev in (L, 2.2, 2.5, SQRT8):
        starts.append([lev] * m + [math.radians(50.0)])
    for _ in range(nrand):
        x = list(rng.uniform(L, SQRT8, size=m)) + [rng.uniform(0.4, math.pi / 2)]
        starts.append(x)
    best = None
    for x0 in starts:
        v = f(x0[:nd])
        if best is None or v < best[0]:
            best = (v, list(x0[:nd]))
    # coordinate descent on a shrinking step (the objective is piecewise smooth in r and psi)
    step = 0.25
    x = list(best[1])
    cur = best[0]
    while step > 1e-4:
        moved = False
        for k in range(nd):
            for dlt in (step, -step):
                y = list(x); y[k] = y[k] + dlt
                v = f(y)
                if v < cur - 1e-15:
                    cur, x, moved = v, y, True
        if not moved:
            step *= 0.5
    r = _clip(x[:m], L)
    psi = None if route == "cf" else float(min(math.pi / 2, max(0.0, x[m])))
    out(f"PROBE d={tb.d} m={m} L_min={L:.2f} route={'credit-free' if route=='cf' else 'cap-floor'} "
        f"min_margin_found={cur / tb.T_lo:+.6f} T at norms=[" +
        ", ".join(f"{v:.4f}" for v in sorted(r)) + "]" +
        ("" if psi is None else f" psi={math.degrees(psi):.3f}deg") +
        f"  -> {'NOT CLOSABLE BY DEPTH (witness above)' if cur < 0 else 'no negative point found by this search'}")
    return cur, r, psi


# ==================================================================== (2) THE s >= 4 CIRCUIT
# A CIRCUIT of size s is s unit directions eta_1..eta_s with sum_i lambda_i eta_i = 0 for some
# lambda > 0 (and no proper subset positively dependent).  Writing G = (cos gamma_ij) with unit
# diagonal, that is exactly
#
#       G >= 0  (a Gram),   G lambda = 0,   lambda > 0.                                    (C)
#
# The parent engine uses only two combinatorial consequences of (C): ONE pair at
# gamma >= arccos(-1/(s-1)), and ceil(s/2) - 1 further pairs at gamma >= 90 deg.  This module
# uses (C) itself, through a branch on the NORMALISED multiplier lambda in the simplex
# {lambda >= 0, sum lambda = 1} (the normalisation is free: (C) is homogeneous in lambda).
# Over a lambda-box [l_lo, l_hi] two upper bounds on the circuit-internal per-band pair sum
# sum_{i<j} Lam_b(gamma_ij) are available, and BOTH are valid, so their pointwise minimum is:
#
#  (A) THE SCALAR RELATION AS A LAGRANGIAN.  lambda^T G lambda = 0 reads
#      sum_{i<j} lambda_i lambda_j cos gamma_ij = -t/2 with t := sum_i lambda_i^2.  For any
#      mu >= 0 and every band b,
#
#        sum_{i<j} Lam_b(g_ij)
#           = sum_{i<j} Lam_b(g_ij) + mu[ -t/2 - sum_{i<j} lambda_i lambda_j cos g_ij ]
#           <= -mu t_lo/2 + sum_{i<j} max_{g >= g^min_ij} [ Lam_b(g) - mu w_ij cos g ],
#
#      with w_ij in [l_lo_i l_lo_j, l_hi_i l_hi_j] and the max over w taken too.  Each inner
#      maximisation is one-dimensional and is TABULATED once per d (gcirc_tables) as a pair of
#      suffix maxima over a 0.25 deg gamma grid -- g1 for the cells with cos g >= 0 (where the
#      coefficient that maximises is w_lo) and g2 for the cells with cos g < 0 (where it is
#      w_hi).  Each is a max of affine functions of a := mu w, hence convex, g1 decreasing and
#      g2 increasing, so a FLOOR lookup on the a-grid is a sound upper bound for g1 and a CEIL
#      lookup is one for g2.  Every mu >= 0 gives a valid bound, so the minimum over a mu grid
#      is taken PER BAND (each band's inequality is separate).
#
#  (B) THE ROWS OF G lambda = 0.  Row j reads lambda_j + sum_{i != j} lambda_i cos g_ij = 0, so
#      min_{i != j} cos g_ij <= -lambda_j/(1 - lambda_j): EVERY vertex of the circuit has a
#      neighbour at angle at least arccos(-l_lo_j/(1 - l_lo_j)) -- at the balanced corner that
#      is arccos(-1/(s-1)) for ALL s vertices, where the parent gets it for one.  The bound is
#      the maximum over the (s-1)^s ways each vertex may choose its obtuse neighbour, the
#      chosen edges at their thresholds and every other edge at its packing floor.
#
# RULE 13, THE COST OF THE ONE REDUCTION MADE HERE: the tables are indexed by a SINGLE common
# angle floor g0 = min_{i<j} gamma^min(r_i, r_j) and not by the per-pair floors, which is a
# per-case quantity replaced by a class constant (rule 13's trigger extension).  The cost is
# measured, not argued: circ_cost_percase() recomputes the bound with the per-pair floors at
# the row's own worst norms and prints the difference beside every s >= 4 row.

GAMSTEP = math.radians(0.25)


def _lam_grid(tb):
    """(gs, LamU) -- cell left edges on a 0.25 deg grid and an UPPER bound of Lam_b on each
    cell.  Lam is non-increasing in gamma, so lam_hi(left edge) bounds the whole cell."""
    n = int(round(math.pi / GAMSTEP))
    gs = np.arange(n + 1) * GAMSTEP
    LamU = np.stack([tb.lam_hi(g) for g in gs[:-1]], axis=1)     # (NB, n)
    return gs, LamU


_GCIRC = {}


def gcirc_tables(tb, nv=241):
    """H[iv, k0, b] = max over gamma cells k >= k0 of [ Lam_b(cell) - v_iv cos(gamma) ], the
    inner maximisation of the row-system Lagrangian below, as a suffix maximum over the 0.25 deg
    grid.  For v >= 0 the worst cosine in a cell is its RIGHT edge, for v < 0 its LEFT edge.
    H is a maximum of affine functions of v, hence CONVEX in v, so on any v-interval it is at
    most the larger of the two bracketing grid values -- which is how it is read."""
    key = (tb.uid, nv)
    if key in _GCIRC:
        return _GCIRC[key]
    gs, LamU = _lam_grid(tb)
    n = LamU.shape[1]
    cR = np.cos(gs[1:])                                    # cos at the cell's RIGHT edge
    cL = np.cos(gs[:-1])                                   # cos at the cell's LEFT edge
    half = np.logspace(-4.0, 4.0, nv // 2)
    vgrid = np.concatenate([-half[::-1], [0.0], half])
    cuse = np.where(vgrid[:, None] >= 0.0, cR[None, :], cL[None, :])       # (nv, n)
    V = LamU.T[None, :, :] - (vgrid[:, None] * cuse)[:, :, None]           # (nv, n, NB)
    H = np.maximum.accumulate(V[:, ::-1, :], axis=1)[:, ::-1, :]
    out = (gs, vgrid, sd2.hi_(H, 4.0))
    _GCIRC.clear()
    _GCIRC[key] = out
    return out


def _k0(g0):
    """Index of the first grid cell whose LEFT edge is at or below g0 (outward: one cell down)."""
    return max(0, min(int(math.floor(g0 / GAMSTEP)), int(round(math.pi / GAMSTEP)) - 1))


def _hlook(H, vgrid, vlo, vhi, k0s):
    """UPPER bound on H(v, k0) for every v in [vlo, vhi], by convexity in v: the larger of the
    two grid values bracketing the interval.  Returns None if the interval leaves the grid --
    clamping there would UNDERSTATE H, which is the direction that turns this bound unsound
    (measured: an unguarded read let coordinate descent walk nu off the grid and return a
    'bound' of -138 against a true value of +0.31)."""
    if float(np.min(vlo)) < vgrid[0] or float(np.max(vhi)) > vgrid[-1]:
        return None
    ilo = np.clip(np.searchsorted(vgrid, vlo, side="right") - 1, 0, len(vgrid) - 1)
    ihi = np.clip(np.searchsorted(vgrid, vhi, side="left"), 0, len(vgrid) - 1)
    return np.maximum(H[ilo, k0s, :], H[ihi, k0s, :])


def _dualA(tb, s, k0s, pidx, llo, lhi, nu, H, vgrid):
    """The row-system Lagrangian at multipliers nu (free sign), over a lambda-box.  -> (NB,)

    G lambda = 0 row j reads  lambda_j + sum_{i != j} lambda_i cos g_ij = 0.  Multiplying row j
    by nu_j and summing,  sum_{i<j} v_ij cos g_ij = - sum_j nu_j lambda_j  with
    v_ij = nu_j lambda_i + nu_i lambda_j.  Hence for EVERY nu in R^s and every band b,

        sum_{i<j} Lam_b(g_ij) <= - sum_j nu_j lambda_j
                                 + sum_{i<j} max_{g >= g^min_ij} [ Lam_b(g) - v_ij cos g ].

    At s = 3 the s rows determine every cos g_ij from lambda alone, which is why this dual is
    near-exact there and the scalar-relation dual (one row-combination only) is not.
    """
    nu = np.asarray(nu, dtype=np.float64)
    const = 0.0
    for j in range(s):
        const -= min(nu[j] * llo[j], nu[j] * lhi[j])
    vlo = np.empty(len(pidx)); vhi = np.empty(len(pidx))
    for p, (i, j) in enumerate(pidx):
        cands = [nu[j] * a + nu[i] * b for a in (llo[i], lhi[i]) for b in (llo[j], lhi[j])]
        vlo[p] = min(cands); vhi[p] = max(cands)
    hv = _hlook(H, vgrid, vlo, vhi, k0s)
    if hv is None:
        return np.full(tb.NB, 1e18)
    return sd2.hi_(hv.sum(axis=0) + const, len(pidx) + 4.0)


def _opt_nu(tb, s, k0s, pidx, llo, lhi, H, vgrid, nu0, rounds=6, out=None):
    """Coordinate descent on the BAND-SUM of the dual (a convex surrogate).  Any nu is sound, so
    this is a heuristic search for a good one and never a soundness question."""
    nu = list(nu0)
    f = lambda v: float(_dualA(tb, s, k0s, pidx, llo, lhi, v, H, vgrid).sum())
    cur = f(nu)
    step = 4.0
    for _ in range(rounds):
        moved = False
        for j in range(s):
            for dl in (step, -step):
                cand = list(nu); cand[j] += dl
                v = f(cand)
                if v < cur - 1e-14:
                    cur, nu, moved = v, cand, True
        if not moved:
            step *= 0.4
    return nu, cur


def _lam_boxes(s, ndiv):
    """A cover of the normalised multiplier simplex {lambda >= 0, sum lambda = 1} by
    axis-aligned boxes of side 1/ndiv.  The BOUNDARY faces (some lambda_i = 0) are covered too
    and matter: at s = 3 the true maximiser is the lambda -> (1/2, 1/2, 0) face, where the
    circuit degenerates to an antipodal pair plus a free direction."""
    h = 1.0 / ndiv
    out = []
    for a in itertools.product(range(ndiv), repeat=s):
        sa = sum(a)
        if sa > ndiv or sa + s < ndiv:
            continue
        lo = [x * h for x in a]
        hi = [min(1.0, (x + 1) * h) for x in a]
        ok = True
        for i in range(s):
            hi[i] = min(hi[i], 1.0 - (sum(lo) - lo[i]))
            if hi[i] < lo[i] - 1e-15:
                ok = False
                break
        if ok:
            out.append((tuple(lo), tuple(hi)))
    return out


_LBOX = {}


def lam_boxes(s, ndiv):
    if (s, ndiv) not in _LBOX:
        _LBOX[(s, ndiv)] = _lam_boxes(s, ndiv)
    return _LBOX[(s, ndiv)]


def _bound_B(tb, s, gmin_pairs, llo, LamU_at):
    """(B) EVERY circuit vertex has an obtuse neighbour, at a lambda-dependent threshold.

    Row j of G lambda = 0 gives min_{i != j} cos g_ij <= -lambda_j/(1 - lambda_j), so vertex j
    has a neighbour at angle at least arccos(-l_lo_j/(1 - l_lo_j)) -- arccos(-1/(s-1)) for ALL
    s vertices at the balanced corner, where the parent engine gets that threshold for ONE pair
    and 90 deg for ceil(s/2) - 1 others.  The bound is the maximum over the (s-1)^s ways the
    vertices may choose their neighbours."""
    thr = []
    for j in range(s):
        x = min(llo[j], 0.999999)
        thr.append(math.acos(max(-1.0, -x / (1.0 - x))) if x > 0 else 0.0)
    best = None
    for pick in itertools.product(range(s - 1), repeat=s):
        floors = dict(gmin_pairs)
        for j in range(s):
            i = pick[j] + (1 if pick[j] >= j else 0)
            key = (min(i, j), max(i, j))
            floors[key] = max(floors[key], thr[j])
        v = None
        for key, g in floors.items():
            lv = LamU_at(g)
            v = lv if v is None else v + lv
        if best is None or v.sum() > best.sum():
            best = v
    return sd2.hi_(best, s * s + 4.0)


def circ_slam_upper(tb, s, gmin_pairs, ndiv=None, nv=241, rounds=6):
    """UPPER bound on the per-band circuit-internal pair sum sum_{i<j} Lam_b(gamma_ij) over
    every circuit of size s whose pair (i, j) has gamma_ij >= gmin_pairs[(i, j)].  -> (NB,)

    The maximum over a COVER of the normalised multiplier simplex of the pointwise minimum of
    the two bounds (A) (the row-system dual, nu chosen by coordinate descent on the band sum)
    and (B) (every vertex has an obtuse neighbour).  Both are valid over the whole lambda-box,
    so their minimum is; the maximum over a cover of the simplex is valid over every circuit."""
    gs, vgrid, H = gcirc_tables(tb, nv=nv)
    ndiv = ndiv or {3: 16, 4: 12, 5: 8, 6: 6, 7: 5}.get(s, 5)
    pidx = [(i, j) for i in range(s) for j in range(i + 1, s)]
    k0s = np.array([_k0(gmin_pairs[p]) for p in pidx], dtype=np.int64)
    LamU_at = lambda g: tb.lam_hi(g)
    mus = np.concatenate([[0.0], np.logspace(-3.0, 2.5, 40)])
    best = None
    nu_warm = [1.0] * s
    for llo, lhi in lam_boxes(s, ndiv):
        # Two NECESSARY conditions on the multiplier of a circuit, used to drop lambda-boxes
        # outright.  Row j gives min_{i!=j} cos g_ij <= -lambda_j/(1 - lambda_j), and a cosine
        # is at least -1, so EVERY lambda_j <= 1/2; and the scalar relation with every cosine
        # at least -1 gives sum_i lambda_i^2 <= 1/2.
        if max(llo) > 0.5 + 1e-12 or sum(x * x for x in llo) > 0.5 + 1e-12:
            continue
        lbar = [0.5 * (a + b) for a, b in zip(llo, lhi)]
        cands = [[mu] * s for mu in mus] + [[mu * x for x in lbar] for mu in mus]
        nu, _ = _opt_nu(tb, s, k0s, pidx, llo, lhi, H, vgrid, nu_warm, rounds=rounds)
        cands.append(nu)
        nu_warm = nu
        vA = None
        for nc in cands:                      # ANY nu is sound, so the min is taken PER BAND
            u = _dualA(tb, s, k0s, pidx, llo, lhi, nc, H, vgrid)
            vA = u if vA is None else np.minimum(vA, u)
        vB = _bound_B(tb, s, gmin_pairs, llo, LamU_at)
        v = np.minimum(vA, vB)
        best = v if best is None else np.maximum(best, v)
    return best


# ============================================== (3) THE POINTED ARM WITH A CERTIFIED PLACKETT
# The parent's pointed tree is a branch-and-bound over the NORM box times the enclosing-cap
# radius psi, with theta_lo = sigma_cap(90 deg - psi) -- the enclosing-cap floor, which at
# d = 5, m = 4 reads about 0.06 where 0.09 is needed.  The floor is weak because psi is a very
# coarse summary of the direction set: it sees the cap that contains E and nothing about how E
# sits inside it.  This driver replaces BOTH the tree's coordinates and the theta:
#
#   * the tree is over the C(m, 2) PAIR ANGLES, so a Gram box exists at every node;
#   * theta_lo is thetacert1's certified Plackett-path evaluator over that Gram box
#     (chain/thetacert1_theta_cert_v2.py box_theta, imported READ-ONLY), which is Lemma T4:
#     Slepian's inequality makes theta non-increasing in every pair angle, so the box's
#     UPPER-angle corner is its minimiser, with the equicorrelated envelope where that corner
#     is not itself a PSD matrix and 0 where neither applies;
#   * the norms are not tree coordinates.  I_lo is non-decreasing in every norm, so the small
#     caps are read at L_min -- except that the packing limit runs the other way and a small
#     angle FORCES large norms: gamma^min(r_i, r_j) <= gamma_ij with gamma^min non-increasing
#     in both norms gives max(r_i, r_j) >= 1/sin(gamma_ij/2), so AT MOST ONE claimant can have
#     norm below R := min_pairs 1/sin(gamma^hi_ij/2) (if two did, their own pair would violate
#     it).  The small-cap sum is therefore read as one claimant at L_min and m - 1 at R.  That
#     is smallcell2 sec 10's norm-floor lift in the only form this box supports, and rule 13's
#     cost column prints what it is worth.
#
# THE TESTED INEQUALITY, IN WORDS: 'the certified lower bound on
# int_1^sqrt2 d v^(d-1) [Dawson-Sankoff(the large-cap union) - Boole(the small-cap union)] dv,
# taken over every cell with exactly m claimants whose norms lie in [L_min, 2 sqrt 2] and whose
# pair angles lie in this box, is at least (1 - theta_lo)(T(d) - 1)', theta_lo the certified
# Plackett lower bound on the polar-cone measure over the box's Gram.

_TC = None


def _tc():
    global _TC
    if _TC is None:
        import thetacert1_theta_cert_v2 as tc      # READ-ONLY (rule 2)
        _TC = tc
    return _TC


def norm_lift(ghi):
    """R such that AT MOST ONE claimant has norm below R, given every pair angle <= ghi_p."""
    return min(1.0 / math.sin(max(1e-9, g) / 2.0) for g in ghi)


_THBOX = {}


def plackett_bound(tb, m, L_min, glo, ghi, theta_tol=None, skip_if=None):
    """(I_lo, theta_lo, R, kvec, src) at an angle box.  glo/ghi in radians, pair order lex.

    skip_if: when I_lo already reaches this value the box clears with NO polar-cone credit at
    all, so theta is not evaluated (theta_lo = 0 is reported and is what the verdict used).
    This is the credit-free reading used as a pre-filter; it is a speed device only, and the
    reported theta_lo of a skipped box is the one the verdict actually rested on."""
    SL = np.zeros(tb.NB)
    for g in glo:
        SL = SL + tb.lam_hi(g)
    SL = sd2.hi_(SL, m * m)
    R = min(SQRT8, max(L_min, norm_lift(ghi)))
    SS = sd2.hi_(tb.ssm_hi(L_min) + (m - 1) * tb.ssm_hi(R), m + 2.0)
    val, kvec = sd2.ints_lo_from(tb, m, SL, SS)
    if skip_if is not None and val >= skip_if:
        return val, 0.0, R, kvec, "credit-free"
    tc = _tc()
    gl = np.array([math.cos(min(math.pi, g)) for g in ghi])     # SMALLEST cosines <-> largest angles
    gh = np.array([math.cos(min(math.pi, g)) for g in glo])
    key = (m, gl.round(6).tobytes(), gh.round(6).tobytes(), theta_tol)
    if key not in _THBOX:
        if len(_THBOX) > 200000:
            _THBOX.clear()
        _THBOX[key] = tc.box_theta(m, gl, gh, tol=theta_tol)
    th_lo, _, src_lo, _ = _THBOX[key]
    return val, float(th_lo), R, kvec, src_lo


def certify_pointed_plackett(tb, m, L_min, theta_A=None, maxbox=400000, maxdepth=40,
                             maxsec=1e9, theta_tol=2e-3):
    Tt = tb.T_hi
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    npair = m * (m - 1) // 2

    def bound_fn(box):
        glo, ghi = box
        val, th_lo, R, kvec, src = plackett_bound(tb, m, L_min, glo, ghi,
                                                  theta_tol=theta_tol, skip_if=Tt - 1.0)
        return val, (th_lo, R, src)

    def target_fn(box, info):
        th_lo, R, src = info
        if theta_A is not None and th_lo >= theta_A:   # Lemma U': the committed DP row closes it
            return None
        return (1.0 - th_lo) * (Tt - 1.0)

    box0 = (tuple([g0] * npair), tuple([math.pi] * npair))
    res = sd2.bnb(bound_fn, box0, target_fn, None, maxbox=maxbox, maxdepth=maxdepth,
                  maxsec=maxsec)
    res["target"] = Tt - 1.0
    res["route"] = "Plackett theta over the angle box"
    return res


def theta_gates(tb, m=4, nconf=20, nmc=2000000, seed=20260905, out=print):
    """The rulers for (3), all able to fail.

    R-MC (rule 7, DIFFERENT IN KIND -- a sampled orthant against a deterministic quadrature):
    theta from thetacert1's Plackett-path interval quadrature against a Monte-Carlo estimate of
    P(Z <= 0), Z ~ N(0, G), at nconf random PSD Grams.  ABORT if the certified enclosure and
    the sample disagree by more than 4 standard errors.
    R-PLANT: the same comparison with the certified theta multiplied by 1.02, which must FAIL.
    R-ORIENT: the verdict printer fed a deliberately false theta (1.0 and 0.0)."""
    tc = _tc()
    rng = np.random.default_rng(seed)
    ok = True
    worst = 0.0
    caught = 0
    for c in range(nconf):
        while True:
            Y = rng.standard_normal((m, m + 1))
            Y = Y / np.linalg.norm(Y, axis=1, keepdims=True)
            G = Y @ Y.T
            np.fill_diagonal(G, 1.0)
            if np.min(np.linalg.eigvalsh(G)) > 1e-6:
                break
        lo, hi = tc.theta_point(G)
        n = nmc
        L = np.linalg.cholesky(G + 1e-13 * np.eye(m))
        hits, N = 0, 0
        for _ in range(4):
            Z = rng.standard_normal((n // 4, m)) @ L.T
            hits += int(np.all(Z <= 0.0, axis=1).sum()); N += n // 4
        p = hits / N
        se = math.sqrt(max(p * (1.0 - p), 1e-12) / N)
        good = (lo - 4 * se <= p <= hi + 4 * se)
        worst = max(worst, max(lo - p, p - hi) / max(se, 1e-12))
        if not good:
            ok = False
            out(f"R-MC theta m={m} conf {c}: cert=[{lo:.6f}, {hi:.6f}] MC={p:.6f} (se {se:.2e}) "
                f"tested: 'cert_lo - 4 se <= MC <= cert_hi + 4 se' -> FAIL")
        if not (lo * 1.02 - 4 * se <= p):
            caught += 1
    out(f"R-MC theta m={m}: {nconf} random PSD Grams, {nmc:.0e} samples each, worst deviation "
        f"{worst:.2f} standard errors; tested: 'the certified enclosure contains the sampled "
        f"orthant probability to 4 s.e.' -> {'PASS' if ok else 'FAIL'}")
    out(f"R-PLANT theta m={m}: a 1.02x plant on the certified theta_lo is CAUGHT at "
        f"{caught}/{nconf} of the same Grams by the same test; tested: 'an inflated theta_lo "
        f"exceeds the sampled orthant probability by more than 4 s.e.' -> "
        f"{'PASS' if caught >= nconf // 2 else 'FAIL (the ruler cannot see a 2% plant)'}")
    if caught < nconf // 2:
        ok = False
    Tm1 = tb.T_hi - 1.0
    f1 = (1.0 - 1.0) * Tm1
    f0 = (1.0 - 0.0) * Tm1
    o = (f1 <= 0.0) and (f0 >= Tm1 - 1e-15)
    out(f"R-ORIENT theta: target at theta_lo = 1 is {f1:.6f} (must be 0, the weakest possible) "
        f"and at theta_lo = 0 is {f0:.6f} (must be T - 1 = {Tm1:.6f}, the strongest); tested: "
        f"'the target DECREASES in theta_lo and reaches T - 1 at theta_lo = 0' -> "
        f"{'PASS' if o else 'FAIL'}")
    return ok and o


def probe_plackett(tb, m, L, theta_A=None, nrand=300, seed=20260905, theta_tol=None, out=print):
    """The POINT LIMIT of the Plackett angle tree (the same question mode probe asks of the
    parent's tree, asked of this one).  At a POINT Gram the bound has no box slop: the pair sum
    is read at the configuration's own angles, the norm lift at those same angles, and theta is
    the certified Plackett value of that exact Gram.  So the tree's limit as depth -> infinity
    is min over PSD Grams of [ I_lo - (1 - theta)(T - 1) ], and a NEGATIVE point PROVES the
    angle tree cannot certify the cell at any budget; a search that finds none proves only that
    THIS SEARCH found none (rule 20)."""
    tc = _tc()
    rng = np.random.default_rng(seed)
    npair = m * (m - 1) // 2
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    prs = [(i, j) for i in range(m) for j in range(i + 1, m)]

    def f(g):
        g = [min(math.pi, max(g0, x)) for x in g]
        G = np.eye(m)
        for q, (i, j) in enumerate(prs):
            G[i, j] = G[j, i] = math.cos(g[q])
        if not tc.chol_pd_cert(G):
            return 1e9, None
        val, th_lo, R, kvec, src = plackett_bound(tb, m, L, g, g, theta_tol=theta_tol)
        if theta_A is not None and th_lo >= theta_A:
            return 1e9, None       # closed by Lemma U' and the committed DP row
        return val - (1.0 - th_lo) * (tb.T_hi - 1.0), (th_lo, R)

    starts = [[g0] * npair, [math.radians(60.0)] * npair, [math.radians(90.0)] * npair,
              [math.radians(105.0)] * npair]
    for _ in range(nrand):
        Y = rng.standard_normal((m, m + 1))
        Y = Y / np.linalg.norm(Y, axis=1, keepdims=True)
        starts.append([math.acos(max(-1.0, min(1.0, float(Y[i] @ Y[j])))) for i, j in prs])
    best = (1e18, None, None)
    for x0 in starts:
        v, inf = f(x0)
        if v < best[0]:
            best = (v, list(x0), inf)
    x, cur, info = list(best[1] or starts[0]), best[0], best[2]
    step = math.radians(16.0)
    while step > math.radians(0.02):
        moved = False
        for k in range(npair):
            for dl in (step, -step):
                y = list(x); y[k] += dl
                v, inf = f(y)
                if v < cur - 1e-15:
                    cur, x, info, moved = v, y, inf, True
        if not moved:
            step *= 0.5
    th, R = (info if info else (float("nan"), float("nan")))
    out(f"PROBE-PLACKETT d={tb.d} m={m} L_min={L:.2f} min_margin_found={cur / tb.T_lo:+.6f} T "
        f"theta_at_min={th:.4f} theta_A={0.0 if theta_A is None else theta_A:.4f} "
        f"norm_lift_R={R:.4f} angles_deg=[" +
        ", ".join(f"{math.degrees(min(math.pi, max(g0, v))):.2f}" for v in sorted(x)) + "] -> " +
        ("NOT CLOSABLE BY DEPTH (witness above)" if cur < 0 else
         "no negative point found by this search"))
    return cur, x, info


# ------------------------------------------------ the s >= 4 circuit bound inside the driver
_CIRCCACHE = {}


def circ_internal_upper(tb, m, rhi, s, ndiv=None):
    """The per-band CIRCUIT-INTERNAL pair-sum ceiling actually used by flat_bound2: the smaller
    of the parent engine's reading and circ_slam_upper's.  RULE 13's REDUCTION: the new bound is
    indexed by the SINGLE common floor g0 = min over circuit pairs of gamma^min(r_hi), bucketed
    DOWN to the 0.25 deg grid, and not by the per-pair floors -- a per-case quantity replaced by
    a class constant, which is what makes it cacheable.  circ_cost_percase() prices it."""
    par = sd2.flat_pinned(tb, m, rhi, s).copy()
    for j in range(s):
        par = par + sd2.flat_owned(tb, m, rhi, s, j, rhi[j])
    gm = sd2._gmat(m, rhi)
    g0 = min(gm[i, j] for i in range(s) for j in range(i + 1, s))
    k = _k0(g0)
    key = (tb.uid, s, k, ndiv)
    if key not in _CIRCCACHE:
        gg = k * GAMSTEP
        gp = {(i, j): gg for i in range(s) for j in range(i + 1, s)}
        _CIRCCACHE[key] = circ_slam_upper(tb, s, gp, ndiv=ndiv)
    return np.minimum(par, _CIRCCACHE[key]), par


def circ_cost_percase(tb, m, rhi, s, ndiv=None):
    """Rule 13's cost column: the common-floor bound minus the PER-PAIR-floor bound at these
    norms.  Positive means the common-floor reduction is costing that much."""
    gm = sd2._gmat(m, rhi)
    gp = {(i, j): gm[i, j] for i in range(s) for j in range(i + 1, s)}
    per = circ_slam_upper(tb, s, gp, ndiv=ndiv)
    com, _ = circ_internal_upper(tb, m, rhi, s, ndiv=ndiv)
    g0 = min(gm[i, j] for i in range(s) for j in range(i + 1, s))
    gpc = {(i, j): _k0(g0) * GAMSTEP for i in range(s) for j in range(i + 1, s)}
    comm = circ_slam_upper(tb, s, gpc, ndiv=ndiv)
    return float((comm - per).sum())


def flat_bound2(tb, m, rlo, rhi, s, onecap=True, refine=20, ndiv=None):
    """The parent's flat_bound with the s >= 4 circuit-internal sum replaced by the smaller of
    the parent's reading and the lambda-branch ceiling.  Identical to the parent at s <= 3."""
    if s <= 3:
        return sd2.flat_bound(tb, m, rlo, rhi, s, onecap=onecap, refine=refine)
    circ, _ = circ_internal_upper(tb, m, rhi, s, ndiv=ndiv)
    SL = circ.copy()
    for j in range(s, m):
        SL = SL + sd2.flat_owned(tb, m, rhi, s, j, rhi[j])
    SL = sd2.hi_(SL, m * m)
    SS = np.zeros(tb.NB)
    for j in range(m):
        SS = SS + tb.ssm_hi(rlo[j])
    SS = sd2.hi_(SS, m + 2.0)
    val, kvec = sd2.ints_lo_from(tb, m, SL, SS, onecap=onecap)
    if refine and any(h - l > 1e-9 for l, h in zip(rlo, rhi)):
        kmaxi = m + 3
        coefB = np.zeros(tb.NB); base = np.zeros(tb.NB)
        for b in range(tb.NB):
            kk = int(kvec[b])
            if kk <= kmaxi:
                base[b] = (2.0 * m / (kk + 1.0)) * tb.Cb_lo[b]
                coefB[b] = 2.0 / (kk * (kk + 1.0))
            elif kk == kmaxi + 1 and onecap:
                base[b] = tb.Cb_lo[b]
        const = float(np.sum(base) - np.dot(coefB, circ))
        rg = np.linspace(0.0, 1.0, refine)
        tot = 0.0
        for j in range(m):
            best = -1e18
            for t in rg:
                rv = rlo[j] + (rhi[j] - rlo[j]) * t
                own = (0.0 if j < s else
                       float(np.dot(coefB, sd2.flat_owned(tb, m, rhi, s, j, rv))))
                best = max(best, float(tb.Ssm_col[tb.r_idx(rv)]) + own)
            tot += best
        val2 = float(sd2.lo_(const - tot, 4.0 * m * tb.NB))
        if val2 > val:
            val = val2
    return val, kvec, sd2._gmat(m, rhi)


def certify_flat2(tb, m, L_min, s, maxbox=400000, maxdepth=40, maxsec=1e9, ndiv=None):
    Tt = tb.T_hi
    orbs = sd2.orbits_flat(m, s)
    box0 = (tuple([L_min] * m), tuple([SQRT8] * m))
    res = sd2.bnb(lambda bx: (flat_bound2(tb, m, bx[0], bx[1], s, ndiv=ndiv)[0], None),
                  box0, lambda b, i: Tt - 1.0, orbs,
                  maxbox=maxbox, maxdepth=maxdepth, maxsec=maxsec)
    res["target"] = Tt - 1.0
    return res


# ==================================================================== (1b) THE DEEP TREE
def deep_row(tb, m, L, dp, route, maxbox, maxdepth, maxsec, out=print):
    """Re-run ONE parent pointed row with a larger budget.  Nothing about the bound changes;
    only maxbox/maxdepth/maxsec do, which is why this is honest only for rows whose POINT
    LIMIT (mode probe) is positive -- for the rest the tree has no limit to converge to."""
    t0 = time.time()
    thA = sd2.theta_A(tb, m, L, dp)
    if route == "cf":
        r = sd2.certify_pointed_creditfree(tb, m, L, maxbox=maxbox, maxdepth=maxdepth,
                                           maxsec=maxsec)
    else:
        r = sd2.certify_pointed(tb, m, L, theta_A=thA, maxbox=maxbox, maxdepth=maxdepth,
                                maxsec=maxsec)
    r["theta_A"] = thA
    out(sd2.fmt_row(tb, m, L, "pointed", r, time.time() - t0))
    return r


# ==================================================================== MAIN
def main():
    p = argparse.ArgumentParser()
    p.add_argument("--mode", default="probe", choices=["probe", "deep", "plackett", "pprobe", "tgates", "circ", "flat2"])
    p.add_argument("--theta-tol", type=float, default=2e-3)
    p.add_argument("--nconf", type=int, default=20)
    p.add_argument("--circuits", default="4")
    p.add_argument("--ndiv", type=int, default=0)
    p.add_argument("--routes", default="cf,cap")
    p.add_argument("--maxdepth", type=int, default=80)
    p.add_argument("--maxbox", type=int, default=4000000)
    p.add_argument("--maxsec", type=float, default=7200.0)
    p.add_argument("--nfin", type=int, default=200000)
    p.add_argument("--cells", default="7:4")
    p.add_argument("--lmins", default="2.00,2.04,2.10")
    p.add_argument("--NB", type=int, default=16)
    p.add_argument("--NS", type=int, default=1024)
    p.add_argument("--NPSI", type=int, default=16000)
    p.add_argument("--NR", type=int, default=1201)
    p.add_argument("--nrand", type=int, default=400)
    p.add_argument("--tag", default="probe")
    a = p.parse_args()
    cells = [tuple(int(x) for x in c.split(":")) for c in a.cells.split(",")]
    lmins = [float(x) for x in a.lmins.split(",")]
    print(f"# chain/smalldesign3_lcds2.py  CONTENT-HASH {content_hash()}  tag={a.tag}  "
          f"mode={a.mode}")
    print(f"# parent engine chain/smalldesign2_lcds.py CONTENT-HASH {sd2.content_hash()} "
          f"(imported read-only, rule 2)")
    print("# THE TESTED INEQUALITY, IN WORDS.  POINTED: 'the certified lower bound on "
          "int_1^sqrt2 d v^(d-1) [Dawson-Sankoff(big union) - Boole(small union)] dv is at "
          "least (1 - theta_lo)(T(d) - 1)'.  A PROBE ROW reports the value of that bound MINUS "
          "its target at a SINGLE point of the parent tree's search space, where the parent's "
          "bound has no box slop left; a NEGATIVE value is a witness that the parent's row "
          "cannot be certified by depth under this bound, at any budget.")
    dp = sd2.dp_table()
    for d in sorted({d for d, m in cells}):
        tb = sd2.Tables(d, NB=a.NB, NS=a.NS, NPSI=a.NPSI, NR=a.NR)
        print(f"# HELD (rule 19; every setting this run did NOT vary): sqrt2 cap ON; "
              f"NB={tb.NB} v-bands; NS={tb.NS} y-panels/band; NPSI={tb.NPSI} psi-panels; "
              f"NR={tb.NR} norm nodes; k in [1, m+3] chosen PER BAND; one-cap floor ON; "
              f"DS (not G3); theta method = enclosing-cap floor sigma_cap(90deg - psi) + "
              f"Lemma U'; refine=0 (POINT boxes have nothing to refine); "
              f"INFL_REL={sd2.INFL_REL}; INFL_ABS={sd2.INFL_ABS}; betainc assumed rel "
              f"{sd2.BETAINC_ASSUMED_REL}; plants OFF; "
              + (f"search starts = 4 level + {a.nrand} uniform-random, seed 20260905, then "
                 f"coordinate descent to step 1e-4" if a.mode == "probe" else
                 f"maxdepth={a.maxdepth}; maxbox={a.maxbox}; maxsec={a.maxsec}; "
                 f"refine=20 (the parent's default, box boxes only)"))
        print(f"# d={d}  T=[{tb.T_lo:.10f}, {tb.T_hi:.10f}]  tables built in "
              f"{tb.build_seconds:.1f}s")
        if a.mode == "tgates":
            okt = theta_gates(tb, m=4, nconf=a.nconf)
            okt5 = theta_gates(tb, m=5, nconf=max(6, a.nconf // 3))
            print(f"# THETA GATES d={d}: {'PASS' if (okt and okt5) else 'FAIL'}")
            if not (okt and okt5):
                print("# ABORT: a theta ruler missed.")
                sys.exit(3)
            continue
        if a.mode in ("deep", "plackett", "flat2"):
            okr, _ = sd2.run_rulers(d, tb, nfin=a.nfin, verbose=True)
            if not okr:
                print("# ABORT: a ruler missed (design sec 2.5: ABORT on a miss).")
                sys.exit(3)
        for (dd, m) in cells:
            if dd != d:
                continue
            for L in lmins:
                thA = sd2.theta_A(tb, m, L, dp)
                if a.mode == "probe":
                    probe_point_limit(tb, m, L, "cf", nrand=a.nrand)
                    probe_point_limit(tb, m, L, "cap", theta_A=thA, nrand=a.nrand)
                elif a.mode == "deep":
                    for rt in a.routes.split(","):
                        deep_row(tb, m, L, dp, rt, a.maxbox, a.maxdepth, a.maxsec)
                elif a.mode == "flat2":
                    for cs in [int(x) for x in a.circuits.split(",")]:
                        if cs > m - 1:
                            continue
                        t0 = time.time()
                        r = certify_flat2(tb, m, L, cs, maxbox=a.maxbox, maxdepth=a.maxdepth,
                                          maxsec=a.maxsec, ndiv=(a.ndiv or None))
                        print(sd2.fmt_row(tb, m, L, "flat", r, time.time() - t0, s=cs))
                        rh = [SQRT8] * m
                        print(f"# RULE 13 COST at r_hi = 2 sqrt 2 (the common-floor reduction, "
                              f"band sum): {circ_cost_percase(tb, m, rh, cs, ndiv=(a.ndiv or None)):+.6f}"
                              f" = {circ_cost_percase(tb, m, rh, cs, ndiv=(a.ndiv or None))/tb.T_lo:+.5f} T")
                elif a.mode == "pprobe":
                    probe_plackett(tb, m, L, theta_A=thA, nrand=a.nrand,
                                   theta_tol=a.theta_tol)
                elif a.mode == "plackett":
                    t0 = time.time()
                    r = certify_pointed_plackett(tb, m, L, theta_A=thA, maxbox=a.maxbox,
                                                 maxdepth=a.maxdepth, maxsec=a.maxsec,
                                                 theta_tol=a.theta_tol)
                    r["theta_A"] = thA
                    print(sd2.fmt_row(tb, m, L, "pointed", r, time.time() - t0))
    print("# done")


if __name__ == "__main__":
    main()
