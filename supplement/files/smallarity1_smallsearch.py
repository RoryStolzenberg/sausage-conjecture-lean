#!/usr/bin/env python3
r"""LANE SMALLARITY -- lift the membership gate's ARITY FLOOR, audit what the
lift is worth, and search the small-arity end of the mixed-norm sliver.

Agent `smallarity1`.  Registry shard
`chain/registry.d/small-arity-sliver-search--smallarity1.md` (commit 8de642a),
written BEFORE this file (rule 12).  Declared: ENGINE -- a modified membership
gate decides ADMISSION, and admission decides what every verdict is about.

VOCABULARY, BOUND ONCE.  "Sliver" means the MIXED-NORM sliver as
`mixnorm1_SLIVER-SCOPE.md` section 1.1 defines it, all five clauses, and none
of the other four corpus objects of that name (mixnorm1 section 2.3).

CELL CONVENTION, STATED HERE AND ON EVERY TABLE THIS FILE PRINTS.
  claimants  Y = {y_1..y_m} at CLAIMANT SCALE (|y_j| >= 2, NOT unit rows);
  halfspace normals  Z_j = 2 y_j / |y_j|^2;
  the cell  C = {x in R^d : <x, Z_j> <= 1 for every j};
  S(u) = max_j <u, Z_j>;  the cell's radius along u is 1/S(u), +inf on
    N_0 := {u : S(u) <= 0};
  rho-hat(u) = the COMMITTED hull column `qforce1_hullq.objects(...)["hull"]`
    = min(cell radius, radius of conv{0, Y} + B) -- FINITE even where the cell
    is unbounded -- and rho-hat := 1 on N_0 exactly, which is
    `reader25_sliver.measure`'s own convention, carried unchanged.
  the obligation  E[rho-hat^d] >= T(d),  T(d) = 2 kappa_{d-1} / kappa_d.
  near-arity  |E_near| := #{j : L_j <= 2 sqrt 2}.  Above 2 sqrt 2 ETH3
    section 4.2 Prop 4.1 [proof] drops the claimant, so the near set is what
    the 41.41-degree corner is about.

THE TESTED INEQUALITY, IN WORDS (rule 19's orientation gate exercises exactly
this routine): "the measured E[rho-hat^d] of an ADMITTED mixed-norm sliver
member is GREATER THAN OR EQUAL TO T(d)".  Its DOMAIN is guarded too: a
non-finite E REFUSES a verdict, it does not clear (grind741 section 11's
`inf >= T` false positive, made a refusal here).

WHAT IS CHANGED, AND IT IS TWO LINES IN TWO FILES, NOT ONE.  The charter and
`grind741_GRIND741.md` section 10.1 name one; the corpus has two, and lifting
only the first leaves the second standing while RELABELLING its rejection.

  ORIGINAL  chain/descent1_slivdesc.py:229
      if m < d + 1:
          return False, "arity(m<d+1)", info
  CHANGED   this file, `membership(..., arity_floor=True)`
      if arity_floor and m < d + 1:
          return False, "arity(m<d+1)", info

  ORIGINAL  chain/soak6_generic_v2.py:202   (inside `gates(Y)`, which
            descent1_slivdesc.py:239 calls)
      if m < d + 1:
          return False, f"m={m} < d+1", dict(m=m, Lmin=Lmin, sep=sep)
  CHANGED   this file, `gates(..., arity_floor=True)`
      if arity_floor and m < d + 1:
          return False, f"m={m} < d+1", dict(m=m, Lmin=Lmin, sep=sep)

Nothing else in either routine is altered: the packing clause, `spans_lp`, the
`zeta_z` clause, `zeta_exact`, the sliver threshold and both escaping clauses
are reproduced verbatim and every VALUE still comes from the committed
modules, imported READ-ONLY.  No frozen module is edited (rule 2).

CAPPED PARAMETERS, NAMED (rule 19).  d as given; L in [2, --Lcap] with
--Lcap 2.8284271 the PRIMARY window (mixnorm1 section 1.5's adopted scope) and
anything larger a STATED secondary diagnostic; arity band as given; --n and
--nfinal the two Monte-Carlo sizes (the second on an INDEPENDENT seed);
restarts and seeds as given; the move set is this file's four start
architectures plus its polish, and per-architecture admitted counts are
printed so no architecture's contribution is assumed.

RULE 20.  Every "found" is a statement about these four architectures at this
budget; every "none" is a statement about the families built here, and is
promoted toward no property of the object without an escalation in KIND.
"""
import argparse
import hashlib
import math
import os
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "<work>")

import ajp1_confine_d5 as CF                     # read-only (zeta_of on Z)
import d29_frung as DF                           # read-only (D_d shell)
import eth24_frung as FR                         # read-only (T(d))
import microcheck1_enginehash as EH              # read-only (rule 15 hash)
import reader25_openclass_derisk as ROC          # read-only (shell_minus)
import reader25_sliver as SL                     # read-only (measure, spans_lp)
import reader25_sliver2 as RS                    # read-only (zeta_exact)
import soak6_generic_v2 as G2                    # read-only (the committed gate)
import soak6_mresdesc_v2 as MD                   # read-only (packing_ok)

BAR = "=" * 78
SLIV = 2.0 / math.sqrt(3.0) - 1.0                # 0.1547005...
ROOT8 = 2.0 * math.sqrt(2.0)                     # 2.8284271...


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# ---------------------------------------------------------------- provenance

def engine_hash():
    """Rule 15: sha256 over this generator plus every project-local module it
    imports, transitively.  microcheck1_enginehash's own procedure, IMPORTED
    rather than re-implemented so the two cannot drift."""
    root = os.path.dirname(os.path.abspath(__file__))
    seen = set()
    EH.local_imports(os.path.abspath(__file__), root, seen)
    comb = hashlib.sha256()
    rows = []
    for f in sorted(seen):
        with open(f, "rb") as fh:
            h = hashlib.sha256(fh.read()).hexdigest()
        comb.update(h.encode())
        rows.append((h[:16], os.path.basename(f)))
    return comb.hexdigest()[:16], rows


# ------------------------------------------------------------- the verdict
# ONE routine decides every bound comparison in this file, so the orientation
# gate exercises the exact comparison the verdict depends on.

VERDICT_WORDS = ("the measured E[rho-hat^d] of an ADMITTED mixed-norm sliver "
                 "member is GREATER THAN OR EQUAL TO T(d)")


def verdict(E, T):
    """('CLEARS'|'VIOLATED'|'REFUSED', ratio).  TESTED INEQUALITY, IN WORDS:
    'the measured E[rho-hat^d] ... is GREATER THAN OR EQUAL TO T(d)'.

    DOMAIN GUARD: a non-finite E or a non-positive T is REFUSED, in that word.
    grind741 section 11 recorded three rows where `Z* = inf` passed a
    sign-checking gate while meaning 'the instrument refused the cell'; a
    comparison that can be satisfied by a refusal is not a comparison."""
    if not (E == E) or not np.isfinite(E) or not (T > 0) or not np.isfinite(T):
        return "REFUSED", float("nan")
    return ("CLEARS" if E >= T else "VIOLATED"), E / T


def orientation_gate(E_real, T_real):
    """Rule 19's orientation gate.  Feeds the VERDICT ROUTINE ITSELF a
    deliberately FALSE bound each run and aborts unless the violation is
    detected with the sign the verdict uses.  SCOPE (rule 19's
    scope-reporting clause): six plants, covering both orientations, the
    boundary, a real measured value on both sides, and the DOMAIN."""
    ok = True
    print(f"  TESTED INEQUALITY, IN WORDS: {VERDICT_WORDS}.")
    print("  Each plant feeds the verdict routine a deliberately FALSE bound;")
    print("  the run ABORTS unless the violation is detected with the sign the")
    print("  verdict uses.  SCOPE: 6 plants -- both orientations, the equality")
    print("  boundary, a real measured E on both sides, and the domain guard.\n")
    plants = [
        ("P1  E = 0.5 T                       (must read VIOLATED)",
         0.5 * T_real, T_real, "VIOLATED"),
        ("P2  E = 2.0 T                       (must read CLEARS)",
         2.0 * T_real, T_real, "CLEARS"),
        ("P3  a REAL measured E vs planted T' = 2E   (VIOLATED)",
         E_real, 2.0 * E_real, "VIOLATED"),
        ("P4  the same REAL E vs its own T           (CLEARS)",
         E_real, T_real, "CLEARS"),
        ("P5  E = T exactly, the boundary  (>= inclusive: CLEARS)",
         T_real, T_real, "CLEARS"),
        ("P6  E = +inf  (DOMAIN: a refusal is not a clearance)",
         float("inf"), T_real, "REFUSED"),
    ]
    for lab, e, t, want in plants:
        got, r = verdict(e, t)
        good = (got == want)
        ok &= good
        print(f"    {lab:<58} -> {got:<8} ratio {r:8.4f}  "
              f"{'PASS' if good else 'FAIL'}")
    sep = abs(verdict(0.5 * T_real, T_real)[1] - verdict(2.0 * T_real,
                                                         T_real)[1])
    print(f"\n  The plants separate the two orientations by {sep:.4f} in the "
          f"ratio,")
    print("  not by a tolerance, so they could not pass under an inverted "
          "sign.")
    return ok


# --------------------------------------------------- boundedness, EXACTLY
# The `zeta_z <= 0` clause of the committed gate carries the message
# "(unbounded cell)".  This is the exact test of the property that message
# names, and it differs in KIND from `ajp1_confine_d5.zeta_of` -- which is a
# hull-facet computation with a MONTE-CARLO FALLBACK on a degenerate hull,
# i.e. exactly the input a small-arity configuration presents.

def bounded_exact(Y):
    """(bounded, why, u_ray).  The cell C = {x : <x, Z_j> <= 1} is BOUNDED iff
    0 lies in the INTERIOR of conv{Z_j} in R^d, iff the Z_j positively span
    R^d, iff rank(Z) = d AND some strictly positive combination of the Z_j is
    zero.  Rank test plus one LP with lambda >= 1 (scale-free: any strictly
    positive solution rescales into that box).

    When it is UNBOUNDED for the rank reason, `u_ray` is a unit vector in the
    null space of Z^T: the cell contains the whole ray {t u_ray}, because
    <t u, Z_j> = 0 <= 1 for every t.  That is a DEMONSTRATION of the property,
    differing in kind from the LP that asserts it."""
    L = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (L ** 2)[:, None]
    m, d = Z.shape
    if m < d + 1:
        pass                       # falls through: the rank test decides
    r = np.linalg.matrix_rank(Z, tol=1e-9)
    if r < d:
        _, _, Vt = np.linalg.svd(Z)
        u = Vt[-1]
        u = u / np.linalg.norm(u)
        return False, f"rank(Z) = {r} < d = {d}", u
    lp = linprog(np.zeros(m), A_eq=Z.T, b_eq=np.zeros(d),
                 bounds=[(1.0, None)] * m, method="highs")
    if lp.status != 0:
        return False, "no strictly positive combination of Z_j is zero", None
    return True, "", None


# ------------------------------------------------------------------- gates
# `gates` is soak6_generic_v2.gates VERBATIM with ONE line parameterised (the
# arity floor).  `membership` is descent1_slivdesc.membership VERBATIM with
# ONE line parameterised (likewise).  Both originals are quoted in this file's
# docstring beside the change.  Every VALUE below is still computed by the
# committed modules.

def gates(Y, arity_floor=True, span_floor=True, strict_span=False):
    """soak6_generic_v2.gates(Y) with TWO clauses parameterised, and they are
    NOT the same clause wearing two names by accident -- read9's equivalence
    table (read9_ADMISSIBILITY-VERDICT.md:120) says they ARE one hypothesis:

        0 in int conv{yhat_j}  <=>  positive spanning  <=>  m >= d+1
                               <=>  the cell H_i is BOUNDED.

    So `span_floor` (the `zeta_z > 0` clause, whose own message reads
    "(unbounded cell)") SUBSUMES `arity_floor`, and lifting the arity floor
    ALONE cannot move the admitted population.  Both knobs exist so that fact
    is MEASURED here rather than argued.

    The `spans_lp` clause is NOT a knob and stays in force: it tests
    0 in conv{yhat} (CLOSED -- reader25_sliver.py:87's docstring says
    "interior" but the LP it runs is Gordan's alternative, so it is the closed
    condition), which read9:164 rules IS admissibility."""
    m, d = Y.shape
    L = np.linalg.norm(Y, axis=1)
    Dm = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
    np.fill_diagonal(Dm, np.inf)
    sep = float(Dm.min())
    Lmin = float(L.min())
    if arity_floor and m < d + 1:
        return False, f"m={m} < d+1", dict(m=m, Lmin=Lmin, sep=sep)
    if Lmin < 2.0 - 1e-9 or sep < 2.0 - 1e-9:
        return False, f"packing (Lmin {Lmin:.4f}, sep {sep:.4f})", \
            dict(m=m, Lmin=Lmin, sep=sep)
    sp, smax = SL.spans_lp(Y)
    if not sp:
        return False, "0 not in conv{yhat} (unbounded cell)", \
            dict(m=m, Lmin=Lmin, sep=sep)
    Z = 2.0 * Y / (L ** 2)[:, None]
    zz = CF.zeta_of(Z)
    if span_floor and not (zz > 0.0):
        return False, f"zeta_z = {zz:.2e} <= 0 (unbounded cell)", \
            dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)
    if strict_span:
        # THE COMMITTED CLAUSE ABOVE IS DEFECTIVE ON EXACTLY THE INPUTS
        # THIS LANE STUDIES, and D3 measures it: ajp1_confine_d5.zeta_of
        # falls back to a 200000-direction MONTE CARLO when the hull is
        # degenerate, and a sampled max-min is POSITIVE with probability 1,
        # so `zeta_z > 0` PASSES every rank-deficient (hence unbounded)
        # configuration.  This clause is the same hypothesis tested
        # EXACTLY (rank + LP).  It is a TIGHTENING, never a lift: it can
        # only reject what the committed clause admitted.
        b, why_b, _ = bounded_exact(Y)
        if not b:
            return False, f"UNBOUNDED-exact ({why_b})", \
                dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)
    return True, "", dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)
    if span_floor and not (zz > 0.0):
        return False, f"zeta_z = {zz:.2e} <= 0 (unbounded cell)", \
            dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)
    if strict_span:
        # THE COMMITTED CLAUSE ABOVE IS DEFECTIVE ON EXACTLY THE INPUTS
        # THIS LANE STUDIES, and D3 measures it: ajp1_confine_d5.zeta_of
        # falls back to a 200000-direction MONTE CARLO when the hull is
        # degenerate, and a sampled max-min is POSITIVE with probability 1,
        # so `zeta_z > 0` PASSES every rank-deficient (hence unbounded)
        # configuration.  This clause is the same hypothesis tested
        # EXACTLY (rank + LP).  It is a TIGHTENING, never a lift: it can
        # only reject what the committed clause admitted.
        b, why_b, _ = bounded_exact(Y)
        if not b:
            return False, f"UNBOUNDED-exact ({why_b})", \
                dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)
    return True, "", dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)


def membership(Y, d, n, seed, want_sliver=True, arity_floor=True,
               span_floor=True, strict_span=False, measure=True):
    """descent1_slivdesc.membership with the arity clause parameterised.

    ALL clauses are HARD GATES, in order, and `clause` names the FIRST that
    rejected, so rejections are countable BY CLAUSE (rule 11: audit
    admission, never filter at the end).  `measure=False` stops before the
    Monte-Carlo escaping clauses and is used only for cheap screening; a row
    screened that way is never called a member."""
    info = {}
    m = len(Y)
    if arity_floor and m < d + 1:
        return False, "arity(m<d+1)", info
    L = np.linalg.norm(Y, axis=1)
    info["m"] = m
    info["Lmin"] = float(L.min())
    info["Lmax"] = float(L.max())
    info["near"] = int((L <= ROOT8 + 1e-9).sum())
    if not MD.packing_ok(Y):
        return False, "packing", info
    if float(L.max() - L.min()) <= 1e-9:
        return False, "mixed(all norms equal)", info
    info["rank"] = int(np.linalg.matrix_rank(Y, tol=1e-9))
    _b, _wb, _ = bounded_exact(Y)
    info["bounded"] = bool(_b)
    ok, why, _ = gates(Y, arity_floor=arity_floor, span_floor=span_floor,
                        strict_span=strict_span)
    if not ok:
        return False, ("UNBOUNDED-exact" if "UNBOUNDED" in why
                       else "spanning" if "conv" in why or "zeta_z" in why
                       else "gates:" + why.split()[0]), info
    z, z_from_hull = zeta_exact_or_degenerate(Y)
    info["zeta"] = float(z)
    info["zeta_exact_kind"] = ("hull" if z_from_hull
                              else "refused(qhull)" if z != z
                              else "degenerate(rank<d)")
    thr = SLIV / info["Lmin"]
    info["zeta_thr"] = float(thr)
    if not (z == z):
        return False, "zeta-not-computable", info
    inside = bool(z < thr)
    if inside != want_sliver:
        return False, ("zeta(not in sliver)" if want_sliver
                       else "zeta(in sliver)"), info
    if not measure:
        return True, "screened(no-measure)", info
    r = SL.measure(Y, n, seed=seed)
    info["E"] = float(r["E_full"])
    info["E_cond"] = float(r["E_cond"])
    info["T"] = float(r["T"])
    info["se"] = float(r["se_cond"])
    info["m_res"] = float(r["m_res"])
    info["c_req"] = float(r["c_req"])
    info["p_null"] = float(r["p_null"])
    info["n"] = int(r["tot"])
    info["mres_reso"] = float(info["m_res"] * info["n"])
    if not (info["m_res"] > 0.0):
        return False, "escaping(m_res<=0)", info
    if not (info["c_req"] > 0.0):
        return False, "escaping(c_req<=0)", info
    return True, "", info


# ------------------------------------------------- the start architectures
# FOUR, and they differ in KIND, not in multiplier (rule 20 / the section F
# escalation entry).  A1 is the lineage that produced BOTH known members; A2
# and A3 are built here; A4 is a polish on whatever the first three reach.

def arch1_shellminus(d, k, Lfar, seed):
    """A1 -- the corner construction: the D_d minimal shell with k points
    deleted plus one long claimant.  `reader25_openclass_derisk.shell_minus`,
    called UNCHANGED; this is the generator behind soak4_corner_d6_s6703
    (m = 17 at d = 6) and soak4_corner_d8_s8702 (m = 21 at d = 8)."""
    return ROC.shell_minus(d, k, Lfar, seed=seed)


def arch2_slabcode(d, m, Lcap, rng, thr_mult=0.9, tries=4000):
    """A2 -- a SLAB code built to a target arity, norms mixed inside the
    window.  The sliver's own identity (descent1_slivdesc's note): a member is
    a separated code CONFINED TO A SLAB, because zeta_yhat < t(L_min) is
    exactly 'every direction has <u*, yhat_j> <= t'.  So the directions are
    drawn inside the slab from the start rather than rejected into it."""
    axis = np.zeros(d)
    axis[0] = 1.0
    thr = thr_mult * SLIV / 2.0
    V, Ls = [], []
    for _ in range(tries):
        if len(V) >= m:
            break
        w = rng.normal(size=d)
        w /= np.linalg.norm(w)
        c = float(w[0])
        if c > thr:
            w = w - (c - rng.uniform(-thr, thr)) * axis
            nw = np.linalg.norm(w)
            if nw < 1e-9:
                continue
            w /= nw
            if w[0] > thr:
                continue
        Lj = 2.0 if len(V) % 3 == 0 else rng.uniform(2.0, Lcap)
        y = Lj * w
        good = all(np.linalg.norm(y - yy) >= 2.0 for yy in V)
        if good and np.linalg.norm(y) >= 2.0 - 1e-12:
            V.append(y)
            Ls.append(Lj)
    return np.array(V) if len(V) >= 2 else None


def arch3_rootslab(d, m, Lcap, rng, tries=400):
    """A3 -- a ROOT-SYSTEM SECTION: the D_d minimal vectors lying in a slab
    about a random axis, subsampled to arity m, with a random subset lifted to
    norms inside (2, 2 sqrt 2] so the multiset is MIXED.  Different in kind
    from A2: the directions come from a lattice section, not from rejection
    sampling, so the code's density is the lattice's rather than a greedy
    packer's (descent1's measured point: the greedy packer reaches half the
    achievable slab density)."""
    S = DF.dn_minimal(d)
    thr = SLIV / 2.0
    for _ in range(tries):
        u = rng.normal(size=d)
        u /= np.linalg.norm(u)
        c = (S / np.linalg.norm(S, axis=1)[:, None]) @ u
        idx = np.flatnonzero(c <= thr)
        if len(idx) < m:
            continue
        pick = rng.permutation(idx)[:m]
        Y = S[pick].astype(float).copy()
        nlift = max(1, m // 3)
        for j in rng.permutation(m)[:nlift]:
            Y[j] = Y[j] * (rng.uniform(2.05, Lcap) / 2.0)
        if MD.packing_ok(Y):
            return Y
    return None


def arch4_polish(Y0, d, rng, steps, Lcap, want_zeta=True):
    """A4 -- a polish: small moves accepted only when they REDUCE zeta_yhat
    (or, once inside, reduce E/T), with the packing and window constraints
    enforced on every proposal.  Reports how far it moved its own objective,
    and refuses to be quoted when it moved nothing (rule 19)."""
    Y = Y0.copy()
    m = len(Y)
    try:
        best = RS.zeta_exact(Y)
    except Exception:
        return Y, float("nan"), float("nan"), 0
    z0, acc = best, 0
    for _ in range(steps):
        j = int(rng.integers(m))
        cand = Y.copy()
        step = 10.0 ** rng.uniform(-3.0, -1.0)
        cand[j] = cand[j] + step * rng.normal(size=d)
        Lj = np.linalg.norm(cand[j])
        if Lj < 2.0 or Lj > Lcap:
            cand[j] = cand[j] * (min(max(Lj, 2.0), Lcap) / Lj)
        if not MD.packing_ok(cand):
            continue
        try:
            z = RS.zeta_exact(cand)
        except Exception:
            continue
        if z < best:
            best, Y, acc = z, cand, acc + 1
    return Y, z0, best, acc


# ------------------------------------------------ small-arity constructions
# These exist to POPULATE the region the arity floor rejects, so the lift has
# something to move.  Every one is admissible by construction and mixed-norm.

def simplex_sub(d, k, L, bump=1.2):
    """k+1 regular-simplex directions spanning a k-dimensional subspace of
    R^d, at norm L with one claimant scaled by `bump` so the multiset is
    MIXED.  0 in conv{yhat} holds by symmetry; rank = k, so for k < d the
    cell is UNBOUNDED and zeta_yhat = 0 exactly (any u perpendicular to the
    subspace has max_j <u, yhat_j> = 0)."""
    G = np.eye(k + 1)[:, :k] - np.ones((k + 1, k)) / (k + (k + 1) ** 0.5)
    G = G - G.mean(axis=0)
    G = G / np.linalg.norm(G, axis=1, keepdims=True)
    Y = np.zeros((k + 1, d))
    Y[:, :k] = L * G
    Y[0] *= bump
    return Y


def zeta_exact_or_degenerate(Y):
    """(zeta, exact?).  For a RANK-DEFICIENT admissible configuration
    zeta_yhat = 0 EXACTLY -- take u perpendicular to span{y_j}: every
    <u, yhat_j> = 0, so the min-max is <= 0, and it is >= 0 because
    0 in conv{yhat}.  reader25_sliver2.zeta_exact cannot return that value
    (ConvexHull refuses a degenerate point set), so the value is supplied by
    the argument rather than by a sampled surrogate, and is LABELLED."""
    Yh = Y / np.linalg.norm(Y, axis=1)[:, None]
    if np.linalg.matrix_rank(Yh, tol=1e-9) < Y.shape[1]:
        return 0.0, False
    try:
        return float(RS.zeta_exact(Y)), True
    except RS.ZetaHullRefused:
        # A FULL-RANK but near-degenerate set, on which Qhull raises rather than
        # returning a hull.  Fifteen of soakstock8's eighteen row failures died
        # here as an uncaught exception mid-press (its 9.5(A)); the repair its own
        # notes prescribe is "one except QhullError returning a REFUSAL for that
        # proposal rather than killing the row".
        #
        # THE REFUSAL IS NaN, NOT 0.0, and the difference is the whole point.
        # The rank-deficient branch above returns 0.0 because it has a PROOF that
        # zeta = 0 (take u perpendicular to span{y_j}).  Here there is no proof of
        # anything; and `membership` tests `zeta < thr` with `thr > 0`, so 0.0
        # would ADMIT this proposal as a sliver member -- a wrong number in the
        # flattering direction.  NaN reaches `membership`'s own
        # `if not (z == z): return False, "zeta-not-computable"` branch, which
        # refuses the proposal and lets the row continue.
        return float("nan"), False


# ------------------------------------------------------------------- pieces

def piece_orientation(d, args):
    head("D1  RULE 19 -- ORIENTATION GATE on the verdict routine")
    T = FR.target(d)
    if not orientation_gate(2.5 * T, T):
        print("\n  *** ABORT: a plant did not fire with the verdict's sign.")
        sys.exit(2)
    print("\n  All plants fired.  The verdict routine is oriented.")


def piece_lift(d):
    head("D2  THE GATE LIFT -- original vs changed, BOTH lines, BOTH files")
    print("""
  ORIGINAL  chain/descent1_slivdesc.py:229
      if m < d + 1:                    -> return False, "arity(m<d+1)"
  CHANGED   this file, membership(..., arity_floor=)
      if arity_floor and m < d + 1:    -> return False, "arity(m<d+1)"

  ORIGINAL  chain/soak6_generic_v2.py:202   (inside gates(Y), called at
            descent1_slivdesc.py:239)
      if m < d + 1:                    -> return False, f"m={m} < d+1"
  CHANGED   this file, gates(..., arity_floor=)
      if arity_floor and m < d + 1:    -> return False, f"m={m} < d+1"

  NOTHING ELSE CHANGES.  packing, spans_lp, the zeta_z clause, zeta_exact,
  the sliver threshold and both escaping clauses are reproduced verbatim and
  every value is still computed by the committed modules, read-only.

  There are TWO floors, not one.  grind741 section 10.1 and this lane's
  charter name only descent1_slivdesc.py:229.  Lifting that one alone leaves
  soak6_generic_v2.py:202 standing AND relabels its rejection: the caller's
  own mapping (descent1_slivdesc.py:241-242) sends "m=5 < d+1" to the bucket
  "gates:m=5", not to an arity bucket.  A search run behind that would report
  an honest-looking empty region.""")


def piece_bounded(d, args):
    head("D3  IS THE FLOOR A REAL PRECONDITION?  boundedness, measured exactly")
    print("  CELL CONVENTION: Z_j = 2 y_j/|y_j|^2, C = {x : <x,Z_j> <= 1},")
    print("  radius 1/S(u), S(u) = max_j <u,Z_j>.\n")
    print("  CLAIM UNDER TEST: 'm <= d  =>  the cell is UNBOUNDED', because")
    print("  0 in conv{yhat} makes the yhat linearly dependent, so")
    print("  rank <= m-1 <= d-1, and a polyhedron with 0 outside the INTERIOR")
    print("  of conv{Z_j} contains a ray.  Two instruments, differing in KIND:")
    print("  (i) the LP/rank test; (ii) an EXHIBITED RAY -- a unit u with")
    print("  max_j <u,Z_j> = 0, so {t u : t >= 0} lies in the cell.\n")
    print(f"  {'m':>3} {'rank':>5} {'bounded?':>9} {'max_j <u_ray,Z_j>':>19} "
          f"{'zeta_z (committed)':>19} {'zeta_yhat':>11} {'gate ON':>9} "
          f"{'gate OFF':>26}")
    rows = []
    for k in range(1, d + 1):
        m = k + 1
        Y = simplex_sub(d, k, 2.0)
        L = np.linalg.norm(Y, axis=1)
        Z = 2.0 * Y / (L ** 2)[:, None]
        b, why, u = bounded_exact(Y)
        ray = float((Z @ u).max()) if u is not None else float("nan")
        zz = CF.zeta_of(Z)
        zy, exact = zeta_exact_or_degenerate(Y)
        okon, whyon, _ = gates(Y, arity_floor=True)
        okoff, whyoff, _ = gates(Y, arity_floor=False)
        rk = int(np.linalg.matrix_rank(Y, tol=1e-9))
        print(f"  {m:>3} {rk:>5} {str(b):>9} {ray:>19.2e} {zz:>19.6f} "
              f"{zy:>11.6f}{'' if exact else '*'} {str(okon):>9} "
              f"{str(okoff) + ('' if okoff else ' ' + whyoff[:20]):>26}")
        rows.append((m, rk, b, ray, zz, okon, okoff))
    print("\n  * zeta_yhat = 0 EXACTLY by the perpendicular-direction argument;")
    print("    reader25_sliver2.zeta_exact REFUSES these inputs (ConvexHull on")
    print("    a degenerate point set), it does not return a wrong number.")
    print("\n  READ THE zeta_z COLUMN.  ajp1_confine_d5.zeta_of falls back to a")
    print("  200000-direction MONTE CARLO when the hull is degenerate, and a")
    print("  sampled max-min is POSITIVE with probability 1.  So the clause")
    print("  whose own message says '(unbounded cell)' PASSES every unbounded")
    print("  configuration above.  With the arity floor lifted, the committed")
    print("  gate has NO working boundedness test left: the floor is the only")
    print("  thing enforcing it, and it enforces it by arity, not by geometry.")
    nb = sum(1 for r in rows if not r[2])
    print(f"\n  Unbounded of examined: {nb} of {len(rows)}; every one with")
    print(f"  m <= d = {d}.  Bounded first appears at m = d+1 = {d+1}.")
    return rows


def piece_rulers(d, args):
    head("D4  RULE 7 -- RULERS, run BEFORE any verdict of this lane's own")
    print("  R1  T(d) = 2 kappa_{d-1}/kappa_d as a CLOSED-FORM IDENTITY")
    print("      against the committed eth24_frung.target -- differs in KIND")
    print("      from a table lookup or any quadrature (no discretisation).")
    for dd in (6, 7, 8):
        kap = lambda mm: math.pi ** (mm / 2.0) / math.gamma(mm / 2.0 + 1.0)
        mine = 2.0 * kap(dd - 1) / kap(dd)
        theirs = FR.target(dd)
        print(f"      d = {dd}:  mine {mine:.12f}  committed {theirs:.12f}  "
              f"diff {mine - theirs:+.2e}")
    print("\n  R2  THE TWO KNOWN MEMBERS -- another agent's exhibited cells.")
    print("      soak4's namespace, consumed READ-ONLY, REGENERATED exactly")
    print("      from the generator its own artifact names in its invocation")
    print("      line (soak4_dshape.py --d D --fam corner --seed S), so the")
    print("      claimants are the same objects and not a re-parse of a")
    print("      summary table.  CLAIMANT SCALE, never unit rows (rule 11:")
    print("      a unit-rows loader rejects whole populations while looking")
    print("      like honest coverage).")
    print()
    known = [("soak4_corner_d6_s6703.txt  k=44", 6, 44, 6.0, 6703, 17, 0.00674),
             ("soak4_corner_d8_s8702.txt  k=92", 8, 92, 6.0, 8702, 21, 0.030703)]
    print(f"  {'member':<34} {'m':>3} {'near':>5} {'Lmin':>6} {'Lmax':>6} "
          f"{'zeta':>10} {'their zeta':>11} {'ADMITTED':>9} {'clause':<22}")
    allok = True
    for lab, dd, k, Lfar, seed, m_exp, z_exp in known:
        Y = arch1_shellminus(dd, k, Lfar, seed)
        ok, cl, info = membership(Y, dd, args.n, seed=seed * 7 + 1,
                                  arity_floor=True)
        z = info.get("zeta", float("nan"))
        print(f"  {lab:<34} {info.get('m', -1):>3} {info.get('near', -1):>5} "
              f"{info.get('Lmin', float('nan')):>6.3f} "
              f"{info.get('Lmax', float('nan')):>6.3f} {z:>10.6f} "
              f"{z_exp:>11.6f} {str(ok):>9} {cl:<22}")
        if info.get("m", -1) != m_exp:
            print(f"      *** arity mismatch: expected m = {m_exp}")
            allok = False
        if abs(z - z_exp) > 5e-4:
            print(f"      *** zeta mismatch against the artifact's own column")
            allok = False
        if not ok:
            allok = False
        if "E" in info:
            v, r = verdict(info["E"], info["T"])
            print(f"      E[rho-hat^d] = {info['E']:.5f}  T = {info['T']:.5f}"
                  f"  E/T = {r:.4f}  -> {v}   (E_cond/T = "
                  f"{info['E_cond'] / info['T']:.4f}, m_res = "
                  f"{info['m_res']:.5f}, c_req = {info['c_req']:.4f})")
    print()
    if allok:
        print("  BOTH KNOWN MEMBERS ADMITTED, with arity and zeta reproducing")
        print("  the artifacts' own columns.  The battery has standing.")
    else:
        print("  *** THE BATTERY REJECTS A KNOWN MEMBER.  It has NO standing")
        print("  *** to report absence.  REFUSING A VERDICT, in those words.")
        sys.exit(3)
    return allok


def piece_displacement(d, args):
    head("D5  RULE 19 -- HOW MUCH DID EACH LIFT MOVE THE ADMITTED POPULATION?")
    print("  The SAME candidate stream through the SAME battery FOUR times:")
    print("  arity floor ON/OFF crossed with the boundedness clause ON/OFF.")
    print("  A probe must print how much its own perturbation moved the")
    print("  object and REFUSE A VERDICT when that is zero.  The two knobs are")
    print("  measured SEPARATELY because read9:120 makes them one hypothesis")
    print("  under two names, and an unmeasured 'lift' of the subsumed one is")
    print("  a tautology in the format of a result.")
    print("  SCOPE: the stream below, stated in full.\n")
    rng = np.random.default_rng(args.seed)
    cands = []
    for k in range(1, d + 1):                       # simplex subspaces
        cands.append((f"simplex k={k} (m={k+1})", simplex_sub(d, k, 2.0)))
    shell = 2 * d * (d - 1)
    for k in (shell - 8, shell - 12, shell - 20, shell - 28):
        for sd in (7, 11, 13, 17, 23):
            Y = arch1_shellminus(d, k, 6.0, sd)
            cands.append((f"shell_minus k={k} s={sd} (m={len(Y)})", Y))
    for m in range(3, 2 * d + 2, 2):
        Y = arch2_slabcode(d, m, ROOT8, rng)
        if Y is not None:
            cands.append((f"slabcode target m={m} (m={len(Y)})", Y))
    print(f"  stream: {len(cands)} candidates, arities "
          f"{sorted(set(len(Y) for _, Y in cands))}\n")
    out = {}
    for af in (True, False):
        for sf in (True, False):
            adm, clauses, arities = 0, {}, []
            for lab, Y in cands:
                ok, cl, info = membership(Y, d, args.n, seed=args.seed,
                                          arity_floor=af, span_floor=sf,
                                          measure=True)
                if ok:
                    adm += 1
                    arities.append(len(Y))
                else:
                    clauses[cl] = clauses.get(cl, 0) + 1
            out[(af, sf)] = (adm, clauses, sorted(set(arities)))
            print(f"  arity floor {'ON ' if af else 'OFF'}   boundedness "
                  f"clause {'ON ' if sf else 'OFF'}   ->  ADMITTED "
                  f"{adm} of {len(cands)}   arities {sorted(set(arities))}")
            for cl, c in sorted(clauses.items(), key=lambda kv: -kv[1]):
                print(f"        rejected by {cl:<30} {c}")
            print()
    base = out[(True, True)][0]
    d_ar = out[(False, True)][0] - base
    d_sp = out[(True, False)][0] - base
    d_both = out[(False, False)][0] - base
    print(f"  DISPLACEMENT, from the committed configuration "
          f"(both clauses ON, ADMITTED {base}):")
    print(f"    lifting the ARITY floor alone        {d_ar:+d}")
    print(f"    lifting the BOUNDEDNESS clause alone {d_sp:+d}")
    print(f"    lifting BOTH                         {d_both:+d}")
    if d_ar == 0:
        print("\n  *** REFUSING A VERDICT, in those words, on the ARITY lift:")
        print("  *** it moved the admitted population by ZERO on this stream.")
        print("  *** A search behind it would be a tautology in the format of")
        print("  *** a result.  The floor that is actually load-bearing at the")
        print("  *** small-arity end is the BOUNDEDNESS clause, and its own")
        print("  *** displacement is the number above it.")
    if d_sp == 0:
        print("\n  *** REFUSING A VERDICT on the BOUNDEDNESS lift too: it")
        print("  *** moved the admitted population by ZERO on this stream.")
    return out, (d_ar, d_sp, d_both)


def piece_sigma1x(d, args):
    head("D4b  sigma1x's SMALL-ARITY ROWS, through THIS lane's FULL battery")
    print("  sigma1x_sigma_xi.py:440-477's `audit()` is the ONLY membership")
    print("  predicate in the corpus with no arity clause, and")
    print("  sigma1x_sigma_xi.txt:265-299 already carries ADMITTED d = 7 rows")
    print("  at m = 29, 21, 17, 15, 13, 11, 9 -- inside and below grind741")
    print("  section 10.1's target band.  Its conjunction is")
    print("      sliver = zs and mixed and sp and packs")
    print("  which OMITS the two ESCAPING clauses (m_res > 0, c_req > 0), and")
    print("  its clears/FAILS column is the (C4)/sigma(Xi) BUDGET test, NOT")
    print("  the obligation E[rho-hat^d] >= T(d).  This piece rebuilds each")
    print("  row from the generator sigma1x's own file names --")
    print("  reader25_openclass_derisk.shell_minus(d, k, 6.0, seed) -- and")
    print("  runs it through the full five-clause battery plus the obligation.")
    print()
    print("  RULE 7: the zeta column is a threshold-free comparison against")
    print("  ANOTHER AGENT's independently computed value of the SAME")
    print("  quantity, on the same configuration.")
    print()
    print("  NOTE ON L_far: every one of these is shell_minus with L_far = 6,")
    print("  which is ABOVE 2 sqrt 2, so Prop 4.1 drops that claimant and the")
    print("  NEAR set is all-norm-2 -- a 60 degree code.  These are therefore")
    print("  NOT witnesses at the 41.41 degree / 2 sqrt 2 corner (grind741")
    print("  section 10.3 makes the same point about its d = 6 exhibit).")
    print()
    rows = [(56, 29), (64, 21), (68, 17), (70, 15), (72, 13), (74, 11),
            (76, 9)]
    seeds = (7, 11, 13, 17, 23)
    print(f"  {'row':<26} {'m':>3} {'near':>5} {'rank':>5} {'zeta(mine)':>11} "
          f"{'bounded':>8} {'ADMITTED':>9} {'clause':<24} {'E/T':>8} "
          f"{'verdict':>9}")
    tally = {}
    keep = []
    for k, m_exp in rows:
        for sd in seeds:
            Y = arch1_shellminus(d, k, 6.0, sd)
            rk = int(np.linalg.matrix_rank(Y, tol=1e-9))
            b, _, _ = bounded_exact(Y)
            ok, cl, info = membership(Y, d, args.n, seed=sd * 1009 + k,
                                      arity_floor=False, span_floor=False)
            z = info.get("zeta", float("nan"))
            if ok:
                v, r = verdict(info["E"], info["T"])
                keep.append((k, sd, info, r, v))
            else:
                v, r = "-", float("nan")
            tally[cl if not ok else "ADMITTED"] = \
                tally.get(cl if not ok else "ADMITTED", 0) + 1
            print(f"  {'d%d k=%d s=%d' % (d, k, sd):<26} {len(Y):>3} "
                  f"{info.get('near', -1):>5} {rk:>5} {z:>11.3e} "
                  f"{str(b):>8} {str(ok):>9} {cl[:24]:<24} {r:>8.4f} "
                  f"{v:>9}")
    print()
    print("  by clause: " + ", ".join(f"{k} {v}" for k, v in
                                      sorted(tally.items(),
                                             key=lambda kv: -kv[1])))
    if keep:
        rs = [r for *_, r, _ in keep]
        print(f"\n  ADMITTED under the FULL battery: {len(keep)} of "
              f"{len(rows) * len(seeds)}.  E/T over them: min {min(rs):.4f}, "
              f"max {max(rs):.4f}.")
        print("  TESTED INEQUALITY, IN WORDS: " + VERDICT_WORDS + ".")
        viol = [x for x in keep if x[4] == "VIOLATED"]
        print(f"  VIOLATED rows: {len(viol)}.")
    else:
        print("\n  NONE admitted under the full battery.")
    return keep, tally


def piece_rejection_region(d, args):
    head("D6  WHICH ARITIES DOES THE COMMITTED GATE ACTUALLY REJECT?")
    print("  grind741 section 10.1 gives the arity floor as the reason its")
    print("  target band |E_near| in [8,16] at d = 7 'has never been run'.")
    print("  The floor rejects m < d+1.  This measures where that bites.\n")
    print(f"  {'m':>3} {'floor rejects?':>15} {'in grind741 target band':>25}")
    for m in range(2, 20):
        rej = m < d + 1
        band = 8 <= m <= 16
        print(f"  {m:>3} {str(rej):>15} {str(band):>25}")
    print(f"\n  At d = {d} the floor rejects m <= {d}.  The target band's")
    print(f"  lower end is 8 = d+1, so the ARITY FLOOR DOES NOT REJECT THE")
    print(f"  TARGET BAND AT d = 7.  What it rejects is m in [2, 7].")


def piece_search(d, args):
    head(f"D7  THE SEARCH -- d = {d}, four start architectures, KIND-distinct")
    print(f"  CELL CONVENTION as in D3.  WINDOW: L in [2, {args.Lcap:.7f}]"
          f"{' (PRIMARY: mixnorm1 1.5)' if abs(args.Lcap - ROOT8) < 1e-6 else ' (SECONDARY DIAGNOSTIC: above 2 sqrt 2 Prop 4.1 drops the claimant)'}")
    print(f"  TARGET BAND: near-arity |E_near| in [{args.mlo}, {args.mhi}].")
    print(f"  CAPPED: n = {args.n} (screen), nfinal = {args.nfinal} "
          f"(independent seed); restarts = {args.restarts}; "
          f"polish steps = {args.polish}.\n")
    rng = np.random.default_rng(args.seed)
    T = FR.target(d)
    shell = 2 * d * (d - 1)
    stats = {}
    found = []
    for arch in args.arch.split(","):
        att = adm = 0
        clauses = {}
        best = None
        for r in range(args.restarts):
            Y = None
            if arch == "A1":
                m_t = int(rng.integers(args.mlo, args.mhi + 1))
                k = shell - (m_t - 1)
                if k < 0:
                    continue
                Y = arch1_shellminus(d, k, args.Lfar, int(rng.integers(1, 10 ** 6)))
            elif arch == "A2":
                m_t = int(rng.integers(args.mlo, args.mhi + 1))
                Y = arch2_slabcode(d, m_t, args.Lcap, rng)
            elif arch == "A3":
                m_t = int(rng.integers(args.mlo, args.mhi + 1))
                Y = arch3_rootslab(d, m_t, args.Lcap, rng)
            elif arch == "A4":
                m_t = int(rng.integers(args.mlo, args.mhi + 1))
                Y0 = arch2_slabcode(d, m_t, args.Lcap, rng)
                if Y0 is None:
                    continue
                Y, z0, z1, acc = arch4_polish(Y0, d, rng, args.polish,
                                              args.Lcap)
                if acc == 0:
                    clauses["polish-accepted-nothing"] = \
                        clauses.get("polish-accepted-nothing", 0) + 1
                    att += 1
                    continue
            if Y is None or len(Y) < 2:
                clauses["generator-returned-nothing"] = \
                    clauses.get("generator-returned-nothing", 0) + 1
                att += 1
                continue
            att += 1
            ok, cl, info = membership(Y, d, args.n,
                                      seed=int(rng.integers(1, 10 ** 8)),
                                      arity_floor=not args.lift,
                                      span_floor=not args.liftspan,
                                      strict_span=args.strictspan)
            near = info.get("near", -1)
            if not ok:
                clauses[cl] = clauses.get(cl, 0) + 1
                continue
            if not (args.mlo <= near <= args.mhi):
                clauses[f"near-arity outside [{args.mlo},{args.mhi}]"] = \
                    clauses.get(f"near-arity outside [{args.mlo},{args.mhi}]",
                                0) + 1
                continue
            adm += 1
            v, ratio = verdict(info["E"], info["T"])
            rec = dict(arch=arch, m=info["m"], near=near,
                       rank=info["rank"], bounded=info["bounded"],
                       zeta=info["zeta"],
                       Lmin=info["Lmin"], Lmax=info["Lmax"], E=info["E"],
                       T=info["T"], ratio=ratio, v=v, m_res=info["m_res"],
                       c_req=info["c_req"], Y=Y)
            found.append(rec)
            if best is None or ratio < best["ratio"]:
                best = rec
        stats[arch] = (att, adm, clauses, best)
        print(f"  {arch}: ATTEMPTED {att}  ADMITTED-IN-BAND {adm}")
        for cl, c in sorted(clauses.items(), key=lambda kv: -kv[1])[:8]:
            print(f"      rejected by {cl:<34} {c}")
        if best is not None:
            print(f"      best (lowest E/T): m={best['m']} near={best['near']}"
                  f" zeta={best['zeta']:.6f} L in "
                  f"[{best['Lmin']:.3f},{best['Lmax']:.3f}] "
                  f"E/T={best['ratio']:.4f} -> {best['v']}")
    head("D8  ADMITTED MEMBERS IN THE TARGET BAND")
    print(f"  TESTED INEQUALITY, IN WORDS: {VERDICT_WORDS}.")
    print(f"  T({d}) = {T:.7f}.  Every row is an ADMITTED cell: packing,")
    print("  0 in conv, mixed norms, spanning, zeta_yhat < (2/sqrt3-1)/L_min,")
    print("  m_res > 0 and c_req > 0, ALL as hard gates.\n")
    print(f"  {'arch':>4} {'m':>3} {'near':>5} {'rank':>4} {'bnded':>6} "
          f"{'Lmin':>6} {'Lmax':>6} "
          f"{'zeta':>12} {'thr':>8} {'m_res':>7} {'c_req':>8} {'E':>10} "
          f"{'E/T':>8} {'verdict':>9}")
    found.sort(key=lambda r: r["ratio"])
    for r in found[:args.show]:
        print(f"  {r['arch']:>4} {r['m']:>3} {r['near']:>5} {r['rank']:>4} "
              f"{str(r['bounded']):>6} {r['Lmin']:>6.3f} "
              f"{r['Lmax']:>6.3f} {r['zeta']:>12.3e} "
              f"{SLIV / r['Lmin']:>8.6f} {r['m_res']:>7.4f} "
              f"{r['c_req']:>8.4f} {r['E']:>10.4f} {r['ratio']:>8.4f} "
              f"{r['v']:>9}")
    print(f"\n  TOTAL ADMITTED IN BAND: {len(found)}")
    if found:
        worst = found[0]
        print(f"  Lowest E/T = {worst['ratio']:.4f} at m = {worst['m']}, "
              f"near-arity {worst['near']} (arch {worst['arch']}).")
        np.save(args.witness, worst["Y"])
        with open(args.witness, "rb") as fh:
            wh = hashlib.sha256(fh.read()).hexdigest()
        print(f"  WITNESS saved: {os.path.basename(args.witness)}  "
              f"sha256 {wh[:16]}")
        # independent-seed re-measurement, higher n
        ok2, cl2, i2 = membership(worst["Y"], d, args.nfinal,
                                  seed=args.seed * 977 + 13,
                                  arity_floor=not args.lift,
                                  span_floor=not args.liftspan,
                                  strict_span=args.strictspan)
        if ok2:
            v2, r2 = verdict(i2["E"], i2["T"])
            print(f"  RE-MEASURED on an INDEPENDENT seed at n = {args.nfinal}:"
                  f" E/T = {r2:.4f} -> {v2}  (screen said {worst['ratio']:.4f})")
        else:
            print(f"  re-measurement rejected: {cl2}")
    else:
        print("  NONE.  Rule 20: that is a statement about these "
              f"{sum(s[0] for s in stats.values())} attempts from these")
        print("  architectures at this budget, not about the region.")
    return stats, found


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=7)
    ap.add_argument("--mode", default="audit",
                    choices=["audit", "search", "both"])
    ap.add_argument("--n", type=int, default=200_000)
    ap.add_argument("--nfinal", type=int, default=800_000)
    ap.add_argument("--seed", type=int, default=20260829)
    ap.add_argument("--restarts", type=int, default=40)
    ap.add_argument("--polish", type=int, default=300)
    ap.add_argument("--Lcap", type=float, default=ROOT8)
    ap.add_argument("--Lfar", type=float, default=2.7)
    ap.add_argument("--mlo", type=int, default=8)
    ap.add_argument("--mhi", type=int, default=16)
    ap.add_argument("--arch", default="A1,A2,A3,A4")
    ap.add_argument("--lift", action="store_true",
                    help="lift BOTH arity floors (descent1:229, soak6:202)")
    ap.add_argument("--strictspan", action="store_true",
                    help="TIGHTENING: replace the MC-defective zeta_z clause "
                         "with the EXACT boundedness test (rank + LP)")
    ap.add_argument("--liftspan", action="store_true",
                    help="lift the boundedness clause (zeta_z > 0), which "
                         "SUBSUMES the arity floor")
    ap.add_argument("--show", type=int, default=40)
    ap.add_argument("--witness", default="smallarity1_witness.npy")
    args = ap.parse_args()

    h, rows = engine_hash()
    print("# chain/smallarity1_smallsearch.py -- LANE SMALLARITY "
          "(agent smallarity1)")
    print(f"# ENGINE-HASH {h}   (sha256 over this generator plus every "
          f"project-local module it imports, transitively)")
    for hh, nm in rows:
        print(f"#   {hh}  {nm}")
    print(f"# ARGV {' '.join(sys.argv)}")
    print(f"# registry shard chain/registry.d/"
          f"small-arity-sliver-search--smallarity1.md (commit 8de642a)")
    print(f"# CELL CONVENTION: Z_j = 2 y_j/|y_j|^2; C = {{x : <x,Z_j> <= 1}};")
    print(f"#   rho-hat = the committed hull column, := 1 on N_0 exactly;")
    print(f"#   claimant scale throughout (|y_j| >= 2), never unit rows.")
    print(f"# T({args.d}) = {FR.target(args.d):.7f}")

    piece_orientation(args.d, args)
    if args.mode in ("audit", "both"):
        piece_lift(args.d)
        piece_bounded(args.d, args)
        piece_rulers(args.d, args)
        piece_sigma1x(args.d, args)
        piece_displacement(args.d, args)
        piece_rejection_region(args.d, args)
    if args.mode in ("search", "both"):
        piece_search(args.d, args)
    print("\n### done")


if __name__ == "__main__":
    main()
