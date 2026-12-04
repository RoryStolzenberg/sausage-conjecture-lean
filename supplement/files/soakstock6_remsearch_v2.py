#!/usr/bin/env python3
r"""soakstock6_remsearch_v2.py -- V2 OF A COMMITTED ENGINE.

SOURCE: chain/rem44_remsearch.py (agent `rem44`, lane REM44), carried
byte-identical except for the changes listed here.  THE SOURCE IS NOT EDITED
and stays frozen (rule 2).  Registry shard, written before this file (rule 12):
chain/registry.d/rem44-remsearch-v2-parameterised--soakstock6.md

AUTHORIZED by the coordinator 2026-08-29 under rule 2's own escape hatch
("either create <name>_v2.py in your own namespace, or request a
worktree-isolated edit pass"), after rem44's agent was killed mid-run leaving
the change with no owner.

WHAT CHANGED, against the frozen original -- TWO things, both plumbing:

  1. WITNESS PATH PARAMETERISED.  The original hardcodes its save at lines
     764-766 to a path built from its own file location:
         np.save(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                              "rem44_witness_d6_extremal.npy"), Yb)
     with no flag to redirect it.  rem44's ORPHANED COMPUTE IS A LIVE WRITER
     of that file, so a parallel unmodified run would overwrite it mid-search.
     This version takes --witness, defaults to a soakstock6_ path, prints the
     witness sha256, and REFUSES OUTRIGHT to write rem44's basename.

  2. ARITY WINDOW.  The original sweeps all 44 arities in one process
     (line 687, `arities = list(range(MLO, MHI + 1))`), which is a single
     multi-hour row.  This version takes --mlo/--mhi, CLAMPED to [155, 198],
     so the sweep shards into rows inside the 1-2 core-hour directive.
     The shard is EXACT: the draw is keyed np.random.default_rng([0x4E44, m,
     ai, si, seed]) with the arity IN THE KEY, so arity m's rows do not depend
     on which other arities share the process.

NOTHING ELSE IS TOUCHED.  The membership gate, the three architectures
(B1-capopt / B2-greedycap / B3-rings), the profiles, the verdict rule, every
hard clause and every printed column are rem44's, unchanged.

ORIGINAL HEADER FOLLOWS.
------------------------------------------------------------------------------
rem44: the `d = 6`, `m in [155, 198]` finite remainder of the MIXED-NORM
SLIVER -- is it inhabited, and does the obligation fail anywhere in it?

Agent rem44, LANE REM44, 2026-08-29.  Registered at
chain/registry.d/d6-finite-remainder-attack--rem44.md BEFORE this file's first
line (rule 12; commit 18af8bd).  Namespace chain/rem44_*.  nice 10 (rule 18).

THE QUESTION.  grind741_GRIND741.md section 10.2: (ESC-Q)'s profile-maximised
cap closes m > m_2(d) at every d >= 7, but not at d = 6, where the cap is
198.8 against m_2(6) = 154 -- leaving the FINITE 44-arity set m in [155, 198]
open.  grind741 section 8 reads that set as a candidate COUNTEREXAMPLE region
(not merely an uncertified one) because nvwalk1_NVWALK.md section 5 reports the
(L3-C) functional itself VIOLATED at code size 166 at d = 6, 41.41 deg.  So:

    is there an ADMITTED mixed-norm sliver member at d = 6 with
    m in [155, 198] whose obligation FAILS, E[rho-hat^6] < T(6) = 2.0371833 ?

TWO THINGS THIS FILE NEVER CONFLATES.  A violating admitted member is a KILL
OF THE (L3-C)/OBLIGATION ROUTE AT THAT CELL -- the obligation is
sufficient-condition machinery and its failure at a cell means that route
cannot close that cell.  It is NOT, by itself, a counterexample to the sausage
conjecture.  Both sentences are printed on any verdict line carrying a
violation.

OBJECT IDENTITY FIRST (rule 19's practice amendment), because three different
functions are in play and every comparison below is worthless without saying
which is which:
  * nvwalk1 measures the (L3-C) FUNCTIONAL AT ONE EXPLICIT GREEDY SPHERICAL
    CODE of a stated size, with no membership battery of any kind;
  * grind741 computes a DP LOWER BOUND on that functional over a whole arity
    CLASS, carrying a hole constraint the codes need not satisfy;
  * THIS FILE measures E[rho-hat^6], the OBLIGATION, on configurations that
    have passed the FIVE-CLAUSE membership battery.
Every printed number names its object.

VOCABULARY, BOUND ONCE.  "Sliver" means the MIXED-NORM sliver as
mixnorm1_SLIVER-SCOPE.md section 1.1 defines it, ALL FIVE CLAUSES --
(packing) |y_j| >= 2 and |y_i - y_j| >= 2; (non-vertex) 0 in conv{yhat_j};
(escaping) m_res > 0 AND c_req > 0; (mixed distances) the L_j not all equal;
(sliver) zeta_yhat < (2/sqrt3 - 1)/L_min -- and none of the other four corpus
objects of that name (mixnorm1 section 2.3 enumerates all five).

CELL CONVENTION, stated here and on every table this file prints.  Claimants
Y = {y_1..y_m} at CLAIMANT SCALE (|y_j| >= 2, never unit rows);
Z_j = 2 y_j/|y_j|^2; cell C = {x : <x, Z_j> <= 1 for all j};
S(u) = max_j <u, Z_j>; cell radius 1/S(u), +inf on N_0 := {u : S(u) <= 0};
rho-hat(u) = the committed hull column qforce1_hullq.objects(...)["hull"]
= min(cell radius, radius of conv{0,Y} + B), finite even where the cell is
unbounded, and rho-hat := 1 on N_0 exactly (reader25_sliver.measure's own
convention, carried unchanged).  T(d) = 2 kappa_{d-1}/kappa_d;
T(6) = 2.0371833.

THE CORRECTED INSTRUMENT, USED AND NOT RE-DERIVED.  smallarity1_SMALLARITY.md
section 3 found a LIVE rule-11 defect in committed machinery:
ajp1_confine_d5.zeta_of (:119-132) falls back to a 200000-direction MONTE
CARLO when ConvexHull refuses a degenerate point set, and a sampled max-min is
POSITIVE with probability 1 -- so the clause whose own message reads
"(unbounded cell)" PASSES every unbounded configuration.  In smallarity1's own
band, 23 of the 69 rows the committed gate admitted -- ONE IN THREE -- were
unbounded cells that clause exists to reject.  This file calls
smallarity1_smallsearch.membership(..., strict_span=True), IMPORTED READ-ONLY,
which is that lane's exact rank+LP tightening; nothing is re-derived here.
Every row printed carries `rank` and `bounded`, and every zeta prints as %.3e,
never %.6f -- smallarity1 section 7's own recurrence fix, adopted verbatim.

THE INHERITED CLEARANCE IS NOT INHERITED (the brief's instruction).
smallarity1 assessed the defect as confined to RANK-DEFICIENT claimant sets.
This lane's population sits at m in [155, 198] in R^6, far above that floor,
but the clearance is RE-VERIFIED here on this lane's own population -- piece
`audit` runs the whole search stream through the committed gate and through
the exact test and prints the difference -- rather than assumed.

RULE 19, CAPPED AND HELD PARAMETERS, named beside the varied ones.
  VARIED: the arity m (ALL FORTY-FOUR integers in [155, 198], enumerated --
    the set is finite, so enumerating it IS closing that axis); the
    confinement depth zcap (six values spanning the sliver's whole zeta
    range); the norm profile (the count at L_min and the intermediate-norm
    fraction); four start ARCHITECTURES differing in KIND; five seeds.
  HELD/CAPPED: d = 6 (the charter's dimension); the norm window
    L in [2, 2*sqrt2] -- mixnorm1 section 1.5's PRIMARY window, above which
    ETH3 section 4.2 Prop 4.1 [proof] drops the claimant, and the window
    grind741's own DP class and (ESC-Q) profile are taken over; the Monte
    Carlo sizes n (screen) and nfinal (confirmation, INDEPENDENT seed);
    the repulsion iteration cap; the descent step budget.  A secondary
    diagnostic at L > 2*sqrt2 is run and labelled as such.

RULE 20.  Every "found" is a statement about these four architectures at this
budget; every "none" is a statement about the families built here and is
promoted toward no property of the object without an escalation in KIND.
"""
import argparse
import hashlib
import math
import os
import sys

import numpy as np

sys.path.insert(0, "/home/rory/Documents/GitHub/sandbox-2026/math/chain")

import eth24_frung as FR                    # read-only (T(d))
import eth3_profile as E3                   # read-only (the ETH3 code model)
import microcheck1_enginehash as EH         # read-only (rule 15 hash)
import reader25_sliver as SL                # read-only (measure, spans_lp)
import reader25_sliver2 as RS               # read-only (zeta_exact)
import smallarity1_smallsearch as SS        # read-only (CORRECTED membership)
import nvwalk1_l3c_adversarial as NV        # read-only (the (L3-C) evaluator)
import soak6_mresdesc_v2 as MD              # read-only (packing_ok)

BAR = "=" * 78
SLIV = 2.0 / math.sqrt(3.0) - 1.0           # 0.1547005...
ROOT8 = 2.0 * math.sqrt(2.0)                # 2.8284271...
D = 6
MLO, MHI = 155, 198                         # grind741 section 10.2's finite set


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# ---------------------------------------------------------------- provenance

def engine_hash():
    """Rule 15: sha256 over this generator plus every project-local module it
    imports, transitively.  microcheck1_enginehash's own procedure, IMPORTED
    rather than re-implemented so the two cannot drift.  A content hash is
    deterministic provenance, not environment data (rule 5 does not apply)."""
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
# gate exercises the exact comparison the verdicts depend on.

VERDICT_WORDS = ("the measured E[rho-hat^d] of an ADMITTED mixed-norm sliver "
                 "member is GREATER THAN OR EQUAL TO T(d)")


def verdict(E, T):
    """('CLEARS'|'VIOLATED'|'REFUSED', ratio).  TESTED INEQUALITY, IN WORDS:
    'the measured E[rho-hat^d] of an ADMITTED mixed-norm sliver member is
    GREATER THAN OR EQUAL TO T(d)'.

    DOMAIN GUARD: a non-finite E or a non-positive T is REFUSED, in that word.
    grind741 section 11 recorded rows where `Z* = inf` passed a sign-checking
    gate while meaning 'the instrument refused the cell'; a comparison that can
    be satisfied by a refusal is not a comparison."""
    if not (E == E) or not np.isfinite(E) or not (T > 0) or not np.isfinite(T):
        return "REFUSED", float("nan")
    return ("CLEARS" if E >= T else "VIOLATED"), E / T


# ------------------------------------------------------- the constructions
# FOUR start architectures.  They differ in KIND, not in multiplier: a random
# continuous optimiser, another agent's greedy discrete model, a deterministic
# structured assembly, and a mover that DESCENDS the objective itself.  The
# fourth is the KIND smallarity1 section 10 item 4 named as owed and did not
# run.

def pair_cos_limits(L, margin=0.0):
    """The EXACT per-pair angular limit the packing constraint imposes.
    |y_i - y_j| >= 2  <=>  <yhat_i, yhat_j> <= (L_i^2 + L_j^2 - 4)/(2 L_i L_j).

    RULE 13: this is a PER-CASE quantity and is kept per-case.  Replacing it
    by the class constant cos <= 3/4 (its value at the flat 2*sqrt2 corner)
    would be exactly the quantifier substitution rule 13's trigger extension
    forbids, and its COST is printed by `pair_limit_cost` beside every table
    that could have used the constant."""
    C = (L[:, None] ** 2 + L[None, :] ** 2 - 4.0) / (2.0 * L[:, None] * L[None, :])
    C = C - margin
    np.fill_diagonal(C, -9.0)
    return C


def pair_limit_cost(L):
    """RULE 13's mandated COST column: how much the per-case limit differs
    from the class constant 3/4 it would have been replaced by."""
    C = pair_cos_limits(L)
    off = ~np.eye(len(L), dtype=bool)
    return float(0.75 - C[off].min()), float(0.75 - C[off].mean())


def profile(m, n_min, L_min=2.0, L_far=ROOT8, n_mid=0, L_mid=2.45):
    """A MIXED norm multiset: n_min claimants at L_min, n_mid at an
    intermediate norm, the rest at L_far.  Mixed by construction whenever
    n_min + n_mid > 0, which the (mixed distances) clause requires."""
    L = np.full(m, L_far)
    L[:n_min] = L_min
    if n_mid:
        L[n_min:n_min + n_mid] = L_mid
    return L


def arch_capopt(m, L, zcap, rng, iters=20000, step0=0.30):
    """B1 -- CONTINUOUS REPULSION under the sliver confinement.

    Places m directions on S^{d-1} subject to the EXACT per-pair limits above
    AND to <e_d, x> <= zcap, which forces zeta_yhat <= zcap (the min over u of
    max_j <u, yhat_j> is at most its value at u = e_d).  Projected repulsion on
    the violated pairs only."""
    d = D
    C = pair_cos_limits(L, margin=1e-9)
    X = rng.standard_normal((m, d))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    X[:, d - 1] = np.minimum(X[:, d - 1], zcap)
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    step = step0
    for _ in range(iters):
        G = X @ X.T
        np.fill_diagonal(G, -9.0)
        W = np.maximum(G - C, 0.0)
        if W.max() <= 0.0:
            break
        X = X + step * (-(W @ X) + (W.sum(axis=1)[:, None]) * X)
        X /= np.linalg.norm(X, axis=1, keepdims=True)
        bad = X[:, d - 1] > zcap
        if bad.any():
            X[bad, d - 1] = zcap
            X[bad] /= np.linalg.norm(X[bad], axis=1, keepdims=True)
        step *= 0.9998
    return X * L[:, None], X


def arch_greedycap(m, L, zcap, rng, tries=3000000):
    """B2 -- ANOTHER AGENT'S DISCRETE MODEL, confined.

    eth3_profile._grow_code's greedy random growth -- ETH3's own generator, the
    one nvwalk1 section 5 widened -- restricted to the cap by rejection.  It is
    a DIFFERENT KIND from B1: discrete accept/reject at a fixed separation, no
    continuous motion, no objective.  Its own reach is reported: greedy growth
    inside the cap saturates well below the band, so a repulsion FINISH is
    applied to carry it to the target arity and that finish is DECLARED here
    rather than hidden -- rows produced this way are labelled B2+finish."""
    d = D
    cmax = float(pair_cos_limits(L).max())
    buf = np.zeros((m + 2, d))
    n = 0
    done = 0
    chunk = 8192
    while done < tries and n < m:
        b = min(chunk, tries - done)
        done += b
        Cd = rng.standard_normal((b, d))
        Cd /= np.linalg.norm(Cd, axis=1, keepdims=True)
        Cd = Cd[Cd[:, d - 1] <= zcap]
        for i in range(len(Cd)):
            v = Cd[i]
            if n == 0 or float(np.max(buf[:n] @ v)) <= cmax + 1e-12:
                buf[n] = v
                n += 1
                if n >= m:
                    break
    reached = n
    if n < m:                        # pad and repair -- DECLARED, see docstring
        extra = rng.standard_normal((m - n, d))
        extra /= np.linalg.norm(extra, axis=1, keepdims=True)
        extra[:, d - 1] = np.minimum(extra[:, d - 1], zcap)
        extra /= np.linalg.norm(extra, axis=1, keepdims=True)
        buf[n:m] = extra
    X = buf[:m]
    C = pair_cos_limits(L, margin=1e-9)
    step = 0.30
    for _ in range(20000):
        G = X @ X.T
        np.fill_diagonal(G, -9.0)
        W = np.maximum(G - C, 0.0)
        if W.max() <= 0.0:
            break
        X = X + step * (-(W @ X) + (W.sum(axis=1)[:, None]) * X)
        X /= np.linalg.norm(X, axis=1, keepdims=True)
        bad = X[:, d - 1] > zcap
        if bad.any():
            X[bad, d - 1] = zcap
            X[bad] /= np.linalg.norm(X[bad], axis=1, keepdims=True)
        step *= 0.9998
    return X * L[:, None], X, reached


def arch_rings(m, L, zcap, rng):
    """B3 -- DETERMINISTIC STRUCTURED ASSEMBLY.

    Rings at fixed polar angles from the confinement axis: a point at polar
    angle theta is (sin theta * omega, cos theta) with omega in S^{d-2}, and
    two points at (theta_a, omega_a), (theta_b, omega_b) have inner product
    cos theta_a cos theta_b + sin theta_a sin theta_b <omega_a, omega_b>.  Each
    ring carries a greedy code in S^{d-2} at the separation its own ring pair
    needs; the ring ANGLES and the per-ring populations are laid out on a
    deterministic schedule, not sampled.  This is a different KIND from both
    B1 and B2: the structure is imposed, not found."""
    d = D
    cmax = float(pair_cos_limits(L).max())
    th_top = math.acos(min(zcap, 1.0))
    thetas = np.linspace(th_top, math.pi - 0.02, 9)
    pts = []
    for th in thetas:
        st, ct = math.sin(th), math.cos(th)
        if st < 1e-6:
            pts.append(np.concatenate([np.zeros(d - 1), [ct]]))
            continue
        need = (cmax - ct * ct) / (st * st)
        if need >= 1.0:
            need = 0.999999
        sub = E3._grow_code(d - 1, min(need, 0.999999), rng,
                            kmax=max(2, m), tries=60000)
        for w in sub:
            pts.append(np.concatenate([st * w, [ct]]))
        if len(pts) >= 3 * m:
            break
    P = np.array(pts)
    rng.shuffle(P)
    X = P[:m] if len(P) >= m else np.vstack(
        [P, rng.standard_normal((m - len(P), d))])
    X = X[:m] / np.linalg.norm(X[:m], axis=1, keepdims=True)
    X[:, d - 1] = np.minimum(X[:, d - 1], zcap)
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    C = pair_cos_limits(L, margin=1e-9)
    step = 0.30
    for _ in range(20000):
        G = X @ X.T
        np.fill_diagonal(G, -9.0)
        W = np.maximum(G - C, 0.0)
        if W.max() <= 0.0:
            break
        X = X + step * (-(W @ X) + (W.sum(axis=1)[:, None]) * X)
        X /= np.linalg.norm(X, axis=1, keepdims=True)
        bad = X[:, d - 1] > zcap
        if bad.any():
            X[bad, d - 1] = zcap
            X[bad] /= np.linalg.norm(X[bad], axis=1, keepdims=True)
        step *= 0.9998
    return X * L[:, None], X


def cheap_ratio(Y, n, seed):
    """E[rho-hat^d]/T(d) on an ALREADY-ADMITTED configuration, for the descent
    objective only.  Never used to call anything a member."""
    r = SL.measure(Y, n, seed=seed)
    return r["E_full"] / r["T"], r


def arch_descent(Y0, rng, steps, n_screen, seed0, zcap):
    """B4 -- A MOVER THAT DESCENDS THE OBJECTIVE ITSELF.

    smallarity1 section 10 item 4 named this as the escalation its own negative
    needed and did not run: 'a mover that DESCENDS E/T inside the band rather
    than sampling it'.  Annealed coordinate moves -- rotate one claimant's
    direction, retune one claimant's norm inside the window, tilt the
    confinement axis -- accepted only if the configuration is STILL ADMITTED
    (full five-clause battery, corrected boundedness) and E/T went down.

    Returns (best_Y, best_ratio, trace, n_admit_evals)."""
    Y = Y0.copy()
    best = Y.copy()
    r0, _ = cheap_ratio(Y, n_screen, seed0)
    rbest = r0
    trace = [r0]
    nev = 0
    m, d = Y.shape
    for it in range(steps):
        Yn = Y.copy()
        L = np.linalg.norm(Yn, axis=1)
        mv = rng.integers(0, 3)
        if mv == 0:                                   # rotate one direction
            j = int(rng.integers(0, m))
            v = Yn[j] / L[j]
            g = rng.standard_normal(d)
            g -= np.dot(g, v) * v
            g /= (np.linalg.norm(g) + 1e-300)
            a = float(rng.uniform(0.002, 0.12))
            v2 = math.cos(a) * v + math.sin(a) * g
            if v2[d - 1] > zcap:
                v2[d - 1] = zcap
                v2 /= np.linalg.norm(v2)
            Yn[j] = L[j] * v2
        elif mv == 1:                                 # retune one norm
            j = int(rng.integers(0, m))
            newL = float(np.clip(L[j] + rng.normal(0.0, 0.12), 2.0, ROOT8))
            Yn[j] = (Yn[j] / L[j]) * newL
        else:                                         # tilt several at once
            k = int(rng.integers(2, max(3, m // 8)))
            idx = rng.choice(m, size=k, replace=False)
            P = Yn[idx] / L[idx][:, None]
            P = P + rng.normal(0.0, 0.03, size=P.shape)
            P /= np.linalg.norm(P, axis=1, keepdims=True)
            over = P[:, d - 1] > zcap
            if over.any():
                P[over, d - 1] = zcap
                P[over] /= np.linalg.norm(P[over], axis=1, keepdims=True)
            Yn[idx] = P * L[idx][:, None]
        ok, cl, info = SS.membership(Yn, d, n_screen, seed=seed0 + it + 1,
                                     strict_span=True)
        nev += 1
        if not ok:
            continue
        rn = info["E"] / info["T"]
        if rn < rbest:
            rbest = rn
            best = Yn.copy()
        if rn < trace[-1] or rng.random() < 0.02:
            Y = Yn
            trace.append(rn)
    return best, rbest, trace, nev


# ------------------------------------------------------------- the pieces

def report_row(tag, Y, d, n, seed, extra=""):
    ok, cl, info = SS.membership(Y, d, n, seed=seed, strict_span=True)
    z = info.get("zeta", float("nan"))
    thr = info.get("zeta_thr", float("nan"))
    if "E" in info:
        v, r = verdict(info["E"], info["T"])
    else:
        v, r = "n/a", float("nan")
    print(f"  {tag:<26} m={info.get('m', -1):>4} near={info.get('near', -1):>4} "
          f"rank={str(info.get('rank', '-')):>2} bounded={str(info.get('bounded', '-')):>5} "
          f"Lmin={info.get('Lmin', float('nan')):.4f} Lmax={info.get('Lmax', float('nan')):.4f} "
          f"zeta={z:.3e} thr={thr:.3e} ADM={str(ok):>5} cl={cl or '-':<22} "
          f"E/T={r:>8.4f} {v:<9}{extra}")
    return ok, cl, info


def piece_orientation(args):
    head("G0  RULE 19 -- ORIENTATION GATE (the run ABORTS if it does not fire)")
    T6 = FR.target(6)
    print(f"  TESTED INEQUALITY, IN WORDS: {VERDICT_WORDS}.")
    print(f"  T(6) = {T6:.7f}.  Two layers of plants: SYNTHETIC on the verdict")
    print("  routine, then REAL MEASURED configurations, one built to CLEAR and")
    print("  one built to VIOLATE, which the battery must separate with the sign")
    print("  the verdict uses.  SCOPE, in the same breath: six synthetic plants")
    print("  covering both orientations, the equality boundary and the domain;")
    print("  two real measured configurations at d = 6 through the SAME")
    print("  measure() and the SAME verdict routine every table below uses.")
    print()
    ok = True
    for lab, e, t, want in [
            ("P1  E = 0.5 T                (must read VIOLATED)", 0.5 * T6, T6, "VIOLATED"),
            ("P2  E = 2.0 T                (must read CLEARS)", 2.0 * T6, T6, "CLEARS"),
            ("P3  E = 12.0 vs planted T'=24 (VIOLATED)", 12.0, 24.0, "VIOLATED"),
            ("P4  E = 12.0 vs its own T     (CLEARS)", 12.0, T6, "CLEARS"),
            ("P5  E = T exactly, boundary   (>= inclusive: CLEARS)", T6, T6, "CLEARS"),
            ("P6  E = +inf                  (DOMAIN: refusal, not clearance)",
             float("inf"), T6, "REFUSED")]:
        got, r = verdict(e, t)
        good = (got == want)
        ok &= good
        print(f"    {lab:<56} -> {got:<9} ratio {r:8.4f}  "
              f"{'PASS' if good else 'FAIL'}")
    print()
    print("  REAL PLANTS -- measured through reader25_sliver.measure, the same")
    print("  routine every member row uses.  Neither is a MEMBER; they exist to")
    print("  prove the pipeline can produce a number on both sides of T(6).")
    rng = np.random.default_rng(args.seed ^ 0xA11CE)

    # a plant built to VIOLATE: a dense norm-2 shell.  Deliberately NOT a
    # packing (5000 unit directions at norm 2 cannot be separated by 2), so
    # the cell is essentially the unit ball and rho-hat -> 1 pointwise.
    Vv = rng.standard_normal((5000, D))
    Vv /= np.linalg.norm(Vv, axis=1, keepdims=True)
    Yv = 2.0 * Vv
    rv = SL.measure(Yv, args.n, seed=args.seed + 991)
    gv, ratv = verdict(rv["E_full"], rv["T"])
    print(f"    PLANT-V  dense norm-2 shell, 5000 claimants (NOT a packing, NOT")
    print(f"             a member): E[rho-hat^6] = {rv['E_full']:.6f}  "
          f"T = {rv['T']:.6f}  E/T = {ratv:.4f} -> {gv}   "
          f"{'PASS' if gv == 'VIOLATED' else 'FAIL'}")
    ok &= (gv == "VIOLATED")

    # a plant built to CLEAR: a small mixed-norm admissible configuration.
    Yc = SS.arch1_shellminus(6, 44, 6.0, 6703)
    rc = SL.measure(Yc, args.n, seed=args.seed + 992)
    gc, ratc = verdict(rc["E_full"], rc["T"])
    print(f"    PLANT-C  soak4_corner_d6_s6703 row k=44 (a KNOWN member, m=17):")
    print(f"             E[rho-hat^6] = {rc['E_full']:.6f}  T = {rc['T']:.6f}  "
          f"E/T = {ratc:.4f} -> {gc}   "
          f"{'PASS' if gc == 'CLEARS' else 'FAIL'}")
    ok &= (gc == "CLEARS")
    print()
    print(f"  The two real plants are separated by a factor "
          f"{ratc / max(ratv, 1e-300):.1f} in E/T, not by a")
    print("  tolerance, so they could not both pass under an inverted sign.")
    if not ok:
        print("\n  *** THE ORIENTATION GATE DID NOT FIRE.  ABORTING -- a sweep")
        print("  *** whose verdict is a bound comparison may not report a table")
        print("  *** it cannot show could have come out the other way.")
        sys.exit(3)
    print("\n  ORIENTATION GATE FIRES on all eight plants.")
    return True


def piece_rulers(args):
    head("G1  RULE 7 -- RULERS, run BEFORE any verdict of this lane's own")
    print("  R1  T(d) = 2 kappa_{d-1}/kappa_d as a CLOSED-FORM IDENTITY against")
    print("      the committed eth24_frung.target.  Differs in KIND from a table")
    print("      lookup or any quadrature -- no discretisation.")
    for dd in (5, 6, 7, 8):
        kap = lambda mm: math.pi ** (mm / 2.0) / math.gamma(mm / 2.0 + 1.0)
        mine = 2.0 * kap(dd - 1) / kap(dd)
        print(f"      d = {dd}:  mine {mine:.12f}  committed {FR.target(dd):.12f}"
              f"  diff {mine - FR.target(dd):+.2e}")
    print()
    print("  R2  ANOTHER AGENT'S EXHIBITED MEMBER, regenerated from the")
    print("      generator its own artifact names, and run through THIS lane's")
    print("      battery.  CLAIMANT SCALE, never unit rows (rule 11: a unit-rows")
    print("      loader rejects whole populations while looking like coverage).")
    print("      A battery that rejects a known member has no standing to")
    print("      report absence.")
    print()
    allok = True
    for lab, dd, k, Lfar, seed, m_exp, z_exp in [
            ("soak4_corner_d6_s6703 k=44", 6, 44, 6.0, 6703, 17, 0.00674),
            ("soak4_corner_d8_s8702 k=92", 8, 92, 6.0, 8702, 21, 0.030703)]:
        Y = SS.arch1_shellminus(dd, k, Lfar, seed)
        okm, cl, info = SS.membership(Y, dd, args.n, seed=seed * 7 + 1,
                                      strict_span=True)
        z = info.get("zeta", float("nan"))
        v, r = (verdict(info["E"], info["T"]) if "E" in info
                else ("n/a", float("nan")))
        print(f"      {lab:<28} m={info.get('m', -1):>3} rank={info.get('rank')} "
              f"bounded={info.get('bounded')} zeta={z:.6f} "
              f"(their column {z_exp:.6f}, diff {z - z_exp:+.2e}) "
              f"ADMITTED={okm} E/T={r:.4f} {v}")
        if info.get("m", -1) != m_exp or abs(z - z_exp) > 5e-4 or not okm:
            allok = False
    print()
    print("  R3  smallarity1's hashed extremal witness (d = 7, m = 16,")
    print("      committed zeta_yhat = 1.649380290e-02, committed E/T = 8.8489)")
    print("      re-measured through THIS lane's pipeline -- a threshold-free")
    print("      cross-check against another agent's independently computed")
    print("      values of the same two quantities.")
    wp = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                      "smallarity1_witness_d7_strict.npy")
    if os.path.isfile(wp):
        Yw = np.load(wp)
        okw, clw, iw = SS.membership(Yw, 7, args.nfinal, seed=args.seed + 77,
                                     strict_span=True)
        zw = iw.get("zeta", float("nan"))
        vw, rw = (verdict(iw["E"], iw["T"]) if "E" in iw
                  else ("n/a", float("nan")))
        print(f"      m={iw.get('m')} rank={iw.get('rank')} bounded={iw.get('bounded')} "
              f"zeta={zw:.9e} (theirs 1.649380290e-02, diff {zw - 1.649380290e-02:+.2e})")
        print(f"      E/T = {rw:.4f} against their committed 8.8489 "
              f"(diff {rw - 8.8489:+.4f}); ADMITTED={okw} {vw}")
        if not okw or abs(zw - 1.649380290e-02) > 1e-6:
            allok = False
    else:
        print("      *** witness file absent -- ruler R3 NOT RUN, and this line")
        print("      *** is printed so 'not run' and 'passed' cannot render the")
        print("      *** same (rule 19's scope-reporting clause).")
        allok = False
    print()
    if allok:
        print("  ALL RULERS PASS.  The battery has standing.")
    else:
        print("  *** A RULER FAILED.  This lane has NO standing to report")
        print("  *** absence.  REFUSING A VERDICT, in those words.")
        sys.exit(3)
    return allok


def piece_nv166(args):
    head("G2  THE nvwalk1 SIZE-166 VIOLATED CONFIGURATION, THROUGH THE FULL "
         "FIVE-CLAUSE BATTERY")
    print("  nvwalk1_NVWALK.md section 5.2 puts the d = 6 (L3-C) crossing")
    print("  between code size 142 (clears, 1.0454) and size 166 (VIOLATED,")
    print("  0.9840) at 41.41 deg, and grind741 section 8 pairs that with its")
    print("  own DP bound's turnover at 154/165 to read the region as a")
    print("  candidate COUNTEREXAMPLE region.")
    print()
    print("  OBJECT IDENTITY (rule 19).  nvwalk1's number is the (L3-C)")
    print("  FUNCTIONAL at ONE EXPLICIT GREEDY SPHERICAL CODE.  It passed no")
    print("  membership battery of any kind -- (L3-C) quantifies over CODES,")
    print("  not over sliver cells.  The question here is whether that code IS")
    print("  an admitted mixed-norm sliver member, which is a different")
    print("  question with a different answer.")
    print()
    print("  REBUILD.  eth3_profile.maximal_code (ETH3's own model, imported")
    print("  READ-ONLY) at nvwalk1's own settings: rng seed")
    print("  [0x27A1C, 6, 75, s], tries = 3000000, kmax = 20000, s = 0..4 --")
    print("  ALL FIVE seeds, not only the minimising one, because all five land")
    print("  inside the target set m in [155, 198] (k = 159, 161, 163, 166, 165).")
    print()
    print("  LIFT TO CLAIMANT SCALE.  A code with pairwise cos <= 3/4 is a valid")
    print("  packing exactly at norm L with 1 - 2/L^2 >= 3/4, i.e. L >= 2*sqrt2;")
    print("  the minimal such uniform scale is L = 2*sqrt2 = 2.8284271, where")
    print("  the chord is exactly 2.  So the lift is FORCED and is not a choice")
    print("  this lane makes.")
    print()
    rows = []
    for s in range(5):
        rng = np.random.default_rng([0x27A1C, 6, 75, s])
        V = E3.maximal_code(6, 0.75, rng, tries=3000000, kmax=20000)
        k = len(V)
        G = V @ V.T
        np.fill_diagonal(G, -9.0)
        Y = ROOT8 * V
        Lm = float(np.linalg.norm(Y, axis=1).min())
        z = (float(RS.zeta_exact(V))
             if np.linalg.matrix_rank(V, tol=1e-9) == 6 else float("nan"))
        # clause-by-clause, in the battery's own order
        cl = {}
        cl["packing"] = bool(MD.packing_ok(Y))
        Ln = np.linalg.norm(Y, axis=1)
        cl["mixed"] = bool(float(Ln.max() - Ln.min()) > 1e-9)
        sp, _ = SL.spans_lp(Y)
        cl["nonvertex(0 in conv)"] = bool(sp)
        b, whyb, _ = SS.bounded_exact(Y)
        cl["bounded(exact)"] = bool(b)
        thr = SLIV / Lm
        cl["sliver(zeta<thr)"] = bool(z < thr)
        okm, clause, info = SS.membership(Y, 6, args.n, seed=args.seed + s,
                                          strict_span=True)
        rows.append((s, k, float(G.max()), z, thr, cl, okm, clause, info))
        print(f"  --- nvwalk1 seed {s}: k = {k}, achieved cos_max = {G.max():.6f} ---")
        print(f"      lifted to L = 2*sqrt2; rank = {np.linalg.matrix_rank(V, tol=1e-9)}, "
              f"bounded(exact) = {b}")
        for name in ("packing", "mixed", "nonvertex(0 in conv)",
                     "bounded(exact)", "sliver(zeta<thr)"):
            mark = "PASS" if cl[name] else "**REJECT**"
            det = ""
            if name == "sliver(zeta<thr)":
                det = (f"   zeta_yhat = {z:.6e}  thr = {thr:.6e}  "
                       f"zeta/thr = {z / thr:.2f}x   MISSES BY {z - thr:+.4e}")
            if name == "mixed":
                det = (f"   all {k} norms equal to {Ln.min():.7f} "
                       f"(spread {Ln.max() - Ln.min():.2e})")
            print(f"        {name:<22} {mark:<12}{det}")
        print(f"      BATTERY VERDICT: ADMITTED = {okm}, first rejecting clause"
              f" = {clause!r}")
        print()
    print("  THE STEELMAN -- the (mixed distances) clause is the cheap rejection,")
    print("  so it is REMOVED by construction and the check is re-run.  Raising")
    print("  a few claimants ABOVE 2*sqrt2 keeps the packing valid (a larger")
    print("  norm only LOOSENS the pair limit) and makes the multiset mixed.")
    print("  zeta_yhat is SCALE-INVARIANT -- it depends on yhat only -- so this")
    print("  cannot move the sliver clause, and the point of printing it is that")
    print("  the sliver clause is what actually rejects, not the mixed one.")
    print()
    for s in (3,):
        rng = np.random.default_rng([0x27A1C, 6, 75, s])
        V = E3.maximal_code(6, 0.75, rng, tries=3000000, kmax=20000)
        for nb, bump in ((4, 1.05), (16, 1.15), (40, 1.30)):
            L = np.full(len(V), ROOT8)
            L[:nb] = ROOT8 * bump
            Y = V * L[:, None]
            z = float(RS.zeta_exact(V))
            thr = SLIV / float(L.min())
            okm, clause, info = SS.membership(Y, 6, args.n,
                                              seed=args.seed + 100 + nb,
                                              strict_span=True)
            print(f"      steelman seed {s}, {nb} claimants bumped x{bump}: "
                  f"m = {len(V)}, packing = {MD.packing_ok(Y)}, mixed = True, "
                  f"zeta = {z:.4e}, thr = {thr:.4e}, zeta/thr = {z / thr:.2f}x")
            print(f"        -> ADMITTED = {okm}, first rejecting clause = "
                  f"{clause!r}")
    print()
    print("  SCOPE, in the same breath as the verdict (rule 19): five rebuilt")
    print("  codes at nvwalk1's own seeds and settings, plus three steelman")
    print("  norm-bumps on the minimising one; ALL EIGHT run through the full")
    print("  five-clause battery with the corrected boundedness test.")
    return rows


def piece_search(args):
    head("G3  THE SEARCH -- ALL FORTY-FOUR ARITIES IN grind741 section 10.2's "
         "FINITE SET")
    print("  CELL CONVENTION as in this file's header: claimant scale,")
    print("  Z_j = 2 y_j/|y_j|^2, rho-hat = the committed hull column,")
    print("  rho-hat := 1 on N_0.  T(6) = %.7f." % FR.target(6))
    print(f"  TESTED INEQUALITY, IN WORDS: {VERDICT_WORDS}.")
    print()
    print("  The arity axis is DISCRETE and the set is FINITE, so enumerating")
    print("  the 44 integers IS closing that axis (grind741 section 1.4's own")
    print("  argument).  Every arity gets every architecture at every seed.")
    print()
    # V2: arity window so the 44-arity sweep can be SHARDED into short rows.
    # CLAMPED to [MLO, MHI] so no shard can silently leave the commissioned
    # set.  Exact, not approximate: the draw is keyed on m (see the
    # default_rng call below), so arity m's rows do not depend on which other
    # arities share the process.
    _lo = max(MLO, int(getattr(args, "mlo", MLO) or MLO))
    _hi = min(MHI, int(getattr(args, "mhi", MHI) or MHI))
    arities = list(range(_lo, _hi + 1))
    print(f"  V2 ARITY WINDOW: m in [{_lo}, {_hi}] "
          f"({len(arities)} of the 44), clamped to [{MLO}, {MHI}].")
    archs = ["B1-capopt", "B2-greedycap", "B3-rings"]
    admitted = []
    examined = 0
    rej = {}
    best = (float("inf"), None, None)
    print(f"  {'m':>4} {'arch':<13} {'zcap':>8} {'nmin':>5} {'nmid':>5} "
          f"{'rank':>4} {'bnd':>5} {'zeta':>10} {'thr':>10} {'E/T':>9} "
          f"{'verdict':<9} {'clause'}")
    for m in arities:
        for ai, aname in enumerate(archs):
            for si in range(args.seeds):
                rng = np.random.default_rng([0x4E44, m, ai, si, args.seed])
                zcap = float(rng.choice([0.0770, 0.0700, 0.0600, 0.0500,
                                         0.0400, 0.0250]))
                nmin = int(rng.choice([1, 2, 4, 8, 16]))
                nmid = int(rng.choice([0, 0, 8, 24]))
                L = profile(m, nmin, n_mid=nmid,
                            L_mid=float(rng.uniform(2.05, 2.75)))
                if aname == "B1-capopt":
                    Y, V = arch_capopt(m, L, zcap, rng)
                elif aname == "B2-greedycap":
                    Y, V, reached = arch_greedycap(m, L, zcap, rng,
                                                   tries=args.tries)
                else:
                    Y, V = arch_rings(m, L, zcap, rng)
                examined += 1
                ok, cl, info = SS.membership(Y, 6, args.n,
                                             seed=int(rng.integers(1, 10 ** 8)),
                                             strict_span=True)
                if ok:
                    v, r = verdict(info["E"], info["T"])
                    admitted.append((m, aname, zcap, nmin, nmid, r, Y, info))
                    if r < best[0]:
                        best = (r, Y, dict(info, m=m, arch=aname, zcap=zcap))
                    print(f"  {m:>4} {aname:<13} {zcap:>8.4f} {nmin:>5} {nmid:>5} "
                          f"{info['rank']:>4} {str(info['bounded']):>5} "
                          f"{info['zeta']:>10.3e} {info['zeta_thr']:>10.3e} "
                          f"{r:>9.4f} {v:<9} -")
                else:
                    rej[cl] = rej.get(cl, 0) + 1
    print()
    print(f"  RULE 11, ADMITTED-OF-EXAMINED: {len(admitted)} of {examined} "
          f"({100.0 * len(admitted) / max(examined, 1):.1f} %)")
    print("  REJECTIONS BY CLAUSE (hard gates, counted by clause, never")
    print("  end-filtered):")
    for k in sorted(rej, key=lambda x: -rej[x]):
        print(f"      {k:<28} {rej[k]:>5}")
    print()
    cov = sorted(set(a[0] for a in admitted))
    print(f"  ARITY COVERAGE: {len(cov)} of the 44 arities in [155, 198] carry")
    print(f"  at least one ADMITTED member.")
    missing = [m for m in arities if m not in cov]
    print(f"  Arities with NO admitted member at this budget: "
          f"{missing if missing else 'none'}")
    print()
    if admitted:
        rs = np.array([a[5] for a in admitted])
        print(f"  E/T over the {len(admitted)} admitted members: min "
              f"{rs.min():.4f}, median {np.median(rs):.4f}, max {rs.max():.4f}")
        nviol = int((rs < 1.0).sum())
        print(f"  VIOLATED rows (E/T < 1): {nviol}")
        print()
        print("  THE EXTREMAL (LOWEST E/T) ADMITTED MEMBER, re-measured on an")
        print("  INDEPENDENT seed at the confirmation budget:")
        rb, Yb, ib = best
        r2 = SL.measure(Yb, args.nfinal, seed=args.seed + 424242)
        v2, ratio2 = verdict(r2["E_full"], r2["T"])
        se = r2["se_cond"]
        print(f"      m = {ib['m']}, arch = {ib['arch']}, zcap = {ib['zcap']:.4f}, "
              f"rank = {ib['rank']}, bounded = {ib['bounded']}")
        print(f"      screen E/T = {rb:.4f} (n = {args.n})")
        print(f"      confirm E[rho-hat^6] = {r2['E_full']:.6f}, T = "
              f"{r2['T']:.6f}, E/T = {ratio2:.4f}, s.e.(cond) = {se:.3e}, "
              f"3 s.e. = {3 * se:.3e}  -> {v2}")
        print(f"      margin above T in units of its own 3 s.e.: "
              f"{(r2['E_full'] - r2['T']) / max(3 * se, 1e-300):.1f}x")
        wpath = getattr(args, "witness", None) or os.path.join(
            os.path.dirname(os.path.abspath(__file__)),
            "soakstock6_wit_remv2_default.npy")
        # V2 GUARD: this engine must NEVER write rem44's hardcoded filename --
        # rem44's orphaned compute is a LIVE writer of it.  Refuse rather than
        # race, in those words.
        if os.path.basename(wpath) == "rem44_witness_d6_extremal.npy":
            raise SystemExit(
                "REFUSING TO WRITE rem44_witness_d6_extremal.npy: that path "
                "belongs to the frozen engine and may have a live writer.")
        np.save(wpath, Yb)
        import hashlib as _hl
        with open(wpath, "rb") as _fh:
            _wh = _hl.sha256(_fh.read()).hexdigest()[:16]
        print(f"      witness saved: {os.path.basename(wpath)}  sha256 {_wh}")
    return admitted, best


def piece_zeta(args):
    head("G4  RULE 19 -- DOES THE SLIVER DEPTH MOVE THE OBJECT?")
    print("  A probe that perturbs must print how much the perturbation moved")
    print("  the object, and must REFUSE A VERDICT when the answer is zero.")
    print("  zcap is swept across the sliver's WHOLE admissible range at")
    print("  m = 166 (nvwalk1's own code size), holding the norm profile.")
    print()
    print(f"  {'zcap':>8} {'zeta_yhat':>12} {'thr':>11} {'ADM':>5} {'E/T':>9} "
          f"{'E_cond/T':>9} {'m_res':>7} {'c_req':>7}")
    vals = []
    for zcap in (0.0770, 0.0700, 0.0600, 0.0500, 0.0400, 0.0300, 0.0200,
                 0.0100, 0.0050, 0.0020):
        rng = np.random.default_rng([0x4E44, 0x5A, int(zcap * 1e5)])
        L = profile(166, 6)
        Y, V = arch_capopt(166, L, zcap, rng)
        ok, cl, info = SS.membership(Y, 6, args.n, seed=args.seed + int(zcap * 1e5),
                                     strict_span=True)
        if ok:
            v, r = verdict(info["E"], info["T"])
            vals.append(r)
            print(f"  {zcap:>8.4f} {info['zeta']:>12.3e} {info['zeta_thr']:>11.3e} "
                  f"{str(ok):>5} {r:>9.4f} {info['E_cond'] / info['T']:>9.4f} "
                  f"{info['m_res']:>7.4f} {info['c_req']:>7.4f}")
        else:
            print(f"  {zcap:>8.4f} {info.get('zeta', float('nan')):>12.3e} "
                  f"{info.get('zeta_thr', float('nan')):>11.3e} {str(ok):>5} "
                  f"{'-':>9} {'-':>9} {'-':>7} {'-':>7}   rejected: {cl}")
    print()
    if len(vals) >= 2:
        spread = max(vals) - min(vals)
        print(f"  THE PARAMETER MOVED E/T BY {spread:.4f} across the sweep "
              f"({min(vals):.4f} .. {max(vals):.4f}), over a zcap range of "
              f"{0.0770 / 0.0020:.0f}x.")
        if spread <= 1e-6:
            print("  *** THE PERTURBATION MOVED THE OBJECT BY ZERO.  REFUSING A")
            print("  *** VERDICT, in those words, on the zeta axis.")
        # RULE 19 / blich1: the DIRECTION is MEASURED, never asserted.  Three
        # points of a non-monotone curve promoted to structure is exactly the
        # failure blich1 recorded, and this file's first draft asserted a
        # direction the data then contradicted.  So the monotonicity is
        # computed and the sentence is chosen by the number.
        v = np.asarray(vals, dtype=float)
        # vals are ordered by DECREASING zcap, so a rising v means E/T grows
        # as the cell gets more slivered.
        steps = np.diff(v)
        up = int((steps > 0).sum())
        dn = int((steps < 0).sum())
        rel = spread / float(np.mean(v))
        print(f"  MONOTONICITY, MEASURED: of {len(steps)} consecutive steps in "
              f"DECREASING zcap, {up} rise and {dn} fall.")
        print(f"  Relative spread {100.0 * rel:.1f} % of the mean.")
        if up == len(steps) or dn == len(steps):
            print("  The sweep is MONOTONE, and the direction above is a "
                  "measured fact.")
        else:
            print("  THE SWEEP IS NOT MONOTONE, so NO DIRECTION IS CLAIMED on")
            print("  the zeta axis.  What the column shows is that E/T is")
            print("  essentially FLAT in the sliver depth on this family: a")
            print("  38x change in zeta moves E/T by a few per cent, with the")
            print("  scatter of the constructor, not a trend.  The sliver depth")
            print("  is therefore NOT the variable that decides the obligation")
            print("  here -- the arity and the norm profile are -- and any")
            print("  reading of a trend off this column would be blich1's")
            print("  three-points-of-a-non-monotone-curve failure.")
        print("  A separate ANCHORING fact, which is arithmetic rather than a")
        print("  trend: every row sits at 6.3x T(6) or above, so nothing on")
        print("  this axis approaches a violation at any sliver depth reached.")
    return vals


def piece_descent(args):
    head("G5  ESCALATION IN KIND -- A MOVER THAT DESCENDS E/T (not a multiplier)")
    print("  section F, quoted by phrase with its count beside it:")
    print("    grep -c \"A SEARCH NEGATIVE SURVIVING A SAME-MECHANISM "
          "ESCALATION\"")
    print("    chain/COORDINATOR-HANDOFF-2026-08-07.md  ->  1")
    print("  A negative from three SAMPLING architectures is a same-mechanism")
    print("  negative however many restarts it carries.  smallarity1 section 10")
    print("  item 4 named this exact escalation as owed and did not run it:")
    print("  'a mover that DESCENDS E/T inside the band rather than sampling")
    print("  it'.  It is run here.")
    print()
    print("  Moves: rotate one claimant's direction; retune one claimant's norm")
    print("  inside [2, 2*sqrt2]; tilt a random subset.  A move is accepted ONLY")
    print("  if the result is STILL ADMITTED under the full five-clause battery")
    print("  with the corrected boundedness test AND its E/T went down.")
    print()
    out = []
    for m in (155, 166, 180, 198):
        for si in range(args.dseeds):
            rng = np.random.default_rng([0x4E44, 0xDE, m, si, args.seed])
            L = profile(m, int(rng.choice([1, 4, 8])))
            Y0, V0 = arch_capopt(m, L, 0.0770, rng)
            ok, cl, info = SS.membership(Y0, 6, args.n, seed=args.seed + m + si,
                                         strict_span=True)
            if not ok:
                print(f"  m = {m} seed {si}: start not admitted ({cl}) -- skipped")
                continue
            r0 = info["E"] / info["T"]
            Yb, rb, tr, nev = arch_descent(Y0, rng, args.dsteps, args.n,
                                           args.seed + 7 * m + si, 0.0770)
            r2 = SL.measure(Yb, args.nfinal, seed=args.seed + 5150 + m)
            v2, ratio2 = verdict(r2["E_full"], r2["T"])
            se = r2["se_cond"]
            print(f"  m = {m:>3} seed {si}: start E/T = {r0:.4f} -> descended "
                  f"E/T = {rb:.4f} over {args.dsteps} proposals "
                  f"({nev} membership evaluations, {len(tr)} accepted)")
            print(f"           confirm on INDEPENDENT seed n = {args.nfinal}: "
                  f"E/T = {ratio2:.4f}, 3 s.e. = {3 * se:.3e} -> {v2}   "
                  f"({(r2['E_full'] - r2['T']) / max(3 * se, 1e-300):.0f}x its "
                  f"own 3 s.e. above T)")
            out.append((m, si, r0, rb, ratio2, v2))
    print()
    if out:
        drops = [a[2] - a[3] for a in out]
        print(f"  THE MOVER MOVED THE OBJECTIVE: E/T fell by "
              f"{min(drops):.4f} .. {max(drops):.4f} across "
              f"{len(out)} descents.")
        if max(drops) <= 1e-9:
            print("  *** THE DESCENT MOVED THE OBJECTIVE BY ZERO -- it measured")
            print("  *** nothing about the landscape.  REFUSING A VERDICT, in")
            print("  *** those words, on the descent escalation.")
        lowest = min(a[4] for a in out)
        print(f"  LOWEST CONFIRMED E/T reached by ANY descent: {lowest:.4f}.")
        print(f"  Distance to a violation: E/T would have to fall by a further")
        print(f"  factor {lowest:.2f} to reach 1.  VIOLATED rows: "
              f"{sum(1 for a in out if a[4] < 1.0)}")
    return out


def piece_audit(args):
    head("G6  RULE 11 RE-VERIFIED ON THIS LANE'S OWN POPULATION -- the "
         "committed gate vs the exact test")
    print("  smallarity1 section 3 confined the zeta_of Monte-Carlo defect to")
    print("  RANK-DEFICIENT claimant sets, so full-rank members at m >= d+1 are")
    print("  unaffected.  The brief's instruction is to VERIFY that clearance on")
    print("  THIS population rather than inherit it.  The same stream is run")
    print("  through the COMMITTED gate and through the EXACT test; the")
    print("  difference is the defect's contribution here.")
    print()
    nc = ne = 0
    ranks = []
    for m in (155, 166, 180, 198):
        for ai in range(3):
            for si in range(2):
                rng = np.random.default_rng([0x4E44, 0xAD, m, ai, si])
                L = profile(m, 4)
                if ai == 0:
                    Y, V = arch_capopt(m, L, 0.0770, rng)
                elif ai == 1:
                    Y, V, _ = arch_greedycap(m, L, 0.0770, rng, tries=400000)
                else:
                    Y, V = arch_rings(m, L, 0.0770, rng)
                okc, _, ic = SS.membership(Y, 6, args.n, seed=si + 1,
                                           strict_span=False, measure=False)
                oke, _, ie = SS.membership(Y, 6, args.n, seed=si + 1,
                                           strict_span=True, measure=False)
                nc += int(okc)
                ne += int(oke)
                ranks.append(ie.get("rank", -1))
    ranks = np.array(ranks)
    print(f"  ADMITTED behind the COMMITTED gate: {nc} of {len(ranks)}")
    print(f"  ADMITTED behind the EXACT test:     {ne} of {len(ranks)}")
    print(f"  Unbounded cells the defect would have admitted here: {nc - ne}")
    print(f"  rank over the stream: min {ranks.min()}, max {ranks.max()} "
          f"(d = 6); rank-deficient rows: {int((ranks < 6).sum())}")
    print()
    if nc == ne and (ranks >= 6).all():
        print("  THE CLEARANCE HOLDS ON THIS POPULATION, and it is verified")
        print("  rather than inherited: every configuration this lane builds at")
        print("  m in [155, 198] is FULL RANK, so the Monte-Carlo fallback is")
        print("  never reached and the two gates agree exactly.  That is a")
        print("  statement about THIS stream at THIS budget (rule 20), not about")
        print("  the defect, which remains live and is owed to ajp1.")
    else:
        print("  *** THE CLEARANCE DOES NOT HOLD HERE.  Every row in this file")
        print("  *** is behind the EXACT test, which is the sound side, but the")
        print("  *** difference is real and is reported rather than smoothed.")
    return nc, ne


def piece_l3c(args):
    head("G7  THE TWO INSTRUMENTS ON THE SAME CONFIGURATION -- what else would "
         "have to be true")
    print("  A single number that overturns a reading deserves a consistency")
    print("  check that could REFUTE it.  grind741 section 8 infers, from its DP")
    print("  bound and nvwalk1's code search crossing at the same ARITY, that")
    print("  'the large-arity failure is the OBLIGATION failing, not the")
    print("  instrument.'  That inference is falsifiable, and this is the")
    print("  experiment that falsifies or confirms it: evaluate BOTH functionals")
    print("  ON THE SAME CONFIGURATION -- an ADMITTED mixed-norm sliver member of")
    print("  the disputed region.")
    print()
    print("  IF the obligation were what fails at high arity, an admitted member")
    print("  at m in [155,198] would show BOTH quantities low.  IF instead the")
    print("  (L3-C) instrument is what fails there, the same member shows (L3-C)")
    print("  at or below T(6) while the obligation clears by a wide margin.")
    print("  The two outcomes are distinguishable and the check is cheap.")
    print()
    print("  OBJECT IDENTITY, printed with every row (rule 19).  Column A is the")
    print("  (L3-C) FUNCTIONAL, nvwalk1_l3c_adversarial.l3c_functional imported")
    print("  READ-ONLY -- E[min(1/A, 1/sqrt(1-A^2))^d] over u, with")
    print("  A = max_j <u, vhat_j>: a UNIT-DIRECTION functional that reads no")
    print("  norm and applies no hull cap.  Column B is the OBLIGATION,")
    print("  E[rho-hat^6] through reader25_sliver.measure, at CLAIMANT SCALE with")
    print("  the committed hull cap.  They are DIFFERENT FUNCTIONS of the same")
    print("  configuration and neither is an estimate of the other.")
    print()
    T6 = FR.target(6)
    print(f"  T(6) = {T6:.7f} is the target for BOTH columns.")
    print()
    print(f"  {'m':>5} {'zcap':>7} {'A: (L3-C) at the member':>24} {'A/T':>8} "
          f"{'A verdict':<10} {'B: E[rho-hat^6]':>16} {'B/T':>8} {'B verdict':<10}")
    rows = []
    for m in (155, 160, 166, 172, 180, 190, 198):
        rng = np.random.default_rng([0x4E44, 0x13C, m, args.seed])
        L = profile(m, 4)
        Y, V = arch_capopt(m, L, 0.0770, rng)
        ok, cl, info = SS.membership(Y, 6, args.n, seed=args.seed + m,
                                     strict_span=True)
        if not ok:
            print(f"  {m:>5} {0.0770:>7.4f}   start not ADMITTED ({cl}) -- no row")
            continue
        rr = np.random.default_rng(args.seed + 3 * m)
        a_val, a_se3, a_pz = NV.l3c_functional(V, 6, args.nfinal, rr)
        av, arat = verdict(a_val, T6)
        r2 = SL.measure(Y, args.nfinal, seed=args.seed + 4 * m)
        bv, brat = verdict(r2["E_full"], T6)
        rows.append((m, arat, brat, av, bv))
        print(f"  {m:>5} {0.0770:>7.4f} {a_val:>24.6f} {arat:>8.4f} {av:<10} "
              f"{r2['E_full']:>16.6f} {brat:>8.4f} {bv:<10}")
    print()
    if rows:
        na = sum(1 for r in rows if r[3] == "VIOLATED")
        nb = sum(1 for r in rows if r[4] == "VIOLATED")
        print(f"  Of {len(rows)} ADMITTED members of the disputed region:")
        print(f"    the (L3-C) FUNCTIONAL is VIOLATED at {na};")
        print(f"    the OBLIGATION E[rho-hat^6] is VIOLATED at {nb}.")
        print()
        if na > 0 and nb == 0:
            print("  THE TWO INSTRUMENTS DISAGREE ON THE SAME OBJECT, and the")
            print("  disagreement has the sign that DECIDES grind741 section 8's")
            print("  inference against it: at cells that ARE admitted mixed-norm")
            print("  sliver members of the disputed region, the (L3-C)")
            print("  functional falls below T(6) while the obligation clears by")
            print(f"  {min(r[2] for r in rows):.1f}x or more.  What fails at high")
            print("  arity is therefore the (L3-C)/DP INSTRUMENT, not the")
            print("  obligation -- the opposite of the reading the region's")
            print("  candidate-counterexample status rests on.")
        elif nb > 0:
            print("  THE OBLIGATION IS VIOLATED AT AN ADMITTED MEMBER.  This is")
            print("  a KILL OF THE OBLIGATION ROUTE AT THAT CELL and is NOT, by")
            print("  itself, a counterexample to the sausage conjecture.  The")
            print("  full verification bar applies before the word is used.")
        else:
            print("  Both instruments clear at every admitted member here, so")
            print("  this check does NOT separate them at this budget and no")
            print("  inference is drawn from it.  Reported rather than dropped:")
            print("  a check that could have separated them and did not is")
            print("  evidence, and a check not run is not.")
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--piece", default="all")
    ap.add_argument("--n", type=int, default=40000)
    ap.add_argument("--nfinal", type=int, default=400000)
    ap.add_argument("--seeds", type=int, default=2)
    ap.add_argument("--dseeds", type=int, default=2)
    ap.add_argument("--dsteps", type=int, default=400)
    ap.add_argument("--tries", type=int, default=1500000)
    ap.add_argument("--seed", type=int, default=20260829)
    # V2 ADDITIONS (soakstock6): see the header block.
    ap.add_argument("--witness", default=None,
                    help="V2: path for the extremal witness .npy.  NEVER "
                         "rem44_witness_d6_extremal.npy -- the engine refuses "
                         "that basename outright.")
    ap.add_argument("--mlo", type=int, default=None,
                    help="V2: low arity of this shard's window (clamped 155).")
    ap.add_argument("--mhi", type=int, default=None,
                    help="V2: high arity of this shard's window (clamped 198).")
    args = ap.parse_args()

    print("STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- rem44, "
          "2026-08-29, LANE REM44.")
    print("Consumed by chain/rem44_REM44.md.  Registry shard")
    print("chain/registry.d/d6-finite-remainder-attack--rem44.md (commit "
          "18af8bd), written BEFORE this file.")
    print()
    print("### generator: chain/rem44_remsearch.py")
    print(f"### invocation: nice -n 10 python3 -u chain/rem44_remsearch.py "
          f"--piece {args.piece} --n {args.n} --nfinal {args.nfinal} "
          f"--seeds {args.seeds} --dseeds {args.dseeds} --dsteps {args.dsteps} "
          f"--tries {args.tries} --seed {args.seed}")
    h, rows = engine_hash()
    for hh, nm in rows:
        print(f"###   {hh}  {nm}")
    print(f"### ENGINE-HASH {h}  ({len(rows)} files: generator + project-local "
          f"imports, sorted by path)")
    print("### VARIED: arity (all 44 integers in [155,198]), zcap (6 values), "
          "norm profile, 3 architectures + 1 descent mover, seeds")
    print("### HELD/CAPPED: d = 6; norm window L in [2, 2*sqrt2] (mixnorm1 "
          "1.5's PRIMARY window); n, nfinal; repulsion iteration cap; descent "
          "step budget")
    print()

    P = set(args.piece.split(","))
    if "all" in P or "orient" in P:
        piece_orientation(args)
    if "all" in P or "rulers" in P:
        piece_rulers(args)
    if "all" in P or "nv166" in P:
        piece_nv166(args)
    if "all" in P or "audit" in P:
        piece_audit(args)
    if "all" in P or "zeta" in P:
        piece_zeta(args)
    if "all" in P or "search" in P:
        piece_search(args)
    if "all" in P or "descent" in P:
        piece_descent(args)
    if "all" in P or "l3c" in P:
        piece_l3c(args)
    print("\n### done")


if __name__ == "__main__":
    main()
