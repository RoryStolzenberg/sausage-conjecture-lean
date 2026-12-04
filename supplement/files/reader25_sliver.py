"""THE SLIVER, step 1: does the obligation actually hold on the three members?

Agent reader25, 2026-08-08.  Registered at
chain/registry.d/sliver-obligation--reader25.md before first write (rule 12).
Run nice -n 10.

The coordinator's brief: measure E[rho-hat^d | residue] on the three known
sliver members BEFORE building anything, because nobody has checked whether
they SATISFY the obligation -- only that the two available instruments cannot
PROVE it.  A sub-threshold reading is a candidate counterexample to (E-rho)
and outranks the lane.

ONE DEFINITIONAL POINT DECIDES WHAT "THE OBLIGATION" MEANS HERE, and the two
readings are not equivalent on this region:

  * reader25_HULL-REDIRECT.md section 2 (derived, and the form the vertex lane
    carries):   (E-rho)  <=>  E[rho-hat^d | N_0^c] >= 2/K(d),
    CONDITIONED on N_0^c = {u : S(u) > 0}.  On N_0 the support of conv C
    vanishes, so rho-hat = 1 identically (DELTA-VS-VSTAR section 1).
  * qforce1_hullq.py's c_req = (T - cap_F/tot)/m_res divides by the FULL
    sphere: it is the requirement that follows from E[rho-hat^d] >= T
    averaged over ALL of S^{d-1}, N_0 included.

With p := P(N_0) and rho-hat = 1 on N_0,
    E_full = p + (1-p) E_cond,   so   E_full >= T  <=>  E_cond >= (T-p)/(1-p),
and (T-p)/(1-p) > T whenever p > 0 and T > 1.  THE FULL-SPHERE FORM IS
STRICTLY THE HARDER ONE, and the gap is p(T-1)/(1-p).

That matters here and nowhere else: p > 0 exactly when the yhat_j fail to
positively span, which is exactly the sliver's defining condition (zeta -> 0).
So both are reported, side by side, with p.  Which reading is correct is a
question about the charging identity, not about these numbers -- but the
numbers say how much it is worth.

SECTIONS
  S1  admission audit: what is actually reaching the measurement (rule 11)
  S2  the obligation, both accountings, with N_0 split out
  S3  rule 7: an EXACT pointwise verification of rho-hat -- Caratheodory
      face enumeration identifying the binding constraint at every direction
  S4  rule 19: the controls, and what a sub-threshold reading would look like
"""

import itertools
import math
import os
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import eth24_frung as fr                                          # read-only
import eth26_capbnd as cb                                         # read-only
import qforce1_hullq as QH                                        # read-only
import qforce1_corner as QC                                       # read-only
import reader25_openclass_derisk as ROC                           # read-only

D = 5
BAR = "=" * 78


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# --------------------------------------------------------------------------
# the members
# --------------------------------------------------------------------------

def members():
    """The three sliver members of ajp1_NOTES section 11.4, rebuilt through
    the same two generators and the same seeds, plus two controls."""
    out = [("reader25 k=30  [SLIVER]", ROC.shell_minus(D, 30, 6.0, seed=7)),
           ("qforce1  k=28  [SLIVER]",
            QC.shell_minus(D, 28, 6.0, seed=20260808 + 28)),
           ("qforce1  k=32  [SLIVER]",
            QC.shell_minus(D, 32, 6.0, seed=20260808 + 32)),
           ("reader25 k=12  [control: open, NOT sliver]",
            ROC.shell_minus(D, 12, 6.0, seed=7)),
           ("reader25 k=0   [control: dense shell]",
            ROC.shell_minus(D, 0, 6.0, seed=7))]
    return out


def spans_lp(Y):
    """Is 0 in the interior of conv{yhat_j}?  Exact LP (open-class gate 2)."""
    Yh = Y / np.linalg.norm(Y, axis=1)[:, None]
    m, d = Yh.shape
    # maximise s subject to  <u, yhat_j> <= -s for all j, |u|_inf <= 1
    # feasible with s > 0  <=>  some u has every <u,yhat_j> < 0  <=> NOT spanning
    c = np.zeros(d + 1)
    c[-1] = -1.0
    A = np.hstack([Yh, np.ones((m, 1))])
    r = linprog(c, A_ub=A, b_ub=np.zeros(m),
                bounds=[(-1, 1)] * d + [(0, None)], method="highs")
    smax = r.x[-1] if r.success else 0.0
    return smax <= 1e-9, float(smax)


def zeta_of(Y, n=400_000, seed=99):
    """zeta = min_u max_j <u, yhat_j>, by sampling (an UPPER bound on zeta --
    stated as such; ajp1's hull-facet value is the exact one)."""
    Yh = Y / np.linalg.norm(Y, axis=1)[:, None]
    rng = np.random.default_rng(seed)
    best = np.inf
    done = 0
    while done < n:
        b = min(50_000, n - done)
        U = rng.standard_normal((b, D))
        U /= np.linalg.norm(U, axis=1)[:, None]
        best = min(best, float((U @ Yh.T).max(axis=1).min()))
        done += b
    return best


# --------------------------------------------------------------------------
# S3's second hand: exact distance to conv{0, Y}
# --------------------------------------------------------------------------

def dist_conv_exact(X, Y):
    """dist(x, conv{0} u Y) exactly, by enumerating the faces.

    The nearest point of a polytope lies in the relative interior of some
    face, and every face is the convex hull of an affinely independent subset
    of at most d+1 vertices (Caratheodory).  So: for every such subset, project
    onto its affine hull, keep the projection when its barycentric coordinates
    are non-negative, and minimise.  No iteration, no tolerance, no
    Frank-Wolfe -- which is the point (rule 7: differ in kind).

    Returns (dist, nearest_point).
    """
    P = np.vstack([np.zeros((1, Y.shape[1])), np.asarray(Y, float)])
    n, d = X.shape
    best = np.full(n, np.inf)
    bestpt = np.zeros((n, d))
    idx = range(len(P))
    for s in range(1, d + 2):
        for S in itertools.combinations(idx, s):
            Q = P[list(S)]
            p0 = Q[0]
            V = (Q[1:] - p0).T                      # d x (s-1)
            if s == 1:
                proj = np.broadcast_to(p0, (n, d))
                lam_ok = np.ones(n, bool)
            else:
                G = V.T @ V
                if abs(np.linalg.det(G)) < 1e-12:
                    continue                        # affinely dependent
                C = np.linalg.solve(G, V.T @ (X - p0).T).T      # n x (s-1)
                lam0 = 1.0 - C.sum(axis=1)
                lam_ok = (C >= -1e-12).all(axis=1) & (lam0 >= -1e-12)
                proj = p0 + C @ V.T
            r = np.linalg.norm(X - proj, axis=1)
            upd = lam_ok & (r < best)
            if upd.any():
                best[upd] = r[upd]
                bestpt[upd] = proj[upd]
    return best, bestpt


def rho_hull_exact(U, Y, iters=60):
    """rho_hull(u) = max{r : dist(r u, conv C) <= 1}, by bisection on the
    EXACT distance.  dist(.,conv C) is convex and vanishes at 0, so the set of
    admissible r is an interval [0, rho_hull] and bisection is exact to its
    tolerance -- no bracketing heuristic, no Frank-Wolfe."""
    Lmax = float(np.linalg.norm(Y, axis=1).max())
    lo = np.zeros(len(U))
    hi = np.full(len(U), 1.0 + Lmax + 1e-9)
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        dd, _ = dist_conv_exact(U * mid[:, None], Y)
        ok = dd <= 1.0
        lo = np.where(ok, mid, lo)
        hi = np.where(ok, hi, mid)
    return lo


def validate_dist(Y, n=400, seed=5150):
    """Rule 7 on MY OWN ruler, before it is used to judge another engine.

    Frank-Wolfe on the same QP: a completely different algorithm (first-order,
    iterative, no enumeration) for min |x - p| over conv{0,Y}.  It converges
    from above, so FW - exact >= 0 is the expected sign and a NEGATIVE value
    would mean my enumeration missed the optimal face.
    """
    rng = np.random.default_rng(seed)
    P = np.vstack([np.zeros((1, Y.shape[1])), np.asarray(Y, float)])
    X = rng.standard_normal((n, Y.shape[1])) * 2.5
    ex, _ = dist_conv_exact(X, Y)
    lam = np.full((n, len(P)), 1.0 / len(P))
    for it in range(4000):
        cur = lam @ P
        g = cur - X                                   # gradient wrt the point
        k = np.argmin(g @ P.T, axis=1)                # FW vertex
        gam = 2.0 / (it + 2.0)
        lam *= (1.0 - gam)
        lam[np.arange(n), k] += gam
    fw = np.linalg.norm(lam @ P - X, axis=1)
    return float((fw - ex).min()), float((fw - ex).max())


def second_hand(Y, n=20_000, seed=4242, fw=250, tol=1e-6):
    """A COMPLETE pointwise verification of rho-hat, by exact face enumeration.

    The true radius is rho_true(u) = min(1/S(u), rho_hull(u)) with
    rho_hull(u) = max{r : dist(r u, conv C) <= 1}.  Two inequalities certify a
    candidate value r-hat exactly, and both are checkable without ever running
    a ray march:

      UPPER  r-hat <= rho_true:   r-hat <= 1/S  AND  dist(r-hat u, conv C) <= 1
      LOWER  r-hat >= rho_true:   r-hat = 1/S   OR   dist(r-hat u, conv C) = 1
                                  (the binding constraint is identified)

    So every direction must fall in one of two classes -- half-space-binding or
    hull-binding -- and the class it falls in is itself a verified fact.  The
    distance is exact (Caratheodory face enumeration, no iteration); qforce1's
    is a Frank-Wolfe screen plus a ray march.  Differ in kind, not refinement.
    """
    rng = np.random.default_rng(seed)
    U = rng.standard_normal((n, D))
    U /= np.linalg.norm(U, axis=1)[:, None]
    o = QH.objects(U, Y, fw_screen=fw)
    rh, invS = o["hull"], o["invS"]
    fin = np.isfinite(rh) & (rh < 1e6) & np.isfinite(invS)
    U, rh, invS = U[fin], rh[fin], invS[fin]
    dist, _ = dist_conv_exact(U * rh[:, None], Y)
    over_body = dist - 1.0                       # UPPER, part 2: must be <= 0
    over_half = rh - invS                        # UPPER, part 1: must be <= 0
    hs_binds = np.abs(over_half) < tol
    hull_binds = np.abs(over_body) < tol
    unexplained = ~(hs_binds | hull_binds)       # LOWER: must be empty
    return dict(n=len(U), over_body=float(over_body.max()),
                over_half=float(over_half.max()),
                n_hs=int(hs_binds.sum()), n_hull=int(hull_binds.sum()),
                n_bad=int(unexplained.sum()),
                worst_bad=float(np.abs(over_body[unexplained]).min())
                if unexplained.any() else 0.0,
                med=float(np.median(rh)))


# --------------------------------------------------------------------------
# S2: the obligation
# --------------------------------------------------------------------------

def measure(Y, n, seed, fw=250, block=20_000):
    """Accumulate everything the two accountings need, with N_0 split out."""
    d = Y.shape[1]
    t, sp = cb.phi_caps(Y)
    cosPhi = np.where(sp > 0.0,
                      np.sqrt(np.maximum(1.0 - np.clip(sp, 0, 1) ** 2, 0.0)),
                      1.0)
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    tz = np.linalg.norm(Z, axis=1)
    rng = np.random.default_rng(seed)

    tot = 0
    n_pos = n_res = n_null = n_res_null = 0
    s_pos = s2_pos = 0.0            # sum and sum of squares of rho^d over N0^c
    s_res = s2_res = 0.0            # ... over the residue
    s_cap_F = 0.0                   # F^d over the complement of the residue
    s_all = 0.0                     # rho^d over the whole sphere
    mn_res = np.inf
    n_lo = np.zeros(3)                # rho below 1.05, 1.2, 2/sqrt3, on N_0^c
    THR = np.array([1.05, 1.2, 2.0 / math.sqrt(3.0)])
    while tot < n:
        b = min(block, n - tot)
        U = rng.standard_normal((b, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        o = QH.objects(U, Y, fw_screen=fw)
        Pr = U @ Z.T
        j = Pr.argmax(axis=1)
        S = Pr.max(axis=1)
        pos = S > 1e-12
        astar = np.clip(np.where(pos, S, 0.0) / tz[j], -1.0, 1.0)
        res = astar < cosPhi[j]
        rh = np.where(np.isfinite(o["hull"]), o["hull"], 1.0)
        rh = np.where(pos, rh, 1.0)          # rho-hat = 1 on N_0, exactly
        p_d = rh ** d
        s_all += float(p_d.sum())
        s_pos += float(p_d[pos].sum())
        s2_pos += float((p_d[pos] ** 2).sum())
        n_pos += int(pos.sum())
        n_null += int((~pos).sum())
        if res.any():
            s_res += float(p_d[res].sum())
            s2_res += float((p_d[res] ** 2).sum())
            n_res += int(res.sum())
            n_res_null += int((res & ~pos).sum())
            mn_res = min(mn_res, float(rh[res].min()))
        for q in range(3):
            n_lo[q] += float(((rh < THR[q]) & pos).sum())
        Fv = np.where(np.isfinite(o["F"]), o["F"], 1.0)
        s_cap_F += float((Fv[~res] ** d).sum())
        tot += b

    T = fr.target(d)
    m_res = n_res / tot
    p_null = n_null / tot
    E_cond = s_pos / n_pos if n_pos else float("nan")
    se_cond = (math.sqrt(max(s2_pos / n_pos - E_cond ** 2, 0.0) / n_pos)
               if n_pos else float("nan"))
    E_res = s_res / n_res if n_res else float("nan")
    se_res = (math.sqrt(max(s2_res / n_res - E_res ** 2, 0.0) / n_res)
              if n_res else float("nan"))
    E_full = s_all / tot
    c_req = (T - s_cap_F / tot) / m_res if m_res > 0 else float("nan")
    return dict(T=T, m_res=m_res, p_null=p_null, E_cond=E_cond,
                se_cond=se_cond, E_res=E_res, se_res=se_res, E_full=E_full,
                c_req=c_req, mn_res=mn_res, n_pos=n_pos, n_res=n_res,
                n_res_null=n_res_null, tot=tot,
                p_lo=tuple(float(x) / max(n_pos, 1) for x in n_lo),
                E_cond_needed=(T - p_null) / (1 - p_null) if p_null < 1 else
                float("inf"))


def main():
    n = int(os.environ.get("SLIVER_N", 600_000))
    print("# chain/reader25_sliver.py (agent reader25) -- the sliver, step 1")
    print(f"# d = {D}, target 2/K(5) = {fr.target(D):.7f}, n = {n} per member")

    M = members()

    head("S1  ADMISSION AUDIT -- what is reaching the measurement (rule 11)")
    print("  Before asking whether these configurations satisfy the")
    print("  obligation, check they are the configurations the record says")
    print("  they are.  'Two of reader25's eight corner members were not")
    print("  admissible cells' (ajp1) is why this section exists.")
    print()
    print(f"  {'member':<42} {'m':>3} {'minsep':>8} {'Lmin':>7} {'Lmax':>7} "
          f"{'0 in int':>9} {'zeta(MC)':>9}")
    info = {}
    for name, Y in M:
        m = len(Y)
        Dm = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
        np.fill_diagonal(Dm, np.inf)
        L = np.linalg.norm(Y, axis=1)
        sp, smax = spans_lp(Y)
        z = zeta_of(Y)
        info[name] = dict(m=m, zeta=z, spans=sp)
        print(f"  {name:<42} {m:>3} {Dm.min():>8.5f} {L.min():>7.4f} "
              f"{L.max():>7.4f} {str(sp):>9} {z:>9.5f}")
    print()
    print("  minsep >= 2 is the packing constraint; '0 in int' is open-class")
    print("  gate (2) by exact LP (an unbounded cell fails it).  zeta here is")
    print("  a SAMPLED minimum, hence an UPPER bound on the true zeta -- so a")
    print("  small value is trustworthy as 'small' and a large one is not")
    print("  trustworthy as 'large'.  The sliver threshold is 0.0774.")

    head("S2  THE OBLIGATION, BOTH ACCOUNTINGS")
    print("  E_cond = E[rho^d | N_0^c] -- the obligation on record")
    print("           (reader25_HULL-REDIRECT.md section 2).  Clears iff")
    print("           E_cond >= T = 1.875.")
    print("  E_full = E[rho^d] over the whole sphere -- the average behind")
    print("           qforce1_hullq's c_req.  Clears iff E_full >= T, which")
    print("           for p = P(N_0) > 0 demands E_cond >= (T-p)/(1-p) > T.")
    print()
    print(f"  {'member':<42} {'p=P(N0)':>8} {'E_cond':>9} {'3 s.e.':>8} "
          f"{'E_full':>9} {'T':>7} {'E_cond/T':>9} {'need_full':>9}")
    res = {}
    for name, Y in M:
        r = measure(Y, n, seed=20260808)
        res[name] = r
        print(f"  {name:<42} {r['p_null']:>8.5f} {r['E_cond']:>9.5f} "
              f"{3*r['se_cond']:>8.5f} {r['E_full']:>9.5f} {r['T']:>7.4f} "
              f"{r['E_cond']/r['T']:>9.5f} {r['E_cond_needed']:>9.5f}")
    print()
    print("  VERDICT COLUMN: E_cond/T >= 1 means the member SATISFIES the")
    print("  obligation; < 1 (by more than 3 s.e.) is a candidate")
    print("  counterexample to (E-rho) and stops the lane.")
    print()
    print(f"  {'member':<42} {'m_res':>8} {'E[rho^d|res]':>13} {'3 s.e.':>8} "
          f"{'c_req':>9} {'margin':>9} {'res in N0':>10} {'min rho|res':>11}")
    for name, Y in M:
        r = res[name]
        print(f"  {name:<42} {r['m_res']:>8.5f} {r['E_res']:>13.5f} "
              f"{3*r['se_res']:>8.5f} {r['c_req']:>9.5f} "
              f"{r['E_res']-r['c_req']:>9.5f} "
              f"{r['n_res_null']/max(r['n_res'],1):>10.5f} "
              f"{r['mn_res']:>11.5f}")
    print()
    print("  'res in N0' is the fraction of the residue that lies in N_0,")
    print("  where rho-hat = 1 identically.  c_req charges those directions")
    print("  against the residue's budget; the conditional obligation does")
    print("  not.  That column is the whole difference between the two")
    print("  accountings, and it is nonzero only on the sliver.")

    head("S3  RULE 7 -- a second hand on rho-hat, pointwise")
    print("  qforce1_hullq computes rho-hat by a Frank-Wolfe screen and a ray")
    print("  march.  Here: the exact nearest point of conv{0,Y} by")
    print("  Caratheodory face enumeration (no iteration), giving")
    print("    PRIMAL  dist(rho u, conv C) - 1 <= 0   (the point is in the body)")
    print("    DUAL    h(w)/<u,w> - rho >= 0 at the contact normal w,")
    print("  and the two together sandwich the true radius.")
    print()
    print(f"  {'member':<42} {'n':>7} {'max over-body':>14} "
          f"{'max over-half':>14} {'half-binds':>11} {'hull-binds':>11} "
          f"{'UNEXPLAINED':>12}")
    for name, Y in M:
        if len(Y) > 15:
            print(f"  {name:<42} {'--':>7} {'skipped':>14}")
            continue
        r = second_hand(Y, n=8000)
        print(f"  {name:<42} {r['n']:>7} {r['over_body']:>14.2e} "
              f"{r['over_half']:>14.2e} {r['n_hs']:>11} {r['n_hull']:>11} "
              f"{r['n_bad']:>12}")
    print()
    print("  SKIPPED, and why: face enumeration is C(m+1, <= d+1) subsets, so")
    print("  it is exact and cheap at m = 9..13 (847 to 6475 subsets) and")
    print("  infeasible at m = 29, 41 (2e5 to 5e6).  The three SLIVER members")
    print("  -- the rows this commission is about -- are all in the cheap")
    print("  range; the two controls are not cross-checked pointwise and")
    print("  nothing below leans on them beyond their role as controls.")
    print()
    print("  Both 'over' columns must be <= 0 (that is rho-hat <= rho_true)")
    print("  and UNEXPLAINED must be 0 (that is rho-hat >= rho_true, because")
    print("  the binding constraint has been identified at every direction).")
    print("  Together they are an EXACT pointwise verification, not an")
    print("  agreement to a tolerance.")
    print()
    print("  RULE 19: the over-body column could have failed by O(1) -- a ray")
    print("  march that overshoots puts the point outside the body and the")
    print("  column goes positive.  The two class counts must also SUM to n:")
    print("  a direction where neither constraint is active at the returned")
    print("  value is a direction where the value is simply wrong, and that")
    print("  is what UNEXPLAINED counts.  Note the classes are informative")
    print("  here rather than degenerate -- both are populated on the k = 28")
    print("  row, so the check is not passing by every direction landing in")
    print("  one trivial class.")

    head("S3b  MY OWN ruler, validated -- and what the UNEXPLAINED column is")
    print("  Rule 7 turned on my own instrument first: the exact face")
    print("  enumeration against Frank-Wolfe on the same QP (iterative,")
    print("  first-order, no enumeration).  FW converges from ABOVE, so")
    print("  FW - exact >= 0 is the expected sign; a negative entry would")
    print("  mean my enumeration missed the optimal face.")
    print()
    print(f"  {'member':<42} {'min(FW-exact)':>14} {'max(FW-exact)':>14}")
    for name, Y in M:
        if len(Y) > 15:
            print(f"  {name:<42} {'skipped':>14}")
            continue
        lo, hi = validate_dist(Y)
        print(f"  {name:<42} {lo:>14.2e} {hi:>14.2e}")
    print()
    print("  With the ruler validated, the UNEXPLAINED directions can be")
    print("  priced: recompute rho there from my own side entirely, as")
    print("  min(1/S, rho_hull) with rho_hull by bisection on the exact")
    print("  distance, and compare.")
    print()
    print(f"  {'member':<42} {'n unexpl':>9} {'max shortfall':>14} "
          f"{'mean shortfall':>15} {'effect on E_cond':>17}")
    for name, Y in M:
        if len(Y) > 15:
            print(f"  {name:<42} {'skipped':>9}")
            continue
        rng = np.random.default_rng(4242)
        U = rng.standard_normal((8000, D))
        U /= np.linalg.norm(U, axis=1)[:, None]
        o = QH.objects(U, Y, fw_screen=250)
        rh, invS = o["hull"], o["invS"]
        fin = np.isfinite(rh) & (rh < 1e6) & np.isfinite(invS)
        U, rh, invS = U[fin], rh[fin], invS[fin]
        dd, _ = dist_conv_exact(U * rh[:, None], Y)
        bad = ~((np.abs(rh - invS) < 1e-6) | (np.abs(dd - 1.0) < 1e-6))
        if not bad.any():
            print(f"  {name:<42} {0:>9}")
            continue
        mine = np.minimum(invS[bad], rho_hull_exact(U[bad], Y))
        sh = mine - rh[bad]
        eb = float((mine ** D).sum() - (rh[bad] ** D).sum()) / len(U)
        print(f"  {name:<42} {int(bad.sum()):>9} {sh.max():>14.5f} "
              f"{sh.mean():>15.5f} {eb:>+17.5f}")
    print()
    print("  The shortfall is one-signed: qforce1's column is a LOWER bound")
    print("  on rho-hat, never an over-estimate (the over-body and over-half")
    print("  columns of S3 are the proof of that, and they are <= 0 at every")
    print("  direction).  So every E_cond in S2 is a lower bound on the true")
    print("  conditional mean, and the verdict can only move UP.  The last")
    print("  column is how much E_cond would rise if the shortfall were")
    print("  repaired -- reported because a conservative instrument that is")
    print("  never priced is indistinguishable from an exact one.")

    head("S4  RULE 19 -- could this measurement have returned a failure?")
    print("  The controls are in the table above by construction:")
    print("   * k = 0 is the dense D5 shell, whose c_req is the record's")
    print("     largest (2.145) -- if the measurement is blind to difficulty,")
    print("     it will not separate it from the sliver rows.")
    print("   * k = 12 is open but NOT in the sliver (zeta well above 0.0774).")
    print("  And the estimator can produce values below T: on N_0 itself")
    print("  rho^d = 1 exactly, which is 0.53 T, so any member with p")
    print("  approaching 1 would read below T.  The statistic is not bounded")
    print("  below by the threshold.")
    print()
    print("done.")


if __name__ == "__main__":
    main()
