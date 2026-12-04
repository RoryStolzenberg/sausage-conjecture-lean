#!/usr/bin/env python3
"""STATUS: LIVE -- crown1_rank.py, LANE CROWN1 (agent crown1, Opus 5, 2026-09-17).

THE SIX-POINT FACT, COMPUTED RATHER THAN ASSERTED, and what it does and does not forbid.

extremal2 sec 2.3 gives the reason its route cannot close (5,6)@41.41 deg at censuses (1,1,4) and
(2,0,4): "every 5-sub-code floor loses the sixth claimant's exclusive region above 40 deg, which
is a SIX-POINT fact (the rank obstruction)".  The underlying object is the ALL-FLOORS GRAM `LIM`
-- every pair simultaneously at its species pair floor.  extremal1's Lemma C / extremal2's Lemma
C-prime contract a sub-code of k <= d points to a target by moving its Gram along the segment
(1-t)M + tL, which is realisable on S^{d-1} because a k x k matrix has rank <= k <= d.  At k = 6
in R^5 that argument is unavailable: a 6 x 6 correlation matrix can have rank 6.

This file computes three things the claim rests on, none of which was on the record:

  A. For EVERY norm census of the cell, the eigenvalues and rank of the all-floors Gram, and
     whether it is realisable in R^5.  A census whose LIM has rank <= 5 admits the tight
     six-point target outright and is NOT blocked by the rank obstruction.

  B. For each 5-subset of each blocking census, the same question for the sub-code the route
     actually uses -- so "the sub-code target exists" is a checked statement.

  C. THE DISTINCTION THE ROUTE'S OBITUARY MISSES.  A Csikos contraction target does NOT have to
     be a class member: it only has to DOMINATE the member's Gram (cosines at or above it, i.e.
     angles at or below it), be realisable on S^{d-1}, and have distinct points.  Rank-5 targets
     dominating LIM exist in abundance -- any six vectors in R^5 pairwise closer than the floors.
     So the object that decides the six-point route is not "does a target exist" but
          B6(x) := max { sigma(union of x-caps at L) : L six unit vectors in R^5, <L_i,L_j> >= LIM_ij },
     the best union any six-point contraction target can have.  This file computes B6(x) at every
     grid decade and prints it against the class envelope, so the route's ceiling is a number.
     What remains missing even at B6 is named in the output: a monotone path in (S^4)^6, which
     the Gram-linear construction does not supply at k = d + 1.

Run:  python3 -u chain/crown1_rank.py [nproc]
"""
import sys, os, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import crown1_lib as K
import cover5a_floor as C5          # READ-ONLY
import extremal1_lib as L1          # READ-ONLY
import extremal2_lib as X           # READ-ONLY

D, M, GD = 5, 6, 41.4096
BLOCKERS = [(1, 1, 4), (2, 0, 4)]
XS = (25.0, 30.0, 35.0, 40.0, 45.0, 50.0, 55.0, 60.0, 70.0, 80.0)


def censuses(m):
    out = []
    for kT in range(1, m + 1):
        for kM in range(0, m - kT + 1):
            out.append((kT, kM, m - kT - kM))
    return out


def lim_matrix(cell):
    L = np.array(cell.LIM, dtype=float)
    np.fill_diagonal(L, 1.0)
    return L


def spectrum(L):
    ev = np.linalg.eigvalsh(L)
    tol = 1e-10 * max(1.0, float(np.max(np.abs(ev))))
    rank = int(np.sum(ev > tol))
    return ev, rank, float(ev[0])


# ---------------------------------------------------------------- part C: the best target
def _target_constraints(LIM, m, d):
    cons = []
    for kk in range(m):
        cons.append({"type": "eq",
                     "fun": (lambda f, kk=kk: f[kk * d:(kk + 1) * d] @ f[kk * d:(kk + 1) * d] - 1.0),
                     "jac": (lambda f, kk=kk: np.concatenate([np.zeros(kk * d), 2 * f[kk * d:(kk + 1) * d],
                                                              np.zeros((m - kk - 1) * d)]))})
    for i in range(m):
        for j in range(i + 1, m):
            # DOMINATION, the reverse of the class constraint: <v_i, v_j> >= LIM_ij.
            def fun(f, i=i, j=j):
                return f[i * d:(i + 1) * d] @ f[j * d:(j + 1) * d] - LIM[i, j]

            def jac(f, i=i, j=j):
                g = np.zeros(m * d)
                g[i * d:(i + 1) * d] = f[j * d:(j + 1) * d]
                g[j * d:(j + 1) * d] = f[i * d:(i + 1) * d]
                return g
            cons.append({"type": "ineq", "fun": fun, "jac": jac})
    return cons


def best_target(LIM, xdeg, d, m, rng, n_start=6,
                stages=((100000, 0.02, 120), (300000, 0.005, 60), (600000, 0.002, 30))):
    """max sigma(union of x-caps) over six unit vectors in R^d pairwise DOMINATING LIM."""
    from scipy.optimize import minimize
    cons = _target_constraints(LIM, m, d)
    cx = math.cos(math.radians(xdeg))
    best, bestE = -1.0, None
    for st in range(n_start):
        E = rng.normal(size=(m, d))
        E /= np.linalg.norm(E, axis=1, keepdims=True)
        # start from a heavily contracted configuration, which is feasible
        E = 0.15 * E + np.array([1.0] + [0.0] * (d - 1))
        E /= np.linalg.norm(E, axis=1, keepdims=True)
        for (n, eps, it) in stages:
            U = rng.normal(size=(n, d))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            sm = X.Smooth(U, cx, eps, m, d)

            def fg(f):
                v, g = sm.value_grad(f)
                return -v, -g
            r = minimize(fg, E.ravel(), jac=True, method="SLSQP", constraints=cons,
                         options={"maxiter": it, "ftol": 1e-12})
            E = r.x.reshape(m, d)
            E /= np.linalg.norm(E, axis=1, keepdims=True)
        Gm = E @ E.T
        worst = float(np.min((Gm - LIM)[np.triu_indices(m, 1)]))
        if worst < -1e-6:                 # infeasible: it does not dominate, so it is not a target
            continue
        G, se = L1.G_mc(E, np.array([math.radians(xdeg)]), rng, 4000000)
        if G[0] > best:
            best, bestE = float(G[0]), E
    return best, bestE


def _target_job(args):
    c, xd = args
    cell = C5.Cell(D, M, GD, c)
    L = lim_matrix(cell)
    rng = np.random.default_rng(4242 + int(xd * 7) + 101 * (c[0] * 49 + c[1] * 7 + c[2]))
    v, E = best_target(L, xd, D, M, rng)
    if E is None:
        return c, xd, None, None
    Gm = E @ E.T
    worst = float(np.min((Gm - L)[np.triu_indices(M, 1)]))
    return c, xd, float(v), worst


def main():
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    path = os.path.join(HERE, "crown1_rank.txt")
    fh = open(path, "w")
    t0 = time.time()

    def out(s=""):
        fh.write(s + "\n"); fh.flush()

    def log(s):
        print("[%6.0fs] %s" % (time.time() - t0, s), flush=True)

    K.header(out, "crown1_rank.py",
             "THE SIX-POINT FACT at (%d,%d)@%.4f deg: the rank of the all-floors Gram at every "
             "census (A), at every 5-sub-code of the two blocking censuses (B), and the best union "
             "any six-point CONTRACTION TARGET can have (C)." % (D, M, GD))
    out()
    out("=" * 108)
    out("A. THE ALL-FLOORS GRAM AT EVERY CENSUS.  Exact linear algebra; no sampling, no threshold")
    out("   but the rank tolerance, which is printed.  REALISABLE IN R^5 means: the configuration")
    out("   with EVERY pair simultaneously at its species pair floor exists on S^4.  Where it does,")
    out("   the tight six-point target is available and the rank obstruction does not arise.")
    out("=" * 108)
    out("   census   | min eigenvalue | rank | Schur complement of the (2..6) block | realisable in R^5?")
    rows = []
    for c in censuses(M):
        cell = C5.Cell(D, M, GD, c)
        L = lim_matrix(cell)
        ev, rank, mn = spectrum(L)
        B = L[1:, 1:]
        a = L[0, 1:]
        try:
            sch = float(1.0 - a @ np.linalg.solve(B, a))
        except np.linalg.LinAlgError:
            sch = float("nan")
        if mn < -1e-10:
            verdict = "NO -- LIM is NOT PSD: no configuration has every pair at its floor in ANY dimension"
        elif rank <= D:
            verdict = "YES -- rank %d <= 5" % rank
        else:
            verdict = "NO -- rank %d > 5 (needs R^6)" % rank
        rows.append((c, mn, rank, sch, verdict))
        out("   %-9s| %+14.9f | %4d | %+36.9f | %s" % (str(c), mn, rank, sch, verdict))
    out()
    n_ok = sum(1 for (_, _, r, _, v) in rows if v.startswith("YES"))
    out("   SCOPE (rule 19's scope-reporting clause): %d censuses ranged over -- every (k_T, k_M, k_F)"
        % len(rows))
    out("   with k_T >= 1 and k_T + k_M + k_F = %d, which is species1's own sweep set.  %d of %d have"
        % (M, n_ok, len(rows)))
    out("   an all-floors Gram realisable in R^5.")
    out("   THE TWO BLOCKING CENSUSES: %s" % ", ".join(
        "%s rank %d" % (str(c), r) for (c, _, r, _, _) in rows if c in BLOCKERS))
    out()

    out("=" * 108)
    out("B. THE 5-SUB-CODES the contraction route actually uses, at the two blocking censuses.")
    out("   A 5 x 5 Gram has rank <= 5 automatically, so the only question is whether the tight")
    out("   sub-code target is PSD at all; a NON-PSD one means that sub-code cannot have every")
    out("   pair at its floor and the route must use a looser target there.")
    out("=" * 108)
    for c in BLOCKERS:
        cell = C5.Cell(D, M, GD, c)
        L = lim_matrix(cell)
        lab = "".join("TMF"[s] for s in cell.sp)
        out("   census %s  (species by index: %s)" % (str(c), lab))
        bad = 0
        for drop in range(M):
            idx = [i for i in range(M) if i != drop]
            sub = L[np.ix_(idx, idx)]
            ev, rank, mn = spectrum(sub)
            if mn < -1e-10:
                bad += 1
            out("     drop index %d (%s) -> sub-code %s  min eig %+.9f  rank %d  %s"
                % (drop, "TMF"[cell.sp[drop]], "".join("TMF"[cell.sp[i]] for i in idx), mn, rank,
                   "tight target EXISTS" if mn >= -1e-10 else "NOT PSD -- no tight target"))
        out("     %d of %d sub-codes have no tight target." % (bad, M))
    out()

    out("=" * 108)
    out("C. THE BEST SIX-POINT CONTRACTION TARGET, B6(x).")
    out("   A Csikos contraction target is NOT required to be a class member.  It must (i) consist")
    out("   of six DISTINCT unit vectors in R^5, and (ii) DOMINATE the member's Gram -- every")
    out("   pairwise cosine at or above the member's, for which dominating the all-floors LIM is")
    out("   sufficient for the whole class at once.  Such targets exist in abundance (any six")
    out("   vectors packed closer than the floors), so 'the tight target has rank 6' does not by")
    out("   itself end the six-point route.  What ends it, or does not, is how much union a")
    out("   dominating rank-5 target can carry:")
    out("       B6(x) = max { sigma(union of x-caps at L) : L in R^5, <L_i,L_j> >= LIM_ij }.")
    out("   B6 is an upper bound on any floor the six-point contraction route could deliver, and")
    out("   the class envelope is an upper bound on any pointwise floor at all, so B6 <= envelope")
    out("   must hold and the GAP between them is the route's cost (rule 13).")
    out("=" * 108)
    out("   TESTED INEQUALITY, IN WORDS: every returned target's pairwise cosine is GREATER THAN OR")
    out("     EQUAL TO the all-floors cosine; a candidate violating it by more than 1e-6 is DISCARDED")
    out("     and never reported (printed as the feasibility column).")
    from multiprocessing import Pool
    jobs = [(c, xd) for c in BLOCKERS for xd in XS]
    log("part C: %d jobs on %d processes" % (len(jobs), nproc))
    with Pool(processes=nproc) as pool:
        res = pool.map(_target_job, jobs)
    got = {(tuple(c), xd): (v, w) for (c, xd, v, w) in res}
    for c in BLOCKERS:
        cell = C5.Cell(D, M, GD, c)
        L = lim_matrix(cell)
        out()
        out("   census %s" % str(c))
        out("     x(deg) |  committed F_c |      B6(x) | B6 - F_c | (for scale) the all-floors Gram's rank is %d"
            % spectrum(L)[1])
        for xd in XS:
            v, worst = got[(tuple(c), xd)]
            i = cell.at(xd)
            if v is None:
                out("     %6.1f | %14.6f |   REFUSED | -- no feasible dominating target found (rule 11:"
                    % (xd, cell.Fc[i]))
                out("            | a refusal is a refusal, never a number)")
                continue
            out("     %6.1f | %14.6f | %10.6f | %+8.6f | feasibility margin %+.2e (must be >= -1e-6)"
                % (xd, cell.Fc[i], v, v - cell.Fc[i], worst))
    out()
    out("   WHAT IS STILL MISSING AT B6, named precisely.  Even with a dominating rank-5 target in")
    out("   hand, Csikos's theorem needs a piecewise-analytic motion of the SIX points INSIDE S^4")
    out("   along which every pairwise distance is non-increasing.  The Gram-linear motion")
    out("   (1-t)M + tL supplies one for k <= d points because a k x k Gram has rank <= k <= d; at")
    out("   k = 6 in R^5 the segment's interior generically has rank 6, so the motion leaves S^4")
    out("   even when both endpoints lie in it.  That -- not the existence of a target -- is the")
    out("   six-point obstruction, and it is a statement about PATHS in (S^4)^6, not about ranks of")
    out("   endpoints.")
    out()
    out("DONE -- crown1_rank terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
