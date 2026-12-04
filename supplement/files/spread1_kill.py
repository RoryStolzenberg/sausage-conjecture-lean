#!/usr/bin/env python3
r"""spread1_kill.py -- LANE SPREAD1, route (beta): the PRICE of the object that bounds every
pointwise-floor instrument at a cell -- the POINTWISE CLASS INFIMUM of the coverage function.

NOT AN ENGINE (triscope1 sec 7.1): computes no bound any consumer uses and defines no new
certified object.  Registry shard chain/registry.d/spread-pointwise-floor-price--spread1.md,
committed 819d3bdf BEFORE this file's first line (rule 12).  `mcfloor1e_dp_v2.py` (the
certified DP) and `isoper2_price.py` (another lane's Omega_j evaluator, used as a RULER only)
are imported READ-ONLY and unedited (rule 2).

THE OBJECT, and why it is the right one
---------------------------------------
For an m-point code E = {eta_j} on S^(d-1) at pairwise separation >= gamma,
G_E(x) = sigma(UNION_j cap(eta_j, x)).  Theorem FW (i) gives G_E' = sigma'_cap SUM_j Omega_j
exactly, so ANY class-valid lower bound on SUM_j Omega_j -- route (alpha)'s m*Omega_min, route
(beta)'s coupled bound, anything -- integrates to a class-valid POINTWISE floor F(x) <= G_E(x)
for every E in the class.  The certified DP consumes exactly such floors (its `ext_floor`
hook, maxed with F_FW) and is MONOTONE in them.  Therefore, with

        F*_C(x) := inf_{E in C} G_E(x)          (pointwise in x, a different E allowed at each x)

every floor of the family satisfies F <= F*_C and Z*(F) <= Z*(F*_C).  Z*(F*_C) is a CEILING on
the whole family.  And F*_C is bounded ABOVE by EXHIBITION: a pool of admissible codes gives
F*_C(x) <= min_pool G_E(x), and Z* is monotone, so

        Z*(min_pool G_E + 3 s.e.)  <  T   ==>   Z*(F*_C) < T   ==>   NO pointwise floor closes.

That is the KILL, one-sided and sound (rule 20: a fact about what was built, pointed the right
way).  A CLEARS verdict is the opposite kind of fact: no code built here rules the route out.

TWO CLASSES, both priced.  C_ALL = every gamma-code (what mcfloor1 sec 1.3 / isoper2 priced
against).  C_H1 = gamma-codes with 0 in conv{eta_j}, which is the (H1) obligation class's own
admissibility condition (prover1_NOTES.md sec 1.2: "0 in conv{y_1} forces y_1 = 0"; the engine's
lever-(a) docstring derives G(90 deg) = 1 from it).  A floor valid on C_H1 is a legitimate clause
on an (H1) row; mcfloor1 sec 4.3 said spanning "is not a class floor" because it found no
class-uniform FORM for it -- the pointwise infimum over C_H1 IS that form.

RULERS (rule 7) and PLANTS (rule 19/23), each printed with what it produced or moved:
  R1  m = 2: G = 2 sigma_cap(x) - lens(x; gamma), the lens by an exact 1-D trace quadrature
      (kind: closed-form integral) against this file's empirical CDF of beta (kind: direct
      Monte Carlo measure).
  R2  the certified lambda = 0 FW anchor 0.9602 at (6,7) from chain/mcfloor1e_gfront_d6.txt.
  R3  cross-lane: isoper2_dpprice.txt's CLUSTER rows (1.053434 / 1.087242 / 1.136361 T), built
      there from a 13-node integrated SUM_j Omega_j, here from the CDF at all 1200 nodes.
  R4  cross-lane: mcfloor1_price.txt sec 1.3's cluster oracle E[phi(beta)] (1.0810 / 1.1192 /
      1.1728 T, s.e. 0.0011/0.0015) against this file's kernel and sampler at the same codes.
  R5  same code, two kinds: G by the direct CDF against m sigma_cap(gamma/2) + int sigma'_cap
      SUM_j Omega_j with Omega_j from isoper2_price.omega_all_cells (co-area boundary integral).
  R6  soundness of the floor construction: F_FW (certified) must sit at or below every pool
      code's G + 3 s.e. at every node -- a check that CAN fail and would if the sampler were
      biased low.
  P1  ORIENTATION GATE: the verdict routine is fed +-1e9 targets and the run ABORTS unless both
      are detected with the sign the verdict uses; the inequality is printed IN WORDS.
  P2  a planted floor F_ALL + 0.05 in G: must move the DP; the movement is printed in T.
  P3  the union ceiling min(1, m sigma_cap(x)) as a floor (every cap free): must clear hugely.
  P4  the optimiser: G(x_t) at the best start against at the optimised end, per target -- a
      search that moved nothing is reported NON-DISCRIMINATING, not as a result.
  P5  CAN-THIS-CHECK-FIRE: at how many DP nodes, and by how much, the priced floor sits above
      the engine's own F_FW (a floor nowhere above F_FW yields a tautological row).

RULE 13, the reductions whose COST is printed beside the reduced quantity at every cell:
  (i)  the quantifier step "each code's own G" -> "pointwise infimum across codes":
       min over the pool of Z*(own G) against Z*(min_pool G);
  (ii) the class step C_ALL -> C_H1: Z*(F_H1) - Z*(F_ALL), the worth of 0 in conv;
  (iii) the Monte Carlo allowance: Z*(F + 3 s.e.) - Z*(F - 3 s.e.).
"""

import math
import os
import sys
import time

import numpy as np
from scipy.optimize import nnls, linprog
from scipy.special import betainc, gamma as Gamma_fn
from scipy.integrate import quad

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import mcfloor1e_dp_v2 as E                     # READ-ONLY (rule 2)
import isoper2_price as P                       # READ-ONLY, ruler R5 only

DEG = math.pi / 180.0
GAMMA_DEG = 41.4096
L_MIN = 2.00
CAPPED = False
OBTUSE = "true"
NX, NU, NSUB = 1200, 2400, 64
HELD = ("HELD at every row (rule 19): gamma = %.4f deg, L_min = %.2f, uncapped, hole t(%.2f), "
        "obtuse c = 1, nx = %d, nU = %d, nsub = %d, FW clause ON, lever_a OFF unless the row "
        "says otherwise" % (GAMMA_DEG, L_MIN, L_MIN, NX, NU, NSUB))

CELLS = [("d6_m7_g41.41", 6, 7), ("d7_m8_g41.41", 7, 8), ("d6_m8_g41.41", 6, 8)]
# published anchors, quoted with their source and range in the printout
ANCHOR_FW = {"d6_m7_g41.41": 0.9602, "d6_m8_g41.41": 0.9761, "d7_m8_g41.41": 0.9949}
ANCHOR_ISOPER2_CLUSTER = {"d6_m7_g41.41": 1.053434, "d6_m8_g41.41": 1.087242,
                          "d7_m8_g41.41": 1.136361}
ANCHOR_MCFLOOR1_ORACLE = {"d6_m7_g41.41": (1.0810, 0.0011), "d6_m8_g41.41": (1.1192, 0.0011),
                          "d7_m8_g41.41": (1.1728, 0.0015)}
DEFICIT = {"d6_m7_g41.41": 0.0398, "d7_m8_g41.41": 0.0051, "d6_m8_g41.41": 0.0239}
REDUCTION_COST = {"d6_m7_g41.41": 0.093235, "d7_m8_g41.41": 0.139455, "d6_m8_g41.41": 0.079353}

# search targets x_t (deg): where the optimiser minimises G(x_t)
TARGETS_DEG = [float(t) for t in os.environ.get(
    "SPREAD1_TARGETS", "24,27,30,33,36,39,42,46,50,55,60,70,80").split(",")]
N_OPT = int(os.environ.get("SPREAD1_NOPT", "30000"))
ITERS = int(os.environ.get("SPREAD1_ITERS", "500"))
HC_ITERS = int(os.environ.get("SPREAD1_HC", "300"))
N_RAND = int(os.environ.get("SPREAD1_NRAND", "4"))
N_EVAL = int(os.environ.get("SPREAD1_NEVAL", "8000000"))
CHUNK = 1000000
NPROC = int(os.environ.get("SPREAD1_NPROC", "6"))
SEED = int(os.environ.get("SPREAD1_SEED", "20260919"))

KEEP = []      # every ext_floor closure stays alive: the engine memoises on id(ext_floor)


def content_hash():
    import hashlib
    h = hashlib.sha256()
    for f in ["spread1_kill.py", "mcfloor1e_dp_v2.py", "isoper2_price.py"]:
        with open(os.path.join(HERE, f), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ----------------------------------------------------------------- exact measures (own)

def s_cap(alpha, n):
    """Normalised measure of a cap of angular radius alpha on S^(n-1) in R^n."""
    if alpha <= 0.0:
        return 0.0
    if alpha >= math.pi:
        return 1.0
    if alpha <= math.pi / 2:
        return 0.5 * betainc((n - 1) / 2.0, 0.5, math.sin(alpha) ** 2)
    return 1.0 - 0.5 * betainc((n - 1) / 2.0, 0.5, math.sin(math.pi - alpha) ** 2)


def sigma_prime(x, d):
    norm = math.sqrt(math.pi) * Gamma_fn((d - 1) / 2.0) / Gamma_fn(d / 2.0)
    return math.sin(x) ** (d - 2) / norm


def lens_exact(d, x, gam):
    """Measure of cap(a,x) ^ cap(b,x) on S^(d-1), angle(a,b) = gam, by the trace integral:
    on the sphere S(a, r) the points within x of b form a cap of S^(d-2) of cosine-threshold
    c(r) = (cos x - cos r cos gam)/(sin r sin gam)."""
    if x <= gam / 2.0:
        return 0.0

    def frac(r):
        if r < 1e-12:
            return 1.0 if gam <= x else 0.0
        c = (math.cos(x) - math.cos(r) * math.cos(gam)) / (math.sin(r) * math.sin(gam))
        if c >= 1.0:
            return 0.0
        if c <= -1.0:
            return 1.0
        return s_cap(math.acos(c), d - 1)

    v, _ = quad(lambda r: sigma_prime(r, d) * frac(r), 0.0, x, limit=200)
    return v


# ----------------------------------------------------------------- kernel (own)

def phi_kernel(beta, d):
    """min(sec, csc)^d on [0, 90 deg), 1 beyond: L = 2, uncapped, obtuse c = 1."""
    b = np.asarray(beta)
    out = np.ones_like(b)
    s1 = b < math.pi / 4
    s2 = (b >= math.pi / 4) & (b < math.pi / 2)
    out[s1] = np.cos(b[s1]) ** (-d)
    out[s2] = np.sin(b[s2]) ** (-d)
    return out


# ----------------------------------------------------------------- codes: predicates

def min_sep(X):
    C = X @ X.T
    np.fill_diagonal(C, -2.0)
    return math.acos(float(np.clip(C.max(), -1.0, 1.0)))


def h1_lambda(X, w=200.0):
    """lambda >= 0, sum lambda = 1 (enforced by a weighted row), minimising |sum lambda_j X_j|.
    Returns (lambda, residual vector r = sum lambda_j X_j)."""
    m, d = X.shape
    A = np.vstack([X.T, w * np.ones((1, m))])
    b = np.concatenate([np.zeros(d), [w]])
    lam, _ = nnls(A, b)
    s = lam.sum()
    lam = lam / s if s > 0 else np.full(m, 1.0 / m)
    return lam, lam @ X


def h1_dist(X):
    return float(np.linalg.norm(h1_lambda(X)[1]))


def h1_dist_lp(X):
    """INDEPENDENT check of 0 in conv{X_j} (a different solver, a different formulation):
    minimise t s.t. -t <= (sum lambda_j X_j)_i <= t, lambda >= 0, sum lambda = 1."""
    m, d = X.shape
    c = np.zeros(m + 1)
    c[-1] = 1.0
    A_ub = np.vstack([np.hstack([X.T, -np.ones((d, 1))]),
                      np.hstack([-X.T, -np.ones((d, 1))])])
    b_ub = np.zeros(2 * d)
    A_eq = np.hstack([np.ones((1, m)), np.zeros((1, 1))])
    r = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0],
                bounds=[(0, None)] * m + [(0, None)], method="highs")
    return float(r.x[-1]) if r.success else float("nan")


# ----------------------------------------------------------------- codes: starts

def star_simplex(d, m, gam):
    """eta_0 plus m-1 points at exactly gam from it, in the directions of a regular simplex in
    eta_0^perp (own construction; fits iff m-2 <= d-1)."""
    n = m - 1
    if n - 1 > d - 1:
        return None
    V = np.eye(n) - np.ones((n, n)) / n
    U, S, _ = np.linalg.svd(V)
    W = U[:, :n - 1] * np.sqrt(np.maximum(S[:n - 1], 0))
    W /= np.linalg.norm(W, axis=1, keepdims=True)
    X = np.zeros((m, d))
    X[0, 0] = 1.0
    X[1:, 0] = math.cos(gam)
    X[1:, 1:n] = math.sin(gam) * W
    return X


def regular_simplex_cluster(k, d, gam):
    """k points in R^d (k <= d) with EVERY pairwise inner product cos(gam): the tightest
    k-cluster.  Gram (1-c)I + c 11^T has rank k when c > -1/(k-1)."""
    c = math.cos(gam)
    Gm = (1 - c) * np.eye(k) + c * np.ones((k, k))
    w, V = np.linalg.eigh(Gm)
    Y = V * np.sqrt(np.maximum(w, 0))
    X = np.zeros((k, d))
    X[:, :k] = Y
    return X / np.linalg.norm(X, axis=1, keepdims=True)


def cluster_plus_antipode(d, m, gam):
    """(m-1)-cluster (regular gam-simplex, m-1 <= d) plus the antipode of its centroid
    direction: 0 = sum_{i<m} eta_i + |sum eta_i| * eta_m, so 0 in conv (C_H1) exactly."""
    if m - 1 > d:
        return None
    Y = regular_simplex_cluster(m - 1, d, gam)
    c0 = Y.sum(axis=0)
    c0 /= np.linalg.norm(c0)
    return np.vstack([Y, -c0[None, :]])


def antipodal_pair_plus_cluster(d, m, gam):
    """{e, -e} plus an (m-2)-cluster hugging e: the (m-1)-simplex-cluster containing e, with
    the antipode of e appended.  0 in conv via the pair."""
    if m - 1 > d:
        return None
    Y = regular_simplex_cluster(m - 1, d, gam)
    # rotate so that Y[0] = e_1, then append -e_1
    e = Y[0].copy()
    return np.vstack([Y, -e[None, :]])


def random_code(d, m, gam, rng, spread=0.6):
    """A random cluster around e_1 repaired to separation >= gam."""
    c = np.zeros(d)
    c[0] = 1.0
    X = c[None, :] + spread * rng.standard_normal((m, d))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    return project_sep(X, math.cos(gam), steps=2000)


# ----------------------------------------------------------------- codes: projections

def project_sep(X, cg, steps=300, lr=0.02):
    """Push pairs with <X_j, X_k> > cg apart along the tangent (own implementation of the
    obvious repair; converges to a code with min separation >= arccos cg)."""
    for k in range(steps):
        Gm = X @ X.T
        np.fill_diagonal(Gm, -1.0)
        if Gm.max() <= cg - 1e-11:
            break
        viol = np.maximum(Gm - cg + 1e-10, 0.0)
        F = -(viol @ X)
        F -= (F * X).sum(axis=1)[:, None] * X
        nf = np.linalg.norm(F, axis=1).max()
        if nf < 1e-16:
            break
        X = X + (lr if nf * lr < 0.05 else 0.05 / nf) * F * (1.0 + 20.0 / (k + 1))
        X /= np.linalg.norm(X, axis=1)[:, None]
    return X


def project_h1(X, steps=50):
    """Move the code so that sum lambda_j X_j = 0 exactly for the current lambda, renormalise,
    repeat.  Each pass: X_j <- X_j - (lambda_j / sum lambda^2) r, which zeroes the residual
    before renormalisation."""
    for _ in range(steps):
        lam, r = h1_lambda(X)
        if np.linalg.norm(r) < 1e-13:
            break
        X = X - np.outer(lam / (lam @ lam), r)
        X /= np.linalg.norm(X, axis=1)[:, None]
    return X


def make_feasible(X, cg, h1, rounds=60):
    for _ in range(rounds):
        X = project_sep(X, cg, steps=400)
        if h1:
            X = project_h1(X)
        ok_sep = min_sep(X) >= math.acos(cg) - 1e-9
        ok_h1 = (not h1) or h1_dist(X) <= 1e-9
        if ok_sep and ok_h1:
            return X, True
    return X, False


# ----------------------------------------------------------------- the search

def surrogate_and_grad(X, U, x_t, tau):
    """S = mean_u sigmoid((x_t - beta(u))/tau), a smooth stand-in for G(x_t) = P(beta <= x_t),
    and its gradient with respect to the code (through the nearest claimant only)."""
    Pm = U @ X.T
    j = Pm.argmax(axis=1)
    A = np.clip(Pm[np.arange(len(U)), j], -1.0, 1.0)
    beta = np.arccos(A)
    z = (x_t - beta) / tau
    s = 1.0 / (1.0 + np.exp(-np.clip(z, -60, 60)))
    dsdA = s * (1 - s) / (tau * np.sqrt(np.maximum(1 - A * A, 1e-12)))
    Gd = np.zeros_like(X)
    np.add.at(Gd, j, dsdA[:, None] * U)
    return float(s.mean()), Gd / len(U)


def G_at(X, U, x_t):
    Pm = U @ X.T
    beta = np.arccos(np.clip(Pm.max(axis=1), -1.0, 1.0))
    return float((beta <= x_t).mean())


def minimise_G(X0, U, x_t, cg, h1, iters, rng):
    """Projected gradient descent on the surrogate with separation and (optionally) 0-in-conv
    penalties, annealed tau, ending in an exact feasibility repair.  Returns (X, ok)."""
    X = X0.copy()
    lr = 0.05
    for it in range(iters):
        tau = (1.5 - 1.2 * it / max(iters - 1, 1)) * DEG          # 1.5 deg -> 0.3 deg
        val, Gd = surrogate_and_grad(X, U, x_t, tau)
        Gm = X @ X.T
        np.fill_diagonal(Gm, -1.0)
        viol = np.maximum(Gm - cg, 0.0)
        Gd = Gd + 100.0 * (viol @ X)
        if h1:
            lam, r = h1_lambda(X)
            Gd = Gd + 50.0 * np.outer(lam, r)
        Gd -= (Gd * X).sum(axis=1)[:, None] * X
        ng = np.linalg.norm(Gd, axis=1).max()
        if ng > 0:
            step = min(lr, 0.03 / ng)
            X = X - step * Gd
        X /= np.linalg.norm(X, axis=1)[:, None]
        X = project_sep(X, cg, steps=20)
        if h1 and it % 5 == 4:
            X = project_h1(X, steps=5)
        if it % 125 == 124:
            lr *= 0.5
    X, ok = make_feasible(X, cg, h1)
    if not ok:
        return X, ok
    # a SECOND optimiser differing in kind: random-perturbation hill-climb on the EXACT
    # objective G(x_t) (no surrogate, no gradient), accepting only feasible improvements
    g = G_at(X, U, x_t)
    step = 0.05
    for it in range(HC_ITERS):
        X2 = X.copy()
        k = rng.integers(len(X))
        X2[k] = X2[k] + step * rng.standard_normal(X.shape[1])
        X2[k] /= np.linalg.norm(X2[k])
        X2, ok2 = make_feasible(X2, cg, h1, rounds=4)
        if not ok2:
            continue
        g2 = G_at(X2, U, x_t)
        if g2 < g:
            X, g = X2, g2
        if (it + 1) % 100 == 0:
            step *= 0.6
    return make_feasible(X, cg, h1)


def search_job(args):
    key, d, m, cls, x_t_deg, start_name, X0, seed = args
    gam = GAMMA_DEG * DEG
    cg = math.cos(gam)
    h1 = (cls == "H1")
    rng = np.random.default_rng(seed)
    U = rng.standard_normal((N_OPT, d))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    x_t = x_t_deg * DEG
    X0, ok0 = make_feasible(X0, cg, h1)
    if not ok0:
        return dict(key=key, cls=cls, x_t=x_t_deg, start=start_name, ok=False)
    g0 = G_at(X0, U, x_t)
    X, ok = minimise_G(X0, U, x_t, cg, h1, ITERS, rng)
    if not ok:
        return dict(key=key, cls=cls, x_t=x_t_deg, start=start_name, ok=False, g0=g0)
    g1 = G_at(X, U, x_t)
    return dict(key=key, cls=cls, x_t=x_t_deg, start=start_name, ok=True, g0=g0, g1=g1,
                X=X, seed=seed)


# ----------------------------------------------------------------- evaluation

def eval_job(args):
    """Empirical CDF of beta at the DP's own nodes, its s.e., and E[phi(beta)]."""
    idx, X, d, m, xg, seed = args
    rng = np.random.default_rng(seed)
    betas = []
    for _ in range(N_EVAL // CHUNK):
        U = rng.standard_normal((CHUNK, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        betas.append(np.arccos(np.clip((U @ X.T).max(axis=1), -1.0, 1.0)))
    beta = np.sort(np.concatenate(betas))
    n = len(beta)
    G = np.searchsorted(beta, xg, side="right") / n
    se = np.sqrt(np.maximum(G * (1 - G), 1e-12) / n)
    ph = phi_kernel(beta, d)
    return idx, G, se, float(ph.mean()), float(ph.std() / math.sqrt(n)), float(beta.max())


def ext_floor_from_array(xg, F):
    F = np.clip(np.asarray(F, dtype=float), 0.0, 1.0)

    def ef(x):
        return float(np.interp(x, xg, F))
    KEEP.append(ef)
    return ef


def dp_value(d, m, ef, lever_a=False):
    gam = GAMMA_DEG * DEG
    kw = dict(gamma=gam, t=E.T_HOLE(L_MIN), mode="cert", obtuse=OBTUSE,
              nx=NX, nU=NU, fw=True, fw_nsub=NSUB)
    if ef is not None:
        kw["ext_floor"] = ef
    if lever_a:
        kw["lever_a"] = True
    r = E.row(d, m, L_MIN, CAPPED, **kw)
    return (r["z"] - r["slop_cert"]) / float(E.T_of(d))


def dp_own_job(args):
    idx, d, m, xg, F = args
    return idx, dp_value(d, m, ext_floor_from_array(xg, F))


# ----------------------------------------------------------------- verdict

def verdict(value, target):
    """Tested inequality, IN WORDS: the DP's certified lower bound minus its certified slop,
    divided by T(d), is GREATER THAN OR EQUAL TO 1.  True -> the cell CLEARS."""
    return value >= target


def orientation_gate():
    lo = verdict(1.0, -1e9)
    hi = verdict(1.0, +1e9)
    print("GATE P1 (orientation, rule 19): the verdict routine is fed a deliberately FALSE "
          "target each run.")
    print("  tested inequality, IN WORDS: '(Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL "
          "TO 1' -> CLEARS; otherwise FAILS")
    print("  value 1.0 vs target -1e9 -> %s (want CLEARS); vs target +1e9 -> %s (want FAILS)"
          % ("CLEARS" if lo else "FAILS", "CLEARS" if hi else "FAILS"))
    if not (lo is True and hi is False):
        sys.exit("  ABORT: the orientation gate did not fire in both directions.")
    print("  both signs correct -> PASS")


# ----------------------------------------------------------------- main

def main():
    from multiprocessing import Pool
    t_start = time.time()
    log = open(os.environ.get("SPREAD1_LOG", os.path.join(HERE, "spread1_logs", "kill.log")), "a")

    def tlog(s):
        log.write("%8.1f s  %s\n" % (time.time() - t_start, s))
        log.flush()

    print("# generator chain/spread1_kill.py   CONTENT-HASH %s   (sha256[:16] over "
          "spread1_kill.py + mcfloor1e_dp_v2.py + isoper2_price.py, the two project-local "
          "modules imported)" % content_hash())
    print("# ENGINE-HASH (mcfloor1e_dp_v2.py alone) %s" % E.content_hash())
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: generated.")
    print("# LANE SPREAD1, route (beta): the DP price of the POINTWISE CLASS INFIMUM of G, the "
          "ceiling on every pointwise-floor instrument (FW, route alpha, route beta alike).")
    print("# NO ROW HERE IS A BOUND except the lambda = 0 anchor: every other row uses the "
          "engine's ext_floor hook, which its own docstring calls a PLANT and never a certified "
          "input.  Rows price hypothetical theorems; a pool minimum is an UPPER bound on the "
          "class infimum by exhibition, so DOES-NOT-CLOSE is sound and CLOSES is a rule-20 fact "
          "about the families built so far.")
    print("# " + HELD)
    print("# Search: %d targets x_t in %s deg; per (cell, class, target) the starts are the "
          "mcfloor1 cluster, the star-simplex, the (m-1)-cluster + antipode, the (m-1)-cluster "
          "+ antipodal pair, and %d random clusters; %d common directions, %d gradient iterations on a "
          "logistic surrogate, then %d hill-climb steps on the exact G(x_t) (a second optimiser, "
          "different in kind); "
          "every returned code is re-verified admissible (min sep >= gamma - 1e-9 rad) and, "
          "for C_H1, 0 in conv to 1e-9 by TWO solvers (NNLS and an LP)."
          % (len(TARGETS_DEG), TARGETS_DEG, N_RAND, N_OPT, ITERS, HC_ITERS))
    print("# Evaluation: %d fresh directions per code, the empirical CDF of beta at every one "
          "of the DP's %d x-nodes; s.e. = sqrt(G(1-G)/n) <= %.1e." % (N_EVAL, NX, 0.5 / math.sqrt(N_EVAL)))
    print("# No wall-clock or environment datum in this file (rule 5); runtimes are in "
          "spread1_logs/kill.log.")
    print()
    orientation_gate()
    print()

    gam = GAMMA_DEG * DEG
    cg = math.cos(gam)

    # ---------------- R1: m = 2 exact lens against the CDF sampler ----------------
    print("== RULER R1: m = 2, G(x) = 2 sigma_cap(x) - lens(x; gamma) by exact trace quadrature "
          "(kind: 1-D integral) against this file's empirical CDF (kind: MC measure), n = %d =="
          % N_EVAL)
    print("   d    x(deg) |   exact G     MC G      (MC-exact)/s.e.")
    worst_r1 = 0.0
    for d in (6, 7):
        X2 = np.zeros((2, d))
        X2[0, 0] = 1.0
        X2[1, 0] = math.cos(gam)
        X2[1, 1] = math.sin(gam)
        xs = np.array([25.0, 35.0, 45.0, 60.0, 80.0]) * DEG
        _, G2, se2, _, _, _ = eval_job((0, X2, d, 2, xs, SEED + 11 + d))
        for k, x in enumerate(xs):
            ex = 2 * s_cap(x, d) - lens_exact(d, x, gam)
            zsc = (G2[k] - ex) / se2[k]
            worst_r1 = max(worst_r1, abs(zsc))
            print("   %d   %6.1f  | %9.6f %9.6f   %7.2f" % (d, x / DEG, ex, G2[k], zsc))
    print("   worst |z| = %.2f s.e. -> %s" % (worst_r1, "PASS" if worst_r1 < 4 else "FAIL"))
    print()
    tlog("R1 done")

    Z = np.load(os.path.join(HERE, "mcfloor1_clusters.npz"))
    pool_out = {}
    allres = {}
    with Pool(NPROC) as pool:
        for key, d, m in CELLS:
            Ec = np.asarray(Z[key], dtype=float)
            Ec /= np.linalg.norm(Ec, axis=1, keepdims=True)
            starts = [("cluster", Ec), ("star", star_simplex(d, m, gam)),
                      ("cl+antipode", cluster_plus_antipode(d, m, gam)),
                      ("cl+pair", antipodal_pair_plus_cluster(d, m, gam))]
            starts = [(nm, X) for nm, X in starts if X is not None]
            rng = np.random.default_rng(SEED + 100 * d + m)
            for r in range(N_RAND):
                starts.append(("random%d" % r, random_code(d, m, gam, rng, 0.4 + 0.2 * r)))
            jobs = []
            sd = 0
            for cls in ("ALL", "H1"):
                for xt in TARGETS_DEG:
                    for nm, X0 in starts:
                        sd += 1
                        jobs.append((key, d, m, cls, xt, nm, X0.copy(), SEED + 1000 * sd + d))
            tlog("cell %s: %d search jobs launched" % (key, len(jobs)))
            res = pool.map(search_job, jobs, chunksize=4)
            tlog("cell %s: search done" % key)
            allres[key] = res

            # ---- assemble the pool of distinct verified codes ----
            codes = []          # (name, cls_tag, X)
            for nm, X0 in starts:
                Xa, oka = make_feasible(X0.copy(), cg, False)
                if oka:
                    codes.append(("start:%s" % nm, "H1" if h1_dist(Xa) <= 1e-9 else "ALL", Xa))
                Xh, okh = make_feasible(X0.copy(), cg, True)
                if okh:
                    codes.append(("start:%s/H1" % nm, "H1", Xh))
            for r in res:
                if r["ok"]:
                    codes.append(("opt:%s@%.0f<%s" % (r["cls"], r["x_t"], r["start"]),
                                  r["cls"], r["X"]))
            # verify every code independently of the optimiser; drop and REPORT failures
            verified = []
            dropped = 0
            for nm, tag, X in codes:
                ms = min_sep(X)
                if ms < gam - 1e-9:
                    dropped += 1
                    continue
                dh = h1_dist(X)
                dl = h1_dist_lp(X)
                is_h1 = (dh <= 1e-9) and (dl <= 1e-8)
                if tag == "H1" and not is_h1:
                    dropped += 1
                    continue
                verified.append((nm, "H1" if is_h1 else "ALL", X, ms, dh, dl))
            pool_out[key] = verified
            tlog("cell %s: %d codes verified, %d dropped" % (key, len(verified), dropped))

            print("== CELL d = %d, m = %d (%s), T(%d) = %.7f ==" % (d, m, "m = d+1" if m == d + 1
                  else "m = d+2", d, E.T_of(d)))
            print("   " + HELD)
            print("   codes in the pool: %d verified (%d dropped by the independent admissibility "
                  "re-check: min sep >= gamma - 1e-9 rad, and for C_H1 0-in-conv <= 1e-9 by NNLS "
                  "AND <= 1e-8 by the LP)" % (len(verified), dropped))
            n_h1 = sum(1 for v in verified if v[1] == "H1")
            print("   of which %d satisfy 0 in conv (C_H1) and %d do not (C_ALL only)"
                  % (n_h1, len(verified) - n_h1))

            # ---- PLANT P4: did the optimiser move G(x_t)? per class and target ----
            print("   PLANT P4 (rule 19/23): the optimiser's movement of G(x_t), per class and "
                  "target, on the search sample (n = %d): best START value against best END "
                  "value over all starts; the winning start is named." % N_OPT)
            print("      class  x_t(deg) | best start G(x_t)  best end G(x_t)  moved by   winner")
            for cls in ("ALL", "H1"):
                for xt in TARGETS_DEG:
                    rr = [r for r in res if r["cls"] == cls and r["x_t"] == xt and r["ok"]]
                    if not rr:
                        print("      %-4s  %6.1f   | no feasible result" % (cls, xt))
                        continue
                    g0 = min(r["g0"] for r in rr)
                    rb = min(rr, key=lambda r: r["g1"])
                    mv = rb["g1"] - g0
                    tag = "" if abs(mv) > 1e-6 else "  NON-DISCRIMINATING (moved 0)"
                    print("      %-4s  %6.1f   | %16.5f %16.5f %+10.5f   %s%s"
                          % (cls, xt, g0, rb["g1"], mv, rb["start"], tag))

            # ---- evaluate every verified code at full n ----
            xg = E.xgrid(gam / 2.0, NX, False)
            ejobs = [(i, v[2], d, m, xg, SEED + 7 * i + 3) for i, v in enumerate(verified)]
            eres = pool.map(eval_job, ejobs, chunksize=2)
            tlog("cell %s: evaluation done" % key)
            Gs = np.zeros((len(verified), len(xg)))
            SEs = np.zeros_like(Gs)
            orc = np.zeros(len(verified))
            orc_se = np.zeros(len(verified))
            bmax = np.zeros(len(verified))
            for i, G, se, o, ose, bm in eres:
                Gs[i], SEs[i], orc[i], orc_se[i], bmax[i] = G, se, o, ose, bm
            isH1 = np.array([v[1] == "H1" for v in verified])

            # ---- R4: the cluster oracle against mcfloor1 sec 1.3 ----
            ic = [i for i, v in enumerate(verified) if v[0] == "start:cluster"][0]
            pub, pse = ANCHOR_MCFLOOR1_ORACLE[key]
            oT = orc[ic] / float(E.T_of(d))
            print("   RULER R4 (cross-lane, rule 7): E[phi(beta)]/T at mcfloor1's cluster code "
                  "'%s' (chain/mcfloor1_clusters.npz): published %.4f +- %.4f "
                  "(mcfloor1_price.txt sec 1.3, re-evaluated there at 600 000 fresh directions); "
                  "this file's kernel and sampler read %.4f (s.e. %.4f), |diff| = %.4f = %.1f "
                  "published s.e."
                  % (key, pub, pse, oT, orc_se[ic] / float(E.T_of(d)), abs(oT - pub),
                     abs(oT - pub) / pse))

            # ---- R5: same code, G by CDF against integrated SUM_j Omega_j (isoper2's evaluator) ----
            rng5 = np.random.default_rng(SEED + 55)
            xs5 = np.linspace(gam / 2, 85 * DEG, 41)
            fac = np.array([float(P.omega_all_cells(verified[ic][2], x, 200000, rng5).sum())
                            for x in xs5])
            dens = np.array([sigma_prime(x, d) for x in xs5])
            cum = m * s_cap(gam / 2, d) + np.concatenate(
                [[0.0], np.cumsum(0.5 * (fac[1:] * dens[1:] + fac[:-1] * dens[:-1]) * np.diff(xs5))])
            Gc = np.interp(xs5, xg, Gs[ic])
            # isoper2_dpprice.make_ext_floor's construction, reproduced: its 13 nodes XW (as
            # multiples of gamma/2, clipped at 89 deg), the factor LINEARLY interpolated between
            # them by np.interp (its comment says piecewise-constant; the code interpolates),
            # then a 4001-point trapezoid.  A convex decreasing factor is OVER-integrated by
            # linear interpolation, so this floor is expected to sit ABOVE the 41-node one.
            XW13 = [1.02, 1.08, 1.15, 1.25, 1.35, 1.50, 1.70, 1.95, 2.25, 2.60, 3.00, 3.50, 4.30]
            xs13 = np.array([min(r * gam / 2, 89.0 * DEG) for r in XW13])
            fac13 = np.array([float(P.omega_all_cells(verified[ic][2], x, 200000, rng5).sum())
                              for x in xs13])
            grid13 = np.linspace(gam / 2, math.pi / 2, 4001)
            f13 = np.interp(grid13, xs13, fac13, left=fac13[0], right=fac13[-1])
            dens13 = np.array([sigma_prime(t, d) for t in grid13])
            cum13 = m * s_cap(gam / 2, d) + np.concatenate(
                [[0.0], np.cumsum(0.5 * (f13[1:] * dens13[1:] + f13[:-1] * dens13[:-1]) * np.diff(grid13))])
            G13 = np.interp(xs5, grid13, cum13)
            print("   RULER R5 (same code, two KINDS): G at the cluster by the direct CDF against "
                  "m sigma_cap(gamma/2) + int sigma'_cap SUM_j Omega_j with Omega_j from "
                  "isoper2_price.omega_all_cells (n = 200000 per cell per node): a 41-node "
                  "trapezoid, and isoper2_dpprice's own 13-node np.interp construction:")
            print("        x(deg) |  CDF G     co-area(41)  diff41   | co-area(13, isoper2-style)  diff13")
            for k in range(0, 41, 8):
                print("        %6.2f | %8.5f  %8.5f  %+8.5f   | %8.5f  %+8.5f"
                      % (xs5[k] / DEG, Gc[k], cum[k], cum[k] - Gc[k], G13[k], G13[k] - Gc[k]))
            print("      worst |diff41| = %.5f; worst |diff13| = %.5f; mean(diff13 - diff41) = "
                  "%+.5f (positive = the 13-node linear interpolation over-integrates, which is "
                  "the sign R3's cross-lane gap must then carry)"
                  % (np.abs(cum - Gc).max(), np.abs(G13 - Gc).max(), float(np.mean(G13 - cum))))

            # ---- the floors ----
            FFW = E.fw_floor_G(d, m, gam, NX, NSUB, E.tabof(d), False, 1.0)
            F_all_hi = (Gs + 3 * SEs).min(axis=0)
            F_all_lo = (Gs - 3 * SEs).min(axis=0)
            w_all = (Gs + 3 * SEs).argmin(axis=0)
            if isH1.any():
                F_h1_hi = (Gs[isH1] + 3 * SEs[isH1]).min(axis=0)
                F_h1_lo = (Gs[isH1] - 3 * SEs[isH1]).min(axis=0)
                w_h1 = np.where(isH1)[0][(Gs[isH1] + 3 * SEs[isH1]).argmin(axis=0)]
            # 0 in conv => G(x) = 1 for x >= 90 deg (the engine's lever-(a) one-liner); the
            # sampler already sees this (beta <= 90 deg at every direction), stated not assumed:
            print("   0-in-conv check on the sampler: max beta over all C_H1 codes' %d directions "
                  "= %.4f deg (the lemma says <= 90 deg)" % (N_EVAL, bmax[isH1].max() / DEG
                                                             if isH1.any() else float("nan")))

            # ---- R6: FW below every code ----
            gap6 = (FFW[None, :] - (Gs + 3 * SEs)).max()
            print("   RULER R6 (soundness, CAN fail): the certified F_FW sits at or below every "
                  "pool code's G + 3 s.e. at every node; max(F_FW - (G + 3 s.e.)) = %+.2e -> %s"
                  % (gap6, "PASS" if gap6 <= 0 else "FAIL -- a code below the certified floor"))

            # ---- the floor table ----
            print("   THE POINTWISE FLOORS at selected DP nodes (the pool minimum + 3 s.e., the "
                  "conservative-for-a-kill side; witness code named):")
            print("      x(deg) |  F_FW    | F_ALL(+3se) witness                    | F_H1(+3se) "
                  "witness                    | cluster G | union bd")
            sel = [gam / 2 * 1.02] + [t * DEG for t in (24, 27, 30, 33, 35, 38, 40, 42, 45, 50, 55, 60, 70, 80, 89.9)]
            for x in sel:
                i = int(np.argmin(np.abs(xg - x)))
                ub = min(1.0, m * s_cap(xg[i], d))
                print("      %6.2f | %8.5f | %8.5f %-28s | %8.5f %-28s | %8.5f | %7.4f"
                      % (xg[i] / DEG, FFW[i], F_all_hi[i], verified[w_all[i]][0][:28],
                         F_h1_hi[i] if isH1.any() else float("nan"),
                         verified[w_h1[i]][0][:28] if isH1.any() else "-", Gs[ic][i], ub))

            # ---- P5: can the check fire ----
            for nm, F in (("F_ALL(+3se)", F_all_hi), ("F_H1(+3se)", F_h1_hi)):
                dif = F - FFW
                k = int(np.argmax(dif))
                above = int((dif > 1e-12).sum())
                print("   PLANT P5 CAN-THIS-CHECK-FIRE (%s): the floor sits strictly ABOVE the "
                      "engine's own F_FW at %d of %d nodes, by at most %+.6f in G (at x = %.2f deg)"
                      % (nm, above, len(xg), dif[k], xg[k] / DEG))
                if above == 0:
                    print("   REFUSING A VERDICT for %s, in those words: nowhere above F_FW." % nm)

            # ---- DP rows ----
            rows = [
                ("lambda = 0 (certified FW, THE RULER)", None, False),
                ("C_ALL pointwise min + 3 s.e.  [THE KILL ROW for every gamma-code]",
                 ext_floor_from_array(xg, F_all_hi), False),
                ("C_ALL pointwise min - 3 s.e.", ext_floor_from_array(xg, F_all_lo), False),
                ("C_H1  pointwise min + 3 s.e.  [THE KILL ROW on the (H1) class]",
                 ext_floor_from_array(xg, F_h1_hi), False),
                ("C_H1  pointwise min - 3 s.e.", ext_floor_from_array(xg, F_h1_lo), False),
                ("C_H1  pointwise min + 3 s.e., lever_a ON (G(90)=1 imposed exactly, diagnostic)",
                 ext_floor_from_array(xg, F_h1_hi), True),
                ("CLUSTER own G + 3 s.e. (rule-7 against isoper2's CLUSTER row)",
                 ext_floor_from_array(xg, Gs[ic] + 3 * SEs[ic]), False),
                ("PLANT P2: F_ALL(+3se) + 0.05 in G (a FALSE floor; must move)",
                 ext_floor_from_array(xg, np.minimum(F_all_hi + 0.05, 1.0)), False),
                ("PLANT P3: union ceiling min(1, m sigma_cap) as a floor (must clear hugely)",
                 ext_floor_from_array(xg, np.array([min(1.0, m * s_cap(x, d)) for x in xg])), False),
            ]
            vals = {}
            for name, ef, la in rows:
                v = dp_value(d, m, ef, la)
                vals[name] = v
                print("   %-84s (Z*_lo - slop_cert)/T = %.6f -> %s"
                      % (name, v, "CLEARS" if verdict(v, 1.0) else "FAILS"))
            tlog("cell %s: DP rows done" % key)

            # ---- per-code own-G rows: the UN-REDUCED quantity (rule 13 (i)) ----
            ojobs = [(i, d, m, xg, Gs[i] + 3 * SEs[i]) for i in range(len(verified))]
            ores = dict(pool.map(dp_own_job, ojobs, chunksize=4))
            own = np.array([ores[i] for i in range(len(verified))])
            tlog("cell %s: %d own-G DP rows done" % (key, len(verified)))
            i_all = int(own.argmin())
            i_h1 = int(np.where(isH1)[0][own[isH1].argmin()]) if isH1.any() else -1
            print("   PER-CODE own-G floors (each code's G + 3 s.e. as the DP floor; the "
                  "UN-REDUCED per-case quantity): min over C_ALL = %.6f T at '%s' (oracle "
                  "E[phi]/T = %.4f); min over C_H1 = %.6f T at '%s' (oracle %.4f); the cluster's "
                  "own = %.6f T; max over the pool = %.6f T"
                  % (own[i_all], verified[i_all][0], orc[i_all] / float(E.T_of(d)),
                     own[i_h1] if i_h1 >= 0 else float("nan"),
                     verified[i_h1][0] if i_h1 >= 0 else "-",
                     orc[i_h1] / float(E.T_of(d)) if i_h1 >= 0 else float("nan"),
                     own[ic], own.max()))
            # sanity that CAN fail: a code's own-G row must not exceed its own oracle
            bad = int(((own - orc / float(E.T_of(d))) > 3 * orc_se.max() / float(E.T_of(d)) + 1e-6).sum())
            print("   SOUNDNESS (CAN fail): a code's own G is feasible for the DP with its own G "
                  "as floor, so Z*(own G) <= that code's E[phi(beta)]/T; violations: %d of %d"
                  % (bad, len(verified)))

            # ---- rulers on the DP rows ----
            base = vals[rows[0][0]]
            print("   RULER R2 (certified anchor, rule 7): committed FW value %.4f "
                  "(chain/mcfloor1e_gfront_d%d.txt, column 41.41, L_min 2.00, uncapped, hole t(2), "
                  "c = 1, nx 1200, nU 2400); this run %.6f, |diff| = %.2e"
                  % (ANCHOR_FW[key], d, base, abs(base - ANCHOR_FW[key])))
            clv = vals[rows[6][0]]
            print("   RULER R3 (cross-lane, rule 7): isoper2_dpprice.txt's CLUSTER row at this "
                  "cell is %.6f T (from a 13-node integrated SUM_j Omega_j, a lower Riemann sum "
                  "in a non-increasing factor); this file's CLUSTER own-G row (the CDF at all "
                  "%d nodes, + 3 s.e.) reads %.6f T, diff %+.6f T (R5's diff13 column says which "
                  "way the 13-node linear interpolation errs; a diff of that sign and size is the "
                  "construction's, not a disagreement about G)"
                  % (ANCHOR_ISOPER2_CLUSTER[key], NX, clv, clv - ANCHOR_ISOPER2_CLUSTER[key]))

            # ---- plants ----
            for nm in (rows[7][0], rows[8][0]):
                mv = vals[nm] - vals[rows[1][0]]
                print("   PLANT movement (%s): %+.6f T over the C_ALL kill row -- %s"
                      % (nm.split(":")[0], mv, "moved" if abs(mv) > 1e-9
                         else "NON-DISCRIMINATING (moved 0)"))

            # ---- rule 13 costs and the verdict ----
            kA, kA_lo = vals[rows[1][0]], vals[rows[2][0]]
            kH, kH_lo = vals[rows[3][0]], vals[rows[4][0]]
            print("   RULE 13, costs displayed beside the reduced quantities at this cell:")
            print("      (i)  quantifier step, own G -> pointwise min across the pool: C_ALL "
                  "%.6f (min own) vs %.6f (pointwise), cost %+.6f T; C_H1 %.6f vs %.6f, cost "
                  "%+.6f T" % (own[i_all], kA, kA - own[i_all],
                              own[i_h1] if i_h1 >= 0 else float("nan"), kH,
                              kH - own[i_h1] if i_h1 >= 0 else float("nan")))
            print("      (ii) class step C_ALL -> C_H1 (the worth of 0 in conv as a pointwise "
                  "floor): %+.6f T" % (kH - kA))
            print("      (iii) Monte Carlo allowance, +3 s.e. vs -3 s.e.: C_ALL %+.6f T, C_H1 "
                  "%+.6f T" % (kA - kA_lo, kH - kH_lo))
            dfc = DEFICIT[key]
            rc = REDUCTION_COST[key]
            print("   THE BRIEF'S ARITHMETIC: FW reads %.6f T, deficit %.4f T; isoper2's rule-13 "
                  "reduction cost at this cell is %.6f T, of which route (beta) must recover "
                  "%.1f %%.  The C_ALL pointwise ceiling recovers %+.6f T = %.1f %% of it; the "
                  "C_H1 ceiling recovers %+.6f T = %.1f %%."
                  % (base, dfc, rc, 100 * dfc / rc, kA - base, 100 * (kA - base) / rc,
                     kH - base, 100 * (kH - base) / rc))
            print("   VERDICT AT THIS CELL (rule 23: rulers R1-R6 ran and are printed above; "
                  "plants P1-P5 ran and their movements are printed above):")
            print("      C_ALL: the ceiling on EVERY class-valid pointwise floor over all "
                  "gamma-codes reads %.6f T (+3 s.e.) / %.6f T (-3 s.e.) against the obligation "
                  "1.0 -> %s" % (kA, kA_lo, "CLOSES (rule 20: no code built here rules a "
                                             "pointwise floor out)" if verdict(kA, 1.0)
                                 else "DOES NOT CLOSE -- SOUND KILL of every pointwise floor "
                                      "valid for every gamma-code at this cell"))
            print("      C_H1:  the same ceiling over codes with 0 in conv reads %.6f T / %.6f T "
                  "-> %s" % (kH, kH_lo, "CLOSES (rule 20)" if verdict(kH, 1.0)
                             else "DOES NOT CLOSE -- SOUND KILL on the (H1) class"))
            print()

            np.savez(os.path.join(os.environ.get("SPREAD1_OUTDIR", HERE), "spread1_codes_%s.npz" % key),
                     names=np.array([v[0] for v in verified]),
                     cls=np.array([v[1] for v in verified]),
                     X=np.array([v[2] for v in verified]),
                     own_T=own, oracle_T=orc / float(E.T_of(d)), xg=xg, G=Gs, se=SEs,
                     F_all_hi=F_all_hi, F_h1_hi=F_h1_hi, FFW=FFW)

    print("== SCOPE, stated in the same breath as the verdicts (rule 19's scope clause) ==")
    print("   Ranged over: the three cells above at gamma = %.4f deg only, L_min = 2.00 only, "
          "uncapped only, hole t(2) only, nU = 2400 only (STATE.md's d7.h1-sliver row records "
          "(7, 8) CLOSED elsewhere at nU = 4800 with lever (c); this file prices at isoper2's "
          "configuration for comparability)." % GAMMA_DEG)
    print("   Code families built (rule 20): projected-gradient minimisers of G(x_t) from the "
          "named starts; the pool is what was BUILT, and the class infimum may be lower.")
    print("   NOT ranged over: any other gamma, L_min, cap, hole, nU, d = 5, m outside {7, 8}, "
          "or non-pointwise (joint, multi-x) constraints -- those are outside this ceiling.")
    tlog("all done")
    log.close()


if __name__ == "__main__":
    main()
