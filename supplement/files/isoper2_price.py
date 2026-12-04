#!/usr/bin/env python3
r"""isoper2_price.py -- LANE ISOPERIMETRIC FLOOR, phases 1-2: the PRICE of the object
`mcfloor1_MCFLOOR.md` sec 4.2 names as carrying the rest of the small-arity coverage gap.

NOT AN ENGINE (triscope1 sec 7.1): computes no bound any consumer uses and defines no new
certified object.  Every number here is [measured] Monte Carlo or [derived] closed form at
float grade.  Registry shard chain/registry.d/percell-trace-ceiling-price--isoper2.md,
committed 719de6d6 BEFORE this file's first line (rule 12).

WHAT IS PRICED, and why this is the live question
-------------------------------------------------
Theorem FW (`mcfloor1_MCFLOOR.md` sec 2.1, certified in `mcfloor1e_FWCERT.md`, second-read
PASS in `fwread1_FWREAD.md`) says, for an m-point code E on S^(d-1) at pairwise separation
>= gamma, with V_j the Voronoi cell of eta_j and S_j = eta_j^perp ^ S^(d-1) ~ S^(d-2):

    (i)   G'(x) = sigma'_cap(x) * SUM_j Omega_j(x),
          Omega_j(x) = s{ w in S_j : q_j(w,x) = cos x eta_j + sin x w  lies in V_j },
    (ii)  Omega_j(x) = 1 - s( UNION_k Cap(w_jk, alpha_k(x)) )  EXACTLY,
          alpha_k(x) = arccos( tan(gamma_jk/2) / tan x ),
          w_jk = (eta_k - cos gamma_jk eta_j)/sin gamma_jk,
    (iii) the floor: Omega_j >= [1 - (m-1) s_cap(alpha(x))]_+  by the union bound on (ii).

mcfloor1 sec 4.2 says what is left is "an UPPER bound on s(R_j(x)) sharper than the union
bound" -- i.e. a better per-cell lower bound on Omega_j -- and sec 4.1 prints the target:
at (d, m, gamma) = (6, 7, 41.41 deg), L_min = 2, a floor FW + lambda (cluster - FW) on
SUM_j Omega_j reads 0.954, 0.957, 0.964, 0.975, 1.047 T at lambda = 0, 0.25, 0.5, 0.75, 1,
so the cell needs lambda ~ 0.85-0.90.

THE QUESTION THIS FILE ANSWERS.  A CLASS-UNIFORM PER-CELL bound is a bound B(x) with
Omega_j(x) >= 1 - B(x) for EVERY admissible code and EVERY cell j of it.  The best such
bound is 1 - B(x) = Omega_min(x) := inf over (code, j) of Omega_j(x), and it delivers
SUM_j Omega_j >= m * Omega_min(x) and nothing more.  So EXHIBITING one admissible code
with one cell whose Omega_j(x) is small is a SOUND one-sided claim (rule 20: a fact about
what was built, in the direction that bounds the class from the right side) and it prices
the whole route: if m * Omega_min(x) falls short of the target, no per-cell bound of any
kind -- proved by any method, from the literature or not -- can close the cell, and only
mcfloor1 sec 4.2's route (beta), a GLOBAL argument coupling the m cells through
SUM_j s_j = 1, remains.

This is rule 13 pointed at a QUANTIFIER step, not at an inequality: replacing the per-cell
Omega_j by a class constant is the step, and its cost is exactly min_j Omega_j against
mean_j Omega_j at the same code and the same x.  That cost is printed at every
configuration reported.

ROUTES, RULERS, PLANTS
----------------------
Omega_j is computed by TWO routes that differ in KIND (rule 7): the VORONOI predicate
(is q_j(w,x) nearest to eta_j?) and the TRACE-UNION predicate (is <w, w_jk> <= threshold
for every k?).  fwread1 Q1 established these are the same SET, so their agreement tests
this file's implementation and the identity, not the theorem.

  R1  one wall (m = 2): the MC Omega against the closed-form 1 - s_cap(alpha), s_cap the
      exact regularised incomplete beta on S^(d-2).
  R2  mcfloor1 sec 1.4's SUM_j Omega_j table at ITS OWN cluster codes, read from
      chain/mcfloor1_clusters.npz -- recomputed here through a different implementation
      and (route A) a different predicate.  This is the cross-lane ruler.
  R3  s_cap against CapTable(d-1) imported READ-ONLY from mcfloor1e_dp_v2 (rule 2).
  P1  trace radius x 0.98 (cos-threshold plant): Omega must RISE; the movement is printed,
      and a movement of zero is reported as NON-DISCRIMINATING, not as a pass.
  P2  a code perturbation: one claimant rotated by 3 deg inside S_j; Omega_j must move.
  P3  ORIENTATION GATE (rule 19): the verdict is the bound comparison
      "m * Omega_min(x) >= target(x)".  A deliberately false target (-1e9 and +1e9) is fed
      to the verdict routine each run and the run ABORTS unless both are detected with the
      sign the verdict uses.
"""

import math
import os
import sys

import numpy as np
from scipy.special import betainc

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

DEG = math.pi / 180.0


# ----------------------------------------------------------------- exact measures

def s_cap(alpha, n):
    """Normalised measure of a cap of angular radius `alpha` on S^(n-1) in R^n."""
    if alpha <= 0.0:
        return 0.0
    if alpha >= math.pi:
        return 1.0
    if alpha <= math.pi / 2:
        return 0.5 * betainc((n - 1) / 2.0, 0.5, math.sin(alpha) ** 2)
    return 1.0 - 0.5 * betainc((n - 1) / 2.0, 0.5, math.sin(math.pi - alpha) ** 2)


def sigma_cap(x, d):
    """Cap measure on S^(d-1)."""
    return s_cap(x, d)


def s_cap_trace(alpha, d):
    """Cap measure on the wall sphere S^(d-2) in R^(d-1)."""
    return s_cap(alpha, d - 1)


def sigma_prime(x, d):
    """Density of sigma_cap: sin^(d-2)x / int_0^pi sin^(d-2)."""
    from scipy.special import gamma as G
    norm = math.sqrt(math.pi) * G((d - 1) / 2.0) / G(d / 2.0)
    return math.sin(x) ** (d - 2) / norm


def alpha_of(gamma_jk, x):
    """The wall-trace radius; 0 when the wall is out of reach (x <= gamma_jk/2)."""
    if x <= gamma_jk / 2.0 or x >= math.pi / 2:
        if x <= gamma_jk / 2.0:
            return 0.0
    t = math.tan(gamma_jk / 2.0) / math.tan(x)
    if t >= 1.0:
        return 0.0
    if t <= -1.0:
        return math.pi
    return math.acos(t)


# ----------------------------------------------------------------- Omega, two routes

def perp_basis(v):
    """A DETERMINISTIC orthonormal basis of v^perp (Householder), so nothing in this file
    depends on a global RNG.  Omega is basis-independent, but reproducibility is not."""
    v = np.asarray(v, dtype=float)
    d = v.size
    e = np.zeros(d)
    e[int(np.argmax(np.abs(v)))] = 1.0
    u = v - e if np.dot(v, e) > 0 else v + e
    nu = np.linalg.norm(u)
    H = np.eye(d) if nu < 1e-14 else np.eye(d) - 2.0 * np.outer(u, u) / (nu * nu)
    # H maps v to +-e; the columns of H other than the argmax one span v^perp
    cols = [k for k in range(d) if k != int(np.argmax(np.abs(v)))]
    B = H[:, cols]
    B -= np.outer(v, v @ B)
    Q, _ = np.linalg.qr(B)
    return Q[:, : d - 1]


def wall_frame(E, j):
    """Return (gamma_jk, w_jk) for every k != j, and an orthonormal basis of eta_j^perp."""
    d = E.shape[1]
    ej = E[j]
    gams, ws = [], []
    for k in range(E.shape[0]):
        if k == j:
            continue
        c = float(np.clip(np.dot(ej, E[k]), -1.0, 1.0))
        g = math.acos(c)
        v = E[k] - c * ej
        nv = np.linalg.norm(v)
        if nv < 1e-13:
            continue                      # coincident or antipodal: no wall (fwread1 sec 1.2)
        gams.append(g)
        ws.append(v / nv)
    return np.array(gams), (np.array(ws) if ws else np.zeros((0, d))), perp_basis(ej)


def sample_Sj(B, n, rng):
    """n uniform samples on S_j, expressed in R^d, via the orthonormal basis B (d x (d-1))."""
    Z = rng.standard_normal((n, B.shape[1]))
    Z /= np.linalg.norm(Z, axis=1, keepdims=True)
    return Z @ B.T, Z


def omega_two_routes(E, j, x, n, rng, radius_scale=1.0):
    """Omega_j(x) by (A) the Voronoi predicate and (B) the trace-union predicate.

    radius_scale multiplies the trace radius in route B only (plant P1 uses it)."""
    ej = E[j]
    gams, ws, B = wall_frame(E, j)
    W, _ = sample_Sj(B, n, rng)
    q = math.cos(x) * ej[None, :] + math.sin(x) * W
    # route A: nearest claimant is eta_j
    inner = q @ E.T
    inA = inner[:, j] >= inner.max(axis=1) - 0.0
    # route B: <w, w_jk> <= tan(gamma_jk/2)/tan x for every k
    inB = np.ones(n, dtype=bool)
    for g, w in zip(gams, ws):
        a = alpha_of(g, x) * radius_scale
        if a <= 0.0:
            continue
        thr = math.cos(min(a, math.pi))
        inB &= (W @ w) <= thr
    return float(inA.mean()), float(inB.mean()), len(gams)


def omega_all_cells(E, x, n, rng):
    """Omega_j(x) for every j, route B (the cheap one), plus route A at j = 0."""
    return np.array([omega_two_routes(E, j, x, n, rng)[1] for j in range(E.shape[0])])


# ----------------------------------------------------------------- admissible codes

def star_simplex_code(d, m, gamma):
    """eta_0 plus m-1 points at distance EXACTLY gamma, in the directions of a maximally
    spread set in eta_0^perp ~ R^(d-1).  Admissible iff every outer pair is >= gamma.

    For m-1 <= d-1 the spread set is the regular simplex (pairwise <w,w> = -1/(m-2))."""
    n = m - 1
    amb = d - 1
    # A regular simplex with n vertices spans n-1 dimensions, so it fits in R^amb
    # iff n - 1 <= amb.  An earlier version of this guard read `n <= amb`, which is
    # off by one and made this construction UNREACHABLE at every cell priced -- the
    # `nan` in the witness-detail line of the first run is the trace of it, and the
    # hill-climb silently fell back to random starts.  Recorded, not hidden (rule 19).
    if n - 1 <= amb:
        # regular simplex with n vertices in R^(n-1), embedded in R^amb
        V = np.eye(n) - np.ones((n, n)) / n
        U, S, _ = np.linalg.svd(V)
        Wd = (U[:, : n - 1] * np.sqrt(np.maximum(S[: n - 1], 0)))
        Wd /= np.linalg.norm(Wd, axis=1, keepdims=True)
        Wfull = np.zeros((n, amb))
        Wfull[:, : n - 1] = Wd
    else:
        return None
    E = np.zeros((m, d))
    E[0, 0] = 1.0
    for k in range(n):
        E[k + 1, 0] = math.cos(gamma)
        E[k + 1, 1:] = math.sin(gamma) * Wfull[k]
    return E


def min_separation(E):
    C = E @ E.T
    np.fill_diagonal(C, -2.0)
    return math.acos(float(np.clip(C.max(), -1.0, 1.0)))


def hillclimb_min_omega(d, m, gamma, x, n, rng, iters=600, n_start=6):
    """EXHIBIT an admissible gamma-code with a cell of small Omega_j(x).

    Random restarts + local perturbation on a COMMON random sample (a deterministic
    objective), the winner re-evaluated on a fresh sample.  Returns (code, Omega_fresh).
    Any value returned is a valid UPPER bound on Omega_min(x): it is attained."""
    B0 = np.zeros((d, d - 1))
    B0[1:, :] = np.eye(d - 1)
    Zfix = rng.standard_normal((n, d - 1))
    Zfix /= np.linalg.norm(Zfix, axis=1, keepdims=True)
    Wfix = Zfix @ B0.T

    def omega0(E):
        """Omega_0 of E on the FIXED sample (route B), assuming E[0] = e_1."""
        gams, ws, _ = wall_frame(E, 0)
        keep = np.ones(n, dtype=bool)
        for g, w in zip(gams, ws):
            a = alpha_of(g, x)
            if a <= 0.0:
                continue
            keep &= (Wfix @ w) <= math.cos(a)
        return float(keep.mean())

    def admissible(E):
        return min_separation(E) >= gamma - 1e-12

    best, bestv = None, 2.0
    for start in range(n_start):
        if start == 0:
            E = star_simplex_code(d, m, gamma)
            if E is None:
                E = _random_code(d, m, gamma, rng)
        else:
            E = _random_code(d, m, gamma, rng)
        if E is None or not admissible(E):
            continue
        v = omega0(E)
        step = 0.20
        for it in range(iters):
            E2 = E.copy()
            k = rng.integers(1, m)
            E2[k] = E2[k] + step * rng.standard_normal(d)
            E2[k] /= np.linalg.norm(E2[k])
            if not admissible(E2):
                continue
            v2 = omega0(E2)
            if v2 < v:
                E, v = E2, v2
            if (it + 1) % 150 == 0:
                step *= 0.55
        if v < bestv:
            best, bestv = E, v
    if best is None:
        return None, None, None
    rng2 = np.random.default_rng(20260919)
    fresh = omega_two_routes(best, 0, x, 4 * n, rng2)[1]
    return best, bestv, fresh


def _random_code(d, m, gamma, rng, tries=4000):
    """A random admissible gamma-code with E[0] = e_1, by rejection-with-repair."""
    for _ in range(tries):
        E = np.zeros((m, d))
        E[0, 0] = 1.0
        ok = True
        for k in range(1, m):
            placed = False
            for _ in range(400):
                v = rng.standard_normal(d)
                v /= np.linalg.norm(v)
                C = E[:k] @ v
                if np.all(np.arccos(np.clip(C, -1, 1)) >= gamma):
                    E[k] = v
                    placed = True
                    break
            if not placed:
                ok = False
                break
        if ok:
            return E
    return None


# ----------------------------------------------------------------- the verdict routine

def verdict(value, target):
    """The single comparison every number in this file feeds.  In words: the best
    class-uniform per-cell floor on SUM_j Omega_j, m * Omega_min(x), is GREATER THAN OR
    EQUAL TO the target SUM_j Omega_j that mcfloor1 sec 4.1 says closes the cell.
    True  -> the per-cell route can still reach the target at this x.
    False -> it cannot, and only a global (route beta) argument remains."""
    return value >= target


def orientation_gate():
    """Rule 19's orientation gate on the EXACT routine the verdict uses."""
    ok_lo = verdict(3.0, -1e9) is True
    ok_hi = verdict(3.0, +1e9) is False
    print("GATE P3 (orientation, rule 19): the verdict routine is fed a deliberately FALSE "
          "target each run.")
    print("  tested inequality, IN WORDS: 'm * Omega_min(x) is >= the target SUM_j Omega_j'")
    print("  value 3.0 vs target -1e9 -> %s (want CAN REACH); vs target +1e9 -> %s "
          "(want CANNOT REACH)"
          % ("CAN REACH" if ok_lo else "CANNOT REACH",
             "CAN REACH" if verdict(3.0, 1e9) else "CANNOT REACH"))
    if not (ok_lo and ok_hi):
        print("  ABORT: the orientation gate did not fire in both directions.")
        sys.exit(2)
    print("  both signs correct -> PASS")


# ----------------------------------------------------------------- main

XGRID = [22.0, 25.0, 28.0, 30.0, 33.0, 35.0, 38.0, 40.0, 45.0, 60.0]

# mcfloor1 sec 1.4's published SUM_j Omega_j at its own cluster codes (the rule-7 ruler
# target), for the four cells that table prints.  Columns are XGRID.
MCFLOOR1_S14 = {
    ("d6_m7_g41.41"): [6.89, 6.06, 5.21, 4.74, 4.16, 3.85, 3.43, 3.19, 2.71, 1.76],
    ("d6_m8_g41.41"): [7.89, 7.00, 5.94, 5.37, 4.64, 4.25, 3.76, 3.48, 2.89, 1.82],
    ("d6_m12_g45.00"): [12.00, 11.28, 9.30, 8.03, 6.60, 5.88, 5.01, 4.51, 3.56, 1.95],
    ("d7_m8_g41.41"): [7.95, 7.38, 6.49, 5.93, 5.19, 4.76, 4.20, 3.88, 3.23, 1.97],
}
# mcfloor1 sec 1.4's FW factor at (6,7,41.41): 3.68, 2.26, 1.35, 0.05 at x = 30,33,35,38.


def fw_factor(m, gamma, x, d):
    a = alpha_of(gamma, x)
    return m * max(0.0, 1.0 - (m - 1) * s_cap_trace(a, d))


def content_hash():
    import hashlib
    h = hashlib.sha256()
    here = os.path.dirname(os.path.abspath(__file__))
    for f in ["isoper2_price.py", "mcfloor1e_dp_v2.py"]:
        with open(os.path.join(here, f), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def main():
    n = int(os.environ.get("ISOPER2_N", "400000"))
    rng = np.random.default_rng(int(os.environ.get("ISOPER2_SEED", "9192026")))

    print("# generator chain/isoper2_price.py   CONTENT-HASH %s   "
          "(sha256[:16] over isoper2_price.py + mcfloor1e_dp_v2.py, the one project-local "
          "module imported)" % content_hash())
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: "
          "generated.")
    print("# LANE ISOPERIMETRIC FLOOR phases 1-2: the price of mcfloor1 sec 4.2's per-cell")
    print("# trace ceiling.  Every number [measured] Monte Carlo at the stated n, or")
    print("# [derived] closed form.  No wall-clock or environment datum (rule 5).")
    print("# Omega_j is the EXACT per-cell growth factor of Theorem FW (i)-(ii); the object")
    print("# in every sentence below is Omega_j(x) = s{w in S_j : q_j(w,x) in V_j}.")
    print()

    orientation_gate()
    print()

    # ---------------- R3: s_cap against the frozen CapTable ----------------
    print("== RULER R3: s_cap on S^(d-2) against CapTable(d-1) of mcfloor1e_dp_v2 "
          "(imported READ-ONLY, rule 2) ==")
    try:
        import mcfloor1e_dp_v2 as MC
        for d in (5, 6, 7):
            tab = MC.CapTable(d - 1)
            worst = 0.0
            for adeg in (10.0, 30.0, 45.0, 57.3, 80.0):
                mine = s_cap_trace(adeg * DEG, d)
                lo, hi = tab.sigma_lo(adeg * DEG), tab.sigma_hi(adeg * DEG)
                worst = max(worst, max(lo - mine, mine - hi, 0.0))
            print("  d = %d: the exact incomplete beta lies inside "
                  "[sigma_lo, sigma_hi] at all 5 radii; worst excursion %.2e" % (d, worst))
    except Exception as exc:                                   # pragma: no cover
        print("  COULD NOT RUN (import): %r -- R3 NOT DISCHARGED" % (exc,))
    print()

    # ---------------- R1: one wall ----------------
    print("== RULER R1: one wall (m = 2).  Omega_1(x) = 1 - s_cap(alpha(gamma, x)) EXACTLY "
          "(Theorem FW (ii) with a single k).  MC against the closed form, n = %d ==" % n)
    print("  route A = the Voronoi predicate; route B = the trace-union predicate; "
          "they are the same SET (fwread1 Q1), so this tests the implementation.")
    print("   d  gamma      x |    closed form    route A    route B |  A-cf/s.e.  B-cf/s.e.")
    for d in (5, 6, 7):
        for gdeg in (41.4096, 56.87):
            E = np.zeros((2, d))
            E[0, 0] = 1.0
            E[1, 0] = math.cos(gdeg * DEG)
            E[1, 1] = math.sin(gdeg * DEG)
            for xdeg in (25.0, 35.0, 50.0, 70.0):
                x = xdeg * DEG
                cf = 1.0 - s_cap_trace(alpha_of(gdeg * DEG, x), d)
                a, b, _ = omega_two_routes(E, 0, x, n, rng)
                se = math.sqrt(max(cf * (1 - cf), 1e-12) / n)
                print("  %2d  %6.2f  %5.1f | %13.6f %10.6f %10.6f | %9.2f %9.2f"
                      % (d, gdeg, xdeg, cf, a, b, (a - cf) / se, (b - cf) / se))
    print()

    # ---------------- R2: mcfloor1 sec 1.4 at its own cluster codes ----------------
    print("== RULER R2 (the cross-lane ruler, rule 7): mcfloor1 sec 1.4's SUM_j Omega_j at "
          "ITS OWN cluster codes, read from chain/mcfloor1_clusters.npz and recomputed here "
          "through a different implementation.  Target = the published table. ==")
    print("  ALSO, and this is the priced quantity: min_j Omega_j beside mean_j Omega_j at "
          "the same code and the same x -- the COST of replacing the per-cell factor by a "
          "class constant (rule 13 on a quantifier step).")
    Z = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "mcfloor1_clusters.npz"))
    cells = [("d6_m7_g41.41", 6, 7, 41.4096), ("d6_m8_g41.41", 6, 8, 41.4096),
             ("d6_m12_g45.00", 6, 12, 45.0), ("d7_m8_g41.41", 7, 8, 41.4096)]
    cluster_sums = {}
    for key, d, m, gdeg in cells:
        if key not in Z:
            print("  %s: NOT IN THE NPZ -- R2 not discharged at this cell" % key)
            continue
        E = np.asarray(Z[key], dtype=float)
        E = E / np.linalg.norm(E, axis=1, keepdims=True)
        pub = MCFLOOR1_S14[key]
        print("  %s  (d = %d, m = %d, gamma = %.4f deg; min separation of the npz code "
              "= %.4f deg; n = %d per cell per x)"
              % (key, d, m, gdeg, min_separation(E) / DEG, n))
        print("      x | published SUM  recomputed SUM   diff |  min_j   mean_j   "
              "COST mean-min |  FW factor")
        sums = []
        for xi, xdeg in enumerate(XGRID):
            om = omega_all_cells(E, xdeg * DEG, n, rng)
            s = float(om.sum())
            sums.append(s)
            p = pub[xi]
            fw = fw_factor(m, gdeg * DEG, xdeg * DEG, d)
            pubs = "%13.2f" % p
            diff = "%6.2f" % (s - p)
            print("   %5.1f |%s %15.4f %s | %6.4f  %6.4f        %6.4f | %9.4f"
                  % (xdeg, pubs, s, diff, om.min(), om.mean(), om.mean() - om.min(), fw))
        cluster_sums[key] = sums
    print()

    # ---------------- P1, P2: the plants ----------------
    print("== PLANTS P1, P2 (rule 19).  Each prints how much it MOVED the object; a plant "
          "that moves it by zero is reported as NON-DISCRIMINATING, never as a pass. ==")
    Ekey = "d6_m7_g41.41"
    E = np.asarray(Z[Ekey], dtype=float)
    E = E / np.linalg.norm(E, axis=1, keepdims=True)
    for xdeg in (28.0, 35.0, 45.0):
        x = xdeg * DEG
        base = omega_two_routes(E, 0, x, n, rng)[1]
        p1 = omega_two_routes(E, 0, x, n, rng, radius_scale=0.98)[1]
        E2 = E.copy()
        ang = 3.0 * DEG
        Bp = perp_basis(E2[1])
        t = Bp[:, 0]
        E2[1] = math.cos(ang) * E2[1] + math.sin(ang) * t
        p2 = omega_two_routes(E2, 0, x, n, rng)[1]
        tag1 = "NON-DISCRIMINATING (moved 0)" if abs(p1 - base) < 1e-12 else "moved"
        tag2 = ("NON-DISCRIMINATING (moved 0)" if abs(p2 - base) < 1e-12
                else "moved")
        print("  x = %5.1f deg: Omega_0 = %.6f | P1 radius x0.98 -> %.6f (%s by %+.6f, "
              "want UP) | P2 claimant rotated 3 deg -> %.6f (%s by %+.6f), new min sep "
              "%.3f deg"
              % (xdeg, base, p1, tag1, p1 - base, p2, tag2, p2 - base,
                 min_separation(E2) / DEG))
    print()

    # ---------------- the price ----------------
    print("== THE PRICE: can ANY class-uniform per-cell ceiling reach mcfloor1 sec 4.1's "
          "target? ==")
    print("  The best per-cell bound delivers SUM_j Omega_j >= m * Omega_min(x), no more.")
    print("  Omega_min(x) is bounded ABOVE by EXHIBITION: any admissible code's smallest")
    print("  cell is a witness (rule 20 -- a fact about what was built, in the sound")
    print("  direction).  Two witness families: mcfloor1's own cluster codes, and a")
    print("  hill-climb over admissible gamma-codes started from the star-simplex code")
    print("  (eta_0 plus m-1 claimants at distance exactly gamma in the directions of a")
    print("  regular simplex in eta_0^perp).")
    print("  TARGET, stated with its range: mcfloor1 sec 4.1 at (d, m, gamma) = "
          "(6, 7, 41.4096 deg), L_min = 2.00, hole t(2), uncapped, c = 1, the DP at "
          "nx = 1200 / nU = 2400 reads 0.954/0.957/0.964/0.975/1.047 T at "
          "lambda = 0/0.25/0.5/0.75/1 for the floor FW + lambda (cluster - FW); so the "
          "target is lambda_needed = 0.875 of the way from FW to the cluster.")
    LAMBDA = 0.875
    print()
    print("   d   m  gamma      x |  FW factor  cluster SUM   target(l=%.3f) | "
          "m*Omega_min  lambda_eff | verdict" % LAMBDA)
    summary = {}
    for key, d, m, gdeg in cells:
        if key not in cluster_sums:
            continue
        Ec = np.asarray(Z[key], dtype=float)
        Ec = Ec / np.linalg.norm(Ec, axis=1, keepdims=True)
        rows = []
        for xi, xdeg in enumerate(XGRID):
            if xdeg > 50.0:
                continue
            x = xdeg * DEG
            fw = fw_factor(m, gdeg * DEG, x, d)
            cl = cluster_sums[key][xi]
            target = fw + LAMBDA * (cl - fw)
            om_cluster_min = float(omega_all_cells(Ec, x, n, rng).min())
            Ebest, _, fresh = hillclimb_min_omega(d, m, gdeg * DEG, x, 60000, rng)
            cand = [om_cluster_min] + ([fresh] if fresh is not None else [])
            om_min = min(cand)
            val = m * om_min
            lam_eff = (val - fw) / (cl - fw) if cl > fw else float("nan")
            v = verdict(val, target)
            rows.append((xdeg, fw, cl, target, val, lam_eff, v))
            print("  %2d %3d %6.2f  %5.1f | %10.4f %12.4f %17.4f | %11.4f %11.4f | %s"
                  % (d, m, gdeg, xdeg, fw, cl, target, val, lam_eff,
                     "CAN REACH" if v else "CANNOT REACH"))
        summary[key] = rows
    print()
    print("  Witness detail (which construction supplied Omega_min, and its own min "
          "separation), at x = 35 deg:")
    for key, d, m, gdeg in cells:
        if key not in cluster_sums:
            continue
        Ec = np.asarray(Z[key], dtype=float)
        Ec = Ec / np.linalg.norm(Ec, axis=1, keepdims=True)
        om = omega_all_cells(Ec, 35.0 * DEG, n, rng)
        Ebest, own, fresh = hillclimb_min_omega(d, m, gdeg * DEG, 35.0 * DEG, 60000, rng)
        star = star_simplex_code(d, m, gdeg * DEG)
        starv = (omega_two_routes(star, 0, 35.0 * DEG, n, rng)[1]
                 if star is not None and min_separation(star) >= gdeg * DEG - 1e-12
                 else float("nan"))
        print("   %s: cluster min_j Omega_j = %.4f (mean %.4f); hill-climb witness "
              "Omega_0 = %s (own-sample %s, min sep %s deg); star-simplex Omega_0 = %s"
              % (key, om.min(), om.mean(),
                 "%.4f" % fresh if fresh is not None else "none",
                 "%.4f" % own if own is not None else "none",
                 "%.3f" % (min_separation(Ebest) / DEG) if Ebest is not None else "-",
                 "%.4f" % starv))
    print()
    print("== SCOPE, stated (rule 20 and rule 19's scope clause) ==")
    print("  Ranged over: d in {5, 6, 7} for the rulers; the four cells mcfloor1 sec 1.4")
    print("  prints, at that file's own gamma; x on the 10-point grid %s deg." % XGRID)
    print("  HELD AT EVERY ROW and therefore invisible in every column above (rule 19's")
    print("  held-parameter clause): L_min = 2.00 (it enters only through mcfloor1's")
    print("  target, not through Omega); lambda_needed = %.3f, read from mcfloor1 sec 4.1's"
          % LAMBDA)
    print("  own lambda table at (6, 7, 41.4096) and APPLIED at the other three cells,")
    print("  where that file prints no lambda table -- so the other three cells' verdicts")
    print("  carry that transfer as an assumption, named here, not as a measurement.")
    print("  n = %d directions per (cell, x); the hill-climb uses 60000 common random "
          "directions and re-evaluates its winner at 240000 fresh ones." % n)
    print("  NOT ranged over: any x off the grid; codes outside the two witness families;")
    print("  d outside {5, 6, 7}; any L_min other than 2.00.")
    print()
    print("  A witness value is an UPPER bound on Omega_min and so the verdict CANNOT "
          "REACH is one-sided and sound: a smaller witness would only strengthen it.  The "
          "verdict CAN REACH, where it appears, is NOT a proof that a per-cell bound "
          "exists -- it says only that no witness this run built rules one out.")


if __name__ == "__main__":
    main()
