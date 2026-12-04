#!/usr/bin/env python3
"""
eth3_profile.py -- independent attack on L3 of the (E-theta') campaign.

NAMESPACE eth3_.  Writes nothing outside chain/eth3_*.  Imports nothing from
the frozen shared modules.  Written without reading chain/eth2_l3*.py, so that
every number here is an independent ruler for the eth2 route (workspace rule 7).

----------------------------------------------------------------------------
WHAT THIS COMPUTES
----------------------------------------------------------------------------
Setting: C a packing of unit balls in R^d (pairwise centre distance >= 2),
c_0 = 0 a NON-VERTEX of conv C (equivalently 0 in conv(C \ {0})).  Write
H_0 for the Dirichlet-Voronoi cell of 0, D_0 = H_0 ∩ (conv C ⊕ B).  L3 is

        (L3)   V(D_0) >= 2 kappa_{d-1}   for every such cell,  d >= 5,

equivalently, in the radial (E-rho) form,  E_u[ rho_0(u)^d ] >= 2/K(d).

D_0 is star-shaped about 0 with radial function rho_0 = min(rho^H, rho^K),
rho^H the radial function of H_0 and rho^K that of conv C ⊕ B.  Writing the
other centres as c_j = r_j ehat_j (r_j >= 2) and a_j(u) = <u, ehat_j>:

    rho^H(u) = min_{j : a_j > 0} r_j / (2 a_j)                       (EXACT)
    rho^K(u) >= max_j cap_{r_j}(a_j)                                 (LOWER BD)

where cap_r is the radial function of the single capsule [0, r ehat] ⊕ B; the
lower bound holds because conv C ⊕ B contains every such capsule.  So

    rho_0(u) >= rhohat(u) := min( rho^H(u),  max_j cap_{r_j}(a_j(u)) )

is a RIGOROUS ONE-SIDED BOUND: a computed margin >= 0 certifies the
configuration, and no looseness can manufacture a false violation.  Define

    (L3-B)   E_u[ rhohat(u)^d ] >= 2/K(d)      "the capsule-star relaxation"

(L3-B) => (L3).  (L3-B) is the object this file tests.  It is stated over
CONFIGURATIONS -- direction AND radius -- on purpose; see MODE --sep.

----------------------------------------------------------------------------
THE THREE THINGS THIS FILE IS FOR
----------------------------------------------------------------------------
1. --anchor   A closed-form identity, proved in the notes, that pins the
              equality case exactly:  for the touching sausage code {+-e_1},
              E[rhohat^d] = 2/K(d) EXACTLY, because
                 int_0^{1/sqrt2} (1-a^2)^{-3/2} da            = 1
                 int_{45deg}^{0} ... = int_0^{pi/4} tan^{d-2} sec^2 = 1/(d-1)
              and 2 c_d (1 + 1/(d-1)) = 2 c_d d/(d-1) = 2/K(d).
              This is an exact anchor evaluated on the code path under test
              (A.9's lesson), not a degenerate branch.

2. --codes    The DISTANCE-2 sub-family: every neighbour at exactly r_j = 2,
              which forces the direction set to be a 60-degree spherical code.
              Reproduces the classical families as a cross-check ruler.

3. --sep      THE POINT OF THIS FILE.  r_j = 2 for all j is NOT without loss
              of generality.  Two centres at distance 2*sqrt(2) from 0 may be
              only arccos(3/4) = 41.41 degrees apart and still 2 apart from
              each other.  So the direction sets that a real packing produces
              are NOT 60-degree codes, and any relaxation that fixes r_j = 2
              while restricting to 60-degree codes is testing a strictly
              smaller class than L3 needs.  --sep sweeps the separation and
              the radii together, over the honest constraint
                    r_i^2 + r_j^2 - 2 r_i r_j <ehat_i,ehat_j> >= 4.

4. --adv      Adversarial descent over honest configurations (directions and
              radii free), minimising E[rhohat^d].

----------------------------------------------------------------------------
ANCHORS PRINTED ON EVERY RUN (a validation that does not exercise the code
path under test is not a validation):
  * sausage {+-2e_1}          -> E[rhohat^d] = 2/K(d) exactly   (equality case)
  * stretched sausage r=2h    -> v = K(d)/2 + h  (L1 closed form, off-equality)
  * a DIAGNOSTIC family that MUST fall below target, so the pipeline can fail.
"""

import argparse
import itertools
import math
import sys

import numpy as np

# ---------------------------------------------------------------- constants


def kappa(d):
    """Volume of the unit d-ball."""
    return math.pi ** (d / 2.0) / math.gamma(d / 2.0 + 1.0)


def K(d):
    return kappa(d) / kappa(d - 1)


def target(d):
    """The (E-rho) target 2 kappa_{d-1} / kappa_d = 2/K(d)."""
    return 2.0 / K(d)


def c_marg(d):
    """Density normaliser of <u,e> for u uniform on S^{d-1}:
       f(a) = 2 c_d (1-a^2)^{(d-3)/2} on [0,1] for |<u,e>|."""
    return math.gamma(d / 2.0) / (math.sqrt(math.pi) * math.gamma((d - 1) / 2.0))


# ------------------------------------------------------------ radial pieces


def cap_radial(a, r):
    """Radial function about 0 of the capsule [0, r*ehat] ⊕ B^d, in a
    direction u with a = <u, ehat>.  Vectorised in a; r scalar or same shape.

    a <= 0                     : nearest segment point is 0, so radial = 1.
    0 < a <= r/sqrt(1+r^2)     : the ray exits through the cylindrical side,
                                 t sqrt(1-a^2) = 1, radial = 1/sqrt(1-a^2).
    a  > r/sqrt(1+r^2)         : the ray exits through the far cap,
                                 t^2 - 2 t a r + r^2 = 1,
                                 radial = a r + sqrt(a^2 r^2 - r^2 + 1).
    The two branches agree at the switch (both equal sqrt(1+r^2)).
    """
    a = np.asarray(a, dtype=float)
    r = np.asarray(r, dtype=float)
    out = np.ones_like(a)
    switch = r / np.sqrt(1.0 + r * r)
    cyl = (a > 0.0) & (a <= switch)
    far = a > switch
    with np.errstate(invalid="ignore", divide="ignore"):
        out = np.where(cyl, 1.0 / np.sqrt(np.maximum(1.0 - a * a, 1e-300)), out)
        disc = np.maximum(a * a * r * r - r * r + 1.0, 0.0)
        out = np.where(far, a * r + np.sqrt(disc), out)
    return out


def rhohat(U, dirs, radii):
    """rhohat(u) = min( wall, capsule-star ) for each row u of U.

    U     : (m, d) unit vectors
    dirs  : (k, d) unit neighbour directions
    radii : (k,)   neighbour distances, all >= 2

    Returns (m,) array.  This is a RIGOROUS LOWER BOUND on rho_0.
    """
    A = U @ dirs.T                                   # (m,k) inner products
    # --- wall: min_j r_j / (2 a_j) over a_j > 0
    with np.errstate(divide="ignore", invalid="ignore"):
        W = np.where(A > 0.0, radii[None, :] / (2.0 * A), np.inf)
    wall = W.min(axis=1)
    # --- capsule star: max_j cap_{r_j}(a_j)
    Cst = cap_radial(A, radii[None, :])
    star = Cst.max(axis=1)
    return np.minimum(wall, star)


def rhohat_axis_only(U, dirs):
    """The r_j == 2 special case, h(A) = 1/max(A, sqrt(1-A^2)), A = max_j a_j.

    Kept as a SEPARATE code path so that it can be cross-checked against
    rhohat(...) with radii == 2; the two must agree to machine precision.
    """
    A = (U @ dirs.T).max(axis=1)
    A = np.clip(A, 0.0, 1.0)
    return 1.0 / np.maximum(A, np.sqrt(np.maximum(1.0 - A * A, 0.0)))


# ------------------------------------------------------------------ sampling


def sphere(m, d, rng):
    X = rng.standard_normal((m, d))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    return X


def evaluate(dirs, radii, d, nsamp, rng, batch=None):
    """Monte-Carlo E[rhohat^d] with a 3-sigma bound.  Returns (mean, 3se)."""
    tot = 0.0
    tot2 = 0.0
    n = 0
    dirs = np.asarray(dirs, dtype=float)
    radii = np.asarray(radii, dtype=float)
    if batch is None:
        # keep the (m,k) inner-product matrix under ~2e7 entries
        batch = int(min(200000, max(2000, 20000000 // max(1, len(dirs)))))
    while n < nsamp:
        m = min(batch, nsamp - n)
        U = sphere(m, d, rng)
        val = rhohat(U, dirs, radii) ** d
        tot += val.sum()
        tot2 += (val * val).sum()
        n += m
    mean = tot / n
    var = max(tot2 / n - mean * mean, 0.0)
    return mean, 3.0 * math.sqrt(var / n)


# ------------------------------------------------------- the closed form(s)


def axis_exact(d):
    """E[rhohat^d] for the touching sausage code {+- e_1}, in closed form.

    A(u) = |u_1|, density f(a) = 2 c_d (1-a^2)^{(d-3)/2} on [0,1].
        int_0^{1/sqrt2} (1-a^2)^{(d-3)/2} (1-a^2)^{-d/2}  da
              = int_0^{1/sqrt2} (1-a^2)^{-3/2} da = [a/sqrt(1-a^2)] = 1
        int_{1/sqrt2}^{1} (1-a^2)^{(d-3)/2} a^{-d} da
              = int_0^{pi/4} tan^{d-2}(t) sec^2(t) dt = 1/(d-1)
    so the total is 2 c_d (1 + 1/(d-1)) = 2 c_d d/(d-1), which equals 2/K(d).
    """
    return 2.0 * c_marg(d) * d / (d - 1.0)


def stretched_sausage_exact(d, h):
    """v = V(D_0)/kappa_{d-1} for the END cell of a collinear pair at gap 2h
    is K(d)/2 + h  (L1, prototype 2.1).  For the INTERIOR cell of a chain with
    both gaps 2h it is 2h.  Returned in E[rho^d] units: v/K(d)."""
    return (2.0 * h) / K(d)


# ------------------------------------------------------------------- codes


def code_axis(d):
    e = np.zeros((2, d))
    e[0, 0] = 1.0
    e[1, 0] = -1.0
    return e


def code_simplex(d):
    """d+1 unit vectors, pairwise inner product -1/d (regular simplex)."""
    M = np.vstack([np.eye(d + 1)[i] for i in range(d + 1)])
    M = M - M.mean(axis=0, keepdims=True)
    # embed the d-dim affine hull into R^d
    Q, _ = np.linalg.qr(M.T)
    V = (M @ Q[:, :d])
    V /= np.linalg.norm(V, axis=1, keepdims=True)
    return V


def code_crosspolytope(d):
    V = np.zeros((2 * d, d))
    for i in range(d):
        V[2 * i, i] = 1.0
        V[2 * i + 1, i] = -1.0
    return V


def code_Dd_kissing(d):
    """The D_d kissing configuration: (+-1,+-1,0,...,0)/sqrt(2), 2d(d-1) of
    them; minimum angle 60 degrees."""
    V = []
    for i in range(d):
        for j in range(i + 1, d):
            for si in (1.0, -1.0):
                for sj in (1.0, -1.0):
                    v = np.zeros(d)
                    v[i] = si
                    v[j] = sj
                    V.append(v / math.sqrt(2.0))
    return np.array(V)


def _grow_code(d, cos_max, rng, kmax, tries, seed_axis=True):
    """Greedy random spherical code with pairwise <e_i,e_j> <= cos_max.
    Seeded with +- e_1 so that 0 lies in the hull.  Vectorised: candidates
    are tested against the whole accepted set in one matmul."""
    buf = np.zeros((kmax + 2, d))
    n = 0
    if seed_axis:
        buf[0, 0] = 1.0
        buf[1, 0] = -1.0
        n = 2
    done = 0
    chunk = 4096
    while done < tries and n < kmax:
        m = min(chunk, tries - done)
        done += m
        Cand = rng.standard_normal((m, d))
        Cand /= np.linalg.norm(Cand, axis=1, keepdims=True)
        for i in range(m):
            v = Cand[i]
            if n == 0 or float(np.max(buf[:n] @ v)) <= cos_max + 1e-12:
                buf[n] = v
                n += 1
                if n >= kmax:
                    break
    return buf[:n].copy()


def greedy_code(d, cos_max, k, rng, tries=20000):
    return _grow_code(d, cos_max, rng, kmax=k, tries=tries)


def maximal_code(d, cos_max, rng, tries=40000, kmax=1200):
    """Greedily grow a MAXIMAL code at the given separation (denser codes are
    the ones that hurt, so this is the adversarial end)."""
    return _grow_code(d, cos_max, rng, kmax=kmax, tries=tries)


def in_hull_lp(pts, tol=1e-9):
    """Is 0 in conv(pts)?  Exact-ish via scipy linprog (feasibility)."""
    from scipy.optimize import linprog

    pts = np.asarray(pts, dtype=float)
    k, d = pts.shape
    A_eq = np.vstack([pts.T, np.ones((1, k))])
    b_eq = np.concatenate([np.zeros(d), [1.0]])
    res = linprog(np.zeros(k), A_eq=A_eq, b_eq=b_eq,
                  bounds=[(0.0, None)] * k, method="highs")
    return bool(res.success) and res.status == 0


# ------------------------------------------------------------------- modes


def mode_anchor(dims, nsamp, rng, out):
    p = out
    p("=" * 78)
    p("MODE --anchor : exact closed forms, and the engine against them")
    p("=" * 78)
    p("")
    p("A1. The axis identity.  For the touching sausage {+-2e_1} the capsule-")
    p("    star relaxation is EXACT (it is the unit cylinder) and")
    p("        E[rhohat^d] = 2 c_d d/(d-1) = 2/K(d)   for every d.")
    p("    The two integrals are 1 and 1/(d-1); both are checked numerically")
    p("    against high-accuracy quadrature below, then against the engine.")
    p("")
    from scipy.integrate import quad

    p(f"{'d':>4} {'int1 (=1)':>16} {'int2 (=1/(d-1))':>18} "
      f"{'2 c_d d/(d-1)':>16} {'2/K(d)':>16} {'rel diff':>12}")
    for d in dims:
        i1, _ = quad(lambda a: (1.0 - a * a) ** (-1.5), 0.0, 1.0 / math.sqrt(2.0),
                     epsabs=1e-13, epsrel=1e-13)
        i2, _ = quad(lambda t: math.tan(t) ** (d - 2) / math.cos(t) ** 2,
                     0.0, math.pi / 4.0, epsabs=1e-13, epsrel=1e-13)
        lhs = axis_exact(d)
        rhs = target(d)
        p(f"{d:>4} {i1:>16.12f} {i2:>18.12f} {lhs:>16.10f} {rhs:>16.10f} "
          f"{abs(lhs - rhs) / rhs:>12.2e}")
    p("")
    p("A2. The engine on the same input (this is the code path under test).")
    p("    Two independently written evaluators must agree: rhohat(...) with")
    p("    radii == 2 and the h(A) special case.")
    p("")
    p(f"{'d':>4} {'MC E[rhohat^d]':>16} {'3se':>10} {'exact':>14} "
      f"{'(MC-ex)/se':>12} {'|rhohat-h|':>12}")
    for d in dims:
        dirs = code_axis(d)
        radii = np.full(len(dirs), 2.0)
        m, se = evaluate(dirs, radii, d, nsamp, rng)
        ex = target(d)
        U = sphere(20000, d, rng)
        disc = float(np.abs(rhohat(U, dirs, radii) - rhohat_axis_only(U, dirs)).max())
        p(f"{d:>4} {m:>16.8f} {se:>10.6f} {ex:>14.8f} "
          f"{(m - ex) / (se / 3.0):>12.2f} {disc:>12.2e}")
    p("")
    p("A3. OFF the equality case: the stretched collinear pair, gap 2h.  The")
    p("    interior cell of a chain with both gaps 2h has v = 2h exactly, so")
    p("    E[rho^d] = 2h/K(d).  The relaxation is again exact here (the cell")
    p("    is the cylinder of half-length h) -- an anchor that moves.")
    p("")
    p(f"{'d':>4} {'h':>6} {'MC':>16} {'3se':>10} {'exact 2h/K':>14} {'(MC-ex)/se':>12}")
    for d in dims:
        for h in (1.0, 1.2, 1.5):
            dirs = code_axis(d)
            radii = np.full(2, 2.0 * h)
            m, se = evaluate(dirs, radii, d, nsamp, rng)
            ex = stretched_sausage_exact(d, h)
            p(f"{d:>4} {h:>6.2f} {m:>16.8f} {se:>10.6f} {ex:>14.8f} "
              f"{(m - ex) / (se / 3.0):>12.2f}")
    p("")


def mode_codes(dims, nsamp, rng, out):
    p = out
    p("=" * 78)
    p("MODE --codes : the DISTANCE-2 sub-family (all r_j = 2)")
    p("=" * 78)
    p("")
    p("Every neighbour at exactly distance 2, so the direction set is forced")
    p("to be a 60-degree spherical code.  0 must be in the hull of the code")
    p("(exact LP) so that theta_0 = 0 and (E-theta') allows ZERO deficiency.")
    p("E[rhohat^d] is a RIGOROUS LOWER BOUND; only lo3 = value - 3se certifies.")
    p("The DIAG rows are unseparated direction sets: they are NOT realisable")
    p("with r_j = 2 and MUST fall below target -- a pipeline that cannot fail")
    p("is not a test.")
    p("")
    for d in dims:
        tgt = target(d)
        p(f"--- d = {d}   K(d) = {K(d):.6f}   target 2/K(d) = {tgt:.6f} ---")
        p(f"{'family':>26} {'k':>5} {'minang':>8} {'hull0':>6} "
          f"{'E[rhohat^d]':>13} {'3se':>9} {'lo3':>12} {'ratio':>8}")
        fams = [("axis (ANCHOR)", code_axis(d)),
                ("simplex", code_simplex(d)),
                ("crosspolytope", code_crosspolytope(d))]
        if d <= 8:
            fams.append((f"D{d} kissing", code_Dd_kissing(d)))
        for k in (7, 12, 24):
            fams.append((f"greedy{k}", greedy_code(d, 0.5, k, rng)))
        fams.append(("greedy-maximal", maximal_code(d, 0.5, rng)))
        fams.append(("DIAG unsep60", greedy_code(d, 0.98, 60, rng)))
        fams.append(("DIAG unsep400", greedy_code(d, 0.999, 400, rng)))
        for name, V in fams:
            V = np.asarray(V, dtype=float)
            G = V @ V.T
            np.fill_diagonal(G, -1.0)
            minang = math.degrees(math.acos(min(1.0, max(-1.0, float(G.max())))))
            hull = in_hull_lp(V)
            radii = np.full(len(V), 2.0)
            m, se = evaluate(V, radii, d, nsamp, rng)
            tag = ""
            if name.startswith("DIAG"):
                tag = "  DIAG: must fall below"
            p(f"{name:>26} {len(V):>5} {minang:>8.2f} {str(hull):>6} "
              f"{m:>13.6f} {se:>9.6f} {m - se:>+12.6f} {m / tgt:>8.4f}{tag}")
        p("")


def honest_min_angle(r_i, r_j):
    """Largest allowed <ehat_i,ehat_j> for two centres at radii r_i, r_j from
    the test centre, given |c_i - c_j| >= 2.  Returns cos of the min angle."""
    return (r_i * r_i + r_j * r_j - 4.0) / (2.0 * r_i * r_j)


def mode_sep(dims, nsamp, rng, out):
    p = out
    p("=" * 78)
    p("MODE --sep : r_j = 2 is NOT without loss of generality")
    p("=" * 78)
    p("")
    p("Two centres at distance R from 0 satisfy |c_i - c_j| >= 2 as soon as")
    p("   <ehat_i,ehat_j> <= (2R^2 - 4)/(2R^2) = 1 - 2/R^2,")
    p("so at R = 2 the directions are 60-degree separated but at R = 2sqrt2")
    p("they may be arccos(3/4) = 41.41 degrees apart.  Larger R relaxes the")
    p("separation without bound.  A relaxation that fixes r_j = 2 AND restricts")
    p("to 60-degree codes is therefore testing a PROPER SUBSET of the")
    p("configurations L3 has to cover.  This mode walks the honest family:")
    p("all neighbours on a common shell of radius R, at the tightest")
    p("separation that R allows.")
    p("")
    p("Both effects are present and pull opposite ways:")
    p("  * larger R  ->  the Voronoi walls move OUT   (helps: bigger cell)")
    p("  * larger R  ->  the code may be DENSER       (hurts: more walls)")
    p("")
    for d in dims:
        tgt = target(d)
        p(f"--- d = {d}   target 2/K(d) = {tgt:.6f} ---")
        p(f"{'R':>7} {'cos_max':>9} {'minang':>8} {'k':>5} {'hull0':>6} "
          f"{'E[rhohat^d]':>13} {'3se':>9} {'lo3':>12} {'ratio':>8}")
        for R in (2.0, 2.1, 2.25, 2.5, 2.75, 2.0 * math.sqrt(2.0), 3.0, 3.5, 4.0):
            cmax = 1.0 - 2.0 / (R * R)
            V = maximal_code(d, cmax, rng, tries=40000)
            radii = np.full(len(V), R)
            hull = in_hull_lp(V)
            m, se = evaluate(V, radii, d, nsamp, rng)
            G = V @ V.T
            np.fill_diagonal(G, -1.0)
            minang = math.degrees(math.acos(min(1.0, max(-1.0, float(G.max())))))
            p(f"{R:>7.4f} {cmax:>9.4f} {minang:>8.2f} {len(V):>5} {str(hull):>6} "
              f"{m:>13.6f} {se:>9.6f} {m - se:>+12.6f} {m / tgt:>8.4f}")
        p("")
    p("MIXED-RADIUS families: a dense far shell plus a near shell.  The far")
    p("shell is what a 60-degree-code relaxation cannot see.")
    p("")
    for d in dims:
        tgt = target(d)
        p(f"--- d = {d}   target 2/K(d) = {tgt:.6f} ---")
        p(f"{'family':>34} {'k':>5} {'hull0':>6} {'minpair':>9} "
          f"{'E[rhohat^d]':>13} {'3se':>9} {'lo3':>12} {'ratio':>8}")
        near = code_axis(d)
        for R in (2.5, 2.0 * math.sqrt(2.0), 3.0, 4.0):
            cmax = 1.0 - 2.0 / (R * R)
            far = maximal_code(d, cmax, rng, tries=40000)
            V = np.vstack([near, far])
            radii = np.concatenate([np.full(len(near), 2.0), np.full(len(far), R)])
            P = V * radii[:, None]
            Dm = np.linalg.norm(P[:, None, :] - P[None, :, :], axis=2)
            np.fill_diagonal(Dm, np.inf)
            minpair = float(Dm.min())
            hull = in_hull_lp(P)
            m, se = evaluate(V, radii, d, nsamp, rng)
            ok = "" if minpair >= 2.0 - 1e-9 else "  ** NOT A PACKING **"
            p(f"{'axis + shell R=%.4f' % R:>34} {len(V):>5} {str(hull):>6} "
              f"{minpair:>9.4f} {m:>13.6f} {se:>9.6f} {m - se:>+12.6f} "
              f"{m / tgt:>8.4f}{ok}")
        p("")


def mode_near(dims, nsamp, rng, out):
    """(L3-C): the relaxation a real packing actually forces.

    A neighbour at r_j > 2 sqrt2 has its Voronoi wall at distance > sqrt2,
    and the cylinder branch of the capsule bound never exceeds sqrt2, so such
    a wall CANNOT bind the bound.  Discarding those neighbours from the wall
    is therefore legitimate -- but the neighbours that survive are only
    arccos(3/4) = 41.41 degrees apart, NOT 60.  Hence:

      rhohat(u) >= h(A_near(u))          where A_near > 0
      rhohat(u) >= sqrt2                 where A_near <= 0
                                          (only far walls act there)

    with A_near the max over neighbours at distance <= 2 sqrt2, a set with
    pairwise inner product <= 3/4 and NO hull condition.
    """
    p = out
    p("=" * 78)
    p("MODE --near : (L3-C), the 41.41-degree code the packing really forces")
    p("=" * 78)
    p("")
    p(mode_near.__doc__)
    p("This mode evaluates the (L3-C) functional on MAXIMAL codes at each")
    p("separation from 60 down to 41.41 degrees.  A row below target does NOT")
    p("refute L3: it refutes (L3-C), i.e. it says that discarding the far")
    p("neighbours' HULL contribution while keeping the near neighbours' walls")
    p("is too lossy, and the honest relaxation must retain the capsule star.")
    p("")
    for d in dims:
        tgt = target(d)
        p(f"--- d = {d}   target 2/K(d) = {tgt:.6f} ---")
        p(f"{'sep(deg)':>9} {'cos_max':>9} {'k':>6} {'P[A<=0]':>10} "
          f"{'(L3-C) value':>14} {'3se':>9} {'lo3':>12} {'ratio':>8}")
        for cmax in (0.50, 0.55, 0.60, 0.65, 0.70, 0.75):
            V = maximal_code(d, cmax, rng, tries=120000, kmax=4000)
            sep = math.degrees(math.acos(cmax))
            tot = tot2 = 0.0
            n = 0
            batch = int(min(200000, max(2000, 20000000 // max(1, len(V)))))
            nzero = 0
            while n < nsamp:
                m = min(batch, nsamp - n)
                U = sphere(m, d, rng)
                A = (U @ V.T).max(axis=1)
                pos = A > 0.0
                nzero += int((~pos).sum())
                Ac = np.clip(A, 0.0, 1.0)
                hh = 1.0 / np.maximum(Ac, np.sqrt(np.maximum(1.0 - Ac * Ac, 0.0)))
                val = np.where(pos, hh ** d, 2.0 ** (d / 2.0))
                tot += val.sum()
                tot2 += (val * val).sum()
                n += m
            mean = tot / n
            se3 = 3.0 * math.sqrt(max(tot2 / n - mean * mean, 0.0) / n)
            p(f"{sep:>9.2f} {cmax:>9.2f} {len(V):>6} {nzero / n:>10.6f} "
              f"{mean:>14.6f} {se3:>9.6f} {mean - se3:>+12.6f} "
              f"{mean / tgt:>8.4f}")
        p("")


def random_config(d, k, rng, rmin=2.0, rmax=3.2, tries=20000):
    """A random honest configuration: k centres with |c_j| >= 2, pairwise
    >= 2, containing +-e_1 * 2 so that 0 is in the hull."""
    P = [np.array([2.0] + [0.0] * (d - 1)), np.array([-2.0] + [0.0] * (d - 1))]
    for _ in range(tries):
        if len(P) >= k:
            break
        v = rng.standard_normal(d)
        v /= np.linalg.norm(v)
        r = rmin + (rmax - rmin) * rng.random()
        q = r * v
        if all(float(np.linalg.norm(q - w)) >= 2.0 for w in P):
            P.append(q)
    return np.array(P)


def mode_adv(dims, nsamp, rng, out, restarts=8, iters=140):
    p = out
    p("=" * 78)
    p("MODE --adv : adversarial descent over HONEST configurations")
    p("=" * 78)
    p("")
    p("Directions AND radii free, subject only to |c_j| >= 2 and pairwise")
    p(">= 2 and 0 in conv{c_j} (LP-checked at every accepted step).  The")
    p("statistic minimised is E[rhohat^d], a rigorous lower bound on")
    p("E[rho^d]; the target is 2/K(d).  A reported value below target is an")
    p("alarm on the RELAXATION first and on L3 second.")
    p("")
    for d in dims:
        tgt = target(d)
        best = None
        for rs in range(restarts):
            k = int(rng.integers(3, 14))
            P = random_config(d, k, rng)
            radii = np.linalg.norm(P, axis=1)
            dirs = P / radii[:, None]
            cur, _ = evaluate(dirs, radii, d, nsamp // 8, rng)
            step = 0.35
            for it in range(iters):
                Q = P.copy()
                idx = int(rng.integers(0, len(Q)))
                Q[idx] = Q[idx] + step * rng.standard_normal(d)
                nr = float(np.linalg.norm(Q[idx]))
                if nr < 2.0:
                    Q[idx] *= 2.0 / nr
                Dm = np.linalg.norm(Q[:, None, :] - Q[None, :, :], axis=2)
                np.fill_diagonal(Dm, np.inf)
                if Dm.min() < 2.0 - 1e-12:
                    continue
                if not in_hull_lp(Q):
                    continue
                rr = np.linalg.norm(Q, axis=1)
                dd = Q / rr[:, None]
                val, _ = evaluate(dd, rr, d, nsamp // 8, rng)
                if val < cur:
                    cur, P = val, Q
                step *= 0.995
            radii = np.linalg.norm(P, axis=1)
            dirs = P / radii[:, None]
            m, se = evaluate(dirs, radii, d, nsamp, rng)
            if best is None or m < best[0]:
                best = (m, se, len(P), float(radii.min()), float(radii.max()))
        p(f"d = {d:>3}  target {tgt:.6f}   best over {restarts} restarts: "
          f"{best[0]:.6f} +- {best[1]:.6f}  (k={best[2]}, r in "
          f"[{best[3]:.3f},{best[4]:.3f}])  ratio {best[0]/tgt:.4f}")
    p("")


def mode_lp(dims, out):
    p = out
    p("=" * 78)
    p("MODE --lp : the covering-profile LP, and why it is NOT enough")
    p("=" * 78)
    p("")
    p("Write theta(u) for the angular distance from u to the nearest")
    p("neighbour direction, A(u) = cos theta(u), and")
    p("     Phi(theta) := sigma{ u : theta(u) <= theta }        (covering profile)")
    p("     g(theta)   := max(cos theta, sin theta)^{-d}")
    p("With all r_j = 2, rhohat = g(theta)^{1/d} and, integrating by parts,")
    p("     E[rhohat^d] = int_0^{pi/2} g dPhi = 1 - int_0^{pi/2} Phi g' dtheta,")
    p("using Phi(pi/2) = 1 (which is exactly '0 lies in the hull') and g(0) =")
    p("g(pi/2) = 1.  g rises to 2^{d/2} at 45 degrees and falls back, so the")
    p("adversary wants Phi SMALL below 45 degrees and LARGE above it.")
    p("")
    p("Relax to a linear program over profiles: Phi nondecreasing, 0 <= Phi")
    p("<= 1, Phi(pi/2) = 1, and Phi(theta) <= N C(theta) with C the cap")
    p("measure and N the code size (the union bound; it is an EQUALITY below")
    p("half the separation angle).  The optimum can be written down:")
    p("")
    p("     min over w of   J(w) = 1 + N int_0^w C'(theta) [g(theta) - 1] dtheta")
    p("")
    p("and since g >= 1 the integrand is nonnegative, so w -> 0 gives")
    p("J -> 1.  The LP therefore proves only E[rhohat^d] >= 1, while the")
    p("target 2/K(d) grows like sqrt(d).  Numbers:")
    p("")
    p(f"{'d':>4} {'LP bound':>10} {'target 2/K':>12} {'shortfall x':>12}")
    for d in dims:
        p(f"{d:>4} {1.0:>10.4f} {target(d):>12.6f} {target(d):>12.4f}")
    p("")
    p("READ THIS AS A NO-GO, and a precise one.  The profile-only constraints")
    p("(monotone, union bound, total mass 1) carry NO information about how")
    p("fast Phi approaches 1 as theta -> 90 degrees, and the flat-then-jump")
    p("profile they permit is realised by no code.  What actually controls")
    p("that approach is")
    p("     1 - Phi(theta) = P[ A(u) < cos theta ]   as cos theta -> 0,")
    p("i.e. the mass of directions nearly orthogonal to EVERY neighbour.  If")
    p("the neighbour directions positively span a k-dimensional subspace and")
    p("nothing more, that mass is of order eps^k -- so the profile's behaviour")
    p("at 90 degrees is exactly the RANK of the configuration, and k = 1 (the")
    p("sausage) is the extreme.  A proof of L3 through this route needs a")
    p("rank-graded lower bound on Phi near 90 degrees; the union bound alone")
    p("cannot supply one.")
    p("")


# -------------------------------------------------------------------- main


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", action="store_true")
    ap.add_argument("--codes", action="store_true")
    ap.add_argument("--sep", action="store_true")
    ap.add_argument("--adv", action="store_true")
    ap.add_argument("--near", action="store_true")
    ap.add_argument("--lp", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--dims", type=str, default="5,6,8,10,12")
    ap.add_argument("--nsamp", type=int, default=2000000)
    ap.add_argument("--seed", type=int, default=20260801)
    ap.add_argument("--out", type=str, default=None)
    args = ap.parse_args()

    dims = [int(x) for x in args.dims.split(",")]
    rng = np.random.default_rng(args.seed)
    fh = open(args.out, "w") if args.out else None

    def p(s=""):
        print(s, flush=True)
        if fh:
            fh.write(s + "\n")
            fh.flush()

    p("eth3_profile.py -- independent L3 attack (namespace eth3_)")
    p(f"dims = {dims}   nsamp = {args.nsamp}   seed = {args.seed}")
    p("")

    if args.all or args.anchor:
        mode_anchor(dims, args.nsamp, rng, p)
    if args.all or args.lp:
        mode_lp(dims, p)
    if args.all or args.codes:
        mode_codes(dims, args.nsamp, rng, p)
    if args.all or args.sep:
        mode_sep(dims, args.nsamp, rng, p)
    if args.all or args.near:
        mode_near(dims, args.nsamp, rng, p)
    if args.all or args.adv:
        mode_adv(dims, args.nsamp, rng, p)

    if fh:
        fh.close()


if __name__ == "__main__":
    main()
