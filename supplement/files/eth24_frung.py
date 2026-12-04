"""Measure the F rung, E_u[F(S, t_{j*})^d] >= 2/K(d), BEFORE bounding it.

THE TARGET.  For a finite unit-ball packing {y_j} with |y_j| >= 2, pairwise
|y_j - y_l| >= 2, and 0 in conv{zhat_j} (the non-vertex condition), put

    z_j = 2 y_j/|y_j|^2,  t_j = |z_j| = 2/|y_j| in (0,1],  zhat_j = z_j/t_j,
    S(u) = max_j <u, z_j>,  j*(u) = argmax,  phi_j = angle(u, zhat_j).

Then S = t_{j*} cos phi_{j*} and the ETH2/Prop 7.6 pointwise bound reads

    rho(u) >= F(S, t_{j*}) = min(1/S, 1/sqrt(1-(S/t_{j*})^2)) = 1/max(S, sin phi_{j*}),

so (E-rho) for a non-vertex cell is implied by  E_u[F^d] >= 2/K(d).
1/S is the Voronoi radial function itself, so F is the Voronoi cell capped by
the sine of the argmax angle, and  F <= 1/S = rho_Vor  pointwise.

WHY THIS FILE EXISTS.  ETH23 §9 retired the rung below this one, E[G^d] with
G = F(S, t_max), by measuring it at a configuration where the reduction (R1)
was slack rather than tight.  Project rule 13: a reduction validated only at
its equality case has not been validated.  The F rung's equality case is the
chain -- sparse, argmax always a nearest neighbour.  The untested direction is
the OPPOSITE one from (R1)'s: DENSE cells, where S is large and the sine cap
bites, and where the Voronoi cell itself is small.  E[(1/S)^d] = V_Vor/kappa_d
is 1/density, so a lattice cell of density delta has Voronoi ratio
(1/delta)/(2/K(d)); at D5 that is 1.147, i.e. only 15% of headroom for the
sine cap to eat.  This file measures whether it eats it.

THREE COLUMNS, ONE SET OF DRAWS.  E[F^d] (the live target), E[G^d] (post-(R1),
known false), E[(1/S)^d] (the Voronoi ceiling, = 1/density for a lattice cell,
which is an EXACT external ruler -- rule 7).  Paired, so the gaps carry no
sampling noise between columns.
"""

import argparse
import itertools
import math

import numpy as np


def target(d):
    lk = lambda m: (m / 2.0) * math.log(math.pi) - math.lgamma(m / 2.0 + 1.0)
    return 2.0 / math.exp(lk(d) - lk(d - 1))


# ---------------------------------------------------------------- families


def chain(d, L=2.0):
    """The equality case: two antipodal neighbours at distance L."""
    Y = np.zeros((2, d))
    Y[0, 0] = L
    Y[1, 0] = -L
    return Y


def eth23_family(d, theta12_deg, R, Lmin=2.0):
    """ETH23 §9's configuration: two neighbours at Lmin, angle theta12, plus
    2d far centres at +- R e_m.  Where E[G^d] fails by 10% and E[F^d] clears
    by 50x."""
    th = math.radians(theta12_deg)
    rows = [Lmin * np.concatenate(([math.cos(th / 2), s * math.sin(th / 2)],
                                   np.zeros(d - 2))) for s in (+1.0, -1.0)]
    for m in range(d):
        for s in (+1.0, -1.0):
            e = np.zeros(d)
            e[m] = s * R
            rows.append(e)
    return np.array(rows)


def dn_lattice(d, rmax_sq=6):
    """D_d = {x in Z^d : sum x_i even}, scaled to minimal distance 2.

    Minimal vectors have norm^2 = 2 (there are 2d(d-1) of them: 40 at d=5),
    so the scale factor is sqrt(2).  Returns all nonzero points with
    |x|^2 <= rmax_sq before scaling.  D_d is the densest lattice for d = 3,4,5
    and near it for d = 6..8; its interior cell is a legitimate admissible
    non-vertex cell of a finite packing (truncate the lattice to a ball).
    """
    k = int(math.floor(math.sqrt(rmax_sq))) + 1
    rows = []
    for x in itertools.product(range(-k, k + 1), repeat=d):
        s = sum(x)
        if s % 2:
            continue
        n2 = sum(v * v for v in x)
        if 0 < n2 <= rmax_sq:
            rows.append(x)
    return math.sqrt(2.0) * np.array(rows, dtype=float)


def e8_lattice(rmax_sq=4):
    """E8 = D8 union (D8 + (1/2,...,1/2)), minimal norm^2 = 2, kissing 240.
    Scaled to minimal distance 2."""
    rows = []
    k = 2
    for x in itertools.product(range(-k, k + 1), repeat=8):
        if sum(x) % 2:
            continue
        n2 = sum(v * v for v in x)
        if 0 < n2 <= rmax_sq:
            rows.append(np.array(x, dtype=float))
    half = np.arange(-k, k + 1) + 0.5
    for x in itertools.product(half, repeat=8):
        a = np.array(x)
        if abs(round(a.sum()) - a.sum()) > 1e-9 or int(round(a.sum())) % 2:
            continue
        n2 = float(a @ a)
        if 0 < n2 <= rmax_sq:
            rows.append(a)
    return math.sqrt(2.0) * np.array(rows)


def chain_plus(d, alpha_deg, L3, k=1):
    """The EQUALITY CASE perturbed: the chain {+-2e_1} plus k extra centres at
    length L3 and polar angle alpha from e_1, spread over a circle in
    span{e_2, e_3}.

    This is the test rule 13 demands of the F rung.  E[F^d] is EXACTLY the
    target on the chain, so any admissible perturbation that lowers it
    refutes the target outright.  Packing needs L3 >= 4|cos alpha| (from
    |y_3 -+ 2e_1| >= 2) and pairwise separation among the k extras.
    """
    Y = [chain(d)[0], chain(d)[1]]
    a = math.radians(alpha_deg)
    for i in range(k):
        psi = 2 * math.pi * i / k
        v = np.zeros(d)
        v[0] = math.cos(a)
        v[1] = math.sin(a) * math.cos(psi)
        if d > 2:
            v[2] = math.sin(a) * math.sin(psi)
        Y.append(L3 * v)
    return np.array(Y)


def hunt(d, seed, nmax=12, Lmax=6.0):
    """A random admissible configuration: greedy centres in [2, Lmax] kept only
    if 2-separated, then forced to be a non-vertex cell by adding the
    reflection of the first accepted centre if 0 is not yet in conv."""
    rng = np.random.default_rng(seed)
    Y = []
    for _ in range(400):
        if len(Y) >= nmax:
            break
        v = rng.standard_normal(d)
        v /= np.linalg.norm(v)
        L = 2.0 + (Lmax - 2.0) * rng.random() ** 2
        y = L * v
        if all(np.linalg.norm(y - w) >= 2.0 for w in Y) and L >= 2.0:
            Y.append(y)
    Y = np.array(Y)
    ok, _, _, _ = admissible(Y)
    if not ok:
        return None
    return Y


def greedy_shell(d, n_try, seed, Lmin=2.0, Lmax=None):
    """A random greedy saturated packing of centres in the annulus
    [Lmin, Lmax], accepted only if pairwise-2-separated.  A non-lattice dense
    family, so the dense verdict does not rest on one lattice."""
    Lmax = Lmax or 2.0 * Lmin
    rng = np.random.default_rng(seed)
    Y = []
    for _ in range(n_try):
        v = rng.standard_normal(d)
        v /= np.linalg.norm(v)
        r = (Lmin ** d + (Lmax ** d - Lmin ** d) * rng.random()) ** (1.0 / d)
        y = r * v
        if all(np.linalg.norm(y - w) >= 2.0 for w in Y):
            Y.append(y)
    return np.array(Y)


# ---------------------------------------------------------------- checks


def admissible(Y, tol=1e-9, nprobe=20000, seed=11):
    """Packing + non-vertex, checked from the definitions.  Returns
    (ok, message, n_touch, kissing)."""
    d = Y.shape[1]
    nrm = np.linalg.norm(Y, axis=1)
    if nrm.min() < 2.0 - tol:
        return False, "centre inside the origin ball (|y| = %.6f)" % nrm.min(), 0, 0
    D = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
    np.fill_diagonal(D, np.inf)
    if D.min() < 2.0 - tol:
        return False, "two centres overlap (%.6f)" % D.min(), 0, 0
    Zh = Y / nrm[:, None]
    rng = np.random.default_rng(seed)
    V = rng.standard_normal((nprobe, d))
    V /= np.linalg.norm(V, axis=1)[:, None]
    worst = (V @ Zh.T).max(axis=1).min()
    if worst <= tol:
        return False, "0 not in conv Zhat (probe %.2e)" % worst, 0, 0
    kiss = int(np.sum(nrm < 2.0 + 1e-6))
    return True, "ok (0-in-conv probe margin %.4f)" % worst, len(Y), kiss


# ---------------------------------------------------------------- the measurement


def measure(d, Y, n, seed, block=200_000):
    """E[F^d], E[Fplus^d], E[G^d], E[(1/S)^d] on the same draws, with s.e.

    Fplus is the ANGULARLY-NEAREST-neighbour capsule bound of ETH24 SS2:

        rho(u) >= 1/max( S(u), sin phi_0(u) ),   cos phi_0 = max_j <u, yhat_j>,

    which dominates F = 1/max(S, sin phi_{j*}) because phi_0 <= phi_{j*}.
    Same S -- only the capsule is chosen by angle instead of by the argmax.
    """
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    Zh = Y / nrm[:, None]
    t = np.linalg.norm(Z, axis=1)
    tmax = t.max()
    rng = np.random.default_rng(seed)
    acc = np.zeros(4)
    acc2 = np.zeros(4)
    done = 0
    while done < n:
        m = min(block, n - done)
        U = rng.standard_normal((m, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        P = U @ Z.T
        j = P.argmax(axis=1)
        S = np.clip(P.max(axis=1), 1e-300, None)
        tj = t[j]
        # sin phi_{j*} = sqrt(1 - (S/t_{j*})^2); S <= t_{j*} by Cauchy-Schwarz.
        F = 1.0 / np.maximum(S, np.sqrt(np.maximum(1.0 - (S / tj) ** 2, 0.0)))
        S1 = np.clip((U @ Zh.T).max(axis=1), 0.0, 1.0)      # cos phi_0
        FP = 1.0 / np.maximum(S, np.sqrt(np.maximum(1.0 - S1 ** 2, 0.0)))
        G = 1.0 / np.maximum(S, np.sqrt(np.maximum(1.0 - (S / tmax) ** 2, 0.0)))
        assert (F >= G - 1e-9).all(), "(R1) violated pointwise -- stop"
        RHO = 1.0 / S
        assert (RHO >= FP - 1e-9).all(), "Fplus > 1/S -- kernel wrong"
        assert (FP >= F - 1e-9).all(), "Fplus < F -- angular dominance wrong"
        for i, v in enumerate((F ** d, FP ** d, G ** d, RHO ** d)):
            acc[i] += v.sum()
            acc2[i] += (v * v).sum()
        done += m
    mean = acc / n
    se = np.sqrt(np.maximum(acc2 / n - mean * mean, 0.0) / n)
    return mean, se


def row(name, d, Y, n, seed, extra=""):
    ok, msg, npts, kiss = admissible(Y)
    T = target(d)
    if not ok:
        print("  %-28s d=%d  NOT ADMISSIBLE: %s" % (name, d, msg))
        return
    mean, se = measure(d, Y, n, seed)
    f, fp, g, r = mean / T
    sf = se[0] / T
    verdict = "FAILS" if f + 3 * sf < 1.0 else ("clears" if f - 3 * sf > 1.0
                                                else "inconclusive")
    print("  %-30s d=%d n=%-4d kiss=%-4d | F %9.4f +-%.4f | F+ %9.4f | G %7.4f "
          "| 1/S %9.4f | %s %s"
          % (name, d, npts, kiss, f, sf, fp, g, r, verdict, extra))
    return f, sf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=2_000_000)
    ap.add_argument("--seed", type=int, default=20260802)
    ap.add_argument("--dims", type=int, nargs="+", default=[5, 6, 7, 8])
    ap.add_argument("--skip-dense", action="store_true")
    ap.add_argument("--perturb", action="store_true",
                    help="perturb the equality case -- the rule-13 test")
    ap.add_argument("--hunt", type=int, default=0,
                    help="random admissible configurations, hunting E[F^d] < 1")
    a = ap.parse_args()

    if a.perturb:
        for d in a.dims:
            print("=" * 108)
            print("PERTURBING THE EQUALITY CASE, d=%d -- chain + k extras at "
                  "(alpha, L3).  Chain alone is EXACTLY 1." % d)
            print("=" * 108)
            row("chain (reference)", d, chain(d), a.n, a.seed)
            for k in (1, 2, 4):
                for alpha in (90.0, 75.0, 60.0, 45.0):
                    for L3 in (2.0, 2.5, 3.0, 5.0):
                        if L3 < 4 * abs(math.cos(math.radians(alpha))) - 1e-9:
                            continue
                        Y = chain_plus(d, alpha, L3, k)
                        row("k=%d alpha=%g L3=%g" % (k, alpha, L3), d, Y,
                            a.n, a.seed)
        return

    if a.hunt:
        for d in a.dims:
            print("=" * 108)
            print("HUNT, d=%d -- %d random admissible configurations" % (d, a.hunt))
            print("=" * 108)
            best = (1e9, None)
            for s in range(a.hunt):
                Y = hunt(d, 1000 * d + s)
                if Y is None:
                    continue
                mean, se = measure(d, Y, a.n, a.seed)
                f = mean[0] / target(d)
                if f < best[0]:
                    best = (f, s, len(Y))
                    print("  new min  seed=%-4d n=%-3d  F ratio %9.4f  "
                          "(F+ %9.4f, 1/S %9.4f)"
                          % (s, len(Y), f, mean[1] / target(d),
                             mean[3] / target(d)))
            print("  minimum over the sweep: %.4f at seed %s" % (best[0], best[1]))
        return

    print("=" * 108)
    print("ANCHOR -- the chain at L=2 is the equality case: F ratio must be 1")
    print("=" * 108)
    for d in a.dims:
        row("chain L=2", d, chain(d), a.n, a.seed)
    print("  (stretched chain L=3: exact value (2/K)/t with t=2/3, ratio 1.5)")
    for d in a.dims[:1]:
        row("chain L=3", d, chain(d, 3.0), a.n, a.seed)

    print()
    print("=" * 108)
    print("ETH23 SS9's family -- where G fails by 10%% and F is said to clear by 50x")
    print("=" * 108)
    for d in a.dims[:1]:
        for R in (4.0, 40.0):
            row("eth23 60deg R=%g" % R, d, eth23_family(d, 60.0, R), a.n, a.seed)

    if a.skip_dense:
        return
    print()
    print("=" * 108)
    print("THE UNTESTED DIRECTION -- DENSE cells.  1/S column is 1/density,")
    print("an exact external ruler: D5 density 0.465257 -> 1/S ratio 1.1465.")
    print("=" * 108)
    for d in a.dims:
        row("D%d lattice" % d, d, dn_lattice(d), a.n, a.seed)
    if 8 in a.dims:
        row("E8 lattice", 8, e8_lattice(), a.n, a.seed)
    for d in a.dims:
        for s in (1, 2):
            row("greedy shell seed=%d" % s, d, greedy_shell(d, 4000, s), a.n, a.seed)


if __name__ == "__main__":
    main()
