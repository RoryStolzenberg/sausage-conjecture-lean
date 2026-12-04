"""eth26 -- the per-neighbour INSCRIBED-CAP lower bound on the F rung, and the
map of where it pays against where Rogers pays.

THE TARGET (the escaping side of (E-theta'), non-vertex cells, d >= 5):

    E_u[ F(S, t_{j*})^d ]  >=  2/K(d),
    F = 1/max(S, sin phi_{j*}),  S = max_j <u,z_j>,  z_j = 2 y_j/|y_j|^2.

THE DECOMPOSITION.  A_j := {u : j = argmax_l <u,z_l>} partitions the sphere, and
on A_j the kernel is the ONE-NEIGHBOUR function F = 1/max(t_j cos phi_j, sin phi_j).
So  E[F^d] = sum_j I_j,  I_j = int_{A_j} F^d dsigma.

TWO FACTS MAKE I_j BOUNDABLE PER NEIGHBOUR.

(1) A_j IS A SPHERICAL POLYTOPE WITH PAIRWISE FACETS.  u in A_j iff
    <u, z_j - z_l> >= 0 for every l -- one linear constraint per competitor.

(2) THE AXIS IS INSIDE ITS OWN REGION unless a strictly nearer competitor sits
    2 sqrt2 closer.  <z_j, z_j - z_l> >= (t_j^2 - t_l^2)/2 + t_j^2 t_l^2/2 from
    the packing constraint |y_j - y_l| >= 2, which is >= 0 exactly when
    L_j^2 <= L_l^2 + 4.  (Same threshold as ETH15 4b and eth25's cap, derived
    here in the inverted variables.)  So j owns the cap of half-angle Phi_j,

        sin Phi_j = min_{l != j} <zhat_j, (z_j - z_l)/|z_j - z_l|>.

THE BOUND [proof, given eth24_capform's closed form].

    E[F^d]  >=  (1/K(d)) sum_j [ L_j/2 - ((d-1)/d) cot Phi_j ]_+        (CAP)

using int_{phi<=beta} F^d dsigma = (1/K)[1/t - ((d-1)/d) cot beta] for
beta >= arctan t, and the exact small-beta branch t^{-d} tan^{d-1}(beta)/(d K)
otherwise.  Target is 2/K(d), so (CAP) closes iff

    sum_j [ L_j/2 - ((d-1)/d) cot Phi_j ]_+  >=  2.

ON THE CHAIN Phi_1 = Phi_2 = 90 deg and L_j = 2, so the sum is EXACTLY 2:
(CAP) is an EQUALITY at the equality case.  Rule 13 therefore says nothing is
validated by that; the tables below are run away from it on purpose.

WHAT IT PRICES.  A neighbour at distance L that owns a wide cap is worth L/2 --
the distant-argmax directions the ETH23 handoff named are priced ABOVE 1 by any
neighbour with L > 2 and Phi near 90 deg.  What it does NOT price is a neighbour
owning a narrow slice: cot Phi blows up, and in a DENSE cell every Phi_j is
small.  That is the complement of Rogers, which is exactly the buried end.

THE OTHER SIDE, FOR THE MAP.  Rogers 1958 per Dirichlet cell gives
V(H_i) >= kappa_d/sigma_d, i.e. E[(1/S)^d] >= K(d)/(2 sigma_d) x target
(ETH2-PROOF SS3: 1.0163 at d=5, 1.170 at d=6, 1.381 at d=7, 1.662 at d=8).
F <= 1/S with equality exactly where tan phi_{j*} <= t_{j*}, so

    E[F^d]  >=  1/sigma_d - LOSS,    LOSS := E[(1/S)^d - F^d],

and LOSS is supported on the ESCAPE SET {u : tan phi_{j*}(u) > t_{j*}(u)} --
equivalently, the directions whose Voronoi boundary point lies further than 1
from the segment [0, y_{j*}].  When the escape set is null the cell is buried
and Rogers closes it outright.
"""

import argparse
import itertools
import math

import numpy as np

import eth24_frung as fr
import eth24_capform as cf


# Rogers ratio K(d)/(2 sigma_d), i.e. (1/sigma_d)/(2/K(d)).
#
# CORRECTED 2026-08-03 (d29-pricer, directed by the coordinator): the previous
# entries {5: 1.0163, 6: 1.170, 7: 1.381, 8: 1.662, 10: 2.517, 12: 3.944}
# traced to literature sigma values (sigma_5 = 0.5252), which sit BELOW the
# project's own certified sigma_5 = 0.52570 (skeleton SS6.2 flags exactly
# this) -- i.e. they were 0.2-2.6 % flattering.  Values below are from
# chain/d29_sigma.py (Plackett chain, mpmath, deg-raise drift < 1e-30),
# whose sigma_5/sigma_6 agree with the certified intervals; d = 16..32 added
# from the same engine.  No d <= 12 verdict in eth26_map_d5.txt flips (the
# only ROGERS-dependent CLOSED row, D5, has 0.015 of room against a -0.0018
# shift).
ROGERS = {5: 1.01451, 6: 1.17088, 7: 1.38586, 8: 1.67264, 10: 2.54599,
          12: 4.04571, 16: 11.1327, 24: 103.12, 29: 449.116, 30: 605.858,
          32: 1107.25}


def cap_integral(d, t, beta):
    """int_{phi <= beta} F(t cos phi, t)^d dsigma, both branches, exact."""
    if beta <= 0.0:
        return 0.0
    if beta >= math.atan(t):
        return cf.closed_form(d, t, min(beta, math.pi / 2))
    return t ** (-d) * math.tan(beta) ** (d - 1) / (d * cf.K(d))


def phi_caps(Y):
    """sin Phi_j for every j, in the inverted variables.  Returns (t, sinPhi);
    sinPhi_j <= 0 means j owns no cap around its own axis."""
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    t = np.linalg.norm(Z, axis=1)
    Zh = Z / t[:, None]
    n = len(Y)
    out = np.empty(n)
    for j in range(n):
        D = Z[j] - Z                                  # rows z_j - z_l
        nd = np.linalg.norm(D, axis=1)
        nd[j] = 1.0
        v = D @ Zh[j] / nd
        v[j] = np.inf                                 # j is not its own rival
        out[j] = v.min()
    return t, out


def cap_measure(d, beta, n=40001):
    """sigma({phi <= beta}) on S^{d-1}."""
    if beta <= 0.0:
        return 0.0
    Z = math.exp(math.lgamma(0.5) + math.lgamma((d - 1) / 2.0)
                 - math.lgamma(d / 2.0))
    x = np.linspace(0.0, beta, n)
    return float(np.trapezoid(np.sin(x) ** (d - 2), x)) / Z


def cap_bound(d, Y, plus=False):
    """(CAP): the per-neighbour inscribed-cap lower bound on E[F^d].

    plus=True adds (CAP+): the inscribed caps are DISJOINT (they sit inside the
    disjoint A_j), so their measures sum to at most 1, and on everything they
    miss F >= 1 pointwise -- max(S, sin phi) <= 1 always.  So

        E[F^d] >= sum_j int_{cap_j} F^d  +  (1 - sum_j sigma(cap_j)).

    This is worth about +0.5 in ratio at d = 5 and is where the bound gets most
    of its value in the dense band; it is still not enough there (D5: 0.978).
    """
    t, sp = phi_caps(Y)
    tot = 0.0
    meas = 0.0
    for j in range(len(Y)):
        if sp[j] <= 0.0:
            continue
        beta = math.asin(min(1.0, sp[j]))
        tot += cap_integral(d, t[j], beta)
        meas += cap_measure(d, beta)
    if plus:
        tot += max(0.0, 1.0 - meas)
    return tot


def escape_diag(d, Y, n, seed, block=200_000):
    """MC: E[F^d], E[(1/S)^d], the escape-set measure, and LOSS -- same draws."""
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    t = np.linalg.norm(Z, axis=1)
    rng = np.random.default_rng(seed)
    sF = sV = sEsc = 0.0
    sF2 = 0.0
    done = 0
    while done < n:
        m = min(block, n - done)
        U = rng.standard_normal((m, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        P = U @ Z.T
        j = P.argmax(axis=1)
        S = np.clip(P.max(axis=1), 1e-300, None)
        tj = t[j]
        sinphi = np.sqrt(np.maximum(1.0 - (S / tj) ** 2, 0.0))
        F = 1.0 / np.maximum(S, sinphi)
        Fd = F ** d
        sF += Fd.sum()
        sF2 += (Fd * Fd).sum()
        sV += ((1.0 / S) ** d).sum()
        sEsc += float((sinphi > S).sum())
        done += m
    EF, EV, esc = sF / n, sV / n, sEsc / n
    se = math.sqrt(max(sF2 / n - EF * EF, 0.0) / n)
    return EF, se, EV, esc


# ------------------------------------------------------------------ families

def cross(d, R):
    """+- R e_m: the sparsest non-vertex cell there is."""
    Y = []
    for m in range(d):
        for s in (1.0, -1.0):
            e = np.zeros(d)
            e[m] = s * R
            Y.append(e)
    return np.array(Y)


def shell_code(d, L, seed, tries=20000, relax=200):
    """A greedy saturated code at COMMON length L (separation 2 arcsin(1/L)),
    then repulsion-relaxed.  Sweeping L interpolates from the dense end (L=2,
    kissing-many neighbours, Rogers' regime) to the sparse end."""
    g = 2.0 * math.asin(min(1.0, 1.0 / L))
    cmin = math.cos(g)
    rng = np.random.default_rng(seed)
    W = []
    for _ in range(tries):
        v = rng.standard_normal(d)
        v /= np.linalg.norm(v)
        if all(v @ w <= cmin + 1e-12 for w in W):
            W.append(v)
    W = np.array(W)
    for _ in range(relax):                      # Coulomb relaxation, projected
        G = W[:, None, :] - W[None, :, :]
        r = np.linalg.norm(G, axis=2)
        np.fill_diagonal(r, np.inf)
        step = (G / r[:, :, None] ** 3).sum(axis=1)
        Wn = W + 0.01 * step
        Wn /= np.linalg.norm(Wn, axis=1)[:, None]
        C = Wn @ Wn.T
        np.fill_diagonal(C, -1.0)
        if C.max() <= cmin + 1e-12:
            W = Wn
    return L * W


def cluster_far(d, psi_deg, Lfar, seed=1, L=2.0):
    """THE INTERMEDIATE FAMILY.  A dense L = 2 cluster confined to the cap
    {angle(u, e_1) <= psi}, plus a greedy saturated shell at Lfar filling the
    rest of the sphere.

    psi -> 180 deg is the BURIED end (Rogers closes it); psi -> 0 with two
    members is ETH23 SS9's family (F clears by 50x).  In between the far
    centres genuinely own territory -- which a far centre does only if the
    core leaves a hole of angular radius > arccos(t_far/t_core) around it.
    Without the hole the far centres are shadowed and change nothing.
    """
    g = 2.0 * math.asin(min(1.0, 1.0 / L))
    cmin, cpsi = math.cos(g), math.cos(math.radians(psi_deg))
    rng = np.random.default_rng(seed)
    W = []
    for _ in range(20000):
        v = rng.standard_normal(d)
        v /= np.linalg.norm(v)
        if v[0] < cpsi:
            continue
        if all(v @ w <= cmin + 1e-12 for w in W):
            W.append(v)
    Y = [L * w for w in W]
    for _ in range(60000):
        v = rng.standard_normal(d)
        v /= np.linalg.norm(v)
        y = Lfar * v
        if all(np.linalg.norm(y - w) >= 2.0 for w in Y):
            Y.append(y)
    return np.array(Y)


# ------------------------------------------------------------------ report

def report(name, d, Y, n, seed):
    ok, msg, npts, kiss = fr.admissible(Y)
    T = fr.target(d)
    if not ok:
        print("  %-30s d=%d  NOT ADMISSIBLE: %s" % (name, d, msg))
        return None
    cb = cap_bound(d, Y) / T
    cp = cap_bound(d, Y, plus=True) / T
    EF, se, EV, esc = escape_diag(d, Y, n, seed)
    rg = ROGERS.get(d, float("nan"))
    loss = (EV - EF) / T
    rl = rg - loss
    print("  %-30s n=%-4d | CAP %8.4f | CAP+ %7.4f | Rog-LOSS %9.4f | "
          "true F %9.4f +-%.4f | esc %.4f  %s"
          % (name, npts, cb, cp, rl, EF / T, se / T, esc,
             "CLOSED" if max(cp, rl) >= 1.0 else "open"))
    return cb, cp, EF / T, EV / T, esc, loss


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=1_000_000)
    ap.add_argument("--seed", type=int, default=26260802)
    ap.add_argument("--dims", type=int, nargs="+", default=[5])
    ap.add_argument("--mode", default="map")
    a = ap.parse_args()

    for d in a.dims:
        print("=" * 118)
        print("d=%d   target 2/K(d) = %.6f   Rogers ratio K/(2 sigma_d) = %s"
              % (d, fr.target(d), ROGERS.get(d)))
        print("  CAP = per-neighbour inscribed-cap bound [proof].  Rog-LOSS = "
              "Rogers ratio minus the measured escape loss.")
        print("  Both are LOWER bounds on the true F column; >= 1 closes.")
        print("=" * 118)

        print("-- the equality case and its neighbourhood --")
        report("chain L=2 (equality)", d, fr.chain(d), a.n, a.seed)
        report("chain L=3", d, fr.chain(d, 3.0), a.n, a.seed)
        for al in (90.0, 75.0, 60.0):
            for L3 in (2.0, 3.0):
                if L3 < 4 * abs(math.cos(math.radians(al))) - 1e-9:
                    continue
                report("chain+1 alpha=%g L3=%g" % (al, L3), d,
                       fr.chain_plus(d, al, L3, 1), a.n, a.seed)

        print("-- the sparse end --")
        for R in (2.0, 3.0, 6.0, 20.0):
            report("cross-polytope R=%g" % R, d, cross(d, R), a.n, a.seed)
        for R in (4.0, 40.0):
            report("eth23 60deg R=%g" % R, d, fr.eth23_family(d, 60.0, R),
                   a.n, a.seed)

        print("-- the dense/buried end --")
        report("D%d lattice" % d, d, fr.dn_lattice(d), a.n, a.seed)
        if d == 8:
            report("E8 lattice", d, fr.e8_lattice(), a.n, a.seed)

        print("-- the shell sweep: dense (L=2) to sparse, common length --")
        for L in (2.0, 2.2, 2.5, 3.0, 4.0, 6.0):
            report("shell L=%g" % L, d, shell_code(d, L, 1), a.n, a.seed)

        print("-- the intermediate regime: L=2 cluster in a cap + far shell --")
        for psi in (30.0, 60.0, 90.0, 120.0, 150.0):
            for Lfar in (2.5, 3.0, 5.0):
                report("cluster psi=%g + shell @%g" % (psi, Lfar), d,
                       cluster_far(d, psi, Lfar), a.n, a.seed)


if __name__ == "__main__":
    main()
