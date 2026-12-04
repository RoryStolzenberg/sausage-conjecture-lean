#!/usr/bin/env python3
r"""The Rogers RETENTION BUDGET on the escaping side, as a function of d.

WHY THIS EXISTS.  `soak_r3_HYPCOMPARE.md` §8 established that the escaping
side's Voronoi cells are BOUNDED, so Rogers' per-cell bound (L2a)

    vol(H_0) >= kappa_d / sigma_d,   i.e.   E[(1/S)^d] >= 1/sigma_d

has content there, and observed that at d = 5 the floor 1/sigma_5 = 1.9022
already exceeds the target 2/K(5) = 1.8750.  It read that as "L2b already
gives the true cell the escaping target with 1.5% to spare", and concluded the
remaining difficulty is entirely in the rho_Vor -> F reduction.

Two things were not done there, and they are what this probe does.

(1) THE BUDGET IS A FUNCTION OF d AND WAS STATED AT ONE d.  The escaping
    obligation is E[F^d] >= T(d) := 2/K(d).  With F <= 1/S pointwise, write
    the RETENTION RATIO

        r  :=  E[F^d] / E[(1/S)^d]     in (0, 1].

    Rogers gives E[(1/S)^d] >= 1/sigma_d, so the route

        E[F^d] = r * E[(1/S)^d] >= r / sigma_d >= T

    closes exactly when  r >= sigma_d * T(d) =: r_req(d).  That threshold is
    pure arithmetic on two published constants and needs no Monte Carlo:
    r_req(5) = 0.9857 (hopeless), and it falls fast with d.  Nothing in
    chain/ had tabulated it.

(2) THE RATIO ITSELF WAS NEVER MEASURED against that threshold.  §8's own
    §7 numbers already give it at one family (E[F^d]/T = 1.5670 against
    E[(1/S)^d]/T = 1.6544, so r = 0.947 < 0.9857), which refutes the lead at
    d = 5 on its own data.  This probe measures r across the escaping
    families at several d.

WHAT r_req MEANS, stated so it is not over-read.  r >= r_req at a measured
configuration is NOT a proof: the route needs a LOWER BOUND on r over the
whole admissible class, and a measurement bounds an infimum from above only.
What the measurement can do is KILL the route at a d (if measured r already
sits below r_req) and show it is not obviously dead at another.

RULE 19.  (1/S)^d is heavy-tailed -- the Voronoi cell has spikes and the d-th
power finds them -- so every row prints a half-sample convergence ratio for
E[(1/S)^d] and the probe REFUSES the retention verdict, in those words, on any
row where the estimator has not converged.  The on-shell family (L = 2, the
dense end, where the cell is roundest and F loses least) and the far-cluster
families (spiky) are both included precisely so the retention column can be
seen to MOVE; a probe on which r were constant would be reporting a tautology.

RULE 7.  sigma_d is not recomputed here.  The values are read from the ruler
column of `sigma1_uniform.txt`, which is agent d29's Plackett chain -- a third
hand, computed before this probe existed and not tunable to it.  The measured
E[(1/S)^d] must exceed the Rogers floor at every row; that is a threshold-free
cross-check of this probe's own MC against a cited theorem, and it is printed.

Namespace chain/strat4_*.  Imports eth24_frung and eth26_capbnd read-only.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, '<work>')

import eth24_frung as fr                                          # read-only
import eth26_capbnd as cb                                         # read-only


# Rogers' simplex bound sigma_d.  Source: chain/sigma1_uniform.txt section [4],
# column "sigma_d (ruler)" -- agent d29's Plackett chain via chain/d29_sigma.py,
# reproduced there against chain/d29_sigma_out.txt.  NOT recomputed here.
SIGMA = {
    5:  0.5257068324,
    6:  0.4192333613,
    7:  0.3298632483,
    8:  0.2567883793,
    10: 0.151832083,
    12: 0.08758640916,
    16: 0.02770871331,
    24: 0.002455213983,
    29: 0.0005137584267,
    30: 0.0003745502865,
    32: 0.00019854024,
}


def budget_table(dims):
    """r_req(d) = sigma_d * T(d): the fraction of the cell's d-th radial
    moment the capsule union must retain for Rogers alone to discharge the
    escaping obligation.  Arithmetic on two published constants."""
    print("### THE BUDGET (no Monte Carlo -- arithmetic on sigma_d and K(d))")
    print("### escaping obligation E[F^d] >= T = 2/K(d);  Rogers E[(1/S)^d] >= 1/sigma_d")
    print("### so the route closes iff the retention r = E[F^d]/E[(1/S)^d] >= r_req = sigma_d*T")
    print()
    print(f"   {'d':>4} {'sigma_d':>16} {'T = 2/K(d)':>13} "
          f"{'Rogers 1/sigma':>15} {'slack 1/(sigma T)':>18} {'r_req':>10}")
    for d in dims:
        s = SIGMA[d]
        T = fr.target(d)
        print(f"   {d:>4} {s:>16.10g} {T:>13.6f} {1.0 / s:>15.6g} "
              f"{1.0 / (s * T):>18.6g} {s * T:>10.6f}")
    print()
    print("   READ: 'slack' is how many times over the Rogers floor clears the")
    print("   target on the WHOLE Voronoi cell; r_req is its reciprocal.  This")
    print("   column is L2b's own margin (L2b IS 'K(d)/2 >= sigma_d'), so the")
    print("   d = 5 row is L2b's 1.45% and not a new number.")
    print()


def moments(d, Y, n, seed):
    """E[F^d], E[(1/S)^d] and a half-sample convergence ratio for the latter."""
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    t = np.linalg.norm(Z, axis=1)
    rng = np.random.default_rng(seed)
    block = int(max(20_000, min(200_000, 2e8 // max(len(Y), 1))))

    tot = 0
    sF = sS = 0.0
    sS_half = 0.0
    tot_half = 0
    Smin = np.inf
    Fmax = 0.0
    done = 0
    while done < n:
        b = min(block, n - done)
        U = rng.standard_normal((b, d))
        U /= np.linalg.norm(U, axis=1)[:, None]

        P = U @ Z.T
        j = P.argmax(axis=1)
        S = P.max(axis=1)
        Smin = min(Smin, float(S.min()))
        Sc = np.clip(S, 1e-300, None)
        astar = np.clip(Sc / t[j], -1.0, 1.0)
        F = 1.0 / np.maximum(Sc, np.sqrt(np.maximum(1.0 - astar ** 2, 0.0)))
        Fmax = max(Fmax, float(F.max()))

        vF = (F ** d).sum()
        vS = ((1.0 / Sc) ** d).sum()
        sF += vF
        sS += vS
        if done + b <= n // 2 + block:          # first half, for the ratio
            take = min(b, max(0, n // 2 - tot_half))
            if take > 0:
                sS_half += ((1.0 / Sc[:take]) ** d).sum()
                tot_half += take
        tot += b
        done += b

    EF = sF / tot
    ES = sS / tot
    ES_half = sS_half / tot_half if tot_half else float('nan')
    # 1 + noise for a convergent mean; far from 1 means the tail is running it
    conv = ES_half / ES if ES > 0 else float('nan')
    return dict(EF=EF, ES=ES, conv=conv, Smin=Smin, Fmax=Fmax, m=len(Y), n=tot)


def families(d, seed):
    fams = [("shell L=2.0 (dense/ON shell)",
             lambda: cb.shell_code(d, 2.0, seed)),
            ("shell L=2.5 (equal, off shell)",
             lambda: cb.shell_code(d, 2.5, seed))]
    for psi, lf in ((155.0, 2.2), (155.0, 4.0), (80.0, 6.0)):
        fams.append((f"cluster psi={psi:.0f} Lfar={lf} (MIXED)",
                     lambda p=psi, l=lf: cb.cluster_far(d, p, l, seed=seed)))
    return fams


def run_dim(d, n, seed):
    s = SIGMA[d]
    T = fr.target(d)
    r_req = s * T
    print(f"### d = {d}   T = 2/K(d) = {T:.6f}   sigma_d = {s:.10g}   "
          f"Rogers floor 1/sigma_d = {1.0 / s:.6g}   r_req = {r_req:.6f}")
    print(f"   {'family':<32} {'m':>5} {'E[F^d]/T':>10} {'E[1/S^d]/T':>12} "
          f"{'floor/T':>9} {'>=floor?':>9} {'conv':>8} {'r':>9} "
          f"{'r/r_req':>9} {'verdict':>12}")
    rows = []
    for name, mk in families(d, seed):
        try:
            Y = mk()
        except Exception as e:                                    # noqa: BLE001
            print(f"   {name:<32}  construction failed: {e!r}")
            continue
        ok, msg, _, _ = fr.admissible(Y)
        if not ok:
            print(f"   {name:<32}  NOT ADMISSIBLE ({msg})")
            continue
        o = moments(d, Y, n, seed + 4177)
        r = o['EF'] / o['ES']
        conv_ok = abs(o['conv'] - 1.0) < 0.05
        ge_floor = o['ES'] >= 1.0 / s
        if not conv_ok:
            verdict = "REFUSED"
        elif r >= r_req:
            verdict = "clears"
        else:
            verdict = "SHORT"
        print(f"   {name:<32} {o['m']:>5} {o['EF'] / T:>10.4f} "
              f"{o['ES'] / T:>12.4f} {1.0 / (s * T):>9.4f} "
              f"{('yes' if ge_floor else 'NO'):>9} {o['conv']:>8.4f} "
              f"{r:>9.5f} {r / r_req:>9.4f} {verdict:>12}")
        rows.append((name, o, r, conv_ok, ge_floor))
    print()

    # -------- rule 19: did the retention column actually move? -------------
    rs = [r for _, _, r, ok, _ in rows if ok]
    if len(rs) >= 2 and max(rs) - min(rs) > 1e-6:
        print(f"   RULE 19: retention spans {min(rs):.5f} .. {max(rs):.5f} "
              f"across families -- it is a live coordinate, not a constant.")
    else:
        print("   RULE 19: REFUSING the retention reading at this d -- the "
              "column did not move across families, so the probe cannot "
              "distinguish a finding from a tautology.")

    # -------- rule 7: the measured cell moment against Rogers ---------------
    bad = [nm for nm, _, _, ok, gf in rows if ok and not gf]
    if rows:
        if bad:
            print(f"   RULE 7 RULER **FAILED** at: {bad} -- measured "
                  f"E[(1/S)^d] fell BELOW Rogers' floor, which is impossible "
                  f"for an admissible packing. Treat this d's rows as unsound.")
        else:
            print("   RULE 7 RULER: every measured E[(1/S)^d] exceeds Rogers' "
                  "floor 1/sigma_d, as a cited theorem requires. The check "
                  "could have failed (the floor is 1.4-449x the target "
                  "depending on d) and did not.")
    refused = [nm for nm, _, _, ok, _ in rows if not ok]
    if refused:
        print(f"   NOT CONVERGED, verdict refused at: {refused}")
    print()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dims", type=int, nargs="+", default=[5, 6, 8, 12])
    ap.add_argument("--n", type=int, default=300_000)
    ap.add_argument("--seed", type=int, default=20260808)
    a = ap.parse_args()

    print(f"### strat4_retention   n={a.n}  seed={a.seed}")
    print("### generated by chain/strat4_retention.py (agent strategist4)")
    print()
    budget_table(sorted(SIGMA))
    for d in a.dims:
        if d not in SIGMA:
            print(f"### d = {d}: no sigma_d on file, skipped")
            continue
        run_dim(d, a.n, a.seed)

    print("### WHAT THIS DOES NOT SHOW")
    print("###  - r measured at a family bounds inf r from ABOVE. 'clears' at")
    print("###    every family tested is not a proof that r >= r_req; 'SHORT'")
    print("###    at one family IS a refutation of the route at that d.")
    print("###  - the escaping consumer's true object is D = H_0 ∩ Q, and this")
    print("###    probe's F is the LOCAL surrogate for it (capsule union in")
    print("###    place of conv C ⊕ B). Rogers bounds vol(H_0), the UNCUT cell.")
    print("###  - the families are eth26_capbnd's, i.e. the escaping lane's own")
    print("###    parameterisation. A search samples where its family is easy")
    print("###    to parameterise (handoff §F); these are not a cover.")


if __name__ == "__main__":
    main()
