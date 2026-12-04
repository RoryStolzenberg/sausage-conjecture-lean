#!/usr/bin/env python3
r"""DESCEND ON m_res -- (H1)'s target (L-m), searched rather than swept.

Agent soak5, 2026-08-08.  Registered at
chain/registry.d/s5d-mres-descent--soak5.md BEFORE first write (rule 12).
Namespace chain/soak5_*, marker prefix s5d_.  Soak fleet, nice 19 (rule 18).

WHY.  STRAT6 ranks (L-m) -- a lower bound on m_res over admissible cells -- as
(H1)'s target.  Every number this campaign has on m_res comes from EVALUATING
constructions somebody designed: the D_d and E_d shells, deletions from them,
interstitial fillings, jitterings.  None of it is a search.  So the s5b_
finding -- that attained cap coverage equals tau_d * sigma_cap(30 deg) to three
decimals at every d, i.e. the kissing caps are essentially disjoint and the
norm-2 ceiling is attained -- is currently a statement about WHAT WAS BUILT
(rule 20).  A descent converts it into a statement about what a search with
these moves can find.

WHY IT IS AFFORDABLE, which is why this was not obviously possible before.
m_res needs NO rho-hat.  It is the measure of directions whose argmax claimant
does not own them: one evaluation is an argmax over U.Z^T plus a cap test.
Measured before this file was written: 0.25 s at n = 200000 on the E6 shell at
d = 6, reproducing the swept value (0.577065 against the battery's 0.5765).
The full row -- c_req, E_cond, exposure -- costs orders of magnitude more.  So
the DESCENT runs on the cheap objective and the INCUMBENT gets the full
evaluation, which is exactly the split soak4_mhull.py uses.

THE MOVES.  Perturb one claimant's direction; perturb its length; INSERT a
claimant wherever admissible; DELETE one.  Insertion is why this is not a
re-parameterised shell sweep: at norm 2 the claimant count is bounded by the
kissing number, but MIXED NORMS ARE NOT SO BOUNDED, and whether extra claimants
at larger norm buy net coverage is precisely what the s5b_ wide-cap family
answered NEGATIVELY -- for one hand-built family, whose bands all lost coverage
because a claimant at norm L has |z_j| = 2/L and rarely wins the argmax.  A
descent is allowed to find what that family missed.

COMMON RANDOM NUMBERS.  The direction sample is fixed for the whole descent, so
the walk minimises ONE realisation and is not chasing sampling noise.  The
incumbent is re-evaluated at an independent seed and a larger n, with its s.e.

RULE 19 -- THE OUTCOMES ARE PRE-REGISTERED HERE, BEFORE THE RUN, because both
are informative and neither may be claimed afterwards as the favourable one:

  * CLOSES THE GAP -- the descent reaches m_res < (T-1)/((2/sqrt3)^d - 1),
    which is 0.7569 / 0.6836 / 0.6148 at d = 6 / 7 / 8.  The necessary
    condition for crossing the frontier is then met for the first time above
    d = 5, and the incumbent's FULL row decides whether c_req actually crosses.
    Nothing in the record has a dense-side member above d = 5.

  * STALLS AT THE CEILING -- the descent's best is within noise of the maximal
    kissing shell's m_res.  Then the ceiling is a SEARCH result rather than a
    sweep result: not "the families we built stop here" but "a descent with
    direction, length, insertion and deletion moves could not get below it
    either".  Strictly stronger than the s5b_ reading, and the outcome the
    measured cap-coverage identity predicts.

  * MOVES BUT STALLS ABOVE -- reported as the fraction of the gap closed, with
    no verdict beyond that.

THE CONTROLS, without which a descent proves nothing.  --probes random
admissible configurations are evaluated and their MINIMUM printed beside the
descent's: a descent that does not beat its own random probes has found
nothing, and this file says so in those words.  The descent also prints its
starting m_res, its final m_res and its accepted-step count, and REFUSES A
VERDICT if no step was ever accepted -- a descent that never moved is not
evidence about a landscape.

RULE 7.  The start point IS the anchor: the D_d / E_d shell m_res printed by
soak5_dense.py (0.5765 at E6, 0.6590 at E7, 0.6946 at E8) must reproduce
through this file's independently written evaluator, so a disagreement is
visible before any search happens.  And the cheap evaluator is checked against
reader25_sliver.measure's m_res on the same configuration -- a completely
different accumulation loop, another agent's code.

RULE 20.  A descent explores the moves it is given.  It can exhibit a
configuration and it can never certify that none exists; "stalls at the
ceiling" is a statement about THESE moves from THESE starts.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, "<work>")

import eth24_frung as fr                                          # read-only
import eth26_capbnd as cb                                         # read-only
import reader25_sliver as SL                                      # read-only
import soak4_generic as G                                         # read-only
import soak5_dense as DN                                          # read-only
import soak5_generic2 as G2                                       # read-only

BAR = "=" * 78
STREAM_EXP = 0x5D40


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# --------------------------------------------------------------------------
# the cheap objective
# --------------------------------------------------------------------------

def m_res_of(Y, U):
    """m_res on a FIXED direction sample U -- the whole objective.

    A direction u is in the residue unless its argmax claimant owns it, i.e.
    unless the angle to that claimant is inside its cap.  No rho-hat, no hull,
    no ray march: an argmax and a comparison.
    """
    L = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (L ** 2)[:, None]
    tz = np.linalg.norm(Z, axis=1)
    _, sp = cb.phi_caps(Y)
    cosPhi = np.where(sp > 0.0,
                      np.sqrt(np.maximum(1.0 - np.clip(sp, 0, 1) ** 2, 0.0)),
                      1.0)
    Pr = U @ Z.T
    j = Pr.argmax(axis=1)
    S = Pr.max(axis=1)
    pos = S > 1e-12
    astar = np.clip(np.where(pos, S, 0.0) / tz[j], -1.0, 1.0)
    return float((astar < cosPhi[j]).mean())


def c_req_of(Y, n, seed):
    """-c_req, so that DESCENDING on it MAXIMISES c_req.

    Costs orders of magnitude more than m_res -- it needs the F ladder over the
    caps -- but it is the quantity the frontier question is actually about, and
    at d = 6 and 7 it is the ONLY one that is still open (see the header).
    Common random numbers: the seed is fixed for a whole descent.
    """
    try:
        return -float(SL.measure(Y, n, seed=seed)["c_req"])
    except Exception:
        return float("inf")


def objective(Y, U, kind, ncreq, cseed):
    return m_res_of(Y, U) if kind == "mres" else c_req_of(Y, ncreq, cseed)


def packing_ok(Y):
    """|y_j| >= 2 and |y_i - y_j| >= 2 -- the definition, checked directly."""
    if len(Y) < 2:
        return False
    if float(np.linalg.norm(Y, axis=1).min()) < 2.0 - 1e-9:
        return False
    D = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
    np.fill_diagonal(D, np.inf)
    return float(D.min()) >= 2.0 - 1e-9


# --------------------------------------------------------------------------
# the moves
# --------------------------------------------------------------------------

def repair(Y, j, Lcap, tries=60):
    """Push claimant j radially OUTWARD until it stops violating separation.

    Without this the descent cannot move at all from a maximal kissing
    configuration: those are JAMMED -- every point sits at distance exactly 2
    from a neighbour, measured in the s5b_ wave, where a jitter of any
    amplitude moved the shell by exactly 0.0000.  A move set that can only
    propose perturbations therefore proposes nothing admissible, the descent
    accepts zero steps, and the run reports its own start point.

    Moving outward is the one escape the geometry allows, and it is not a free
    one: length is exactly what costs cap OWNERSHIP (a claimant at norm L has
    |z_j| = 2/L and wins the argmax less often), which is the trade the s5b_
    wide-cap family measured.  So the repair does not smuggle in a better
    configuration -- it lets the descent PAY for a move and find out whether
    the trade is worth it.
    """
    Z = Y.copy()
    for _ in range(tries):
        Dj = np.linalg.norm(Z - Z[j], axis=1)
        Dj[j] = np.inf
        if float(Dj.min()) >= 2.0 - 1e-9 and float(np.linalg.norm(Z[j])) >= 2.0:
            return Z
        L = float(np.linalg.norm(Z[j]))
        Ln = min(L * 1.05 + 0.02, Lcap)
        if Ln <= L + 1e-12:
            return None                      # cannot pay: at the length cap
        Z[j] = Ln * Z[j] / L
    return None


def propose(Y, rng, d, Lcap, scale):
    """One move.  Returns (Y', kind) or (None, kind) if it left the class."""
    r = float(rng.random())
    if r < 0.40 and len(Y) > 0:                       # perturb a direction
        j = int(rng.integers(len(Y)))
        Z = Y.copy()
        L = float(np.linalg.norm(Z[j]))
        v = Z[j] / L + rng.normal(size=d) * scale
        v /= np.linalg.norm(v)
        Z[j] = L * v
        if not packing_ok(Z):
            Z = repair(Z, j, Lcap)
            if Z is None:
                return (None, "dir")
        return (Z, "dir")
    if r < 0.65 and len(Y) > 0:                       # perturb a length
        j = int(rng.integers(len(Y)))
        Z = Y.copy()
        L = float(np.linalg.norm(Z[j]))
        Ln = float(np.clip(math.exp(math.log(L) + rng.normal() * scale),
                           2.0, Lcap))
        Z[j] = Ln * Z[j] / L
        return (Z, "len")
    if r < 0.90:                                      # INSERT a claimant
        v = rng.normal(size=d)
        v /= np.linalg.norm(v)
        L = 2.0 * (Lcap / 2.0) ** float(rng.random())
        Z = np.vstack([Y, (L * v)[None, :]])
        if not packing_ok(Z):
            Z = repair(Z, len(Z) - 1, Lcap)
            if Z is None:
                return (None, "ins")
        return (Z, "ins")
    if len(Y) > d + 1:                                # DELETE a claimant
        j = int(rng.integers(len(Y)))
        return (np.delete(Y, j, axis=0), "del")
    return (None, "del")


def descend(Y0, U, rng, d, steps, Lcap, kind, ncreq, cseed):
    """Coordinate-perturbation descent on m_res with common random numbers."""
    cur = Y0.copy()
    fcur = objective(cur, U, kind, ncreq, cseed)
    tie = (1.0 / math.sqrt(len(U)) if kind == "mres"
           else 3.0 / math.sqrt(ncreq))          # one sampling s.e. of the objective
    nacc = ntie = 0
    acc_kind = {}
    for it in range(steps):
        T = 1.0 - it / max(steps, 1)
        scale = 0.35 * (0.15 + 0.85 * T)
        # `mv` is the MOVE kind; `kind` is the OBJECTIVE selector.  They were
        # the same name until calibration caught it: `cand, kind = propose(...)`
        # shadowed the selector with "dir"/"len"/"ins"/"del", so from the first
        # proposal onward objective() fell to its else-branch and the descent
        # SILENTLY SWITCHED from m_res to c_req mid-run while still reporting
        # an m_res start value.  A descent that changes its own objective
        # halfway is not a descent on either.
        cand, mv = propose(cur, rng, d, Lcap, scale)
        if cand is None or len(cand) < d + 1:
            continue
        if not packing_ok(cand):
            continue
        ok, _, _ = G.gates(cand)
        if not ok:
            continue
        fc = objective(cand, U, kind, ncreq, cseed)
        # A strict < cannot drift along a flat manifold, and the jammed shell
        # is exactly such a manifold.  The tie band is one sampling s.e. of the
        # objective, so a "tie" is a move the objective genuinely cannot
        # distinguish -- not a concession on the descent's direction.
        if fc < fcur - tie:
            cur, fcur = cand, fc
            nacc += 1
            acc_kind[mv] = acc_kind.get(mv, 0) + 1
        elif fc <= fcur + tie:
            cur = cand
            ntie += 1
    return cur, fcur, nacc, acc_kind, ntie


# --------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=6)
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--restarts", type=int, default=4)
    ap.add_argument("--steps", type=int, default=3000)
    ap.add_argument("--n", type=int, default=200_000,
                    help="directions per objective evaluation during descent")
    ap.add_argument("--nfinal", type=int, default=2_000_000)
    ap.add_argument("--probes", type=int, default=120)
    ap.add_argument("--Lcap", type=float, default=8.0)
    ap.add_argument("--nrow", type=int, default=150_000,
                    help="directions for the incumbent's FULL row")
    ap.add_argument("--nexp", type=int, default=12_000)
    ap.add_argument("--erep", type=int, default=5)
    ap.add_argument("--zcap", type=int, default=250)
    ap.add_argument("--obj", choices=["mres", "creq"], default="mres",
                    help="what to descend on.  mres MINIMISES m_res; creq "
                         "MAXIMISES c_req (the objective descends on -c_req). "
                         "See the header for which is open at which d.")
    ap.add_argument("--ncreq", type=int, default=60_000,
                    help="directions per c_req evaluation during a --obj creq "
                         "descent")
    a = ap.parse_args()
    d = a.d
    T = fr.target(d)
    frontier = (2.0 / math.sqrt(3.0)) ** d
    need = (T - 1.0) / (frontier - 1.0)

    print("### generator: chain/soak5_mresdesc.py  (agent soak5, wave s5d_)")
    print(f"### invocation: python3 -u soak5_mresdesc.py --d {d} "
          f"--seed {a.seed} --restarts {a.restarts} --steps {a.steps}")
    print("### DESCEND ON m_res -- (H1)'s target (L-m), SEARCHED not SWEPT")
    print()
    print(f"### d = {d}   T = 2/K(d) = {T:.7f}   "
          f"frontier (2/sqrt3)^d = {frontier:.5f}")
    print(f"### NECESSARY CONDITION for crossing:  m_res < {need:.4f}")
    print("###   (c_req = (T - capF)/m_res with F >= 1 on the caps, so")
    print("###    c_req <= 1 + (T-1)/m_res.  One-sided: failing it PROVES the")
    print("###    row cannot cross; meeting it proves nothing.)")
    print("###")
    print("### THE OUTCOMES, PRE-REGISTERED BEFORE THE RUN (rule 19).  All")
    print("### are informative and none may be claimed afterwards as the")
    print("### favourable one.  They are stated for the objective ACTUALLY")
    print(f"### SELECTED (--obj {a.obj}); a block pre-registering outcomes for")
    print("### the other objective would be unscoreable against this run.")
    if a.obj == "mres":
        print(f"###   CLOSES THE GAP -- best m_res < {need:.4f}.  The necessary")
        print("###     condition is met for the first time above d = 5 and the")
        print("###     incumbent's FULL row decides whether c_req crosses.")
        print("###   STALLS AT THE CEILING -- best m_res within noise of the")
        print("###     maximal kissing shell's.  The ceiling is then a SEARCH")
        print("###     result, not a sweep result: not 'the families we built")
        print("###     stop here' but 'a descent with direction, length,")
        print("###     insertion and deletion moves could not get below it")
        print("###     either'.")
        print("###   MOVES BUT STALLS ABOVE -- reported as the fraction of the")
        print("###     gap closed, with no verdict beyond that.")
    else:
        print("###   CROSSES -- best c_req > the frontier.  A configuration")
        print("###     above the frontier at this d, found by search where")
        print("###     every sweep failed.  Replicate before reporting it.")
        print("###   STALLS AT THE SHELL -- best c_req within noise of the")
        print("###     maximal kissing shell's, WITH the winning restart")
        print("###     having accepted steps.  Only then is the ceiling a")
        print("###     SEARCH result rather than a sweep result.")
        print("###   MOVES BUT STALLS BELOW -- reported as the fraction of the")
        print("###     gap to the frontier closed, with no verdict beyond that.")
        print("###   NO VERDICT -- the winning restart accepted no step.  Its")
        print("###     'best' is then its starting point and says nothing")
        print("###     about a landscape; M3 refuses in those words.")
    print("###")
    print(f"### CAPPED: L in [2, {a.Lcap:g}]; {a.steps} steps x {a.restarts} "
          f"restarts; n = {a.n} per")
    print(f"###   descent evaluation (COMMON RANDOM NUMBERS within a restart);")
    print(f"###   incumbent re-evaluated at n = {a.nfinal} on an independent")
    print(f"###   seed; {a.probes} random probes as the control.")

    # ------------------------------------------------------------ rule 7
    head("M0  RULE 7 -- the evaluator, against two independent computations")
    Sd, sname = DN.er_roots(d)
    chk = DN.check_roots(Sd, sname, len(Sd))
    print(f"  shell {chk['name']}: {chk['n']} points, norms "
          f"{chk['nmin']:.5f}..{chk['nmax']:.5f}, min sep {chk['sep']:.5f}")
    rng0 = np.random.default_rng([a.seed, 7])
    Uchk = rng0.standard_normal((a.n, d))
    Uchk /= np.linalg.norm(Uchk, axis=1)[:, None]
    mine = m_res_of(Sd, Uchk)
    other = SL.measure(Sd, a.n, seed=int(a.seed) + 77)["m_res"]
    rec = {6: 0.5765, 7: 0.6590, 8: 0.6946}.get(d)
    print(f"  this file's evaluator on the shell : {mine:.6f}")
    print(f"  reader25_sliver.measure, same shell: {other:.6f}   "
          f"(diff {abs(mine - other):.2e})")
    if rec is not None:
        print(f"  soak5_dense.py's printed value    : {rec:.4f}   "
              f"(diff {abs(mine - rec):.2e})")
    print("  Two independent accumulation loops and one printed record; the")
    print("  start point IS the anchor, so a disagreement is visible before")
    print("  any search happens.")
    if abs(mine - other) > 0.01:
        print("  *** REFUSING A VERDICT: the two evaluators disagree by more")
        print("  *** than 0.01, so the objective this file descends on is not")
        print("  *** the quantity the record calls m_res.")
        print("\n### done")
        return

    # ------------------------------------------------------------ controls
    head("M1  THE CONTROL -- random admissible probes")
    print("  A descent that does not beat its own random probes has found")
    print("  nothing.  These are drawn from the same generator the s5_ sweep")
    print("  used, admissibility-gated identically.")
    rngp = np.random.default_rng([a.seed, 11])
    best_probe, nprobe = float("inf"), 0
    for i in range(a.probes):
        mt = int(rngp.integers(d + 1, 14 * d))
        Lm = float(2.0 + (a.Lcap - 2.0) * rngp.random())
        Y, _ = G2.rand_config(d, rngp, mt, max(Lm, 2.05),
                              float(rngp.random()) * 86.0)
        if len(Y) < d + 1:
            continue
        ok, _, _ = G.gates(Y)
        if not ok:
            continue
        nprobe += 1
        # The control must be the SAME QUANTITY the descent minimises.  It was
        # m_res unconditionally, while --obj creq descends on -c_req: the
        # comparison below then ran -c_req (negative) against m_res (positive)
        # and the "did not beat its probes" branch was unreachable, so every
        # --obj creq run printed the favourable verdict whatever it had done.
        best_probe = min(best_probe,
                         objective(Y, Uchk, a.obj, a.ncreq,
                                   int(a.seed) * 100 + 991))
    objname = "m_res" if a.obj == "mres" else "-c_req"
    print(f"  {nprobe} of {a.probes} probes admissible; "
          f"best (lowest) {objname} among them: "
          f"{best_probe if nprobe else float('nan'):.6f}")
    if nprobe == 0:
        print("  *** The probe control is EMPTY: nothing random was")
        print("  *** admissible, so the descent below has no upper bound and")
        print("  *** its result cannot be called a search result.")

    # ------------------------------------------------------------- descent
    head("M2  THE DESCENT")
    print(f"  {'restart':>8} {'start':>10} {'m_res':>10} {'best':>10} "
          f"{'acc':>5} {'m':>5} {'moves accepted':>28}")
    rows = []
    for rs in range(a.restarts):
        rng = np.random.default_rng([a.seed, 21, rs])
        U = rng.standard_normal((a.n, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        if rs == 0:
            Y0, lab = Sd.copy(), sname.split()[0]
        elif rs == 1:
            Y0, lab = G.dn_shell(d), f"D{d}"
        else:
            Y0, lab = None, "random"
            for _ in range(400):
                mt = int(rng.integers(d + 1, 14 * d))
                cand, _ = G2.rand_config(d, rng, mt, a.Lcap,
                                         float(rng.random()) * 86.0)
                if len(cand) >= d + 1 and G.gates(cand)[0]:
                    Y0 = cand
                    break
            if Y0 is None:
                print(f"  {rs:>8} no admissible start found -- skipped")
                continue
        f0 = objective(Y0, U, a.obj, a.ncreq,
                       int(a.seed) * 100 + rs)
        Yb, fb, nacc, kinds, ntie = descend(
            Y0, U, rng, d, a.steps, a.Lcap, a.obj, a.ncreq,
            int(a.seed) * 100 + rs)
        ks = ", ".join(f"{k} x{v}" for k, v in sorted(kinds.items())) or "none"
        print(f"  {rs:>8} {lab:>10} {f0:>10.6f} {fb:>10.6f} {nacc:>5} "
              f"{len(Yb):>5} {ks:>28}   (ties {ntie})")
        rows.append(dict(rs=rs, lab=lab, f0=f0, fb=fb, nacc=nacc, Y=Yb,
                         ntie=ntie))

    if not rows:
        print("\n  *** Nothing was evaluated. This job measured nothing.")
        print("\n### done")
        return

    best = min(rows, key=lambda r: r["fb"])
    tot_acc = sum(r["nacc"] for r in rows)
    # m_res of the incumbent, whatever the descent was aimed at, so M4's
    # condition is always evaluated on the quantity it is about.
    best_mres = m_res_of(best["Y"], Uchk)

    head("M3  DID THE DESCENT MOVE, AND DID IT BEAT ITS CONTROL? (rule 19)")
    tot_tie = sum(r["ntie"] for r in rows)
    print(f"  accepted steps over all restarts: {tot_acc}"
          f"   (plus {tot_tie} drift moves inside one objective s.e.)")
    print(f"  accepted steps in the WINNING restart ({best['lab']}): "
          f"{best['nacc']}")
    # The refusal belongs to the restart whose value gets REPORTED, not to the
    # sum.  Scoped to the sum it cannot fire whenever any other restart moved,
    # which is exactly the case it exists to catch: a winning restart that
    # started at the kissing shell and accepted nothing, while the random
    # restarts moved and landed worse.  That configuration passed the guard in
    # four of four landed jobs.
    if best["nacc"] == 0:
        print("  *** REFUSING A VERDICT: the winning restart accepted no step,")
        print("  *** so this job's 'best' is its starting point and is not")
        print("  *** evidence about a landscape.  (Other restarts accepted")
        print(f"  *** {tot_acc} steps between them and all landed worse.)")
        print("\n### done")
        return
    print(f"  best descent {objname} : {best['fb']:.6f}  (from {best['lab']}, "
          f"start {best['f0']:.6f}, moved {best['f0'] - best['fb']:+.6f})")
    print(f"  best probe   {objname} : {best_probe:.6f}")
    if nprobe and best["fb"] >= best_probe - 1e-9:
        print("  *** The descent did NOT beat its random probes.  Whatever the")
        print("  *** number below, this job has not shown that descending is")
        print("  *** better than sampling, and its result is a probe result.")
    else:
        print("  The descent beats its control, so the number below is a")
        print("  search result and not a sampling result.")

    # ---------------------------------------------------- the pre-registration
    head("M4  THE PRE-REGISTERED VERDICT")
    shell_m = mine
    surplus0 = need - shell_m          # > 0 means the shell ALREADY satisfies it
    surplus1 = need - best_mres
    print(f"  necessary condition            : m_res < {need:.6f}")
    print(f"  maximal kissing shell attains  : {shell_m:.6f}   "
          f"margin {surplus0:+.6f}")
    print(f"  best m_res reached here        : {best_mres:.6f}   "
          f"margin {surplus1:+.6f}")
    print("  (margin > 0 means the condition IS satisfied.)")
    print()
    if surplus0 > 0:
        # CAUGHT IN CALIBRATION, and it is the whole reason --obj exists.
        # At d = 6 and 7 the shell ALREADY meets m_res < need, so an m_res
        # descent optimises a constraint that is not binding and a naive
        # "closes the gap" verdict fires on a door that was never shut.
        print("  *** THE m_res CONDITION IS ALREADY SATISFIED AT THE START.")
        print("  *** At this d the necessary condition is NOT the binding")
        print("  *** constraint -- the shell meets it and still does not")
        print("  *** cross, so what blocks the frontier here is capF, the")
        print("  *** integral of F^d over the caps, not coverage.  An m_res")
        print("  *** descent at this d therefore CANNOT decide the frontier")
        print("  *** question however far it gets, and no m_res verdict is")
        print("  *** recorded.  The job that decides it is --obj creq.")
        if a.obj == "mres":
            print("  *** This job ran --obj mres, so it reports the descent's")
            print("  *** reach on coverage and nothing about crossing.")
    elif best_mres < need:
        print("  *** CLOSES THE GAP.  The necessary condition for crossing was")
        print("  *** NOT satisfied at the start and IS satisfied now, for the")
        print("  *** first time above d = 5.  M5's full row decides whether")
        print("  *** c_req actually crosses -- the condition is one-sided and")
        print("  *** meeting it proves nothing on its own.")
    elif abs(best_mres - shell_m) < 3.0 / math.sqrt(a.n):
        print("  *** STALLS AT THE CEILING.  The best m_res reached is within")
        print("  *** sampling noise of the maximal kissing shell, so the")
        print("  *** ceiling is a SEARCH RESULT and not a sweep result: a")
        print("  *** descent with direction, length, insertion and deletion")
        print("  *** moves could not get below what the shell already gives.")
    else:
        frac = (surplus1 - surplus0) / max(-surplus0, 1e-12)
        print("  MOVES BUT STALLS ABOVE.  The descent improved on the shell and")
        print("  did not reach the necessary condition.  Fraction of the gap")
        print(f"  closed: {max(0.0, min(1.0, frac)):.4f}.  No verdict beyond it.")
    if a.obj == "creq":
        print()
        print(f"  THIS JOB'S OBJECTIVE WAS c_req, not m_res.  best c_req "
              f"reached: {-best['fb']:.4f}")
        print(f"  against the frontier {frontier:.5f} -- "
              + ("CROSSES" if -best["fb"] > frontier else "does not cross")
              + ".  The m_res")
        print("  columns above are diagnostics of that descent, not its target.")

    # ------------------------------------------------------- the full row
    head("M5  THE INCUMBENT'S FULL ROW -- the necessary-condition margin")
    print("  The descent's objective is m_res alone.  Everything else -- c_req,")
    print("  capF, E_cond, exposure -- is evaluated ONCE, here, at the")
    print("  incumbent, because it costs orders of magnitude more per")
    print("  evaluation than the objective does.")
    print()
    Yb = best["Y"]
    ok, why, _ = G.gates(Yb)
    if not ok:
        print(f"  *** The incumbent is NOT ADMISSIBLE ({why}).  That is a bug")
        print("  *** in the descent's gating, not a result; refusing the row.")
        print("\n### done")
        return
    rng_exp = np.random.default_rng([a.seed, STREAM_EXP])
    r = DN.row(Yb, d, a.nrow, a.nexp, a.seed + 5, rng_exp, 200, 400,
               a.erep, a.zcap)
    b = DN.budget(r, T, frontier) if hasattr(DN, "budget") else None
    capF = T - r["c_req"] * r["m_res"]
    print(f"  m = {r['m']}   Lmax {r['Lmax']:.3f}   "
          f"m_res {r['m_res']:.6f} "
          f"({'the descent objective' if a.obj == 'mres' else 'a DIAGNOSTIC -- '
             'this run descended on c_req'} at n={a.nrow})")
    print(f"  c_req  {r['c_req']:.4f}   frontier {frontier:.5f}   "
          f"crosses: {'YES' if r['c_req'] > frontier else 'no'}")
    print(f"  capF   {capF:.4f}   coverage {1 - r['m_res']:.4f}   "
          f"needed coverage {1 - need:.4f}")
    print(f"  E_cond {r['E_cond']:.4f} +- {3*r['se_cond']:.4f} (3 s.e.)   "
          f"E/T {r['E_cond']/r['T']:.4f}")
    se = r["expo_se"]
    print(f"  exposure {r['expo']:.4f} "
          + ("(s.e. not estimable at n=1)" if not (se == se)
             else f"+- {se:.4f}"))
    print()
    print("  RULE 20 -- what this job is.  A descent explores the moves it is")
    print("  given: direction, length, insertion, deletion, from a kissing")
    print("  shell, a D_d shell and random admissible starts.  It can exhibit")
    print("  a configuration and it can NEVER certify that none exists.")
    print("  'Stalls at the ceiling' is a statement about THESE moves from")
    print("  THESE starts, of the families built so far.")
    print("\n### done")


if __name__ == "__main__":
    main()
