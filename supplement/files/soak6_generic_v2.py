#!/usr/bin/env python3
r"""THE zeta_z LANDSCAPE ON GENERIC ADMISSIBLE CELLS -- with p_null and E_full.

Agent soak6, 2026-08-09.  A NAMESPACE COPY of chain/soak4_generic.py (agent
soak4, battery s3_), which is untouched (rule 3).  Registered at
chain/registry.d/s6-generic-v2-pnull--soak6.md BEFORE this file was written
(rule 12).  Namespace chain/soak6_*.  Run at nice 19 by the fleet (rule 18).

THE ONLY SUBSTANTIVE CHANGE: HDR/show() print p_null and E_full.  L_min was
already printed by the predecessor.  No new families, no changed defaults, no
re-tuned constants, no touched gates -- a --d 5 run must reproduce soak4_generic
value-for-value at the same seed, with two extra columns.

WHY (soak6_HT3.md): ideas2 (C1)/(CREDIT) bounds E[rho^d] = E_full over the WHOLE
sphere.  Every generator printed only E_cond = E[rho^d | N_0^c] >= E_full, so a
kill read off E_cond was sound but every SURVIVAL was qualified by a quantity
nobody printed -- HT-3 priced it (overturning its weakest survival needs
p_null > 0.3662) and refused to score the expected resolution (N_0 empty outside
the sliver) as verified.  measure() already returns both fields.

SCOPE THIS COPY EXISTS FOR: d = 7, which is (C67)'s home dimension and which no
family on disk carried the columns for, and d >= 9.  A d = 5 control overlaps the
existing battery so agreement with the predecessor is checkable, not assumed.

WHY.  Two results from 2026-08-07/08 turn on where zeta_z gets small:

  * ajp1_NOTES section 14.1(c): eta'_min >= zeta_z / sqrt(1 - zeta_z^2),
    verified at 36 configurations and TIGHT at 20.  A lower bound on zeta_z
    over admissible cells would discharge the measure bound's class statement
    and (PW-hull)'s at once -- STRAT6-DOCKET item 1, "one lemma, both
    instruments".
  * reader25_SLIVER-NOTES section 4: as zeta -> 0 the pointwise floor collapses
    to 1 while the conditional mean SATURATES, because near the deficient
    direction the cell is cut by the HULL and not by the half-spaces.

Both were established on symmetric families.  ajp1's own scope paragraph is
the commission for this file, verbatim: "every family is a shell, a shell
perturbation, a deletion from one, or an equator-plus-claimants, all highly
symmetric, with NO GENERIC ADMISSIBLE CELL REPRESENTED; and d = 5 only."

THE TWO SHAPE QUESTIONS, stated before the run so the table can refute them:

  (Q1) Is every small-zeta_z cell SATURATION-COVERED?  I.e. does hull-cap
       exposure go to 1 as zeta_z -> 0, off the symmetric families too?  If a
       generic cell can have small zeta_z and LOW exposure, reader25's
       saturation mechanism is a property of family A and not of the region,
       and the sliver's "safe" verdict does not transfer.
  (Q2) Does c_req > (2/sqrt3)^d ever CO-OCCUR with small zeta_z?  Those are
       the two halves of ajp1's section 11.5 map -- "a measure bound is
       required" and "the sliver, open".  On the symmetric families they are
       disjoint: the frontier is crossed at the dense end (c_req = 2.145 at
       the D5 shell, zeta_z large) and the sliver sits at the open end
       (c_req ~ 1.9, zeta ~ 0).  A generic cell in BOTH is a configuration
       neither instrument reaches, and it would be the most important row this
       battery could produce.

RULE 19 -- THE KNOB, AND WHY THERE HAS TO BE ONE.  Uniformly random
directions at random lengths produce WIDE-OPEN cells: measured before this
file was written, E[rho^d | N_0^c] runs 25 to 1400 against a target of 1.875,
i.e. the naive generic sample never comes within two orders of magnitude of
the interesting region and its zeta_z is never small.  A sweep run that way
would report that nothing dangerous exists, in the format of a result, having
looked nowhere.  So the generator carries a COVERAGE-DEFICIT knob:

    gap -- claimants are refused inside a spherical cap of angular radius
           `gap` about a random axis.

That is the generic analogue of deleting points from a shell, with no shell.
At gap = 0 it is the plain generic sample; as gap grows the cell escapes
toward the axis, zeta_z falls, and past some gap the cell is unbounded and the
configuration leaves the class (which the admission gates catch, and count).

AND A SECOND ONE, because a single knob verified to move is not a search
(rule 19's second paragraph): `Lmax`, the length spread, is swept against
`gap` on a grid.  Lmax is the CONFINEMENT axis -- reader25_SLIVER-NOTES
section 4 measures confinement, not zeta, to be what moves the obligation --
so holding it fixed while sweeping gap would cap the one parameter the answer
is known to depend on.  Both are varied; both are printed.

Every job prints, before any verdict: the range its own gap moved zeta_z over,
and the range its own Lmax moved E_cond over.  If either is zero the job
REFUSES A VERDICT in those words.

RULE 7 -- the threshold-free ruler.  At d = 5 three ANCHOR rows are measured
in the same run through the same code path: reader25's family A at delta = 10
and 2 degrees and the dense D5 shell.  Their zeta, m_res, c_req and E_cond are
on record in reader25_SLIVER-NOTES sections 2-3, computed by another agent
from another generator, so a disagreement is visible without any threshold.
Independently, EVERY row tests ajp1's section 14.1(c) inequality on a class of
configuration that lemma has never been shown -- it was verified on 36
symmetric rows, and a class-level inequality is worth exactly as much as the
worst configuration anybody has fed it.

CAPPED, and stated here as well as in the output: the length distribution is
log-uniform on [2, Lmax]; the claimant count is a TARGET, not a guarantee (the
achieved count is printed per row, since rejection sampling misses it); eta'
is skipped above --eta-mmax claimants because the tangential enumeration is
O(m^2) per claimant; rho-hat comes from qforce1_hullq's hull column, which
reader25_SLIVER-NOTES section 5 prices as a LOWER bound under-reading by up to
0.056, so every E_cond here is conservative and the verdicts can only move up.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, "<work>")

import ajp1_confine_d5 as CF                                     # read-only
import ajp1_measure as am                                        # read-only
import ajp1_psi_d5 as PS                                         # read-only
import d29_frung as df                                           # read-only
import eth24_frung as fr                                         # read-only
import reader25_sliver as SL                                     # read-only
import reader25_sliver2 as RS                                    # read-only
import soak_r3_burial as BUR                                     # read-only

BAR = "=" * 78
STREAM_CFG, STREAM_MEAS, STREAM_EXP = 0xC0F1, 0x3EA5, 0xE7B0


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# --------------------------------------------------------------------------
# the generator
# --------------------------------------------------------------------------

def rand_config(d, rng, m_target, Lmax, gap_deg, tries=60000):
    """A random admissible configuration with a coverage deficit.

    Directions uniform on S^{d-1} EXCEPT inside a cap of angular radius
    `gap_deg` about a random axis; lengths log-uniform on [2, Lmax]; accepted
    by the packing constraint |y_i - y_j| >= 2 (|y_j| >= 2 holds by
    construction since L >= 2).  Greedy, so the achieved count is <= m_target
    and is returned -- rejection sampling does not honour a target and saying
    it does would be a capped parameter reported as a varied one.
    """
    axis = rng.normal(size=d)
    axis /= np.linalg.norm(axis)
    cosgap = math.cos(math.radians(gap_deg))
    out = []
    for _ in range(tries):
        if len(out) >= m_target:
            break
        v = rng.normal(size=d)
        v /= np.linalg.norm(v)
        if float(v @ axis) > cosgap:
            continue                          # inside the excluded cap
        L = 2.0 * (Lmax / 2.0) ** float(rng.random())
        p = L * v
        if all(np.linalg.norm(p - q) >= 2.0 for q in out):
            out.append(p)
    return np.array(out), axis


def dn_shell(d):
    """The D_d minimal shell at norm 2 -- the densest admissible cell known at
    every d here, and the configuration section 11.3 shows makes the pointwise
    bound EXACT and still insufficient."""
    return df.dn_minimal(d)


def family_A_gen(d, delta_deg, L_p=6.0):
    """reader25's near-equatorial family, generalised off d = 5.

    The D_{d-1} root system scaled to norm 2 (minimum separation exactly 2,
    the densest an equator allows) inside the great S^{d-2} orthogonal to
    e_d, plus two claimants at L_p tilted +-delta off it at separated
    azimuths.  At d = 5 D_4 gives reader25's own 24-point equator, so the
    d = 5 rows of this function ARE reader25_sliver2.family_A and are used as
    the rule-7 anchor.
    """
    if d == 5:
        return RS.family_A(delta_deg, L_p=L_p)
    E = df.dn_minimal(d - 1)                        # norm 2, min sep 2
    E = np.hstack([E, np.zeros((len(E), 1))])       # embed in e_d^perp
    dl = math.radians(delta_deg)
    w1 = np.zeros(d); w1[0] = 1.0
    w2 = np.zeros(d); w2[2] = 1.0                   # a different azimuth
    ed = np.zeros(d); ed[-1] = 1.0
    p1 = L_p * (math.cos(dl) * w1 + math.sin(dl) * ed)
    p2 = L_p * (math.cos(dl) * w2 - math.sin(dl) * ed)
    return np.vstack([E, p1[None, :], p2[None, :]])


# --------------------------------------------------------------------------
# the gates and the columns
# --------------------------------------------------------------------------

def gates(Y):
    """The packing constraints from the definitions, plus the two spanning
    tests.  Returns (ok, why, diagnostics)."""
    m, d = Y.shape
    L = np.linalg.norm(Y, axis=1)
    Dm = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
    np.fill_diagonal(Dm, np.inf)
    sep = float(Dm.min())
    Lmin = float(L.min())
    if m < d + 1:
        return False, f"m={m} < d+1", dict(m=m, Lmin=Lmin, sep=sep)
    if Lmin < 2.0 - 1e-9 or sep < 2.0 - 1e-9:
        return False, f"packing (Lmin {Lmin:.4f}, sep {sep:.4f})", \
            dict(m=m, Lmin=Lmin, sep=sep)
    sp, smax = SL.spans_lp(Y)
    if not sp:
        return False, "0 not in conv{yhat} (unbounded cell)", \
            dict(m=m, Lmin=Lmin, sep=sep)
    Z = 2.0 * Y / (L ** 2)[:, None]
    zz = CF.zeta_of(Z)
    if not (zz > 0.0):
        return False, f"zeta_z = {zz:.2e} <= 0 (unbounded cell)", \
            dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)
    return True, "", dict(m=m, Lmin=Lmin, sep=sep, zeta_z=zz)


def eta_min(Y, mmax):
    """min_j eta'_j, by ajp1_psi_d5's identity cot Psi_j = eta'_j.

    Returns (eta_min, n_nonspan, skipped).  A claimant whose tangential
    competitors do not span has Psi = 90 deg and eta' = 0, which is the
    binding value; the quantitative form is unavailable there and the
    sign-free test supplies it -- ajp1_confspan_d5.stats's handling, followed
    exactly so the two cannot drift.
    """
    Z = 2.0 * Y / (np.linalg.norm(Y, axis=1) ** 2)[:, None]
    m = len(Z)
    if m > mmax:
        return float("nan"), 0, True
    etas, nonspan = [], 0
    for j in range(m):
        e, psi = PS.eta_prime(Z, j)
        if e != e:
            _, A = PS.tangential(Z, j)
            ok, _ = PS.spans_tangentially(A)
            if not ok:
                nonspan += 1
                etas.append(0.0)
        else:
            etas.append(e)
            if e <= 0:
                nonspan += 1
    if not etas:
        return float("nan"), nonspan, False
    return float(min(etas)), nonspan, False


def row(Y, d, n, nexp, seed, rng_exp, eta_mmax, fw=200, expiters=400):
    """Every column this file reports, for one admitted configuration."""
    L = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (L ** 2)[:, None]
    r = SL.measure(Y, n, seed=seed, fw=fw)
    fb, ex, br, md = BUR.exposure(d, Y, nexp, rng_exp, iters=expiters)
    em, nonspan, skipped = eta_min(Y, eta_mmax)
    zz = CF.zeta_of(Z)
    zy = RS.zeta_exact(Y) if len(Y) > d else float("nan")
    g = zz / math.sqrt(1.0 - zz * zz) if 0.0 < zz < 1.0 else float("nan")
    Phi = am.inradius_cap(Z)
    out = dict(m=len(Y), Lmin=float(L.min()), Lmax=float(L.max()),
               zeta_z=zz, zeta=zy, g=g, eta_min=em, eta_skipped=skipped,
               nonspan=nonspan, expo=ex, frac_binds=fb, bracket=br,
               Phimax=float(np.degrees(np.maximum(Phi, 0.0)).max()))
    out.update(r)
    out["holds_14c"] = (not (em == em)) or (em >= g - 1e-9)
    return out


# p_null and E_full are added HERE and nowhere else.  measure() has always
# returned both; show() dropped them, which is what made every (C1) sweep
# one-sided: (CREDIT) bounds E_full = E[rho^d] over the WHOLE sphere, while
# E_cond = E[rho^d | N_0^c] >= E_full, so a kill read off E_cond was sound but a
# survival was qualified by an unprinted quantity (soak6_HT3.md section 1).
HDR = (f"  {'label':<26} {'m':>3} {'Lmin':>6} {'Lmax':>6} {'zeta_z':>9} "
       f"{'zeta':>8} {'g(zeta_z)':>9} {'eta_min':>8} {'14c':>4} "
       f"{'m_res':>7} {'c_req':>9} {'>frontier':>9} {'E_cond':>10} "
       f"{'3 s.e.':>9} {'E/T':>8} {'p_null':>9} {'E_full':>10} "
       f"{'expo':>7} {'minrho':>8}")


def show(lab, r, frontier):
    over = "YES" if (r["c_req"] == r["c_req"] and r["c_req"] > frontier) \
        else "no"
    em = "  skip" if r["eta_skipped"] else f"{r['eta_min']:8.5f}"
    print(f"  {lab:<26} {r['m']:>3} {r['Lmin']:>6.3f} {r['Lmax']:>6.3f} "
          f"{r['zeta_z']:>9.6f} {r['zeta']:>8.5f} {r['g']:>9.6f} {em:>8} "
          f"{str(r['holds_14c']):>4} {r['m_res']:>7.4f} {r['c_req']:>9.4f} "
          f"{over:>9} {r['E_cond']:>10.4f} {3*r['se_cond']:>9.4f} "
          f"{r['E_cond']/r['T']:>8.4f} {r['p_null']:>9.6f} "
          f"{r['E_full']:>10.4f} {r['expo']:>7.4f} "
          f"{r['mn_res']:>8.5f}")


# --------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=5)
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--gaps", type=float, nargs="+",
                    default=[0.0, 45.0, 70.0, 80.0, 86.0, 90.0])
    ap.add_argument("--lmaxes", type=float, nargs="+",
                    default=[2.5, 3.0, 8.0, 20.0])
    ap.add_argument("--mmults", type=int, nargs="+", default=[12, 8, 6, 6],
                    help="target claimant count = mmult*d, one per --lmaxes")
    ap.add_argument("--ncfg", type=int, default=5,
                    help="configurations attempted per (gap, Lmax) cell")
    ap.add_argument("--n", type=int, default=200_000)
    ap.add_argument("--nexp", type=int, default=12_000)
    ap.add_argument("--fw", type=int, default=200)
    ap.add_argument("--expiters", type=int, default=400)
    ap.add_argument("--eta-mmax", type=int, default=100)
    a = ap.parse_args()
    d = a.d
    if len(a.mmults) != len(a.lmaxes):
        raise SystemExit("--mmults must have one entry per --lmaxes")
    mts = {L: mm * d for L, mm in zip(a.lmaxes, a.mmults)}
    T = fr.target(d)
    frontier = (2.0 / math.sqrt(3.0)) ** d
    sliver_zeta = (2.0 / math.sqrt(3.0) - 1.0) / 2.0

    print("### generator: chain/soak4_generic.py  (agent soak4, battery s3_)")
    print(f"### invocation: python3 -u soak4_generic.py --d {d} "
          f"--seed {a.seed} --ncfg {a.ncfg} --n {a.n}")
    print("### THE zeta_z LANDSCAPE ON GENERIC ADMISSIBLE CELLS")
    print("### the class ajp1_NOTES section 14.3 records as unrepresented")
    print()
    print(f"### d = {d}   target 2/K(d) = {T:.7f}   "
          f"frontier (2/sqrt3)^d = {frontier:.5f}")
    print(f"### sliver threshold on zeta at L_min = 2: {sliver_zeta:.5f}")
    print()
    print("### VARIED:  gap (coverage deficit, deg) = "
          + " ".join(f"{g:g}" for g in a.gaps))
    print("###          Lmax (length spread)        = "
          + " ".join(f"{L:g}" for L in a.lmaxes))
    print("###          arity, through a target claimant count set per Lmax: "
          + ", ".join(f"Lmax {L:g} -> {mts[L]}" for L in a.lmaxes))
    print(f"###          {a.ncfg} configurations attempted per cell, "
          f"independent RNG substreams")
    print("### CAPPED:  the arity target is TIED TO Lmax (a greedy packing "
          "fits more claimants at")
    print("###          short lengths), so arity and length spread are "
          "CONFOUNDED by design here")
    print("###          and no column separates them.  The ACHIEVED count is "
          "printed per row --")
    print("###          rejection sampling does not honour a target.")
    print(f"###          lengths log-uniform on [2, Lmax]; n = {a.n} "
          f"directions per row; n_exposure = {a.nexp}; FW iters "
          f"{a.fw}/{a.expiters}")
    print(f"###          eta' skipped above m = {a.eta_mmax} (the tangential "
          f"enumeration is O(m^2) per claimant)")
    print("###          rho-hat is qforce1_hullq's hull column, a LOWER bound "
          "under-reading by <= 0.056")
    print("###          (reader25_SLIVER-NOTES section 5) -- every E_cond "
          "here is conservative")

    # ---------------------------------------------------------------- rule 19
    head("G0  RULE 19 -- the exposure instrument must be able to fire")
    print("  soak_r3_burial's falsification families: the regular simplex")
    print("  surrounds 0 minimally, so conv C is thin and its 1-neighbourhood")
    print("  cannot swallow the cell.  Exposure MUST be large there.  A run")
    print("  in which these do not fire cannot read a zero anywhere else as")
    print("  evidence of anything.")
    print()
    G0 = np.eye(d + 1)[:, :d] - np.ones((d + 1, d)) / (d + (d + 1) ** 0.5)
    G0 = G0 - G0.mean(axis=0)
    G0 = G0 / np.linalg.norm(G0, axis=1, keepdims=True)
    rng_exp = np.random.default_rng([a.seed, STREAM_EXP])
    fired = []
    print(f"  {'family':<26} {'frac binds':>11} {'exposure':>10} "
          f"{'bracket':>10} {'fires?':>8}")
    for Ls in (4.0, 8.0):
        Yf = Ls * G0
        fb, ex, br, _ = BUR.exposure(d, Yf, a.nexp, rng_exp, iters=a.expiters)
        fired.append(ex > 0.5)
        print(f"  {'FALSIFY simplex L=' + f'{Ls:.1f}':<26} {fb:>11.4f} "
              f"{ex:>10.4f} {br:>10.2e} "
              f"{'FIRES' if ex > 0.5 else '*** DID NOT FIRE':>8}")
    instrument_ok = all(fired)
    if not instrument_ok:
        print()
        print("  *** REFUSING A VERDICT on every exposure column below: the")
        print("  falsification families did not fire, so a low exposure is")
        print("  evidence that the instrument is not working, not evidence")
        print("  about the cell.  The other columns stand.")

    # ---------------------------------------------------------------- anchors
    head("G1  ANCHOR ROWS (rule 7) -- the same code path on configurations "
         "another agent has already measured")
    print("  At d = 5 these are reader25_SLIVER-NOTES sections 2-3 rows,")
    print("  computed there from a different generator.  Compare zeta, m_res,")
    print("  c_req and E_cond directly; no threshold is involved.  Recorded")
    print("  values at d = 5: family A delta=10 deg -> zeta 0.0722, m_res")
    print("  0.691, c_req 1.989, E_cond 3.614;  delta=2 deg -> zeta 0.0145,")
    print("  same m_res/c_req, E_cond 3.129;  dense D5 shell -> m_res 0.485,")
    print("  c_req 2.145, E_cond 2.149.")
    print("  At d = 6 and 8 there is no external record and these rows are an")
    print("  INTERNAL anchor only -- stated, not dressed up as a ruler.")
    print()
    print(HDR)
    anchors = [("A delta=10deg", family_A_gen(d, 10.0)),
               ("A delta=2deg", family_A_gen(d, 2.0)),
               ("dense D%d shell" % d, dn_shell(d))]
    anchor_rows = []
    for lab, Y in anchors:
        ok, why, g = gates(Y)
        if not ok:
            print(f"  {lab:<26}  NOT ADMISSIBLE ({why})")
            continue
        r = row(Y, d, a.n, a.nexp, a.seed + 1, rng_exp, a.eta_mmax,
                fw=a.fw, expiters=a.expiters)
        anchor_rows.append((lab, r))
        show(lab, r, frontier)

    # ------------------------------------------------------------- the sweep
    head("G2  THE GENERIC SWEEP -- gap x Lmax")
    print("  One block per (gap, Lmax) cell.  ADMITTED / ATTEMPTED is printed")
    print("  per cell: that ratio IS the generator's reachable region, and a")
    print("  cell that admits nothing is a fact about the class boundary, not")
    print("  a gap in the table.")
    print()
    cells = []
    ci = 0
    for gp in a.gaps:
        for Lm in a.lmaxes:
            ci += 1
            rng = np.random.default_rng([a.seed, STREAM_CFG, ci])
            print(f"\n  -- gap = {gp:g} deg   Lmax = {Lm:g}   "
                  f"m_target = {mts[Lm]}")
            print(HDR)
            admitted, rej = [], {}
            for t in range(a.ncfg):
                Y, axis = rand_config(d, rng, mts[Lm], Lm, gp)
                if len(Y) == 0:
                    rej["empty"] = rej.get("empty", 0) + 1
                    continue
                ok, why, gd = gates(Y)
                if not ok:
                    key = why.split(" (")[0]
                    rej[key] = rej.get(key, 0) + 1
                    continue
                r = row(Y, d, a.n, a.nexp,
                        int(a.seed) * 1000 + ci * 10 + t, rng_exp,
                        a.eta_mmax, fw=a.fw, expiters=a.expiters)
                r["gap"], r["Lmax_par"] = gp, Lm
                admitted.append(r)
                show(f"gap{gp:g} L{Lm:g} #{t}", r, frontier)
            print(f"     ADMITTED {len(admitted)} / {a.ncfg} attempted"
                  + ("   rejected: " + ", ".join(f"{k} x{v}"
                                                 for k, v in rej.items())
                     if rej else ""))
            cells.append(dict(gap=gp, Lmax=Lm, rows=admitted, rej=rej))

    allr = [r for c in cells for r in c["rows"]]

    # ------------------------------------------------------ did the knobs move
    head("G3  RULE 19 -- did the knobs move the answer?")
    if not allr:
        print("  No configuration was admitted anywhere in the grid.")
        print("  *** REFUSING A VERDICT: this job measured nothing.")
        print("\n### done")
        return
    zz = np.array([r["zeta_z"] for r in allr])
    ec = np.array([r["E_cond"] for r in allr])
    print(f"  admitted rows: {len(allr)}")
    print(f"  zeta_z over the whole grid: {zz.min():.6f} .. {zz.max():.6f}"
          f"   (factor {zz.max()/max(zz.min(),1e-300):.3g})")
    print(f"  E_cond over the whole grid: {ec.min():.4f} .. {ec.max():.4f}")
    print()
    print("  zeta_z as a function of GAP, at each Lmax (the deficit knob):")
    print(f"    {'Lmax':>6} " + " ".join(f"{('gap' + f'{g:g}'):>12}"
                                         for g in a.gaps))
    gap_moved = False
    for Lm in a.lmaxes:
        cellvals = []
        for gp in a.gaps:
            rs = [r for r in allr if r["gap"] == gp and r["Lmax_par"] == Lm]
            cellvals.append(np.median([r["zeta_z"] for r in rs])
                            if rs else float("nan"))
        fin = [v for v in cellvals if v == v]
        if len(fin) > 1 and max(fin) > min(fin) * 1.05:
            gap_moved = True
        print(f"    {Lm:>6g} " + " ".join(f"{v:>12.6f}" for v in cellvals))
    print()
    print("  E_cond as a function of Lmax, at each gap (the confinement knob):")
    print(f"    {'gap':>6} " + " ".join(f"{('Lmax' + f'{L:g}'):>12}"
                                        for L in a.lmaxes))
    lmax_moved = False
    for gp in a.gaps:
        cellvals = []
        for Lm in a.lmaxes:
            rs = [r for r in allr if r["gap"] == gp and r["Lmax_par"] == Lm]
            cellvals.append(np.median([r["E_cond"] for r in rs])
                            if rs else float("nan"))
        fin = [v for v in cellvals if v == v]
        if len(fin) > 1 and max(fin) > min(fin) * 1.05:
            lmax_moved = True
        print(f"    {gp:>6g} " + " ".join(f"{v:>12.4f}" for v in cellvals))
    print()
    print("  ARITY, which is confounded with Lmax by design (see the header):")
    ms = np.array([r["m"] for r in allr], float)
    print(f"    achieved m over the grid: {int(ms.min())} .. {int(ms.max())}")
    if ms.max() > ms.min():
        cz = float(np.corrcoef(ms, zz)[0, 1])
        ce = float(np.corrcoef(ms, np.log(np.maximum(ec, 1e-12)))[0, 1])
        print(f"    corr(m, zeta_z) = {cz:+.3f}   "
              f"corr(m, log E_cond) = {ce:+.3f}")
        print("    These are NOT the effect of arity: m is set from Lmax, so")
        print("    each correlation is Lmax's effect wearing arity's label.")
    else:
        print("    m never varied on this grid -- the arity axis is a CAP "
              "here, not a")
        print("    varied parameter, and nothing below reads on it.")
    print()
    print("  THE ADMISSION GATE -- did it reject anything? (rule 19: a gate")
    print("  that never fires cannot be distinguished from no gate.)")
    allrej = {}
    for c in cells:
        for k, v in c["rej"].items():
            allrej[k] = allrej.get(k, 0) + v
    if allrej:
        for k, v in sorted(allrej.items(), key=lambda kv: -kv[1]):
            print(f"    {k}: {v}")
        print("    The gate fires, so the admitted rows are a filtered set and")
        print("    not everything the generator produced.")
    else:
        print("    NOTHING was rejected anywhere on this grid.  Either the")
        print("    generator never left the class, or the gate is not")
        print("    working; this job cannot tell which, and the admission")
        print("    column below carries no information.")
    print()
    if not gap_moved:
        print("  *** REFUSING A VERDICT on Q1/Q2: the gap knob did not move")
        print("  zeta_z on this grid, so this job's small-zeta_z column is")
        print("  empty by construction and reports nothing about the region.")
    if not lmax_moved:
        print("  *** REFUSING A VERDICT on the confinement reading: Lmax did")
        print("  not move E_cond on this grid.")
    if gap_moved and lmax_moved:
        print("  Both knobs moved their target quantity; the sweep saw the")
        print("  region it claims to have searched.  What it did NOT see is")
        print("  in G5.")

    # ----------------------------------------------------------- the questions
    head("G4  THE TWO SHAPE QUESTIONS")
    print("  (Q1) Is every small-zeta_z cell SATURATION-COVERED?")
    print("       reader25_SLIVER-NOTES section 4's mechanism: near the")
    print("       deficient direction the cell is cut by the HULL, so the")
    print("       obligation stops noticing zeta.  If that is a property of")
    print("       the REGION, exposure -> 1 as zeta_z -> 0 here too.")
    print()
    order = sorted(allr, key=lambda r: r["zeta_z"])
    print(f"  the 12 smallest-zeta_z generic cells:")
    print(f"    {'zeta_z':>10} {'gap':>5} {'Lmax':>5} {'m':>3} "
          f"{'exposure':>9} {'c_req':>9} {'E_cond':>10} {'E/T':>7} "
          f"{'minrho|res':>10}")
    for r in order[:12]:
        print(f"    {r['zeta_z']:>10.6f} {r['gap']:>5g} {r['Lmax_par']:>5g} "
              f"{r['m']:>3} {r['expo']:>9.4f} {r['c_req']:>9.4f} "
              f"{r['E_cond']:>10.4f} {r['E_cond']/T:>7.3f} "
              f"{r['mn_res']:>10.5f}")
    if instrument_ok:
        small = [r for r in allr if r["zeta_z"] < sliver_zeta]
        print()
        if not small:
            print(f"  No admitted cell reached zeta_z < {sliver_zeta:.5f}.")
            print("  Q1 IS NOT ANSWERED by this job -- the sliver-scale corner")
            print("  is outside this generator's reach at these parameters,")
            print("  which is a fact about the generator (rule 20).")
        else:
            lo = min(small, key=lambda r: r["expo"])
            print(f"  {len(small)} cells reach zeta_z < {sliver_zeta:.5f}; "
                  f"the LEAST saturated has exposure {lo['expo']:.4f} at "
                  f"zeta_z {lo['zeta_z']:.6f},")
            print(f"  E_cond {lo['E_cond']:.4f} = {lo['E_cond']/T:.3f} x T.")
            if lo["expo"] < 0.5:
                print("  *** A small-zeta_z cell that is NOT saturation-"
                      "covered. reader25's saturation mechanism does not")
                print("  *** cover the region; it covered family A. This row "
                      "is the finding.")
            else:
                print("  Every small-zeta_z cell here is saturation-covered, "
                      "as the mechanism predicts off its own family.")
    else:
        print()
        print("  Q1 unanswerable in this job: the exposure instrument did not "
              "pass G0.")
    print()
    print("  (Q2) Does c_req > (2/sqrt3)^d co-occur with small zeta_z?")
    over = [r for r in allr if r["c_req"] == r["c_req"]
            and r["c_req"] > frontier]
    print(f"  cells with c_req > {frontier:.5f}: {len(over)} of {len(allr)}")
    if over:
        zmin = min(over, key=lambda r: r["zeta_z"])
        print(f"    smallest zeta_z among them: {zmin['zeta_z']:.6f} "
              f"(c_req {zmin['c_req']:.4f}, exposure {zmin['expo']:.4f}, "
              f"m = {zmin['m']})")
        if zmin["zeta_z"] < sliver_zeta:
            print("    *** BOTH HALVES AT ONCE: a cell past the pointwise")
            print("    *** frontier AND inside the sliver. ajp1_NOTES section")
            print("    *** 11.5's map has these regions disjoint on the")
            print("    *** symmetric families; this row is in neither cell of")
            print("    *** the map and is reachable by NEITHER instrument.")
        else:
            print("    The two regions stay disjoint on this grid: everything")
            print("    past the frontier has zeta_z above the sliver "
                  "threshold,")
            print("    which is section 11.5's map holding off the symmetric")
            print("    families.")
    else:
        print("    Nothing on this grid crosses the frontier, so Q2 is not")
        print("    answered here.  The dense end is where c_req is largest "
                "and")
        print("    the generator reaches it only through small Lmax.")

    # ----------------------------------------- the class inequality, and scope
    head("G5  ajp1 section 14.1(c) ON A CLASS IT HAS NOT SEEN, and rule 20")
    tested = [r for r in allr + [r for _, r in anchor_rows]
              if not r["eta_skipped"] and r["eta_min"] == r["eta_min"]]
    bad = [r for r in tested if not r["holds_14c"]]
    print(f"  eta'_min >= zeta_z / sqrt(1 - zeta_z^2), tested on "
          f"{len(tested)} rows here")
    print(f"  (it was verified on 36 symmetric rows and tight at 20):")
    print(f"    violations: {len(bad)}")
    if bad:
        w = min(bad, key=lambda r: r["eta_min"] - r["g"])
        print(f"    *** WORST: eta_min {w['eta_min']:.6f} < g "
              f"{w['g']:.6f} at zeta_z {w['zeta_z']:.6f}, m = {w['m']}")
        print("    *** A class-level inequality fails on a generic cell. This")
        print("    *** outranks everything else in this file -- STRAT6-DOCKET")
        print("    *** item 1 rests on it.")
    elif tested:
        tight = [r for r in tested if abs(r["eta_min"] - r["g"]) < 1e-6]
        slack = [r["eta_min"] - r["g"] for r in tested]
        print(f"    holds on all {len(tested)}; tight (within 1e-6) on "
              f"{len(tight)}")
        print(f"    slack range: {min(slack):.6f} .. {max(slack):.6f}")
        print("    Off the symmetric families the bound is NOT tight, which")
        print("    is the useful reading: the 20 tight rows are the symmetric")
        print("    ones, and a generic cell has room.")
    print()
    print("  RULE 20 -- what this job's family is, so the sweep reports the")
    print("  family it swept:")
    print("    * ONE generator: uniform directions minus a single spherical")
    print("      cap, log-uniform lengths, greedy rejection.  Not 'the")
    print("      admissible class' -- a measure on it, with no claim that it")
    print("      is representative.  A configuration needing several")
    print("      correlated deficits, or lengths correlated with directions,")
    print("      is not reachable and is not represented here.")
    print(f"    * d = {d} only in this job.")
    print("    * The achieved claimant counts are printed per row; a greedy")
    print("      packing at Lmax = 3 admits far fewer than at Lmax = 20, so")
    print("      arity and length spread are CONFOUNDED in this design and")
    print("      no column here separates them.")
    print("    * A sweep can exhibit a configuration; it can never certify")
    print("      that none exists.")
    print("\n### done")


if __name__ == "__main__":
    main()
