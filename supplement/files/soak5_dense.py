#!/usr/bin/env python3
r"""THE DENSE-SIDE GENERATOR -- the only construction that can make the
coordinator's prediction (i) falsifiable.

Agent soak5, 2026-08-08.  Registered at
chain/registry.d/s5-next-battery--soak5.md BEFORE first write (rule 12).
Namespace chain/soak5_*.  Run by the soak fleet at nice 19 (rule 18).

WHY.  Prediction (i), verbatim from COORDINATOR-HANDOFF-2026-08-08.md section C:

  "(i) the s3 generic sweep finds NO co-occurrence of c_req > frontier with
   small zeta_z (the dichotomy survives off-construction) -- 70%"

s3read1_S3-READ.md section 2 scored it VACUOUS rather than a hit: not one of
4712 generic cells crossed the frontier at all, every job printed
`cells with c_req > 2.05280: 0 of 291`, and the engine issued its own refusal.
The predicted outcome was literally true and could not have been false, which
is rule 19 exactly.  Re-running the same generator would "confirm" it again.

What is missing is not seeds.  It is a generator that can REACH the dense side.

THE TARGET REGION, STATED QUANTITATIVELY BEFORE THE RUN, so a miss is diagnosed
rather than merely reported.  c_req = (T - int_{caps} F^d) / m_res with F >= 1
on the caps, so

    c_req  <=  1 + (T - 1) / m_res,

and therefore crossing the frontier REQUIRES

    m_res  <  (T - 1) / ((2/sqrt3)^d - 1)   =   0.831 (d=5)
                                                0.757 (d=6)
                                                0.615 (d=8).

That is a necessary condition on ONE column, and it says what the deficit is:
CAP COVERAGE.  The s3 corner sweep's densest row at d = 8 -- the full D8 shell,
which is the record's own dense end -- has m_res = 0.8575, so it is not close,
and no amount of deleting from it will help (deletion RAISES m_res: the corner
sweep runs 0.8575 -> 0.8865 as k goes 0 -> 22).  The needed m_res is printed
beside the attained m_res on every row.

THE FOUR FAMILIES, and what each is for.

  (1) MAXIMAL KISSING CONFIGURATIONS.  soak4_dshape's corner starts from the
      D_d minimal shell -- 40 / 60 / 112 points at d = 5 / 6 / 8 -- but D_d is
      maximal only at d = 5.  The record's dense end at d >= 6 is NOT the
      densest configuration available: E6 has 72 roots against D6's 60, E7 has
      126, and E8 has 240 against D8's 112.  Every above-frontier
      configuration this campaign knows (ajp1_NOTES section 12.4: the D5 shell
      at c_req 2.1452 and reader25's k = 8 at 2.0534) is a norm-2 kissing
      configuration or a small deletion from one, so more than doubling the
      claimant count at d = 8 is the first thing to try and it has never been
      tried.

  (2) SHELL + INTERSTITIALS.  Extra claimants packed greedily into the holes
      of the shell at L in [2, L_int] with L_int small.  This is the axis the
      record has never swept.  The corner mixes lengths through exactly ONE
      claimant at L = 6, and a long claimant is the wrong instrument here: it
      widens its own cap but inflates int F^d, which is how family B's c_req
      reached -2.89 (reader25_SLIVER-NOTES section 3).  Interstitials buy cap
      coverage at near-minimal length instead, which is the direction m_res
      needs.

  (3) SMALL DELETIONS from (1) and (2), k fine near 0 -- the interpolation
      between the two known above-frontier members.  Included knowing it
      raises m_res, because the k = 8 member is ON this path and the path's
      shape is the thing being measured.

  (4) JITTERED SHELLS -- random perturbation of (1) subject to separation >= 2,
      which is s3read1's own proposal ("shell-like packings with random
      perturbation, no length spread") and the only family here that is not a
      named symmetric object.

ADMISSIBILITY IS A GATE IN THE GENERATOR, not a column read afterwards (the
section F trap: agreeing answers do not certify agreeing inputs).  Every
candidate passes soak4_generic.gates -- packing, m >= d+1, 0 in conv{yhat},
zeta_z > 0 -- before any column is computed, and the attempted/admitted counts
are printed per family.  A family that admits nothing is a fact about the class
boundary and is printed as one.

RULE 19, AND THE REFUSAL THIS FILE MOST EXPECTS TO ISSUE.  If no family crosses
the frontier, the file prints REACH-FAILURE in those words and says that this
is a result about the GENERATOR and not about the class.  Both knobs -- the
deletion count k and the interstitial length L_int -- print how far they moved
c_req and m_res, and a knob that moved neither voids the verdict it was meant
to support.

RULE 7's threshold-free ruler, two configurations with c_req on record from
other agents and other code paths:
    D5 minimal shell + claimant : c_req 2.1452 (ajp1_NOTES sections 10.2/12.4)
                                        2.1441 (soak4_corner_d5_s5701.txt)
                                  m_res 0.486  (reader25_OPENCLASS-NOTES 6.2)
    shell_minus(5, 8)           : c_req 2.0534 (ajp1)  2.0523 (soak4)
                                  m_res 0.589  (reader25_OPENCLASS-NOTES 6.2)
Both are run as anchor rows through this file's code path.  No threshold.

And an INSTRUMENT row for the root systems themselves: a wrong root system
would look exactly like a dense configuration, so E6/E7/E8 are checked against
their known counts (72 / 126 / 240), all norms against 2, and minimum
separation against 2, and the check is printed.

RULE 20.  Four constructions are four constructions.  Every membership and
emptiness sentence below is phrased "of the families built so far"; a generator
biased toward a region can exhibit a member of it and can never establish that
the region is empty.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, "<work>")

import ajp1_confine_d5 as CF                                      # read-only
import eth24_frung as fr                                          # read-only
import reader25_openclass_derisk as OC                            # read-only
import reader25_sliver as SL                                      # read-only
import reader25_sliver2 as RS                                     # read-only
import soak4_generic as G                                         # read-only
import soak_r3_burial as BUR                                      # read-only

BAR = "=" * 78
STREAM_CFG, STREAM_EXP = 0x5DE1, 0x5DE2


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# --------------------------------------------------------------------------
# the root systems -- nothing on disk builds these
# --------------------------------------------------------------------------

def e8_roots():
    """The 240 E8 roots at norm^2 = 2, rescaled to norm 2 (min separation 2).

    Two orbits: the 112 vectors (+-1, +-1, 0^6) and the 128 half-integer
    vectors (+-1/2)^8 with an EVEN number of minus signs.
    """
    rows = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (1.0, -1.0):
                for sj in (1.0, -1.0):
                    v = np.zeros(8)
                    v[i], v[j] = si, sj
                    rows.append(v)
    for mask in range(256):
        s = np.array([-1.0 if (mask >> b) & 1 else 1.0 for b in range(8)])
        if int(np.sum(s < 0)) % 2 == 0:
            rows.append(0.5 * s)
    R = np.array(rows)
    return math.sqrt(2.0) * R                     # norm^2 2 -> norm 2


def _subsystem(R, gens):
    """The roots of R orthogonal to every generator, in coordinates of their
    own span.  Used to cut E7 and E6 out of E8."""
    keep = R[np.all(np.abs(R @ np.array(gens).T) < 1e-9, axis=1)]
    if len(keep) == 0:
        return keep
    U, s, _ = np.linalg.svd(keep.T, full_matrices=False)
    B = U[:, s > 1e-9]
    return keep @ B


def er_roots(d):
    """The densest norm-2 kissing configuration this file knows at dimension d.

    d = 6, 7, 8 -> E6 (72), E7 (126), E8 (240); anything else -> D_d, which is
    what the record already uses.  Returns (Y, name).
    """
    if d == 8:
        return e8_roots(), "E8 (240)"
    R = e8_roots()
    if d == 7:
        sub = _subsystem(R, [R[0]])
        if sub.shape == (126, 7):
            return sub, "E7 (126)"
    if d == 6:
        # E6 = E8 cut by an A2, i.e. by two roots at 60 degrees (inner
        # product 2 at norm 2), NOT by two orthogonal ones -- those give D6.
        r0 = R[0]
        for r1 in R[1:]:
            if abs(float(r0 @ r1) - 2.0) < 1e-9:
                sub = _subsystem(R, [r0, r1])
                if sub.shape == (72, 6):
                    return sub, "E6 (72)"
    return G.dn_shell(d), f"D{d} ({len(G.dn_shell(d))})"


def check_roots(Y, name, want):
    """The instrument row: a wrong root system looks exactly like a dense
    configuration, so it is checked rather than assumed."""
    n = len(Y)
    nrm = np.linalg.norm(Y, axis=1)
    Dm = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
    np.fill_diagonal(Dm, np.inf)
    sep = float(Dm.min())
    ok = (n == want and abs(float(nrm.min()) - 2.0) < 1e-9
          and abs(float(nrm.max()) - 2.0) < 1e-9 and abs(sep - 2.0) < 1e-9)
    return dict(name=name, n=n, want=want, nmin=float(nrm.min()),
                nmax=float(nrm.max()), sep=sep, ok=ok)


# --------------------------------------------------------------------------
# the four families
# --------------------------------------------------------------------------

def add_interstitials(S, rng, Lint, ntry=40_000, cap=400):
    """Greedily pack extra claimants at L in [2, Lint] into the holes of S.

    The point of the family: cap coverage bought at NEAR-MINIMAL length.  A
    long claimant widens its own cap but inflates int F^d, which is how
    c_req goes negative; an interstitial does not.
    """
    d = S.shape[1]
    buf = np.empty((len(S) + cap, d))
    buf[:len(S)] = S
    n = len(S)
    # The separation test is vectorised over the accepted set.  Done as a
    # Python loop it dominates the run at d = 8 (240 shell points x 40000
    # trials), which is a cost, not a measurement.
    for _ in range(ntry):
        if n - len(S) >= cap:
            break
        v = rng.normal(size=d)
        v /= np.linalg.norm(v)
        L = 2.0 + (Lint - 2.0) * float(rng.random())
        p = L * v
        if float(np.min(np.linalg.norm(buf[:n] - p, axis=1))) >= 2.0:
            buf[n] = p
            n += 1
    return buf[:n].copy(), n - len(S)


def jitter(S, rng, eps, ntry=200):
    """Perturb every point of S by up to eps, keeping norm >= 2 and separation
    >= 2.  Returns (Y, moved) with `moved` the RMS displacement actually
    achieved -- rule 19: a jitter that moved nothing is not a perturbation."""
    d = S.shape[1]
    Y = S.copy()
    for _ in range(ntry):
        i = int(rng.integers(len(Y)))
        w = rng.normal(size=d)
        w *= eps * float(rng.random()) / np.linalg.norm(w)
        p = Y[i] + w
        if np.linalg.norm(p) < 2.0:
            p = 2.0 * p / np.linalg.norm(p)
        dd = np.linalg.norm(Y - p, axis=1)
        dd[i] = np.inf
        if float(dd.min()) >= 2.0:
            Y[i] = p
    return Y, float(np.sqrt(((Y - S) ** 2).sum(axis=1).mean()))


def delete_k(S, rng, k):
    if k <= 0:
        return S
    keep = np.sort(rng.permutation(len(S))[:max(len(S) - k, 1)])
    return S[keep]


# --------------------------------------------------------------------------
# the columns
# --------------------------------------------------------------------------

def exposure_rep(d, Y, nexp, rng, iters, erep):
    """Exposure with a REPLICATE standard error -- item 4 of the brief.  At
    erep = 1 there is no s.e. and the caller prints that in words."""
    per = max(nexp // max(erep, 1), 1000)
    ex, fb, br = [], [], []
    for _ in range(max(erep, 1)):
        f, e, b, _ = BUR.exposure(d, Y, per, rng, iters=iters)
        ex.append(e)
        fb.append(f)
        br.append(b)
    ex = np.array(ex, float)
    fin = ex[np.isfinite(ex)]
    se = (float(fin.std(ddof=1) / math.sqrt(len(fin))) if len(fin) >= 2
          else float("nan"))
    return (float(np.nanmean(fb)), float(np.nanmean(ex)), se,
            float(np.nanmax(br)))


def zeta_guarded(Y, d, zcap):
    """zeta = the inradius of conv{yhat_j}, EXACT -- when it is computable.

    reader25_sliver2.zeta_exact is a convex hull, and the facet count of a
    hull of m generic points in R^d is superexponential in d: measured here,
    240 points at d = 8 return, 300 do not (over 100 s and still running,
    against 0.9 s for the whole obligation measurement on the same
    configuration).  The dense-side families reach m = 300 to 540 by design,
    so this is a real boundary and not a tuning constant.

    Returns (zeta, skipped).  A skipped row prints nan and is EXCLUDED from
    the sliver-clause count rather than being silently counted as a
    non-member -- a missing coordinate is not a negative reading.
    """
    if len(Y) <= d or len(Y) > zcap:
        return float("nan"), len(Y) > zcap
    return RS.zeta_exact(Y), False


def row(Y, d, n, nexp, seed, rng_exp, fw, expiters, erep, zcap):
    L = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (L ** 2)[:, None]
    r = SL.measure(Y, n, seed=seed, fw=fw)
    fb, ex, ex_se, br = exposure_rep(d, Y, nexp, rng_exp, expiters, erep)
    zy, zskip = zeta_guarded(Y, d, zcap)
    out = dict(m=len(Y), Lmin=float(L.min()), Lmax=float(L.max()),
               zeta_z=CF.zeta_of(Z), zeta=zy, zeta_skipped=zskip,
               expo=ex, expo_se=ex_se, frac_binds=fb, bracket=br)
    out.update(r)
    return out


HDR = (f"  {'label':<26} {'m':>4} {'Lmax':>6} {'zeta':>8} {'m_res':>7} "
       f"{'need<':>7} {'c_req':>9} {'frontier':>9} {'>fr':>4} "
       f"{'E_cond':>9} {'3 s.e.':>8} {'E/T':>7} {'expo':>7} {'se':>7} "
       f"{'minrho':>8}")


def show(lab, r, frontier, need):
    over = "YES" if (r["c_req"] == r["c_req"] and r["c_req"] > frontier) \
        else "no"
    se = ("    n=1" if not (r["expo_se"] == r["expo_se"])
          else f"{r['expo_se']:7.4f}")
    zs = ("    skip" if r.get("zeta_skipped") else
          f"{r['zeta']:8.5f}" if r["zeta"] == r["zeta"] else "     nan")
    print(f"  {lab:<26} {r['m']:>4} {r['Lmax']:>6.2f} {zs:>8} "
          f"{r['m_res']:>7.4f} {need:>7.4f} {r['c_req']:>9.4f} "
          f"{frontier:>9.5f} {over:>4} {r['E_cond']:>9.4f} "
          f"{3*r['se_cond']:>8.4f} {r['E_cond']/r['T']:>7.4f} "
          f"{r['expo']:>7.4f} {se:>7} {r['mn_res']:>8.5f}")


# --------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=5)
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--ks", type=int, nargs="+", default=[0, 2, 4, 8, 12])
    ap.add_argument("--lints", type=float, nargs="+",
                    default=[2.0, 2.5, 3.0, 3.5, 4.0])
    ap.add_argument("--jitters", type=float, nargs="+", default=[0.05, 0.15])
    ap.add_argument("--ncfg", type=int, default=2)
    ap.add_argument("--n", type=int, default=200_000)
    ap.add_argument("--nexp", type=int, default=15_000)
    ap.add_argument("--erep", type=int, default=5)
    ap.add_argument("--fw", type=int, default=200)
    ap.add_argument("--expiters", type=int, default=400)
    ap.add_argument("--icap", type=int, default=200)
    ap.add_argument("--zcap", type=int, default=250,
                    help="claimant count above which the exact zeta (a convex "
                         "hull) is SKIPPED and printed as skipped: the facet "
                         "count is superexponential in d and 300 points at "
                         "d = 8 does not return")
    ap.add_argument("--jitter-k", type=int, default=8,
                    help="deletion count the jitter family works on; a "
                         "maximal kissing configuration is jammed and admits "
                         "no perturbation at all (measured, not assumed)")
    a = ap.parse_args()
    d = a.d
    T = fr.target(d)
    frontier = (2.0 / math.sqrt(3.0)) ** d
    need = (T - 1.0) / (frontier - 1.0)

    print("### generator: chain/soak5_dense.py  (agent soak5, battery s5_)")
    print(f"### invocation: python3 -u soak5_dense.py --d {d} --seed {a.seed} "
          f"--ncfg {a.ncfg} --n {a.n} --erep {a.erep}")
    print("### THE DENSE-SIDE GENERATOR -- s3read1_S3-READ.md section 6.5")
    print("### the only construction that can make prediction (i) falsifiable")
    print()
    print(f"### d = {d}   target 2/K(d) = {T:.7f}   "
          f"frontier (2/sqrt3)^d = {frontier:.5f}")
    print("###")
    print("### THE NECESSARY CONDITION, stated before the run (rule 19).")
    print("### c_req = (T - int_caps F^d)/m_res with F >= 1 on the caps, so")
    print("###     c_req <= 1 + (T-1)/m_res,")
    print("### and crossing the frontier REQUIRES")
    print(f"###     m_res < (T-1)/((2/sqrt3)^d - 1) = {need:.4f}.")
    print("### That is a necessary condition on ONE column and it names the")
    print("### deficit: CAP COVERAGE.  It is printed as `need<` beside the")
    print("### attained m_res on every row, so a miss is diagnosed and not")
    print("### merely reported.  For scale: the record's own dense end at")
    print("### d = 8 (the full D8 shell) has m_res = 0.8575, and DELETION")
    print("### RAISES m_res (the corner sweep runs 0.8575 -> 0.8865 as k goes")
    print("### 0 -> 22), so the deletion axis cannot get there.")
    print("###")
    print("### VARIED: the shell (maximal kissing configuration vs D_d), the")
    print("###         deletion count k = " + " ".join(str(k) for k in a.ks))
    print("###         the interstitial length L_int = "
          + " ".join(f"{x:g}" for x in a.lints))
    print("###         the jitter amplitude = "
          + " ".join(f"{x:g}" for x in a.jitters))
    print("### CAPPED: interstitials capped at "
          f"{a.icap} added claimants (the attained")
    print("###         count is a column); one greedy draw per configuration,")
    print("###         so which holes get filled is a draw and not a search;")
    print(f"###         n = {a.n} directions per row; n_exposure = {a.nexp} in")
    print(f"###         {a.erep} replicates; exposure is a certified UNDER-")
    print("###         estimate (binds = FW LOWER bound > 1) and its bracket")
    print("###         is printed; rho-hat is qforce1_hullq's hull column, a")
    print("###         LOWER bound, so every E_cond is conservative.")

    rng = np.random.default_rng([a.seed, STREAM_CFG])
    rng_exp = np.random.default_rng([a.seed, STREAM_EXP])

    # ----------------------------------------------------------- instrument
    head("K0  INSTRUMENT -- are the root systems the root systems?")
    print("  A wrong root system looks exactly like a dense configuration, so")
    print("  it is checked and the check is printed.  Counts, norms and the")
    print("  minimum separation, against their known values.")
    print()
    Sd, sname = er_roots(d)
    want = {5: 40, 6: 72, 7: 126, 8: 240}.get(d, len(Sd))
    chk = check_roots(Sd, sname, want)
    print(f"  {'system':<14} {'points':>7} {'expected':>9} {'min|y|':>8} "
          f"{'max|y|':>8} {'min sep':>8} {'ok?':>5}")
    print(f"  {chk['name']:<14} {chk['n']:>7} {chk['want']:>9} "
          f"{chk['nmin']:>8.5f} {chk['nmax']:>8.5f} {chk['sep']:>8.5f} "
          f"{str(chk['ok']):>5}")
    Dd = G.dn_shell(d)
    chkD = check_roots(Dd, f"D{d}", len(Dd))
    print(f"  {chkD['name']:<14} {chkD['n']:>7} {chkD['want']:>9} "
          f"{chkD['nmin']:>8.5f} {chkD['nmax']:>8.5f} {chkD['sep']:>8.5f} "
          f"{str(chkD['ok']):>5}   <- the record's dense end")
    if not chk["ok"]:
        print()
        print("  *** REFUSING A VERDICT on every family built on this shell:")
        print("  *** the root system did not verify, so a dense-looking row")
        print("  *** below would be evidence about the constructor.")
        print("\n### done")
        return
    gain = len(Sd) / max(len(Dd), 1)
    print()
    print(f"  claimant count against the record's dense end: {len(Sd)} vs "
          f"{len(Dd)}  (x{gain:.2f})")
    if gain <= 1.0:
        print("  At this d the record's shell IS the maximal one, so family 1")
        print("  adds nothing here and says so rather than reporting D_d twice.")

    # ------------------------------------------------------------- anchors
    head("K1  ANCHOR ROWS (rule 7) -- c_req on record from two other agents")
    print("  D5 shell + claimant : c_req 2.1452 (ajp1_NOTES 10.2/12.4)")
    print("                        2.1441 (soak4_corner_d5_s5701.txt)")
    print("                        m_res 0.486 (reader25_OPENCLASS-NOTES 6.2)")
    print("  shell_minus(5, 8)   : c_req 2.0534 (ajp1)  2.0523 (soak4)")
    print("                        m_res 0.589 (reader25_OPENCLASS-NOTES 6.2)")
    print("  Threshold-free: the numbers either reproduce or they do not.")
    print("  These are the two configurations ajp1_NOTES section 12.4 names as")
    print("  the ONLY known members of the above-frontier region -- of the")
    print("  families built so far -- so they are also the target's only map.")
    print()
    print(HDR)
    T5 = fr.target(5)
    fr5 = (2.0 / math.sqrt(3.0)) ** 5
    need5 = (T5 - 1.0) / (fr5 - 1.0)
    for lab, Ya in [("ANCHOR D5 shell k=0", OC.shell_minus(5, 0, 6.0, seed=7)),
                    ("ANCHOR shell_minus(5,8)",
                     OC.shell_minus(5, 8, 6.0, seed=7))]:
        ok, why, _ = G.gates(Ya)
        if not ok:
            print(f"  {lab:<26}  NOT ADMISSIBLE ({why})")
            continue
        show(lab, row(Ya, 5, a.n, a.nexp, a.seed + 7, rng_exp, a.fw,
                      a.expiters, a.erep, a.zcap), fr5, need5)

    # -------------------------------------------------------------- the sweep
    head("K2  THE FOUR DENSE-SIDE FAMILIES")
    print("  Admissibility is a GATE, applied before any column is computed")
    print("  (the section F trap).  ATTEMPTED / ADMITTED is printed per")
    print("  family; a family that admits nothing is a fact about the class")
    print("  boundary and not a gap in the table.")
    rows = []
    tally = {}

    def emit(fam, lab, Y, extra=None):
        tally.setdefault(fam, [0, 0])
        tally[fam][0] += 1
        ok, why, _ = G.gates(Y)
        if not ok:
            print(f"  {lab:<26}  NOT ADMISSIBLE ({why})")
            return
        tally[fam][1] += 1
        r = row(Y, d, a.n, a.nexp, a.seed * 100 + len(rows), rng_exp,
                a.fw, a.expiters, a.erep, a.zcap)
        r["fam"] = fam
        r.update(extra or {})
        rows.append(r)
        show(lab, r, frontier, need)

    print(f"\n  -- family 1+3: {sname} with k deleted, plus one claimant at "
          f"L = 6")
    print(HDR)
    for k in a.ks:
        Y = delete_k(Sd, np.random.default_rng([a.seed, 1, k]), k)
        emit("shell", f"{sname.split()[0]} k={k}", Y, dict(k=k, Lint=2.0))

    print(f"\n  -- family 2: {sname} + interstitials at L in [2, L_int]")
    print(HDR)
    for Li in a.lints:
        for t in range(a.ncfg):
            Y, added = add_interstitials(
                Sd, np.random.default_rng([a.seed, 2, int(Li * 100), t]),
                Li, cap=a.icap)
            emit("interstitial", f"+int L{Li:g} #{t} (+{added})", Y,
                 dict(k=0, Lint=Li, added=added))

    print(f"\n  -- family 4: {sname} jittered, at two deletion counts")
    print("     A maximal kissing configuration is JAMMED -- every point is at")
    print("     distance exactly 2 from a neighbour -- so no perturbation of it")
    print("     is admissible and a jitter applied to it moves nothing.  The")
    print("     k = 0 rows are kept as the witness of that (their RMS column")
    print("     reads 0.0000, which is the measurement, not a bug); the family")
    print("     is exercised on a k-deleted shell, where there is room.")
    print(HDR)
    for ej in a.jitters:
        for kj in (0, a.jitter_k):
            for t in range(a.ncfg if kj else 1):
                base = delete_k(Sd, np.random.default_rng([a.seed, 40, kj]),
                                kj)
                Y, mv = jitter(base, np.random.default_rng(
                    [a.seed, 4, int(ej * 1000), kj, t]), ej)
                emit("jitter", f"jit {ej:g} k{kj} #{t} (rms {mv:.4f})", Y,
                     dict(k=kj, Lint=2.0, moved=mv, jk=kj))

    print()
    print(f"  {'family':<16} {'attempted':>10} {'admitted':>9}")
    for f, (at, ad) in tally.items():
        print(f"  {f:<16} {at:>10} {ad:>9}")

    if not rows:
        head("K3  RULE 19")
        print("  Nothing was admitted.  *** REFUSING A VERDICT: this job")
        print("  measured nothing, and that is a fact about the generator.")
        print("\n### done")
        return

    # ------------------------------------------------------- did it reach?
    head("K3  DID THE GENERATOR REACH THE DENSE SIDE?")
    cr = np.array([r["c_req"] for r in rows])
    mr = np.array([r["m_res"] for r in rows])
    over = [r for r in rows if r["c_req"] == r["c_req"]
            and r["c_req"] > frontier]
    best = max(rows, key=lambda r: (r["c_req"] if r["c_req"] == r["c_req"]
                                    else -np.inf))
    print(f"  rows: {len(rows)}")
    print(f"  c_req over the families: {np.nanmin(cr):.4f} .. "
          f"{np.nanmax(cr):.4f}    frontier {frontier:.5f}")
    print(f"  m_res over the families: {np.nanmin(mr):.4f} .. "
          f"{np.nanmax(mr):.4f}    needed < {need:.4f}")
    print(f"  rows past the frontier: {len(over)} of {len(rows)}")
    print()
    print(f"  best row: {best.get('fam', '?')}, c_req {best['c_req']:.4f}, "
          f"m_res {best['m_res']:.4f}, m = {best['m']}")
    print(f"    short of the frontier by {frontier - best['c_req']:+.4f}; "
          f"m_res short of the necessary condition by "
          f"{best['m_res'] - need:+.4f}")
    nreach = int(np.sum(mr < need))
    print(f"  rows meeting the NECESSARY condition m_res < {need:.4f}: "
          f"{nreach} of {len(rows)}")
    print()
    if not over:
        print("  *** REACH-FAILURE.  No family built here crosses the")
        print("  *** frontier, so this job does NOT score prediction (i) and")
        print("  *** records no confirmation of it.  This is a result about")
        print("  *** THE GENERATOR, not about the class: the constructions")
        print("  *** above are four constructions, and a sweep can only report")
        print("  *** members of the family it sweeps (rule 20).")
        if nreach == 0:
            print("  *** The diagnosis is on ONE column: no row met the")
            print("  *** necessary condition on m_res, so the frontier was")
            print("  *** never within reach and no c_req column here could")
            print("  *** have crossed it whatever else varied.  Cap coverage")
            print("  *** is the binding deficit and it is the quantity a")
            print("  *** further dense-side generator must attack.")
        else:
            print("  *** Rows DID meet the necessary condition on m_res")
            print("  *** without crossing, so the deficit is not coverage")
            print("  *** alone: int_caps F^d is eating the budget, which is")
            print("  *** the mechanism that put family B at c_req = -2.89.")
    else:
        withz = [r for r in over if r["zeta"] == r["zeta"]]
        if not withz:
            print("  *** The frontier is crossed, but every crossing row had")
            print("  *** its exact zeta SKIPPED (hull infeasible at this m and")
            print("  *** d), so the co-occurrence question is NOT answered:")
            print("  *** a missing coordinate is not a large one.  Re-run the")
            print("  *** crossing rows with a raised --zcap.")
            zmin = None
        else:
            zmin = min(withz, key=lambda r: r["zeta"])
        print(f"  *** THE FRONTIER IS REACHED: {len(over)} rows past it, "
              f"best c_req {best['c_req']:.4f}.")
        if zmin is None:
            print("\n### done")
            return
        print(f"  *** smallest zeta among them: {zmin['zeta']:.6f} "
              f"(c_req {zmin['c_req']:.4f})")
        thr = (2.0 / math.sqrt(3.0) - 1.0) / 2.0
        if (zmin["zeta"] < thr and zmin["m_res"] > 0
                and zmin["c_req"] > 0):
            print("  *** AND IT CO-OCCURS WITH SMALL zeta ON ALL THREE SLIVER")
            print("  *** CLAUSES.  Prediction (i) FAILS on this generator, and")
            print("  *** ajp1_NOTES section 11.5's map has these two regions")
            print("  *** disjoint.")
        else:
            print("  *** Prediction (i) is now SCORABLE and survives here: "
                  "crossing")
            print("  *** co-occurs with zeta above the sliver threshold "
                  f"({thr:.5f}).")
            print("  *** That is a test that could have failed, which is what")
            print("  *** the s3 battery could not supply.")

    # ---------------------------------------------------- did the knobs move?
    head("K4  RULE 19 -- did the knobs move c_req and m_res?")
    for knob, key in (("deletion count k", "k"),
                      ("interstitial L_int", "Lint")):
        vals = sorted(set(r[key] for r in rows if key in r))
        print(f"\n  {knob}: {' '.join(f'{v:g}' for v in vals)}")
        print(f"    {'value':>8} {'rows':>5} {'med m_res':>10} "
              f"{'med c_req':>10} {'med m':>7}")
        seen = []
        for v in vals:
            rs = [r for r in rows if r.get(key) == v]
            if not rs:
                continue
            mm = float(np.median([r["m_res"] for r in rs]))
            cc = float(np.median([r["c_req"] for r in rs]))
            seen.append((mm, cc))
            print(f"    {v:>8g} {len(rs):>5} {mm:>10.4f} {cc:>10.4f} "
                  f"{float(np.median([r['m'] for r in rs])):>7.1f}")
        if len(seen) < 2:
            print(f"    *** REFUSING A VERDICT on the {knob} reading: fewer")
            print("    *** than two values were admitted, so this knob is not")
            print("    *** a coordinate of this job.")
        else:
            dm = max(s[0] for s in seen) - min(s[0] for s in seen)
            dc = max(s[1] for s in seen) - min(s[1] for s in seen)
            print(f"    moved m_res by {dm:.4f} and c_req by {dc:.4f}")
            if dm < 1e-6 and dc < 1e-6:
                print(f"    *** REFUSING A VERDICT on the {knob} reading: it")
                print("    *** moved neither column, so any conclusion drawn")
                print("    *** along it is a tautology in the format of a")
                print("    *** result.")

    jr = [r for r in rows if "moved" in r]
    if jr:
        mv = [r["moved"] for r in jr]
        j0 = [r["moved"] for r in jr if r.get("jk", 0) == 0]
        jk = [r["moved"] for r in jr if r.get("jk", 0) > 0]
        print(f"\n  jitter RMS displacement actually achieved: "
              f"{min(mv):.5f} .. {max(mv):.5f}")
        if j0:
            print(f"    at k = 0 (the jammed shell): {min(j0):.5f} .. "
                  f"{max(j0):.5f}")
            if max(j0) < 1e-9:
                print("    The maximal kissing configuration admits NO")
                print("    perturbation: every point is at distance exactly 2")
                print("    from a neighbour, so the shell is rigid.  That is a")
                print("    measurement about the configuration, and it is why")
                print("    the family is also run on a deleted shell.")
        if jk:
            print(f"    at k = {[r.get('jk') for r in jr if r.get('jk',0)>0][0]}"
                  f" (room to move): {min(jk):.5f} .. {max(jk):.5f}")
        if max(mv) < 1e-9:
            print("    *** REFUSING A VERDICT on the jitter family: the")
            print("    *** perturbation moved the configuration by zero at")
            print("    *** EVERY deletion count tried, so those rows are the")
            print("    *** unjittered shell reported several times and no")
            print("    *** conclusion about perturbed shells is available.")

    # ------------------------------------------------------------- the scope
    head("K5  WHAT WAS BUILT (rule 20)")
    print("  Four constructions, and they are four constructions:")
    print(f"    * the maximal kissing configuration {sname} and D{d}, with")
    print("      small deletions;")
    print("    * the same plus interstitials at near-minimal length;")
    print("    * the same jittered.")
    print("  Every membership sentence above is over THE FAMILIES BUILT SO")
    print("  FAR.  A generator biased toward a region can exhibit a member of")
    print("  it and can never establish that the region is empty; a")
    print("  reach-failure here is a statement about these four families and")
    print("  about nothing else.")
    print(f"    * d = {d} only in this job.")
    print("    * The interstitial family is ONE greedy draw per row, so which")
    print("      holes get filled is a draw, not a search over fillings.")
    print("    * The necessary condition on m_res is exact and one-sided:")
    print("      failing it PROVES the row cannot cross; meeting it proves")
    print("      nothing, since int_caps F^d can still eat the budget.")
    print("\n### done")


if __name__ == "__main__":
    main()
