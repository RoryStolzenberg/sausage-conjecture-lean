#!/usr/bin/env python3
r"""THE GENERIC SWEEP WITH THE BOX OPENED AND ARITY DECOUPLED.

Agent soak5, 2026-08-08.  Registered at
chain/registry.d/s5-next-battery--soak5.md BEFORE first write (rule 12).
Namespace chain/soak5_*.  Run by the soak fleet at nice 19 (rule 18).

A deliberate SUCCESSOR to soak4_generic.py, not a rule-7 duplicate: same
object, same columns, three changes, each of which the predecessor names as its
own limitation and s3read1_S3-READ.md then measured the cost of.

(1) L_max PAST ITS CAP.  Every one of the sixteen filtered Q1 winners in the
    s3 battery sat at L_max = 20, THE GRID'S EDGE (read section 1.4).  A
    least-covered member found at the boundary of the searched box is a
    statement about the box.  Here L_max runs to 120, and BOTH the cap and the
    ATTAINED maximum length are printed per row, because a cap that is never
    reached and a cap that binds every row look identical in a table that
    prints only the cap.

(2) ARITY AS AN INDEPENDENT AXIS.  soak4_generic's own header says it: "the
    arity target is TIED TO Lmax ... so arity and length spread are CONFOUNDED
    by design here and no column separates them."  Here --mtargets is a third
    grid coordinate swept against gap and L_max.  Greedy rejection does not
    honour a target, so the ACHIEVED count is printed per row and the achieved
    range WITHIN each L_max column is printed in the summary -- that range is
    the evidence the two axes actually separated, and if it is empty the file
    says the decoupling failed rather than claiming it succeeded.

(3) AN EXPOSURE STANDARD ERROR, PER ROW.  The s3 battery's exposure column
    carries no standard error anywhere, and the read measured its seed-scatter
    at the SAME configuration at s.d. 0.046 -- against a Q1 verdict threshold
    of 0.5.  A +-0.05-class quantity was being published to four decimals.
    Here soak_r3_burial.exposure is called in --erep independent replicates on
    decorrelated substreams and the row carries mean +- s.e.  At --erep 1 the
    column prints "s.e. not estimable at n=1" instead of a bare number
    (rule 19: a probe that cannot report its own spread has not reported).

Two further repairs of defects the read demonstrated, both inside this file,
neither an edit to soak4_* (rule 3 -- soak4_generic is imported read-only):

  * THE Q1 CHOOSER APPLIES ALL THREE SLIVER CLAUSES.  soak4_generic's chooser
    is min-over-exposure restricted to zeta_z alone; reader25's trap 3 says
    zeta is necessary and not sufficient (family B reaches zeta = 0.0064 with
    c_req < 0, so its residue carries no obligation and it is NOT a member).
    Six of sixteen published headline rows carried c_req <= 0 and were
    withdrawn on re-derivation.  This is rule 11 exactly -- the fix is not to
    the chooser but to what is allowed to reach it -- so the gate is applied
    HERE, in the engine, and the admitted count is printed beside the chosen
    row.
  * THE EXPOSURE BRACKET IS PRINTED ON EVERY SWEEP ROW.  Exposure counts a
    direction as binding only when the Frank-Wolfe LOWER bound exceeds 1
    (soak_r3_burial: `binds = lo > 1.0`), so the column is a certified
    UNDER-estimate -- and the claim it supports is "exposure is LOW", so the
    bias runs in FAVOUR of the finding.  soak4_generic computes the bracket
    and prints it only for the two G0 falsification rows, so the size of the
    under-read at the winning row was unmeasured.  It is a column here.

RULE 7's ruler is UNCHANGED, deliberately.  The same three anchor rows
(reader25_SLIVER-NOTES sections 2-3: family A at delta = 10 and 2 degrees, and
the dense D5 shell) are measured in the same run through this code path.  The
s3 battery reproduced them to inside the scatter across eight seeds, so a
successor that moved would be visible immediately and without a threshold.
Every row also re-tests ajp1 section 14.1(c) on a class that lemma has not
seen.

RULE 20.  One generator: uniform directions minus one spherical cap,
log-uniform lengths, greedy rejection.  Opening L_max and decoupling arity
enlarges the box; it does not make the sample representative of the admissible
class, and no sentence in the output should be read as if it did.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, "<work>")

import ajp1_confine_d5 as CF                                      # read-only
import ajp1_measure as am                                        # read-only
import eth24_frung as fr                                          # read-only
import reader25_sliver as SL                                      # read-only
import reader25_sliver2 as RS                                     # read-only
import soak4_generic as G                                         # read-only
import soak_r3_burial as BUR                                      # read-only

BAR = "=" * 78
STREAM_CFG, STREAM_EXP = 0x5C0F, 0x5E70


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# --------------------------------------------------------------------------
# the generator: soak4_generic.rand_config with arity as a free argument
# --------------------------------------------------------------------------

def rand_config(d, rng, m_target, Lmax, gap_deg, tries=200_000):
    """As soak4_generic.rand_config, with the try budget raised because a
    greedy packing at L_max = 120 fills its target far more slowly than at 20 --
    an unraised budget would have made arity look capped when it was only
    starved, which is the confound this file exists to remove."""
    axis = rng.normal(size=d)
    axis /= np.linalg.norm(axis)
    cosgap = math.cos(math.radians(gap_deg))
    buf = np.empty((m_target, d))
    n = 0
    for _ in range(tries):
        if n >= m_target:
            break
        v = rng.normal(size=d)
        v /= np.linalg.norm(v)
        if float(v @ axis) > cosgap:
            continue
        L = 2.0 * (Lmax / 2.0) ** float(rng.random())
        p = L * v
        if n == 0 or float(np.min(np.linalg.norm(buf[:n] - p, axis=1))) >= 2.0:
            buf[n] = p
            n += 1
    return buf[:n].copy(), axis


def exposure_rep(d, Y, nexp, rng, iters, erep):
    """Exposure with a REPLICATE standard error (item 4 of the brief).

    erep independent replicates of nexp/erep directions each -- the same total
    cost as one call, so the s.e. is free and its absence was a choice.  At
    erep = 1 there is no s.e. and the caller must print that in words.
    """
    per = max(nexp // max(erep, 1), 1000)
    ex, fb, br = [], [], []
    for _ in range(max(erep, 1)):
        f, e, b, _ = BUR.exposure(d, Y, per, rng, iters=iters)
        ex.append(e)
        fb.append(f)
        br.append(b)
    ex = np.array(ex, float)
    fin = ex[np.isfinite(ex)]
    if len(fin) < 2:
        se = float("nan")
    else:
        se = float(fin.std(ddof=1) / math.sqrt(len(fin)))
    return (float(np.nanmean(fb)), float(np.nanmean(ex)), se,
            float(np.nanmax(br)), len(fin))


def row(Y, d, n, nexp, seed, rng_exp, eta_mmax, fw, expiters, erep):
    """soak4_generic's column set, plus the exposure s.e. and the bracket."""
    L = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (L ** 2)[:, None]
    r = SL.measure(Y, n, seed=seed, fw=fw)
    fb, ex, ex_se, br, nrep = exposure_rep(d, Y, nexp, rng_exp, expiters, erep)
    em, nonspan, skipped = G.eta_min(Y, eta_mmax)
    zz = CF.zeta_of(Z)
    zy = RS.zeta_exact(Y) if len(Y) > d else float("nan")
    g = zz / math.sqrt(1.0 - zz * zz) if 0.0 < zz < 1.0 else float("nan")
    Phi = am.inradius_cap(Z)
    out = dict(m=len(Y), Lmin=float(L.min()), Lmax=float(L.max()),
               zeta_z=zz, zeta=zy, g=g, eta_min=em, eta_skipped=skipped,
               nonspan=nonspan, expo=ex, expo_se=ex_se, nrep=nrep,
               frac_binds=fb, bracket=br,
               Phimax=float(np.degrees(np.maximum(Phi, 0.0)).max()))
    out.update(r)
    out["holds_14c"] = (not (em == em)) or (em >= g - 1e-9)
    return out


HDR = (f"  {'label':<24} {'m':>3} {'Lmax_at':>7} {'zeta_z':>9} "
       f"{'zeta':>8} {'eta_min':>8} {'14c':>4} {'m_res':>7} {'c_req':>9} "
       f"{'>fr':>4} {'E_cond':>9} {'3 s.e.':>8} {'E/T':>7} "
       f"{'expo':>7} {'expo se':>8} {'bracket':>8} {'minrho':>8} {'SLIV':>5}")


def sliver(r, thr):
    """reader25's THREE clauses (SLIVER-NOTES trap 3), applied in the engine."""
    return (r["zeta"] == r["zeta"] and r["zeta"] < thr
            and r["m_res"] > 0.0
            and r["c_req"] == r["c_req"] and r["c_req"] > 0.0)


def show(lab, r, frontier, thr):
    over = "YES" if (r["c_req"] == r["c_req"] and r["c_req"] > frontier) \
        else "no"
    em = "  skip" if r["eta_skipped"] else f"{r['eta_min']:8.5f}"
    se = ("     n=1" if not (r["expo_se"] == r["expo_se"])
          else f"{r['expo_se']:8.4f}")
    print(f"  {lab:<24} {r['m']:>3} {r['Lmax']:>7.2f} "
          f"{r['zeta_z']:>9.6f} {r['zeta']:>8.5f} {em:>8} "
          f"{str(r['holds_14c']):>4} {r['m_res']:>7.4f} {r['c_req']:>9.4f} "
          f"{over:>4} {r['E_cond']:>9.4f} {3*r['se_cond']:>8.4f} "
          f"{r['E_cond']/r['T']:>7.4f} {r['expo']:>7.4f} {se:>8} "
          f"{r['bracket']:>8.1e} {r['mn_res']:>8.5f} "
          f"{str(sliver(r, thr)):>5}")


# --------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=5)
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--gaps", type=float, nargs="+",
                    default=[0.0, 45.0, 70.0, 86.0])
    ap.add_argument("--lmaxes", type=float, nargs="+",
                    default=[20.0, 50.0, 120.0])
    ap.add_argument("--mtargets", type=int, nargs="+", default=[3, 6, 12],
                    help="claimant-count targets as multiples of d, swept "
                         "INDEPENDENTLY of --lmaxes (the whole point)")
    ap.add_argument("--ncfg", type=int, default=3)
    ap.add_argument("--n", type=int, default=200_000)
    ap.add_argument("--nexp", type=int, default=15_000)
    ap.add_argument("--erep", type=int, default=5)
    ap.add_argument("--fw", type=int, default=200)
    ap.add_argument("--expiters", type=int, default=400)
    ap.add_argument("--eta-mmax", type=int, default=100)
    a = ap.parse_args()
    d = a.d
    T = fr.target(d)
    frontier = (2.0 / math.sqrt(3.0)) ** d
    thr = (2.0 / math.sqrt(3.0) - 1.0) / 2.0

    print("### generator: chain/soak5_generic2.py  (agent soak5, battery s5_)")
    print(f"### invocation: python3 -u soak5_generic2.py --d {d} "
          f"--seed {a.seed} --ncfg {a.ncfg} --n {a.n} --erep {a.erep}")
    print("### THE GENERIC SWEEP WITH THE BOX OPENED AND ARITY DECOUPLED")
    print("### successor to soak4_generic.py; s3read1_S3-READ.md section 6.4")
    print()
    print(f"### d = {d}   target 2/K(d) = {T:.7f}   "
          f"frontier (2/sqrt3)^d = {frontier:.5f}")
    print(f"### sliver threshold on zeta at L_min = 2: {thr:.5f}")
    print()
    print("### VARIED, three INDEPENDENT axes:")
    print("###   gap (coverage deficit, deg) = "
          + " ".join(f"{g:g}" for g in a.gaps))
    print("###   Lmax (length spread)        = "
          + " ".join(f"{L:g}" for L in a.lmaxes)
          + "   <-- the s3 grid capped at 20 and EVERY winner sat there")
    print("###   arity target (x d)          = "
          + " ".join(f"{m:g}" for m in a.mtargets)
          + "   <-- was TIED to Lmax in s3; freed here")
    print(f"###   {a.ncfg} configurations per cell, decorrelated substreams")
    print("### CAPPED, stated beside the varied (rule 19):")
    print(f"###   Lmax CAP is {max(a.lmaxes):g}; the ATTAINED max length is a")
    print("###   column (Lmax_at) on every row -- a cap that binds and a cap")
    print("###   that is never reached look identical if only the cap prints.")
    print("###   The arity target is a TARGET: greedy rejection does not")
    print("###   honour it, so the ACHIEVED m is the column and the achieved")
    print("###   range within each Lmax is printed in G3.")
    print(f"###   lengths log-uniform on [2, Lmax]; n = {a.n} directions;")
    print(f"###   n_exposure = {a.nexp} in {a.erep} replicates; FW iters "
          f"{a.fw}/{a.expiters}")
    print(f"###   eta' skipped above m = {a.eta_mmax}")
    print("###   rho-hat is qforce1_hullq's hull column, a LOWER bound, so")
    print("###   every E_cond is conservative; and EXPOSURE counts a")
    print("###   direction as binding only when the FW LOWER bound exceeds 1,")
    print("###   so the exposure column is a certified UNDER-estimate and its")
    print("###   bias runs IN FAVOUR of a low-exposure finding.  The bracket")
    print("###   is a column here, not only on the falsification rows.")

    # ---------------------------------------------------------------- rule 19
    head("H0  RULE 19 -- the exposure instrument must be able to fire")
    G0 = np.eye(d + 1)[:, :d] - np.ones((d + 1, d)) / (d + (d + 1) ** 0.5)
    G0 = G0 - G0.mean(axis=0)
    G0 = G0 / np.linalg.norm(G0, axis=1, keepdims=True)
    rng_exp = np.random.default_rng([a.seed, STREAM_EXP])
    fired = []
    print(f"  {'family':<24} {'frac binds':>11} {'exposure':>10} {'s.e.':>9} "
          f"{'bracket':>10} {'fires?':>8}")
    for Ls in (4.0, 8.0):
        Yf = Ls * G0
        fb, ex, se, br, nr = exposure_rep(d, Yf, a.nexp, rng_exp,
                                          a.expiters, a.erep)
        fired.append(ex > 0.5)
        ses = "      n=1" if not (se == se) else f"{se:9.4f}"
        print(f"  {'FALSIFY simplex L=' + f'{Ls:.1f}':<24} {fb:>11.4f} "
              f"{ex:>10.4f} {ses:>9} {br:>10.2e} "
              f"{'FIRES' if ex > 0.5 else '*** DID NOT FIRE':>8}")
    instrument_ok = all(fired)
    if not instrument_ok:
        print("\n  *** REFUSING A VERDICT on every exposure column below.")

    # ---------------------------------------------------------------- anchors
    head("H1  ANCHOR ROWS (rule 7) -- unchanged from soak4_generic, on purpose")
    print("  Recorded at d = 5 (reader25_SLIVER-NOTES sections 2-3, another")
    print("  agent, another generator): family A delta=10deg -> zeta 0.0722,")
    print("  m_res 0.691, c_req 1.989, E_cond 3.614;  delta=2deg -> zeta")
    print("  0.0145, E_cond 3.129;  dense D5 shell -> m_res 0.485, c_req")
    print("  2.145, E_cond 2.149.  The s3 battery reproduced all three across")
    print("  eight seeds; this file's job is to still reproduce them.")
    print("  At d = 6, 8 there is no external record: INTERNAL anchor only.")
    print()
    print(HDR)
    for lab, Y in [("A delta=10deg", G.family_A_gen(d, 10.0)),
                   ("A delta=2deg", G.family_A_gen(d, 2.0)),
                   (f"dense D{d} shell", G.dn_shell(d))]:
        ok, why, _ = G.gates(Y)
        if not ok:
            print(f"  {lab:<24}  NOT ADMISSIBLE ({why})")
            continue
        show(lab, row(Y, d, a.n, a.nexp, a.seed + 1, rng_exp, a.eta_mmax,
                      a.fw, a.expiters, a.erep), frontier, thr)

    # ------------------------------------------------------------- the sweep
    head("H2  THE SWEEP -- gap x Lmax x arity, three independent axes")
    cells, ci = [], 0
    for gp in a.gaps:
        for Lm in a.lmaxes:
            for mm in a.mtargets:
                ci += 1
                rng = np.random.default_rng([a.seed, STREAM_CFG, ci])
                print(f"\n  -- gap = {gp:g} deg   Lmax = {Lm:g}   "
                      f"m_target = {mm * d}  (= {mm} x d)")
                print(HDR)
                admitted, rej = [], {}
                for t in range(a.ncfg):
                    Y, _ = rand_config(d, rng, mm * d, Lm, gp)
                    if len(Y) == 0:
                        rej["empty"] = rej.get("empty", 0) + 1
                        continue
                    ok, why, _ = G.gates(Y)
                    if not ok:
                        key = why.split(" (")[0]
                        rej[key] = rej.get(key, 0) + 1
                        continue
                    r = row(Y, d, a.n, a.nexp,
                            int(a.seed) * 1000 + ci * 10 + t, rng_exp,
                            a.eta_mmax, a.fw, a.expiters, a.erep)
                    r["gap"], r["Lcap"], r["mtar"] = gp, Lm, mm * d
                    admitted.append(r)
                    show(f"g{gp:g} L{Lm:g} m{mm*d} #{t}", r, frontier, thr)
                print(f"     ADMITTED {len(admitted)} / {a.ncfg}"
                      + ("   rejected: " + ", ".join(f"{k} x{v}"
                                                    for k, v in rej.items())
                         if rej else ""))
                cells.append(dict(gap=gp, Lcap=Lm, mtar=mm * d,
                                  rows=admitted, rej=rej))

    allr = [r for c in cells for r in c["rows"]]
    if not allr:
        head("H3  RULE 19")
        print("  No configuration was admitted anywhere on this grid.")
        print("  *** REFUSING A VERDICT: this job measured nothing.")
        print("\n### done")
        return

    # ------------------------------------------------- did the axes separate?
    head("H3  RULE 19 -- did the three axes move, and did they SEPARATE?")
    zz = np.array([r["zeta_z"] for r in allr])
    ec = np.array([r["E_cond"] for r in allr])
    ms = np.array([r["m"] for r in allr], float)
    la = np.array([r["Lmax"] for r in allr])
    print(f"  admitted rows: {len(allr)}")
    print(f"  zeta_z: {zz.min():.6f} .. {zz.max():.6f}")
    print(f"  E_cond: {ec.min():.4f} .. {ec.max():.4f}")
    print()
    print("  THE CAP QUESTION, which is why this file exists.  s3's winners")
    print("  all sat at Lmax = 20, the edge of its grid.  Here:")
    print(f"    {'Lmax cap':>9} {'rows':>5} {'attained max L':>15} "
          f"{'achieved m':>16} {'mean expo':>10}")
    for Lm in a.lmaxes:
        rs = [r for r in allr if r["Lcap"] == Lm]
        if not rs:
            print(f"    {Lm:>9g} {0:>5}   (nothing admitted)")
            continue
        lm = [r["Lmax"] for r in rs]
        mr = [r["m"] for r in rs]
        print(f"    {Lm:>9g} {len(rs):>5} {min(lm):>7.2f}..{max(lm):>6.2f} "
              f"{min(mr):>7d}..{max(mr):>6d} "
              f"{float(np.mean([r['expo'] for r in rs])):>10.4f}")
    print()
    print("  ARITY vs LENGTH SPREAD -- achieved m within each Lmax column.")
    print("  If m does not vary INSIDE a column, the decoupling failed and")
    print("  the arity axis is still wearing Lmax's label:")
    sep = False
    for Lm in a.lmaxes:
        rs = [r for r in allr if r["Lcap"] == Lm]
        if len(rs) < 2:
            continue
        mr = [r["m"] for r in rs]
        if max(mr) > min(mr):
            sep = True
        print(f"    Lmax {Lm:>6g}:  m in {min(mr)} .. {max(mr)}"
              f"   (targets {sorted(set(r['mtar'] for r in rs))})")
    if not sep:
        print("    *** REFUSING A VERDICT on the arity reading: m did not vary")
        print("    *** within any Lmax column, so arity is a CAP on this grid")
        print("    *** and not a varied parameter -- exactly the confound this")
        print("    *** file was built to remove, unremoved.")
    else:
        print("    The axes separated: m varies at fixed Lmax, so an arity")
        print("    effect below is not Lmax's effect relabelled.")
    if ms.max() > ms.min() and la.max() > la.min():
        print(f"    corr(m, Lmax attained) = "
              f"{float(np.corrcoef(ms, la)[0, 1]):+.3f}  "
              f"(near 0 is the decoupling working)")
    print()
    allrej = {}
    for c in cells:
        for k, v in c["rej"].items():
            allrej[k] = allrej.get(k, 0) + v
    print("  THE ADMISSION GATE -- a gate that never fires is not a gate:")
    if allrej:
        for k, v in sorted(allrej.items(), key=lambda kv: -kv[1]):
            print(f"    {k}: {v}")
    else:
        print("    NOTHING was rejected anywhere.  Either the generator never")
        print("    left the class or the gate is not working; this job cannot")
        print("    tell which, and the admission column carries no")
        print("    information.")

    # ----------------------------------------------------------- Q1, re-gated
    head("H4  Q1 -- the least-covered SLIVER MEMBER (all three clauses)")
    print("  reader25's trap 3, applied HERE rather than by a reader: zeta")
    print("  below threshold is necessary and NOT sufficient.  A row with")
    print("  c_req <= 0 carries no obligation on its residue and its exposure")
    print("  says nothing about the question.  Six of sixteen s3 headline")
    print("  rows were withdrawn on exactly this (read section 1.3).")
    print()
    small_z = [r for r in allr if r["zeta"] == r["zeta"] and r["zeta"] < thr]
    mem = [r for r in allr if sliver(r, thr)]
    print(f"  rows with zeta < {thr:.5f}:            {len(small_z)}")
    print(f"  of those, SLIVER MEMBERS (3 clauses): {len(mem)}")
    print(f"  admitted but not members:             {len(small_z) - len(mem)}"
          f"   <- these would have been eligible under a zeta-only chooser")
    if not instrument_ok:
        print("  Q1 unanswerable: the exposure instrument did not pass H0.")
    elif not mem:
        print("  No admitted cell is a sliver member on this grid.  Q1 IS NOT")
        print("  ANSWERED here -- a fact about the generator (rule 20), not")
        print("  about the region.")
    else:
        lo = min(mem, key=lambda r: r["expo"])
        se = lo["expo_se"]
        ses = ("s.e. not estimable at n=1" if not (se == se)
               else f"s.e. {se:.4f}")
        print()
        print(f"  least-covered member: exposure {lo['expo']:.4f} ({ses}), "
              f"bracket {lo['bracket']:.2e}")
        print(f"    at zeta {lo['zeta']:.6f}, zeta_z {lo['zeta_z']:.6f}, "
              f"c_req {lo['c_req']:.4f}, m_res {lo['m_res']:.4f}")
        print(f"    m = {lo['m']} (target {lo['mtar']}), Lmax cap "
              f"{lo['Lcap']:g}, ATTAINED max L {lo['Lmax']:.2f}, "
              f"gap {lo['gap']:g} deg")
        print(f"    E_cond {lo['E_cond']:.4f} = {lo['E_cond']/T:.3f} x T")
        atcap = abs(lo["Lcap"] - max(a.lmaxes)) < 1e-9
        print()
        print("  RULE 19 -- WHERE IN THE BOX IS THE WINNER?")
        print(f"    Lmax cap of the winning row: {lo['Lcap']:g}   "
              f"grid's largest: {max(a.lmaxes):g}")
        if atcap:
            print("    *** THE WINNER IS AT THE GRID'S EDGE AGAIN.  The")
            print("    *** least-covered member found is the boundary of the")
            print("    *** searched box, exactly as in the s3 battery, and")
            print("    *** the exposure minimum has NOT been shown to settle.")
            print("    *** Opening the box further is the indicated move; no")
            print("    *** verdict about the region's worst case is available")
            print("    *** from this grid.")
        else:
            print("    The winner is INTERIOR to the L_max grid, so the")
            print("    exposure minimum is not a boundary artefact of the")
            print("    cap -- which is the reading s3's grid could not supply.")
        print()
        print("  exposure minimum by Lmax cap (does it move with the cap?):")
        print(f"    {'Lmax cap':>9} {'members':>8} {'min expo':>9} "
              f"{'s.e. there':>11} {'mean expo':>10}")
        for Lm in a.lmaxes:
            rs = [r for r in mem if r["Lcap"] == Lm]
            if not rs:
                print(f"    {Lm:>9g} {0:>8}       --")
                continue
            b = min(rs, key=lambda r: r["expo"])
            bse = ("      n=1" if not (b["expo_se"] == b["expo_se"])
                   else f"{b['expo_se']:11.4f}")
            print(f"    {Lm:>9g} {len(rs):>8} {b['expo']:>9.4f} {bse:>11} "
                  f"{float(np.mean([r['expo'] for r in rs])):>10.4f}")
        print("    Read this column against the s.e. beside it, not as four")
        print("    significant figures: the read measures the seed-scatter of")
        print("    exposure at a FIXED configuration at s.d. 0.046, against a")
        print("    verdict threshold of 0.5.")

    # -------------------------------------------------------------------- Q2
    head("H5  Q2 -- does c_req > (2/sqrt3)^d co-occur with small zeta?")
    over = [r for r in allr if r["c_req"] == r["c_req"]
            and r["c_req"] > frontier]
    cmax = max((r["c_req"] for r in allr if r["c_req"] == r["c_req"]),
               default=float("nan"))
    print(f"  cells with c_req > {frontier:.5f}: {len(over)} of {len(allr)}")
    print(f"  largest c_req anywhere on this grid: {cmax:.4f}")
    if not over:
        print()
        print("  *** REACH-FAILURE on Q2: nothing on this grid crosses the")
        print("  *** frontier, so the question could not have been answered")
        print("  *** either way here and NO CONFIRMATION IS RECORDED.  This")
        print("  *** is a fact about the generator -- it reaches the dense end")
        print("  *** only through small Lmax, and this file's grid opens the")
        print("  *** box in the SPARSE direction.  chain/soak5_dense.py is the")
        print("  *** engine aimed at the other end.")
    else:
        zmin = min(over, key=lambda r: r["zeta"])
        print(f"    smallest zeta among them: {zmin['zeta']:.6f} "
              f"(c_req {zmin['c_req']:.4f}, exposure {zmin['expo']:.4f})")
        if sliver(zmin, thr):
            print("    *** BOTH HALVES AT ONCE: past the frontier AND a sliver")
            print("    *** member on all three clauses.  ajp1_NOTES section")
            print("    *** 11.5's map has these disjoint on the symmetric")
            print("    *** families; this row is reachable by NEITHER")
            print("    *** instrument.")
        else:
            print("    The two regions stay disjoint on this grid.")

    # -------------------------------------------------------------------- 14c
    head("H6  ajp1 section 14.1(c), and the margin")
    tested = [r for r in allr if not r["eta_skipped"]
              and r["eta_min"] == r["eta_min"]]
    bad = [r for r in tested if not r["holds_14c"]]
    print(f"  eta'_min >= zeta_z/sqrt(1-zeta_z^2) on {len(tested)} rows: "
          f"{len(bad)} violations")
    if bad:
        w = min(bad, key=lambda r: r["eta_min"] - r["g"])
        print(f"    *** WORST: eta_min {w['eta_min']:.6f} < g {w['g']:.6f} "
              f"at zeta_z {w['zeta_z']:.6f}")
        print("    *** A class-level inequality fails on a generic cell.")
    elif tested:
        slack = [r["eta_min"] - r["g"] for r in tested]
        print(f"    slack {min(slack):.6f} .. {max(slack):.6f}")
    et = np.array([r["E_cond"] / r["T"] for r in allr])
    print()
    print(f"  E_cond/T over all admitted rows: min {et.min():.3f}, "
          f"median {float(np.median(et)):.3f}, max {et.max():.3f}")
    if mem:
        etm = np.array([r["E_cond"] / r["T"] for r in mem])
        print(f"  restricted to sliver members:    min {etm.min():.3f}, "
              f"median {float(np.median(etm)):.3f}")
    print()
    print("  RULE 20 -- what this job's family is:")
    print("    * ONE generator: uniform directions minus a single spherical")
    print("      cap, log-uniform lengths, greedy rejection.  A configuration")
    print("      needing several correlated deficits, or lengths correlated")
    print("      with directions, is not reachable and is not represented.")
    print(f"    * d = {d} only in this job.")
    print("    * Opening Lmax to 120 and freeing arity enlarges the BOX; it")
    print("      does not make the sample representative of the class.")
    print("    * A sweep can exhibit a configuration; it can never certify")
    print("      that none exists.")
    print("\n### done")


if __name__ == "__main__":
    main()
