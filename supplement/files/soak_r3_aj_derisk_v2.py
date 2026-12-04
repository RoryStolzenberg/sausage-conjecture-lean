#!/usr/bin/env python3
r"""soak2_aj_derisk, with the cap-column bookkeeping bug FIXED.  STRAT4 §2.3.

RULE 3 COMPLIANCE: `soak2_aj_derisk.py` is not my namespace, so this is a
version-suffixed copy in mine (rule 2's remedy pattern) rather than an edit.
Only `aj_table` and `report` are reproduced — everything else, including the
family generator, is imported from the original read-only, so the two cannot
drift apart in what they tabulate.  The print format is byte-identical except
for one added guard line, so old and new outputs diff cleanly.

================================ THE BUG ================================

`soak2_aj_derisk.aj_table(d, Y, n, seed)` seeds its Monte Carlo with

    rng = np.random.default_rng(seed)

and its callers build the configuration with the SAME seed —
`cb.cluster_far(d, psi, Lfar, seed=seed)` and `cb.shell_code(d, L, seed)`,
which draw their candidate directions from `np.random.default_rng(seed)` too.

**So the MC replays the construction's own random stream.**  Every claimant
direction the greedy constructor accepted is, by construction, one of the
first ~80 000 draws of that stream, and the MC's first `n` draws therefore
contain **every claimant direction exactly once**.  A draw sitting exactly on
`ŷ_j` is at angle 0 from claimant j, hence trivially inside j's inscribed cap
— so the MC reports **exactly `m` spurious in-cap hits**, one per claimant.

That is the signature `soak_r3_AJDERISK-READ.md` §6 recorded without
explaining: *MC cap measure x draws = the neighbour count, exactly.*
Verified here: at d = 29, `cluster_far(120, 2.2)`, m = 6839, n = 600 000, the
MC returns 6839 hits and `U[0] == ŷ_0` to 0.0e+00.

**Why it hid until d = 29.**  The error is a fixed `m/n` of the sphere; the
truth it corrupts is `sum_j sigma(cap_j)`, which collapses with dimension:

    d = 5   true 2.9e-01, spurious 8e-05   ->  0.03 % error, invisible
    d = 18  true 3.3e-04, spurious 1.4e-03 ->  starts to bite
    d = 29  true 6.5e-07, spurious 1.1e-02 ->  17 000x, the observed failure

It is also why `soak2_ajderisk_d29dn.txt` looked clean: `d29_frung.dn_minimal`
is an EXACT construction that never touches the rng, so there is no stream to
collide with, and its MC cap measure came back 0.000000 — correct.

============================== THE FIX ==============================

Draw the MC from a stream provably independent of the construction's:

    rng = np.random.default_rng([seed, MC_STREAM])

`default_rng` hashes the whole entropy sequence, so `[seed, MC_STREAM]` and
`seed` are independent streams while the run stays exactly reproducible.

AND a guard, because a fix that cannot be seen to work is not a fix: every
call counts draws lying on a claimant axis (`S >= t_{j*}(1 - 1e-12)`, i.e.
angle 0) and prints the count.  It must be 0.  Run `--demo-bug` to see the
guard fire on the old seeding — the same battery, one argument different.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, '<work>')

import eth24_frung as fr                                       # read-only
import eth26_capbnd as cb                                      # read-only
import soak2_aj_derisk as AJ                                   # read-only
import soak_r3_burial as BUR                                   # read-only

MC_STREAM = 0x5EED          # arbitrary, fixed: decorrelates draws from build
EXPO_N = 6000               # directions for the standing exposure column


def aj_table(d, Y, n, seed, block=None, legacy_seeding=False):
    """As `soak2_aj_derisk.aj_table`, with the MC stream decorrelated from the
    construction stream, plus the on-axis guard.  `legacy_seeding=True`
    reproduces the bug on purpose (see --demo-bug)."""
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    t = np.linalg.norm(Z, axis=1)
    Zh = Z / t[:, None]
    _, sp = cb.phi_caps(Y)
    beta = np.where(sp > 0.0, np.arcsin(np.clip(sp, -1.0, 1.0)), 0.0)
    cosb = np.cos(beta)
    m = len(Y)
    if block is None:
        block = int(max(20_000, min(200_000, 2e8 // max(m, 1))))

    cnt = np.zeros(m)
    sF = np.zeros(m)
    cnt_c = np.zeros(m)
    sF_c = np.zeros(m)
    tot = 0
    sFtot = sF2 = 0.0
    esc = 0.0
    onaxis = 0                                     # the guard
    # THE FIX: independent of the stream that built Y.
    rng = (np.random.default_rng(seed) if legacy_seeding
           else np.random.default_rng([seed, MC_STREAM]))
    done = 0
    while done < n:
        b = min(block, n - done)
        U = rng.standard_normal((b, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        P = U @ Z.T
        j = P.argmax(axis=1)
        S = np.clip(P.max(axis=1), 1e-300, None)
        sinphi = np.sqrt(np.maximum(1.0 - (S / t[j]) ** 2, 0.0))
        Fd = (1.0 / np.maximum(S, sinphi)) ** d
        incap = (U * Zh[j]).sum(axis=1) >= cosb[j]
        onaxis += int((S >= t[j] * (1.0 - 1e-12)).sum())
        cnt += np.bincount(j, minlength=m)
        sF += np.bincount(j, weights=Fd, minlength=m)
        cnt_c += np.bincount(j[incap], minlength=m)
        sF_c += np.bincount(j[incap], weights=Fd[incap], minlength=m)
        sFtot += Fd.sum()
        sF2 += (Fd ** 2).sum()
        esc += float((sinphi > S).sum())
        tot += b
        done += b

    EF = sFtot / tot
    se = math.sqrt(max(sF2 / tot - EF * EF, 0.0) / tot)
    exact_cap = np.array([cb.cap_integral(d, t[j], beta[j]) if beta[j] > 0
                          else 0.0 for j in range(m)])
    exact_meas = np.array([cb.cap_measure(d, beta[j]) if beta[j] > 0 else 0.0
                           for j in range(m)])
    return dict(t=t, beta=beta, Aj=cnt / tot, Ij=sF / tot,
                cap_mc=sF_c / tot, capm_mc=cnt_c / tot,
                cap_ex=exact_cap, capm_ex=exact_meas,
                EF=EF, se=se, esc=esc / tot, n=tot, onaxis=onaxis, m=m)


def report(name, d, Y, n, seed, top, band_only, legacy_seeding=False,
           expo_n=EXPO_N):
    """As `soak2_aj_derisk.report`, plus the seed guard and the STANDING
    EXPOSURE COLUMN.

    Exposure is the fraction of E[(1/S)^d] sitting where the hull cap binds
    (`reader25_hullcap`, imported read-only via `soak_r3_burial`). It is a
    standing column because its absence is what let the de-risk commission a
    bound on 49 families that turned out to be BURIED — exposure 0.0000 at
    every one, i.e. cells lying inside conv C, which is exactly the class
    where Rogers/L2b already closes the obligation and PROVER26 §2(b) fails
    (`soak_r3_BURIAL.md`). A de-risk row without this column cannot be read.
    Set `expo_n=0` to skip, and say so wherever the row is quoted."""
    ok, msg, npts, kiss = fr.admissible(Y)
    T = fr.target(d)
    if not ok:
        print(f"\n-- {name}: NOT ADMISSIBLE ({msg})")
        return None
    o = aj_table(d, Y, n, seed, legacy_seeding=legacy_seeding)
    L = 2.0 / o["t"]
    wide = math.degrees(math.atan(1.0 / (d / (d - 1.0))))
    Phi = np.degrees(o["beta"])
    inband = (L.min() <= 2.05 and Phi.max() < wide and o["esc"] > 1e-6
              and L.max() - L.min() > 1e-6)

    res_m = float(1.0 - o["capm_ex"].sum())
    cap_I = float(o["cap_ex"].sum())
    res_I = o["EF"] - cap_I
    c_true = res_I / res_m if res_m > 1e-12 else float("nan")
    c_req = (T - cap_I) / res_m if res_m > 1e-12 else float("nan")
    frac = ((c_req - 1.0) / (c_true - 1.0)
            if abs(c_true - 1.0) > 1e-12 else float("inf"))

    print(f"\n-- {name}   d={d}  neighbours={npts}  kissing={kiss}")
    print(f"   L in [{L.min():.3f}, {L.max():.3f}]  widest cap "
          f"{Phi.max():.2f} deg (wide-cap threshold {wide:.2f})  "
          f"escape {o['esc']:.4f}  "
          + ("IN BAND" if inband else "out of band"))
    print(f"   E[F^d]/target = {o['EF'] / T:.5f} +- {o['se'] / T:.5f}  "
          f"[MC n={o['n']}]")
    if expo_n:
        erng = np.random.default_rng([seed, 0xB0D1])
        fb, expo, br, md = BUR.exposure(d, Y, expo_n, erng)
        print(f"   [exposure] hull-cap exposure {expo:.4f}  (frac binds "
              f"{fb:.4f}, bracket {br:.1e}, median dist {md:.4f})"
              + ("   *** BURIED: not the open class" if expo <= 1e-3 else ""))
    else:
        expo = float("nan")
        print("   [exposure] SKIPPED (expo_n=0) -- this row cannot be read as "
              "evidence about the open class")
    # THE GUARD: draws lying exactly on a claimant axis. Must be 0.
    print(f"   [seed guard] draws on a claimant axis: {o['onaxis']} "
          f"(must be 0; equals m={o['m']} under the old seeding)"
          + ("   *** CONTAMINATED" if o['onaxis'] else ""))
    mc, ex = o["cap_mc"].sum(), cap_I
    print(f"   [rule-7 ruler] sum_j int_cap F^d: MC {mc:.6f} vs closed form "
          f"{ex:.6f}   diff {mc - ex:+.2e}   "
          f"cap measure MC {o['capm_mc'].sum():.6f} vs exact "
          f"{o['capm_ex'].sum():.6f} ({o['capm_mc'].sum() - o['capm_ex'].sum():+.2e})")
    print(f"   {'j':>4} {'L_j':>8} {'Phi_j':>8} {'|A_j|':>9} {'|cap_j|':>9} "
          f"{'|A_j\\cap|':>10} {'int_res':>10} {'c_j':>8}")
    order = np.argsort(-(o["Aj"]))
    for j in order[:top]:
        rm = o["Aj"][j] - o["capm_ex"][j]
        ri = o["Ij"][j] - o["cap_ex"][j]
        cj = ri / rm if rm > 1e-9 else float("nan")
        print(f"   {j:>4d} {L[j]:>8.3f} {Phi[j]:>8.2f} {o['Aj'][j]:>9.5f} "
              f"{o['capm_ex'][j]:>9.5f} {rm:>10.5f} {ri:>10.5f} {cj:>8.4f}")
    if len(order) > top:
        print(f"   ... {len(order) - top} further claimants not shown "
              f"(ordered by |A_j|)")
    print(f"   RESIDUE: measure {res_m:.5f}, truth on it {res_I:.5f}")
    print(f"   c_true = {c_true:.5f}   c_req = {c_req:.5f}   "
          f"crude floor = 1")
    print(f"   HEADROOM FRACTION a measure-only bound must capture: "
          f"(c_req-1)/(c_true-1) = {frac:.4f}"
          + ("   *** NEAR-EXACT REQUIRED" if frac > 0.95 else
             ("   *** ALREADY CLOSED by (CAP+)" if c_req <= 1.0 else "")))
    return dict(name=name, frac=frac, c_true=c_true, c_req=c_req,
                inband=inband, ratio=o["EF"] / T, onaxis=o["onaxis"],
                exposure=expo,
                mc_capm=float(o["capm_mc"].sum()),
                ex_capm=float(o["capm_ex"].sum()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=5)
    ap.add_argument("--n", type=int, default=1_500_000)
    ap.add_argument("--seed", type=int, default=20260807)
    ap.add_argument("--top", type=int, default=8)
    ap.add_argument("--dn", action="store_true")
    ap.add_argument("--dn-only", action="store_true")
    ap.add_argument("--demo-bug", action="store_true",
                    help="also run each family under the OLD seeding, so the "
                         "guard can be seen to fire (rule 19)")
    ap.add_argument("--cache", default=None,
                    help=".npy of a prebuilt Y; skips the generator")
    ap.add_argument("--name", default="cached configuration")
    a = ap.parse_args()
    d = a.d

    print(f"### soak_r3_aj_derisk_v2  d={d}  n={a.n}  seed={a.seed}")
    print("### soak2_aj_derisk with the MC stream decorrelated from the "
          "construction stream (STRAT4 §2.3)")
    print(f"### target 2/K(d) = {fr.target(d):.6f}; crude floor on the "
          f"residue is c = 1 (F >= 1 pointwise).")

    if a.cache:
        fams = [(a.name, lambda p=a.cache: np.load(p))]
    else:
        fams = [] if a.dn_only else AJ.families(d, a.seed)

    rows = []
    for name, mk in fams:
        try:
            Y = mk()
        except Exception as e:                                 # noqa: BLE001
            print(f"\n-- {name}: construction failed: {e!r}")
            continue
        r = report(name, d, Y, a.n, a.seed, a.top, False)
        if r:
            rows.append(r)
        if a.demo_bug:
            print("   --- same family under the OLD (contaminated) seeding ---")
            report(name + " [LEGACY SEEDING]", d, Y, a.n, a.seed, a.top,
                   False, legacy_seeding=True)
    if a.dn or a.dn_only:
        import d29_frung as df                                 # read-only
        r = report(f"D{d} minimal shell (exact, equal-length)", d,
                   df.dn_minimal(d), a.n, a.seed, a.top, False)
        if r:
            rows.append(r)

    print("\n=== THE DE-RISK VERDICT ===")
    print(f"   {'family':<36} {'F/target':>9} {'c_true':>9} {'c_req':>9} "
          f"{'headroom':>9} {'band':>6} {'on-axis':>8} {'exposure':>9}")
    for r in rows:
        print(f"   {r['name']:<36} {r['ratio']:>9.4f} {r['c_true']:>9.4f} "
              f"{r['c_req']:>9.4f} {r['frac']:>9.4f} "
              f"{'yes' if r['inband'] else 'no':>6} {r['onaxis']:>8d} "
              f"{r['exposure']:>9.4f}")
    bad = [r for r in rows if r["onaxis"]]
    print(f"\n   SEED GUARD: {len(bad)} of {len(rows)} families contaminated "
          f"(must be 0)")
    ib = [r for r in rows if r["inband"] and r["exposure"] == r["exposure"]]
    if ib:
        mx = max(r["exposure"] for r in ib)
        print(f"   BURIAL GATE: max in-band hull-cap exposure {mx:.4f}"
              + ("   *** ALL BURIED -- these rows are NOT evidence about the "
                 "open class (soak_r3_BURIAL.md)" if mx <= 1e-3 else ""))
    print("\n### done")


if __name__ == "__main__":
    main()
