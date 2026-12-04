#!/usr/bin/env python3
r"""(d) THE A_j MEASURE-BOUND DE-RISK TABLE — commission it or kill it before
anyone builds it.

THE OBLIGATION (PROVER26 §2, restated exactly).  The escaping side's one
remaining certificate-shaped gap is

    a lower bound on int_{A_j \ cap_j} F^d that uses the MEASURE of A_j,

because on A_j outside the inscribed cap the only general pointwise floor is
F >= 1/max(t_j, sin Psi_j), which at t_j = 1 — the whole dense band — is
F >= 1 and worth nothing.  STRAT2 §4.1 rates the instrument months-grade and
says the week's correct move is not to build it but to MEASURE WHAT IT WOULD
HAVE TO DELIVER.

THE ARITHMETIC THIS TABLE IS.  (CAP+) already has

    E[F^d] >= sum_j int_{cap_j} F^d  +  1 * (1 - sum_j |cap_j|),

the last term being the worthless pointwise floor F >= 1 on everything the
caps miss.  A measure-only bound replaces that 1 by some c > 1.  Writing
m_res = 1 - sum_j |cap_j| for the residue measure, closing needs

    c_req = (target - sum_j int_{cap_j} F^d) / m_res,

while the truth on the residue delivers

    c_true = (E[F^d] - sum_j int_{cap_j} F^d) / m_res.

Both are computed here per family.  READ IT AS AN ABLATION (rule 10): the
number that decides is the fraction of the available headroom the bound must
capture,

    (c_req - 1) / (c_true - 1),

because 1 is what a crude pointwise/isoperimetric argument already gives and
c_true is the most any bound on this region could ever give.  Near 1 means a
measure-only bound must be near-EXACT somewhere in the band and the route
dies at de-risk cost; comfortably below 1 means the route is commissionable
and this table IS its specification.

RULE-7 RULER, built in and threshold-free: `eth26_capbnd.cap_integral` gives
int_{cap_j} F^d in closed form, and the same quantity falls out of the MC's
per-region accounting.  They are computed by different routes over the same
region, so their difference audits the A_j bookkeeping — the part of this
script that is new and therefore the part that can be wrong.

RULE-11 NOTE ON ADMISSION: a family is tabulated only if `eth24_frung
.admissible` passes it, and the band flags (L_min, widest cap, escape
measure) are printed for EVERY row including the ones that fail the band
test, so that a reader can see what was allowed to reach the summary rather
than only what the summary selected.
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, '<work>')

import eth24_frung as fr                                       # read-only
import eth26_capbnd as cb                                      # read-only


def families(d, seed):
    """The residue band: mixed-length, L_min near 2, narrow caps, live
    escape.  `cluster_far` is the intermediate family PROVER26 §2 names;
    `shell_code` at common L is the equal-length axis, tabulated as the
    calibration row that (L3-K) already covers."""
    out = []
    # psi is swept up to 175 deg on purpose: the band lives at the DENSE end,
    # where the L = 2 core owns most of the sphere and F/target approaches 1.
    # A sweep that stops at 120 tabulates only families that clear by 3x and
    # would report a comfortable headroom fraction that the band never sees.
    for psi in (40.0, 60.0, 80.0, 100.0, 120.0, 140.0, 155.0, 165.0, 175.0):
        for Lfar in (2.2, 2.5, 3.0, 4.0, 6.0):
            out.append((f"cluster psi={psi:.0f} Lfar={Lfar}",
                        lambda p=psi, lf=Lfar: cb.cluster_far(d, p, lf,
                                                              seed=seed)))
    for L in (2.0, 2.2, 2.5, 3.0):
        out.append((f"shell L={L} (equal-length calibration)",
                    lambda LL=L: cb.shell_code(d, LL, seed)))
    return out


def aj_table(d, Y, n, seed, block=None):
    """Per-claimant A_j accounting on shared draws, plus the exact caps.

    The draw block is sized against the neighbour count, not fixed: the
    d = 29 dense anchor has 1624 neighbours, and a 200k block against it is
    a 2.6 GB inner product.
    """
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
    rng = np.random.default_rng(seed)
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
                EF=EF, se=se, esc=esc / tot, n=tot)


def report(name, d, Y, n, seed, top, band_only):
    ok, msg, npts, kiss = fr.admissible(Y)
    T = fr.target(d)
    if not ok:
        print(f"\n-- {name}: NOT ADMISSIBLE ({msg})")
        return None
    o = aj_table(d, Y, n, seed)
    L = 2.0 / o["t"]
    wide = math.degrees(math.atan(1.0 / (d / (d - 1.0))))   # arccot(d/(d-1))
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
    if band_only and not inband:
        print("   (skipped: --band-only)")
        return None
    print(f"   E[F^d]/target = {o['EF'] / T:.5f} +- {o['se'] / T:.5f}  "
          f"[MC n={o['n']}]")
    # the ruler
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
                inband=inband, ratio=o["EF"] / T)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=5)
    ap.add_argument("--n", type=int, default=1_500_000)
    ap.add_argument("--seed", type=int, default=20260807)
    ap.add_argument("--top", type=int, default=8)
    ap.add_argument("--band-only", action="store_true")
    ap.add_argument("--dn", action="store_true",
                    help="add d29_frung.dn_minimal(d), the exact dense anchor")
    ap.add_argument("--dn-only", action="store_true",
                    help="skip the generated families; at d = 29 their greedy "
                         "constructors are hours, not minutes")
    ap.add_argument("--fast", action="store_true")
    a = ap.parse_args()
    n = 80_000 if a.fast else a.n
    d = a.d

    print(f"### soak2_aj_derisk  d={d}  n={n}  seed={a.seed}"
          + ("  [FAST SMOKE]" if a.fast else ""))
    print("### STRAT2 §4.1 / PROVER26 §2: commission-or-kill for the A_j "
          "measure bound.")
    print(f"### target 2/K(d) = {fr.target(d):.6f}; crude floor on the "
          f"residue is c = 1 (F >= 1 pointwise).")

    rows = []
    fams = [] if a.dn_only else families(d, a.seed)
    if a.fast:
        fams = fams[:2] + fams[-1:]
    for name, mk in fams:
        try:
            Y = mk()
        except Exception as e:                               # noqa: BLE001
            print(f"\n-- {name}: construction failed: {e!r}")
            continue
        r = report(name, d, Y, n, a.seed, a.top, a.band_only)
        if r:
            rows.append(r)
    if a.dn or a.dn_only:
        import d29_frung as df                               # read-only
        r = report(f"D{d} minimal shell (exact, equal-length)", d,
                   df.dn_minimal(d), n, a.seed, a.top, a.band_only)
        if r:
            rows.append(r)

    print("\n=== THE DE-RISK VERDICT ===")
    print(f"   {'family':<36} {'F/target':>9} {'c_true':>9} {'c_req':>9} "
          f"{'headroom':>9} {'band':>6}")
    for r in rows:
        print(f"   {r['name']:<36} {r['ratio']:>9.4f} {r['c_true']:>9.4f} "
              f"{r['c_req']:>9.4f} {r['frac']:>9.4f} "
              f"{'yes' if r['inband'] else 'no':>6}")
    band = [r for r in rows if r["inband"]]
    if band:
        w = max(band, key=lambda r: r["frac"])
        print(f"\n   WORST IN-BAND FAMILY: {w['name']}, headroom fraction "
              f"{w['frac']:.4f}")
        print("   COMMISSION if this is comfortably below 1: the table above "
              "is the bound's specification, family by family.")
        print("   KILL if it is within a few percent of 1: a measure-only "
              "bound would have to be near-exact there, which is not what "
              "measure-only bounds do.")
    else:
        print("\n   NO FAMILY LANDED IN THE BAND -- the de-risk did not run "
              "on its target; widen the family generator before reading "
              "anything into the rows above (rule 11: check what is allowed "
              "to reach the chooser).")
    print("\n### done")


if __name__ == "__main__":
    main()
