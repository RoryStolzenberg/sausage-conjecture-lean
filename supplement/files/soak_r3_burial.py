#!/usr/bin/env python3
r"""THE BURIAL GATE on the A_j de-risk. Does its evidence describe an OPEN class?

`soak_r3_AJDERISK-READ.md` commissioned the measure-only A_j bound on 49
families from `eth26_capbnd`'s generators. `reader25_ONEOVERS.md` §8 then
measured that *class's* hull-cap exposure at 0.0000-0.0007 and drew the
consequence in §8.2:

> "The hull binds nowhere" **is** "the cell is buried". Buried cells are
> exactly where Rogers/L2b already applies and where `PROVER26-HANDOFF.md`
> §2's condition (b) -- the escape set is not null -- **fails**.

If that transfers to MY 49, the commission's evidence describes a class in
which the escaping obligation **is not open**, and the verdict is suspended by
its own instrument. This is the same admission failure the READ's §3c caught
at d = 29 (the only d = 29 row measured a configuration with 212x slack),
arriving at d = 5 undetected because burial was never a column.

Nobody is asserting these are buried. Nobody has looked. This looks.

METHOD, taken from `reader25_hullcap.py` and imported from it read-only so the
two cannot drift: for each direction u put x = u/S(u) -- the cell's boundary
point along u -- and the hull binds at u iff dist(x, conv C) > 1. Distances
are Frank-Wolfe BRACKETS; a direction counts only when the LOWER end exceeds
1, so exposure is a lower bound on itself. Exposure weights by the integrand
(1/S)^d.

RULE 19, and it is the reason the simplex rows are kept rather than dropped as
irrelevant: a check returning 0 on every row is unfalsifiable. reader25's
regular-simplex families surround 0 minimally, are legal packings at 94.76 deg
separation, and fire at exposure 0.96 / 0.99. They must fire here too, in the
same run, or this script's zeros mean nothing. The bracket width is printed
beside every row so a null cannot be an unconverged-distance artifact.

Each row also carries the de-risk's own `headroom` and `band` so the gate can
be read against the verdict it gates, rather than in a separate table.
"""
import argparse
import math
import re
import sys

import numpy as np

sys.path.insert(0, '<work>')

import eth24_frung as fr                                       # read-only
import eth26_capbnd as cb                                      # read-only
import soak2_aj_derisk as AJ                                   # read-only
import reader25_hullcap as HC                                  # read-only


def derisk_rows(path):
    """headroom + band per family, from a committed de-risk output."""
    out = {}
    try:
        txt = open(path).read()
    except OSError:
        return out
    for b in re.split(r'\n-- ', txt)[1:]:
        nm = b.split('   d=')[0].strip()
        f = re.search(r'\(c_req-1\)/\(c_true-1\) = (-?[\d.]+)', b)
        if f:
            out[nm] = (float(f.group(1)), 'IN BAND' in b)
    return out


def exposure(d, Y, n, rng, iters=400, block=4000):
    """-> frac_binds, exposure, max bracket, median dist.  reader25's test."""
    Z = 2 * Y / (Y * Y).sum(axis=1, keepdims=True)
    fb_num = w_tot = w_binds = 0.0
    n_tot = 0
    worst = 0.0
    meds = []
    done = 0
    while done < n:
        b = min(block, n - done)
        U = rng.normal(size=(b, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        S = (U @ Z.T).max(axis=1)
        ok = S > 1e-9
        U, S = U[ok], S[ok]
        if len(U) == 0:
            done += b
            continue
        w = (1.0 / S) ** d
        X = U / S[:, None]
        up, lo = HC.fw_dist(X, Y, iters=iters)
        binds = lo > 1.0
        fb_num += float(binds.sum())
        n_tot += len(U)
        w_tot += float(w.sum())
        w_binds += float(w[binds].sum())
        worst = max(worst, float((up - lo).max()))
        meds.append(float(np.median(up)))
        done += b
    return (fb_num / n_tot if n_tot else float('nan'),
            w_binds / w_tot if w_tot > 0 else float('nan'),
            worst, float(np.median(meds)) if meds else float('nan'))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=5)
    ap.add_argument("--n", type=int, default=12000)
    ap.add_argument("--seed", type=int, default=20260807)
    ap.add_argument("--iters", type=int, default=400)
    ap.add_argument("--derisk", default="soak2_ajderisk_d5.txt")
    a = ap.parse_args()
    d = a.d
    rng = np.random.default_rng([a.seed, 0xB0D1])

    know = derisk_rows(a.derisk)

    fams = list(AJ.families(d, a.seed))
    # rule 19: reader25's falsification families, kept IN THIS RUN.
    G0 = np.eye(d + 1)[:, :d] - np.ones((d + 1, d)) / (d + (d + 1) ** 0.5)
    G0 = G0 - G0.mean(axis=0)
    G0 = G0 / np.linalg.norm(G0, axis=1, keepdims=True)
    falsi = [(f"FALSIFY simplex L={L:.1f}", (lambda LL=L: LL * G0))
             for L in (4.0, 8.0)]

    print(f"### soak_r3_burial  d={d}  n={a.n}  seed={a.seed}  "
          f"fw_iters={a.iters}")
    print("### the burial gate on soak_r3_AJDERISK-READ.md's 49 families")
    print("### exposure = fraction of E[(1/S)^d] sitting where the hull binds")
    print("### exposure ~ 0  =>  BURIED  =>  Rogers/L2b already closes it and")
    print("###                  PROVER26 §2(b) fails: NOT the open class")
    print()
    print(f"   {'family':<32} {'pts':>5} {'frac binds':>11} {'exposure':>10} "
          f"{'bracket':>9} {'med dist':>9} {'headroom':>9} {'band':>5}")

    rows = []
    for lab, mk in fams + falsi:
        try:
            Y = mk()
        except Exception as e:                                 # noqa: BLE001
            print(f"   {lab:<32}  construction failed: {e!r}")
            continue
        ok, msg, npts, kiss = fr.admissible(Y)
        if not ok:
            print(f"   {lab:<32}  NOT ADMISSIBLE ({msg})")
            continue
        fb, ex, br, md = exposure(d, Y, a.n, rng, iters=a.iters)
        hr, band = know.get(lab, (float('nan'), None))
        bs = ('yes' if band else 'no') if band is not None else '-'
        print(f"   {lab:<32} {len(Y):>5} {fb:>11.4f} {ex:>10.4f} "
              f"{br:>9.2e} {md:>9.4f} {hr:>9.4f} {bs:>5}")
        rows.append(dict(lab=lab, ex=ex, fb=fb, band=band, hr=hr,
                         falsi=lab.startswith("FALSIFY")))

    print()
    fal = [r for r in rows if r['falsi']]
    real = [r for r in rows if not r['falsi']]
    print("   RULE 19 -- did the check fire where it must?")
    for r in fal:
        print(f"     {r['lab']:<34} exposure {r['ex']:.4f}  "
              + ("FIRES" if r['ex'] > 0.5 else "*** DID NOT FIRE"))
    if not fal or any(r['ex'] <= 0.5 for r in fal):
        print("     -> REFUSING A VERDICT: the falsification families did not "
              "fire, so a zero on the de-risk families is not evidence of "
              "burial -- it is evidence the instrument is not working.")
        return

    inband = [r for r in real if r['band']]
    pool = inband if inband else real
    tag = "IN-BAND" if inband else "ALL (band flags unavailable)"
    mx = max(pool, key=lambda r: r['ex'])
    nz = [r for r in pool if r['ex'] > 1e-3]
    print(f"\n   {tag} families: {len(pool)};  max exposure "
          f"{mx['ex']:.4f} at {mx['lab']};  with exposure > 1e-3: {len(nz)}")
    if mx['ex'] <= 1e-3:
        print("\n   *** VERDICT: BURIED. Every in-band family the de-risk "
              "measured has hull-cap exposure ~ 0, i.e. its cell lies inside "
              "conv C. By reader25 §8.2 that is precisely the class where "
              "Rogers/L2b already closes the obligation and PROVER26 §2(b) "
              "fails.")
        print("   *** The COMMISSION verdict of soak_r3_AJDERISK-READ.md is "
              "SUSPENDED: its evidence does not describe an open class. The "
              "de-risk must be re-run on genuinely escaping families -- the "
              "simplex rows above are the shape that qualifies -- before any "
              "build starts.")
    else:
        print("\n   *** VERDICT: the in-band families are NOT uniformly "
              "buried; the commission's evidence survives, now with the "
              "exposure column that proves it.")


if __name__ == "__main__":
    main()
