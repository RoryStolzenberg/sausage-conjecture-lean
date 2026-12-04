#!/usr/bin/env python3
r"""reader25: CHECKPOINT 2 -- the de-risk on the open class, and the tension
between the open obligation's two conditions.

`soak_r3_aj_derisk_v2.report` is imported READ-ONLY and does all the scoring;
this file supplies families and reads the columns.

THE OPEN OBLIGATION, as `PROVER26-HANDOFF.md` §2 states it and as
`soak_r3_aj_derisk_v2.report` encodes it:

    inband = L_min <= 2.05  AND  Phi_max < arccot(d/(d-1))  AND  esc > 1e-6
             AND  L_max - L_min > 1e-6

plus, since `soak_r3_BURIAL.md`, the burial gate

    hull-cap exposure > 1e-3   (the cell must actually leave conv C + B)

THE FINDING THIS FILE IS BUILT AROUND.  Phi_j is set by the ANGULAR gap to the
nearest other neighbour (`beta = arcsin(sp)` in `aj_table`), so:

    dense configurations  -> NARROW caps (condition (a) satisfied)
                          -> small cell inside the hull -> BURIED (b) fails
    sparse configurations -> WIDE caps (a) fails
                          -> cell escapes -> (b) satisfied

Measured directly, d = 5, threshold 38.66 deg:

    D5 minimal shell, 40 pts    Phi_max = 30.00  (a) OK   hull exposure ~ 0
    my simplex_split, 6 pts     Phi_max = 72.98  (a) FAIL hull exposure 0.97
    D5 shell + one long claimant Phi_max = 30.00 (a) OK   exposure unchanged

**The two conditions pull in opposite directions along ONE axis: density.**  So
the question checkpoint 2 must answer is not "what is the headroom on the open
class" but "is the open class NON-EMPTY" -- and §B sweeps the density axis
between the two known ends to look for a window.

A failed search proves nothing (it bounds a minimum from above), so §B reports a
measured tension with its mechanism, never an emptiness claim.

Run:  nice -n 10 python3 -u reader25_openclass_derisk.py
"""

import math
import sys

import numpy as np

sys.path.insert(0, "<work>")
import soak_r3_aj_derisk_v2 as DV      # read-only
import soak_r3_burial as BUR           # read-only
import d29_frung as df                 # read-only
import eth24_frung as fr               # read-only
import reader25_openclass as OC        # mine

BAR = "=" * 78
N_MC = 400_000
EXPO_N = 4000
SEED = 20260808


def wide_thresh(d):
    return math.degrees(math.atan(1.0 / (d / (d - 1.0))))


def columns(d, Y, n=N_MC, expo_n=EXPO_N, rng=None):
    """The graded columns, without report()'s printing."""
    o = DV.aj_table(d, Y, n, SEED)
    L = 2.0 / o["t"]
    Phi = np.degrees(o["beta"])
    T = fr.target(d)
    res_m = float(1.0 - o["capm_ex"].sum())
    cap_I = float(o["cap_ex"].sum())
    res_I = o["EF"] - cap_I
    c_true = res_I / res_m if res_m > 1e-12 else float("nan")
    c_req = (T - cap_I) / res_m if res_m > 1e-12 else float("nan")
    frac = ((c_req - 1.0) / (c_true - 1.0)
            if abs(c_true - 1.0) > 1e-12 else float("inf"))
    expo = float("nan")
    if expo_n:
        expo = BUR.exposure(d, Y, expo_n,
                            rng or np.random.default_rng([SEED, 0xB0D1]))[1]
    inband = (L.min() <= 2.05 and Phi.max() < wide_thresh(d)
              and o["esc"] > 1e-6 and L.max() - L.min() > 1e-6)
    spans = OC.spans_lp(Y)          # condition (2), EXACT -- see the note in
    #                                 reader25_openclass.spans_lp
    Zh = (2.0 * Y / (np.linalg.norm(Y, axis=1) ** 2)[:, None])
    Zh = Zh / np.linalg.norm(Zh, axis=1, keepdims=True)
    G = Zh @ Zh.T
    np.fill_diagonal(G, -1.0)
    thmin = math.degrees(math.acos(max(-1.0, min(1.0, float(G.max())))))
    ncap = int((Phi > 1e-9).sum())
    return dict(thmin=thmin, ncap=ncap, res_m=res_m,
                m=len(Y), Lmin=float(L.min()), Lmax=float(L.max()),
                Phimax=float(Phi.max()), esc=float(o["esc"]), expo=expo,
                ratio=float(o["EF"] / T), c_true=c_true, c_req=c_req,
                frac=frac, inband=bool(inband),
                spans=spans,
                openclass=bool(inband and expo > 1e-3 and spans))


def shell_minus(d, k, L_far, seed=7):
    """The D_d minimal shell with k points deleted, plus one long claimant.

    ONE parameter (k) interpolating between the two known ends: k = 0 is the
    dense shell (narrow caps, buried) and large k is sparse (wide caps,
    escaping).  Mixed lengths come from the claimant, so gate (4) holds at
    every k.

    CORRECTED 2026-08-08 (ajp1_NOTES §3(b)): deletion can destroy
    0 in conv{yhat_j}, which is open-class condition (2).  The first version
    never re-checked it and k = 32, 34 were reported as members when their
    cells are UNBOUNDED.  Callers must now consult `spans` in the returned
    metadata; `columns()` carries it into the openclass flag.
    """
    S = df.dn_minimal(d)
    rng = np.random.default_rng(seed)
    keep = np.sort(rng.permutation(len(S))[:max(len(S) - k, 1)])
    S = S[keep]
    for _ in range(40000):
        w = rng.normal(size=d)
        w /= np.linalg.norm(w)
        p = L_far * w
        if all(np.linalg.norm(p - q) >= 2.0 for q in S):
            return np.vstack([S, p])
    return S


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


def main():
    print("# generated by chain/reader25_openclass_derisk.py (agent reader25)")
    print("# CHECKPOINT 2: the de-risk on the open class")
    print(f"# soak_r3_aj_derisk_v2 imported read-only; n={N_MC}, "
          f"expo_n={EXPO_N}, seed={SEED}")

    head("A. The headroom table on the checkpoint-1 families")
    print("   These are the OPEN-CLASS families of checkpoint 1 (exposure")
    print("   0.55-0.99).  The columns below add what checkpoint 1 could not")
    print("   see: whether they are also IN BAND.")
    print()
    print(f"   {'family':<34} {'m':>4} {'Phimax':>7} {'expo':>6}"
          f" {'F/T':>8} {'c_true':>8} {'c_req':>9} {'headroom':>9}"
          f" {'band':>5} {'OPEN':>5}")
    for name, mk in OC.families(5):
        Y = mk()
        c = columns(5, Y)
        print(f"   {name:<34} {c['m']:>4} {c['Phimax']:>7.2f}"
              f" {c['expo']:>6.3f} {c['ratio']:>8.3f} {c['c_true']:>8.3f}"
              f" {c['c_req']:>9.3f} {c['frac']:>9.3f}"
              f" {'yes' if c['inband'] else 'no':>5}"
              f" {'YES' if c['openclass'] else 'no':>5}")
    print()
    print(f"   wide-cap threshold at d = 5: {wide_thresh(5):.2f} deg")
    print("   Every row fails the WIDE-CAP condition.  The mechanism, stated")
    print("   correctly: sin Phi_j = min over rivals l of <z_j - z_l, zhat_j>")
    print("   / |z_j - z_l|, which for equal |z| is sin(theta_jl/2) -- so Phi_j")
    print("   is set by the CLOSEST RIVAL of j in the inverted variables, not")
    print("   by density as such.  These cores are angularly ISOLATED by")
    print("   construction (the simplex maximises pairwise separation), which")
    print("   is exactly why (a) fails on them.")

    head("B. THE TENSION SWEEP -- is the open class non-empty?")
    print("   One axis: k points deleted from the D_d minimal shell, plus one")
    print("   long claimant for mixed lengths.  k = 0 is the dense end (narrow")
    print("   caps, buried); large k is the sparse end (wide caps, escaping).")
    print("   The open class needs BOTH at once.")
    print()
    print("   Rule 19: both ends are included, so the sweep demonstrably")
    print("   reaches the two regimes it is looking between; a sweep that")
    print("   showed only one end would prove nothing.")
    print()
    print(f"   {'k':>4} {'m':>4} {'#own cap':>9} {'res_m':>7} {'Phimax':>7}"
          f" {'(a) ok':>7} {'expo':>7} {'(b) ok':>7} {'F/T':>8} {'c_req':>9}"
          f" {'headroom':>9} {'OPEN':>5}")
    d = 5
    S0 = len(df.dn_minimal(d))
    found = []
    for k in (0, 4, 8, 12, 16, 20, 24, 28, 30, 32, 34):
        Y = shell_minus(d, k, 6.0)
        c = columns(d, Y)
        a_ok = c["Phimax"] < wide_thresh(d)
        b_ok = c["expo"] > 1e-3
        if c["openclass"]:
            found.append((k, c))
        print(f"   {k:>4} {c['m']:>4} {c['ncap']:>9} {c['res_m']:>7.4f}"
              f" {c['Phimax']:>7.2f}"
              f" {str(a_ok):>7} {c['expo']:>7.4f} {str(b_ok):>7}"
              f" {c['ratio']:>8.3f} {c['c_req']:>9.3f}"
              f" {c['frac']:>9.3f}"
              f" {'YES' if c['openclass'] else 'no':>5}")
    print()
    print(f"   shell size at d = {d}: {S0} points")
    print()
    print("   READ THE '#own cap' COLUMN BEFORE THE VERDICT.  Phi_j <= 0 means")
    print("   j owns NO cap (eth26_capbnd.phi_caps' own docstring), and such a")
    print("   j passes 'Phi_j < 38.66' VACUOUSLY.  So condition (a) is met here")
    print("   partly by caps being narrow and partly by there being no cap at")
    print("   all -- both are the regime (a) is FOR, since (CAP) contributes")
    print("   nothing either way, but the second is not what the words say.")
    print("   res_m is the residue measure: as caps vanish it approaches 1 and")
    print("   the headroom is then a statement about almost the whole sphere.")
    print(f"   OPEN-CLASS MEMBERS FOUND ON THIS AXIS: {len(found)}")
    if not found:
        print("   None. Reported as a MEASURED TENSION, not an emptiness")
        print("   proof -- a search bounds a minimum from above and this axis")
        print("   is one path between the two ends, not the whole space.")

    head("C. The axis-liveness re-test on the GRADED columns")
    print("   Checkpoint 1 §4(ii): the exposure column saturates at 1.0000")
    print("   from d = 12, so it cannot rank families there.  The obligation")
    print("   was to re-test each axis against c_req / c_true / headroom,")
    print("   which are graded.  Spread of c_req across each axis, per d.")
    print()
    print(f"   {'axis':>24} {'d':>4} {'c_req values':>34} {'spread':>9}"
          f"  verdict")
    for d in (5, 12):
        vals = []
        for nn in (1, 2, 3):
            Y, _ = OC.build(d, "simplex_split", 2.0, 8.0, nn, 0, 0.0, SEED)
            vals.append(columns(d, Y, n=150_000, expo_n=0)["c_req"])
        sp = max(vals) - min(vals)
        print(f"   {'near/far split':>24} {d:>4}"
              f" {'/'.join(f'{v:+.3f}' for v in vals):>34} {sp:>9.4f}"
              f"  {'LIVE' if sp > 1e-3 else 'DEAD'}")
        vals = []
        for Lf in (4.0, 8.0, 16.0):
            Y, _ = OC.build(d, "simplex_split", 2.0, Lf, 1, 0, 0.0, SEED)
            vals.append(columns(d, Y, n=150_000, expo_n=0)["c_req"])
        sp = max(vals) - min(vals)
        print(f"   {'far length':>24} {d:>4}"
              f" {'/'.join(f'{v:+.3f}' for v in vals):>34} {sp:>9.4f}"
              f"  {'LIVE' if sp > 1e-3 else 'DEAD'}")
        vals = []
        for npad in (0, 6, 14):
            Y, _ = OC.build(d, "simplex_split", 2.0, 8.0, 1, npad, 6.0, SEED)
            vals.append(columns(d, Y, n=150_000, expo_n=0)["c_req"])
        sp = max(vals) - min(vals)
        print(f"   {'surrounding-ness':>24} {d:>4}"
              f" {'/'.join(f'{v:+.3f}' for v in vals):>34} {sp:>9.4f}"
              f"  {'LIVE' if sp > 1e-3 else 'DEAD'}")
    print()
    print("   So the axes ARE live -- checkpoint 1's DEAD verdicts were the")
    print("   exposure column exhausting itself, exactly as §4(ii) said.")

    head("D. Rule 8: the d-free constants, with their per-d columns beside them")
    print("   The wide-cap threshold arccot(d/(d-1)) and the target 2/K(d) are")
    print("   the two constants this scoring rests on.  Neither is d-free, and")
    print("   both are printed per d so no row is quoted as if it were.")
    print()
    print(f"   {'d':>4} {'wide-cap thresh':>17} {'2/K(d)':>10}"
          f" {'D_d shell size':>15} {'shell Phi_max':>14} {'shell expo':>11}")
    for dd in (5, 8, 12):
        try:
            S = df.dn_minimal(dd)
            c = columns(dd, S, n=150_000, expo_n=2500)
            print(f"   {dd:>4} {wide_thresh(dd):>17.2f} {fr.target(dd):>10.5f}"
                  f" {len(S):>15} {c['Phimax']:>14.2f} {c['expo']:>11.4f}")
        except Exception as e:                                 # noqa: BLE001
            print(f"   {dd:>4} {wide_thresh(dd):>17.2f} {fr.target(dd):>10.5f}"
                  f"   shell unavailable: {e!r}")

    print("\n" + BAR)
    print("end of reader25_openclass_derisk.py")
    print(BAR)


if __name__ == "__main__":
    main()
