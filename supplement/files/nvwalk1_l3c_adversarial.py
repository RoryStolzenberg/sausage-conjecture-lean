#!/usr/bin/env python3
r"""nvwalk1 step 3: widen the CAPPED search behind ETH3's d >= 6 (L3-C) rows.

Agent nvwalk1, 2026-08-22.  Registered at
chain/registry.d/nonvertex-cell-rebuild--nvwalk1.md (step 3 section) BEFORE
this file's first line.  Namespace chain/nvwalk1_*.  nice 10 (rule 18).

THE QUESTION, AND WHY IT IS NOT OPTIONAL.  Step 2 established that the only
instrument reaching commission 3's walk target is Prop 4.1 [proof] + (L3-C),
and that ETH3-ATTACK-notes.md sec 4.3's refutation of (L3-C) is a d = 5 fact:
its own committed table clears at d = 6 (ratio 1.0454 at the binding 41.41 deg)
and d = 8 (1.4637).  The commission's range is d in [6, 41].

But ETH3's d >= 6 evidence is SIX rows, one greedy maximal code each, grown at
    maximal_code(d, cos_max, rng, tries=120000, kmax=4000).
`tries` is a CAPPED SEARCH PARAMETER.  (L3-C) is a UNIVERSAL statement, so its
evidence is asymmetric: one sub-target code refutes it, and any number of
above-target codes establish nothing.  A cap on the search is therefore a cap
on the only kind of evidence that can move the verdict.  Rule 19's
capped-parameter clause and section F's capped-sweep entry both say a reading
taken inside a cap can point the wrong way, and sigma1x's finding (ii) -- one
docket item earlier -- is this exact shape: "its own first sweep was overturned
by widening k and seeds".

So: widen `tries` by more than an order of magnitude, run several independent
seeds, and take the MINIMUM over seeds, because the minimum is the only
statistic that can refute a universal statement.

WHAT WOULD BE A KILL.  Any (d >= 6, separation) row whose value + 3 s.e. falls
below 2/K(d) refutes (L3-C) at that dimension and CLOSES the route step 2
opened.  That outcome is a full result and is reported as such.

WHAT WOULD NOT BE A RESULT.  Rows staying above target establish nothing about
(L3-C).  They bound the class infimum from above.  The file says so in G4 and
the phrase used throughout is "NOT REFUTED", never "holds".

RULE 19 -- THE PARAMETER MUST BE SHOWN TO MOVE THE OBJECT.  The achieved code
size k is printed at every (tries, seed).  If widening `tries` does not raise
k, the greedy search was already saturated at ETH3's cap and this run measured
nothing -- which the file states in those words rather than printing a clean
table.

RULE 19 -- ORIENTATION, WITH A LIVE CONTROL.  d = 5 at cos_max = 0.75 is run
every time and MUST come out VIOLATED.  A run in which the d = 5 control clears
has a broken or inverted comparison and the file refuses a verdict.

CAPPED / held, beside the varied: VARIED are `tries` (120k -> 3M, i.e. 25x) and
the seed (five per row).  HELD are the code MODEL (greedy random growth, seeded
with +-e_1 -- ETH3's own generator, imported read-only) and the sample count.
So this run widens ETH3's search inside ETH3's search FAMILY; it is not an
independent construction, and a code family greedy growth cannot reach is not
represented here (rule 20).
"""
import math
import os
import subprocess
import sys

import numpy as np

HERE = "<work>"
sys.path.insert(0, HERE)

import eth3_profile as E3                                        # read-only

BAR = "=" * 78

# ETH3's committed values, for the k-and-value comparison (its cap).
ETH3_COMMITTED = {
    (5, 0.75): (76, 1.735411, 0.9256),
    (5, 0.70): (55, 1.940047, 1.0347),
    (6, 0.75): (142, 2.129614, 1.0454),
    (6, 0.70): (98, 2.440953, 1.1982),
    (6, 0.65): (66, 2.947853, 1.4470),
    (8, 0.75): (425, 3.407742, 1.4637),
    (8, 0.70): (242, 4.429205, 1.9024),
}
ETH3_TRIES = 120000
WIDE_TRIES = 3000000                      # 25x ETH3's cap
NSEEDS = 5
NSAMP = 1500000

# (d, cos_max) rows.  d = 5 at 0.75 is the LIVE CONTROL.
ROWS = [(5, 0.75), (5, 0.70), (6, 0.75), (6, 0.70), (6, 0.65),
        (8, 0.75), (8, 0.70)]


def enginehash():
    out = subprocess.run(
        [sys.executable, os.path.join(HERE, "microcheck1_enginehash.py"),
         os.path.abspath(__file__)],
        capture_output=True, text=True)
    return out.stdout.rstrip("\n")


def l3c_functional(V, d, nsamp, rng, batch=None):
    """Step 2's implementation verbatim -- already anchored EXACT against all
    eighteen committed rows of chain/eth3_near_results.txt, so any disagreement
    with ETH3 below is attributable to the SEARCH and not to the evaluator."""
    if batch is None:
        batch = int(min(200000, max(2000, 20000000 // max(1, len(V)))))
    tot = tot2 = 0.0
    n = 0
    nzero = 0
    while n < nsamp:
        m = min(batch, nsamp - n)
        U = E3.sphere(m, d, rng)
        A = (U @ V.T).max(axis=1)
        pos = A > 0.0
        nzero += int((~pos).sum())
        Ac = np.clip(A, 0.0, 1.0)
        hh = 1.0 / np.maximum(Ac, np.sqrt(np.maximum(1.0 - Ac * Ac, 0.0)))
        val = np.where(pos, hh ** d, 2.0 ** (d / 2.0))
        tot += val.sum()
        tot2 += (val * val).sum()
        n += m
    mean = tot / n
    se3 = 3.0 * math.sqrt(max(tot2 / n - mean * mean, 0.0) / n)
    return mean, se3, nzero / n


def verdict(value, se3, tgt):
    """THE MARGIN ROUTINE.  Tested inequality, in words: 'the (L3-C) functional
    at this code is GREATER THAN OR EQUAL TO the target 2/K(d)'."""
    if value - se3 >= tgt:
        return "CLEARS"
    if value + se3 < tgt:
        return "VIOLATED"
    return "INCONCLUSIVE"


def main():
    print("STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- nvwalk1, "
          "2026-08-22.")
    print("Widening the capped greedy search behind ETH3-ATTACK-notes.md sec "
          "4.3's d >= 6")
    print("(L3-C) rows.  Consumed by chain/nvwalk1_NVWALK.md section 5.")
    print()
    print("### generator: chain/nvwalk1_l3c_adversarial.py")
    print("### invocation (FULL -- the script takes no flags):")
    print("###   nice -n 10 python3 -u chain/nvwalk1_l3c_adversarial.py")
    print("### VARIED: tries 120000 -> 3000000 (25x); 5 independent seeds per "
          "row")
    print("### HELD:   the code MODEL (eth3_profile._grow_code, greedy random "
          "growth")
    print("###         seeded with +-e_1), nsamp = 1500000, kmax = 20000")
    print(enginehash())
    print()

    print(BAR)
    print("G0  RULE 19 -- ORIENTATION")
    print(BAR)
    print("  TESTED INEQUALITY, IN WORDS: 'the (L3-C) functional at this code")
    print("  is GREATER THAN OR EQUAL TO the target 2/K(d)'.")
    print("  LIVE CONTROL: d = 5 at cos_max = 0.75 is a committed VIOLATION")
    print("  (ETH3 sec 4.3, 1.7354 vs T(5) = 1.8750).  It is run below and")
    print("  must come out VIOLATED, or this file refuses a verdict.")
    print("  Synthetic plants on the routine itself:")
    for name, v, s, t, want in [("value 5 vs target 0", 5.0, 1e-3, 0.0,
                                 "CLEARS"),
                                ("value 5 vs target 1e9", 5.0, 1e-3, 1e9,
                                 "VIOLATED")]:
        got = verdict(v, s, t)
        print("    %-24s -> %-10s (want %s) %s"
              % (name, got, want, "OK" if got == want else "GATE FAILS"))
        if got != want:
            print("  *** REFUSING A VERDICT: margin routine orientation "
                  "unproven.")
            print("\n### done")
            return
    print()

    print(BAR)
    print("G1  THE WIDENED SEARCH")
    print(BAR)
    print("  For each (d, cos_max): ETH3's committed row, then %d independent"
          % NSEEDS)
    print("  seeds at tries = %d (%.0fx ETH3's cap), each evaluated at %d"
          % (WIDE_TRIES, WIDE_TRIES / ETH3_TRIES, NSAMP))
    print("  samples.  The reported statistic is the MINIMUM over seeds,")
    print("  because a universal statement is refuted by one code and")
    print("  confirmed by none.")
    print()

    results = {}
    ksat = []
    for (d, cmax) in ROWS:
        tgt = E3.target(d)
        kref, vref, rref = ETH3_COMMITTED[(d, cmax)]
        sep = math.degrees(math.acos(cmax))
        print("  --- d = %d   sep = %.2f deg   cos_max = %.2f   "
              "target = %.6f ---" % (d, sep, cmax, tgt))
        print("      ETH3 committed (tries = %d): k = %d, value = %.6f, "
              "ratio = %.4f" % (ETH3_TRIES, kref, vref, rref))
        best = None
        kmax_seen = 0
        for s in range(NSEEDS):
            rng = np.random.default_rng([0x27A1C, d, int(cmax * 100), s])
            V = E3.maximal_code(d, cmax, rng, tries=WIDE_TRIES, kmax=20000)
            mean, se3, pz = l3c_functional(V, d, NSAMP, rng)
            kmax_seen = max(kmax_seen, len(V))
            vd = verdict(mean, se3, tgt)
            print("      seed %d : k = %5d   value = %10.6f  3se = %8.6f  "
                  "ratio = %7.4f  %s"
                  % (s, len(V), mean, se3, mean / tgt, vd))
            if best is None or mean < best[1]:
                best = (len(V), mean, se3, vd)
        results[(d, cmax)] = (best, kref, vref, kmax_seen, tgt)
        ksat.append((d, cmax, kref, kmax_seen))
        print("      MIN over seeds: k = %d, value = %.6f, ratio = %.4f -> %s"
              % (best[0], best[1], best[1] / tgt, best[3]))
        print("      k grew %d -> %d  (%+d, %+.1f %%)"
              % (kref, kmax_seen, kmax_seen - kref,
                 100.0 * (kmax_seen - kref) / kref))
        print()

    # ------------------------------------------------- did the knob move?
    print(BAR)
    print("G2  RULE 19 -- DID WIDENING `tries` MOVE THE OBJECT?")
    print(BAR)
    print("  If the greedy search was already saturated at ETH3's cap, this")
    print("  run measured nothing and no row below is evidence about the cap.")
    print()
    print("    %4s %9s %10s %10s %10s" % ("d", "cos_max", "k @ 120k",
                                          "k @ 3M", "growth"))
    moved = False
    for (d, cmax, kref, kseen) in ksat:
        print("    %4d %9.2f %10d %10d %9.1f %%"
              % (d, cmax, kref, kseen, 100.0 * (kseen - kref) / kref))
        if kseen > kref:
            moved = True
    print()
    if not moved:
        print("  *** THE PARAMETER DID NOT MOVE THE ACHIEVED CODE SIZE AT ANY")
        print("  *** ROW.  The greedy search was already saturated at ETH3's")
        print("  *** cap, so this run cannot report anything about the cap and")
        print("  *** REFUSES A VERDICT on whether widening it would matter.")
    else:
        print("  The code sizes moved, so the widened search reached codes")
        print("  ETH3's cap did not, and the rows above are evidence about")
        print("  the cap rather than a repetition of it.")
    print()

    # ------------------------------------------------- control
    print(BAR)
    print("G3  THE LIVE CONTROL, AND THE VERDICT")
    print(BAR)
    (best5, kref5, vref5, ks5, tgt5) = results[(5, 0.75)]
    print("  CONTROL  d = 5, 41.41 deg: min over seeds = %.6f +- %.6f against"
          % (best5[1], best5[2]))
    print("           T(5) = %.6f  ->  %s" % (tgt5, best5[3]))
    if best5[3] != "VIOLATED":
        print("  *** REFUSING A VERDICT: the control did not reproduce a")
        print("  *** committed violation, so the comparison is not trustworthy.")
        print("\n### done")
        return
    print("  The control fires: the routine detects the committed d = 5")
    print("  refutation with the sign the verdicts below use.")
    print()
    print("  d >= 6 ROWS -- the commission's range:")
    kills = []
    for (d, cmax) in ROWS:
        if d < 6:
            continue
        (best, kref, vref, kseen, tgt) = results[(d, cmax)]
        print("    d = %d  sep %.2f deg : min value %.6f +- %.6f, ratio %.4f "
              "-> %s" % (d, math.degrees(math.acos(cmax)), best[1], best[2],
                         best[1] / tgt, best[3]))
        if best[3] == "VIOLATED":
            kills.append((d, cmax, best[1], tgt))
    print()
    if kills:
        print("  *** (L3-C) IS REFUTED AT d >= 6 BY THIS RUN. ***")
        for (d, cmax, v, t) in kills:
            print("      d = %d, sep %.2f deg: %.6f < %.6f"
                  % (d, math.degrees(math.acos(cmax)), v, t))
        print("  The Prop 4.1 + (L3-C) route to the walk target is CLOSED, and")
        print("  ETH3's dimension-free conclusion is right after all -- its")
        print("  d >= 6 rows were an artifact of its search cap.")
    else:
        print("  NO ROW AT d >= 6 FALLS BELOW TARGET under a %.0fx wider search."
              % (WIDE_TRIES / ETH3_TRIES))
        print("  (L3-C) at d >= 6 is NOT REFUTED -- see G4 for what that is")
        print("  and is not.")
    print()

    print(BAR)
    print("G4  RULE 20 -- THE ASYMMETRY, STATED SO THE TABLE IS NOT MISREAD")
    print(BAR)
    print("  (L3-C) is UNIVERSAL over codes with pairwise inner product <= 3/4.")
    print("  Every number above is an evaluation at a PARTICULAR code, so:")
    print("    * a row BELOW target REFUTES (one counterexample suffices);")
    print("    * a row ABOVE target ESTABLISHES NOTHING.  It fails to refute.")
    print("  The correct sentence for a clean d >= 6 table is therefore")
    print("  '(L3-C) at d >= 6 is NOT REFUTED by the searches run so far',")
    print("  and never '(L3-C) holds at d >= 6'.")
    print()
    print("  WHAT THIS SEARCH COULD NOT SEE.  One code MODEL: greedy random")
    print("  growth seeded with +-e_1 (eth3_profile._grow_code, ETH3's own).")
    print("  A structured code -- a lattice shell, a Delsarte-extremal")
    print("  configuration, a code built to minimise this functional rather")
    print("  than to maximise cardinality -- is a different family and is not")
    print("  represented here.  At d = 5 greedy growth happened to be enough")
    print("  to refute; that is a fact about d = 5, not a licence.")
    print()
    print("### done")


if __name__ == "__main__":
    main()
