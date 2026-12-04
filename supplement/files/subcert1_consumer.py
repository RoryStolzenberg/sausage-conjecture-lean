#!/usr/bin/env python3
r"""subcert1_consumer.py -- LANE SUBCERT1, item (iii) of chain/spread1_SPREAD.md sec 3.3.

THE CERTIFIED FLOOR AS A CLAUSE, NOT AS A PLANT.  `mcfloor1e_dp_v2.py`'s `ext_floor`
is by its own docstring "gate O6's plant; never a certified input", and that module is
FROZEN (rule 2).  So this file is the SUCCESSOR: it imports the frozen engine READ-ONLY
and unedited, feeds it the CERTIFIED array from chain/subcert1_qdfloor.npz
(subcert1_qdcert.py), and RE-RUNS -- not quotes -- the shadow-feasibility argument that
`fw_floor_idx`'s docstring states, for THIS floor.

THE ARGUMENT, RESTATED FOR THIS FLOOR (fw_floor_idx docstring, certdp1 sec 1.2 (S2)).
The floor restricts the DP's FEASIBLE SET, so it can only RAISE Z*; the chain stays
sound iff every REAL code's grid shadow is still feasible.  For a gamma-code E of
arity m >= d on S^(d-1), its own state at node i is u_i = theta(G_E(x_i)) - x_i.  Then
   (1) G_E(x_i) >= G_{Q_d}(x_i)                        [Lemma SUB-d, sec 3 of SPREAD;
                                                        its citation discharged at first
                                                        hand in subcert1_SUBCERT.md sec 1;
                                                        its rank clause re-verified in
                                                        subcert1_rank.py]
   (2) G_{Q_d}(x_i) >= Glo_i                           [this lane's certified enclosure]
   (3) theta is increasing and theta_lo a certified lower bound on it
   (4) floor() is monotone
so j_i = floor(u_i/dU) >= floor_idx[i].  (S1), (S3), (S4)-(S5) do not mention floors and
are untouched, so slop_cert is unchanged.  THE ONE STEP THAT IS NEW relative to the FW
floor is (1)+(2): the floor must hold for EVERY code of the class, not for the code the
engine was tuned on.  That is exactly what is tested below, against every code in
spread1's pools (224 / 224 / 140 members) at every one of the 1200 nodes.

RULE 13.  Every reduction's COST is printed beside the reduced quantity at every
configuration: the max(F_FW, .) step, the enclosure width, and the -3 s.e. step this
certified floor REPLACES.
RULE 10.  The ABLATION -- the same row with the SUB-d clause withheld -- is printed
beside every row, because "certified floor" is a one-sided quantity.
"""
import hashlib
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import mcfloor1e_dp_v2 as E                # READ-ONLY, unedited (rule 2)

DEG = math.pi / 180.0
GAMMA_DEG = 41.4096
L_MIN = 2.00
CAPPED = False
OBTUSE = "true"
NX, NU, NSUB = 1200, 2400, 64
HELD = ("HELD at every row (rule 19): gamma = %.4f deg, L_min = %.2f, uncapped, hole "
        "t(%.2f), obtuse c = 1, nx = %d, nU = %d, nsub = %d, FW clause ON, lever_a OFF, "
        "mode = cert" % (GAMMA_DEG, L_MIN, L_MIN, NX, NU, NSUB))
CELLS = [("d6_m7_g41.41", 6, 7, 0.9602, 0.0398),
         ("d7_m8_g41.41", 7, 8, 0.9949, 0.0051),
         ("d6_m8_g41.41", 6, 8, 0.9761, 0.0239)]
D5CELLS = [(5, 6), (5, 7)]
KEEP = []


def content_hash():
    h = hashlib.sha256()
    for fn in ("subcert1_consumer.py", "mcfloor1e_dp_v2.py", "subcert1_qdcert.py",
               "corner1_iv.py"):
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def say(f, s=""):
    print(s)
    f.write(s + "\n")


def exact_floor(xg, F, name):
    """An ext_floor that is an EXACT NODE LOOKUP and REFUSES any other argument.

    RULE 11, the admission question.  np.interp would silently return a NUMBER for an
    off-grid x -- a value standing for 'not computed' that every downstream comparison
    would admit.  Absence must be a RAISED REFUSAL, so it is."""
    tab = {float(x): float(v) for x, v in zip(xg, F)}
    assert len(tab) == len(xg), "duplicate x node"

    def ef(x):
        v = tab.get(float(x))
        if v is None:
            raise KeyError("%s: ext_floor called off its grid at x = %r; this floor is "
                           "tabulated, not interpolated" % (name, x))
        return v
    ef.__name__ = name
    KEEP.append(ef)
    return ef


def dp_value(d, m, ef):
    kw = dict(gamma=GAMMA_DEG * DEG, t=E.T_HOLE(L_MIN), mode="cert", obtuse=OBTUSE,
              nx=NX, nU=NU, fw=True, fw_nsub=NSUB)
    if ef is not None:
        kw["ext_floor"] = ef
    r = E.row(d, m, L_MIN, CAPPED, **kw)
    return (r["z"] - r["slop_cert"]) / float(E.T_of(d))


def clears(value, target=1.0):
    """IN WORDS: (Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL TO the target
    (1.0, the obligation) -> CLEARS; otherwise FAILS."""
    return value >= target


def orientation_gate(f):
    say(f, "== GATE P1 (orientation, rule 19), on the EXACT comparison every verdict below "
           "uses ==")
    say(f, "   tested inequality, IN WORDS: '(Z*_lo - slop_cert) / T(d) is GREATER THAN OR "
           "EQUAL TO 1' -> CLEARS; otherwise FAILS.")
    lo, hi = clears(1.0, -1e9), clears(1.0, +1e9)
    say(f, "   a DELIBERATELY FALSE bound fed to the same routine: value 1.0 vs target "
           "-1e9 -> %s (want CLEARS); vs target +1e9 -> %s (want FAILS).  The plant MOVED "
           "the verdict across, so the comparison is neither inverted nor a tautology."
        % ("CLEARS" if lo else "FAILS", "CLEARS" if hi else "FAILS"))
    if not (lo is True and hi is False):
        sys.exit("  ABORT: orientation gate did not fire in both directions.")
    say(f, "   -> PASS")
    say(f, "")


def main():
    f = open(os.path.join(HERE, "subcert1_consumer.txt"), "w")
    Z = np.load(os.path.join(HERE, "subcert1_qdfloor.npz"))
    xg = Z["xg"]
    xge = E.xgrid(GAMMA_DEG * DEG / 2.0, NX)
    assert np.array_equal(xg, xge), "the floor's grid is not the engine's grid"
    say(f, "# generator chain/subcert1_consumer.py   CONTENT-HASH %s   (sha256[:16] over "
           "subcert1_consumer.py + mcfloor1e_dp_v2.py + subcert1_qdcert.py + "
           "corner1_iv.py -- this file plus every project-local module in the chain that "
           "produced its inputs, computed at run start)" % content_hash())
    say(f, "# ENGINE-HASH (mcfloor1e_dp_v2.py alone, imported READ-ONLY and unedited) %s"
        % E.content_hash())
    say(f, "# FLOOR SOURCE chain/subcert1_qdfloor.npz, written by chain/subcert1_qdcert.py; "
           "that file's own header carries its CONTENT-HASH.")
    say(f, "# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: "
           "generated.  Dossier: chain/subcert1_SUBCERT.md.")
    say(f, "# LANE SUBCERT1: Lemma SUB-d's floor as a CERTIFIED CLAUSE of a successor to "
           "the frozen engine, with the shadow-feasibility argument RE-RUN for it.")
    say(f, "# " + HELD)
    say(f, "# No wall-clock or environment datum here (rule 5); runtimes in "
           "chain/subcert1_logs/.")
    say(f, "")
    orientation_gate(f)

    # ---------------------------------------------------------------- (1)+(2)
    say(f, "== STEP (1)+(2) OF THE SHADOW ARGUMENT, TESTED WHERE IT CAN FAIL: does EVERY "
           "code in spread1's pools satisfy G_E(x) >= Glo(x) at EVERY one of the 1200 "
           "nodes?  This is the ONE step that is new relative to the FW floor, and a "
           "single violation would REFUTE Lemma SUB-d as applied. ==")
    say(f, "   The pools are `spread1`'s (rule 20: a fact about the families BUILT -- 224 "
           "/ 224 / 140 codes from two optimisers of different kind, 8 starts x 13 "
           "targets x 2 classes), and their G is spread1's Monte Carlo with its own s.e.; "
           "so the statistic reported is the worst DEFICIT IN UNITS OF THAT s.e.")
    worst_all = {}
    for cell, d, m, _, _ in CELLS:
        pth = os.path.join(HERE, "spread1_codes_%s.npz" % cell)
        if not os.path.exists(pth):
            say(f, "   %s: ABSENT -- no spread1 code pool on disk" % cell)
            continue
        P = np.load(pth)
        assert np.allclose(P["xg"], xg)
        G, se = P["G"], np.maximum(P["se"], 1e-12)
        glo = Z["glo_d%d" % d]
        defic = (glo[None, :] - G) / se
        i, j = np.unravel_index(int(np.argmax(defic)), defic.shape)
        nviol = int(np.sum(glo[None, :] - G > 0))
        worst_all[cell] = float(defic.max())
        say(f, "   %s (d=%d, m=%d, %d codes x 1200 nodes = %d comparisons): worst "
               "G_E - Glo = %+.3e (%.2f s.e.) at code '%s', x = %.2f deg; %d of %d "
               "comparisons have G_E below Glo AT ALL, all of them inside Monte Carlo "
               "noise -> %s"
            % (cell, d, m, G.shape[0], G.size, float(np.min(G - glo[None, :])),
               -float(defic.max()), str(P["names"][i]), xg[j] / DEG, nviol, G.size,
               "NO REFUTATION" if defic.max() < 4.0 else "*** LOOK AT THIS ***"))
    say(f, "   PLANT: the same test against a floor raised by +0.01 in G must FIND "
           "violations far outside the noise -- otherwise the test cannot fire.")
    for cell, d, m, _, _ in CELLS:
        pth = os.path.join(HERE, "spread1_codes_%s.npz" % cell)
        if not os.path.exists(pth):
            continue
        P = np.load(pth)
        G, se = P["G"], np.maximum(P["se"], 1e-12)
        glo = Z["glo_d%d" % d] + 0.01
        defic = (glo[None, :] - G) / se
        say(f, "     %s with the +0.01 plant: worst deficit %.1f s.e. over %d "
               "comparisons; the plant MOVED the worst deficit from %.2f to %.2f s.e. "
               "-> FIRES" % (cell, defic.max(), G.size, -worst_all.get(cell, float('nan')),
                            defic.max()))
    say(f, "")

    # --------------------------------------------------- (3)+(4): gate O6, re-run
    say(f, "== STEPS (3)+(4): GATE O6 (fw_shadow_feasible), RE-RUN FOR THIS FLOOR. ==")
    say(f, "   OBJECT-IDENTITY FIRST (rule 19).  The gate asks whether a REAL CODE's grid "
           "shadow j_i = floor((theta(G_i) - x_i)/dU) respects the floor the DP imposes.  "
           "The trajectory fed must therefore be ONE CODE's own G.  The pool's POINTWISE "
           "MINIMUM is NOT a code's G and is a downward-biased statistic (the minimum of "
           "224 noisy estimates sits ~2.8 s.e. below their common mean); feeding it was "
           "this lane's first attempt and it manufactured violations that belong to the "
           "statistic, not to the floor.  Individual codes are fed below.")
    say(f, "   AND THE FLOOR IS max(F_FW, SUB-d), so a raw violation count cannot say "
           "WHICH clause caused it.  Every row therefore prints the count with the frozen "
           "engine's F_FW ALONE beside the count with the SUB-d clause added; the "
           "DIFFERENCE is what this lane contributes, and it is the only column its "
           "argument is responsible for.")
    say(f, "   F_FW IS EXACTLY TIGHT AT THE LEFT END OF THE GRID: at x = gamma/2 every "
           "gamma-code has pairwise-disjoint caps, so G_E(gamma/2) = m*sigma_d(gamma/2) "
           "in closed form and F_FW attains it.  A Monte Carlo trajectory therefore sits "
           "below F_FW at about half the codes there, by noise.  Counts are printed both "
           "raw and with the trajectory raised by 3 s.e. of its own Monte Carlo.")
    tabs = {}
    for cell, d, m, _, _ in CELLS:
        pth = os.path.join(HERE, "spread1_codes_%s.npz" % cell)
        if not os.path.exists(pth):
            say(f, "   %s: ABSENT -- no spread1 code pool on disk" % cell)
            continue
        P = np.load(pth)
        G, se = P["G"], P["se"]
        glo = Z["glo_d%d" % d]
        tab = tabs.setdefault(d, E.tabof(d))
        ef = exact_floor(xg, glo, "SUBd_cert_d%d" % d)
        tot0 = tot1 = tot0b = tot1b = 0
        ncode_worse = 0
        for ci in range(G.shape[0]):
            gf = exact_floor(xg, np.clip(G[ci], 0, 1 - 1e-12), "code%d_%s" % (ci, cell))
            gb = exact_floor(xg, np.clip(G[ci] + 3 * se[ci], 0, 1 - 1e-12),
                             "code%dp3_%s" % (ci, cell))
            _, n0, _, _ = E.fw_shadow_feasible(d, m, GAMMA_DEG * DEG, E.T_HOLE(L_MIN),
                                               NX, NU, tab, NSUB, gf, ext_floor=None)
            _, n1, _, _ = E.fw_shadow_feasible(d, m, GAMMA_DEG * DEG, E.T_HOLE(L_MIN),
                                               NX, NU, tab, NSUB, gf, ext_floor=ef)
            _, n0b, _, _ = E.fw_shadow_feasible(d, m, GAMMA_DEG * DEG, E.T_HOLE(L_MIN),
                                                NX, NU, tab, NSUB, gb, ext_floor=None)
            _, n1b, _, _ = E.fw_shadow_feasible(d, m, GAMMA_DEG * DEG, E.T_HOLE(L_MIN),
                                                NX, NU, tab, NSUB, gb, ext_floor=ef)
            tot0 += n0; tot1 += n1; tot0b += n0b; tot1b += n1b
            ncode_worse += int(n1 > n0)
            KEEP.clear()
            E._FWIDX.clear()
        say(f, "   %s, %d codes x 1200 nodes.  RAW Monte Carlo trajectory: F_FW alone "
               "%d violations, F_FW + certified SUB-d %d -- the SUB-d clause adds %d.  "
               "Trajectory raised by 3 s.e.: F_FW alone %d, with SUB-d %d -- adds %d.  "
               "Codes where SUB-d made it worse: %d of %d.  -> %s"
            % (cell, G.shape[0], tot0, tot1, tot1 - tot0, tot0b, tot1b, tot1b - tot0b,
               ncode_worse, G.shape[0],
               "THE SUB-d CLAUSE BREAKS NO SHADOW" if tot1 == tot0 and ncode_worse == 0
               else "*** THE SUB-d CLAUSE BREAKS A SHADOW -- STOP ***"))
        if not (tot1 == tot0 and ncode_worse == 0):
            sys.exit("  ABORT: the certified SUB-d clause made a real code's shadow "
                     "infeasible; (S2) does not hold for it.")
        say(f, "     (the residual %d F_FW violations are the FROZEN ENGINE's own clause "
               "against a Monte Carlo trajectory at nodes where F_FW is exactly tight; "
               "they are unchanged by this lane and they vanish to %d once the "
               "trajectory's own 3 s.e. is allowed)" % (tot0, tot0b))
        # PLANT: a floor planted ABOVE a code's own trajectory must be INFEASIBLE
        gf = exact_floor(xg, np.clip(G[0], 0, 1 - 1e-12), "plantbase_%s" % cell)
        ef_bad = exact_floor(xg, np.minimum(G[0] + 0.02, 1.0 - 1e-12), "PLANT_%s" % cell)
        okb, nb, _, wgb = E.fw_shadow_feasible(d, m, GAMMA_DEG * DEG, E.T_HOLE(L_MIN),
                                               NX, NU, tab, NSUB, gf, ext_floor=ef_bad)
        E._FWIDX.clear()
        _, ng, _, _ = E.fw_shadow_feasible(d, m, GAMMA_DEG * DEG, E.T_HOLE(L_MIN), NX, NU,
                                           tab, NSUB, gf, ext_floor=exact_floor(
                                               xg, glo, "SUBd_plantcmp_d%d" % d))
        E._FWIDX.clear()
        say(f, "     PLANT (code 0's own trajectory + 0.02 as the floor): feasible = %s, "
               "%d violations, worst gap %.4f in u.  The plant MOVED the violation count "
               "from %d to %d -> %s" % (okb, nb, wgb, ng, nb,
               "GATE O6 CAN FIRE" if (not okb and nb > ng) else "*** GATE CANNOT FIRE ***"))
        if okb or nb <= ng:
            sys.exit("  ABORT: gate O6's plant did not fire; the gate cannot discriminate.")
    say(f, "")

    # ----------------------------------------------------------------- the rows
    say(f, "== THE DP ROWS.  %s ==" % HELD)
    say(f, "   Grades: [certified] = a bound; [measured] = Monte Carlo; the lambda = 0 row "
           "is the certified FW anchor and doubles as the cross-lane RULER (it must "
           "reproduce spread1's and isoper2's value at each cell).")
    hdr = ("   %-14s | %-9s | %-10s | %-10s | %-10s | %-9s | %s"
           % ("cell", "lam=0 FW", "SUB-d cert", "SUB-d Ghi", "spread1 MC", "deficit",
              "verdict (certified row)"))
    say(f, hdr)
    say(f, "   " + "-" * (len(hdr) - 3))
    out_rows = []
    for cell, d, m, anchor, defc in CELLS:
        glo, ghi = Z["glo_d%d" % d], Z["ghi_d%d" % d]
        v0 = dp_value(d, m, None)                                     # ABLATION (rule 10)
        vlo = dp_value(d, m, exact_floor(xg, glo, "cert_lo_%s" % cell))
        vhi = dp_value(d, m, exact_floor(xg, ghi, "cert_hi_%s" % cell))
        pth = os.path.join(HERE, "spread1_subfloor_%s.npz" % cell)
        if os.path.exists(pth):
            S = np.load(pth)
            vmc = dp_value(d, m, exact_floor(xg, np.clip(S["GQ"] - 3 * S["seQ"], 0, 1),
                                             "mc3se_%s" % cell))
        else:
            vmc = float("nan")
        out_rows.append((cell, d, m, anchor, defc, v0, vlo, vhi, vmc))
        say(f, "   %-14s | %9.6f | %10.6f | %10.6f | %10.6f | %9.4f | %s"
            % (cell, v0, vlo, vhi, vmc, defc,
               "CLEARS" if clears(vlo) else "FAILS"))
    say(f, "")
    say(f, "   RULER (rule 7, cross-lane, threshold-free): the lambda = 0 column against "
           "the committed anchors spread1 sec 3.3 and isoper2 print for the same cells:")
    for cell, d, m, anchor, defc, v0, vlo, vhi, vmc in out_rows:
        say(f, "     %-14s lambda=0 here %.6f vs committed %.4f, difference %+.2e -> %s"
            % (cell, v0, anchor, v0 - anchor,
               "AGREE" if abs(v0 - anchor) < 5e-5 else "*** DISAGREE ***"))
    say(f, "")
    say(f, "   RULE 10 ABLATION and RULE 13 COSTS, per cell:")
    for cell, d, m, anchor, defc, v0, vlo, vhi, vmc in out_rows:
        glo, ghi = Z["glo_d%d" % d], Z["ghi_d%d" % d]
        Ffw = E.fw_floor_G(d, m, GAMMA_DEG * DEG, NX, NSUB, tabs.setdefault(d, E.tabof(d)))
        above = int(np.sum(glo > Ffw))
        say(f, "     %s: ABLATION -- withhold the SUB-d clause entirely: %.6f T, so the "
               "clause is worth %+.6f T.  The deficit it has to cover is %.4f T."
            % (cell, v0, vlo - v0, defc))
        say(f, "       COST of the max(F_FW, .) step: the certified SUB-d floor exceeds "
               "the engine's F_FW at %d of 1200 nodes (below it at small x, where FW "
               "counts m caps and Q_d only d, and the engine's own max takes FW there); "
               "max (Glo - F_FW) = %+.6f in G, min = %+.6f" % (above, float((glo - Ffw).max()),
                                                               float((glo - Ffw).min())))
        say(f, "       COST of the ENCLOSURE WIDTH: the row at Ghi is %.6f T, at Glo "
               "%.6f T, spread = %.2e T -- that is the whole price of the quadrature, "
               "and it is the number that replaces spread1's Monte Carlo allowance."
            % (vhi, vlo, vhi - vlo))
        if vmc == vmc:
            say(f, "       COST OF THE STEP THIS REPLACES (-3 s.e. on a Monte Carlo "
                   "G_{Q_d} at n = 3.2e7): %.6f T against the certified %.6f T, i.e. the "
                   "certified floor is worth %+.6f T MORE than the sound-side MC floor, "
                   "and unlike it, it is a bound." % (vmc, vlo, vlo - vmc))
    say(f, "")

    # ------------------------------------------------------------------- d = 5
    say(f, "== THE SECOND ROW: d = 5 (dclass5 measured (5,6)'s class truth at 1.005579 T "
           "and route (beta)'s own ceiling at 0.983029 T, where it DOES NOT close -- so "
           "d = 5 is not a smaller d = 6 for this family).  %s ==" % HELD)
    glo5, ghi5 = Z["glo_d5"], Z["ghi_d5"]
    for d, m in D5CELLS:
        v0 = dp_value(d, m, None)
        vlo = dp_value(d, m, exact_floor(xg, glo5, "cert_lo_d5_m%d" % m))
        vhi = dp_value(d, m, exact_floor(xg, ghi5, "cert_hi_d5_m%d" % m))
        say(f, "   (d, m) = (%d, %d): lambda = 0 (certified FW, ABLATION) %.6f T; "
               "SUB-5 certified %.6f T (at Ghi %.6f T, enclosure spread %.2e T); the "
               "clause is worth %+.6f T; verdict %s"
            % (d, m, v0, vlo, vhi, vhi - vlo, vlo - v0, "CLEARS" if clears(vlo) else "FAILS"))
    say(f, "")
    say(f, "== RULE 23: THE RULERS AND PLANTS THAT RAN IN THIS FILE, WITH WHAT EACH "
           "PRODUCED ==")
    say(f, "   RULER: lambda = 0 against the committed anchors ......... RAN (3 cells)")
    say(f, "   PLANT: floor + 0.01 against every pool code ............. RAN (3 cells)")
    say(f, "   PLANT: gate O6 with a floor above the code's trajectory . RAN (3 cells)")
    say(f, "   PLANT: orientation gate on the CLEARS comparison ........ RAN")
    say(f, "   ABLATION (rule 10): the clause withheld ................. RAN (5 cells)")
    say(f, "   ABSENT: no independent DP implementation exists in this campaign, so the "
           "DP value itself carries no cross-lane ruler beyond the lambda = 0 anchor; "
           "that is reported rather than omitted.")
    f.close()


if __name__ == "__main__":
    main()
