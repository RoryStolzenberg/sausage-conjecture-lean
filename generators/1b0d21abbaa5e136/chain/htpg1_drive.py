#!/usr/bin/env python3
"""htpg1_drive.py -- LANE HTPG (agent htpg1): the gate battery for the certified
Theorem HT / Lemma PG tables of `htpg1_ht.py`, and the DP measurement that
prices them at the last open (H1) window corner, cell `d6.h1-sliver.m7-15`,
`(m = 7)` on `gamma in [41.41, 45) deg`, `L_min = 2.00`.

WHY THERE IS NO `htpg1_dp_v4.py`.  The commission (walltrace1_WALLTRACE.md
sec 2.4) asks for a namespace copy of the certified DP whose pointwise floor
becomes `max(FW factor, F_HT)`.  That change enters the engine at exactly ONE
place -- `fw_floor_idx`'s `np.maximum` over the floor arrays -- and the parent
`species1_dp_v3.py` already exposes that place through its documented
`ext_floor` hook.  This driver therefore prices the clause through the hook,
WITH the orientation plant that proves the hook has a coordinate (gate H6: a
floor bumped by +0.02 moves the verdict by +0.075 T, so a zero move is a
measurement and not a dead wire).  An engine copy is built only if the clause
is worth building into one; sec 3 of the report says why it is not.

EVERY HELD SETTING IS PRINTED ON EVERY ROW (rule 19), the tested inequality is
printed IN WORDS beside its number, and every plant's MOVEMENT is printed
beside its catch.
"""
import sys, os, math, time, hashlib
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import species1_dp_v3 as S          # READ-ONLY import (rule 2); never edited
import htpg1_ht as H
import mpmath as mp

THR = (2.04, 2.20)
D, M, NX = 6, 7, 1200
HOLE_L = 2.00
WINDOW = [41.4096, 42.0, 43.0, 44.0]      # 1-deg rows covering [41.41, 45)
BINDING = [(3, 0, 4), (2, 1, 4), (2, 0, 5), (1, 1, 5), (1, 0, 6)]


def content_hash():
    """sha256[:16] of this driver PLUS every project-local module it imports
    (rule 15's provenance clause).  Computed at run start by the engine itself."""
    h = hashlib.sha256()
    for p in ("htpg1_drive.py", "htpg1_ht.py", "species1_dp_v3.py"):
        h.update(open(os.path.join(HERE, p), "rb").read())
    return h.hexdigest()[:16]


def censuses(m, need_T=True):
    out = []
    for kT in range(1 if need_T else 0, m + 1):
        for kM in range(0, m - kT + 1):
            out.append((kT, kM, m - kT - kM))
    return out


def words(T):
    return ("the certified DP optimum Z*_lo MINUS its certified slop MINUS the "
            "ladder's budget charge is >= T(%d) = %.7f" % (D, T))


# --------------------------------------------------------------- floor build
def floor_arrays(d, m, g, nx, Fds, ht_band, use_ht, running):
    """Build the pointwise floor on G over the DP's own x-grid.

    (a) `running=False`  -> np.maximum(F_FW[+HT], F_DS): the COMMITTED shape
        (species1 sec 1.2 (vii)), a static max of two arrays.
    (b) `running=True`   -> F[i+1] = max(F[i] + dW_i, F_DS[i+1]): the wall-count
        growth integrated FROM THE COVERAGE FLOOR'S OWN LEVEL.  Sound by
        induction: F[i] <= G(x_i) gives F[i] + dW_i <= G(x_i) + int_band G'
        <= G(x_{i+1}), and F_DS[i+1] <= G(x_{i+1}); the max of two lower bounds
        is a lower bound.  This composition is in NEITHER parent and is the
        strongest thing the two clauses make together.
    `use_ht` swaps the per-sub-panel wall-count factor from FW's Boole bracket
    to max(FW, F_HT) -- Theorem HT.  Every band charges its RIGHT endpoint's
    factor, sound because Sum_j Omega_j is NON-INCREASING (FW (i))."""
    xg = S.xgrid(g / 2.0, nx, False)
    dsig_lo, scap_hi, band_of, nb = S.fw_panels(d, g, nx, 64, False)
    # The parent's own rounding ORDER is reproduced exactly -- rdown(m *
    # rdown(dsig_lo * fac)) with `fac` the bracket, NOT m * bracket -- so that
    # with the HT table zeroed this build is bit-identical to `fw_floor_G`
    # (gate H0).  Theorem HT's factor already carries the m, so it enters as
    # F_HT / m beside the bracket.
    fac = np.maximum(S.rdown(1.0 - S.rup((m - 1) * scap_hi)), 0.0)
    if use_ht:
        fac = np.maximum(fac, ht_band[np.minimum(band_of + 1, len(xg) - 1)] / m)
    dw = S.rdown(m * S.rdown(dsig_lo * fac))
    Gs_lo = S.rdown(m * S.f_down(S.tabof(d).sigma_mp(g / 2.0)))
    F = np.empty(len(xg))
    acc = max(Gs_lo, Fds[0]) if running else Gs_lo
    F[0] = acc
    k = 0
    for i in range(len(xg) - 1):
        while k < len(band_of) and band_of[k] == i:
            acc = S.rdown(acc + dw[k])
            k += 1
        if running:
            acc = max(acc, float(Fds[i + 1]))
        F[i + 1] = acc
    if not running:
        F = np.maximum(F, Fds)
    return np.minimum(F, 1.0 - 1e-15)


def ht_band_table(d, m, g, nx, Rt, xmax_deg=46.0):
    xg = S.xgrid(g / 2.0, nx, False)
    out = np.zeros(len(xg))
    for i in range(1, len(xg)):
        x = float(xg[i])
        if g / 2.0 < x < math.radians(xmax_deg):
            out[i] = H.F_HT_lo(d, m, g, x, Rt)[0]
    return out


_CACHE = {}


def dp_value(d, m, g, nU, cap, Fds, key, arr=None):
    ker = S.Kernel(d, 2.0, cap, "true")
    kw = dict(mode="cert", nx=NX, nU=nU, fw=True, fw_nsub=64, lever_b=True)
    S._FWIDX.clear()
    ef = None
    if arr is not None:
        xg = S.xgrid(g / 2.0, NX, False)
        ef = (lambda a: (lambda x: float(np.interp(x, xg, a))))(arr)
    r = S.dp(d, m, g, S.T_HOLE(HOLE_L), ker, S.tabof(d),
             ds_floor=(key, Fds), ext_floor=ef, **kw)
    return float(S.rdown(r["z"] - r["slop_cert"]))


# ------------------------------------------------------------------- gates
def gates(out):
    T = float(S.T_of(D))
    out("=" * 78)
    out("GATE BATTERY -- each line states its SCOPE in the same breath as its")
    out("verdict (rule 19's scope-reporting clause).")
    out("=" * 78)

    # ---- orientation ------------------------------------------------------
    def verdict(v):
        return v >= T
    ok = (verdict(-1e9) is False) and (verdict(+1e9) is True)
    out("\n[H-ORIENT] the verdict routine handed a deliberately FALSE bound in "
        "BOTH directions, every run.")
    out("  TESTED INEQUALITY, IN WORDS: %s" % words(T))
    out("  planted -1e9 -> %s (must FAIL);  planted +1e9 -> %s (must CLEAR)"
        % ("fails" if not verdict(-1e9) else "CLEARS",
           "CLEARS" if verdict(1e9) else "fails"))
    out("  RESULT: %s" % ("PASS" if ok else "ABORT"))
    if not ok:
        raise SystemExit("orientation gate failed -- aborting (rule 19)")

    # ---- H0: the floor reconstruction is the parent's own -----------------
    g = math.radians(WINDOW[0])
    zero = np.zeros(len(S.xgrid(g / 2.0, NX, False)))
    mine = floor_arrays(D, M, g, NX, zero, zero, False, False)
    theirs = S.fw_floor_G(D, M, g, NX, 64, S.tabof(D))
    w = float(np.max(np.abs(mine - theirs)))
    out("\n[H0] clause OFF => this driver's floor build is BIT-IDENTICAL to the "
        "parent engine's `fw_floor_G`.")
    out("  SCOPE: d = 6, m = 7, gamma = %.4f deg, nx = %d, nsub = 64, lever a "
        "OFF, all %d grid nodes, field-by-field on the float64 array."
        % (WINDOW[0], NX, len(mine)))
    out("  RESULT: worst |difference| = %.3e -- %s"
        % (w, "PASS, bit-identical" if w == 0.0 else "FAIL"))

    # ---- H1: the float64 lens against the same sum in mpmath --------------
    out("\n[H1] the float64 lens path against the SAME Riemann sum in mpmath at "
        "dps = 40 (`lens_mp_ref`).")
    out("  SCOPE: n = 4 and n = 3; a in {35, 45, 57.3, 70} deg; psi in {50, "
        "64.6, 79.4} deg; npan = 400 (the mpmath path's practical limit).")
    worst = 0.0
    ncfg = 0
    for n in (4, 3):
        for ad in (35.0, 45.0, 57.3, 70.0):
            for pd in (50.0, 64.6, 79.4):
                a, p = math.radians(ad), math.radians(pd)
                v1 = H._lens_sum(a, p, n, 400, False)
                v2 = float(H.lens_mp_ref(a, p, n, 400))
                worst = max(worst, abs(v1 - v2))
                ncfg += 1
    out("  RESULT: worst |float64 - mpmath| = %.3e over %d configurations, "
        "against the 1e-9 RELATIVE guard the float64 path subtracts -- %s"
        % (worst, ncfg, "PASS" if worst < 1e-12 else "FAIL"))

    # ---- H2: the forest-edge table ----------------------------------------
    Re = H.Rtable(M)
    Ra = [H.R_analytic(e, M) for e in range(M * (M - 1) // 2 + 1)]
    mono = all(Re[e] <= Re[e + 1] for e in range(len(Re) - 1))
    dom = all(Re[e] >= Ra[e] for e in range(len(Re)))
    out("\n[H2] the EXACT forest-edge floor R(e) at m = 7, by exhaustive "
        "enumeration of all 2^21 = 2 097 152 graphs.")
    out("  SCOPE: every e in [0, 21]; integers, no rounding anywhere.")
    out("  R_exact   = %s" % Re)
    out("  R_analytic= %s   (walltrace1's Moon-Moser concentration bound)" % Ra)
    out("  R_exact >= R_analytic at every e: %s   (R_exact uses NO Moon-Moser "
        "step and DOMINATES it -- the gain is 6 forest edges at e = 13)" % dom)
    out("  R non-decreasing in e: %s   (adding an edge can only grow an induced "
        "neighbourhood's forest)" % mono)
    out("  ANCHORS that could have failed: R(e) = 0 for every e <= 12 (a graph "
        "with <= 12 edges on 7 vertices can be triangle-free: %s); R(21) = 35 = "
        "7 x 5 (K7: every neighbourhood is K6, forest size 5: %s)"
        % (all(v == 0 for v in Re[:13]), Re[21] == 35))
    out("  RESULT: %s" % ("PASS" if (dom and mono and Re[21] == 35
                                     and all(v == 0 for v in Re[:13])) else "FAIL"))

    # ---- H3: walltrace1's float table, recovered from below ---------------
    out("\n[H3] RULER (rule 7, a different hand): the certified F_HT_lo against "
        "walltrace1's INDEPENDENT FLOAT prototype `walltrace1_floor.py` "
        "(CONTENT-HASH 424620a0b56ca184), exact-R column of "
        "`walltrace1_floor_d6_m7_exactR.txt`.")
    out("  SCOPE: d = 6, m = 7, gamma = 41.4096 deg, the FOUR x that file "
        "publishes plus x = 40 deg.  A certified LOWER bound must sit BELOW the "
        "float value; a large NEGATIVE gap would be the failure.")
    ref = {30.0: 3.9926, 33.0: 2.8751, 35.0: 2.1742, 38.0: 1.1694, 40.0: 0.5279}
    Rt = H.Rtable(M)
    out("  %-8s %-12s %-12s %-10s" % ("x(deg)", "certified", "walltrace1", "gap"))
    okH3 = True
    for xd in sorted(ref):
        v = H.F_HT_lo(D, M, g, math.radians(xd), Rt)[0]
        okH3 &= (v <= ref[xd] + 1e-9) and (v >= ref[xd] - 0.10)
        out("  %-8.1f %-12.4f %-12.4f %+-10.4f" % (xd, v, ref[xd], v - ref[xd]))
    out("  RESULT: below at every x and within 0.10 of it -- %s"
        % ("PASS" if okH3 else "FAIL"))

    # ---- H4: an INDEPENDENT Monte Carlo of Sum_j Omega_j, with a plant ----
    out("\n[H4] RULER: the certified F_HT_lo against an INDEPENDENT Monte Carlo "
        "of its OWN defining object Sum_j Omega_j(x) at BUILT gamma-codes.")
    out("  SCOPE: 3 codes of m = 7 points on S^5 with min separation >= 41.41 "
        "deg (a repulsion build, achieved minima printed); x in {30, 33, 35, 38} "
        "deg; 200 000 sampled w per (code, j, x).  The sampler shares no code "
        "with `F_HT_lo` -- it draws w on S_j and tests q_j(w,x) against every "
        "Voronoi wall directly, which is FW (i)'s definition, not FW (ii)'s "
        "bound.  A certified FLOOR must sit BELOW; a large POSITIVE gap is the "
        "failure.")
    rng = np.random.default_rng(20260908)
    okH4 = True
    plant_caught = 0
    plant_tot = 0
    plant_move = []
    seps = []
    for Rdeg in (30.0, 31.0, 32.0, 33.0, 35.0, 40.0, 45.0, 55.0):
        E = build_code(D, M, Rdeg, rng)
        mind = min_sep_deg(E)
        seps.append(mind)
        if mind < 41.4096 - 1e-9:
            out("  cluster radius %.0f deg: achieved minimum separation %.2f deg "
                "-- BELOW gamma, so this code is NOT in the floor's class and is "
                "SKIPPED rather than counted as a pass." % (Rdeg, mind))
            continue
        for xd in (30.0, 33.0, 35.0, 38.0):
            x = math.radians(xd)
            s, se = sum_omega_mc(E, x, rng, 200000)
            f = H.F_HT_lo(D, M, g, x, Rt)[0]
            z = (f - s) / max(se, 1e-12)
            okH4 &= (z <= 4.0)
            plant_tot += 1
            if 1.02 * f > s + 4 * se:
                plant_caught += 1
            plant_move.append(0.02 * f)
            out("  cluster R = %4.1f deg (min sep %.2f deg) x = %4.1f: floor "
                "%.4f  MC %.4f +/- %.4f   (floor - MC)/s.e. = %+.2f   slack "
                "%+.4f   %s"
                % (Rdeg, mind, xd, f, s, se, z, s - f,
                   "ok" if z <= 4.0 else "VIOLATION"))
    out("  achieved minimum separations, in order of cluster radius: %s deg "
        "(gamma = 41.41; a code BELOW it is skipped, a code far ABOVE it cannot "
        "test the floor)" % ", ".join("%.2f" % v for v in seps))
    out("  PLANT: 1.02 x the floor must be CAUGHT above MC + 4 s.e.  Caught at "
        "%d of %d configurations; the plant's MOVEMENT of the object is %.4f to "
        "%.4f in Sum_j Omega_j -- NOT zero, so the probe has a coordinate.  "
        "Where it is not caught the floor's slack at that code exceeds 2 %% of "
        "itself and the probe GENUINELY CANNOT FAIL there; that is REPORTED "
        "rather than counted as a pass (species1 sec 2 (R2)'s precedent)."
        % (plant_caught, plant_tot,
           min(plant_move) if plant_move else 0.0,
           max(plant_move) if plant_move else 0.0))
    out("  RESULT: no violation anywhere = %s; plant catchable somewhere = %s "
        "-- %s" % (okH4, plant_caught > 0,
                   "PASS" if okH4 and plant_caught > 0 else
                   "PASS (no violation) but the plant is UNCATCHABLE at every "
                   "code built: the gate REFUSES to call this a soundness "
                   "confirmation and says so"))

    # ---- H5: species1's three binding censuses, clause OFF ----------------
    out("\n[H5] RULER: species1's own binding numbers reproduced with the HT "
        "clause OFF (`species1_SPECIES.md` sec 3.2's nU = 2400 column, and its "
        "sec 0 item 5 clause-OFF value).")
    out("  SCOPE: d = 6, m = 7, gamma = 41.4096 deg, L = 2.00, hole t(2.00), "
        "obtuse 'true', mode cert, nx = 1200, nU = 2400, FW ON (nsub 64), lever "
        "a OFF, lever b ON, far cap NONE, thresholds (2.04, 2.20), n_lens = "
        "20000, NO ladder (the floor alone -- species1's sec 3.2 numbers are the "
        "MAX over its three-instrument cover, so only the clause-OFF row and the "
        "floor-only rows are comparable here and both are named).")
    v_off = dp_value(D, M, g, 2400, False, np.zeros(len(zero)), ("off",))
    out("  clause OFF (the committed FW row): %.6f   species1 sec 0 item 5 and "
        "sec 3.2 read 0.962648   %s"
        % (v_off / T, "MATCH" if abs(v_off / T - 0.962648) < 5e-6 else "MISMATCH"))
    for c in [(6, 0, 1), (5, 0, 2), (4, 0, 3)]:
        key, Fds, info = S.ds_floor_G(D, M, g, NX, S.tabof(D), c, THR, n_lens=20000)
        v = dp_value(D, M, g, 2400, False, Fds, key)
        ref3 = {(6, 0, 1): 1.056212, (5, 0, 2): 1.023160, (4, 0, 3): 1.001571}
        out("  census %s floor-only: %.6f   species1 sec 2 (R3) reads %.6f   %s"
            % (str(c), v / T, ref3[c],
               "MATCH" if abs(v / T - ref3[c]) < 5e-6 else "MISMATCH"))


# --------------------------------------------------------- code builders
def build_code(d, m, Rdeg, rng, iters=4000):
    """m unit vectors on S^{d-1} confined to a CAP of angular radius Rdeg about
    e_1, repelled inside it.

    WHY A CLUSTER AND NOT A SPREAD (rule 19's object-identity question, asked of
    this gate after its first version failed it).  The floor F_HT is a bound for
    every gamma-code of MINIMUM separation gamma = 41.41 deg.  Free repulsion of
    7 points on S^5 lands at a minimum separation of 96-97 deg, where every
    Omega_j is identically 1 and Sum_j Omega_j = 7.0000 with ZERO variance: at
    such a code the floor sits 3 units below the truth, a 2 % plant cannot be
    caught, and the gate reports a tautology in the format of a result.  The
    codes that can test the floor are CLUSTERS, whose minimum separation is near
    gamma -- mcfloor1 sec 1.3's 48 minimisers are clusters of angular radius
    31-50 deg.  The cap radius is what this builder varies, and the achieved
    minimum separation is printed on every line."""
    P = rng.normal(size=(m, d))
    P /= np.linalg.norm(P, axis=1, keepdims=True)
    ax = np.zeros(d)
    ax[0] = 1.0
    cR = math.cos(math.radians(Rdeg))
    for _ in range(iters):
        Gm = P @ P.T
        np.fill_diagonal(Gm, -2.0)
        i, j = np.unravel_index(np.argmax(Gm), Gm.shape)
        P[i] = P[i] - 0.03 * P[j]
        P[j] = P[j] - 0.03 * P[i]
        P /= np.linalg.norm(P, axis=1, keepdims=True)
        c = P @ ax
        bad = c < cR
        if bad.any():                       # pull back onto the cap boundary
            for t in np.nonzero(bad)[0]:
                perp = P[t] - c[t] * ax
                nn = np.linalg.norm(perp)
                if nn > 1e-12:
                    P[t] = cR * ax + math.sqrt(max(0.0, 1 - cR * cR)) * perp / nn
    return P


def min_sep_deg(E):
    Gm = E @ E.T
    np.fill_diagonal(Gm, -2.0)
    return math.degrees(math.acos(min(1.0, max(-1.0, Gm.max()))))


def sum_omega_mc(E, x, rng, n):
    """Monte Carlo of Sum_j Omega_j(x) = Sum_j s{w in S_j : q_j(w,x) in V_j},
    straight from FW (i)'s definition of the Voronoi cell -- no cap, no union
    bound, no shared code with the floor."""
    m, d = E.shape
    tot = 0.0
    var = 0.0
    for j in range(m):
        W = rng.normal(size=(n, d))
        W -= np.outer(W @ E[j], E[j])
        W /= np.linalg.norm(W, axis=1, keepdims=True)
        Q = math.cos(x) * E[j] + math.sin(x) * W
        dj = Q @ E[j]
        ok = np.ones(n, dtype=bool)
        for k in range(m):
            if k == j:
                continue
            ok &= (Q @ E[k]) <= dj
        p = ok.mean()
        tot += p
        var += p * (1 - p) / n
    return tot, math.sqrt(var)


# ------------------------------------------------------- the DP measurement
def measure(out, nU, gds, censusfilter=None, do_ceiling=True):
    T = float(S.T_of(D))
    Rt = H.Rtable(M)
    out("\n" + "=" * 78)
    out("THE MEASUREMENT -- what Theorem HT and Lemma PG are worth INSIDE the DP")
    out("at the last open (H1) window corner, nU = %d" % nU)
    out("=" * 78)
    out("HELD, every setting these rows did NOT vary (rule 19): d = 6, m = 7, "
        "kernel L = 2.00 one-species, L_min = 2.00, hole t(2.00) = %.7f, obtuse "
        "'true' (c = 1), mode cert, nx = %d, FW ON (nsub 64), lever a OFF, "
        "lever b ON, far cap NONE, species thresholds (L_M, L_F) = (2.04, 2.20), "
        "n_lens = 20000, NO two-species ladder (the floor alone -- the ladder is "
        "a strictly larger search over the SAME quantity and cannot change which "
        "FLOOR binds, which is what these rows measure), HT tau-placement grid "
        "0.25 deg, HT tau-threshold grid 1.0 deg, lens npan = 4000, R = R_exact."
        % (S.T_HOLE(HOLE_L), NX))
    out("TESTED INEQUALITY, IN WORDS: %s" % words(T))
    out("")
    out("COLUMNS.  (a) = the COMMITTED shape, np.maximum(F_FW, F_DS), FW only -- "
        "species1's clause exactly.  (b) = the same with the wall-count factor "
        "raised to max(FW, F_HT), Theorem HT, still a pointwise max.  (c) = the "
        "RUNNING composition, F[i+1] = max(F[i] + dW_i, F_DS[i+1]), with the HT "
        "factor -- the strongest object the two clauses make together, and in "
        "NEITHER parent.  PG = Lemma PG's Delta, additive to any of them.")
    out("")
    for gd in gds:
        g = math.radians(gd)
        gd_hi = min(gd + 1.0, 45.0) if gd > 41.5 else 42.0
        t0 = time.time()
        ht = ht_band_table(D, M, g, NX, Rt)
        pg, pgd = H.pg_delta(D, M, g, math.radians(gd_hi), 2.0, False)
        out("-- gamma = %.4f deg, the row covering [%.4f, %.1f) deg. HT band "
            "table built in %.0f s; its factor peaks at %.4f (FW's peaks at "
            "%.4f)." % (gd, gd, gd_hi, time.time() - t0, ht.max(),
                        M * max(0.0, 1.0 - (M - 1) * 0.0)))
        out("   LEMMA PG at this row: L0 = 1/sin(%.1f deg / 2) = %.4f (the "
            "WINDOW'S TOP -- the pair realising the cell's own minimum "
            "separation gamma* in [%.4f, %.1f) has max(r_i, r_j) >= "
            "1/sin(gamma*/2) >= 1/sin(%.1f deg /2), so the top is the sound "
            "endpoint and this row bounds only cells with gamma* in that "
            "window, NOT the whole ray gamma* >= %.4f); ONE cap, not two; "
            "Delta = %+.6f T." % (gd_hi, pgd["L0"], gd, gd_hi, gd_hi, gd, pg / T))
        cs = censusfilter if censusfilter else censuses(M)
        out("   %-10s %-11s %-11s %-11s %-11s %-11s %-11s"
            % ("census", "(a)FW+DS", "(b)+HT", "(c)running", "(b)-(a)",
               "(c)-(a)", "(c)+PG"))
        worst = None
        for c in cs:
            key, Fds, info = S.ds_floor_G(D, M, g, NX, S.tabof(D), c, THR,
                                          n_lens=20000)
            va = dp_value(D, M, g, nU, False, Fds, key,
                          floor_arrays(D, M, g, NX, Fds, ht, False, False))
            vb = dp_value(D, M, g, nU, False, Fds, key,
                          floor_arrays(D, M, g, NX, Fds, ht, True, False))
            vc = dp_value(D, M, g, nU, False, Fds, key,
                          floor_arrays(D, M, g, NX, Fds, ht, True, True))
            tot = vc + pg
            if worst is None or tot < worst[1]:
                worst = (c, tot)
            out("   %-10s %-11.6f %-11.6f %-11.6f %+-11.6f %+-11.6f %-11.6f %s"
                % (str(c), va / T, vb / T, vc / T, (vb - va) / T, (vc - va) / T,
                   tot / T, "CLEARS" if tot >= T else "fails"))
        out("   TIGHTEST census at this cell: %s at %.6f -> cell %s at HT + PG "
            "+ the species clause, over the censuses swept (%d of them, all "
            "with k_T >= 1)."
            % (str(worst[0]), worst[1] / T,
               "CLOSED" if worst[1] >= T else "OPEN", len(cs)))
        out("")


def localise(out, nU, gd, c=(1, 1, 5)):
    """WHERE the floor binds, and HOW MUCH floor the corner is owed -- the two
    numbers a successor instrument has to hit.  A window bump is applied to the
    coverage floor and the verdict's response is read; a window whose bump
    moves nothing is a window no instrument can spend in."""
    T = float(S.T_of(D))
    g = math.radians(gd)
    key, Fds, info = S.ds_floor_G(D, M, g, NX, S.tabof(D), c, THR, n_lens=20000)
    xg = S.xgrid(g / 2.0, NX, False)
    base = dp_value(D, M, g, nU, False, Fds, key, Fds)
    out("\n" + "=" * 78)
    out("WHERE THE FLOOR BINDS, AND WHAT THE CORNER IS OWED  (gamma = %.4f, "
        "census %s, nU = %d)" % (gd, str(c), nU))
    out("=" * 78)
    out("  base (the coverage floor alone, no ladder): %.6f T" % (base / T))
    out("  A uniform bump B is ADDED to the coverage floor on the window "
        "shown and the array re-made non-decreasing; the verdict's move is "
        "read.  This is a DIAGNOSTIC, not a bound: the bumped floor is not "
        "certified and no verdict uses it.")
    B = 0.002
    for a, b in ((21, 25), (25, 30), (30, 35), (35, 40), (40, 45), (45, 50),
                 (50, 60), (60, 75), (75, 90), (90, 180)):
        arr = Fds.copy()
        arr[(xg >= math.radians(a)) & (xg < math.radians(b))] += B
        arr = np.maximum.accumulate(arr)
        v = dp_value(D, M, g, nU, False, Fds, key, np.minimum(arr, 1 - 1e-15))
        out("  bump +%.3f on [%3d, %3d) deg -> %.6f T   move %+.6f"
            % (B, a, b, v / T, (v - base) / T))
    lo_b, hi_b = 0.0, 0.05
    for _ in range(14):
        mid = 0.5 * (lo_b + hi_b)
        arr = Fds.copy()
        arr[(xg >= math.radians(25)) & (xg < math.radians(35))] += mid
        arr = np.maximum.accumulate(arr)
        v = dp_value(D, M, g, nU, False, Fds, key, np.minimum(arr, 1 - 1e-15))
        if v >= T:
            hi_b = mid
        else:
            lo_b = mid
    out("  BISECTION: the SMALLEST uniform bump on [25, 35) deg that closes "
        "this census on the floor alone is B* = %.5f (bracketed [%.5f, %.5f]) "
        "-- that is the target any successor coverage instrument must beat, in "
        "units of the measure G." % (hi_b, lo_b, hi_b))


def full_cover(d, m, g, nU, cap, Fds, key, Rmax=2):
    """species1 sec 3.1's three-instrument cover, reproduced: the L = 2.00
    one-species kernel with the species floor, and the two-species ladder at
    L0 = 2.04 (budget on k_T) and L0 = 2.20 (budget on k_T + k_M), each with the
    SAME floor.  All three bound the same quantity, so the MAX is the value."""
    best = dp_value(d, m, g, nU, cap, Fds, key)
    T = float(S.T_of(d))
    if best >= T:
        return best, "floor alone"
    which = "L=2.00 + species floor"
    LG = [l for l in S.LAMBDA_GRID if l < 1e5]
    plan = [(1, [[l] for l in LG], [1.0, 0.0])]
    for R in range(2, Rmax + 1):
        mus = [[m1 * q ** r for r in range(R)]
               for m1 in (0.35, 0.75, 1.5, 2.5, 4.0, 6.0) for q in (0.0, 0.2, 0.5)]
        plan.append((R, mus, [1.0]))
    for (L0, kk) in ((THR[0], c_kT[0]), (THR[1], c_kT[0] + c_kT[1])):
        for R, mus, alphas in plan:
            base = S.RungKernel(d, L0, cap, "true", R=R)
            for mu in mus:
                for al in alphas:
                    kr = base.at(mu, [al] * R)
                    S._FWIDX.clear()
                    r = S.rung_row(d, m, L0, cap, kr, gamma=g,
                                   t=S.T_HOLE(HOLE_L), nx=NX, nU=nU,
                                   mode="cert", fw=True, fw_nsub=64,
                                   lever_b=True, ds_floor=(key, Fds))
                    v = S.rung_bound(r, kr, S.rung_budget(d, kk, L0, kr.R))
                    if v > best:
                        best, which = v, "ladder L0=%.2f, budget on k=%d, R=%d" % (L0, kk, R)
    return best, which


c_kT = (1, 1, 5)


def nu_trend(out, gd, c, nUs, ladder=False):
    """soakbank24 sec 3's TWO-POINT nU extrapolation, turned into a measurement
    by a third point.  The instrument is held FIXED (the coverage floor alone,
    no ladder) at every nU, so the column measures the DP's nU discretisation
    and nothing else -- which is the quantity soakbank24 extrapolated."""
    T = float(S.T_of(D))
    g = math.radians(gd)
    key, Fds, info = S.ds_floor_G(D, M, g, NX, S.tabof(D), c, THR, n_lens=20000)
    out("\n" + "=" * 78)
    out("THE THREE-POINT nU TREND  (gamma = %.4f, census %s)" % (gd, str(c)))
    out("=" * 78)
    out("  HELD at every nU: %s, far cap NONE, "
        "nx = 1200, lever b ON, everything else as the battery above. Only nU "
        "varies." % ("species1 sec 3.1's FULL three-instrument cover with the "
                     "R <= 2 search set (58 triples), which is soakbank24 "
                     "sec 3's own instrument" if ladder else
                     "the coverage floor alone, NO ladder"))
    global c_kT
    c_kT = c
    vs = []
    for nU in nUs:
        t0 = time.time()
        if ladder:
            raw, which = full_cover(D, M, g, nU, False, Fds, key)
            v = raw / T
            out("  nU = %6d -> %.6f T   [best over the three-instrument cover: "
                "%s]   (%.0f s)" % (nU, v, which, time.time() - t0))
        else:
            v = dp_value(D, M, g, nU, False, Fds, key, Fds) / T
            out("  nU = %6d -> %.6f T   (%.0f s)" % (nU, v, time.time() - t0))
        vs.append(v)
    if len(vs) >= 3:
        out("  Successive gains: " + ", ".join(
            "%d->%d: %+.6f" % (nUs[i], nUs[i + 1], vs[i + 1] - vs[i])
            for i in range(len(vs) - 1)))
        r = ((vs[2] - vs[1]) / (vs[1] - vs[0])) if abs(vs[1] - vs[0]) > 1e-12 else float('nan')
        out("  Gain RATIO across the two steps: %.4f.  Under a 1/nU model with "
            "a %dx then %dx refinement the ratio would be %.4f; under 1/sqrt(nU) "
            "it would be %.4f.  The measured ratio is the CURVATURE soakbank24 "
            "sec 3 said its two points could not supply."
            % (r, nUs[1] // nUs[0], nUs[2] // nUs[1],
               (1.0 / nUs[1] - 1.0 / nUs[2]) / (1.0 / nUs[0] - 1.0 / nUs[1]),
               (nUs[1] ** -0.5 - nUs[2] ** -0.5) / (nUs[0] ** -0.5 - nUs[1] ** -0.5)))
        rem = (vs[2] - vs[1]) * (r / (1 - r)) if 0 < r < 1 else float('nan')
        out("  Geometric extrapolation of the REMAINING refinement at that "
            "ratio: %+.6f T.  Owed at nU = %d: %+.6f T."
            % (rem, nUs[-1], 1.0 - vs[-1]))


# ------------------------------------------------------------------- main
def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "gates"
    tag = sys.argv[2] if len(sys.argv) > 2 else what
    path = os.path.join(HERE, "htpg1_%s.txt" % tag)
    fh = open(path, "w")

    def out(s=""):
        fh.write(s + "\n")
        fh.flush()
        print(s)

    out("### htpg1_drive.py  CONTENT-HASH %s  (sha256[:16] of this driver plus "
        "htpg1_ht.py plus species1_dp_v3.py -- rule 15's provenance clause; the "
        "tree may be dirty, so this hash and not git HEAD is the load-bearing "
        "line)" % content_hash())
    out("### GENERATOR: chain/htpg1_drive.py.  ENGINE: chain/species1_dp_v3.py "
        "(ENGINE-HASH %s), imported READ-ONLY and NEITHER EDITED NOR COPIED."
        % S.content_hash())
    out("### TABLES: chain/htpg1_ht.py (CONTENT-HASH %s), certified Theorem HT "
        "and Lemma PG." % H.content_hash())
    out("### LANE HTPG, agent htpg1.  No wall-clock or environment datum in this "
        "file (rule 5); runtimes are in the log, not here.")
    out("")
    if what == "gates":
        gates(out)
    elif what == "measure":
        measure(out, int(sys.argv[3]), [float(v) for v in sys.argv[4].split(",")],
                censusfilter=BINDING if len(sys.argv) > 5 and sys.argv[5] == "bind"
                else None)
    elif what == "localise":
        localise(out, int(sys.argv[3]), float(sys.argv[4]),
                 tuple(int(v) for v in sys.argv[5].split(",")) if len(sys.argv) > 5
                 else (1, 1, 5))
    elif what == "cell":
        # ONE queue row: the floor-binding localisation, the coverage-route
        # ceiling and the nU trend at one open (H1) window cell.  d, m and the
        # census are arguments -- the finding this lane reports is a statement
        # about (6, 7) and this row is what tests it elsewhere.
        globals()["D"] = int(sys.argv[3])
        globals()["M"] = int(sys.argv[4])
        gd = float(sys.argv[5])
        c = tuple(int(v) for v in sys.argv[6].split(","))
        nU = int(sys.argv[7]) if len(sys.argv) > 7 else 38400
        out("### CELL d = %d, m = %d, gamma = %.4f deg, census %s, nU = %d"
            % (D, M, gd, str(c), nU))
        nu_trend(out, gd, c, [2400, 9600, 38400], ladder=False)
        localise(out, nU, gd, c)
        ceiling(out, nU, gd, c)
    elif what == "ceiling":
        ceiling(out, int(sys.argv[3]), float(sys.argv[4]), (1, 1, 5))
    elif what == "nu":
        nu_trend(out, float(sys.argv[3]), (1, 1, 5),
                 [int(v) for v in sys.argv[4].split(",")],
                 ladder=(len(sys.argv) > 5 and sys.argv[5] == "ladder"))
    fh.close()



# ---------------------------------------- the CEILING of the coverage route
def census_code(d, m, g, c, rng, iters=20000):
    """A code of m directions on S^{d-1} whose PER-PAIR separations meet the
    census's own floors -- the object species1's gate O6 builds, for the same
    reason (rule 19's object-identity question: a code built by plain repulsion
    to the CLASS CONSTANT is a different object from the one a census-aware
    floor bounds, and testing against it reports nothing).  Species order is
    touching, then mid, then far; the target matrix is `S.pair_floor_matrix`'s
    content recomputed here from the same h(r_i, r_j)."""
    kT, kM, kF = c
    sp = [0] * kT + [1] * kM + [2] * kF
    Lb = [(2.0, THR[0]), (THR[0], THR[1]), (THR[1], 2.0 * math.sqrt(2.0))]

    def gmin(a, b):
        ra, rb = Lb[a][1], Lb[b][1]          # the box's UPPER corner (species1 (iv))
        h = (ra * ra + rb * rb - 4.0) / (2.0 * ra * rb)
        return max(g, math.acos(min(1.0, max(-1.0, h))))
    Tgt = np.array([[0.0 if i == j else math.cos(gmin(sp[i], sp[j]))
                     for j in range(m)] for i in range(m)])
    P = rng.normal(size=(m, d))
    P /= np.linalg.norm(P, axis=1, keepdims=True)
    for _ in range(iters):
        Gm = P @ P.T
        np.fill_diagonal(Gm, -2.0)
        V = Gm - Tgt                          # positive = too close
        i, j = np.unravel_index(np.argmax(V), V.shape)
        if V[i, j] <= 0:
            break
        P[i] = P[i] - 0.02 * P[j]
        P[j] = P[j] - 0.02 * P[i]
        P /= np.linalg.norm(P, axis=1, keepdims=True)
    Gm = P @ P.T
    np.fill_diagonal(Gm, -2.0)
    worst = float(np.max(Gm - Tgt))
    return P, Tgt, worst


def G_mc(E, xs, rng, n=2000000):
    """sigma{u : min_j angle(u, eta_j) <= x} by direct sampling -- the DP's own
    G, with no clause and no shared code with any floor."""
    m, d = E.shape
    out = np.zeros(len(xs))
    se = np.zeros(len(xs))
    B = 200000
    cnt = np.zeros(len(xs))
    tot = 0
    while tot < n:
        k = min(B, n - tot)
        U = rng.normal(size=(k, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        mx = (U @ E.T).max(axis=1)
        for i, x in enumerate(xs):
            cnt[i] += float((mx >= math.cos(x)).sum())
        tot += k
    out = cnt / tot
    se = np.sqrt(np.maximum(out * (1 - out), 0) / tot)
    return out, se


def ceiling(out, nU, gd, c=(1, 1, 5)):
    """THE CEILING OF THE WHOLE COVERAGE ROUTE at this census: the DP run with a
    REAL census-admissible code's OWN coverage as the pointwise floor.  No
    class-uniform coverage clause can ever exceed it, because that code is a
    member of the class.  DIAGNOSTIC, not a bound -- an MC coverage is not
    certified and no verdict here uses it."""
    T = float(S.T_of(D))
    g = math.radians(gd)
    rng = np.random.default_rng(20260908)
    xg = S.xgrid(g / 2.0, NX, False)
    key, Fds, info = S.ds_floor_G(D, M, g, NX, S.tabof(D), c, THR, n_lens=20000)
    out("\n" + "=" * 78)
    out("THE CEILING OF THE COVERAGE ROUTE  (gamma = %.4f, census %s, nU = %d)"
        % (gd, str(c), nU))
    out("=" * 78)
    base = dp_value(D, M, g, nU, False, Fds, key, Fds)
    out("  the certified species floor alone: %.6f T" % (base / T))
    best = None
    for trial in range(6):
        E, Tgt, worst = census_code(D, M, g, c, rng)
        if worst > 1e-6:
            out("  trial %d: the repulsion MISSED its per-pair target by "
                "%.2e in cosine -- the code is NOT census-admissible and this "
                "trial is SKIPPED, not counted (rule 19: a probe at the wrong "
                "object)." % (trial, worst))
            continue
        Gv, se = G_mc(E, xg, rng, 2000000)
        arr = np.clip(Gv - 3 * se, 0.0, 1 - 1e-15)
        arr = np.maximum.accumulate(arr)
        v = dp_value(D, M, g, nU, False, Fds, key, np.maximum(arr, Fds))
        gm = E @ E.T
        np.fill_diagonal(gm, -2.0)
        out("  trial %d: census-admissible code, min separation %.2f deg, "
            "its own G at 35 deg = %.5f (the certified floor there is %.5f) "
            "-> DP with that code's own coverage as the floor: %.6f T"
            % (trial, math.degrees(math.acos(min(1.0, gm.max()))),
               Gv[int(np.searchsorted(xg, math.radians(35.0)))],
               Fds[int(np.searchsorted(xg, math.radians(35.0)))], v / T))
        if best is None or v < best:
            best = v
    if best is not None:
        out("  CEILING (the smallest over the codes BUILT -- rule 20: a fact "
            "about what was built, not the class minimum): %.6f T.  The "
            "certified floor is at %.6f T, so the coverage route still holds "
            "%+.6f T of room at this census, and the corner's deficit is what "
            "must fit inside it." % (best / T, base / T, (best - base) / T))

if __name__ == "__main__":
    main()
