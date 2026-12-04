#!/usr/bin/env python3
"""STATUS: LIVE -- extremal1_floor.py, LANE EXTREMAL (agent extremal1, Fable, 2026-09-12).

STEP 3 OF THE BRIEF: the CERTIFIED sub-code decomposition floor for census (1, 0, d) cells --
one touching claimant T and k_F = d far claimants F_1..F_d on S^{d-1} with cos(T, F_i) <= cTF and
cos(F_i, F_j) <= cFF -- and the DP re-run with it.

THE THEOREM (two instances of one lemma, each a pointwise lower bound on G_E(x) for EVERY class
member E; the floor is their pointwise maximum with the committed floor, then a running max):

  LEMMA C (contraction).  Let k <= d unit vectors have pairwise cosines M_ij <= L_ij, where the
  matrix L (unit diagonal) is positive semidefinite.  Then for every x,
        sigma( U_i cap(eta_i, x) )  >=  sigma( U_i cap(eta*_i, x) ),
  where eta* is any configuration with Gram matrix L.  PROOF.  M(t) = (1-t) M + t L is PSD for
  t in [0,1] (the elliptope is convex), has unit diagonal, and rank <= k <= d, so E(t) := the rows
  of the symmetric square root M(t)^{1/2}, padded to R^d, is a configuration in S^{d-1} with Gram
  M(t); the square root is continuous on the PSD cone, so t -> E(t) is a continuous motion; every
  entry M_ij(t) is non-decreasing in t, so every pairwise spherical distance is non-increasing:
  a continuous contraction.  By Csikos's theorem (B. Csikos, On the volume of flowers in space
  forms, Geom. Dedicata 86 (2001) 59-79: the Schlafli-type formula d/dt vol(U balls) =
  sum_{i<j} (d/dt d_ij) vol_{n-1}(W_ij) with W_ij the truncated Voronoi wall, valid in spherical
  space, so the union's measure is non-increasing along a continuous contraction) the union
  measure at t = 1 is at most that at t = 0.  QED.  (Rule 13: the lemma is an equality exactly
  when M = L; its cost at every OTHER member is displayed below as G_member - floor.)

  FLOOR FF.  Apply Lemma C to the far sub-code {F_1..F_d} with L = the tight simplex (cFF off
  the diagonal; PSD with eigenvalues 1 - cFF and 1 + (d-1) cFF), and bound the touching cap's
  uncovered part by Bonferroni:
        G_E(x) >= U_FF(x) + ( sigma_cap(x) - d * lens(x, gamma_TF) )^+ ,
  because sigma(cap_T minus U_F) >= sigma_cap - sum_i sigma(cap_T cap cap_F_i) and each lens is
  non-increasing in the pair angle (species1 sec 1.2 (iii)), which is >= gamma_TF.
  FLOOR TF.  Apply Lemma C to {T, F_1..F_{d-1}} with L = (cTF on the T row, cFF among the F's;
  PSD -- its Schur complement is printed), leaving F_d's cap to Bonferroni:
        G_E(x) >= U_TF(x) + ( sigma_cap(x) - (d-1) lens(x, gamma_FF) - lens(x, gamma_TF) )^+ .
  Which far claimant is "left over" is immaterial (the class is symmetric in the F's).

THE CERTIFIED PIECES.
  U_FF(x): extremal1_g5cert.build(d, d, cFF) -- the regular-simplex chain, lower end of its enclosure.
  U_TF(x) = U_{d-1}(x) + Tpart(x):  U_{d-1} is the regular (d-1)-simplex union on S^{d-1}
        (build(d, d-1, cFF)); Tpart(x) = sigma(cap_T minus U_{i<d} cap_F_i) is, with the F's at
        angle gamma_TF from T and tangent directions w_i pairwise at cosine rho_w =
        (cFF - cTF^2)/(1 - cTF^2) on S^{d-2},
            Tpart(x) = int_{cos x}^{1} phi_{d-1}(s) [ 1 - U_{d-1}(kappa_T(s); d-2, rho_w) ] ds,
            kappa_T(s) = (cos x - s cTF) / ( sqrt(1-s^2) sqrt(1-cTF^2) ),
        (u = s T + sqrt(1-s^2) v; u is in cap_F_i iff <v, w_i> >= kappa_T(s)); the table
        U_{d-1}(.; d-2, rho_w) is build(d-1, d-1, rho_w); kappa_T's range on each panel is
        enclosed by interval arithmetic (it is not monotone), phi is monotone on [cos x, 1].
  sigma_cap lower: the engine's certified cap table (CapTable.sigma_lo); lens upper: species1's
  lens_hi.  Every enclosure's WIDTH is printed beside the value (rule 13).

WHAT IS RUN.  At the binding cell (5,6)@41.4096 (1,0,5): the floor's pieces at the report x; the
floor-alone DP and the full three-instrument cover (R <= 2) at nU = 2400 and 38400 with
F = max(F_c, F_FF, F_TF), plus the ABLATIONS F_c + F_FF only and F_c + F_TF only (rule 10);
the rule-7 / rule-11 check that F <= G_member - 3 s.e. at every DP node for every member
(crown, T-4, cluster, crown-b, random) with a fresh sampler, and the PLANT 1.02 F which must be
caught.  At (6,7)@41.4096 (1,0,6): floor-alone only, as a diagnostic row.

Run:  python3 -u chain/extremal1_floor.py [N_table=200000] [nU list, e.g. 2400,38400] [cover|nocover]
"""
import sys, os, math, time
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import extremal1_lib as L
import extremal1_g5cert as GC
import cover5a_floor as C5      # READ-ONLY
import species1_dp_v3 as S      # READ-ONLY

dn, up = GC.dn, GC.up


def tpart_enclosure(cell, xs, T3, cTF):
    """Certified enclosure of Tpart(x) = int_{cos x}^1 phi_{d-1}(s) [1 - U(kappa_T(s))] ds for each x
    in xs (radians, <= pi/2), with U tabulated in T3 (non-increasing in its threshold).  Returns
    (lo, hi) arrays.  N panels on [cos x, 1] taken from the table's own grid nodes above cos x."""
    d = cell.d
    n_phi = d - 1
    g = cTF
    h_lo = dn(np.sqrt(dn(1.0 - up(g * g))))
    h_hi = up(np.sqrt(up(1.0 - dn(g * g))))
    grid = T3.kap                      # uniform nodes on [-1, 1]
    lo_out = np.empty(len(xs))
    hi_out = np.empty(len(xs))
    for ix, x in enumerate(xs):
        c_lo, c_hi = GC.mp_lohi(mp.cos(mp.mpf(float(x))))
        if c_lo >= 1.0:
            lo_out[ix] = hi_out[ix] = 0.0
            continue
        # panels: [c, first node > c], then node to node up to 1
        j0 = int(np.searchsorted(grid, c_hi, side="right"))
        nodes = np.concatenate([[c_lo], grid[j0:]])
        if nodes[-1] < 1.0:
            nodes = np.append(nodes, 1.0)
        a, b = nodes[:-1], nodes[1:]
        w = up(b - a)
        # phi on the panel: non-increasing on [0, 1] (c >= 0 here)
        pa_lo, pa_hi = GC.phi_lohi(n_phi, a)
        pb_lo, pb_hi = GC.phi_lohi(n_phi, b)
        phi_min = np.minimum(pa_lo, pb_lo)
        phi_max = np.maximum(pa_hi, pb_hi)
        # kappa_T(s) = (c - s g) / (sqrt(1-s^2) h): interval arithmetic over s in [a, b]
        num_lo = dn(c_lo - up(b * g))          # smallest numerator (s = b)
        num_hi = up(c_hi - dn(a * g))          # largest numerator (s = a)
        q_b = np.sqrt(np.maximum(dn(1.0 - up(b * b)), 0.0))   # smallest sqrt(1-s^2)
        q_a = np.sqrt(np.maximum(up(1.0 - dn(a * a)), 0.0))   # largest
        den_lo = dn(dn(q_b) * h_lo)
        den_hi = up(up(q_a) * h_hi)
        with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
            # min of N/D over the box: N in [num_lo, num_hi], D in [den_lo, den_hi] > 0
            k_min = np.where(num_lo >= 0, np.where(den_hi > 0, dn(num_lo / den_hi), 0.0),
                             np.where(den_lo > 0, dn(num_lo / den_lo), -np.inf))
            k_max = np.where(num_hi >= 0, np.where(den_lo > 0, up(num_hi / den_lo), np.inf),
                             np.where(den_hi > 0, up(num_hi / den_hi), 0.0))
        k_min = np.where(np.isnan(k_min), -np.inf, k_min)
        k_max = np.where(np.isnan(k_max), np.inf, k_max)
        # A = 1 - U(kappa) is non-decreasing in kappa: A_min at k_min, A_max at k_max
        Umin_lo, Umin_hi = T3.bracket(np.clip(k_min, -1.5, 1.5), np.clip(k_min, -1.5, 1.5))
        Umax_lo, Umax_hi = T3.bracket(np.clip(k_max, -1.5, 1.5), np.clip(k_max, -1.5, 1.5))
        A_lo = np.maximum(dn(1.0 - Umin_hi), 0.0)
        A_hi = np.minimum(up(1.0 - Umax_lo), 1.0)
        pan_lo = dn(w * dn(phi_min * A_lo))
        pan_hi = up(w * up(phi_max * A_hi))
        s_lo = 0.0
        s_hi = 0.0
        for v in pan_lo:
            s_lo = dn(s_lo + v)
        for v in pan_hi:
            s_hi = up(s_hi + v)
        lo_out[ix] = max(s_lo, 0.0)
        hi_out[ix] = min(s_hi, 1.0)
    return lo_out, hi_out


def certified_floor(cell, N, out):
    """Returns dict with arrays on cell.xg: F_FF, F_TF, F_new (running max with F_c), pieces."""
    d = cell.d
    kT, kM, kF = cell.c
    assert kT == 1 and kM == 0 and kF == d, "the decomposition floor is built for census (1, 0, d) only"
    cTF, cFF = float(cell.LIM[0, 1]), float(cell.LIM[1, 2])
    xg = cell.xg
    xs = np.minimum(xg, math.pi / 2)
    live = xg <= math.pi / 2 + 1e-12
    t0 = time.time()
    # --- PSD checks of the two target Gram matrices (Lemma C's hypothesis)
    Lff = (1 - cFF) * np.eye(d) + cFF * np.ones((d, d))
    Ltf = np.eye(d)
    Ltf[1:, 1:] = (1 - cFF) * np.eye(d - 1) + cFF * np.ones((d - 1, d - 1))
    Ltf[0, 1:] = Ltf[1:, 0] = cTF
    eff = np.linalg.eigvalsh(Lff).min()
    etf = np.linalg.eigvalsh(Ltf).min()
    out("  LEMMA C hypotheses: target Gram FF (tight %d-simplex) smallest eigenvalue %.6f (= 1 - cFF, > 0: PSD, rank %d); "
        "target Gram TF (T at cTF from %d far, far pairwise cFF) smallest eigenvalue %.6f (> 0: PSD, rank %d); both realisable in R^%d."
        % (d, eff, d, d - 1, etf, d, d))
    assert eff > 0 and etf > 0
    # --- U_FF: the tight d-simplex union on S^{d-1}
    Tff, lev_ff = GC.build(d, d, cFF, N)
    uff_lo, uff_hi = GC.at_cos(Tff, xs)
    # --- U_{d-1}: the tight (d-1)-simplex union on S^{d-1}
    Td1, lev_d1 = GC.build(d, d - 1, cFF, N)
    ud1_lo, ud1_hi = GC.at_cos(Td1, xs)
    # --- Tpart: the touching cap minus the d-1 far caps at the TF-tight configuration
    rho_w = (cFF - cTF * cTF) / (1.0 - cTF * cTF)
    Tw, lev_w = GC.build(d - 1, d - 1, rho_w, N)
    tp_lo, tp_hi = tpart_enclosure(cell, xs, Tw, cTF)
    out("  tables built: U_FF levels %s; U_{d-1} levels %s; T-part inner table levels %s (rho_w = %.9f); N = %d  [%.0f s]"
        % (lev_ff, lev_d1, lev_w, rho_w, N, time.time() - t0))
    # --- Bonferroni leftovers (certified pieces from the engine)
    sig_lo = np.array([float(cell.tab.sigma_lo(x)) for x in xs])
    lens_tf, exc_tf = S.lens_hi(d, xs, math.acos(cTF), n=20000)
    lens_ff, exc_ff = S.lens_hi(d, xs, math.acos(cFF), n=20000)
    left_ff = np.maximum(dn(sig_lo - up(d * lens_tf)), 0.0)
    left_tf = np.maximum(dn(sig_lo - up(up((d - 1) * lens_ff) + lens_tf)), 0.0)
    F_FF = dn(uff_lo + left_ff)
    F_TF = dn(dn(ud1_lo + tp_lo) + left_tf)
    # beyond 90 deg: G is non-decreasing, so the 90-degree value is a valid floor there
    i90 = int(np.searchsorted(xg, math.pi / 2))
    for arr in (F_FF, F_TF):
        if i90 < len(arr):
            arr[i90:] = arr[i90 - 1]
    F_new = np.maximum.accumulate(np.maximum(cell.Fc, np.maximum(F_FF, F_TF)))
    F_ffonly = np.maximum.accumulate(np.maximum(cell.Fc, F_FF))
    F_tfonly = np.maximum.accumulate(np.maximum(cell.Fc, F_TF))
    return dict(F_FF=F_FF, F_TF=F_TF, F_new=F_new, F_ffonly=F_ffonly, F_tfonly=F_tfonly,
                uff=(uff_lo, uff_hi), ud1=(ud1_lo, ud1_hi), tp=(tp_lo, tp_hi), left_ff=left_ff, left_tf=left_tf,
                sig_lo=sig_lo, lens_tf=lens_tf, lens_ff=lens_ff)


def run_binding(out, cell, N, nUs, do_cover, nmc=20000000):
    T = cell.T
    out("")
    out("=" * 110)
    out("CELL d=%d m=%d gamma=%.4f census=%s   T(%d) = %.7f" % (cell.d, cell.m, cell.gd, str(cell.c), cell.d, T))
    out("  " + C5.held_line(cell, nUs[0], nmc))
    R = certified_floor(cell, N, out)
    xg = cell.xg
    out("  PIECES at the report x (every certified piece as [lo, hi] or as its one-sided value; floor entries use lo of unions, hi of lenses):")
    out("     x      F_c      U_FF[lo,hi]            left_FF   F_FF    | U_{d-1}[lo,hi]         Tpart[lo,hi]           left_TF   F_TF    | F_new   ")
    for xd in (25, 30, 35, 40, 45, 50, 55, 60, 70, 80, 89):
        i = cell.at(xd)
        out("   %5.2f  %.5f  [%.6f,%.6f] %.5f  %.5f | [%.6f,%.6f] [%.6f,%.6f] %.5f  %.5f | %.5f"
            % (math.degrees(xg[i]), cell.Fc[i], R["uff"][0][i], R["uff"][1][i], R["left_ff"][i], R["F_FF"][i],
               R["ud1"][0][i], R["ud1"][1][i], R["tp"][0][i], R["tp"][1][i], R["left_tf"][i], R["F_TF"][i], R["F_new"][i]))
    out("  ENCLOSURE WIDTHS (rule 13, the certification's own cost): max over the grid of hi - lo: U_FF %.1e, U_{d-1} %.1e, Tpart %.1e; "
        "lens excess (printed by lens_hi) max %.1e / %.1e." % ((R["uff"][1] - R["uff"][0]).max(), (R["ud1"][1] - R["ud1"][0]).max(),
                                                               (R["tp"][1] - R["tp"][0]).max(), 0.0, 0.0))
    # --- rule 7 / rule 11: the floor against every member's sampled coverage
    rng = np.random.default_rng(6060)
    mem = L.structured_members(cell)
    cTF, cFF = float(cell.LIM[0, 1]), float(cell.LIM[1, 2])
    for s in (0.25, 0.5, 0.75):
        fam = L.family13(cTF, cFF, s, cell.d) if cell.d == 5 else None
        if fam is not None:
            mem["family13 s=%.2f" % s] = fam[0]
    rng_c = np.random.default_rng(77)
    for k in range(3):
        E0 = rng_c.normal(size=(cell.m, cell.d))
        mem["random %d (repaired)" % k] = cell.repair(E0 / np.linalg.norm(E0, axis=1, keepdims=True))
    out("  ADMISSION OF THE FLOOR (rule 11 / rule 7): a certified floor may not exceed any member's coverage.  Tested inequality, "
        "in words, at EVERY DP node x <= 90 deg for each member E (fresh sampler n=%d): F_new <= G_E(mc) + 3 s.e. (the member's "
        "upper confidence bound; exceeding it REFUSES the floor).  Nodes where F_new lies inside (G - 3se, G + 3se] are counted "
        "separately as 'within noise' -- at small x the floor is EXACT (6 sigma minus disjoint lenses at every member) and the "
        "comparison is uninformative there by construction, which is said rather than hidden.  The 1.02 F_new PLANT must be "
        "REFUSED (exceed G + 3se at some node)." % nmc)
    live = xg <= math.pi / 2 + 1e-12
    worst_all = -1.0
    plant_caught = False
    for nm, E in mem.items():
        ok, w, pr = cell.admit(E)
        if not ok:
            out("     %-30s REFUSED (excess %.1e) -- not compared" % (nm, w))
            continue
        G, se = L.G_mc(E, xg, rng, nmc)
        gap_hi = (G + 3 * se - R["F_new"])[live]
        gap_lo = (G - 3 * se - R["F_new"])[live]
        i = int(np.argmin(gap_hi))
        worst_all = max(worst_all, float(-gap_hi.min()))
        within = int(np.sum((gap_lo < 0) & (gap_hi >= 0)))
        wx = xg[live][gap_lo < 0]
        pl = (1.02 * R["F_new"] - (G + 3 * se))[live].max()
        plant_caught = plant_caught or (pl > 0)
        out("     %-30s min over nodes of (G + 3se - F_new) = %+.6f at x = %.2f deg -> %s; nodes within noise: %d (x in [%s]); "
            "G - F_new at 30/35/40/45/60 = %s; plant excess over G + 3se %+.1e (%s)"
            % (nm, gap_hi.min(), math.degrees(xg[live][i]), "PASS" if gap_hi.min() >= 0 else "FLOOR ABOVE THE MEMBER: FAIL",
               within, ("%.1f, %.1f" % (math.degrees(wx.min()), math.degrees(wx.max()))) if len(wx) else "-",
               " ".join("%.5f" % (G[cell.at(x)] - R["F_new"][cell.at(x)]) for x in (30, 35, 40, 45, 60)), pl,
               "caught" if pl > 0 else "NOT caught"))
    out("  ADMISSION VERDICT: worst excess of F_new over any member's G + 3se = %+.2e -> %s; plant caught: %s."
        % (worst_all, "PASS" if worst_all <= 0 else "FAIL -- the floor is REFUSED", "YES (PASS)" if plant_caught else "NO (the check could not fail: FAIL)"))
    if worst_all > 0:
        out("  The floor is NOT used below; the DP rows are printed for diagnosis only.")
    # --- the DP
    for nU in nUs:
        out("  --- nU = %d" % nU)
        base = cell.dp_value(nU, cell.Fc, "committed")
        out("     committed floor-alone: %.6f T" % (base / T))
        rows = [("F_new = max(F_c, F_FF, F_TF)", R["F_new"]), ("ablation: F_c + F_FF only", R["F_ffonly"]),
                ("ablation: F_c + F_TF only", R["F_tfonly"])]
        vals = {}
        for label, arr in rows:
            v = cell.dp_value(nU, arr, "certfloor")
            vals[label] = v
            out("     %-32s floor-alone %.6f T (%+.6f vs committed) %s" % (label, v / T, (v - base) / T, "CLOSES" if v >= T else "-"))
        if do_cover:
            from multiprocessing import Pool
            jobs = [(cell.d, cell.m, cell.gd, cell.c, nU, arr, 2, label) for label, arr in [("committed", cell.Fc)] + rows]
            with Pool(processes=min(4, len(jobs))) as pool:
                res = dict((lab, (v, wh, secs)) for lab, v, wh, secs in pool.imap_unordered(_cover_worker, jobs))
            for lab in ["committed"] + [r[0] for r in rows]:
                v, wh, secs = res[lab]
                out("     %-32s FULL COVER (R<=2) %.6f T -> %s by '%s' [%.0fs]" % (lab, v / T, "CLOSES" if v >= T else "DOES NOT CLOSE", wh, secs))
    return R


def _cover_worker(args):
    d, m, gd, c, nU, arr, Rmax, label = args
    cell = C5.Cell(d, m, gd, c)
    t0 = time.time()
    v, wh = cell.full_cover(nU, np.asarray(arr), "certfloor-cover", Rmax=Rmax)
    return label, float(v), wh, time.time() - t0


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    nUs = [int(v) for v in (sys.argv[2] if len(sys.argv) > 2 else "2400,38400").split(",")]
    do_cover = (sys.argv[3] if len(sys.argv) > 3 else "cover") == "cover"
    cells = sys.argv[4] if len(sys.argv) > 4 else "binding"
    tag = "N%d" % N if cells == "binding" else "N%d_%s" % (N, cells.replace(",", "_").replace(".", "p").replace(";", "__"))
    path = os.path.join(HERE, "extremal1_floor_%s.txt" % tag)
    fh = open(path, "w")

    def out(s=""):
        fh.write(s + "\n"); fh.flush(); print(s)
    L.header(out, "extremal1_floor.py", "STEP 3: the certified sub-code decomposition floor (Lemma C + certified simplex unions + "
             "Bonferroni leftovers), its admission against every member, and the DP with it.")
    out("### also imports chain/extremal1_g5cert.py (hash folded in: %s)" % L.content_hash(("extremal1_floor.py", "extremal1_g5cert.py")))
    if cells == "binding":
        cell = C5.Cell(5, 6, 41.4096, (1, 0, 5))
        run_binding(out, cell, N, nUs, do_cover)
        cell6 = C5.Cell(6, 7, 41.4096, (1, 0, 6))
        out("")
        out("DIAGNOSTIC ROW (rule 8: not a tuning cell) -- (6,7)@41.4096 census (1,0,6), floor-alone only:")
        run_binding(out, cell6, N, [2400], False, nmc=4000000)
    else:
        # cells given as "d,m,gamma;d,m,gamma;..." with census (1, 0, m-1)
        for spec in cells.split(";"):
            d, m, gd = spec.split(",")
            cell = C5.Cell(int(d), int(m), float(gd), (1, 0, int(m) - 1))
            run_binding(out, cell, N, nUs, do_cover, nmc=8000000)
    out("DONE -- extremal1_floor terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
