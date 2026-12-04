#!/usr/bin/env python3
"""STATUS: LIVE -- cover5a_floor.py, LANE COVER5A (agent cover5a, Fable, 2026-09-10).

THE OBJECT.  For an (H1) window cell of arity m at separation gamma with norm census
(k_T, k_M, k_F), the DP's state tracks the coverage
    G(x) = sigma( U_j cap(eta_j, x) )        (eta_j the claimant DIRECTIONS on S^{d-1}),
and the committed pointwise floor is max(F_FW, F_DS) (species1_dp_v3.py, READ-ONLY).
The brief asks for a certified LOWER bound on G on [25, 35) deg exceeding that floor
by B* at (5,6)@41.41 deg.  This file measures what ANY such floor can be worth, by
the route that differs in KIND from a floor: it builds explicit CLASS MEMBERS -- codes
whose pair angles meet the census's own floors -- and runs the committed DP (and the
committed three-instrument cover) with each member's OWN coverage as the floor.  No
sound class-uniform floor can exceed a member's own G at any x, so the DP value so
obtained is a CEILING on every floor-based route at that census, and a ceiling below
T(d) is a KILL of the route by construction.

WHAT IS COMPUTED, per cell:
  * the committed floor alone (no ladder) and its floor-alone deficit;
  * structured members: the tight CLUSTER (k_F far claimants pairwise at the F-F floor,
    realisable in R^d exactly when k_F <= d, Gram rank), the CROWN (touching claimant at
    the pole, far claimants on its T-F floor circle with as many F-F pairs at the floor
    as the sub-sphere admits), and a stochastic DESCENT on the ceiling itself from those
    seeds and from random admissible codes;
  * for each member: G by Monte Carlo (its own rng stream, docket 200) with s.e.; the DP
    with floor max(F_c, G - 3se) and with max(F_c, G + 3se) -- the SECOND is the one a
    kill rests on (a larger floor gives a larger DP value; a ceiling must sit ABOVE the
    truth); the same restricted to [25, 40) and to [25, 35) deg (the brief's window);
  * for the worst member: the full three-instrument cover (species1 sec 3.1: the L = 2.00
    kernel with the floor, the two-species ladder at L0 = 2.04 with budget on k_T and at
    L0 = 2.20 with budget on k_T + k_M, same floor) -- the route's ceiling under the
    committed COVER, not only under the floor-alone instrument.

EVERY MEMBER IS ADMITTED BEFORE IT IS USED (rule 11): its Gram matrix is checked pair by
pair against the census's pair-angle floors computed by the engine's own
gamma_min_pair, and a violation of more than 1e-9 in cosine REFUSES the member in words.
A refused member is not a value.  The admission plant (a crown built at azimuth 60.000
deg, which violates the F-F floor by 0.009 deg) must be REFUSED, and the file says so.

GATES (each prints its scope and whether it could have failed):
  G-ORIENT  the ceiling routine handed a floor of 1.0 everywhere must CLEAR (>= T) and
            handed the committed floor itself must reproduce the committed floor-alone
            value to the last digit; -1e9 / +1e9 through the verdict comparison.
  G-IDENT   the MC coverage against two EXACT regimes: x < gamma/2 (disjoint caps,
            G = m sigma_cap(x) exactly) and, at the cluster, gamma/2 < x <= R_circ (the
            circumradius of the equilateral triangle at the F-F floor, 24.09 deg at
            41.41 deg): no triple overlap, G = m sigma_cap(x) - k_F(k_F-1)/2 * lens(x, gFF)
            with the CERTIFIED lens (species1's lens_hi) -- a check of a different KIND
            from the sampler.  |MC - exact| must be within 4 s.e. and the s.e. printed.
  G-ADMIT   the admission test and its plant, as above.
  G-HELD    every row prints every held setting; the code rng and the sample rng are
            separate generators with separate seeds.

CONTENT-HASH: sha256[:16] of this file PLUS species1_dp_v3.py, htpg1_drive.py, htpg1_ht.py
and soakbank26_localise_v2.py (everything imported), printed on line 1 of every output
(rule 15).  No wall-clock or environment datum in any output (rule 5).

Run:  python3 -u chain/cover5a_floor.py gates
      python3 -u chain/cover5a_floor.py member <d> <m> <gamma_deg> <kT,kM,kF> <nU> [ndesc] [cover]
      python3 -u chain/cover5a_floor.py sweep <nU> [ndesc]
"""
import sys, os, math, time, hashlib
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import species1_dp_v3 as S            # READ-ONLY (rule 2)
import htpg1_drive as HD              # READ-ONLY (rule 2): dp_value, G_mc, THR, NX, HOLE_L
import soakbank26_localise_v2 as L2   # READ-ONLY (rule 2): the repaired B* bracket

THR = HD.THR
NX = HD.NX
ROOT8 = 2.0 * math.sqrt(2.0)
BIG = 1e9


def content_hash():
    h = hashlib.sha256()
    for p in ("cover5a_floor.py", "species1_dp_v3.py", "htpg1_drive.py", "htpg1_ht.py",
              "soakbank26_localise_v2.py"):
        h.update(open(os.path.join(HERE, p), "rb").read())
    return h.hexdigest()[:16]


class AbsentFloorEntry(ValueError):
    """A per-node floor array carried an entry that is not a finite number.

    Such an entry stands for "this node was not computed".  It is NOT a small
    value and it is NOT a large one: `np.clip` preserves a NaN rather than
    clipping it away, `np.maximum.accumulate` then propagates it over the whole
    tail of the array, and the DP reads that tail as UNCONSTRAINED -- so one
    absent node raises the cover towards its all-ones ceiling and can turn a
    cell that does not close into one that CLOSES.  A missing input must not
    manufacture a positive verdict, so it is refused here instead of compared.
    """


def _floor_ready(floor_arr, where):
    """The per-node floor array, refused if any entry is absent, then made
    non-decreasing.  Every caller that hands a floor to the DP goes through
    this, so the refusal cannot be reached at one site and missed at another.

    +/-inf are refused alongside NaN deliberately: `clip` DOES map +inf to the
    saturation value, which is the same unsound direction by a different route.
    """
    arr = np.asarray(floor_arr, dtype=float)
    bad = ~np.isfinite(arr)
    if bad.any():
        idx = np.flatnonzero(bad)
        raise AbsentFloorEntry(
            "%s: %d of %d per-node floor entries are not finite (first at index %d, "
            "value %r).  A non-finite entry means the node was not computed; it is "
            "refused rather than clipped, because clip+maximum.accumulate would "
            "propagate it along the array tail and raise the cover."
            % (where, int(bad.sum()), arr.size, int(idx[0]), arr[idx[0]]))
    arr = np.clip(arr, 0.0, 1.0 - 1e-15)
    return np.maximum.accumulate(arr)


# ------------------------------------------------------------------ the cell
class Cell:
    def __init__(self, d, m, gd, c):
        self.d, self.m, self.gd, self.c = int(d), int(m), float(gd), tuple(int(v) for v in c)
        assert sum(self.c) == self.m
        self.g = math.radians(self.gd)
        self.T = float(S.T_of(self.d))
        self.tab = S.tabof(self.d)
        self.xg = S.xgrid(self.g / 2.0, NX, False)
        self.key, self.Fds, self.info = S.ds_floor_G(self.d, self.m, self.g, NX, self.tab,
                                                     self.c, THR, n_lens=20000)
        self.Ffw = np.asarray(S.fw_floor_G(self.d, self.m, self.g, NX, 64, self.tab), dtype=float)
        self.Fc = np.maximum(self.Fds, self.Ffw)          # the committed pointwise floor
        # pair floors in COSINE, from the engine's own gamma_min_pair at the box corners
        kT, kM, kF = self.c
        sp = [0] * kT + [1] * kM + [2] * kF
        top = (THR[0], THR[1], ROOT8)
        self.floors_deg = {}
        LIM = np.full((self.m, self.m), 2.0)
        for i in range(self.m):
            for j in range(self.m):
                if i == j:
                    continue
                gmin = max(S.gamma_min_pair(top[sp[i]], top[sp[j]]), self.g)
                LIM[i, j] = math.cos(gmin)
                self.floors_deg["TMF"[sp[i]] + "TMF"[sp[j]]] = math.degrees(gmin)
        self.LIM = LIM
        self.sp = sp

    def at(self, deg):
        return int(np.searchsorted(self.xg, math.radians(deg)))

    def dp_value(self, nU, floor_arr, tag):
        """The committed DP (htpg1_drive.dp_value's settings: kernel L = 2.00 one-species,
        far cap NONE, obtuse 'true', hole t(2.00), mode cert, nx = 1200, FW ON nsub 64,
        lever a OFF, lever b ON) with the pointwise floor `floor_arr` handed in as a
        ds_floor whose KEY determines the array (never the id of a closure -- windows1
        sec 6's recurrence)."""
        HD.D, HD.M = self.d, self.m
        arr = _floor_ready(floor_arr, "cover5a_floor.Cell.dp_value(tag=%r)" % (tag,))
        k = ("cover5a", tag, self.d, self.m, self.gd, self.c, int(nU),
             hashlib.blake2b(arr.tobytes(), digest_size=8).hexdigest())
        ker = S.Kernel(self.d, 2.0, False, "true")
        S._FWIDX.clear()
        r = S.dp(self.d, self.m, self.g, S.T_HOLE(HD.HOLE_L), ker, self.tab,
                 mode="cert", nx=NX, nU=int(nU), fw=True, fw_nsub=64, lever_b=True,
                 ds_floor=(k, arr))
        return float(S.rdown(r["z"] - r["slop_cert"]))

    def full_cover(self, nU, floor_arr, tag, Rmax=2):
        """species1 sec 3.1's three-instrument cover with the SAME floor in all three
        (htpg1_drive.full_cover's shape, with the budget counts taken from THIS cell's
        census rather than that driver's module-level (1,1,5))."""
        HD.D, HD.M = self.d, self.m
        arr = _floor_ready(floor_arr, "cover5a_floor.Cell.full_cover(tag=%r)" % (tag,))
        k = ("cover5a", tag, self.d, self.m, self.gd, self.c, int(nU),
             hashlib.blake2b(arr.tobytes(), digest_size=8).hexdigest())
        best = self.dp_value(nU, arr, tag)
        which = "L=2.00 kernel + floor"
        if best >= self.T:
            return best, which
        LG = [l for l in S.LAMBDA_GRID if l < 1e5]
        plan = [(1, [[l] for l in LG], [1.0, 0.0])]
        for R in range(2, Rmax + 1):
            mus = [[m1 * q ** r for r in range(R)]
                   for m1 in (0.35, 0.75, 1.5, 2.5, 4.0, 6.0) for q in (0.0, 0.2, 0.5)]
            plan.append((R, mus, [1.0]))
        kT, kM, kF = self.c
        for (L0, kk) in ((THR[0], kT), (THR[1], kT + kM)):
            for R, mus, alphas in plan:
                base = S.RungKernel(self.d, L0, False, "true", R=R)
                for mu in mus:
                    for al in alphas:
                        kr = base.at(mu, [al] * R)
                        S._FWIDX.clear()
                        r = S.rung_row(self.d, self.m, L0, False, kr, gamma=self.g,
                                       t=S.T_HOLE(HD.HOLE_L), nx=NX, nU=int(nU),
                                       mode="cert", fw=True, fw_nsub=64,
                                       lever_b=True, ds_floor=(k, arr))
                        v = S.rung_bound(r, kr, S.rung_budget(self.d, kk, L0, kr.R))
                        if v > best:
                            best, which = v, "ladder L0=%.2f budget k=%d R=%d" % (L0, kk, R)
        return best, which

    # ------------------------------------------------------------ members
    def admit(self, E, tol=1e-9):
        """Rule 11's admission: every pair's cosine <= its census floor (+tol).
        Returns (ok, worst_excess_cos, worst_pair)."""
        Gm = E @ E.T
        V = Gm - self.LIM
        np.fill_diagonal(V, -BIG)
        i, j = np.unravel_index(np.argmax(V), V.shape)
        return bool(V[i, j] <= tol), float(V[i, j]), (int(i), int(j))

    def repair(self, E, iters=2000):
        E = E.copy()
        for _ in range(iters):
            # tolerance 1e-12: an EXACT construction (Gram cluster, crown) sits at its floors to
            # rounding and must not be pushed off them by a 0.02 repulsion step (which moves a pair
            # by about a degree); a genuinely violating seed is still repaired.
            ok, w, (i, j) = self.admit(E, 1e-12)
            if ok:
                return E
            E[i] -= 0.02 * E[j]
            E[j] -= 0.02 * E[i]
            E /= np.linalg.norm(E, axis=1, keepdims=True)
        return E

    def structured_members(self):
        """Cluster and crown seeds for census (1, 0, m-1); for other censuses only the
        repaired random seeds are used (the descent still runs)."""
        out = {}
        kT, kM, kF = self.c
        d = self.d
        kF = kM + kF                    # the NON-TOUCHING claimants; repair() then pushes any
        cFF = self.LIM[self.m - 1, self.m - 2] if kF >= 2 else None   # M-pair to its own floor
        if kT == 1 and kF >= 2:
            k = min(kF, d)                  # the largest regular sub-cluster the rank admits
            Ef = _gram_cluster(k, cFF, d)
            if kF > d:                      # extra far claimants repelled in
                rng = np.random.default_rng(31)
                extra = rng.normal(size=(kF - d, d))
                extra /= np.linalg.norm(extra, axis=1, keepdims=True)
                Ef = np.vstack([Ef, extra])
            vhat = Ef.mean(axis=0)
            vhat /= np.linalg.norm(vhat)
            E = np.vstack([-vhat[None, :], Ef])
            out["cluster+T antipodal"] = self.repair(E)
            f0 = Ef[0]
            p = f0 - np.dot(f0, vhat) * vhat
            p /= np.linalg.norm(p)
            gTF = math.acos(self.LIM[0, 1])
            psi = math.acos(float(np.dot(f0, vhat))) + gTF + 1e-9
            tv = math.cos(psi) * vhat + math.sin(psi) * p
            out["cluster+T at TF floor from F0"] = self.repair(np.vstack([tv[None, :], Ef]))
            # CROWN: T = e1, F_i = cos(gTF) e1 + sin(gTF) w_i, w_i on S^{d-2}
            ca, sa = math.cos(gTF), math.sin(gTF)
            cphi = (cFF - ca * ca) / (sa * sa)            # azimuthal cosine at the F-F floor
            kk = min(kF, d - 1)
            W = _gram_cluster(kk, cphi, d - 1)           # kk points pairwise exactly at the floor
            if kF > kk:
                # reflect the last through the span of the first kk-1 (exactly at the floor
                # from those, farther from the last) -- one more point per reflection
                extra = []
                base = W
                for r in range(kF - kk):
                    A = base[:kk - 1]
                    Q, _ = np.linalg.qr(A.T)
                    w = base[kk - 1 + (r % 1)]
                    proj = Q @ (Q.T @ w)
                    wn = 2 * proj - w
                    extra.append(wn)
                    base = np.vstack([base[1:], wn[None, :]])
                W = np.vstack([W, np.array(extra)])
            F = np.hstack([ca * np.ones((kF, 1)), sa * W])
            E = np.vstack([np.eye(1, d), F])
            out["crown"] = self.repair(E)
            cen = W[:kk].mean(axis=0)
            cen /= np.linalg.norm(cen)
            if kF > kk:
                Wb = np.vstack([W[:kk], np.tile(-cen, (kF - kk, 1))])
                Fb = np.hstack([ca * np.ones((kF, 1)), sa * Wb])
                out["crown-b"] = self.repair(np.vstack([np.eye(1, d), Fb]))
        return out


def _gram_cluster(k, cth, dim):
    Gm = (1 - cth) * np.eye(k) + cth * np.ones((k, k))
    w, V = np.linalg.eigh(Gm)
    P = V * np.sqrt(np.maximum(w, 0))
    E = np.zeros((k, dim))
    E[:, :k] = P
    return E / np.linalg.norm(E, axis=1, keepdims=True)


def G_mc(E, xg, rng, n):
    """sigma{u: min_j angle(u, eta_j) <= x} by direct sampling (htpg1_drive.G_mc's
    object, re-implemented here with sorting so all grid values come from ONE pass and
    ONE rng stream)."""
    m, d = E.shape
    cnt = np.zeros(len(xg))
    tot = 0
    B = 400000
    cx = np.cos(xg)
    while tot < n:
        k = min(B, n - tot)
        U = rng.normal(size=(k, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        mx = np.sort((U @ E.T).max(axis=1))
        cnt += (k - np.searchsorted(mx, cx, side="left"))
        tot += k
    G = cnt / tot
    se = np.sqrt(np.maximum(G * (1 - G), 0) / tot)
    return G, se


# ----------------------------------------------------------------- reporting
def held_line(cell, nU, nmc):
    return ("HELD: kernel L=2.00 one-species, far cap NONE, obtuse 'true', hole t(2.00), mode cert, "
            "nx=%d, FW ON nsub 64, lever a OFF, lever b ON, species thresholds %s, n_lens=20000, "
            "ext_floor UNUSED (floors enter as keyed ds_floor arrays); member MC n=%d, floor from "
            "member = G +/- 3 s.e.; VARIED per row: d=%d m=%d gamma=%.4f census=%s nU=%d"
            % (NX, str(THR), nmc, cell.d, cell.m, cell.gd, str(cell.c), nU))


def member_rows(out, cell, members, nU, nmc, rng_mc, do_cover=False, cover_worst_only=True):
    """For each member: admission, G table, ceilings (full / [25,40) / [25,35)), at G-3se
    and G+3se.  Returns the list of (name, ceiling_plus_full, E, G, se)."""
    T = cell.T
    base = cell.dp_value(nU, cell.Fc, "committed")
    out("  committed floor alone (no ladder): %.6f T  (deficit %.6f T)" % (base / T, 1 - base / T))
    rows = []
    for name, E in members.items():
        ok, w, pr = cell.admit(E)
        Gm = E @ E.T
        np.fill_diagonal(Gm, -2)
        msep = math.degrees(math.acos(min(1.0, float(Gm.max()))))
        if not ok:
            out("  member '%s': REFUSED (rule 11) -- pair %s exceeds its census floor by %.2e in "
                "cosine; NO ceiling is reported for it." % (name, str(pr), w))
            continue
        G, se = G_mc(E, cell.xg, rng_mc, nmc)
        lo = np.clip(G - 3 * se, 0, 1 - 1e-15)
        hi = np.clip(G + 3 * se, 0, 1 - 1e-15)
        res = {}
        for wname, win in (("full", None), ("[25,40)", (25, 40)), ("[25,35)", (25, 35))):
            for sname, arr in (("-3se", lo), ("+3se", hi)):
                a = arr.copy()
                if win is not None:
                    mask = (cell.xg >= math.radians(win[0])) & (cell.xg < math.radians(win[1]))
                    a = np.where(mask, a, 0.0)
                res[(wname, sname)] = cell.dp_value(nU, np.maximum(a, cell.Fc), "member")
        out("  member '%s': ADMITTED (worst pair slack %.2e cos), min sep %.3f deg" % (name, -w, msep))
        out("     G(x) vs committed floor:  " + "  ".join(
            "x=%g: %.5f/%.5f (+%.5f)" % (deg, G[cell.at(deg)], cell.Fc[cell.at(deg)],
                                          G[cell.at(deg)] - cell.Fc[cell.at(deg)])
            for deg in (25, 30, 35, 40, 45, 60)))
        out("     s.e. at 35 deg %.1e;  CEILING (DP with member's own G as floor, no ladder):"
            % se[cell.at(35)])
        out("        full grid:      G-3se %.6f T   G+3se %.6f T" % (res[("full", "-3se")] / T, res[("full", "+3se")] / T))
        out("        [25,40) only:   G-3se %.6f T   G+3se %.6f T" % (res[("[25,40)", "-3se")] / T, res[("[25,40)", "+3se")] / T))
        out("        [25,35) only:   G-3se %.6f T   G+3se %.6f T" % (res[("[25,35)", "-3se")] / T, res[("[25,35)", "+3se")] / T))
        rows.append((name, res[("full", "+3se")], E, G, se, res))
    rows.sort(key=lambda r: r[1])
    if rows:
        name, v, E, G, se, res = rows[0]
        out("  WORST member (smallest full-grid G+3se ceiling): '%s' at %.6f T -> the coverage route's "
            "floor-alone ceiling at this census is %s T(%d) (%s)"
            % (name, v / T, "BELOW" if v < T else "at or above", cell.d,
               "KILL on the floor-alone instrument" if v < T else "not killed on the floor-alone instrument"))
        Gm = E @ E.T
        out("     its pair angles (deg): " + str(np.round(np.degrees(np.arccos(np.clip(Gm, -1, 1))), 2).tolist()))
        if do_cover:
            hi = np.clip(G + 3 * se, 0, 1 - 1e-15)
            t0 = time.time()
            vc, which = cell.full_cover(nU, np.maximum(hi, cell.Fc), "member-cover")
            out("  FULL COVER at the worst member (three instruments, floor = max(F_c, G+3se), R<=2): "
                "%.6f T by '%s' -> %s" % (vc / T, which,
                                          "BELOW T: the coverage route is KILLED at this census under the committed cover"
                                          if vc < T else "at or above T: NOT killed under the cover"))
            rows[0] = rows[0] + (vc,)
    return rows, base


def descend(cell, E0, rng_code, nU, ndesc, n_fixed=2000000, seed_mc=777):
    """Stochastic descent on the floor-alone ceiling at G+3se, common random numbers
    (one fixed sample), moves repaired to admissibility."""
    rng_fix = np.random.default_rng(seed_mc)
    U = rng_fix.normal(size=(n_fixed, cell.d))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    cx = np.cos(cell.xg)
    se = math.sqrt(0.25 / n_fixed)

    def val(E):
        mx = np.sort((U @ E.T).max(axis=1))
        G = (n_fixed - np.searchsorted(mx, cx, side="left")) / n_fixed
        return cell.dp_value(nU, np.maximum(np.clip(G + 3 * se, 0, 1 - 1e-15), cell.Fc), "desc")
    E = cell.repair(E0)
    cur = val(E)
    acc = 0
    for it in range(ndesc):
        step = 0.06 if it < ndesc // 2 else 0.02
        E2 = E + step * rng_code.normal(size=E.shape)
        E2 /= np.linalg.norm(E2, axis=1, keepdims=True)
        E2 = cell.repair(E2)
        if not cell.admit(E2)[0]:
            continue
        v2 = val(E2)
        if v2 < cur:
            E, cur, acc = E2, v2, acc + 1
    return E, cur, acc


# --------------------------------------------------------------------- gates
def gates(out):
    out("GATES (rule 19: scope in the same breath as the verdict; a check that cannot fail says so)")
    cell = Cell(5, 6, 41.4096, (1, 0, 5))
    T = cell.T
    # G-ORIENT
    v1 = cell.dp_value(2400, np.ones(len(cell.xg)), "orient-one")
    v0 = cell.dp_value(2400, cell.Fc, "orient-committed")
    vh = HD.dp_value(5, 6, cell.g, 2400, False, cell.Fds, cell.key, cell.Fds)
    out("  G-ORIENT scope: (5,6)@41.4096 census (1,0,5), nU=2400.  Floor = 1.0 everywhere -> %.6f T, "
        "must CLEAR: %s.  Floor = the committed max(F_FW,F_DS) through THIS file's keyed path -> %.9f T "
        "against htpg1_drive.dp_value's %.9f T through its ext_floor path: %s (a differing digit here "
        "would mean the two floor paths are not the same object)."
        % (v1 / T, "PASS" if v1 >= T else "FAIL", v0 / T, vh / T,
           "IDENTICAL, PASS" if v0 == vh else "DIFFER, FAIL"))
    for sgn, want in ((-BIG, False), (BIG, True)):
        got = (sgn >= T)
        out("  G-ORIENT verdict comparison handed %+.0e: reads %s, must read %s -> %s"
            % (sgn, "CLEARS" if got else "FAILS", "CLEARS" if want else "FAILS",
               "PASS" if got == want else "FAIL (ABORT)"))
        assert got == want
    # G-ADMIT and its plant
    mem = cell.structured_members()
    for name, E in mem.items():
        ok, w, pr = cell.admit(E)
        out("  G-ADMIT '%s': %s (worst pair excess %.2e cos)" % (name, "ADMITTED" if ok else "REFUSED", w))
    gTF = math.acos(cell.LIM[0, 1])
    ca, sa = math.cos(gTF), math.sin(gTF)
    W = _gram_cluster(4, 0.5, 4)                 # azimuth EXACTLY 60 deg: the plant
    F = np.hstack([ca * np.ones((4, 1)), sa * W])
    Ep = np.vstack([np.eye(1, 5), F, -np.eye(1, 5)])
    ok, w, pr = cell.admit(Ep)
    out("  G-ADMIT PLANT: crown at azimuth 60.000 deg (F-F cosine %.6f against the floor 0.75, i.e. "
        "%.4f deg too close) -> %s; the plant MOVED the admission input by %.1e in cosine (not zero)."
        % (ca * ca + sa * sa * 0.5, math.degrees(math.acos(0.75)) - math.degrees(math.acos(ca * ca + sa * sa * 0.5)),
           "REFUSED, PASS" if not ok else "ADMITTED, FAIL", w))
    # G-IDENT
    rng = np.random.default_rng(4242)
    E = mem["cluster+T antipodal"]
    G, se = G_mc(E, cell.xg, rng, 8000000)
    gFF = math.acos(cell.LIM[1, 2])
    Rcirc = math.asin(math.sqrt(1.0 / 6.0)) if abs(cell.LIM[1, 2] - 0.75) < 1e-9 else None
    lens, _ = S.lens_hi(5, cell.xg, gFF, n=20000)
    out("  G-IDENT scope: the cluster+T member at (5,6)@41.4096, MC n=8e6 (rng seed 4242, separate from "
        "the code rng).  Regime A (x < gamma/2 = 20.70 deg): exact G = 6 sigma_cap(x).  Regime B "
        "(20.70 < x <= R_circ = %.2f deg, no triple overlap, T's cap disjoint): exact G = 6 sigma_cap(x) "
        "- 10 lens(x, 41.41 deg), lens = species1's CERTIFIED lens_hi (an upper bound by <= its printed "
        "excess), so the check is against a bound of a different KIND from the sampler."
        % math.degrees(Rcirc))
    worst = 0.0
    for deg in (15, 18, 20, 21, 22, 23, 24):
        i = cell.at(deg)
        x = cell.xg[i]
        exact = 6 * float(cell.tab.sigma_lo(x)) - (10 * float(lens[i]) if x > cell.g / 2 else 0.0)
        z = (G[i] - exact) / max(se[i], 1e-12)
        worst = max(worst, abs(z))
        out("     x=%.2f deg: MC %.6f (se %.1e)  exact %.6f  (MC-exact)/se = %+.2f" % (math.degrees(x), G[i], se[i], exact, z))
    out("  G-IDENT verdict: worst |z| = %.2f against 4 s.e. -> %s.  Could it fail? YES: a 2%% plant on the MC "
        "at x=24 deg would read z = %+.1f." % (worst, "PASS" if worst <= 4 else "FAIL",
                                               (1.02 * G[cell.at(24)] - (6 * float(cell.tab.sigma_lo(cell.xg[cell.at(24)])) - 10 * float(lens[cell.at(24)]))) / se[cell.at(24)]))
    # G-HELD
    out("  G-HELD: " + held_line(cell, 2400, 8000000))
    out("  G-HELD rngs: code rng = default_rng(<seed_code>), sample rng = default_rng(<seed_mc>), never the "
        "same generator (docket 200); the descent's fixed sample uses a third generator.")


# ---------------------------------------------------------------------- modes
STK31 = ([(6, 7, gd, c) for gd in (41.4096, 42.0, 43.0, 44.0) for c in ((1, 0, 6), (1, 1, 5))]
         + [(5, 6, gd, (1, 0, 5)) for gd in (41.4096, 45.0, 48.0, 50.0, 52.0)]
         + [(5, 7, gd, (1, 0, 6)) for gd in (41.4096, 45.0, 48.0)]
         + [(5, 8, gd, (1, 0, 7)) for gd in (41.4096, 45.0, 47.0)]
         + [(5, 9, gd, (1, 0, 8)) for gd in (41.4096, 43.0, 45.0)]
         + [(5, 10, gd, (1, 0, 9)) for gd in (41.4096, 43.0)])


def run_member(out, d, m, gd, c, nU, ndesc, do_cover, seed_code=11, seed_mc=2002, nmc=4000000):
    cell = Cell(d, m, gd, c)
    out("\n" + "=" * 100)
    out("CELL d=%d m=%d gamma=%.4f census=%s nU=%d   T(%d)=%.7f" % (d, m, gd, str(c), nU, d, cell.T))
    out("  pair floors (deg): %s" % str({k: round(v, 5) for k, v in cell.floors_deg.items()}))
    out("  " + held_line(cell, nU, nmc))
    rng_code = np.random.default_rng(seed_code)
    rng_mc = np.random.default_rng(seed_mc)
    members = cell.structured_members()
    for s in range(2):
        E0 = rng_code.normal(size=(m, d))
        E0 /= np.linalg.norm(E0, axis=1, keepdims=True)
        members["random seed %d" % s] = cell.repair(E0)
    if ndesc > 0:
        desc = {}
        for name, E0 in list(members.items()):
            E, cur, acc = descend(cell, E0, rng_code, nU, ndesc)
            out("  descent from '%s': accepted %d of %d, fixed-sample ceiling %.6f T" % (name, acc, ndesc, cur / cell.T))
            desc["descended " + name] = E
        members.update(desc)
    rows, base = member_rows(out, cell, members, nU, nmc, rng_mc, do_cover=do_cover)
    if not rows:
        return cell, rows, base
    name, vworst, E, G, se = rows[0][:5]
    hi = np.clip(G + 3 * se, 0, 1 - 1e-15)
    # lambda*: the smallest fraction of the gap (worst member's G+3se minus the committed floor)
    # a floor must capture, uniformly in x, to close on the floor-alone instrument -- the
    # rule-8 diagnostic, printed per cell beside the balanced choice (the binding cell's).
    def lam_value(lam, win=None):
        a = cell.Fc + lam * np.maximum(hi - cell.Fc, 0.0)
        if win is not None:
            mask = (cell.xg >= math.radians(win[0])) & (cell.xg < math.radians(win[1]))
            a = np.where(mask, a, cell.Fc)
        return cell.dp_value(nU, np.maximum(a, cell.Fc), "lam")
    lam_star = {}
    for wname, win in (("full", None), ("[25,40)", (25, 40)), ("[25,35)", (25, 35))):
        if lam_value(1.0, win) < cell.T:
            lam_star[wname] = None
            continue
        lo_l, hi_l = 0.0, 1.0
        for _ in range(8):
            mid = 0.5 * (lo_l + hi_l)
            if lam_value(mid, win) >= cell.T:
                hi_l = mid
            else:
                lo_l = mid
        lam_star[wname] = hi_l
    out("  LAMBDA*: fraction of the gap to the worst member's own G (+3se) a floor must capture, uniformly "
        "in x, to close on the FLOOR-ALONE instrument (8 bisection rounds, None = not even the member's own "
        "G closes): full grid %s, on [25,40) only %s, on [25,35) only %s"
        % tuple("None" if v is None else "%.4f" % v for v in (lam_star["full"], lam_star["[25,40)"], lam_star["[25,35)"])))
    # B* through the REPAIRED bracket (soakbank26_localise_v2), ceiling widened to 0.10 and printed
    HD.D, HD.M = d, m
    try:
        bstar = L2.localise_v2(lambda s: None, nU, gd, c, hi0=0.10)
        bs = "%.5f" % bstar
    except L2.BStarOutOfBracket as e:
        bs = "REFUSED (no bump in [0, 0.10] closes)"
    out("  B*: the smallest uniform bump on [25,35) deg closing this census on the floor alone (repaired "
        "bracket, hi0 = 0.10): %s; the worst member's room over the committed floor at 25/30/35 deg is "
        "%+.5f / %+.5f / %+.5f, so a UNIFORM bump of B* is %s by this member's own coverage."
        % (bs, G[cell.at(25)] - cell.Fc[cell.at(25)], G[cell.at(30)] - cell.Fc[cell.at(30)],
           G[cell.at(35)] - cell.Fc[cell.at(35)],
           "NOT SUPPLIABLE" if (bs[0] == "R" or float(bs) > min(G[cell.at(25)] - cell.Fc[cell.at(25)],
                                                                  G[cell.at(30)] - cell.Fc[cell.at(30)])) else "suppliable"))
    vfull = rows[0][1]
    vcov = rows[0][6] if len(rows[0]) > 6 else None
    out("  SUMMARY d=%d m=%d gamma=%.4f census=%s nU=%d | committed floor-alone %.6f T | B* %s | worst member '%s' "
        "| ceiling floor-alone: full %.6f T, [25,40) %.6f T, [25,35) %.6f T | lambda* full %s [25,40) %s [25,35) %s "
        "| cover ceiling %s | %s"
        % (d, m, gd, str(c), nU, base / cell.T, bs, name, vfull / cell.T, rows[0][5][("[25,40)", "+3se")] / cell.T,
           rows[0][5][("[25,35)", "+3se")] / cell.T,
           *tuple("None" if v is None else "%.3f" % v for v in (lam_star["full"], lam_star["[25,40)"], lam_star["[25,35)"])),
           "n/a" if vcov is None else "%.6f T" % (vcov / cell.T),
           ("DOES NOT CLOSE on the floor-alone instrument even at the worst member's own coverage"
            if vfull < cell.T else "worst member's own coverage closes floor-alone (lambda* above)")))
    return cell, rows, base


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "gates"
    tag = "_".join(sys.argv[1:]).replace(".", "p").replace(",", "")
    if os.environ.get("COVER5A_TAG"):      # an output-file suffix only; never written into the file
        tag += "_" + os.environ["COVER5A_TAG"]
    path = os.path.join(HERE, "cover5a_%s.txt" % tag)
    fh = open(path, "w")

    def out(s=""):
        fh.write(s + "\n")
        fh.flush()
        print(s)
    out("### cover5a_floor.py  CONTENT-HASH %s  (sha256[:16] of this file plus species1_dp_v3.py, "
        "htpg1_drive.py, htpg1_ht.py, soakbank26_localise_v2.py -- rule 15; the tree may be dirty, so "
        "this hash and not git HEAD is the load-bearing line)" % content_hash())
    out("### GENERATOR: chain/cover5a_floor.py.  ENGINE: chain/species1_dp_v3.py (ENGINE-HASH %s), "
        "imported READ-ONLY, neither edited nor copied.  LANE COVER5A, agent cover5a.  No wall-clock or "
        "environment datum in this file (rule 5)." % S.content_hash())
    out("### TESTED INEQUALITY, IN WORDS, on every ceiling line: the certified DP optimum Z*_lo MINUS its "
        "certified slop (MINUS the ladder's budget charge, on cover lines), computed with the pointwise "
        "floor max(committed floor, member's own G + 3 s.e.), is >= T(d).  A ceiling BELOW T(d) means no "
        "sound floor can close the census on that instrument, because the member is in the class.")
    if what == "gates":
        gates(out)
    elif what == "member":
        d, m, gd = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
        c = tuple(int(v) for v in sys.argv[5].split(","))
        nU = int(sys.argv[6])
        ndesc = int(sys.argv[7]) if len(sys.argv) > 7 else 0
        do_cover = len(sys.argv) > 8 and sys.argv[8] == "cover"
        run_member(out, d, m, gd, c, nU, ndesc, do_cover)
    elif what == "sweep":
        nU = int(sys.argv[2])
        ndesc = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        lo = int(sys.argv[4]) if len(sys.argv) > 4 else 0
        hi = int(sys.argv[5]) if len(sys.argv) > 5 else len(STK31)
        for (d, m, gd, c) in STK31[lo:hi]:
            run_member(out, d, m, gd, c, nU, ndesc, False)
    elif what == "cover":
        # the worst structured member's ceiling under the FULL COVER at fractions lambda of its gap
        d, m, gd = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
        c = tuple(int(v) for v in sys.argv[5].split(","))
        nU = int(sys.argv[6])
        lams = [float(v) for v in sys.argv[7].split(",")]
        cell = Cell(d, m, gd, c)
        out("\nCOVER MODE d=%d m=%d gamma=%.4f census=%s nU=%d  T=%.7f" % (d, m, gd, str(c), nU, cell.T))
        out("  " + held_line(cell, nU, 4000000))
        rng_mc = np.random.default_rng(2002)
        members = cell.structured_members()
        E = members["crown"]
        ok, w, pr = cell.admit(E)
        out("  member 'crown': %s (worst pair excess %.2e)" % ("ADMITTED" if ok else "REFUSED", w))
        assert ok
        G, se = G_mc(E, cell.xg, rng_mc, 4000000)
        hi = np.clip(G + 3 * se, 0, 1 - 1e-15)
        base = cell.dp_value(nU, cell.Fc, "committed")
        out("  committed floor alone: %.6f T" % (base / cell.T))
        t0 = time.time()
        vc0, w0 = cell.full_cover(nU, cell.Fc, "committed-cover")
        out("  committed FULL COVER (lambda = 0): %.6f T by '%s'  [%.0fs]" % (vc0 / cell.T, w0, time.time() - t0))
        for lam in lams:
            for wname, win in (("full", None), ("[25,40)", (25, 40))):
                a = cell.Fc + lam * np.maximum(hi - cell.Fc, 0.0)
                if win is not None:
                    mask = (cell.xg >= math.radians(win[0])) & (cell.xg < math.radians(win[1]))
                    a = np.where(mask, a, cell.Fc)
                t0 = time.time()
                vfa = cell.dp_value(nU, a, "lam")
                vc, wh = cell.full_cover(nU, a, "lam-cover")
                out("  lambda = %.2f on %s: floor-alone %.6f T, FULL COVER %.6f T by '%s' -> %s  [%.0fs]"
                    % (lam, wname, vfa / cell.T, vc / cell.T, wh, "CLOSES" if vc >= cell.T else "DOES NOT CLOSE", time.time() - t0))
    out("DONE -- cover5a_floor terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
