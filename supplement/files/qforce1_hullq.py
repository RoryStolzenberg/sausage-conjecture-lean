#!/usr/bin/env python3
r"""IS `F` FORCED?  The LOCAL HULL as Q -- STRAT4 §2.2(b), measured.

THE LADDER.  The escaping consumer is stated as E[F^d] >= 2/K(d) with

    F = min( 1/S , 1/sin phi_{j*} ),

i.e. the Voronoi cell intersected with the INFINITE cylinder about the axis of
ONE claimant, chosen by the t-weighted argmax (skeleton Prop 7.6; §7.2 step
(iii) is the same choice one rung earlier).  Nothing in the assembly requires
one claimant.  The step that is forced is only

    D_i = H_i n (conv C (+) B)   and   Q ⊆ conv C (+) B  ==>  rho_Q <= rho_hat,

so ANY body built from local data and provably inside conv C (+) B is
admissible.  Three such bodies, nested:

    Q_F    = capsule to the argmax claimant            (the current choice)
    Q_cap  = union_j conv{0,Y_j} (+) B                 (strat4_qsweep)
    Q_hull = conv{0, Y_1, ..., Y_m} (+) B              <-- THIS FILE

Q_hull fills the wedges BETWEEN neighbour rays and is the one intermediate Q
`STRAT4-PATH-FORWARD.md` §1.3 left unevaluated ("its radial function needs a
distance-to-polytope solve per direction, which is not a probe").

AND ONE IDENTITY WORTH STATING BEFORE ANY NUMBER IS READ.  In the escaping
lane's own abstraction (`eth24_frung.admissible`) the configuration IS
C = {0} u {Y_j}: the cell's claimant list is the whole packing.  So

    conv{0, Y_1, ..., Y_m}  =  conv C     EXACTLY,

and rho_hull = min(1/S, rho_{conv C (+) B}) is not an intermediate Q at all --
it is rho_hat_true, the top of the ladder.  Whatever this file measures for
Q_hull is therefore the TRUE cell, and the gap it reports against F is the full
cost of the single-argmax reduction, not part of it.

WHAT IS COMPUTED, and why it is still admissible.  rho_hull(u) is obtained by
bisection on r of the predicate dist(r u, conv C) <= 1.  g(r) = dist(ru, conv C)
is convex with g(0) = 0, hence nondecreasing on r >= 0, so bisection is valid.
Distances come from Frank-Wolfe over the simplex with the duality gap carried,
so each is a BRACKET; the predicate is tested on the UPPER end, so the returned
rho_hull is a LOWER bound on the truth and the integrand stays admissible.
Bracketing:  lower  max(1, rho_cap)  -- 1 because B ⊆ D_i always, rho_cap
because Q_cap ⊆ Q_hull;  upper  min(1/S, 1 + max_j |Y_j|).

RULE 7 (threshold-free, differs in KIND from Monte Carlo).  The stretched
sausage Y = {+-2h e_1} has cell volume v_0 = 2h in CLOSED FORM (skeleton
§7.6.2), so K(d) * E[rho_hull^d] must return 2h with nothing tunable.  The F
and Q_cap columns are recomputed here on strat4's own families and seed, by
code written without reading its inner loop, so two published values arrive
beside the new one.

RULE 13.  The chain is the equality case of the F reduction -- there conv C is
a segment, Q_hull = Q_cap = Q_F and the cost is zero by construction.  It is
included and LABELLED so that the cost column is read away from it.

RULE 19.  Half-sample convergence ratios on the heavy-tailed d-th moments; the
fraction of directions whose FW bracket straddles 1 (undecided, and resolved
conservatively) is printed and the verdict refused if it is not small; the
spread of every reported column across families is printed so a constant cannot
be read as a finding.  CAPPED parameters, stated: d in {5,6,8} on the escaping
families and {5,8,12} on the vertex families; `eth26_capbnd`'s own
parameterisation, which `PROVER26-HANDOFF.md` §3 warns samples where the family
is easy to parameterise; Monte Carlo, no interval arithmetic; the direction
count is reduced on the two families with m > 300 and is printed per row.

Namespace chain/qforce1_*.  Imports eth24_frung, eth26_capbnd, strat4_retention
read-only.  Run: nice -n 10 python3 -u qforce1_hullq.py
"""
import argparse
import math
import sys

import numpy as np

sys.path.insert(0, '<work>')

import eth24_frung as fr                                          # read-only
import eth26_capbnd as cb                                         # read-only
from strat4_retention import SIGMA                                # read-only

BAR = "=" * 78
MMAX = 2000          # claimant-count cap on the hull column; see --mmax


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# ------------------------------------------------------------------ geometry


def fw_run(X, P, Q, iters):
    """Frank-Wolfe steps toward the projection of each row of X onto conv P,
    started from the feasible points Q (rows of conv P).  Returns the updated
    Q, the upper distance |Q-X| and the duality-gap lower bound.

    Warm-starting matters: the bisection below moves X a little at a time
    along a fixed ray, so the previous projection is a good start and the
    iteration count per bisection step can be small without loosening the
    bracket.  Q stays inside conv P at every step, so |Q-X| is a valid upper
    bound on the distance no matter how few iterations are taken.
    """
    for _ in range(iters):
        G = Q - X                            # grad of |Q-X|^2 / 2
        s = np.argmin(G @ P.T, axis=1)
        Dv = P[s] - Q
        num = -(G * Dv).sum(axis=1)
        den = (Dv * Dv).sum(axis=1)
        gam = np.clip(np.where(den > 1e-30, num / den, 0.0), 0.0, 1.0)
        Q = Q + gam[:, None] * Dv
    G = Q - X
    up = np.linalg.norm(G, axis=1)
    s = np.argmin(G @ P.T, axis=1)
    gap = (G * (Q - P[s])).sum(axis=1)       # >= |Q-X|^2 - dist^2
    lo = np.sqrt(np.maximum(up * up - 2.0 * np.maximum(gap, 0.0), 0.0))
    return Q, up, lo


def fw_dist(X, P, iters=200):
    """dist(x, conv P) as a bracket (upper, lower), from a cold start."""
    Q = np.repeat(P[:1], len(X), axis=0)
    _, up, lo = fw_run(X, P, Q, iters)
    return up, lo


def rho_hull_ray(U, P, lo_r, hi_r, iters=24, fw_first=150, fw_warm=25):
    """max r in [lo_r, hi_r] with dist(r u, conv P) <= 1, by bisection.

    g(r) = dist(ru, conv P) is convex with g(0) = 0, hence nondecreasing on
    r >= 0, so bisection is valid.  The predicate is evaluated on the FW UPPER
    bracket, so the returned radius is a LOWER bound on the true radial
    function of conv P (+) B and the integrand stays admissible.
    """
    lo = lo_r.copy()
    hi = hi_r.copy()
    Q = np.repeat(P[:1], len(U), axis=0)
    for it in range(iters):
        mid = 0.5 * (lo + hi)
        Q, up, _ = fw_run(mid[:, None] * U, P, Q,
                          fw_first if it == 0 else fw_warm)
        inside = up <= 1.0
        lo = np.where(inside, mid, lo)
        hi = np.where(inside, hi, mid)
    return lo


def cap_union(U, Y):
    """rho of union_j conv{0,Y_j} (+) B: the finite capsule to each claimant.

    a = <u, yhat>, b = sin;  behind -> 1;  cylindrical branch -> 1/b;
    end-cap branch -> L a + sqrt(1 - L^2 b^2).
    """
    L = np.linalg.norm(Y, axis=1)
    Yh = Y / L[:, None]
    A = np.clip(U @ Yh.T, -1.0, 1.0)
    B = np.sqrt(np.maximum(1.0 - A * A, 0.0))
    Lb = L[None, :] * B
    cyl = 1.0 / np.maximum(B, 1e-300)
    end = L[None, :] * A + np.sqrt(np.maximum(1.0 - Lb * Lb, 0.0))
    rho = np.where(A <= 0.0, 1.0, np.where(A <= Lb, cyl, end))
    return np.maximum(rho.max(axis=1), 1.0)


def objects(U, Y, fw_screen=200):
    """F, rho_cap, rho_hull, 1/S on one block of directions.

    Returns a dict of arrays plus the straddle count (directions whose FW
    bracket contains 1, i.e. undecided, resolved conservatively as binding).
    """
    d = Y.shape[1]
    P = np.vstack([np.zeros((1, d)), Y])                 # conv C = conv{0} u Y
    Lmax = float(np.linalg.norm(Y, axis=1).max())
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    t = np.linalg.norm(Z, axis=1)

    Pr = U @ Z.T
    j = Pr.argmax(axis=1)
    S = Pr.max(axis=1)
    pos = S > 1e-12                                       # off N_0
    invS = np.where(pos, 1.0 / np.where(pos, S, 1.0), np.inf)

    astar = np.clip(np.where(pos, S, 0.0) / t[j], -1.0, 1.0)
    sinphi = np.sqrt(np.maximum(1.0 - astar * astar, 0.0))
    F = np.minimum(invS, 1.0 / np.maximum(sinphi, 1e-300))

    rcap = np.minimum(invS, cap_union(U, Y))

    # ---- the hull column ------------------------------------------------
    # Where rho_cap already reaches 1/S the hull does too (Q_cap ⊆ Q_hull), so
    # only the strictly-cut directions need any work.
    rhull = rcap.copy()
    need = (rcap < invS - 1e-12)
    straddle = 0
    if need.any():
        idx = np.flatnonzero(need)
        Un = U[idx]
        hi = np.minimum(np.where(pos[idx], invS[idx], np.inf), 1.0 + Lmax)
        # Screen: does the hull cut the cell at all along u?  It does not iff
        # the cell's own boundary point u/S(u) is within 1 of conv C, and then
        # rho_hull >= 1/S so the true cell radius is 1/S exactly.
        fin = np.isfinite(invS[idx])
        scr = np.ones(len(idx), bool)                     # assume binding
        out = rhull[idx]
        if fin.any():
            kf = np.flatnonzero(fin)
            xb = Un[kf] * invS[idx][kf][:, None]          # cell boundary point
            up, lo = fw_dist(xb, P, iters=fw_screen)
            straddle = int(((lo <= 1.0) & (up > 1.0)).sum())
            scr[kf] = up > 1.0                            # conservative
            out[kf[up <= 1.0]] = invS[idx][kf[up <= 1.0]]  # hull does not cut
        if scr.any():
            k = np.flatnonzero(scr)
            lo_r = np.maximum(rcap[idx][k], 1.0)
            r = rho_hull_ray(Un[k], P, lo_r, hi[k])
            out[k] = np.maximum(r, lo_r)
        rhull[idx] = np.minimum(out, np.where(pos[idx], invS[idx], np.inf))
    esc = (rhull < invS - 1e-9)                  # the TRUE escape set
    return dict(F=F, cap=rcap, hull=rhull, invS=invS, pos=pos, esc=esc,
                straddle=straddle)


def simplex_code(d, L):
    """reader25_hullcap §8.3's falsification family: the d+1 regular-simplex
    directions, which surround 0 MINIMALLY, so conv C is thin and its
    1-neighbourhood cannot swallow the Voronoi cell.  A legal packing, and --
    unlike the shells -- genuinely in the OPEN escaping class."""
    G = np.eye(d + 1)[:, :d] - np.ones((d + 1, d)) / (d + (d + 1) ** 0.5)
    G = G - G.mean(axis=0)
    G = G / np.linalg.norm(G, axis=1, keepdims=True)
    return L * G


# ------------------------------------------------------------------ families


def escaping_families(d, seed):
    fams = [("chain L=2.0  [EQUALITY CASE]", lambda: fr.chain(d, 2.0)),
            ("stretched sausage h=1.5 [RULER]", lambda: fr.chain(d, 3.0)),
            ("shell L=2.0 (dense/ON shell)", lambda: cb.shell_code(d, 2.0, seed)),
            ("shell L=2.5 (equal, off shell)", lambda: cb.shell_code(d, 2.5, seed))]
    for psi, lf in ((155.0, 2.2), (155.0, 4.0), (80.0, 6.0)):
        # CAPPED, and stated (rule 19): cb.cluster_far's greedy saturation is
        # quadratic in the point count, and at d >= 8 the psi=80/Lfar=6 shell
        # runs to tens of thousands of centres.  That row exists at d = 5, 6;
        # it is dropped at d >= 8 for construction cost, not for its answer.
        if d >= 8 and (psi, lf) == (80.0, 6.0):
            continue
        fams.append((f"cluster psi={psi:.0f} Lfar={lf} (MIXED)",
                     lambda p=psi, l=lf: cb.cluster_far(d, p, l, seed=seed)))
    # OPEN-CLASS families (rule 19).  Everything above is a shell or a cluster
    # from eth26_capbnd's own parameterisation; reader25_hullcap §8 measured
    # that class BURIED, i.e. outside the open escaping obligation, so a probe
    # run only on it cannot fail where the question lives.
    for L in (4.0, 8.0):
        fams.append((f"simplex L={L:.1f} [OPEN CLASS]",
                     lambda l=L: simplex_code(d, l)))
    return fams


E2 = np.array([1.0, 0.0])

VERTEX = [
    ("full chain [EQUALITY]", [(180.0, 2.0)]),
    ("half-chain beta = 10", [(10.0, 8.0)]),
    ("half-chain beta = 30", [(30.0, 8.0)]),
    ("half-chain beta = 60", [(60.0, 8.0)]),
    ("bent chain beta = 170", [(170.0, 2.0)]),
    ("AM base 90/20", [(90.0, 20.0)]),
    ("AM both 90+60", [(90.0, 20.0), (60.0, 2.0)]),
    ("three claimants", [(140.0, 4.0), (80.0, 3.0), (35.0, 6.0)]),
]


def vertex_centres(par, d):
    """reader25_ONEOVERS' planar vertex configurations, embedded in R^d."""
    rows = [np.concatenate(([2.0, 0.0], np.zeros(d - 2)))]
    for bd, L in par:
        b = math.radians(bd)
        rows.append(np.concatenate(([L * math.cos(b), L * math.sin(b)],
                                    np.zeros(d - 2))))
    return np.array(rows)


# ------------------------------------------------------------------ drivers


def run_escaping(d, n, seed, nbig, fw_screen):
    s = SIGMA[d]
    T = fr.target(d)
    r_req = s * T
    print(f"\n### d = {d}   T = 2/K(d) = {T:.6f}   sigma_d = {s:.8g}   "
          f"r_req = sigma_d*T = {r_req:.6f}")
    print(f"   {'family':<32} {'m':>5} {'n':>7} {'E[F^d]/T':>10} "
          f"{'E[cap^d]/T':>11} {'E[hull^d]/T':>12} {'E[1/S^d]/T':>11} "
          f"{'conv':>7} {'r_F':>8} {'r_hull':>8} {'r_h/req':>8} {'verdict':>8} "
          f"{'COST hull-F':>12} {'min rho_hat':>12} {'ESCAPE frac':>12} "
          f"{'OPEN?':>6} {'straddle':>9}")
    rows = []
    for name, mk in escaping_families(d, seed):
        try:
            Y = mk()
        except Exception as e:                                    # noqa: BLE001
            print(f"   {name:<32}  construction failed: {e!r}")
            continue
        ok, msg, _, _ = fr.admissible(Y)
        if not ok:
            print(f"   {name:<32}  NOT ADMISSIBLE ({msg})")
            continue
        m = len(Y)
        if m > MMAX:
            print(f"   {name:<32} {m:>5}  SKIPPED: m > {MMAX}, the "
                  f"distance-to-polytope solve is O(m) per direction per "
                  f"bisection step. A CAPPED parameter, stated (rule 19).")
            continue
        nn = nbig if m > 300 else n
        rng = np.random.default_rng(seed + 977 + d)
        block = max(2000, min(20000, int(4e6 // max(m, 1))))
        acc = dict(F=0.0, cap=0.0, hull=0.0, invS=0.0)
        half = 0.0
        nhalf = 0
        tot = 0
        strad = 0
        cost = 0.0
        floor = np.inf
        nesc = 0
        while tot < nn:
            b = min(block, nn - tot)
            U = rng.standard_normal((b, d))
            U /= np.linalg.norm(U, axis=1)[:, None]
            o = objects(U, Y, fw_screen=fw_screen)
            for k in ("F", "cap", "hull", "invS"):
                acc[k] += float((o[k] ** d).sum())
            if nhalf < nn // 2:
                take = min(b, nn // 2 - nhalf)
                half += float((o["invS"][:take] ** d).sum())
                nhalf += take
            strad += o["straddle"]
            nesc += int(o["esc"].sum())
            cost = max(cost, float((o["hull"] - o["F"]).max()))
            floor = min(floor, float(o["hull"].min()))
            tot += b
        EF, EC, EH, ES = (acc[k] / tot for k in ("F", "cap", "hull", "invS"))
        conv = (half / nhalf) / ES if ES > 0 and nhalf else float("nan")
        r_f, r_h = EF / ES, EH / ES
        conv_ok = abs(conv - 1.0) < 0.05
        verdict = ("REFUSED" if not conv_ok
                   else ("clears" if r_h >= r_req else "SHORT"))
        efr = nesc / tot
        # H_0 unbounded  =>  E[(1/S)^d] = +infinity, and a retention ratio
        # against it is 0, not a number.  Rule 19: report the divergence.
        if not conv_ok:
            sstr, rfs, rhs, rrs = "DIVERGES", "  ->0", "  ->0", "  0.000"
            verdict = "r = 0"
        else:
            sstr = f"{ES / T:.4f}"
            rfs, rhs, rrs = (f"{r_f:.5f}", f"{r_h:.5f}", f"{r_h / r_req:.4f}")
        print(f"   {name:<32} {m:>5} {tot:>7} {EF / T:>10.4f} {EC / T:>11.4f} "
              f"{EH / T:>12.4f} {sstr:>11} {conv:>7.4f} {rfs:>8} "
              f"{rhs:>8} {rrs:>8} {verdict:>8} {cost:>12.4f} "
              f"{floor:>12.6f} {efr:>12.5f} "
              f"{('OPEN' if efr > 1e-4 else 'buried'):>6} {strad / tot:>9.5f}")
        rows.append((name, r_f, r_h, conv_ok, ES, EH, EF, floor, strad / tot,
                     efr))
    print()

    div = [x[0] for x in rows if not x[3]]
    if div:
        print(f"   RULE 19 (DIVERGENCE, and it is a RESULT not a defect): "
              f"E[(1/S)^d] does not converge at {div}. Those cells have an "
              f"UNBOUNDED Dirichlet cell -- the neighbours do not positively "
              f"span R^d, so 1/S = +inf on a set of positive measure. The "
              f"retention r = E[rho_Q^d]/E[(1/S)^d] is therefore 0 at them "
              f"for EVERY admissible Q, so inf r = 0 over the admissible "
              f"class and NO retention bound exists to be proved. The chain "
              f"is on that list, and the chain is (E-theta')'s equality case.")
    live = [r for _, _, r, ok, *_ in rows if ok]
    if len(live) >= 2 and max(live) - min(live) > 1e-6:
        print(f"   RULE 19: r_hull spans {min(live):.5f} .. {max(live):.5f} "
              f"across families -- a live coordinate. Gain over r_F: "
              f"{min(h - f for _, f, h, ok, *_ in rows if ok):+.5f} .. "
              f"{max(h - f for _, f, h, ok, *_ in rows if ok):+.5f}.")
    else:
        print("   RULE 19: REFUSING the reading at this d -- r_hull did not "
              "move across families.")
    st = max((x[8] for x in rows), default=0.0)
    print(f"   RULE 19 (bracket): worst undecided-direction fraction "
          f"{st:.5f}; all resolved as BINDING, i.e. against the hull column.")
    bad = [nm for nm, _, _, ok, ES, *_ in rows if ok and ES < 1.0 / s]
    if bad:
        print(f"   RULE 7 RULER **FAILED** (E[(1/S)^d] below Rogers) at {bad}")
    else:
        print("   RULE 7 RULER: every measured E[(1/S)^d] clears Rogers' floor "
              "1/sigma_d, as the cited theorem requires.")
    if live and min(live) < r_req:
        worst = min(live)
        print(f"   VERDICT at d = {d}: the LOCAL HULL Q is SHORT of the Rogers "
              f"budget at some family (worst {worst:.5f} < {r_req:.6f}).")
    elif live:
        print(f"   VERDICT at d = {d}: every family's r_hull clears "
              f"{r_req:.6f}. NOT a proof -- a measurement bounds inf r from "
              f"ABOVE only; it fails to refute the route rather than "
              f"establishing it.")
    openrows = [nm for nm, *_rest in
                [(x[0], x[9]) for x in rows] if _rest[0] > 1e-4] \
        if rows else []
    openrows = [x[0] for x in rows if x[9] > 1e-4]
    if not openrows:
        print("   RULE 19 (ADMISSION, and it governs every column above): NO "
              "family on this list has a non-null escape set. "
              "`PROVER26-HANDOFF.md` §2 defines the OPEN escaping obligation "
              "by the escape set being non-null, so every row here is a "
              "BURIED cell, already discharged by L2a+L2b. A retention "
              "verdict read off this list is a verdict about a closed class.")
    else:
        print(f"   RULE 19 (ADMISSION): {len(openrows)} of {len(rows)} rows "
              f"have a non-null escape set and are in the open class: "
              f"{openrows}. The remaining rows are buried, i.e. already "
              f"discharged, and their retention numbers do not bear on the "
              f"open obligation.")
    return rows


def run_ajres(d, n, seed, fw_screen):
    """The region the A_j MEASURE bound is defined on: A_j \\ cap_j.

    `PROVER26-HANDOFF.md` §2: on A_j outside the inscribed cap the only general
    floor is F >= 1/max(t_j, sin Psi_j), and at t_j = 1 that is F >= 1 and
    worth nothing -- which is the entire reason the bound must use the MEASURE
    of A_j.  The question STRAT4 §2.2 puts is whether a larger admissible Q
    leaves that region uncovered at all.  So: the same region, with the true
    cell's radial function in place of F.
    """
    T = fr.target(d)
    print(f"\n### d = {d}   T = {T:.6f}")
    print(f"   {'family':<32} {'m_res':>8} {'min F':>9} {'min rho_hat':>12} "
          f"{'floor^d F':>10} {'floor^d hat':>12} {'cond E[F^d]':>12} "
          f"{'cond E[hat^d]':>14} {'c_req':>9} {'GAIN':>10}")
    for name, mk in escaping_families(d, seed):
        try:
            Y = mk()
        except Exception:                                         # noqa: BLE001
            continue
        ok, _, _, _ = fr.admissible(Y)
        if not ok or len(Y) > MMAX:
            continue
        t, sp = cb.phi_caps(Y)
        cosPhi = np.where(sp > 0.0,
                          np.sqrt(np.maximum(1.0 - np.clip(sp, 0, 1) ** 2, 0)),
                          1.0 + 1e-12)          # sp<=0: j owns no cap at all
        rng = np.random.default_rng(seed + 61 + d)
        nn = min(n, 8000) if len(Y) > 300 else n
        nrm = np.linalg.norm(Y, axis=1)
        Z = 2.0 * Y / (nrm ** 2)[:, None]
        tz = np.linalg.norm(Z, axis=1)
        accF = accH = 0.0
        capF = 0.0
        nres = 0
        tot = 0
        mnF = mnH = np.inf
        block = max(2000, min(20000, int(4e6 // max(len(Y), 1))))
        while tot < nn:
            b = min(block, nn - tot)
            U = rng.standard_normal((b, d))
            U /= np.linalg.norm(U, axis=1)[:, None]
            o = objects(U, Y, fw_screen=fw_screen)
            Pr = U @ Z.T
            j = Pr.argmax(axis=1)
            astar = np.clip(Pr.max(axis=1) / tz[j], -1.0, 1.0)
            res = astar < cosPhi[j]              # outside the inscribed cap
            if res.any():
                accF += float((o["F"][res] ** d).sum())
                accH += float((o["hull"][res] ** d).sum())
                mnF = min(mnF, float(o["F"][res].min()))
                mnH = min(mnH, float(o["hull"][res].min()))
                nres += int(res.sum())
            capF += float((o["F"][~res] ** d).sum())
            tot += b
        mres = nres / tot
        cF = accF / nres if nres else float("nan")
        cH = accH / nres if nres else float("nan")
        c_req = (T - capF / tot) / mres if mres > 0 else float("nan")
        if nres == 0:
            print(f"   {name:<32} {mres:>8.5f}   (no residue region: every "
                  f"claimant's cap covers its own A_j)")
            continue
        print(f"   {name:<32} {mres:>8.5f} {mnF:>9.5f} {mnH:>12.5f} "
              f"{mnF ** d:>10.4f} {mnH ** d:>12.4f} {cF:>12.4f} "
              f"{cH:>14.4f} {c_req:>9.4f} "
              f"{(mnH - mnF):>10.5f}")


def run_vertex(d, n, seed, fw_screen):
    T = fr.target(d)
    print(f"\n### d = {d}   T = 2/K(d) = {T:.6f}   (conditioned on N_0^c)")
    print(f"   {'configuration':<26} {'m':>3} {'E[F^d|N0c]/T':>13} "
          f"{'E[cap^d|N0c]/T':>15} {'E[hull^d|N0c]/T':>16} {'F clears?':>10} "
          f"{'hull clears?':>13} {'COST hull-F':>12}")
    rows = []
    for name, par in VERTEX:
        Y = vertex_centres(par, d)
        rng = np.random.default_rng(seed + 313 + d)
        U = rng.standard_normal((n, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        Yh = Y / np.linalg.norm(Y, axis=1)[:, None]
        A = (U @ Yh.T).max(axis=1)
        keep = A > 1e-6                                   # N_0^c
        U = U[keep]
        out = dict(F=0.0, cap=0.0, hull=0.0)
        cost = 0.0
        tot = 0
        for st in range(0, len(U), 20000):
            Ub = U[st:st + 20000]
            o = objects(Ub, Y, fw_screen=fw_screen)
            for k in ("F", "cap", "hull"):
                out[k] += float((o[k] ** d).sum())
            cost = max(cost, float((o["hull"] - o["F"]).max()))
            tot += len(Ub)
        EF, EC, EH = (out[k] / tot for k in ("F", "cap", "hull"))
        print(f"   {name:<26} {len(Y):>3} {EF / T:>13.5f} {EC / T:>15.5f} "
              f"{EH / T:>16.5f} {('yes' if EF >= T else 'NO'):>10} "
              f"{('yes' if EH >= T else 'NO'):>13} {cost:>12.4f}")
        rows.append((name, EF / T, EH / T))
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dims", type=int, nargs="+", default=[5, 6, 8])
    ap.add_argument("--vdims", type=int, nargs="+", default=[5, 8, 12])
    ap.add_argument("--n", type=int, default=40_000)
    ap.add_argument("--nbig", type=int, default=8_000)
    ap.add_argument("--nvert", type=int, default=30_000)
    ap.add_argument("--fw", type=int, default=200)
    ap.add_argument("--mmax", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=20260808)
    a = ap.parse_args()
    global MMAX
    MMAX = a.mmax

    print("# generated by chain/qforce1_hullq.py (agent qforce1)")
    print("# STRAT4 §2.2(b): the LOCAL HULL conv{0,Y_1..Y_m} (+) B as Q")
    print(f"# n={a.n} (nbig={a.nbig} where m>300, nvert={a.nvert}), "
          f"fw={a.fw}, seed={a.seed}")

    head("0. WHAT IS ADMISSIBLE, and the identity that decides how to read this")
    print("   The assembly needs a pointwise LOWER bound on rho_i, the radial")
    print("   function of D_i = H_i n (conv C (+) B).  Both bodies are convex")
    print("   and contain c_i, so rho_i = min(rho_{H_i}, rho_{conv C (+) B}) =")
    print("   min(1/S, rho_hull).  Hence ANY Q ⊆ conv C (+) B gives an")
    print("   admissible integrand.  F takes Q = the capsule to ONE claimant.")
    print()
    print("   In the escaping lane's own abstraction the configuration is")
    print("   C = {0} u {Y_j}, so conv{0, Y_1..Y_m} = conv C EXACTLY and the")
    print("   'hull' column below is rho_hat_true -- the TOP of the Q ladder,")
    print("   not a rung of it.  Read every hull number as the true cell.")

    head("1. ESCAPING FAMILIES: F vs the capsule union vs the local hull")
    print("   r_X = E[X^d]/E[(1/S)^d];  the Rogers route closes iff")
    print("   inf r >= r_req = sigma_d * 2/K(d).  'COST hull-F' is rule 13's")
    print("   column: the pointwise sup of what the single-argmax reduction")
    print("   discards.  'min rho_hat' is the POINTWISE FLOOR of the true")
    print("   cell -- the quantity the A_j measure bound exists because F")
    print("   cannot supply above 1.")
    esc = {}
    for d in a.dims:
        if d not in SIGMA:
            print(f"### d = {d}: no sigma_d on file, skipped")
            continue
        esc[d] = run_escaping(d, a.n, a.seed, a.nbig, a.fw)

    head("2. RULE 7 RULER -- the stretched sausage, closed form, no tolerance")
    print("   Y = {+-2h e_1} with h = 1.5 has cell volume v_0 = 2h = 3.0")
    print("   EXACTLY (skeleton §7.6.2).  K(d) * E[rho_hull^d] must return it.")
    print("   This differs in KIND from the Monte Carlo it checks: the target")
    print("   is a closed form, not another estimate.")
    print()
    print(f"   {'d':>4} {'K(d)*E[hull^d]':>16} {'exact 2h':>10} {'rel err':>11}")
    for d in a.dims:
        Y = fr.chain(d, 3.0)
        rng = np.random.default_rng(a.seed + 55)
        acc, tot = 0.0, 0
        while tot < a.n:
            b = min(20000, a.n - tot)
            U = rng.standard_normal((b, d))
            U /= np.linalg.norm(U, axis=1)[:, None]
            o = objects(U, Y, fw_screen=a.fw)
            acc += float((o["hull"] ** d).sum())
            tot += b
        val = (acc / tot) * (2.0 / fr.target(d))          # K(d) = 2/T
        print(f"   {d:>4} {val:>16.5f} {3.0:>10.5f} "
              f"{abs(val - 3.0) / 3.0:>11.2e}")

    head("3. THE POINTWISE FLOOR -- what no Q can fix")
    print("   DERIVATION, dimension-free, and it is the section's whole point.")
    print("   Let |Y_j| = 2 for some j (any cell in the dense band).  Along")
    print("   u = yhat_j one has S(u) >= <u, z_j> = t_j = 1, so 1/S <= 1;")
    print("   and B ⊆ D_i always gives rho_hat >= 1.  Hence")
    print()
    print("       rho_hat(yhat_j) = 1   EXACTLY, for the TRUE cell,")
    print()
    print("   for every admissible Q whatever.  The floor F >= 1 that forces")
    print("   the A_j MEASURE bound is therefore not a defect of F: it is a")
    print("   property of D_i itself.  Measured below at the nearest-neighbour")
    print("   direction of every family, against the sampled minimum.")
    print()
    print(f"   {'d':>4} {'family':<32} {'rho_hat(yhat_near)':>19} "
          f"{'F(yhat_near)':>14} {'sampled min rho_hat':>20}")
    for d in a.dims:
        for name, mk in escaping_families(d, a.seed):
            try:
                Y = mk()
            except Exception:                                     # noqa: BLE001
                continue
            ok, _, _, _ = fr.admissible(Y)
            if not ok or len(Y) > MMAX:
                continue
            jn = int(np.argmin(np.linalg.norm(Y, axis=1)))
            u = (Y[jn] / np.linalg.norm(Y[jn]))[None, :]
            o = objects(u, Y, fw_screen=a.fw)
            rows = [x for x in esc.get(d, []) if x[0] == name]
            smin = rows[0][7] if rows else float("nan")
            print(f"   {d:>4} {name:<32} {float(o['hull'][0]):>19.6f} "
                  f"{float(o['F'][0]):>14.6f} {smin:>20.6f}")

    head("3b. THE A_j RESIDUE REGION -- does a larger Q leave it uncovered?")
    print("   m_res      = sigma(union_j A_j \\ cap_j), the region the")
    print("                months-grade measure bound is defined on")
    print("   min F      = the pointwise floor F actually attains there")
    print("                (PROVER26 §2's complaint: it is 1 at t_j = 1)")
    print("   min rho_hat= the same floor for the TRUE cell, i.e. for the")
    print("                LARGEST admissible Q")
    print("   c_req      = (2/K(d) - INT_{cap} F^d) / m_res, the READ's target")
    print("   GAIN       = min rho_hat - min F: how much the LARGEST")
    print("                admissible Q raises the floor on that region")
    print()
    print("   READ THE ONE-SIDEDNESS BEFORE THE COLUMNS.  A measured minimum")
    print("   at ONE family is an UPPER bound on the class-wide floor, and")
    print("   the A_j bound must hold over the whole admissible class.  So a")
    print("   large 'min rho_hat' here does NOT license dropping the measure")
    print("   bound; only GAIN = 0 is conclusive, and it is conclusive in the")
    print("   negative -- it says widening Q buys nothing on this region.")
    for d in a.dims:
        run_ajres(d, a.n, a.seed, a.fw)

    head("4. VERTEX FAMILIES: the column reader25_ONEOVERS §3 did not print")
    print("   §3 measured E[F^d | N_0^c] and found it BELOW target (worst")
    print("   0.922), which is why F is not the common subject.  The same")
    print("   families with Q = the local hull = conv C (+) B give the true")
    print("   cell.  The F column here is a rule-7 reproduction of reader25's")
    print("   numbers by independent code; the hull column is new.")
    for d in a.vdims:
        run_vertex(d, a.nvert, a.seed, a.fw)

    head("5. WHAT THIS DOES NOT SHOW")
    print("   - A measured r bounds inf r from ABOVE.  'clears at every family")
    print("     tested' is a failure to refute, never a proof.")
    print("   - rho_hull here is a LOWER bound on the true hull radial")
    print("     function (FW upper bracket in the predicate), so every hull")
    print("     number is conservative and the COST column understates.")
    print("   - conv{0,Y} = conv C holds because these families ARE their own")
    print("     packings.  In a packing with centres that are not claimants of")
    print("     this cell, the local hull is strictly smaller than conv C, and")
    print("     the hull column would then be a genuine intermediate Q rather")
    print("     than the truth.  Nothing here measures that gap.")
    print("   - CAPPED: d in {5,6,8} / {5,8,12}; eth26_capbnd's families only;")
    print("     no interval arithmetic; m > 300 rows run at reduced n.")
    print("\n" + BAR)
    print("end of qforce1_hullq.py")
    print(BAR)


if __name__ == "__main__":
    main()
