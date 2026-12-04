"""THETA6A -- theta_6 evaluated for a WHOLE BATCH of Grams at once.

LANE THETA6A, agent theta6a.  Registry shard chain/registry.d/theta6-two-pass--theta6a.md
(rule 12, written before this file).  chain/thetacert1_theta_cert_v2.py is READ-ONLY
(rule 2): it is imported and is byte-identical after this lane's work.  Nothing here is a
second evaluator of theta -- every arithmetic step is that module's own primitive, called
with a leading BOX axis instead of one Gram at a time, and the result is gated BIT FOR BIT
against tc.theta_point at m = 6.

=========================================================================================
WHY THIS EXISTS
=========================================================================================
chain/pointfix3_POINTFIX3.md sec 1.6 measured a shard-per-subtree theta_6 wave at >= 40
core-hours of RULER BATTERY before any tree work, at 17.6 s per Gram (that lane's machine;
this lane measures 37.9 s at the (6,6)@2.00 minimiser shape, tol_outer 2e-3).  The two
(6,6) cells of ledger cell d5-29.w1.m4-d are PROVED unclosable credit-free at any budget
(that file sec 1.1: point limits -0.054585 T and -0.047362 T), so theta_6 is the only
instrument left for them and its price is the whole question.

THE LEVER, AND IT IS ENTIRELY A SCHEDULING ONE.  A cProfile of tc.theta6_point at the
(6,6)@2.00 minimiser shape (5 pairs on the 50 deg cap, 10 at 60 deg) reads:

    37.888 s total
    33.126 s (87.4 %)  th4_batch -> _plackett_sum_m4        <- ALREADY vectorised over B
     4.003 s (10.6 %)  chol_pd_cert                          <- 15 n scalar 4x4 Choleskys
     0.759 s ( 2.0 %)  everything else

_plackett_sum_m4's Python-level work -- 6 pairs x a fixed number of interval-primitive
calls -- is INDEPENDENT of its batch size B; only the numpy element counts grow.  So the
87 % term is very nearly FREE per extra box, and what stands in the way is the two places
that loop in Python once per (box, pair, outer cell):

  (B1) the 15 n scalar chol_pd_cert calls that PD-certify the conditional 4x4 midpoints;
  (B2) the per-row dirsum_lo/dirsum_hi in th4_batch and in theta6_point's outer sum.

Both are replaced here by array forms that compute THE SAME NUMBERS -- chol_pd_cert_batch
(an interval Cholesky carrying a row axis and a liveness mask) and _dirsum_rows (numpy's
pairwise reduction along the same contiguous axis of the same length).  Neither is a new
bound.  Both are gated: gate G-CHOL against tc.chol_pd_cert row by row, gate G-DIRSUM
against tc.dirsum_lo/hi row by row, and gate G-BIT against tc.theta_point end to end.

=========================================================================================
WHAT IS AND IS NOT REPRODUCED
=========================================================================================
theta6_batch(Gs, tol_outer, n_inner) returns, for every row b, EXACTLY the pair
tc.theta_point(Gs[b], tol_outer) returns -- same outer grid schedule (n doubling from 128
until that row's OWN enclosure width meets tol_outer, capped at 512), same inner n_inner,
same Lipschitz transport, same PD gating, same outward rounding, same clamps.  A row is
frozen at the first n where ITS OWN width meets tol_outer, which is what makes the batch
reproduce the per-Gram adaptive value rather than approximate it.

NOT reproduced, and it is not a value: tc.CAP_STATS accumulates over whatever this module
evaluates, in batch order.  Those are diagnostic counters, never a bound.

MEMORY.  The batch's peak is set by the widest single _plackett_sum_m4 call, whose working
set is O(rows x n_inner) doubles.  `row_cap` chunks the th4_batch call at a fixed number of
rows so peak memory does not grow with the box batch; chunking cannot move a value because
every row of th4_batch is computed independently of every other.
"""

import itertools
import math
import sys

import numpy as np

import thetacert1_theta_cert_v2 as tc

PR6 = list(itertools.combinations(range(6), 2))          # 15 pairs, lex
PR4 = list(itertools.combinations(range(4), 2))          # 6 pairs, lex

# Rows per _plackett_sum_m4 call.  Bigger amortises that routine's fixed Python cost over
# more rows; it cannot change a value.  20000 rows x 128 inner cells x 8 B = 20 MB per live
# temporary, and the routine holds on the order of twenty.
ROW_CAP = 20_000


# --------------------------------------------------------------- (B2) the row reductions
def _dirsum_rows(x):
    """(lo, hi) rigorous bounds on x.sum(axis=-1), row by row, for a 2-D float array.

    tc.dirsum_lo / tc.dirsum_hi with the row loop pushed into numpy.  The reduction is
    along the SAME contiguous axis of the SAME length as the scalar form's, so numpy's
    pairwise summation visits the elements in the same order; gate G-DIRSUM checks that
    claim against the scalar routines rather than assuming it."""
    s = np.sum(x, axis=-1)
    e = x.shape[-1] * 1.1102230246251565e-16 * np.sum(np.abs(x), axis=-1)
    lo = tc.dn(tc.dn(s - e) - np.abs(s) * 1e-15)
    hi = tc.up(tc.up(s + e) + np.abs(s) * 1e-15)
    return lo, hi


def gate_dirsum(rng, nrow=64, ncol=128):
    """G-DIRSUM: _dirsum_rows equals tc.dirsum_lo/hi BIT FOR BIT, row by row.

    Scope: `nrow` rows of length `ncol` drawn on the scale the outer sum actually carries
    (values around 1e-3, mixed sign, plus one row of pure cancellation and one row of
    identical entries).  ABORTS on any difference."""
    X = rng.normal(0.0, 1e-3, size=(nrow, ncol))
    X[0] = np.concatenate([np.full(ncol // 2, 1e-3), np.full(ncol - ncol // 2, -1e-3)])
    X[1] = np.full(ncol, 3.7e-4)
    lo, hi = _dirsum_rows(X)
    bad = 0
    for b in range(nrow):
        if lo[b] != tc.dirsum_lo(X[b]) or hi[b] != tc.dirsum_hi(X[b]):
            bad += 1
    if bad:
        raise SystemExit(f"G-DIRSUM FAILED: {bad}/{nrow} rows differ from tc.dirsum_lo/hi")
    return (f"G-DIRSUM PASS: _dirsum_rows == tc.dirsum_lo/tc.dirsum_hi BIT FOR BIT at "
            f"{nrow}/{nrow} rows of length {ncol} (normal(0, 1e-3), plus one exact-"
            f"cancellation row and one constant row); tested: 'the vectorised row "
            f"reduction equals the scalar one exactly, both ends'.")


# ------------------------------------------------------- (B1) the batched interval Cholesky
def chol_pd_cert_batch(G):
    """Boolean (N,): row b is True iff tc.chol_pd_cert(G[b]) is True.

    tc.chol_pd_cert's interval Cholesky with a row axis.  A row that fails the d > 0 test
    at pivot j is marked dead and its pivot is REPLACED BY 1.0 so the remaining arithmetic
    stays finite; that substitution is invisible to live rows because every interval
    primitive here is elementwise.  Gate G-CHOL checks the boolean against the scalar
    routine.  m is taken from G and is 4 in this module's use."""
    N, m, m2 = G.shape
    assert m == m2
    alive = np.ones(N, dtype=bool)
    Ll = [[None] * m for _ in range(m)]
    Lh = [[None] * m for _ in range(m)]
    for j in range(m):
        dl = np.array(G[:, j, j], dtype=np.float64)
        dh = dl.copy()
        for k in range(j):
            sql, sqh = tc.imul(Ll[j][k], Lh[j][k], Ll[j][k], Lh[j][k])
            dl, dh = tc.isub(dl, dh, sql, sqh)
        alive = alive & (dl > 0.0)
        dls = np.where(alive, dl, 1.0)
        dhs = np.where(alive, dh, 1.0)
        Ll[j][j], Lh[j][j] = tc.isqrt(dls, dhs)
        # a live pivot's sqrt lower end is > 0 (dl > 0 and isqrt rounds down by one ulp of
        # a positive number); a dead pivot's is sqrt(1) -- so idiv never straddles 0
        Ll[j][j] = np.maximum(Ll[j][j], np.finfo(np.float64).tiny)
        for i in range(j + 1, m):
            sl = np.array(G[:, i, j], dtype=np.float64)
            sh = sl.copy()
            for k in range(j):
                pl, ph = tc.imul(Ll[i][k], Lh[i][k], Ll[j][k], Lh[j][k])
                sl, sh = tc.isub(sl, sh, pl, ph)
            Ll[i][j], Lh[i][j] = tc.idiv(sl, sh, Ll[j][j], Lh[j][j])
    return alive


def gate_chol(rng, n_pd=48, n_indef=48):
    """G-CHOL: chol_pd_cert_batch agrees with tc.chol_pd_cert row by row.

    Scope: `n_pd` correlation matrices built to be PD (a random Gram of unit vectors in
    R^4, correlation-normalised), `n_indef` built to be indefinite (entries near 1 with a
    sign flip, and the exactly singular all-ones matrix), and the 4x4 identity.  The gate
    is informative only if BOTH verdicts occur in the sample, so it ABORTS if either count
    is zero -- a gate whose two branches were never both taken cannot have failed."""
    Ms = []
    for _ in range(n_pd):
        V = rng.normal(size=(4, 6))
        V /= np.linalg.norm(V, axis=1, keepdims=True)
        C = V @ V.T
        d = np.sqrt(np.diag(C))
        C = C / np.outer(d, d)
        np.fill_diagonal(C, 1.0)
        Ms.append(np.ascontiguousarray(C))
    for _ in range(n_indef):
        C = np.full((4, 4), 0.97)
        C[0, 1] = C[1, 0] = -0.97
        C += rng.normal(0.0, 0.01, size=(4, 4)) * (1 - np.eye(4))
        C = 0.5 * (C + C.T)
        np.fill_diagonal(C, 1.0)
        Ms.append(np.ascontiguousarray(C))
    Ms.append(np.ones((4, 4)))
    Ms.append(np.eye(4))
    A = np.array(Ms)
    got = chol_pd_cert_batch(A)
    ref = np.array([tc.chol_pd_cert(np.ascontiguousarray(M)) for M in Ms])
    bad = int(np.sum(got != ref))
    if bad:
        raise SystemExit(f"G-CHOL FAILED: {bad}/{len(Ms)} rows disagree with "
                         f"tc.chol_pd_cert")
    n_true, n_false = int(np.sum(ref)), int(np.sum(~ref))
    if n_true == 0 or n_false == 0:
        raise SystemExit(f"G-CHOL REFUSES A VERDICT: the sample produced {n_true} PD and "
                         f"{n_false} not-PD rows -- a gate whose two branches were not "
                         f"both taken cannot have failed (rule 19)")
    return (f"G-CHOL PASS: chol_pd_cert_batch == tc.chol_pd_cert at {len(Ms)}/{len(Ms)} "
            f"matrices ({n_true} certified PD, {n_false} not -- both branches taken); "
            f"scope: {n_pd} correlation-normalised random Grams of 4 unit vectors in R^6, "
            f"{n_indef} near-1 sign-flipped indefinite matrices, the all-ones singular "
            f"matrix and I_4; tested: 'the batched interval Cholesky's PD verdict equals "
            f"the scalar one, row for row'.")


# ------------------------------------------------------------------- th4 over a row budget
def _th4_chunked(Rs, n_inner, row_cap=ROW_CAP):
    """tc.th4_batch over Rs in chunks of at most row_cap rows.

    Every row of th4_batch is computed independently of every other -- _plackett_sum_m4 is
    elementwise along its batch axis and the reduction is per row -- so chunking cannot
    move a value; it only bounds peak memory.  The per-row loop in tc.th4_batch's own
    dirsum is replaced here by _dirsum_rows (gate G-DIRSUM)."""
    B = Rs.shape[0]
    ts = np.linspace(0.0, 1.0, n_inner + 1)
    Tl, Th = ts[:-1], ts[1:]
    w = np.diff(ts)[None, :]
    bl, bh = tc._ratio_iv(1, 16)
    los = np.empty(B)
    his = np.empty(B)
    for s in range(0, B, row_cap):
        e = min(B, s + row_cap)
        fl, fh = tc._plackett_sum_m4(Rs[s:e], Tl, Th)
        cl, ch = tc.imul(fl, fh, w, w)
        Il, _ = _dirsum_rows(cl)
        _, Ih = _dirsum_rows(ch)
        los[s:e] = np.maximum(0.0, tc.dn(bl + Il))
        his[s:e] = np.minimum(1.0, tc.up(bh + Ih))
    return los, his


# =========================================================================== the batched th6
def theta6_batch(Gs, tol_outer=2e-3, n_inner=128, row_cap=ROW_CAP, stats=None):
    """(lo, hi) arrays (B,) enclosing theta_6 at each exact float PD Gram Gs[b] (B, 6, 6).

    Equals tc.theta_point(Gs[b], tol_outer) row by row; gate G-BIT is the check."""
    Gs = np.asarray(Gs, dtype=np.float64)
    B = Gs.shape[0]
    assert Gs.shape[1:] == (6, 6), Gs.shape
    rho_all = np.array([[Gs[:, i, j] for i, j in PR6]]).reshape(15, B).T   # (B, 15)

    out_lo = np.zeros(B)
    out_hi = np.ones(B)
    live = np.arange(B)
    n = 64 if tc.QUICK else 128
    nmax = 256 if tc.QUICK else 512
    while True:
        A = live.size
        ts = np.linspace(0.0, 1.0, n + 1)
        Tl, Th = ts[:-1][None, :], ts[1:][None, :]
        rho_l = rho_all[live]                                   # (A, 15)
        Gl = Gs[live]                                           # (A, 6, 6)
        totl = np.zeros((A, n))
        toth = np.zeros((A, n))
        mids, hws, phis, crude_hi = [], [], [], []
        for k, (i, j) in enumerate(PR6):
            rho = rho_l[:, k][:, None]                          # (A, 1)
            al, ah = tc.imul(Tl, Th, rho, rho)                  # (A, n)
            Dl, Dh = tc.isub(np.float64(1.0), np.float64(1.0),
                             *tc.imul(al, ah, al, ah))
            if np.any(Dl <= 0.0):
                raise FloatingPointError("m6: path correlation reaches 1")
            phis.append(tc._phi2_iv(al, ah))
            rest = [x for x in range(6) if x not in (i, j)]
            g = lambda x, y: Gl[:, min(x, y), max(x, y)][:, None]     # (A, 1)
            ent_l = np.zeros((A, n, 4, 4))
            ent_h = np.zeros((A, n, 4, 4))
            for a2 in range(4):
                x = rest[a2]
                sl, sh = tc._schur_entry(Tl, Th, None, g(x, i), g(x, j),
                                         g(x, i), g(x, j), al, ah, Dl, Dh, True)
                ent_l[:, :, a2, a2] = sl
                ent_h[:, :, a2, a2] = sh
            for a2, b2 in PR4:
                x, y = rest[a2], rest[b2]
                sl, sh = tc._schur_entry(Tl, Th, g(x, y), g(x, i), g(x, j),
                                         g(y, i), g(y, j), al, ah, Dl, Dh, False)
                ent_l[:, :, a2, b2] = ent_l[:, :, b2, a2] = sl
                ent_h[:, :, a2, b2] = ent_h[:, :, b2, a2] = sh
            cl = np.zeros((A, n, 6))
            ch = np.zeros((A, n, 6))
            for q2, (a2, b2) in enumerate(PR4):
                rl, rh = tc._cond_corr(
                    (ent_l[:, :, a2, a2], ent_h[:, :, a2, a2]),
                    (ent_l[:, :, b2, b2], ent_h[:, :, b2, b2]),
                    (ent_l[:, :, a2, b2], ent_h[:, :, a2, b2]))
                cl[:, :, q2] = rl
                ch[:, :, q2] = rh
            mids.append(np.clip(0.5 * (cl + ch), -1.0, 1.0))    # (A, n, 6)
            hws.append(tc.up(0.5 * (ch - cl)))
            chc = np.clip(ch, -1, 1)
            crude_hi.append(np.minimum(1.0, np.min(tc.th2_iv(chc, chc)[1], axis=2)))
        # ---- one theta_4 pass for the whole level: (15 A n, 6)
        allmid = np.concatenate([mids[k].reshape(A * n, 6) for k in range(15)], axis=0)
        t4l, t4h = _th4_chunked(allmid, n_inner, row_cap)
        if stats is not None:
            stats["th4_rows"] = stats.get("th4_rows", 0) + allmid.shape[0]
        # ---- one PD certification for the whole level: (15 A n, 4, 4)
        M = np.zeros((15 * A * n, 4, 4))
        M[:, range(4), range(4)] = 1.0
        for q2, (a2, b2) in enumerate(PR4):
            col = allmid[:, q2]
            M[:, a2, b2] = col
            M[:, b2, a2] = col
        okall = chol_pd_cert_batch(M)
        if stats is not None:
            stats["chol_rows"] = stats.get("chol_rows", 0) + M.shape[0]

        for k in range(15):
            sl2 = k * A * n
            ml = t4l[sl2:sl2 + A * n].reshape(A, n).copy()
            mh = t4h[sl2:sl2 + A * n].reshape(A, n).copy()
            hw = hws[k]                                          # (A, n, 6)
            ok = okall[sl2:sl2 + A * n].reshape(A, n)
            amax_raw = tc.up(np.max(np.abs(mids[k]) + hw, axis=2))
            usable = ok & (amax_raw <= 0.999)
            tc.CAP_STATS["hulls"] += int(A * n)
            tc.CAP_STATS["v2_gated"] += int(np.sum(ok & (amax_raw > 0.999)))
            tc.CAP_STATS["pd_fail"] += int(np.sum(~ok))
            tc.CAP_STATS["v1_cap"] += int(np.sum(amax_raw > 0.9999))
            am = np.where(usable, amax_raw, 0.0)
            arg = tc.dn(1.0 - tc.up(am * am))
            if np.any(usable & (arg <= 1.9e-3)):
                raise FloatingPointError(
                    "theta6: Lipschitz argument left the gated range")
            root = tc.dn(np.sqrt(np.maximum(arg, 1.9e-3)))
            lip = tc.up(tc.up(float(tc.INV2PI_H) / root) * 0.5)
            spread = tc.up(tc.up(np.sum(hw, axis=2) * (1 + 1e-14)) * lip)
            ml = np.where(usable, np.maximum(0.0, tc.dn(ml - spread)), 0.0)
            mh = np.where(usable, np.minimum(1.0, tc.up(mh + spread)), crude_hi[k])
            rho = rho_l[:, k][:, None]
            term = tc.imul(*tc.imul(rho, rho, *phis[k]), ml, mh)
            totl, toth = tc.iadd(totl, toth, *term)
        w = np.diff(ts)
        cl2, ch2 = tc.imul(totl, toth, w, w)
        Il, _ = _dirsum_rows(cl2)
        _, Ih = _dirsum_rows(ch2)
        bl, bh = tc._ratio_iv(1, 64)
        lo = np.maximum(0.0, tc.dn(bl + Il))
        hi = np.minimum(1.0, tc.up(bh + Ih))
        out_lo[live] = lo
        out_hi[live] = hi
        fin = (hi - lo <= tol_outer)
        if n >= nmax:
            break
        live = live[~fin]
        if live.size == 0:
            break
        n *= 2
    return out_lo, out_hi


# ================================================================= G-BIT, the identity gate
def gate_bit(Gs, tol_outer=2e-3, n_inner=128, row_cap=ROW_CAP, label=""):
    """G-BIT: theta6_batch equals tc.theta_point BIT FOR BIT at every Gram of Gs.

    A tolerance here would hide exactly the thing the batch can break, so the comparison is
    `!=` on the raw doubles, both ends.  Returns (line, n_compared).  ABORTS on any
    difference, printing the first one."""
    Gs = np.asarray(Gs, dtype=np.float64)
    got_lo, got_hi = theta6_batch(Gs, tol_outer=tol_outer, n_inner=n_inner,
                                  row_cap=row_cap)
    bad = []
    for b in range(Gs.shape[0]):
        tc._TH_CACHE.clear()
        rl, rh = tc.theta_point(np.ascontiguousarray(Gs[b]), tol_outer)
        if got_lo[b] != rl or got_hi[b] != rh:
            bad.append((b, got_lo[b], got_hi[b], rl, rh))
    if bad:
        b, gl_, gh_, rl, rh = bad[0]
        raise SystemExit(
            f"G-BIT FAILED: {len(bad)}/{Gs.shape[0]} Grams differ from tc.theta_point.  "
            f"First at row {b}: batched ({gl_!r}, {gh_!r}) vs unbatched ({rl!r}, {rh!r})")
    return ((f"G-BIT PASS{(' [' + label + ']') if label else ''}: theta6_batch == "
             f"tc.theta_point(., tol={tol_outer:g}) BIT FOR BIT (raw double equality, both "
             f"ends, no tolerance) at {Gs.shape[0]}/{Gs.shape[0]} Grams; tested: 'the "
             f"batched theta_6 returns the identical enclosure to the committed one-Gram "
             f"evaluator at every Gram of the sample'."), Gs.shape[0])


def sample_grams(rng, nbox, cap_deg, floor_deg=60.0, jitter_deg=6.0):
    """PD 6x6 correlation Grams on the region the (6,6) tree actually visits.

    Pair angles are drawn in [cap_deg - jitter, 180 - ...]: one block at the cap, one at
    `floor_deg`, and a jittered mixture -- the minimiser shape pointfix2 sec 3 reports for
    these cells (five pairs on the cap, ten at 60 deg) plus perturbations of it.  Only
    Grams that tc.chol_pd_cert certifies are returned, since theta_point is defined on
    those; the count returned is reported by every caller."""
    out = []
    base = np.array([cap_deg] * 5 + [floor_deg] * 10)
    tries = 0
    while len(out) < nbox and tries < 200 * nbox:
        tries += 1
        if len(out) == 0:
            ang = base.copy()
        else:
            ang = base + rng.uniform(-jitter_deg, jitter_deg, size=15)
            ang = np.clip(ang, cap_deg - jitter_deg, 90.0)
        G = np.eye(6)
        for q, (i, j) in enumerate(PR6):
            G[i, j] = G[j, i] = math.cos(math.radians(float(ang[q])))
        G = np.ascontiguousarray(G)
        if tc.chol_pd_cert(G):
            out.append(G)
    return np.array(out), tries
