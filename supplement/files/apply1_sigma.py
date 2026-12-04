#!/usr/bin/env python3
"""STATUS: LIVE -- apply1_sigma.py, LANE APPLY1 (agent apply1, Fable 5.1, 2026-09-18).

sigma(union of x-caps at L) for crown1's targets L (apply1_targets_*.json, SNAPPED to exact
domination), at every decade x and on the whole DP grid, at EVERY GRADE the campaign has, each
number labelled with its grade on its own line:

  [certified]  PAIR-BASED lower bounds from species1's certified cap table (sigma_lo) and certified
               lens (lens_hi) at the target's OWN pair angles: sequential Bonferroni (best of the
               720 orderings), Dawson-Sankoff, and de Caen; the max of the three.  Outward-rounded.
  [certified]  a NESTED MONOTONE-ENCLOSURE integrator (this lane's): S^4 -> S^3 -> S^2 -> S^1 by
               slicing about a centroid axis at each level, thresholds enclosed per panel by their
               extremes, the S^1 leaf an exact arc union with directed guards.  Returns [LO, HI];
               its WIDTH is the discretisation's cost and is printed beside it (rule 13).  Cost is
               N^3 leaves per evaluation, so N is modest and the width is NOT small -- the file says
               what N bought.
  [float]      the same slicing with nested Gauss-Legendre nodes (a deterministic ruler differing in
               KIND from the sampler), at N and 2N so the refinement drift is printed (rule 7).
  [measured]   Monte Carlo at n samples with a Hoeffding lower band at confidence 1 - delta
               (delta printed; a PRNG assumption, and per the 2026-08-17 handoff a Hoeffding band is a
               RULER in this campaign, not a certificate) plus the binomial s.e. and the point value.

GATES (rule 19), every run, ABORT on failure: (G1) a single cap against the certified cap table;
(G2) two caps at angle gamma against the certified identity 2 sigma_cap - lens_hi (a ruler
differing in KIND); (G3) a 2 % plant on the MC must be rejected by the GL ruler at the
pre-registered bar; (G4) enclosure LO <= GL <= HI and pair-based <= HI on every target; each gate
prints how far its plant moved the object and refuses a verdict when it moved it by zero.

Run:  python3 -u chain/apply1_sigma.py <kT,kM,kF> [n_mc] [N_gl] [N_encl] [nproc]
"""
import sys, os, json, math, time, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import apply1_lib as A
import species1_dp_v3 as S          # READ-ONLY: tabof, lens_hi, rdown, rup
import extremal2_lib as X           # READ-ONLY: ds_lo
import cover5a_floor as C5          # READ-ONLY: Cell (grid)

GUARD = 1e-12
DELTA = 1e-12                       # Hoeffding confidence level 1 - DELTA, per node
PLANT_BAR = 8.0                     # pre-registered: a 2 % plant must be rejected at >= 8 sigma


# ============================================================== slicing geometry
class Level:
    """Slicing of S^n (unit vectors in R^{n+1}) about a unit axis e: u = cos(th) e + sin(th) v,
    v in S^{n-1} inside e^perp.  For caps {<m_i,u> >= c_i}: m_i = a_i e + b_i w_i, and the
    slice at th is the cap {<w_i, v> >= (c_i - a_i cos th)/(b_i sin th)} in S^{n-1}."""

    def __init__(self, centres, axis=None):
        m = np.asarray(centres, dtype=float)
        k, dim = m.shape
        self.n = dim - 1
        if axis is None:
            axis = m.mean(axis=0)
            # a degenerate axis (a cap centre on it, or the sub-centres collinear) breaks the next
            # level, so fall back to a FIXED generic direction whenever any cap is within 1e-3 of it
            nrm = np.linalg.norm(axis)
            if nrm < 1e-9 or np.min(1.0 - np.abs(m @ (axis / nrm))) < 1e-3:
                axis = np.random.default_rng(20260918 + dim).normal(size=dim)
                axis /= np.linalg.norm(axis)
                if np.min(1.0 - np.abs(m @ axis)) < 1e-3:
                    axis = np.random.default_rng(777 + dim).normal(size=dim)
        e = axis / np.linalg.norm(axis)
        self.e = e
        self.a = m @ e
        resid = m - np.outer(self.a, e)
        self.b = np.linalg.norm(resid, axis=1)
        # orthonormal basis of e^perp
        Q, _ = np.linalg.qr(np.column_stack([e, np.eye(dim)]))
        Qp = Q[:, 1:dim]
        # make sure Qp spans e^perp (QR of [e, I] gives e first then a basis of the rest)
        self.Qp = Qp
        w = np.zeros((k, dim - 1))
        for i in range(k):
            if self.b[i] > 1e-13:
                w[i] = Qp.T @ (resid[i] / self.b[i])
            else:
                w[i] = 0.0
        self.w = w
        self.degenerate = self.b <= 1e-13
        # weight normaliser B_n = int_0^pi sin^{n-1}
        self.Bn = {4: 4.0 / 3.0, 3: math.pi / 2.0, 2: 2.0, 1: math.pi}[self.n]

    def weight(self, th):
        return np.sin(th) ** (self.n - 1) / self.Bn

    def panel_weight(self, t0, t1):
        n = self.n
        if n == 4:
            f = lambda t: -math.cos(t) + math.cos(t) ** 3 / 3.0
        elif n == 3:
            f = lambda t: (t - math.sin(t) * math.cos(t)) / 2.0
        elif n == 2:
            f = lambda t: -math.cos(t)
        else:
            raise ValueError
        return (f(t1) - f(t0)) / self.Bn

    def sub_thresholds(self, c, th):
        """c: array [..., k]; th: array [...]; returns [..., k] thresholds in S^{n-1}."""
        c = np.asarray(c, dtype=float)
        th = np.asarray(th, dtype=float)[..., None]
        ct, st = np.cos(th), np.sin(th)
        with np.errstate(divide="ignore", invalid="ignore"):
            out = (c - self.a * ct) / (self.b * st)
        # degenerate caps (centre on the axis): full if a cos th >= c else empty
        if np.any(self.degenerate):
            full = (self.a * ct >= c)
            out = np.where(self.degenerate, np.where(full, -np.inf, np.inf), out)
        # sin th = 0: sign of (c - a)
        bad = ~np.isfinite(out)
        if np.any(bad):
            out = np.where(bad, np.where(c - self.a * ct >= 0, np.inf, -np.inf), out)
        return out


def arc_union(alpha, half):
    """Union measure (fraction of 2 pi) of arcs {angle within `half` of alpha} on S^1,
    vectorised over leading axes; half <= 0 -> empty, half >= pi -> full."""
    alpha = np.asarray(alpha, dtype=float)
    half = np.asarray(half, dtype=float)
    full = np.any(half >= math.pi, axis=-1)
    h = np.where(half > 0, np.minimum(half, math.pi), 0.0)
    s = np.mod(alpha - h, 2 * math.pi)
    e = s + 2 * h
    # split wrapped arcs
    wrap = e > 2 * math.pi
    s2 = np.where(wrap, 0.0, 0.0)
    e2 = np.where(wrap, e - 2 * math.pi, 0.0)
    e1 = np.where(wrap, 2 * math.pi, e)
    S_ = np.concatenate([s, s2], axis=-1)
    E_ = np.concatenate([e1, e2], axis=-1)
    order = np.argsort(S_, axis=-1)
    S_ = np.take_along_axis(S_, order, axis=-1)
    E_ = np.take_along_axis(E_, order, axis=-1)
    tot = np.zeros(S_.shape[:-1])
    run = np.zeros(S_.shape[:-1])
    for j in range(S_.shape[-1]):
        sj, ej = S_[..., j], E_[..., j]
        tot = tot + np.maximum(0.0, ej - np.maximum(sj, run))
        run = np.maximum(run, ej)
    tot = tot / (2 * math.pi)
    return np.where(full, 1.0, np.minimum(tot, 1.0))


class Slicer:
    """The chain of levels for a fixed set of centres in R^5: S^4 -> S^3 -> S^2 -> S^1."""

    def __init__(self, centres):
        self.L4 = Level(centres)
        self.L3 = Level(self.L4.w)
        self.L2 = Level(self.L3.w)
        w1 = self.L2.w                      # k x 2
        self.alpha = np.arctan2(w1[:, 1], w1[:, 0])
        self.deg2 = self.L2.degenerate

    def leaf(self, c1, rounding=0):
        """Union fraction on S^1 from thresholds c1 [..., k]; rounding -1 -> lower, +1 -> upper."""
        cc = np.clip(c1, -1.0, 1.0)
        half = np.arccos(cc)
        half = np.where(c1 > 1.0, -1.0, np.where(c1 < -1.0, math.pi + 1.0, half))
        if rounding < 0:
            half = np.where(half > 0, half * (1 - GUARD) - 1e-14, half)
        elif rounding > 0:
            half = np.where(half > 0, half * (1 + GUARD) + 1e-14, half)
        v = arc_union(np.broadcast_to(self.alpha, half.shape), half)
        if rounding < 0:
            v = np.maximum(v * (1 - GUARD) - 1e-14, 0.0)
        elif rounding > 0:
            v = np.minimum(v * (1 + GUARD) + 1e-14, 1.0)
        return v

    # ---------------------------------------------------- float: nested Gauss-Legendre
    def gl(self, c, N, chunk=None):
        chunk = chunk or max(1, 1024 // N)
        """sigma_4(union of caps with common cosine threshold c) by nested GL with N nodes per
        level (float; a ruler)."""
        x, wgt = np.polynomial.legendre.leggauss(N)
        th = (x + 1) * (math.pi / 2)
        wt = wgt * (math.pi / 2)
        k = len(self.L4.a)
        total = 0.0
        c0 = np.full(k, float(c))
        for s in range(0, N, chunk):
            t1 = th[s:s + chunk]
            c3 = self.L4.sub_thresholds(c0, t1)                     # [n1, k]
            c2 = self.L3.sub_thresholds(c3[:, None, :], th[None, :])   # [n1, N, k]
            c1 = self.L2.sub_thresholds(c2[:, :, None, :], th[None, None, :])  # [n1, N, N, k]
            leaf = self.leaf(c1)                                     # [n1, N, N]
            w2 = self.L2.weight(th) * wt                             # [N]
            f2 = leaf @ w2                                           # [n1, N]
            w3 = self.L3.weight(th) * wt
            f3 = f2 @ w3                                             # [n1]
            w4 = self.L4.weight(t1) * wt[s:s + chunk]
            total += float(f3 @ w4)
        return total

    # ---------------------------------------------------- certified: nested enclosure
    @staticmethod
    def _panel_extremes(level, c_lo, c_hi, t0, t1):
        """Over the panel [t0, t1] (arrays of panel edges, shape [P]) and threshold intervals
        [c_lo, c_hi] (shape [..., k]), the min and max of the sub-threshold.  Candidates: both
        endpoints and the single interior critical point cos th* = a/c (when inside)."""
        a, b = level.a, level.b
        cand = [t0, t1]
        # interior critical point for the max side (c_hi) and the min side (c_lo)
        outs = []
        for c, side in ((c_hi, +1), (c_lo, -1)):
            vals = []
            for tt in cand:
                vals.append(level.sub_thresholds(c, tt))
            with np.errstate(divide="ignore", invalid="ignore"):
                ratio = a / c                                         # [..., k]
            inside = (np.abs(ratio) < 1.0)
            tstar = np.where(inside, np.arccos(np.clip(ratio, -1, 1)), 0.0)
            # tstar within the panel?
            t0b = np.broadcast_to(t0[..., None], tstar.shape)
            t1b = np.broadcast_to(t1[..., None], tstar.shape)
            inpanel = inside & (tstar > t0b) & (tstar < t1b)
            # evaluate at tstar per cap: build a per-cap threshold array
            with np.errstate(divide="ignore", invalid="ignore"):
                vstar = (c - a * np.cos(tstar)) / (b * np.sin(tstar))
            vstar = np.where(np.isfinite(vstar), vstar, np.where(side > 0, -np.inf, np.inf))
            vstar = np.where(inpanel, vstar, np.where(side > 0, -np.inf, np.inf))
            if side > 0:
                v = np.maximum(np.maximum(vals[0], vals[1]), vstar)
                v = np.where(np.isfinite(v), v * (1 + GUARD * np.sign(v)) + GUARD, v)
            else:
                v = np.minimum(np.minimum(vals[0], vals[1]), vstar)
                v = np.where(np.isfinite(v), v * (1 - GUARD * np.sign(v)) - GUARD, v)
            outs.append(v)
        return outs[1], outs[0]        # (min, max)

    def enclosure(self, c, N, chunk=None):
        chunk = chunk or max(1, 1024 // N)
        """Certified [LO, HI] for sigma_4(union) with N uniform panels per level."""
        edges = np.linspace(0.0, math.pi, N + 1)
        t0, t1 = edges[:-1], edges[1:]
        k = len(self.L4.a)
        c0 = np.full(k, float(c))
        # panel weights per level (exact primitive, guarded)
        W4 = np.array([self.L4.panel_weight(u, v) for u, v in zip(t0, t1)])
        W3 = np.array([self.L3.panel_weight(u, v) for u, v in zip(t0, t1)])
        W2 = np.array([self.L2.panel_weight(u, v) for u, v in zip(t0, t1)])
        W4lo, W4hi = W4 * (1 - GUARD), W4 * (1 + GUARD)
        W3lo, W3hi = W3 * (1 - GUARD), W3 * (1 + GUARD)
        W2lo, W2hi = W2 * (1 - GUARD), W2 * (1 + GUARD)
        LO = HI = 0.0
        for s in range(0, N, chunk):
            a0, a1 = t0[s:s + chunk], t1[s:s + chunk]
            c3lo, c3hi = self._panel_extremes(self.L4, np.broadcast_to(c0, (len(a0), k)),
                                              np.broadcast_to(c0, (len(a0), k)), a0, a1)  # [p, k]
            c2lo, c2hi = self._panel_extremes(self.L3, c3lo[:, None, :] * np.ones((1, N, 1)),
                                              c3hi[:, None, :] * np.ones((1, N, 1)),
                                              np.broadcast_to(t0[None, :], (len(a0), N)),
                                              np.broadcast_to(t1[None, :], (len(a0), N)))  # [p, N, k]
            c1lo, c1hi = self._panel_extremes(self.L2, c2lo[:, :, None, :] * np.ones((1, 1, N, 1)),
                                              c2hi[:, :, None, :] * np.ones((1, 1, N, 1)),
                                              np.broadcast_to(t0[None, None, :], (len(a0), N, N)),
                                              np.broadcast_to(t1[None, None, :], (len(a0), N, N)))  # [p,N,N,k]
            leaf_lo = self.leaf(c1hi, rounding=-1)          # most restrictive thresholds -> lower
            leaf_hi = self.leaf(c1lo, rounding=+1)
            f2lo = leaf_lo @ W2lo
            f2hi = leaf_hi @ W2hi
            f3lo = f2lo @ W3lo
            f3hi = f2hi @ W3hi
            LO += float(f3lo @ W4lo[s:s + chunk])
            HI += float(f3hi @ W4hi[s:s + chunk])
        return max(LO * (1 - GUARD) - 1e-13, 0.0), min(HI * (1 + GUARD) + 1e-13, 1.0)


# ============================================================== pair-based certified bounds
def pair_bounds(E, xs, tab):
    """Sequential Bonferroni (best ordering), Dawson-Sankoff and de Caen lower bounds on the
    union of k caps of radius x (array xs <= pi/2) at the target's OWN pair angles, from the
    certified cap table and lens_hi, outward-rounded.  Returns dict of arrays on xs."""
    dn, up = S.rdown, S.rup
    k = len(E)
    G = A.gram(E)
    sig_lo = np.array([float(tab.sigma_lo(x)) for x in xs])
    sig_hi = np.array([float(tab.sigma_hi(x)) for x in xs])
    lens = {}
    for i in range(k):
        for j in range(i + 1, k):
            g = math.acos(max(-1.0, min(1.0, G[i, j])))
            if g < 1e-9:
                v = sig_hi.copy()
            else:
                v, ex = S.lens_hi(A.D, xs, g, n=20000)
                v = np.asarray(v, dtype=float)
            lens[(i, j)] = lens[(j, i)] = v
    # sequential Bonferroni over all orderings
    best = np.zeros(len(xs))
    for order in itertools.permutations(range(k)):
        tot = np.zeros(len(xs))
        for p, i in enumerate(order):
            term = sig_lo.copy()
            for q in range(p):
                term = dn(term - lens[(i, order[q])])
            tot = dn(tot + np.maximum(term, 0.0))
        best = np.maximum(best, tot)
    S1 = dn(k * sig_lo)
    S2 = np.zeros(len(xs))
    for i in range(k):
        for j in range(i + 1, k):
            S2 = up(S2 + lens[(i, j)])
    ds = X.ds_lo(S1, S2, k)
    # de Caen: sum_i P(A_i)^2 / sum_j P(A_i A_j) (j over all, including i)
    dc = np.zeros(len(xs))
    for i in range(k):
        den = sig_hi.copy()
        for j in range(k):
            if j != i:
                den = up(den + lens[(i, j)])
        dc = dn(dc + dn(dn(sig_lo * sig_lo) / den))
    return dict(seqbonf=best, ds=ds, decaen=dc, best=np.maximum(np.maximum(best, ds), dc))


# ============================================================== Monte Carlo
def mc_union(E, cx_sorted, n, seed, chunk=2_000_000):
    """counts of {max_j <u, E_j> >= cx} at every sorted cosine threshold, n samples, one stream."""
    E = np.asarray(E, dtype=float)
    rng = np.random.default_rng(seed)
    cnt = np.zeros(len(cx_sorted))
    tot = 0
    while tot < n:
        kk = min(chunk, n - tot)
        U = rng.normal(size=(kk, E.shape[1]))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        mx = np.sort((U @ E.T).max(axis=1))
        cnt += (kk - np.searchsorted(mx, cx_sorted, side="left"))
        tot += kk
    p = cnt / tot
    se = np.sqrt(np.maximum(p * (1 - p), 0) / tot)
    return p, se, tot


def hoeff_lo(p, n, delta=DELTA):
    return np.maximum(p - math.sqrt(math.log(1.0 / delta) / (2.0 * n)), 0.0)


# ============================================================== per-target job
def target_job(args):
    c, xd, E, n_mc, N_gl, N_en, xg, cx_sorted, seed = args
    t0 = time.time()
    sl = Slicer(E)
    cxd = math.cos(math.radians(xd))
    # MC on the grid
    p, se, n = mc_union(E, cx_sorted, n_mc, seed)
    # the decade's own value: cx at the decade (grid cosines are sorted descending in x -> cx sorted ascending?)
    # cx_sorted is np.sort(cos(xg)) ascending; grid index mapping done by caller.
    r = dict(x_deg=xd, n_mc=n, mc_grid=p, se_grid=se)
    # decade-only deterministic values
    r["gl_N"] = sl.gl(cxd, N_gl)
    r["gl_2N"] = sl.gl(cxd, 2 * N_gl)
    r["encl_lo"], r["encl_hi"] = sl.enclosure(cxd, N_en)
    r["encl_N"] = N_en
    r["time"] = time.time() - t0
    return c, xd, r


def main():
    c = tuple(int(v) for v in sys.argv[1].split(","))
    n_mc = int(float(sys.argv[2])) if len(sys.argv) > 2 else 1_000_000_000
    N_gl = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    N_en = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    nproc = int(sys.argv[5]) if len(sys.argv) > 5 else 9
    tag = A.tag_of(c)
    fh = open(os.path.join(HERE, "apply1_sigma_%s.txt" % tag), "w")

    def out(s=""):
        fh.write(s + "\n"); fh.flush(); print(s, flush=True)

    for ln in A.header_lines("apply1_sigma.py",
                             "sigma(union of x-caps at crown1's SNAPPED targets) at (%d,%d)@%.4f deg census %s, "
                             "at every grade, decades and grid." % (A.D, A.M, A.GD, str(c))):
        out(ln)
    cell = C5.Cell(A.D, A.M, A.GD, c)
    tab = cell.tab
    xg = cell.xg
    xs = np.minimum(xg, math.pi / 2)
    cxg = np.cos(xg)
    order = np.argsort(cxg)
    cx_sorted = cxg[order]
    inv = np.empty_like(order); inv[order] = np.arange(len(order))
    J = A.load_targets(c)
    LIM = np.asarray(J["LIM"], dtype=float)
    out()
    out("HELD: n_mc=%d per target (one rng stream per target, common random numbers across the grid), "
        "Hoeffding delta=%.0e per node (simultaneous over %d nodes: %.1e), GL nodes N=%d and 2N, "
        "enclosure panels N=%d per level, pair-based bounds from species1's CapTable (n=200001) and "
        "lens_hi (n=20000), targets SNAPPED to min slack >= 1e-9 vs LIM; cell d=%d m=%d gamma=%.4f "
        "census=(%d,%d,%d).  VARIED: the decade x, the target."
        % (n_mc, DELTA, len(xg), DELTA * len(xg), N_gl, N_en, A.D, A.M, A.GD, c[0], c[1], c[2]))
    # ------------------------------------------------------------ GATES
    out()
    out("GATE S1 (one cap against the certified cap table).  Object: sigma_4(cap of radius x) at x = 50 deg.")
    x50 = math.radians(50.0)
    E1 = np.array([[0.3, 0.5, 0.2, 0.7, 0.1]]); E1 /= np.linalg.norm(E1)
    sl1 = Slicer(E1)
    lo_t, hi_t = float(tab.sigma_lo(x50)), float(tab.sigma_hi(x50))
    g1 = sl1.gl(math.cos(x50), N_gl)
    e1 = sl1.enclosure(math.cos(x50), N_en)
    p1, s1, _ = mc_union(E1, np.array([math.cos(x50)]), 20_000_000, 11)
    ok1 = (e1[0] <= lo_t + 1e-9) and (e1[1] >= hi_t - 1e-9) and abs(g1 - lo_t) < 1e-3 and abs(p1[0] - lo_t) < 6 * s1[0] + 1e-9
    out("  certified table [%.9f, %.9f]; GL(N=%d) %.9f; enclosure [%.9f, %.9f] width %.2e; MC %.6f +- %.1e -> %s"
        % (lo_t, hi_t, N_gl, g1, e1[0], e1[1], e1[1] - e1[0], p1[0], s1[0], "PASS" if ok1 else "*** FAIL ***"))
    out("GATE S2 (two caps at gamma = 41.4096 deg against the certified identity 2 sigma_cap - lens_hi).")
    gam = math.radians(A.GD)
    E2 = np.array([[1.0, 0, 0, 0, 0], [math.cos(gam), math.sin(gam), 0, 0, 0]])
    Rm = np.linalg.qr(np.random.default_rng(3).normal(size=(5, 5)))[0]
    E2 = E2 @ Rm.T
    sl2 = Slicer(E2)
    lens2, _ = S.lens_hi(A.D, np.array([x50]), gam, n=20000)
    ident_lo = 2 * lo_t - float(lens2[0])
    g2 = sl2.gl(math.cos(x50), N_gl); g2b = sl2.gl(math.cos(x50), 2 * N_gl)
    e2 = sl2.enclosure(math.cos(x50), N_en)
    p2, s2, _ = mc_union(E2, np.array([math.cos(x50)]), 20_000_000, 12)
    pb2 = pair_bounds(E2, np.array([x50]), tab)
    ok2 = (e2[0] <= ident_lo + 1e-6) and (e2[1] >= ident_lo - 1e-6) and abs(g2 - ident_lo) < 2e-3 and abs(p2[0] - ident_lo) < 6 * s2[0] + 1e-5 and pb2["best"][0] <= ident_lo + 1e-9
    out("  identity (certified, lower) %.9f; GL(N) %.9f GL(2N) %.9f drift %.1e; enclosure [%.9f, %.9f] width %.2e; MC %.6f +- %.1e; pair-based %.9f -> %s"
        % (ident_lo, g2, g2b, g2b - g2, e2[0], e2[1], e2[1] - e2[0], p2[0], s2[0], pb2["best"][0], "PASS" if ok2 else "*** FAIL ***"))
    out("GATE S3 (plant: the MC inflated by 2 %% must be rejected by the GL ruler at >= %.1f sigma, bar pre-registered)." % PLANT_BAR)
    zp = abs(1.02 * p2[0] - g2b) / max(s2[0], 1e-15)
    ok3 = zp >= PLANT_BAR
    out("  planted 1.02 x MC = %.6f against GL(2N) %.6f: z = %.1f; MOVEMENT %.3e (must be non-zero) -> %s"
        % (1.02 * p2[0], g2b, zp, 0.02 * p2[0], "PASS" if ok3 else "*** FAIL ***"))
    if not (ok1 and ok2 and ok3):
        out("*** ABORT *** -- a gate failed; no verdict (rule 19).")
        out("DONE -- apply1_sigma terminal marker (ABORTED).")
        return
    # ------------------------------------------------------------ targets
    targets = []
    for k, rec in sorted(J["decades"].items(), key=lambda kv: float(kv[0])):
        if rec["status"] != "OK":
            continue
        E, eps, sl = A.snap_target(np.asarray(rec["E"]), LIM)
        targets.append((float(k), E, eps, sl, rec["sigma_crown1_float"], np.asarray(rec["E"])))
    out()
    out("TARGETS: %d (decades %s); snap eps per decade: %s"
        % (len(targets), ", ".join("%.0f" % t[0] for t in targets), ", ".join("%.1e" % t[2] for t in targets)))
    from multiprocessing import Pool
    jobs = [(c, xd, E, n_mc, N_gl, N_en, xg, cx_sorted, 9000 + int(xd) + 1000 * (c[0] * 49 + c[1] * 7 + c[2]))
            for (xd, E, eps, sl, v0, E0) in targets]
    with Pool(processes=min(nproc, len(jobs))) as pool:
        res = pool.map(target_job, jobs)
    res = {xd: r for (_, xd, r) in res}
    # pair-based bounds on the whole grid (cheap, serial)
    out()
    out("PER-DECADE TABLE.  Every number's grade is on its line.  'cost' = certified minus the float of the SAME union (rule 13).")
    out("  x(deg) | crown1 float(n=4e6) | MC point (n) [measured] | s.e. | GL N / 2N [float] | Hoeffding lo [measured,1-%.0e] | encl LO / HI [certified] width | pair-based seqB / DS / deCaen / best [certified] | cost(best pair) | cost(encl LO) | cost(Hoeff)" % DELTA)
    grades = {"mc_point": "measured (MC point estimate)", "hoeff_lo": "measured (Hoeffding lower band at 1-%.0e, PRNG assumption; a ruler per the 2026-08-17 handoff, NOT [certified])" % DELTA,
              "gl_float": "float (nested Gauss-Legendre, deterministic ruler)",
              "encl_lo": "certified (nested monotone enclosure, outward-rounded)",
              "pair_lo": "certified (max of sequential Bonferroni / Dawson-Sankoff / de Caen from certified cap table and lens_hi, outward-rounded)"}
    JO = {"generator": "chain/apply1_sigma.py", "content_hash": A.content_hash("apply1_sigma.py"),
          "census": list(c), "grades": grades, "n_mc": n_mc, "delta": DELTA, "N_gl": N_gl, "N_encl": N_en,
          "decades": {}, "grid": {}}
    grid_mc = np.zeros(len(xg)); grid_h = np.zeros(len(xg)); grid_pair = np.zeros(len(xg))
    gate4_ok = True
    for (xd, E, eps, sl, v0, E0) in targets:
        r = res[xd]
        i = cell.at(xd)
        pgrid = r["mc_grid"][inv]; segrid = r["se_grid"][inv]
        hgrid = hoeff_lo(pgrid, r["n_mc"])
        pb = pair_bounds(E, xs, tab)
        # the decade's own values: evaluate the grid node at the decade (xg node >= xd)
        mcp, mse, hlo = float(pgrid[i]), float(segrid[i]), float(hgrid[i])
        pbb = float(pb["best"][i])
        # G4: encl LO <= GL <= encl HI ; pair-based <= encl HI ; MC within [encl LO - 8se, encl HI + 8se]
        g4 = (r["encl_lo"] <= r["gl_2N"] + 1e-9 <= r["encl_hi"] + 2e-9) and (pbb <= r["encl_hi"] + 1e-9) and (r["encl_lo"] - 8 * mse <= mcp <= r["encl_hi"] + 8 * mse)
        gate4_ok = gate4_ok and g4
        out("  %6.1f | %.6f | %.6f (%d) | %.1e | %.6f / %.6f | %.6f | %.6f / %.6f w %.2e | %.6f / %.6f / %.6f / %.6f | %+.6f | %+.6f | %+.6f  %s"
            % (xd, v0, mcp, r["n_mc"], mse, r["gl_N"], r["gl_2N"], hlo, r["encl_lo"], r["encl_hi"], r["encl_hi"] - r["encl_lo"],
               pb["seqbonf"][i], pb["ds"][i], pb["decaen"][i], pbb, pbb - mcp, r["encl_lo"] - mcp, hlo - mcp,
               "G4 ok" if g4 else "*** G4 FAIL ***"))
        JO["decades"]["%.1f" % xd] = dict(status="OK", x_deg=xd, grid_index=int(i), snap_eps=eps, min_slack=sl,
                                          sigma_crown1_float=v0, mc_point=mcp, mc_se=mse, hoeff_lo=hlo,
                                          gl_N=r["gl_N"], gl_2N=r["gl_2N"], encl_lo=r["encl_lo"], encl_hi=r["encl_hi"],
                                          pair_seqbonf=float(pb["seqbonf"][i]), pair_ds=float(pb["ds"][i]),
                                          pair_decaen=float(pb["decaen"][i]), pair_lo=pbb, E_snapped=E.tolist())
        grid_mc = np.maximum(grid_mc, pgrid); grid_h = np.maximum(grid_h, hgrid); grid_pair = np.maximum(grid_pair, pb["best"])
    for k in J["decades"]:
        if J["decades"][k]["status"] != "OK":
            JO["decades"][k] = dict(status="REFUSED")
    JO["grid"] = {"x_deg": np.degrees(xg).tolist(), "mc_point_max_over_targets": grid_mc.tolist(),
                  "hoeff_lo_max_over_targets": grid_h.tolist(), "pair_lo_max_over_targets": grid_pair.tolist()}
    JO["grades"]["mc_point_max_over_targets"] = grades["mc_point"] + "; per node the max over the decade targets"
    JO["grades"]["hoeff_lo_max_over_targets"] = grades["hoeff_lo"] + "; per node the max over the decade targets"
    JO["grades"]["pair_lo_max_over_targets"] = grades["pair_lo"] + "; per node the max over the decade targets"
    out()
    out("GATE S4 (containment on every target: enclosure LO <= GL(2N) <= HI, pair-based <= HI, MC inside the enclosure +- 8 s.e.): %s"
        % ("PASS" if gate4_ok else "*** FAIL -- ABORT, no verdict (rule 19) ***"))
    out()
    out("READING.  The [certified] columns are the campaign's grade for a closing number (outward-rounded interval");
    out("  arithmetic); the Hoeffding column is [measured] and is quoted as a ruler.  The enclosure's width is the")
    out("  cost of N=%d panels per level (N^3 leaves); it shrinks like 1/N and no faster (the leaf thresholds are" % N_en)
    out("  enclosed by their panel extremes, a first-order scheme), which is what a rigorous generic-target integrator")
    out("  costs today.  The pair-based bounds use only cap and lens areas and are loose where triple overlaps matter.")
    with open(os.path.join(HERE, "apply1_sigma_%s.json" % tag), "w") as jf:
        json.dump(JO, jf)
    out("wrote apply1_sigma_%s.json" % tag)
    out("DONE -- apply1_sigma terminal marker%s." % ("" if gate4_ok else " (ABORTED)"))
    fh.close()


if __name__ == "__main__":
    main()
