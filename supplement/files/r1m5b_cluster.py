#!/usr/bin/env python3
r"""r1m5b_cluster.py -- LANE R1M5B.  FLOAT PILOT, for PRICING the clustered region of R1 at m = 5.
[measured]; NOT a certificate; no step here is outward-rounded.

STATUS: LIVE -- pricing instrument of chain/r1m5b_R1M5B.md sec 2 (registry shard
chain/registry.d/r1-m5-tree-lemma-cert-and-cluster-pilot--r1m5b.md, committed before this file).

THE OBJECT.  R1 at m = 5 on S^{d-1}: W_E(x) <= W_{Q_4}(x) over 5-point gamma-codes with 0 in conv E, case
(c).  r1m5pave's Gram-space branch-and-bound (chain/r1m5pave_gram_pilot.py, imported READ-ONLY: its
tables and its box test CLOSE / NOTC / NOCONV / NONPSD / B2 are reused verbatim) leaves undischarged
the CLUSTERED boxes, where S_2 = sum of the ten lenses exceeds W_{Q_4}.  This pilot adds, after its
test fails, ONE more box test that uses triple and quadruple cap-intersections (r1m5b_caplib):

  B234-CORNER (the lower Gram corner G_lo = cos(theta_lo) is PSD).  CONTRACT (Csikos 2001 Thm 6.4 via
      the Gram-linear path, chain/r1prove1_R1.md sec 1) gives G_E >= G_{G_lo} for every code of the box,
      i.e. W_E <= W(G_lo); the overlap excess W is non-decreasing in the radius; and at ANY realisable
      5-code W = S_2 - S_3 + S_4 - S_5 <= S_2 - S_3 + S_4.  So
          S_2(G_lo, x_hi) - S_3(G_lo, x_hi) + S_4(G_lo, x_hi) < W_{Q_4}(x_lo)   discharges the box.
      ALL THREE TERMS AT THE SAME CORNER: this is tighter than r1m5pave sec 3.3's mixed-corner form.
  B234-MIXED (G_lo not PSD).  Per-term monotonicity (each intersection is non-increasing in every centre
      angle -- the flower form, epsilon = -1 -- and non-decreasing in x):
          sum_pairs lens(theta_lo, x_hi) - sum_triples T(theta_hi, x_lo) + sum_quads Qb < W_{Q_4}(x_lo),
      with T(theta_hi) replaced by 0 when that 3x3 corner is not PSD, and Qb = the quadruple at its lo
      corner if PSD, else the least of its triples at their lo corners (0-free fallback: min lens).
  The expensive quadruple is evaluated only when the test cannot be decided without it
  (S_2 - S_3 >= W: fail; S_2 - S_3 + [sum of per-quad triple minima] < W: pass).
  B234 is attempted only on boxes whose widest angle side is <= WMAX (HELD, printed).

THE TREE is NOT walked: Knuth's unbiased random-descent estimator (the SAME split rule as r1m5pave's
pilot) estimates, per slab: leaves of every kind, the B234 ATTEMPTS and the triple / quadruple
EVALUATIONS they cost (each weighted by 2^depth), and the probes still undischarged at MAXDEPTH.
For every probe that reaches a B234 attempt, the first such box is logged for the antipodal
classification (widest pair angle, support of the 0-in-conv certificate at the box mid-point).

Usage: python3 -u r1m5b_cluster.py D X0deg X1deg MAXDEPTH NPROBE SEED [WMAXdeg]
"""
import os, sys, math, hashlib, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import r1m5pave_gram_pilot as GP
import r1m5b_caplib as CL

_HASHED = ("r1m5b_cluster.py", "r1m5b_caplib.py", "r1m5pave_gram_pilot.py", "spread1_kill.py")
PAIRS = [(i, j) for i in range(5) for j in range(i + 1, 5)]
TRIS = [(a, b, c) for a in range(5) for b in range(a + 1, 5) for c in range(b + 1, 5)]
QUADS = [tuple(k for k in range(5) if k != o) for o in range(5)]


def content_hash():
    h = hashlib.sha256()
    for fn in _HASHED:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def gram(ang):
    G = np.eye(5)
    for k, (i, j) in enumerate(PAIRS):
        G[i, j] = G[j, i] = math.cos(ang[k])
    return G


def psd(M, tol=1e-8):
    return np.linalg.eigvalsh(M)[0] >= -tol


class B234:
    def __init__(self, d, wmax, dom=False):
        self.cp = CL.Caps(d); self.wmax = wmax; self.wq = {}; self.dom = dom
        self.n_try = 0; self.n_tri = 0; self.n_quad = 0; self.n_cheap = 0; self.n_needq = 0

    def WQ4(self, x):
        if x not in self.wq:
            G3 = np.full((3, 3), .75); np.fill_diagonal(G3, 1); G4 = np.full((4, 4), .75); np.fill_diagonal(G4, 1)
            g = math.acos(0.75)
            self.wq[x] = 6 * self.cp.pair(g, x) - 4 * self.cp.triple(G3, x) + self.cp.quad(G4, x)
        return self.wq[x]

    def test(self, lo, hi):
        """returns (code, ntri, nquad): code 6 = B234-CORNER discharge, 7 = B234-MIXED discharge, 0 = not."""
        th_lo = lo[:10]; th_hi = hi[:10]; x0 = lo[10]; x1 = hi[10]
        if np.max(th_hi - th_lo) > self.wmax:
            return 0, 0, 0
        W = self.WQ4(x0)
        Glo = gram(th_lo)
        cp = self.cp; ntri = 0; nq = 0
        pl = [cp.pair(t, x1) for t in th_lo]
        S2 = sum(pl)
        # cheap necessary condition (lens only): every triple is <= the least lens of its pairs, so if
        # S_2 minus that upper bound on S_3 already reaches W, B234 cannot pass -- skip the triples
        s3cap = 0.0
        for t in TRIS:
            idx = [PAIRS.index(p) for p in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))]
            s3cap += min(pl[k] for k in idx)
        if S2 - s3cap >= W:
            self.n_cheap += 1
            return 0, 0, 0
        corner = psd(Glo)
        dom = False
        if not corner and self.dom:
            # a PSD target DOMINATING the box (every off-diagonal entry >= cos theta_lo), found by raising the
            # entries on which the bottom eigenvector has same-sign products; CONTRACT then gives W_E <= W(Gd)
            Gd = dominate(Glo)
            if Gd is not None:
                corner = dom = True
                Glo = Gd
                th_d = np.array([math.acos(min(1.0, Gd[i, j])) for i, j in PAIRS])
                pl = [cp.pair(t, x1) for t in th_d]
                S2 = sum(pl)
                th_lo = th_d
        if corner:
            Ghi = None
        else:
            Ghi = gram(th_hi)
        tri_lo = {}
        S3 = 0.0
        for t in TRIS:
            idx = [PAIRS.index(p) for p in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2]))]
            if min(th_lo[k] for k in idx) >= 2 * x1 or any(th_lo[k] >= 2 * x1 for k in idx):
                tri_lo[t] = 0.0
                continue
            if corner:
                v = cp.triple(Glo[np.ix_(t, t)], x1); ntri += 1
                tri_lo[t] = v; S3 += v
            else:
                sub = Ghi[np.ix_(t, t)]
                if all(th_hi[k] < 2 * x0 for k in idx) and psd(sub):
                    S3 += cp.triple(sub, x0); ntri += 1
                sl = Glo[np.ix_(t, t)]
                tri_lo[t] = cp.triple(sl, x1) if psd(sl) else min(cp.pair(th_lo[k], x1) for k in idx)
                ntri += 1
        if S2 - S3 >= W:
            return 0, ntri, 0
        # crude quad bound: the least triple inside each quadruple
        qb = []
        for q in QUADS:
            qb.append(min(tri_lo[t] for t in TRIS if set(t) <= set(q)))
        if S2 - S3 + sum(qb) < W:
            return ((8 if dom else 6) if corner else 7), ntri, 0
        S4 = 0.0
        for q, b in zip(QUADS, qb):
            if b == 0.0:
                continue
            sub = Glo[np.ix_(q, q)]
            if psd(sub):
                S4 += cp.quad(sub, x1); nq += 1
            else:
                S4 += b
        if S2 - S3 + S4 < W:
            self.n_needq += 1
            return ((8 if dom else 6) if corner else 7), ntri, nq
        return 0, ntri, nq


def dominate(G, iters=40):
    """a PSD matrix with unit diagonal and every off-diagonal entry >= G's (and <= 1), or None: repeatedly
    raise, along the bottom eigenvector v, the entries with v_i v_j > 0 (which raises v^T G v)."""
    Gd = G.copy()
    for _ in range(iters):
        w, V = np.linalg.eigh(Gd)
        if w[0] >= -1e-10:
            return Gd
        v = V[:, 0]
        P = np.clip(np.outer(v, v), 0, None); np.fill_diagonal(P, 0.0)
        q = float(v @ P @ v)
        if q <= 1e-14:
            return None
        t = 1.05 * (-w[0]) / q
        Gd = np.minimum(Gd + t * P, 1.0); np.fill_diagonal(Gd, 1.0)
    return Gd if np.linalg.eigvalsh(Gd)[0] >= -1e-10 else None


def support_at_mid(lo, hi):
    """size of the support of the simplex minimiser of lam^T G lam at the box mid-point (0-in-conv
    certificate), and its value; a probe-level CLASSIFIER, not a test."""
    G = gram(0.5 * (lo[:10] + hi[:10]))
    best = (1e9, None)
    for mask in range(1, 32):
        idx = [i for i in range(5) if mask >> i & 1]
        k = len(idx)
        if k == 1:
            v = 1.0; lam = np.array([1.0])
        else:
            M = np.zeros((k + 1, k + 1)); M[:k, :k] = G[np.ix_(idx, idx)]; M[:k, k] = -1; M[k, :k] = 1
            if abs(np.linalg.det(M)) < 1e-14:
                continue
            sol = np.linalg.solve(M, np.r_[np.zeros(k), 1.0])
            lam = sol[:k]
            if np.any(lam <= 0):
                continue
            v = float(lam @ G[np.ix_(idx, idx)] @ lam)
        if v < best[0]:
            best = (v, k)
    return best[1], best[0]


G_DEG = math.degrees(math.acos(0.75))
# cluster representatives: ten angles (12 13 14 15 23 24 25 34 35 45) in degrees, x in degrees
REPS = {
    # r1prove1's tight family Q_3 u {-q_1} u {eta_5}, psi = 72 (its sec 3)
    "tight72": ([G_DEG, G_DEG, 180.0, 72.0, G_DEG, 180 - G_DEG, G_DEG, 180 - G_DEG, G_DEG, 108.0], 55.0),
    # r1m5pave search_d5_x50-55.txt, lowest row (tag chain-45.5; the S^3 minimiser's shape)
    "pave_d5_min": ([41.41, 82.82, 124.23, 179.94, 41.41, 82.82, 138.65, 41.41, 97.24, 55.83], 55.0),
    # r1m5pave search_d5_x50-55.txt, second row (tag casec-d5; the (3,1,4,3,3) family, pair at 177.66)
    "pave_d5_casec": ([140.12, 44.00, 42.54, 41.71, 108.94, 140.55, 177.66, 41.41, 73.40, 41.41], 55.0),
    # r1m5b: Q_3 about e, b on the arc from -e towards -q_2 (s = 0.4), a at gamma from b towards q_1:
    # |S| = 4, widest pair 165.5 deg (NO near-antipodal pair), case (c) at 55 via a-q_1 = 108.6 deg
    "noanti_s04": None,
}


def noanti(s=0.4):
    g = math.acos(0.75); r3 = math.acos(math.sqrt(5 / 6)); e = np.eye(4)
    rot = lambda u, v, t: math.cos(t) * u + math.sin(t) * v
    Q = [math.cos(r3) * e[0] + math.sin(r3) * (math.cos(2 * math.pi * k / 3) * e[1] + math.sin(2 * math.pi * k / 3) * e[2]) for k in range(3)]
    m = -e[0]; t = -Q[1]; ang = math.acos(np.clip(m @ t, -1, 1))
    v = t - (m @ t) * m; v /= np.linalg.norm(v); b = rot(m, v, s * ang)
    w = Q[0] - (Q[0] @ b) * b; w /= np.linalg.norm(w); a = rot(b, w, g)
    E = np.array(Q + [b, a]); G = np.clip(E @ E.T, -1, 1)
    return [math.degrees(math.acos(G[i, j])) for i, j in PAIRS]


def rep_gauged(name):
    """representative angles (radians, ten pairs) relabelled so that pair (1,2) is a closest pair, and x."""
    ang, xd = REPS[name] if REPS[name] is not None else (noanti(0.4), 55.0)
    A = np.zeros((5, 5))
    for k, (i, j) in enumerate(PAIRS):
        A[i, j] = A[j, i] = ang[k]
    kmin = int(np.argmin(ang)); i0, j0 = PAIRS[kmin]
    perm = [i0, j0] + [k for k in range(5) if k not in (i0, j0)]
    out = np.array([A[perm[i], perm[j]] for i, j in PAIRS])
    return np.radians(out), math.radians(xd)


def main():
    local = sys.argv[1] == "local"
    if local:
        # local root: r1m5b_cluster.py local D REP DELTAdeg MAXDEPTH NPROBE SEED [WMAXdeg]
        a = sys.argv[2:]
        d = int(a[0]); rep = a[1]; delta = math.radians(float(a[2]))
        maxdepth = int(a[3]); nprobe = int(float(a[4])); seed = int(a[5])
        wmax = math.radians(float(a[6])) if len(a) > 6 else math.radians(8.0)
        rang, rx = rep_gauged(rep)
        X1 = rx; X0 = rx - math.radians(0.5)
        lo0 = np.r_[np.maximum(rang - delta, GP.GAM), X0]; hi0 = np.r_[np.minimum(rang + delta, math.pi), X1]
    else:
        d = int(sys.argv[1]); X0 = math.radians(float(sys.argv[2])); X1 = math.radians(float(sys.argv[3]))
        maxdepth = int(sys.argv[4]); nprobe = int(float(sys.argv[5])); seed = int(sys.argv[6])
        wmax = math.radians(float(sys.argv[7])) if len(sys.argv) > 7 else math.radians(8.0)
        lo0 = np.r_[np.full(10, GP.GAM), X0]; hi0 = np.r_[np.full(10, math.pi), X1]
    print("# generator chain/r1m5b_cluster.py   CONTENT-HASH %s   (sha256[:16] over %s)" % (content_hash(), " + ".join(_HASHED)))
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); grade [measured] FLOAT PILOT; a PRICE, not a bound")
    print("# TESTED INEQUALITY, IN WORDS: a box is discharged by B234 when S_2 - S_3 + S_4 (CORNER: all at the lower Gram corner and x_hi; "
          "MIXED: per-term extreme corners) is BELOW W_{Q_4}(x_lo) = 6L - 4T + Qd (own evaluators); r1m5pave's five tests run first, unchanged")
    print("# HELD (rule 19): d=%d, x in [%.4f, %.4f] deg, angles in [gamma, pi]^10 (or the LOCAL root below), gauge (1,2) closest pair, MAXDEPTH=%d, NPROBE=%d, "
          "seed %d, XW=%g (split rule of r1m5pave_gram_pilot), WMAX=%.2f deg (B234 attempted only below it), caplib nodes NR=32 NGL=8 NSEG=4, "
          "r1m5pave lens table %d x %d for B2" % (d, math.degrees(X0), math.degrees(X1), maxdepth, nprobe, seed, GP.XW, math.degrees(wmax), GP.NTH, GP.NY))
    use_dom = os.environ.get("R1M5B_DOM", "0") == "1"
    bt = B234(d, wmax, dom=use_dom)
    print("# B234-DOM (PSD dominating target when the lower corner is not PSD): %s (env R1M5B_DOM; HELD per run)" % ("ON" if use_dom else "OFF"))
    # ORIENTATION GATE (rule 19) on B234 itself: the tight family Q_3 u {-q_1} u {eta_5}, psi = 72 deg, at
    # x = 55 (true margin ~ +0.01 > 0) must be DISCHARGED by a point box (B2 cannot); the same code tested
    # against a W_{Q_4} lowered by 0.02 (a FALSE reference, margin now ~ -0.01) must NOT be.
    g = math.degrees(math.acos(0.75))
    tight = np.radians([g, g, 180.0, 72.0, g, 180 - g, g, 180 - g, g, 108.0])
    a = np.r_[tight, math.radians(55.0)]
    lo = a - 1e-9; hi = a + 1e-9; lo[2] = math.pi - 2e-9; hi[2] = math.pi
    c_ok, _, _ = bt.test(lo, hi)
    xk = lo[10]; W0 = bt.WQ4(xk)
    bt.wq[xk] = W0 - 0.02
    c_bad, _, _ = bt.test(lo, hi)
    bt.wq[xk] = W0
    G = gram(tight); S2, S3, S4 = bt.cp.W_terms(G, math.radians(55.0))
    print("# ORIENTATION GATE: tight family @55 deg: S_2 %.5f, S_3 %.5f, S_4 %.5f, W_E = S_2-S_3+S_4 = %.5f vs W_Q4 %.5f (margin %+.5f): "
          "B234 code %d (must be 6); against W_Q4 - 0.02: code %d (must be 0); the plant moved the reference by -0.02"
          % (S2, S3, S4, S2 - S3 + S4, W0, W0 - (S2 - S3 + S4), c_ok, c_bad))
    if c_ok != 6 or c_bad != 0:
        print("GATE FAIL"); sys.exit(3)
    th, ys, LT, WQ = GP.tables(d, X0, X1)
    dth = th[1] - th[0]; dy = ys[1] - ys[0]
    if local:
        G = gram(rang); S2, S3, S4 = bt.cp.W_terms(G, rx)
        print("# LOCAL ROOT around representative %s (gauged so pair (1,2) is a closest pair), x in [%.4f, %.4f] deg, half-width %.2f deg "
              "per angle (clipped to [gamma, 180]); rep angles %s; rep S_2 %.5f, W_E %.5f, W_Q4 %.5f, margin %+.5f, B2 %s"
              % (rep, math.degrees(X0), math.degrees(X1), math.degrees(delta), np.round(np.degrees(rang), 2).tolist(), S2, S2 - S3 + S4,
                 bt.WQ4(rx), bt.WQ4(rx) - (S2 - S3 + S4), "FAILS (clustered)" if S2 >= bt.WQ4(rx) else "holds"))
        print("# root box volume (angles in deg, x in deg): %.4e" % float(np.prod(np.degrees(hi0 - lo0))))
        # SECOND GATE (rule 19), on the exact comparison the discharges use: along 20 random paths of boxes that
        # CONTAIN the representative, against a FALSE reference W_Q4 := W_E(rep) - 1e-4 (which the representative
        # violates), no box may be discharged by B234 (any mode); against the true reference, count discharges.
        grng = np.random.default_rng(seed + 1000)
        WE = S2 - S3 + S4; nbad = 0; ndis = 0; dd = []
        pt = np.r_[rang, rx]
        for _ in range(20):
            lo, hi = lo0.copy(), hi0.copy()
            for dep in range(30):
                save = dict(bt.wq); bt.wq = {lo[10]: WE - 1e-4}
                cb, _, _ = bt.test(lo, hi)
                bt.wq = save
                nbad += cb > 0
                cg, _, _ = bt.test(lo, hi)
                if cg > 0:
                    ndis += 1; dd.append(dep); break
                k = int(grng.integers(11)); mid = 0.5 * (lo[k] + hi[k])
                if pt[k] <= mid:
                    hi[k] = mid
                else:
                    lo[k] = mid
        print("# SECOND GATE: boxes containing the representative discharged against the FALSE reference: %d (must be 0); "
              "against the true reference %d of 20 random rep-containing paths discharged by depth 30 (depths %s)"
              % (nbad, ndis, sorted(dd)))
        if nbad:
            print("GATE FAIL"); sys.exit(3)
    rng = np.random.default_rng(seed)
    names = {0: "UNDISCHARGED@maxdepth", 1: "CLOSE", 2: "NOTC", 3: "NOCONV", 4: "NONPSD", 5: "B2", 6: "B234-CORNER", 7: "B234-MIXED", 8: "B234-DOM"}
    term_d = np.zeros(nprobe, dtype=int); term_c = np.zeros(nprobe, dtype=int)
    w_try = np.zeros(nprobe); w_tri = np.zeros(nprobe); w_quad = np.zeros(nprobe); w_nodes = np.zeros(nprobe)
    first = []
    t0 = time.time()
    for pr in range(nprobe):
        lo = lo0.copy(); hi = hi0.copy(); dep = 0; logged = False
        while True:
            w_nodes[pr] += 2.0 ** dep
            c = GP.test_box(lo, hi, LT, dth, ys[0], dy, WQ, GP.GAM)
            if c == 0:
                c2, nt, nq = bt.test(lo, hi)
                if nt or nq or np.max(hi[:10] - lo[:10]) <= wmax:
                    w_try[pr] += 2.0 ** dep; w_tri[pr] += nt * 2.0 ** dep; w_quad[pr] += nq * 2.0 ** dep
                    if not logged:
                        k, v = support_at_mid(lo, hi)
                        first.append((dep, float(np.degrees(np.max(hi[:10]))), float(np.degrees(np.max(0.5 * (lo[:10] + hi[:10])))),
                                      int(np.sum(lo[:10] < math.radians(50.0))), k, v, float(np.degrees(hi[10]))))
                        logged = True
                c = c2
            if c > 0 or dep >= maxdepth:
                term_d[pr] = dep; term_c[pr] = c
                break
            kb = 0; wb = -1.0
            for t in range(11):
                wdt = (hi[t] - lo[t]) * (GP.XW if t == 10 else 1.0)
                if wdt > wb:
                    wb = wdt; kb = t
            mid = 0.5 * (lo[kb] + hi[kb])
            if rng.random() < 0.5:
                hi[kb] = mid
            else:
                lo[kb] = mid
            dep += 1
    el = time.time() - t0
    # unit costs (rule 5: timings are environment data -- they go to .err; the core-second ESTIMATE is printed
    # to stdout only as a ratio-scaled price, and its unit costs are echoed to .err)
    Gt = gram(np.radians([G_DEG, G_DEG, 180.0, 72.0, G_DEG, 180 - G_DEG, G_DEG, 180 - G_DEG, G_DEG, 108.0]))
    xb = math.radians(54.9)
    tb = time.time()
    for _ in range(50):
        bt.cp.triple(Gt[np.ix_((0, 1, 2), (0, 1, 2))], xb)
    c_tri = (time.time() - tb) / 50
    tb = time.time()
    for _ in range(5):
        bt.cp.quad(Gt[np.ix_((0, 1, 2, 4), (0, 1, 2, 4))], xb)
    c_quad = (time.time() - tb) / 5
    tb = time.time()
    for _ in range(50):
        [bt.cp.pair(t, xb) for t in np.radians([50.0] * 10)]
    c_att = (time.time() - tb) / 50
    sys.stderr.write("unit costs: attempt (10 lens lifts) %.2e s, triple %.2e s, quadruple %.2e s\n" % (c_att, c_tri, c_quad))
    w = 2.0 ** term_d.astype(float)
    print("probes %d: terminal codes " % nprobe + ", ".join("%s %d" % (names[i], np.sum(term_c == i)) for i in range(9)))
    print("# Knuth estimates (mean over probes of 2^depth-weighted counts; +- = s.e. over probes)")
    for i in range(1, 9):
        v = w * (term_c == i)
        print("  leaves %-12s %.3e +- %.1e" % (names[i], v.mean(), v.std() / math.sqrt(nprobe)))
    und = (term_c == 0)
    print("  undischarged at MAXDEPTH=%d: %d probes (fraction %.5f)  -> tree FINITE within MAXDEPTH on the probes: %s"
          % (maxdepth, und.sum(), und.mean(), "YES" if und.sum() == 0 else "NO"))
    for nm, arr in (("tree nodes", w_nodes), ("B234 attempts", w_try), ("triple evaluations", w_tri), ("quadruple evaluations", w_quad)):
        qs = np.percentile(arr, [50, 99, 100])
        print("  %-22s %.3e +- %.1e   (per-probe weighted: median %.1e, p99 %.1e, max %.1e; top 1%% of probes carry %.0f %%)"
              % (nm, arr.mean(), arr.std() / math.sqrt(nprobe), qs[0], qs[1], qs[2],
                 100 * np.sort(arr)[-max(1, nprobe // 100):].sum() / max(arr.sum(), 1e-300)))
    est = w_try.mean() * c_att + w_tri.mean() * c_tri + w_quad.mean() * c_quad
    print("  ESTIMATED CPU for this root with THESE float evaluators: %.2e core-hours (+- %.0f %% from the probe s.e. of the dominant term); "
          "unit costs in .err; with triples tabulated (~1e-6 s) and quadruples replaced by the triple-minimum bound: attempts x unit only, "
          "see the counters below" % (est / 3600, 100 * max(w_try.std(), w_tri.std() * c_tri / max(c_att, 1e-12), w_quad.std() * c_quad / max(c_att, 1e-12))
                                      / math.sqrt(nprobe) / max(w_try.mean(), w_tri.mean() * c_tri / max(c_att, 1e-12), w_quad.mean() * c_quad / max(c_att, 1e-12), 1e-300)))
    print("  counters over all probe nodes (unweighted): B234 cheap-rejected %d, discharges that NEEDED exact quadruples %d"
          % (bt.n_cheap, bt.n_needq))
    print("  terminal depth: min %d, median %d, p99 %d, max %d" % (term_d.min(), np.median(term_d), np.percentile(term_d, 99), term_d.max()))
    print("# wall time of this pilot is in the .err file (rule 5)")
    sys.stderr.write("elapsed %.1f s for %d probes\n" % (el, nprobe))
    print("# CLASSIFICATION of the first B234-attempted box per probe (%d boxes): depth, max theta_hi, max theta_mid, #pairs with theta_lo < 50, "
          "support |S| of the 0-in-conv certificate at mid-box (min lam^T G lam over the simplex), that minimum, x_hi" % len(first))
    if first:
        F = np.array([(r[0], r[1], r[2], r[3], r[4] if r[4] else 0, r[5], r[6]) for r in first])
        for lab, m in (("max theta_mid >= 175", F[:, 2] >= 175), ("170 <= max theta_mid < 175", (F[:, 2] >= 170) & (F[:, 2] < 175)),
                       ("max theta_mid < 170", F[:, 2] < 170), ("max theta_mid < 160", F[:, 2] < 160)):
            print("  %-28s %6d  (%.1f %%)" % (lab, m.sum(), 100 * m.mean()))
        for k in (2, 3, 4, 5):
            print("  support |S| = %d at mid-box: %d" % (k, np.sum(F[:, 4] == k)))
        print("  sample rows (depth, maxhi, maxmid, #short, |S|, min lam^T G lam, x_hi):")
        for r in first[:: max(1, len(first) // 15)]:
            print("   %3d  %7.2f  %7.2f  %d  %s  %+.2e  %.3f" % r)


if __name__ == "__main__":
    main()
