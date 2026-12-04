#!/usr/bin/env python3
r"""k4_count.py -- lane leank4: EXACT box-tree count for the k = 4 cells of lem:small under Theorem A.

STATUS: LIVE -- research generator of lane leank4 (2026-10-11).  FLOAT; NOTHING HERE IS A BOUND.  It counts
and prices the certificate tree that lean/plans/smallk4.md specifies; the kernel generator is a later lane's.
Registry shard: chain/registry.d/k4-onesided-tree-count-and-box-checker--leank4.md.

OBJECT.  4-codes E in S^{d-1}, d in {5, 6, 7}, pairwise angles >= gamma0 = arccos(3/4); the functional
    M(E, 2) = K_d int w_2(alpha_E) domega + (2 - K_d) theta(E) - 2         (M units = Lean `Mnear d E 2`;
                                                                            smallpave's "T" is M/2)
over the 6 angles gamma_ij in [gamma0, pi].  Theorem A (chain/smallfab2_PROOFS.md ca37e0a3, read CLEAN by
chain/smallrd_READ.md): for F more clustered than E (Gram(F) >= Gram(E) entrywise, k <= d),
    M(E) >= M(F) - sum_{i<j} Qhat_d(gamma^F_ij, gamma^E_ij),   Qhat_d(g1, g2) = int_{g1}^{g2} qhat_d(g) dg,
and qhat_d has the CLOSED FORM (derived in lean/plans/smallk4.md sec 2; the x-integral of PROOFS (C.1) is
elementary after sigma = sec x):
    qhat_d(g) = [ (2 - K_d) + K_d * (2 cos g / (1 + cos g))_+^{d/2} ] / (2 pi)        (= (2-K_d)/(2pi) for g >= pi/2).
Ruler: smallfab2_wall_table.txt (numerical x-integral) gives qhat_5 = 0.2640 / 0.2102 / 0.1485 at 41.41 / 60 / 90 deg.

THE TREE.  Root [gamma0, pi]^6; binary splits; a node is
  * SYMM   -- excluded by the canonical labelling (full S_4): gamma_01 = min of all six, gamma_02 = min of
              {gamma_02, gamma_03, gamma_12, gamma_13}; a box with lo_01 > some hi_j, or lo_02 > hi of an orbit
              member, contains no canonical angle vector;
  * EMPTY  -- a WITNESS v with max over the cosine box of v^T G v < 0 (no unit 4-tuple has angles in the box;
              this is the form a kernel check can verify; smallpave's lambda_min ascent is also run, and the
              boxes where the two verdicts differ are counted);
  * LEAF   -- for EVERY active d: LB(M_d(F)) - sum_ij Qhat_d(a_ij, hi_ij) >= FLOOR_d, where F is the clustered
              corner lo raised to a realisable tuple (cosines raised toward 1, then Cholesky), a_ij <= lo_ij its
              angles, and LB(M_d(F)) = M_d(F) - eps_N with the certified evaluator's first-order loss modelled as
              eps_N = SAFETY * L_d / N on a uniform master t-grid of N nodes per Voronoi cell (L_d from
              leanmprobe's records nodes_d{5,6,7}k4.txt at Z4: 0.48 / 0.60 / 0.72, uniform grid, x4 cells);
              the leaf ships N = max_d N_d with N_d = ceil(SAFETY L_d / avail_d) and discharges iff N <= NMAX;
  * STUCK  -- the raise does not reach PSD below the cap, or every pair is at MINW;
  * SPLIT  -- otherwise, on the pair whose own interval costs most, Qhat_d(lo, hi), at the worst d.
Point values M_d(F): Monte Carlo over NDIR common random directions in S^{d-1} (the evaluator every earlier
lane used, so the counts are comparable); the kernel evaluator is leanmprobe's Voronoi-slice bracket.

MODES.
  count  --floor5 F5 --floor6 F6 --floor7 F7 [--active 5,6,7] [--nmax N] [--tag T]   exact DFS, WORK budget NODES
  price  --leaves <npz>  [--sample n]    exact float bracket widths at the leaves on the uniform master grid, via
                                         lean/research/leanmprobe/mp_float.py (read-only), against the L_d/N model
  table                                   qhat_d at named angles (the ruler against smallfab2_wall_table.txt)
WORK BUDGET (rule 5): NODES nodes per count run; fixed sample sizes; no wall-clock stop.
Records: lean/research/leank4/records/k4_count_<tag>.txt (+ _leaves.npz), each ending with a TERMINAL RECORD line.
"""
import argparse, hashlib, json, math, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
GAM0 = math.acos(0.75)
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
NDIR = int(os.environ.get("K4_NDIR", "30000"))
NODES = int(os.environ.get("K4_NODES", "3000000"))
MINW = math.radians(0.25)
SAFETY = 1.5
L_UNIFORM = {5: 0.48, 6: 0.60, 7: 0.72}      # eps_N ~ L_d / N (M units), uniform master grid, Z4 [R leanmprobe]
RAISE_STEP, RAISE_CAP = 0.004, 0.999          # smallpave's PSD raise (HELD as in its counts)
EMPTY_MODE = os.environ.get("K4_EMPTY", "witness")   # "witness" (the certificate form) or "exact" (lambda_min ascent too)


def content_hash():
    with open(os.path.join(HERE, "k4_count.py"), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def K_of(d):
    return math.sqrt(math.pi) * math.gamma((d + 1) / 2) / math.gamma(d / 2 + 1)


# ---------------------------------------------------------------- the rate qhat_d (closed form) and Qhat_d
class Rate:
    def __init__(self, d, ng=36001):
        self.d, self.K = d, K_of(d)
        self.g = np.linspace(0.0, math.pi, ng)
        q = self.qhat(self.g)
        self.cum = np.concatenate([[0.0], np.cumsum(0.5 * (q[1:] + q[:-1]) * np.diff(self.g))])

    def qhat(self, g):
        c = np.cos(np.asarray(g, dtype=float))
        x = np.where(c > 0, 2 * c / (1 + np.abs(c) + 1e-300), 0.0)
        x = np.maximum(x, 0.0)
        return ((2 - self.K) + self.K * x ** (self.d / 2)) / (2 * math.pi)

    def Q(self, g1, g2):
        """int_{g1}^{g2} qhat (M units); exact up to the 0.005-degree grid's trapezoid error."""
        return np.interp(g2, self.g, self.cum) - np.interp(g1, self.g, self.cum)


# ---------------------------------------------------------------- point values (Monte Carlo, CRN)
def dirs(n, d, seed):
    U = np.random.default_rng(seed).standard_normal((n, d))
    return U / np.linalg.norm(U, axis=1)[:, None]


def m_val(X, U, d, K):
    """M(F, 2) for the rows of X (unit vectors in R^4, zero-padded to R^d), MC over the directions U."""
    Xd = np.zeros((4, d)); Xd[:, :4] = X
    s = (U @ Xd.T).max(axis=1)
    pos = s > 0
    sp = s[pos]
    phi = K * np.minimum(sp ** (-d), (1 - np.minimum(sp, 1 - 1e-15) ** 2) ** (-d / 2)) - 2.0
    return float(phi.sum() / len(s))


# ---------------------------------------------------------------- Gram tools
def gram_from_cos(c):
    G = np.eye(4)
    for (i, j), v in zip(PAIRS, c):
        G[i, j] = G[j, i] = v
    return G


def cos_of(G):
    return np.array([G[i, j] for (i, j) in PAIRS])


def raise_to_psd(c0, iters=2000):
    """smallpave_onesided.raise_to_psd: a PSD unit-diagonal matrix with off-diagonal cosines >= c0, by lambda_min
    ascent that only RAISES entries (first order in the defect); None on failure."""
    x = c0.copy()
    for _ in range(iters):
        H = gram_from_cos(x)
        w, V = np.linalg.eigh(H)
        if w[0] >= 1e-9:
            return H
        v = V[:, 0]
        gr = np.array([2 * v[i] * v[j] for (i, j) in PAIRS])
        x = np.clip(x + RAISE_STEP * np.maximum(gr, 0.0) + 2e-5 * (gr > 0), c0, np.maximum(c0, RAISE_CAP))
    return None


def embed(G):
    L = np.linalg.cholesky(G + 1e-12 * np.eye(4))
    return L / np.linalg.norm(L, axis=1)[:, None]


def _fbox(v, clo, chi):
    """max over the cosine box of v^T G v for unit v, and the maximising corner's cosines."""
    vv = np.array([v[i] * v[j] for (i, j) in PAIRS])
    return 1.0 + 2.0 * float(np.sum(np.maximum(vv * clo, vv * chi))), np.where(vv > 0, chi, clo)


def empty_witness(clo, chi, iters=40):
    """A unit v with max_{G in box} v^T G v = 1 + 2 sum_{i<j} max(v_i v_j clo_ij, v_i v_j chi_ij) < 0, or None.
    This is the form a kernel check verifies (30 multiplications); it is WEAKER than 'no PSD matrix in the box'
    (min_v max_G >= max_G min_v).  Search: from three starts (eigenvectors of lambda_min at the centre and the two
    corners), alternate v <- eigenvector of the maximising corner G*(v), damped when that does not descend."""
    starts = [np.linalg.eigh(gram_from_cos(c))[1][:, 0] for c in (0.5 * (clo + chi), clo, chi)]
    for v in starts:
        f, Gs = _fbox(v, clo, chi)
        for _ in range(iters):
            if f < -1e-9:
                return v
            vn = np.linalg.eigh(gram_from_cos(Gs))[1][:, 0]
            fn, Gn = _fbox(vn, clo, chi)
            if fn >= f - 1e-12:
                vd = v + 0.3 * (vn - v); vd /= np.linalg.norm(vd)
                fn, Gn = _fbox(vd, clo, chi)
                if fn >= f - 1e-12:
                    break
                vn = vd
            v, f, Gs = vn, fn, Gn
        if f < -1e-9:
            return v
    return None


def lam_max_box(clo, chi, iters=60):
    """smallpave's max over the cosine box of lambda_min(G) (concave; projected supergradient) -- the exact
    emptiness criterion, kept here only to count the boxes where the witness form is weaker."""
    x = 0.5 * (clo + chi)
    best, step = -1e9, 0.2
    for _ in range(iters):
        w, V = np.linalg.eigh(gram_from_cos(x))
        best = max(best, w[0])
        if best >= -1e-12:
            return best
        v = V[:, 0]
        gr = np.array([2 * v[i] * v[j] for (i, j) in PAIRS])
        x = np.clip(x + step * gr, clo, chi)
        step *= 0.93
    return best


# ---------------------------------------------------------------- the tree
class Tree:
    def __init__(self, floors, active, nmax, seed):
        self.floors, self.active, self.nmax = floors, active, nmax
        self.rate = {d: Rate(d) for d in active}
        self.K = {d: K_of(d) for d in active}
        self.U = {d: dirs(NDIR, d, seed + d) for d in active}
        self.stats = dict(nodes=0, leaf=0, empty=0, symm=0, stuck=0, split=0, witness_fail=0, raised=0)
        self.leaves = []       # (lo, hi, X, avail per d, N)
        self.minm = {d: 1e9 for d in active}

    def evaluate(self, lo, hi):
        if np.any(lo[0] > hi[1:]) or np.any(lo[1] > hi[[2, 3, 4]]):
            return "symm", None
        clo, chi = np.cos(hi), np.cos(lo)
        if empty_witness(clo, chi) is not None:
            return "empty", None
        if lam_max_box(clo, chi) < -1e-12:
            self.stats["witness_fail"] += 1          # exact criterion says empty, the certificate form cannot
            if EMPTY_MODE == "exact":
                return "empty", None
        G = gram_from_cos(chi)
        if np.linalg.eigvalsh(G)[0] < 1e-9:
            G = raise_to_psd(chi)
            self.stats["raised"] += 1
            if G is None:
                return "stuck", None
        X = embed(G)
        a = np.arccos(np.clip(cos_of(X @ X.T), -1, 1))
        avail, need, worst = {}, {}, None
        for d in self.active:
            m = m_val(X, self.U[d], d, self.K[d])
            self.minm[d] = min(self.minm[d], m)
            loss = float(np.sum(self.rate[d].Q(a, hi)))
            avail[d] = m - loss - self.floors[d]
            need[d] = math.ceil(SAFETY * L_UNIFORM[d] / avail[d]) if avail[d] > 0 else 10 ** 9
            if worst is None or need[d] > need[worst]:
                worst = d
        N = max(need.values())
        if N <= self.nmax:
            return "leaf", (avail, max(N, 4))
        own = self.rate[worst].Q(lo, hi) * (hi - lo > MINW)
        jj = int(np.argmax(own))
        if own[jj] <= 0:
            return "stuck", None
        mid = 0.5 * (lo[jj] + hi[jj])
        h1 = hi.copy(); h1[jj] = mid
        l2 = lo.copy(); l2[jj] = mid
        return "split", [(lo, h1), (l2, hi)]

    def run(self, out):
        root = (np.full(6, GAM0), np.full(6, math.pi))
        stack = [root]
        t0 = time.time()
        while stack and self.stats["nodes"] < NODES:
            lo, hi = stack.pop()
            self.stats["nodes"] += 1
            kind, info = self.evaluate(lo, hi)
            self.stats[kind] += 1
            if kind == "leaf":
                G = gram_from_cos(np.cos(lo))
                if np.linalg.eigvalsh(G)[0] < 1e-9:
                    G = raise_to_psd(np.cos(lo))
                self.leaves.append((lo, hi, embed(G), [info[0][d] for d in self.active], info[1]))
            elif kind == "split":
                stack.extend(info)
            if self.stats["nodes"] % 20000 == 0:
                print(f"  ... {self.stats['nodes']} nodes, {self.stats['leaf']} leaves, {time.time()-t0:.0f} s",
                      file=out, flush=True)
        return len(stack)


def count(args):
    active = [int(x) for x in args.active.split(",")]
    floors = {5: args.floor5, 6: args.floor6, 7: args.floor7}
    tag = args.tag or ("f" + "_".join(f"{d}-{floors[d]:g}" for d in active) + f"_n{args.nmax}")
    rec = os.path.join(HERE, "records", f"k4_count_{tag}.txt")
    os.makedirs(os.path.dirname(rec), exist_ok=True)
    with open(rec, "w") as out:
        print(f"# k4_count.py count  code-hash {content_hash()}  tag {tag}", file=out)
        print(f"HELD (rule 19): NDIR={NDIR} (CRN, seed {args.seed}+d), NODES={NODES}, MINW={math.degrees(MINW)} deg, "
              f"SAFETY={SAFETY}, L_UNIFORM={L_UNIFORM} (M units; eps_N = SAFETY*L_d/N), NMAX={args.nmax}, "
              f"RAISE_STEP={RAISE_STEP}, RAISE_CAP={RAISE_CAP}, symmetry = full S_4 canonical labelling, "
              f"emptiness = {EMPTY_MODE} (witness = quadratic-form witness, the certificate form; exact = also lambda_min ascent), split = largest own Qhat at the "
              f"worst d, Qhat on a 0.005-degree trapezoid grid; active d = {active}, floors (M units) = "
              f"{ {d: floors[d] for d in active} }", file=out)
        print("TESTED, IN WORDS: a box is a LEAF iff for every active d the point value M_d(F) at the realised "
              "clustered corner F, minus the Theorem A charge sum_ij Qhat_d(a_ij, hi_ij), minus the evaluator's "
              "modelled loss SAFETY*L_d/N, is >= FLOOR_d at some N <= NMAX.", file=out)
        # orientation gate on the discharge comparison, exercised through evaluate() itself
        T = Tree({5: 0.0, 6: 0.0, 7: 0.0}, [5], args.nmax, args.seed)
        lo = np.full(6, GAM0 + 1e-4); hi = lo + math.radians(1.0)
        k_true, _ = T.evaluate(lo, hi)
        T.floors[5] = 10.0
        k_false, _ = T.evaluate(lo, hi)
        if not (k_true == "leaf" and k_false == "split"):
            print(f"ORIENTATION GATE FAILED: cluster box at floor 0 -> {k_true}, at floor 10 -> {k_false}", file=out)
            print("# TERMINAL RECORD: ABORT (orientation gate)", file=out)
            return
        print(f"ORIENTATION GATE: the 1-degree cluster box is a leaf at floor 0 and splits at the impossible floor "
              f"10 (M units) -- the comparison is live.", file=out)
        for d in active:
            r = Rate(d)
            print(f"RULER qhat_{d} at 41.41/60/90/120 deg: " + " / ".join(f"{v:.5f}" for v in
                  r.qhat(np.radians([41.4096, 60, 90, 120]))) + f"  (M per rad; smallfab2_wall_table d=5: 0.2640 / "
                  f"0.2102 / 0.1485 / 0.1485; crude (2-K)/(2pi) = {(2-K_of(d))/(2*math.pi):.5f})", file=out)
        T = Tree(floors, active, args.nmax, args.seed)
        t0 = time.time()
        open_nodes = T.run(out)
        s = T.stats
        print(f"RESULT tag={tag}: nodes {s['nodes']}  LEAVES {s['leaf']}  empty {s['empty']}  symm {s['symm']}  "
              f"stuck {s['stuck']}  split {s['split']}  open(budget) {open_nodes}  raised corners {s['raised']}  "
              f"witness-weaker-than-exact {s['witness_fail']}  wall {time.time()-t0:.0f} s (log only)", file=out)
        for d in active:
            print(f"  min M_{d}(F) seen over corners: {T.minm[d]:+.5f} M  (= {T.minm[d]/2:+.5f} T)", file=out)
        if T.leaves:
            Ns = np.array([l[4] for l in T.leaves])
            av = np.array([l[3] for l in T.leaves])
            nodes_total = int(np.sum(4 * (Ns + 1)))
            print(f"  shipped N per leaf: median {int(np.median(Ns))}  mean {Ns.mean():.1f}  max {Ns.max()}  "
                  f"histogram " + " ".join(f"{b}:{int((Ns == b).sum())}" for b in sorted(set(Ns.tolist()))), file=out)
            print(f"  NODE EVALUATIONS (4 cells x (N+1) per leaf): {nodes_total}  -> at 0.20 CPU-s per node "
                  f"(leanmprobe uncontended) {nodes_total*0.20/3600:.1f} core-h; at 0.51 loaded "
                  f"{nodes_total*0.51/3600:.1f} core-h", file=out)
            for ii, d in enumerate(active):
                print(f"  avail_{d} at leaves (M): min {av[:, ii].min():.4f}  median {np.median(av[:, ii]):.4f}  "
                      f"max {av[:, ii].max():.4f}", file=out)
            wid = np.array([np.degrees(l[1] - l[0]) for l in T.leaves])
            print(f"  leaf widths (deg): min pair-width median {np.median(wid.min(axis=1)):.2f}, max pair-width "
                  f"median {np.median(wid.max(axis=1)):.2f}; leaves with all six widths <= 4 deg: "
                  f"{int((wid.max(axis=1) <= 4).sum())}", file=out)
            np.savez_compressed(rec.replace(".txt", "_leaves.npz"), lo=np.array([l[0] for l in T.leaves]),
                                hi=np.array([l[1] for l in T.leaves]), X=np.array([l[2] for l in T.leaves]),
                                avail=av, N=Ns, active=np.array(active), floors=np.array([floors[d] for d in active]))
        print("# TERMINAL RECORD: " + ("done" if open_nodes == 0 else "BUDGET-EXHAUSTED (partial count)"), file=out)
    print(rec)


def table(args):
    print(f"# k4_count.py table  code-hash {content_hash()}")
    for d in (5, 6, 7):
        r = Rate(d)
        print(f"d={d} K={r.K:.6f} crude (2-K)/(2pi)={(2-r.K)/(2*math.pi):.5f}")
        for gd in (41.4096, 45, 50, 60, 70, 80, 90, 120, 150, 179):
            g = math.radians(gd)
            print(f"  gamma {gd:7.2f}  qhat = {float(r.qhat(g)):.5f} M/rad  = {float(r.qhat(g))*math.pi/180/2:.6f} T/deg"
                  f"   Qhat(gamma0, gamma) = {float(r.Q(GAM0, g)):.5f} M")
    print("# TERMINAL RECORD: done")


def price(args):
    """Exact float bracket widths at sampled leaves on a UNIFORM master t-grid (N cells per Voronoi cell),
    using leanmprobe's mirror (mp_float: Voronoi-cell data, S^2 region by latitude integration, lifted kernel)."""
    sys.path.insert(0, os.path.join(HERE, "..", "leanmprobe"))
    import mp_float as F
    from scipy import integrate
    z = np.load(args.leaves)
    rng = np.random.default_rng(20261011)
    idx = rng.choice(len(z["N"]), size=min(args.sample, len(z["N"])), replace=False)
    active = [int(d) for d in z["active"]]
    rec = args.leaves.replace("_leaves.npz", f"_price{args.sample}.txt")
    Ks = {d: F.kappa_ratio(d) for d in active}
    tgrid = np.linspace(0.0, 1.0, 2001)
    wmid = {d: np.array([F.phit(d, 4, t, Ks[d]) * F.dens_t(4, t) for t in 0.5 * (tgrid[1:] + tgrid[:-1])])
            for d in active}
    with open(rec, "w") as out:
        print(f"# k4_count.py price  code-hash {content_hash()}  leaves {os.path.basename(args.leaves)}  sample "
              f"{len(idx)} of {len(z['N'])}  HELD: uniform master t-grid, N in (8,16,32,64), weights by midpoint "
              f"rule on 2000 fine cells (float), S by mp_float.s2_region", file=out)
        print("COLUMNS: leaf | N_model (shipped) | avail per d | for N in 8,16,32,64: lower-end LOSS per d "
              "(true - lower bracket, x4 cells) | model SAFETY*L_d/N", file=out)
        ratios = []
        dt = tgrid[1] - tgrid[0]
        tmid = 0.5 * (tgrid[1:] + tgrid[:-1])
        for li in idx:
            X = z["X"][li]; G = X @ X.T
            cells = [F.cell_data(G, i) for i in range(4)]
            row = f"leaf {li}: Nmodel {int(z['N'][li])} avail " + " ".join(f"{a:.4f}" for a in z["avail"][li])
            # the fine-grid value of each cell integral (the "true" value the bracket is measured against)
            fine = np.array([[F.S_k4(ns, bs, t) for t in tmid] for (ns, bs) in cells])          # 4 x 2000
            true = {d: float(np.sum(fine * wmid[d][None, :]) * dt) for d in active}
            row += " M(F) " + " ".join(f"d{d}:{true[d]:.4f}" for d in active)
            for N in (8, 16, 32, 64):
                tn = np.linspace(0.0, 1.0, N + 1)
                S = np.array([[F.S_k4(ns, bs, t) for t in tn] for (ns, bs) in cells])          # 4 x (N+1)
                for d in active:
                    lo_sum = 0.0
                    for a in range(N):
                        sel = (tmid > tn[a]) & (tmid < tn[a + 1])
                        wp = float(np.sum(np.maximum(wmid[d][sel], 0)) * dt)
                        wm = float(np.sum(np.minimum(wmid[d][sel], 0)) * dt)
                        lo_sum += float(np.sum(wp * S[:, a] + wm * S[:, a + 1]))
                    loss = true[d] - lo_sum
                    ratios.append((d, N, loss / (SAFETY * L_UNIFORM[d] / N)))
                    row += f" | N{N} d{d} loss {loss:.4f} model {SAFETY*L_UNIFORM[d]/N:.4f}"
            print(row, file=out, flush=True)
        r = np.array([x[2] for x in ratios])
        print(f"RESULT: loss / model ratio over {len(r)} (leaf, d, N) triples: min {r.min():.2f} median "
              f"{np.median(r):.2f} max {r.max():.2f}  (ratio <= 1 means the model is conservative)", file=out)
        for d in active:
            rd = np.array([x[2] for x in ratios if x[0] == d])
            print(f"  d={d}: median {np.median(rd):.2f} max {rd.max():.2f}", file=out)
        print("# TERMINAL RECORD: done", file=out)
    print(rec)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["count", "table", "price"])
    ap.add_argument("--floor5", type=float, default=0.0)
    ap.add_argument("--floor6", type=float, default=0.0)
    ap.add_argument("--floor7", type=float, default=0.0)
    ap.add_argument("--active", default="5,6,7")
    ap.add_argument("--nmax", type=int, default=64)
    ap.add_argument("--tag", default="")
    ap.add_argument("--seed", type=int, default=20261011)
    ap.add_argument("--leaves", default="")
    ap.add_argument("--sample", type=int, default=40)
    a = ap.parse_args()
    {"count": count, "table": table, "price": price}[a.mode](a)
