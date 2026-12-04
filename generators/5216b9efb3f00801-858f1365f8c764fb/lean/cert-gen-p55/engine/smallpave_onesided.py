#!/usr/bin/env python3
r"""smallpave_onesided.py -- LANE SMALLPAVE.  FLOAT PROBE (registry shard
chain/registry.d/onesided-box-lemma-float-probe--smallpave.md); NOTHING HERE IS A BOUND.

OBJECT.  For the cells (d, k) in {(5,4), (6,4), (7,4), (5,5)} of paper lem:small, the direction-only functional
    M(E, 2) = K int w_2(alpha_E) dw + (2 - K) theta(E) - 2,     K = 2 / T_d,
over k-codes E in S^{d-1} with pairwise angles >= gamma0 = arccos(3/4).  Printed as m = M/2 ("units of T").

CANDIDATE ONE-SIDED BOX INEQUALITY (derivation in chain/smallpave_STATE.md sec 5).  For k-codes F, E (k <= d) whose
Gram matrices satisfy Gram(F) >= Gram(E) entrywise off the diagonal ("F more clustered"),
    M(E,2) >= M(F,2) - sum_{i<j} P_d(gamma^F_ij, gamma^E_ij),
    P_d(g1, g2) = int_{g1}^{g2} p_d(g) dg,   p_d(g) = int_[0, pi/2] (2 - K w_2(x))_+ d_x v_d(x, g),
    v_d(x, g) = (1/2pi) (1 - cos^2 x / cos^2(g/2))_+^{(d-2)/2}     (= -d lens_d(x, g)/dg, closed form).
So on a box of angles with PSD clustered corner F, ONE value M(F) minus a table sum bounds M on the whole box.

MODES.
  ruler <d> <k>  : random class members E, F = blend of Gram(E) toward Z_k (all angles gamma0); checks the inequality
                   by Monte Carlo (common random numbers), and a PLANTED reversed inequality that must be violated.
  count <d> <k>  : float branch-and-bound over the angle box [gamma0, pi]^{k(k-1)/2}, discharge rule
                   m(F) - sum P / 2 > TAU, F the clustered corner (or its PSD blend toward Z_k); WORK budget NODES.
  table <d>      : p_d(g) and the crude constant (2 - K)/(2 pi), at named angles.

WORK BUDGET (rule 5): NODES per count run, fixed sample sizes; no wall-clock stop.
"""
import hashlib, math, os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
GAM0 = math.acos(0.75)
NDIR = 30000          # directions per point value in `count`
NRUL = 400000         # directions per point value in `ruler`
TAU = 0.01            # discharge threshold in m units (room for a sound evaluator's error)
NODES = int(os.environ.get("SMALLPAVE_NODES", "400000"))
MINW = math.radians(0.25)


def content_hash():
    with open(os.path.join(HERE, "smallpave_onesided.py"), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def T_of(d):
    return 2.0 * math.gamma(d / 2 + 1) / (math.sqrt(math.pi) * math.gamma((d + 1) / 2))


def w2(beta, d):
    out = np.ones_like(beta)
    a = beta < math.pi / 2
    b = beta[a]
    out[a] = np.minimum(1 / np.cos(b), 1 / np.maximum(np.sin(b), 1e-300)) ** d
    return out


def dirs(n, d, seed):
    U = np.random.default_rng(seed).standard_normal((n, d))
    return U / np.linalg.norm(U, axis=1)[:, None]


def embed(G, d):
    """Continuous embedding (Cholesky) of a PSD unit-diagonal Gram into R^d; None if not PSD."""
    k = len(G)
    w = np.linalg.eigvalsh(G)
    if w.min() < -1e-10:
        return None
    L = np.linalg.cholesky(G + 1e-12 * np.eye(k))
    X = np.zeros((k, d))
    X[:, :k] = L
    return X / np.linalg.norm(X, axis=1)[:, None]


def m_val(G, U, d):
    X = embed(G, d)
    if X is None:
        return None
    K = 2.0 / T_of(d)
    beta = np.arccos(np.clip((U @ X.T).max(axis=1), -1.0, 1.0))
    ph = np.where(beta < math.pi / 2, K * w2(beta, d), 2.0)
    return 0.5 * (float(ph.mean()) - 2.0)


# ---------------------------------------------------------------- the pair-loss table P_d
class PairLoss:
    def __init__(self, d, ng=4001, nx=4001):
        self.d = d
        K = 2.0 / T_of(d)
        b = (d - 2) / 2.0
        xs = np.linspace(0.0, math.pi / 2, nx)
        xm = 0.5 * (xs[1:] + xs[:-1])
        wt = np.maximum(2.0 - K * w2(xm, d), 0.0)                    # (2 - K w_2)_+ at cell midpoints
        self.g = np.linspace(GAM0 * 0.5, math.pi, ng)
        p = np.zeros(ng)
        for i, g in enumerate(self.g):
            c2 = math.cos(g / 2) ** 2
            if c2 < 1e-14:
                v = np.where(xs >= math.pi / 2 - 1e-15, 1.0, 0.0)
            else:
                v = np.maximum(1.0 - np.cos(xs) ** 2 / c2, 0.0) ** b
            v = v / (2 * math.pi)
            p[i] = float(np.sum(wt * np.diff(v)))
        self.p = p
        self.cum = np.concatenate([[0.0], np.cumsum(0.5 * (p[1:] + p[:-1]) * np.diff(self.g))])
        self.crude = (2.0 - K) / (2 * math.pi)

    def P(self, g1, g2):
        """M-units loss for one pair whose angle rises from g1 to g2 (arrays ok)."""
        return np.interp(g2, self.g, self.cum) - np.interp(g1, self.g, self.cum)

    def pval(self, g):
        return np.interp(g, self.g, self.p)


def pairs(k):
    return [(i, j) for i in range(k) for j in range(i + 1, k)]


def gram_from_angles(ang, k):
    G = np.eye(k)
    for (i, j), a in zip(pairs(k), ang):
        G[i, j] = G[j, i] = math.cos(a)
    return G


def angles_of(G, k):
    return np.array([math.acos(max(-1.0, min(1.0, G[i, j]))) for (i, j) in pairs(k)])


def Zk(k):
    return np.full((k, k), 0.75) + 0.25 * np.eye(k)


def random_member(k, d, rng):
    while True:
        X = rng.standard_normal((k, d))
        X /= np.linalg.norm(X, axis=1)[:, None]
        G = X @ X.T
        if all(G[i, j] <= 0.75 for (i, j) in pairs(k)):
            return G


# ---------------------------------------------------------------- ruler
def ruler(d, k, ntrial=60, seed=20261011):
    rng = np.random.default_rng(seed)
    U = dirs(NRUL, d, seed + 1)
    U2 = dirs(NRUL, d, seed + 2)
    PL = PairLoss(d)
    Z = Zk(k)
    print(f"# smallpave_onesided ruler  d={d} k={k}  hash {content_hash()}  NRUL={NRUL} ntrial={ntrial} seed={seed}")
    print("TESTED, IN WORDS: slack = m(E) - [m(F) - sum P/2] must be >= 0 (up to MC noise) when Gram(F) >= Gram(E).")
    print("PLANT, IN WORDS: the REVERSED claim m(F) >= m(E) - sum P(gE->gF)/2 is false where m rises with the angles;")
    print("                 it must show violations, or the ruler cannot discriminate.")
    worst, worst_pl, nviol, nviol_pl, slopes = 1e9, 1e9, 0, 0, []
    noise = []
    for t_i in range(ntrial):
        GE = random_member(k, d, rng)
        t = [0.05, 0.15, 0.4, 0.7, 1.0][t_i % 5]
        GF = (1 - t) * GE + t * Z
        np.fill_diagonal(GF, 1.0)
        aE, aF = angles_of(GE, k), angles_of(GF, k)
        mE, mF = m_val(GE, U, d), m_val(GF, U, d)
        mE2 = m_val(GE, U2, d)
        noise.append(abs(mE - mE2))
        loss = 0.5 * float(np.sum(PL.P(aF, aE)))
        crude = 0.5 * PL.crude * float(np.sum(aE - aF))
        slack = mE - (mF - loss)
        # plant: anchor at the SPREAD configuration E, claim m(F) >= m(E) - loss; P(g_hi, g_lo) is negative, so
        # use the symmetric magnitude: the plant claims the same one-sided constant in the wrong direction.
        slack_pl = mF - (mE - loss)
        worst, worst_pl = min(worst, slack), min(worst_pl, slack_pl)
        nviol += slack < -0.003
        nviol_pl += slack_pl < -0.003
        slopes.append((mF - mE) / max(float(np.sum(aE - aF)), 1e-9))
        if t_i < 10 or slack < 0:
            print(f"  t={t:4.2f}  sum dgamma={math.degrees(float(np.sum(aE-aF))):7.2f} deg  m(E)={mE:+.5f}  m(F)={mF:+.5f}"
                  f"  loss={loss:.5f} (crude {crude:.5f})  slack={slack:+.5f}  plant slack={slack_pl:+.5f}")
    sl = np.array(slopes)
    print(f"RESULT d={d} k={k}: min slack {worst:+.5f}  violations(<-0.003) {nviol}/{ntrial};"
          f"  PLANT min slack {worst_pl:+.5f}  plant violations {nviol_pl}/{ntrial}")
    print(f"  MC noise |m(E;U)-m(E;U2)|: median {np.median(noise):.5f} max {np.max(noise):.5f}")
    print(f"  observed one-sided slope (m(F)-m(E))/sum dgamma per deg: max {math.radians(1)*sl.max():+.6f}"
          f"  vs crude bound {0.5*PL.crude*math.radians(1):.6f}  (positive slope = m DEcreases as angles open)")
    print("# TERMINAL RECORD: done")


# ---------------------------------------------------------------- table
def table(d):
    PL = PairLoss(d)
    T = T_of(d)
    xm = math.degrees(math.acos(T ** (-1.0 / d)))
    print(f"# smallpave_onesided table d={d}  hash {content_hash()}  T={T:.6f} K={2/T:.6f}  x_- = {xm:.2f} deg")
    print(f"  crude one-sided constant (2-K)/(2pi) = {PL.crude:.5f} per rad (M units) = {0.5*PL.crude*math.pi/180:.6f} m per deg")
    for gd in [41.41, 45, 50, 55, 60, 70, 80, 90, 100, 110, 120, 135, 150, 165, 179]:
        g = math.radians(gd)
        print(f"  gamma {gd:6.2f}  p_d = {PL.pval(g):.5f} per rad  ({PL.pval(g)/PL.crude:5.3f} of crude)"
              f"   = {0.5*PL.pval(g)*math.pi/180:.6f} m per deg")
    print("# TERMINAL RECORD: done")


# ---------------------------------------------------------------- count
def lam_max_box(lo_c, hi_c, k, iters=60):
    """max over the box of cos-entries [lo_c, hi_c] of lambda_min(G) (concave; projected supergradient)."""
    P = pairs(k)
    x = 0.5 * (lo_c + hi_c)
    best = -1e9
    step = 0.2
    for it in range(iters):
        G = np.eye(k)
        for (i, j), c in zip(P, x):
            G[i, j] = G[j, i] = c
        w, V = np.linalg.eigh(G)
        best = max(best, w[0])
        if best >= -1e-12:
            return best
        v = V[:, 0]
        gr = np.array([2 * v[i] * v[j] for (i, j) in P])
        x = np.clip(x + step * gr, lo_c, hi_c)
        step *= 0.93
    return best


RAISE_STEP = float(os.environ.get('SMALLPAVE_RAISE_STEP', '0.004'))
RAISE_CAP = float(os.environ.get('SMALLPAVE_RAISE_CAP', '0.999'))


def raise_to_psd(G, k, iters=2000):
    """A PSD unit-diagonal matrix entrywise >= G off the diagonal, found by small ascent steps on lambda_min that
    only RAISE entries (so the move, hence the extra loss, stays first order in the defect); None on failure."""
    P = pairs(k)
    x0 = np.array([G[i, j] for (i, j) in P])
    x = x0.copy()
    for it in range(iters):
        H = np.eye(k)
        for (i, j), c in zip(P, x):
            H[i, j] = H[j, i] = c
        w, V = np.linalg.eigh(H)
        if w[0] >= 1e-9:
            return H
        v = V[:, 0]
        gr = np.array([2 * v[i] * v[j] for (i, j) in P])
        x = np.clip(x + RAISE_STEP * np.maximum(gr, 0.0) + 2e-5 * (gr > 0), x0, np.maximum(x0, RAISE_CAP))
    return None


def evaluate(lo, hi, U, PL, Z, d, k):
    """One B&B node: ('empty'|'leaf'|'stuck'|'split', info)."""
    if np.any(hi[1:] < lo[0]):                       # symmetry: pair (0,1) is a closest pair
        return "empty", None
    if lam_max_box(np.cos(hi), np.cos(lo), k) < -1e-12:
        return "empty", None
    GF = gram_from_angles(lo, k)
    if np.linalg.eigvalsh(GF)[0] < 1e-12:
        GF = raise_to_psd(GF, k)
        if GF is None:
            return "stuck", None
    aF = angles_of(GF, k)
    mF = m_val(GF, U, d)
    contrib = 0.5 * PL.P(aF, hi)
    loss = float(np.sum(contrib))
    if mF - loss > TAU:
        return "leaf", (mF, loss)
    own = 0.5 * PL.P(lo, hi)                      # split where the box's OWN width costs most
    jj = int(np.argmax(own * (hi - lo > MINW)))
    if hi[jj] - lo[jj] <= MINW:
        return "stuck", None
    mid = 0.5 * (lo[jj] + hi[jj])
    h1 = hi.copy(); h1[jj] = mid
    l2 = lo.copy(); l2[jj] = mid
    return "split", (mF, loss, [(lo, h1), (l2, hi)])


def estimate(root, U, PL, Z, d, k, ndives, seed):
    """Knuth's estimator of the B&B tree: random root-to-leaf dives, each node weighted by the product of the
    branching factors above it; the mean over dives is an unbiased estimate of the node and leaf counts."""
    rng = np.random.default_rng(seed + 99)
    est = {"nodes": [], "leaf": [], "empty": [], "stuck": []}
    depths = []
    for _ in range(ndives):
        lo, hi = root
        wgt, tot, dep = 1.0, 0.0, 0
        while True:
            tot += wgt
            kind, info = evaluate(lo, hi, U, PL, Z, d, k)
            if kind != "split":
                for key in ("leaf", "empty", "stuck"):
                    est[key].append(wgt if key == kind else 0.0)
                break
            lo, hi = info[2][int(rng.integers(2))]
            wgt *= 2.0
            dep += 1
        est["nodes"].append(tot)
        depths.append(dep)
    for key in est:
        a = np.array(est[key])
        print(f"  KNUTH ESTIMATE {key:6s}: mean {a.mean():.3e}   (sd of mean {a.std()/math.sqrt(len(a)):.2e}, {len(a)} dives)")
    print(f"  dive depth: median {int(np.median(depths))}  max {max(depths)}")
    print("# TERMINAL RECORD: done (estimate)")


def count(d, k, seed=20261011):
    U = dirs(NDIR, d, seed)
    PL = PairLoss(d)
    Z = Zk(k)
    p = k * (k - 1) // 2
    print(f"# smallpave_onesided count d={d} k={k}  hash {content_hash()}")
    print(f"HELD (rule 19): NDIR={NDIR} (CRN), TAU={TAU} (m units), NODES={NODES}, MINW={math.degrees(MINW)} deg,"
          f" split = largest own-width pair loss P(lo,hi), symmetry used: pair (0,1) is a closest pair ONLY; feasibility = projected"
          f" supergradient on lambda_min (float); clustered corner raised to PSD by lambda_min ascent (step {RAISE_STEP}, entries capped at {RAISE_CAP}) when not PSD.")
    print("TESTED, IN WORDS: a box is discharged when m(F) - sum_ij P(gF_ij, ghi_ij)/2 > TAU.")
    # orientation gate on the discharge comparison
    disch = lambda mF, loss: mF - loss > TAU
    assert disch(TAU + 0.01, 0.0) and not disch(TAU - 0.01, 0.0) and not disch(0.5, 0.5), "orientation gate"
    print("ORIENTATION GATE: disch(TAU+0.01,0)=True, disch(TAU-0.01,0)=False, disch(0.5,0.5)=False -- passed")
    root = (np.full(p, GAM0), np.full(p, math.pi))
    if os.environ.get("SMALLPAVE_DIVES"):
        estimate(root, U, PL, Z, d, k, int(os.environ["SMALLPAVE_DIVES"]), seed)
        return
    stack = [root]
    nodes = leaves = empty = stuck = nfix = 0
    minm = 1e9
    loss_at_leaf = []
    while stack and nodes < NODES:
        lo, hi = stack.pop()
        nodes += 1
        kind, info = evaluate(lo, hi, U, PL, Z, d, k)
        if kind == "empty":
            empty += 1
        elif kind == "leaf":
            leaves += 1
            loss_at_leaf.append(info[1])
            minm = min(minm, info[0])
        elif kind == "stuck":
            stuck += 1
        else:
            minm = min(minm, info[0])
            stack.extend(info[2])
    print(f"RESULT d={d} k={k}: nodes {nodes}  discharged leaves {leaves}  empty {empty}  stuck {stuck}"
          f"  open (budget) {len(stack)}  min m(F) seen {minm:+.5f}  blend-fallbacks {nfix}")
    if loss_at_leaf:
        la = np.array(loss_at_leaf)
        print(f"  loss at discharged leaves: median {np.median(la):.4f}  max {la.max():.4f}")
    print("# TERMINAL RECORD: " + ("done" if not stack else "BUDGET-EXHAUSTED (partial count)"))


# ---------------------------------------------------------------- tight: the k = 2 equality case and wide-pair perturbations
def tight(d, seed=20261011):
    """k = 2 at gamma >= 2(pi/2 - x_-): the wall grows only where K w_2 < 2, so dM/dgamma = -p_d(gamma) EXACTLY;
    checks the closed-form p_d against Monte Carlo (kind-different: lens derivative formula vs direct sampling).
    Then k = 4/5 codes with ONE wide pair opened further: the slope must be >= -p_d (bound) and is near it."""
    U = dirs(1000000, d, seed)
    PL = PairLoss(d)
    print(f"# smallpave_onesided tight d={d}  hash {content_hash()}  N=1000000 (CRN)")
    print("TESTED, IN WORDS: k=2: m(g2) - m(g1) should EQUAL -P(g1,g2)/2 for g1 >= 124 deg (equality case);"
          " wide-pair moves: m(E) - m(F) >= -P/2.")
    for g1, g2 in [(125, 135), (135, 150), (150, 170), (90, 120), (60, 90)]:
        a1, a2 = math.radians(g1), math.radians(g2)
        G1 = np.array([[1, math.cos(a1)], [math.cos(a1), 1]])
        G2 = np.array([[1, math.cos(a2)], [math.cos(a2), 1]])
        dm = m_val(G2, U, d) - m_val(G1, U, d)
        print(f"  k=2  {g1:3d}->{g2:3d} deg: MC dm = {dm:+.5f}   -P/2 = {-0.5*float(PL.P(a1, a2)):+.5f}"
              f"   (equality expected iff g1 >= 124)")
    rng = np.random.default_rng(seed + 7)
    worst = 1e9
    for k in (4, 5):
        if k > d:
            continue
        nt = 0
        while nt < 12:
            GE = random_member(k, d, rng)
            aE = angles_of(GE, k)
            jj = int(np.argmax(aE))
            if aE[jj] < math.radians(120):
                continue
            (i, j) = pairs(k)[jj]
            GF = GE.copy()
            GF[i, j] = GF[j, i] = math.cos(aE[jj] - math.radians(15))
            if np.linalg.eigvalsh(GF)[0] < 1e-10:
                continue
            nt += 1
            mE, mF = m_val(GE, U, d), m_val(GF, U, d)
            loss = 0.5 * float(PL.P(aE[jj] - math.radians(15), aE[jj]))
            s = mE - (mF - loss)
            worst = min(worst, s)
            print(f"  k={k} widest pair {math.degrees(aE[jj]):6.1f} deg opened by 15: m(F)-m(E) = {mF-mE:+.5f}"
                  f"  loss = {loss:.5f}  slack = {s:+.5f}")
    print(f"RESULT tight d={d}: min slack over wide-pair moves {worst:+.5f}")
    print("# TERMINAL RECORD: done")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "ruler":
        ruler(int(sys.argv[2]), int(sys.argv[3]))
    elif mode == "table":
        table(int(sys.argv[2]))
    elif mode == "tight":
        tight(int(sys.argv[2]))
    elif mode == "count":
        count(int(sys.argv[2]), int(sys.argv[3]))
