#!/usr/bin/env python3
"""STATUS: LIVE -- extremal2_lib.py, LANE EXTREMAL2 (agent extremal2, Fable, 2026-09-12).

Shared pieces for the extremal2_* scripts: the SYMMETRIC-TARGET CONTRACTION FLOOR of
extremal1 (Lemma C + the certified regular-simplex cap-union recursion) carried to an
ARBITRARY norm census (k_T, k_M, k_F) of a window cell, in an MC form (for pricing) and a
CERTIFIED form (for delivery).  Everything of extremal1's is imported READ-ONLY (rule 2):
its members and sampler (extremal1_lib), its certified chain (extremal1_g5cert.build,
at_cos) and its T-part integrator (extremal1_floor.tpart_enclosure); the engine's certified
cap table and lens through cover5a_floor.Cell and species1_dp_v3 (read-only).

THE OBJECT.  A census class: m unit vectors on S^{d-1} (claimant DIRECTIONS), species
T / M / F by norm box, pairwise cosine <= the species pair floor f[s][t] (the box upper
corners, raised to the cell's gamma -- species1 sec 1.2 (iv)).  G_E(x) = sigma(U_j cap(eta_j, x)).
A FLOOR is an array F(x_i) <= G_E(x_i) for EVERY member E.

THE FLOOR (one lemma, many instances).  Lemma C (extremal1 sec 4.1): for a SUB-CODE A of
k <= d claimants with Gram M and any unit-diagonal PSD target L with L_ij >= M_ij,
sigma(U_A caps) >= sigma(U caps at Gram L).  Any L with L_ij >= f[s_i][s_j] (the floors) works
for EVERY member at once.  Two SYMMETRIC target shapes, whose unions the certified chain
computes exactly:
  (R)  the REGULAR k-simplex at rho = the largest pair floor present in A;
  (P)  one DISTINGUISHED claimant P at c = its largest cross floor to the rest, the rest a
       regular (k-1)-simplex at rho = their largest pair floor (extremal1's F_TF shape);
       PSD iff (k-1) c^2 <= 1 + (k-2) rho (the Schur complement along the all-ones vector),
       which is exactly the condition that P is realisable in span(rest) + one normal.
The claimants OUTSIDE A (the set B) contribute their caps' parts outside U_A, lower-bounded
WITHOUT contraction by certified pieces at the ORIGINAL floors:
  sequential Bonferroni:  sum_{i in B} ( sigma_lo(x) - sum_{j in A} lens_hi(x, f_ij)
                                         - sum_{j in B, j before i} lens_hi(x, f_ij) )^+
  (each term is a measure sigma(C_i minus U_A minus U_{earlier B}) and so >= 0 and >= its
   Bonferroni expression; the ordering of B is free and every ordering is tried), and
  Dawson-Sankoff on the sets D_i = C_i minus U_A, with S_1 >= sum_i (sigma_lo - sum_A lens_hi)^+
  and S_2 <= sum_{i<j in B} lens_hi(x, f_ij) (DS is increasing in S_1, decreasing in S_2);
the LARGER of the two at each x.  The candidate floor is U_A(target) + leftover; the delivered
floor is the running maximum over x of max(F_c, every candidate) -- the maximum of valid lower
bounds on a non-decreasing function is a valid lower bound.

RULE 13 (cost beside the reduced quantity): every candidate prints its target and the
COST of the contraction at each member built, G_member - floor, at the report x.
RULE 19: every sampled quantity carries +-3 s.e.; the admission check must refuse a plant.
RULE 20: "closes" ranges over the censuses RUN, listed by the driver; the failing list per
cell is parsed from species1's stk29_SP shards and the parse is printed.
"""
import os, sys, math, hashlib, itertools
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import extremal1_lib as L1            # READ-ONLY (rule 2): gram_points, G_mc, G_fixed, members
import extremal1_g5cert as GC         # READ-ONLY: build, at_cos, dn, up, Table
import extremal1_floor as F1          # READ-ONLY: tpart_enclosure, certified_floor
import cover5a_floor as C5            # READ-ONLY: Cell (floors, DP, cover, admit, repair)
import species1_dp_v3 as S            # READ-ONLY: lens_hi, gamma_min_pair, tabof

IMPORTS = ("extremal2_lib.py", "extremal1_lib.py", "extremal1_g5cert.py", "extremal1_floor.py",
           "cover5a_floor.py", "species1_dp_v3.py", "htpg1_drive.py", "htpg1_ht.py",
           "soakbank26_localise_v2.py")
SPECIES = "TMF"
TOP = (C5.THR[0], C5.THR[1], C5.ROOT8)     # the box UPPER corners (2.04, 2.20, 2 sqrt 2)
dn, up = GC.dn, GC.up
BIG = 1e9


def content_hash(extra=()):
    """sha256[:16] over this library, every project module it imports (transitively), and the
    caller's own file(s) (rule 15's generator content hash)."""
    h = hashlib.sha256()
    for p in tuple(extra) + IMPORTS:
        h.update(open(os.path.join(HERE, p), "rb").read())
    return h.hexdigest()[:16]


def header(out, script, what):
    out("### %s  CONTENT-HASH %s  (sha256[:16] of this file plus %s -- rule 15; the tree may be dirty, so this hash "
        "and not git HEAD is the load-bearing line)" % (script, content_hash((script,)), ", ".join(IMPORTS)))
    out("### GENERATOR: chain/%s.  ENGINE: chain/species1_dp_v3.py (ENGINE-HASH %s) through chain/cover5a_floor.py (read-only); "
        "certified chain chain/extremal1_g5cert.py and T-part chain/extremal1_floor.py (read-only).  LANE EXTREMAL2, agent extremal2.  "
        "No wall-clock or environment datum in this file (rule 5)." % (script, S.content_hash()))
    out("### %s" % what)


# ------------------------------------------------------------------ the census class
def species_floor_cos(cell):
    """3x3 matrix of pair-floor COSINES between species (T, M, F) at this cell -- the engine's
    gamma_min_pair at the box upper corners, raised to the cell's gamma (exactly Cell.LIM's rule),
    computed for every species pair whether or not the census has both species."""
    fc = np.zeros((3, 3))
    for s in range(3):
        for t in range(3):
            gmin = max(S.gamma_min_pair(TOP[s], TOP[t]), cell.g)
            fc[s, t] = math.cos(gmin)
    # consistency with the cell's own LIM on the pairs it has
    for i in range(cell.m):
        for j in range(cell.m):
            if i != j:
                assert abs(cell.LIM[i, j] - fc[cell.sp[i], cell.sp[j]]) < 1e-15
    return fc


def floor_angles_deg(fc):
    return {"%s%s" % (SPECIES[s], SPECIES[t]): math.degrees(math.acos(fc[s, t])) for s in range(3) for t in range(s, 3)}


def compositions(counts, k):
    """All (a_T, a_M, a_F) with 0 <= a_s <= counts_s and sum a = k."""
    nT, nM, nF = counts
    for aT in range(min(nT, k) + 1):
        for aM in range(min(nM, k - aT) + 1):
            aF = k - aT - aM
            if 0 <= aF <= nF:
                yield (aT, aM, aF)


def pairs_present(a):
    """Species pairs (s, t), s <= t, present in a multiset with counts a."""
    out = []
    for s in range(3):
        if a[s] >= 2:
            out.append((s, s))
        for t in range(s + 1, 3):
            if a[s] >= 1 and a[t] >= 1:
                out.append((s, t))
    return out


def tight_gram(a, fc):
    """The k x k Gram of the sub-code with EVERY pair at its species floor (rows ordered T*, M*, F*)."""
    sp = [0] * a[0] + [1] * a[1] + [2] * a[2]
    k = len(sp)
    Lm = np.eye(k)
    for i in range(k):
        for j in range(k):
            if i != j:
                Lm[i, j] = fc[sp[i], sp[j]]
    return Lm, sp


def enumerate_candidates(counts, fc, d, kmin=3, kmax=None, kinds=("R", "P", "T")):
    """Every contraction target for every sub-code composition of size kmin..min(d, m).
    Kinds: 'R' (regular simplex at the largest floor present), 'P' (one distinguished point plus a
    regular simplex), both with unions the CERTIFIED chain computes; and 'T' (the TIGHT target --
    every pair of the sub-code at its own floor, the entrywise-minimal PSD target, whose union
    DOMINATES every other valid target's by Lemma C applied once more, so it is the sub-code
    route's CEILING; realisable iff its Gram is PSD, which every principal submatrix of a PD
    all-floors matrix is; its union is available in the MC form only -- certifying it needs the
    non-symmetric integrator of extremal1 sec 5 item 1).  Returns a list of dicts: kind, k, the
    sub-code counts `a`, the leftover counts `b`, rho, c, sP, psd (>= 0), label."""
    m = sum(counts)
    kmax = d if kmax is None else min(kmax, d)
    cands = []
    for k in range(kmin, min(kmax, m) + 1):
        for a in compositions(counts, k):
            b = tuple(counts[s] - a[s] for s in range(3))
            pp = pairs_present(a)
            if not pp:
                continue
            rho = max(fc[s, t] for (s, t) in pp)
            if "T" in kinds:
                Lm, sp = tight_gram(a, fc)
                ev = np.linalg.eigvalsh(Lm)
                if ev.min() >= -1e-12:
                    cands.append(dict(kind="T", k=k, a=a, b=b, rho=None, c=None, sP=None, psd=float(ev.min()), gram=Lm,
                                      label="T k=%d a=%s (all pairs at floors)" % (k, a)))
            if "R" in kinds:
                cands.append(dict(kind="R", k=k, a=a, b=b, rho=rho, c=None, sP=None, psd=1.0 - rho,
                                  label="R k=%d a=%s rho=%.6f" % (k, a, rho)))
            if "P" not in kinds:
                continue
            for sP in range(3):
                if a[sP] < 1:
                    continue
                r = tuple(a[s] - (1 if s == sP else 0) for s in range(3))
                if sum(r) < 2:
                    continue
                ppr = pairs_present(r)
                rho_r = max(fc[s, t] for (s, t) in ppr)
                c = max(fc[sP, t] for t in range(3) if r[t] >= 1)
                psd = 1.0 + (k - 2) * rho_r - (k - 1) * c * c
                if psd < 0:
                    continue          # the target Gram is not PSD: P is not realisable at that distance
                cands.append(dict(kind="P", k=k, a=a, b=b, rho=rho_r, c=c, sP=sP, psd=psd, r=r,
                                  label="P k=%d P=%s rest=%s rho=%.6f c=%.6f" % (k, SPECIES[sP], r, rho_r, c)))
    return cands


def target_points(cand, d):
    """Unit vectors in R^d realising the target Gram (regular: gram_points; pointed: the regular
    rest plus P = alpha * centroid_dir + beta * normal).  The Gram is CHECKED against the target."""
    k = cand["k"]
    if cand["kind"] == "T":
        Lm = cand["gram"]
        w, V = np.linalg.eigh(Lm)
        idx = np.argsort(w)[::-1][:d]
        assert w[idx].min() >= -1e-12 and (len(w) <= d or np.max(np.abs(w[np.argsort(w)[::-1][d:]])) < 1e-9), "tight target: rank > d"
        P = V[:, idx] * np.sqrt(np.maximum(w[idx], 0))
        E = np.zeros((k, d))
        E[:, :P.shape[1]] = P                    # pad to R^d when k < d
        E /= np.linalg.norm(E, axis=1, keepdims=True)
        assert np.max(np.abs(E @ E.T - Lm)) < 1e-9, "tight target Gram mismatch"
        return E
    if cand["kind"] == "R":
        E = L1.gram_points(k, cand["rho"], d)
        Gm = E @ E.T
        off = Gm[~np.eye(k, dtype=bool)]
        assert np.max(np.abs(off - cand["rho"])) < 1e-9, "regular target Gram mismatch"
        return E
    kr = k - 1
    rho, c = cand["rho"], cand["c"]
    R = L1.gram_points(kr, rho, d)
    h = math.sqrt((1.0 + (kr - 1) * rho) / kr)          # <centroid_dir, R_i>
    alpha = c / h
    assert alpha <= 1.0 + 1e-12, "pointed target: P not realisable (PSD check failed downstream)"
    alpha = min(alpha, 1.0)
    beta = math.sqrt(max(0.0, 1.0 - alpha * alpha))
    cen = R.sum(axis=0)
    cen /= np.linalg.norm(cen)
    # a unit normal to span(R) in R^d (exists since kr <= d - 1)
    U_, s_, Vt = np.linalg.svd(R, full_matrices=True)
    rank = int(np.sum(s_ > 1e-10))
    assert rank <= d - 1, "pointed target: the rest spans R^d, no normal"
    nrm = Vt[rank]
    P = alpha * cen + beta * nrm
    P /= np.linalg.norm(P)
    E = np.vstack([P[None, :], R])
    Gm = E @ E.T
    assert np.max(np.abs(Gm[0, 1:] - c)) < 1e-9, "pointed target: P-row Gram mismatch"
    offr = Gm[1:, 1:][~np.eye(kr, dtype=bool)]
    assert np.max(np.abs(offr - rho)) < 1e-9, "pointed target: rest Gram mismatch"
    return E


# ------------------------------------------------------------------ the leftover (certified pieces)
class Pieces:
    """The certified cap table and lenses at this cell, on xs = min(xg, pi/2): sigma_lo(x) and
    lens_hi(x, gamma) for every species pair floor (cached)."""

    def __init__(self, cell, fc, n_lens=20000):
        self.cell, self.fc = cell, fc
        self.xg = cell.xg
        self.xs = np.minimum(cell.xg, math.pi / 2)
        self.sig_lo = np.array([float(cell.tab.sigma_lo(x)) for x in self.xs])
        self.sig_hi = np.array([float(cell.tab.sigma_hi(x)) for x in self.xs])
        self.lens = {}
        self.lens_exc = {}
        for s in range(3):
            for t in range(s, 3):
                g = math.acos(fc[s, t])
                v, ex = S.lens_hi(cell.d, self.xs, g, n=n_lens)
                self.lens[(s, t)] = np.asarray(v, dtype=float)
                self.lens[(t, s)] = self.lens[(s, t)]
                self.lens_exc[(s, t)] = float(np.max(ex))
        self.i90 = int(np.searchsorted(self.xg, math.pi / 2))

    def flat_beyond_90(self, arr):
        """G is non-decreasing: the 90-degree value is a valid floor beyond it."""
        arr = np.array(arr, dtype=float)
        if 0 < self.i90 < len(arr):
            arr[self.i90:] = arr[self.i90 - 1]
        return arr


def ds_lo(S1, S2, jmax):
    """Dawson-Sankoff lower bound max_{1<=j<=jmax} 2 S1/(j+1) - 2 S2/(j(j+1)), rounded DOWN
    (vectorised in x).  Every j is a theorem on its own (species1 sec 1.2 (i))."""
    best = np.zeros_like(S1)
    for j in range(1, jmax + 1):
        v = dn(dn(2.0 * S1 / (j + 1)) - up(2.0 * S2 / (j * (j + 1))))
        best = np.maximum(best, v)
    return np.maximum(best, 0.0)


def leftover(pc, cand):
    """Certified lower bound on sigma(U_B caps minus U_A caps) at the ORIGINAL configuration for
    every member, from the pair floors alone: max(sequential Bonferroni over every ordering of
    B, Dawson-Sankoff on the D_i).  Returns (array on xs, dict of diagnostics)."""
    a, b = cand["a"], cand["b"]
    fc = pc.fc
    nB = sum(b)
    if nB == 0:
        return np.zeros(len(pc.xs)), dict(nB=0)
    # per species s in B: the lens sum against the sub-code A
    lensA = {}
    for s in range(3):
        if b[s] >= 1:
            tot = np.zeros(len(pc.xs))
            for t in range(3):
                if a[t] >= 1:
                    tot = up(tot + up(a[t] * pc.lens[(s, t)]))
            lensA[s] = tot
    species_seq = []
    for s in range(3):
        species_seq += [s] * b[s]
    # sequential Bonferroni, best ordering (pointwise max over distinct orderings)
    seq_best = np.zeros(len(pc.xs))
    for order in set(itertools.permutations(species_seq)):
        tot = np.zeros(len(pc.xs))
        for i, s in enumerate(order):
            term = dn(pc.sig_lo - lensA[s])
            for j in range(i):
                term = dn(term - pc.lens[(s, order[j])])
            tot = dn(tot + np.maximum(term, 0.0))
        seq_best = np.maximum(seq_best, tot)
    # Dawson-Sankoff on D_i = C_i minus U_A
    S1 = np.zeros(len(pc.xs))
    for s in species_seq:
        S1 = dn(S1 + np.maximum(dn(pc.sig_lo - lensA[s]), 0.0))
    S2 = np.zeros(len(pc.xs))
    for i in range(nB):
        for j in range(i + 1, nB):
            S2 = up(S2 + pc.lens[(species_seq[i], species_seq[j])])
    ds = ds_lo(S1, S2, nB + 1)
    left = np.maximum(seq_best, ds)
    return left, dict(nB=nB, seq_max=float(seq_best.max()), ds_max=float(ds.max()),
                      ds_wins_nodes=int(np.sum(ds > seq_best + 1e-15)))


# ------------------------------------------------------------------ the union: MC form and certified form
def mc_union_fixed(E, pc, U):
    """G_target(x) on a FIXED sample U (common random numbers) at every grid node, with the
    binomial s.e.; both arrays on xs (flat beyond 90 deg)."""
    cx = np.cos(pc.xs)
    mx = np.sort((U @ E.T).max(axis=1))
    G = (len(U) - np.searchsorted(mx, cx, side="left")) / len(U)
    se = np.sqrt(np.maximum(G * (1 - G), 0) / len(U))
    return G, se


_TABLES = {}


def table(d, k, rho, N):
    key = (int(d), int(k), round(float(rho), 15), int(N))
    if key not in _TABLES:
        T, levels = GC.build(d, k, rho, N)
        _TABLES[key] = (T, levels)
    return _TABLES[key]


def certified_union(cand, pc, N):
    """Certified enclosure [lo, hi] of the target's union at every x in xs.  Regular: the chain.
    Pointed: the regular rest's chain plus extremal1_floor.tpart_enclosure with the inner
    tangent-direction table at rho_w = (rho - c^2)/(1 - c^2) on S^{d-2}."""
    d = pc.cell.d
    k = cand["k"]
    if cand["kind"] == "T":
        raise NotImplementedError("the tight (non-symmetric) target has no certified integrator in this lane")
    if cand["kind"] == "R":
        T, lev = table(d, k, cand["rho"], N)
        lo, hi = GC.at_cos(T, pc.xs)
        return lo, hi, dict(levels=[lev])
    kr = k - 1
    rho, c = cand["rho"], cand["c"]
    Tr, lev_r = table(d, kr, rho, N)
    ur_lo, ur_hi = GC.at_cos(Tr, pc.xs)
    rho_w = (rho - c * c) / (1.0 - c * c)
    Tw, lev_w = table(d - 1, kr, rho_w, N)
    tp_lo, tp_hi = F1.tpart_enclosure(pc.cell, pc.xs, Tw, c)
    return dn(ur_lo + tp_lo), up(ur_hi + tp_hi), dict(levels=[lev_r, lev_w], rho_w=rho_w,
                                                     tp_width=float(np.max(tp_hi - tp_lo)))


def assemble(pc, Fc, cand_floors):
    """F_new = running max over x of max(F_c, every candidate floor), flat beyond 90 deg; also
    which candidate carries the max at each node (index into cand_floors, -1 = F_c)."""
    best = np.array(Fc, dtype=float)
    who = np.full(len(Fc), -1)
    for idx, arr in enumerate(cand_floors):
        arr = pc.flat_beyond_90(arr)
        upd = arr > best
        best = np.where(upd, arr, best)
        who = np.where(upd, idx, who)
    return np.maximum.accumulate(best), who


# ------------------------------------------------------------------ members of a general census class
class Smooth:
    """Smoothed coverage G_eps on a fixed sample and its gradient (extremal1_envelope's object,
    written for general (m, d))."""

    def __init__(self, U, cx, eps, m, d):
        self.U, self.cx, self.eps, self.m, self.d = U, cx, eps, m, d

    def value_grad(self, flat):
        m, d = self.m, self.d
        E = flat.reshape(m, d)
        P = self.U @ E.T
        j = np.argmax(P, axis=1)
        mx = P[np.arange(len(P)), j]
        z = (mx - self.cx) / self.eps
        s = 0.5 * (1.0 + np.tanh(0.5 * z))
        ds = s * (1 - s) / self.eps
        val = float(s.mean())
        grad = np.zeros((m, d))
        for kk in range(m):
            sel = (j == kk)
            if np.any(sel):
                grad[kk] = (ds[sel][:, None] * self.U[sel]).sum(axis=0)
        grad /= len(P)
        return val, grad.ravel()


def _constraints(cell):
    m, d = cell.m, cell.d
    LIM = cell.LIM
    cons = []
    for kk in range(m):
        cons.append({"type": "eq", "fun": (lambda f, kk=kk: f[kk * d:(kk + 1) * d] @ f[kk * d:(kk + 1) * d] - 1.0),
                     "jac": (lambda f, kk=kk: np.concatenate([np.zeros(kk * d), 2 * f[kk * d:(kk + 1) * d], np.zeros((m - kk - 1) * d)]))})
    for i in range(m):
        for j in range(i + 1, m):
            def fun(f, i=i, j=j):
                return LIM[i, j] - f[i * d:(i + 1) * d] @ f[j * d:(j + 1) * d]

            def jac(f, i=i, j=j):
                g = np.zeros(m * d)
                g[i * d:(i + 1) * d] = -f[j * d:(j + 1) * d]
                g[j * d:(j + 1) * d] = -f[i * d:(i + 1) * d]
                return g
            cons.append({"type": "ineq", "fun": fun, "jac": jac})
    return cons


def greedy_contract(cell, E0, iters=200):
    """SLSQP: minimise the total slack sum_{i<j} (LIM_ij - M_ij) subject to admissibility -- a
    'maximally contracted' configuration with as many pairs at their floors as the rank admits
    (the vertex-type members of the census class)."""
    from scipy.optimize import minimize
    m, d = cell.m, cell.d
    cons = _constraints(cell)
    iu = np.triu_indices(m, 1)

    def fg(f):
        E = f.reshape(m, d)
        Gm = E @ E.T
        val = float((cell.LIM[iu] - Gm[iu]).sum())
        grad = -((np.ones((m, m)) - np.eye(m)) @ E)      # d/dE_i of -sum_{j != i} <E_i, E_j>
        return val, grad.ravel()
    E = cell.repair(E0 / np.linalg.norm(E0, axis=1, keepdims=True))
    r = minimize(fg, E.ravel(), jac=True, method="SLSQP", constraints=cons, options={"maxiter": iters, "ftol": 1e-14})
    E = r.x.reshape(m, d)
    E /= np.linalg.norm(E, axis=1, keepdims=True)
    return cell.repair(E)


def descend_G(cell, E0, xdeg, rng, stages=((100000, 0.02, 120), (300000, 0.005, 50), (600000, 0.002, 25))):
    """Three-stage smoothed-SLSQP descent of G(x) from E0 under the census constraints."""
    from scipy.optimize import minimize
    m, d = cell.m, cell.d
    cons = _constraints(cell)
    cx = math.cos(math.radians(xdeg))
    E = cell.repair(E0 / np.linalg.norm(E0, axis=1, keepdims=True))
    for (n, eps, it) in stages:
        U = rng.normal(size=(n, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        sm = Smooth(U, cx, eps, m, d)
        r = minimize(lambda f: sm.value_grad(f), E.ravel(), jac=True, method="SLSQP",
                     constraints=cons, options={"maxiter": it, "ftol": 1e-12})
        E = r.x.reshape(m, d)
        E /= np.linalg.norm(E, axis=1, keepdims=True)
    return cell.repair(E)


def members_for(cell, rng, n_random=4, n_greedy=4, descend_x=(40.0, 60.0), quick=False):
    """Class members for admission: cover5a's structured members where its builder applies
    (k_T = 1), extremal1's T-4 where the far set is a tight d-simplex, repaired random codes,
    greedy-contracted codes, and G-descents from the greedy ones.  Every member is ADMITTED
    (cell.admit) before use; a refused one is reported, never used."""
    mem = {}
    kT, kM, kF = cell.c
    try:
        base = cell.structured_members()
        for nm, E in base.items():
            mem["c5a:" + nm] = E
    except Exception as ex:
        mem["c5a:failed"] = None
    if kT == 1 and kM == 0 and kF == cell.d:
        cTF, cFF = float(cell.LIM[0, 1]), float(cell.LIM[1, 2])
        mem["T-4"] = L1.t4_member(cTF, cFF, cell.d)[0]
    for i in range(n_random):
        E0 = rng.normal(size=(cell.m, cell.d))
        mem["random%d" % i] = cell.repair(E0 / np.linalg.norm(E0, axis=1, keepdims=True))
    greedy = {}
    for i in range(n_greedy):
        E0 = rng.normal(size=(cell.m, cell.d))
        try:
            greedy["greedy%d" % i] = greedy_contract(cell, E0)
        except Exception as ex:
            mem["greedy%d:failed" % i] = None
    mem.update(greedy)
    if not quick:
        for nm, E0 in list(greedy.items()):
            for xd in descend_x:
                try:
                    mem["%s>desc@%.0f" % (nm, xd)] = descend_G(cell, E0, xd, rng)
                except Exception as ex:
                    mem["%s>desc@%.0f:failed" % (nm, xd)] = None
    out = {}
    for nm, E in mem.items():
        if E is None:
            out[nm] = (None, False, float("nan"), "builder raised")
            continue
        ok, w, pr = cell.admit(E, tol=1e-9)
        out[nm] = (E, ok, w, "ADMITTED" if ok else "REFUSED")
    return out


def active_pairs(cell, E, tol=1e-6):
    Gm = E @ E.T
    V = cell.LIM - Gm
    np.fill_diagonal(V, 1.0)
    return int(np.sum(V[np.triu_indices(cell.m, 1)] <= tol))
