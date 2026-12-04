#!/usr/bin/env python3
"""chain/smalldesign1_probe.py -- LANE SMALLDESIGN, agent smalldesign1.

A HARNESS, NOT AN ENGINE (registry shard chain/registry.d/small-design--smalldesign1.md).
Nothing here is certified.  Every number is a float or a Monte-Carlo estimate,
computed to price candidate instruments for the small-arity residue
m in [4, r(d)], d in [5, 13], of chain/gapfill18_GAPFILL.md sec 2.2 as folded by
smallcell1/smallcell2.

THE OBJECT.  For a cell with claimants y_j = r_j yhat_j, a_j = <u, yhat_j>,
A = max_j a_j, x = arccos A:
    K(u) = min( min_{j: a_j>0} r_j/(2 a_j), csc x, sqrt 2 )   on {A > 0},
    phi = K^d on {A > 0},  phi = 1 on {A <= 0}   (Remark N0's obtuse value).
E_pos := E[phi; A > 0], theta := P(A <= 0), E_full = E_pos + theta.
Flat obligation:    E_full >= T(d)          (theta = 0 there).
Pointed obligation: E_cond = E_pos/(1-theta) >= T(d)   (margin_true >= 0).

THE LAYER CAKE (smallcell2 sec 5.1's super-level set, per configuration).
{K > v} = {a_j < r_j/(2v) for all j} AND {some a_j > sqrt(1 - 1/v^2)}, so with
    N_big(u, v)   = #{j : a_j >= s(v)},        s(v) = sqrt(1 - 1/v^2)   (cap radius b(v) = arcsin(1/v)),
    N_small(u, v) = #{j : a_j >= r_j/(2v)},                                (cap radius a_j(v) = arccos(r_j/(2v)))
    E_pos = P(A > 0) + int_1^{sqrt2} d v^{d-1} [ P(N_big >= 1) - P(N_small >= 1) ] dv,
because N_small >= 1 implies N_big >= 1 (a_j(v) < b(v) for r_j >= 2, v <= sqrt 2).
A LOWER bound on E_pos needs a LOWER bound on the big-cap union and an UPPER
bound on the small-cap union.  Bonferroni: P(N >= 1) >= sum_{k<=2K} (-1)^{k+1} E C(N,k)
(even truncation, lower) and <= the odd truncation (upper).  Hunter (1976):
P(N_small >= 1) <= sum_j p_j - sum_{(i,j) in MST} p_ij for any spanning tree of
the pair-overlap graph.  This file evaluates, per configuration:
    EX     exact (the layer cake itself; must agree with the direct mean of phi -- a self-check),
    B2B1   pairs on big / Boole on small,
    B2H    pairs on big / Hunter tree on small,
    B2B3   pairs on big / triples on small,
    B4B3   quadruples on big / triples on small  (EXACT at m = 4 flat, where N_big <= 3),
    B4tB3  as B4B3 but with S4(v) on the big side replaced by its v -> 90deg limit
           P(all a_j > 0) (= theta by antipodal symmetry): the sound direction (S4 is subtracted),
    EXbB1  exact big / Boole small, B2EXs pairs big / exact small  (which side is loose).
and MINIMISES chosen objectives over the class by a float local search from
random starts (rule 20: the minima are facts about the configurations BUILT).

CLASS PREDICATES, parametrised (never filtered):
    flat-anti : eta_1 = e1, eta_2 = -e1, the rest with <eta, e2> >= 0 (a supporting
                hyperplane through the pair, WLOG e2 by rotation of e1-perp);
    flat-tri  : eta_1..3 in the e1e2 plane at angles 0, alpha, beta with every
                planar gap <= 180deg (0 in the planar hull), the rest with <eta, e3> >= 0;
    pointed   : every eta with <eta, e1> > 0 (exactly 0 not in conv).
Both flat families are SUPERSETS of the escaping-in-flat class (the closure
admits the buried boundary), which is the sound direction for a class minimum.
Norms r_j in [L_min, 2 sqrt 2] free; packing cos gamma_ij <= (r_i^2 + r_j^2 - 4)/(2 r_i r_j)
imposed by a quadratic penalty and REPORTED at every minimiser (max violation).
Relaxations priced (rule 13): 'cc' = class-constant separation cos <= 3/4 in place
of the per-pair limit; 'uk' = the uniform norm-2 kernel min(sec x, csc x) in
place of the per-claimant one (norms still constrain packing).

HELD (rule 19): the sqrt2 cap ON in every row; the u-sample per d (fixed seed,
common random numbers across a minimisation); the v-quadrature (Gauss-Legendre,
NV nodes on [1, sqrt2]); Nelder-Mead with the stated restarts; the penalty
weight; the two flat families (no base larger than a coplanar triple is
parametrised).  Every row prints these.
"""
import argparse
import hashlib
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import soakstock6_remsearch_v2 as RM  # READ-ONLY: pair_cos_limits

SQRT2 = math.sqrt(2.0)
SQRT8 = math.sqrt(8.0)


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports."""
    h = hashlib.sha256()
    for f in [__file__, RM.__file__]:
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def T_of(d):
    """T(d) = 2 kappa_{d-1} / kappa_d = 2 / K(d): 1.875 at d = 5, 2.1875 at d = 7 (smallcell1 sec 1.3)."""
    return 2.0 * math.gamma(d / 2.0 + 1.0) / (math.sqrt(math.pi) * math.gamma((d + 1) / 2.0))


def usample(d, n, seed):
    rng = np.random.default_rng(seed)
    U = rng.standard_normal((n, d))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    return U


# ---------------------------------------------------------------- the object
def phi_direct(A, r, d, uniform_kernel=False):
    """Returns (E_pos, theta) from the a_j matrix A (n x m) and norms r."""
    rr = np.full_like(r, 2.0) if uniform_kernel else r
    Amax = A.max(axis=1)
    pos = Amax > 0.0
    Ap = A[pos]
    with np.errstate(divide="ignore", invalid="ignore"):
        walls = np.where(Ap > 0.0, rr[None, :] / (2.0 * Ap), np.inf)
    wall = walls.min(axis=1)
    csc = 1.0 / np.sqrt(np.maximum(1.0 - Amax[pos] ** 2, 1e-300))
    K = np.minimum(np.minimum(wall, csc), SQRT2)
    E_pos = float(np.sum(K ** d)) / A.shape[0]
    theta = 1.0 - float(pos.mean())
    return E_pos, theta


def gl_nodes(nv):
    x, w = np.polynomial.legendre.leggauss(nv)
    v = 1.0 + (SQRT2 - 1.0) * (x + 1.0) / 2.0
    w = w * (SQRT2 - 1.0) / 2.0
    return v, w


def comb_cols(N, kmax):
    """C(N, k) for k = 1..kmax, N an integer array."""
    out = []
    c = N.astype(np.float64)
    out.append(c.copy())
    for k in range(2, kmax + 1):
        c = c * (N - (k - 1)) / k
        out.append(c.copy())
    return out


def mst_weight(P):
    """Maximum spanning tree weight of the complete graph with weights P (m x m)."""
    m = P.shape[0]
    edges = sorted(((P[i, j], i, j) for i in range(m) for j in range(i + 1, m)), reverse=True)
    parent = list(range(m))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    tot = 0.0
    for w, i, j in edges:
        ri, rj = find(i), find(j)
        if ri != rj:
            parent[ri] = rj
            tot += w
    return tot


def layer_cake(A, r, d, nv, uniform_kernel=False, want=("EX", "B2B1", "B2H", "B2B3", "B4B3", "B4tB3", "EXbB1", "B2EXs")):
    """All candidate bounds at one configuration.  Returns dict name -> E_pos-bound."""
    n, m = A.shape
    rr = np.full_like(r, 2.0) if uniform_kernel else r
    Amax = A.max(axis=1)
    p_pos = float((Amax > 0.0).mean())
    theta = 1.0 - p_pos
    v, w = gl_nodes(nv)
    acc = {k: 0.0 for k in want}
    for vi, wi in zip(v, w):
        s = math.sqrt(max(0.0, 1.0 - 1.0 / vi ** 2))
        Mb = A >= s
        Ms = A >= (rr / (2.0 * vi))[None, :]
        Nb = Mb.sum(axis=1)
        Ns = Ms.sum(axis=1)
        cb = comb_cols(Nb, 4)
        cs = comb_cols(Ns, 3)
        S = [float(c.mean()) for c in cb]      # S1..S4 big
        Ss = [float(c.mean()) for c in cs]     # S1..S3 small
        ex_b = float((Nb >= 1).mean())
        ex_s = float((Ns >= 1).mean())
        b2 = S[0] - S[1]
        b4 = S[0] - S[1] + S[2] - S[3]
        b4t = S[0] - S[1] + S[2] - theta      # S4(v) <= P(all a_j > 0) = theta  (subtracted -> sound)
        s1 = Ss[0]
        s3 = Ss[0] - Ss[1] + Ss[2]
        if "B2H" in want:
            Msf = Ms.astype(np.float64)
            P = (Msf.T @ Msf) / n
            hunter = s1 - mst_weight(P)
        wt = wi * d * vi ** (d - 1)
        vals = {
            "EX": ex_b - ex_s, "B2B1": b2 - s1, "B2H": b2 - hunter if "B2H" in want else 0.0,
            "B2B3": b2 - s3, "B4B3": b4 - s3, "B4tB3": b4t - s3, "EXbB1": ex_b - s1, "B2EXs": b2 - ex_s,
        }
        for k in want:
            acc[k] += wt * vals[k]
    out = {k: p_pos + acc[k] for k in want}
    out["theta"] = theta
    return out


# ------------------------------------------------------------ parametrisation
def unpack(z, d, m, fam, lmin):
    """z -> (Y (m x d unit rows), r (m))."""
    Y = np.zeros((m, d))
    k = 0
    if fam == "anti":
        Y[0, 0] = 1.0
        Y[1, 0] = -1.0
        free = list(range(2, m))
        for i in free:
            vec = z[k:k + d].copy(); k += d
            vec[1] = abs(vec[1])              # <eta, e2> >= 0 : supporting half-space
            Y[i] = vec / (np.linalg.norm(vec) + 1e-300)
    elif fam == "tri":
        # planar triple at 0, alpha, beta with every gap <= pi: alpha in [0, pi], beta in [pi, alpha + pi]
        alpha = math.pi / (1.0 + math.exp(-z[k])); k += 1
        beta = math.pi + alpha / (1.0 + math.exp(-z[k])); k += 1
        Y[0, 0] = 1.0
        Y[1, 0], Y[1, 1] = math.cos(alpha), math.sin(alpha)
        Y[2, 0], Y[2, 1] = math.cos(beta), math.sin(beta)
        for i in range(3, m):
            vec = z[k:k + d].copy(); k += d
            vec[2] = abs(vec[2])              # <eta, e3> >= 0
            Y[i] = vec / (np.linalg.norm(vec) + 1e-300)
    elif fam == "pointed":
        for i in range(m):
            vec = z[k:k + d].copy(); k += d
            vec[0] = abs(vec[0]) + 1e-3       # <eta, e1> > 0
            Y[i] = vec / (np.linalg.norm(vec) + 1e-300)
    else:
        raise ValueError(fam)
    r = lmin + (SQRT8 - lmin) / (1.0 + np.exp(-z[k:k + m]))
    return Y, r


def nparams(d, m, fam):
    if fam == "anti":
        return d * (m - 2) + m
    if fam == "tri":
        return 2 + d * (m - 3) + m
    return d * m + m


def packing_viol(Y, r, cc):
    G = Y @ Y.T
    if cc:
        C = np.full_like(G, 0.75)
    else:
        C = RM.pair_cos_limits(r, margin=0.0)
    np.fill_diagonal(G, -9.0)
    np.fill_diagonal(C, 9.0)
    return float(np.max(G - C))


def objective(z, d, m, fam, lmin, U, T, which, cc, uk, nv, pen=200.0):
    Y, r = unpack(z, d, m, fam, lmin)
    viol = packing_viol(Y, r, cc)
    A = U @ Y.T
    if which == "truth":
        E_pos, theta = phi_direct(A, r, d, uniform_kernel=uk)
        val = E_pos
    else:
        out = layer_cake(A, r, d, nv, uniform_kernel=uk, want=(which,))
        val, theta = out[which], out["theta"]
    if fam == "pointed":
        score = val / max(1.0 - theta, 1e-9) / T       # E_cond / T
    else:
        score = (val + theta) / T                        # E_full / T (theta = 0 for a flat cell)
    return score + pen * max(viol, 0.0) ** 2 * 100.0


def minimise(d, m, fam, lmin, which, cc, uk, nopt, nv, restarts, seed, iters):
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed)
    U = usample(d, nopt, seed + 1000 * d)
    T = T_of(d)
    best = None
    for rs in range(restarts):
        z0 = rng.standard_normal(nparams(d, m, fam))
        res = minimize(objective, z0, args=(d, m, fam, lmin, U, T, which, cc, uk, nv),
                       method="Nelder-Mead", options={"maxiter": iters, "xatol": 1e-4, "fatol": 1e-6, "adaptive": True})
        if best is None or res.fun < best.fun:
            best = res
    return best


def evaluate(Y, r, d, nfin, seed, nv, uk):
    U = usample(d, nfin, seed)
    A = U @ Y.T
    E_pos, theta = phi_direct(A, r, d, uniform_kernel=uk)
    out = layer_cake(A, r, d, nv, uniform_kernel=uk)
    out["direct"] = E_pos
    # standard error of the direct mean
    Amax = A.max(axis=1)
    pos = Amax > 0
    return out, theta


def fmt_config(Y, r):
    G = np.clip(Y @ Y.T, -1, 1)
    m = len(r)
    angs = sorted(math.degrees(math.acos(G[i, j])) for i in range(m) for j in range(i + 1, m))
    return "norms=[" + ",".join(f"{x:.3f}" for x in r) + "] angles=[" + ",".join(f"{a:.1f}" for a in angs) + "]"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cells", default="5:4,5:5,6:4,6:5,6:6,7:4,7:5,7:6,7:7,8:4,8:5,8:6,9:4,9:5,9:6,10:4,10:5,11:4,12:4,13:4")
    p.add_argument("--lmin", type=float, default=2.0)
    p.add_argument("--fams", default="anti,tri,pointed")
    p.add_argument("--objs", default="truth,B2B1,B2H,B4B3")
    p.add_argument("--cc", type=int, default=0, help="class-constant separation 3/4 instead of per-pair limit")
    p.add_argument("--uk", type=int, default=0, help="uniform norm-2 kernel instead of per-claimant")
    p.add_argument("--nopt", type=int, default=30000)
    p.add_argument("--nfin", type=int, default=300000)
    p.add_argument("--nv", type=int, default=48)
    p.add_argument("--restarts", type=int, default=6)
    p.add_argument("--iters", type=int, default=3000)
    p.add_argument("--seed", type=int, default=7)
    p.add_argument("--procs", type=int, default=12)
    p.add_argument("--tag", default="main")
    args = p.parse_args()
    cells = [tuple(int(x) for x in c.split(":")) for c in args.cells.split(",")]
    fams = args.fams.split(",")
    objs = args.objs.split(",")
    jobs = [(d, m, fam, obj) for (d, m) in cells for fam in fams for obj in objs]
    hdr = (f"# smalldesign1_probe.py  CONTENT-HASH {content_hash()}  tag={args.tag}\n"
           f"# HELD: sqrt2 cap ON; lmin={args.lmin}; cc={args.cc}; uk={args.uk}; nopt={args.nopt}; nfin={args.nfin}; "
           f"nv={args.nv} (Gauss-Legendre on v in [1,sqrt2]); restarts={args.restarts}; iters={args.iters}; seed={args.seed}; "
           f"Nelder-Mead adaptive; penalty 200*100*viol^2; families {fams}; objectives {objs}\n"
           f"# columns: d m fam obj | class-min of obj (in units of T, flat: E_full/T, pointed: E_cond/T) | at that minimiser, "
           f"re-evaluated at nfin with a fresh seed: direct EX B2B1 B2H B2B3 B4B3 B4tB3 EXbB1 B2EXs (all /T, same obligation form) theta viol | config\n")
    print(hdr, flush=True)
    from concurrent.futures import ProcessPoolExecutor
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        futs = {ex.submit(run_job, d, m, fam, obj, args): (d, m, fam, obj) for (d, m, fam, obj) in jobs}
        for f in futs:
            print(f.result(), flush=True)
    print(f"# done in {time.time() - t0:.0f}s", flush=True)


def run_job(d, m, fam, obj, args):
    # nice is inherited from the launcher (rule 18: launch with `nice -n 10`); not re-niced here,
    # because a second os.nice(10) inside an already-niced parent lands the workers at 19.
    T = T_of(d)
    best = minimise(d, m, fam, args.lmin, obj, bool(args.cc), bool(args.uk), args.nopt, args.nv,
                    args.restarts, args.seed, args.iters)
    Y, r = unpack(best.x, d, m, fam, args.lmin)
    viol = packing_viol(Y, r, bool(args.cc))
    out, theta = evaluate(Y, r, d, args.nfin, args.seed + 99991, args.nv, bool(args.uk))
    if fam == "pointed":
        def form(x):
            return x / max(1.0 - theta, 1e-9) / T
    else:
        def form(x):
            return (x + theta) / T
    keys = ["direct", "EX", "B2B1", "B2H", "B2B3", "B4B3", "B4tB3", "EXbB1", "B2EXs"]
    vals = " ".join(f"{form(out[k]):8.4f}" for k in keys)
    return (f"{d:2d} {m:2d} {fam:8s} {obj:6s} | min {best.fun:8.4f} | {vals} theta={theta:.4f} viol={viol:+.1e} | "
            f"{fmt_config(Y, r)}")


if __name__ == "__main__":
    main()
