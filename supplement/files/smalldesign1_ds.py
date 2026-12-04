#!/usr/bin/env python3
"""chain/smalldesign1_ds.py -- LANE SMALLDESIGN.  A HARNESS, NOT AN ENGINE.

Companion to smalldesign1_probe.py (imported READ-ONLY; same object, same
layer cake, same class parametrisations).  Adds three lower bounds on the
BIG-cap union that use the pair (and triple) sums differently:

  DS   Dawson-Sankoff (1967): P(N >= 1) >= 2 S1/(k+1) - 2 S2/(k(k+1)), k = 1 + floor(2 S2/S1),
       the optimal linear bound in (S1, S2); pointwise it is exact when N takes values in
       {0, k, k+1} -- for a tight CLUSTER N is mostly 0 or m and the bound is nearly exact.
       (Bonferroni-2 is its k = 1 case.)  Small union: Boole.
  G3   degree-3 lower bound  P(N >= 1) >= S1 - S2 + (3/m) S3, valid for N <= m:
       1 - N + C(N,2) - (3/m) C(N,3) = (N-1)(N-2)/2 * (1 - N/m) >= 0.  Small union: B3.
  B4m  S1 - S2 + S3 - S4 with S4 replaced by an UPPER bound, the smallest triple
       intersection (monotone: all four caps lie in any three).  Small union: B3.
       At m = 4 flat (N_big <= 3) it is exact; at m = 4 pointed its cost is what the fourth cap adds.
Everything float / Monte Carlo.  HELD as in the parent harness; every row prints its settings.
"""
import argparse
import math
import os
import sys
import time
import hashlib

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import smalldesign1_probe as P  # READ-ONLY


def content_hash():
    h = hashlib.sha256()
    for f in [__file__, P.__file__, P.RM.__file__]:
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def ds_bound(S1, S2):
    if S1 <= 0.0:
        return 0.0
    k = 1 + int(math.floor(2.0 * S2 / S1))
    return max(S1 - S2, 2.0 * S1 / (k + 1) - 2.0 * S2 / (k * (k + 1)))


def layer_cake2(A, r, d, nv, uniform_kernel=False, want=("DS", "G3", "B4m")):
    n, m = A.shape
    rr = np.full_like(r, 2.0) if uniform_kernel else r
    Amax = A.max(axis=1)
    p_pos = float((Amax > 0.0).mean())
    theta = 1.0 - p_pos
    v, w = P.gl_nodes(nv)
    acc = {k: 0.0 for k in want}
    from itertools import combinations
    for vi, wi in zip(v, w):
        s = math.sqrt(max(0.0, 1.0 - 1.0 / vi ** 2))
        Mb = A >= s
        Ms = A >= (rr / (2.0 * vi))[None, :]
        Nb = Mb.sum(axis=1)
        Ns = Ms.sum(axis=1)
        cb = P.comb_cols(Nb, 4)
        cs = P.comb_cols(Ns, 3)
        S = [float(c.mean()) for c in cb]
        Ss = [float(c.mean()) for c in cs]
        s1 = Ss[0]
        s3 = Ss[0] - Ss[1] + Ss[2]
        vals = {}
        if "DS" in want:
            vals["DS"] = ds_bound(S[0], S[1]) - s1
        if "G3" in want:
            vals["G3"] = S[0] - S[1] + (3.0 / m) * S[2] - s3
        if "B4m" in want:
            if m >= 4:
                Mbf = Mb.astype(np.float64)
                tri = {}
                for (i, j, k) in combinations(range(m), 3):
                    tri[(i, j, k)] = float((Mbf[:, i] * Mbf[:, j] * Mbf[:, k]).mean())
                # S4 = sum over quadruples of the 4-intersection; each <= the smallest of its four sub-triples
                s4_up = 0.0
                for q in combinations(range(m), 4):
                    s4_up += min(tri[t] for t in combinations(q, 3))
                vals["B4m"] = S[0] - S[1] + S[2] - s4_up - s3
            else:
                vals["B4m"] = S[0] - S[1] + S[2] - s3
        wt = wi * d * vi ** (d - 1)
        for k in want:
            acc[k] += wt * vals[k]
    out = {k: p_pos + acc[k] for k in want}
    out["theta"] = theta
    return out


def unpack(z, d, m, fam, lmin):
    """Adds family 'circ4' to the parent's: a 4-point CIRCUIT (positive basis of a 3-space,
    0 in the relative interior of its hull) plus m - 4 claimants with <eta, e4> >= 0."""
    if fam != "circ4":
        return P.unpack(z, d, m, fam, lmin)
    Y = np.zeros((m, d)); k = 0
    B = np.zeros((3, 3))
    for i in range(3):
        v = z[k:k + 3].copy(); k += 3
        B[i] = v / (np.linalg.norm(v) + 1e-300)
    lam = 1.0 / (1.0 + np.exp(-z[k:k + 3])); k += 3
    b4 = -(lam @ B); b4 /= (np.linalg.norm(b4) + 1e-300)
    Y[:3, :3] = B; Y[3, :3] = b4
    for i in range(4, m):
        v = z[k:k + d].copy(); k += d
        v[3] = abs(v[3])
        Y[i] = v / (np.linalg.norm(v) + 1e-300)
    r = lmin + (P.SQRT8 - lmin) / (1.0 + np.exp(-z[k:k + m]))
    return Y, r


def nparams(d, m, fam):
    if fam == "circ4":
        return 9 + 3 + d * (m - 4) + m
    return P.nparams(d, m, fam)


def score_of(val, theta, fam, T, form):
    """form: 'credit' = E_cond/T for pointed (E_full/T for flat); 'nocredit' = E_pos/T (theta dropped)."""
    if form == "nocredit":
        return val / T
    if fam == "pointed":
        return val / max(1.0 - theta, 1e-9) / T
    return (val + theta) / T


def objective(z, d, m, fam, lmin, U, T, which, cc, uk, nv, form="credit", thmax=None, pen=200.0):
    Y, r = unpack(z, d, m, fam, lmin)
    viol = P.packing_viol(Y, r, cc)
    A = U @ Y.T
    if which == "truth":
        val, theta = P.phi_direct(A, r, d, uniform_kernel=uk)
    else:
        out = layer_cake2(A, r, d, nv, uniform_kernel=uk, want=(which,))
        val, theta = out[which], out["theta"]
    score = score_of(val, theta, fam, T, form)
    if thmax is not None and theta > thmax:
        score += 100.0 * (theta - thmax)
    return score + pen * max(viol, 0.0) ** 2 * 100.0


def run_job(d, m, fam, obj, args):
    from scipy.optimize import minimize
    T = P.T_of(d)
    rng = np.random.default_rng(args.seed)
    U = P.usample(d, args.nopt, args.seed + 1000 * d)
    best = None
    starts = [rng.standard_normal(nparams(d, m, fam)) for _ in range(args.restarts)]
    if obj != "truth":
        # cross-seed: the truth minimiser is usually near the bound's own minimiser (and the local search is weak)
        tb = None
        for z0 in starts:
            res = minimize(objective, z0, args=(d, m, fam, args.lmin, U, T, "truth", bool(args.cc), bool(args.uk), args.nv, args.form, args.thmax),
                           method="Nelder-Mead", options={"maxiter": args.iters, "xatol": 1e-4, "fatol": 1e-6, "adaptive": True})
            if tb is None or res.fun < tb.fun:
                tb = res
        starts.append(tb.x)
    for z0 in starts:
        res = minimize(objective, z0, args=(d, m, fam, args.lmin, U, T, obj, bool(args.cc), bool(args.uk), args.nv, args.form, args.thmax),
                       method="Nelder-Mead", options={"maxiter": args.iters, "xatol": 1e-4, "fatol": 1e-6, "adaptive": True})
        if best is None or res.fun < best.fun:
            best = res
    Y, r = unpack(best.x, d, m, fam, args.lmin)
    viol = P.packing_viol(Y, r, bool(args.cc))
    U2 = P.usample(d, args.nfin, args.seed + 99991)
    A = U2 @ Y.T
    E_pos, theta = P.phi_direct(A, r, d, uniform_kernel=bool(args.uk))
    o1 = P.layer_cake(A, r, d, args.nv, uniform_kernel=bool(args.uk), want=("B2B1", "B4B3"))
    o2 = layer_cake2(A, r, d, args.nv, uniform_kernel=bool(args.uk))
    def form(x):
        return score_of(x, theta, fam, T, args.form)
    cols = [("direct", E_pos), ("B2B1", o1["B2B1"]), ("DS", o2["DS"]), ("G3", o2["G3"]), ("B4m", o2["B4m"]), ("B4B3", o1["B4B3"])]
    vals = " ".join(f"{k}={form(x):.4f}" for k, x in cols)
    return (f"{d:2d} {m:2d} {fam:8s} {obj:5s} | min {best.fun:8.4f} | {vals} theta={theta:.4f} viol={viol:+.1e} | "
            f"{P.fmt_config(Y, r)}")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cells", default="5:4,5:5,6:4,6:6,7:4,7:5,7:7,9:6,13:4")
    p.add_argument("--lmin", type=float, default=2.0)
    p.add_argument("--fams", default="pointed,anti,tri")
    p.add_argument("--objs", default="DS,G3,B4m")
    p.add_argument("--cc", type=int, default=0)
    p.add_argument("--uk", type=int, default=0)
    p.add_argument("--nopt", type=int, default=10000)
    p.add_argument("--nfin", type=int, default=200000)
    p.add_argument("--nv", type=int, default=32)
    p.add_argument("--restarts", type=int, default=3)
    p.add_argument("--iters", type=int, default=1200)
    p.add_argument("--seed", type=int, default=7)
    p.add_argument("--procs", type=int, default=12)
    p.add_argument("--tag", default="ds")
    p.add_argument("--form", default="credit", choices=["credit", "nocredit"])
    p.add_argument("--thmax", type=float, default=None, help="penalise configurations with theta above this (regime-B probe)")
    args = p.parse_args()
    cells = [tuple(int(x) for x in c.split(":")) for c in args.cells.split(",")]
    jobs = [(d, m, fam, obj) for (d, m) in cells for fam in args.fams.split(",") for obj in args.objs.split(",")]
    print(f"# smalldesign1_ds.py  CONTENT-HASH {content_hash()}  tag={args.tag}\n"
          f"# HELD: sqrt2 cap ON; form={args.form}; thmax={args.thmax}; lmin={args.lmin}; cc={args.cc}; uk={args.uk}; nopt={args.nopt}; nfin={args.nfin}; nv={args.nv}; "
          f"restarts={args.restarts}; iters={args.iters}; seed={args.seed}; Nelder-Mead adaptive; penalty as parent\n"
          f"# columns: d m fam obj | class-min of obj (/T, flat E_full/T, pointed E_cond/T) | at that minimiser at nfin, fresh seed: "
          f"direct B2B1 DS G3 B4m B4B3 (/T) theta viol | config", flush=True)
    from concurrent.futures import ProcessPoolExecutor
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        futs = [ex.submit(run_job, d, m, fam, obj, args) for (d, m, fam, obj) in jobs]
        for f in futs:
            print(f.result(), flush=True)
    print(f"# done in {time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
