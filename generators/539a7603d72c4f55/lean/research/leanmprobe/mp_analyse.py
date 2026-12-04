#!/usr/bin/env python3
"""mp_analyse.py -- lane leanmprobe: float values of M(Z_k, 2) by the Voronoi-slice representation, a direct
Monte Carlo ruler in S^{d-1}, and the node count N(eps) of the monotone first-order bracket in t.

STATUS: LIVE -- research tool of lane leanmprobe (2026-10-11); FLOAT, not certified.

usage: python3 -u mp_analyse.py value D K          float M(Z_K) at d = D (Voronoi slice, adaptive quad)
       python3 -u mp_analyse.py mc D K NSAMP SEED   direct MC in S^{D-1}, no reduction (kind-different ruler)
       python3 -u mp_analyse.py nodes D K           bracket width vs N (k = 4: 1-D; k = 5: nested 2-D)
Every record line 1 carries the sha256[:16] of this file + mp_float.py (rule 15).
"""
import sys, os, math, hashlib, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mp_float as F


def code_hash():
    h = hashlib.sha256()
    for f in ("mp_analyse.py", "mp_float.py"):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def wgt(d, k, t, K):
    return F.phit(d, k, t, K) * F.dens_t(k, t)


def tmax_cell(bs):
    # all caps empty once mu b_j >= 1 for every j: t >= cos(gamma/2) = 1/sqrt(1 + b^2) for the smallest b
    return max(1 / math.sqrt(1 + b * b) for b in bs)


def S_of(k, ns, bs, t):
    return F.S_k4(ns, bs, t) if k == 4 else F.S_k5(ns, bs, t)


def value(d, k, G=None):
    from scipy import integrate
    K = F.kappa_ratio(d)
    G = F.zk_gram(k) if G is None else G
    tot = 0.0
    for i in range(k):
        ns, bs = F.cell_data(G, i)
        tm = tmax_cell(bs)
        pts = [1 / math.sqrt(1 + b * b) for b in bs] + [1 / math.sqrt(2)]
        pts = sorted(p for p in pts if 0 < p < tm)
        v1, e1 = integrate.quad(lambda t: wgt(d, k, t, K) * S_of(k, ns, bs, t), 0, tm, points=pts or None,
                                limit=200, epsabs=1e-10, epsrel=1e-9)
        v2, e2 = integrate.quad(lambda t: wgt(d, k, t, K), tm, 1, limit=200, epsabs=1e-12)
        tot += v1 + v2
    return tot


def single_point_check(d, k):
    """sum of the weights = M(single point) = 0 (exact identity; ruler on PhiT and the density)."""
    from scipy import integrate
    K = F.kappa_ratio(d)
    v, e = integrate.quad(lambda t: wgt(d, k, t, K), 0, 1, points=[1 / math.sqrt(2)], limit=400, epsabs=1e-13)
    return v


def mc(d, k, nsamp, seed, chunk=2_000_000):
    K = F.kappa_ratio(d)
    G = F.zk_gram(k)
    E = F.frame_from_gram(G)  # k x k
    Ed = np.zeros((k, d)); Ed[:, :k] = E
    rng = np.random.default_rng(seed)
    s1 = 0.0; s2 = 0.0; n = 0
    while n < nsamp:
        m = min(chunk, nsamp - n)
        u = rng.standard_normal((m, d))
        u /= np.linalg.norm(u, axis=1)[:, None]
        s = (u @ Ed.T).max(axis=1)
        val = np.zeros(m)
        pos = s > 0
        sp = s[pos]
        sec = sp ** (-d)
        csc = (1 - sp * sp) ** (-d / 2)
        val[pos] = K * np.minimum(sec, csc) - 2.0
        s1 += val.sum(); s2 += (val * val).sum(); n += m
    mean = s1 / n
    se = math.sqrt(max(0.0, s2 / n - mean * mean) / n)
    return mean, se


def bracket_1d(d, k, ns, bs, tgrid, Svals, K, wcache):
    """first-order monotone bracket of int_0^tm wgt S dt on the node grid; returns (lo, hi)."""
    lo = 0.0; hi = 0.0
    for a in range(len(tgrid) - 1):
        wp, wm = wcache(tgrid[a], tgrid[a + 1])  # positive and negative parts of int wgt over the cell
        lo += wp * Svals[a] + wm * Svals[a + 1]
        hi += wp * Svals[a + 1] + wm * Svals[a]
    return lo, hi


def make_wcache(d, k, K):
    from scipy import integrate
    # tabulate wgt on a fine grid once; the cell integrals by the composite rule on the fine grid
    # (FLOAT: used only to size N; the shipped weights are computed by mpmath in mp_ship.py)
    tf = np.linspace(0, 1, 200001)
    tf[-1] = 1 - 1e-12
    wf = np.array([wgt(d, k, t, K) for t in tf[::50]])
    tfc = tf[::50]
    from scipy.interpolate import PchipInterpolator
    P = PchipInterpolator(tfc, wf)
    PI = P.antiderivative()
    # positive part: split at the sign changes of wgt
    sc = [tfc[j] for j in range(len(wf) - 1) if wf[j] * wf[j + 1] < 0]

    def wc(t0, t1):
        cuts = [t0] + [s for s in sc if t0 < s < t1] + [t1]
        wp = 0.0; wm = 0.0
        for u0, u1 in zip(cuts[:-1], cuts[1:]):
            v = PI(u1) - PI(u0)
            if v >= 0:
                wp += v
            else:
                wm += v
        return wp, wm
    return wc, P


def nodes_k4(d, out):
    K = F.kappa_ratio(d)
    G = F.zk_gram(4)
    wc, P = make_wcache(d, 4, K)
    ns, bs = F.cell_data(G, 0)
    tm = tmax_cell(bs)
    # fine profile of S on [0, tm]
    tf = np.linspace(0, tm, 4001)
    Sf = np.array([F.S_k4(ns, bs, t) for t in tf])
    dS = np.diff(Sf)
    wabs = np.abs(P(0.5 * (tf[1:] + tf[:-1])))
    dens = np.sqrt(np.maximum(wabs * dS / np.diff(tf), 0)) + 1e-12
    cum = np.concatenate([[0], np.cumsum(dens * np.diff(tf))]); cum /= cum[-1]
    out.write(f"# k=4 d={d}: one Voronoi cell of Z4 (all four identical by symmetry; a general F needs all four)\n")
    from scipy import integrate
    pts = sorted(p for p in [1 / math.sqrt(1 + b * b) for b in bs] + [1 / math.sqrt(2)] if 0 < p < tm)
    true1, _ = integrate.quad(lambda t: wgt(d, 4, t, K) * F.S_k4(ns, bs, t), 0, tm, points=pts, limit=200,
                              epsabs=1e-11, epsrel=1e-10)
    out.write(f"# t-range where S varies: [0, {tm:.6f}]; S(0) = {Sf[0]:.6f}; int_0^tm wgt S (quad) = {true1:.9f}\n")
    out.write("# N nodes/cell | grid | width one cell | WIDTH x4 cells | LOSS of the lower end x4 (true - lo) | "
              "lo,hi one cell\n")
    for N in (8, 16, 32, 64, 128, 256, 512, 1024):
        for kind in ("uniform", "adapted"):
            if kind == "uniform":
                tg = np.linspace(0, tm, N + 1)
            else:
                tg = np.interp(np.linspace(0, 1, N + 1), cum, tf)
            Sv = np.array([F.S_k4(ns, bs, t) for t in tg])
            lo, hi = bracket_1d(d, 4, ns, bs, tg, Sv, K, wc)
            out.write(f"{N} | {kind} | {hi - lo:.3e} | {4 * (hi - lo):.3e} | {4 * (true1 - lo):.3e} | "
                      f"{lo:.6f} {hi:.6f}\n")
            out.flush()


def inner_k5(ns, bs, t, Ntau, adapted=True):
    """bracket [lo, hi] of S_i(t) for k = 5 by tau-cells along n_0 with extreme slice-cap thresholds; returns
    (lo, hi, number of S^2 evaluations)."""
    if t >= 1:
        return 1.0, 1.0, 0
    mu = t / math.sqrt(1 - t * t) if t > 0 else 0.0
    c = mu * bs
    if np.all(c >= 1):
        return 1.0, 1.0, 0
    n0 = ns[0]; rest = ns[1:]
    g = rest @ n0; s = np.sqrt(1 - g * g)
    m = (rest - np.outer(g, n0)) / s[:, None]
    k1 = ns.shape[1]
    U, S_, Vt = np.linalg.svd(np.eye(k1) - np.outer(n0, n0))
    m3 = m @ U[:, :k1 - 1]
    m3 = m3 / np.linalg.norm(m3, axis=1)[:, None]
    tmx = min(1.0, c[0])
    th0, th1 = 0.0, math.acos(-tmx)  # tau = -cos(theta)

    def cl(tau):
        r = math.sqrt(max(1e-300, 1 - tau * tau))
        return np.clip((c[1:] - tau * g) / (r * s), -2.0, 2.0)

    if adapted:
        thf = np.linspace(th0, th1, 801)
        tf = -np.cos(thf)
        Af = np.array([F.s2_region(m3, cl(min(max(x, -1 + 1e-12), 1 - 1e-12)), F._xc) for x in tf])
        om = np.sqrt(np.maximum(0, 1 - tf * tf)) * np.sin(thf)  # d omega / d theta up to a constant
        dens = np.sqrt(np.abs(np.diff(Af)) * 0.5 * (om[1:] + om[:-1])) + 1e-9 / len(thf)
        cum = np.concatenate([[0], np.cumsum(dens)]); cum /= cum[-1]
        thg = np.interp(np.linspace(0, 1, Ntau + 1), cum, thf)
    else:
        thg = np.linspace(th0, th1, Ntau + 1)
    tg = -np.cos(thg)
    W = lambda x: (x * math.sqrt(max(0.0, 1 - x * x)) + math.asin(max(-1.0, min(1.0, x)))) / math.pi
    lo = 0.0; hi = 0.0; nev = 0
    for b in range(Ntau):
        x0, x1 = tg[b], tg[b + 1]
        om = W(x1) - W(x0)
        x0c = max(x0, -1 + 1e-12); x1c = min(x1, 1 - 1e-12)
        e0, e1 = cl(x0c), cl(x1c)
        cmin = np.minimum(e0, e1); cmax = np.maximum(e0, e1)
        for l in range(3):
            if c[1 + l] != 0:
                ts = g[l] / c[1 + l]
                if x0 < ts < x1:
                    v = cl(ts)[l]
                    cmin[l] = min(cmin[l], v); cmax[l] = max(cmax[l], v)
        lo += om * F.s2_region(m3, cmin, F._xc)
        hi += om * F.s2_region(m3, cmax, F._xc)
        nev += 2
    return lo, hi, nev


def nodes_k5(d, out, true_total=None):
    K = F.kappa_ratio(d)
    G = F.zk_gram(5)
    wc, P = make_wcache(d, 5, K)
    ns, bs = F.cell_data(G, 0)
    tm = tmax_cell(bs)
    from scipy import integrate
    tail, _ = integrate.quad(lambda t: wgt(d, 5, t, K), tm, 1, limit=200, epsabs=1e-12)
    true1 = None if true_total is None else true_total / 5 - tail
    out.write(f"# k=5 d={d}: one Voronoi cell of Z5 (all five identical by symmetry; a general F needs all five)\n")
    out.write(f"# t-range where S varies: [0, {tm:.6f}]; tail int_tm^1 wgt = {tail:.9f}; one-cell true (from value "
              f"run) = {true1}\n")
    out.write("# N_t | N_tau | S2 evals per cell | x5 cells | WIDTH x5 | LOSS of lo x5 | lo hi one cell\n")
    # outer t grid adapted to the k = 5 profile, from a coarse float profile
    tf = np.linspace(0, tm, 201)
    Sf = np.array([0.5 * sum(inner_k5(ns, bs, t, 64)[:2]) for t in tf])
    wabs = np.abs(P(0.5 * (tf[1:] + tf[:-1])))
    dens = np.sqrt(np.maximum(wabs * np.maximum(np.diff(Sf), 0) / np.diff(tf), 0)) + 1e-12
    cum = np.concatenate([[0], np.cumsum(dens * np.diff(tf))]); cum /= cum[-1]
    for Nt, Ntau in ((8, 8), (16, 8), (16, 16), (32, 16), (32, 32), (64, 32), (64, 64), (128, 64), (128, 128)):
        tg = np.interp(np.linspace(0, 1, Nt + 1), cum, tf)
        Slo = []; Shi = []; nev = 0
        for t in tg:
            a, b, n = inner_k5(ns, bs, t, Ntau)
            Slo.append(a); Shi.append(b); nev += n
        lo = 0.0; hi = 0.0
        for a in range(Nt):
            wp, wm = wc(tg[a], tg[a + 1])
            lo += wp * Slo[a] + wm * Shi[a + 1]
            hi += wp * Shi[a + 1] + wm * Slo[a]
        loss = "" if true1 is None else f"{5 * (true1 - lo):.3e}"
        out.write(f"{Nt} | {Ntau} | {nev} | {5 * nev} | {5 * (hi - lo):.3e} | {loss} | {lo:.6f} {hi:.6f}\n")
        out.flush()


if __name__ == "__main__":
    cmd = sys.argv[1]
    hsh = code_hash()
    if cmd == "value":
        d, k = int(sys.argv[2]), int(sys.argv[3])
        t0 = time.time()
        print(f"# mp_analyse.py value  code-hash {hsh}  d={d} k={k}")
        print(f"single-point identity sum(wgt) = {single_point_check(d, k):.3e}  (exact 0)")
        v = value(d, k)
        print(f"M(Z{k}, 2) at d={d}: {v:.10f}   (T units: {v / 2:.10f})")
        print(f"# TERMINAL RECORD: done", file=sys.stdout)
        print(f"wall {time.time() - t0:.1f}s", file=sys.stderr)
    elif cmd == "mc":
        d, k, ns_, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
        print(f"# mp_analyse.py mc  code-hash {hsh}  d={d} k={k} nsamp={ns_} seed={seed}")
        m, se = mc(d, k, ns_, seed)
        print(f"MC M(Z{k}, 2) at d={d}: {m:.6f} +- {se:.6f}")
        print("# TERMINAL RECORD: done")
    elif cmd == "nodes":
        d, k = int(sys.argv[2]), int(sys.argv[3])
        sys.stdout.write(f"# mp_analyse.py nodes  code-hash {hsh}  d={d} k={k}\n")
        if k == 4:
            nodes_k4(d, sys.stdout)
        else:
            nodes_k5(d, sys.stdout, float(sys.argv[4]) if len(sys.argv) > 4 else None)
        print("# TERMINAL RECORD: done")
