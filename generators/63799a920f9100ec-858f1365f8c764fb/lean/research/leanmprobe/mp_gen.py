#!/usr/bin/env python3
"""mp_gen.py -- lane leanmprobe: emit the Lean cost probe for ONE point value of M(Z4, 2) at d = 5, 6, 7
(k = 4: one S^3 node set shared by the three d, three weighted sums).

STATUS: LIVE -- research generator of lane leanmprobe (2026-10-11).

usage: python3 -u mp_gen.py k4 N OUTSTEM        -> OUTSTEM.lean (node + sum + ruler + plant theorems),
                                                    OUTSTEM_base.lean (same header and data, no theorems),
                                                    OUTSTEM.json (grid, weights, claims, targets, rulers)
What is SHIPPED (not certified in the kernel here; owed ONCE per d, amortised over every box):
  the universal cell weights W+/W- of wgt_d(t) = PhiT_d(t) (2/pi) sqrt(1-t^2) on the mu-grid (scipy nested
  quadrature, 1e-13 tolerances, widened outward by WMARG).  The single-point identity sum W = 0 is checked in
  the kernel (a ruler on the shipped weights, not a certificate of them).
What the kernel computes per node: regionS = 1 - union3 (Cert/Union3.lean) at c_j = mu * b_j, b and the
normals' Gram computed from the code's Gram in the kernel (cellData).
Claims per node: the float latitude-integration value (mp_float.s2_region, a different KIND from Gauss-Bonnet)
+- CLAIM_EPS, so every node theorem is also a kind-different ruler at that node.
"""
import sys, os, math, json, hashlib
import numpy as np
from scipy import integrate, optimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mp_float as F

P = 48
SL = 24
T = 1 << P
CLAIM_EPS = 1e-6       # half-width of the shipped node enclosure (Lean's union3 enclosures are ~2e-7 wide)
WMARG = 1e-11          # outward widening of each shipped weight
MU_RES = 1 << 30       # grid nodes are dyadic multiples of 2^-30


def code_hash():
    h = hashlib.sha256()
    for f in ("mp_gen.py", "mp_float.py", "MProbeDefs.lean.in"):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def wgt(d, k, t, K):
    return F.phit(d, k, t, K) * F.dens_t(k, t)


def sign_changes(d, k, K):
    ts = np.linspace(1e-9, 1 - 1e-9, 4001)
    v = np.array([F.phit(d, k, t, K) for t in ts])
    roots = []
    for j in range(len(ts) - 1):
        if v[j] == 0:
            roots.append(ts[j])
        elif v[j] * v[j + 1] < 0:
            roots.append(optimize.brentq(lambda t: F.phit(d, k, t, K), ts[j], ts[j + 1], xtol=1e-15))
    return roots


def cell_weights(d, k, K, t0, t1, roots):
    cuts = [t0] + [r for r in roots if t0 < r < t1] + [t1]
    wp = 0.0; wm = 0.0
    for u0, u1 in zip(cuts[:-1], cuts[1:]):
        pts = [x for x in (1 / math.sqrt(2),) if u0 < x < u1]
        v, e = integrate.quad(lambda t: wgt(d, k, t, K), u0, u1, points=pts or None, limit=400,
                              epsabs=1e-14, epsrel=1e-13)
        if v >= 0:
            wp += v
        else:
            wm += v
    return wp, wm


def mulp_lo(a, b):
    return (a * b) // T  # floor, a, b ints at scale P


def mulp_hi(a, b):
    return -((-(a * b)) // T)


def floor_s(x):
    return math.floor(x * T)


def ceil_s(x):
    return math.ceil(x * T)


def lean_cellsum(S, Wp, Wm):
    """exact integer mimic of MProbe.cellSum."""
    n = len(Wp)
    lo = 0; hi = 0
    for a in range(n):
        sa = S[a] if a < len(S) else (0, T)
        sb = S[a + 1] if a + 1 < len(S) else (T, T)
        wp, wm = Wp[a], Wm[a]
        lo += mulp_lo(wp[0], sa[0]) + min(wm[0] * sb[1], wm[0] * sb[1]) // T
        hi += mulp_hi(wp[1], sb[1]) + -((-(wm[1] * sa[0])) // T)
    return lo, hi


def gen_k4(N, stem):
    k = 4
    G = F.zk_gram(4)
    hsh = code_hash()
    cells = [F.cell_data(G, i) for i in range(4)]
    ns, bs = cells[0]
    tm = max(1 / math.sqrt(1 + b * b) for b in bs)
    mu_end = 1 / min(bs)  # all caps empty for mu >= 1 / b_min
    # adapted t-grid: density sqrt(|w| S') summed over the three d (one shared node set)
    tf = np.linspace(0, tm, 4001)
    Sf = np.array([F.S_k4(ns, bs, t) for t in tf])
    Ks = {d: F.kappa_ratio(d) for d in (5, 6, 7)}
    wsum = np.zeros(len(tf) - 1)
    tmid = 0.5 * (tf[1:] + tf[:-1])
    for d in (5, 6, 7):
        wsum += np.array([abs(wgt(d, k, t, Ks[d])) for t in tmid])
    dens = np.sqrt(np.maximum(wsum * np.diff(Sf) / np.diff(tf), 0)) + 1e-12
    cum = np.concatenate([[0], np.cumsum(dens * np.diff(tf))]); cum /= cum[-1]
    tg = np.interp(np.linspace(0, 1, N + 1), cum, tf)[:-1]  # N nodes below tm; the last node is mu_end
    mus = [round(t / math.sqrt(1 - t * t) * MU_RES) for t in tg]
    mus = sorted(set(mus))
    mus.append(math.ceil(mu_end * MU_RES) + 1)  # all caps certified empty here
    shift = P - 30
    mu_int = [m << shift for m in mus]           # exact at scale P
    mu_f = [m / MU_RES for m in mus]
    t_f = [m / math.sqrt(1 + m * m) for m in mu_f]
    nn = len(mu_int)
    # claims (float latitude integration, kind-different from Gauss-Bonnet)
    claims = []
    for i in range(4):
        nsi, bsi = cells[i]
        cl = []
        for a in range(nn):
            c = mu_f[a] * bsi
            if np.all(c >= 1):
                cl.append((T, T))
            else:
                s = F.s2_region(nsi, c, F._xc)
                cl.append((max(0, floor_s(s - CLAIM_EPS)), min(T, ceil_s(s + CLAIM_EPS))))
        claims.append(cl)
    # weights per d on the cells [t_a, t_{a+1}] and the tail [t_N, 1]
    out = {"code_hash": hsh, "N_nodes": nn, "mu": mu_f, "t": t_f, "CLAIM_EPS": CLAIM_EPS, "WMARG": WMARG,
           "P": P, "SL": SL, "d": {}}
    wlists = {}
    for d in (5, 6, 7):
        K = Ks[d]
        roots = sign_changes(d, k, K)
        Wp = []; Wm = []
        bounds = t_f + [1.0]
        for a in range(nn):
            wp, wm = cell_weights(d, k, K, bounds[a], bounds[a + 1], roots)
            Wp.append((max(0, floor_s(wp - WMARG)), ceil_s(wp + WMARG) if wp > 0 else ceil_s(WMARG)))
            Wm.append((floor_s(wm - WMARG) if wm < 0 else floor_s(-WMARG), min(0, ceil_s(wm + WMARG))))
        # the [0, t_0] cell is empty: t_0 = 0 (mu_0 = 0)
        assert mus[0] == 0
        lo = 0; hi = 0
        for i in range(4):
            l, h = lean_cellsum(claims[i], Wp, Wm)
            lo += l; hi += h
        wtot = sum(w[0] + v[0] for w, v in zip(Wp, Wm)) / T, sum(w[1] + v[1] for w, v in zip(Wp, Wm)) / T
        out["d"][d] = {"roots": roots, "lower": lo / T, "upper": hi / T, "tlo": lo - 1000, "thi": hi + 1000,
                       "sumW_lo_hi": wtot}
        wlists[d] = (Wp, Wm)
    # emit
    hdr = open(os.path.join(HERE, "MProbeDefs.lean.in")).read()
    gz = round(0.75 * T)
    data = [f"\n/-! ## Data (generated by mp_gen.py, code-hash {hsh}; k = 4, Z4 at cos 3/4, {nn} nodes) -/\n",
            f"def gz : DI := ⟨{gz}, {gz}⟩", f"def oneD : DI := ⟨{T}, {T}⟩",
            "def GZ : List DI := [oneD, gz, gz, gz, gz, oneD, gz, gz, gz, gz, oneD, gz, gz, gz, gz, oneD]",
            "int_pair_list_def mus := \"" + " ".join(f"{m} {m}" for m in mu_int) + "\""]
    for i in range(4):
        data.append(f"int_pair_list_def claims{i} := \"" + " ".join(f"{a} {b}" for a, b in claims[i]) + "\"")
    # plant claims: node a* shifted by +20 CLAIM_EPS (excludes the true value)
    astar = nn // 2
    pl = list(claims[0]); sh = ceil_s(20 * CLAIM_EPS)
    pl[astar] = (pl[astar][0] + sh, pl[astar][1] + sh)
    data.append("int_pair_list_def claimsPlant := \"" + " ".join(f"{a} {b}" for a, b in pl) + "\"")
    for d in (5, 6, 7):
        Wp, Wm = wlists[d]
        data.append(f"int_pair_list_def Wp{d} := \"" + " ".join(f"{a} {b}" for a, b in Wp) + "\"")
        data.append(f"int_pair_list_def Wm{d} := \"" + " ".join(f"{a} {b}" for a, b in Wm) + "\"")
    base = hdr + "\n".join(data) + "\n"
    thm = ["\n/-! ## Node theorems: one `regionS` per (cell, node) -/\n"]
    for i in range(4):
        for a in range(nn):
            thm.append(f"theorem node_{i}_{a} : nodeChkIdx {P} {SL} GZ {i} {a} mus claims{i} = true := "
                       f"by decide +kernel")
    thm.append("\n/-! ## Sum theorems (one per d, on the shipped node values) -/\n")
    for d in (5, 6, 7):
        o = out["d"][d]
        thm.append(f"theorem sum_d{d} : sumChk {P} [claims0, claims1, claims2, claims3] Wp{d} Wm{d} "
                   f"({o['tlo']}) ({o['thi']}) = true := by decide +kernel")
    thm.append("\n/-! ## Rulers and plants -/\n")
    for d in (5, 6, 7):
        thm.append(f"-- single-point identity: the shipped weights sum to an interval containing 0 (d = {d})")
        thm.append(f"theorem wsum0_d{d} : (ile ((Wp{d}.map (·.1)).sum + (Wm{d}.map (·.1)).sum) 0 && "
                   f"ile 0 ((Wp{d}.map (·.2)).sum + (Wm{d}.map (·.2)).sum)) = true := by decide +kernel")
    mc = {5: 0.175735, 6: 0.253145, 7: 0.323966}
    for d in (5, 6, 7):
        bad = math.ceil((mc[d] + 0.01) * T)
        thm.append(f"-- PLANT: lower bound MC + 0.01 = {(mc[d] + 0.01):.6f} (false) must be REFUSED (d = {d})")
        thm.append(f"theorem plant_d{d} : sumChk {P} [claims0, claims1, claims2, claims3] Wp{d} Wm{d} "
                   f"({bad}) ({out['d'][d]['thi']}) = false := by decide +kernel")
    thm.append(f"-- PLANT: node {astar} of cell 0 with a claim shifted by 20*CLAIM_EPS must be REFUSED")
    thm.append(f"theorem plant_node : nodeChkIdx {P} {SL} GZ 0 {astar} mus claimsPlant = false := by decide +kernel")
    thm.append("\nend Sausage.Cert.MProbe\n")
    open(stem + ".lean", "w").write(base + "\n".join(thm))
    open(stem + "_base.lean", "w").write(base + "\nend Sausage.Cert.MProbe\n")
    out["plant_node"] = astar
    json.dump(out, open(stem + ".json", "w"), indent=1)
    print(f"# mp_gen.py k4 N={N} code-hash {hsh}: {nn} nodes x 4 cells")
    for d in (5, 6, 7):
        o = out["d"][d]
        print(f"d={d}: shipped-value bracket [{o['lower']:.6f}, {o['upper']:.6f}]  sumW in "
              f"[{o['sumW_lo_hi'][0]:.3e}, {o['sumW_lo_hi'][1]:.3e}]  sign changes of PhiT at t = "
              f"{', '.join(f'{r:.6f}' for r in o['roots'])}")


CLAIM5_EPS = 1e-5


def _thr(c, g, s, tau):
    if tau <= -1 or tau >= 1:
        num = c - tau * g
        return 2.0 if num > 0 else -2.0
    v = (c - tau * g) / (math.sqrt(1 - tau * tau) * s)
    return max(-2.0, min(2.0, v))


def _Fw(tau):
    if tau <= -1:
        return -1.0
    if tau >= 1:
        return 0.0
    return (tau * math.sqrt(1 - tau * tau) - math.acos(tau)) / math.pi


def inner5_float(m3, gl, sl, c, taus):
    """float mirror of MProbe.node5Chk's bracket (same tau nodes, same extremes, same sliver)."""
    lo = 0.0; hi = 0.0
    for t0, t1 in zip(taus[:-1], taus[1:]):
        w = _Fw(t1) - _Fw(t0)
        mn = []; mx = []
        for l in range(3):
            a = _thr(c[1 + l], gl[l], sl[l], t0); b = _thr(c[1 + l], gl[l], sl[l], t1)
            lo_ = min(a, b)
            cl = c[1 + l]
            if cl > 0 and t0 * cl <= gl[l] <= t1 * cl:
                v = math.sqrt(max(0.0, cl * cl - gl[l] ** 2)) / sl[l]
                lo_ = min(lo_, v)
            mn.append(lo_); mx.append(max(a, b))
        lo += w * F.s2_region(m3, np.array(mn), F._xc)
        hi += w * F.s2_region(m3, np.array(mx), F._xc)
    tl = taus[-1]
    if tl < 1:
        hi += max(0.0, c[0] - tl) * 0.6367
    return lo, hi


def gen_k5(Nt, Ntau, stem):
    k = 5; d = 5
    G = F.zk_gram(5)
    hsh = code_hash()
    K = F.kappa_ratio(d)
    ns, bs = F.cell_data(G, 0)
    n0 = ns[0]; rest = ns[1:]
    gl = rest @ n0; sl = np.sqrt(1 - gl * gl)
    m = (rest - np.outer(gl, n0)) / sl[:, None]
    U, S_, Vt = np.linalg.svd(np.eye(4) - np.outer(n0, n0))
    m3 = m @ U[:, :3]; m3 = m3 / np.linalg.norm(m3, axis=1)[:, None]
    tm = max(1 / math.sqrt(1 + b * b) for b in bs)
    mu_end = 1 / min(bs)
    # outer adapted t-grid (from a coarse profile of the k = 5 node value)
    import mp_analyse as A
    tf = np.linspace(0, tm, 121)
    Sf = np.array([0.5 * sum(A.inner_k5(ns, bs, t, 48)[:2]) for t in tf])
    wabs = np.array([abs(wgt(d, k, t, K)) for t in 0.5 * (tf[1:] + tf[:-1])])
    dens = np.sqrt(np.maximum(wabs * np.maximum(np.diff(Sf), 0) / np.diff(tf), 0)) + 1e-12
    cum = np.concatenate([[0], np.cumsum(dens * np.diff(tf))]); cum /= cum[-1]
    tg = np.interp(np.linspace(0, 1, Nt + 1), cum, tf)[:-1]
    mus = sorted(set(round(t / math.sqrt(1 - t * t) * MU_RES) for t in tg))
    mus.append(math.ceil(mu_end * MU_RES) + 1)
    mu_f = [x / MU_RES for x in mus]
    t_f = [x / math.sqrt(1 + x * x) for x in mu_f]
    mu_int = [x << (P - 30) for x in mus]
    nn = len(mus)
    TR = 1 << 30
    tauss = []; claims = []; raw = []
    for a in range(nn):
        c = mu_f[a] * bs
        if np.all(c >= 1):
            tauss.append([-T, T]); claims.append((T, T)); raw.append((1.0, 1.0)); continue
        # adapted theta-grid for tau in [-1, min(1, c0)]
        tmx = 1.0 if c[0] >= 1 else c[0]
        th1 = math.acos(-tmx)
        thf = np.linspace(0, th1, 401)
        tfv = -np.cos(thf)
        cl_ = lambda x: np.array([_thr(c[1 + l], gl[l], sl[l], x) for l in range(3)])
        Af = np.array([F.s2_region(m3, cl_(x), F._xc) for x in tfv])
        om = np.sqrt(np.maximum(0, 1 - tfv * tfv)) * np.sin(thf)
        dd = np.sqrt(np.abs(np.diff(Af)) * 0.5 * (om[1:] + om[:-1])) + 1e-9
        cu = np.concatenate([[0], np.cumsum(dd)]); cu /= cu[-1]
        thg = np.interp(np.linspace(0, 1, Ntau + 1), cu, thf)
        tq = sorted(set(round(-math.cos(th) * TR) for th in thg[1:-1]))
        tq = [x for x in tq if -TR < x < TR]
        if c[0] >= 1 + 1e-9:
            last = TR
        else:
            last = math.floor((c[0] - 1e-9) * TR)
        tq = [x for x in tq if x < last]
        tq = [-TR] + tq + [last]
        tau_f = [x / TR for x in tq]
        lo, hi = inner5_float(m3, gl, sl, c, tau_f)
        tauss.append([x << (P - 30) for x in tq])
        claims.append((max(0, floor_s(lo - CLAIM5_EPS)), min(T, ceil_s(hi + CLAIM5_EPS))))
        raw.append((lo, hi))
    roots = sign_changes(d, k, K)
    Wp = []; Wm = []
    bounds = t_f + [1.0]
    for a in range(nn):
        wp, wm = cell_weights(d, k, K, bounds[a], bounds[a + 1], roots)
        Wp.append((max(0, floor_s(wp - WMARG)), ceil_s(wp + WMARG) if wp > 0 else ceil_s(WMARG)))
        Wm.append((floor_s(wm - WMARG) if wm < 0 else floor_s(-WMARG), min(0, ceil_s(wm + WMARG))))
    l1, h1 = lean_cellsum(claims, Wp, Wm)
    lo5, hi5 = 5 * l1, 5 * h1
    hdr = open(os.path.join(HERE, "MProbeDefs.lean.in")).read()
    gz = round(0.75 * T)
    data = [f"\n/-! ## Data (generated by mp_gen.py, code-hash {hsh}; k = 5, Z5 at cos 3/4, d = 5; {nn} t-nodes, "
            f"tau-cells <= {Ntau}) -/\n",
            f"def gz : DI := ⟨{gz}, {gz}⟩", f"def oneD : DI := ⟨{T}, {T}⟩",
            "def GZ : List DI := [" + ", ".join("oneD" if i == j else "gz" for i in range(5) for j in range(5)) + "]",
            "int_pair_list_def mus := \"" + " ".join(f"{x} {x}" for x in mu_int) + "\"",
            "int_pair_list_def claims0 := \"" + " ".join(f"{a} {b}" for a, b in claims) + "\""]
    for a in range(nn):
        data.append(f"int_list_def tau{a} := \"" + " ".join(str(x) for x in tauss[a]) + "\"")
    data.append("noncomputable def tauss : List (List Int) := [" + ", ".join(f"tau{a}" for a in range(nn)) + "]")
    astar = nn // 2
    pl = list(claims); sh = ceil_s(20 * CLAIM5_EPS)
    pl[astar] = (pl[astar][0] + sh, pl[astar][1] + sh)
    data.append("int_pair_list_def claimsPlant := \"" + " ".join(f"{a} {b}" for a, b in pl) + "\"")
    data.append(f"int_pair_list_def Wp5 := \"" + " ".join(f"{a} {b}" for a, b in Wp) + "\"")
    data.append(f"int_pair_list_def Wm5 := \"" + " ".join(f"{a} {b}" for a, b in Wm) + "\"")
    base = hdr + "\n".join(data) + "\n"
    thm = ["\n/-! ## Node theorems, Voronoi cell 0 (cells 1-4 are the same computation on the same data: Z5's Gram is",
           "invariant under every relabelling, so `cellData5 GZ i` is literally the same for every i) -/\n"]
    for a in range(nn):
        thm.append(f"theorem node5_0_{a} : node5ChkIdx {P} {SL} GZ 0 {a} mus tauss claims0 = true := by decide +kernel")
    thm.append("\n/-! ## Sum theorem (five cells, each the shipped cell-0 values) -/\n")
    thm.append(f"theorem sum5 : sumChk {P} [claims0, claims0, claims0, claims0, claims0] Wp5 Wm5 ({lo5 - 1000}) "
               f"({hi5 + 1000}) = true := by decide +kernel")
    thm.append("theorem wsum0_5 : (ile ((Wp5.map (·.1)).sum + (Wm5.map (·.1)).sum) 0 && "
               "ile 0 ((Wp5.map (·.2)).sum + (Wm5.map (·.2)).sum)) = true := by decide +kernel")
    bad = math.ceil((0.205739 + 0.01) * T)
    thm.append(f"-- PLANT: lower bound MC + 0.01 = {0.205739 + 0.01:.6f} (false) must be REFUSED")
    thm.append(f"theorem plant5 : sumChk {P} [claims0, claims0, claims0, claims0, claims0] Wp5 Wm5 ({bad}) "
               f"({hi5 + 1000}) = false := by decide +kernel")
    thm.append(f"-- PLANT: node {astar} with its claim shifted by 20*CLAIM5_EPS must be REFUSED")
    thm.append(f"theorem plant5_node : node5ChkIdx {P} {SL} GZ 0 {astar} mus tauss claimsPlant = false := by decide +kernel")
    thm.append("\nend Sausage.Cert.MProbe\n")
    open(stem + ".lean", "w").write(base + "\n".join(thm))
    open(stem + "_base.lean", "w").write(base + "\nend Sausage.Cert.MProbe\n")
    out = {"code_hash": hsh, "Nt": Nt, "Ntau": Ntau, "nodes": nn, "mu": mu_f, "t": t_f, "raw_node_brackets": raw,
           "tau_counts": [len(x) - 1 for x in tauss], "lower": lo5 / T, "upper": hi5 / T, "roots": roots,
           "region_evals_per_cell": 2 * sum(len(x) - 1 for x, c in zip(tauss, claims) if c != (T, T)),
           "plant_node": astar}
    json.dump(out, open(stem + ".json", "w"), indent=1)
    print(f"# mp_gen.py k5 Nt={Nt} Ntau={Ntau} code-hash {hsh}: {nn} t-nodes; region evaluations per cell "
          f"{out['region_evals_per_cell']} (x5 cells for a general F)")
    print(f"d=5 k=5: shipped-value bracket [{lo5 / T:.6f}, {hi5 / T:.6f}]  sign changes at {roots}")


if __name__ == "__main__":
    if sys.argv[1] == "k4":
        gen_k4(int(sys.argv[2]), sys.argv[3])
    elif sys.argv[1] == "k5":
        gen_k5(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
