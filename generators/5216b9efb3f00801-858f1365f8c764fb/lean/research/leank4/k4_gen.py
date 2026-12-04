#!/usr/bin/env python3
"""k4_gen.py -- lane leank4: emit ONE end-to-end box file of the k = 4 tree (see K4Defs.lean.in) for timing.

STATUS: LIVE -- research generator of lane leank4 (2026-10-11).

usage: python3 -u k4_gen.py N OUTSTEM [--width DEG] [--pieces M]
  -> OUTSTEM.lean (gram, node, box, plant theorems), OUTSTEM_base.lean (same header and data, no theorems),
     OUTSTEM.json (the box, the corner, the subset grid, merged weights, lower ends, charges, floors).
The box: the cluster box lo = gamma0 + 2^-10, hi = lo + WIDTH on all six angles (the tightest region of the
class, where the margin is smallest); the corner F is Z4 pulled just inside (cosines cos(lo) + 2^-16), realised
by Cholesky and ROUNDED to dyadic coordinates at scale 2^P -- what is shipped is X, so F is realisable by
construction and its Gram is recomputed in the kernel.
The point value: leanmprobe's monotone bracket on a SUBSET (every (M/N)-th node) of a uniform master t-grid
of M = 128 cells on [0, 0.9354] plus one node at mu = 4 (beyond which every cap is empty for every F at
separation >= gamma0), with merged master-cell weights W+/W- per d.  Shipped (not certified here, owed once
per d): the master weights (scipy nested quadrature, mp_gen.cell_weights, widened WMARG).
Reads leanmprobe's mp_float.py / mp_gen.py read-only.
"""
import sys, os, math, json, hashlib
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
MP = os.path.join(HERE, "..", "leanmprobe")
sys.path.insert(0, MP)
import mp_float as F          # noqa: E402
import mp_gen as G            # noqa: E402

P, SL = 48, 24
T = 1 << P
ETA = T // 10000
CLAIM_EPS = 1e-6
WMARG = 1e-11
MU_RES = 1 << 30
M_MASTER = 128
T_END = 1 / math.sqrt(1 + math.tan(math.acos(0.75) / 2) ** 2)   # 0.9354: S = 1 beyond it for every F
MU_LAST = 4.0
GAM0 = math.acos(0.75)
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def code_hash():
    h = hashlib.sha256()
    for f in (os.path.join(HERE, "k4_gen.py"), os.path.join(HERE, "K4Defs.lean.in"),
              os.path.join(MP, "mp_float.py"), os.path.join(MP, "mp_gen.py")):
        h.update(open(f, "rb").read())
    return h.hexdigest()[:16]


def sc(x):       # to scale P, rounded
    return int(round(x * T))


def K_of(d):
    return F.kappa_ratio(d)


def qhat(d, g):
    c = math.cos(g)
    x = max(0.0, 2 * c / (1 + c)) if c > 0 else 0.0
    K = K_of(d)
    return ((2 - K) + K * x ** (d / 2)) / (2 * math.pi)


def master_grid():
    tn = np.linspace(0.0, T_END, M_MASTER + 1)
    mus = [round(t / math.sqrt(1 - t * t) * MU_RES) for t in tn]
    mus.append(round(MU_LAST * MU_RES))
    mus = sorted(set(mus))
    assert len(mus) == M_MASTER + 2 and mus[0] == 0
    mu_f = [m / MU_RES for m in mus]
    t_f = [m / math.sqrt(1 + m * m) for m in mu_f]
    return mus, mu_f, t_f


def master_weights(d, t_f):
    K = K_of(d)
    roots = G.sign_changes(d, 4, K)
    bounds = t_f + [1.0]
    W = []
    for a in range(len(t_f)):
        wp, wm = G.cell_weights(d, 4, K, bounds[a], bounds[a + 1], roots)
        W.append((wp, wm))
    return W


def main():
    N = int(sys.argv[1]); stem = sys.argv[2]
    width = math.radians(float(sys.argv[sys.argv.index("--width") + 1])) if "--width" in sys.argv else math.radians(2.0)
    pieces = int(sys.argv[sys.argv.index("--pieces") + 1]) if "--pieces" in sys.argv else 4
    assert M_MASTER % N == 0
    hsh = code_hash()
    # --- the box and the corner
    lo_f = GAM0 + 2.0 ** -10
    lo = [sc(lo_f)] * 6
    hi = [sc(lo_f + width)] * 6
    ctarget = math.cos(lo[0] / T) + 2.0 ** -16
    Gt = np.full((4, 4), ctarget) + (1 - ctarget) * np.eye(4)
    assert np.linalg.eigvalsh(Gt)[0] > 1e-6
    L = np.linalg.cholesky(Gt)
    X = L / np.linalg.norm(L, axis=1)[:, None]
    Xi = [int(round(v * T)) for v in X.flatten()]
    Xr = np.array(Xi, dtype=float).reshape(4, 4) / T
    Gf = (Xr @ Xr.T) / np.outer(np.linalg.norm(Xr, axis=1), np.linalg.norm(Xr, axis=1))
    GF = [(sc(Gf[i, j] - 1e-10), sc(Gf[i, j] + 1e-10)) if i != j else (T, T) for i in range(4) for j in range(4)]
    cf = [Gf[i, j] for (i, j) in PAIRS]
    for q in range(6):
        assert GF[4 * PAIRS[q][0] + PAIRS[q][1]][0] >= sc(math.cos(lo[q] / T)) + 2, "corner not clustered enough"
    a = [int(math.floor((math.acos(min(1.0, GF[4 * i + j][1] / T)) - 1e-9) * T)) for (i, j) in PAIRS]
    parts = []
    for q in range(6):
        g = [a[q] + round(k * (hi[q] - a[q]) / pieces) for k in range(1, pieces)] + [hi[q]]
        parts.append(g)
    # --- the point value on the subset grid
    mus, mu_f, t_f = master_grid()
    step = M_MASTER // N
    sub = list(range(0, M_MASTER + 1, step)) + [M_MASTER + 1]       # N + 2 nodes
    shift = P - 30
    mu_int = [mus[s] << shift for s in sub]
    Gx = Xr @ Xr.T
    Gx = Gx / np.outer(np.linalg.norm(Xr, axis=1), np.linalg.norm(Xr, axis=1))
    cells = [F.cell_data(Gx, i) for i in range(4)]
    claims = []
    for i in range(4):
        nsi, bsi = cells[i]
        cl = []
        for s in sub:
            c = mu_f[s] * bsi
            if np.all(c >= 1):
                cl.append((T, T))
            else:
                v = F.s2_region(nsi, c, F._xc)
                cl.append((max(0, G.floor_s(v - CLAIM_EPS)), min(T, G.ceil_s(v + CLAIM_EPS))))
        claims.append(cl)
    out = {"code_hash": hsh, "N": N, "nodes": len(sub), "width_deg": math.degrees(width), "pieces": pieces,
           "lo": lo, "hi": hi, "X": Xi, "GF": GF, "a": a, "corner_cos": cf, "mu_sub": [mu_f[s] for s in sub],
           "P": P, "SL": SL, "ETA": ETA, "CLAIM_EPS": CLAIM_EPS, "WMARG": WMARG, "d": {}}
    wl = {}
    paper = {5: 0.0798, 6: 0.1330, 7: 0.1766}
    for d in (5, 6, 7):
        W = master_weights(d, t_f)
        Wp = []; Wm = []
        for k in range(len(sub) - 1):
            wp = sum(W[m][0] for m in range(sub[k], sub[k + 1]))
            wm = sum(W[m][1] for m in range(sub[k], sub[k + 1]))
            Wp.append((max(0, G.floor_s(wp - WMARG)), G.ceil_s(wp + WMARG) if wp > 0 else G.ceil_s(WMARG)))
            Wm.append((G.floor_s(wm - WMARG) if wm < 0 else G.floor_s(-WMARG), min(0, G.ceil_s(wm + WMARG))))
        wp, wm = W[sub[-1]]                                      # the tail [t(mu=4), 1]
        Wp.append((max(0, G.floor_s(wp - WMARG)), G.ceil_s(wp + WMARG) if wp > 0 else G.ceil_s(WMARG)))
        Wm.append((G.floor_s(wm - WMARG) if wm < 0 else G.floor_s(-WMARG), min(0, G.ceil_s(wm + WMARG))))
        lower = sum(G.lean_cellsum(claims[i], Wp, Wm)[0] for i in range(4))
        upper = sum(G.lean_cellsum(claims[i], Wp, Wm)[1] for i in range(4))
        # charge mirror: upper Riemann sum of qhat on the shipped partitions (kernel rounds up; add slack)
        loss = 0.0
        for q in range(6):
            g0 = a[q] / T
            for g1 in parts[q]:
                loss += (g1 / T - g0) * qhat(d, g0)
                g0 = g1 / T
        loss_int = int(math.ceil(loss * T * (1 + 1e-9) + 1e-9 * T))
        floor = lower - loss_int - (T >> 20)
        out["d"][d] = {"lower": lower / T, "upper": upper / T, "loss_upper_sum": loss, "floor_shipped": floor / T,
                       "certified_min_over_box": (lower - loss_int) / T, "paper_floor_2delta": paper[d],
                       "paper_floor_passes": (lower - loss_int) / T >= paper[d],
                       "sumW": (sum(w[0] + v[0] for w, v in zip(Wp, Wm)) / T, sum(w[1] + v[1] for w, v in zip(Wp, Wm)) / T)}
        wl[d] = (Wp, Wm, floor, lower - loss_int)
    # --- emit
    hdr = open(os.path.join(HERE, "K4Defs.lean.in")).read()
    def pl(name, pairs_):
        return f"int_pair_list_def {name} := \"" + " ".join(f"{x} {y}" for x, y in pairs_) + "\""
    def il(name, xs):
        return f"int_list_def {name} := \"" + " ".join(str(x) for x in xs) + "\""
    data = [f"\n/-! ## Data (generated by k4_gen.py, code-hash {hsh}; cluster box of width {math.degrees(width):.3f} deg, "
            f"N = {N} ({len(sub)} nodes per cell), {pieces} pieces per pair) -/\n",
            il("XF", Xi),
            "noncomputable def GF : List DI := [" + ", ".join(f"⟨{x}, {y}⟩" for x, y in GF) + "]",
            il("loA", lo), il("hiA", hi), il("aA", a)]
    for q in range(6):
        data.append(il(f"parts{q}", parts[q]))
    data.append("noncomputable def partsAll : List (List Int) := [parts0, parts1, parts2, parts3, parts4, parts5]")
    data.append("int_list_def loPlant := \"" + " ".join(str(x - (T >> 10)) for x in a) + "\"")
    data.append(pl("mus", [(m, m) for m in mu_int]))
    for i in range(4):
        data.append(pl(f"claims{i}", claims[i]))
    data.append("noncomputable def claimsAll : List (List (Int × Int)) := [claims0, claims1, claims2, claims3]")
    for d in (5, 6, 7):
        data.append(pl(f"Wp{d}", wl[d][0])); data.append(pl(f"Wm{d}", wl[d][1]))
    base = hdr + "\n".join(data) + "\n"
    thm = ["\n/-! ## The corner is realisable and `GF` encloses its Gram -/\n",
           f"theorem gram_ok : gramInside {P} XF GF = true := by decide +kernel",
           "\n/-! ## Node theorems: one `regionS` per (cell, node) -/\n"]
    for i in range(4):
        for k in range(len(sub)):
            thm.append(f"theorem node_{i}_{k} : nodeChkIdx {P} {SL} GF {i} {k} mus claims{i} = true := by decide +kernel")
    thm.append("\n/-! ## Box theorems (one per d): clustering, angle bounds, charge, point value, comparison -/\n")
    for d in (5, 6, 7):
        thm.append(f"theorem box_d{d} : boxChk {P} {d} {ETA} GF loA hiA aA partsAll claimsAll Wp{d} Wm{d} "
                   f"({wl[d][2]}) = true := by decide +kernel")
    thm.append("\n/-! ## Plants -/\n")
    thm.append(f"-- PLANT: a floor above the certified value (certified + 2^-20) must be REFUSED (d = 5)")
    thm.append(f"theorem plant_floor : boxChk {P} 5 {ETA} GF loA hiA aA partsAll claimsAll Wp5 Wm5 "
               f"({wl[5][3] + (T >> 20)}) = false := by decide +kernel")
    thm.append(f"-- PLANT: a box whose lower corner lies BELOW the realised corner's angles (lo' = a − 2^-10): F is")
    thm.append(f"-- not more clustered than every tuple of that box, so `cornerChk` must REFUSE")
    thm.append(f"theorem plant_corner : cornerChk {P} {ETA} GF loPlant = false := by decide +kernel")
    thm.append("\nend Sausage.Cert.K4")
    open(stem + ".lean", "w").write(base + "\n".join(thm) + "\n")
    open(stem + "_base.lean", "w").write(base + "\nend Sausage.Cert.K4\n")
    json.dump(out, open(stem + ".json", "w"), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k in ("code_hash", "N", "nodes", "width_deg")}),
          {d: (round(out["d"][d]["certified_min_over_box"], 5), out["d"][d]["paper_floor_passes"]) for d in (5, 6, 7)})


if __name__ == "__main__":
    main()
