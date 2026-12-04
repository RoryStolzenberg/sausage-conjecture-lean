#!/usr/bin/env python3
"""p5e_gen.py -- lane p55eval: kernel probes of the Psi_B point value on the PRODUCTION node evaluator.

STATUS: LIVE -- research generator of lane p55eval (2026-10-12); not a build target, not an authority.

usage (from math/lean):
  python3 -u research/p55eval/p5e_gen.py psiB NAME GRID "a01 a02 a03 a12 a13 a23"
      GRID = P48 (psiprobe's universal 49-node mu-grid, read from its PB_f2_N48.json) or P128 (the same
      construction, psiprobe's universal_grid copied below, at N = 128: 129 nodes).
      Writes gen/NAME_pass1.lean (evaluator outputs), runs it, gen/NAME_pass2.lean (the bracket value), runs it,
      then gen/NAME.lean (the probe: gram + 4 node runs + the point check + plants) and gen/NAME_base.lean (the
      same imports and data, no theorems), and gen/NAME.json.

What is computed where.
  * The corner: Cholesky rows of the Gram of the given angles, rounded to 2^-48 (the code is the corner).
  * GF: `gramOfVecs` of those vectors, evaluated by Lean in pass 1 and shipped as is.
  * Node claims: the production evaluator's OWN enclosures (`regionLayers 48 24` at `cellData`), evaluated by
    Lean in pass 1 and shipped as is -- the tightest claims that pass.  A float LATITUDE-INTEGRATION ruler
    (p5e_float.layers_k4, a copy of psiprobe's) is printed beside every node: a kind-different check on the
    evaluator (lens bands + inclusion-exclusion vs latitude quadrature).
  * Weights (SHIPPED, not certified in this probe): the lower ends of int max(w,0), int min(w,0) of w = wK4 5
    (closed form of Small/K4WeightDefs.lean, mpmath), and two-sided enclosures of int u, u = psi~_+ dens_4
    (closed form of psi~_+ checked against its defining integral in p5e_lift_check.py, mpmath quad), all widened
    outward by WMARG.  The weight certificates are one-off per grid; this probe prices the per-box unit.
"""
import sys, os, math, json, hashlib, subprocess
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import p5e_float as F

LEAN = os.path.abspath(os.path.join(HERE, "..", ".."))
GEN = os.path.join(HERE, "gen")
P = 48
SL = 24
T = 1 << P
WMARG = 1e-11
MU_RES = 1 << 30
mp.mp.dps = 40
K = mp.mpf(16) / 15
CM = (K / 2) ** (mp.mpf(1) / 5)      # cos x_-
SM2 = 1 - CM ** 2                     # sin^2 x_-
SM = mp.sqrt(SM2)


def code_hash():
    h = hashlib.sha256()
    for f in ("p5e_gen.py", "p5e_float.py", "psp_s2.py"):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def lean_hash():
    h = hashlib.sha256()
    h.update(open(os.path.join(LEAN, "SausageLean/Small/P55NodeDefs.lean"), "rb").read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ the grids
def universal_grid(N):
    """psiprobe's psp_gen.universal_grid for the Psi_B unit (copied, 2026-10-12): N nodes in mu adapted to Z4's
    layer profile, plus the node where every cap of every code at separation >= gamma0 is empty."""
    G = F.gram_from_angles(4, [math.degrees(F.GAMMA0)] * 6)
    ns, bs = F.cell_data(G, 0)
    a = F.lift_interp(F.psi_s, 4); b = F.lift_interp(F.psip_s, 4)
    Ph = lambda t: -a(t); Pp = b
    d = lambda t: F.dens(4, t)
    comb = {1: lambda t: -4 / 3 * Ph(t) * d(t), 2: lambda t: (Ph(t) - Pp(t)) / 3 * d(t),
            3: lambda t: Pp(t) / 3 * d(t)}
    mu_end = 1 / math.tan(F.GAMMA0 / 2)
    tm = F.t_of_mu(mu_end)
    tf = np.linspace(0, tm, 2001)
    Af = np.array([F.layers_k4(ns, bs, F.mu_of_t(t)) for t in tf])
    tmid = 0.5 * (tf[1:] + tf[:-1])
    dens = np.zeros(len(tmid))
    for r in comb:
        w = np.array([abs(comb[r](t)) for t in tmid])
        dens += w * np.abs(np.diff(Af[:, r - 1])) / np.diff(tf)
    dens = np.sqrt(dens) + 1e-12
    cum = np.concatenate([[0], np.cumsum(dens * np.diff(tf))]); cum /= cum[-1]
    tg = np.interp(np.linspace(0, 1, N + 1), cum, tf)[:-1]
    mus = sorted(set(round(F.mu_of_t(t) * MU_RES) for t in tg))
    mus.append(math.ceil(mu_end * MU_RES) + 1)
    return mus


def grid(name):
    if name == "P48":
        d = json.load(open(os.path.join(HERE, "..", "psiprobe", "gen", "PB_f2_N48.json")))
        mus = [round(x * MU_RES) for x in d["mus"]]
        assert all(abs(x * MU_RES - m) < 1e-6 for x, m in zip(d["mus"], mus))
        return mus
    if name == "P128":
        return universal_grid(128)
    raise ValueError(name)


# ------------------------------------------------------------------ weights (mpmath, closed forms)
def wprim(t):
    """wPrim 5 of Small/K4WeightDefs.lean: (2/pi)(K hK4 5 t - qK4 t)."""
    t = mp.mpf(t)
    r = mp.sqrt(1 - t * t)
    if t <= mp.sqrt(2) / 2:
        h = t / r
    else:
        q = mp.sqrt(2 * t * t - 1)
        h = r / (t + q) + q * r * (13 * t * t - 6) / (16 * t ** 4) + mp.mpf(15) / 16 * mp.asin(q / t)
    qk = t * r + mp.asin(t)
    return 2 / mp.pi * (K * h - qk)


T0 = mp.sqrt(1 - mp.sqrt(K / 2))          # the sign change of wK4 5


def wk4_cell(a, b):
    """(int max(w,0), int min(w,0)) of w = wK4 5 over [a, b]; w <= 0 below T0, >= 0 above."""
    a = mp.mpf(a); b = mp.mpf(b)
    neg = wprim(min(b, T0)) - wprim(a) if a < T0 else mp.mpf(0)
    pos = wprim(b) - wprim(max(a, T0)) if b > T0 else mp.mpf(0)
    return pos, neg


def psip_lift(s):
    """psi~_+(s) = liftProf 4 5 (profP 5) s, closed form (p5e_lift_check.py)."""
    s = mp.mpf(s)
    if s <= 0:
        return mp.mpf(0)
    a = 1 - s * s
    if s <= SM:
        return 2 - K / a ** 2
    u2 = mp.sqrt(max(s * s - SM2, 0)) / s
    # F(1) - F(u2) in the form free of cancellation at s = 1 (numerator sigma^3 (x - 1)^2 (x - r), x = 1/s^2)
    B = 2 - 3 * SM2 + SM2 / s ** 2
    rr = 4 - 3 / SM2
    dF = SM2 ** 3 * (1 / s ** 2 - rr) / (3 * s ** 4 * CM ** 3 * (2 * CM ** 3 + u2 * B))
    T2 = mp.mpf(3) / 2 * (2 * (1 - u2) - mp.mpf(2) / 3 * (1 - u2 ** 3) - K * dF)
    T1 = mp.mpf(0)
    if s >= CM:
        u1 = mp.sqrt(max(s * s - CM ** 2, 0)) / s
        T1 = mp.mpf(3) / 2 * (2 * u1 - mp.mpf(2) / 3 * u1 ** 3 - K * u1 / (s ** 4 * CM))
    return T1 + T2


def gk4(s):
    """gK4 5 of Small/K4WeightDefs.lean (liftPsi 5 = K gK4 5 - 2 on (0, 1))."""
    s = mp.mpf(s)
    if s <= mp.sqrt(2) / 2:
        return 1 / (1 - s * s) ** 2
    q = mp.sqrt(2 * s * s - 1)
    return (9 - 42 * s ** 2 + 52 * s ** 4 - 4 * s ** 6) / (2 * s ** 5 * (2 * s ** 5 + (3 - s ** 2) * q ** 3))


def w2(t):
    """wPsiB 5 2 = -(psi~ + psi~_+) dens_4 / 3, psi~ = 2 - K gK4."""
    t = mp.mpf(t)
    return -((2 - K * gk4(t)) + psip_lift(t)) * 2 / mp.pi * mp.sqrt(1 - t * t) / 3


def w3(t):
    """wPsiB 5 3 = psi~_+ dens_4 / 3."""
    t = mp.mpf(t)
    return psip_lift(t) * 2 / mp.pi * mp.sqrt(1 - t * t) / 3


KINKS = [SM, mp.sqrt(2) / 2, CM]


def roots(f):
    out = []
    xs = [mp.mpf(k) / 4000 for k in range(1, 4000)]
    v = [f(x) for x in xs]
    for k in range(len(xs) - 1):
        if v[k] * v[k + 1] < 0:
            out.append(mp.findroot(f, (xs[k], xs[k + 1]), solver='anderson'))
    return out


def parts_cell(f, rts, a, b):
    """(int max(f,0), int min(f,0)) over [a, b], split at the roots of f and the kinks."""
    a = mp.mpf(a); b = mp.mpf(b)
    pts = sorted(set([a, b] + [x for x in rts + KINKS if a < x < b]))
    pos = mp.mpf(0); neg = mp.mpf(0)
    for x, y in zip(pts[:-1], pts[1:]):
        v = mp.quad(f, [x, y])
        if f((x + y) / 2) >= 0:
            pos += v
        else:
            neg += v
    return pos, neg


def lo_int(x):
    return int(mp.floor((x - WMARG) * T))


def hi_int(x):
    return int(mp.ceil((x + WMARG) * T))


def taus(mus):
    out = []
    for m in mus:
        mu = mp.mpf(m) / MU_RES
        out.append(mu / mp.sqrt(1 + mu * mu))
    return out + [mp.mpf(1)]


def pm_ints(pos, neg):
    # the checker requires wp.lo >= 0 >= wm.lo
    return (max(0, lo_int(pos)), hi_int(pos)), (lo_int(neg), min(0, hi_int(neg)))


def weights(mus):
    tt = taus(mus)
    r2 = roots(w2)
    out = {k: [] for k in ("Wp", "Wm", "W2p", "W2m", "W3p", "W3m")}
    for a in range(len(mus)):
        x, y = pm_ints(*wk4_cell(tt[a], tt[a + 1]))
        out["Wp"].append(x); out["Wm"].append(y)
        x, y = pm_ints(*parts_cell(w2, r2, tt[a], tt[a + 1]))
        out["W2p"].append(x); out["W2m"].append(y)
        x, y = pm_ints(*parts_cell(w3, [], tt[a], tt[a + 1]))
        out["W3p"].append(x); out["W3m"].append(y)
    return out, r2


# ------------------------------------------------------------------ Lean plumbing
def run_lean(path):
    r = subprocess.run([os.path.join(HERE, "p5e_lean.sh"), path], capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
        raise SystemExit("lean failed on " + path)
    return r.stdout


def corner_ints(G):
    E = np.linalg.cholesky(G)
    return [[int(round(E[i, j] * T)) for j in range(4)] for i in range(4)]


HEAD = """import SausageLean.Small.P55NodeDefs
import SausageLean.Small.IntLit
"""


def pairs(xs):
    return " ".join(f"{a} {b}" for a, b in xs)


def main():
    if len(sys.argv) != 5 or sys.argv[1] != "psiB":
        raise SystemExit(__doc__)
    name, gname, angs = sys.argv[2], sys.argv[3], [float(x) for x in sys.argv[4].split()]
    os.makedirs(GEN, exist_ok=True)
    G = F.gram_from_angles(4, angs)
    X = corner_ints(G)
    mus = grid(gname)
    mus48 = [m << (P - 30) for m in mus]
    hsh, lh = code_hash(), lean_hash()
    xs = " ".join(str(v) for row in X for v in row)
    # pass 1: GF, and every node's evaluator output
    p1 = os.path.join(GEN, name + "_pass1.lean")
    with open(p1, "w") as f:
        f.write(HEAD + "\nopen Sausage.Cert Sausage.Cert.DI Sausage.Small.K4 Sausage.Small.P55\n\n")
        f.write(f"def X : Four (Four Int) := ⟨" + ", ".join(
            "⟨" + ", ".join(str(v) for v in row) + "⟩" for row in X) + "⟩\n")
        f.write(f"def mus : List Int := [{', '.join(str(m) for m in mus48)}]\n")
        f.write("""
def out : IO Unit := do
  match gramOfVecs 48 X with
  | none => IO.println "GF none"
  | some G =>
    IO.println s!"GF {G.v01.lo} {G.v01.hi} {G.v02.lo} {G.v02.hi} {G.v03.lo} {G.v03.hi} {G.v12.lo} {G.v12.hi} {G.v13.lo} {G.v13.hi} {G.v23.lo} {G.v23.hi}"
    for i in [0, 1, 2, 3] do
      let ii : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
      let cd := cellData 48 G ii
      for m in mus do
        let mm : DI := ⟨m, m⟩
        let r := regionLayers 48 24 cd.n01 cd.n02 cd.n12 (mul 48 mm cd.b0) (mul 48 mm cd.b1) (mul 48 mm cd.b2)
        IO.println s!"N {i} {m} {r.1.1.lo} {r.1.1.hi} {r.1.2.1.lo} {r.1.2.1.hi} {r.1.2.2.lo} {r.1.2.2.hi} {r.2} {cd.ok}"
#eval out
""")
    o1 = run_lean(p1)
    GF = None; node = {}
    for line in o1.splitlines():
        w = line.split()
        if not w:
            continue
        if w[0] == "GF":
            GF = [int(x) for x in w[1:]]
        elif w[0] == "N":
            i, m = int(w[1]), int(w[2])
            node[(i, m)] = ([int(x) for x in w[3:9]], w[9] == "true", w[10] == "true")
    assert GF is not None and len(node) == 4 * len(mus48), (GF, len(node))
    bad = [(k, v) for k, v in node.items() if not (v[1] and v[2])]
    if bad:
        raise SystemExit(f"refused nodes: {bad[:5]} ({len(bad)})")
    claims = {i: [node[(i, m)][0] for m in mus48] for i in range(4)}
    # float ruler: latitude integration
    ruler = 0.0
    for i in range(4):
        ns, bs = F.cell_data(G, i)
        for a, m in enumerate(mus):
            A1, A2, A3 = F.layers_k4(ns, bs, m / MU_RES)
            c = claims[i][a]
            mids = [(c[0] + c[1]) / 2 / T, (c[2] + c[3]) / 2 / T, (c[4] + c[5]) / 2 / T]
            ruler = max(ruler, abs(mids[0] - (1 - A1)), abs(mids[1] - A2), abs(mids[2] - A3))
    width = max(max(c[1] - c[0], c[3] - c[2], c[5] - c[4]) for i in range(4) for c in claims[i]) / T
    W, r2 = weights(mus)
    geo = xs + " " + " ".join(str(v) for v in GF) + " " + " ".join(["0"] * 6) + " " + " ".join(["0"] * 6)
    data = [f"int_list_def geo := \"{geo}\"", "int_list_def mus := \"" + " ".join(str(m) for m in mus48) + "\""]
    for i in range(4):
        data.append(f"int_pair_list_def cS{i} := \"" + pairs((c[0], c[1]) for c in claims[i]) + "\"")
        data.append(f"int_pair_list_def cA{i} := \"" + pairs((c[2], c[3]) for c in claims[i]) + "\"")
        data.append(f"int_pair_list_def cB{i} := \"" + pairs((c[4], c[5]) for c in claims[i]) + "\"")
    data += [f"int_pair_list_def {k} := \"" + pairs(W[k]) + "\"" for k in ("Wp", "Wm", "W2p", "W2m", "W3p", "W3m")]
    data += ["noncomputable def cS : Four (List (Int × Int)) := ⟨cS0, cS1, cS2, cS3⟩",
             "noncomputable def cA : Four (List (Int × Int)) := ⟨cA0, cA1, cA2, cA3⟩",
             "noncomputable def cB : Four (List (Int × Int)) := ⟨cB0, cB1, cB2, cB3⟩"]
    ns_ = "namespace Sausage.Small.P55.Probe\n\nopen Sausage.Cert Sausage.Cert.DI Sausage.Small.K4 Sausage.Small.P55\n\n"
    # pass 2: the bracket value and its terms
    p2 = os.path.join(GEN, name + "_pass2.lean")
    def plain(line):
        # int_list_def / int_pair_list_def are noncomputable data; `#eval` needs ordinary definitions
        if line.startswith("int_list_def "):
            nm, val = line[len("int_list_def "):].split(" := ")
            return f"def {nm} : List Int := [{', '.join(val.strip('\"').split())}]"
        if line.startswith("int_pair_list_def "):
            nm, val = line[len("int_pair_list_def "):].split(" := ")
            v = val.strip('"').split()
            return f"def {nm} : List (Int × Int) := [" + ", ".join(f"({v[k]}, {v[k + 1]})" for k in range(0, len(v), 2)) + "]"
        return line.replace("noncomputable def", "def")
    with open(p2, "w") as f:
        f.write(HEAD + "\n" + ns_ + "\n".join(plain(x) for x in data) + "\n\n")
        f.write("""#eval (lowerOfPsi 48 cS cA cB Wp Wm W2p W2m W3p W3m, lowerOf 48 cS Wp Wm, sumA 48 cA W2p W2m,
  sumA 48 cB W3p W3m)
end Sausage.Small.P55.Probe
""")
    o2 = run_lean(p2)
    toks = o2.replace("(", " ").replace(")", " ").replace(",", " ").split()
    vals = [int(x) for x in toks if x.lstrip("-").isdigit()]
    L, LS, L2, L3 = vals[:4]
    # the float bracket from the same data (mirror of the terms), and the float target
    target = {"PsiB": None}
    hdr = (f"/-!\n# p55eval probe {name}: the 𝔑 (Psi_B) point value at the 4-code with pair angles {angs} (deg)\n\n"
           f"Generated by `research/p55eval/p5e_gen.py` (content hash {hsh}; targets `P55NodeDefs.lean` hash {lh}).\n"
           f"Grid {gname}: {len(mus)} mu-nodes (node runs per theorem: {os.environ.get('P5E_CHUNK', 'all')}) (scale 2^48, dyadic at 2^-30).  p = {P}, sl = {SL}.  Claims: the\n"
           f"evaluator's own enclosures (max width {width:.2e}); latitude-quadrature ruler max |diff| {ruler:.2e}.\n"
           f"Weights SHIPPED (mpmath closed forms, widened by {WMARG}); not certified here.\n"
           f"Certified lower end L = {L} / 2^48 = {L / T:.6f}.  Research only, not a build target.\n-/\n\n")
    base = os.path.join(GEN, name + "_base.lean")
    with open(base, "w") as f:
        f.write(HEAD + hdr + ns_ + "\n".join(data) + "\n\nend Sausage.Small.P55.Probe\n")
    ev = "(regionLayers 48 24)"
    thms = ["theorem gram : gramInsideL 48 geo = true := by decide +kernel"]
    chunk = int(os.environ.get("P5E_CHUNK", "0"))     # 0: one node run per cell; k: runs of k nodes
    for i in range(4):
        if chunk <= 0:
            thms.append(f"theorem node{i} : nodeRunPsiL {ev} 48 geo {i} mus cS{i} cA{i} cB{i} 0 cS{i}.length = true := "
                        "by decide +kernel")
        else:
            for j, a in enumerate(range(0, len(mus), chunk)):
                k = min(chunk, len(mus) - a)
                thms.append(f"theorem node{i}_{j} : nodeRunPsiL {ev} 48 geo {i} mus cS{i} cA{i} cB{i} {a} {k} = true := "
                            "by decide +kernel")
    thms.append(f"theorem point : psiPointChk 48 cS cA cB Wp Wm W2p W2m W3p W3m ({L}) = true := by decide +kernel")
    # plants
    thms.append(f"/-- plant: the floor one ulp above the certified lower end (orientation at the boundary). -/\n"
                f"theorem plant_floor : psiPointChk 48 cS cA cB Wp Wm W2p W2m W3p W3m ({L + 1}) = false := by decide +kernel")
    a0 = len(mus) // 3
    c = claims[0][a0]
    sh = 20 * max(1, c[5] - c[4])
    pl = [(x[4], x[5]) for x in claims[0]]
    pl[a0] = (c[4] + sh, c[5] + sh)
    thms.append(f"int_pair_list_def cBplant := \"{pairs(pl)}\"")
    thms.append(f"/-- plant: cell 0's A3 claim at node {a0} shifted up by {sh} ulps (20 widths). -/\n"
                f"theorem plant_node : nodeRunPsiL {ev} 48 geo 0 mus cS0 cA0 cBplant {a0} 1 = false := "
                "by decide +kernel")
    # the weight plant LOWERS the lower end of cell a0's int (w2)_- (the point check cannot see a raised lower end:
    # it trusts the weights, which their own certificate checks); A2's claim at node a0 is > 0, so L moves
    assert claims[0][a0][2] > 0
    Wl = list(W["W2m"])
    Wl[a0] = (Wl[a0][0] - 10 ** 9, Wl[a0][1])
    moved = (10 ** 9 * claims[0][a0][3]) // T
    thms.append(f"int_pair_list_def Wplant := \"{pairs(Wl)}\"")
    thms.append(f"/-- plant: the lower end of cell {a0}'s int (w2)_- lowered by 1e9 ulps (3.6e-6); it moves L by about "
                f"{moved} ulps; the point check at the same floor. -/\n"
                f"theorem plant_weight : psiPointChk 48 cS cA cB Wp Wm W2p Wplant W3p W3m ({L}) = false := by decide +kernel")
    full = os.path.join(GEN, name + ".lean")
    with open(full, "w") as f:
        f.write(HEAD + hdr + ns_ + "\n".join(data) + "\n\n" + "\n".join(thms) + "\n\nend Sausage.Small.P55.Probe\n")
    info = dict(name=name, grid=gname, n=len(mus), angs=angs, hsh=hsh, lean_hash=lh, L=L, LS=LS, L2=L2, L3=L3,
                lower=L / T, terms={"M": LS / T, "A2": L2 / T, "A3": L3 / T}, w2_roots=[float(x) for x in r2],
                ruler=ruler, width=width, plant_node=a0)
    json.dump(info, open(os.path.join(GEN, name + ".json"), "w"), indent=1)
    print(json.dumps(info))


if __name__ == "__main__":
    main()
