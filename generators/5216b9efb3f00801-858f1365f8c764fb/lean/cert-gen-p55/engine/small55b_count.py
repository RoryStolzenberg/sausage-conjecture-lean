#!/usr/bin/env python3
r"""small55b_count.py -- LANE SMALL55B (successor of small55).  FLOAT PROBE (registry shard
chain/registry.d/c55-table-route-certified-trace-and-count--small55b.md); NOTHING HERE IS A BOUND.

THE TABLE-ROUTE 4-CODE TREE for Psi_B > 0 over 4-codes at separation gamma0 in S^4 (cell (5,5) of lem:small via
Theorem C of chain/small55_REPORT.md), as small55_count_v2.py with region rule 2 (Theorem C_3, rule') and a universal
rate table c_B(gamma) (small55 sec 3.6, traced by chain/small55b_table.py).  One box = angles [lo, hi] (6 pairs).  At
each non-empty node, in this order:
  REGION LEAF   sum_T Xi'(F_T) - sum_T sum_{ij in T} (hi - a_T)_ij max(0, -r3_ij) - (1/2) sum_ij Lambda(lo_ij)
                - 4 DXI > TAU, with r3 the 3-code rate bound on SOUND parameters (mean-value form on the 8 sub-boxes of
                the triple's three cosines, as the kernel's parSub3) and the certified x-bracket on the kernel's grid;
  PV LEAF       Psi_B(F) - DPV - sum_ij int_{gamma^F_ij}^{hi_ij} max(0, -c_B(g)) dg > TAU, F the (raised) clustered
                corner, PROVIDED min_ij gamma^F_ij >= GMIN (the table's tau-floor holds only for codes whose angles
                are all >= GMIN; every angle on the Gram path from F to E lies between F's and E's, and E's are
                >= lo >= gamma0) and the table COVERS [gamma^F_ij, hi_ij] (no cell missing);
  PV+ENC LEAF   (SMALL55B_ENCL=1 only) as PV with each pair charged min(table integral, (hi - gamma^F) max(0, -r)),
                r the per-box Lemma-5 enclosure on sound parameters (mvf-sub), x-bracket, kernel grid;
  else SPLIT    the pair with the largest own charge, or STUCK at MINW.
DPV and DXI are the kernel's MEASURED losses (psiprobe RESULT.md sec 0, 7, 8.3) at the cheap node count; a leaf
that clears only at the expensive node count is counted in its own class (Psi_B at N = 128, Xi' at N = 96), so the
price can be read off per class.  Changes against small55_count_v2 (each one printed in the HELD line):
  (i)  the table charge is the INTEGRAL of max(0, -c) over [gamma^F, hi] (small55 sec 3.6's form) and REFUSES an
       interval the table does not cover (v2's table_rate took the min over the cells MEETING the interval, which
       silently ignores an uncovered part);
  (ii) the GMIN gate at PV leaves; (iii) the kernel losses DPV, DXI; (iv) the 3-code rates on sound parameters and the
       certified bracket (v2: ORACLE parameters, midpoint sum); (v) leaf classes counted separately; (vi) the corner
       raise keeps every raised angle >= gamma0 (raise_floor; v2's smallpave raise caps cosines at 0.999).

MODES   count <which>   exact DFS, WORK budget SMALL55B_NODES  |  estimate <which>   Knuth dives (SMALL55B_DIVES)
"""
import math, os, sys
import importlib.util
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("tb", os.path.join(HERE, "small55b_table.py"))
tb = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(tb)
sw = tb.sw                      # ONE instance: small55b_table set sw.NX and sw.XBRACKET on it
so = sw.so
I = sw.I

D = 5; KK = 4
GAM0 = sw.GAM0
NDIR = int(os.environ.get("SMALL55B_NDIR", "100000"))
TAU = float(os.environ.get("SMALL55B_TAU", "0.02"))
NODES = int(os.environ.get("SMALL55B_NODES", "3000000"))
MINW = math.radians(0.25)
SYM = os.environ.get("SMALL55B_SYM", "full")
ENCL = os.environ.get("SMALL55B_ENCL", "0") == "1"
TABLE_PATH = os.environ.get("SMALL55B_TABLE")
TABLE_GMIN = float(os.environ.get("SMALL55B_TABLE_GMIN", "nan"))     # the GMIN the table's tau-floor assumed: REQUIRED with a table
# kernel losses (psiprobe RESULT.md): Psi_B at 49 nodes: 0.0146 (Z4), 0.0168 (F1), 0.0165 (F2) -> 0.0168; at 129 nodes [E] 0.006
# (float 0.0886 vs 0.094 at Z4, RESULT sec 0 / sec 8.1).  Xi' at 33 nodes: 0.0084-0.0124 (sec 0), 0.013-0.014 (RL1, sec 8.3)
# -> 0.014; at 97 nodes: 0.0028 (Z3) -> 0.003.
DPV_LO, DPV_HI = float(os.environ.get("SMALL55B_DPV48", "0.0168")), float(os.environ.get("SMALL55B_DPV128", "0.006"))
DXI_LO, DXI_HI = float(os.environ.get("SMALL55B_DXI32", "0.014")), float(os.environ.get("SMALL55B_DXI96", "0.003"))


def content_hash():
    return sw.content_hash(("small55b_count.py", "small55b_table.py", "small55_wall_v2.py", "smallpave_onesided.py"))


# ---------------------------------------------------------------- the table
TABLE = None
def load_table(path):
    """lines '  [g_lo, g_hi] : value' (degrees, M/rad) -> sorted list of (lo, hi, value) in radians."""
    rows = []
    for line in open(path):
        line = line.strip()
        if line.startswith("[") and ":" in line:
            cell, val = line.split(":", 1)
            lo, hi = [float(v) for v in cell.strip("[] ").split(",")]
            rows.append((math.radians(lo), math.radians(hi), float(val.split()[0])))
    rows.sort()
    for (a0, b0, _), (a1, b1, _) in zip(rows[:-1], rows[1:]):
        if abs(b0 - a1) > 1e-12:
            raise SystemExit(f"table not contiguous at {math.degrees(b0)} / {math.degrees(a1)} deg")
    return rows


def table_charge(a, b):
    """int_a^b max(0, -c(g)) dg over the table, or None if [a, b] is not covered (absence is None, rule 11)."""
    if TABLE is None or a < TABLE[0][0] - 1e-12 or b > TABLE[-1][1] + 1e-12:
        return None
    tot = 0.0
    for (lo, hi, v) in TABLE:
        ov = min(b, hi) - max(a, lo)
        if ov > 0:
            tot += ov * max(0.0, -v)
    return tot


def symmetry_empty(lo, hi):
    """as small55_count_v2: '01' pair (0,1) closest; 'full' also gamma_02 = min of the four cross angles."""
    P = so.pairs(KK); idx = {p: n for n, p in enumerate(P)}
    constraints = [(idx[(0, 1)], j) for j in range(6) if j != idx[(0, 1)]]
    if SYM == "full":
        constraints += [(idx[(0, 2)], idx[(1, 2)]), (idx[(0, 2)], idx[(0, 3)]), (idx[(0, 2)], idx[(1, 3)])]
    return any(lo[a] > hi[b] for a, b in constraints)


# ---------------------------------------------------------------- the clustered corner, raised with an angle FLOOR
RAISE_FLOOR_COS = float(os.environ.get("SMALL55B_RAISE_FLOOR_COS", "0.75"))     # cos gamma0: no raised angle below gamma0

def raise_floor(G, k):
    """A PSD unit-diagonal F with F >= G entrywise off the diagonal AND every off-diagonal entry <= max(G_ij, cF), cF =
    RAISE_FLOOR_COS = cos gamma0: so F's angles are <= lo (Theorem D'' needs Gram(F) >= Gram(E) for every E in the box)
    and >= gamma0 wherever lo was.  smallpave's raise_to_psd caps entries at 0.999, and along the table tree's dives its
    raised corners sit at 2.56 deg (the cap) almost always (scratch/small55b/raise_probe.py), which no tau-floor
    survives.  Two candidates, the one with the smaller total angle drop kept: (a) smallpave's lambda_min ascent with
    the cap cF; (b) the blend (1-t) G + t Z, Z = the gamma0 cluster (entries cF, PSD), t minimal by bisection (t = 1
    is PSD, so (b) never fails).  None only if G has an entry above cF that (b) would lower (cannot happen for lo >=
    gamma0)."""
    P = so.pairs(k)
    x0 = np.array([G[i, j] for (i, j) in P])
    if np.any(x0 > RAISE_FLOOR_COS + 1e-12):
        return None
    def mat(x):
        H = np.eye(k)
        for (i, j), c in zip(P, x):
            H[i, j] = H[j, i] = c
        return H
    cands = []
    x = x0.copy()
    for it in range(2000):
        H = mat(x)
        w, V = np.linalg.eigh(H)
        if w[0] >= 1e-9:
            cands.append(x.copy()); break
        v = V[:, 0]
        gr = np.array([2 * v[i] * v[j] for (i, j) in P])
        x = np.clip(x + so.RAISE_STEP * np.maximum(gr, 0.0) + 2e-5 * (gr > 0), x0, np.maximum(x0, RAISE_FLOOR_COS))
    a, b = 0.0, 1.0
    for _ in range(50):
        t = 0.5 * (a + b)
        if np.linalg.eigvalsh(mat((1 - t) * x0 + t * RAISE_FLOOR_COS))[0] >= 1e-9: b = t
        else: a = t
    cands.append((1 - b) * x0 + b * RAISE_FLOOR_COS)
    best = min(cands, key=lambda c: float(np.sum(np.arccos(np.clip(x0, -1, 1)) - np.arccos(np.clip(c, -1, 1)))))
    return mat(best)


# ---------------------------------------------------------------- the region rule (rule', Theorem C_3)
def tau_direct(lo3, hi3):
    """A sound enclosure of tau_k = n/c over the cosine box (g, g_ik, g_jk) that survives DEGENERATE boxes (where the
    box reaches configurations with k in span(e_i, e_j), c -> 0, and pair_params_mvf falls back to tau in [-inf, inf]):
    n = 1 - (g_ik + g_jk)/(1 + g) by interval arithmetic (every variable once: the exact range, small55rd F4);
    c = sqrt(Delta/(1 - g^2)) in [sqrt(max(Delta_lo, 0)/(1 - g^2)_hi), min(1, sqrt(Delta_hi/(1 - g^2)_lo))], Delta by
    naive interval arithmetic (an over-cover); then the sign of n fixes one end of tau: n >= 0 gives tau >= n_lo/c_hi,
    n <= 0 gives tau <= n_hi/c_hi, and the other end is n/c_lo (+-inf when c_lo = 0).  None when Delta < 0 on the whole
    box (it contains no configuration, and contributes nothing to the union over sub-boxes)."""
    g, a, b = I(lo3[0], hi3[0]), I(lo3[1], hi3[1]), I(lo3[2], hi3[2])
    if 1 + g.lo <= sw.EPS:
        return I(-sw.TAUCAP, sw.TAUCAP)
    n = 1 - (a + b) / (1 + g)
    Dk = 1 - g.sq() - a.sq() - b.sq() + 2 * g * a * b
    den = 1 - g.sq()
    if den.lo <= sw.EPS:
        return I(-sw.TAUCAP, sw.TAUCAP)
    if Dk.hi < -1e-12:
        return None                                         # no configuration in this box (Delta_hi over-covers the max)
    c_lo = math.sqrt(max(Dk.lo, 0.0) / den.hi); c_hi = max(min(1.0, math.sqrt(max(Dk.hi, 0.0) / den.lo)), 1e-300)
    big = lambda v: max(-sw.TAUCAP, min(sw.TAUCAP, v))
    if n.lo >= 0:
        return I(big(n.lo / c_hi), big(n.hi / c_lo) if c_lo > 0 else sw.TAUCAP)
    if n.hi <= 0:
        return I(big(n.lo / c_lo) if c_lo > 0 else -sw.TAUCAP, big(n.hi / c_hi))
    return I(big(n.lo / c_lo) if c_lo > 0 else -sw.TAUCAP, big(n.hi / c_lo) if c_lo > 0 else sw.TAUCAP)


SUB3 = int(os.environ.get("SMALL55B_SUB3", "1"))       # bisection levels of the triple's 3 cosines (8^SUB3 sub-boxes)

def params_3code_sound(lo3, hi3):
    """wall parameters of a 3-code pair's one cut over the triple's cosine box: on each of the 8^SUB3 sub-boxes (the
    kernel's parSub3 is SUB3 = 1), the INTERSECTION of pair_params_mvf's tau_k and tau_direct's (both sound), united.
    The l-entries handed to pair_params_mvf are a placeholder that tau_k does not read; it must be FEASIBLE (Delta_l =
    1 - g^2 > 0 for every g), because pair_params_mvf falls back to tau in [-inf, inf] when Delta_l <= 0:
    small55_wall_v2.params_3code's placeholder (-0.5, -0.5, 0) has Delta_l = 0.5 + 0.5 g - g^2 < 0 for g < -0.5, i.e.
    every pair angle above 120 deg.  Here it is (0, 0, 0)."""
    boxes = [(np.asarray(lo3, float), np.asarray(hi3, float))]
    for _ in range(SUB3):
        nb = []
        for l0, h0 in boxes:
            mid = 0.5 * (l0 + h0)
            for c in range(8):
                nb.append((np.array([mid[i] if (c >> i) & 1 else l0[i] for i in range(3)]), np.array([h0[i] if (c >> i) & 1 else mid[i] for i in range(3)])))
        boxes = nb
    tk_all = og_all = None
    for l, h in boxes:
        lo6 = np.array([l[0], l[1], l[2], 0.0, 0.0, 0.0]); hi6 = np.array([h[0], h[1], h[2], 0.0, 0.0, 0.0])
        td = tau_direct(l, h)
        if td is None:
            continue
        tk, _, _, og = sw.pair_params_mvf(lo6, hi6)
        tk = I(max(tk.lo, td.lo), min(tk.hi, td.hi))
        if tk.lo > tk.hi:                                   # disjoint sound enclosures: only by rounding; keep the union
            tk = I(min(tk.lo, td.lo), max(tk.hi, td.hi))
        og = I(1 + l[0], 1 + h[0])
        tk_all = tk if tk_all is None else I(min(tk_all.lo, tk.lo), max(tk_all.hi, tk.hi))
        og_all = og if og_all is None else I(min(og_all.lo, og.lo), max(og_all.hi, og.hi))
    if tk_all is None:                                      # every sub-box empty: only by rounding at the boundary; crude
        tk_all, og_all = I(-sw.TAUCAP, sw.TAUCAP), I(1 + lo3[0], 1 + hi3[0])
    return (tk_all, I(sw.ABSENT), I(0.0), og_all)


_TRI = {}
_LAMBDA = {}
STATS = {"min_tri_det": math.inf, "min_aF_pv": math.inf, "gmin_blocked": 0, "cover_blocked": 0}

def triple_term(lo3, hi3, U):
    """Xi'(F_T) - sum_{ij in T} (hi - a)_ij max(0, -r3_ij) for one triple box (cached; None if not raisable)."""
    key = (tuple(np.round(lo3, 12)), tuple(np.round(hi3, 12)))
    if key in _TRI:
        return _TRI[key]
    G3 = so.gram_from_angles(lo3, 3)
    if np.linalg.eigvalsh(G3)[0] < 1e-12:
        G3 = raise_floor(G3, 3)
        if G3 is None:
            _TRI[key] = None; return None
    a3 = so.angles_of(G3, 3)
    STATS["min_tri_det"] = min(STATS["min_tri_det"], float(np.linalg.det(G3)))
    val = sw.psi_value("Xi2", G3, U)
    lo_c, hi_c = np.cos(hi3), np.cos(np.minimum(a3, lo3))
    r = np.array([tb.rate_kgrid("Xi2", params_3code_sound(a, b)) for a, b in sw.triple_entry_boxes(lo_c, hi_c)])
    res = val - float(np.sum((hi3 - a3) * np.maximum(0.0, -r)))
    _TRI[key] = res
    return res


def region_rule(lo, hi, U):
    P4 = so.pairs(KK); idx = {p: n for n, p in enumerate(P4)}
    total = 0.0
    for n in range(6):                                  # Lambda non-increasing in gamma: the box's bound is at lo
        key = round(lo[n], 12)
        if key not in _LAMBDA:
            _LAMBDA[key] = 0.5 * sw.lambda_pair(lo[n], U)
        total -= _LAMBDA[key]
    for T in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        sel = [idx[(T[a], T[b])] for (a, b) in ((0, 1), (0, 2), (1, 2))]
        t = triple_term(lo[sel], hi[sel], U)
        if t is None:
            return -math.inf
        total += t
    return total


# ---------------------------------------------------------------- the tree
class Tree:
    def __init__(self, which, seed=20261011):
        self.which = which
        self.U = so.dirs(NDIR, D, seed)
        self.min_minor = math.inf

    def evaluate(self, lo, hi):
        """('empty'|'leaf'|'stuck'|'split', info); a leaf's info = (class, margin above TAU at the cheap setting)."""
        if symmetry_empty(lo, hi):
            return "empty", None
        if so.lam_max_box(np.cos(hi), np.cos(lo), KK) < -1e-12:
            return "empty", None
        GF = so.gram_from_angles(lo, KK)
        if np.linalg.eigvalsh(GF)[0] < 1e-12:
            GF = raise_floor(GF, KK)
            if GF is None:
                return "stuck", None
        rr = region_rule(lo, hi, self.U)
        if rr - 4 * DXI_HI > TAU:
            m = rr - 4 * DXI_LO - TAU
            return "leaf", ("R32" if m > 0 else "R96", m)
        aF = so.angles_of(GF, KK)
        minors = [np.linalg.det(GF[np.ix_(t, t)]) for t in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))]
        self.min_minor = min(self.min_minor, min(minors))
        val = sw.psi_value(self.which, GF, self.U)
        a = np.minimum(aF, lo)
        ch = [table_charge(x, y) for x, y in zip(a, hi)]
        gate = bool(np.min(a) >= math.radians(TABLE_GMIN))
        if not gate:
            STATS["gmin_blocked"] += 1
        if any(c is None for c in ch):
            STATS["cover_blocked"] += 1
        ok = gate and all(c is not None for c in ch)
        charge = np.array([c if c is not None else math.inf for c in ch]) if ok else np.full(6, math.inf)
        loss = float(np.sum(charge))
        if val - DPV_HI - loss > TAU:
            STATS["min_aF_pv"] = min(STATS["min_aF_pv"], float(np.min(a)))
            m = val - DPV_LO - loss - TAU
            return "leaf", ("P48" if m > 0 else "P128", m)
        if ENCL and gate:
            lo_c, hi_c = np.cos(hi), np.cos(a)
            r = np.array([tb.rate_kgrid(self.which, sw.pair_params_mvf_sub(x, y)) for x, y in sw.pair_entry_boxes(lo_c, hi_c, KK)])
            enc = (hi - a) * np.maximum(0.0, -r)
            charge = np.minimum(charge, enc)
            loss = float(np.sum(charge))
            if val - DPV_HI - loss > TAU:
                STATS["min_aF_pv"] = min(STATS["min_aF_pv"], float(np.min(a)))
                m = val - DPV_LO - loss - TAU
                return "leaf", ("E48" if m > 0 else "E128", m)
        own = np.where(np.isfinite(charge), charge * (hi - lo) / np.maximum(hi - a, 1e-15), hi - lo)
        if np.all(own <= 0):
            own = hi - lo
        jj = int(np.argmax(own * (hi - lo > MINW)))
        if hi[jj] - lo[jj] <= MINW:
            return "stuck", None
        mid = 0.5 * (lo[jj] + hi[jj])
        h1 = hi.copy(); h1[jj] = mid
        l2 = lo.copy(); l2[jj] = mid
        return "split", [(lo, h1), (l2, hi)]


CLASSES = ("R32", "R96", "P48", "P128", "E48", "E128")

def header(mode, which):
    global TABLE
    if TABLE_PATH:
        if not TABLE_GMIN == TABLE_GMIN:
            raise SystemExit("SMALL55B_TABLE_GMIN is required with a table (the GMIN its tau-floor assumed)")
        TABLE = load_table(TABLE_PATH)
    print(f"# small55b_count {mode} {which}   CONTENT-HASH {content_hash()}   (sha256[:16] of small55b_count.py + small55b_table.py + small55_wall_v2.py + smallpave_onesided.py)")
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit).  FLOAT PROBE, not a bound.  Lane small55b.")
    if TABLE:
        print(f"# rate TABLE {TABLE_PATH}: {len(TABLE)} cells covering [{math.degrees(TABLE[0][0]):.2f}, {math.degrees(TABLE[-1][1]):.2f}] deg, values {min(v for _,_,v in TABLE):+.4f} .. {max(v for _,_,v in TABLE):+.4f} M/rad; tau-floor GMIN {TABLE_GMIN} deg")
    print(f"HELD (rule 19): d = {D}, k = {KK}, gamma0 = {math.degrees(GAM0):.5f} deg; functional {which}; NDIR = {NDIR} (CRN MC point values, seed 20261011); TAU = {TAU} M;"
          f" kernel losses DPV = {DPV_LO} (Psi_B, 49 nodes) / {DPV_HI} (129 nodes, [E]), DXI = {DXI_LO} (Xi', 33 nodes) / {DXI_HI} (97 nodes);"
          f" NODES = {NODES}; MINW = {math.degrees(MINW)} deg; symmetry = {SYM}; PSD raise = raise_floor (entries capped at {RAISE_FLOOR_COS}: no raised angle below gamma0; ascent step {so.RAISE_STEP} or blend with the gamma0 cluster, smaller drop);"
          f" region rule = rule' (Theorem C_3, Xi' + Lambda), 3-code rates on sound parameters (mvf ∩ tau_direct on 8^{SUB3} sub-boxes), x-bracket, kernel grid NX = {sw.NX};"
          f" table charge = integral of max(0,-c) with coverage REFUSAL; GMIN gate at PV leaves; per-box enclosure at PV leaves = {'ON (mvf-sub, x-bracket, NX = ' + str(sw.NX) + ')' if ENCL else 'OFF (table only)'}.")
    print(f"TESTED, IN WORDS: a box is a REGION leaf when rule'(box) - 4 DXI > TAU; a PV leaf when {which}(F) - DPV - sum_ij int_[gF,hi] max(0,-c) > TAU"
          f" (all of F's angles >= GMIN, table covering); classes by the cheap/expensive node count.")
    disch = lambda v, loss: v - loss > TAU
    assert disch(TAU + 0.01, 0.0) and not disch(TAU - 0.01, 0.0) and not disch(0.5, 0.5), "orientation gate"
    if TABLE:
        tc = table_charge(TABLE[0][0], TABLE[0][1])
        assert tc is not None and abs(tc - (TABLE[0][1] - TABLE[0][0]) * max(0.0, -TABLE[0][2])) < 1e-12
        assert table_charge(TABLE[0][0] - 0.01, TABLE[0][1]) is None, "coverage gate"
    print("ORIENTATION GATE: disch(TAU+0.01, 0) = True, disch(TAU-0.01, 0) = False, disch(0.5, 0.5) = False; COVERAGE GATE: an interval reaching 0.57 deg below the table refused -- passed")


def root():
    return (np.full(6, GAM0), np.full(6, math.pi))


def stats_line():
    return (f"min angle of F at PV leaves {math.degrees(STATS['min_aF_pv']):.3f} deg (GMIN gate {TABLE_GMIN}); PV attempts blocked by GMIN {STATS['gmin_blocked']}, by coverage {STATS['cover_blocked']};"
            f" smallest 3x3 corner minor {STATS['min_tri_det']:.4f} (region triples)")


SHARD = os.environ.get("SMALL55B_SHARD")                  # "i/n": this process runs frontier subtrees j with j % n == i
FRONTIER = int(os.environ.get("SMALL55B_FRONTIER", "256"))

def frontier(T, n_min):
    """the tree expanded breadth-first from the root until >= n_min open nodes: (open nodes in a fixed order, and the
    counts of the nodes decided on the way, which shard 0 alone reports so the shards sum to the whole tree)."""
    level = [root()]; done = []
    while level and len(level) < n_min:
        nxt = []
        for lo, hi in level:
            kind, info = T.evaluate(lo, hi)
            if kind == "split":
                nxt.extend(info); done.append(("split", None))
            else:
                done.append((kind, info))
        level = nxt
    return level, done


def mode_count(which):
    header("count", which)
    T = Tree(which)
    nodes = empty = stuck = 0
    cnt = {c: 0 for c in CLASSES}
    marg = {c: [] for c in CLASSES}
    if SHARD:
        si, sn = [int(v) for v in SHARD.split("/")]
        front, done = frontier(T, FRONTIER)
        stack = [b for j, b in enumerate(front) if j % sn == si][::-1]
        print(f"SHARD {si}/{sn}: frontier of {len(front)} open nodes (BFS to >= {FRONTIER}); this shard runs {len(stack)} subtrees;"
              f" the {len(done)} nodes evaluated above the frontier are counted by shard 0 only")
        if si == 0:
            for kind, info in done:
                nodes += 1
                if kind == "split": pass
                elif kind == "empty": empty += 1
                elif kind == "stuck": stuck += 1
                else: cnt[info[0]] += 1; marg[info[0]].append(info[1])
    else:
        stack = [root()]
    while stack and nodes < NODES:
        lo, hi = stack.pop()
        nodes += 1
        kind, info = T.evaluate(lo, hi)
        if kind == "empty": empty += 1
        elif kind == "stuck": stuck += 1
        elif kind == "leaf":
            cnt[info[0]] += 1; marg[info[0]].append(info[1])
        else:
            stack.extend(info)
        if nodes % 2000 == 0:
            print(f"  progress: nodes {nodes} " + " ".join(f"{c} {cnt[c]}" for c in CLASSES) + f" empty {empty} stuck {stuck} open {len(stack)}", flush=True)
    pv = cnt["P48"] + cnt["P128"] + cnt["E48"] + cnt["E128"]; rg = cnt["R32"] + cnt["R96"]
    print(f"RESULT count {which}: nodes {nodes}  POINT-VALUE leaves {pv} (P48 {cnt['P48']}, P128 {cnt['P128']}, E48 {cnt['E48']}, E128 {cnt['E128']})"
          f"  REGION leaves {rg} (R32 {cnt['R32']}, R96 {cnt['R96']})  empty {empty}  stuck {stuck}  open (budget) {len(stack)}")
    print("  " + stats_line() + f"; smallest 3x3 minor of PV corners {T.min_minor:.4f}")
    for c in CLASSES:
        if marg[c]:
            m = np.array(marg[c])
            print(f"  margin over TAU at the cheap node count, class {c}: min {m.min():+.4f} median {np.median(m):+.4f}")
    print("# TERMINAL RECORD: " + ("done" if not stack else "BUDGET-EXHAUSTED (partial count)"))


def mode_estimate(which):
    header("estimate", which)
    ndives = int(os.environ.get("SMALL55B_DIVES", "600"))
    T = Tree(which)
    rng = np.random.default_rng(20261011 + 99)
    keys = ("nodes", "empty", "stuck") + CLASSES
    est = {k: [] for k in keys}
    for dv in range(ndives):
        lo, hi = root()
        wgt, tot = 1.0, 0.0
        while True:
            tot += wgt
            kind, info = T.evaluate(lo, hi)
            if kind != "split":
                for k in keys[1:]:
                    hit = (k == kind) or (kind == "leaf" and k == info[0])
                    est[k].append(wgt if hit else 0.0)
                break
            lo, hi = info[int(rng.integers(2))]
            wgt *= 2.0
        est["nodes"].append(tot)
        if (dv + 1) % 50 == 0:
            f = lambda k: np.array(est[k])
            pv = f("P48") + f("P128") + f("E48") + f("E128"); rg = f("R32") + f("R96")
            print(f"  after {dv+1} dives: nodes {f('nodes').mean():.3e} ({f('nodes').std()/math.sqrt(dv+1):.1e})  PV leaves {pv.mean():.3e} ({pv.std()/math.sqrt(dv+1):.1e})"
                  f"  region leaves {rg.mean():.3e} ({rg.std()/math.sqrt(dv+1):.1e})", flush=True)
    for k in keys:
        a = np.array(est[k])
        print(f"  KNUTH ESTIMATE {k:6s}: mean {a.mean():.3e}   (sd of mean {a.std()/math.sqrt(len(a)):.2e}, {len(a)} dives)")
    f = lambda k: np.array(est[k])
    pv = f("P48") + f("P128") + f("E48") + f("E128"); rg = f("R32") + f("R96")
    print("  " + stats_line())
    print(f"RESULT estimate {which}: nodes {f('nodes').mean():.3e}  PV leaves {pv.mean():.3e}  region leaves {rg.mean():.3e}  (Knuth, {ndives} dives)")
    print("# TERMINAL RECORD: done")


if __name__ == "__main__":
    mode = sys.argv[1]
    which = sys.argv[2] if len(sys.argv) > 2 else "PsiB"
    {"count": mode_count, "estimate": mode_estimate}[mode](which)
