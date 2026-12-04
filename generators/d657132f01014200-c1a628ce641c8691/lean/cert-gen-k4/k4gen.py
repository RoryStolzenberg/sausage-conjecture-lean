#!/usr/bin/env python3
r"""k4gen.py -- lane k4gen (B5 of lean/plans/smallk4.md): the certificate generator of lem:small at k = 4.

STATUS: LIVE -- generator of lane k4gen (2026-10-12). Registry shard
chain/registry.d/k4-certificate-generator--k4gen.md. Plan: lean/plans/smallk4.md sec 16.

WHAT IT CERTIFIES (positivity, B6 decided 2026-10-12): for d = 5, 6, 7 and every unit 4-tuple e of
S^{d-1} with pairwise angles >= gamma0 = arccos(3/4),  2^-48 <= Mnear d (image e) 2  (so 𝔐(E, 2) > 0),
through K4Sound.k4_floor_of_tree: ONE box tree over the six pair angles serves all three d.

PIPELINE (each phase writes JSON under lean/cert-gen-k4/work/; the oracle is k4oracle.lean, the SAME
checker definitions run by the Lean interpreter, so every shipped check is known to pass before the
kernel sees it, and node claims are the evaluator's own enclosures):
  tree    rebuild leank4's DFS tree (lean/research/leank4/k4_count.py, its split rule) from the leaf
          dump, on DYADIC boxes (root [floor(gamma0 2^48), ceil(pi 2^48)]^6, mid = (lo + hi) // 2):
          SYMM (exact), EMPTY (float witness, scaled to 2^40, checked by the oracle; a refused witness
          splits further), DISCHARGED (the dump's corner raised by DELTA off the diagonal, Cholesky
          rows rounded at 2^-48, the oracle's gramOfVecs shipped as GF; cornerChk and angLBChk
          re-checked by the oracle; a refusal re-raises with DELTA * 16).
  units   cut the tree into cover units: maximal subtrees within the WORK budget (estimated node
          evaluations), <= EMPTY_MAX inline EMPTY leaves and <= EXT_MAX ext boxes per cover check.
  select  per unit: partitions of the charge (pieces equidistributed in sqrt|qhat'| below pi/2,
          one piece above), then the grid N per leaf from the EXACT bracket (oracle lowerOf on the
          grid's node enclosures, the C/N fit of two grids, then verified); a leaf that fails at
          N = NMAX_GRID is split by the same rule and its children handled as new nodes; finally
          every check the unit will state is evaluated by the oracle and must be true.
  emit    the unit's Lean modules (K4Cert.U<k>: data and decide checks; K4Sem.U<k>: the semantic
          glue), the shared grid module K4Grid (merged master weights, exact integer sums), the top.
WORK BUDGETS (rule 5): every search is bounded by counts (tries, depth, pieces), never by time.
Run with python3 -u from math/ or anywhere.
"""
import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
MATH = os.path.dirname(LEAN)
WORK = os.path.join(HERE, "work")
ROWS = os.path.join(HERE, "rows")
KC_DIR = os.path.join(LEAN, "research", "leank4")
sys.path.insert(0, KC_DIR)
import k4_count as KC  # noqa: E402  (read-only: Rate, empty_witness, gram_from_cos, raise_to_psd)

P = 48
T = 1 << P
SL = 24
ETA = T // 10000                  # <f_i, f_j> <= 1 - ETA / 2^48 at every corner (cornerChk)
FLOOR = 1                         # positivity: every box shows 𝔐 >= 2^-48
V_SCALE = 1 << 40                 # EMPTY witnesses: unit float v scaled to integers
DELTA0 = 2.0 ** -40               # corner raise off the diagonal before rounding
MINW = KC.MINW
TOL = 1 << 12                     # matching the dump's float boxes to the dyadic ones (ulps of 2^-48)
NMIN_GRID, NMAX_GRID = 4, 128
EMPTY_MAX, EXT_MAX = 256, 300      # ext <= 300 keeps an upper unit's imports, and so its header, inside the first 400 lines
EPS_PAIR = 1.5e-4                 # charge: upper-Riemann excess allowed per pair (𝔐 units)
PIECES_MAX = 48
MAX_DEPTH = 80
LEAN_SLOTS = int(os.environ.get("K4_SLOTS", "2"))   # oracle processes at once (lane rule: <= 2; soak rows: 1)
NICE = os.environ.get("K4_NICE", "10")              # 10 for lane compute, 19 inside a soak row
# MemAvailable needed before each oracle launch. 16 GB for lane compute (the oracle's MemoryMax). A soak row
# sets 2 (k4row.sh): the gate has already reserved the row's PEAK_MB, the oracle's private peak is ~0.25 GB,
# and 2 GB is below the memory watcher's 3 GB stop line, so the abort fires only on a machine already stopping.
MIN_AVAIL_GB = float(os.environ.get("K4_MIN_AVAIL_GB", "16"))
PAIRS = KC.PAIRS
DS = (5, 6, 7)
WORD = {5: "five", 6: "six", 7: "seven"}
SMALL = os.path.join(LEAN, "SausageLean", "Small")


# ---------------------------------------------------------------------------------------- provenance
def sha16(paths):
    h = hashlib.sha256()
    for p in paths:
        with open(p, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def code_hash():
    """The generator plus every project-local file it imports or runs (rule 15)."""
    return sha16([os.path.abspath(__file__), os.path.join(HERE, "k4oracle.lean"), os.path.join(KC_DIR, "k4_count.py")])


# The modules the emitted K4Cert/K4Grid files import; the inputs hash covers their whole project-local import
# closure (the checkers, the evaluator, the master weights), so an edit anywhere the kernel checks run changes it.
CERT_ROOTS = ("SausageLean.Small.K4Lat", "SausageLean.Small.K4GlueDefs", "SausageLean.Small.IntLit",
              "SausageLean.Small.K4WeightMergeDefs", "SausageLean.Small.K4WeightGrid", "SausageLean.Small.K4Weight5",
              "SausageLean.Small.K4Weight6", "SausageLean.Small.K4Weight7")


def cert_closure():
    """The project-local (SausageLean.*) import closure of CERT_ROOTS, as sorted file paths."""
    seen, todo = set(), list(CERT_ROOTS)
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        with open(os.path.join(LEAN, *m.split(".")) + ".lean") as f:
            for ln in f:
                im = re.match(r"import\s+(SausageLean\.\S+)", ln)
                if im:
                    todo.append(im.group(1))
    return [os.path.join(LEAN, *m.split(".")) + ".lean" for m in sorted(seen)]


CHECKER_FILES = cert_closure()


def input_hash(extra=()):
    return sha16(CHECKER_FILES + list(extra))


# ---------------------------------------------------------------------------------------- the oracle
def mem_available_gb():
    with open("/proc/meminfo") as f:
        for line in f:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / 1048576
    return 0.0


def run_oracle(jobs, tag, slots=LEAN_SLOTS):
    """Evaluate `jobs` (command lines) with k4oracle.lean in <= slots interpreter processes; return the
    result lines in order. Refuses (raises) on a missing terminal line or a wrong line count."""
    if not jobs:
        return []
    od = os.path.join(WORK, "oracle")
    os.makedirs(od, exist_ok=True)
    k = max(1, min(slots, (len(jobs) + 1999) // 2000))
    parts = [jobs[i * len(jobs) // k:(i + 1) * len(jobs) // k] for i in range(k)]
    procs = []
    for i, part in enumerate(parts):
        inp = os.path.join(od, f"{tag}_{i}.in")
        out = os.path.join(od, f"{tag}_{i}.out")
        with open(inp, "w") as f:
            f.write("\n".join(part) + "\n")
        if os.path.exists(out):
            os.remove(out)
        avail = mem_available_gb()
        if avail < MIN_AVAIL_GB:
            raise SystemExit(f"k4gen: MemAvailable {avail:.1f} GB < {MIN_AVAIL_GB} GB (K4_MIN_AVAIL_GB), "
                             f"not launching the oracle")
        env = dict(os.environ, K4_ORACLE_IN=inp, K4_ORACLE_OUT=out)
        cmd = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=16G", "-p", "MemorySwapMax=0",
               "nice", "-n", NICE, "lake", "env", "lean", os.path.join(HERE, "k4oracle.lean")]
        log = open(os.path.join(od, f"{tag}_{i}.log"), "w")
        procs.append((subprocess.Popen(cmd, cwd=LEAN, env=env, stdout=log, stderr=subprocess.STDOUT), out, len(part), log))
    res = []
    for pr, out, n, log in procs:
        rc = pr.wait()
        log.close()
        with open(out) as f:
            lines = f.read().split("\n")
        while lines and lines[-1] == "":
            lines.pop()
        if rc != 0 or not lines or lines[-1] != "# ORACLE-DONE" or len(lines) != n + 1:
            raise SystemExit(f"k4gen: oracle run {out} failed (rc {rc}, {len(lines)} lines for {n} jobs)")
        if any(l == "ERR" for l in lines[:-1]):
            raise SystemExit(f"k4gen: oracle run {out}: a malformed job (ERR)")
        res.extend(lines[:-1])
    return res


def J(*xs):
    return " ".join(str(int(x)) for x in xs)


def lp(xs):
    return [len(xs)] + list(xs)


def lpp(ps):
    out = [len(ps)]
    for a, b in ps:
        out += [a, b]
    return out


# ---------------------------------------------------------------------------------------- exact roots
def root_box():
    import mpmath
    mpmath.mp.prec = 200
    g0 = mpmath.acos(mpmath.mpf(3) / 4) * T
    lo = int(mpmath.floor(g0))
    hi = int(mpmath.ceil(mpmath.pi * T))
    assert lo < g0 and hi > mpmath.pi * T
    return [lo] * 6, [hi] * 6


def symm(lo, hi):
    l, m = lo[0], lo[1]
    return any(l > hi[q] for q in range(1, 6)) or any(m > hi[q] for q in (2, 3, 4))


# ---------------------------------------------------------------------------------------- the charge
def K_of(d):
    return KC.K_of(d)


def qhat_f(d, g):
    c = math.cos(g)
    x = 2 * c / (1 + c) if c > 0 else 0.0
    K = K_of(d)
    return ((2 - K) + K * x ** (d / 2)) / (2 * math.pi)


def qint(d, g0, g1, n=64):
    """int_{g0}^{g1} qhat_d, Gauss-Legendre on n nodes, split at pi/2 (the kink)."""
    xs, ws = np.polynomial.legendre.leggauss(n)
    tot = 0.0
    cuts = [g0] + ([math.pi / 2] if g0 < math.pi / 2 < g1 else []) + [g1]
    for a, b in zip(cuts[:-1], cuts[1:]):
        if b > a:
            m, h = 0.5 * (a + b), 0.5 * (b - a)
            tot += h * sum(w * qhat_f(d, m + h * x) for x, w in zip(xs, ws))
    return tot


HALF_PI_UP = None


def partition(a_int, hi_int, m):
    """g_1 .. g_m' (ending exactly at hi): m pieces on [a, min(hi, pi/2)] equidistributed in
    sqrt|qhat_5'|, then one piece to hi if hi > pi/2 (qhat is constant there)."""
    global HALF_PI_UP
    if HALF_PI_UP is None:
        HALF_PI_UP = math.ceil(math.pi / 2 * T) + 2
    top = min(hi_int, HALF_PI_UP)
    pts = []
    if top > a_int:
        g0, g1 = a_int / T, top / T
        xs = np.linspace(g0, g1, 257)
        dq = np.abs(np.gradient([qhat_f(5, x) for x in xs], xs))
        w = np.sqrt(dq) + 1e-6
        cum = np.concatenate([[0.0], np.cumsum(0.5 * (w[1:] + w[:-1]) * np.diff(xs))])
        for k in range(1, m):
            g = float(np.interp(k / m * cum[-1], cum, xs))
            gi = int(round(g * T))
            if pts and gi <= pts[-1]:
                continue
            if a_int < gi < top:
                pts.append(gi)
        pts.append(top)
    if hi_int > top or not pts:
        pts.append(hi_int)
    return pts


def riemann_excess(d, a_int, pts):
    g0 = a_int / T
    s = 0.0
    for g in pts:
        s += (g / T - g0) * qhat_f(d, g0)
        g0 = g / T
    return s - qint(d, a_int / T, pts[-1] / T)


def choose_parts(a, hi):
    parts, excess = [], []
    for q in range(6):
        m = 1
        while True:
            pts = partition(a[q], hi[q], m)
            ex = max(riemann_excess(d, a[q], pts) for d in DS)
            if ex <= EPS_PAIR or m >= PIECES_MAX:
                break
            m = min(PIECES_MAX, max(m + 1, int(m * 1.3)))
        parts.append(pts)
        excess.append(ex)
    return parts, excess


# ---------------------------------------------------------------------------------------- master grid
def read_def(path, name):
    s = open(path).read()
    m = re.search(r'int_(?:pair_)?list_def ' + re.escape(name) + r' := "([^"]*)"', s)
    if m is None:
        raise SystemExit(f"k4gen: no {name} in {path}")
    return [int(t) for t in m.group(1).split()]


def load_master():
    M = read_def(os.path.join(SMALL, "K4WeightGrid.lean"), "musMaster")
    W = {}
    for d in DS:
        f = os.path.join(SMALL, f"K4Weight{d}.lean")
        wp = read_def(f, f"Wp{WORD[d]}")
        wm = read_def(f, f"Wm{WORD[d]}")
        W[d] = ([(wp[2 * i], wp[2 * i + 1]) for i in range(len(wp) // 2)],
                [(wm[2 * i], wm[2 * i + 1]) for i in range(len(wm) // 2)])
        assert len(W[d][0]) == len(M) == len(W[d][1]) == 130
    return M, W


def grid_idx(N):
    """The box grid G_N: master nodes round(k 128 / N), k = 0..N, then node 129 (mu = 4), then the end 130."""
    sub = sorted(set(int(round(k * 128 / N)) for k in range(N + 1)))
    return sub + [129, 130]


def merged(WM, idx):
    return [(sum(WM[m][0] for m in range(idx[a], idx[a + 1])), sum(WM[m][1] for m in range(idx[a], idx[a + 1])))
            for a in range(len(idx) - 1)]


class Grids:
    def __init__(self):
        self.M, self.W = load_master()
        self.cache = {}

    def get(self, N):
        if N not in self.cache:
            idx = grid_idx(N)
            mus = [self.M[i] for i in idx[:-1]]
            w = {d: (merged(self.W[d][0], idx), merged(self.W[d][1], idx)) for d in DS}
            self.cache[N] = (idx, mus, w)
        return self.cache[N]


# ---------------------------------------------------------------------------------------- phase T
def split_child(lo, hi, q, mid):
    h1 = list(hi); h1[q] = mid
    l2 = list(lo); l2[q] = mid
    return (list(lo), h1), (l2, list(hi))


class SplitRule:
    def __init__(self):
        self.rate = {d: KC.Rate(d) for d in DS}

    def cands(self, lo, hi):
        lf, hf = np.array(lo) / T, np.array(hi) / T
        out = []
        for d in DS:
            own = self.rate[d].Q(lf, hf) * (hf - lf > MINW)
            if np.max(own) > 0:
                q = int(np.argmax(own))
                if q not in out:
                    out.append(q)
        return out


def float_witness(lo, hi):
    clo, chi = np.cos(np.array(hi) / T), np.cos(np.array(lo) / T)
    v = KC.empty_witness(clo, chi)
    if v is None:
        return None
    v = v / np.max(np.abs(v))
    return [int(round(x * V_SCALE)) for x in v]


def corner_X(Gt, delta):
    """Integer rows (scale 2^48) of a 4-frame realising cosines Gt raised by delta off the diagonal."""
    G = Gt + delta * (np.ones((4, 4)) - np.eye(4))
    w = np.linalg.eigvalsh(G)[0]
    if w <= 1e-13:
        return None
    L = np.linalg.cholesky(G)
    X = L / np.linalg.norm(L, axis=1)[:, None]
    return [int(round(v * T)) for v in X.flatten()]


def corner_target(lo, Xd):
    """The cosines to realise: the dump's corner (already raised to PSD by k4_count) or cos(lo)."""
    if Xd is not None:
        G = Xd @ Xd.T
    else:
        G = KC.gram_from_cos(np.cos(np.array(lo) / T))
        if np.linalg.eigvalsh(G)[0] < 1e-9:
            G = KC.raise_to_psd(np.cos(np.array(lo) / T))
            if G is None:
                return None
    c = np.cos(np.array(lo) / T)
    for qi, (i, j) in enumerate(PAIRS):            # never below cos(lo) (rounding of the dump's floats)
        v = max(G[i, j], c[qi])
        G[i, j] = G[j, i] = v
    np.fill_diagonal(G, 1.0)
    return G


def angle_lb(gf_hi):
    return [int(math.floor((math.acos(min(1.0, h / T)) - 2.0 ** -38) * T)) for h in gf_hi]


def make_corners(leaves, tag):
    """leaves: list of dicts with lo, Xd (float corner or None). Adds X, GF, a; returns refused ones."""
    pend = list(range(len(leaves)))
    for L in leaves:
        L["delta"] = DELTA0
        L["Gt"] = corner_target(L["lo"], L.get("Xd"))
    rnd = 0
    while pend and rnd < 6:
        jobs, ok = [], []
        for i in pend:
            L = leaves[i]
            X = corner_X(L["Gt"], L["delta"]) if L["Gt"] is not None else None
            if X is None:
                continue
            L["X"] = X
            jobs.append("GRAM " + J(*X))
            ok.append(i)
        res = run_oracle(jobs, f"{tag}_gram{rnd}")
        jobs2, ok2 = [], []
        for i, r in zip(ok, res):
            if r == "N":
                continue
            gf = [int(t) for t in r.split()]
            L = leaves[i]
            L["GF"] = gf
            L["a"] = angle_lb(gf[1::2])
            jobs2.append("CORNER " + J(ETA, *gf, *L["lo"]))
            jobs2.append("ANGLB " + J(*gf, *L["a"]))
            ok2.append(i)
        res2 = run_oracle(jobs2, f"{tag}_corner{rnd}")
        done = set()
        for k, i in enumerate(ok2):
            if res2[2 * k] == "1" and res2[2 * k + 1] == "1":
                done.add(i)
        pend = [i for i in pend if i not in done]
        for i in pend:
            leaves[i]["delta"] *= 16
        rnd += 1
    for L in leaves:
        L.pop("Gt", None)
    return pend


def phase_tree(args):
    z = np.load(args.dump)
    dump = {k: np.array(z[k]) for k in z.files}          # one decompression per array
    dlo, dhi = dump["lo"] * T, dump["hi"] * T
    rule = SplitRule()
    lo0, hi0 = root_box()
    nodes = []

    def new(lo, hi, depth):
        nodes.append(dict(id=len(nodes), lo=lo, hi=hi, depth=depth))
        return len(nodes) - 1

    def clean(ids, q, mid):
        if len(ids) == 0:
            return True
        left = dhi[ids, q] <= mid + TOL
        right = dlo[ids, q] >= mid - TOL
        return bool(np.all(left ^ right))

    stats = dict(nonstandard_split=0, empty_refused=0, forced_split=0)
    work = [(new(lo0, hi0, 0), np.arange(len(dump["N"])), False)]
    while True:
        pend_empty = []
        while work:
            nid, ids, forced = work.pop()
            n = nodes[nid]
            lo, hi = n["lo"], n["hi"]
            if n["depth"] > MAX_DEPTH:
                raise SystemExit(f"k4gen tree: depth cap {MAX_DEPTH} at node {nid}")
            if symm(lo, hi):
                n["kind"] = "symm"
                continue
            if len(ids) == 1 and not forced and np.all(np.abs(dlo[ids[0]] - lo) <= TOL) and \
                    np.all(np.abs(dhi[ids[0]] - hi) <= TOL):
                n["kind"] = "leaf"
                n["dump"] = int(ids[0])
                continue
            if len(ids) == 0 and not forced:
                v = float_witness(lo, hi)
                if v is not None:
                    n["kind"] = "empty"
                    n["v"] = v
                    pend_empty.append(nid)
                    continue
            cs = rule.cands(lo, hi)
            q = next((c for c in cs if clean(ids, c, (lo[c] + hi[c]) // 2)), None)
            if q is None and len(ids):
                q = next((c for c in range(6) if hi[c] - lo[c] > 1 and clean(ids, c, (lo[c] + hi[c]) // 2)), None)
                stats["nonstandard_split"] += 1
            if q is None:
                raise SystemExit(f"k4gen tree: no split at node {nid} ({len(ids)} dumped leaves inside)")
            mid = (lo[q] + hi[q]) // 2
            (l1, h1), (l2, h2) = split_child(lo, hi, q, mid)
            n.update(kind="split", q=q, mid=mid)
            left = ids[dhi[ids, q] <= mid + TOL] if len(ids) else ids
            right = ids[dlo[ids, q] >= mid - TOL] if len(ids) else ids
            a, b = new(l1, h1, n["depth"] + 1), new(l2, h2, n["depth"] + 1)
            n["kids"] = [a, b]
            work.append((b, right, False))
            work.append((a, left, False))
        if not pend_empty:
            break
        res = run_oracle(["EMPTY " + J(*nodes[i]["lo"], *nodes[i]["hi"], *nodes[i]["v"]) for i in pend_empty], "tree_empty")
        for i, r in zip(pend_empty, res):
            if r != "1":
                stats["empty_refused"] += 1
                nodes[i].pop("v")
                work.append((i, np.arange(0), True))
        print(f"  empty round: {len(pend_empty)} checked, {stats['empty_refused']} refused so far", flush=True)
    # symm leaves re-checked by the oracle (they are exact integer comparisons here as there)
    sy = [n for n in nodes if n["kind"] == "symm"]
    res = run_oracle(["SYMM " + J(*n["lo"], *n["hi"]) for n in sy], "tree_symm")
    assert all(r == "1" for r in res), "k4gen tree: a SYMM leaf the oracle refuses"
    leaves = [n for n in nodes if n["kind"] == "leaf"]
    found = sorted(n["dump"] for n in leaves)
    if found != list(range(len(dump["N"]))):
        raise SystemExit(f"k4gen tree: {len(found)} dumped leaves matched of {len(dump['N'])}")
    for n in leaves:
        n["Xd"] = dump["X"][n["dump"]]
        n["Nd"] = int(dump["N"][n["dump"]])
        n["availd"] = [float(x) for x in dump["avail"][n["dump"]]]
    refused = make_corners(leaves, "tree")
    if refused:
        raise SystemExit(f"k4gen tree: {len(refused)} corners refused after 6 raises")
    for n in leaves:
        n.pop("Xd")
    kinds = {k: sum(1 for n in nodes if n["kind"] == k) for k in ("split", "symm", "empty", "leaf")}
    out = dict(generator="k4gen.py", code_hash=code_hash(), input_hash=input_hash([args.dump]),
               dump=os.path.relpath(args.dump, MATH), root=[lo0, hi0], P=P, ETA=ETA, V_SCALE=V_SCALE,
               DELTA0=DELTA0, TOL=TOL, MINW_deg=math.degrees(MINW), counts=kinds, stats=stats,
               max_depth=max(n["depth"] for n in nodes), nodes=nodes)
    os.makedirs(WORK, exist_ok=True)
    path = os.path.join(WORK, f"tree_{args.tag}.json")
    with open(path + ".tmp", "w") as f:
        json.dump(out, f)
    os.replace(path + ".tmp", path)
    print(f"k4gen tree: {kinds}, stats {stats}, depth {out['max_depth']} -> {path}")


# ---------------------------------------------------------------------------------------- phase C
def node_cost(n):
    return 4 * (max(NMIN_GRID, n.get("Nd", 16)) + 2) if n["kind"] == "leaf" else 0


def phase_units(args):
    tr = json.load(open(os.path.join(WORK, f"tree_{args.tag}.json")))
    nodes = tr["nodes"]
    unit_of = {}          # unit root node id -> unit index
    collapsed = set()     # node ids that are unit roots (ext leaves of their parent unit)

    def stats(nid):
        """(cost, empties, ext) of the subtree as its parent unit would see it, collapsed units = 1 ext."""
        st = []
        order = []
        stack = [nid]
        while stack:
            v = stack.pop()
            order.append(v)
            if nodes[v]["kind"] == "split" and v not in collapsed:
                stack.extend(nodes[v]["kids"])
        S = {}
        for v in reversed(order):
            n = nodes[v]
            if v in collapsed:
                S[v] = (0, 0, 1)
            elif n["kind"] == "split":
                a, b = (S[k] for k in n["kids"])
                S[v] = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
            elif n["kind"] == "leaf":
                S[v] = (node_cost(n), 0, 1)
            elif n["kind"] == "empty":
                S[v] = (0, 1, 0)
            else:
                S[v] = (0, 0, 0)
        return S

    root = 0
    rounds = 0
    while root not in collapsed:
        S = stats(root)
        fits = {v: s[0] <= args.budget and s[1] <= EMPTY_MAX and s[2] <= EXT_MAX for v, s in S.items()}
        # maximal fitting internal nodes (not collapsed), top-down
        stack, cut = [root], []
        while stack:
            v = stack.pop()
            if v in collapsed or nodes[v]["kind"] != "split":
                continue
            if fits[v]:
                cut.append(v)
            else:
                stack.extend(nodes[v]["kids"])
        if not cut:
            raise SystemExit("k4gen units: no fitting subtree (raise EMPTY_MAX/EXT_MAX or the budget)")
        for v in cut:
            unit_of[v] = len(unit_of)
            collapsed.add(v)
        rounds += 1
    units = []
    for v, k in sorted(unit_of.items(), key=lambda t: t[1]):
        leaves, kids_u, empties, symms = [], [], 0, 0
        stack = [v]
        first = True
        while stack:
            x = stack.pop()
            if x in collapsed and not first:
                kids_u.append(unit_of[x])
                continue
            first = False
            n = nodes[x]
            if n["kind"] == "split":
                stack.extend(n["kids"])
            elif n["kind"] == "leaf":
                leaves.append(x)
            elif n["kind"] == "empty":
                empties += 1
            else:
                symms += 1
        units.append(dict(unit=k, root=v, leaves=sorted(leaves), child_units=sorted(kids_u), empties=empties,
                          symms=symms, est_node_evals=sum(node_cost(nodes[x]) for x in leaves)))
    out = dict(generator="k4gen.py", code_hash=code_hash(), tree=f"tree_{args.tag}.json", budget=args.budget,
               EMPTY_MAX=EMPTY_MAX, EXT_MAX=EXT_MAX, rounds=rounds, top=unit_of[root], units=units)
    path = os.path.join(WORK, f"units_{args.tag}.json")
    with open(path + ".tmp", "w") as f:
        json.dump(out, f)
    os.replace(path + ".tmp", path)
    nl = [len(u["leaves"]) for u in units]
    ev = [u["est_node_evals"] for u in units]
    print(f"k4gen units: {len(units)} units in {rounds} rounds (top U{out['top']}); leaves/unit max {max(nl)}, "
          f"est node evals/unit max {max(ev)} median {int(np.median([e for e in ev if e]) if any(ev) else 0)}; "
          f"units with discharged leaves {sum(1 for x in nl if x)} -> {path}")


# ---------------------------------------------------------------------------------------- phase S
def unit_subtree(nodes, u, unit_roots):
    """Prefix-order node ids of unit u's own tree (child unit roots are ext leaves)."""
    out, stack = [], [u["root"]]
    first = True
    while stack:
        x = stack.pop()
        out.append(x)
        if x in unit_roots and not first:
            continue
        first = False
        if nodes[x]["kind"] == "split":
            a, b = nodes[x]["kids"]
            stack.append(b)
            stack.append(a)
    return out


def eval_grids(leaves, Ns, grids, tag):
    """For each (leaf, N): node enclosures of the 4 cells on G_N, then lowerOf per d. Returns
    {(li, N): dict(claims, lower{d}, bad)}."""
    jobs, keys = [], []
    for li, N in Ns:
        L = leaves[li]
        idx, mus, w = grids.get(N)
        for i in range(4):
            jobs.append("NODES " + J(i, *L["GF"], *lp(mus)))
            keys.append((li, N, i))
    res = run_oracle(jobs, tag + "_nodes")
    got = {}
    for (li, N, i), r in zip(keys, res):
        t = [int(x) for x in r.split()]
        cl = [(t[3 * k], t[3 * k + 1]) for k in range(len(t) // 3)]
        bad = sum(1 for k in range(len(t) // 3) if t[3 * k + 2] != 1)
        g = got.setdefault((li, N), dict(claims=[None] * 4, bad=0))
        g["claims"][i] = cl
        g["bad"] += bad
    jobs, keys = [], []
    for (li, N), g in got.items():
        idx, mus, w = grids.get(N)
        for d in DS:
            wp, wm = w[d]
            jobs.append("LOWER " + J(*lpp(g["claims"][0]), *lpp(g["claims"][1]), *lpp(g["claims"][2]),
                                     *lpp(g["claims"][3]), *lpp(wp), *lpp(wm)))
            keys.append((li, N, d))
    res = run_oracle(jobs, tag + "_lower")
    for (li, N, d), r in zip(keys, res):
        got[(li, N)].setdefault("lower", {})[d] = None if r == "N" else int(r)
    return got


def passes(m):
    """A box passes when lower - charge - floor >= 0 (an absent value is a failure, never a number)."""
    return m is not None and m >= 0


def margin_of(L, g):
    if g["bad"] or any(g["lower"][d] is None for d in DS):
        return None
    return min(g["lower"][d] - L["loss"][d] - FLOOR for d in DS)


def charge(leaves, tag):
    jobs = []
    for L in leaves:
        L["parts"], L["excess"] = choose_parts(L["a"], L["hi"])
        for d in DS:
            pl = []
            for q in range(6):
                pl += lp(L["parts"][q])
            jobs.append("LOSS " + J(d, *L["hi"], *L["a"], *pl))
    res = run_oracle(jobs, tag + "_loss")
    for k, L in enumerate(leaves):
        L["loss"] = {d: (None if res[3 * k + j] == "N" else int(res[3 * k + j])) for j, d in enumerate(DS)}
        if any(v is None for v in L["loss"].values()):
            raise SystemExit("k4gen select: lossAll refused a shipped partition")


def select_N(leaves, grids, tag):
    """Grid N per leaf from the exact bracket. Sets L['N'], L['claims'], L['lower'], L['margin'] or
    L['fail'] (no passing grid up to NMAX_GRID)."""
    tried = {li: {} for li in range(len(leaves))}

    def run(pairs, k):
        pairs = [(li, N) for li, N in pairs if N not in tried[li]]
        got = eval_grids(leaves, pairs, grids, f"{tag}_r{k}")
        for (li, N), g in got.items():
            tried[li][N] = g

    first = [(li, min(NMAX_GRID, max(NMIN_GRID, L.get("Nd", 16)))) for li, L in enumerate(leaves)]
    run(first, 0)
    second = []
    for li, N in first:
        m = margin_of(leaves[li], tried[li][N])
        N2 = max(NMIN_GRID, int(round(N * 0.6))) if (m is not None and m >= 0) else min(NMAX_GRID, 2 * N)
        if N2 != N:
            second.append((li, N2))
    run(second, 1)
    for k in range(2, 7):
        nxt = []
        for li, L in enumerate(leaves):
            ok = [N for N, g in tried[li].items() if passes(margin_of(L, g))]
            best = min(ok) if ok else None
            # C/N fit on the two smallest-N evaluations with all lowers present
            ev = sorted((N, g) for N, g in tried[li].items() if g["bad"] == 0)
            guess = None
            if len(ev) >= 2:
                (N1, g1), (N2, g2) = ev[0], ev[-1]
                need = 0
                for d in DS:
                    y1, y2 = g1["lower"][d], g2["lower"][d]
                    if y1 is None or y2 is None or N1 == N2:
                        continue
                    C = (y2 - y1) / (1.0 / N1 - 1.0 / N2)
                    Mx = y2 + C / N2
                    room = Mx - L["loss"][d] - FLOOR
                    if C > 0 and room > 0:
                        need = max(need, math.ceil(C * 1.02 / room))
                    elif room <= 0:
                        need = NMAX_GRID + 1
                guess = max(NMIN_GRID, need)
            if guess is None:
                cand = None if best is not None else (min(NMAX_GRID, 2 * max(tried[li])) if max(tried[li]) < NMAX_GRID else None)
            elif best is not None and guess >= best:
                cand = None
            elif guess > NMAX_GRID:
                cand = NMAX_GRID if NMAX_GRID not in tried[li] else None
            else:
                cand = guess
                while cand in tried[li] and cand < (best or NMAX_GRID + 1):
                    ok_c = passes(margin_of(L, tried[li][cand]))
                    if ok_c:
                        break
                    cand += max(1, cand // 10)
                if cand in tried[li] or cand > NMAX_GRID or (best is not None and cand >= best):
                    cand = None
            if cand is not None:
                nxt.append((li, cand))
        if not nxt:
            break
        run(nxt, k)
    for li, L in enumerate(leaves):
        ok = [N for N, g in tried[li].items() if passes(margin_of(L, g))]
        L["tried"] = sorted(tried[li])
        if not ok:
            L["fail"] = True
            best = max(tried[li], key=lambda N: (margin_of(L, tried[li][N]) if margin_of(L, tried[li][N]) is not None else -1e30))
            g = tried[li][best]
            L["fail_info"] = dict(N=best, bad=g["bad"], lower=g.get("lower"), loss=L["loss"])
            continue
        N = min(ok)
        g = tried[li][N]
        L.update(N=N, claims=g["claims"], lower=g["lower"], margin={d: g["lower"][d] - L["loss"][d] for d in DS})


def refine_failed(failed, local, next_id, rule, stats, tag):
    """Split every failing box by the count's rule; children are SYMM, EMPTY (oracle-checked) or new boxes
    to discharge (corners made). Returns the new boxes."""
    new_leaves, new_empty = [], []
    for L in failed:
        stats["split_leaves"] += 1
        n = L
        cs = rule.cands(n["lo"], n["hi"])
        if not cs:
            raise SystemExit(f"k4gen select: a failing box with no split (node {n['id']})")
        q = cs[0]
        mid = (n["lo"][q] + n["hi"][q]) // 2
        kids = []
        for lo, hi in split_child(n["lo"], n["hi"], q, mid):
            c = dict(id=next_id[0], lo=lo, hi=hi, depth=n["depth"] + 1, Nd=n.get("Nd", 16), unit=n["unit"])
            next_id[0] += 1
            local[n["unit"]][c["id"]] = c
            kids.append(c["id"])
            if symm(lo, hi):
                c["kind"] = "symm"
                continue
            v = float_witness(lo, hi)
            if v is not None:
                c["kind"] = "empty"
                c["v"] = v
                new_empty.append(c)
                continue
            c["kind"] = "leaf"
            new_leaves.append(c)
        for key in ("N", "claims", "lower", "margin", "fail", "fail_info", "X", "GF", "a", "parts",
                    "excess", "loss", "tried", "delta", "Nd", "availd", "dump"):
            n.pop(key, None)
        n.update(kind="split", q=q, mid=mid, kids=kids)
    if new_empty:
        res = run_oracle(["EMPTY " + J(*c["lo"], *c["hi"], *c["v"]) for c in new_empty], f"{tag}_empty")
        for c, r in zip(new_empty, res):
            if r != "1":
                stats["empty_refused"] += 1
                c.pop("v")
                c["kind"] = "leaf"          # handled as a box to discharge; it may split again
                new_leaves.append(c)
    if new_leaves:
        refused = make_corners(new_leaves, f"{tag}_k")
        if refused:
            raise SystemExit(f"k4gen select: {len(refused)} corners refused at refined boxes")
    return new_leaves


def phase_select(args):
    """Select a BATCH of units together: every oracle run serves all the batch's boxes (an interpreter
    start costs ~7 s, as much as ~600 node evaluations)."""
    tr = json.load(open(os.path.join(WORK, f"tree_{args.tag}.json")))
    un = json.load(open(os.path.join(WORK, f"units_{args.tag}.json")))
    nodes = tr["nodes"]
    unit_roots = {u["root"] for u in un["units"]}
    grids = Grids()
    rule = SplitRule()
    todo = [int(x) for x in args.units.split(",")] if args.units else [u["unit"] for u in un["units"]]
    t0 = time.time()
    tag = f"U{todo[0]}" + (f"-{todo[-1]}x{len(todo)}" if len(todo) > 1 else "")
    local, stats, pending = {}, {}, []
    next_id = [max(n["id"] for n in nodes) + 1]
    for uk in todo:
        u = un["units"][uk]
        order = unit_subtree(nodes, u, unit_roots)
        local[uk] = {x: dict(nodes[x], unit=uk) for x in order}
        stats[uk] = dict(split_leaves=0, empty_refused=0)
        pending += [local[uk][x] for x in order if local[uk][x]["kind"] == "leaf"
                    and not (x in unit_roots and x != u["root"])]
    rounds = 0
    while pending:
        rounds += 1
        if rounds > 8:
            raise SystemExit(f"k4gen select {tag}: a box still fails after 8 refinement rounds")
        charge(pending, f"{tag}_c{rounds}")
        select_N(pending, grids, f"{tag}_s{rounds}")
        failed = [L for L in pending if L.get("fail")]
        allstats = dict(split_leaves=0, empty_refused=0)
        pending = refine_failed(failed, local, next_id, rule, allstats, f"{tag}_r{rounds}")
        for L in failed:
            stats[L["unit"]]["split_leaves"] += 1
    # the final verification of every check of every unit of the batch, in one oracle run
    jobs, spans, built = [], [], []
    for uk in todo:
        u = un["units"][uk]
        b = unit_checks(uk, u, local[uk], unit_roots, grids)
        spans.append((len(jobs), len(jobs) + len(b["jobs"])))
        jobs += b["jobs"]
        built.append(b)
    res = run_oracle(jobs, f"{tag}_verify")
    for uk, (a0, a1), b in zip(todo, spans, built):
        r = res[a0:a1]
        if any(x != "1" for x in r):
            bad = [j.split()[0] for j, x in zip(b["jobs"], r) if x != "1"]
            raise SystemExit(f"k4gen select U{uk}: {len(bad)} checks false in the final verification: {sorted(set(bad))}")
        print(write_unit(uk, un["units"][uk], local[uk], unit_roots, un, grids, dict(stats[uk], rounds=rounds), b, len(r)),
              flush=True)
    print(f"k4gen select {tag}: {len(todo)} units, {len(jobs)} checks verified true ({time.time() - t0:.0f} s, log only)")


def unit_order(local, root, unit_roots):
    out, stack, first = [], [root], True
    while stack:
        x = stack.pop()
        out.append(x)
        if x in unit_roots and not first:
            continue
        first = False
        n = local[x]
        if n["kind"] == "split":
            a, b = n["kids"]
            stack.append(b)
            stack.append(a)
    return out


def tree_code(local, root, unit_roots):
    """The prefix code of k4CoverOkL, and the ext boxes in walk order (discharged leaves: their own box;
    child units: their root box)."""
    code, ks = [], []
    for x in unit_order(local, root, unit_roots):
        n = local[x]
        if x in unit_roots and x != root:
            code.append(1)
            ks.append(("unit", x))
        elif n["kind"] == "split":
            code += [0, n["q"], n["mid"]]
        elif n["kind"] == "leaf":
            code.append(1)
            ks.append(("leaf", x))
        elif n["kind"] == "symm":
            code.append(2)
        else:
            code += [3] + n["v"]
    return code, ks


def geo_of(L):
    g = list(L["X"]) + list(L["GF"]) + list(L["a"])
    for q in range(6):
        g += lp(L["parts"][q])
    return g


def unit_checks(uk, u, local, unit_roots, grids):
    """The oracle jobs for every check unit uk will state (the cover, and per box gramInsideL, boxChkL at
    each d, nodeRunL per cell)."""
    code, ks = tree_code(local, u["root"], unit_roots)
    root = local[u["root"]]
    rootbox = root["lo"] + root["hi"]
    boxes = [local[x]["lo"] + local[x]["hi"] for kind, x in ks]
    leaves = [local[x] for kind, x in ks if kind == "leaf"]
    jobs = ["COVER " + J(*lp(code), *lp(rootbox), len(boxes), *[t for b in boxes for t in lp(b)])]
    for L in leaves:
        geo = geo_of(L)
        idx, mus, w = grids.get(L["N"])
        jobs.append("GRAMINSIDEL " + J(*lp(geo)))
        for d in DS:
            wp, wm = w[d]
            jobs.append("BOXCHKL " + J(d, ETA, *lp(L["lo"] + L["hi"]), *lp(geo), *lpp(L["claims"][0]),
                                       *lpp(L["claims"][1]), *lpp(L["claims"][2]), *lpp(L["claims"][3]),
                                       *lpp(wp), *lpp(wm), FLOOR))
        for i in range(4):
            jobs.append("NODERUNL " + J(*lp(geo), i, *lp(mus), *lpp(L["claims"][i]), 0, len(L["claims"][i])))
    return dict(code=code, ks=ks, rootbox=rootbox, boxes=boxes, leaves=leaves, jobs=jobs)


def write_unit(uk, u, local, unit_roots, un, grids, stats, b, nchecks):
    code, ks, rootbox, boxes, leaves = b["code"], b["ks"], b["rootbox"], b["boxes"], b["leaves"]
    order = unit_order(local, u["root"], unit_roots)
    own = [x for x in order if not (x in unit_roots and x != u["root"])]
    out = dict(generator="k4gen.py", code_hash=code_hash(), unit=uk, root=u["root"], rootbox=rootbox, code=code,
               ks=[dict(kind=k, node=x, box=bx) for (k, x), bx in zip(ks, boxes)],
               child_units=[un_index(un, x) for k, x in ks if k == "unit"],
               leaves=[leaf_record(L) for L in leaves], stats=stats,
               counts=dict(empty=sum(1 for x in own if local[x]["kind"] == "empty"),
                           symm=sum(1 for x in own if local[x]["kind"] == "symm"),
                           leaves=len(leaves), node_evals=sum(4 * (len(grids.get(L["N"])[1])) for L in leaves),
                           checks_verified=nchecks))
    os.makedirs(os.path.join(WORK, "units"), exist_ok=True)
    path = os.path.join(WORK, "units", f"U{uk}.json")
    with open(path + ".tmp", "w") as f:
        json.dump(out, f)
    os.replace(path + ".tmp", path)
    mg = [min(L["margin"].values()) / T for L in leaves]
    return (f"k4gen select U{uk}: {len(leaves)} boxes, node evals {out['counts']['node_evals']}, {nchecks} checks "
            f"true, stats {stats}, min margin {min(mg) if mg else 0:.3e} -> {path}")


def un_index(un, root_node):
    for u in un["units"]:
        if u["root"] == root_node:
            return u["unit"]
    raise KeyError(root_node)


# ---------------------------------------------------------------------------------------- phase E
NS_CERT = "Sausage.Small.K4.Rows"
EV = "Sausage.Small.K4Lat.regionL 48 24"


def il(name, xs):
    return f'int_list_def {name} := "' + " ".join(str(x) for x in xs) + '"'


def ipl(name, ps):
    return f'int_pair_list_def {name} := "' + " ".join(f"{a} {b}" for a, b in ps) + '"'


def header(title, body):
    return (f"/-!\n# {title}\n\nSTATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-k4/k4gen.py`, do not "
            f"edit) — lane k4gen, 2026-10-12. Generator content hash `{code_hash()}` (sha256 of `k4gen.py`, "
            f"`k4oracle.lean` and the leank4 count engine it imports, 16-hex prefix); inputs hash `{input_hash()}` "
            f"(the {len(CHECKER_FILES)} project modules the certificate's checks import: checkers, evaluator, master weights).\n\n{body}\n-/\n")


def leaf_names(L):
    j = L["node"]
    return dict(box=f"box{j}", geo=f"geo{j}", c=[f"c{j}_{i}" for i in range(4)], gram=f"gram{j}",
                bx={d: f"box{j}_d{d}" for d in DS}, n=[f"n{j}_{i}" for i in range(4)], good={d: f"good{j}_d{d}" for d in DS})


def leaf_cert(L, grids):
    nm = leaf_names(L)
    N = L["N"]
    idx, mus, w = grids.get(N)
    m = {d: L["margin"][d] for d in DS}
    out = [f"-- discharged box {L['node']}: grid N = {N} ({len(mus)} nodes per cell), margins lower - charge - floor "
           f"(units 2^-48) d5 {m[5] - FLOOR}, d6 {m[6] - FLOOR}, d7 {m[7] - FLOOR}",
           il(nm["box"], L["box"]), il(nm["geo"], geo_of(L))]
    for i in range(4):
        out.append(ipl(nm["c"][i], L["claims"][i]))
    out.append(f"theorem {nm['gram']} : gramInsideL 48 {nm['geo']} = true := by decide +kernel")
    for d in DS:
        out.append(f"theorem {nm['bx'][d]} : boxChkL 48 {d} {ETA} {nm['box']} {nm['geo']} {' '.join(nm['c'])} "
                   f"Wp{d}_{N} Wm{d}_{N} {FLOOR} = true := by decide +kernel")
    for i in range(4):
        out.append(f"theorem {nm['n'][i]} : nodeRunL ({EV}) 48 {nm['geo']} {i} mus{N} {nm['c'][i]} 0 "
                   f"{nm['c'][i]}.length = true := by decide +kernel")
    return out


def R_of(d, var="x"):
    return f"((({FLOOR} : Int) : ℝ) / 2 ^ 48 ≤ Mnear {d} (Finset.univ.image {var}) 2)"


def leaf_sem(L):
    nm = leaf_names(L)
    N = L["N"]
    out = []
    for d in DS:
        out.append(f"theorem {nm['good'][d]} (hA : BoxTuple {d}) :\n"
                   f"    ∀ B, Box.ofList {nm['box']} = some B → ∀ e : Fin 4 → E {d}, (∀ i, ‖e i‖ = 1) →\n"
                   f"      InBox 48 B (angles e) → Canonical (angles e) → {R_of(d, 'e')} :=\n"
                   f"  fun B hB e he hin _ => boxChkL_sound_of_nodeRuns (by norm_num) hA\n"
                   f"    (Sausage.Small.K4Lat.regionSound_regionL 48 24) {nm['gram']} {nm['bx'][d]}\n"
                   f"    {' '.join(nm['n'])}\n"
                   f"    (mergeWeights_{WORD[d]}_hWp grid{N}_ok Wp{d}_{N}_ok) (mergeWeights_{WORD[d]}_hWm grid{N}_ok "
                   f"Wm{d}_{N}_ok) B hB e he hin")
    return out


def child_cert(e):
    return f"noncomputable def box{e['node']} : List Int := {NS_CERT}.U{e['unit']}.root"


def child_sem(e, d):
    return (f"theorem good{e['node']}_d{d} (hA : BoxTuple {d}) :\n"
            f"    ∀ B, Box.ofList box{e['node']} = some B → ∀ e : Fin 4 → E {d}, (∀ i, ‖e i‖ = 1) →\n"
            f"      InBox 48 B (angles e) → Canonical (angles e) → {R_of(d, 'e')} :=\n"
            f"  {NS_CERT}.U{e['unit']}.unit_d{d} hA")


def unit_cert_cover(U, prefix=""):
    ext = [f"box{e['node']}" for e in U["ks"]]
    return [il(f"{prefix}tree", U["code"]), il(f"{prefix}root", U["rootbox"]),
            f"noncomputable def {prefix}ks : List (List Int) := [{', '.join(ext)}]",
            f"theorem {prefix}cover : k4CoverOkL 48 {prefix}tree {prefix}root {prefix}ks = true := by decide +kernel"]


def unit_sem_cover(U, d, prefix=""):
    ext = U["ks"]
    head = (f"theorem {prefix}unit_d{d} (hA : BoxTuple {d}) :\n"
            f"    ∀ B, Box.ofList {prefix}root = some B → ∀ e : Fin 4 → E {d}, (∀ i, ‖e i‖ = 1) →\n"
            f"      InBox 48 B (angles e) → Canonical (angles e) → {R_of(d, 'e')} :=\n"
            f"  k4_cover_sound (fun x : Fin 4 → E {d} => {R_of(d)}) {prefix}cover\n")
    if not ext:
        return head + f"    (fun _ hk => by simp only [{prefix}ks, List.not_mem_nil] at hk)"
    # One `List.mem_cons` step per entry, so no tactic's term grows with the list: `simp only [ks, List.mem_cons,
    # …]` over the whole list hit `maxRecDepth` at 252 entries (U1219; 154 had built).
    lines = [head + "    (fun k hk => by"]
    for e in ext:
        lines += ["      obtain rfl | hk := List.mem_cons.1 hk", f"      · exact good{e['node']}_d{d} hA"]
    lines.append("      simp only [List.not_mem_nil] at hk)")
    return "\n".join(lines)


def ks_units(U):
    out = []
    for e in U["ks"]:
        if e["kind"] == "unit":
            out.append(e["unit"])
    return out


def emit_unit(U, grids, unit_of_node):
    k = U["unit"]
    for e in U["ks"]:
        if e["kind"] == "unit":
            e["unit"] = unit_of_node[e["node"]]
    kids = ks_units(U)
    nleaf = len(U["leaves"])
    body = (f"Cover unit U{k} of the k = 4 positivity tree (`lem:small` at (5,4), (6,4), (7,4); `rem:box-ineq`): "
            f"{nleaf} discharged boxes, {U['counts']['empty']} EMPTY and {U['counts']['symm']} SYMM inline leaves, "
            f"{len(kids)} child units. Each discharged box ships its corner, charge partitions and node claims; "
            f"`gramInsideL`, `boxChkL` at d = 5, 6, 7 (floor {FLOOR} at scale 2^48) and one `nodeRunL` per Voronoi "
            f"cell are decided by the kernel, and `cover` walks the unit's tree.")
    imp = ["import SausageLean.Small.K4Lat", "import SausageLean.Small.K4GlueDefs", "import SausageLean.Small.IntLit",
           "import K4Grid"] + [f"import K4Cert.U{c}" for c in kids]
    cert = imp + ["", header(f"k = 4 positivity certificate: unit U{k}, data and kernel checks", body),
                  "-- `decide +kernel` over a node run or a grid runs past the default heartbeat budget.",
           "set_option maxHeartbeats 0", "", f"namespace {NS_CERT}.U{k}", "",
                  "open Sausage.Small.K4 Sausage.Small.K4.Rows.Grid", ""]
    for L in U["leaves"]:
        cert += leaf_cert(L, grids) + [""]
    cert += [child_cert(e) for e in U["ks"] if e["kind"] == "unit"]
    cert += unit_cert_cover(U) + ["", f"end {NS_CERT}.U{k}", ""]
    simp = ["import SausageLean.Small.K4LatGlue", "import SausageLean.Small.K4WeightMerge", f"import K4Cert.U{k}"] + \
        [f"import K4Sem.U{c}" for c in kids]
    sbody = (f"The semantic glue of unit U{k}: per discharged box and d, `boxChkL_sound_of_nodeRuns` on the box's "
             f"checks, the evaluator's soundness `regionSound_regionL` and the merged master weights of its grid; then "
             f"`k4_cover_sound` on the unit's walk. Every theorem takes `BoxTuple d` (`lem:box-ineq` `it:box-tuple`) "
             f"as a hypothesis.")
    sem = simp + ["", header(f"k = 4 positivity certificate: unit U{k}, semantic glue", sbody), "",
                  f"namespace {NS_CERT}.U{k}", "", "open Sausage.Small.K4 Sausage.Small.K4.Rows.Grid", ""]
    for L in U["leaves"]:
        sem += leaf_sem(L) + [""]
    for e in U["ks"]:
        if e["kind"] == "unit":
            sem += [child_sem(e, d) for d in DS] + [""]
    for d in DS:
        sem += [unit_sem_cover(U, d), ""]
    sem += [f"end {NS_CERT}.U{k}", ""]
    return "\n".join(cert), "\n".join(sem)


def emit_grid(grids, Ns):
    body = (f"The box grids G_N, N = {min(Ns)} … {max(Ns)}, of the k = 4 positivity certificate: master nodes "
            f"`round(k 128 / N)` (k = 0 … N), node 129 (`μ = 4`) and the end 130; per grid `mergeGridOk`, and the "
            f"merged lower ends of the master cell weights at d = 5, 6, 7 as EXACT integer sums (`mergeLoOk`). "
            f"Shared by every discharged box on that grid.")
    out = ["import SausageLean.Small.K4WeightMergeDefs", "import SausageLean.Small.K4WeightGrid",
           "import SausageLean.Small.K4Weight5", "import SausageLean.Small.K4Weight6",
           "import SausageLean.Small.K4Weight7", "import SausageLean.Small.IntLit", "",
           header("k = 4 positivity certificate: the merged box grids", body), "-- `decide +kernel` over a node run or a grid runs past the default heartbeat budget.",
           "set_option maxHeartbeats 0", "",
           f"namespace {NS_CERT}.Grid", "", "open Sausage.Small.K4", ""]
    for N in Ns:
        idx, mus, w = grids.get(N)
        out += [f"-- grid N = {N}: {len(mus)} box nodes", il(f"mus{N}", mus),
                f"def idx{N} : List Nat := [{', '.join(str(i) for i in idx)}]",
                f"theorem grid{N}_ok : mergeGridOk musMaster mus{N} idx{N} = true := by decide +kernel"]
        for d in DS:
            wp, wm = w[d]
            out += [ipl(f"Wp{d}_{N}", wp),
                    f"theorem Wp{d}_{N}_ok : mergeLoOk Wp{WORD[d]} Wp{d}_{N} idx{N} = true := by decide +kernel",
                    ipl(f"Wm{d}_{N}", wm),
                    f"theorem Wm{d}_{N}_ok : mergeLoOk Wm{WORD[d]} Wm{d}_{N} idx{N} = true := by decide +kernel"]
        out.append("")
    out += [f"end {NS_CERT}.Grid", ""]
    return "\n".join(out)


def emit_top(top, root):
    lo, hi = root[0][0], root[1][0]
    body = (f"The root of the k = 4 positivity tree: the uniform box `[{lo}, {hi}]^6 / 2^48` (it contains "
            f"`[γ₀, π]^6`, `γ₀ = arccos(3/4)`), walked as one `ext` leaf whose box is unit U{top}'s root, and "
            f"`k4_floor_of_tree` at d = 5, 6, 7: every unit 4-tuple with pairwise angles in that range has "
            f"`2^-48 ≤ 𝔐(E, 2)`, given `BoxTuple d`.")
    box = ", ".join([str(lo)] * 6 + [str(hi)] * 6)
    out = [f"import K4Sem.U{top}", "", header("k = 4 positivity certificate: the root", body), "",
           f"namespace {NS_CERT}", "", "open InnerProductGeometry Sausage.Small.K4", "",
           il("topTree", [1]), f"noncomputable def topKs : List (List Int) := [{NS_CERT}.U{top}.root]",
           f"theorem top_cover : k4CoverOkL 48 topTree [{box}] topKs = true := by decide +kernel", ""]
    for d in DS:
        out += [f"theorem k4_pos_d{d} (hA : BoxTuple {d}) (e : Fin 4 → E {d}) (he : ∀ i, ‖e i‖ = 1)\n"
                f"    (hang : ∀ i j, i ≠ j → (({lo} : Int) : ℝ) / 2 ^ 48 ≤ angle (e i) (e j) ∧\n"
                f"      angle (e i) (e j) ≤ (({hi} : Int) : ℝ) / 2 ^ 48) :\n"
                f"    {R_of(d, 'e')} :=\n"
                f"  k4_floor_of_tree top_cover (fun k hk => by\n"
                f"      simp only [topKs, List.mem_cons, List.not_mem_nil, or_false] at hk\n"
                f"      subst hk\n"
                f"      exact {NS_CERT}.U{top}.unit_d{d} hA) e he hang", ""]
    out += [f"end {NS_CERT}", ""]
    return "\n".join(out)


def write_atomic(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".tmp", "w") as f:
        f.write(text)
    os.replace(path + ".tmp", path)


def phase_emit(args):
    un = json.load(open(os.path.join(WORK, f"units_{args.tag}.json")))
    unit_of_node = {u["root"]: u["unit"] for u in un["units"]}
    grids = Grids()
    if args.grid:
        Ns = list(range(NMIN_GRID, NMAX_GRID + 1))
        write_atomic(os.path.join(ROWS, "K4Grid.lean"), emit_grid(grids, Ns))
        print(f"k4gen emit: K4Grid ({len(Ns)} grids)")
    todo = [int(x) for x in args.units.split(",")] if args.units else []
    for uk in todo:
        U = json.load(open(os.path.join(WORK, "units", f"U{uk}.json")))
        for L in U["leaves"]:
            for key in ("margin", "loss", "lower"):
                L[key] = {int(d): v for d, v in L[key].items()}
        cert, sem = emit_unit(U, grids, unit_of_node)
        write_atomic(os.path.join(ROWS, "K4Cert", f"U{uk}.lean"), cert)
        write_atomic(os.path.join(ROWS, "K4Sem", f"U{uk}.lean"), sem)
        print(f"k4gen emit: U{uk} ({len(U['leaves'])} boxes, {len(cert) / 1e6:.2f} + {len(sem) / 1e6:.2f} MB)")
    if args.top:
        tr = json.load(open(os.path.join(WORK, un["tree"])))
        write_atomic(os.path.join(ROWS, "K4Top.lean"), emit_top(un["top"], tr["root"]))
        print("k4gen emit: K4Top")


# ---------------------------------------------------------------------------------------- probe
def leaf_record(L):
    return dict(node=L["id"], box=L["lo"] + L["hi"], X=L["X"], GF=L["GF"], a=L["a"], parts=L["parts"],
                excess=L["excess"], N=L["N"], tried=L["tried"], claims=L["claims"], loss=L["loss"], lower=L["lower"],
                margin=L["margin"], Nd=L.get("Nd"), availd=L.get("availd"), delta=L.get("delta"), dump=L.get("dump"))


def phase_probe(args):
    """The TIGHTEST ends (standing rules): the discharged box of least count margin at each d, the box of
    largest selected N among them, and the deepest EMPTY leaf, end to end; plus plants, each checked
    false by the oracle before the kernel sees it."""
    tr = json.load(open(os.path.join(WORK, f"tree_{args.tag}.json")))
    nodes = tr["nodes"]
    grids = Grids()
    leaves = [n for n in nodes if n["kind"] == "leaf"]
    pick = []
    for j, d in enumerate(DS):
        L = min(leaves, key=lambda n: n["availd"][j])
        if L["id"] not in [p["id"] for p in pick]:
            pick.append(L)
    deep = [n for n in nodes if n["kind"] == "leaf" and n["depth"] == max(m["depth"] for m in leaves)]
    if deep[0]["id"] not in [p["id"] for p in pick]:
        pick.append(deep[0])
    pick = [dict(p) for p in pick]
    charge(pick, "probe_c")
    select_N(pick, grids, "probe_s")
    for L in pick:
        if L.get("fail"):
            raise SystemExit(f"k4gen probe: box {L['id']} fails at every grid up to {NMAX_GRID}: {L['fail_info']}")
    recs = [leaf_record(L) for L in pick]
    empties = [n for n in nodes if n["kind"] == "empty"]
    E = max(empties, key=lambda n: (n["depth"], n["id"]))
    eroot = E["lo"] + E["hi"]
    # plants (each a single change to a passing check), first evaluated by the oracle
    L0 = recs[0]
    idx0, mus0, w0 = grids.get(L0["N"])
    geo0 = geo_of(L0)
    cl0 = L0["claims"]
    k_pl = len(cl0[0]) // 2
    cl_pl = [list(c) for c in cl0]
    cl_pl[0][k_pl] = (cl_pl[0][k_pl][0] + 1, cl_pl[0][k_pl][1])
    lo_pl = list(L0["box"])
    lo_pl[0] -= 1 << 30
    v_pl = list(E["v"])
    v_pl[3] = 0
    Nw = L0["N"] + 1
    wp0, wm0 = w0[5]
    kw = max(range(len(wp0)), key=lambda c: wp0[c][0])
    wp_pl = list(wp0)
    wp_pl[kw] = (wp_pl[kw][0] + 1, wp_pl[kw][1])
    plants = [
        ("plant_floor_d5", "boxChkL", f"floor raised to lower - charge + 1 at d = 5 (one ulp above the margin, "
         f"+{L0['margin'][5] - FLOOR + 1} ulps from the shipped floor)",
         "BOXCHKL " + J(5, ETA, *lp(L0["box"]), *lp(geo0), *[t for c in cl0 for t in lpp(c)], *lpp(wp0), *lpp(wm0),
                        L0["margin"][5] + 1),
         f"boxChkL 48 5 {ETA} box{L0['node']} geo{L0['node']} c{L0['node']}_0 c{L0['node']}_1 c{L0['node']}_2 "
         f"c{L0['node']}_3 Wp5_{L0['N']} Wm5_{L0['N']} ({L0['margin'][5] + 1})"),
        ("plant_claim", "nodeRunL", f"cell 0, node {k_pl}: the claim's lower end raised by 1 ulp above the evaluator's",
         "NODERUNL " + J(*lp(geo0), 0, *lp(mus0), *lpp(cl_pl[0]), 0, len(cl_pl[0])),
         None),
        ("plant_grid", "nodeRunL", f"cell 0's claims run on grid N = {Nw} instead of {L0['N']}",
         "NODERUNL " + J(*lp(geo0), 0, *lp(grids.get(Nw)[1]), *lpp(cl0[0]), 0, len(cl0[0])),
         f"nodeRunL ({EV}) 48 geo{L0['node']} 0 mus{Nw} c{L0['node']}_0 0 c{L0['node']}_0.length"),
        ("plant_corner", "boxChkL", "box lo_01 lowered by 2^-18 rad below the shipped box (the corner no longer "
         "dominates every tuple of the box)",
         "BOXCHKL " + J(5, ETA, *lp(lo_pl), *lp(geo0), *[t for c in cl0 for t in lpp(c)], *lpp(wp0), *lpp(wm0), FLOOR),
         None),
        ("plant_weight", "mergeLoOk", f"d = 5 merged Wp lower end of box cell {kw} raised 1 ulp above the master sum",
         "MERGELO " + J(*lpp(grids.W[5][0]), *lpp(wp_pl), *lp(idx0)),
         f"mergeLoOk Wpfive wpPlant idx{L0['N']}"),
        ("plant_empty", "k4CoverOkL", "the deepest EMPTY leaf's witness with v_3 set to 0",
         "COVER " + J(*lp([3] + v_pl), *lp(eroot), 0), None),
        ("plant_ext", "k4CoverOkL", "a discharged box walked with its ext list emptied",
         "COVER " + J(*lp([1]), *lp(L0["box"]), 0), None),
    ]
    goods = ["COVER " + J(*lp([3] + E["v"]), *lp(eroot), 0)]
    res = run_oracle([p[3] for p in plants] + goods, "probe_plants")
    for p, r in zip(plants, res):
        if r != "0":
            raise SystemExit(f"k4gen probe: plant {p[0]} NOT refused by the oracle ({r})")
    if res[len(plants)] != "1":
        raise SystemExit("k4gen probe: the deepest EMPTY leaf's cover is refused")
    # verification of the passing checks (the same as a unit's finish)
    jobs = []
    for L in recs:
        geo = geo_of(L)
        idx, mus, w = grids.get(L["N"])
        jobs.append("GRAMINSIDEL " + J(*lp(geo)))
        for d in DS:
            jobs.append("BOXCHKL " + J(d, ETA, *lp(L["box"]), *lp(geo), *[t for c in L["claims"] for t in lpp(c)],
                                       *lpp(w[d][0]), *lpp(w[d][1]), FLOOR))
        for i in range(4):
            jobs.append("NODERUNL " + J(*lp(geo), i, *lp(mus), *lpp(L["claims"][i]), 0, len(L["claims"][i])))
    res = run_oracle(jobs, "probe_verify")
    assert all(r == "1" for r in res), "k4gen probe: a passing check is false"
    # emit
    out = ["import SausageLean.Small.K4LatGlue", "import SausageLean.Small.K4WeightMerge", "import SausageLean.Small.IntLit",
           "import K4Grid", "",
           f"/-!\n# k = 4 positivity certificate: the tightest-end probe (lane k4gen; research, not a module)\n\n"
           f"Generated by `k4gen.py probe` (content hash `{code_hash()}`, inputs `{input_hash()}`), tree "
           f"`{args.tag}`. The discharged boxes of least count margin at d = 5, 6, 7 and the deepest "
           f"discharged box, each with its kernel checks AND its semantic glue; the deepest EMPTY leaf walked as a "
           f"one-leaf cover; plants, each one change to a passing check, each `= false`.\n-/\n",
           "-- `decide +kernel` over a node run or a grid runs past the default heartbeat budget.",
           "set_option maxHeartbeats 0", "", f"namespace {NS_CERT}.Probe", "",
           "open Sausage.Small.K4 Sausage.Small.K4.Rows.Grid", ""]
    for L in recs:
        out += leaf_cert(L, grids) + [""] + leaf_sem(L) + [""]
    out += [f"-- the deepest EMPTY leaf (node {E['id']}, depth {E['depth']})", il("etree", [3] + E["v"]),
            il("eroot", eroot), "theorem ecover : k4CoverOkL 48 etree eroot [] = true := by decide +kernel",
            "theorem ecover_sem : ∀ B, Box.ofList eroot = some B → ∀ e : Fin 4 → E 5, (∀ i, ‖e i‖ = 1) →\n"
            "    InBox 48 B (angles e) → Canonical (angles e) → False :=\n"
            "  k4_cover_sound (fun _ => False) ecover (fun _ hk => by simp at hk)", ""]
    nm0 = L0["node"]
    out += [ipl("clPlant", cl_pl[0]), ipl("wpPlant", wp_pl),
            il("boxPlant", lo_pl), il("etreePlant", [3] + v_pl), il("extTree", [1])]
    for name, chk, what, job, stmt in plants:
        if stmt is None:
            stmt = {"plant_claim": f"nodeRunL ({EV}) 48 geo{nm0} 0 mus{L0['N']} clPlant 0 clPlant.length",
                    "plant_corner": f"boxChkL 48 5 {ETA} boxPlant geo{nm0} c{nm0}_0 c{nm0}_1 c{nm0}_2 c{nm0}_3 "
                                    f"Wp5_{L0['N']} Wm5_{L0['N']} {FLOOR}",
                    "plant_empty": "k4CoverOkL 48 etreePlant eroot []",
                    "plant_ext": f"k4CoverOkL 48 extTree box{nm0} []"}[name]
        out += [f"-- PLANT {name} ({chk}): {what}", f"theorem {name} : {stmt} = false := by decide +kernel"]
    out += ["", "#print axioms " + " ".join(f"{NS_CERT}.Probe.good{L['node']}_d5" for L in recs[:1]), ""]
    for L in recs:
        for d in DS:
            out.append(f"#print axioms {NS_CERT}.Probe.good{L['node']}_d{d}")
    out += [f"#print axioms {NS_CERT}.Probe.ecover_sem", "", f"end {NS_CERT}.Probe", ""]
    pdir = os.path.join(HERE, "probe")
    write_atomic(os.path.join(pdir, f"K4Probe_{args.tag}.lean"), "\n".join(out))
    summ = dict(code_hash=code_hash(), boxes=[dict(node=L["node"], depth=next(n["depth"] for n in nodes if n["id"] == L["node"]),
                                                   N=L["N"], tried=L["tried"], margin=L["margin"], loss=L["loss"],
                                                   lower=L["lower"], excess=L["excess"], availd=L["availd"],
                                                   pieces=[len(p) for p in L["parts"]], Nd=L["Nd"]) for L in recs],
                empty=dict(node=E["id"], depth=E["depth"]), plants=[(p[0], p[1], p[2]) for p in plants])
    write_atomic(os.path.join(pdir, f"K4Probe_{args.tag}.json"), json.dumps(summ, indent=1))
    print(json.dumps(summ, indent=1))


# ---------------------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["tree", "units", "select", "emit", "probe"])
    ap.add_argument("--dump", default=os.path.join(KC_DIR, "records", "k4_count_pos_n32_leaves.npz"))
    ap.add_argument("--tag", default="pos_n32")
    ap.add_argument("--budget", type=int, default=3000)
    ap.add_argument("--units", default="")
    ap.add_argument("--grid", action="store_true")
    ap.add_argument("--top", action="store_true")
    a = ap.parse_args()
    print(f"# k4gen.py {a.mode}  code-hash {code_hash()}  input-hash {input_hash()}", flush=True)
    {"tree": phase_tree, "units": phase_units, "select": phase_select, "emit": phase_emit,
     "probe": phase_probe}[a.mode](a)


if __name__ == "__main__":
    main()
