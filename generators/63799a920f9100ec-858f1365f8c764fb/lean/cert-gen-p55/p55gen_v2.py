#!/usr/bin/env python3
r"""p55gen_v2.py -- lane p55gen (P8 of lean/plans/small55.md), version 2 by lane p55prep: the certificate generator of
lem:small at (5,5).

STATUS: LIVE -- the bulk's generator (2026-10-14). p55gen.py (content hash 5216b9efb3f00801) is the version the
pre-freeze review read (lean/reviews/20261014-p55rev-p8r-prefreeze.md) and stays frozen; this copy differs from it
ONLY by that review's fixes F2 and F3 (diff: lean/research/p55prep/p55gen_v2.diff; plan sec 20.10):
  F2  the three env settings that change emitted certificates (P55_TAU_CERT, P55_GRIDFAM, P55_CHUNK) are folded into
      the content hash and printed in every emitted header; the PV comment names the grid family it uses;
  F3  select and emit refuse to run unless the shared data they would ship (the grid data module's definitions,
      regenerated from the sources in memory) equal rows/P55Rows/GridData.lean byte for byte, and every emitted
      unit header names GridData.lean's sha16.
Registry shard chain/registry.d/p55-tree-generator--p55gen.md (generator), ...--p55prep.md (bulk).

WHAT IT CERTIFIES: tau/2^48 <= 𝔑(E) (Sausage.Small.P55.PsiB) for every unit 4-tuple of S^4 whose pair angles lie in
the root box [floor(gamma0 2^48), ceil(pi 2^48)]^6 / 2^48, through P55Sound.p55Root_of_floor (`P55Root 48 lo hi
tau`); with lem:layer-box, lem:region3, the table and the 3-code rate checker discharged at the root (plans/small55.md
sec 15.7, 16.3, 18.1) that gives lem:small at (5,5) by P55Glue.small55_of_root (tau > 0).

PIPELINE (JSON under cert-gen-p55/work/; the oracle p55oracle.lean runs the SAME checker definitions in the Lean
interpreter, so every shipped check is known to pass before the kernel sees it, and every claim is the evaluator's
own enclosure):
  tree    p55tree.py: small55b's float tree on dyadic boxes (work items, node quanta); this file reads its records.
  grids   the PV grids G_N (k = 4's master grid, nodes round(k 128 / N) + mu = 4, for N on the LADDER), their merged
          wK4 5 weights (exact sums of k = 4's certified master cells) and the w2, w3 family certificates
          (famWeightChk plans by p55eval's planner, run here); the Xi grids R32, R96 and their certificates (p55eval);
          the lambda table (p55eval's, lamTableChk 48 40 8).
  select  per leaf. PV: the corner (the evaluator's raised corner, blended toward the gamma0 cluster until
          lambda_min >= LAM_TARGET, Cholesky rows rounded at 2^-48; cornerChk, angLBChk, gminChk, h3Chk by the oracle),
          the table charge (chargeAll), then the least ladder N with lowerOfPsi - charge >= tau from the EXACT
          bracket (two grids, the C/N fit, verified). RL: per triple the raised 3-corner, the Xi lower ends on R32
          (else R96), the rate claims = rate3Chk's largest accepted claim on the cheapest certificate that passes
          (NX on RATE_NX, k = 1, j = 0 then 1), the lambda ends; the rule's arithmetic. A leaf failing every setting is
          split by the evaluator's own rule and its children handled as new nodes.
  units   maximal subtrees within the WORK budget (estimated kernel seconds), <= EMPTY_MAX inline EMPTY leaves,
          <= EXT_MAX ext boxes per cover check.
  emit    the unit's modules: P55Cert.U<k> (data, decide checks, cover), P55Sem.U<k> (the semantic glue to
          BoxFloor 48 tau under P55Hyps); the grid modules; the top.
WORK BUDGETS (rule 5): every search is bounded by counts (tries, rounds, depth), never by time.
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
SMALL = os.path.join(LEAN, "SausageLean", "Small")
P5DIR = os.path.join(LEAN, "research", "p55eval")
P5GEN = os.path.join(P5DIR, "gen")
SCRATCH = os.environ.get("P55_SCRATCH", os.path.join(MATH, "scratch", "p55gen"))   # oracle and planner I/O (not shipped)
sys.path.insert(0, HERE)
import p55tree as PT  # noqa: E402

P = 48
T = 1 << P
SL = 24
TAU_CERT = int(os.environ.get("P55_TAU_CERT", "1"))       # the certificate's floor tau (scale 2^48); > 0 is lem:small
LAM_TARGET = 1e-6                 # corner lambda_min after the blend toward the gamma0 cluster (rounding, (H3) margin)
LADDER = [4, 5, 6, 7, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96, 112, 128]
GRID_LADDER = list(LADDER)         # the grids GridData.lean holds (a selection may cap LADDER; the grid data do not)
# The PV grid family: "G" = nodes round(k 128 / N) of k = 4's master grid, wK4 5 weights merged from its certified
# master cells; "U" = p55eval's (psiprobe's) universal grid of N cells adapted to the cluster's layer profile, wK4 5
# weights certified on each grid by k = 4's weightChk.
GRIDFAM = os.environ.get("P55_GRIDFAM", "U")
XI_GRIDS = ["R32", "R96"]
RATE_NX = [40, 80, 120]
RATE_K = 1
CHUNK = int(os.environ.get("P55_CHUNK", "5"))              # nodes per node-run theorem: 5 keeps a row near its memory floor
# The selection's split rule (lever (a), plan sec 20.12): "none" = p55gen's (split only a box that fails); "cost1" =
# also split a box once when certifying its children is cheaper in the kernel than certifying it (KERNEL_S below).
# It chooses DATA only (which boxes ship); every shipped check is the same kind of check.
SPLIT = os.environ.get("P55_SPLIT", "none")
if SPLIT not in ("none", "cost1"):
    raise SystemExit(f"p55gen: P55_SPLIT must be none or cost1, not {SPLIT!r}")
# The kernel price model of the cost-aware split (LOADED s; plan sec 19.6 and sec 20.10): per node evaluation, per
# point-value box check, per region box on R32 / R96. EMPTY and SYMM leaves are priced 0 (checked inside the cover).
KERNEL_S = dict(node=0.95, pvbox=4.3, R32=48.0, R96=106.0)
# Refinement rounds per select batch (a WORK budget, rule 5). p55gen's 6 was not enough under the grid cap in the
# P128-dense end of the tree (b800 units 53371..53715: failing leaves 349, 605 children, 294, 113, 58, 19 after six
# rounds; plan sec 20.14). A unit still failing at the limit is DROPPED from the batch (named on stderr; select exits 1);
# the batch's other units are written.
MAX_ROUNDS = 16
LEAN_SLOTS = int(os.environ.get("P55_SLOTS", "2"))
NICE = os.environ.get("P55_NICE", "10")
MIN_AVAIL_GB = float(os.environ.get("P55_MIN_AVAIL_GB", "12"))
ORACLE_MEM = os.environ.get("P55_ORACLE_MEM", "12G")
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
TRIPAIR = [[3, 4, 5], [1, 2, 5], [0, 2, 4], [0, 1, 3]]     # P55Check.triPair: pair q of triple m (e ∘ m.succAbove)


# ---------------------------------------------------------------------------------------- provenance
def sha16(paths):
    h = hashlib.sha256()
    for p in paths:
        with open(p, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def settings():
    """The env settings that change emitted certificates (review F2): printed in every header, part of the hash."""
    return f"tau={TAU_CERT} gridfam={GRIDFAM} chunk={CHUNK} split={SPLIT}"


def code_hash():
    """This generator plus every project-local file it imports or runs (rule 15), and settings() (review F2)."""
    files = sha16([os.path.abspath(__file__), os.path.join(HERE, "p55oracle.lean"), os.path.join(HERE, "p55tree.py")]
                  + PT.ENGINE_FILES + [os.path.join(PT.KC_DIR, "k4_count.py"), os.path.join(P5DIR, "p5e_wcert.py"),
                                       os.path.join(P5DIR, "p5e_gen.py"), os.path.join(P5DIR, "p5e_wforms.py")])
    return hashlib.sha256(f"{files} {settings()}".encode()).hexdigest()[:16]


CERT_ROOTS = ("SausageLean.Small.P55Check", "SausageLean.Small.P55PartsDefs", "SausageLean.Small.P55WeightFam",
              "SausageLean.Small.P55XiWeightFam", "SausageLean.Small.P55LamTable",
              "SausageLean.Small.K4WeightMergeDefs", "SausageLean.Small.K4Weight5", "SausageLean.Small.K4WeightGrid")


def cert_closure():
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


def input_hash():
    """The project modules the certificate's checks run (their import closure) and the shipped table."""
    return sha16(cert_closure() + [PT.TAB_GRID])


# ---------------------------------------------------------------------------------------- the oracle
def mem_available_gb():
    with open("/proc/meminfo") as f:
        for line in f:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) / 1048576
    return 0.0


def J(*xs):
    return " ".join(str(int(x)) for x in xs)


def lp(xs):
    return [len(xs)] + list(xs)


def lpp(ps):
    out = [len(ps)]
    for a, b in ps:
        out += [a, b]
    return out


_PRE = None


def preamble():
    """SETTAB (the shipped table) and SETLAM (the lambda table) as the first two jobs of every oracle run."""
    global _PRE
    if _PRE is None:
        tab = [v for c in PT.read_tab() for v in c]
        lam = Grids.lam_table()
        _PRE = ["SETTAB " + J(*lp(tab)), "SETLAM " + J(*lpp(lam))]
    return _PRE


def run_oracle(jobs, tag, slots=LEAN_SLOTS):
    """Evaluate `jobs` with p55oracle.lean in <= slots interpreter processes; the result lines in order. Refuses
    (raises) on a missing terminal line, a wrong line count or a malformed job."""
    if not jobs:
        return []
    od = os.path.join(SCRATCH, "oracle")
    os.makedirs(od, exist_ok=True)
    k = max(1, min(slots, (len(jobs) + 59) // 60))
    parts = [jobs[i * len(jobs) // k:(i + 1) * len(jobs) // k] for i in range(k)]
    pre = preamble()
    procs = []
    for i, part in enumerate(parts):
        inp = os.path.join(od, f"{tag}_{i}.in")
        out = os.path.join(od, f"{tag}_{i}.out")
        with open(inp, "w") as f:
            f.write("\n".join(pre + part) + "\n")
        if os.path.exists(out):
            os.remove(out)
        avail = mem_available_gb()
        if avail < MIN_AVAIL_GB:
            raise SystemExit(f"p55gen: MemAvailable {avail:.1f} GB < {MIN_AVAIL_GB} GB, not launching the oracle")
        env = dict(os.environ, P55_ORACLE_IN=inp, P55_ORACLE_OUT=out)
        cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={ORACLE_MEM}", "-p", "MemorySwapMax=0",
               "nice", "-n", NICE, "lake", "env", "lean", os.path.join(HERE, "p55oracle.lean")]
        log = open(os.path.join(od, f"{tag}_{i}.log"), "w")
        procs.append((subprocess.Popen(cmd, cwd=LEAN, env=env, stdout=log, stderr=subprocess.STDOUT), out,
                      len(part), log))
    t0 = time.time()
    res = []
    for pr, out, n, log in procs:
        rc = pr.wait()
        log.close()
        with open(os.path.join(od, "times.log"), "a") as tl:      # wall time per oracle process (logs, not results)
            tl.write(f"{os.path.basename(out)} jobs {n} wall_s {time.time() - t0:.1f}\n")
        with open(out) as f:
            lines = f.read().split("\n")
        while lines and lines[-1] == "":
            lines.pop()
        if rc != 0 or not lines or lines[-1] != "# ORACLE-DONE" or len(lines) != n + 3 or lines[:2] != ["1", "1"]:
            raise SystemExit(f"p55gen: oracle run {out} failed (rc {rc}, {len(lines)} lines for {n} jobs)")
        body = lines[2:-1]
        if any(l == "ERR" for l in body):
            bad = next(i for i, l in enumerate(body) if l == "ERR")
            raise SystemExit(f"p55gen: oracle run {out}: a malformed job (ERR) at line {bad}")
        res.extend(body)
    return res


# ---------------------------------------------------------------------------------------- data files
def read_def(path, name):
    s = open(path).read()
    m = re.search(r'int_(?:pair_)?list_def ' + re.escape(name) + r' := "([^"]*)"', s)
    if m is None:
        raise SystemExit(f"p55gen: no {name} in {path}")
    return [int(t) for t in m.group(1).split()]


def pairs(v):
    return [(v[i], v[i + 1]) for i in range(0, len(v), 2)]


class Grids:
    """The PV grids G_N (N on LADDER) with their three weight families, the Xi grids and the lambda table."""

    def __init__(self):
        self.M = read_def(os.path.join(SMALL, "K4WeightGrid.lean"), "musMaster")
        f = os.path.join(SMALL, "K4Weight5.lean")
        self.WK = (pairs(read_def(f, "Wpfive")), pairs(read_def(f, "Wmfive")))
        assert len(self.M) == len(self.WK[0]) == len(self.WK[1]) == 130
        self.cache = {}
        self.xcache = {}

    @staticmethod
    def lam_table():
        return pairs(read_def(os.path.join(P5GEN, "LAM_tab.lean"), "tab"))

    @staticmethod
    def idx(N):
        sub = sorted(set(int(round(k * 128 / N)) for k in range(N + 1)))
        return sub + [129, 130]

    def merged(self, W, idx):
        return [(sum(W[m][0] for m in range(idx[a], idx[a + 1])), sum(W[m][1] for m in range(idx[a], idx[a + 1])))
                for a in range(len(idx) - 1)]

    def pv(self, N, fam=None):
        """dict(fam, mus, Wp, Wm, [idx | plansK], plans2, W2p, W2m, plans3, W3p, W3m) for the family's grid N, from the
        cache written by `grids` (refuses if absent)."""
        fam = fam or GRIDFAM
        key = (fam, N)
        if key not in self.cache:
            path = os.path.join(WORK, "grids", f"pv_{N}.json" if fam == "G" else f"pv{fam}_{N}.json")
            if not os.path.exists(path):
                raise SystemExit(f"p55gen: no weight plans for grid {fam}{N} (run `p55gen.py grids`)")
            g = json.load(open(path))
            e = dict(fam=fam, mus=g["mus"], plans2=g["w2"]["plans"], W2p=pairs(g["w2"]["Wp"]), W2m=pairs(g["w2"]["Wm"]),
                     plans3=g["w3"]["plans"], W3p=pairs(g["w3"]["Wp"]), W3m=pairs(g["w3"]["Wm"]))
            if fam == "G":
                idx = self.idx(N)
                assert g["mus"] == [self.M[i] for i in idx[:-1]], f"G_{N}: cached grid differs"
                e.update(idx=idx, Wp=self.merged(self.WK[0], idx), Wm=self.merged(self.WK[1], idx))
            else:
                e.update(plansK=g["wK"]["plans"], Wp=pairs(g["wK"]["Wp"]), Wm=pairs(g["wK"]["Wm"]))
            self.cache[key] = e
        return self.cache[key]

    def xi(self, name):
        if name not in self.xcache:
            f1 = os.path.join(P5GEN, f"WC_xi1_{name}.lean")
            f2 = os.path.join(P5GEN, f"WC_xi2_{name}.lean")
            mus = read_def(f1, "mus")
            assert mus == read_def(f2, "mus")
            self.xcache[name] = dict(mus=mus, plans1=read_def(f1, "plans"), W1p=pairs(read_def(f1, "Wp")),
                                     W1m=pairs(read_def(f1, "Wm")), plans2=read_def(f2, "plans"),
                                     W2p=pairs(read_def(f2, "Wp")), W2m=pairs(read_def(f2, "Wm")))
        return self.xcache[name]


def plan_family(fam, mus, tag):
    """famWeightChk data (plans, Wp, Wm) for family fam on the grid mus, by p55eval's planner (its own skeleton and
    Lean planner source, read-only), run here; the ruler's containment must hold in every cell."""
    sys.path.insert(0, P5DIR)
    import p5e_wcert as WC
    sk, rts = WC.skeleton(fam, mus)
    gd = os.path.join(SCRATCH, "planner")
    os.makedirs(gd, exist_ok=True)
    src = os.path.join(gd, f"plan_{fam}_{tag}.lean")
    with open(src, "w") as f:
        f.write(WC.planner_src(fam, mus, sk))
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={ORACLE_MEM}", "-p", "MemorySwapMax=0",
           "nice", "-n", NICE, "lake", "env", "lean", src]
    r = subprocess.run(cmd, cwd=LEAN, capture_output=True, text=True)
    out = r.stdout + r.stderr
    with open(src[:-5] + ".out", "w") as f:
        f.write(out)
    if r.returncode != 0:
        raise SystemExit(f"p55gen grids: planner {fam} {tag} failed:\n{out[-2000:]}")
    cells = WC.parse_plan(out, len(mus))
    mx, bad, _ = WC.ruler(fam, mus, cells, rts)
    if bad:
        raise SystemExit(f"p55gen grids: planner {fam} {tag}: {bad} cells not containing the quadrature value")
    return dict(plans=[x for c in cells for x in c["flat"]], Wp=[v for c in cells for v in c["aP"]],
                Wm=[v for c in cells for v in c["aM"]], ruler_max=float(mx))


def phase_grids(args):
    """Weight plans of w2, w3 on every ladder grid (cached), then every grid's checks through the oracle."""
    G = Grids()
    from concurrent.futures import ThreadPoolExecutor
    ladder = [int(x) for x in args.units.split(",")] if args.units else LADDER
    todo = [N for N in ladder if not os.path.exists(os.path.join(WORK, "grids", f"pv_{N}.json" if GRIDFAM == "G"
                                                                   else f"pv{GRIDFAM}_{N}.json"))]

    def one(N):
        if GRIDFAM == "G":
            idx = Grids.idx(N)
            mus = [G.M[i] for i in idx[:-1]]
            g = dict(N=N, mus=mus, idx=idx)
        else:
            sys.path.insert(0, P5DIR)
            sys.path.insert(0, os.path.join(LEAN, "cert-gen-k4w"))
            import p5e_gen as PG
            import gen_k4w as K4W
            mus30 = PG.universal_grid(N)
            mus, cells = K4W.build(5, mus30)
            g = dict(N=N, mus=mus, wK=dict(plans=K4W.flat_plans(cells), Wp=[v for c in cells for v in c["wp"]],
                                           Wm=[v for c in cells for v in c["wm"]]))
        g.update(w2=plan_family("w2", g["mus"], f"{GRIDFAM}{N}"), w3=plan_family("w3", g["mus"], f"{GRIDFAM}{N}"),
                 generator="p55gen.py", code_hash=code_hash(), fam=GRIDFAM)
        path = os.path.join(WORK, "grids", f"pv_{N}.json" if GRIDFAM == "G" else f"pv{GRIDFAM}_{N}.json")
        with open(path + ".tmp", "w") as f:
            json.dump(g, f)
        os.replace(path + ".tmp", path)
        return N

    with ThreadPoolExecutor(max_workers=LEAN_SLOTS) as ex:
        for N in ex.map(one, todo):
            print(f"  grid G_{N}: plans written", flush=True)
    jobs, keys = [], []
    for N in ladder:
        g = G.pv(N)
        if GRIDFAM == "G":
            jobs.append("MERGEGRID " + J(*lp(G.M), *lp(g["mus"]), *lp(g["idx"])))
            jobs.append("MERGELO " + J(*lpp(G.WK[0]), *lpp(g["Wp"]), *lp(g["idx"])))
            jobs.append("MERGELO " + J(*lpp(G.WK[1]), *lpp(g["Wm"]), *lp(g["idx"])))
            keys += [(N, k) for k in ("mergeGrid", "mergeWp", "mergeWm")]
        else:
            jobs.append("WCHK " + J(*lp(g["mus"]), *lp(g["plansK"]), *lpp(g["Wp"]), *lpp(g["Wm"])))
            keys.append((N, "weightChk"))
        jobs.append("FAMW " + J(2, *lp(g["mus"]), *lp(g["plans2"]), *lpp(g["W2p"]), *lpp(g["W2m"])))
        jobs.append("FAMW " + J(3, *lp(g["mus"]), *lp(g["plans3"]), *lpp(g["W3p"]), *lpp(g["W3m"])))
        keys += [(N, k) for k in ("w2", "w3")]
    for name in XI_GRIDS:
        x = G.xi(name)
        jobs.append("FAMW " + J(11, *lp(x["mus"]), *lp(x["plans1"]), *lpp(x["W1p"]), *lpp(x["W1m"])))
        jobs.append("FAMW " + J(12, *lp(x["mus"]), *lp(x["plans2"]), *lpp(x["W2p"]), *lpp(x["W2m"])))
        keys += [(name, "xi1"), (name, "xi2")]
    jobs.append("LAMCHK 8")
    keys.append(("lam", "lamTableChk"))
    res = run_oracle(jobs, "grids_verify")
    bad = [k for k, r in zip(keys, res) if r != "1"]
    if bad:
        raise SystemExit(f"p55gen grids: checks false in the oracle: {bad}")
    print(f"p55gen grids: {len(jobs)} grid checks true ({len(LADDER)} PV grids, {len(XI_GRIDS)} Xi grids, lambda)")


# ---------------------------------------------------------------------------------------- corners
_ENG = None


def engine():
    """small55b's evaluator module (for gram_from_angles, raise_floor, angles), loaded once, at the tree's TAU."""
    global _ENG
    if _ENG is None:
        _ENG, _ = PT.load_engine(float(os.environ.get("P55T_TAU", "0.02")))
    return _ENG


def gram_of_cos(c, k):
    G = np.eye(k)
    pr = [(i, j) for i in range(k) for j in range(i + 1, k)]
    for (i, j), v in zip(pr, c):
        G[i, j] = G[j, i] = v
    return G


def raised_corner(lo, k, t_extra=0.0):
    """The evaluator's corner at the box's lower angles (gram_from_angles, raise_floor when not PSD), then blended
    toward the gamma0 cluster Z (entries 3/4, lambda_min 1/4) until lambda_min >= LAM_TARGET (plus t_extra), never
    below cos(lo). The blend only RAISES entries below 3/4 (an angle never grows), keeps entries at 3/4, and so keeps
    cornerChk and gminChk; it costs a few 1e-6 of angle."""
    sc = engine()
    lof = np.array(lo, dtype=float) / T
    G = sc.so.gram_from_angles(lof, k)
    if np.linalg.eigvalsh(G)[0] < 1e-12:
        G = sc.raise_floor(G, k)
        if G is None:
            return None
    lam = np.linalg.eigvalsh(G)[0]
    t = min(1.0, (max(0.0, (LAM_TARGET - lam) / (0.25 - lam)) if lam < LAM_TARGET else 0.0) + t_extra)
    Z = gram_of_cos([0.75] * (k * (k - 1) // 2), k)
    F = (1 - t) * G + t * Z
    c = np.cos(lof)
    pr = [(i, j) for i in range(k) for j in range(i + 1, k)]
    for q, (i, j) in enumerate(pr):
        v = max(F[i, j], c[q] + 2.0 ** -40)               # rounding of the rows moves a cosine by ~1e-14
        F[i, j] = F[j, i] = min(v, 0.75 + 2.0 ** -30) if c[q] <= 0.75 + 2.0 ** -40 else v
    return F


def corner_rows(F):
    """Integer rows (scale 2^48) of unit vectors realising F (Cholesky, rows normalised)."""
    L = np.linalg.cholesky(F)
    X = L / np.linalg.norm(L, axis=1)[:, None]
    return [int(round(v * T)) for v in X.flatten()]


def angle_lb(gf_hi):
    return [int(math.floor((math.acos(min(1.0, h / T)) - 2.0 ** -38) * T)) for h in gf_hi]


def make_pv_corners(leaves, tag):
    """leaves: dicts with lo, hi. Adds X, GF, a. A corner refused by any of cornerChk, angLBChk, gminChk, h3Chk is
    re-raised with a larger blend; returns the leaves refused after 5 rounds."""
    pend = list(range(len(leaves)))
    for L in leaves:
        L["blend"] = 0.0
    for rnd in range(5):
        jobs, ok = [], []
        for i in pend:
            L = leaves[i]
            F = raised_corner(L["lo"], 4, L["blend"])
            if F is None:
                continue
            L["X"] = corner_rows(F)
            jobs.append("GRAM " + J(*L["X"]))
            ok.append(i)
        res = run_oracle(jobs, f"{tag}_gram{rnd}")
        jobs2, ok2 = [], []
        for i, r in zip(ok, res):
            if r == "N":
                continue
            L = leaves[i]
            L["GF"] = [int(t) for t in r.split()]
            L["a"] = angle_lb(L["GF"][1::2])
            jobs2.append("PVCORNER " + J(*L["lo"], *L["hi"], *L["X"], *L["GF"], *L["a"]))
            ok2.append(i)
        res2 = run_oracle(jobs2, f"{tag}_corner{rnd}")
        done = {i for i, r in zip(ok2, res2) if r == "1 1 1 1"}
        pend = [i for i in pend if i not in done]
        if not pend:
            break
        for i in pend:
            leaves[i]["blend"] = max(1e-5, 16 * leaves[i]["blend"])
    return pend


def make_tri_corners(leaves, tag):
    """RL leaves: per triple m the 3-corner X3 (9 ints), GF3, a3, and the triple box triBox's Gram entries."""
    jobs, keys = [], []
    for li, L in enumerate(leaves):
        L["tri"] = [dict(blend=0.0) for _ in range(4)]
        for m in range(4):
            jobs += ["COSDN " + J(L["hi"][TRIPAIR[m][q]]) for q in range(3)]
            jobs += ["COSUP " + J(L["lo"][TRIPAIR[m][q]]) for q in range(3)]
            keys.append((li, m))
    res = run_oracle(jobs, f"{tag}_cos")
    for k, (li, m) in enumerate(keys):
        t = leaves[li]["tri"][m]
        t["cosdn"] = [int(x) for x in res[6 * k:6 * k + 3]]
        t["cosup"] = [int(x) for x in res[6 * k + 3:6 * k + 6]]
    pend = [(li, m) for li in range(len(leaves)) for m in range(4)]
    for rnd in range(5):
        jobs, ok = [], []
        for li, m in pend:
            L = leaves[li]
            t = L["tri"][m]
            lo3 = [L["lo"][TRIPAIR[m][q]] for q in range(3)]
            F = raised_corner(lo3, 3, t["blend"])
            if F is None:
                continue
            t["X"] = corner_rows(F)
            jobs.append("GRAM3 " + J(*t["X"]))
            ok.append((li, m))
        res = run_oracle(jobs, f"{tag}_gram3_{rnd}")
        jobs2, ok2 = [], []
        for (li, m), r in zip(ok, res):
            if r == "N":
                continue
            t = leaves[li]["tri"][m]
            t["GF"] = [int(x) for x in r.split()]
            t["a"] = angle_lb(t["GF"][1::2])
            jobs2.append("H3THREE " + J(*t["X"]))
            jobs2 += ["COSPT " + J(a) for a in t["a"]]
            ok2.append((li, m))
        res2 = run_oracle(jobs2, f"{tag}_tri{rnd}")
        done = set()
        for k, (li, m) in enumerate(ok2):
            t = leaves[li]["tri"][m]
            r = res2[4 * k:4 * k + 4]
            okk = r[0] == "1"
            for q in range(3):
                clo = int(r[1 + q].split()[0])
                g_lo, g_hi = t["GF"][2 * q], t["GF"][2 * q + 1]
                okk = okk and t["cosup"][q] <= g_lo and g_hi <= T - 1 and g_hi <= clo and t["a"][q] >= 0
            if okk:
                done.add((li, m))
        pend = [x for x in pend if x not in done]
        if not pend:
            break
        for li, m in pend:
            t = leaves[li]["tri"][m]
            t["blend"] = max(1e-5, 16 * t["blend"])
    return pend


# ---------------------------------------------------------------------------------------- PV selection
def pv_charge(leaves, tag):
    res = run_oracle(["CHARGE " + J(*L["a"], *L["hi"]) for L in leaves], f"{tag}_charge")
    for L, r in zip(leaves, res):
        L["charge"] = None if r == "N" else int(r)


def eval_pv(leaves, pairs_, grids, tag):
    """(leaf index, N) -> dict(claims=[(cS, c2, c3) per cell], bad, lower)."""
    jobs, keys = [], []
    for li, N in pairs_:
        g = grids.pv(N)
        for i in range(4):
            jobs.append("PVNODES " + J(i, *leaves[li]["GF"], *lp(g["mus"])))
            keys.append((li, N, i))
    res = run_oracle(jobs, tag + "_nodes")
    got = {}
    for (li, N, i), r in zip(keys, res):
        t = [int(x) for x in r.split()]
        n = len(t) // 7
        cS = [(t[7 * k], t[7 * k + 1]) for k in range(n)]
        c2 = [(t[7 * k + 2], t[7 * k + 3]) for k in range(n)]
        c3 = [(t[7 * k + 4], t[7 * k + 5]) for k in range(n)]
        bad = sum(1 for k in range(n) if t[7 * k + 6] != 1)
        e = got.setdefault((li, N), dict(claims=[None] * 4, bad=0))
        e["claims"][i] = (cS, c2, c3)
        e["bad"] += bad
    jobs, keys = [], []
    for (li, N), e in got.items():
        g = grids.pv(N)
        cl = e["claims"]
        jobs.append("LOWERPSI " + J(*[t for i in range(4) for t in lpp(cl[i][0])],
                                    *[t for i in range(4) for t in lpp(cl[i][1])],
                                    *[t for i in range(4) for t in lpp(cl[i][2])],
                                    *lpp(g["Wp"]), *lpp(g["Wm"]), *lpp(g["W2p"]), *lpp(g["W2m"]),
                                    *lpp(g["W3p"]), *lpp(g["W3m"])))
        keys.append((li, N))
    res = run_oracle(jobs, tag + "_lower")
    for k, r in zip(keys, res):
        got[k]["lower"] = None if r == "N" else int(r)
    return got


def pv_margin(L, e):
    if e["bad"] or e["lower"] is None or L.get("charge") is None:
        return None
    return e["lower"] - L["charge"] - TAU_CERT


def ladder_ge(x):
    for N in LADDER:
        if N >= x:
            return N
    return None


C_GUESS = {"G": 1.0, "U": 0.93}     # loss ~ C/N of the exact bracket on the PV grids, fitted on the sample (records)
TREE_TAU = float(os.environ.get("P55T_TAU", "0.02"))
DPV_LO = 0.0168


def first_guess(L):
    """The ladder N predicted from the tree's float margin m: the room val - charge - tau is m + DPV + TAU (the float
    evaluator's leaf rule) and the exact asymptote sits ~0.003 above it (sample records); N = 1.05 C / room."""
    room = L.get("m", 0.0) + DPV_LO + TREE_TAU - TAU_CERT / T + 0.003
    x = 1.05 * C_GUESS[GRIDFAM] / room if room > 0.004 else LADDER[-1]
    return ladder_ge(min(x, LADDER[-1])) or LADDER[-1]


def select_pv(leaves, grids, tag, first=None):
    """Least ladder N with lowerOfPsi - charge - tau >= 0, from the exact bracket. First try: the N predicted from the
    tree's float margin (first_guess); then one rung down on success, or the M - C/N fit through the tries on
    failure, verified upward. A lower end that FALLS as N grows (the node enclosures, not the bracket, limit the
    box) ends the search: the box is refined instead. Sets L['N'], L['claims'], L['lower'], L['margin'] (exact,
    scale 2^48), L['tried'], L['curve'], or L['fail']."""
    tried = {li: {} for li in range(len(leaves))}

    def run(pp, k):
        pp = [(li, N) for li, N in pp if N not in tried[li]]
        for key, e in eval_pv(leaves, pp, grids, f"{tag}_r{k}").items():
            tried[key[0]][key[1]] = e

    def ok_set(li):
        return sorted(N for N, e in tried[li].items() if (pv_margin(leaves[li], e) if pv_margin(leaves[li], e)
                                                          is not None else -1) >= 0)

    def falling(li):
        ev = sorted((N, e["lower"]) for N, e in tried[li].items() if e["lower"] is not None and e["bad"] == 0)
        return any(y2 <= y1 for (n1, y1), (n2, y2) in zip(ev, ev[1:]))

    live = [li for li, L in enumerate(leaves) if L.get("charge") is not None]
    run([(li, first or first_guess(leaves[li])) for li in live], 0)
    for k in range(1, 7):
        nxt = []
        for li in live:
            L = leaves[li]
            ok = ok_set(li)
            if falling(li) and not ok:
                continue
            if ok:
                best = ok[0]
                i = LADDER.index(best)
                if i > 0 and LADDER[i - 1] not in tried[li]:
                    lower_N = [N for N in tried[li] if N < best]
                    if not lower_N or max(lower_N) < LADDER[i - 1]:
                        nxt.append((li, LADDER[i - 1]))
                continue
            ev = sorted((N, e) for N, e in tried[li].items() if e["lower"] is not None and e["bad"] == 0)
            cand = None
            if len(ev) >= 2:
                (N1, e1), (N2, e2) = ev[-2], ev[-1]
                C = (e2["lower"] - e1["lower"]) / (1.0 / N1 - 1.0 / N2)
                room = e2["lower"] + C / N2 - L["charge"] - TAU_CERT
                if C > 0 and room > 0:
                    cand = ladder_ge(math.ceil(C * 1.03 / room))
            elif len(ev) == 1:
                N1, e1 = ev[0]
                room_f = (L.get("m", 0.0) + DPV_LO + TREE_TAU + 0.003) * T
                loss = room_f + L["charge"] - e1["lower"]
                if loss > 0 and room_f > TAU_CERT:
                    cand = ladder_ge(math.ceil(N1 * loss * 1.05 / (room_f - TAU_CERT)))
            top = max(tried[li]) if tried[li] else 0
            if cand is None or cand <= top:
                up = [N for N in LADDER if N > top]
                cand = up[0] if up else None
            if cand is not None and cand not in tried[li]:
                nxt.append((li, cand))
        if not nxt:
            break
        run(nxt, k)
    for li, L in enumerate(leaves):
        L["tried"] = sorted(tried[li])
        ok = ok_set(li)
        if not ok:
            L["fail"] = "falling" if falling(li) else "nmax"
            L["curve"] = {str(n): tried[li][n]["lower"] for n in sorted(tried[li])}
            continue
        N = ok[0]
        e = tried[li][N]
        L.update(N=N, claims=e["claims"], lower=e["lower"], margin=pv_margin(L, e),
                 curve={str(n): tried[li][n]["lower"] for n in sorted(tried[li])})


def pv_geo(L):
    return list(L["X"]) + list(L["GF"]) + list(L["a"]) + [0] * 6


def chunks(n):
    out, a = [], 0
    while a < n:
        k = min(CHUNK, n - a)
        out.append((a, k))
        a += k
    return out


def pv_checks(L, grids):
    g = grids.pv(L["N"])
    geo = pv_geo(L)
    cl = L["claims"]
    jobs = ["GRAMINSIDEL " + J(*lp(geo)),
            "PVCHK " + J(*lp(L["lo"] + L["hi"]), *lp(geo), *[t for i in range(4) for t in lpp(cl[i][0])],
                         *[t for i in range(4) for t in lpp(cl[i][1])], *[t for i in range(4) for t in lpp(cl[i][2])],
                         *lpp(g["Wp"]), *lpp(g["Wm"]), *lpp(g["W2p"]), *lpp(g["W2m"]), *lpp(g["W3p"]),
                         *lpp(g["W3m"]), TAU_CERT)]
    for i in range(4):
        for a, k in chunks(len(g["mus"])):
            jobs.append("NRUN " + J(*lp(geo), i, *lp(g["mus"]), *lpp(cl[i][0]), *lpp(cl[i][1]), *lpp(cl[i][2]), a, k))
    return jobs


# ---------------------------------------------------------------------------------------- RL selection
def rate_grid(nx):
    CM = (8 / 15) ** 0.2
    SXM = math.sqrt(1 - CM * CM)
    g = {T, 0}
    for i in range(1, nx):
        g.add(int(math.floor(math.cos(math.pi / 2 * i / nx) * T)))
    for c in (CM, SXM):
        g.add(int(math.floor(c * T)) - 2 ** 8)
        g.add(int(math.floor(c * T)) + 2 ** 8)
    return sorted(g, reverse=True)


def tri_box(L, m):
    """P55Check.triBox: per pair q of triple m, (cosDn(box hi), corner GF.hi)."""
    t = L["tri"][m]
    return [x for q in range(3) for x in (t["cosdn"][q], t["GF"][2 * q + 1])]


def tri_geo(t):
    return list(t["X"]) + list(t["GF"])


RL_SETTINGS = [("R32", 40, 0), ("R32", 80, 0), ("R96", 40, 0), ("R96", 80, 0), ("R32", 120, 0), ("R96", 120, 0),
               ("R32", 120, 1), ("R96", 120, 1)]       # (Xi grid, rate NX, rate j), cheapest first (sec 11.1, 14.6)


def select_rl(leaves, grids, tag):
    """Per RL leaf: the lambda ends; then the cheapest setting (Xi grid, rate NX, j) of RL_SETTINGS under which the
    rule's arithmetic 2 tau T <= 2 (T sum L - sum ch) - T sum u holds, computing each setting's pieces (Xi lower ends
    on a grid, rate claims = rate3Chk's largest accepted claim) only for the leaves still unresolved. Sets L['xi'],
    L['nx'], L['j'], L['r'], L['c1'], L['c2'], L['xiLow'], L['rl_margin'] or L['fail']."""
    res = run_oracle([f"LAMUP {L['lo'][q]}" for L in leaves for q in range(6)], f"{tag}_lam")
    for k, L in enumerate(leaves):
        L["u"] = [None if r == "N" else int(r) for r in res[6 * k:6 * k + 6]]
        L["xiL"], L["rates"] = {}, {}
    todo = [L for L in leaves if all(u is not None for u in L["u"])]
    for L in leaves:
        if L not in todo:
            L["fail"] = "lambda"
    for name, nx, j in RL_SETTINGS:
        if not todo:
            break
        need = [L for L in todo if name not in L["xiL"]]
        if need:
            x = grids.xi(name)
            jobs, keys = [], []
            for li, L in enumerate(need):
                for m in range(4):
                    for i in range(3):
                        jobs.append("XINODES " + J(i, *lp(tri_geo(L["tri"][m])), *lp(x["mus"])))
                        keys.append((li, m, i))
            res = run_oracle(jobs, f"{tag}_xin_{name}")
            cl = {}
            for (li, m, i), r in zip(keys, res):
                t = [int(v) for v in r.split()]
                n = len(t) // 5
                e = cl.setdefault((li, m), dict(c1=[None] * 3, c2=[None] * 3, bad=0))
                e["c1"][i] = [(t[5 * k], t[5 * k + 1]) for k in range(n)]
                e["c2"][i] = [(t[5 * k + 2], t[5 * k + 3]) for k in range(n)]
                e["bad"] += sum(1 for k in range(n) if t[5 * k + 4] != 1)
            jobs, keys = [], []
            for (li, m), e in cl.items():
                jobs.append("LOWERXI " + J(*[v for i in range(3) for v in lpp(e["c1"][i])],
                                           *[v for i in range(3) for v in lpp(e["c2"][i])],
                                           *lpp(x["W1p"]), *lpp(x["W1m"]), *lpp(x["W2p"]), *lpp(x["W2m"])))
                keys.append((li, m))
            res = run_oracle(jobs, f"{tag}_xil_{name}")
            for (li, m), r in zip(keys, res):
                e = cl[(li, m)]
                e["L"] = None if (r == "N" or e["bad"]) else int(r)
                need[li]["xiL"].setdefault(name, [None] * 4)[m] = e
        need = [L for L in todo if (nx, j) not in L["rates"]]
        if need:
            jobs, keys = [], []
            for li, L in enumerate(need):
                for m in range(4):
                    G = tri_box(L, m)
                    for q in range(3):
                        jobs.append("RATEMIN " + J(*G, q, j, RATE_K, *lp(rate_grid(nx))))
                        keys.append((li, m, q))
            res = run_oracle(jobs, f"{tag}_rate_{nx}_{j}")
            for (li, m, q), r in zip(keys, res):
                v = None if r == "N" else (0 if r == "E" else int(r))
                need[li]["rates"].setdefault((nx, j), [[None] * 3 for _ in range(4)])[m][q] = v
        nxt = []
        for L in todo:
            xs, R = L["xiL"][name], L["rates"][(nx, j)]
            if any(e["L"] is None for e in xs) or any(v is None for row in R for v in row):
                nxt.append(L)
                continue
            ch = sum((L["hi"][TRIPAIR[m][q]] - L["tri"][m]["a"][q]) * max(0, -R[m][q]) for m in range(4) for q in range(3))
            lhs = 2 * TAU_CERT * T
            rhs = 2 * (sum(e["L"] for e in xs) * T - ch) - T * sum(L["u"])
            if rhs < lhs:
                nxt.append(L)
                continue
            L.update(xi=name, nx=nx, j=j, rl_margin=(rhs - lhs) // (2 * T), r=R, c1=[xs[m]["c1"] for m in range(4)],
                     c2=[xs[m]["c2"] for m in range(4)], xiLow=[xs[m]["L"] for m in range(4)])
        todo = nxt
    for L in todo:
        L["fail"] = "rule"
    for L in leaves:                      # the per-setting pieces are search state, not results
        L.pop("xiL", None)
        L.pop("rates", None)


def rate_cert(L):
    return [L["j"], RATE_K] + rate_grid(L["nx"])


def rl_checks(L, grids):
    x = grids.xi(L["xi"])
    geo = [tri_geo(L["tri"][m]) for m in range(4)]
    ar = [L["tri"][m]["a"] + L["r"][m] for m in range(4)]
    cert = rate_cert(L)
    jobs = ["RLCHK " + J(*lp(L["lo"] + L["hi"]), *[v for m in range(4) for v in lp(geo[m])],
                         *[v for m in range(4) for v in lp(ar[m])],
                         *[v for m in range(4) for q in range(3) for v in lp(cert)],
                         *[v for m in range(4) for i in range(3) for v in lpp(L["c1"][m][i])],
                         *[v for m in range(4) for i in range(3) for v in lpp(L["c2"][m][i])],
                         *lpp(x["W1p"]), *lpp(x["W1m"]), *lpp(x["W2p"]), *lpp(x["W2m"]), TAU_CERT)]
    for m in range(4):
        jobs.append("XITRI " + J(*lp(geo[m]), *lp(x["mus"]), *[v for i in range(3) for v in lpp(L["c1"][m][i])],
                                 *[v for i in range(3) for v in lpp(L["c2"][m][i])]))
    return jobs


# ---------------------------------------------------------------------------------------- reading the tree
def read_tree_leaves(run, kinds=("P", "R")):
    """Every leaf of the done items of a p55tree run, with its box: [(kind, cls, m, lo, hi, item)]."""
    import glob
    out = []
    for f in sorted(glob.glob(os.path.join(run, "done", "*.json"))):
        d = json.load(open(f))
        stack = [(d["lo"], d["hi"])]
        for r in d["rec"]:
            if r[0] == "O":
                stack.pop()
                continue
            lo, hi = stack.pop()
            if r[0] in ("S", "E?"):
                q, mid = r[-2], r[-1]
                h1 = list(hi); h1[q] = mid
                l2 = list(lo); l2[q] = mid
                stack.append((l2, hi))
                stack.append((lo, h1))
            elif r[0] in kinds:
                out.append(dict(kind=r[0], cls=r[1], m=r[2], lo=lo, hi=hi, item=d["id"]))
        assert not stack, f"p55gen: item {d['id']} record does not close"
    return out



# ---------------------------------------------------------------------------------------- the tree
def assemble(run, only=None):
    """The global tree of a p55tree run (restricted to the done items named in `only` when given: a unit cut is made
    on a snapshot of a running walk, and node ids depend on which items are done): nodes (id, lo, hi, depth, kind, q/mid/kids for splits, cls/m for leaves,
    v for EMPTY), from init.json's above-frontier nodes and the done items; a node whose item is not done is
    kind 'open'."""
    import glob
    meta = json.load(open(os.path.join(run, "init.json")))
    items = {}
    for f in glob.glob(os.path.join(run, "done", "*.json")):
        if only is not None and os.path.basename(f)[:-5] not in only:
            continue
        d = json.load(open(f))
        if d["tree_hash"] != meta["tree_hash"]:
            raise SystemExit(f"p55gen: REFUSED, item {d['id']} has tree hash {d['tree_hash']} != {meta['tree_hash']}")
        items[d["id"]] = d
    nodes = []

    def new(lo, hi, depth):
        nodes.append(dict(id=len(nodes), lo=lo, hi=hi, depth=depth))
        return nodes[-1]

    def put(n, r):
        k = r[0]
        if k in ("S", "E?"):
            n.update(kind="split", q=r[-2], mid=r[-1], nowit=(k == "E?"))
        elif k == "Y":
            n["kind"] = "symm"
        elif k == "E":
            n.update(kind="empty", v=r[1:5])
        elif k == "X":
            n["kind"] = "stuck"
        else:
            n.update(kind="leaf", lk=k, cls=r[1], m=r[2])

    def kids_of(n):
        q, mid = n["q"], n["mid"]
        h1 = list(n["hi"]); h1[q] = mid
        l2 = list(n["lo"]); l2[q] = mid
        a, b = new(list(n["lo"]), h1, n["depth"] + 1), new(l2, list(n["hi"]), n["depth"] + 1)
        n["kids"] = [a["id"], b["id"]]
        return a, b

    def grow_item(n, iid):
        """Fill the subtree at node n from item iid's record (spilled sub-items recursively)."""
        d = items.get(iid)
        if d is None:
            n["kind"] = "open"
            n["item"] = iid
            return
        assert d["lo"] == n["lo"] and d["hi"] == n["hi"], f"item {iid} box mismatch"
        stack = [n]
        for r in d["rec"]:
            x = stack.pop()
            if r[0] == "O":
                grow_item(x, r[1])
                continue
            put(x, r)
            if x["kind"] == "split":
                a, b = kids_of(x)
                stack.append(b)
                stack.append(a)
        assert not stack

    lo0, hi0 = meta["root"]
    root = new(lo0, hi0, 0)
    bypath = {"r": root}
    for path, r in meta["above"]:
        n = bypath[path]
        put(n, r)
        if n["kind"] == "split":
            a, b = kids_of(n)
            bypath[path + "0"], bypath[path + "1"] = a, b
    for iid in meta["open"]:
        grow_item(bypath[iid[1:]], iid)
    return nodes, meta


def complete(nodes):
    """node id -> True iff its subtree has no open node."""
    ok = {}
    for n in reversed(nodes):                 # children have larger ids than parents
        if n.get("kind") == "split":
            ok[n["id"]] = ok[n["kids"][0]] and ok[n["kids"][1]]
        else:
            ok[n["id"]] = n.get("kind") != "open"
    return ok


def est_cost(n):
    """Estimated kernel seconds of a shipped leaf (LOADED units of plans/small55.md sec 11.1, sec 14.6): a PV leaf
    4 (N + 2) node evaluations at 1.2 s plus 10 s of box checks; an RL leaf 4 Xi runs and 12 rate checks plus 10 s."""
    if n.get("kind") != "leaf":
        return 0
    if n["lk"] == "P":
        N = n.get("N") or first_guess(n)
        return 4 * (N + 2) * 1.2 + 10
    return 4 * 11 * 3 + 12 * 2.5 + 10


def cut_units(nodes, budget, ok, root_id=0, empty_max=256, ext_max=200):
    """k4gen's cut: maximal complete subtrees within the budget (estimated kernel s), <= empty_max inline EMPTY
    leaves and <= ext_max ext boxes, collapsed and repeated. Returns [dict(unit, root, leaves, child_units, ...)]
    numbered so that every child precedes its parent; units only over complete subtrees."""
    by = {n["id"]: n for n in nodes}
    collapsed, unit_of = set(), {}

    def stats(nid):
        order, stack = [], [nid]
        while stack:
            v = stack.pop()
            order.append(v)
            if by[v].get("kind") == "split" and v not in collapsed:
                stack.extend(by[v]["kids"])
        S = {}
        for v in reversed(order):
            n = by[v]
            if v in collapsed:
                S[v] = (0, 0, 1)
            elif n.get("kind") == "split":
                a, b = (S[k] for k in n["kids"])
                S[v] = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
            elif n.get("kind") == "leaf":
                S[v] = (est_cost(n), 0, 1)
            elif n.get("kind") == "empty":
                S[v] = (0, 1, 0)
            else:
                S[v] = (0, 0, 0)
        return S

    rounds = 0
    while root_id not in collapsed and rounds < 12:
        S = stats(root_id)
        stack, cut = [root_id], []
        while stack:
            v = stack.pop()
            n = by[v]
            if v in collapsed or n.get("kind") != "split":
                continue
            s = S[v]
            if ok[v] and s[0] <= budget and s[1] <= empty_max and s[2] <= ext_max:
                cut.append(v)
            else:
                stack.extend(n["kids"])
        if not cut:
            break
        for v in cut:
            unit_of[v] = len(unit_of)
            collapsed.add(v)
        rounds += 1
    units = []
    for v, k in sorted(unit_of.items(), key=lambda t: t[1]):
        leaves, kids_u, empties, symms = [], [], 0, 0
        stack, first = [v], True
        while stack:
            x = stack.pop()
            if x in collapsed and not first:
                kids_u.append(unit_of[x])
                continue
            first = False
            n = by[x]
            if n["kind"] == "split":
                stack.extend(n["kids"])
            elif n["kind"] == "leaf":
                leaves.append(x)
            elif n["kind"] == "empty":
                empties += 1
            else:
                symms += 1
        units.append(dict(unit=k, root=v, leaves=sorted(leaves), child_units=sorted(kids_u), empties=empties,
                          symms=symms, est_s=sum(est_cost(by[x]) for x in leaves)))
    return units, rounds


# ---------------------------------------------------------------------------------------- select a unit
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


def refine(failed, local, next_id, W, tag):
    """Split every failing leaf by the evaluator's own rule (its float evaluate on the box); children are SYMM,
    EMPTY (witness, oracle-checked) or new leaves to select. Returns the new leaves."""
    new_leaves, new_empty = [], []
    for L in failed:
        r, kids = W.node(L["lo"], L["hi"])
        if not kids:                                       # the evaluator calls it a leaf again: split the widest
            r, kids = W.split(L["lo"], L["hi"], W.widest(L["lo"], L["hi"]), ["S"])
        ids = []
        for lo, hi in kids:
            c = dict(id=next_id[0], lo=lo, hi=hi, depth=L["depth"] + 1)
            next_id[0] += 1
            local[c["id"]] = c
            ids.append(c["id"])
            rr, kk = W.node(lo, hi)
            if rr[0] == "Y":
                c["kind"] = "symm"
            elif rr[0] == "E":
                c.update(kind="empty", v=rr[1:5])
                new_empty.append(c)
            elif rr[0] in ("P", "R"):
                c.update(kind="leaf", lk=rr[0], cls=rr[1], m=rr[2])
                new_leaves.append(c)
            else:                                          # a split or an EMPTY without witness: a leaf to try,
                c.update(kind="leaf", lk="P", cls="P?", m=-1.0)   # refined again if it fails
                new_leaves.append(c)
        for key in list(L.keys()):
            if key not in ("id", "lo", "hi", "depth"):
                L.pop(key)
        L.update(kind="split", q=r[-2], mid=r[-1], kids=ids, refined=True)
    if new_empty:
        res = run_oracle(["EMPTY " + J(*c["lo"], *c["hi"], *c["v"]) for c in new_empty], f"{tag}_empty")
        for c, rr in zip(new_empty, res):
            if rr != "1":
                c.pop("v")
                c.update(kind="leaf", lk="P", cls="P?", m=-1.0)
                new_leaves.append(c)
    return new_leaves


def select_leaves(leaves, grids, tag):
    """Corners, charges and selection for a batch of leaves of both kinds; sets L['fail'] where nothing passes."""
    pv = [L for L in leaves if L["lk"] == "P"]
    rl = [L for L in leaves if L["lk"] == "R"]
    if pv:
        for i in make_pv_corners(pv, tag + "_pv"):
            pv[i]["fail"] = True
        live = [L for L in pv if not L.get("fail")]
        pv_charge(live, tag)
        select_pv(live, grids, tag)
    if rl:
        for li, m in make_tri_corners(rl, tag + "_rl"):
            rl[li]["fail"] = True
        live = [L for L in rl if not L.get("fail")]
        select_rl(live, grids, tag)
        for L in rl:                     # an RL box the rule cannot carry is tried as a PV box before any split
            if L.get("fail") and not L.get("pv_tried"):
                L["pv_tried"] = True
    retry = [L for L in rl if L.get("fail") and L.get("pv_tried") and not L.get("as_pv")]
    if retry:
        for L in retry:
            L.pop("fail")
            L["lk"] = "P"
            L["as_pv"] = True
        select_leaves(retry, grids, tag + "_asPV")


def unit_checks(local, root, unit_roots, grids):
    code, ks = tree_code(local, root, unit_roots)
    rootbox = local[root]["lo"] + local[root]["hi"]
    boxes = [local[x]["lo"] + local[x]["hi"] for _, x in ks]
    leaves = [local[x] for kind, x in ks if kind == "leaf"]
    jobs = ["COVER " + J(*lp(code), *lp(rootbox), len(boxes), *[t for b in boxes for t in lp(b)])]
    for L in leaves:
        jobs += pv_checks(L, grids) if L["lk"] == "P" else rl_checks(L, grids)
    return dict(code=code, ks=ks, rootbox=rootbox, boxes=boxes, leaves=leaves, jobs=jobs)


def tree_code(local, root, unit_roots):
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
        elif n["kind"] == "empty":
            code += [3] + list(n["v"])
        else:
            raise SystemExit(f"p55gen: node {x} of kind {n['kind']} in a unit")
    return code, ks


LEAF_KEYS = ("id", "lo", "hi", "depth", "lk", "cls", "m", "X", "GF", "a", "blend", "charge", "N", "claims", "lower",
             "margin", "tried", "curve", "tri", "u", "xi", "nx", "j", "r", "c1", "c2", "xiLow", "rl_margin", "as_pv")


def leaf_kernel_s(L, grids):
    """KERNEL_S's price of certifying a selected leaf (EMPTY/SYMM: 0)."""
    if L.get("kind") != "leaf":
        return 0.0
    if L["lk"] == "P":
        return 4 * len(grids.pv(L["N"])["mus"]) * KERNEL_S["node"] + KERNEL_S["pvbox"]
    return KERNEL_S[L["xi"]]


def cost_split(own, local, next_id, W, grids, tag):
    """Lever (a), one level: split every selected leaf once by the evaluator's own rule (refine, on a copy), select
    the children together, and keep the split where every child passes and the children cost less than the leaf
    under KERNEL_S. Returns the (unit, leaf) pairs that were split. Measured: -12.3 % of the kernel model on top of
    the grid cap (plan sec 20.10)."""
    trials = []
    for uk, L in own:
        Lt = {k: L[k] for k in ("id", "lo", "hi", "depth", "lk", "cls", "m")}
        tl = {Lt["id"]: Lt}
        kids = refine([Lt], tl, next_id, W, f"{tag}_c{L['id']}")
        trials.append((uk, L, Lt, tl, kids))
    allk = [c for t in trials for c in t[4]]
    if allk:
        select_leaves(allk, grids, f"{tag}_cs")
    done = []
    for uk, L, Lt, tl, kids in trials:
        if any(c.get("fail") for c in kids):
            continue
        c1 = sum(leaf_kernel_s(n, grids) for i, n in tl.items() if i != Lt["id"])
        if c1 < leaf_kernel_s(L, grids):
            for i, n in tl.items():
                local[uk][i] = n
            done.append((uk, L))
    print(f"p55gen select {tag}: cost-aware split: {len(done)} of {len(own)} leaves split", flush=True)
    return done


def phase_select(args):
    """Select a batch of units together (one oracle run serves the batch), refine failures, verify every check of
    every unit through the oracle, and write work/units/U<k>.json."""
    un = json.load(open(os.path.join(WORK, f"units_{args.tag}.json")))
    nodes, meta = assemble(args.run, set(un["items"]))
    unit_roots = {u["root"] for u in un["units"]}
    grids = Grids()
    print(f"p55gen select: shared grid data verified against GridData.lean (sha16 {grid_data_check(grids)})",
          flush=True)
    W = PT.Walker(meta["tau"])
    by = {n["id"]: n for n in nodes}
    todo = [int(x) for x in args.units.split(",")]
    tag = f"U{todo[0]}" + (f"-{todo[-1]}x{len(todo)}" if len(todo) > 1 else "")
    local, pending = {}, []
    next_id = [len(nodes)]
    stats = {}
    for uk in todo:
        u = un["units"][uk]
        order = unit_order(by, u["root"], unit_roots)
        local[uk] = {x: dict(by[x]) for x in order}
        stats[uk] = dict(refined=0)
        pending += [(uk, local[uk][x]) for x in order if local[uk][x]["kind"] == "leaf"
                    and not (x in unit_roots and x != u["root"])]
    rounds = 0
    ck = os.path.join(SCRATCH, f"select_{args.tag}_{tag}.json")       # the batch's selection, kept for a re-verify
    resumed = args.resume and os.path.exists(ck)
    if resumed:
        saved = json.load(open(ck))
        local = {int(uk): {int(x): n for x, n in d.items()} for uk, d in saved["local"].items()}
        stats, rounds, pending = {int(k): v for k, v in saved["stats"].items()}, saved["rounds"], []
        print(f"p55gen select {tag}: resumed the selection from {ck}", flush=True)
    dropped = set()
    while pending:
        rounds += 1
        if rounds > MAX_ROUNDS:
            dropped = {uk for uk, _ in pending}
            print(f"p55gen select {tag}: {len(pending)} boxes of units {sorted(dropped)} still fail after "
                  f"{MAX_ROUNDS} refinement rounds: those units are DROPPED, the others written", file=sys.stderr,
                  flush=True)
            break
        select_leaves([L for _, L in pending], grids, f"{tag}_s{rounds}")
        failed = [(uk, L) for uk, L in pending if L.get("fail")]
        nxt = []
        for uk, L in failed:
            stats[uk]["refined"] += 1
            for c in refine([L], local[uk], next_id, W, f"{tag}_f{rounds}"):
                nxt.append((uk, c))
        pending = nxt
    todo = [uk for uk in todo if uk not in dropped]
    if SPLIT == "cost1" and not resumed:
        own = [(uk, n) for uk in todo for x, n in local[uk].items() if n.get("kind") == "leaf"
               and not (x in unit_roots and x != un["units"][uk]["root"])]
        for uk, n in cost_split(own, local, next_id, W, grids, tag):
            stats[uk]["cost_split"] = stats[uk].get("cost_split", 0) + 1
    with open(ck + ".tmp", "w") as f:
        json.dump(dict(local={uk: d for uk, d in local.items()}, stats=stats, rounds=rounds), f)
    os.replace(ck + ".tmp", ck)
    jobs, spans, built = [], [], []
    for uk in todo:
        b = unit_checks(local[uk], un["units"][uk]["root"], unit_roots, grids)
        spans.append((len(jobs), len(jobs) + len(b["jobs"])))
        jobs += b["jobs"]
        built.append(b)
    res = run_oracle(jobs, f"{tag}_verify")
    for uk, (a0, a1), b in zip(todo, spans, built):
        r = res[a0:a1]
        if any(x != "1" for x in r):
            bad = sorted({j.split()[0] for j, x in zip(b["jobs"], r) if x != "1"})
            raise SystemExit(f"p55gen select U{uk}: {sum(1 for x in r if x != '1')} checks false: {bad}")
        u = un["units"][uk]
        own = [x for x in unit_order(local[uk], u["root"], unit_roots) if not (x in unit_roots and x != u["root"])]
        out = dict(generator="p55gen_v2.py", code_hash=code_hash(), input_hash=input_hash(), tree_hash=meta["tree_hash"],
                   tau=TAU_CERT, unit=uk, root=u["root"], rootbox=b["rootbox"], code=b["code"],
                   ks=[dict(kind=k, node=x, box=bx) for (k, x), bx in zip(b["ks"], b["boxes"])],
                   child_units=[un_index(un, x) for k, x in b["ks"] if k == "unit"],
                   leaves=[{k: L.get(k) for k in LEAF_KEYS} for L in b["leaves"]],
                   counts=dict(empty=sum(1 for x in own if local[uk][x]["kind"] == "empty"),
                               symm=sum(1 for x in own if local[uk][x]["kind"] == "symm"),
                               pv=sum(1 for L in b["leaves"] if L["lk"] == "P"),
                               rl=sum(1 for L in b["leaves"] if L["lk"] == "R"),
                               node_evals=sum(4 * len(grids.pv(L["N"])["mus"]) for L in b["leaves"] if L["lk"] == "P"),
                               checks_verified=len(r)), stats=dict(stats[uk], rounds=rounds))
        os.makedirs(os.path.join(WORK, "units"), exist_ok=True)
        path = os.path.join(WORK, "units", f"U{uk}.json")
        with open(path + ".tmp", "w") as f:
            json.dump(out, f)
        os.replace(path + ".tmp", path)
        print(f"p55gen select U{uk}: {out['counts']}, refined {stats[uk]['refined']} -> {path}", flush=True)
    if dropped:
        raise SystemExit(f"p55gen select {tag}: units {sorted(dropped)} DROPPED (a box still fails after {MAX_ROUNDS} "
                         f"refinement rounds); the other {len(todo)} units were written")


def un_index(un, root_node):
    for u in un["units"]:
        if u["root"] == root_node:
            return u["unit"]
    raise KeyError(root_node)


def done_items(run):
    import glob
    return sorted(os.path.basename(f)[:-5] for f in glob.glob(os.path.join(run, "done", "*.json")))


def phase_units(args):
    items = done_items(args.run)
    nodes, meta = assemble(args.run, set(items))
    ok = complete(nodes)
    units, rounds = cut_units(nodes, args.budget, ok)
    top = None
    out = dict(generator="p55gen.py", code_hash=code_hash(), tree_hash=meta["tree_hash"], run=args.run,
               budget=args.budget, rounds=rounds, complete=ok[0], items=items, units=units,
               top=next((u["unit"] for u in units if u["root"] == 0), None))
    path = os.path.join(WORK, f"units_{args.tag}.json")
    with open(path + ".tmp", "w") as f:
        json.dump(out, f)
    os.replace(path + ".tmp", path)
    ev = [u["est_s"] for u in units]
    print(f"p55gen units: {len(units)} units in {rounds} rounds (tree complete: {ok[0]}); est kernel s per unit "
          f"median {int(np.median(ev)) if ev else 0}, max {int(max(ev)) if ev else 0} -> {path}")



# ---------------------------------------------------------------------------------------- emit
NS = "Sausage.Small.P55.Rows"
TAB = "Sausage.Small.P55.Tab.tab"
EVP = "(fun _ : Unit => regionLayers 48 24)"
EVX = "(arcLayers 48 24)"
HYP = f"P55Hyps 48 {TAB} (rate3Chk 48)"
OPEN = "open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4 Sausage.Small.P55"


def il(name, xs):
    return f'int_list_def {name} := "' + " ".join(str(x) for x in xs) + '"'


def ipl(name, ps):
    return f'int_pair_list_def {name} := "' + " ".join(f"{a} {b}" for a, b in ps) + '"'


def header(title, body, grid_hash=None):
    gd = (f" Shared grid data `GridData.lean` sha256 `{grid_hash}` (16-hex prefix)." if grid_hash else "")
    return (f"/-!\n# {title}\n\nSTATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-p55/p55gen_v2.py`, "
            f"do not edit) — lanes p55gen and p55prep, 2026-10-14. Generator content hash `{code_hash()}` (sha256 of "
            f"`p55gen_v2.py`, `p55oracle.lean`, `p55tree.py` and the engine files they load, and the settings below; "
            f"16-hex prefix); inputs hash `{input_hash()}` (the project modules the certificate's checks import, and "
            f"the shipped rate table). Settings: floor tau {TAU_CERT} (scale 2^48), point-value grid family "
            f"{GRIDFAM}, {CHUNK} nodes per node-run theorem, selection split rule {SPLIT}.{gd}\n\n"
            f"{body}\n-/\n")


def tau_lit():
    return f"({TAU_CERT})"


def rc_name(nx, j):
    return f"rc{nx}_{j}"


def emit_grid_data(grids):
    fam = ("nodes `round(k 128 / N)` of the `k = 4` master grid, then `μ = 4`; `wK4 5` merged from the master cells "
           "as exact sums" if GRIDFAM == "G" else "N cells adapted to the layer profile of the γ₀ cluster, then the "
           "node beyond which every cap is empty; `wK4 5` with its check plans")
    body = (f"Shared data of the `(5,5)` box certificates (`lem:small` at `(5,5)` via `cor:five-from-four`): the "
            f"point-value grids (N = {', '.join(map(str, LADDER))}; {fam}), the layer weight "
            f"families `wPsiB 5 2`, `wPsiB 5 3` with their check plans, the `Ξ` grids {', '.join(XI_GRIDS)} with "
            f"their weights and plans, the `λ` table (`lem:region3`), and the rate checker's certificates "
            f"`j :: k :: grid` (`eq:layer-rate`). Data only; the checks are in the grid check modules.")
    out = ["import SausageLean.Small.IntLit", "", header("(5,5) certificate: shared grid data", body), "",
           f"namespace {NS}.Data", ""]
    for N in LADDER:
        g = grids.pv(N)
        n = len(g["mus"])
        out += [f"-- grid {GRIDFAM}_{N}: {n} nodes", il(f"mus{N}", g["mus"])]
        out += ([f"def idx{N} : List Nat := [{', '.join(str(i) for i in g['idx'])}]"] if GRIDFAM == "G" else
                [il(f"plansK_{N}", g["plansK"])])
        out += [
                f"theorem mus{N}_len : mus{N}.length = {n} := by decide +kernel",
                f"def auxU{N} : List Unit := List.replicate {n} ()",
                ipl(f"Wp{N}", g["Wp"]), ipl(f"Wm{N}", g["Wm"]), il(f"plans2_{N}", g["plans2"]),
                ipl(f"W2p{N}", g["W2p"]), ipl(f"W2m{N}", g["W2m"]), il(f"plans3_{N}", g["plans3"]),
                ipl(f"W3p{N}", g["W3p"]), ipl(f"W3m{N}", g["W3m"]), ""]
    for name in XI_GRIDS:
        x = grids.xi(name)
        out += [f"-- Ξ grid {name}: {len(x['mus'])} nodes", il(f"mus{name}", x["mus"]),
                il(f"plansX1_{name}", x["plans1"]), ipl(f"W1p{name}", x["W1p"]), ipl(f"W1m{name}", x["W1m"]),
                il(f"plansX2_{name}", x["plans2"]), ipl(f"W2p{name}", x["W2p"]), ipl(f"W2m{name}", x["W2m"]), ""]
    out += ["-- the λ table: entries (γ, an upper end of λ(γ)), γ every 0.25° from γ₀", ipl("lam", Grids.lam_table()), ""]
    for nx in RATE_NX:
        for j in (0, 1):
            out.append(il(rc_name(nx, j), [j, RATE_K] + rate_grid(nx)))
    out += ["", f"end {NS}.Data", ""]
    return "\n".join(out)


def emit_grid_check(grids, Ns):
    wk = ("`mergeGridOk` against the `k = 4` master grid, `mergeLoOk` of the merged `wK4 5` weights against the master "
          "cells" if GRIDFAM == "G" else "`weightChk` of the `wK4 5` cell weights")
    body = (f"Kernel checks of the shared grid data for the point-value grids N = {', '.join(map(str, Ns))}: per grid "
            f"{wk}, and `famWeightChk` for the two layer weight families.")
    imps = (["import SausageLean.Small.K4WeightMergeDefs", "import SausageLean.Small.K4WeightGrid",
             "import SausageLean.Small.K4Weight5"] if GRIDFAM == "G" else ["import SausageLean.Small.K4WeightCheck"])
    out = ["import SausageLean.Small.P55WeightFam"] + imps + ["import P55Rows.GridData", "",
           header("(5,5) certificate: grid checks", body),
           "-- `decide +kernel` over a weight certificate runs past the default heartbeat budget.",
           "set_option maxHeartbeats 0", "", f"namespace {NS}.Data", "", OPEN, ""]
    for N in Ns:
        if GRIDFAM == "G":
            out += [f"theorem grid{N}_ok : mergeGridOk musMaster mus{N} idx{N} = true := by decide +kernel",
                    f"theorem Wp{N}_ok : mergeLoOk Wpfive Wp{N} idx{N} = true := by decide +kernel",
                    f"theorem Wm{N}_ok : mergeLoOk Wmfive Wm{N} idx{N} = true := by decide +kernel"]
        else:
            out += [f"theorem wK_{N}_ok : weightChk 48 40 5 mus{N} plansK_{N} Wp{N} Wm{N} = true := by decide +kernel"]
        out += [f"theorem w2_{N}_ok : famWeightChk 48 (w2Fam 48 40) mus{N} plans2_{N} W2p{N} W2m{N} = true := by decide +kernel",
                f"theorem w3_{N}_ok : famWeightChk 48 (w3Fam 48 40) mus{N} plans3_{N} W3p{N} W3m{N} = true := by decide +kernel",
                ""]
    out += [f"end {NS}.Data", ""]
    return "\n".join(out)


def emit_grid_check_xi():
    body = ("Kernel checks of the `Ξ` grids' weights (`famWeightChk` for the two `Ξ` layer families) and of the `λ` "
            "table (`lamTableChk`).")
    out = ["import SausageLean.Small.P55XiWeightFam", "import SausageLean.Small.P55LamTable", "import P55Rows.GridData", "",
           header("(5,5) certificate: Ξ grid and λ table checks", body),
           "-- `decide +kernel` over a weight certificate runs past the default heartbeat budget.",
           "set_option maxHeartbeats 0", "", f"namespace {NS}.Data", "", OPEN, ""]
    for name in XI_GRIDS:
        out += [f"theorem xi1_{name}_ok : famWeightChk 48 (xi1Fam 48) mus{name} plansX1_{name} W1p{name} W1m{name} = true := by decide +kernel",
                f"theorem xi2_{name}_ok : famWeightChk 48 (xi2Fam 48) mus{name} plansX2_{name} W2p{name} W2m{name} = true := by decide +kernel"]
    out += ["theorem lam_ok : lamTableChk 48 40 8 lam = true := by decide +kernel", "", f"end {NS}.Data", ""]
    return "\n".join(out)


GRID_GROUPS = [LADDER[i:i + 4] for i in range(0, len(LADDER), 4)]


def emit_grid_sem():
    body = ("The weight hypotheses of the leaves, per grid: `PsiWeights` from the `wK4 5` weights ("
            + ("merged: `mergeWeights_five_hWp`, `mergeWeights_five_hWm`" if GRIDFAM == "G" else "`weightChk`")
            + ") and the two family certificates; `XiWeights` from the two `Ξ` family certificates.")
    out = ["import SausageLean.Small.P55SoundPoint", "import SausageLean.Small.P55Sound"] + \
          (["import SausageLean.Small.K4WeightMerge"] if GRIDFAM == "G" else []) + \
          [f"import P55Rows.GridCheck{k}" for k in range(len(GRID_GROUPS))] + ["import P55Rows.GridCheckXi", "",
           header("(5,5) certificate: grid weight hypotheses", body), "", f"namespace {NS}.Data", "", OPEN, ""]
    for N in LADDER:
        if GRIDFAM == "G":
            out.append(f"theorem psiW{N} : PsiWeights 48 mus{N} Wp{N} Wm{N} W2p{N} W2m{N} W3p{N} W3m{N} :=\n"
                       f"  psiWeights_of (mergeWeights_five_hWp grid{N}_ok Wp{N}_ok) (mergeWeights_five_hWm grid{N}_ok "
                       f"Wm{N}_ok)\n    w2_{N}_ok w3_{N}_ok")
        else:
            out.append(f"theorem psiW{N} : PsiWeights 48 mus{N} Wp{N} Wm{N} W2p{N} W2m{N} W3p{N} W3m{N} :=\n"
                       f"  psiWeights_of_weightChk wK_{N}_ok w2_{N}_ok w3_{N}_ok")
    for name in XI_GRIDS:
        out.append(f"theorem xiW{name} : XiWeights 48 mus{name} W1p{name} W1m{name} W2p{name} W2m{name} :=\n"
                   f"  xiWeights_of xi1_{name}_ok xi2_{name}_ok")
    out += ["", f"end {NS}.Data", ""]
    return "\n".join(out)


def pv_cert(L, grids):
    j, N = L["id"], L["N"]
    n = len(grids.pv(N)["mus"])
    cl = L["claims"]
    out = [f"-- point-value box {j}: grid {GRIDFAM}_{N} ({n} nodes per cell); lower end {L['lower']}, charge {L['charge']}, "
           f"margin over the floor {L['margin']} (units 2^-48)",
           il(f"box{j}", L["lo"] + L["hi"]), il(f"geo{j}", pv_geo(L))]
    for i in range(4):
        out += [ipl(f"cS{j}_{i}", cl[i][0]), ipl(f"cA{j}_{i}", cl[i][1]), ipl(f"cB{j}_{i}", cl[i][2])]
    for k in ("cS", "cA", "cB"):
        out.append(f"noncomputable def {k}{j} : Four (List (Int × Int)) := ⟨{', '.join(f'{k}{j}_{i}' for i in range(4))}⟩")
    out.append(f"theorem gram{j} : gramInsideL 48 geo{j} = true := by decide +kernel")
    out.append(f"theorem pv{j} : pv55ChkL 48 {TAB} box{j} geo{j} cS{j} cA{j} cB{j} Wp{N} Wm{N} W2p{N} W2m{N} W3p{N} "
               f"W3m{N} {tau_lit()} = true := by decide +kernel")
    ch = chunks(n)
    for i in range(4):
        for c, (a, k) in enumerate(ch):
            kk = f"mus{N}.length" if len(ch) == 1 else str(k)
            out.append(f"theorem n{j}_{i}_{c} : nodeRunPsiXL {EVP} 48 geo{j} {i} mus{N} auxU{N} cS{j}_{i} cA{j}_{i} "
                       f"cB{j}_{i} {a} {kk} = true := by decide +kernel")
    return out


def run_glue(j, i, N, n):
    ch = chunks(n)
    acc = f"n{j}_{i}_0"
    for c in range(1, len(ch)):
        hc = f"(by rw [mus{N}_len])" if c == len(ch) - 1 else "rfl"
        acc = f"(nodeRunPsiXL_append {acc} n{j}_{i}_{c} rfl {hc})"
    return acc


def pv_sem(L, grids):
    j, N = L["id"], L["N"]
    n = len(grids.pv(N)["mus"])
    runs = " ".join(run_glue(j, i, N, n) for i in range(4))
    return [f"theorem good{j} (H : {HYP}) : BoxFloor 48 {tau_lit()} box{j} :=\n"
            f"  pv55ChkL_sound (fun _ => regionLayers_sound 48 24) H.layerBox H.tableValid psiW{N} pv{j} gram{j}\n"
            f"    {runs}"]


def rl_cert(L):
    j, R = L["id"], L["xi"]
    out = [f"-- region box {j}: Ξ grid {R}, rate certificate NX {L['nx']}, j = {L['j']}; Ξ lower ends {L['xiLow']}, "
           f"margin over the floor {L['rl_margin']} (units 2^-48)", il(f"box{j}", L["lo"] + L["hi"])]
    for m in range(4):
        out += [il(f"geo{j}_{m}", tri_geo(L["tri"][m])), il(f"ar{j}_{m}", L["tri"][m]["a"] + L["r"][m])]
        for i in range(3):
            out += [ipl(f"cX{j}_{m}_{i}", L["c1"][m][i]), ipl(f"cY{j}_{m}_{i}", L["c2"][m][i])]
        out += [f"noncomputable def cX{j}_{m} : Tri (List (Int × Int)) := ⟨{', '.join(f'cX{j}_{m}_{i}' for i in range(3))}⟩",
                f"noncomputable def cY{j}_{m} : Tri (List (Int × Int)) := ⟨{', '.join(f'cY{j}_{m}_{i}' for i in range(3))}⟩"]
    rc = rc_name(L["nx"], L["j"])
    out += [f"noncomputable def geo{j} : Four (List Int) := ⟨{', '.join(f'geo{j}_{m}' for m in range(4))}⟩",
            f"noncomputable def ar{j} : Four (List Int) := ⟨{', '.join(f'ar{j}_{m}' for m in range(4))}⟩",
            f"noncomputable def rc{j} : Four (Tri (List Int)) := ⟨{', '.join(f'⟨{rc}, {rc}, {rc}⟩' for _ in range(4))}⟩",
            f"noncomputable def cX{j} : Four (Tri (List (Int × Int))) := ⟨{', '.join(f'cX{j}_{m}' for m in range(4))}⟩",
            f"noncomputable def cY{j} : Four (Tri (List (Int × Int))) := ⟨{', '.join(f'cY{j}_{m}' for m in range(4))}⟩",
            f"theorem rl{j} : rl55ChkL 48 (rate3Chk 48) box{j} geo{j} ar{j} rc{j} cX{j} cY{j} W1p{R} W1m{R} W2p{R} W2m{R} "
            f"lam {tau_lit()} = true := by decide +kernel"]
    for m in range(4):
        out.append(f"theorem xt{j}_{m} : xiTriChk {EVX} 48 geo{j}_{m} mus{R} cX{j}_{m} cY{j}_{m} = true := by decide +kernel")
    return out


def rl_sem(L):
    j, R = L["id"], L["xi"]
    return [f"theorem good{j} (H : {HYP}) : BoxFloor 48 {tau_lit()} box{j} :=\n"
            f"  rl55ChkL_sound (arcLayers_sound 48 24) H.region3 H.xiBox H.rate3 lam_ok xiW{R} rl{j}\n"
            f"    xt{j}_0 xt{j}_1 xt{j}_2 xt{j}_3"]


def emit_unit(U, grids, gh=None):
    k = U["unit"]
    kids = [e["unit"] for e in U["ks"] if e["kind"] == "unit"]
    npv = sum(1 for L in U["leaves"] if L["lk"] == "P")
    nrl = len(U["leaves"]) - npv
    body = (f"Cover unit U{k} of the `(5,5)` box tree (`lem:small` at `(5,5)` via `cor:five-from-four`): {npv} "
            f"point-value boxes (`lem:layer-box` `it:lb-table`), {nrl} region boxes (`lem:region3`, `it:lb-box`), "
            f"{U['counts']['empty']} EMPTY and {U['counts']['symm']} SYMM inline leaves, {len(kids)} child units. "
            f"Every check is decided by the kernel on the shipped data; `cover` walks the unit's tree. Floor "
            f"{TAU_CERT} at scale 2^48.")
    cert = ["import SausageLean.Small.P55Check", "import SausageLean.Small.P55PartsDefs", "import SausageLean.Small.IntLit",
            "import P55Tab.Grid", "import P55Rows.GridData"] + [f"import P55Rows.Cert.U{c}" for c in kids] + \
           ["", header(f"(5,5) certificate: unit U{k}, data and kernel checks", body, gh),
            "-- `decide +kernel` over a node run runs past the default heartbeat budget.",
            "set_option maxHeartbeats 0", "", f"namespace {NS}.U{k}", "", OPEN + f" {NS}.Data", ""]
    by = {L["id"]: L for L in U["leaves"]}
    for e in U["ks"]:
        if e["kind"] == "leaf":
            L = by[e["node"]]
            cert += (pv_cert(L, grids) if L["lk"] == "P" else rl_cert(L)) + [""]
        else:
            cert.append(f"noncomputable def box{e['node']} : List Int := {NS}.U{e['unit']}.root")
    ext = [f"box{e['node']}" for e in U["ks"]]
    cert += ["", il("tree", U["code"]), il("root", U["rootbox"]),
             f"noncomputable def ks : List (List Int) := [{', '.join(ext)}]",
             "theorem cover : k4CoverOkL 48 tree root ks = true := by decide +kernel", "", f"end {NS}.U{k}", ""]
    sbody = (f"The semantic glue of unit U{k}: per box, the leaf's soundness (`pv55ChkL_sound` with the evaluator's "
             f"soundness `regionLayers_sound` and the grid's `PsiWeights`, or `rl55ChkL_sound` with `arcLayers_sound`, "
             f"`lamTableChk` and the grid's `XiWeights`); then `boxFloor_of_cover` on the unit's walk. Every theorem "
             f"takes the bundled hypotheses `P55Hyps` (`lem:layer-box`, `lem:region3`, the table's validity, the "
             f"rate checker's soundness), discharged once at the root.")
    sem = ["import SausageLean.Small.P55Sound", "import SausageLean.Small.P55Node", "import SausageLean.Small.P55Xi",
           "import SausageLean.Small.P55PartsDefs", "import P55Rows.GridSem", f"import P55Rows.Cert.U{k}"] + \
          [f"import P55Rows.Sem.U{c}" for c in kids] + \
          ["", header(f"(5,5) certificate: unit U{k}, semantic glue", sbody, gh), "", f"namespace {NS}.U{k}", "",
           OPEN + f" {NS}.Data", ""]
    goods = []
    for e in U["ks"]:
        if e["kind"] == "leaf":
            L = by[e["node"]]
            sem += (pv_sem(L, grids) if L["lk"] == "P" else rl_sem(L)) + [""]
        else:
            sem += [f"theorem good{e['node']} (H : {HYP}) : BoxFloor 48 {tau_lit()} box{e['node']} :=\n"
                    f"  {NS}.U{e['unit']}.unit H", ""]
        goods.append(f"good{e['node']}")
    chain = "allFloors_nil"
    for g in reversed(goods):
        chain = f"(allFloors_cons ({g} H) {chain})"
    sem += [f"theorem unit (H : {HYP}) : BoxFloor 48 {tau_lit()} root :=\n  boxFloor_of_cover cover {chain}", "",
            f"end {NS}.U{k}", ""]
    return "\n".join(cert), "\n".join(sem)


def emit_top(top, root, gh=None):
    lo, hi = root[0][0], root[1][0]
    body = (f"The root of the `(5,5)` box tree: the uniform box `[{lo}, {hi}]^6 / 2^48` (it contains `[γ₀, π]^6`, "
            f"`γ₀ = arccos(3/4)`), walked as one `ext` leaf whose box is unit U{top}'s root, and `p55Root_of_floor`: "
            f"`P55Root 48 lo hi tau` at the floor {TAU_CERT} / 2^48, given the table's validity, `lem:region3` and the "
            f"rate checker's soundness.")
    box = ", ".join([str(lo)] * 6 + [str(hi)] * 6)
    out = [f"import P55Rows.Sem.U{top}", "", header("(5,5) certificate: the root", body, gh), "", f"namespace {NS}", "",
           OPEN, "", il("topTree", [1]), f"noncomputable def topKs : List (List Int) := [{NS}.U{top}.root]",
           f"theorem top_cover : k4CoverOkL 48 topTree [{box}] topKs = true := by decide +kernel", "",
           f"theorem p55_root (hT : TableValid gminP55 (tableFun 48 {TAB})) (hR3 : Region3)\n"
           f"    (hrate : Rate3Sound 48 (rate3Chk 48)) : P55Root 48 ({lo}) ({hi}) {tau_lit()} :=\n"
           f"  p55Root_of_floor hT hR3 hrate top_cover\n"
           f"    (fun H => allFloors_cons ({NS}.U{top}.unit H) allFloors_nil)", "", f"end {NS}", ""]
    return "\n".join(out)


def write_atomic(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".tmp", "w") as f:
        f.write(text)
    os.replace(path + ".tmp", path)


RDIR = os.path.join(ROWS, "P55Rows")
GRID_DATA = os.path.join(RDIR, "GridData.lean")


def grid_data_check(grids):
    """Review F3: the shared data select and emit use (PV grids, weights, plans, Xi grids, the lambda table, the rate
    certificates) are re-read from their SOURCES; refuse unless they regenerate rows/P55Rows/GridData.lean's
    definitions byte for byte (everything after the header docstring, which names the generator that wrote it).
    Returns GridData.lean's sha16."""
    def body(t):
        i = t.find("\n-/\n")
        if i < 0:
            raise SystemExit(f"p55gen: REFUSED: {GRID_DATA} has no header docstring")
        return t[i:]
    if not os.path.exists(GRID_DATA):
        raise SystemExit(f"p55gen: REFUSED: {GRID_DATA} is missing (emit --grid first)")
    disk = open(GRID_DATA).read()
    global LADDER
    sel_ladder, LADDER = LADDER, GRID_LADDER
    try:
        mine = emit_grid_data(grids)
    finally:
        LADDER = sel_ladder
    if body(mine) != body(disk):
        raise SystemExit(f"p55gen: REFUSED: the grid sources no longer regenerate {GRID_DATA}; the oracle and the "
                         f"kernel would read different data (review F3)")
    return sha16([GRID_DATA])


def phase_emit(args):
    grids = Grids()
    gh = None
    if (args.units or args.top) and not args.grid:
        gh = grid_data_check(grids)
    if args.grid:
        write_atomic(os.path.join(RDIR, "GridData.lean"), emit_grid_data(grids))
        for k, Ns in enumerate(GRID_GROUPS):
            write_atomic(os.path.join(RDIR, f"GridCheck{k}.lean"), emit_grid_check(grids, Ns))
        write_atomic(os.path.join(RDIR, "GridCheckXi.lean"), emit_grid_check_xi())
        write_atomic(os.path.join(RDIR, "GridSem.lean"), emit_grid_sem())
        print(f"p55gen emit: grid modules ({len(GRID_GROUPS)} + 1 check modules)")
    todo = [int(x) for x in args.units.split(",")] if args.units else []
    if todo:
        un = json.load(open(os.path.join(WORK, f"units_{args.tag}.json")))
        unit_of_node = {u["root"]: u["unit"] for u in un["units"]}
        for uk in todo:
            U = json.load(open(os.path.join(WORK, "units", f"U{uk}.json")))
            for e in U["ks"]:
                if e["kind"] == "unit":
                    e["unit"] = unit_of_node[e["node"]]
            cert, sem = emit_unit(U, grids, gh)
            write_atomic(os.path.join(RDIR, "Cert", f"U{uk}.lean"), cert)
            write_atomic(os.path.join(RDIR, "Sem", f"U{uk}.lean"), sem)
            print(f"p55gen emit: U{uk} ({len(U['leaves'])} boxes, {len(cert) / 1e6:.2f} + {len(sem) / 1e6:.2f} MB)")
    if args.top:
        un = json.load(open(os.path.join(WORK, f"units_{args.tag}.json")))
        meta = json.load(open(os.path.join(un["run"], "init.json")))
        write_atomic(os.path.join(RDIR, "Top.lean"), emit_top(un["top"], meta["root"], gh))
        print(f"p55gen emit: Top (top unit U{un['top']})")



# ---------------------------------------------------------------------------------------- probe
def phase_probe(args):
    """The TIGHTEST ends (standing rules, rule 13 in reverse): from a selected sample (work/sample_<tag>.json
    re-selected here), the PV box of least EXACT margin, the PV box of largest selected N, the RL box of least
    exact margin, and the deepest EMPTY leaf of the tree run, each through its kernel checks and its semantic glue;
    plus plants, each one change to a passing check, each first refused by the oracle, each `= false`."""
    grids = Grids()
    smp = json.load(open(os.path.join(WORK, f"sample_{args.tag}.json")))
    pv = [L for L in smp["pv"] if L.get("N")]
    rl = [L for L in smp["rl"] if L.get("xi")]
    pick = []
    for L in (min(pv, key=lambda L: L["margin"]), max(pv, key=lambda L: (L["N"], -L["margin"]))):
        if L not in pick:
            pick.append(L)
    pk_rl = [min(rl, key=lambda L: L["rl_margin"])] if rl else []
    leaves = []
    for k, L in enumerate(pick + pk_rl):
        leaves.append(dict(id=900000 + k, lo=L["lo"], hi=L["hi"], depth=0, lk=("P" if L in pick else "R"),
                           cls=L["cls"], m=L["m"]))
    select_leaves(leaves, grids, "probe")
    for L in leaves:
        if L.get("fail"):
            raise SystemExit(f"p55gen probe: box {L['id']} fails")
    nodes, meta = assemble(args.run)
    E = max((n for n in nodes if n.get("kind") == "empty"), key=lambda n: (n["depth"], n["id"]))
    eroot = E["lo"] + E["hi"]
    P0 = next(L for L in leaves if L["lk"] == "P")
    R0 = next((L for L in leaves if L["lk"] == "R"), None)
    g0 = grids.pv(P0["N"])
    geo0 = pv_geo(P0)
    cl0 = P0["claims"]
    kk = len(cl0[0][0]) // 2
    cS_pl = list(cl0[0][0])
    cS_pl[kk] = (cS_pl[kk][0] + 1, cS_pl[kk][1])
    lo_pl = list(P0["lo"] + P0["hi"])
    lo_pl[0] -= 1 << 30
    v_pl = [E["v"][0], 0, 0, 0]
    J4 = lambda c: [t for i in range(4) for t in lpp(c[i])]
    wts = [*lpp(g0["Wp"]), *lpp(g0["Wm"]), *lpp(g0["W2p"]), *lpp(g0["W2m"]), *lpp(g0["W3p"]), *lpp(g0["W3m"])]
    cS = [cl0[i][0] for i in range(4)]
    cA = [cl0[i][1] for i in range(4)]
    cB = [cl0[i][2] for i in range(4)]
    plants = [
        ("plant_pv_floor", "pv55ChkL", f"the floor one ulp above the largest passing floor (tau + margin + 1 = "
         f"{TAU_CERT + P0['margin'] + 1}): the comparison `tau + charge ≤ lower` at its boundary",
         "PVCHK " + J(*lp(P0["lo"] + P0["hi"]), *lp(geo0), *J4(cS), *J4(cA), *J4(cB), *wts, TAU_CERT + P0["margin"] + 1),
         f"pv55ChkL 48 {TAB} box{P0['id']} geo{P0['id']} cS{P0['id']} cA{P0['id']} cB{P0['id']} Wp{P0['N']} "
         f"Wm{P0['N']} W2p{P0['N']} W2m{P0['N']} W3p{P0['N']} W3m{P0['N']} ({TAU_CERT + P0['margin'] + 1})"),
        ("plant_pv_corner", "pv55ChkL", "the box's lo_01 lowered 2^30 ulps (6e-6 rad): the corner no longer dominates "
         "every tuple of the box (cornerChk)",
         "PVCHK " + J(*lp(lo_pl), *lp(geo0), *J4(cS), *J4(cA), *J4(cB), *wts, TAU_CERT),
         f"pv55ChkL 48 {TAB} boxPlant geo{P0['id']} cS{P0['id']} cA{P0['id']} cB{P0['id']} Wp{P0['N']} "
         f"Wm{P0['N']} W2p{P0['N']} W2m{P0['N']} W3p{P0['N']} W3m{P0['N']} {tau_lit()}"),
        ("plant_node", "nodeRunPsiXL", f"cell 0, node {kk}: the S claim's lower end 1 ulp above the evaluator's",
         "NRUN " + J(*lp(geo0), 0, *lp(g0["mus"]), *lpp(cS_pl), *lpp(cl0[0][1]), *lpp(cl0[0][2]), 0, len(g0["mus"])),
         f"nodeRunPsiXL {EVP} 48 geo{P0['id']} 0 mus{P0['N']} auxU{P0['N']} cSPlant cA{P0['id']}_0 cB{P0['id']}_0 0 "
         f"mus{P0['N']}.length"),
        ("plant_empty", "k4CoverOkL", "the deepest EMPTY leaf's witness with v_1 = v_2 = v_3 = 0 (the form is then v_0^2 > 0)",
         "COVER " + J(*lp([3] + v_pl), *lp(eroot), 0), "k4CoverOkL 48 etreePlant eroot []"),
        ("plant_ext", "k4CoverOkL", "a shipped box walked with its ext list emptied",
         "COVER " + J(*lp([1]), *lp(P0["lo"] + P0["hi"]), 0), f"k4CoverOkL 48 extTree box{P0['id']} []"),
    ]
    if R0 is not None:
        x = grids.xi(R0["xi"])
        geoR = [tri_geo(R0["tri"][m]) for m in range(4)]
        arR = [R0["tri"][m]["a"] + R0["r"][m] for m in range(4)]
        cert = rate_cert(R0)
        c1, c2 = R0["c1"], R0["c2"]
        rlj = lambda ar, tau: "RLCHK " + J(*lp(R0["lo"] + R0["hi"]), *[v for m in range(4) for v in lp(geoR[m])],
                                           *[v for m in range(4) for v in lp(ar[m])],
                                           *[v for m in range(4) for q in range(3) for v in lp(cert)],
                                           *[v for m in range(4) for i in range(3) for v in lpp(c1[m][i])],
                                           *[v for m in range(4) for i in range(3) for v in lpp(c2[m][i])],
                                           *lpp(x["W1p"]), *lpp(x["W1m"]), *lpp(x["W2p"]), *lpp(x["W2m"]), tau)
        mq = next(((m, q) for m in range(4) for q in range(3) if R0["r"][m][q] < 0), (0, 0))
        ar_pl = [list(a) for a in arR]
        ar_pl[mq[0]][3 + mq[1]] += 1
        rj = R0["id"]
        plants += [
            ("plant_rl_floor", "rl55ChkL", f"the floor one ulp above the largest passing floor ({TAU_CERT + R0['rl_margin'] + 1})",
             rlj(arR, TAU_CERT + R0["rl_margin"] + 1),
             f"rl55ChkL 48 (rate3Chk 48) box{rj} geo{rj} ar{rj} rc{rj} cX{rj} cY{rj} W1p{R0['xi']} W1m{R0['xi']} "
             f"W2p{R0['xi']} W2m{R0['xi']} lam ({TAU_CERT + R0['rl_margin'] + 1})"),
            ("plant_rl_rate", "rl55ChkL", f"triple {mq[0]}, pair {mq[1]}: the rate claim 1 ulp above rate3Chk's largest "
             f"accepted claim", rlj(ar_pl, TAU_CERT),
             f"rl55ChkL 48 (rate3Chk 48) box{rj} geo{rj} arPlant rc{rj} cX{rj} cY{rj} W1p{R0['xi']} W1m{R0['xi']} "
             f"W2p{R0['xi']} W2m{R0['xi']} lam {tau_lit()}"),
        ]
    goods = ["COVER " + J(*lp([3] + list(E["v"])), *lp(eroot), 0)]
    res = run_oracle([p[3] for p in plants] + goods, "probe_plants")
    for p, r in zip(plants, res):
        if r != "0":
            raise SystemExit(f"p55gen probe: plant {p[0]} NOT refused by the oracle ({r})")
    if res[len(plants)] != "1":
        raise SystemExit("p55gen probe: the deepest EMPTY leaf's cover is refused")
    jobs = []
    for L in leaves:
        jobs += pv_checks(L, grids) if L["lk"] == "P" else rl_checks(L, grids)
    res = run_oracle(jobs, "probe_verify")
    if any(r != "1" for r in res):
        raise SystemExit("p55gen probe: a passing check is false in the oracle")
    body = (f"The tightest-end probe of the `(5,5)` generator (research, not a module): the point-value box of least "
            f"exact margin, the point-value box of largest selected grid, the region box of least exact margin (from "
            f"the sample `{args.tag}`), each with its kernel checks AND its semantic glue; the deepest EMPTY leaf of "
            f"the tree run walked as a one-leaf cover; plants, each one change to a passing check, each `= false`.")
    out = ["import SausageLean.Small.P55Sound", "import SausageLean.Small.P55Node", "import SausageLean.Small.P55Xi",
           "import SausageLean.Small.P55PartsDefs", "import SausageLean.Small.IntLit", "import P55Tab.Grid",
           "import P55Rows.GridSem", "", header("(5,5) certificate: the tightest-end probe", body),
           "set_option maxHeartbeats 0", "", f"namespace {NS}.Probe", "", OPEN + f" {NS}.Data", ""]
    for L in leaves:
        if L["lk"] == "P":
            out += pv_cert(L, grids) + pv_sem(L, grids) + [""]
        else:
            out += rl_cert(L) + rl_sem(L) + [""]
    out += [f"-- the deepest EMPTY leaf (node {E['id']}, depth {E['depth']})", il("etree", [3] + list(E["v"])),
            il("eroot", eroot), "theorem ecover : k4CoverOkL 48 etree eroot [] = true := by decide +kernel", "",
            ipl("cSPlant", cS_pl), il("boxPlant", lo_pl), il("etreePlant", [3] + v_pl), il("extTree", [1])]
    if R0 is not None:
        out += [il(f"arPlant_{m}", ar_pl[m]) for m in range(4)]
        out.append(f"noncomputable def arPlant : Four (List Int) := ⟨{', '.join(f'arPlant_{m}' for m in range(4))}⟩")
    for name, chk, what, job, stmt in plants:
        out += [f"-- PLANT {name} ({chk}): {what}", f"theorem {name} : {stmt} = false := by decide +kernel"]
    out += [""] + [f"#print axioms {NS}.Probe.good{L['id']}" for L in leaves] + ["", f"end {NS}.Probe", ""]
    pdir = os.path.join(HERE, "probe")
    write_atomic(os.path.join(pdir, f"P55Probe_{args.tag}.lean"), "\n".join(out))
    summ = dict(code_hash=code_hash(), input_hash=input_hash(), tau=TAU_CERT,
                leaves=[{k: L.get(k) for k in ("id", "lk", "cls", "m", "N", "tried", "curve", "lower", "charge",
                                               "margin", "xi", "nx", "j", "rl_margin", "xiLow", "lo", "hi")}
                        for L in leaves],
                empty=dict(node=E["id"], depth=E["depth"]), plants=[(p[0], p[1], p[2]) for p in plants])
    write_atomic(os.path.join(pdir, f"P55Probe_{args.tag}.json"), json.dumps(summ, indent=1))
    print(json.dumps(summ, indent=1)[:4000])


# ---------------------------------------------------------------------------------------- sample (measurement)
def phase_sample(args):
    """Select a SAMPLE of a tree run's leaves (the tightest by float margin per kind and a seeded random draw) and
    record per leaf its exact selection (N, margin, the lower-end curve over the grids tried) -> work/sample_<tag>.json.
    A measurement of the exact bracket on real leaves; nothing is emitted."""
    import random
    grids = Grids()
    lv = read_tree_leaves(args.run)
    rng = random.Random(args.seed)
    pv = [L for L in lv if L["kind"] == "P"]
    rl = [L for L in lv if L["kind"] == "R"]
    pick_pv = sorted(pv, key=lambda L: L["m"])[:args.tight] + rng.sample(pv, min(len(pv), args.rand))
    pick_rl = sorted(rl, key=lambda L: L["m"])[:args.tight] + rng.sample(rl, min(len(rl), args.rand // 4))
    seen = set()
    pick_pv = [L for L in pick_pv if not (tuple(L["lo"] + L["hi"]) in seen or seen.add(tuple(L["lo"] + L["hi"])))]
    pick_rl = [L for L in pick_rl if not (tuple(L["lo"] + L["hi"]) in seen or seen.add(tuple(L["lo"] + L["hi"])))]
    print(f"p55gen sample: {len(lv)} leaves in {args.run} ({len(pv)} PV, {len(rl)} RL); selecting {len(pick_pv)} PV, "
          f"{len(pick_rl)} RL; tau = {TAU_CERT}", flush=True)
    tag = f"smp_{args.tag}"
    refused = make_pv_corners(pick_pv, tag + "_pv")
    for i in refused:
        pick_pv[i]["fail"] = "corner"
    live = [L for L in pick_pv if not L.get("fail")]
    pv_charge(live, tag)
    select_pv(live, grids, tag, first=args.first or None)
    if pick_rl:
        refused_t = make_tri_corners(pick_rl, tag + "_rl")
        select_rl(pick_rl, grids, tag)
    out = dict(generator="p55gen.py", code_hash=code_hash(), input_hash=input_hash(), run=args.run, tau=TAU_CERT,
               tree_tau=float(os.environ.get("P55T_TAU", "0.02")),
               pv=[{k: L.get(k) for k in ("lo", "hi", "cls", "m", "item", "blend", "charge", "N", "lower", "margin",
                                          "tried", "curve", "fail")} for L in pick_pv],
               rl=[{k: L.get(k) for k in ("lo", "hi", "cls", "m", "item", "xi", "nx", "j", "rl_margin", "xiLow", "u",
                                          "fail")} for L in pick_rl], corner_refused=len(refused))
    path = os.path.join(WORK, f"sample_{args.tag}.json")
    with open(path + ".tmp", "w") as f:
        json.dump(out, f)
    os.replace(path + ".tmp", path)
    Ns = [L["N"] for L in pick_pv if L.get("N")]
    print(f"p55gen sample: PV N {sorted(Ns)}; failed {sum(1 for L in pick_pv if L.get('fail'))}; RL "
          f"{[(L.get('xi'), L.get('nx'), L.get('j')) for L in pick_rl]} failed {sum(1 for L in pick_rl if L.get('fail'))}"
          f" -> {path}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["grids", "sample", "units", "select", "emit", "probe"])
    ap.add_argument("--budget", type=float, default=2400.0)
    ap.add_argument("--units", default="")
    ap.add_argument("--grid", action="store_true")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--top", action="store_true")
    ap.add_argument("--run", default="")
    ap.add_argument("--tag", default="t")
    ap.add_argument("--seed", type=int, default=20261013)
    ap.add_argument("--tight", type=int, default=4)
    ap.add_argument("--rand", type=int, default=12)
    ap.add_argument("--first", type=int, default=0)
    a = ap.parse_args()
    print(f"# p55gen_v2.py {a.mode}  code-hash {code_hash()}  input-hash {input_hash()}  {settings()}", flush=True)
    {"grids": phase_grids, "sample": phase_sample, "units": phase_units, "select": phase_select,
     "emit": phase_emit, "probe": phase_probe}[a.mode](a)


if __name__ == "__main__":
    main()
