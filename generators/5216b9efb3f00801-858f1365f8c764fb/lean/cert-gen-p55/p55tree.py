#!/usr/bin/env python3
r"""p55tree.py -- lane p55gen (P8 of lean/plans/small55.md): the (5,5) box tree on DYADIC boxes.

STATUS: LIVE -- part of the (5,5) certificate generator (lane p55gen, 2026-10-13). Registry shard
chain/registry.d/p55-tree-generator--p55gen.md.

The tree is small55b's (chain/small55b_REPORT.md sec 3): its float evaluator `Tree.evaluate` (the leaf rules
REGION / PV, the split rule, SYMM, EMPTY, the corner raise), pinned byte-identical at commit 5a70fa077 in
engine/ (content hash ENGINE_HASH, the hash of every c401 shard record and of p55plan's completed count), run
on DYADIC boxes: root [floor(gamma0 2^48), ceil(pi 2^48)]^6, a split at the coordinate the evaluator chooses and
at the integer midpoint (lo + hi) // 2. The rate table it charges is the CERTIFIED table of lane p55tab
(cert-gen-p55/table/out/P55Tab/Grid.lean, `tab`), written in the engine's text format, so the tree's PV
decisions charge what the certificate will charge. Nothing here is a bound: the float tree proposes boxes,
the exact oracle (p55oracle.lean) decides every shipped check.

MODES (from anywhere; python3 -u)
  init   RUN                BFS from the root to >= FRONTIER open nodes; the open nodes become work items
  work   RUN WID            one worker: claims items by atomic rename, DFS with a NODE quantum per item (rule 5),
                            re-queues the unexpanded stack as new items, writes done/<item>.json
  pool   RUN                counts over every done item, refusing mixed hashes; with --check, that every
                            spilled item is done (the tree is complete)

A done item is the prefix-order (left child first) record of its subtree: ["S", q, mid] split, ["P", cls, m]
PV leaf, ["R", cls, m] region leaf, ["E", v0, v1, v2, v3] EMPTY with its witness (scale 2^40), ["E?", q, mid] a box the
evaluator calls EMPTY but with no witness, evaluated as a box to discharge and split by the evaluator's rule (a
witness-less box that becomes a leaf is recorded as that leaf), ["Y"] SYMM, ["X"] stuck,
["O", item] a subtree spilled to another item. m is the evaluator's float margin over TAU at the cheap node
count (a float probe value, used to order and sample, never as a bound).
"""
import glob
import hashlib
import importlib.util
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
MATH = os.path.dirname(LEAN)
ENG = os.path.join(HERE, "engine")
ENGINE_HASH = "86f3287185b675f4"
P = 48
T = 1 << P
V_SCALE = 1 << 40
QUANTUM = int(os.environ.get("P55T_QUANTUM", "4000"))
WORKER_NODES = int(os.environ.get("P55T_WORKER_NODES", "400000"))
FRONTIER = int(os.environ.get("P55T_FRONTIER", "256"))
TAB_GRID = os.path.join(HERE, "table", "out", "P55Tab", "Grid.lean")
TABLE_TXT = os.path.join(HERE, "work", "tab_cert_deg.txt")

# The engine's environment (small55b's c401 run, chain/p55plan_count_dfs_c401_complete.txt HELD line), except the
# table (the certified one) and TAU (P55T_TAU, default the c401 run's 0.02).
ENV = {"SMALL55B_NDIR": "100000", "SMALL55B_DPV48": "0.0168", "SMALL55B_DPV128": "0.006",
       "SMALL55B_DXI32": "0.014", "SMALL55B_DXI96": "0.003", "SMALL55B_SYM": "full", "SMALL55B_NX": "40",
       "SMALL55B_SUB3": "1", "SMALL55B_TABLE_GMIN": "41.4096", "SMALL55B_ENCL": "0"}


def sha16(paths):
    h = hashlib.sha256()
    for p in paths:
        with open(p, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


ENGINE_FILES = [os.path.join(ENG, f) for f in ("small55b_count.py", "small55b_table.py", "small55_wall_v2.py",
                                               "smallpave_onesided.py")]
KC_DIR = os.path.join(LEAN, "research", "leank4")


def tree_hash():
    """This file, the pinned engine, leank4's count engine (empty witnesses) and the table it charges (rule 15)."""
    return sha16([os.path.abspath(__file__)] + ENGINE_FILES + [os.path.join(KC_DIR, "k4_count.py"), TAB_GRID])


def read_tab():
    import re
    s = open(TAB_GRID).read()
    m = re.search(r'int_list_def tab := "([^"]*)"', s)
    v = [int(x) for x in m.group(1).split()]
    return [(v[i], v[i + 1], v[i + 2]) for i in range(0, len(v), 3)]


def write_table_txt():
    """The certified table in the engine's text format: '[lo_deg, hi_deg] : value' (value in M/rad)."""
    os.makedirs(os.path.dirname(TABLE_TXT), exist_ok=True)
    lines = [f"# certified (5,5) rate table of lane p55tab ({os.path.relpath(TAB_GRID, MATH)}), cells in degrees "
             f"(dyadic radians / 2^48), values / 2^48; written by p55tree.py for small55b's float evaluator"]
    for l, h, v in read_tab():
        lines.append(f"  [{math.degrees(l / T)!r}, {math.degrees(h / T)!r}] : {v / T!r}")
    tmp = f"{TABLE_TXT}.{os.getpid()}.tmp"
    with open(tmp, "w") as f:
        f.write("\n".join(lines) + "\n")
    os.replace(tmp, TABLE_TXT)


def load_engine(tau):
    if sha16(ENGINE_FILES) != ENGINE_HASH:
        raise SystemExit(f"p55tree: engine hash {sha16(ENGINE_FILES)} != {ENGINE_HASH}")
    write_table_txt()
    os.environ.update(ENV)
    os.environ["SMALL55B_TABLE"] = TABLE_TXT
    os.environ["SMALL55B_TAU"] = repr(tau)
    spec = importlib.util.spec_from_file_location("sc", os.path.join(ENG, "small55b_count.py"))
    sc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sc)
    import io
    import contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        sc.header("count", "PsiB")              # loads the table, runs the engine's orientation/coverage gates
    return sc, buf.getvalue()


def root_box():
    import mpmath
    mpmath.mp.prec = 200
    g0 = mpmath.acos(mpmath.mpf(3) / 4) * T
    lo = int(mpmath.floor(g0))
    hi = int(mpmath.ceil(mpmath.pi * T))
    assert lo < g0 and hi > mpmath.pi * T
    return [lo] * 6, [hi] * 6


class Walker:
    def __init__(self, tau):
        import numpy as np
        self.np = np
        self.sc, self.held = load_engine(tau)
        self.T = self.sc.Tree("PsiB")
        sys.path.insert(0, KC_DIR)
        import k4_count as KC
        self.KC = KC

    def witness(self, lo, hi):
        np = self.np
        clo, chi = np.cos(np.array(hi) / T), np.cos(np.array(lo) / T)
        v = self.KC.empty_witness(clo, chi)
        if v is None:
            return None
        v = v / np.max(np.abs(v))
        return [int(round(x * V_SCALE)) for x in v]

    def evaluate_nonempty(self, lo, hi):
        """The evaluator's evaluate with its emptiness test switched off (it reads `so.lam_max_box` at call time)."""
        np = self.np
        so = self.sc.so
        orig = so.lam_max_box
        so.lam_max_box = lambda *a, **k: 1.0
        try:
            return self.T.evaluate(np.array(lo) / T, np.array(hi) / T)
        finally:
            so.lam_max_box = orig

    def widest(self, lo, hi):
        w = [hi[q] - lo[q] for q in range(6)]
        return max(range(6), key=lambda q: w[q])

    def node(self, lo, hi):
        """(record, children): children [(lo, hi), (lo, hi)] (left first) for a split, else None."""
        np = self.np
        kind, info = self.T.evaluate(np.array(lo) / T, np.array(hi) / T)
        if kind == "split":
            (l1, h1), (l2, h2) = info
            q = next(j for j in range(6) if h1[j] != hi[j] / T)
            return self.split(lo, hi, q, ["S"])
        if kind == "empty":
            if self.sc.symmetry_empty(np.array(lo) / T, np.array(hi) / T):
                return ["Y"], None
            v = self.witness(lo, hi)
            if v is not None:
                return ["E"] + v, None
            # The evaluator's float emptiness test (max over the box of lambda_min(Gram) < -1e-12) has no witness
            # here. Such boxes touch the PSD boundary (lambda_min ~ -1e-9: singular Grams, which ARE 4-codes of
            # S^4), so they are evaluated as boxes to discharge, by the evaluator's own leaf and split rules.
            kind, info = self.evaluate_nonempty(lo, hi)
            if kind == "split":
                (l1, h1), (l2, h2) = info
                q = next(j for j in range(6) if h1[j] != hi[j] / T)
                return self.split(lo, hi, q, ["E?"])
            if kind == "leaf":
                cls, m = info
                return [("R" if cls.startswith("R") else "P"), cls, float(m)], None
            return ["X"], None
        if kind == "leaf":
            cls, m = info
            return [("R" if cls.startswith("R") else "P"), cls, float(m)], None
        return ["X"], None

    def split(self, lo, hi, q, tag):
        mid = (lo[q] + hi[q]) // 2
        h1 = list(hi); h1[q] = mid
        l2 = list(lo); l2[q] = mid
        return tag + [q, mid], [(list(lo), h1), (l2, list(hi))]


def put_item(run, iid, lo, hi, parent):
    tmp = os.path.join(run, "queue", "." + iid + ".tmp")
    with open(tmp, "w") as f:
        json.dump(dict(id=iid, lo=lo, hi=hi, parent=parent), f)
    os.rename(tmp, os.path.join(run, "queue", iid + ".json"))


def mode_init(run, tau):
    for d in ("queue", "claimed", "done", "logs"):
        os.makedirs(os.path.join(run, d), exist_ok=True)
    if os.listdir(os.path.join(run, "queue")) or os.listdir(os.path.join(run, "done")):
        raise SystemExit("p55tree init: RUN is not empty")
    W = Walker(tau)
    lo0, hi0 = root_box()
    level = [(lo0, hi0, "r")]
    rec, n = [], 0
    above = []                         # (path, record) of every node evaluated above the frontier
    while level and len(level) < FRONTIER:
        nxt = []
        for lo, hi, path in level:
            r, kids = W.node(lo, hi)
            above.append((path, r))
            n += 1
            if kids:
                nxt.append((kids[0][0], kids[0][1], path + "0"))
                nxt.append((kids[1][0], kids[1][1], path + "1"))
        level = nxt
    for lo, hi, path in level:
        put_item(run, "I" + path, lo, hi, None)
    meta = dict(tree_hash=tree_hash(), engine_hash=ENGINE_HASH, tau=tau, root=[lo0, hi0], frontier=FRONTIER,
                above=above, open=["I" + p for _, _, p in level], held=W.held.strip().splitlines())
    with open(os.path.join(run, "init.json"), "w") as f:
        json.dump(meta, f)
    print(f"p55tree init: {n} nodes above the frontier, {len(level)} open items, tree hash {meta['tree_hash']}")


def claim(run, wid):
    names = sorted(glob.glob(os.path.join(run, "queue", "*.json")))
    if os.environ.get("P55T_ORDER") == "shuffle":          # a seeded sample of the queue (spill items first)
        import random
        rng = random.Random(int(os.environ.get("P55T_SEED", "20261013")) + wid)
        sp = [p for p in names if "w" in os.path.basename(p)]
        rest = [p for p in names if p not in set(sp)]
        rng.shuffle(rest)
        names = sp + rest
    for p in names:
        dst = os.path.join(run, "claimed", os.path.basename(p))
        try:
            os.rename(p, dst)
        except FileNotFoundError:
            continue
        with open(dst) as f:
            return json.load(f), dst
    return None, None


def mode_work(run, wid, tau):
    import time
    W = Walker(tau)
    log = open(os.path.join(run, "logs", f"w{wid}.log"), "a")
    spent = 0
    nsub = 0
    while spent < WORKER_NODES:
        item, path = claim(run, wid)
        if item is None:
            break
        t0 = time.process_time()
        rec, stack, n = [], [(item["lo"], item["hi"])], 0
        while stack and n < QUANTUM:
            lo, hi = stack.pop()
            r, kids = W.node(lo, hi)
            rec.append(r)
            n += 1
            if kids:
                stack.append(kids[1])
                stack.append(kids[0])
        while stack:
            lo, hi = stack.pop()
            iid = f"{item['id']}.{nsub}w{wid}"
            nsub += 1
            put_item(run, iid, lo, hi, item["id"])
            rec.append(["O", iid])
        out = dict(id=item["id"], lo=item["lo"], hi=item["hi"], parent=item.get("parent"), tree_hash=tree_hash(),
                   tau=tau, nodes=n, rec=rec)
        tmp = os.path.join(run, "done", "." + item["id"] + ".tmp")
        with open(tmp, "w") as f:
            json.dump(out, f)
        os.rename(tmp, os.path.join(run, "done", item["id"] + ".json"))
        spent += n
        dt = time.process_time() - t0
        log.write(f"{item['id']} nodes {n} cpu {dt:.1f} s ({dt / max(n, 1):.3f} s/node)\n")
        log.flush()
    why = "queue drained" if spent < WORKER_NODES else f"node budget {WORKER_NODES} reached"
    log.write(f"# TERMINAL RECORD: worker {wid} {why}, {spent} nodes\n")
    log.close()


def mode_pool(run, check):
    meta = json.load(open(os.path.join(run, "init.json")))
    cnt = dict(nodes=0, split=0, symm=0, empty=0, empty_nowit=0, stuck=0, open=0)
    cls = {}
    hashes = {meta["tree_hash"]}
    spilled, done = set(), set()
    for path, r in meta["above"]:
        cnt["nodes"] += 1
        tally(r, cnt, cls)
    for f in glob.glob(os.path.join(run, "done", "*.json")):
        d = json.load(open(f))
        hashes.add(d["tree_hash"])
        done.add(d["id"])
        for r in d["rec"]:
            if r[0] == "O":
                spilled.add(r[1])
                cnt["open"] += 1
                continue
            cnt["nodes"] += 1
            tally(r, cnt, cls)
    if len(hashes) != 1:
        raise SystemExit(f"p55tree pool: REFUSED, mixed tree hashes {sorted(hashes)}")
    missing = (spilled | set(meta["open"])) - done
    print(f"p55tree pool {run}: tree hash {hashes.pop()}, tau {meta['tau']}: {cnt} classes {cls}; "
          f"items done {len(done)}, missing {len(missing)}")
    if check and missing:
        raise SystemExit(f"p55tree pool: INCOMPLETE, {len(missing)} items not done")


def tally(r, cnt, cls):
    k = r[0]
    if k in ("S", "E?"):
        cnt["split"] += 1
        if k == "E?":
            cnt["empty_nowit"] += 1
    elif k == "Y":
        cnt["symm"] += 1
    elif k == "E":
        cnt["empty"] += 1
    elif k == "X":
        cnt["stuck"] += 1
    else:
        cls[r[1]] = cls.get(r[1], 0) + 1


if __name__ == "__main__":
    a = sys.argv[1:]
    tau = float(os.environ.get("P55T_TAU", "0.02"))
    if a[:1] == ["init"]:
        mode_init(a[1], tau)
    elif a[:1] == ["work"]:
        mode_work(a[1], int(a[2]), tau)
    elif a[:1] == ["pool"]:
        mode_pool(a[1], "--check" in a)
    else:
        raise SystemExit(__doc__)
