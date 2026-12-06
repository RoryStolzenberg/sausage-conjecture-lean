#!/usr/bin/env python3
r"""s1112py_s12.py -- lane s1112py: independent interval-arithmetic check of Supplement item S.12.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

STATEMENT (paper Section 9.6 ssec:four-point, item S.12; cor:five-from-four; lem:layer-box; lem:region3):
d = 5; the box [a_0, b_0]^6 (a_0 = 203431605571274 * 2^-48, b_0 = 884279719003556 * 2^-48) of the six angles of
a 4-tuple of S^4 is covered by the published tree's leaves: SYMM, EMPTY (as for S.11), or
  (a) POINT-VALUE ('P'): a 4-tuple F (x_i/|x_i|, shipped dyadic x_i) with distinct points, linearly
      independent triples, Gram entries <= 3/4 + 2^-22, <f_i,f_j> >= cos gamma^lo_ij, shipped a_ij <=
      angle(f_i,f_j), and   N_lower(F) - sum_{i<j} int_{a_ij}^{gamma^hi_ij} max(0, -c) - 2^-48 >= 0,
      c the 22-step function of the published table (its hypothesis, lem:layer-box (a), is a SEPARATE check);
  (b) REGION ('R'): lem:region3 with Xi lower bounds (not evaluated by this program's 'pv' mode).
N(F) = Mfun(F,2) + M_2(F)/3 - P_3(F)/3 (thm:subcode-B (b)) is evaluated as
    sum_i int s(th) [ (4/3) Phi_psi a_{i,>=1} - (1/3)(Phi_psi + Phi_psi+) a_{i,>=2} + (1/3) Phi_psi+ a_{i,>=3} ] dth
(see s1112py_core.py for the reduction and the bracket).

MODES: walk (coverage, SYMM, EMPTY; writes the P and R leaf lists), pv (a shard of P leaves).
"""
import argparse
import glob
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1112py_core as C  # noqa: E402
import s1112py_weights as WGT  # noqa: E402
import s1112py_wk as WK  # noqa: E402
from s1112py_core import arb, PI, dy  # noqa: E402

SRC = [os.path.join(HERE, f) for f in ("s1112py_s12.py", "s1112py_core.py", "s1112py_weights.py", "s1112py_wk.py")]
A0, B0 = 203431605571274, 884279719003556
ROOT = [A0] * 6 + [B0] * 6
PIN = "33ead0dd9"
FLOOR = arb(2) ** -48
D = 5
LEVELS = (256, 1024, 4096)
GRAM_MAX = arb(3) / 4 + arb(2) ** -22
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
HELD = ("d=5; prec=%d bits; theta grid theta_s=3/10 uniform to pi/2, levels %s of a 4096-cell master grid; "
        "floor 2^-48; kernel 1 N from the certified psi sign pattern, kernels 2-3 N from the psi+/psi- split; "
        "first cell [0, theta_s] N from the psi- weight; c table read from table/out/P55Tab/C<n>.lean at the pin"
        % (C.PREC, LEVELS))


def shash():
    return C.src_hash(SRC)


# ------------------------------------------------------------------ walk (same tree code as k4)

def symm_ok(lo, hi):
    l, m = lo[0], lo[1]
    return any(l > hi[q] for q in (1, 2, 3, 4, 5)) or any(m > hi[q] for q in (2, 3, 4))


def empty_ok(lo, hi, v):
    s = arb(sum(x * x for x in v))
    for q, (i, j) in enumerate(PAIRS):
        w = v[i] * v[j]
        a, b = dy(lo[q]), dy(hi[q])
        top = a.cos()
        if b >= PI:
            bot = arb(-1)
        elif b < PI:
            bot = b.cos()
        else:
            bot = arb(-1).union(b.cos())
        s += 2 * (w * top if w > 0 else w * bot)
    return s < 0


class GitSource:
    """Read files of the certs repository at the pin by streaming (`git cat-file --batch`): nothing is
    unpacked to disk."""

    def __init__(self, repo, pin=PIN):
        import subprocess
        self.pin = pin
        self.p = subprocess.Popen(["git", "-C", repo, "cat-file", "--batch"], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE)

    def get(self, path):
        self.p.stdin.write(("%s:%s\n" % (self.pin, path)).encode())
        self.p.stdin.flush()
        head = self.p.stdout.readline().decode().split()
        if len(head) < 3 or head[1] != "blob":
            raise SystemExit("missing at pin: %s" % path)
        n = int(head[2])
        data = self.p.stdout.read(n)
        self.p.stdout.read(1)
        return data

    def list(self, tree):
        import subprocess
        out = subprocess.run(["git", "-C", self.p.args[2], "ls-tree", "--name-only", "%s:%s" % (self.pin, tree)],
                             capture_output=True, check=True).stdout.decode().split()
        return out


UNITS = "lean/cert-gen-p55/work/units"
TABLE = "lean/cert-gen-p55/table/out/P55Tab"


def walk(src, root_unit, drop_leaf=None):
    """Walk from ROOT; units are read lazily from the pin (U<k>.json holds unit k, checked)."""
    names = set(src.list(UNITS))
    nunits = len(names)

    def load(k):
        u = json.loads(src.get("%s/U%d.json" % (UNITS, k)))
        if u["unit"] != k:
            raise SystemExit("WALK FAIL: U%d.json holds unit %s" % (k, u["unit"]))
        return u
    tops = [root_unit] if list(load(root_unit)["rootbox"]) == ROOT else []
    if len(tops) != 1:
        raise SystemExit("WALK FAIL: unit %d does not have the root box" % root_unit)
    counts = dict(split=0, symm=0, empty=0, P=0, R=0, units=0)
    out = dict(P=[], R=[])
    visited = set()
    seen = [0]

    def walk_unit(k, box):
        if k in visited:
            raise SystemExit("WALK FAIL: unit %d twice" % k)
        visited.add(k)
        counts["units"] += 1
        u = load(k)
        if list(u["rootbox"]) != list(box):
            raise SystemExit("WALK FAIL: unit %d root mismatch" % k)
        code, ks, child = u["code"], list(u["ks"]), list(u["child_units"])
        recs = {str(L["id"]): L for L in u["leaves"]}
        pos, kpos, cpos = [0], [0], [0]

        def rec(lo, hi):
            tag = code[pos[0]]
            pos[0] += 1
            if tag == 0:
                q, mid = code[pos[0]], code[pos[0] + 1]
                pos[0] += 2
                if not (0 <= q < 6 and lo[q] < mid < hi[q]):
                    raise SystemExit("WALK FAIL: bad split in unit %d" % k)
                counts["split"] += 1
                h2 = list(hi)
                h2[q] = mid
                rec(lo, h2)
                l2 = list(lo)
                l2[q] = mid
                rec(l2, hi)
            elif tag == 1:
                e = ks[kpos[0]]
                kpos[0] += 1
                if list(e["box"]) != lo + hi:
                    raise SystemExit("WALK FAIL: ext box mismatch in unit %d" % k)
                if e["kind"] == "leaf":
                    L = recs.pop(str(e["node"]))
                    if list(L["lo"]) != lo or list(L["hi"]) != hi:
                        raise SystemExit("WALK FAIL: leaf box mismatch")
                    idx = seen[0]
                    seen[0] += 1
                    if drop_leaf is not None and idx == drop_leaf:
                        raise SystemExit("WALK FAIL: box %s has no leaf (coverage plant)" % (lo + hi))
                    lk = L["lk"]
                    if lk not in ("P", "R"):
                        raise SystemExit("WALK FAIL: leaf kind %s" % lk)
                    counts[lk] += 1
                    keep = dict(unit=k, id=L["id"], lo=lo, hi=hi)
                    if lk == "P":
                        keep.update(X=L["X"], a=L["a"], lean_lower=L.get("lower"), lean_charge=L.get("charge"),
                                    lean_margin=L.get("margin"))
                    else:
                        keep.update(rec={kk: L[kk] for kk in ("tri", "u", "xi", "nx", "j", "r", "xiLow", "rl_margin",
                                                              "as_pv", "cls") if kk in L})
                    out[lk].append(keep)
                elif e["kind"] == "unit":
                    ck = child[cpos[0]]
                    cpos[0] += 1
                    walk_unit(ck, lo + hi)
                else:
                    raise SystemExit("WALK FAIL: ext kind")
            elif tag == 2:
                if not symm_ok(lo, hi):
                    raise SystemExit("WALK FAIL: SYMM refused in unit %d" % k)
                counts["symm"] += 1
            elif tag == 3:
                v = code[pos[0]:pos[0] + 4]
                pos[0] += 4
                if not empty_ok(lo, hi, v):
                    raise SystemExit("WALK FAIL: EMPTY refused in unit %d" % k)
                counts["empty"] += 1
            else:
                raise SystemExit("WALK FAIL: tag %s" % tag)

        rec(list(box[:6]), list(box[6:]))
        if pos[0] != len(code) or kpos[0] != len(ks) or cpos[0] != len(child) or recs:
            raise SystemExit("WALK FAIL: unit %d not consumed exactly" % k)

    walk_unit(tops[0], ROOT)
    if len(visited) != nunits:
        raise SystemExit("WALK FAIL: %d units unreached" % (nunits - len(visited)))
    return out, counts


def read_table(src):
    """The 22 steps (lo, hi, c) at scale 2^48 from C<n>.lean at the pin; contiguity is checked."""
    import re
    steps = []
    pat = re.compile(r"cellG 48 \((-?\d+)\) \((-?\d+)\)\) grid \((-?\d+)\)")
    names = set(src.list(TABLE))
    n = 0
    while "C%d.lean" % n in names:
        if True:
            found = set(pat.findall(src.get("%s/C%d.lean" % (TABLE, n)).decode()))
        if len(found) != 1:
            raise SystemExit("table step %d: %d distinct headers" % (n, len(found)))
        lo, hi, c = (int(x) for x in found.pop())
        steps.append((lo, hi, c))
        n += 1
    for (l1, h1, _), (l2, h2, _) in zip(steps, steps[1:]):
        if h1 != l2:
            raise SystemExit("table not contiguous")
    return steps


def step_charge(steps, a, h):
    """Upper end of int_a^h max(0, -c) for dyadic ints a <= h (scale 2^48), clamped to the table range."""
    lo0, hiN = steps[0][0], steps[-1][1]
    a = max(a, lo0)
    if h > hiN:
        raise SystemExit("upper limit beyond the table")
    tot = 0
    for (l, u, c) in steps:
        x0, x1 = max(a, l), min(h, u)
        if x1 > x0 and c < 0:
            tot += (x1 - x0) * (-c)
    return arb(tot) * arb(2) ** -96


# ------------------------------------------------------------------ point-value leaves

def pv_corner(L):
    G, dots = C.gram_of_rows(L["X"])
    for q, (i, j) in enumerate(PAIRS):
        g = G[i][j]
        if not g < 1:
            return None, "not distinct"
        if not g <= GRAM_MAX:
            return None, "Gram entry above 3/4 + 2^-22 at pair %d" % q
        if not g >= dy(L["lo"][q]).cos():
            return None, "cornerChk refused at pair %d" % q
        aq = dy(L["a"][q])
        if not (aq >= 0 and aq <= PI and aq.cos() >= g):
            return None, "angle lower bound refused at pair %d" % q
    for T in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)):
        a, b, c = T
        det = (1 - G[a][b] ** 2 - G[a][c] ** 2 - G[b][c] ** 2 + 2 * G[a][b] * G[a][c] * G[b][c])
        if not det > 0:
            return None, "triple %s not certified independent" % (T,)
    return G, None


class PV:
    def __init__(self, psi_path, wk_path, steps):
        self.wmeta, self.wpsi = WGT.load(psi_path)
        self.kmeta, self.wk = WK.load(wk_path)
        self.steps = steps
        NMAX = self.wmeta["NMAX"]
        assert self.kmeta["NMAX"] == NMAX
        self.nodes = C.grid_nodes(NMAX)
        Wpsi, Npsi = self.wpsi[D]
        f_hi, Whi = self.wk[D]["pp_hi"]
        f_lo, Wlo = self.wk[D]["pp_lo"]
        f_pm, Wpm = self.wk[D]["pm"]
        Wpp = [x + y for x, y in zip(Whi, Wlo)]
        fpp = f_hi + f_lo
        third = arb(1) / 3
        # per cell: (W, N) for kernels 1..3
        K1 = ([4 * third * w for w in Wpsi], [4 * third * n for n in Npsi])
        K2 = ([third * m - 2 * third * p for p, m in zip(Wpp, Wpm)], [2 * third * p for p in Wpp])
        K3 = ([third * p for p in Wpp], [arb(0)] * NMAX)
        first = [(4 * third * (fpp - f_pm), 4 * third * f_pm), (third * f_pm - 2 * third * fpp, 2 * third * fpp),
                 (third * fpp, arb(0))]
        self.level = {}
        for N in LEVELS:
            s = NMAX // N
            ks = []
            for m, (W, Nn) in enumerate((K1, K2, K3)):
                Wl = [first[m][0]] + [sum(W[k * s:(k + 1) * s], arb(0)) for k in range(N)]
                Nl = [first[m][1]] + [sum(Nn[k * s:(k + 1) * s], arb(0)) for k in range(N)]
                ks.append((Wl, Nl))
            self.level[N] = (s, ks)

    def leaf(self, L, floor=FLOOR):
        G, why = pv_corner(L)
        if G is None:
            return dict(ok=False, why=why)
        frames = [C.PointFrame(G, i) for i in range(4)]
        cache = [dict() for _ in range(4)]
        charge = sum((step_charge(self.steps, L["a"][q], L["hi"][q]) for q in range(6)), arb(0))
        res = None
        for N in LEVELS:
            s, ks = self.level[N]
            idx = [k * s for k in range(N + 1)]
            lo_t, hi_t = arb(0), arb(0)
            for i in range(4):
                for m in idx:
                    if m not in cache[i]:
                        cache[i][m] = C.layer_bracket_at(frames[i], self.nodes[m])
                for j in range(3):
                    alo = [arb(0)] + [cache[i][m][0][j] for m in idx]
                    ahi = [arb(0)] + [cache[i][m][1][j] for m in idx]
                    l, h = C.bracket(ks[j][0], ks[j][1], alo, ahi)
                    lo_t += l
                    hi_t += h
            mg = lo_t - charge - floor
            res = dict(N=N, lower=lo_t.lower(), upper=hi_t.upper(), charge=charge, margin=mg.lower(),
                       ok=bool(mg.lower() > 0))
            if res["ok"]:
                break
        return res


def fmt(x, n=12):
    return x.str(n, radius=False) if isinstance(x, arb) else x


def run_pv(a):
    with open(a.leaves) as f:
        LV = json.load(f)
    leaves = LV["P"]
    steps = LV["table_steps"]
    ev = PV(a.psi, a.wk, steps)
    sub = leaves[a.start:a.stop]
    h = shash()
    r0 = ev.leaf(sub[0])
    false_floor = r0["upper"] - r0["charge"].lower() + arb(2) ** -20
    rf = ev.leaf(sub[0], floor=false_floor)
    gate = (r0.get("ok") is True) and (rf.get("ok") is False) and (rf["margin"] < 0)
    with open(a.out + ".tmp", "w") as f:
        f.write(json.dumps(dict(header=True, program="s1112py_s12.py", mode="pv", source_hash=h, pin=PIN,
                                psi_hash=ev.wmeta["source_hash"], wk_hash=ev.kmeta["source_hash"],
                                start=a.start, stop=a.stop, held=HELD,
                                orientation_gate=dict(
                                    tested="margin = N_lower - charge - floor, PASS iff its lower end > 0",
                                    true_floor_margin=fmt(r0["margin"]),
                                    false_floor="upper - charge.lower + 2^-20 = %s" % fmt(false_floor),
                                    false_floor_margin=fmt(rf["margin"]), refused=gate))) + "\n")
        if not gate:
            f.write(json.dumps(dict(terminal=True, status="ABORT orientation gate not detected")) + "\n")
            f.flush()
            os.replace(a.out + ".tmp", a.out)
            raise SystemExit("orientation gate failed")
        nfail = 0
        for j, L in enumerate(sub):
            r = ev.leaf(L)
            rec = dict(i=a.start + j, unit=L["unit"], id=L["id"], ok=r.get("ok"))
            if "N" in r:
                rec.update(N=r["N"], lower=fmt(r["lower"]), upper=fmt(r["upper"]), charge=fmt(r["charge"].upper()),
                           margin=fmt(r["margin"]))
            else:
                rec["why"] = r.get("why")
            nfail += 0 if r.get("ok") else 1
            f.write(json.dumps(rec) + "\n")
            f.flush()
        f.write(json.dumps(dict(terminal=True, status="DONE", n=len(sub), fail=nfail)) + "\n")
    os.replace(a.out + ".tmp", a.out)


def run_walk(a):
    src = GitSource(a.repo)
    out, counts = walk(src, a.root_unit)
    steps = read_table(src)
    rnd = random.Random(20261206)
    victim = rnd.randrange(len(out["P"]) + len(out["R"]))
    try:
        walk(src, a.root_unit, drop_leaf=victim)
        plant = "NOT DETECTED"
    except SystemExit as e:
        plant = "detected: %s" % str(e)[:80]
    h = shash()
    with open(a.out + ".tmp", "w") as f:
        json.dump(dict(program="s1112py_s12.py", source_hash=h, pin=PIN, root=ROOT, counts=counts,
                       coverage_plant=dict(deleted_leaf=victim, result=plant), table_steps=steps,
                       P=out["P"], R=out["R"]), f)
    os.replace(a.out + ".tmp", a.out)
    print("walk:", counts, "table steps:", len(steps), "plant:", plant, "source_hash", h)
    if plant == "NOT DETECTED":
        raise SystemExit("coverage plant not detected")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest="mode", required=True)
    w = sp.add_parser("walk")
    w.add_argument("--repo", required=True)
    w.add_argument("--root-unit", type=int, default=54960)
    w.add_argument("--out", required=True)
    s = sp.add_parser("pv")
    s.add_argument("--leaves", required=True)
    s.add_argument("--psi", required=True)
    s.add_argument("--wk", required=True)
    s.add_argument("--start", type=int, required=True)
    s.add_argument("--stop", type=int, required=True)
    s.add_argument("--out", required=True)
    a = ap.parse_args()
    if a.mode == "walk":
        run_walk(a)
    else:
        run_pv(a)
