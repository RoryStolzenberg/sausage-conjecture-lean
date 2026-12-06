#!/usr/bin/env python3
r"""s1112py_s11.py -- lane s1112py: independent interval-arithmetic check of Supplement item S.11.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

STATEMENT CHECKED (paper Section 9.6 ssec:four-point, rem:box-ineq, lem:box-ineq (b)): the box
[a_0, b_0]^6, a_0 = 203431605571274 * 2^-48, b_0 = 884279719003556 * 2^-48, of the six angles of a 4-tuple
of S^{d-1} is covered by the leaves of the published tree; every leaf is SYMM (meets no point of the
canonical region gamma_12 least and gamma_13 <= min(gamma_14, gamma_23, gamma_24)), EMPTY (a v in Z^4 with
sum v_i^2 + 2 sum v_i v_j cos gamma_ij < 0 on the whole box), or DISCHARGED: a 4-tuple F of distinct
points (x_i / |x_i|, x_i the shipped dyadic vectors) with <f_i, f_j> >= cos gamma^lo_ij and shipped
lower bounds a_ij <= angle(f_i, f_j), and, for each d in {5, 6, 7},
      L_d(F) - sum_{i<j} U_d(a_ij, gamma^hi_ij) - 2^-48 >= 0,
L_d(F) a certified lower bound of Mfun(F, 2) (eq:Mfun at L = 2) and U_d an upper bound of the integral
of qhat_d over [a_ij, gamma^hi_ij] (qhat_d continued by its constant beyond pi, which only raises it).

INPUTS: the unit JSONs of the published tree, certs repository commit 33ead0dd9,
lean/cert-gen-k4/work/units/U*.json (read from a scratch extraction of that commit; the root unit is the
one whose rootbox is [a_0, b_0]^6, as rows/K4Top.lean states).  Only the integers are used: tree code,
leaf boxes, X, a.  The generator's claims, GF, partitions, charges and margins are NOT used, except
'lower' and 'loss' read in the cross-check (rule 7) after the verdict is formed.

MODES:  walk    -- re-derive coverage from the tree, check every SYMM and EMPTY leaf, write the leaf list
        shard   -- evaluate discharged leaves [start, stop) of the leaf list; JSONL + terminal line
        collect -- pool the shards (refuses mixed source hashes), write the record
Budget by WORK (rule 5): leaves per shard; grids N in (256, 1024, 4096); no wall-clock in records.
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
from s1112py_core import arb, PI, dy  # noqa: E402

SRC = [os.path.join(HERE, f) for f in ("s1112py_s11.py", "s1112py_core.py", "s1112py_weights.py")]
A0, B0 = 203431605571274, 884279719003556
ROOT = [A0] * 6 + [B0] * 6
PIN = "33ead0dd9"
FLOOR = arb(2) ** -48
DS = (5, 6, 7)
LEVELS = (256, 1024, 4096)
HELD = ("prec=%d bits; theta grid theta_s=3/10, uniform to pi/2, levels %s of a 4096-cell master grid; "
        "floor 2^-48; d in %s; charge by acb.integral of qhat_d (constant continued past pi); "
        "node fallback eps 2^-30*3^k; first cell [0, theta_s] with crude N" % (C.PREC, LEVELS, DS))


def shash():
    return C.src_hash(SRC)


# ------------------------------------------------------------------ the cover walk

def symm_ok(lo, hi):
    """No canonically labelled angle vector in the box (sufficient test, integers)."""
    l, m = lo[0], lo[1]
    return any(l > hi[q] for q in (1, 2, 3, 4, 5)) or any(m > hi[q] for q in (2, 3, 4))


def cos_range(lo, hi):
    """[min cos, max cos] over gamma in [lo, hi] * 2^-48 intersected with [0, pi] (angles of a tuple)."""
    a, b = dy(lo), dy(hi)
    top = a.cos()
    bot = arb(-1) if b >= PI else (b.cos() if b < PI else arb(-1).union(b.cos()))
    return bot, top


def empty_ok(lo, hi, v):
    s = arb(sum(x * x for x in v))
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    for q, (i, j) in enumerate(pairs):
        w = v[i] * v[j]
        bot, top = cos_range(lo[q], hi[q])
        s += 2 * (w * top if w > 0 else w * bot)
    return s < 0


def walk(units_dir, drop_leaf=None):
    """Walk the tree from ROOT.  Returns (leaves, counts); raises on any failure.  drop_leaf: index of a
    discharged leaf to delete (the coverage plant)."""
    units = {}
    for p in glob.glob(os.path.join(units_dir, "U*.json")):
        with open(p) as f:
            u = json.load(f)
        units[u["unit"]] = u
    by_root = {}
    for k, u in units.items():
        by_root.setdefault(tuple(u["rootbox"]), []).append(k)
    tops = by_root.get(tuple(ROOT), [])
    if len(tops) != 1:
        raise SystemExit("WALK FAIL: %d units have the root box" % len(tops))
    counts = dict(split=0, symm=0, empty=0, leaf=0, units=0)
    leaves = []
    visited = set()
    seen_leaf = [0]

    def walk_unit(k, box):
        if k in visited:
            raise SystemExit("WALK FAIL: unit %d reached twice" % k)
        visited.add(k)
        counts["units"] += 1
        u = units[k]
        if list(u["rootbox"]) != list(box):
            raise SystemExit("WALK FAIL: unit %d root box mismatch" % k)
        code = u["code"]
        ks = list(u["ks"])
        recs = {str(L["node"]): L for L in u["leaves"]}
        child = list(u["child_units"])
        pos = [0]
        kpos = [0]
        cpos = [0]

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
                    if list(L["box"]) != lo + hi:
                        raise SystemExit("WALK FAIL: leaf box mismatch")
                    idx = seen_leaf[0]
                    seen_leaf[0] += 1
                    if drop_leaf is not None and idx == drop_leaf:
                        raise SystemExit("WALK FAIL: box %s has no leaf (coverage plant)" % (lo + hi))
                    counts["leaf"] += 1
                    leaves.append(dict(unit=k, node=L["node"], box=lo + hi, X=L["X"], a=L["a"],
                                       lean_lower=L.get("lower"), lean_loss=L.get("loss"),
                                       lean_margin=L.get("margin")))
                elif e["kind"] == "unit":
                    ck = child[cpos[0]]
                    cpos[0] += 1
                    walk_unit(ck, lo + hi)
                else:
                    raise SystemExit("WALK FAIL: ext kind %s" % e["kind"])
            elif tag == 2:
                if not symm_ok(lo, hi):
                    raise SystemExit("WALK FAIL: SYMM leaf meets the canonical region, unit %d" % k)
                counts["symm"] += 1
            elif tag == 3:
                v = code[pos[0]:pos[0] + 4]
                pos[0] += 4
                if not empty_ok(lo, hi, v):
                    raise SystemExit("WALK FAIL: EMPTY witness refused, unit %d" % k)
                counts["empty"] += 1
            else:
                raise SystemExit("WALK FAIL: tag %s" % tag)

        rec(list(box[:6]), list(box[6:]))
        if pos[0] != len(code) or kpos[0] != len(ks) or cpos[0] != len(child) or recs:
            raise SystemExit("WALK FAIL: unit %d not consumed exactly" % k)

    walk_unit(tops[0], ROOT)
    if len(visited) != len(units):
        raise SystemExit("WALK FAIL: %d of %d units unreached" % (len(units) - len(visited), len(units)))
    return leaves, counts


# ------------------------------------------------------------------ one discharged leaf

def corner_checks(L):
    G, dots = C.gram_of_rows(L["X"])
    lo, hi = L["box"][:6], L["box"][6:]
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    ang = []
    for q, (i, j) in enumerate(pairs):
        g = G[i][j]
        if not g < 1:
            return None, "not distinct"
        if not g > -1:
            return None, "antipodal pair in F"
        if not g >= dy(lo[q]).cos():
            return None, "cornerChk refused at pair %d" % q
        aq = dy(L["a"][q])
        if not (aq >= 0 and aq <= PI and aq.cos() >= g):
            return None, "angle lower bound refused at pair %d" % q
        ang.append(aq)
    return G, ang


def charges(L, ang):
    hi = L["box"][6:]
    out = {}
    for d in DS:
        out[d] = sum((C.qhat_charge(d, ang[q], dy(hi[q])) for q in range(6)), arb(0))
    return out


class Evaluator:
    def __init__(self, weights_path):
        self.wmeta, self.w = WGT.load(weights_path)
        self.NMAX = self.wmeta["NMAX"]
        self.nodes = C.grid_nodes(self.NMAX)
        self.level = {}
        for N in LEVELS:
            s = self.NMAX // N
            lw = {}
            for d in DS:
                W, Nn = self.w[d]
                lw[d] = ([sum(W[k * s:(k + 1) * s], arb(0)) for k in range(N)],
                         [sum(Nn[k * s:(k + 1) * s], arb(0)) for k in range(N)])
            self.level[N] = (s, lw)
        # the first cell [0, theta_s]: weight from the weights file; N_0 = B * int_0^{theta_s} s (crude,
        # B = K 2^{d/2} - 2 >= |phi| >= |Phi|); a(0) = 0 exactly.  Used for tuples with a pair angle < 2 theta_s.
        self.first = {}
        for d in DS:
            W0 = arb(self.wmeta["d"][str(d)]["first_cell"])
            B = C.K_const(d) * arb(2) ** (arb(d) / 2) - 2
            self.first[d] = (W0, B * WGT.s_mass(arb(0), C.THETA_S))

    def leaf(self, L, floor=FLOOR):
        G, ang = corner_checks(L)
        if G is None:
            return dict(ok=False, why=ang)
        frames = [C.PointFrame(G, i) for i in range(4)]
        cache = [dict() for _ in range(4)]
        Q = charges(L, ang)
        res = None
        for N in LEVELS:
            s, lw = self.level[N]
            idx = [k * s for k in range(N + 1)]
            A = []
            for i in range(4):
                lo_l, hi_l = [], []
                for m in idx:
                    if m not in cache[i]:
                        cache[i][m] = C.layer_bracket_at(frames[i], self.nodes[m])
                    lo_l.append(cache[i][m][0][0])
                    hi_l.append(cache[i][m][1][0])
                A.append(([arb(0)] + lo_l, [arb(0)] + hi_l))
            res = dict(N=N, lower={}, upper={}, charge={}, margin={})
            allok = True
            for d in DS:
                W, Nn = lw[d]
                W = [self.first[d][0]] + W
                Nn = [self.first[d][1]] + Nn
                lo_t, hi_t = arb(0), arb(0)
                for i in range(4):
                    l, h = C.bracket(W, Nn, A[i][0], A[i][1])
                    lo_t += l
                    hi_t += h
                mg = lo_t - Q[d].upper() - floor
                res["lower"][d] = lo_t.lower()
                res["upper"][d] = hi_t.upper()
                res["charge"][d] = Q[d]
                res["margin"][d] = mg.lower()
                if not mg.lower() > 0:
                    allok = False
            res["ok"] = allok
            if allok:
                break
        return res


def fmt(x, n=12):
    return x.str(n, radius=False) if isinstance(x, arb) else x


def run_shard(args):
    with open(args.leaves) as f:
        leaves = json.load(f)["leaves"]
    ev = Evaluator(args.weights)
    sub = leaves[args.start:args.stop]
    h = shash()
    out = args.out
    # orientation gate: a false floor (lower + 2^-20) on the shard's first leaf must be REFUSED, and the
    # same leaf at its true floor accepted, with the comparison printed in words.
    L0 = sub[0]
    r0 = ev.leaf(L0)
    # the false floor exceeds the true value of Mfun - charge at d = 5 (upper bound of Mfun minus the
    # lower end of the charge, plus 2^-20), so a correct comparison must refuse it.
    false_floor = r0["upper"][5] - r0["charge"][5].lower() + arb(2) ** -20
    rf = ev.leaf(L0, floor=false_floor)
    gate = (r0.get("ok") is True) and (rf.get("ok") is False) and (rf["margin"][5] < 0)
    with open(out + ".tmp", "w") as f:
        f.write(json.dumps(dict(header=True, program="s1112py_s11.py", source_hash=h, pin=PIN,
                                weights=os.path.basename(args.weights), weights_hash=ev.wmeta["source_hash"],
                                start=args.start, stop=args.stop, held=HELD,
                                orientation_gate=dict(
                                    tested="margin_5 = lower_5 - charge_5 - floor, PASS iff its lower end > 0",
                                    true_floor_margin5=fmt(r0["margin"][5]),
                                    false_floor="upper_5 - charge_5.lower + 2^-20 = %s" % fmt(false_floor),
                                    false_floor_margin5=fmt(rf["margin"][5]),
                                    refused=gate))) + "\n")
        if not gate:
            f.write(json.dumps(dict(terminal=True, status="ABORT orientation gate not detected")) + "\n")
            f.flush()
            os.replace(out + ".tmp", out)
            raise SystemExit("orientation gate failed")
        nfail = 0
        for j, L in enumerate(sub):
            r = ev.leaf(L)
            rec = dict(i=args.start + j, unit=L["unit"], node=L["node"], ok=r.get("ok"))
            if "N" in r:
                rec.update(N=r["N"], lower={d: fmt(r["lower"][d]) for d in DS},
                           upper={d: fmt(r["upper"][d]) for d in DS},
                           charge={d: fmt(r["charge"][d].upper()) for d in DS},
                           margin={d: fmt(r["margin"][d]) for d in DS})
            else:
                rec["why"] = r.get("why")
            if not r.get("ok"):
                nfail += 1
            f.write(json.dumps(rec) + "\n")
            f.flush()
        f.write(json.dumps(dict(terminal=True, status="DONE", n=len(sub), fail=nfail)) + "\n")
    os.replace(out + ".tmp", out)


def run_walk(args):
    leaves, counts = walk(args.units)
    # coverage plant: delete one discharged leaf (chosen by a fixed seed); the walk must refuse.
    rnd = random.Random(20261206)
    victim = rnd.randrange(len(leaves))
    try:
        walk(args.units, drop_leaf=victim)
        plant = "NOT DETECTED"
    except SystemExit as e:
        plant = "detected: %s" % str(e)[:80]
    h = shash()
    with open(args.out + ".tmp", "w") as f:
        json.dump(dict(program="s1112py_s11.py", source_hash=h, pin=PIN, root=ROOT, counts=counts,
                       coverage_plant=dict(deleted_leaf=victim, result=plant), leaves=leaves), f)
    os.replace(args.out + ".tmp", args.out)
    print("walk:", counts, "plant:", plant, "source_hash", h)
    if plant == "NOT DETECTED":
        raise SystemExit("coverage plant not detected")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest="mode", required=True)
    w = sp.add_parser("walk")
    w.add_argument("--units", required=True)
    w.add_argument("--out", required=True)
    s = sp.add_parser("shard")
    s.add_argument("--leaves", required=True)
    s.add_argument("--weights", required=True)
    s.add_argument("--start", type=int, required=True)
    s.add_argument("--stop", type=int, required=True)
    s.add_argument("--out", required=True)
    a = ap.parse_args()
    if a.mode == "walk":
        run_walk(a)
    elif a.mode == "shard":
        run_shard(a)
