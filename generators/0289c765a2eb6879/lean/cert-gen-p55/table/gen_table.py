#!/usr/bin/env python3
"""gen_table.py -- lane p55tab: the (5,5) universal Psi_B rate table certificate, stage 1 (plan).

For each of the 22 gamma-cells of small55b's c401 table (chain/small55b_table_snap2_captol401.txt):
  * the exact tau-floor f (integer mirror of the kernel's tauFloorPiece; largest f passing every
    piece of NPIECE uniform cosine pieces over a slightly widened [cos h, cos l]); no floor from
    the cell where the pair angle can reach 2*GMIN on;
  * a worst-first bisection of the parameter box (tau, tau', cos theta), driven by small55b's FLOAT
    engine (read-only import of chain/small55b_table.py) in its u = tau/(1+|tau|) coordinates;
    the split points are recorded and converted to dyadic tau / cos theta (scale 2^P), so the
    kernel's coverMatch reproduces the leaves exactly (mirror of Box4.split here).
Writes plan.json (cells, floors, breakpoints, trees, leaves).  Stage 2 (pass1.py) evaluates the
kernel's own rate4Lo on every leaf with #eval; stage 3 (emit.py) writes the certificate.

The float engine only CHOOSES the boxes; every certified number comes from the kernel function.
Usage: python3 -u gen_table.py [OUT.json]
"""
import heapq, json, math, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "lean", "research", "p55tab"))
from p55tab_common import P, T, dn, up, grid, content_hash  # noqa: E402

os.environ.setdefault("SMALL55B_NX", "120")
os.environ.setdefault("SMALL55B_GMIN", "41.4096")
import importlib.util  # noqa: E402
_spec = importlib.util.spec_from_file_location("tb", os.path.join(ROOT, "chain", "small55b_table.py"))
tb = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(tb)

GRAMCAPNUM = 3145729
CD = 1 << 22
NPIECE = 256
NX = 120
SL = 30
# (gamma_lo, gamma_hi, leaves) -- small55b's c401 selection (leaf counts of its chosen checkpoints)
CELLS = [(41.4096, 43.0, 381), (43.0, 45.0, 381), (45.0, 47.5, 381), (47.5, 50.0, 371),
         (50.0, 52.5, 371), (52.5, 55.0, 391), (55.0, 57.5, 371), (57.5, 60.0, 371),
         (60.0, 65.0, 391), (65.0, 70.0, 291), (70.0, 75.0, 111), (75.0, 80.0, 31)] + \
        [(float(a), float(a + 10), 11) for a in range(80, 180, 10)]


def rad_int(deg):
    return round(Fraction(math.radians(deg)) * T)


# ---------------------------------------------------------------- the tau-floor (exact mirror)
def dqI(Q, G, X, Y):
    return Q * Q * Q - Q * (G * G + X * X + Y * Y) + 2 * G * X * Y


def tfDmin(a, b):
    Q = CD * T; X1 = GRAMCAPNUM * T; X2 = CD * (T + a) - GRAMCAPNUM * T
    return min(dqI(Q, a * CD, X1, X1), dqI(Q, b * CD, X1, X1), dqI(Q, a * CD, X1, X2),
               dqI(Q, b * CD, X1, X2), dqI(Q, a * CD, X2, X1), dqI(Q, b * CD, X2, X1))


def tfDelta(a, b):
    if a <= 0 <= b:
        return T * T
    return T * T - min(a * a, b * b)


def piece_ok(f, a, b):
    N = CD * (T + a) - 2 * GRAMCAPNUM * T
    Dn = CD * (T + a)
    Q = CD * T
    if N >= 0:
        return f * Dn <= N * T
    dm = tfDmin(a, b)
    return f <= 0 and dm >= 1 and N * N * tfDelta(a, b) * Q ** 3 <= f * f * dm * Dn * Dn


def floor_for(l_deg, h_deg):
    """(f, bps) or (None, None): the largest integer floor passing every piece."""
    lo = dn(math.cos(math.radians(h_deg))) - (1 << 18)
    hi = up(math.cos(math.radians(l_deg))) + (1 << 18)
    if lo < 1 - T or hi + 1 > T:
        return None, None
    bps = [lo + ((hi - lo) * i) // NPIECE for i in range(NPIECE + 1)]
    pieces = list(zip(bps[:-1], bps[1:]))
    if not all(piece_ok(-T * 10 ** 6, a, b) for a, b in pieces):
        return None, None                       # no floor (D <= 0 on some piece)
    flo, fhi = -T * 10 ** 6, T
    while fhi - flo > 1:
        m = (flo + fhi) // 2
        if all(piece_ok(m, a, b) for a, b in pieces):
            flo = m
        else:
            fhi = m
    return flo, bps


# ---------------------------------------------------------------- the bisection (float oracle)
def tau_of_u(u):
    return None if u >= 1.0 else u / (1 - abs(u))


def tau_dn(u):
    """the split value: a dyadic tau at u (any consistent value is sound)"""
    return dn(u / (1 - abs(u)))


class Node:
    __slots__ = ("box", "bound", "kids", "split")

    def __init__(self, box, bound):
        self.box, self.bound, self.kids, self.split = box, bound, None, None

    def __lt__(self, o):
        return self.bound < o.bound


def bisect(l_deg, h_deg, f, nleaves):
    one_g = tb.one_g_of(l_deg, h_deg)
    umin = -1.0 if f is None else f / T / (1 + abs(f / T))
    root = Node(((umin, 1.0), (umin, 1.0), (-1.0, 1.0)), 0.0)
    root.bound = tb.rate_kgrid("PsiB", tb.params_of(root.box, one_g))
    heap = [root]
    while len(heap) < nleaves:
        w = heapq.heappop(heap)
        widths = [w.box[k][1] - w.box[k][0] for k in range(3)]
        j = max(range(3), key=lambda k: widths[k])
        lo, hi = w.box[j]
        mid = 0.5 * (lo + hi)
        if j < 2:
            v = tau_dn(mid)
            mid = (v / T) / (1 + abs(v / T))       # the float box follows the dyadic split
        else:
            v = dn(mid)
            mid = v / T
        w.split = (j, v)
        w.kids = []
        for part in ((lo, mid), (mid, hi)):
            nb = list(w.box); nb[j] = part
            c = Node(tuple(nb), 0.0)
            c.bound = tb.rate_kgrid("PsiB", tb.params_of(c.box, one_g))
            w.kids.append(c)
            heapq.heappush(heap, c)
    return root, min(n.bound for n in heap)


def emit_tree(root, f):
    """prefix code and leaves (Box4 mirror: [kLo, kHi, lLo, lHi, cLo, cHi], None = infinite)"""
    tree, leaves = [], []
    rootbox = [f, None, f, None, -T, T]

    def walk(n, B):
        if n.kids is None:
            tree.append(0); leaves.append(B); return
        k, v = n.split
        tree.extend([1, k, v])
        if k == 0:
            L = [B[0], v] + B[2:]; R = [v, B[1]] + B[2:]
        elif k == 1:
            L = B[:2] + [B[2], v] + B[4:]; R = B[:2] + [v, B[3]] + B[4:]
        else:
            L = B[:4] + [B[4], v]; R = B[:4] + [v, B[5]]
        walk(n.kids[0], L); walk(n.kids[1], R)
    walk(root, rootbox)
    return tree, leaves


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "plan.json")
    gh = content_hash([os.path.abspath(__file__), os.path.join(ROOT, "lean/research/p55tab/p55tab_common.py"),
                       os.path.join(ROOT, "chain/small55b_table.py"), os.path.join(ROOT, "chain/small55_wall_v2.py")])
    print(f"# gen_table.py CONTENT-HASH {gh} (generator + p55tab_common + small55b_table + small55_wall_v2)")
    print(f"HELD: P = {P}, NX = {NX} (grid uniform in x + breakpoints at x_-, pi/2 - x_-), SL = {SL}, NPIECE = {NPIECE},"
          f" float oracle small55b rate_kgrid NX {tb.NX} GMIN {tb.GMIN}, leaves per cell = small55b's c401 counts")
    cells = []
    edges = [rad_int(c[0]) for c in CELLS] + [up(math.pi) + (1 << 24)]
    for i, (gl, gh_, nl) in enumerate(CELLS):
        f, bps = floor_for(gl, gh_)
        root, fl = bisect(gl, gh_, f, nl)
        tree, leaves = emit_tree(root, f)
        cells.append(dict(l=edges[i], h=edges[i + 1], deg=[gl, gh_], f=f, bps=bps, tree=tree, leaves=leaves,
                          float_value=fl))
        print(f"  cell [{gl}, {gh_}]: floor {('none' if f is None else f'{f / T:+.6f}')}  leaves {len(leaves)}"
              f"  float worst-leaf {fl:+.5f}", flush=True)
    json.dump(dict(p=P, sl=SL, grid=grid(NX), hash=gh, cells=cells), open(out, "w"))
    print(f"wrote {out}")
    print("# TERMINAL RECORD: done")


if __name__ == "__main__":
    main()
