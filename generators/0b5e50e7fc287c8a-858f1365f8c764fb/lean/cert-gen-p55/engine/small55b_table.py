#!/usr/bin/env python3
r"""small55b_table.py -- LANE SMALL55B (successor of small55).  FLOAT PROBE (registry shard
chain/registry.d/c55-table-route-certified-trace-and-count--small55b.md); NOTHING HERE IS A BOUND.

THE UNIVERSAL RATE TABLE c_B(gamma) ON THE CERTIFIED BRACKET.  Same object and bisection as
chain/small55_table_v2.py (read that docstring for the table and its use), with three changes:
  1. the rate integral always uses the per-x-cell BRACKET (small55_wall_v2.parts_enclosure_cell, small55rd F5) with
     the exact piece weights K[w2]_piece, on the KERNEL's grid (rate_kgrid: NX cells uniform in x, SMALL55B_NX,
     default 40) -- the bound the kernel certifies -- never the midpoint sum;
  2. the tau-floor is bounded over the WHOLE gamma-cell (tau_floor_cert), not at nine sampled g (small55 F8);
  3. every leaf carries a modelled KERNEL PRICE: psiprobe's measured t = a + b n (RESULT.md sec 8.1, LOADED), n the
     number of nontrivial V2 corner evaluations of the leaf (both cuts meet the ball, cos theta strictly inside
     (-1, 1)), calibrated on psiprobe's two measured cells c43w, c57w at the same NX.  So every checkpoint of the
     trace reads (table value, leaves, kernel core-h): the curve from which a table's claim is chosen.
The bisection is worst-first, so every leaf ever bisected had a bound <= the final table value: the leaf set is the
smallest this split rule can certify for that value.

MODES   trace <which> <gamma_lo> <gamma_hi>  : one gamma-cell, checkpoints every SMALL55B_EVERY evaluations
        ruler                                : psiprobe's two kernel cells (c43w, c57w) through this engine
HELD (printed): GMIN (SMALL55B_GMIN, deg), NX, CELLS (evaluation budget, rule 5), NQ (V2 quadrature).
"""
import heapq, math, os, sys
import importlib.util
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("sw", os.path.join(HERE, "small55_wall_v2.py"))
sw = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(sw)
I = sw.I

NX = int(os.environ.get("SMALL55B_NX", "40"))
sw.NX = NX                      # read by sw._xcells at call time
sw.XBRACKET = True              # read by sw.rate_lower_bound at call time: the certified per-cell bracket, always
CELLS = int(os.environ.get("SMALL55B_CELLS", "40000"))
EVERY = int(os.environ.get("SMALL55B_EVERY", "1000"))
GMIN = float(os.environ.get("SMALL55B_GMIN", "35"))

# psiprobe RESULT.md sec 8.1: kernel s per cell, LOADED, at NX = 40 / 120, for the cells c43w and c57w
KERNEL_T = {40: (31.8, 6.3), 120: (94.5, 16.5)}
PSIPROBE_CELLS = {      # (gamma-cell, u_k, u_l, cos theta) as in lean/research/psiprobe/psp_rate2.py TABLE_CELLS
    "c43w": ((43.0, 45.0), (0.038976911687476204, 0.0390942527239002), (0.038976911687476204, 0.039211593760324195), (-0.9959716796875, -0.995849609375)),
    "c57w": ((57.5, 60.0), (0.9891172673435416, 0.9891545369759267), (-0.22125131399599243, -0.22117677473122216), (0.99993896484375, 1.0))}
PSIPROBE_KERNEL = {("c43w", 40): -0.03647, ("c43w", 120): -0.02945, ("c57w", 40): -0.09020, ("c57w", 120): -0.07463}
PSIPROBE_MIRROR = {("c43w", 40): -0.03647, ("c43w", 120): -0.02721, ("c57w", 40): -0.09020, ("c57w", 120): -0.07456}


def content_hash():
    return sw.content_hash(("small55b_table.py", "small55_wall_v2.py", "smallpave_onesided.py"))


def tau_of_u(u):
    if u >= 1.0: return sw.TAUCAP
    if u <= -1.0: return -sw.TAUCAP
    return u / (1 - abs(u))


def u_of_tau(t):
    return t / (1 + abs(t)) if abs(t) < sw.TAUCAP else (1.0 if t > 0 else -1.0)


def tau_floor_cert(g_lo_deg, g_hi_deg, nsub=256):
    """A lower bound on tau_m = (1 - (g_im + g_jm)/(1+g))/c_m over EVERY code with all angles >= GMIN and pair angle in
    [g_lo_deg, g_hi_deg], bounded over the whole cell.  C = cos GMIN, so g_im, g_jm <= C and 0 < c_m <= 1.  Split the
    cosine range of the pair into nsub sub-intervals [g1, g2].  num := 1 - (g_im + g_jm)/(1+g) >= num_lo := 1 - 2C/(1+g1).
    If num_lo >= 0, tau >= num >= num_lo.  Otherwise num < 0 only where a + b >= 1 + g >= 1 + g1, a, b <= C, i.e. inside
    the triangle T(g1) with vertices (C, C), (C, 1+g1-C), (1+g1-C, C); there c_m^2 = det3/(1-g^2), det3 = 1 - g^2 - a^2
    - b^2 + 2gab, which is CONCAVE in (a, b) for fixed g (the quadratic part is positive definite) and concave in g for
    fixed (a, b); so min det3 over T(g1) x [g1, g2] is attained at a vertex and an end, and c_m >= sqrt(det_min /
    max(1 - g^2)), giving tau >= num_lo / c_min.  If det_min <= 0 (a class member can lie in span(e_i, e_j) between the
    pair: gamma >= 2 GMIN) tau is unbounded below."""
    if GMIN <= 0:
        return -sw.TAUCAP
    C = math.cos(math.radians(GMIN))
    G1, G2 = math.cos(math.radians(g_hi_deg)), math.cos(math.radians(g_lo_deg))
    edges = np.linspace(G1, G2, nsub + 1)
    worst = math.inf
    for g1, g2 in zip(edges[:-1], edges[1:]):
        num_lo = 1 - 2 * C / (1 + g1)
        if num_lo >= 0:
            worst = min(worst, num_lo); continue
        det_min = math.inf
        for (a, b) in ((C, C), (C, 1 + g1 - C), (1 + g1 - C, C)):
            for g in (g1, g2):
                det_min = min(det_min, 1 - g * g - (a * a + b * b - 2 * g * a * b))
        if det_min <= 1e-12:
            return -sw.TAUCAP
        den_max = 1.0 if g1 <= 0 <= g2 else max(1 - g1 * g1, 1 - g2 * g2)
        worst = min(worst, num_lo / math.sqrt(det_min / den_max))
    return worst


def tau_floor_sampled(g_lo_deg, g_hi_deg):
    """small55_table_v2.tau_floor (nine sampled g), reproduced for the diagnostic column only."""
    C = math.cos(math.radians(GMIN))
    worst = math.inf
    for gd in np.linspace(g_lo_deg, g_hi_deg, 9):
        g = math.cos(math.radians(gd))
        num = 1 - 2 * C / (1 + g)
        if num >= 0:
            worst = min(worst, num); continue
        c2 = math.inf
        for (a, b) in ((C, C), (C, 1 + g - C), (1 + g - C, C)):
            c2 = min(c2, (1 - g * g - (a * a + b * b - 2 * g * a * b)) / (1 - g * g))
        if c2 <= 1e-12:
            return -sw.TAUCAP
        worst = min(worst, num / math.sqrt(c2))
    return worst


_PIECES = {}
def kernel_pieces(which):
    """the kernel's x-grid (psiprobe psp_rate.pieces): NX cells uniform in x, ONE parts bracket per cell over the whole
    cell, the cell's weight split at the kernel-region boundaries and pi/4 into pieces K[w2]_piece, each with its form.
    (sw._xcells instead makes the breakpoints cell edges, a finer and slightly HIGHER bound than the kernel certifies.)"""
    key = (which, NX)
    if key not in _PIECES:
        ker = sw.KERNELS[which]
        br = sorted({b for (a, b, f) in ker["regions"]} | {a for (a, b, f) in ker["regions"]} | {math.pi / 4})
        w2 = lambda x: float(sw.so.w2(np.array([min(x, math.pi / 2 - 1e-12)]), 5)[0])
        xs = np.linspace(0.0, math.pi / 2, NX + 1)
        out = []
        for xa, xb in zip(xs[:-1], xs[1:]):
            pts = [xa] + [b for b in br if xa < b < xb] + [xb]
            pl = []
            for p0, p1 in zip(pts[:-1], pts[1:]):
                xm = 0.5 * (p0 + p1)
                form = next(f for (a, b, f) in ker["regions"] if a <= xm < b)
                pl.append((sw.K * (w2(p1) - w2(p0)), form))
            out.append((xa, xb, pl))
        _PIECES[key] = out
    return _PIECES[key]


def rate_kgrid(which, params):
    """LOWER bound on the rate over the parameter set, on the kernel's grid and bracket (mirror of RateProbe2.rateOf)."""
    tau_k, tau_l, cth, one_g = params
    ker = sw.KERNELS[which]
    total = (2 - sw.K) * sw.form_bounds(ker["half"], sw.parts_enclosure(math.pi / 2, tau_k, tau_l, cth, one_g))[0]
    for xa, xb, pl in kernel_pieces(which):
        P = sw.parts_enclosure_cell(xa, xb, tau_k, tau_l, cth, one_g)
        for w, form in pl:
            lo, hi = sw.form_bounds(form, P)
            total += w * (lo if w >= 0 else hi)
    return total / sw.S4


def one_g_of(g_lo_deg, g_hi_deg):
    return I(1 + math.cos(math.radians(g_hi_deg)), 1 + math.cos(math.radians(g_lo_deg)))


def params_of(box, one_g):
    (uk0, uk1), (ul0, ul1), (c0, c1) = box
    return (I(tau_of_u(uk0), tau_of_u(uk1)), I(tau_of_u(ul0), tau_of_u(ul1)), I(c0, c1), one_g)


def nontrivial(params):
    """psiprobe psp_tablecost.nontrivial on the kernel's uniform NX-cell x-grid: the number of V2 corner evaluations of
    the leaf that take the lens + segments branch (both cuts strictly inside the ball, theta strictly inside (0, pi))."""
    tk, tl, cth, og = params
    if not (cth.lo > -1 and cth.hi < 1):
        return 0
    n = 0
    xs = np.linspace(0.0, math.pi / 2, NX + 1)
    for xa, xb in zip(xs[:-1], xs[1:]):
        ca, cb = math.cos(xa), math.cos(xb)
        rlo = math.sqrt(max(0.0, 1 - 2 * ca * ca / max(og.lo, sw.EPS))); rhi = math.sqrt(max(0.0, 1 - 2 * cb * cb / max(og.hi, sw.EPS)))
        if rhi <= 0:
            continue
        tkr = (min(tk.lo * cb, tk.lo * ca), max(tk.hi * ca, tk.hi * cb)); tlr = (min(tl.lo * cb, tl.lo * ca), max(tl.hi * ca, tl.hi * cb))
        for rho, a, b in ((rlo, tkr[1], tlr[1]), (rhi, tkr[0], tlr[0]), (rlo, tkr[0], tlr[0]), (rhi, tkr[1], tlr[1])):
            if rho > 0 and abs(a) < rho and abs(b) < rho:
                n += 1
    return n


def price_model():
    """(a, b) of t = a + b n, LOADED kernel s per leaf, from psiprobe's two measured cells at this NX."""
    if NX not in KERNEL_T:
        return None
    t43, t57 = KERNEL_T[NX]
    n = {}
    for nm in ("c43w", "c57w"):
        (gl, gh), uk, ul, ct = PSIPROBE_CELLS[nm]
        n[nm] = nontrivial(params_of((uk, ul, ct), one_g_of(gl, gh)))
    b = (t43 - t57) / max(1, n["c43w"] - n["c57w"])
    return t43 - b * n["c43w"], b, n


class Cell:
    __slots__ = ("box", "bound", "depth", "n")
    def __init__(self, box, bound, depth, n):
        self.box, self.bound, self.depth, self.n = box, bound, depth, n
    def __lt__(self, other):
        return self.bound < other.bound


def make_cell(which, box, one_g, depth):
    p = params_of(box, one_g)
    return Cell(box, rate_kgrid(which, p), depth, nontrivial(p))


def header(mode, which):
    pm = price_model()
    print(f"# small55b_table {mode} {which}   CONTENT-HASH {content_hash()}   (sha256[:16] of small55b_table.py + small55_wall_v2.py + smallpave_onesided.py)")
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit).  FLOAT PROBE, not a bound.  Lane small55b.")
    print(f"HELD (rule 19): d = 5, k = 4, functional {which}; x-integral = CERTIFIED per-cell BRACKET on the KERNEL's grid (NX = {NX} cells uniform in x, one parts bracket per"
          f" cell, weights split at the kernel-region boundaries and pi/4: rate_kgrid); V2 quadrature NQ = {sw.NQ} (float); parameter box tau in [tau_floor_cert(gamma-cell; GMIN = {GMIN} deg), +inf)"
          f" via u = tau/(1+|tau|), cos theta in [-1, 1]; CELLS = {CELLS} evaluations per gamma-cell (WORK budget); worst-first bisection along the widest"
          f" coordinate; x_L = {math.degrees(sw.XL):.1f} deg (Psi_G only).")
    if pm:
        a, b, n = pm
        print(f"PRICE MODEL (psiprobe RESULT.md sec 8.1, LOADED, uncontended ~ x 0.7): kernel s per leaf = {a:.2f} + {b:.4f} n, n = nontrivial V2 corners;"
              f" calibrated on c43w (n = {n['c43w']}, {KERNEL_T[NX][0]} s) and c57w (n = {n['c57w']}, {KERNEL_T[NX][1]} s) at NX = {NX}.")
    else:
        print(f"PRICE MODEL: none at NX = {NX} (psiprobe measured NX = 40 and 120 only).")
    print("TESTED, IN WORDS: for every configuration whose pair angle lies in the gamma-cell (other angles >= GMIN), the exact rate R is >= the cell's table value;"
          " the table value is the MINIMUM over leaf cells of a lower bound, so it can only be too LOW (safe), never too high.")
    chk = rate_kgrid(which, params_of(((-1.0, 1.0), (-1.0, 1.0), (-1.0, 1.0)), I(1.75)))
    pt = sw.rate_at(which, (0.75,) * 6)
    print(f"ORIENTATION GATE: the crude root cell at gamma0 gives {chk:+.4f}, which must be <= the point rate at Z4 ({pt:+.4f}): {'passed' if chk <= pt else 'FAILED'}")
    if not chk <= pt:
        raise SystemExit("orientation gate FAILED")
    return pm


def mode_trace(which, g_lo, g_hi):
    pm = header("trace", which)
    a, b = (pm[0], pm[1]) if pm else (math.nan, math.nan)
    tf, ts = tau_floor_cert(g_lo, g_hi), tau_floor_sampled(g_lo, g_hi)
    print(f"  gamma-cell [{g_lo}, {g_hi}] deg; tau floor (whole cell) {tf:+.5f}; small55 v2 nine-sample floor {ts:+.5f}; cost of the certified floor {ts - tf:+.5f}")
    one_g = one_g_of(g_lo, g_hi)
    u_min = u_of_tau(tf)
    root = ((u_min, 1.0), (u_min, 1.0), (-1.0, 1.0))
    heap = [make_cell(which, root, one_g, 0)]
    nsum = heap[0].n
    evals = 1
    print("  checkpoint columns: evals | leaves | table value (worst leaf) | kernel core-h of the leaf set, LOADED (model) | max depth")
    dmax = 0
    def ckpt():
        L = len(heap)
        print(f"    evals {evals:7d} | leaves {L:7d} | value {heap[0].bound:+.5f} | kernel {(a * L + b * nsum) / 3600:8.2f} core-h | depth {dmax}", flush=True)
    while evals < CELLS:
        w = heapq.heappop(heap); nsum -= w.n
        widths = [w.box[0][1] - w.box[0][0], w.box[1][1] - w.box[1][0], w.box[2][1] - w.box[2][0]]
        j = int(np.argmax(widths))
        lo, hi = w.box[j]; mid = 0.5 * (lo + hi)
        for part in ((lo, mid), (mid, hi)):
            nb = list(w.box); nb[j] = part
            c = make_cell(which, tuple(nb), one_g, w.depth + 1)
            heapq.heappush(heap, c); nsum += c.n; evals += 1
            dmax = max(dmax, c.depth)
        if evals % EVERY < 2:
            ckpt()
    ckpt()
    wl = heap[0]
    print(f"  worst leaf: u_k {wl.box[0]} u_l {wl.box[1]} cos theta {wl.box[2]} depth {wl.depth}")
    print(f"RESULT trace {which} [{g_lo},{g_hi}]: table value {heap[0].bound:+.5f}  leaves {len(heap)}  kernel {(a * len(heap) + b * nsum) / 3600:.2f} core-h LOADED  max depth {dmax}  NX {NX}  GMIN {GMIN}")
    print("# TERMINAL RECORD: done")


def mode_ruler(which):
    header("ruler", which)
    print("RULER (rule 7, cross-lane): psiprobe's two kernel cells (lean/research/psiprobe RESULT.md sec 8.1) through this engine's bracket")
    worst = 0.0
    for nm, ((gl, gh), uk, ul, ct) in PSIPROBE_CELLS.items():
        v = rate_kgrid(which, params_of((uk, ul, ct), one_g_of(gl, gh)))
        km, mm = PSIPROBE_KERNEL.get((nm, NX)), PSIPROBE_MIRROR.get((nm, NX))
        if mm is not None:
            worst = max(worst, abs(v - mm))
        print(f"  {nm} NX {NX}: this engine {v:+.5f}; psiprobe float mirror {mm}; kernel certified {km}")
    print(f"RESULT ruler: max |this - psiprobe mirror| = {worst:.5f} M/rad at NX {NX}")
    print("# TERMINAL RECORD: done")


if __name__ == "__main__":
    mode, which = sys.argv[1], sys.argv[2]
    if mode == "trace":
        mode_trace(which, float(sys.argv[3]), float(sys.argv[4]))
    elif mode == "ruler":
        mode_ruler(which)
    else:
        raise SystemExit(f"unknown mode {mode}")
