#!/usr/bin/env python3
r"""r1m5b_tree.py -- LANE R1M5B.  CERTIFICATE (mpmath.iv outward rounding) of the TREE LEMMA's 1-D check.

STATUS: LIVE -- engine of chain/r1m5b_R1M5B.md sec 1 (registry shard
chain/registry.d/r1-m5-tree-lemma-cert-and-cluster-pilot--r1m5b.md, committed before this file).

THE OBJECT.  R1 at m = 5, case (c), x <= 30 deg (chain/r1m5pave_PAVE.md sec 2b, 2d): there the
neighbour graph of every case-(c) code is the path P5, so W_E = sum of its 4 edge lenses <= 4 L(x),
and R1 (W_E <= W_{Q_4} = 6L - 4T + Qd) follows once
        M(x) := W_{Q_4}(x) - 4 L(x) = 2 L - 4 T + Qd  >=  0.
L = lens of two radius-x caps at angle gamma = arccos(3/4); T = triple intersection of Q_3's caps;
Qd = quadruple intersection of Q_4's caps.

WHAT IS CERTIFIED, AND WHERE.  On S^3 (d = 4), for every y in (gamma/2, 30 deg]:  M_3(y) > 0.
  * y in (gamma/2, rho3], rho3 = arccos(sqrt(5/6)) = 24.09 deg: T = Qd = 0 EXACTLY (a point within y
    of all of Q_3 has <p, q1+q2+q3> >= 3 cos y, while |q1+q2+q3| = sqrt(15/2), so cos y <= sqrt(5/6)),
    and L > 0 (y > gamma/2): M_3 = 2L > 0.  No numerics.
  * y in [Y0, 30 deg] (Y0 below rho3): cells [a, b]; L, T, Qd are non-decreasing in y (the sets grow),
    and Qd >= 0, so on the cell  M_3(y) >= 2 L_3(a) - 4 T_3(b)  (Qd DROPPED: its cost is printed).
    L_3: EXACT closed form -- the projection of uniform S^3 onto a 2-plane is uniform on the unit
    disk, so L_3 = area(disk ^ {v.a >= c} ^ {v.b >= c}) / pi = (atan2(yB, xB) - xP yB) / pi with the
    wedge apex xP = c / cos(gamma/2) and B its upper edge's exit point (c = cos y).
    T_3: slice S^3 orthogonally to span(Q_3): p = (sqrt(1-w^2) q, w), q uniform on S^2, w with density
    (2/pi) sqrt(1-w^2); the slice is the S^2 triple intersection of caps of radius rho(w),
    cos rho(w) = c / sqrt(1-w^2), whose area is the Gauss-Bonnet closed form
        A2(rho) = 2 pi - 3 V - 3 (2 delta - A0) cos rho,
        cos V = (3/4 - cos^2 rho)/sin^2 rho,  cos delta = tan(gamma/2) cot rho,  cos A0 = 3/7
    (V = the exterior angle at a vertex, 2 delta - A0 = the central angle of each boundary arc).
    A2(rho(w)) is non-increasing in |w|, so T_3 <= (1/pi^2) sum_i A2(rho(w_i)) [F(w_{i+1}) - F(w_i)],
    F(w) = (w sqrt(1-w^2) + asin w)/2 -- an UPPER Riemann sum with exact weights.
  Every elementary operation is mpmath.iv (acos(z) = atan2(sqrt(1-z^2), z)); nodes are exact floats.

EVERY d >= 4 (the d-dependence).  For a code of rank <= 4 in a 4-space V and u uniform on S^{d-1},
u = R p + sqrt(1-R^2) w with p uniform on S^3(V), R^2 ~ Beta(2, (d-4)/2) independent, and
<u, eta> = R <p, eta>; so every cap-intersection measure of Q_2, Q_3, Q_4 at radius x on S^{d-1} is
E_R[ its S^3 value at radius arccos(cos x / R) ] (0 where R <= cos x), and hence
        M_d(x) = E_R[ M_3(arccos(cos x / R)) ],   arccos(cos x / R) <= x.
M_3 >= 0 on (0, 30 deg] (= 0 at y <= gamma/2) therefore gives M_d(x) >= 0 at every x <= 30 deg and every
d >= 4, and > 0 for x > gamma/2.  [derived]; the same lift r1m5pave sec 2a derived, re-derived here.

RULERS (rule 7), all printed:
  RL   L_3 closed form vs direct S^3 Monte Carlo (different kind: no formula).
  RT   T_3 upper sum vs S^3 Monte Carlo, and vs the same slice integral by adaptive float quadrature
       (the Riemann cost).
  RQ3  CROSS-LANE, THRESHOLD-FREE, different in kind: my L_3, T_3 lifted to d = 5, 6, 7 (own
       Gauss-Jacobi lift) against T_d = G_{Q_3} - 3 sigma + 3 L_d from r1prove1's CERTIFIED G_{Q_3}
       (r1prove1_floor.npz q3lo/q3hi) with L_d from spread1_kill.lens_exact (another lane's quadrature).
  RQ4  CROSS-LANE, the d-cells directly: M_d = 4 sigma - G_{Q_4} - 4 L_d with subm1's CERTIFIED
       G_{Q_4} enclosure (subm1_qmfloor.npz ghi) at every grid node in (22.5, 30] deg, d = 5, 6, 7 --
       no slicing, no lift; float lens -- against my lifted 2L - 4T (which omits Qd >= 0).
ORIENTATION GATE (rule 19): the cell routine is re-run on the FALSE claim M_3 - delta > 0 with delta =
1.5 x (the smallest certified cell bound); the run ABORTS unless that claim FAILS in at least one cell.

Usage: python3 -u r1m5b_tree.py [NW] [HCELL_deg]
"""
import os, sys, math, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from mpmath import iv, mpf

iv.prec = 120
_HASHED = ("r1m5b_tree.py", "spread1_kill.py")
_DATA = ("r1prove1_floor.npz", "subm1_qmfloor.npz")


def sha16(fns):
    h = hashlib.sha256()
    for fn in fns:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ---------------------------------------------------------------- interval constants
ONE = iv.mpf(1)
PI = iv.pi
C_G = iv.mpf(3) / 4                                  # cos gamma
COSG2 = iv.sqrt(iv.mpf(7) / 8)                        # cos(gamma/2)
SING2 = iv.sqrt(iv.mpf(1) / 8)                        # sin(gamma/2)
TANG2 = iv.sqrt(iv.mpf(1) / 7)                        # tan(gamma/2)
COSRHO3 = iv.sqrt(iv.mpf(5) / 6)                      # cos(rho3), circumradius of Q_3


def iacos(z):
    return iv.atan2(iv.sqrt(ONE - z * z), z)


def iasin(w):
    return iv.atan2(w, iv.sqrt(ONE - w * w))


A0 = iacos(iv.mpf(3) / 7)
GAMMA = iacos(C_G)
RHO3 = iacos(COSRHO3)


def L3_iv(y):
    """exact lens of two radius-y caps at angle gamma on S^3 (normalised), as an interval; y a float."""
    c = iv.cos(iv.mpf(y))
    s = iv.sin(iv.mpf(y))
    xP = c / COSG2
    t = -xP * SING2 + s
    xB = xP + t * SING2
    yB = t * COSG2
    return (iv.atan2(yB, xB) - xP * yB) / PI


def A2_iv(z):
    """Gauss-Bonnet area of the S^2 triple intersection of Q_3's caps of radius rho, cos rho = z (a
    POINT interval, z <= cos rho3)."""
    s2 = ONE - z * z
    V = iacos((C_G - z * z) / s2)
    dl = iacos(TANG2 * z / iv.sqrt(s2))
    return 2 * PI - 3 * V - 3 * (2 * dl - A0) * z


def Fw(w):
    return (w * iv.sqrt(ONE - w * w) + iasin(w)) / 2


def T3_upper(y, nw):
    """UPPER bound of T_3(y) (normalised S^3 measure) by the monotone Riemann sum over nw slices."""
    c = iv.cos(iv.mpf(y))
    # slice region nonempty iff c / sqrt(1-w^2) < cos rho3, i.e. w^2 < 1 - c^2 / cos^2 rho3
    wst2 = ONE - c * c / (COSRHO3 * COSRHO3)
    if wst2.b <= 0:
        return iv.mpf(0), 0
    W = float(iv.sqrt(wst2).b) * (1 + 1e-12) + 1e-15      # a float >= w*
    W = min(W, 1.0 - 1e-15)
    tot = iv.mpf(0); used = 0
    for i in range(nw):
        wa = W * i / nw; wb = W * (i + 1) / nw
        wa_i = iv.mpf(wa); wb_i = iv.mpf(wb)
        z = c / iv.sqrt(ONE - wa_i * wa_i)                 # cos rho(w_a): the LARGEST slice of the cell
        if z.a >= COSRHO3.b:
            continue                                        # slice empty for all w >= wa
        # a POINT <= every z of the cell (A2 is non-increasing in z = cos rho), taken from the lower
        # interval ends themselves (no float conversion, which could round upwards)
        zp = iv.mpf(z.a) if z.a < COSRHO3.a else iv.mpf(COSRHO3.a)
        a2 = A2_iv(zp)
        wt = Fw(wb_i) - Fw(wa_i)
        tot = tot + iv.mpf(a2.b) * iv.mpf(wt.b)
        used += 1
    return tot / (PI * PI), used


# ---------------------------------------------------------------- float mirrors (rulers / display only)
def L3_f(y):
    c = math.cos(y); g = math.acos(0.75) / 2
    if c >= math.cos(g):
        return 0.0
    xP = c / math.cos(g); t = -xP * math.sin(g) + math.sin(y)
    xB = xP + t * math.sin(g); yB = t * math.cos(g)
    return (math.atan2(yB, xB) - xP * yB) / math.pi


def lens3_f(theta, y):
    """lens of two radius-y caps at centre angle theta on S^3 (the L3 closed form with gamma -> theta)."""
    c = math.cos(y); g = theta / 2
    if c >= math.cos(g):
        return 0.0
    xP = c / math.cos(g); t = -xP * math.sin(g) + math.sin(y)
    xB = xP + t * math.sin(g); yB = t * math.cos(g)
    return (math.atan2(yB, xB) - xP * yB) / math.pi


def A2_f(z):
    rho3c = math.sqrt(5 / 6)
    if z >= rho3c:
        return 0.0
    s2 = 1 - z * z
    V = math.acos((0.75 - z * z) / s2)
    dl = math.acos(min(1.0, math.sqrt(1 / 7) * z / math.sqrt(s2)))
    return 2 * math.pi - 3 * V - 3 * (2 * dl - math.acos(3 / 7)) * z


def T3_f(y):
    from scipy.integrate import quad
    c = math.cos(y)
    w2 = 1 - c * c / (5 / 6)
    if w2 <= 0:
        return 0.0
    ws = math.sqrt(w2)
    f = lambda w: math.sqrt(1 - w * w) * A2_f(min(1.0, c / math.sqrt(1 - w * w)))
    return quad(f, 0, ws, limit=400, epsabs=1e-15, epsrel=1e-12)[0] / math.pi ** 2


class LiftF:
    """own Gauss-Jacobi radial average in s = R^2 on [cos^2 x, 1], density s (1-s)^((d-6)/2) / B(2,(d-4)/2)."""

    def __init__(self, d, nr=64):
        from scipy.special import roots_jacobi, beta
        self.d = d; self.al = (d - 6) / 2.0
        self.sv, self.sw = roots_jacobi(nr, self.al, 0.0)
        self.B = beta(2.0, (d - 4) / 2.0)

    def avg(self, f, x):
        lo = math.cos(x) ** 2
        s = lo + (1 - lo) * (self.sv + 1) / 2
        w = self.sw * ((1 - lo) / 2) ** (self.al + 1) * s / self.B
        ys = np.arccos(np.clip(math.cos(x) / np.sqrt(s), -1, 1))
        return float(sum(wi * f(yi) for yi, wi in zip(ys, w)))


def cells(Y0, Y1, h):
    n = int(math.ceil((Y1 - Y0) / h - 1e-9))
    return [(Y0 + i * (Y1 - Y0) / n, Y0 + (i + 1) * (Y1 - Y0) / n) for i in range(n)]


def run_cells(cl, nw, delta=0.0, verbose=False):
    """per cell [a, b]: certified lower bound LB = 2 L_3(a) - 4 T_3(b) - delta (interval lower end)."""
    out = []
    for a, b in cl:
        L = L3_iv(a); T, used = T3_upper(b, nw)
        lb = 2 * L - 4 * T - delta
        out.append((a, b, float(L.a), float(T.b), float(lb.a), used))
    return out


def main():
    NW = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    H = math.radians(float(sys.argv[2])) if len(sys.argv) > 2 else math.radians(0.1)
    import spread1_kill as SK
    print("# generator chain/r1m5b_tree.py   CONTENT-HASH %s   (sha256[:16] over %s)" % (sha16(_HASHED), " + ".join(_HASHED)))
    print("# data read: %s   sha256[:16] %s" % (" + ".join(_DATA), sha16(_DATA)))
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); grade [certified] (mpmath.iv, prec %d bits) for the S^3 cells; "
          "rulers are float and labelled" % iv.prec)
    print("# TESTED INEQUALITY, IN WORDS: on every cell [a, b] of y, 2 L_3(a) - 4 T_3(b) (lower end of its interval) is ABOVE ZERO; "
          "this bounds M_3(y) = 2L - 4T + Qd from below on the cell (L, T, Qd non-decreasing in y, Qd >= 0 dropped)")
    print("# HELD (rule 19): NW = %d Riemann slices per T_3 bound; cell width <= %.4f deg; iv.prec = %d; y-range [Y0, 30 deg], Y0 = 24.0 deg "
          "(below rho3 the cells are redundant with the exact argument and are run anyway)" % (NW, math.degrees(H), iv.prec))
    g = math.acos(0.75)
    print("# constants: gamma/2 in [%s] deg; rho3 in [%s] deg" %
          (", ".join("%.12f" % math.degrees(float(v)) for v in ((GAMMA / 2).a, (GAMMA / 2).b)),
           ", ".join("%.12f" % math.degrees(float(v)) for v in (RHO3.a, RHO3.b))))
    print("## PART A  y in (gamma/2, rho3]: T = Qd = 0 exactly, M_3 = 2 L_3 > 0 (no numerics). Sample L_3 enclosures:")
    for yd in (20.8, 21.5, 22.5, 23.5, 24.0):
        L = L3_iv(math.radians(yd))
        print("   y = %.2f deg  L_3 in [%.6e, %.6e]" % (yd, float(L.a), float(L.b)))
    Y0 = math.radians(24.0); Y1 = math.radians(30.0)
    cl = cells(Y0, Y1, H)
    res = run_cells(cl, NW)
    lbs = np.array([r[4] for r in res])
    print("## PART B  cells [a, b] on [24, 30] deg: %d cells" % len(cl))
    print("   a(deg)     b(deg)     2L_3(a)_lo     4T_3(b)_hi     LB = 2L(a) - 4T(b)   | float: 2L-4T at b   Qd-drop cost uses MC (RT)   slices used")
    for i, (a, b, L, T, lb, used) in enumerate(res):
        if i % max(1, len(res) // 24) == 0 or i == len(res) - 1 or lb == lbs.min():
            print("   %.5f  %.5f  %.6e  %.6e  %+.6e       | %+.6e   %d"
                  % (math.degrees(a), math.degrees(b), 2 * L, 4 * T, lb, 2 * L3_f(b) - 4 * T3_f(b), used))
    worst = int(np.argmin(lbs))
    print("   MIN certified LB over all %d cells: %+.6e  at cell [%.5f, %.5f] deg;  cells with LB <= 0: %d"
          % (len(res), lbs.min(), math.degrees(res[worst][0]), math.degrees(res[worst][1]), int(np.sum(lbs <= 0))))
    # cost of the reductions (rule 13), at the cell ends: bracketing and Riemann
    print("## COSTS (rule 13), float, at sample y:  Riemann cost = T_3 upper - T_3 (adaptive quad);  bracketing cost = "
          "[2L(b) - 4T(b)] - [2L(a) - 4T(b)]; the Qd drop is priced in RT below")
    for i in range(0, len(res), max(1, len(res) // 6)):
        a, b, L, T, lb, used = res[i]
        tf = T3_f(b)
        print("   cell %.3f-%.3f: T_3 upper %.6e vs quad %.6e (Riemann cost %.2e, %.2f %%); bracketing cost %.2e"
              % (math.degrees(a), math.degrees(b), T, tf, T - tf, 100 * (T - tf) / tf if tf > 0 else 0.0, 2 * (L3_f(b) - L3_f(a))))
    # ORIENTATION GATE
    delta = 1.5 * lbs.min()
    gate = run_cells(cl, NW, delta=delta)
    nfail = sum(1 for r in gate if r[4] <= 0)
    print("# ORIENTATION GATE: false claim 'M_3 - %.4e > 0' (delta = 1.5 x min LB) -- cells FAILED: %d of %d (must be >= 1); "
          "the plant moved every LB by -%.4e" % (delta, nfail, len(gate), delta))
    if nfail < 1:
        print("GATE FAIL: the cell routine cannot see a violation"); sys.exit(3)
    ok = bool(np.all(lbs > 0))
    print("## VERDICT (S^3, certified): M_3(y) > 0 for every y in (gamma/2, 30 deg]: %s" % ("YES" if ok else "NO"))
    # PART C: the tree lemma's OWN reduction W_E <= 4L, priced away from its equality case (rule 13).
    # 4L is attained only with all four path edges at gamma, but a P5 path of total length l < 180 deg
    # lies within l/2 < 90 deg of its arc-length midpoint (an open hemisphere, so 0 notin conv); every
    # case-(c) path therefore has sum theta_e >= 180 > 4 gamma = 165.6 deg.  The SHARP path bound is
    # max sum lens(theta_e) over gamma <= theta_e < 2x, sum theta_e >= 180 (float grid search, S^3).
    print("## PART C  cost of the tree lemma's reduction W_E <= 4L (rule 13), S^3, float: sharp = max sum_e lens_3(theta_e) "
          "s.t. gamma <= theta_e <= 2x, sum theta_e >= 180 deg (grid 0.1 deg); 4L is never attained in case (c)")
    for xd in (22.6, 23.0, 24.0, 26.0, 28.0, 30.0):
        x = math.radians(xd)
        th = np.radians(np.arange(math.degrees(g), 2 * xd + 1e-9, 0.1))
        lv = np.array([lens3_f(t, x) for t in th])
        best = 0.0
        # lens is decreasing, so the constraint is active; three free edges, the fourth takes the rest
        for i, a in enumerate(th):
            for j, b in enumerate(th[i:], start=i):
                for k, c3 in enumerate(th[j:], start=j):
                    t4 = math.pi - a - b - c3
                    if t4 > 2 * x + 1e-12:
                        continue
                    t4 = max(t4, g)
                    v = lv[i] + lv[j] + lv[k] + lens3_f(t4, x)
                    if v > best:
                        best = v
        L = L3_f(x)
        print("   x = %.1f deg: 4L = %.4e   sharp path bound = %.4e   reduction cost 4L - sharp = %.4e (%.0f %% of 4L)"
              % (xd, 4 * L, best, 4 * L - best, 100 * (4 * L - best) / (4 * L)))

    # ------------------------------------------------------------ RULERS
    print("## RULERS")
    rng = np.random.default_rng(20260924)
    Gm = np.full((4, 4), 0.75); np.fill_diagonal(Gm, 1.0); Q = np.linalg.cholesky(Gm)
    N = 2_000_000; REP = 10
    print("# RL/RT: direct S^3 Monte Carlo, n = %.0e, seed 20260924 (different kind: no formula, no slicing)" % (N * REP))
    for yd in (24.5, 26.0, 28.0, 30.0):
        y = math.radians(yd); c = math.cos(y)
        cnt = np.zeros(3)
        for _ in range(REP):
            P = rng.standard_normal((N, 4)); P /= np.linalg.norm(P, axis=1)[:, None]
            D = P @ Q.T >= c
            cnt += [np.sum(D[:, 0] & D[:, 1]), np.sum(D[:, 0] & D[:, 1] & D[:, 2]), np.sum(D.all(1))]
        p = cnt / (N * REP); se = np.sqrt(p * (1 - p) / (N * REP))
        L = L3_iv(y); T, _ = T3_upper(y, NW)
        print("   y = %.1f: L_3 [%.7f, %.7f] vs MC %.7f +- %.1e (z %+.2f) | T_3 upper %.7f, quad %.7f vs MC %.7f +- %.1e (z %+.2f) "
              "| Qd MC %.7f = the Qd-drop cost (%.1f %% of 2L-4T)"
              % (yd, float(L.a), float(L.b), p[0], se[0], (float(L.a) - p[0]) / se[0], float(T.b), T3_f(y), p[1], se[1],
                 (T3_f(y) - p[1]) / se[1], p[2], 100 * p[2] / (2 * float(L.a) - 4 * float(T.b))))
    z1 = np.load(os.path.join(HERE, "r1prove1_floor.npz")); z2 = np.load(os.path.join(HERE, "subm1_qmfloor.npz"))
    xg = z1["xg"]; assert np.allclose(xg, z2["xg"])
    from scipy.special import betainc
    sel = [i for i in range(len(xg)) if math.radians(22.5) < xg[i] <= math.radians(30.0) + 1e-12]
    sub = sel[::max(1, len(sel) // 12)] + [sel[-1]]
    print("# RQ3 (T vs r1prove1 CERTIFIED G_{Q_3}) and RQ4 (M_d vs subm1 CERTIFIED G_{Q_4}) at %d grid nodes in (22.5, 30] deg "
          "(every node; %d printed per d). L_d from spread1_kill.lens_exact." % (len(sel), len(sub)))
    for d in (5, 6, 7):
        lf = LiftF(d)
        worstT = 0.0; minM = 1e9; minM_at = None; maxdiff = 0.0
        rows = []
        for i in sel:
            x = float(xg[i])
            sg = 0.5 * betainc((d - 1) / 2, 0.5, math.sin(x) ** 2)
            Ld = SK.lens_exact(d, x, g)
            Tlo = z1["q3lo_d%d" % d][i] - 3 * sg + 3 * Ld; Thi = z1["q3hi_d%d" % d][i] - 3 * sg + 3 * Ld
            Tl = lf.avg(T3_f, x); Ll = lf.avg(L3_f, x)
            Mcert_lo = 4 * sg - z2["ghi_d%d_m4" % d][i] - 4 * Ld
            Mlift = 2 * Ll - 4 * Tl
            off = max(0.0, Tlo - Tl, Tl - Thi)
            worstT = max(worstT, off)
            maxdiff = max(maxdiff, abs(Ll - Ld))
            if Mcert_lo < minM:
                minM = Mcert_lo; minM_at = math.degrees(x)
            if i in sub:
                rows.append((math.degrees(x), Tl, Tlo, Thi, Ll, Ld, Mcert_lo, Mlift))
        print("  d = %d:  x(deg)   T_d lifted   T_d from cert G_Q3 [lo, hi]        L_d lifted   L_d lens_exact   M_d from cert G_Q4 (lo)   lifted 2L-4T (no Qd)" % d)
        for r in rows:
            print("        %.3f   %.6e   [%.6e, %.6e]   %.6e   %.6e   %+.6e   %+.6e" % r)
        print("  d = %d:  RQ3 worst excursion of lifted T_d outside the certified-derived enclosure: %.2e;  |L lifted - lens_exact| max %.2e;  "
              "RQ4 min over %d nodes of M_d (cert G_Q4, float lens): %+.4e at %.3f deg (%s)"
              % (d, worstT, maxdiff, len(sel), minM, minM_at, "positive" if minM > 0 else "NOT POSITIVE"))


if __name__ == "__main__":
    main()
