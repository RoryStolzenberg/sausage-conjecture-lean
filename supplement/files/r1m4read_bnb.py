#!/usr/bin/env python3
r"""r1m4read_bnb.py -- LANE R1M4READ.  An independent, interval-arithmetic branch-and-bound over
4-point codes on S^2: the S^2 form of R1 at m = 4, re-certified in a different KIND (rule 7).
Imports ONLY r1m4read_iv (directed-rounding intervals; the meridian-slicing area kernel).
Nothing of r1m4_ or sixcap1_lib enters any bound.

STATEMENT CHECKED, IN WORDS: for every 4-point code E on S^2 with all pairwise angles >= gamma =
arccos(3/4) and 0 in conv E, and every cap radius y in the slab [Y0, Y1]: EITHER the neighbour
graph (pairs at angle < 2y) is disconnected, OR  M_2(E, y) = A_E(y) - A_{Q_3}(y) - (1 - cos y)/2
is STRICTLY POSITIVE, where A_F(y) is the area fraction of the union of the radius-y caps at F.
PASS iff no box reaches the depth limit undischarged.

GAUGE (every admissible code has a representative; chain/r1m4read_READ.md sec 4 proves it):
label so that (1,2) is a closest pair and (1,3) a closest pair between {1,2} and {3,4}; rotate
eta_1 = e_z, eta_2 = (sin a, 0, cos a); reflect so eta_3 = sph(b, c) has c in [0, pi];
eta_4 = sph(e, f).  Domain: a in [GAMMA_LO, min(2 Y1, pi)], b, c, e in [0, pi], f in [0, 2 pi],
y in [Y0, Y1] -- a closest pair of a connected neighbour graph is an edge, so a < 2 y.

BOX ENCLOSURES.  delta_i bounds the angular distance of eta_i from the mid-box centre m_i:
delta_1 = 0, delta_2 = hw(a), delta_3 = hw(b) + max sin(b) hw(c), delta_4 = hw(e) + max sin(e) hw(f)
(meridian then parallel; every rounding outward).  Every pairwise angle lies in
[angle(m_i, m_j) - delta_i - delta_j, angle(m_i, m_j) + delta_i + delta_j] (triangle inequality).

DISCHARGES (each valid for every code and every y in the box):
  SEP     some pair certainly below gamma                              (not a gamma-code)
  CLOSE   some pair certainly closer than (1,2), or some cross pair certainly closer than (1,3)
                                                                       (not in this gauge)
  HEMI    some direction u has <u, eta_i> > 0 for every code in the box: <u, m_i>/|u| > sin delta_i
          for all i (angle(u, eta_i) <= angle(u, m_i) + delta_i < pi/2)      (0 not in conv)
  NOTC    the graph of pairs that can be closer than 2 Y1 is disconnected  (cases (a)/(b'))
  MARGIN  max(LB_S, LB_W) > 0:
     LB_S = A_lo(m; radii y0 - delta_i) - A_hi(Q_3; y1) - sigma_hi(y1)       [shrink: the smaller
            caps at the mid centres lie inside the true caps; A_{Q_3} + sigma increases in y]
     LB_W = [3 sigma_lo(y0) - A_hi(Q_3; y0)] - [sum_i sigma_hi(R_i) - A_lo(m; radii R_i)],
            R_i = min(y1 + delta_i, pi)   [waste: M_2 = W_{Q_3}(y) - W_E(y) with W_F = sum of
            cap areas - union area = integral of (N - 1)_+; N is pointwise monotone under cap
            containment, the grown caps contain the true ones, and W_{Q_3} increases in y]
  A_hi(Q_3; y) is read from a per-shard grid of upper bounds at grid radii >= y (A is monotone).
Otherwise the box is halved on its widest weighted side.  A box at MAXDEPTH undischarged is a
FAILURE.  The kernel tolerance is coarse first and refined only where the coarse bound is
inconclusive by less than the kernel width.

ORIENTATION GATE (rule 19), every run: a 1e-6 box around a known case-(c) code must be
MARGIN-discharged at plant 0; with the reference raised by LB + 0.002 (a FALSE reference) it must
NOT be; and the certified LB must not exceed my own Monte Carlo M_2 by 5 s.e.  Abort otherwise.

Usage: python3 -u r1m4read_bnb.py Y0deg Y1deg [MAXDEPTH [MAXBOXES]]
"""
import os, sys, math, hashlib, time
import numpy as np
from numba import njit
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import r1m4read_iv as IV
from r1m4read_iv import (dn, up, iadd, isub, imul, isqr, idiv, isqrt, icos, isin, iacos, cos_pt,
                         union_area, PI_LO, PI_HI)


def content_hash():
    h = hashlib.sha256()
    for p in ("r1m4read_bnb.py", "r1m4read_iv.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


GAMMA_LO, GAMMA_HI = IV.GAMMA
TOLS = np.array([4e-3, 4e-4])             # kernel lambda-tolerances tried in order (HELD)
KMAXD = 30                                # kernel panel depth limit (HELD)
KN0 = 1024                                # kernel base panels (HELD)
NG = 256                                  # Q_3 reference grid points per shard (HELD)
SPLITW = np.array([1.0, 1.0, 1.0, 1.0, 1.0, 2.0])   # y weight (HELD; tightness/time only)


@njit(cache=True)
def sph_iv(b, c):
    """interval Cartesian coordinates of sph(b, c) at exact floats b, c."""
    sb0, sb1 = isin(b, b); cb0, cb1 = cos_pt(b)
    sc0, sc1 = isin(c, c); cc0, cc1 = cos_pt(c)
    x0, x1 = imul(sb0, sb1, cc0, cc1)
    y0, y1 = imul(sb0, sb1, sc0, sc1)
    return x0, x1, y0, y1, cb0, cb1


@njit(cache=True)
def dot_iv(cx, cy, cz, i, j):
    p0, p1 = imul(cx[i, 0], cx[i, 1], cx[j, 0], cx[j, 1])
    q0, q1 = imul(cy[i, 0], cy[i, 1], cy[j, 0], cy[j, 1])
    r0, r1 = imul(cz[i, 0], cz[i, 1], cz[j, 0], cz[j, 1])
    s0, s1 = iadd(p0, p1, q0, q1)
    return iadd(s0, s1, r0, r1)


@njit(cache=True)
def hemi_ok(u0, u1, u2, cx, cy, cz, sd):
    """<u, eta_i> > 0 for every code in the box: <u, m_i> > sin(delta_i) |u| for all i."""
    n2 = u0 * u0 + u1 * u1 + u2 * u2
    if n2 < 1e-24:
        return False
    nrm1 = up(math.sqrt(up(n2)))
    for i in range(4):
        p0, p1 = imul(u0, u0, cx[i, 0], cx[i, 1])
        q0, q1 = imul(u1, u1, cy[i, 0], cy[i, 1])
        r0, r1 = imul(u2, u2, cz[i, 0], cz[i, 1])
        s0, s1 = iadd(p0, p1, q0, q1)
        d0, d1 = iadd(s0, s1, r0, r1)
        if not (d0 > up(sd[i] * nrm1)):
            return False
    return True


@njit(cache=True)
def hemisphere(M, cx, cy, cz, sd):
    if hemi_ok(M[0, 0] + M[1, 0] + M[2, 0] + M[3, 0], M[0, 1] + M[1, 1] + M[2, 1] + M[3, 1],
               M[0, 2] + M[1, 2] + M[2, 2] + M[3, 2], cx, cy, cz, sd):
        return True
    for i in range(4):
        for j in range(i + 1, 4):
            if hemi_ok(M[i, 0] + M[j, 0], M[i, 1] + M[j, 1], M[i, 2] + M[j, 2], cx, cy, cz, sd):
                return True
    for i in range(4):
        for j in range(i + 1, 4):
            for k in range(j + 1, 4):
                a0 = M[j, 0] - M[i, 0]; a1 = M[j, 1] - M[i, 1]; a2 = M[j, 2] - M[i, 2]
                b0 = M[k, 0] - M[i, 0]; b1 = M[k, 1] - M[i, 1]; b2 = M[k, 2] - M[i, 2]
                n0 = a1 * b2 - a2 * b1; n1 = a2 * b0 - a0 * b2; n2 = a0 * b1 - a1 * b0
                if hemi_ok(n0, n1, n2, cx, cy, cz, sd) or hemi_ok(-n0, -n1, -n2, cx, cy, cz, sd):
                    return True
    return False


@njit(cache=True)
def q3ref_lookup(y, ygrid, aq3hi):
    """an upper bound on A_{Q_3}(y): the grid upper bound at the first grid radius >= y."""
    n = ygrid.shape[0]
    idx = int((y - ygrid[0]) / (ygrid[n - 1] - ygrid[0]) * (n - 1))
    if idx < 0:
        idx = 0
    while idx < n and ygrid[idx] < y:
        idx += 1
    if idx >= n:
        return 2.0
    return aq3hi[idx]


@njit(cache=True)
def test_box(lo, hi, q3x, q3y, q3z, ygrid, aq3hi, plant, tolk):
    """returns (code, LB, kernel width): code 0 = undischarged, 1 SEP, 2 CLOSE, 4 NOTC, 5 MARGIN,
    6 HEMI."""
    m = np.empty(6); hw = np.empty(6)
    for t in range(6):
        m[t] = 0.5 * (lo[t] + hi[t])
        hw[t] = up(max(up(hi[t] - m[t]), up(m[t] - lo[t])))
    msb = isin(lo[1], hi[1])[1]; mse = isin(lo[3], hi[3])[1]
    d = np.empty(4)
    d[0] = 0.0
    d[1] = hw[0]
    d[2] = up(hw[1] + up(msb * hw[2]))
    d[3] = up(hw[3] + up(mse * hw[4]))
    # mid centres as intervals
    cx = np.empty((4, 2)); cy = np.empty((4, 2)); cz = np.empty((4, 2))
    cx[0, 0] = 0.0; cx[0, 1] = 0.0; cy[0, 0] = 0.0; cy[0, 1] = 0.0; cz[0, 0] = 1.0; cz[0, 1] = 1.0
    sa0, sa1 = isin(m[0], m[0]); ca0, ca1 = cos_pt(m[0])
    cx[1, 0] = sa0; cx[1, 1] = sa1; cy[1, 0] = 0.0; cy[1, 1] = 0.0; cz[1, 0] = ca0; cz[1, 1] = ca1
    x0, x1, y0_, y1_, z0, z1 = sph_iv(m[1], m[2])
    cx[2, 0] = x0; cx[2, 1] = x1; cy[2, 0] = y0_; cy[2, 1] = y1_; cz[2, 0] = z0; cz[2, 1] = z1
    x0, x1, y0_, y1_, z0, z1 = sph_iv(m[3], m[4])
    cx[3, 0] = x0; cx[3, 1] = x1; cy[3, 0] = y0_; cy[3, 1] = y1_; cz[3, 0] = z0; cz[3, 1] = z1
    # pairwise angle enclosures
    tlo = np.zeros((4, 4)); thi = np.zeros((4, 4))
    for i in range(4):
        for j in range(i + 1, 4):
            g0, g1 = dot_iv(cx, cy, cz, i, j)
            t0, t1 = iacos(g0, g1)
            dd = up(d[i] + d[j])
            a = dn(t0 - dd); b = up(t1 + dd)
            if a < 0.0:
                a = 0.0
            if b > PI_HI:
                b = PI_HI
            tlo[i, j] = a; tlo[j, i] = a; thi[i, j] = b; thi[j, i] = b
    # SEP
    for i in range(4):
        for j in range(i + 1, 4):
            if thi[i, j] < GAMMA_LO:
                return 1, 0.0, 0.0
    # CLOSE
    for i in range(4):
        for j in range(i + 1, 4):
            if not (i == 0 and j == 1) and tlo[0, 1] > thi[i, j]:
                return 2, 0.0, 0.0
    if tlo[0, 2] > thi[0, 3] or tlo[0, 2] > thi[1, 2] or tlo[0, 2] > thi[1, 3]:
        return 2, 0.0, 0.0
    # HEMI
    M = np.empty((4, 3))
    for i in range(4):
        M[i, 0] = 0.5 * (cx[i, 0] + cx[i, 1]); M[i, 1] = 0.5 * (cy[i, 0] + cy[i, 1]); M[i, 2] = 0.5 * (cz[i, 0] + cz[i, 1])
    sd = np.empty(4)
    for i in range(4):
        sd[i] = isin(d[i], d[i])[1] if d[i] < 0.5 * PI_LO else 2.0
    if hemisphere(M, cx, cy, cz, sd):
        return 6, 0.0, 0.0
    # NOTC
    y0 = lo[5]; y1 = hi[5]
    seen = np.zeros(4, dtype=np.bool_); seen[0] = True
    changed = True
    while changed:
        changed = False
        for i in range(4):
            if seen[i]:
                for j in range(4):
                    if not seen[j] and tlo[i, j] < 2.0 * y1:
                        seen[j] = True; changed = True
    if not (seen[0] and seen[1] and seen[2] and seen[3]):
        return 4, 0.0, 0.0
    # MARGIN
    Aq3_y1 = q3ref_lookup(y1, ygrid, aq3hi)
    Aq3_y0 = q3ref_lookup(y0, ygrid, aq3hi)
    c0, c1 = cos_pt(y1); sig_hi_y1 = up(0.5 * up(1.0 - c0))
    c0, c1 = cos_pt(y0); sig_lo_y0 = dn(0.5 * dn(1.0 - c1))
    C = np.empty((4, 2)); kw = 0.0
    LBS = -1.0
    okS = True
    for i in range(4):
        r = dn(y0 - d[i])
        if r <= 0.0:
            okS = False
        else:
            C[i, 0], C[i, 1] = cos_pt(r)
    if okS:
        alo, ahi, npan = union_area(cx, cy, cz, C, 4, tolk, KMAXD, KN0)
        kw += ahi - alo
        LBS = dn(dn(alo - up(Aq3_y1 + sig_hi_y1)) - plant)
    ssum = 0.0
    for i in range(4):
        R = up(y1 + d[i])
        if R >= PI_LO:
            C[i, 0] = -1.0; C[i, 1] = -1.0
            ssum = up(ssum + 1.0)
        else:
            C[i, 0], C[i, 1] = cos_pt(R)
            ssum = up(ssum + up(0.5 * up(1.0 - C[i, 0])))
    alo, ahi, npan = union_area(cx, cy, cz, C, 4, tolk, KMAXD, KN0)
    kw += ahi - alo
    Whi = up(ssum - alo)
    WQ3lo = dn(dn(3.0 * sig_lo_y0) - Aq3_y0)
    LBW = dn(dn(WQ3lo - Whi) - plant)
    LB = max(LBS, LBW)
    if LB > 0.0:
        return 5, LB, kw
    return 0, LB, kw


@njit(cache=True)
def split_dim(lo, hi):
    k = 0; wbest = -1.0
    for t in range(6):
        w = (hi[t] - lo[t]) * SPLITW[t]
        if t == 2:
            w *= isin(lo[1], hi[1])[1]
        elif t == 4:
            w *= isin(lo[3], hi[3])[1]
        if w > wbest:
            wbest = w; k = t
    return k


@njit(cache=True)
def run(lo0, hi0, q3x, q3y, q3z, ygrid, aq3hi, maxdepth, maxfail, fails, stats, tolstats, lbmin, ybins, Y0, Y1, maxboxes):
    SL = np.empty((maxdepth + 2, 6)); SH = np.empty((maxdepth + 2, 6)); SD = np.empty(maxdepth + 2, dtype=np.int64)
    SL[0] = lo0; SH[0] = hi0; SD[0] = 0; top = 1
    nf = 0; maxd = 0; nbox = 0
    while top > 0:
        if nbox >= maxboxes:
            return nf, maxd, top
        nbox += 1
        top -= 1
        lo = SL[top].copy(); hi = SH[top].copy(); dep = SD[top]
        if dep > maxd:
            maxd = dep
        code = 0; LB = -1.0
        for it in range(TOLS.shape[0]):
            code, LB, kw = test_box(lo, hi, q3x, q3y, q3z, ygrid, aq3hi, 0.0, TOLS[it])
            tolstats[it] += 1
            if code != 0:
                break
            if LB + kw <= 0.0:          # a tighter kernel cannot flip the sign
                break
        stats[code] += 1
        if code == 5:
            b = int((0.5 * (lo[5] + hi[5]) - Y0) / (Y1 - Y0) * ybins)
            b = min(max(b, 0), ybins - 1)
            if LB < lbmin[b]:
                lbmin[b] = LB
            continue
        if code > 0:
            continue
        if dep >= maxdepth:
            if nf < maxfail:
                fails[nf, :6] = lo; fails[nf, 6:12] = hi; fails[nf, 12] = LB
            nf += 1
            continue
        k = split_dim(lo, hi)
        mid = 0.5 * (lo[k] + hi[k])
        SL[top] = lo; SH[top] = hi; SH[top, k] = mid; SD[top] = dep + 1; top += 1
        SL[top] = lo; SH[top] = hi; SL[top, k] = mid; SD[top] = dep + 1; top += 1
    return nf, maxd, 0


def q3_grid(Y0, Y1, q3x, q3y, q3z):
    ygrid = np.linspace(Y0, Y1, NG + 1)
    ygrid[0] = Y0; ygrid[-1] = Y1
    aq3hi = np.empty(NG + 1)
    wmax = 0.0
    for i, y in enumerate(ygrid):
        C = np.empty((3, 2)); c0, c1 = cos_pt(float(y)); C[:, 0] = c0; C[:, 1] = c1
        lo, hi, npan = union_area(q3x, q3y, q3z, C, 3, 4e-5, KMAXD, KN0)
        aq3hi[i] = hi; wmax = max(wmax, hi - lo)
    return ygrid, aq3hi, wmax


def gate_code():
    """a case-(c) code at y = 55 deg in this gauge: four points on one great circle at 0, 42.0,
    84.4, 181.0 deg, labelled eta_1 = 42.0, eta_2 = 0, eta_3 = 84.4, eta_4 = 181.0 (so (1,2) = 42.0
    is the closest pair and (1,3) = 42.4 the closest cross pair); gaps <= 180 so 0 in conv;
    neighbour graph at 2y = 110 has edges 12 13 23 34 -- connected."""
    return np.array([math.radians(42.0), math.radians(42.4), math.pi, math.radians(139.0), math.pi, math.radians(55.0)])


def gate(q3x, q3y, q3z, nmc=4_000_000):
    """the gate carries its OWN Q_3 reference grid around the gate code's radius, so it is
    independent of the shard's slab (a shard whose slab does not contain the gate radius would
    otherwise read the out-of-grid sentinel 2.0 as the reference and abort -- which is what
    happened on 68 of 69 shards of the first sweep, recorded in r1m4read_logs/aborted_gate_run1)."""
    p = gate_code()
    h = np.full(6, 1e-6); lo = p - h; hi = p + h
    ygrid = np.array([lo[5] - 1e-9, p[5], hi[5] + 1e-9]); aq3hi = np.empty(3)
    for i, yy in enumerate(ygrid):
        C = np.empty((3, 2)); c0, c1 = cos_pt(float(yy)); C[:, 0] = c0; C[:, 1] = c1
        aq3hi[i] = union_area(q3x, q3y, q3z, C, 3, 4e-5, KMAXD, KN0)[1]
    code0, LB0, kw0 = test_box(lo, hi, q3x, q3y, q3z, ygrid, aq3hi, 0.0, 4e-5)
    code1, LB1, kw1 = test_box(lo, hi, q3x, q3y, q3z, ygrid, aq3hi, LB0 + 0.002, 4e-5)
    a, b, c, e, f, y = p
    E = np.array([[0, 0, 1.0], [math.sin(a), 0, math.cos(a)], [math.sin(b) * math.cos(c), math.sin(b) * math.sin(c), math.cos(b)],
                  [math.sin(e) * math.cos(f), math.sin(e) * math.sin(f), math.cos(e)]])
    t = math.sqrt(5.0 / 6.0); r = math.sqrt(1.0 / 6.0)
    Q3 = np.array([[r, 0, t], [-r / 2, r * math.sqrt(3) / 2, t], [-r / 2, -r * math.sqrt(3) / 2, t]])
    rng = np.random.default_rng(20260924)
    U = rng.standard_normal((nmc, 3)); U /= np.linalg.norm(U, axis=1, keepdims=True)
    dlt = ((U @ E.T).max(axis=1) >= math.cos(y)).astype(float) - ((U @ Q3.T).max(axis=1) >= math.cos(y)).astype(float)
    mc = dlt.mean() - 0.5 * (1 - math.cos(y)); se = dlt.std() / math.sqrt(nmc)
    ok = (code0 == 5) and (code1 == 0) and (LB1 < 0) and (LB0 <= mc + 5 * se)
    return ok, code0, LB0, code1, LB1, mc, se


def main():
    Y0d, Y1d = float(sys.argv[1]), float(sys.argv[2])
    maxdepth = int(sys.argv[3]) if len(sys.argv) > 3 else 80
    maxboxes = int(float(sys.argv[4])) if len(sys.argv) > 4 else 10 ** 15
    # slab as a SUPERSET of [Y0d, Y1d] degrees
    Y0 = dn(dn(Y0d * PI_LO) / 180.0); Y1 = up(up(Y1d * PI_HI) / 180.0)
    alo = GAMMA_LO; ahi = min(up(2.0 * Y1), PI_HI)
    print("# generator chain/r1m4read_bnb.py   CONTENT-HASH %s   (sha256[:16] over r1m4read_bnb.py + r1m4read_iv.py)" % content_hash())
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); grade: interval arithmetic (directed rounding by nextafter on IEEE + - * / sqrt; "
          "Taylor-with-remainder cos/sin; bisection acos); dossier chain/r1m4read_READ.md")
    print("# TESTED STATEMENT, IN WORDS: every box of (4-point gamma-code with 0 in conv, radius y) is either NOT case (c) or has a certified "
          "LOWER bound on M_2 = A_E(y) - A_Q3(y) - sigma_2(y) that is STRICTLY POSITIVE; PASS iff zero failures.")
    print("# HELD (rule 19): slab y in [%.12g, %.12g] rad (superset of [%s, %s] deg); a in [%.17g, %.17g] rad (GAMMA_LO, min(2 Y1, pi)); "
          "b,c,e in [0, PI_HI], f in [0, 2 PI_HI]; MAXDEPTH=%d; kernel tolerances %s (lambda units), kernel N0=%d maxdepth=%d; Q3 grid %d points; "
          "split = widest weighted side (c*max sin b, f*max sin e, y*%g); no guard constants."
          % (Y0, Y1, Y0d, Y1d, alo, ahi, maxdepth, list(TOLS), KN0, KMAXD, NG + 1, SPLITW[5]))
    q3x, q3y, q3z = IV.q3_iv()
    ok, c0, L0, c1, L1, mc, se = gate(q3x, q3y, q3z)
    print("# ORIENTATION GATE (tested inequality: LB > 0 discharges): gate code (great circle 0/42/84.4/181 deg, y=55): plant 0 -> code %d LB %+.6f ; "
          "FALSE reference +(LB+0.002) -> code %d LB %+.6f (must be 0 and negative) ; own MC ruler M_2 = %+.6f +- %.1e (LB must not exceed it by 5 s.e.) ; %s"
          % (c0, L0, c1, L1, mc, se, "PASS" if ok else "FAIL -- ABORT"))
    if not ok:
        sys.exit(3)
    t0 = time.time()
    ygrid, aq3hi, wmax = q3_grid(Y0, Y1, q3x, q3y, q3z)
    print("# Q3 reference grid: %d radii, A_hi(Q3) from %.9f to %.9f, max kernel width %.1e (%.1f s)" % (len(ygrid), aq3hi[0], aq3hi[-1], wmax, time.time() - t0))
    if alo >= ahi:
        print("# EMPTY a-range: VERDICT PASS (vacuous)")
        return
    lo0 = np.array([alo, 0.0, 0.0, 0.0, 0.0, Y0]); hi0 = np.array([ahi, PI_HI, PI_HI, PI_HI, 2.0 * PI_HI, Y1])
    stats = np.zeros(7, dtype=np.int64); tolstats = np.zeros(TOLS.shape[0], dtype=np.int64)
    MAXF = 50; fails = np.zeros((MAXF, 13)); YB = 10; lbmin = np.full(YB, np.inf)
    t0 = time.time()
    nf, maxd, left = run(lo0, hi0, q3x, q3y, q3z, ygrid, aq3hi, maxdepth, MAXF, fails, stats, tolstats, lbmin, YB, Y0, Y1, maxboxes)
    names = ["OPEN", "SEP", "CLOSE", "CONV", "NOTC", "MARGIN", "HEMI"]
    print("# boxes by discharge: " + ", ".join("%s=%d" % (names[i], stats[i]) for i in range(7)) + "  total=%d  maxdepth_reached=%d" % (stats.sum(), maxd))
    print("# kernel tolerance levels used (boxes tested at each): %s" % list(tolstats))
    print("# min certified LB among MARGIN-discharged boxes, per y-bin:")
    for b in range(YB):
        ya = Y0d + (Y1d - Y0d) * b / YB; yb = Y0d + (Y1d - Y0d) * (b + 1) / YB
        print("#   y in [%.3f, %.3f]: %s" % (ya, yb, ("%+.6e" % lbmin[b]) if np.isfinite(lbmin[b]) else "no MARGIN box"))
    print("FAILURES %d" % nf)
    for i in range(min(nf, MAXF)):
        print("  FAIL box lo(deg)=%s hi(deg)=%s LB=%+.3e" % (np.round(np.degrees(fails[i, :6]), 6), np.round(np.degrees(fails[i, 6:12]), 6), fails[i, 12]))
    if left:
        print("BUDGET EXHAUSTED after %d boxes with %d boxes still on the stack" % (maxboxes, left))
        print("VERDICT INCOMPLETE")
        return
    print("VERDICT %s" % ("PASS" if nf == 0 else "FAIL"))


if __name__ == "__main__":
    main()
