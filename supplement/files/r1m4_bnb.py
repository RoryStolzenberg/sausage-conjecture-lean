#!/usr/bin/env python3
r"""r1m4_bnb.py -- LANE R1M4.  Branch-and-bound over 4-point codes on S^2: the S^2 form of R1.

STATEMENT CHECKED (the "S^2 form", chain/r1m4_R1M4.md sec 2):  for every 4-point code E on S^2 with
pairwise angles >= gamma = arccos(3/4) and 0 in conv E, and every cap radius y in the slab [Y0, Y1],
EITHER the neighbour graph (pairs at angle < 2y) is DISCONNECTED -- cases (a)/(b') of
chain/r1prove1_R1.md sec 2, proved there at every dimension including S^2 --
OR   M_2(E, y) = A_E(y) - A_{Q_3}(y) - (1 - cos y)/2 > 0,
A_F(y) the area fraction of the union of the radius-y caps centred at F.

DOMAIN AND GAUGE.  Relabel so (eta_1, eta_2) is a CLOSEST pair; rotate so eta_1 = e_z and eta_2 =
(sin a, 0, cos a); reflect in the xz-plane so eta_3 = sph(b, c) has c in [0, pi]; eta_4 = sph(e, f).
Box = (a, b, c, e, f, y) in [gamma - GUARD_ANG, min(2 Y1, pi)] x [0, pi] x [0, pi] x [0, pi] x [0, 2 pi] x [Y0, Y1]
(a closest pair of a connected neighbour graph has angle < 2y <= 2 Y1).

A BOX IS DISCHARGED BY EXACTLY ONE OF (each valid for EVERY configuration and every y in the box;
delta_i >= the angular distance of eta_i from its mid-box value, from |db| + max sin(b) |dc| / 2
per half-width, plus GUARD_ANG; theta-bounds are mid-box angle -+ (delta_i + delta_j + GUARD_ANG)):
  SEP    some pair has theta_hi < gamma                       (not a gamma-code)
  CLOSE  theta_lo(1,2) > theta_hi(i,j) for some pair, or theta_lo(1,3) > theta_hi of one of
         (1,4), (2,3), (2,4)       (not in this gauge: (1,2) a closest pair, and (1,3) a closest
         pair between {1,2} and {3,4}; the relabellings 1<->2, 3<->4 preserve the first condition)
  CONV   (code 3) two cofactors of the 0-in-conv system have strictly opposite signs throughout
         (lambda_i ~ (-1)^i det(E without i); |d det| <= (1+2d_p)(1+2d_q)(1+2d_r) - 1)
  CONV-H (code 6) some u has angle(u, mid_i) + delta_i < pi/2 for every i: an open hemisphere
         holds every code of the box (the certificate that survives near-coplanar codes, where
         every cofactor is ~0; it dominates CONV in practice)                (0 not in conv)
  NOTC   the graph on pairs with theta_lo < 2 Y1(box) is disconnected   (cases (a)/(b') at every y)
  MARGIN LB = max(LB_S, LB_W) > 0, two valid lower bounds on M_2 = W_Q3(y) - W_E(y), where
         W_F = (sum of cap areas) - (union area) = int (N(u) - 1)_+ is the multiplicity excess:
         LB_S = A_lo(mid; radii y0 - delta_i) - [A_hi(Q_3; y1) + (1 - cos y1)/2]   (shrink: the
                small caps lie inside the true ones; the reference is increasing in y);
         LB_W = [3 (1 - cos y0)/2 - A_hi(Q_3; y0)] - [sum (1 - cos(y1 + delta_i))/2 - A_lo(mid;
                radii y1 + delta_i)]   (waste: (N - 1)_+ is monotone under containment and the
                grown caps contain the true ones; W_Q3 is increasing in y).
         LB_S pays for the EXPOSED boundary of the caps, LB_W only for the HIDDEN boundary.
         A_lo/A_hi = sixcap1_lib._s2_kernel (imported READ-ONLY, rule 2): closed-form Gauss-Bonnet
         with guards; an AMBIGUOUS instance (three reference points tried) returns the trivial bound.
Otherwise the box is split in half along the side of largest first-order effect (c weighted by
max sin b, f by max sin e, y by YW).  A box that reaches MAXDEPTH
undischarged is a FAILURE and is printed; the verdict is PASS only with zero failures.

ORIENTATION GATE (rule 19), every run: a 1e-6 box around gate_code() (a case-(c) code) must be
MARGIN-discharged at plant 0, must NOT be discharged when the reference is raised by LB + 0.002 (a
deliberately FALSE reference), and its LB must not exceed a Monte-Carlo M_2 by 5 s.e.; else ABORT.

Usage: python3 -u r1m4_bnb.py Y0deg Y1deg ALO_deg AHI_deg [MAXDEPTH [MAXBOXES [B0 B1 C0 C1 E0 E1 F0 F1]]]
       (degrees; the optional sub-box re-shards b, c, e, f; shards must PARTITION the domain)
       (a-range [ALO, AHI] is intersected with [gamma, min(2 Y1, pi)]; shards partition a and y)
"""
import os, sys, math, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from numba import njit
import sixcap1_lib as SC
from sixcap1_lib import _s2_kernel


def content_hash():
    h = hashlib.sha256()
    for p in ("r1m4_bnb.py",) + tuple(SC._HASHED):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


GAM = math.acos(0.75)
GUARD_ANG = 1e-7            # radians, on every angle / displacement bound (arccos conditioning)
GUARD_REF = 1e-9            # added to the reference side
YW = 3.0                    # split weight of the y side (HELD; affects tightness/time only, never validity)
EPS = np.array([SC.EPS_Q, SC.EPS_ANG, SC.EPS_IN, SC.EPS_ANTI, SC.EPS_FULL, SC.EPS_EMPTY, SC.GUARD_AREA, SC.AREA_TOL])
HELPERS = np.array([[0.3141592653, 0.7182818284, 0.6180339887],
                    [0.8660254037, -0.1414213562, 0.4795001221]])
REFPTS = np.array([[0.2672612419, 0.5345224838, 0.8017837257],
                   [-0.6337502134, 0.2951637412, 0.7150226393],
                   [0.4082482905, -0.8164965809, 0.4082482905]])
Q3 = np.linalg.cholesky(np.array([[1, .75, .75], [.75, 1, .75], [.75, .75, 1.0]]))


@njit(cache=True)
def frames(w):
    k = w.shape[0]
    e1 = np.empty((k, 3)); e2 = np.empty((k, 3))
    for i in range(k):
        for hh in range(2):
            h = HELPERS_NB[hh]
            dt = h[0] * w[i, 0] + h[1] * w[i, 1] + h[2] * w[i, 2]
            v0 = h[0] - dt * w[i, 0]; v1 = h[1] - dt * w[i, 1]; v2 = h[2] - dt * w[i, 2]
            n = math.sqrt(v0 * v0 + v1 * v1 + v2 * v2)
            if n > 0.1:
                break
        e1[i, 0] = v0 / n; e1[i, 1] = v1 / n; e1[i, 2] = v2 / n
        e2[i, 0] = w[i, 1] * e1[i, 2] - w[i, 2] * e1[i, 1]
        e2[i, 1] = w[i, 2] * e1[i, 0] - w[i, 0] * e1[i, 2]
        e2[i, 2] = w[i, 0] * e1[i, 1] - w[i, 1] * e1[i, 0]
    return e1, e2


HELPERS_NB = HELPERS


@njit(cache=True)
def union_bounds(w, C, eps):
    """(lo, hi) of the union area fraction for centres w (k x 3) and thresholds C (k,); tries three
    reference points and returns the tightest non-ambiguous enclosure (else the trivial one)."""
    e1, e2 = frames(w)
    Cm = C.reshape(1, -1).copy()
    lo = np.empty(1); hi = np.empty(1); amb = np.zeros(1, dtype=np.bool_)
    best_lo = -1.0; best_hi = 2.0; anyok = False
    for r in range(3):
        _s2_kernel(Cm, w, e1, e2, REFPTS_NB[r], eps[0], eps[1], eps[2], eps[3], eps[4], eps[5], eps[6], eps[7],
                   lo, hi, amb)
        if not amb[0]:
            return lo[0], hi[0], False
        if lo[0] > best_lo:
            best_lo = lo[0]; best_hi = hi[0]
    return best_lo, best_hi, True


REFPTS_NB = REFPTS / np.linalg.norm(REFPTS, axis=1)[:, None]


@njit(cache=True)
def centres(p):
    a, b, c, e, f = p[0], p[1], p[2], p[3], p[4]
    E = np.empty((4, 3))
    E[0, 0] = 0.0; E[0, 1] = 0.0; E[0, 2] = 1.0
    E[1, 0] = math.sin(a); E[1, 1] = 0.0; E[1, 2] = math.cos(a)
    E[2, 0] = math.sin(b) * math.cos(c); E[2, 1] = math.sin(b) * math.sin(c); E[2, 2] = math.cos(b)
    E[3, 0] = math.sin(e) * math.cos(f); E[3, 1] = math.sin(e) * math.sin(f); E[3, 2] = math.cos(e)
    return E


@njit(cache=True)
def maxsin(lo, hi):
    if lo <= 0.5 * math.pi <= hi:
        return 1.0
    return max(math.sin(lo), math.sin(hi))


@njit(cache=True)
def _hemi_ok(u0, u1, u2, E, dl, gang):
    n = math.sqrt(u0 * u0 + u1 * u1 + u2 * u2)
    if n < 1e-12:
        return False
    u0 /= n; u1 /= n; u2 /= n
    for i in range(4):
        g = u0 * E[i, 0] + u1 * E[i, 1] + u2 * E[i, 2]
        g = min(1.0, max(-1.0, g))
        if math.acos(g) + dl[i] + gang >= 0.5 * math.pi:
            return False
    return True


@njit(cache=True)
def hemisphere(E, dl, gang):
    if _hemi_ok(E[0, 0] + E[1, 0] + E[2, 0] + E[3, 0], E[0, 1] + E[1, 1] + E[2, 1] + E[3, 1],
                E[0, 2] + E[1, 2] + E[2, 2] + E[3, 2], E, dl, gang):
        return True
    for i in range(4):
        for j in range(i + 1, 4):
            if _hemi_ok(E[i, 0] + E[j, 0], E[i, 1] + E[j, 1], E[i, 2] + E[j, 2], E, dl, gang):
                return True
    for i in range(4):
        for j in range(i + 1, 4):
            for k in range(j + 1, 4):
                # circumcentre of the triple: the normal of the plane through the three points
                a0 = E[j, 0] - E[i, 0]; a1 = E[j, 1] - E[i, 1]; a2 = E[j, 2] - E[i, 2]
                b0 = E[k, 0] - E[i, 0]; b1 = E[k, 1] - E[i, 1]; b2 = E[k, 2] - E[i, 2]
                n0 = a1 * b2 - a2 * b1; n1 = a2 * b0 - a0 * b2; n2 = a0 * b1 - a1 * b0
                if _hemi_ok(n0, n1, n2, E, dl, gang) or _hemi_ok(-n0, -n1, -n2, E, dl, gang):
                    return True
    return False


@njit(cache=True)
def conv_cof(E, dl):
    """two cofactors D_i = (-1)^i det(E without eta_i) -- the barycentric coordinates of 0 up to a
    common factor -- have strictly opposite signs for every code in the box, so 0 is not in conv.
    |d det| <= (1 + 2 d_p)(1 + 2 d_q)(1 + 2 d_r) - 1 (chord <= angle; the factor 2 is slack)."""
    pos = False; neg = False
    for i in range(4):
        if i == 0:
            p, q, r = 1, 2, 3
        elif i == 1:
            p, q, r = 0, 2, 3
        elif i == 2:
            p, q, r = 0, 1, 3
        else:
            p, q, r = 0, 1, 2
        sg = 1.0 if i % 2 == 0 else -1.0
        D = sg * det3(E, p, q, r)
        W = (1 + 2 * dl[p]) * (1 + 2 * dl[q]) * (1 + 2 * dl[r]) - 1 + 1e-12
        if D - W > 0:
            pos = True
        if D + W < 0:
            neg = True
    return pos and neg


@njit(cache=True)
def det3(E, i, j, k):
    return (E[i, 0] * (E[j, 1] * E[k, 2] - E[j, 2] * E[k, 1])
            - E[i, 1] * (E[j, 0] * E[k, 2] - E[j, 2] * E[k, 0])
            + E[i, 2] * (E[j, 0] * E[k, 1] - E[j, 1] * E[k, 0]))


@njit(cache=True)
def ref_hi(y1, q3, eps):
    C = np.array([math.cos(y1)] * 3)
    lo, hi, amb = union_bounds(q3, C, eps)
    if amb:
        return 2.0
    return hi + 0.5 * (1.0 - math.cos(y1)) + GUARD_REF_NB


GUARD_REF_NB = GUARD_REF


@njit(cache=True)
def wq3_lo(y0, q3, eps):
    """certified LOWER bound on W_Q3(y0) = 3 sigma_2(y0) - A_Q3(y0)."""
    C = np.array([math.cos(y0)] * 3)
    lo, hi, amb = union_bounds(q3, C, eps)
    if amb:
        return -1.0
    return 1.5 * (1.0 - math.cos(y0)) - hi - GUARD_REF_NB


@njit(cache=True)
def test_box(lo, hi, q3, eps, gam, gang, plant):
    """returns (code, LB): code 0 = not discharged, 1 SEP, 2 CLOSE, 3 CONV (cofactors), 4 NOTC, 5 MARGIN,
    6 CONV-H (open hemisphere)."""
    mid = 0.5 * (lo + hi)
    E = centres(mid)
    dl = np.zeros(4)
    dl[1] = 0.5 * (hi[0] - lo[0]) + gang
    dl[2] = 0.5 * (hi[1] - lo[1]) + maxsin(lo[1], hi[1]) * 0.5 * (hi[2] - lo[2]) + gang
    dl[3] = 0.5 * (hi[3] - lo[3]) + maxsin(lo[3], hi[3]) * 0.5 * (hi[4] - lo[4]) + gang
    dl[0] = gang
    for i in range(4):
        for j in range(i + 1, 4):
            g = E[i, 0] * E[j, 0] + E[i, 1] * E[j, 1] + E[i, 2] * E[j, 2]
            if abs(g) > 1.0 - 1e-9:
                return 0, -1.0          # coincident/antipodal mid centres: never scored, split
    tlo = np.empty((4, 4)); thi = np.empty((4, 4))
    for i in range(4):
        for j in range(4):
            if i == j:
                tlo[i, j] = 0.0; thi[i, j] = 0.0
                continue
            g = E[i, 0] * E[j, 0] + E[i, 1] * E[j, 1] + E[i, 2] * E[j, 2]
            g = min(1.0, max(-1.0, g))
            t = math.acos(g)
            tlo[i, j] = t - dl[i] - dl[j] - gang
            thi[i, j] = t + dl[i] + dl[j] + gang
    # SEP
    for i in range(4):
        for j in range(i + 1, 4):
            if thi[i, j] < gam:
                return 1, 0.0
    # CLOSE: gauge (1,2) = a closest pair; then (1,3) = a closest pair between {1,2} and {3,4}
    for i in range(4):
        for j in range(i + 1, 4):
            if not (i == 0 and j == 1) and tlo[0, 1] > thi[i, j]:
                return 2, 0.0
    if tlo[0, 2] > thi[0, 3] or tlo[0, 2] > thi[1, 2] or tlo[0, 2] > thi[1, 3]:
        return 2, 0.0
    # CONV (code 3): the cofactor certificate; CONV-H (code 6): the open-hemisphere certificate,
    # robust where the first degenerates (near-coplanar codes, every cofactor ~0).
    if conv_cof(E, dl):
        return 3, 0.0
    if hemisphere(E, dl, gang):
        return 6, 0.0
    # NOTC
    y0 = lo[5]; y1 = hi[5]
    seen = np.zeros(4, dtype=np.bool_); seen[0] = True
    changed = True
    while changed:
        changed = False
        for i in range(4):
            if seen[i]:
                for j in range(4):
                    if not seen[j] and tlo[i, j] < 2 * y1:
                        seen[j] = True; changed = True
    if not (seen[0] and seen[1] and seen[2] and seen[3]):
        return 4, 0.0
    # MARGIN: two valid lower bounds on M_2(E, y) = A_E(y) - A_Q3(y) - sigma_2(y) = W_Q3(y) - W_E(y),
    # W_F = sum of cap areas - union area = the multiplicity excess int (N(u) - 1)_+; the larger is used.
    # (S) shrink: A_E(y) >= A(mid; radii y0 - delta_i), and A_Q3 + sigma_2 is increasing in y.
    # (W) waste:  W_E(y) <= W(mid; radii y1 + delta_i), because (N - 1)_+ is monotone under cap
    #     containment and cap(eta_i, y) is inside cap(mid_i, y1 + delta_i); and W_Q3 is increasing in y.
    LBS = -1.0
    C = np.empty(4)
    okS = True
    for i in range(4):
        r = y0 - dl[i]
        if r <= 0.0:
            okS = False
            break
        C[i] = math.cos(r)
    if okS:
        ulo, uhi, amb = union_bounds(E, C, eps)
        LBS = ulo - ref_hi(y1, q3, eps) - plant
    Cw = np.empty(4); sw = 0.0
    for i in range(4):
        R = min(y1 + dl[i], math.pi)     # a radius past pi is the whole sphere, never a wrapped cap
        Cw[i] = math.cos(R)
        sw += 0.5 * (1.0 - Cw[i])
    wlo, whi, ambw = union_bounds(E, Cw, eps)
    Wup = sw + 4.0 * GUARD_REF_NB - wlo
    LBW = wq3_lo(y0, q3, eps) - Wup - plant
    LB = max(LBS, LBW)
    if LB > 0.0:
        return 5, LB
    return 0, LB


@njit(cache=True)
def split_dim(lo, hi):
    """the side with the largest first-order effect on the centres / the radius: a, b, e at
    weight 1; c at max sin(b); f at max sin(e); y at weight YW."""
    k = 0; wbest = -1.0
    for t in range(6):
        wdt = hi[t] - lo[t]
        if t == 2:
            wdt *= maxsin(lo[1], hi[1])
        elif t == 4:
            wdt *= maxsin(lo[3], hi[3])
        elif t == 5:
            wdt *= YW
        if wdt > wbest:
            wbest = wdt; k = t
    return k


@njit(cache=True)
def run(lo0, hi0, q3, eps, gam, gang, plant, maxdepth, maxfail, fails, stats, lbmin_y, ybins, Y0, Y1, maxboxes):
    """DFS; stats[code] counts; fails rows = (box lo 6, box hi 6); lbmin_y[b] = min LB of
    MARGIN-discharged boxes whose y-mid falls in bin b."""
    SL = np.empty((maxdepth + 2, 6)); SH = np.empty((maxdepth + 2, 6)); SD = np.empty(maxdepth + 2, dtype=np.int64)
    top = 0
    SL[0] = lo0; SH[0] = hi0; SD[0] = 0; top = 1
    nf = 0; maxd = 0; nbox = 0
    while top > 0:
        if nbox >= maxboxes:
            return nf, maxd, top
        nbox += 1
        if nbox % 100000000 == 0:
            print("# progress: boxes", nbox, "stack", top, "fails", nf, "margin-discharged", stats[5])
        top -= 1
        lo = SL[top].copy(); hi = SH[top].copy(); dep = SD[top]
        if dep > maxd:
            maxd = dep
        code, LB = test_box(lo, hi, q3, eps, gam, gang, plant)
        stats[code] += 1
        if code == 5:
            b = int((0.5 * (lo[5] + hi[5]) - Y0) / (Y1 - Y0) * ybins)
            b = min(max(b, 0), ybins - 1)
            if LB < lbmin_y[b]:
                lbmin_y[b] = LB
            continue
        if code > 0:
            continue
        if dep >= maxdepth:
            if nf < maxfail:
                fails[nf, :6] = lo; fails[nf, 6:12] = hi; fails[nf, 12] = LB
            nf += 1
            continue
        k = split_dim(lo, hi)
        m = 0.5 * (lo[k] + hi[k])
        SL[top] = lo; SH[top] = hi; SH[top, k] = m; SD[top] = dep + 1; top += 1
        SL[top] = lo; SH[top] = hi; SL[top, k] = m; SD[top] = dep + 1; top += 1
    return nf, maxd, 0


def gate_code():
    """a case-(c) code at y = 55 deg in this file's gauge: four points on one great circle at
    positions A = 0, B = 42.0, C = 84.4, D = 181.0 deg, labelled eta_1 = B, eta_2 = A, eta_3 = C,
    eta_4 = D, so (1,2) = 42.0 is the closest pair and (1,3) = 42.4 the closest pair between {1,2}
    and {3,4}; the gaps 42.0, 42.4, 96.6, 179.0 are all <= 180 (0 in conv); the neighbour graph at
    2y = 110 deg has edges 12, 13, 23, 34 (connected)."""
    p = np.array([math.radians(42.0), math.radians(42.4), math.pi, math.radians(139.0), math.pi, math.radians(55.0)])
    return p, p


def gate(nmc=4_000_000):
    """ORIENTATION GATE + a kind-different ruler on one code.  (i) a tiny box around gate_code() must
    be MARGIN-discharged at plant 0 (its margin is positive); (ii) with the reference raised by
    LB + 0.002 -- a deliberately FALSE reference -- the same box must NOT be discharged; (iii) the
    certified LB must not exceed a Monte-Carlo estimate of M_2 at the code (n = nmc uniform points on
    S^2, fixed seed) by more than 5 standard errors."""
    _, p = gate_code()
    h = np.full(6, 1e-6)
    lo = p - h; hi = p + h
    code0, LB0 = test_box(lo, hi, Q3, EPS, GAM, GUARD_ANG, 0.0)
    code1, LB1 = test_box(lo, hi, Q3, EPS, GAM, GUARD_ANG, LB0 + 0.002)
    E = centres(p); y = p[5]
    rng = np.random.default_rng(20260924)
    U = rng.standard_normal((nmc, 3)); U /= np.linalg.norm(U, axis=1, keepdims=True)
    inE = (U @ E.T).max(axis=1) >= math.cos(y)
    inQ = (U @ Q3.T).max(axis=1) >= math.cos(y)
    dlt = inE.astype(float) - inQ.astype(float)
    mc = dlt.mean() - 0.5 * (1 - math.cos(y)); se = dlt.std() / math.sqrt(nmc)
    ok = (code0 == 5) and (code1 == 0) and (LB1 < 0) and (LB0 <= mc + 5 * se)
    return ok, code0, LB0, code1, LB1, mc, se


def main():
    Y0d, Y1d, ALOd, AHId = map(float, sys.argv[1:5])
    maxdepth = int(sys.argv[5]) if len(sys.argv) > 5 else 60
    maxboxes = int(float(sys.argv[6])) if len(sys.argv) > 6 else 10 ** 15
    Y0, Y1 = math.radians(Y0d), math.radians(Y1d)
    alo = max(GAM - GUARD_ANG, math.radians(ALOd)); ahi = min(2 * Y1, math.pi, math.radians(AHId))   # the a-domain starts a guard BELOW float gamma
    print("# generator chain/r1m4_bnb.py   CONTENT-HASH %s   (sha256[:16] over r1m4_bnb.py + %s)"
          % (content_hash(), " + ".join(SC._HASHED)))
    print("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit); grade: guard-based float with explicit error terms "
          "(the grade of sixcap1_lib's S^2 kernel per sixread1); dossier chain/r1m4_R1M4.md")
    print("# TESTED STATEMENT, IN WORDS: every box of (4-point gamma-code with 0 in conv, radius y) is either NOT case (c) "
          "or has a certified LOWER bound on M_2 = A_E(y) - A_Q3(y) - sigma_2(y) that is STRICTLY POSITIVE; PASS iff zero failures.")
    print("# HELD (rule 19): slab y in [%.9f, %.9f] deg; a in [%.9f, %.9f] deg; b,c,e in [0,180], f in [0,360] deg; "
          "MAXDEPTH=%d; GUARD_ANG=%.0e rad; GUARD_REF=%.0e; kernel eps %s; split = weighted widest side (c*max sin b, f*max sin e, y*%g)"
          % (Y0d, Y1d, math.degrees(alo), math.degrees(ahi), maxdepth, GUARD_ANG, GUARD_REF, list(EPS), YW))
    ok, c0, L0, c1, L1, mc, se = gate()
    print("# ORIENTATION GATE (tested inequality: LB > 0 discharges): gate code (4 points on a great circle, edges 12 13 23 34, y=55): "
          "plant 0 -> code %d LB %+.6f ; FALSE reference +(LB+0.002) -> code %d LB %+.6f (must be 0 and negative) ; "
          "MC ruler M_2 = %+.6f +- %.1e (LB must not exceed it by 5 s.e.) ; %s"
          % (c0, L0, c1, L1, mc, se, "PASS" if ok else "FAIL -- ABORT"))
    if not ok:
        sys.exit(3)
    if alo >= ahi:
        print("# EMPTY a-range in this slab (closest pair must be < 2 Y1): nothing to check; VERDICT PASS (vacuous)")
        return
    lo0 = np.array([alo, 0.0, 0.0, 0.0, 0.0, Y0]); hi0 = np.array([ahi, math.pi, math.pi, math.pi, 2 * math.pi, Y1])
    if len(sys.argv) > 7:
        # optional sub-box in (b, c, e, f), degrees, for re-sharding; clipped to the full domain
        bcef = [math.radians(float(v)) for v in sys.argv[7:15]]
        for t in range(4):
            lo0[1 + t] = max(lo0[1 + t], bcef[2 * t]); hi0[1 + t] = min(hi0[1 + t], bcef[2 * t + 1])
        print("# SUB-BOX (b, c, e, f) deg: %s" % " ".join("[%.9f, %.9f]" % (math.degrees(lo0[1 + t]), math.degrees(hi0[1 + t])) for t in range(4)))
        if np.any(lo0 >= hi0):
            print("# EMPTY sub-box: nothing to check; VERDICT PASS (vacuous)")
            return
    stats = np.zeros(7, dtype=np.int64)
    MAXF = 50
    fails = np.zeros((MAXF, 13))
    YB = 10
    lbmin = np.full(YB, np.inf)
    nf, maxd, left = run(lo0, hi0, Q3, EPS, GAM, GUARD_ANG, 0.0, maxdepth, MAXF, fails, stats, lbmin, YB, Y0, Y1, maxboxes)
    names = ["OPEN", "SEP", "CLOSE", "CONV", "NOTC", "MARGIN", "CONV-H"]
    print("# boxes by discharge: " + ", ".join("%s=%d" % (names[i], stats[i]) for i in range(7)) + "  total=%d  maxdepth_reached=%d" % (stats.sum(), maxd))
    print("# min certified LB among MARGIN-discharged boxes, per y-bin (rule 13: where the margin lives):")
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
