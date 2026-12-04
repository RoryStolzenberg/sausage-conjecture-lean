#!/usr/bin/env python3
r"""r1m5b_caplib3.py -- LANE R1M5B.  The S^2 intersection kernel with EXPLICIT DECISION MARGINS, a DERIVED error bound
under them, and a BRANCH-FREE fallback when any margin fails -- the kernel of the certified engine v3 (r1m5b_cert3.py).

STATUS: LIVE -- kernel of chain/r1m5b_FIX.md.  Meets chain/m5cread_READ.md sec 2.5 conditions 1-3 (derivation in the
FIX dossier sec 1, summarised here).  Precedent: sixcap1_lib (read by sixread1, sec 2f): every combinatorial predicate
decided with an explicit margin; an instance with any predicate inside its margin falls back to the trivial bound.

THE KERNEL (s2_inter3) is r1m5b_caplib.s2_inter's arithmetic, unchanged, plus a flag `clear`, True iff every decision
it made cleared its margin:
  radius-type (divisors):  sin(rho_i) >= ETA_R;  r * sin(rho_i) >= ETA_R (r = the other centre's component
                           orthogonal to c_i: centre separation, the kap divisor);
  angle-type:              |abs(kap) - 1| >= ETA_A (containment / disjointness / acos conditioning);
                           every arc-interval comparison (rr vs 0, 2pi, l0; rr + lj vs l0, 2pi, 2pi + l0) >= ETA_A;
                           every surviving arc's length >= ETA_A;  |abs(cv) - 1| >= ETA_A (exterior-angle acos).
ETA_A = 1e-4, ETA_R = 1e-2.  THE DERIVED BOUND (u = 2^-53): with the margins cleared, sin(rho) and r carry relative
errors <= u / ETA_R^2 + 20 u / ETA_R <= 1.2e-12; kap carries <= 1.5e-12 (|kap| < 1 where used); acos amplifies by
<= 1 / sqrt(ETA_A (2 - ETA_A)) <= 100, so every beta and exterior angle carries <= 1.5e-10 and <= 1.1e-9; every
endpoint / length <= 6e-10.  These are four to five orders below ETA_A, so EVERY decision the float computation
takes is the decision exact arithmetic takes on the same float inputs (labels consistent, so no vertex can be
dropped: m5cread's O(1) event needs two decisions of one geometric fact to disagree, i.e. a quantity within its
own error of a threshold).  The area sums <= 2k arc terms and <= 2k exterior angles: error <= 2k (6e-10 + 1.1e-9)
steradians <= 2.7e-8 sr (k = 4), i.e. <= 2.2e-9 normalised, under GUARD_A3 = 1e-8.
THE FALLBACK (any margin failed), BRANCH-FREE (m5cread condition 2): upper = the least cap's normalised area
min_i (1 - cr_i)/2 (the intersection lies inside every cap), lower = 0.
S^3 LENS (lens3): its one branch (y vs theta/2) is continuous with value 0 at the threshold, xB >= cos 55 deg
bounds the atan2 away from its singularity, and its absolute error is O(u) at every input -- the v1 guarded wrapper
stays (r1m5b_FIX.md sec 1.3).
"""
import math
import numpy as np
from numba import njit
from r1m5b_caplib import _frame

TWO_PI = 2.0 * math.pi
ETA_A = 1e-4
ETA_R = 1e-2
GUARD_A3 = 1e-8
GUARD_R3 = 1e-12
EPS_C3 = 1e-13


@njit(cache=True)
def s2_inter3(C, cr, k):
    """(area, clear): r1m5b_caplib.s2_inter's value computed with IDENTICAL arithmetic, and clear = True iff EVERY
    decision the computation made cleared its margin (module docstring).  Only a clear value may be used."""
    clear = True
    sr = np.empty(k)
    for i in range(k):
        sr[i] = math.sqrt(max(0.0, 1.0 - cr[i] * cr[i]))
        if sr[i] < ETA_R:
            clear = False
    curv = 0.0; ext2 = 0.0; narcs = 0
    S = np.empty(8); Lg = np.empty(8); J0 = np.empty(8, dtype=np.int64); J1 = np.empty(8, dtype=np.int64)
    S2 = np.empty(8); L2 = np.empty(8); K0 = np.empty(8, dtype=np.int64); K1 = np.empty(8, dtype=np.int64)
    for i in range(k):
        e1, e2 = _frame(C[i])
        full = True; nA = 0; dead = False
        for j in range(k):
            if j == i:
                continue
            cij = C[i, 0] * C[j, 0] + C[i, 1] * C[j, 1] + C[i, 2] * C[j, 2]
            a = e1[0] * C[j, 0] + e1[1] * C[j, 1] + e1[2] * C[j, 2]
            b = e2[0] * C[j, 0] + e2[1] * C[j, 1] + e2[2] * C[j, 2]
            r = math.sqrt(a * a + b * b)
            num = cr[j] - cr[i] * cij
            if r * sr[i] < ETA_R:
                clear = False
            if r * sr[i] < 1e-15:
                if num <= 0.0:
                    continue          # whole circle inside cap j
                dead = True; break
            kap = num / (sr[i] * r)
            if abs(abs(kap) - 1.0) < ETA_A:
                clear = False
            if kap <= -1.0:
                continue
            if kap >= 1.0:
                dead = True; break
            bet = math.acos(kap)
            ph = math.atan2(b, a)
            sj = ph - bet
            sj = sj - TWO_PI * math.floor(sj / TWO_PI)
            lj = 2.0 * bet
            if full:
                full = False
                nA = 1; S[0] = sj; Lg[0] = lj; J0[0] = j; J1[0] = j
                continue
            nB = 0
            for q in range(nA):
                s0 = S[q]; l0 = Lg[q]
                rr = sj - s0
                rr = rr - TWO_PI * math.floor(rr / TWO_PI)
                if min(rr, TWO_PI - rr, abs(rr - l0), abs(rr + lj - l0), abs(rr + lj - TWO_PI), abs(rr + lj - TWO_PI - l0)) < ETA_A:
                    clear = False
                if rr < l0:
                    e = rr + lj
                    if e < l0:
                        S2[nB] = s0 + rr; L2[nB] = lj; K0[nB] = j; K1[nB] = j
                    else:
                        S2[nB] = s0 + rr; L2[nB] = l0 - rr; K0[nB] = j; K1[nB] = J1[q]
                    nB += 1
                if rr + lj > TWO_PI:
                    e = rr + lj - TWO_PI
                    if e < l0:
                        S2[nB] = s0; L2[nB] = e; K0[nB] = J0[q]; K1[nB] = j
                    else:
                        S2[nB] = s0; L2[nB] = l0; K0[nB] = J0[q]; K1[nB] = J1[q]
                    nB += 1
            nA = nB
            for q in range(nB):
                S[q] = S2[q]; Lg[q] = L2[q]; J0[q] = K0[q]; J1[q] = K1[q]
            if nA == 0:
                dead = True; break
        if dead:
            continue
        if full:
            curv += TWO_PI * cr[i]; narcs += 1
            continue
        for q in range(nA):
            if abs(Lg[q]) < ETA_A:
                clear = False
            if Lg[q] <= 0.0:
                continue
            narcs += 1
            curv += Lg[q] * cr[i]
            for jj in (J0[q], J1[q]):
                cij = C[i, 0] * C[jj, 0] + C[i, 1] * C[jj, 1] + C[i, 2] * C[jj, 2]
                cv = (cij - cr[i] * cr[jj]) / (sr[i] * sr[jj])
                if abs(abs(cv) - 1.0) < ETA_A:
                    clear = False
                cv = min(1.0, max(-1.0, cv))
                ext2 += math.acos(cv)
    if narcs == 0:
        return 0.0, clear
    return max(0.0, TWO_PI - curv - 0.5 * ext2), clear




@njit(cache=True)
def s2_bound3(C, cr, k, up):
    """(value in steradians, fell_back).  Clear -> the kernel value (the caller guards it); not clear -> the branch-free
    trivial bound: upper = least cap area 2 pi (1 - cr_i), lower = 0."""
    A, clear = s2_inter3(C, cr, k)
    if clear:
        return A, False
    if up:
        m = TWO_PI * (1.0 - cr[0])
        for i in range(1, k):
            m = min(m, TWO_PI * (1.0 - cr[i]))
        return m, True
    return 0.0, True


@njit(cache=True)
def tri_kernel_bound3(X, y, up, cnt):
    """normalised S^2 triple-intersection bound at radius y (caps moved EPS_C3 in the safe direction).
    cnt[5] += 1 per call, cnt[4] += 1 per fallback."""
    cr = np.empty(3)
    c = math.cos(y)
    c = c - EPS_C3 if up else c + EPS_C3
    cnt[5] += 1
    if c >= 1.0:
        return GUARD_A3 if up else 0.0
    for i in range(3):
        cr[i] = c
    v, fb = s2_bound3(X, cr, 3, up)
    if fb:
        cnt[4] += 1
    v = v / (4.0 * math.pi)
    if up:
        return v * (1 + GUARD_R3) + GUARD_A3
    return max(0.0, v * (1 - GUARD_R3) - GUARD_A3)
