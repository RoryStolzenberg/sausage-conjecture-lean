#!/usr/bin/env python3
r"""simplexgen.py -- lane leansimplex (2026-10-09).  STATUS: LIVE.

The regular-simplex cap-union floor G_{S_p(gamma_0)}(x) = 1 - F_d^p(3/4, cos x) (paper
lem:simplex-rec at 3c39b2ca) as EXACT INTEGER TABLES in the shape the Lean checker
SausageLean/Simplex/Core.lean verifies cell by cell, plus the float pricing of the deferred
d <= 7 DP cells with that floor (through lean/cert-gen-small/dpgen.py, imported READ-ONLY).

The recursion, in the angle variable (nodes x_m = m pi / M, m = 0..M, the same grid at every level):

    F_n^k(rho, cos X) = 1 - k int_0^X F_{n-1}^{k-1}(rho/(1+rho), c cot x) C_n'(x) dx,
    c = sqrt((1-rho)/(1+rho)),   rho_j = 3/(4+3j),   c_j^2 = (1+3j)/(7+3j),

integrand non-increasing in x.  Level j = 0..p-1 has (n, k) = (d-j, p-j).  Two one-sided tables
per level are computed here (U_j >= F, L_j <= F at the nodes) so that the achieved WIDTH is
PRINTED; the kernel checks only the side the chain needs (U at even j, L at odd j; level 0
upper -> a lower bound on the floor).  Every operation below is the integer operation of
Core.lean (same rounding), so the emitted tables pass the checker by construction and the
re-verification `verify_*` here is the rule-19 orientation gate (planted errors must FAIL).

Scales: tables at 2^P (P = 64), running sums at 2^{2P}, floors handed to the DP at 2^PP (PP = 40,
dpgen's P).  Trig nodes by the angle-addition recurrence from one enclosure of (cos h, sin h),
h = pi/M; the Lean side re-derives (cos h, sin h), c_j and 1/pi from Cert/Dyadic + Cert/Fast and
checks CONTAINMENT in the shipped literals, so those three carry a few ulps of padding.

Usage:
  python3 -u simplexgen.py price <d> <k> --J <J> [--step 1] --M <M>      float pricing of one DP cell
  python3 -u simplexgen.py table <d> <p> --M <M>                        tables + widths + record ruler
  python3 -u simplexgen.py emit  <d> <k> --J <J> [--step 1] --M <M>      Lean modules (section 5)
"""
import argparse
import hashlib
import math
import os
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
SMALL = os.path.join(HERE, "..", "cert-gen-small")
sys.path.insert(0, SMALL)

P = 64
TWO_P = 1 << P
TWO_2P = 1 << (2 * P)
PP = 40
W = 1000          # cells per piece (one kernel declaration)
PAD = 64          # ulps of padding on the three Lean-recomputed constants
mp.mp.dps = 50


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(SMALL, "dpgen.py")):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ---- the integer interval arithmetic of Core.lean (identical rounding) -------------------------
def fdiv(n, d):
    return n // d                       # Python floor division == Int./ for d > 0


def cdiv(n, d):
    return -((-n) // d)


def iv_add(I, J):
    return (I[0] + J[0], I[1] + J[1])


def iv_sub(I, J):
    return (I[0] - J[1], I[1] - J[0])


def iv_ofint(n):
    return (n * TWO_P, n * TWO_P)


def iv_ofrat(num, den):
    return (fdiv(num * TWO_P, den), cdiv(num * TWO_P, den))


def iv_divnat(I, n):
    return (fdiv(I[0], n), cdiv(I[1], n))


def iv_scale(k, I):
    return (k * I[0], k * I[1])


def corners_lo(I, J):
    return min(I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1])


def corners_hi(I, J):
    return max(I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1])


def iv_mul(I, J):
    return (fdiv(corners_lo(I, J), TWO_P), cdiv(corners_hi(I, J), TWO_P))


def iv_pow(I, n):
    R = iv_ofint(1)
    for _ in range(n):
        R = iv_mul(R, I)
    return R


def capN(M, n, m, invPi, c, s):
    """C_n(m pi/M) from (cos, sin) enclosures and m/M -- Core.capN verbatim (same product order)."""
    if n == 2:
        return iv_ofrat(m, M)
    if n == 3:
        return iv_divnat(iv_sub(iv_ofint(1), c), 2)
    if n == 4:
        return iv_sub(iv_ofrat(m, M), iv_mul(iv_mul(s, c), invPi))
    if n == 5:
        c2 = iv_mul(c, c)
        return iv_divnat(iv_add(iv_sub(iv_ofint(2), iv_scale(3, c)), iv_mul(c2, c)), 4)
    if n == 6:
        sc = iv_mul(s, c)
        s2 = iv_mul(s, s)
        return iv_sub(iv_ofrat(m, M),
                      iv_divnat(iv_mul(iv_add(iv_scale(3, sc), iv_scale(2, iv_mul(s2, sc))), invPi), 3))
    if n == 7:
        c2 = iv_mul(c, c)
        c3 = iv_mul(c2, c)
        return iv_divnat(iv_sub(iv_add(iv_sub(iv_ofint(8), iv_scale(15, c)), iv_scale(10, c3)),
                                iv_scale(3, iv_mul(c3, c2))), 16)
    if 8 <= n <= 13:
        # Core.capN's arms 8..13: C_n = C_{n-2} - cos x sin^{n-3} x r_n from C_6 / C_7, subtracted in
        # increasing n (Simplex/CapForms.lean `capMeasure_step`); r_n = num/den, times 1/pi for even n
        R = capN(M, 6 if n % 2 == 0 else 7, m, invPi, c, s)
        for nn in range(8 if n % 2 == 0 else 9, n + 1, 2):
            R = iv_sub(R, cap_term(invPi, c, s, nn))
        return R
    raise ValueError(n)


CAP_STEP = {8: (8, 15, True), 9: (5, 32, False), 10: (16, 35, True), 11: (35, 256, False),
            12: (128, 315, True), 13: (63, 512, False)}


def cap_term(invPi, c, s, n):
    """Core.capTerm: num/den * cos x * sin^{n-3} x (* 1/pi for even n), outward."""
    num, den, even = CAP_STEP[n]
    t = iv_mul(c, iv_pow(s, n - 3))
    if even:
        t = iv_mul(t, invPi)
    return iv_divnat(iv_scale(num, t), den)


def mul_nn_lo(a, b):
    return a[0] * b[0] if b[0] >= 0 else a[1] * b[0]


def mul_nn_hi(a, b):
    return a[1] * b[1] if b[1] >= 0 else a[0] * b[1]


def lookup_le(cj, cr, cq, sq):
    return sq[0] > 0 and cj[0] >= 0 and mul_nn_hi(sq, cr) <= mul_nn_lo(cj, cq)


def lookup_ge(cj, cr, cq, sq):
    return sq[0] > 0 and cj[0] >= 0 and mul_nn_hi(cj, cq) <= mul_nn_lo(sq, cr)


# ---- the constants the Lean side recomputes (padded so that its enclosure is CONTAINED) --------
def padded(v):
    return (int(mp.floor(v * TWO_P)) - PAD, int(mp.ceil(v * TWO_P)) + PAD)


def trig_consts(M):
    h = mp.pi / M
    return padded(mp.cos(h)), padded(mp.sin(h))


def cj_const(j):
    return padded(mp.sqrt(mp.mpf(1 + 3 * j) / (7 + 3 * j)))


def invpi_const():
    return padded(1 / mp.pi)


# ---- the trig table ---------------------------------------------------------------------------
def trig_table(M, Ch, Sh):
    cos = [(TWO_P, TWO_P)]
    sin = [(0, 0)]
    for m in range(M):
        c, s = cos[m], sin[m]
        cos.append(iv_sub(iv_mul(c, Ch), iv_mul(s, Sh)))
        sin.append(iv_add(iv_mul(s, Ch), iv_mul(c, Sh)))
    return cos, sin


# ---- the levels -------------------------------------------------------------------------------
class Tables:
    """All tables of one cell (d, p) at grid M: trig, per level (U_j, L_j) and the pointer/sum
    columns of the side the kernel checks."""

    def __init__(self, d, p, M, verbose=True):
        assert 1 <= p <= d and d >= 3
        self.d, self.p, self.M = d, p, M
        self.Ch, self.Sh = trig_consts(M)
        self.invPi = invpi_const()
        self.cos, self.sin = trig_table(M, self.Ch, self.Sh)
        self.cj = [cj_const(j) for j in range(p)]
        self.U = [None] * p
        self.L = [None] * p
        self.A = [None] * p          # running sums of the kernel-checked side
        self.D = [None] * p          # pointer advances of the kernel-checked side
        self.cap = {}
        self.width = [None] * p
        for j in range(p - 1, -1, -1):
            n, k = d - j, p - j
            if k == 1:
                self.base(j, n)
            else:
                self.upper(j, n, k)
                self.lower(j, n, k)
            self.width[j] = max(self.U[j][m] - self.L[j][m] for m in range(M + 1)) / TWO_P
            if verbose:
                print("  level %d (n=%d k=%d): max width %.3e; U[M/4]=%.6f L[M/4]=%.6f"
                      % (j, n, k, self.width[j], self.U[j][M // 4] / TWO_P, self.L[j][M // 4] / TWO_P))
                sys.stdout.flush()

    def capn(self, n, m):
        key = (n, m)
        v = self.cap.get(key)
        if v is None:
            v = capN(self.M, n, m, self.invPi, self.cos[m], self.sin[m])
            self.cap[key] = v
        return v

    def base(self, j, n):
        M = self.M
        if n == 1:
            self.U[j] = [TWO_P] + [TWO_P // 2] * M
            self.L[j] = list(self.U[j])
        else:
            self.U[j] = [TWO_P - self.capn(n, m)[0] for m in range(M + 1)]
            self.L[j] = [TWO_P - self.capn(n, m)[1] for m in range(M + 1)]
        self.cap.clear()

    def upper(self, j, n, k):
        """U_j from L_{j+1}: cell m uses the lookup at the panel's RIGHT end x_{m+1}."""
        M, cj, Lk = self.M, self.cj[j], self.L[j + 1]
        U = [TWO_P]
        A = [0]
        D = []
        r = 0
        for m in range(M):
            cap0, cap1 = self.capn(n, m), self.capn(n, m + 1)
            muLo = max(0, cap1[0] - cap0[1])
            c1, s1 = self.cos[m + 1], self.sin[m + 1]
            # the smallest r >= previous with cos x_r <= c cot x_{m+1} certified
            rr = r
            while rr <= M and not lookup_le(cj, self.cos[rr], c1, s1):
                rr += 1
            if rr <= M:
                alpha = max(0, Lk[rr])
                D.append(rr - r)
                r = rr
            else:
                alpha = 0          # sigma below every node (x_{m+1} = pi): alpha = 0, r stays
                D.append(0)
            A1 = A[m] + alpha * muLo
            A.append(A1)
            U.append(max(0, cdiv(TWO_2P - k * A1, TWO_P)))
        self.U[j] = U
        if j % 2 == 0:
            self.A[j], self.D[j] = A, D

    def lower(self, j, n, k):
        """L_j from U_{j+1}: cell m uses the lookup at the panel's LEFT end x_m (beta = 1 at m = 0)."""
        M, cj, Uk = self.M, self.cj[j], self.U[j + 1]
        L = [TWO_P]
        B = [0]
        D = []
        r = 0
        for m in range(M):
            cap0, cap1 = self.capn(n, m), self.capn(n, m + 1)
            muHi = cap1[1] - cap0[0]
            cm, sm = self.cos[m], self.sin[m]
            beta = TWO_P
            rprev = r
            if m >= 1:
                # the largest r >= previous with cos x_r >= c cot x_m certified
                if lookup_ge(cj, self.cos[r], cm, sm):
                    while r + 1 <= M and lookup_ge(cj, self.cos[r + 1], cm, sm):
                        r += 1
                    beta = min(TWO_P, Uk[r])
            D.append(r - rprev)
            B1 = B[m] + beta * muHi
            B.append(B1)
            L.append(max(0, fdiv(TWO_2P - k * B1, TWO_P)))
        self.L[j] = L
        if j % 2 == 1:
            self.A[j], self.D[j] = B, D
        self.cap.clear()

    # ---- the floor at the DP nodes (level 0 is always an UPPER table) ----
    def floors(self, nodes, J):
        """fSub[i] at scale 2^PP with fSub * 2^(P-PP) <= 2^P - U_0[Q_i], Q_i = floor(m_i M / J)."""
        out = []
        for mi in nodes:
            Q = mi * self.M // J
            out.append((TWO_P - self.U[0][Q]) >> (P - PP))
        return out

    def G_bracket(self, x):
        """[lo, hi] enclosing G(x) = 1 - F(cos x) from the level-0 tables: U_0 at the node at or
        below x, L_0 at the node above (G non-decreasing in x)."""
        Q = int(math.floor(x * self.M / math.pi))
        Q = max(0, min(self.M, Q))
        Q1 = min(self.M, Q + 1)
        return 1 - self.U[0][Q] / TWO_P, 1 - self.L[0][Q1] / TWO_P


# ---- re-verification in the checker's own terms (rule 19: with planted errors) ---------------
def verify_trig(M, Ch, Sh, cos, sin):
    if cos[0] != (TWO_P, TWO_P) or sin[0] != (0, 0):
        return False
    for m in range(M):
        c1 = iv_sub(iv_mul(cos[m], Ch), iv_mul(sin[m], Sh))
        s1 = iv_add(iv_mul(sin[m], Ch), iv_mul(cos[m], Sh))
        if not (cos[m + 1][0] <= c1[0] and c1[1] <= cos[m + 1][1]
                and sin[m + 1][0] <= s1[0] and s1[1] <= sin[m + 1][1]):
            return False
    return True


def verify_level(T, upper, M, n, k, cj, invPi, cos, sin, Tk, A, D):
    """Core.levelWalk re-stated: True iff every cell passes."""
    if upper and not (TWO_P <= T[0]):
        return False
    if (not upper) and not (T[0] <= TWO_P):
        return False
    r = 0
    cap0 = capN(M, n, 0, invPi, cos[0], sin[0])
    for m in range(M):
        if D[m] < 0:
            return False
        r += D[m]
        if r > M:
            return False
        cap1 = capN(M, n, m + 1, invPi, cos[m + 1], sin[m + 1])
        if upper:
            muLo = max(0, cap1[0] - cap0[1])
            alpha = max(0, Tk[r]) if lookup_le(cj, cos[r], cos[m + 1], sin[m + 1]) else 0
            if not (A[m + 1] <= A[m] + alpha * muLo):
                return False
            if not (TWO_2P - k * A[m + 1] <= T[m + 1] * TWO_P):
                return False
        else:
            muHi = cap1[1] - cap0[0]
            beta = min(TWO_P, Tk[r]) if (m >= 1 and lookup_ge(cj, cos[r], cos[m], sin[m])) else TWO_P
            if not (A[m] + beta * muHi <= A[m + 1]):
                return False
            if not (T[m + 1] <= 0 or T[m + 1] * TWO_P <= TWO_2P - k * A[m + 1]):
                return False
        cap0 = cap1
    return True


def verify_base(T, upper, M, n, invPi, cos, sin):
    for m in range(M + 1):
        if n == 1:
            v = TWO_P if m == 0 else TWO_P // 2
            ok = (v <= T[m]) if upper else (T[m] <= v)
        else:
            cap = capN(M, n, m, invPi, cos[m], sin[m])
            ok = (TWO_P - cap[0] <= T[m]) if upper else (T[m] <= TWO_P - cap[1])
        if not ok:
            return False
    return True


def self_check(tb):
    """Verify every kernel-checked table, then plant one error per level and demand a FAIL."""
    d, p, M = tb.d, tb.p, tb.M
    assert verify_trig(M, tb.Ch, tb.Sh, tb.cos, tb.sin), "trig table does not verify"
    bad = list(tb.cos)
    bad[M // 2] = (bad[M // 2][0] + 1, bad[M // 2][1] - 1)
    assert not verify_trig(M, tb.Ch, tb.Sh, bad, tb.sin), "PLANT trig: not detected"
    report = ["trig: verified; plant (one node narrowed by 1 ulp) FAILED as required"]
    for j in range(p):
        n, k = d - j, p - j
        upper = (j % 2 == 0)
        T = tb.U[j] if upper else tb.L[j]
        if k == 1:
            assert verify_base(T, upper, M, n, tb.invPi, tb.cos, tb.sin), "base level %d" % j
            T2 = list(T)
            T2[M // 3] += (-1 if upper else 1)
            assert not verify_base(T2, upper, M, n, tb.invPi, tb.cos, tb.sin), "PLANT base"
            report.append("level %d base (n=%d): verified; plant (T moved 1 ulp the wrong way) FAILED" % (j, n))
        else:
            Tk = tb.L[j + 1] if upper else tb.U[j + 1]
            ok = verify_level(T, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], tb.D[j])
            assert ok, "level %d does not verify" % j
            T2 = list(T)
            T2[M // 3] += (-1 if upper else 1)
            assert not verify_level(T2, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], tb.D[j]), \
                "PLANT level %d T: not detected" % j
            D2 = list(tb.D[j])
            # a pointer moved one node too far at the first cell whose pointer is strictly inside
            mm = next((m for m in range(M) if 0 < sum(D2[:m + 1]) < M), None)
            if mm is not None:
                D2[mm] += (-1 if upper else 1)
                D2[mm + 1] -= (-1 if upper else 1)
                det = not verify_level(T, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], D2)
                report.append("level %d (n=%d k=%d): verified; plant T FAILED; plant pointer at cell %d %s"
                              % (j, n, k, mm, "FAILED as required" if det else "NOT detected (slack pointer: the moved pointer still certifies; the T plant is the discriminating one)"))
            else:
                report.append("level %d (n=%d k=%d): verified; plant T FAILED" % (j, n, k))
    return report


# ---- the record ruler (subcert1's two-sided enclosure at p = d) --------------------------------
def record_ruler(tb):
    import numpy as np
    path = os.path.join(HERE, "..", "..", "chain", "subcert1_qdfloor.npz")
    if not os.path.exists(path) or tb.p != tb.d or tb.d not in (5, 6, 7):
        return ["record ruler: not applicable (p != d or no record file)"]
    z = np.load(path)
    xg, glo, ghi = z["xg"], z["glo_d%d" % tb.d], z["ghi_d%d" % tb.d]
    worst_over, worst_mid, worst_w = 0.0, 0.0, 0.0
    cnt = 0
    for x, a, b in zip(xg, glo, ghi):
        lo, hi = tb.G_bracket(float(x))
        over = min(hi, b) - max(lo, a)          # overlap of the two enclosures (>= 0 wanted)
        worst_over = min(worst_over, over) if cnt else over
        mid = abs((lo + hi) / 2 - (a + b) / 2)
        w = max(hi - lo, 1e-300)
        worst_mid = max(worst_mid, mid / w)
        worst_w = max(worst_w, hi - lo)
        cnt += 1
    return ["record ruler (chain/subcert1_qdfloor.npz, glo/ghi_d%d, 1200 nodes; mine = [1-U_0(x_Q), 1-L_0(x_{Q+1})]"
            " with x_Q <= x < x_{Q+1}): min overlap %+.3e (want >= 0 -> %s); max |midpoint diff| = %.3f widths"
            " of mine; my max bracket width %.3e" % (tb.d, worst_over, "AGREE" if worst_over >= 0 else "DISAGREE",
                                                   worst_mid, worst_w)]


# ---- float pricing of a DP cell (dpgen read-only) ---------------------------------------------
def a_from_f(fam, f):
    a = []
    for i in range(fam.n + 1):
        ai = 0
        while fam.m[i] + ai + 1 <= fam.J and fam.Cbar[fam.m[i] + ai + 1][1] <= f[i]:
            ai += 1
        a.append(ai)
    return a


def dp_value(fam, r):
    Pt, _ = fam.dp(r)
    import dpgen as DG
    return (r["s"] + int(Pt[0][r["js"]]) - r["deltaHi"]) / float(DG.TWO_P) / float(DG.T_d(fam.d))


def price(d, k, J, step, M, tb=None):
    import dpgen as DG
    assert DG.P == PP
    p = min(k, d)
    eps = float(DG.eps_dp(d, k))
    fam = DG.Family(d, 2, J, step)
    r = fam.row(k, fw=True)
    f_fw = r["f"]
    if tb is None:
        tb = Tables(d, p, M)
    fsub = tb.floors(fam.m, J)
    cap = [fam.Cbar[min(fam.m[i] + r["c"][i], J)][1] for i in range(fam.n + 1)]  # Boole's ceiling
    out = {}
    for mode in ("FW only", "SUB only", "FW+SUB"):
        if mode == "FW only":
            f = list(f_fw)
        elif mode == "SUB only":
            f = [min(cap[i], max(0, fsub[i])) for i in range(fam.n + 1)]
            f[0] = 0
        else:
            f = [min(cap[i], max(f_fw[i], fsub[i])) for i in range(fam.n + 1)]
            f[0] = 0
        r2 = dict(r)
        r2["f"] = f
        r2["a"] = a_from_f(fam, f)
        out[mode] = dp_value(fam, r2) - (1 + eps)
    return fam, r, fsub, out


# ---- emission: data modules (int_list_def) + piece theorems (decide +kernel) -------------------
OUT = os.path.join(HERE, "rows")


def ints(xs):
    return " ".join(str(int(v)) for v in xs)


def pairs(xs):
    return " ".join("%d %d" % (a, b) for a, b in xs)


def chunks0(xs):
    """0-aligned chunks of W: xs[0..W-1], xs[W..2W-1], ... (the last may be shorter)."""
    return [xs[i:i + W] for i in range(0, len(xs), W)]


def pieces(M):
    """(q, m0, length) for the cells m0 .. m0 + length - 1, m0 = qW."""
    return [(q, q * W, min(W, M - q * W)) for q in range((M + W - 1) // W)]


def write(path, text):
    """Write `text` to `path` atomically -- unless the file already has the same content apart
    from its generator header line (the CONTENT-HASH), in which case it is left untouched, so that
    a built module is not invalidated by a generator edit that did not change it."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    def body(t):
        return "\n".join(l for l in t.split("\n") if "CONTENT-HASH" not in l)
    if os.path.exists(path):
        with open(path) as f:
            old = f.read()
        if body(old) == body(text):
            return path
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        f.write(text)
    os.replace(tmp, path)
    return path


def header(what, tb):
    return ("/-! Generated by the simplex-floor generator `simplexgen` (CONTENT-HASH %s): %s of the regular-simplex "
            "cap-union tables\n`D%dP%dM%d` (d = %d, p = %d, grid M = %d, scale 2^%d, pieces of %d cells; "
            "`lem:simplex-rec`). Do not edit. -/\n" % (content_hash(), what, tb.d, tb.p, tb.M, tb.d, tb.p, tb.M, P, W))


def cell_name(tb):
    return "D%dP%dM%d" % (tb.d, tb.p, tb.M)


def iv_lit(I):
    return "(%d, %d)" % I


def st_lit(tb, n, m, A, r):
    return "⟨⟨%d, %s, %s⟩, %s, %d, %d⟩" % (m, iv_lit(tb.cos[m]), iv_lit(tb.sin[m]),
                                          iv_lit(capN(tb.M, n, m, tb.invPi, tb.cos[m], tb.sin[m])), A, r)


def emit_trig(tb, outdir):
    name = cell_name(tb)
    s = ["import SausageLean.Simplex.Core\nimport SausageLean.Small.IntLit\n", header("the trig table", tb),
         "namespace Sausage.Simplex.Data.%s\nopen Sausage.Simplex.Core\n" % name,
         "def P : Nat := %d\ndef M : Nat := %d\ndef W : Nat := %d\n" % (P, tb.M, W),
         "def Ch : IV := %s\ndef Sh : IV := %s\ndef invPi : IV := %s\n" % (iv_lit(tb.Ch), iv_lit(tb.Sh), iv_lit(tb.invPi))]
    cc, sc = chunks0(tb.cos), chunks0(tb.sin)
    for q, c in enumerate(cc):
        s.append('int_pair_list_def cos_c%d := "%s"' % (q, pairs(c)))
    for q, c in enumerate(sc):
        s.append('int_pair_list_def sin_c%d := "%s"' % (q, pairs(c)))
    s.append("noncomputable def cosC : List (List IV) := [%s]" % ", ".join("cos_c%d" % q for q in range(len(cc))))
    s.append("noncomputable def sinC : List (List IV) := [%s]" % ", ".join("sin_c%d" % q for q in range(len(sc))))
    # the piece start nodes of the trig walk (q W for q = 0 .. Q)
    nds = []
    for q, m0, ln in pieces(tb.M):
        nds.append("⟨%d, %s, %s⟩" % (m0, iv_lit(tb.cos[m0]), iv_lit(tb.sin[m0])))
    nds.append("⟨%d, %s, %s⟩" % (tb.M, iv_lit(tb.cos[tb.M]), iv_lit(tb.sin[tb.M])))
    s.append("def nds : List Node := [%s]" % ", ".join(nds))
    s.append("\nend Sausage.Simplex.Data.%s\n" % name)
    return write(os.path.join(outdir, "SimplexData", name + "_trig.lean"), "\n".join(s))


def emit_level_data(tb, j, outdir):
    name = cell_name(tb)
    n, k = tb.d - j, tb.p - j
    upper = (j % 2 == 0)
    T = tb.U[j] if upper else tb.L[j]
    s = ["import SausageLean.Simplex.Core\nimport SausageLean.Small.IntLit\n", header("level %d (n = %d, k = %d)" % (j, n, k), tb),
         "namespace Sausage.Simplex.Data.%s.L%d\nopen Sausage.Simplex.Core\n" % (name, j),
         "def n : Nat := %d\ndef k : Nat := %d\ndef upper : Bool := %s\n" % (n, k, "true" if upper else "false")]
    tc = chunks0(T)
    for q, c in enumerate(tc):
        s.append('int_list_def t_c%d := "%s"' % (q, ints(c)))
    s.append("noncomputable def T : List (List Int) := [%s]" % ", ".join("t_c%d" % q for q in range(len(tc))))
    if k >= 2:
        A, D = tb.A[j], tb.D[j]
        s.append("def cj : IV := %s\ndef par : Par := ⟨%d, %d, %d, %d, cj, %s⟩" % (iv_lit(tb.cj[j]), P, tb.M, n, k, iv_lit(tb.invPi)))
        for q, m0, ln in pieces(tb.M):
            s.append('int_list_def a_p%d := "%s"' % (q, ints(A[m0 + 1:m0 + ln + 1])))
            s.append('int_list_def d_p%d := "%s"' % (q, ints(D[m0:m0 + ln])))
        s.append("noncomputable def aLL : List (List Int) := [%s]" % ", ".join("a_p%d" % q for q, _, _ in pieces(tb.M)))
        s.append("noncomputable def dLL : List (List Int) := [%s]" % ", ".join("d_p%d" % q for q, _, _ in pieces(tb.M)))
        r = 0
        sts = [st_lit(tb, n, 0, 0, 0)]
        for q, m0, ln in pieces(tb.M):
            r += sum(D[m0:m0 + ln])
            sts.append(st_lit(tb, n, m0 + ln, A[m0 + ln], r))
        for q, lit in enumerate(sts):
            s.append("def st%d : St := %s" % (q, lit))
        s.append("def stsL : List St := [%s]" % ", ".join("st%d" % q for q in range(len(sts))))
    s.append("\nend Sausage.Simplex.Data.%s.L%d\n" % (name, j))
    return write(os.path.join(outdir, "SimplexData", "%s_L%d.lean" % (name, j)), "\n".join(s))


def emit_level_chk(tb, j, outdir):
    """The piece theorems of level j: every slice is `take W` of the `dropChunked` suffix."""
    name = cell_name(tb)
    n, k = tb.d - j, tb.p - j
    upper = (j % 2 == 0)
    T = tb.U[j] if upper else tb.L[j]
    imports = ["SimplexData.%s_trig" % name, "SimplexData.%s_L%d" % (name, j)]
    if k >= 2:
        imports.append("SimplexData.%s_L%d" % (name, j + 1))
    s = ["\n".join("import " + i for i in imports) + "\n", header("the piece theorems of level %d" % j, tb),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Chk.%s.L%d\n"
         "open Sausage.Simplex.Core Sausage.Simplex.Data.%s Sausage.Simplex.Data.%s.L%d\n" % (name, j, name, name, j)]
    up = "true" if upper else "false"
    if k >= 2:
        s.append("theorem head : levelHead P %s %d = true := by decide +kernel" % (up, T[0]))
        for q, m0, ln in pieces(tb.M):
            s.append("theorem p%d : levelPiece par %s W Sausage.Simplex.Data.%s.L%d.T cosC st%d "
                     "((dropChunked T W %d).take W) a_p%d d_p%d ((dropChunked cosC W %d).take W) "
                     "((dropChunked sinC W %d).take W) = some st%d := by decide +kernel"
                     % (q, up, name, j + 1, q, m0 + 1, q, q, m0 + 1, m0 + 1, q + 1))
    else:
        for q, m0, ln in pieces(tb.M + 1):
            end = min((q + 1) * W, tb.M + 1)
            if n == 1:
                s.append("theorem p%d : baseWalkOne P %s %d ((dropChunked T W %d).take W) = some %d := by decide +kernel"
                         % (q, up, m0, m0, end))
            else:
                s.append("theorem p%d : baseWalk P M %d invPi %s %d ((dropChunked T W %d).take W) "
                         "((dropChunked cosC W %d).take W) ((dropChunked sinC W %d).take W) = some %d := by decide +kernel"
                         % (q, n, up, m0, m0, m0, m0, end))
    s.append("\nend Sausage.Simplex.Chk.%s.L%d\n" % (name, j))
    return write(os.path.join(outdir, "SimplexChk", "%s_L%d.lean" % (name, j)), "\n".join(s))


def emit_trig_chk(tb, outdir):
    name = cell_name(tb)
    s = ["import SimplexData.%s_trig\n" % name, header("the trig-table piece theorems", tb),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Chk.%s.Trig\n"
         "open Sausage.Simplex.Core Sausage.Simplex.Data.%s\n" % (name, name),
         "theorem head : trigHead P %s %s = true := by decide +kernel" % (iv_lit(tb.cos[0]), iv_lit(tb.sin[0]))]
    for q, m0, ln in pieces(tb.M):
        s.append("theorem p%d : trigWalk P Ch Sh ⟨%d, %s, %s⟩ ((dropChunked cosC W %d).take W) "
                 "((dropChunked sinC W %d).take W) = some ⟨%d, %s, %s⟩ := by decide +kernel"
                 % (q, m0, iv_lit(tb.cos[m0]), iv_lit(tb.sin[m0]), m0 + 1, m0 + 1,
                    m0 + ln, iv_lit(tb.cos[m0 + ln]), iv_lit(tb.sin[m0 + ln])))
    s.append("\nend Sausage.Simplex.Chk.%s.Trig\n" % name)
    return write(os.path.join(outdir, "SimplexChk", name + "_trig.lean"), "\n".join(s))


def match_pieces(Q, prefix):
    """`fun q hq => match q, hq with | 0, _ => p0 | ... | n + Q, h => absurd h (by omega)`."""
    arms = "".join("\n    | %d, _ => %s.p%d" % (q, prefix, q) for q in range(Q))
    return "(fun q hq => match q, hq with%s\n    | n + %d, h => absurd h (by omega))" % (arms, Q)


def emit_glue(tb, outdir):
    """The cell's assembly: trig table, the levels from the base up, `upper0 : UpperTab … (cos γ₀)`."""
    name = cell_name(tb)
    d, p, M = tb.d, tb.p, tb.M
    Qn = len(pieces(M))
    Qb = len(pieces(M + 1))
    imports = ["SausageLean.Simplex.Sound", "SausageLean.Simplex.Glue", "SausageLean.Simplex.Floor",
               "SimplexData.%s_trig" % name, "SimplexChk.%s_trig" % name]
    for j in range(p):
        imports += ["SimplexData.%s_L%d" % (name, j), "SimplexChk.%s_L%d" % (name, j)]
    s = ["\n".join("import " + i for i in imports) + "\n", header("the assembly of the cell", tb),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Cell.%s\n"
         "open Sausage.Simplex Sausage.Simplex.Core Sausage.Simplex.Data.%s\n" % (name, name),
         "theorem hM : 0 < M := by decide\ntheorem hW : 0 < W := by decide",
         "theorem hMW : M + 1 ≤ %d * W := by decide\ntheorem hMW' : M ≤ %d * W := by decide" % (Qb, Qn),
         "theorem shape_cos : ChunkShape W cosC := ⟨by decide +kernel, by decide +kernel⟩",
         "theorem shape_sin : ChunkShape W sinC := ⟨by decide +kernel, by decide +kernel⟩",
         "theorem len_cos : cosC.flatten.length = M + 1 := by decide +kernel",
         "theorem len_sin : sinC.flatten.length = M + 1 := by decide +kernel",
         "theorem hCh : Mem P Ch (Real.cos (Real.pi / M)) := mem_Ch hM 3 (by decide +kernel)",
         "theorem hSh : Mem P Sh (Real.sin (Real.pi / M)) := mem_Sh hM 3 (by decide +kernel)",
         "theorem hinvPi : Mem P invPi (1 / Real.pi) := mem_invPi (by decide +kernel) (by decide +kernel)",
         "theorem trig_walk : trigWalk P Ch Sh (nds.getD 0 ⟨0, (0, 0), (0, 0)⟩) ((cosC.flatten.drop 1).take (%d * W))\n"
         "    ((sinC.flatten.drop 1).take (%d * W)) = some (nds.getD %d ⟨0, (0, 0), (0, 0)⟩) :=\n"
         "  (trigWalk_of_pieces P Ch Sh hW shape_cos shape_sin (fun q => nds.getD q ⟨0, (0, 0), (0, 0)⟩) %d\n"
         "    %s).1" % (Qn, Qn, Qn, Qn, match_pieces(Qn, "Sausage.Simplex.Chk.%s.Trig" % name)),
         "theorem trig_head : trigHead P (cosC.flatten.getD 0 (0, 0)) (sinC.flatten.getD 0 (0, 0)) = true := by\n"
         "  decide +kernel\n"
         "theorem nd0_eq : nds.getD 0 ⟨0, (0, 0), (0, 0)⟩ = ⟨0, cosC.flatten.getD 0 (0, 0), sinC.flatten.getD 0 (0, 0)⟩ := by\n"
         "  decide +kernel",
         "theorem trig_tab : TrigTab P M cosC.flatten sinC.flatten := by\n"
         "  have h := trig_walk\n"
         "  rw [List.take_of_length_le (by rw [List.length_drop, len_cos]; have := hMW'; omega),\n"
         "    List.take_of_length_le (by rw [List.length_drop, len_sin]; have := hMW'; omega)] at h\n"
         "  exact trig_sound_of_walk hM hCh hSh len_cos trig_head nd0_eq h"]
    for j in range(p - 1, -1, -1):
        n, k = d - j, p - j
        upper = (j % 2 == 0)
        up = "true" if upper else "false"
        pred = "UpperTab" if upper else "LowerTab"
        Dj = "Sausage.Simplex.Data.%s.L%d" % (name, j)
        Cj = "Sausage.Simplex.Chk.%s.L%d" % (name, j)
        s.append("theorem shape_T%d : ChunkShape W %s.T := ⟨by decide +kernel, by decide +kernel⟩" % (j, Dj))
        s.append("theorem len_T%d : %s.T.flatten.length = M + 1 := by decide +kernel" % (j, Dj))
        if k == 1:
            if n == 1:
                s.append("theorem walk%d : baseWalkOne P %s 0 (%s.T.flatten.take (%d * W)) = some (min (%d * W) (M + 1)) :=\n"
                         "  baseWalkOne_of_pieces P %s hW shape_T%d len_T%d %d %s"
                         % (j, up, Dj, Qb, Qb, up, j, j, Qb, match_pieces(Qb, Cj)))
                s.append("theorem tab%d : %s P M 1 1 (rhoJ %d) %s.T.flatten := by\n"
                         "  have h := walk%d\n"
                         "  rw [List.take_of_length_le (by rw [len_T%d]; have := hMW; omega), Nat.min_eq_right (by have := hMW; omega)] at h\n"
                         "  exact (base_one_sound (P := P) (M := M) (Tf := %s.T.flatten) hM (by decide) %s len_T%d h).%s rfl"
                         % (j, pred, j, Dj, j, j, Dj, up, j, "1" if upper else "2"))
            else:
                s.append("theorem walk%d : baseWalk P M %d invPi %s 0 (%s.T.flatten.take (%d * W)) (cosC.flatten.take (%d * W))\n"
                         "    (sinC.flatten.take (%d * W)) = some (min (%d * W) (M + 1)) :=\n"
                         "  (baseWalk_of_pieces P M %d invPi %s hW shape_T%d shape_cos shape_sin len_T%d %d %s).1"
                         % (j, n, up, Dj, Qb, Qb, Qb, Qb, n, up, j, j, Qb, match_pieces(Qb, Cj)))
                s.append("theorem tab%d : %s P M %d 1 (rhoJ %d) %s.T.flatten := by\n"
                         "  have h := walk%d\n"
                         "  rw [List.take_of_length_le (by rw [len_T%d]; have := hMW; omega), List.take_of_length_le (by rw [len_cos]; have := hMW; omega),\n"
                         "    List.take_of_length_le (by rw [len_sin]; have := hMW; omega), Nat.min_eq_right (by have := hMW; omega)] at h\n"
                         "  exact (base_two_sound (P := P) (M := M) (cosF := cosC.flatten) (sinF := sinC.flatten) (Tf := %s.T.flatten) hM (by decide) (by decide) hinvPi trig_tab %s len_T%d h).%s rfl"
                         % (j, pred, n, j, Dj, j, j, Dj, up, j, "1" if upper else "2"))
        else:
            Dj1 = "Sausage.Simplex.Data.%s.L%d" % (name, j + 1)
            nxt = "LowerTab" if upper else "UpperTab"
            thm = "level_upper_sound" if upper else "level_lower_sound"
            s.append("theorem walk%d : levelWalk %s.par %s (%s.stsL.getD 0 %s.st0) ((%s.T.flatten.drop 1).take (%d * W))\n"
                     "    (flatPieces (fun q => %s.aLL.getD q []) %d) (flatPieces (fun q => %s.dLL.getD q []) %d)\n"
                     "    ((cosC.flatten.drop 1).take (%d * W)) ((sinC.flatten.drop 1).take (%d * W)) %s.T.flatten cosC.flatten =\n"
                     "    some (%s.stsL.getD %d %s.st0) :=\n"
                     "  (levelWalk_of_pieces %s.par %s hW shape_T%d shape_T%d shape_cos shape_sin (fun q => %s.stsL.getD q %s.st0)\n"
                     "    (fun q => %s.aLL.getD q []) (fun q => %s.dLL.getD q []) rfl %d %s).1"
                     % (j, Dj, up, Dj, Dj, Dj, Qn, Dj, Qn, Dj, Qn, Qn, Qn, Dj1, Dj, Qn, Dj,
                        Dj, up, j, j + 1, Dj, Dj, Dj, Dj, Qn, match_pieces(Qn, Cj)))
            s.append("theorem head%d : levelHead P %s (%s.T.flatten.getD 0 0) = true := by decide +kernel\n"
                     "theorem st0_%d : %s.stsL.getD 0 %s.st0 = ⟨⟨0, cosC.flatten.getD 0 (0, 0), sinC.flatten.getD 0 (0, 0)⟩,\n"
                     "    capN %s.par.p %s.par.M %s.par.n 0 %s.par.invPi (cosC.flatten.getD 0 (0, 0)) (sinC.flatten.getD 0 (0, 0)),\n"
                     "    0, 0⟩ := by decide +kernel" % (j, up, Dj, j, Dj, Dj, Dj, Dj, Dj, Dj))
            s.append("theorem tab%d : %s P M %d %d (rhoJ %d) %s.T.flatten := by\n"
                     "  have h := walk%d\n"
                     "  rw [List.take_of_length_le (by rw [List.length_drop, len_T%d]; have := hMW'; omega),\n"
                     "    List.take_of_length_le (by rw [List.length_drop, len_cos]; have := hMW'; omega),\n"
                     "    List.take_of_length_le (by rw [List.length_drop, len_sin]; have := hMW'; omega)] at h\n"
                     "  have hnext : %s P M %d %d (rhoJ %d / (1 + rhoJ %d)) %s.T.flatten := by\n"
                     "    rw [rhoJ_succ]; exact tab%d\n"
                     "  exact %s (n := %d) (k := %d) (P := P) (M := M) (par := %s.par) (cosF := cosC.flatten) (sinF := sinC.flatten)\n"
                     "    (%s := %s.T.flatten) (Tf := %s.T.flatten) hM (by decide) (rhoJ_pos %d) (rhoJ_lt_one %d) ⟨rfl, rfl, rfl, rfl⟩\n"
                     "    (by decide) (mem_cj %d (by decide +kernel)) hinvPi trig_tab hnext len_T%d len_T%d head%d st0_%d h"
                     % (j, pred, n, k, j, Dj, j, j, nxt, n - 1, k - 1, j, j, Dj1, j + 1,
                        thm, n - 1, k - 1, Dj, "Lf" if upper else "Uf", Dj1, Dj, j, j, j, j + 1, j, j, j))
    s.append("/-- The level-`0` table bounds `F_d^p(cos γ₀, cos x_m)` from above at every grid node. -/\n"
             "theorem upper0 : UpperTab P M %d %d (Real.cos gamma0) Sausage.Simplex.Data.%s.L0.T.flatten := by\n"
             "  rw [← rhoJ_zero]; exact tab0" % (d, p, name))
    s.append("\nend Sausage.Simplex.Cell.%s\n" % name)
    return write(os.path.join(outdir, "SimplexChk", name + "_glue.lean"), "\n".join(s))


def emit_tables(tb, outdir=OUT):
    out = [emit_trig(tb, outdir), emit_trig_chk(tb, outdir)]
    for j in range(tb.p):
        out.append(emit_level_data(tb, j, outdir))
        out.append(emit_level_chk(tb, j, outdir))
    out.append(emit_glue(tb, outdir))
    return out


# ---- the DP row with this floor (no FW): data module (cheap-literal form) + semantic module ------
def nat_list(xs):
    return "[" + ", ".join(str(int(v)) for v in xs) + "]"


def row_header(what, fam, k):
    return ("/-! Generated by the simplex-floor generator `simplexgen` (CONTENT-HASH %s): %s of the DP row d = %d, "
            "k = %d of family `%s`\n(`lem:dp-bounds`), with the regular-simplex floor of `lem:sub` and no Theorem FW "
            "floor. Do not edit. -/\n" % (content_hash(), what, fam.d, k, fam.name))


def emit_row_data(fam, r, Pt, St, outdir):
    """`SimplexRow.R_<fam>_K<k>`: the `DPCert` of the row in the `int_list_def` form, its band theorems
    and `dpCheck_ok` (the declarations of the small-arity DP rows, under this lane's namespace)."""
    import dpgen as DG
    name = "R_%s_K%d" % (fam.name, r["k"])
    n, J = fam.n, fam.J
    lastInD = "true" if r["inD"][n] else "false"
    s = ["import SausageLean.Small.DPRowCheck\nimport SausageLean.Small.IntLit\nimport DPFam.%s\n" % fam.name,
         row_header("the certificate", fam, r["k"]),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Row.%s\nopen Sausage.Small.DP Sausage.Small.DP.Fam.%s\n"
         % (name, fam.name),
         "def k : Nat := %d\ndef js : Nat := %d\ndef sL : Int := %d\ndef deltaHi : Int := %d\n"
         "def target : Int := %d\n" % (r["k"], r["js"], r["s"], r["deltaHi"], r["target"]),
         "noncomputable def aL : List Nat := %s\nnoncomputable def ML : List Nat := %s"
         % (nat_list(r["a"]), nat_list(r["M"])),
         'int_list_def gL := "%s"\nint_list_def fL := "%s"' % (ints(r["g"]), ints(r["f"]))]
    for i in range(n):
        s.append('int_list_def P%d := "%s"' % (i, ints(Pt[i])))
        if i < n - 1:
            s.append('int_list_def S%d := "%s"' % (i, ints(St[i])))
    for i in range(n):
        s.append("noncomputable def B%d : Band := ⟨%d, bandG Cbar %d, P%d, %s, %d, %d, %s⟩"
                 % (i, fam.b[i], fam.m[i], i, ("S%d" % i) if i < n - 1 else "[]", r["a"][i], r["c"][i],
                    "true" if r["inD"][i] else "false"))
    s.append("noncomputable def cert : DPCert := ⟨%d, %d, js, sL, deltaHi, target, [%s], %s⟩"
             % (DG.P, J, ", ".join("B%d" % i for i in range(n)), lastInD))
    s.append("def tp : Int := ((2 ^ %d : Nat) : Int)" % DG.P)
    for i in range(n - 1):
        s.append("theorem w%d : cellsFull tp B%d.b B%d.a B%d.c B%d.inD 0 B%d.G B%d.P B%d.S B%d.G B%d.P = true := by\n"
                 "  decide +kernel" % (i, i, i + 1, i + 1, i + 1, i, i, i, i + 1, i + 1))
    s.append("theorem wEnd : cellsEnd tp B%d.b %s B%d.G B%d.P = true := by\n  decide +kernel"
             % (n - 1, lastInD, n - 1, n - 1))
    s.append("theorem walk_ok : walk tp %s B0 [%s] = true := by"
             % (lastInD, ", ".join("B%d" % i for i in range(1, n))))
    for i in range(n - 1):
        s.append("  refine (walk_cons_iff ..).2 ⟨w%d, ?_⟩" % i)
    s.append("  exact wEnd")
    s.append("theorem dpCheck_ok : dpCheck cert = true := by\n"
             "  refine dpCheck_of_walk cert rfl ?_ ?_ walk_ok\n"
             "  · decide +kernel\n  · decide +kernel")
    s.append("\nend Sausage.Simplex.Row.%s\n" % name)
    return write(os.path.join(outdir, "SimplexRow", name + ".lean"), "\n".join(s))


def emit_row_sem(fam, r, tb, outdir):
    """`SimplexRow.R_<fam>_K<k>_sem`: the `RowLit`, its gates, the floors from the cell's level-0 table
    (`floors_sub`), `row_sound` and the row's instance of `lem:dp-bounds` (as the small-arity rows state it)."""
    import dpgen as DG
    d, k = fam.d, r["k"]
    name = "R_%s_K%d" % (fam.name, k)
    cell = cell_name(tb)
    L = fam.L
    Lstr = "%d / %d" % (L.numerator, L.denominator) if L.denominator != 1 else "%d" % L.numerator
    assert L == 1 * L.denominator / L.denominator or True
    if d == 5:
        tgt_tac = "  norm_num [epsDP, T_five, target, PP]\n"
    elif d == 7:
        tgt_tac = "  norm_num [epsDP, T_seven, target, PP]\n"
    else:
        tgt_tac = "  have hT := T_six_lt\n  norm_num [epsDP, target, PP] at hT ⊢\n  linarith\n"
    s = ["import SausageLean.Simplex.Floor\nimport DPFam.%s_sem\nimport SimplexRow.%s\nimport SimplexChk.%s_glue\n"
         % (fam.name, name, cell),
         row_header("the semantic side", fam, k),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Row.%s\n"
         "open Sausage.Small.DP Sausage.Simplex Sausage.Simplex.Core Sausage.Small.DP.Fam.%s\n" % (name, fam.name),
         "noncomputable def R : RowLit := ⟨k, js, ML, aL, fL, gL, deltaHi, target⟩\n",
         "theorem rowCheck_ok : R.rowCheck F = true := by decide +kernel\n",
         "theorem bandsMatch_ok : R.bandsMatch F cert = true := by decide +kernel\n",
         "theorem floorWalk_ok : floorWalk Data.%s.P PP Data.%s.M F.J Data.%s.W Data.%s.L0.T F.nodes fL = true := by\n"
         "  decide +kernel\n" % (cell, cell, cell, cell),
         "theorem floors_ok : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,\n"
         "    (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) :=\n"
         "  floors_sub F famCheck_ok (k := k) (by decide) Cell.%s.hM (by decide) Cell.%s.hW Cell.%s.shape_T0\n"
         "    Cell.%s.upper0 floorWalk_ok\n" % (cell, cell, cell, cell),
         "theorem row_sound : ∀ Ecode ∈ rowClass F.d R.k F.L,\n"
         "    (R.target : ℝ) / 2 ^ PP ≤ ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) :=\n"
         "  RowLit.row_bound famCheck_ok rowCheck_ok bandsMatch_ok dpCheck_ok floors_ok\n",
         "theorem target_ge : (1 + epsDP %d %d) * T %d ≤ (R.target : ℝ) / 2 ^ PP := by\n"
         "  rw [show R.target = target from rfl]\n%s" % (d, k, d, tgt_tac),
         "/-- `lem:dp-bounds` at `(d, k) = (%d, %d)`, `L = %s`, with the regular-simplex floor. -/\n"
         "theorem dp_row : ∀ Ecode : Finset (E %d), Ecode.card = %d → (∀ η ∈ Ecode, ‖η‖ = 1) →\n"
         "    Separated Ecode gamma0 → zeta Ecode ≤ tHole 2 →\n"
         "    (1 + epsDP %d %d) * T %d ≤ ∫ u, wKernel %d 2 (alphaE Ecode (u : E %d)) ∂(omega %d) := by\n"
         "  intro Ecode hcard hunit hsep hζ\n"
         "  have hL : F.L = %s := by norm_num [FamLit.L, F, Lnum, Lden]\n"
         "  have h := row_sound Ecode ⟨hcard, hunit, hsep, by rw [hL]; exact hζ⟩\n"
         "  rw [hL] at h\n"
         "  exact target_ge.trans h\n" % (d, k, Lstr, d, k, d, k, d, d, d, d, Lstr),
         "end Sausage.Simplex.Row.%s\n" % name]
    return write(os.path.join(outdir, "SimplexRow", name + "_sem.lean"), "\n".join(s))


def emit_dp_row(d, k, J, step, M, tb, outdir=OUT):
    """The DP row of cell (d, k) at grid (J, step) with the floor `f_i = SUB_i` (f_0 = 0, capped at
    Boole's ceiling), re-verified by dpgen's own `check_cert` before emission; the orientation gate
    (a planted target that must FAIL) runs too."""
    import dpgen as DG
    fam = DG.Family(d, 2, J, step)
    r = fam.row(k, fw=False)
    fsub = tb.floors(fam.m, J)
    cap = [fam.Cbar[min(fam.m[i] + r["c"][i], J)][1] for i in range(fam.n + 1)]
    f = [min(cap[i], max(0, fsub[i])) for i in range(fam.n + 1)]
    f[0] = 0
    r["f"] = f
    r["a"] = a_from_f(fam, f)
    Pt, St = fam.dp(r)
    ok, why = DG.check_cert(fam, r, Pt, St)
    if not ok:
        raise SystemExit("REFUSED d = %d k = %d: %s" % (d, k, why))
    value = r["s"] + int(Pt[0][r["js"]]) - r["deltaHi"]
    bad, _ = DG.check_cert(fam, r, Pt, St, target=value + 1)
    assert not bad, "orientation gate: a target one unit above the certified value passed"
    good, _ = DG.check_cert(fam, r, Pt, St, target=value)
    assert good, "orientation gate: the certified value itself did not pass"
    print("row d=%d k=%d J=%d step=%d: value %.6f T_d, margin %+.5f (target at scale 2^%d = %d, value %d); "
          "planted target value+1 FAILED as required, value itself PASSED"
          % (d, k, J, step, dp_value(fam, r), dp_value(fam, r) - (1 + float(DG.eps_dp(d, k))), DG.P, r["target"], value))
    return [emit_row_data(fam, r, Pt, St, outdir), emit_row_sem(fam, r, tb, outdir)], fam


# ---- the DP row at J = 4800 step 2: the DPCertBar piece form (the shape of the small-arity rows there) --
CHUNK48 = 1000     # cells per piece declaration
PART48 = 200       # bands per data part module (keeps every emitted file under 50 MB)
GROUP48 = 116      # bands per theorem module (one soak row each)
BAND_W48 = 50      # bands per allRange declaration of rowCheck


def drops48(c, x):
    for _ in range(c):
        x = "(List.drop %d %s)" % (CHUNK48, x)
    return x


def j048(c):
    return "0" + " + %d" % CHUNK48 * c if c else "0"


def range_chain48(fname, name, sizes, w):
    starts = [w * c for c in range(len(sizes))]
    total = sum(sizes)
    lines = ["  have h%d := %s%d" % (len(sizes) - 1, name, len(sizes) - 1)]
    for c in range(len(sizes) - 2, -1, -1):
        lines.append("  have h%d : allRange %s %d %d = true := allRange_split' %s%d h%d rfl rfl"
                     % (c, fname, starts[c], total - starts[c], name, c, c + 1))
    return lines


def emit_row48(fam, r, Pt, St, tb, outdir):
    """`SimplexRow.R_<fam>_K<k>_data` (the `DPCertBar`), `_p<g>` (the cell checks of GROUP48 bands, each
    band in pieces of CHUNK48 cells chained by `cellsFull_split`/`cellsEnd_split`), `R_<fam>_K<k>`
    (`dpCheck_ok : dpCheckBar cert = true`) and `_sem` (gates in ranges, the floor, `dp_row`)."""
    import dpgen as DG
    n, J, d, k = fam.n, fam.J, fam.d, r["k"]
    name = "R_%s_K%d" % (fam.name, k)
    cell = cell_name(tb)
    lastInD = "true" if r["inD"][n] else "false"
    ns = "namespace Sausage.Simplex.Row.%s\nopen Sausage.Small.DP Sausage.Small.DP.Fam.%s\n" % (name, fam.name)
    paths = []
    s = ["import SausageLean.Small.DPCertBarDefs\nimport SausageLean.Small.DPChunk\n"
         "import SausageLean.Small.IntLit\nimport DPFam.%s\n" % fam.name,
         row_header("the data (P<i>, S<i>, the bands, `cert`)", fam, k), ns,
         "def k : Nat := %d\ndef js : Nat := %d\ndef sL : Int := %d\ndef deltaHi : Int := %d\n"
         "def target : Int := %d\n" % (k, r["js"], r["s"], r["deltaHi"], r["target"]),
         "noncomputable def aL : List Nat := %s\nnoncomputable def ML : List Nat := %s"
         % (nat_list(r["a"]), nat_list(r["M"])),
         'int_list_def gL := "%s"\nint_list_def fL := "%s"' % (ints(r["g"]), ints(r["f"]))]
    # the P/S lists in part modules of PART48 bands (every emitted file <= 50 MB)
    parts = [list(range(g, min(g + PART48, n))) for g in range(0, n, PART48)]
    for qi, bands in enumerate(parts):
        d_ = ["import SausageLean.Small.IntLit\n",
              row_header("the potential and suffix-minimum rows of bands %d..%d" % (bands[0], bands[-1]), fam, k), ns]
        for i in bands:
            d_.append('int_list_def P%d := "%s"' % (i, ints(Pt[i])))
            if i < n - 1:
                d_.append('int_list_def S%d := "%s"' % (i, ints(St[i])))
        d_.append("\nend Sausage.Simplex.Row.%s\n" % name)
        paths.append(write(os.path.join(outdir, "SimplexRow", "%s_d%d.lean" % (name, qi)), "\n".join(d_)))
    s[0] = "".join("import SimplexRow.%s_d%d\n" % (name, qi) for qi in range(len(parts))) + s[0]
    for i in range(n):
        s.append("noncomputable def B%d : BandBar := ⟨%d, %d, P%d, %s, %d, %d, %s⟩"
                 % (i, fam.b[i], fam.m[i], i, ("S%d" % i) if i < n - 1 else "[]", r["a"][i], r["c"][i],
                    "true" if r["inD"][i] else "false"))
    s.append("noncomputable def cert : DPCertBar := ⟨%d, %d, js, sL, deltaHi, target, Cbar, [%s], %s⟩"
             % (DG.P, J, ", ".join("B%d" % i for i in range(n)), lastInD))
    s.append("def tp : Int := ((2 ^ %d : Nat) : Int)\n\nend Sausage.Simplex.Row.%s\n" % (DG.P, name))
    paths.append(write(os.path.join(outdir, "SimplexRow", name + "_data.lean"), "\n".join(s)))
    K = -(-(J + 1) // CHUNK48)
    groups = [list(range(g, min(g + GROUP48, n))) for g in range(0, n, GROUP48)]
    for gi, bands in enumerate(groups):
        t = ["import SimplexRow.%s_data\n" % name,
             row_header("the cell checks of bands %d..%d, each band in pieces of %d cells" % (bands[0], bands[-1], CHUNK48), fam, k),
             ns]
        for i in bands:
            if i < n - 1:
                X = ["(bandG Cbar B%d.m)" % i, "B%d.P" % i, "B%d.S" % i, "(bandG Cbar B%d.m)" % (i + 1), "B%d.P" % (i + 1)]
                head = "tp B%d.b B%d.a B%d.c B%d.inD" % (i, i + 1, i + 1, i + 1)
                for c in range(K):
                    if c < K - 1:
                        args = " ".join("(List.take %d %s)" % (CHUNK48, drops48(c, x)) for x in X)
                        t.append("theorem w%d_%d : cellsPart %s (List.drop %d %s).head? (%s) %s = true := by\n"
                                 "  decide +kernel" % (i, c, head, CHUNK48, drops48(c, X[2]), j048(c), args))
                    else:
                        args = " ".join(drops48(c, x) for x in X)
                        t.append("theorem w%d_%d : cellsFull %s (%s) %s = true := by\n  decide +kernel"
                                 % (i, c, head, j048(c), args))
                proof = "w%d_%d" % (i, K - 1)
                for c in range(K - 2, -1, -1):
                    proof = "cellsFull_split %d w%d_%d (%s)" % (CHUNK48, i, c, proof)
                t.append("theorem w%d : cellsFull %s 0 %s = true :=\n  %s\n" % (i, head, " ".join(X), proof))
            else:
                X = ["(bandG Cbar B%d.m)" % i, "B%d.P" % i]
                head = "tp B%d.b %s" % (i, lastInD)
                for c in range(K):
                    if c < K - 1:
                        args = " ".join("(List.take %d %s)" % (CHUNK48, drops48(c, x)) for x in X)
                    else:
                        args = " ".join(drops48(c, x) for x in X)
                    t.append("theorem wEnd_%d : cellsEnd %s %s = true := by\n  decide +kernel" % (c, head, args))
                proof = "wEnd_%d" % (K - 1)
                for c in range(K - 2, -1, -1):
                    proof = "cellsEnd_split %d wEnd_%d (%s)" % (CHUNK48, c, proof)
                t.append("theorem wEnd : cellsEnd %s %s = true :=\n  %s\n" % (head, " ".join(X), proof))
        t.append("end Sausage.Simplex.Row.%s\n" % name)
        paths.append(write(os.path.join(outdir, "SimplexRow", "%s_p%d.lean" % (name, gi)), "\n".join(t)))
    a = ["".join("import SimplexRow.%s_p%d\n" % (name, gi) for gi in range(len(groups))),
         row_header("the assembly `dpCheck_ok : dpCheckBar cert = true`", fam, k), ns,
         "theorem walk_ok : walk tp %s (B0.toBand Cbar) [%s] = true := by"
         % (lastInD, ", ".join("B%d.toBand Cbar" % i for i in range(1, n)))]
    for i in range(n - 1):
        a.append("  refine (walk_cons_iff ..).2 ⟨w%d, ?_⟩" % i)
    a.append("  exact wEnd\n")
    a.append("theorem dpCheck_ok : dpCheckBar cert = true :=\n"
             "  dpCheckBar_of_walk cert rfl (by decide +kernel) (by decide +kernel) walk_ok\n")
    a.append("end Sausage.Simplex.Row.%s\n" % name)
    paths.append(write(os.path.join(outdir, "SimplexRow", name + ".lean"), "\n".join(a)))
    # the semantic module
    L = fam.L
    Lstr = "%d / %d" % (L.numerator, L.denominator) if L.denominator != 1 else "%d" % L.numerator
    if d == 5:
        tgt_tac = "  norm_num [epsDP, T_five, target, PP]\n"
    elif d == 7:
        tgt_tac = "  norm_num [epsDP, T_seven, target, PP]\n"
    else:
        tgt_tac = "  have hT := T_six_lt\n  norm_num [epsDP, target, PP] at hT ⊢\n  linarith\n"
    sizes = [BAND_W48] * ((n + 1) // BAND_W48) + ([(n + 1) % BAND_W48] if (n + 1) % BAND_W48 else [])
    rparts = ["theorem rb%d : allRange (R.bandCheckAt F) %d %d = true := by decide +kernel"
              % (c, BAND_W48 * c, w) for c, w in enumerate(sizes)]
    rowcheck = ("\n".join(rparts) + "\n"
                "theorem rb_ok : allIdx (R.bandCheckAt F) (F.n + 1) = true := by\n"
                "  rw [n_eq]\n" + "\n".join(range_chain48("(R.bandCheckAt F)", "rb", sizes, BAND_W48)) +
                "\n  exact allIdx_of_allRange h0\n"
                "theorem rowCheck_ok : R.rowCheck F = true :=\n"
                "  rowCheck_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
                "    (by decide +kernel) (by decide +kernel) rb_ok (by decide +kernel)\n")
    m = ["import SausageLean.Simplex.Floor\nimport SausageLean.Small.DPRowBar\nimport SausageLean.Small.DPFamSplit\n"
         "import DPFam.%s_sem\nimport SimplexRow.%s\nimport SimplexChk.%s_glue\n" % (fam.name, name, cell),
         row_header("the semantic side", fam, k),
         "set_option maxHeartbeats 0\n\nnamespace Sausage.Simplex.Row.%s\n"
         "open Sausage.Small.DP Sausage.Simplex Sausage.Simplex.Core Sausage.Small.DP.Fam.%s\n" % (name, fam.name),
         "noncomputable def R : RowLit := ⟨k, js, ML, aL, fL, gL, deltaHi, target⟩\n", rowcheck,
         "theorem bandsMatchBar_ok : R.bandsMatchBar F cert = true := by decide +kernel\n",
         "theorem floorWalk_ok : floorWalk Data.%s.P PP Data.%s.M F.J Data.%s.W Data.%s.L0.T F.nodes fL = true := by\n"
         "  decide +kernel\n" % (cell, cell, cell, cell),
         "theorem floors_ok : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,\n"
         "    (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) :=\n"
         "  floors_sub F famCheck_ok (k := k) (by decide) Cell.%s.hM (by decide) Cell.%s.hW Cell.%s.shape_T0\n"
         "    Cell.%s.upper0 floorWalk_ok\n" % (cell, cell, cell, cell),
         "theorem row_sound : ∀ Ecode ∈ rowClass F.d R.k F.L,\n"
         "    (R.target : ℝ) / 2 ^ PP ≤ ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) :=\n"
         "  RowLit.row_bound_bar famCheck_ok rowCheck_ok bandsMatchBar_ok rfl dpCheck_ok floors_ok\n",
         "theorem target_ge : (1 + epsDP %d %d) * T %d ≤ (R.target : ℝ) / 2 ^ PP := by\n"
         "  rw [show R.target = target from rfl]\n%s" % (d, k, d, tgt_tac),
         "/-- `lem:dp-bounds` at `(d, k) = (%d, %d)`, `L = %s`, with the regular-simplex floor. -/\n"
         "theorem dp_row : ∀ Ecode : Finset (E %d), Ecode.card = %d → (∀ η ∈ Ecode, ‖η‖ = 1) →\n"
         "    Separated Ecode gamma0 → zeta Ecode ≤ tHole 2 →\n"
         "    (1 + epsDP %d %d) * T %d ≤ ∫ u, wKernel %d 2 (alphaE Ecode (u : E %d)) ∂(omega %d) := by\n"
         "  intro Ecode hcard hunit hsep hζ\n"
         "  have hL : F.L = %s := by norm_num [FamLit.L, F, Lnum, Lden]\n"
         "  have h := row_sound Ecode ⟨hcard, hunit, hsep, by rw [hL]; exact hζ⟩\n"
         "  rw [hL] at h\n"
         "  exact target_ge.trans h\n" % (d, k, Lstr, d, k, d, k, d, d, d, d, Lstr),
         "end Sausage.Simplex.Row.%s\n" % name]
    paths.append(write(os.path.join(outdir, "SimplexRow", name + "_sem.lean"), "\n".join(m)))
    return paths, len(groups)


def emit_dp_row48(d, k, J, step, M, tb, outdir=OUT):
    import dpgen as DG
    fam = DG.Family(d, 2, J, step)
    r = fam.row(k, fw=False)
    fsub = tb.floors(fam.m, J)
    cap = [fam.Cbar[min(fam.m[i] + r["c"][i], J)][1] for i in range(fam.n + 1)]
    f = [min(cap[i], max(0, fsub[i])) for i in range(fam.n + 1)]
    f[0] = 0
    r["f"] = f
    r["a"] = a_from_f(fam, f)
    Pt, St = fam.dp(r)
    ok, why = DG.check_cert(fam, r, Pt, St)
    if not ok:
        raise SystemExit("REFUSED d = %d k = %d: %s" % (d, k, why))
    value = r["s"] + int(Pt[0][r["js"]]) - r["deltaHi"]
    bad, _ = DG.check_cert(fam, r, Pt, St, target=value + 1)
    assert not bad, "orientation gate: a target one unit above the certified value passed"
    print("row48 d=%d k=%d J=%d step=%d: value %.6f T_d, margin %+.5f; planted target value+1 FAILED as required"
          % (d, k, J, step, dp_value(fam, r), dp_value(fam, r) - (1 + float(DG.eps_dp(d, k)))))
    return emit_row48(fam, r, Pt, St, tb, outdir), fam


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["price", "table", "emit", "glue", "tables", "row48"])
    ap.add_argument("d", type=int)
    ap.add_argument("k", type=int, help="k of the DP cell (p = min(k, d)); for `table`, p itself")
    ap.add_argument("--J", type=int, default=1200)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--M", type=int, default=24000)
    args = ap.parse_args()
    print("# simplexgen.py CONTENT-HASH %s  mode=%s d=%d k/p=%d J=%d step=%d M=%d  HELD: P=%d PP=%d W=%d PAD=%d "
          "rho_0=3/4 exactly, grid uniform in the angle, one-sided tables (U at even levels, L at odd)"
          % (content_hash(), args.mode, args.d, args.k, args.J, args.step, args.M, P, PP, W, PAD))
    if args.mode == "table":
        tb = Tables(args.d, args.k, args.M)
        for line in self_check(tb):
            print("  " + line)
        for line in record_ruler(tb):
            print("  " + line)
        return
    d, k, J, M = args.d, args.k, args.J, args.M
    p = min(k, d)
    assert M % J == 0, "M must be a multiple of J so that the DP nodes are grid nodes"
    tb = Tables(d, p, M)
    for line in self_check(tb):
        print("  " + line)
    for line in record_ruler(tb):
        print("  " + line)
    if args.mode == "glue":
        print("wrote", emit_glue(tb, OUT))
        return
    if args.mode == "tables":
        for pth in emit_tables(tb):
            print("wrote", pth)
        return
    if args.mode == "row48":
        (paths, ng), fam = emit_dp_row48(d, k, J, args.step, M, tb)
        for pth in paths:
            print("wrote", pth)
        print("groups: %d; family modules needed: DPFam.%s, DPFam.%s_sem" % (ng, fam.name, fam.name))
        return
    if args.mode == "emit":
        for pth in emit_tables(tb):
            print("wrote", pth)
        paths, fam = emit_dp_row(d, k, J, args.step, M, tb)
        for pth in paths:
            print("wrote", pth)
        print("family module needed: DPFam.%s and DPFam.%s_sem (the small-arity rows' family data and gate)" % (fam.name, fam.name))
        return
    fam, r, fsub, out = price(d, k, J, args.step, M, tb)
    import dpgen as DG
    print("PRICE d=%d k=%d p=%d J=%d step=%d (n=%d bands) M=%d: TESTED 'margin = value/T_d - (1+eps) >= 0 CLEARS'; "
          "eps=%s; level-0 width over the DP nodes max %.3e; margins: %s"
          % (d, k, p, J, args.step, fam.n, M, DG.eps_dp(d, k),
             max(tb.U[0][mi * M // J] - tb.L[0][mi * M // J] for mi in fam.m) / TWO_P,
             " | ".join("%s %+.5f" % (mo, mg) for mo, mg in out.items())))
    xs = [float(x) for x in fam.x]
    for deg in (30, 45, 60, 90):
        i = min(range(len(xs)), key=lambda i: abs(xs[i] - math.radians(deg)))
        print("  floor at x = %.2f deg: SUB %.6f  FW %.6f" % (math.degrees(xs[i]), fsub[i] / 2 ** PP, r["f"][i] / 2 ** PP))


if __name__ == "__main__":
    main()
