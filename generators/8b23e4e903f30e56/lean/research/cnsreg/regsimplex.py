#!/usr/bin/env python3
r"""regsimplex.py -- helper cnsreg (lane censem), 2026-10-14.  STATUS: LIVE.

A rho-PARAMETRISED COPY of lean/cert-gen-simplex/simplexgen.py (lane leansimplex, which stays untouched,
rule 2; its tables are hard-wired to rho_0 = cos gamma_0 = 3/4).  The regular-simplex cap-union floor
G_{S_p(rho)}(x) = 1 - F_d^p(rho, cos x) (paper lem:simplex-rec) as EXACT INTEGER TABLES in the shape the
Lean checker SausageLean/Simplex/Core.lean verifies cell by cell, for a RATIONAL rho = a/b in (0, 1):

    F_n^k(rho, cos X) = 1 - k int_0^X F_{n-1}^{k-1}(rho/(1+rho), c cot x) C_n'(x) dx,
    c = sqrt((1-rho)/(1+rho)),   rho_j = rho/(1 + j rho) = a/(b + j a),
    c_j^2 = (1-rho_j)/(1+rho_j) = (b + (j-1)a)/(b + (j+1)a).

Everything below the docstring's two changed functions (`cj_rat`, `cj_const`) and the `rho` argument of
`Tables` is simplexgen's code verbatim (the integer operations of Core.lean, same rounding), so a table
that verifies here passes the kernel's walk.  Level j = 0..p-1 has (n, k) = (d-j, p-j); U at even j,
L at odd j are the kernel-checked sides; both sides are computed so the WIDTH is printed.

Asserts of the copied self-check are replaced by raised refusals (asserts vanish under -O; rule 11).
"""
import hashlib
import math
import os
import sys
from fractions import Fraction

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))

P = 64
TWO_P = 1 << P
TWO_2P = 1 << (2 * P)
PP = 40
W = 1000          # cells per piece (one kernel declaration)
PAD = 64          # ulps of padding on the three Lean-recomputed constants
mp.mp.dps = 50


class Refuse(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Refuse(msg)


def content_hash():
    h = hashlib.sha256()
    with open(os.path.abspath(__file__), "rb") as fh:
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


def cj_rat(rho, j):
    """c_j^2 = (1 - rho_j)/(1 + rho_j) with rho_j = rho/(1 + j rho): for rho = a/b it is
    (b + (j-1)a)/(b + (j+1)a), the rational the Lean side takes sqrtNN of (`mem_cjQ`)."""
    a, b = rho.numerator, rho.denominator
    return b + (j - 1) * a, b + (j + 1) * a


def cj_const(rho, j):
    num, den = cj_rat(rho, j)
    return padded(mp.sqrt(mp.mpf(num) / den))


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

    def __init__(self, d, p, M, rho, verbose=True):
        need(1 <= p <= d and d >= 3, "p, d")
        need(isinstance(rho, Fraction) and 0 < rho < 1, "rho must be a Fraction in (0, 1)")
        self.d, self.p, self.M, self.rho = d, p, M, rho
        self.Ch, self.Sh = trig_consts(M)
        self.invPi = invpi_const()
        self.cos, self.sin = trig_table(M, self.Ch, self.Sh)
        self.cj = [cj_const(rho, j) for j in range(p)]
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
    need(verify_trig(M, tb.Ch, tb.Sh, tb.cos, tb.sin), "trig table does not verify")
    bad = list(tb.cos)
    bad[M // 2] = (bad[M // 2][0] + 1, bad[M // 2][1] - 1)
    need(not verify_trig(M, tb.Ch, tb.Sh, bad, tb.sin), "PLANT trig: not detected")
    report = ["trig: verified; plant (one node narrowed by 1 ulp) FAILED as required"]
    for j in range(p):
        n, k = d - j, p - j
        upper = (j % 2 == 0)
        T = tb.U[j] if upper else tb.L[j]
        if k == 1:
            need(verify_base(T, upper, M, n, tb.invPi, tb.cos, tb.sin), "base level %d" % j)
            T2 = list(T)
            T2[M // 3] += (-1 if upper else 1)
            need(not verify_base(T2, upper, M, n, tb.invPi, tb.cos, tb.sin), "PLANT base")
            report.append("level %d base (n=%d): verified; plant (T moved 1 ulp the wrong way) FAILED" % (j, n))
        else:
            Tk = tb.L[j + 1] if upper else tb.U[j + 1]
            ok = verify_level(T, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], tb.D[j])
            need(ok, "level %d does not verify" % j)
            T2 = list(T)
            T2[M // 3] += (-1 if upper else 1)
            need(not verify_level(T2, upper, M, n, k, tb.cj[j], tb.invPi, tb.cos, tb.sin, Tk, tb.A[j], tb.D[j]),
                 "PLANT level %d T: not detected" % j)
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




# ---- the Lean side's own c_j enclosure (Cert/Dyadic sqrtNN of ofRat), mirrored: the shipped padded
#      literal must CONTAIN it, or the glue's `mem_cjQ (by decide +kernel)` fails
def lean_cj(rho, j):
    num, den = cj_rat(rho, j)
    lo, hi = fdiv(num * TWO_P, den), cdiv(num * TWO_P, den)
    return sqrt_lo(max(lo, 0) * TWO_P), sqrt_hi(max(hi, 0) * TWO_P)


def sqrt_iter(n, fuel, x):
    """Cert/Dyadic `sqrtIter` verbatim (Newton from above, at most `fuel` steps)."""
    for _ in range(fuel):
        if x == 0:
            return x                    # Lean's n / 0 = 0, then y = 0 < x fails only for x = 0
        y = (x + n // x) // 2
        if y < x:
            x = y
        else:
            return x
    return x


def sqrt_start(n):
    return 1 << ((n.bit_length() - 1 if n > 0 else 0) // 2 + 1)     # 2^(log2 n / 2 + 1), Nat.log2 0 = 0


def sqrt_lo(n):
    r = sqrt_iter(n, 64, sqrt_start(n))
    return r if r * r <= n else 0


def sqrt_hi(n):
    r = sqrt_iter(n, 64, sqrt_start(n)) + 1
    return r if n <= r * r else n


def check_constants(tb):
    for j in range(tb.p):
        lo, hi = lean_cj(tb.rho, j)
        need(tb.cj[j][0] <= lo and hi <= tb.cj[j][1], "c_%d literal does not contain sqrtNN" % j)
    return "c_j literals contain the Lean sqrtNN enclosure at j = 0..%d" % (tb.p - 1)


# ================================================================================================
# Emission (the shape of simplexgen.py's emit_*; module roots under the census tree, namespaces
# Sausage.Census.Reg.*, and an assembly along rho_j = a/(b + j a) via Census/RegularFloor.lean)
# ================================================================================================
OUT = os.path.join(os.path.dirname(os.path.dirname(HERE)), "cert-gen-census", "rows")
ROOT_D = "Gen5Data.Reg.Tab"
ROOT_C = "Gen5Thm.Reg.Tab"
NS_D = "Sausage.Census.Reg.Data"
NS_C = "Sausage.Census.Reg.Chk"
NS_G = "Sausage.Census.Reg.Cell"


def ints(xs):
    return " ".join(str(int(v)) for v in xs)


def pairs(xs):
    return " ".join("%d %d" % (a, b) for a, b in xs)


def chunks0(xs):
    return [xs[i:i + W] for i in range(0, len(xs), W)]


def pieces(M):
    return [(q, q * W, min(W, M - q * W)) for q in range((M + W - 1) // W)]


def write(path, text):
    """Atomic write; a file equal apart from its CONTENT-HASH line is left untouched (simplexgen's rule)."""
    os.makedirs(os.path.dirname(path), exist_ok=True)

    def body(t):
        return "\n".join(l for l in t.split("\n") if "CONTENT-HASH" not in l)
    if os.path.exists(path):
        with open(path) as f:
            if body(f.read()) == body(text):
                return path
    tmp = path + ".tmp%d" % os.getpid()
    with open(tmp, "w") as f:
        f.write(text)
    os.replace(tmp, path)
    return path


def cell_name(tb):
    return "D%dP%dM%dR%do%d" % (tb.d, tb.p, tb.M, tb.rho.numerator, tb.rho.denominator)


def header(what, tb):
    return ("/-! Generated by the census regular-floor generator `regsimplex` (CONTENT-HASH %s): %s of the "
            "regular-simplex cap-union tables `%s` (d = %d, p = %d, pairwise cosine %s, grid M = %d, scale 2^%d, "
            "pieces of %d cells; `lem:simplex-rec`). Do not edit. -/\n"
            % (content_hash(), what, cell_name(tb), tb.d, tb.p, tb.rho, tb.M, P, W))


def iv_lit(I):
    return "(%d, %d)" % I


def st_lit(tb, n, m, A, r):
    return "⟨⟨%d, %s, %s⟩, %s, %d, %d⟩" % (m, iv_lit(tb.cos[m]), iv_lit(tb.sin[m]),
                                          iv_lit(capN(tb.M, n, m, tb.invPi, tb.cos[m], tb.sin[m])), A, r)


def emit_trig(tb, outdir):
    name = cell_name(tb)
    s = ["import SausageLean.Simplex.Core\nimport SausageLean.Small.IntLit\n", header("the trig table", tb),
         "namespace %s.%s\nopen Sausage.Simplex.Core\n" % (NS_D, name),
         "def P : Nat := %d\ndef M : Nat := %d\ndef W : Nat := %d\n" % (P, tb.M, W),
         "def Ch : IV := %s\ndef Sh : IV := %s\ndef invPi : IV := %s\n" % (iv_lit(tb.Ch), iv_lit(tb.Sh), iv_lit(tb.invPi))]
    cc, sc = chunks0(tb.cos), chunks0(tb.sin)
    for q, c in enumerate(cc):
        s.append('int_pair_list_def cos_c%d := "%s"' % (q, pairs(c)))
    for q, c in enumerate(sc):
        s.append('int_pair_list_def sin_c%d := "%s"' % (q, pairs(c)))
    s.append("noncomputable def cosC : List (List IV) := [%s]" % ", ".join("cos_c%d" % q for q in range(len(cc))))
    s.append("noncomputable def sinC : List (List IV) := [%s]" % ", ".join("sin_c%d" % q for q in range(len(sc))))
    nds = []
    for q, m0, ln in pieces(tb.M):
        nds.append("⟨%d, %s, %s⟩" % (m0, iv_lit(tb.cos[m0]), iv_lit(tb.sin[m0])))
    nds.append("⟨%d, %s, %s⟩" % (tb.M, iv_lit(tb.cos[tb.M]), iv_lit(tb.sin[tb.M])))
    s.append("def nds : List Node := [%s]" % ", ".join(nds))
    s.append("\nend %s.%s\n" % (NS_D, name))
    return write(os.path.join(outdir, *ROOT_D.split(".")[:-1], "Tab", name + "_trig.lean"), "\n".join(s))


def emit_level_data(tb, j, outdir):
    name = cell_name(tb)
    n, k = tb.d - j, tb.p - j
    upper = (j % 2 == 0)
    T = tb.U[j] if upper else tb.L[j]
    s = ["import SausageLean.Simplex.Core\nimport SausageLean.Small.IntLit\n", header("level %d (n = %d, k = %d)" % (j, n, k), tb),
         "namespace %s.%s.L%d\nopen Sausage.Simplex.Core\n" % (NS_D, name, j),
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
    s.append("\nend %s.%s.L%d\n" % (NS_D, name, j))
    return write(os.path.join(outdir, "Gen5Data", "Reg", "Tab", "%s_L%d.lean" % (name, j)), "\n".join(s))


def emit_level_chk(tb, j, outdir):
    name = cell_name(tb)
    n, k = tb.d - j, tb.p - j
    upper = (j % 2 == 0)
    T = tb.U[j] if upper else tb.L[j]
    imports = ["%s.%s_trig" % (ROOT_D, name), "%s.%s_L%d" % (ROOT_D, name, j)]
    if k >= 2:
        imports.append("%s.%s_L%d" % (ROOT_D, name, j + 1))
    s = ["\n".join("import " + i for i in imports) + "\n", header("the piece theorems of level %d" % j, tb),
         "set_option maxHeartbeats 0\n\nnamespace %s.%s.L%d\n"
         "open Sausage.Simplex.Core %s.%s %s.%s.L%d\n" % (NS_C, name, j, NS_D, name, NS_D, name, j)]
    up = "true" if upper else "false"
    if k >= 2:
        s.append("theorem head : levelHead P %s %d = true := by decide +kernel" % (up, T[0]))
        for q, m0, ln in pieces(tb.M):
            s.append("theorem p%d : levelPiece par %s W %s.%s.L%d.T cosC st%d "
                     "((dropChunked T W %d).take W) a_p%d d_p%d ((dropChunked cosC W %d).take W) "
                     "((dropChunked sinC W %d).take W) = some st%d := by decide +kernel"
                     % (q, up, NS_D, name, j + 1, q, m0 + 1, q, q, m0 + 1, m0 + 1, q + 1))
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
    s.append("\nend %s.%s.L%d\n" % (NS_C, name, j))
    return write(os.path.join(outdir, "Gen5Thm", "Reg", "Tab", "%s_L%d.lean" % (name, j)), "\n".join(s))


def emit_trig_chk(tb, outdir):
    name = cell_name(tb)
    s = ["import %s.%s_trig\n" % (ROOT_D, name), header("the trig-table piece theorems", tb),
         "set_option maxHeartbeats 0\n\nnamespace %s.%s.Trig\n"
         "open Sausage.Simplex.Core %s.%s\n" % (NS_C, name, NS_D, name),
         "theorem head : trigHead P %s %s = true := by decide +kernel" % (iv_lit(tb.cos[0]), iv_lit(tb.sin[0]))]
    for q, m0, ln in pieces(tb.M):
        s.append("theorem p%d : trigWalk P Ch Sh ⟨%d, %s, %s⟩ ((dropChunked cosC W %d).take W) "
                 "((dropChunked sinC W %d).take W) = some ⟨%d, %s, %s⟩ := by decide +kernel"
                 % (q, m0, iv_lit(tb.cos[m0]), iv_lit(tb.sin[m0]), m0 + 1, m0 + 1,
                    m0 + ln, iv_lit(tb.cos[m0 + ln]), iv_lit(tb.sin[m0 + ln])))
    s.append("\nend %s.%s.Trig\n" % (NS_C, name))
    return write(os.path.join(outdir, "Gen5Thm", "Reg", "Tab", name + "_trig.lean"), "\n".join(s))


def match_pieces(Q, prefix):
    arms = "".join("\n    | %d, _ => %s.p%d" % (q, prefix, q) for q in range(Q))
    return "(fun q hq => match q, hq with%s\n    | n + %d, h => absurd h (by omega))" % (arms, Q)


def emit_glue(tb, outdir):
    """The cell's assembly: trig table, the levels from the base up along rho_j = a/(b + j a), and
    `upper0 : UpperTab P M d p (a / b) T0`."""
    name = cell_name(tb)
    d, p, M = tb.d, tb.p, tb.M
    a, b = tb.rho.numerator, tb.rho.denominator
    rq = lambda j: "(rhoQ %d %d %d)" % (a, b, j)
    Qn = len(pieces(M))
    Qb = len(pieces(M + 1))
    imports = ["SausageLean.Simplex.Sound", "SausageLean.Simplex.Glue", "SausageLean.Census.RegularFloor",
               "%s.%s_trig" % (ROOT_D, name), "%s.%s_trig" % (ROOT_C, name)]
    for j in range(p):
        imports += ["%s.%s_L%d" % (ROOT_D, name, j), "%s.%s_L%d" % (ROOT_C, name, j)]
    D0 = "%s.%s" % (NS_D, name)
    s = ["\n".join("import " + i for i in imports) + "\n", header("the assembly of the cell", tb),
         "set_option maxHeartbeats 0\n\nnamespace %s.%s\n"
         "open Sausage.Simplex Sausage.Simplex.Core Sausage.Census %s\n" % (NS_G, name, D0),
         "theorem hM : 0 < M := by decide\ntheorem hW : 0 < W := by decide",
         "theorem ha : 0 < %d := by decide\ntheorem hb : 0 < %d := by decide\ntheorem hab : %d < %d := by decide" % (a, b, a, b),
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
         "    %s).1" % (Qn, Qn, Qn, Qn, match_pieces(Qn, "%s.%s.Trig" % (NS_C, name))),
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
        Dj = "%s.%s.L%d" % (NS_D, name, j)
        Cj = "%s.%s.L%d" % (NS_C, name, j)
        s.append("theorem shape_T%d : ChunkShape W %s.T := ⟨by decide +kernel, by decide +kernel⟩" % (j, Dj))
        s.append("theorem len_T%d : %s.T.flatten.length = M + 1 := by decide +kernel" % (j, Dj))
        if k == 1:
            need(n == 1, "only the p = d chain (base level on S^0) is emitted here")
            s.append("theorem walk%d : baseWalkOne P %s 0 (%s.T.flatten.take (%d * W)) = some (min (%d * W) (M + 1)) :=\n"
                     "  baseWalkOne_of_pieces P %s hW shape_T%d len_T%d %d %s"
                     % (j, up, Dj, Qb, Qb, up, j, j, Qb, match_pieces(Qb, Cj)))
            s.append("theorem tab%d : %s P M 1 1 %s %s.T.flatten := by\n"
                     "  have h := walk%d\n"
                     "  rw [List.take_of_length_le (by rw [len_T%d]; have := hMW; omega), Nat.min_eq_right (by have := hMW; omega)] at h\n"
                     "  exact (base_one_sound (P := P) (M := M) (Tf := %s.T.flatten) hM (by decide) %s len_T%d h).%s rfl"
                     % (j, pred, rq(j), Dj, j, j, Dj, up, j, "1" if upper else "2"))
        else:
            Dj1 = "%s.%s.L%d" % (NS_D, name, j + 1)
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
            s.append("theorem tab%d : %s P M %d %d %s %s.T.flatten := by\n"
                     "  have h := walk%d\n"
                     "  rw [List.take_of_length_le (by rw [List.length_drop, len_T%d]; have := hMW'; omega),\n"
                     "    List.take_of_length_le (by rw [List.length_drop, len_cos]; have := hMW'; omega),\n"
                     "    List.take_of_length_le (by rw [List.length_drop, len_sin]; have := hMW'; omega)] at h\n"
                     "  have hnext : %s P M %d %d (%s / (1 + %s)) %s.T.flatten := by\n"
                     "    rw [rhoQ_succ hb]; exact tab%d\n"
                     "  exact %s (n := %d) (k := %d) (P := P) (M := M) (par := %s.par) (cosF := cosC.flatten) (sinF := sinC.flatten)\n"
                     "    (%s := %s.T.flatten) (Tf := %s.T.flatten) hM (by decide) (rhoQ_pos ha hb %d) (rhoQ_lt_one hab %d) ⟨rfl, rfl, rfl, rfl⟩\n"
                     "    (by decide) (mem_cjQ hab %d (by decide +kernel)) hinvPi trig_tab hnext len_T%d len_T%d head%d st0_%d h"
                     % (j, pred, n, k, rq(j), Dj, j, j, nxt, n - 1, k - 1, rq(j), rq(j), Dj1, j + 1,
                        thm, n - 1, k - 1, Dj, "Lf" if upper else "Uf", Dj1, Dj, j, j, j, j + 1, j, j, j))
    s.append("/-- The level-`0` table bounds `F_%d^%d(%d/%d, cos x_m)` from above at every grid node. -/\n"
             "theorem upper0 : UpperTab P M %d %d (((%d : ℕ) : ℝ) / ((%d : ℕ) : ℝ)) %s.L0.T.flatten := by\n"
             "  rw [← rhoQ_zero]; exact tab0" % (d, p, a, b, d, p, a, b, D0))
    s.append("\nend %s.%s\n" % (NS_G, name))
    return write(os.path.join(outdir, "Gen5Thm", "Reg", "Tab", name + "_glue.lean"), "\n".join(s))


def emit_tables(tb, outdir=OUT):
    out = [emit_trig(tb, outdir), emit_trig_chk(tb, outdir)]
    for j in range(tb.p):
        out.append(emit_level_data(tb, j, outdir))
        out.append(emit_level_chk(tb, j, outdir))
    out.append(emit_glue(tb, outdir))
    return out
