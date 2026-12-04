#!/usr/bin/env python3
r"""dpgen.py -- the d <= 7 DP-row generator for `lem:dp-bounds` (lane leansmall4, 2026-10-08).

Emits `DPCert` literals (lean/SausageLean/Small/DP.lean) and the per-family tables that the
semantic lemmas of `Small/DPRow.lean` certify, for the discrete programme of `ssec:app-dp`
(appB-lemmas.tex:115-162 at 1140f98a) with the choices of lean/SMALL-PLAN.md section 3c:

  * C~ = C_d (eps = 0), shipped as enclosures of the GRID table Cbar[m] = C_d(m pi/J), m = 0..J;
  * nodes ON the U-grid, x_i = m_i h, h = pi/J: m_0 = floor(gamma0/(2h)) (so x_0 <= gamma0/2,
    the weakened `Valid.x0`), then every grid point up to J/2 (x = pi/2), then J (x = pi);
    one band [pi/2, pi] with b = 1;
  * b_i = min(L/(2 cos x_i), sqrt 2, 1/sin x_{i+1})^d on bands below pi/2 (rounded down);
  * s = k (L/2)^d tan^{d-1}(x_0) / ((d-1) Z_d) (rounded down);
  * chat_i = (M_i - m_i) h with M_i the least grid index with C_d(M_i h) >= k C_d(x_i), where
    k C_d(x_i) < 1 (the second (D4) option, Boole's ceiling G_E(x_i) <= k C_d(x_i); WITHOUT it
    a path pays out at the cheapest band by jumping to G = 1 and the row is worthless), and
    pi - x_i (c_i = J) where k C_d(x_i) >= 1;
  * D = {i : i >= i_theta}, i_theta the least index with x_i >= theta0 up to the enclosure
    (chosen so that x_{i_theta - 1} < theta0 is CERTIFIED: a superset of the paper's D);
  * f_i = 0 (FW OFF) or the Theorem FW floor k C_d(gamma/2) + int_{gamma/2}^{x_i} w_FW by
    monotone Riemann lower sums with NSUB subintervals per band (FW ON);
  * j_s = the largest j with C_d(x_0 + j h) <= k C_d(x_0) (certified from the enclosures),
    ubar0 = (j_s + 2) h;
  * Delta = 2 |b_0| g_0 + sum |b_{i-1} - b_i| g_i with g_i = h sup_{[x_i, min(pi, x_i + chat_i)]} C_d'
    = h sin^{d-2}(min(M_i h, pi/2)) / Z_d (the record's "lever b", the paper's own formula).

Every literal is an Int at scale 2^P.  The backward recursion is run in EXACT integer arithmetic
with floor rounding, so the emitted P, S satisfy the checker's (E), (S1), (S2), (B) by
construction; `check_cert` re-verifies them independently of the recursion before anything is
written (rule 19), and the orientation gate plants a false target each run.

Usage:
  python3 -u dpgen.py measure <d> <k> [<k2>] [--J 600] [--step 1] [--fw] [--L 2.0] [--five]
      prints, per k, the certified value (s + P_0(j_s) - Delta)/2^P against the target
      (1 + eps_{d,k}) T_d, and whether the row CLEARS.
  python3 -u dpgen.py emit <d> <k> [<k2>] [--J 600] [--step 1] [--fw] [--L 2.0] [--five]
      writes rows/DPFam/<fam>.lean (if absent) and rows/DPRow/<row>.lean.

Work budget (rule 5): the DP is n x (J+1) cells, no wall clock anywhere.
"""
import argparse, hashlib, math, os, sys
from fractions import Fraction
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 40
P = 40                      # scale of every shipped literal
ULP = 4                     # outward margin (in units of 2^-P) on every enclosure/bound
NSUB = 64                   # FW Riemann subintervals per band
TWO_P = 1 << P

# `epsDP` of Small/Frozen.lean (the group floors of tab:dp-bounds at 1140f98a), verbatim.
def eps_dp(d, k):
    if d == 7:
        if k <= 4: return Fraction(0)
        if k <= 7: return Fraction("0.0278")
        if k == 8: return Fraction("0.0876")
        if k <= 16: return Fraction("0.0124")
        if k <= 38: return Fraction("0.0202")
        return Fraction(0)
    if d == 6:
        if k <= 4: return Fraction(0)
        if k <= 6: return Fraction("0.00041")
        if k <= 8: return Fraction("0.0154")
        if k == 9: return Fraction("0.00026")
        if k <= 15: return Fraction("0.0040")
        if k <= 38: return Fraction("0.0098")
        return Fraction(0)
    if d == 5:
        if k <= 5: return Fraction(0)
        if k == 6: return Fraction("0.0335")
        if k <= 9: return Fraction("0.0027")
        if k <= 11: return Fraction("0.0067")
        if k == 12: return Fraction("0.0024")
        if k <= 15: return Fraction("0.0058")
        if k <= 35: return Fraction("0.00082")
        return Fraction(0)
    return Fraction(0)

# `L0five` of Small/Frozen.lean.
def L0five(k):
    return Fraction("2.2") if k <= 6 else (Fraction("2.1") if k <= 9 else Fraction("2.04"))

def content_hash():
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]

# ---- the analytic objects (mpmath) ------------------------------------------------------------
def Zd(d):
    """int_0^pi sin^{d-2}: 4/3, 3pi/8, 16/15."""
    return {5: mp.mpf(4) / 3, 6: 3 * mp.pi / 8, 7: mp.mpf(16) / 15}[d]

def Z_lower(d):
    """int_0^pi sin^{d-3} (the normaliser of C_{d-1}): pi/2, 4/3, 3pi/8."""
    return {5: mp.pi / 2, 6: mp.mpf(4) / 3, 7: 3 * mp.pi / 8}[d]

def cap(d, t):
    """C_d(t) by the closed forms (the Lean side proves capMeasure_five/six/seven)."""
    c = mp.cos(t)
    if d == 5: return (2 - 3 * c + c ** 3) / 4
    if d == 7: return (8 - 15 * c + 10 * c ** 3 - 3 * c ** 5) / 16
    if d == 6: return (12 * t - 8 * mp.sin(2 * t) + mp.sin(4 * t)) / (12 * mp.pi)
    if d == 4: return (2 * t - mp.sin(2 * t)) / (2 * mp.pi)
    raise ValueError(d)

def cap_density(d, t):
    return mp.sin(t) ** (d - 2) / Zd(d)

def T_d(d):
    return {5: mp.mpf(15) / 8, 6: 32 / (5 * mp.pi), 7: mp.mpf(35) / 16}[d]

def T_d_hi(d):
    """The target's T_d: for d = 6 the rational upper bound 32/(5 * 3.141592) that the Lean side
    proves (`T_six_lt`, from Mathlib's `pi_gt_d6`); exact otherwise."""
    return 32 / (5 * mp.mpf("3.141592")) if d == 6 else T_d(d)

def t_hole(L):
    return (2 / mp.sqrt(3) - 1) / L

GAMMA0 = mp.acos(mp.mpf(3) / 4)

def lo_int(v):   # a literal <= v at scale 2^P, with margin
    return int(mp.floor(v * TWO_P)) - ULP
def hi_int(v):
    return int(mp.ceil(v * TWO_P)) + ULP
def encl(v, clamp01=False):
    lo, hi = lo_int(v), hi_int(v)
    if clamp01:
        lo, hi = max(lo, 0), min(hi, TWO_P)
    return lo, hi

# ---- a family: (d, L, J, step) ---------------------------------------------------------------
class Family:
    def __init__(self, d, L, J, step, noceil=False):
        self.d, self.L, self.J, self.step, self.noceil = d, Fraction(L), J, step, noceil
        self.Lm = mp.mpf(self.L.numerator) / self.L.denominator
        self.h = mp.pi / J
        self.m0 = int(mp.floor(GAMMA0 / (2 * self.h)))
        assert self.m0 >= 1 and 2 * self.m0 + 2 <= J
        # x_0 <= gamma0/2 <= x_1, certified via cos(2 m0 h) >= 3/4 >= cos((2 m0 + 2) h)
        assert mp.cos(2 * self.m0 * self.h) >= mp.mpf(3) / 4 >= mp.cos((2 * self.m0 + 2) * self.h)
        half = J // 2
        assert 2 * half == J
        nodes = list(range(self.m0, half, step))
        if nodes[-1] != half:
            nodes.append(half)
        nodes.append(J)
        self.m = nodes                        # m_0 < ... < m_n = J
        self.n = len(nodes) - 1
        self.x = [mi * self.h for mi in nodes]
        # the grid tables
        self.Cbar = [encl(cap(d, mm * self.h), clamp01=True) for mm in range(J + 1)]
        self.Cbar[J] = (TWO_P - ULP, TWO_P)   # C_d(pi) = 1 exactly
        self.cosT = [encl(mp.cos(mm * self.h)) for mm in range(J + 1)]
        self.sinT = [encl(mp.sin(mm * self.h)) for mm in range(J + 1)]
        # b_i
        self.b = []
        for i in range(self.n):
            if self.m[i + 1] <= half:
                r = min(self.Lm / (2 * mp.cos(self.x[i])), mp.sqrt(2), 1 / mp.sin(self.x[i + 1]))
                # the Lean side recomputes this from the shipped 40-bit cos/sin enclosures in
                # interval arithmetic; (1 - d 2^-36) covers that loss (ULP-wide inputs, d-th power)
                self.b.append(lo_int(r ** d * (1 - d * mp.mpf(2) ** -36)))
            else:
                self.b.append(TWO_P)
        # s per unit k: (L/2)^d tan^{d-1}(x_0) / ((d-1) Z_d)
        self.sInt = lo_int((self.Lm / 2) ** d * mp.tan(self.x[0]) ** (d - 1) / ((d - 1) * Zd(d))
                           * (1 - d * mp.mpf(2) ** -36))
        # i_theta: least i with cosT[m_i].lo <= t.hi (x_i >= theta0 up to the enclosure)
        self.tI = encl(t_hole(self.Lm))
        self.itheta = next(i for i in range(1, self.n + 1) if self.cosT[self.m[i]][0] <= self.tI[1])
        assert self.cosT[self.m[self.itheta - 1]][0] > self.tI[1]
        self.TV = 2 * abs(self.b[0]) + sum(abs(self.b[i - 1] - self.b[i]) for i in range(1, self.n))
        # h / Z_d, rounded up
        self.hZ_hi = hi_int(self.h / Zd(d))
        self._fw_cache = None
        self.name = "D%d_J%d_S%d_L%s" % (d, J, step, ("%.2f" % float(self.L)).replace(".", "p"))

    # ---- Theorem FW floor tables, k-independent (shared by all rows of the family) ----
    def fw_tables(self):
        """Per band i (x_0 <= x_i < pi/2) and sub-interval l: the Riemann lower-sum ingredients
        A[i][l] = C_d'(t_a) (lower), B[i][l] = C_{d-1}(arccos(tan(gamma0/2)/tan t_b)) (upper),
        over [t_a, t_b] = the l-th of NSUB equal parts of [x_i, x_{i+1}]; the FW integral from
        gamma0/2 starts inside band 0 (x_0 <= gamma0/2 <= x_1), so band 0 is cut at gamma0/2."""
        if self._fw_cache is not None:
            return self._fw_cache
        d = self.d
        tg = mp.sqrt(mp.mpf(1) / 7)          # tan(gamma0/2) = sqrt((1-3/4)/(1+3/4))
        A, B, W = [], [], []
        for i in range(self.n):
            if self.x[i + 1] > mp.pi / 2 + mp.mpf(10) ** -30:
                A.append(None); B.append(None); W.append(None); continue
            lo = max(self.x[i], GAMMA0 / 2)
            hi = self.x[i + 1]
            if hi <= lo:
                A.append([]); B.append([]); W.append(mp.mpf(0)); continue
            w = (hi - lo) / NSUB
            Ai, Bi = [], []
            for l in range(NSUB):
                ta, tb = lo + l * w, lo + (l + 1) * w
                Ai.append(cap_density(d, ta))
                z = tg / mp.tan(tb)
                Bi.append(cap(d - 1, mp.acos(z)) if z < 1 else mp.mpf(0))
            A.append(Ai); B.append(Bi); W.append(w)
        self._fw_cache = (A, B, W)
        return self._fw_cache

    def fw_literals(self):
        """The per-family FW tables as literals at scale 2^P, one entry per piece q = NSUB*j + l
        of the nfw bands below pi/2 (band 0 cut at gamma0/2): fwLen[q] <= t_b - t_a,
        fwA[q] <= C_d'(t_a), fwB[q] >= C_{d-1}(arccos(tan(gamma0/2)/tan t_b)); the relative
        margin 2^-30 (plus ULP) covers the Lean side's interval recomputation (`fwTabCheck`)."""
        if getattr(self, "_fw_lits", None) is not None:
            return self._fw_lits
        A, B, W = self.fw_tables()
        m = mp.mpf(2) ** -30
        nfw = next((i for i in range(self.n) if A[i] is None), self.n)
        assert all(A[i] is None for i in range(nfw, self.n))
        lenL, AL, BL = [], [], []
        for j in range(nfw):
            assert len(A[j]) == NSUB
            for l in range(NSUB):
                lenL.append(lo_int(W[j] * (1 - m)))
                AL.append(max(0, lo_int(A[j][l] * (1 - m))))
                BL.append(max(0, hi_int(B[j][l] * (1 + m))))
        self._fw_lits = (nfw, lenL, AL, BL)
        return self._fw_lits

    def fw_floor(self, k):
        """f_i at scale 2^P for i = 0..n by the EXACT integer recursion that Lean's `fwRowCheck`
        replays: f_0 = 0; acc = k Cbar[m_0].lo (<= k C_d(gamma0/2)); per FW band j, per piece,
        acc += floor(len * k * A * max(0, 2^P - (k-1) B) / 2^{2P}); f_{j+1} = min(acc, 2^P);
        nodes beyond the FW bands repeat f_{nfw} (G is monotone)."""
        nfw, lenL, AL, BL = self.fw_literals()
        f = [0]
        acc = k * self.Cbar[self.m0][0]
        for j in range(nfw):
            for l in range(NSUB):
                q = NSUB * j + l
                acc += (lenL[q] * k * AL[q] * max(0, TWO_P - (k - 1) * BL[q])) // (TWO_P * TWO_P)
            f.append(min(acc, TWO_P))
        for j in range(nfw, self.n):
            f.append(f[-1])
        return f

    # ---- per-row data ----
    def row(self, k, fw=False):
        d, J = self.d, self.J
        r = {"k": k}
        # j_s: largest j with Cbar[m0 + j].hi <= k Cbar[m0].lo
        kClo = k * self.Cbar[self.m0][0]
        js = 0
        while self.m0 + js + 1 <= J and self.Cbar[self.m0 + js + 1][1] <= kClo:
            js += 1
        r["js"] = js
        # ubar0 = (js + 2) h certified by k Cbar[m0].hi <= Cbar[m0 + js + 2].lo
        assert self.m0 + js + 2 <= J and k * self.Cbar[self.m0][1] <= self.Cbar[self.m0 + js + 2][0], \
            "ubar0 certificate fails (flat C_d?)"
        # small: k C_d(gamma/2) <= k Cbar[m0+1].hi < 1
        assert k * self.Cbar[self.m0 + 1][1] < TWO_P, "k C_d(gamma0/2) >= 1: not a DP row"
        # a_i from f_i
        if fw:
            f = self.fw_floor(k)
            a = []
            for i in range(self.n + 1):
                fi = f[i]
                ai = 0
                while self.m[i] + ai + 1 <= J and self.Cbar[self.m[i] + ai + 1][1] <= fi:
                    ai += 1
                a.append(ai)
            r["f"] = f
        else:
            a = [0] * (self.n + 1)
        r["a"] = a
        # c_i and the per-band g_i (lever b) or the global ones
        # c_i = M_i - m_i from Boole's ceiling k C_d(x_i) (certified: Cbar[M_i].lo >= k Cbar[m_i].hi),
        # and g_i = h sup_{[x_i, M_i h]} C_d' <= h sin^{d-2}(min(M_i h, pi/2))/Z_d (upper)
        # g_0's supremum is over [x_0, x_0 + ubar0] = [m_0 h, (m_0 + j_s + 2) h] (D6), the others
        # over [x_i, M_i h]; sin^{d-2} peaks at pi/2, so the top is min(., J/2)
        c, M, gi = [J] * (self.n + 1), [J] * (self.n + 1), []
        for i in range(self.n + 1):
            kC = k * self.Cbar[self.m[i]][1]
            if kC < TWO_P:
                Mi = self.m[i]
                while self.Cbar[Mi][0] < kC:
                    Mi += 1
                M[i] = Mi
                c[i] = min(J, Mi - self.m[i])
            top = min(self.m0 + js + 2, J // 2) if i == 0 else min(M[i], J // 2)
            gi.append(hi_int(self.h * mp.sin(top * self.h) ** (d - 2) / Zd(d) * (1 + d * 2 ** -36)))
        delta = (2 * abs(self.b[0]) * gi[0] + sum(abs(self.b[i - 1] - self.b[i]) * gi[i]
                                                  for i in range(1, self.n)))
        r["deltaHi"] = -((-delta) // TWO_P) + ULP
        r["c"], r["M"], r["g"] = c, M, gi
        if self.noceil:   # DIAGNOSTIC ONLY (rule 13: the cost of the ceiling, never shipped)
            r["c"] = [J] * (self.n + 1)
            r["deltaHi"] = -((-self.TV * self.hZ_hi) // TWO_P) + ULP
        r["inD"] = [i >= self.itheta for i in range(self.n + 1)]
        r["s"] = k * self.sInt
        eps = eps_dp(d, k)
        tgt = (1 + mp.mpf(eps.numerator) / eps.denominator) * T_d_hi(d)
        r["target"] = int(mp.ceil(tgt * TWO_P)) + 1
        return r

    def G(self, i, j):
        return self.Cbar[min(j + self.m[i], self.J)]

    def dp(self, r):
        """The backward recursion in exact integer arithmetic (floor rounding): P_i, S_i."""
        n, J = self.n, self.J
        Pt = [None] * n
        St = [None] * n
        b = self.b
        # last band: (E) only (n in D always: itheta <= n)
        assert r["inD"][n]
        i = n - 1
        Pt[i] = [(b[i] * TWO_P - b[i] * self.G(i, j)[1]) // TWO_P for j in range(J + 1)]
        for i in range(n - 2, -1, -1):
            a1, c1, inD1 = r["a"][i + 1], r["c"][i + 1], r["inD"][i + 1]
            T = [None] * (J + 1)
            for j in range(a1, c1 + 1):
                T[j] = (b[i] * self.G(i + 1, j)[0] + Pt[i + 1][j] * TWO_P) // TWO_P
            S = [None] * (J + 1)
            cur = None
            for j in range(J, -1, -1):
                if T[j] is not None:
                    cur = T[j] if cur is None else min(cur, T[j])
                S[j] = cur
            # every j must have some admissible j' >= j: S[J] is defined iff c1 = J
            if S[J] is None:
                # no admissible cell at j > c1: the checker never reads S there through (S1), but
                # (B) does; use the last admissible value (a valid lower bound only if no path
                # exists from there — enforce by giving such cells P = (E)-only below).
                for j in range(J, -1, -1):
                    if S[j] is None:
                        S[j] = S[c1] if j > c1 else S[j]
            Pi = []
            for j in range(J + 1):
                v = (S[j] * TWO_P - b[i] * self.G(i, j)[1]) // TWO_P
                if inD1:
                    v = min(v, (b[i] * TWO_P - b[i] * self.G(i, j)[1]) // TWO_P)
                Pi.append(v)
            Pt[i], St[i] = Pi, S
        St[n - 1] = []
        return Pt, St

# ---- an independent re-check of the checker's inequalities (rule 19) ------------------------
def check_cert(fam, r, Pt, St, target=None):
    n, J, b = fam.n, fam.J, fam.b
    tgt = r["target"] if target is None else target
    if len(Pt[0]) != J + 1 or not (0 <= r["js"] <= J):
        return False, "shape"
    if not (tgt <= r["s"] + Pt[0][r["js"]] - r["deltaHi"]):
        return False, "verdict"
    for i in range(n):
        last = (i == n - 1)
        inD = r["inD"][n] if last else r["inD"][i + 1]
        for j in range(J + 1):
            g = fam.G(i, j)
            if inD and not (Pt[i][j] * TWO_P <= b[i] * TWO_P - b[i] * g[1]):
                return False, "E %d %d" % (i, j)
            if last:
                continue
            g1 = fam.G(i + 1, j)
            if r["a"][i + 1] <= j <= r["c"][i + 1] and not (
                    St[i][j] * TWO_P <= b[i] * g1[0] + Pt[i + 1][j] * TWO_P):
                return False, "S1 %d %d" % (i, j)
            if j < J and not (St[i][j] <= St[i][j + 1]):
                return False, "S2 %d %d" % (i, j)
            if not (Pt[i][j] * TWO_P <= St[i][j] * TWO_P - b[i] * g[1]):
                return False, "B %d %d" % (i, j)
    return True, "ok"

# ---- measurement ------------------------------------------------------------------------------
def measure(fam, ks, fw):
    d = fam.d
    print("# dpgen.py CONTENT-HASH %s  family %s  n = %d bands, J = %d, FW %s, Boole ceiling %s, P = %d"
          % (content_hash(), fam.name, fam.n, fam.J, "ON" if fw else "OFF",
             "OFF (DIAGNOSTIC, unsound to ship)" if fam.noceil else "ON", P))
    print("# HELD: ULP = %d, NSUB = %d, nodes = every %d-th grid point in [m0 = %d, J/2] + {J}, "
          "x_0 = %.6f rad (gamma0/2 = %.6f), b = band-endpoint kernel minimum, s closed form, "
          "i_theta = %d (x = %.4f deg)" % (ULP, NSUB, fam.step, fam.m0, float(fam.x[0]),
                                            float(GAMMA0 / 2), fam.itheta,
                                            float(fam.x[fam.itheta] * 180 / mp.pi)))
    print("# T_%d = %.7f; the printed value is (s + P_0(j_s) - Delta)/2^P / T_d; CLEARS iff "
          "value*T >= target = (1 + eps_{d,k}) T_d (eps the Frozen.lean group floor)" % (d, float(T_d(d))))
    # ruler: the closed-form C_d against quadrature at three points
    for t in (mp.mpf("0.5"), mp.mpf(1), mp.mpf(2)):
        q = mp.quad(lambda u: mp.sin(u) ** (d - 2), [0, t]) / Zd(d)
        print("# RULER C_%d(%.1f): closed %.12f  quad %.12f  diff %.1e" % (d, float(t), float(cap(d, t)), float(q), float(abs(cap(d, t) - q))))
    gate_ok = True
    for k in ks:
        r = fam.row(k, fw=fw)
        Pt, St = fam.dp(r)
        ok, why = check_cert(fam, r, Pt, St)
        val = (r["s"] + Pt[0][r["js"]] - r["deltaHi"]) / mp.mpf(TWO_P)
        tgt = r["target"] / mp.mpf(TWO_P)
        clears = r["target"] <= r["s"] + Pt[0][r["js"]] - r["deltaHi"]
        # orientation gate: a planted impossible target must FAIL, a planted trivial one CLEAR
        g1, _ = check_cert(fam, r, Pt, St, target=r["target"] + 10 ** 9 * TWO_P)
        g2, _ = check_cert(fam, r, Pt, St, target=r["target"] - 10 ** 9 * TWO_P)
        gate = (not g1) and g2
        gate_ok = gate_ok and gate
        print("d = %d  k = %2d  value/T = %.6f  target/T = %.6f  margin = %+.6f T  delta/T = %.5f  "
              "js = %d  %s  [recheck %s; gate %s]" % (
                  d, k, float(val / T_d(d)), float(tgt / T_d(d)), float((val - tgt) / T_d(d)),
                  float(r["deltaHi"] / mp.mpf(TWO_P) / T_d(d)), r["js"],
                  "CLEARS" if clears else "does not clear", why, "FIRES" if gate else "DEAD"))
        sys.stdout.flush()
    print("# orientation gate on every row: %s" % ("FIRES" if gate_ok else "DEAD -- REFUSE"))

# ---- emission ---------------------------------------------------------------------------------
def lean_list(xs, per_line=24):
    out = []
    for i in range(0, len(xs), per_line):
        out.append("  " + ", ".join(str(v) for v in xs[i:i + per_line]))
    return "[\n" + ",\n".join(out) + "]"

def lean_pairs(xs, per_line=8):
    out = []
    for i in range(0, len(xs), per_line):
        out.append("  " + ", ".join("(%d, %d)" % v for v in xs[i:i + per_line]))
    return "[\n" + ",\n".join(out) + "]"

def emit_family(fam, outdir):
    path = os.path.join(outdir, "DPFam", fam.name + ".lean")
    if os.path.exists(path):
        return path
    os.makedirs(os.path.dirname(path), exist_ok=True)
    d, J = fam.d, fam.J
    s = []
    s.append("import SausageLean.Small.DPRowCheck\n")
    s.append("/-! Generated by lean/cert-gen-small/dpgen.py (CONTENT-HASH %s): the family\n"
             "`%s` -- d = %d, L = %s, J = %d, node step %d, n = %d bands, m_0 = %d, i_theta = %d,\n"
             "scale 2^%d. Tables: `Cbar` (enclosures of C_d(m pi/J)), `cosT`/`sinT` (enclosures of\n"
             "cos, sin at the grid), `bL` (band kernel minima, lower), `sInt` (s per unit k, lower),\n"
             "`tvHi` (2|b_0| + TV(b)), `hZhi` (h/Z_d, upper). Do not edit. -/\n"
             % (content_hash(), fam.name, d, fam.L, J, fam.step, fam.n, fam.m0, fam.itheta, P))
    s.append("set_option maxHeartbeats 0\n\nnamespace Sausage.Small.DP.Fam.%s\n" % fam.name)
    s.append("def d : Nat := %d\ndef J : Nat := %d\ndef m0 : Nat := %d\ndef itheta : Nat := %d\n"
             % (d, J, fam.m0, fam.itheta))
    s.append("def Lnum : Int := %d\ndef Lden : Nat := %d\n" % (fam.L.numerator, fam.L.denominator))
    s.append("def nodes : List Nat := %s\n" % lean_list(fam.m, 32))
    s.append("def Cbar : List (Int × Int) := %s\n" % lean_pairs(fam.Cbar))
    s.append("def cosT : List (Int × Int) := %s\n" % lean_pairs(fam.cosT))
    s.append("def sinT : List (Int × Int) := %s\n" % lean_pairs(fam.sinT))
    s.append("def bL : List Int := %s\n" % lean_list(fam.b, 12))
    s.append("def sInt : Int := %d\ndef tvHi : Int := %d\ndef hZhi : Int := %d\n"
             % (fam.sInt, fam.TV, fam.hZ_hi))
    s.append("def tI : Int × Int := (%d, %d)\n" % fam.tI)
    s.append("\nend Sausage.Small.DP.Fam.%s\n" % fam.name)
    with open(path, "w") as f:
        f.write("\n".join(s))
    return path

def emit_row(fam, r, Pt, St, outdir):
    name = "R_%s_K%d" % (fam.name, r["k"])
    path = os.path.join(outdir, "DPRow", name + ".lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    n, J = fam.n, fam.J
    F = "Fam.%s" % fam.name
    s = []
    s.append("import DPFam.%s\n" % fam.name)
    s.append("/-! Generated by lean/cert-gen-small/dpgen.py (CONTENT-HASH %s): row d = %d, k = %d of\n"
             "family `%s` (FW %s). Per band: the potential `P<i>` and the suffix minima\n"
             "`S<i>`; the cell checks `w<i>` (`cellsFull`) and `wEnd` (`cellsEnd`) by `decide +kernel`;\n"
             "`walk_ok`, `dpCheck_ok`. Do not edit. -/\n"
             % (content_hash(), fam.d, r["k"], fam.name, "ON" if "f" in r else "OFF"))
    s.append("set_option maxHeartbeats 0\n\nnamespace Sausage.Small.DP.Row.%s\nopen Sausage.Small.DP %s\n" % (name, F))
    s.append("def k : Nat := %d\ndef js : Nat := %d\ndef sL : Int := %d\ndef deltaHi : Int := %d\n"
             "def target : Int := %d\n" % (r["k"], r["js"], r["s"], r["deltaHi"], r["target"]))
    s.append("def aL : List Nat := %s\ndef ML : List Nat := %s\ndef gL : List Int := %s\n"
             % (lean_list(r["a"], 32), lean_list(r["M"], 32), lean_list(r["g"], 12)))
    s.append("def fL : List Int := %s\n" % lean_list(r.get("f", [0] * (n + 1)), 12))
    for i in range(n):
        s.append("def P%d : List Int := %s\n" % (i, lean_list(Pt[i])))
        if i < n - 1:
            s.append("def S%d : List Int := %s\n" % (i, lean_list(St[i])))
    # the bands
    for i in range(n):
        s.append("def B%d : Band := ⟨%d, bandG Cbar %d, P%d, %s, %d, %d, %s⟩\n"
                 % (i, fam.b[i], fam.m[i], i, ("S%d" % i) if i < n - 1 else "[]",
                    r["a"][i], r["c"][i], "true" if r["inD"][i] else "false"))
    s.append("def cert : DPCert := ⟨%d, %d, js, sL, deltaHi, target, [%s], %s⟩\n"
             % (P, J, ", ".join("B%d" % i for i in range(n)), "true" if r["inD"][n] else "false"))
    s.append("def tp : Int := ((2 ^ %d : Nat) : Int)\n" % P)
    for i in range(n - 1):
        s.append("theorem w%d : cellsFull tp B%d.b B%d.a B%d.c B%d.inD 0 B%d.G B%d.P B%d.S B%d.G B%d.P = true := by\n"
                 "  decide +kernel\n" % (i, i, i + 1, i + 1, i + 1, i, i, i, i + 1, i + 1))
    s.append("theorem wEnd : cellsEnd tp B%d.b %s B%d.G B%d.P = true := by\n  decide +kernel\n"
             % (n - 1, "true" if r["inD"][n] else "false", n - 1, n - 1))
    s.append("theorem walk_ok : walk tp %s B0 [%s] = true := by\n"
             % ("true" if r["inD"][n] else "false", ", ".join("B%d" % i for i in range(1, n))))
    for i in range(n - 1):
        s.append("  refine (walk_cons_iff ..).2 ⟨w%d, ?_⟩\n" % i)
    s.append("  exact wEnd\n")
    s.append("theorem dpCheck_ok : dpCheck cert = true := by\n"
             "  refine dpCheck_of_walk cert rfl ?_ ?_ walk_ok\n"
             "  · decide +kernel\n  · decide +kernel\n")
    s.append("\nend Sausage.Small.DP.Row.%s\n" % name)
    with open(path, "w") as f:
        f.write("\n".join(s))
    return path

def emit_fw(fam, outdir):
    """`DPFam/<fam>_fw.lean`: the FW piece tables (`FwLit`) of the family, one list per band.
    Only the bands with x_{j+1} < pi/2 STRICTLY are shipped (`fwHead` requires it: `fw_floor`
    holds below pi/2 and tan is undefined at pi/2); the floors computed by `fw_floor` (which also
    sum the band ending AT pi/2) are unaffected wherever that band contributes zero -- measured
    true on every FW row emitted so far, and checked by Lean's `fwRowCheck` (f_i <= f_nfw beyond).
    Per band: the piece check `fwBandOk ... = true` by `decide +kernel` (`fb<j>`), assembled by
    `fwTabWalk_cons_iff` into `fwTab_ok`. Always (re)written: derived from the generator only."""
    path = os.path.join(outdir, "DPFam", fam.name + "_fw.lean")
    nfw, lenL, AL, BL = fam.fw_literals()
    half = fam.J // 2
    nfw_emit = sum(1 for j in range(nfw) if 2 * fam.m[j + 1] < fam.J)
    assert all(2 * fam.m[j + 1] < fam.J for j in range(nfw_emit)) and 2 * fam.m[nfw_emit] < fam.J
    with open(path, "w") as f:
        f.write("import SausageLean.Small.DPRowFW\nimport DPFam.%s_sem\n\n" % fam.name)
        f.write("/-! Generated by dpgen.py (CONTENT-HASH %s): the Theorem FW piece tables of family `%s`:\n"
                "nfw = %d bands below pi/2 (band 0 cut at gamma0/2), NSUB = %d pieces per band;\n"
                "fwLen <= piece length, fwA <= C_d'(t_a), fwB >= C_{d-1}(arccos(tan(gamma0/2)/tan t_b)). -/\n\n"
                % (content_hash(), fam.name, nfw_emit, NSUB))
        f.write("set_option maxHeartbeats 0\n\nnamespace Sausage.Small.DP.Fam.%s\n\n" % fam.name)
        for j in range(nfw_emit):
            sl = slice(NSUB * j, NSUB * (j + 1))
            f.write("def fl%d : List Int := %s\n" % (j, lean_list(lenL[sl], 16)))
            f.write("def fa%d : List Int := %s\n" % (j, lean_list(AL[sl], 16)))
            f.write("def fb%d : List Int := %s\n" % (j, lean_list(BL[sl], 16)))
        for nm, pre in (("fwLen", "fl"), ("fwA", "fa"), ("fwB", "fb")):
            f.write("def %s : List (List Int) := [%s]\n" % (nm, ", ".join("%s%d" % (pre, j) for j in range(nfw_emit))))
        f.write("def W : FwLit := ⟨%d, fwLen, fwA, fwB⟩\n\n" % nfw_emit)
        for j in range(nfw_emit):
            f.write("theorem tb%d : fwBandOk F gammaHalfI.1 %d 0 fl%d fa%d fb%d = true := by decide +kernel\n"
                    % (j, j, j, j, j))
        f.write("\ntheorem fwTab_ok : W.fwTabCheck F = true := by\n"
                "  refine fwTabCheck_of_walk (by decide +kernel) ?_\n")
        for j in range(nfw_emit):
            f.write("  refine fwTabWalk_cons_iff.2 ⟨tb%d, ?_⟩\n" % j)
        f.write("  exact fwTabWalk_nil\n\n")
        f.write("end Sausage.Small.DP.Fam.%s\n" % fam.name)
    return path


def emit_sem(fam, r, outdir):
    """The family's `FamLit` + `famCheck_ok` (once) and the row's `RowLit` + gates + theorem."""
    # Always (re)written. `bLs`/`sInts` are the CURRENT generator's band minima and s per unit k --
    # the values every row's bands and `s` were emitted with -- rather than the family module's
    # `bL`/`sInt`: a family module emitted by an earlier generator (D6_J600_S1_L2p00, without the
    # d 2^-36 margin) keeps its own, and `famCheck` certifies whichever list `F` carries.
    fp = os.path.join(outdir, "DPFam", fam.name + "_sem.lean")
    with open(fp, "w") as f:
        f.write("import SausageLean.Small.DPRowData\nimport DPFam.%s\n\n" % fam.name)
        f.write("/-! Generated by dpgen.py (CONTENT-HASH %s): the `FamLit` of family `%s` and its gate. -/\n\n"
                % (content_hash(), fam.name))
        f.write("set_option maxHeartbeats 0\n\nnamespace Sausage.Small.DP.Fam.%s\n\n" % fam.name)
        f.write("def bLs : List Int := %s\n" % lean_list(fam.b, 12))
        f.write("def sInts : Int := %d\n\n" % fam.sInt)
        # `noncomputable`: the family data module may carry `nodes` as noncomputable data (the
        # `int_list_def` form of dpgen_il.py), and `F` is only ever evaluated by `decide +kernel`
        f.write("noncomputable def F : FamLit := ⟨d, J, Lnum, Lden, nodes, Cbar, cosT, sinT, bLs, sInts, itheta⟩\n\n")
        f.write("theorem famCheck_ok : F.famCheck = true := by decide +kernel\n\n")
        f.write("end Sausage.Small.DP.Fam.%s\n" % fam.name)
    name = "R_%s_K%d" % (fam.name, r["k"])
    rp = os.path.join(outdir, "DPRow", name + "_sem.lean")
    d, k = fam.d, r["k"]
    L = fam.L
    Lstr = "%d / %d" % (L.numerator, L.denominator) if L.denominator != 1 else "%d" % L.numerator
    five = (d == 5 and 6 <= k <= 11)
    stmt_hole = "tHole (L0five %d)" % k if five else "tHole 2"
    stmt_ker = "wKernel 5 (L0five %d)" % k if five else "wKernel %d 2" % d
    if d == 5:
        tgt_tac = "  norm_num [epsDP, T_five, target, PP%s]\n" % (", L0five" if five else "")
    elif d == 7:
        tgt_tac = "  norm_num [epsDP, T_seven, target, PP]\n"
    else:
        tgt_tac = "  have hT := T_six_lt\n  norm_num [epsDP, target, PP] at hT ⊢\n  linarith\n"
    with open(rp, "w") as f:
        f.write("import SausageLean.Small.DPRowData\nimport DPFam.%s_sem\nimport DPRow.%s\n%s\n"
                % (fam.name, name, ("import SausageLean.Small.DPRowFW\nimport DPFam.%s_fw\n" % fam.name) if "f" in r else ""))
        f.write("/-! Generated by dpgen.py (CONTENT-HASH %s): the `RowLit` of row d = %d, k = %d, its gates, and\n"
                "the row's instance of `lem:dp-bounds` (`Small/Frozen.lean`). -/\n\n" % (content_hash(), d, k))
        f.write("set_option maxHeartbeats 0\n\nnamespace Sausage.Small.DP.Row.%s\nopen Sausage.Small.DP Fam.%s\n\n" % (name, fam.name))
        f.write("noncomputable def R : RowLit := ⟨k, js, ML, aL, fL, gL, deltaHi, target⟩\n\n")
        f.write("theorem rowCheck_ok : R.rowCheck F = true := by decide +kernel\n\n")
        f.write("theorem bandsMatch_ok : R.bandsMatch F cert = true := by decide +kernel\n\n")
        if "f" in r:
            f.write("theorem fwRow_ok : R.fwRowCheck F W = true := by decide +kernel\n\n")
            f.write("theorem floors_ok : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,\n"
                    "    (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) :=\n"
                    "  RowLit.floors_of_fw famCheck_ok rowCheck_ok fwTab_ok fwRow_ok\n\n")
        else:
            f.write("theorem floors_ok : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,\n"
                    "    (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i) :=\n  hf_of_zero (by decide +kernel)\n\n")
        f.write("theorem row_sound : ∀ Ecode ∈ rowClass F.d R.k F.L,\n"
                "    (R.target : ℝ) / 2 ^ PP ≤ ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) :=\n"
                "  RowLit.row_bound famCheck_ok rowCheck_ok bandsMatch_ok dpCheck_ok floors_ok\n\n")
        f.write("theorem target_ge : (1 + epsDP %d %d) * T %d ≤ (R.target : ℝ) / 2 ^ PP := by\n"
                "  rw [show R.target = target from rfl]\n%s\n" % (d, k, d, tgt_tac))
        f.write("/-- `lem:dp-bounds` at `(d, k) = (%d, %d)`, `L = %s`. -/\n" % (d, k, Lstr))
        f.write("theorem dp_row : ∀ Ecode : Finset (E %d), Ecode.card = %d → (∀ η ∈ Ecode, ‖η‖ = 1) →\n"
                "    Separated Ecode gamma0 → zeta Ecode ≤ %s →\n"
                "    (1 + epsDP %d %d) * T %d ≤ ∫ u, %s (alphaE Ecode (u : E %d)) ∂(omega %d) := by\n"
                % (d, k, stmt_hole, d, k, d, stmt_ker, d, d))
        f.write("  intro Ecode hcard hunit hsep hζ\n"
                "  have hL : F.L = %s := by norm_num [FamLit.L, F, Lnum, Lden]\n"
                "  have hd : F.d = %d := rfl\n"
                "  have h := row_sound Ecode ⟨hcard, hunit, hsep, by rw [hL]; %s⟩\n"
                "  rw [hL] at h\n"
                "  exact target_ge.trans h\n\n"
                % (Lstr, d, ("simpa [L0five] using hζ" if five else "exact hζ")))
        f.write("end Sausage.Small.DP.Row.%s\n" % name)
    return fp, rp


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["measure", "emit", "sem"],
                    help="sem: (re)write only the semantic modules (<fam>_sem, <fam>_fw, <row>_sem) "
                         "of existing rows; never touches a family or row data module")
    ap.add_argument("d", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("k2", type=int, nargs="?")
    ap.add_argument("--J", type=int, default=600)
    ap.add_argument("--step", type=int, default=1)
    ap.add_argument("--fw", action="store_true")
    ap.add_argument("--noceil", action="store_true", help="DIAGNOSTIC: drop Boole's ceiling (unsound to ship)")
    ap.add_argument("--L", default=None, help="kernel length; default 2, or L0(k) with --five")
    ap.add_argument("--five", action="store_true", help="d = 5, 6 <= k <= 11 at L0(k) (lem:dp-bounds (b))")
    ap.add_argument("--out", default=os.path.join(HERE, "rows"))
    args = ap.parse_args()
    ks = list(range(args.k, (args.k2 or args.k) + 1))
    if args.five:
        assert args.d == 5
        groups = {}
        for k in ks:
            groups.setdefault(L0five(k), []).append(k)
    else:
        groups = {Fraction(args.L) if args.L else Fraction(2): ks}
    for L, kk in groups.items():
        fam = Family(args.d, L, args.J, args.step, noceil=args.noceil)
        if args.mode == "emit":
            assert not args.noceil
        if args.mode == "measure":
            measure(fam, kk, args.fw)
        elif args.mode == "sem":
            for k in kk:
                r = fam.row(k, fw=args.fw)
                row_path = os.path.join(args.out, "DPRow", "R_%s_K%d.lean" % (fam.name, k))
                if not os.path.exists(row_path):
                    print("SKIPPED d = %d k = %d: no row module %s" % (args.d, k, row_path))
                    continue
                print("sem:", emit_sem(fam, r, args.out))
                if args.fw:
                    print("fw:", emit_fw(fam, args.out))
        else:
            fp = emit_family(fam, args.out)
            print("family:", fp)
            for k in kk:
                r = fam.row(k, fw=args.fw)
                Pt, St = fam.dp(r)
                ok, why = check_cert(fam, r, Pt, St)
                if not ok:
                    print("REFUSED d = %d k = %d: %s" % (args.d, k, why))
                    continue
                print("row:", emit_row(fam, r, Pt, St, args.out))
                print("sem:", emit_sem(fam, r, args.out))
                if args.fw:
                    print("fw:", emit_fw(fam, args.out))

if __name__ == "__main__":
    main()
