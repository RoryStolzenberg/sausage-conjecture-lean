#!/usr/bin/env python3
r"""gen5h1_simplex.py -- helper gen5h1 (lane gen5).  The REGULAR-SIMPLEX evaluator of
paper/tex/appB-lemmas.tex `lem:simplex-rec` (pass 6a), implemented from the statement.

OBJECT.  d = 5, 2 <= p <= 5, rho_bar rational with -1/(p-1) < rho_bar < 1.  For t_bar >= cos x,

    G_{S_p(gamma)}(x) >= 1 - F_5^p(rho_bar, t_bar)      for every gamma with cos gamma <= rho_bar
                                                          (lem:simplex-rec (iii)),

and F^(j) = F_{5-j}^{p-j}(rho_j, .), rho_j = rho_bar/(1 + j rho_bar), is tabulated level by level from
lem:simplex-rec (iv):

    1 - k sum_m beta_m lam_m^+  <=  F_n^k(rho, t)  <=  1 - k sum_m alpha_m lam_m^-,

over the partition t = s_i < s_{i+1} < ... < s_N = 1 of the level's own node table (a SUFFIX sum per node),
alpha_m <= F_{n-1}^{k-1}(rho', sigma(s_m)), beta_m >= F_{n-1}^{k-1}(rho', sigma(s_{m+1})),
sigma(s) = c s / sqrt(1 - s^2), c = sqrt((1-rho)/(1+rho)), F(rho', infinity) = 1.  Both bounds are carried
at every level (the paper's table form uses only lower bounds at odd j and upper bounds at even j; carrying
both gives the two-sided enclosure the paper mentions after the bullets).  Level p-1 is the single cap
F_{6-p}^1(t) = 1 - C_{6-p}(arccos t), or for p = 5 the S^0 step F_1^1 = 1/2 on [-1, 1), 1 at t >= 1.

ARITHMETIC.  Every shipped number is an Int at scale 2^40 (P = 40), outward: a lower bound rounded DOWN then
widened by ULP = 4 units, an upper bound rounded UP then widened by ULP (the uni5_engine convention, re-typed
here; nothing is imported from uni5_engine on the soundness path).  Transcendentals (C_4, C_2 via arccos; sigma
via sqrt) in mpmath at mp.dps = 40.  C_5(arccos s) = (2 - 3s + s^3)/4 and C_3(arccos s) = (1 - s)/2 are exact
rationals at rational s; their weights lam = C(arccos a) - C(arccos b) are rounded from the exact rational.
Table sums are EXACT integer arithmetic at scale 2^80, then floor/ceil to 2^40 and widened by ULP.

NODES.  Level j >= 1, k >= 2: M+1 equally spaced rationals on [a, 1], a = -r with r a dyadic rational,
r^2 > (1+(k-1)rho)/k and r < 1, so F = 0 at the first node (support identity, checked exactly).  k = 1
levels: M+1 equally spaced rationals on [-1, 1].  Level 0: the same grid plus every query t_bar in [-1, 1).

LOOKUPS.  alpha_m = the level-(j+1) LOWER entry at the largest node tau <= sigma(s_m).lo (0 if none: F >= 0);
beta_m = the level-(j+1) UPPER entry at the smallest node tau >= sigma(s_{m+1}).hi, and 1 (= 2^40) when
s_{m+1} = 1 or no node is >= sigma.hi.  Valid because F^(j+1) is non-decreasing (lem:simplex-rec (i) and the
table-form paragraph).  MONOTONE TIGHTENING (stated in every certificate): after the suffix sums, each table's
lower entries are replaced by their running max from the left and the upper entries by their running min from
the right (F non-decreasing in t), and both are clamped to [0, 2^40] (F is a probability).

INTERFACE (what gen5's pipeline calls):
    simplex_floor(p, rho_bar, tbars, M) -> (lo, hi, cert)
        lo[i] <= 2^40 * G_{S_p(gamma)}(x)  for every x with cos x <= t_bar_i and every gamma with
                                            -1/(p-1) < cos gamma <= rho_bar  (lo is BELOW the true G);
        hi[i] >= 2^40 * G_{S_p(arccos rho_bar)}(arccos t_bar_i)         (an upper bound at x = arccos t_bar_i
                                            and gamma = arccos rho_bar only -- see the REPORT, rule 14 note).
    verify_simplex_cert(cert) -> (ok, why)
        Python ints / Fractions only (no mpmath, no floats).  An INDEPENDENT code path (section VERIFIER below
        shares no function with the builder): sigma enclosures checked exactly through sigma^2 in Q; C_4 / C_2
        enclosures checked through cos-Taylor in fixed point at 2^128 with pi from Machin's formula; C_5 / C_3
        and every weight, lookup value, suffix sum, support identity, monotone closure and the final 1 - F
        recomputed and required to EQUAL the shipped Int (a canonical recheck, which is stronger than a
        soundness-only recheck: it also fails a perturbation in the conservative direction).

MODES.  python3 -u gen5h1_simplex.py rulers | width | floor --p P --rho num/den --x-deg list --M M
writing chain/gen5h1_out/.  Results name this generator and its content hash; no wall-clock data in results
(the width mode writes its per-table run times to a separate .log).
"""
import argparse, bisect, gzip, hashlib, json, math, os, sys, time
from fractions import Fraction
import mpmath as mp

HERE = os.path.dirname(os.path.realpath(__file__))
CHAIN = os.path.join(os.path.dirname(os.path.dirname(HERE)), "chain")   # campaign data and READ-ONLY rulers
OUT = os.path.join(CHAIN, "gen5h1_out")
mp.mp.dps = 40
D = 5
P = 40
ONE = 1 << P
ULP = 4
GEN = "lean/cert-gen-census/gen5h1_simplex.py"


def content_hash(extra=()):
    """sha256[:16] over this file plus the named project-local modules (rule 15).  The soundness path
    (floor, width, verify) imports no project-local module, so `extra` is empty there."""
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__),) + tuple(os.path.join(HERE if os.path.exists(os.path.join(HERE, e)) else CHAIN, e) for e in extra):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def fstr(q):
    q = Fraction(q)
    return "%d/%d" % (q.numerator, q.denominator)


# =============================================================================================================
#                                                 BUILDER
# =============================================================================================================
def _mpq(q):
    return mp.mpf(q.numerator) / q.denominator


def _lo_mp(v):
    return int(mp.floor(v * ONE)) - ULP


def _hi_mp(v):
    return int(mp.ceil(v * ONE)) + ULP


def _lo_q(q):
    return (q.numerator * ONE) // q.denominator - ULP


def _hi_q(q):
    return -((-q.numerator * ONE) // q.denominator) + ULP


def _clamp(v):
    return 0 if v < 0 else (ONE if v > ONE else v)


def _cap_exact(n, s):
    """C_n(arccos s) for n in {3, 5}, exact in Q."""
    if n == 5:
        return (2 - 3 * s + s ** 3) / 4
    if n == 3:
        return (1 - s) / 2
    raise ValueError(n)


def _cap_encl(n, s):
    """(lo, hi) Ints enclosing 2^40 C_n(arccos s), clamped to [0, 2^40]."""
    if n in (3, 5):
        q = _cap_exact(n, s)
        return _clamp(_lo_q(q)), _clamp(_hi_q(q))
    sm = _mpq(s)
    th = mp.acos(sm)
    if n == 4:
        v = (th - sm * mp.sqrt(1 - sm * sm)) / mp.pi
    elif n == 2:
        v = th / mp.pi
    else:
        raise ValueError(n)
    return _clamp(_lo_mp(v)), _clamp(_hi_mp(v))


def support_r(k, rho, K=30):
    """a dyadic r with r^2 > (1+(k-1)rho)/k and r < 1 (k >= 2, rho < 1)."""
    q = (1 + (k - 1) * rho) / k
    m = (q.numerator << (2 * K)) // q.denominator
    r = Fraction(math.isqrt(m) + 1, 1 << K)
    assert r * r > q and r < 1, (k, rho)
    return r


def grid(k, rho, M):
    a = Fraction(-1) if k == 1 else -support_r(k, rho)
    return a, [a + Fraction(i) * (1 - a) / M for i in range(M + 1)]


def _monotone(lo, hi):
    for i in range(1, len(lo)):
        if lo[i] < lo[i - 1]:
            lo[i] = lo[i - 1]
    for i in range(len(hi) - 2, -1, -1):
        if hi[i] > hi[i + 1]:
            hi[i] = hi[i + 1]


def build_cap_level(j, n, rho, nodes):
    L = {"j": j, "n": n, "k": 1, "rho": rho, "kind": "step" if n == 1 else "cap"}
    if n == 1:
        lo = [0 if t < -1 else (ONE // 2 if t < 1 else ONE) for t in nodes]
        L["lo"], L["hi"] = lo, list(lo)
        return L
    C = [_cap_encl(n, t) for t in nodes]
    L["C_lo"] = [c[0] for c in C]
    L["C_hi"] = [c[1] for c in C]
    lo = [_clamp(ONE - c[1]) for c in C]
    hi = [_clamp(ONE - c[0]) for c in C]
    _monotone(lo, hi)
    L["lo"], L["hi"] = lo, hi
    return L


def build_rec_level(j, n, k, rho, nodes, nxt_nodes, nxt):
    N = len(nodes)
    assert nodes[-1] == 1 and nodes[0] > -1 and k >= 2
    L = {"j": j, "n": n, "k": k, "rho": rho, "kind": "rec"}
    # weights lam_m^+- for [s_m, s_{m+1}]
    if n in (3, 5):
        Cq = [_cap_exact(n, t) for t in nodes]
        lam_lo = [max(_lo_q(Cq[m] - Cq[m + 1]), 0) for m in range(N - 1)]
        lam_hi = [_hi_q(Cq[m] - Cq[m + 1]) for m in range(N - 1)]
    else:
        C = [_cap_encl(n, t) for t in nodes]
        L["C_lo"] = [c[0] for c in C]
        L["C_hi"] = [c[1] for c in C]
        lam_lo = [max(C[m][0] - C[m + 1][1], 0) for m in range(N - 1)]
        lam_hi = [C[m][1] - C[m + 1][0] for m in range(N - 1)]
    # sigma enclosures at the nodes s < 1 (mpmath; checked exactly by the verifier through sigma^2)
    cm = mp.sqrt(_mpq((1 - rho) / (1 + rho)))
    sig_lo, sig_hi = [], []
    for t in nodes[:-1]:
        tm = _mpq(t)
        v = cm * tm / mp.sqrt(1 - tm * tm)
        sig_lo.append(_lo_mp(v))
        sig_hi.append(_hi_mp(v))
    # lookups
    a_idx, b_idx, alpha, beta = [], [], [], []
    for m in range(N - 1):
        y = Fraction(sig_lo[m], ONE)
        t = bisect.bisect_right(nxt_nodes, y) - 1
        a_idx.append(t)
        alpha.append(nxt["lo"][t] if t >= 0 else 0)
        if m + 1 == N - 1:
            b_idx.append(-1)
            beta.append(ONE)
        else:
            y = Fraction(sig_hi[m + 1], ONE)
            t = bisect.bisect_left(nxt_nodes, y)
            if t >= len(nxt_nodes):
                b_idx.append(-1)
                beta.append(ONE)
            else:
                b_idx.append(t)
                beta.append(nxt["hi"][t])
    # suffix sums (exact, scale 2^80) and the raw table
    lo = [0] * N
    hi = [0] * N
    SA = SB = 0
    lo[N - 1] = hi[N - 1] = ONE
    q = (1 + (k - 1) * rho) / k
    for i in range(N - 2, -1, -1):
        SA += alpha[i] * lam_lo[i]
        SB += beta[i] * lam_hi[i]
        lo[i] = (ONE * ONE - k * SB) // ONE - ULP
        hi[i] = -((k * SA - ONE * ONE) // ONE) + ULP
        t = nodes[i]
        if t < 0 and t * t > q:          # below the support: F = 0 exactly
            lo[i] = hi[i] = 0
    lo = [_clamp(v) for v in lo]
    hi = [_clamp(v) for v in hi]
    _monotone(lo, hi)
    assert all(l <= h for l, h in zip(lo, hi)), "empty enclosure at level %d" % j
    L.update(lam_lo=lam_lo, lam_hi=lam_hi, sig_lo=sig_lo, sig_hi=sig_hi,
             alpha_idx=a_idx, beta_idx=b_idx, alpha=alpha, beta=beta, lo=lo, hi=hi)
    return L


def simplex_floor(p, rho_bar, tbars, M):
    """(lo, hi, cert); see the module docstring for the exact claim."""
    rho_bar = Fraction(rho_bar)
    tbars = [Fraction(t) for t in tbars]
    assert 2 <= p <= D and rho_bar < 1 and rho_bar * (p - 1) > -1 and M >= 2
    levels = []
    nxt = nxt_nodes = None
    for j in range(p - 1, -1, -1):
        n, k = D - j, p - j
        rho = rho_bar / (1 + j * rho_bar)
        a, nodes = grid(k, rho, M)
        extra = []
        if j == 0:
            q0 = (1 + (k - 1) * rho) / k
            extra = sorted(set(t for t in tbars if t < 1 and not (t < 0 and t * t > q0)))
            nodes = sorted(set(nodes) | set(extra))
        if k == 1:
            L = build_cap_level(j, n, rho, nodes)
        else:
            L = build_rec_level(j, n, k, rho, nodes, nxt_nodes, nxt)
        L["grid"] = {"a": fstr(a), "M": M, "extra": [fstr(t) for t in extra]}
        levels.append(L)
        nxt, nxt_nodes = L, nodes
    pos = {t: i for i, t in enumerate(nxt_nodes)}
    lo, hi = [], []
    q0 = (1 + (p - 1) * rho_bar) / p
    for t in tbars:
        if t >= 1:
            lo.append(0)
            hi.append(0)
        elif t < 0 and t * t > q0:      # below the support of F_5^p: F = 0, G = 1 exactly
            lo.append(ONE)
            hi.append(ONE)
        else:
            assert t >= -1, "t_bar < -1 is not cos of anything"
            i = pos[t]
            lo.append(ONE - nxt["hi"][i])
            hi.append(ONE - nxt["lo"][i])
    cert = {
        "generator": GEN, "content_hash": content_hash(), "d": D, "p": p, "rho_bar": fstr(rho_bar),
        "P": P, "ULP": ULP, "M": M, "mp_dps": mp.mp.dps,
        "claim": "G_lo[i] <= 2^P * G_{S_p(gamma)}(x) for cos x <= tbar_i, -1/(p-1) < cos gamma <= rho_bar (lo BELOW true G); "
                 "G_hi[i] >= 2^P * G_{S_p(arccos rho_bar)}(arccos tbar_i)",
        "monotone_tightening": "lo := running max from the left, hi := running min from the right, clamp [0,2^P]",
        "tbars": [fstr(t) for t in tbars], "G_lo": lo, "G_hi": hi, "levels": [],
    }
    for L in levels:
        C = {kk: v for kk, v in L.items() if kk not in ("rho",)}
        C["rho"] = fstr(L["rho"])
        cert["levels"].append(C)
    return lo, hi, cert


# =============================================================================================================
#                                     VERIFIER  (ints and Fractions only)
# =============================================================================================================
_Q = 128
_SQ = 1 << _Q


def _v_atan_inv(n):
    """(lo, hi) Ints with lo <= 2^128 atan(1/n) <= hi, by the alternating series."""
    K = 60
    lo = hi = 0
    for i in range(2 * K + 1):
        den = (2 * i + 1) * n ** (2 * i + 1)
        fl = _SQ // den
        ce = -((-_SQ) // den)
        if i < 2 * K:                       # even number of terms: a LOWER partial sum
            lo += fl if i % 2 == 0 else -ce
        hi += ce if i % 2 == 0 else -fl     # odd number of terms: an UPPER partial sum
    return lo, hi


def _v_pi():
    a_lo, a_hi = _v_atan_inv(5)
    b_lo, b_hi = _v_atan_inv(239)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


_PI_LO, _PI_HI = _v_pi()


def _v_cos(X):
    """(lo, hi) with lo <= 2^128 cos(X / 2^128) <= hi, for 0 <= X / 2^128 <= 3.3 (alternating Taylor tail)."""
    assert 0 <= X <= 33 * _SQ // 10
    X2 = X * X
    tlo = thi = _SQ
    clo = chi = _SQ
    NT = 44
    for i in range(1, NT + 2):
        den = ((2 * i - 1) * (2 * i)) << (2 * _Q)
        tlo = (tlo * X2) // den
        thi = -((-thi * X2) // den)
        if i == NT + 1:                     # tail bound: |sum_{i > NT}| <= term NT+1 (decreasing terms)
            clo -= thi
            chi += thi
        elif i % 2:
            clo -= thi
            chi -= tlo
        else:
            clo += tlo
            chi += thi
    return clo, chi


def _v_le_q(s, num, scale):
    """s <= num / scale, exactly (s a Fraction)."""
    return s.numerator * scale <= num * s.denominator


def _v_cap_q(n, s):
    if n == 5:
        return (2 - 3 * s + s * s * s) / 4
    return (1 - s) / 2


def _v_round_lo(q):
    return (q.numerator << P) // q.denominator - ULP


def _v_round_hi(q):
    return -((-(q.numerator << P)) // q.denominator) + ULP


def _v_cl(v):
    return min(max(v, 0), ONE)


def _v_g_bounds(s):
    """(lo, hi) Ints with lo <= 2^128 s sqrt(1 - s^2) <= hi."""
    g2 = s * s * (1 - s * s)
    r = math.isqrt((g2.numerator << (2 * _Q)) // g2.denominator)
    return (r, r + 1) if s >= 0 else (-(r + 1), -r)


def _v_check_C(n, s, L, H):
    """True iff L <= 2^40 C_n(arccos s) <= H is PROVED (n in {2, 4}); C_n = (theta - g)/pi, g = s sqrt(1-s^2)
    for n = 4 and g = 0 for n = 2; theta = arccos s in [0, pi], and theta >= X iff s <= cos X on [0, pi]."""
    if not (-1 <= s <= 1):
        return False
    glo, ghi = _v_g_bounds(s) if n == 4 else (0, 0)
    # lower: C >= L/2^40  <=  theta >= X := pi_hi L/2^40 + g_hi  (X rounded UP)
    if L > 0:
        X = -((-_PI_HI * L) >> P) + ghi
        if X > 0:
            if X >= _PI_LO:
                return False
            if not _v_le_q(s, _v_cos(X)[0], _SQ):
                return False
    # upper: C <= H/2^40  <=  theta <= Y := pi_lo H/2^40 + g_lo  (Y rounded DOWN)
    if H < ONE:
        if H < 0:
            return False
        Y = ((_PI_LO * H) >> P) + glo
        if Y < _PI_HI:
            if Y < 0:
                return False
            if s.numerator * _SQ < _v_cos(Y)[1] * s.denominator:     # need s >= cos Y
                return False
    return True


def _v_check_sigma(s, c2, slo, shi):
    """slo/2^40 <= sigma(s) <= shi/2^40 exactly, sigma(s)^2 = c2 s^2/(1 - s^2), sign(sigma) = sign(s)."""
    sg2 = c2 * s * s / (1 - s * s)
    a, b = Fraction(slo, ONE), Fraction(shi, ONE)
    if s >= 0:
        ok_lo = a <= 0 or a * a <= sg2
        ok_hi = b >= 0 and b * b >= sg2
    else:
        ok_lo = a < 0 and a * a >= sg2
        ok_hi = b >= 0 or b * b <= sg2
    return ok_lo and ok_hi


def _v_nodes(g):
    a, M = Fraction(g["a"]), int(g["M"])
    base = [a + Fraction(i) * (1 - a) / M for i in range(M + 1)]
    ex = [Fraction(t) for t in g["extra"]]
    return sorted(set(base) | set(ex))


def _v_mono(lo, hi):
    lo2, hi2 = list(lo), list(hi)
    for i in range(1, len(lo2)):
        lo2[i] = max(lo2[i], lo2[i - 1])
    for i in range(len(hi2) - 2, -1, -1):
        hi2[i] = min(hi2[i], hi2[i + 1])
    return lo2, hi2


def verify_simplex_cert(cert):
    """(ok, why).  Re-checks every shipped number with ints/Fractions only."""
    try:
        if cert["P"] != P or cert["ULP"] != ULP or cert["d"] != D:
            return False, "scale/ULP/d mismatch"
        p = int(cert["p"])
        rb = Fraction(cert["rho_bar"])
        if not (2 <= p <= D and rb < 1 and rb * (p - 1) > -1):
            return False, "p/rho_bar outside lem:simplex-rec's hypotheses"
        levs = cert["levels"]
        if [L["j"] for L in levs] != list(range(p - 1, -1, -1)):
            return False, "level order"
        prev = prev_nodes = None
        for L in levs:
            j, n, k = L["j"], L["n"], L["k"]
            rho = Fraction(L["rho"])
            if n != D - j or k != p - j or rho != rb / (1 + j * rb):
                return False, "level %d: (n, k, rho_j) chain wrong" % j
            if (k >= 2 and not rho * (k - 1) > -1) or not rho < 1:
                return False, "level %d: rho_j outside (-1/(k-1), 1)" % j
            nodes = _v_nodes(L["grid"])
            if j > 0 and L["grid"]["extra"]:
                return False, "extra nodes off level 0"
            if any(nodes[i] >= nodes[i + 1] for i in range(len(nodes) - 1)):
                return False, "level %d: nodes not increasing" % j
            N = len(nodes)
            if len(L["lo"]) != N or len(L["hi"]) != N:
                return False, "level %d: table length" % j
            if k == 1:
                if nodes[0] < -1 or nodes[-1] > 1:
                    return False, "cap level nodes outside [-1, 1]"
                if n == 1:
                    want = [0 if t < -1 else (ONE // 2 if t < 1 else ONE) for t in nodes]
                    if L["lo"] != want or L["hi"] != want:
                        return False, "step level table != F_1^1"
                else:
                    Clo, Chi = L["C_lo"], L["C_hi"]
                    for i, t in enumerate(nodes):
                        if n in (3, 5):
                            q = _v_cap_q(n, t)
                            if Clo[i] != _v_cl(_v_round_lo(q)) or Chi[i] != _v_cl(_v_round_hi(q)):
                                return False, "level %d node %d: exact C_%d rounding" % (j, i, n)
                        elif not _v_check_C(n, t, Clo[i], Chi[i]):
                            return False, "level %d node %d: C_%d enclosure NOT proved" % (j, i, n)
                    lo, hi = _v_mono([_v_cl(ONE - c) for c in Chi], [_v_cl(ONE - c) for c in Clo])
                    if L["lo"] != lo or L["hi"] != hi:
                        return False, "level %d: cap table != 1 - C (with monotone closure)" % j
            else:
                if nodes[-1] != 1 or nodes[0] <= -1:
                    return False, "level %d: partition must run from > -1 to s_N = 1" % j
                # weights
                ll, lh = L["lam_lo"], L["lam_hi"]
                if len(ll) != N - 1 or len(lh) != N - 1:
                    return False, "level %d: weight length" % j
                if n in (3, 5):
                    cq = [_v_cap_q(n, t) for t in nodes]
                    for m in range(N - 1):
                        lam = cq[m] - cq[m + 1]
                        if ll[m] != max(_v_round_lo(lam), 0) or lh[m] != _v_round_hi(lam):
                            return False, "level %d m=%d: lam rounding (exact C_%d)" % (j, m, n)
                else:
                    Clo, Chi = L["C_lo"], L["C_hi"]
                    for i, t in enumerate(nodes):
                        if not _v_check_C(n, t, Clo[i], Chi[i]):
                            return False, "level %d node %d: C_%d enclosure NOT proved" % (j, i, n)
                    for m in range(N - 1):
                        if ll[m] != max(Clo[m] - Chi[m + 1], 0) or lh[m] != Chi[m] - Clo[m + 1]:
                            return False, "level %d m=%d: lam != C-enclosure difference" % (j, m)
                if any(v < 0 for v in lh):
                    return False, "level %d: negative lam^+" % j
                # sigma enclosures
                c2 = (1 - rho) / (1 + rho)
                for i in range(N - 1):
                    if not _v_check_sigma(nodes[i], c2, L["sig_lo"][i], L["sig_hi"][i]):
                        return False, "level %d node %d: sigma enclosure NOT proved" % (j, i)
                # lookups (alpha: tau <= sigma(s_m).lo; beta: tau >= sigma(s_{m+1}).hi or beta = 1)
                for m in range(N - 1):
                    t = L["alpha_idx"][m]
                    if t >= 0:
                        if not _v_le_q(prev_nodes[t], L["sig_lo"][m], ONE):
                            return False, "level %d m=%d: alpha node above sigma.lo" % (j, m)
                        if L["alpha"][m] != prev["lo"][t]:
                            return False, "level %d m=%d: alpha != level-%d lower entry" % (j, m, j + 1)
                    elif t != -1 or L["alpha"][m] != 0:
                        return False, "level %d m=%d: alpha without a node must be 0" % (j, m)
                    t = L["beta_idx"][m]
                    if t >= 0:
                        if m + 1 == N - 1:
                            return False, "level %d: beta at s = 1 must be 1" % j
                        if prev_nodes[t] < Fraction(L["sig_hi"][m + 1], ONE):
                            return False, "level %d m=%d: beta node below sigma.hi" % (j, m)
                        if L["beta"][m] != prev["hi"][t]:
                            return False, "level %d m=%d: beta != level-%d upper entry" % (j, m, j + 1)
                    elif t != -1 or L["beta"][m] != ONE:
                        return False, "level %d m=%d: beta without a node must be 1" % (j, m)
                # suffix sums, support identity, clamp, monotone closure
                q = (1 + (k - 1) * rho) / k
                lo, hi = [0] * N, [0] * N
                lo[-1] = hi[-1] = ONE
                SA = SB = 0
                for i in range(N - 2, -1, -1):
                    SA += L["alpha"][i] * ll[i]
                    SB += L["beta"][i] * lh[i]
                    lo[i] = (ONE * ONE - k * SB) // ONE - ULP
                    hi[i] = -((k * SA - ONE * ONE) // ONE) + ULP
                    t = nodes[i]
                    if t < 0 and t * t > q:
                        lo[i] = hi[i] = 0
                lo, hi = _v_mono([_v_cl(v) for v in lo], [_v_cl(v) for v in hi])
                if L["lo"] != lo:
                    return False, "level %d: lower table != 1 - k sum beta lam^+ (lem:simplex-rec (iv) left)" % j
                if L["hi"] != hi:
                    return False, "level %d: upper table != 1 - k sum alpha lam^- (lem:simplex-rec (iv) right)" % j
            if any(a > b for a, b in zip(L["lo"], L["hi"])):
                return False, "level %d: empty enclosure" % j
            prev, prev_nodes = L, nodes
        # final: G = 1 - F at t_bar (lem:simplex-rec (ii), (iii))
        tb = [Fraction(t) for t in cert["tbars"]]
        if len(cert["G_lo"]) != len(tb) or len(cert["G_hi"]) != len(tb):
            return False, "G length"
        pos = {t: i for i, t in enumerate(prev_nodes)}
        q0 = (1 + (p - 1) * rb) / p
        for i, t in enumerate(tb):
            if t >= 1:
                want_lo, want_hi = 0, 0
            elif t < 0 and t * t > q0:      # support identity at level 0: F_5^p(rho_bar, t) = 0
                want_lo, want_hi = ONE, ONE
            else:
                if t < -1 or t not in pos:
                    return False, "t_bar %s not a level-0 node" % t
                want_lo, want_hi = ONE - prev["hi"][pos[t]], ONE - prev["lo"][pos[t]]
            if cert["G_lo"][i] != want_lo:
                return False, "G_lo[%d] != 2^P - F_hi(t_bar) (lo must be BELOW the true G)" % i
            if cert["G_hi"][i] != want_hi:
                return False, "G_hi[%d] != 2^P - F_lo(t_bar)" % i
        return True, "all checks pass (levels %d..0)" % (p - 1)
    except (KeyError, IndexError, TypeError, ValueError, ZeroDivisionError, AssertionError) as e:
        return False, "malformed certificate: %r" % (e,)


# =============================================================================================================
#                                                  DRIVER
# =============================================================================================================
def tbar_of_deg(xdeg):
    """a dyadic t_bar >= cos x (x in degrees, given as a decimal string or number); the margin of 1 unit at
    2^-40 dominates mpmath's 40-digit error."""
    c = mp.cos(mp.mpf(str(xdeg)) * mp.pi / 180)
    return Fraction(int(mp.ceil(c * ONE)) + 1, ONE)


def _hdr(f, mode, extra=()):
    f.write("STATUS: GENERATED-ARTIFACT (regenerate, don't edit) -- helper gen5h1, lane gen5\n")
    f.write("generator: %s   content sha256[:16] (generator%s): %s\n"
            % (GEN, (" + " + " + ".join(extra)) if extra else " only; no project-local import on this path",
               content_hash(extra)))
    f.write("mode: %s   P = %d (Ints at 2^%d), ULP = %d, mp.dps = %d, d = %d\n" % (mode, P, P, ULP, mp.mp.dps, D))
    f.write("claimed direction, in words: lo is BELOW the true G (lo <= 2^40 G_{S_p(gamma)}(x)); "
            "hi is ABOVE G_{S_p(arccos rho_bar)}(arccos t_bar)\n")


def _plants(cert, f):
    """Rule 19 / 23 plants on a certificate: each must make the verifier FAIL (or PASS where marked)."""
    import copy

    def run(name, mut, expect_ok, moved):
        c = copy.deepcopy(cert)
        desc = mut(c)
        ok, why = verify_simplex_cert(c)
        verdict = "as expected" if ok == expect_ok else "UNEXPECTED -- ABORT"
        f.write("  plant %-34s moved: %-46s -> verifier %s (%s) [%s]\n"
                % (name, desc or moved, "PASS" if ok else "FAIL", why, verdict))
        return ok == expect_ok

    p = cert["p"]
    odd = [L for L in cert["levels"] if L["kind"] == "rec" and L["j"] % 2 == 1]
    recs = [L for L in cert["levels"] if L["kind"] == "rec"]
    c4 = [L for L in cert["levels"] if "C_lo" in L and L["n"] in (2, 4)]
    good = True

    def mid(L):
        return len(L["lo"]) // 2

    if odd:
        jj = odd[0]["j"]

        def m1(c):
            L = [x for x in c["levels"] if x["j"] == jj][0]
            L["beta"][mid(L)] += 1
            return ("beta_m +1 unit at odd level j=%d m=%d (moves 1 - k sum beta lam^+ by k lam^+_m/2^40 = "
                    "%.2e units: conservative direction, sub-unit; only the canonical recheck sees it)"
                    % (jj, mid(L), L["k"] * L["lam_hi"][mid(L)] / ONE))
        good &= run("beta+1 (odd level)", m1, False, "")
    else:
        f.write("  plant beta+1 (odd level)                 ABSENT: p = %d has no odd recursion level (level 1 is the "
                "single cap); the lam^+ plant below covers the left inequality at level 0\n" % p)
    jr = recs[0]["j"]

    def m2(c):
        L = [x for x in c["levels"] if x["j"] == jr][0]
        L["lam_hi"][mid(L)] -= 1
        return "lam^+ -1 unit at level j=%d m=%d" % (jr, mid(L))
    good &= run("lam^+ -1", m2, False, "")
    for du, exp in ((4, True), (5, False)):
        def m3(c, du=du):
            L = [x for x in c["levels"] if x["j"] == jr][0]
            i = mid(L) + 1
            L["sig_lo"][i] += du
            return "sigma.lo +%d units at level j=%d node %d" % (du, jr, i)
        good &= run("sigma.lo +%d (%s)" % (du, "still sound" if exp else "false"), m3, exp, "")
    for L4 in c4[1:]:                    # every further C_2 / C_4 level: the same false plant
        def m4b(c, jb=L4["j"]):
            L = [x for x in c["levels"] if x["j"] == jb][0]
            i = mid(L) + 3
            L["C_hi"][i] -= 6
            return "C_%d.hi -6 units (false) at level j=%d node %d" % (L["n"], jb, i)
        good &= run("C.hi -6 (false), level %d" % L4["j"], m4b, False, "")
    if c4:
        jc = c4[0]["j"]

        def m4(c):
            L = [x for x in c["levels"] if x["j"] == jc][0]
            i = mid(L) + 3
            L["C_hi"][i] -= 6
            return "C_%d.hi -6 units (false) at level j=%d node %d" % (L["n"], jc, i)
        good &= run("C.hi -6 (false)", m4, False, "")
        # resolution of the PRIMITIVE checks, called directly (a full-cert plant of a still-sound value
        # would FAIL by the canonical recheck of the weights, which is not what is being measured here)
        for L in c4:
            jc = L["j"]
            nodes = _v_nodes(L["grid"])
            idx = [i for i in range(1, len(nodes) - 1, max(1, (len(nodes) - 2) // 25))]
            cnt = {}
            for i in idx:
                s, lo_, hi_ = nodes[i], L["C_lo"][i], L["C_hi"][i]
                for tag, args in (("as shipped", (lo_, hi_)), ("hi-4", (lo_, hi_ - 4)), ("lo+4", (lo_ + 4, hi_)),
                                  ("hi-5", (lo_, hi_ - 5)), ("lo+5", (lo_ + 5, hi_))):
                    cnt.setdefault(tag, [0, 0])
                    cnt[tag][0 if _v_check_C(L["n"], s, *args) else 1] += 1
            expect = {"as shipped": 0, "hi-4": 0, "lo+4": 0, "hi-5": 1, "lo+5": 1}   # 0: all proved, 1: none proved
            okc = all((cnt[t][1] == 0) if e == 0 else (cnt[t][0] == 0) for t, e in expect.items())
            good &= okc
            f.write("  primitive C_%d check at %d nodes of level j=%d (proved/refused): %s -> %s "
                    "(shipped bounds carry ceil/floor + 4 units: -4 keeps them true, -5 makes them false; the check "
                    "must prove the first three and refuse the last two)\n"
                    % (L["n"], len(idx), jc, ", ".join("%s %d/%d" % (t, cnt[t][0], cnt[t][1]) for t in expect),
                       "as expected" if okc else "UNEXPECTED -- ABORT"))
    Ls = recs[0]
    nodes = _v_nodes(Ls["grid"])
    rho = Fraction(Ls["rho"])
    c2 = (1 - rho) / (1 + rho)
    idx = [i for i in range(1, len(nodes) - 1, max(1, (len(nodes) - 2) // 25))]
    cnt = {}
    for i in idx:
        s, a_, b_ = nodes[i], Ls["sig_lo"][i], Ls["sig_hi"][i]
        for tag, args in (("as shipped", (a_, b_)), ("lo+4", (a_ + 4, b_)), ("hi-4", (a_, b_ - 4)),
                          ("lo+5", (a_ + 5, b_)), ("hi-5", (a_, b_ - 5))):
            cnt.setdefault(tag, [0, 0])
            cnt[tag][0 if _v_check_sigma(s, c2, *args) else 1] += 1
    expect = {"as shipped": 0, "lo+4": 0, "hi-4": 0, "lo+5": 1, "hi-5": 1}
    oks = all((cnt[t][1] == 0) if e == 0 else (cnt[t][0] == 0) for t, e in expect.items())
    good &= oks
    f.write("  primitive sigma check at %d nodes of level j=%d (proved/refused): %s -> %s\n"
            % (len(idx), Ls["j"], ", ".join("%s %d/%d" % (t, cnt[t][0], cnt[t][1]) for t in expect),
               "as expected" if oks else "UNEXPECTED -- ABORT"))

    def m5(c):
        L = [x for x in c["levels"] if x["j"] == jr][0]
        m = mid(L)
        t = L["alpha_idx"][m] + 1
        prevL = [x for x in c["levels"] if x["j"] == jr + 1][0]
        L["alpha_idx"][m] = t
        L["alpha"][m] = prevL["lo"][t]
        return "alpha_idx +1 node (value re-read) at level j=%d m=%d" % (jr, m)
    good &= run("alpha lookup one node right", m5, False, "")

    def m6(c):
        c["G_lo"][0] += 1
        return "final G_lo[0] +1 unit"
    good &= run("G_lo +1 (orientation)", m6, False, "")
    return good


def mode_floor(a):
    p, rho = a.p, Fraction(a.rho)
    xs = [x.strip() for x in a.x_deg.split(",")]
    tb = [tbar_of_deg(x) for x in xs]
    lo, hi, cert = simplex_floor(p, rho, tb, a.M)
    ok, why = verify_simplex_cert(cert)
    os.makedirs(OUT, exist_ok=True)
    stem = "gen5h1_floor_p%d_rho%d-%d_M%d" % (p, rho.numerator, rho.denominator, a.M)
    with gzip.open(os.path.join(OUT, stem + ".cert.json.gz"), "wt") as g:
        json.dump(cert, g, separators=(",", ":"))
    with open(os.path.join(OUT, stem + ".txt"), "w") as f:
        _hdr(f, "floor")
        f.write("p = %d, rho_bar = %s, M = %d; certificate %s.cert.json.gz\n" % (p, fstr(rho), a.M, stem))
        f.write("%8s %26s %16s %16s %14s %14s\n" % ("x_deg", "t_bar (>= cos x)", "G_lo (Int)", "G_hi (Int)",
                                                 "G_lo", "width"))
        for x, t, l, h in zip(xs, tb, lo, hi):
            f.write("%8s %26s %16d %16d %14.10f %14.3e\n" % (x, fstr(t), l, h, l / ONE, (h - l) / ONE))
        f.write("verify_simplex_cert: %s (%s)\n" % ("OK" if ok else "FAIL", why))
        f.write("plants (each must behave as marked; rule 19/23):\n")
        good = _plants(cert, f)
        f.write("plant battery: %s\n" % ("ALL AS EXPECTED" if good else "SOME UNEXPECTED -- DO NOT USE"))
    print(open(os.path.join(OUT, stem + ".txt")).read())
    return 0 if (ok and good) else 1


def mode_width(a):
    os.makedirs(OUT, exist_ok=True)
    xs = ["30", "45", "60", "75"]
    tb = [tbar_of_deg(x) for x in xs]
    rho = Fraction(3, 4)
    rows = []
    logf = open(os.path.join(OUT, "gen5h1_width.log"), "w")
    for M in (500, 2000, 8000, 32000):
        t0 = time.time()
        lo, hi, cert = simplex_floor(5, rho, tb, M)
        t1 = time.time()
        ok, why = (verify_simplex_cert(cert) if M <= a.verify_max else (None, "not re-verified (M > --verify-max)"))
        t2 = time.time()
        logf.write("M=%d build %.1f s, verify %.1f s\n" % (M, t1 - t0, t2 - t1))
        logf.flush()
        print("M=%d build %.1f s verify %.1f s ok=%s" % (M, t1 - t0, t2 - t1, ok), flush=True)
        rows.append((M, lo, hi, ok, why, [max(h - l for l, h in zip(L["lo"], L["hi"])) for L in cert["levels"]]))
    with open(os.path.join(OUT, "gen5h1_width.txt"), "w") as f:
        _hdr(f, "width")
        f.write("HELD (printed in every row, rule 19): p = 5, rho_bar = 3/4 (gamma = arccos 3/4 = 41.4096 deg), "
                "t_bar = ceil(2^40 cos x + 1)/2^40, grids equally spaced, budget = M (rule 5)\n")
        f.write("width = (hi - lo)/2^40 of G at x; level widths = max_i (hi - lo)/2^40 of each level table "
                "j = 4..0\n")
        for M, lo, hi, ok, why, lw in rows:
            f.write("M=%6d  " % M + "  ".join("x=%s: lo=%.8f w=%.3e" % (x, l / ONE, (h - l) / ONE)
                                              for x, l, h in zip(xs, lo, hi)))
            f.write("  | level widths " + " ".join("%.2e" % (w / ONE) for w in lw))
            f.write("  | verify: %s [p=5 rho=3/4]\n" % (why if ok is None else ("OK" if ok else "FAIL " + why)))
        f.write("\nwidth x M (O(1/M) convergence would hold this roughly constant):\n")
        for M, lo, hi, ok, why, lw in rows:
            f.write("M=%6d  " % M + "  ".join("x=%s: %.4f" % (x, (h - l) / ONE * M) for x, l, h in zip(xs, lo, hi))
                    + "\n")
    logf.close()
    print(open(os.path.join(OUT, "gen5h1_width.txt")).read())
    return 0


def mode_rulers(a):
    import numpy as np
    sys.path[:0] = [HERE, CHAIN]
    import subcert1_qdcert as SQ          # READ-ONLY ruler (rule 2): qd_profile
    import uni5_engine as U               # READ-ONLY ruler (rule 2): lens5, cap5
    extra = ("subcert1_qdcert.py", "corner1_iv.py", "uni5_engine.py")
    os.makedirs(OUT, exist_ok=True)
    f = open(os.path.join(OUT, "gen5h1_rulers.txt"), "w")
    _hdr(f, "rulers", extra)
    M = a.M
    f.write("HELD: M = %d for this module (every row), qd_profile M = %d, MC N = %d seed 20261009\n"
            % (M, a.qd_M, a.nmc))
    allgood = True

    # ---------------- R1: subcert1 qd_profile, shared nodes -----------------------------------------------
    f.write("\n(R1) subcert1_qdcert.qd_profile(5, p, rho, M_qd) -> enclosure [1 - Fhi, 1 - Flo] of G at their "
            "nodes s (float64 = exact dyadics, used as our t_bar).  Tested: the two enclosures INTERSECT at every "
            "shared node.\n")
    for p, rho in ((5, Fraction(3, 4)), (5, Fraction(7499, 10000)), (5, Fraction(1, 2)), (3, Fraction(3, 4)),
                   (4, Fraction(1, 5))):
        S, Flo, Fhi = SQ.qd_profile(5, p, rho, a.qd_M)
        S = np.asarray(S)
        sel = [i for i in range(len(S)) if 1e-6 < 1 - float(Fhi[i]) and 1 - float(Flo[i]) < 1 - 1e-6]
        sel = sel[:: max(1, len(sel) // 40)]
        tb = [Fraction(float(S[i])) for i in sel]
        lo, hi, cert = simplex_floor(p, rho, tb, M)
        gaps, dU, dO, wo, wt, inside, posn = [], [], [], [], [], 0, []
        for (i, l, h) in zip(sel, lo, hi):
            to_lo, to_hi = 1 - float(Fhi[i]), 1 - float(Flo[i])
            ol, oh = l / ONE, h / ONE
            gaps.append(max(ol, to_lo) - min(oh, to_hi))
            md = abs((ol + oh) / 2 - (to_lo + to_hi) / 2)
            wo.append(oh - ol)
            wt.append(to_hi - to_lo)
            dU.append(md / max(oh - ol, to_hi - to_lo))
            dO.append(md / (oh - ol))
            inside += (ol <= to_lo and to_hi <= oh)
            posn.append(((to_lo + to_hi) / 2 - ol) / (oh - ol))
        inter = all(g <= 0 for g in gaps)
        allgood &= inter
        # orientation gate: an enclosure planted above theirs by 2 x (both widths) must be flagged disjoint
        k0 = len(sel) // 2
        i0 = sel[k0]
        fake_lo = (1 - float(Flo[i0])) + 2 * (wo[k0] + wt[k0]) + 1e-12
        gate = max(fake_lo, 1 - float(Fhi[i0])) - min(fake_lo + wo[k0], 1 - float(Flo[i0])) > 0
        allgood &= gate
        f.write("  p=%d rho=%-11s nodes=%2d (s in [%.4f, %.4f], 1e-6 < G < 1 - 1e-6)  intersect at every node: %s "
                "(max gap %.2e; <= 0 is overlap);  their enclosure INSIDE ours at %d/%d nodes;  max |mid diff| = "
                "%.3f x the wider width = %.3f x our width;  their midpoint sits at fraction %.3f (median; min %.3f, max %.3f) of our [lo, hi];  our width %.2e..%.2e, theirs %.2e..%.2e;  orientation "
                "gate (planted disjoint enclosure flagged): %s  [M=%d, M_qd=%d]\n"
                % (p, fstr(rho), len(sel), float(S[sel[0]]), float(S[sel[-1]]), inter, max(gaps), inside, len(sel),
                   max(dU), max(dO), sorted(posn)[len(posn) // 2], min(posn), max(posn), min(wo), max(wo), min(wt), max(wt), gate, M, a.qd_M))

    # ---------------- R2: p = 2 identity G = 2 C_5(x) - ell_5(x, gamma) ------------------------------------
    f.write("\n(R2) kind-different: G_{S_2(gamma)}(x) = 2 C_5(x) - ell_5(x, gamma) (uni5_engine.lens5 closed form, "
            "read-only), at x = arccos t_bar.  Tested: lo <= 2^40 (2C_5 - ell_5) <= hi.\n")
    for rho in (Fraction(3, 4), Fraction(1, 2), Fraction(0)):
        xs = ["25", "35", "45", "60", "80"]
        tb = [tbar_of_deg(x) for x in xs]
        lo, hi, cert = simplex_floor(2, rho, tb, M)
        g = mp.acos(_mpq(rho)) if rho != 0 else mp.pi / 2
        for x, t, l, h in zip(xs, tb, lo, hi):
            xx = mp.acos(_mpq(t))
            V = 2 * U.cap5(xx) - U.lens5(xx, g)
            Vi = V * ONE
            cont = (l <= Vi <= h)
            fake = Vi + 2 * (h - l) + 8           # orientation gate: a value ABOVE hi must be flagged
            gate = not (l <= fake <= h)
            allgood &= cont and gate
            f.write("  rho=%-4s x=%s deg: identity %.12f  in [%.12f, %.12f] (width %.2e): %s; slack below "
                    "%.2e above %.2e; planted value above hi flagged: %s  [p=2, M=%d]\n"
                    % (fstr(rho), x, float(V), l / ONE, h / ONE, (h - l) / ONE, cont, float(Vi - l) / ONE,
                       float(h - Vi) / ONE, gate, M))

    # ---------------- R3: anchors and Monte Carlo ----------------------------------------------------------
    f.write("\n(R3a) anchors: t_bar = 1 -> G_lo = 0; t_bar = -1 -> G_hi >= 2^40 (G = 1).\n")
    for p in (2, 3, 4, 5):
        lo, hi, cert = simplex_floor(p, Fraction(3, 4), [Fraction(1), Fraction(-1)], M)
        okA = lo[0] == 0 and hi[1] >= ONE
        allgood &= okA
        f.write("  p=%d rho=3/4: t=1 -> (lo, hi) = (%d, %d); t=-1 -> (lo, hi) = (%d, %d) [2^40 = %d]: %s\n"
                % (p, lo[0], hi[0], lo[1], hi[1], ONE, okA))
    f.write("\n(R3b) Monte Carlo containment, N = %d uniform points on S^4 (numpy seed 20261009): "
            "[G_MC - 4 se, G_MC + 4 se] must meet [lo, hi]; orientation gate: G_MC shifted by +(8 se + width) "
            "must be flagged.\n" % a.nmc)
    rng = np.random.default_rng(20261009)
    for p, rho, x in ((5, Fraction(3, 4), "45"), (3, Fraction(1, 2), "40"), (4, Fraction(-1, 5), "35")):
        t = tbar_of_deg(x)
        lo, hi, cert = simplex_floor(p, rho, [t], M)
        Gm = np.eye(p) * (1 - float(rho)) + float(rho)
        Lc = np.linalg.cholesky(Gm)                       # rows = xi_i in R^p, <xi_i, xi_j> = rho
        Xi = np.zeros((p, 5))
        Xi[:, :p] = Lc
        hits = 0
        done = 0
        while done < a.nmc:
            b = min(500000, a.nmc - done)
            u = rng.standard_normal((b, 5))
            u /= np.linalg.norm(u, axis=1, keepdims=True)
            hits += int(np.sum((u @ Xi.T).max(axis=1) >= float(t)))
            done += b
        G = hits / a.nmc
        se = math.sqrt(G * (1 - G) / a.nmc)
        l, h = lo[0] / ONE, hi[0] / ONE
        meet = (G + 4 * se >= l) and (G - 4 * se <= h)
        Gf = G + 8 * se + (h - l)
        gate = not ((Gf + 4 * se >= l) and (Gf - 4 * se <= h))
        allgood &= meet and gate
        f.write("  p=%d rho=%s x=%s deg (t_bar=%s): G_MC = %.6f +- %.6f (4 se); [lo, hi] = [%.8f, %.8f]: meet %s; "
                "orientation gate flagged: %s\n" % (p, fstr(rho), x, fstr(t), G, 4 * se, l, h, meet, gate))

    f.write("\nRULERS VERDICT: %s\n" % ("ALL PASS (every ruler above RAN and printed)" if allgood
                                       else "SOME FAILED -- see rows"))
    f.close()
    print(open(os.path.join(OUT, "gen5h1_rulers.txt")).read())
    return 0 if allgood else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["rulers", "width", "floor"])
    ap.add_argument("--p", type=int, default=5)
    ap.add_argument("--rho", type=str, default="3/4")
    ap.add_argument("--x-deg", type=str, default="30,45,60,75")
    ap.add_argument("--M", type=int, default=2000)
    ap.add_argument("--qd-M", type=int, default=200001)
    ap.add_argument("--nmc", type=int, default=2000000)
    ap.add_argument("--verify-max", type=int, default=32000)
    a = ap.parse_args()
    return {"rulers": mode_rulers, "width": mode_width, "floor": mode_floor}[a.mode](a)


if __name__ == "__main__":
    sys.exit(main())
