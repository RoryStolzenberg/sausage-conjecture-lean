#!/usr/bin/env python3
"""r4599_Bcert.py -- lane r4599, 2026-10-06.  ENGINE.  Registry shard
chain/registry.d/b-row-interval-second-implementation--r4599.md.

A SECOND, INDEPENDENT IMPLEMENTATION of alldh1's certified FW-only row
B(d, k) (chain/alldh1_fwrow_cert.py, python-flint/arb, tan/cot node staircase),
in OUTWARD-ROUNDED INTERVAL ARITHMETIC (mpmath `iv`), written from the
definition as chain/alldrdh3_B.py states it (alldrd's helper; no code shared
with alldh1).  alldrdh3_B.B (a 40-digit FLOAT quadrature, two rules) is
imported READ-ONLY and used ONLY as an in-file containment ruler.

OBJECT (alldrdh3_B.py docstring, verbatim in substance):
  B(d,k) = 1 + k * int_0^{pi/2} (w2(x) - 1) sigma'(x) F_k(x) dx,
    w2 = min(sec x, csc x)^d,  sigma' = sin^{d-2} x / Z_d,  Z_d = int_0^pi sin^{d-2},
    F_k = 1 on [0, gamma0/2];  [1 - (k-1) s(alpha(x))]_+ beyond,
    cos alpha(x) = cot(x)/sqrt7  (tan(gamma0/2) = 1/sqrt7, gamma0 = arccos(3/4)),
    s(alpha) = int_0^alpha sin^{d-3} / Z_{d-1}  (normalised cap measure on S^{d-2}).
  T_d = 2d / ((d-1) Z_d).
TESTED INEQUALITY, IN WORDS: the certified LOWER end of B(d,k) EXCEEDS the
UPPER end of T_d, strictly (V=CLEAR); otherwise V=FAIL.  Absent/NaN -> FAIL.

METHOD (every number below is an mpmath iv interval, outward rounded):
  * g(x) := (w2(x) - 1) sin^{d-2} x is INCREASING on [0, pi/4] ((sec^d - 1) and
    sin^{d-2} both increase) and DECREASING on [pi/4, pi/2] (it equals
    sin^{-2} - sin^{d-2} there; derivative -2cos/sin^3 - (d-2) sin^{d-3} cos < 0).
  * F_k is NONINCREASING on [0, pi/2] (alpha increases with x, s with alpha).
  * N uniform cells in x on [0, pi/2] (N even, so pi/4 is a node).  On a cell
    [a, b] the integrand (>= 0) is >= g_inf * F_k(b) and <= g_sup * F_k(a), with
    g_inf = g(a), g_sup = g(b) left of pi/4 and the reverse right of it.
    LOWER and UPPER Riemann sums enclose the integral.
  * s at every node by the sin-power recursion
        I_n = -cos a sin^{n-1} a / n + (n-1)/n I_{n-2},  I_0 = a, I_1 = 1 - cos a,
    in iv (absolute accuracy is all F needs), alpha = atan2(sqrt(1-c^2), c),
    c = cot(x)/sqrt7 clipped to <= 1; Z_n = I_{n-2}(pi) by the same recursion.
  * F's positive part: the lower sum keeps only cells before the first node
    where 1 - (k-1) s_hi <= 0 (every kept term is a certified lower bound >= 0,
    and dropping nonnegative terms only lowers the sum); the upper sum keeps
    every cell before the first node j where 1 - (k-1) s_lo(j) <= 0 (the TRUE
    F is nonincreasing, so every later cell has true F <= 0, i.e. 0 after
    [.]_+).  Neither needs the enclosures to be monotone; an enclosure that
    PROVES a decrease of s would contradict the object and REFUSES the run.
RULERS AND PLANTS (rule 7 / 19 / 23), printed per d:
  * containment: alldrdh3_B's float B/T at k in {3, 4, 5, 10, 20, 30, 40,
    ceil(d/2), d} must lie in
    [B_lo/T_hi, B_hi/T_lo] (both quadrature rules);
  * s-anchor: s(pi/2) must contain 1/2 exactly (symmetry), and the recursion's
    Z_d must contain sqrt(pi) Gamma((d-1)/2)/Gamma(d/2) (mpmath float, 40 digits);
  * orientation gate on the verdict function (1 +- 1e-12, NaN, None);
  * plant: s_hi scaled by 1.01 (weaker F, the bound's lower direction) at k = 3
    and k = d -- MOVED printed in units of T; zero movement = NON-DISCRIMINATING.
Work budget: N cells per d (fixed), no wall-clock budget (rule 5).
Rule 15: CONTENT-HASH over this file + alldrdh3_B.py (its only project-local
import) on line 1.

usage: python3 -u r4599_Bcert.py --d 45 [--N 100000] --out chain/r4599_out/r4599_Bcert_d45.txt
"""
import argparse
import hashlib
import math
import os
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import alldrdh3_B as RULER                                       # noqa: E402  (float ruler, read-only)

iv = mp.iv
iv.dps = 40


def content_hash():
    h = hashlib.sha256()
    for p in ("r4599_Bcert.py", "alldrdh3_B.py"):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def I_rec(n, c, s, a):
    """int_0^alpha sin^n by the recursion, all arguments iv intervals."""
    p0, p1 = a, 1 - c
    if n == 0:
        return p0
    if n == 1:
        return p1
    spow = s                      # s^{k-1} for k = 2
    for k in range(2, n + 1):
        cur = -c * spow / k + iv.mpf(k - 1) / k * p0
        p0, p1 = p1, cur
        spow = spow * s
    return p1


def Z_of(n):
    """Z_n = int_0^pi sin^{n-2}: I_{n-2}(pi), cos pi = -1, sin pi = 0 exactly."""
    return I_rec(n - 2, iv.mpf(-1), iv.mpf(0), iv.pi)


def lo(x):
    return mp.mpf(x.a)


def hi(x):
    return mp.mpf(x.b)


def verdict(Blo, Thi):
    """CLEAR iff the certified lower end of B STRICTLY exceeds the upper end
    of T_d; None/NaN (absence) is FAIL, never a comparison (rule 11)."""
    if Blo is None or Thi is None:
        return "FAIL"
    if mp.isnan(Blo) or mp.isnan(Thi):
        return "FAIL"
    return "CLEAR" if Blo > Thi else "FAIL"


class Refusal(Exception):
    pass


def tables(d, N):
    """Per-node g enclosures and s enclosures."""
    sq7 = iv.sqrt(7)
    Zd1 = Z_of(d - 1)                      # normaliser of s on S^{d-2}
    half = iv.pi / 2
    G, S = [], []
    for j in range(N + 1):
        x = half * j / N
        sn, cs = iv.sin(x), iv.cos(x)
        if j == 0:
            sn, cs = iv.mpf(0), iv.mpf(1)
        if j == N:
            sn, cs = iv.mpf(1), iv.mpf(0)
        if 2 * j <= N:                     # left formula (valid on [0, pi/4])
            gl = ((1 / cs) ** d - 1) * sn ** (d - 2)
        else:
            gl = None
        if 2 * j >= N:                     # right formula (valid on [pi/4, pi/2])
            gr = 1 / sn ** 2 - sn ** (d - 2)
        else:
            gr = None
        G.append((gl, gr))
        # s(alpha(x))
        if j == 0:
            S.append(iv.mpf(0))
            continue
        if j == N:
            c, sa, a = iv.mpf(0), iv.mpf(1), half
        else:
            c = (cs / sn) / sq7
            if lo(c) >= 1:
                S.append(iv.mpf(0))
                continue
            if hi(c) > 1:
                c = iv.mpf([c.a, 1])
            sa = iv.sqrt(1 - c * c)
            a = iv.atan2(sa, c)
        S.append(I_rec(d - 3, c, sa, a) / Zd1)
    return G, S


def sums(d, N, G, S, Zd, h, k, s_scale=None):
    """Enclosure [B_lo, B_hi] (mpf) of B(d, k)."""
    km1 = k - 1
    sh = [hi(s) for s in S]
    sl = [lo(s) for s in S]
    if s_scale is not None:
        sh = [v * s_scale for v in sh]
    # lower sum: cells j = 0..N-1, F at the RIGHT node j+1 with s_hi
    tot_lo = iv.mpf(0)
    for j in range(N):
        F = 1 - km1 * iv.mpf(sh[j + 1])
        if lo(F) <= 0:
            break
        g = G[j][0] if 2 * (j + 1) <= N else G[j + 1][1]
        gi = max(lo(g), mp.mpf(0))
        tot_lo += iv.mpf(gi) * iv.mpf(lo(F))
    # upper sum: F at the LEFT node j with s_lo; g at the other end
    tot_hi = iv.mpf(0)
    for j in range(N):
        F = 1 - km1 * iv.mpf(sl[j])
        if hi(F) <= 0:
            break
        g = G[j + 1][0] if 2 * (j + 1) <= N else G[j][1]
        tot_hi += iv.mpf(hi(g)) * iv.mpf(min(hi(F), mp.mpf(1)))
    Blo = 1 + k * (h * tot_lo / Zd)
    Bhi = 1 + k * (h * tot_hi / Zd)
    return lo(Blo), hi(Bhi)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--N", type=int, default=100000)
    ap.add_argument("--out", required=True)
    ap.add_argument("--ruler", default="3,4,5,10,20,30,40,mid,d")
    a = ap.parse_args()
    d, N = a.d, a.N
    if N % 2:
        raise SystemExit("N must be even")
    lines = []

    def out(s=""):
        lines.append(s)
        print(s, flush=True)

    out("### r4599_Bcert  CONTENT-HASH %s (sha256[:16] of r4599_Bcert.py + alldrdh3_B.py)" % content_hash())
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit).  No wall-clock datum (rule 5).  mpmath %s, iv.dps %d"
        % (mp.__version__, iv.dps))
    out("TESTED INEQUALITY, IN WORDS: the certified LOWER end of B(d,k) EXCEEDS the UPPER end of T_d (strict).")
    out("HELD: gamma0 = arccos(3/4) (via cot x/sqrt7), L = 2 (w2 = min(sec,csc)^d), c = 1, N = %d uniform x-cells on"
        " [0, pi/2], iv.dps %d." % (N, iv.dps))
    # orientation gate
    og = [(mp.mpf(1) + mp.mpf("1e-12"), mp.mpf(1), "CLEAR"), (mp.mpf(1) - mp.mpf("1e-12"), mp.mpf(1), "FAIL"),
          (mp.mpf(1), mp.mpf(1), "FAIL"), (mp.nan, mp.mpf(1), "FAIL"), (None, mp.mpf(1), "FAIL")]
    ok = all(verdict(b, t) == w for b, t, w in og)
    out("ORIENTATION GATE: verdict(1+1e-12 vs 1) CLEAR, (1-1e-12) FAIL, (1 vs 1) FAIL, NaN FAIL, None FAIL -> %s"
        % ("FIRES (pass)" if ok else "DEAD"))
    if not ok:
        raise SystemExit("ABORT: orientation gate dead")
    Zd = Z_of(d)
    Td = 2 * iv.mpf(d) / ((d - 1) * Zd)
    with mp.workdps(40):
        zg = mp.sqrt(mp.pi) * mp.gamma(mp.mpf(d - 1) / 2) / mp.gamma(mp.mpf(d) / 2)
    zin = lo(Zd) - mp.mpf("1e-35") <= zg <= hi(Zd) + mp.mpf("1e-35")
    out("ANCHOR Z_d: recursion [%s, %s] vs gamma form %s -> %s (width %s)"
        % (mp.nstr(lo(Zd), 25), mp.nstr(hi(Zd), 25), mp.nstr(zg, 25), "CONTAINS" if zin else "MISSES",
           mp.nstr(hi(Zd) - lo(Zd), 3)))
    G, S = tables(d, N)
    sN = S[N]
    s_half = lo(sN) <= mp.mpf(1) / 2 <= hi(sN)
    out("ANCHOR s(pi/2) = 1/2: [%s, %s] -> %s" % (mp.nstr(lo(sN), 25), mp.nstr(hi(sN), 25),
                                                  "CONTAINS" if s_half else "MISSES"))
    mono_bad = sum(1 for j in range(N) if hi(S[j + 1]) < lo(S[j]))
    wmax = max(hi(s) - lo(s) for s in S)
    out("s MONOTONICITY over the %d nodes (an enclosure PROVING a decrease, s_hi(j+1) < s_lo(j), would contradict"
        " the object): violations %d; max s width %s" % (N + 1, mono_bad, mp.nstr(wmax, 3)))
    if mono_bad or not s_half or not zin:
        out("ABORT: an anchor or the monotonicity check failed; no row is certified.")
        raise SystemExit(2)
    h = iv.pi / 2 / N
    Thi, Tlo = hi(Td), lo(Td)
    out("T(%d) in [%s, %s]" % (d, mp.nstr(Tlo, 20), mp.nstr(Thi, 20)))
    out("@ROW fields: d k Blo/T_hi Bhi/T_lo V")
    rows = {}
    for k in range(3, d + 1):
        Blo, Bhi = sums(d, N, G, S, Zd, h, k)
        rows[k] = (Blo, Bhi)
        out("@ROW\t%d\t%d\t%s\t%s\t%s" % (d, k, mp.nstr(Blo / Thi, 12), mp.nstr(Bhi / Tlo, 12), verdict(Blo, Thi)))
    nfail = sum(1 for k in rows if verdict(rows[k][0], Thi) != "CLEAR")
    # plants
    for k in sorted({3, d}):
        Blo_p, _ = sums(d, N, G, S, Zd, h, k, s_scale=mp.mpf("1.01"))
        mv = (Blo_p - rows[k][0]) / Thi
        out("@PLANT\tk=%d s_hi x1.01: Blo/T %s -> %s MOVED %s%s" % (
            k, mp.nstr(rows[k][0] / Thi, 10), mp.nstr(Blo_p / Thi, 10), mp.nstr(mv, 3),
            "  (NON-DISCRIMINATING)" if mv == 0 else ""))
    # containment ruler: alldrdh3_B float quadrature
    ks = []
    for t in a.ruler.split(","):
        kk = d if t == "d" else (d + 1) // 2 if t == "mid" else int(t)
        if 3 <= kk <= d:
            ks.append(kk)
    rfail = 0
    for k in sorted(set(ks)):
        b1, _ = RULER.B(d, k, "src", "tanh-sinh")
        b2, _ = RULER.B(d, k, "src", "gauss-legendre")
        Tf = RULER.T(d)
        r1, r2 = b1 / Tf, b2 / Tf
        lo_r, hi_r = rows[k][0] / Thi, rows[k][1] / Tlo
        ins = lo_r <= r1 <= hi_r and lo_r <= r2 <= hi_r
        rfail += 0 if ins else 1
        out("@RULER\tk=%d alldrdh3_B float B/T TS %s GL %s; certified [%s, %s] -> %s; position in bracket %s"
            % (k, mp.nstr(r1, 14), mp.nstr(r2, 14), mp.nstr(lo_r, 12), mp.nstr(hi_r, 12),
               "INSIDE" if ins else "OUTSIDE", mp.nstr((r1 - lo_r) / (hi_r - lo_r), 3)))
    out("SUMMARY d=%d: %d rows k in [3, %d]; V=FAIL rows %d; ruler OUTSIDE %d; min Blo/T %s at k = %d"
        % (d, len(rows), d, nfail, rfail, mp.nstr(min(rows[k][0] for k in rows) / Thi, 10),
           min(rows, key=lambda k: rows[k][0])))
    out("SCOPE: d = %d alone; every k in [3, %d]; L = 2; N = %d." % (d, d, N))
    out("DONE -- r4599_Bcert terminal marker.")
    with open(a.out, "w") as fh:
        fh.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
