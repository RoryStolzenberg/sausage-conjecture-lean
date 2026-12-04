#!/usr/bin/env python3
"""alld_stair.py -- lane `alld` (lead).  Registry shard chain/registry.d/fw-row-staircase-lemma-probe--alld.md.

THE FINITE CHECK OF AN ALL-d LEMMA for the FW-only row bound (object: chain/alldh1_REPORT.md sec 1):

    B(d,k) := 1 + k int_0^{pi/2} (w2 - 1) sigma' F_k dx  >  T_d     for every d >= D and every k in [3, d].

Notation. N_d = 1/Z_d, Z_m = int_0^pi sin^{m-2}  (Z_2 = pi, Z_3 = 2, Z_m = (m-3)/(m-2) Z_{m-2});  T_d Z_d = 2d/(d-1)
EXACTLY (T_d = 2 kappa_{d-1}/kappa_d).  t = cot x on [pi/4, pi/2].  Elementary cap bound (cap of radius alpha on
S^{d-2}, cos alpha = t/sqrt7 = tan(gamma0/2)/tan x):
    s(alpha) <= shat_d(t) := sqrt7 (1 - t^2/7)^{(d-2)/2} / ((d-2) t Z_{d-1})
(from int_0^a sin^{n-2} <= sin^{n-1}a / ((n-1) cos a), n = d-1).

STEP 1 (a lower bound with only elementary terms).  On a t-piece [a, b] subset of (0, 1]:
    int (w2 - 1) sigma' = N_d [(b - a) - int_a^b (1 + t^2)^{-d/2} dt] >= N_d (b - a)(1 - (1 + a^2)^{-d/2}),
and F_k >= [1 - (k-1) shat_d(a)]_+ on the piece (F_k non-increasing in x; x is largest at t = a).  Dropping
[0, pi/4] and t < 1/M (non-negative integrand) and the constant 1 of B (positive):
    B(d,k) / (N_d)  >=  S_k(d) := k sum_{i=1}^{M-1} (1/M)(1 - (1 + a_i^2)^{-d/2}) [1 - (k-1) shat_d(a_i)]_+,  a_i = i/M,
so  S_k(d) > 2d/(d-1)  implies  B(d,k) > T_d.
For k in [K0, d] (one piece [a, 1]):  S_k(d) >= LB(d) := K0 (1 - a)(1 - (1 + a^2)^{-d/2})(1 - (d-1) shat_d(a))
provided 1 - (d-1) shat_d(a) >= 0.

STEP 2 (monotone in d; analytic, written in chain/alld_REPORT.md sec 3).  (M1) Z_{d-1}/Z_d <= (d-1)/(d-2) by
log-convexity of Gamma, so shat_{d+1}(t)/shat_d(t) <= (1 - t^2/7)^{1/2} < 1: shat_d is strictly DECREASING in d.
(M2) 1 - (1 + a^2)^{-d/2} is increasing in d.  (M3) 2d/(d-1) is decreasing.  Hence S_k(D) > 2D/(D-1) gives the same
at every d >= D, for each fixed k.  (M4) (d-1) shat_d(a) is decreasing in d once (d/(d-1))(1 - a^2/7)^{1/2} < 1,
and that factor decreases in d; so the big-k inequality at D, plus (M4) at D, gives it at every d >= D.

WHAT THIS SCRIPT CERTIFIES (mpmath iv, outward rounding), at each D in the list: S_k(D) > 2D/(D-1) for
k in [3, K0 - 1]; 1 - (D-1) shat_D(a) > 0; LB(D) > 2D/(D-1); (D/(D-1))(1 - a^2/7)^{1/2} < 1.  Together with STEP 2
that is B(d,k) > T_d for every d >= D, k in [3, d].
TESTED INEQUALITY, IN WORDS: the certified LOWER end of the left side EXCEEDS the UPPER end of 2D/(D-1), strictly.

RULERS: (R1) Z_{D-1}/Z_D <= (D-1)/(D-2) and T_D Z_D = 2D/(D-1) checked numerically at 60 digits (mp.gamma);
(R2) the lemma's implied B/T = (Z_D + S_k)(D-1)/(2D) printed beside alldh1's certified B_lo/T (chain/alldh1_FWROW_
shard*.txt, a different engine): the lemma's value must be BELOW it (it is a weaker lower bound) and the gap is the
cost of STEP 1 (rule 13); (R3) a float scan of S_k(d), LB(d) over d in [D, 10^6], which must never fall below the
value at D (a ruler on STEP 2, not a substitute for it).
PLANTS / GATES: (G1) orientation: the verdict routine fed the false threshold S(1 + 1e-3) must read FAIL; (G2) k = 2
must read FAIL; (G3) shat x 1.01 must lower every S_k; (G4) D = 60 at k = 3 must read FAIL (the float exploration
gives 0.898 there); (G5) an absent input (None) reads FAIL, never a comparison (rule 11).
Budget: WORK (the D list, M pieces, the k range); no wall clock (rule 5).
"""
import hashlib, os, sys, glob, re
import mpmath as mp
from mpmath import iv

HERE = os.path.dirname(os.path.abspath(__file__))
ENGINE_HASH = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:16]
iv.prec = 256
mp.mp.dps = 60

# (D, M, K0, a) -- chosen from a float exploration (scratchpad), then certified here.
PLAN = [(100, 400, 11, mp.mpf('0.75')), (200, 400, 6, mp.mpf('0.61'))]
PLANT_D60 = (60, 400)


def Zexact(m):
    """Z_m = int_0^pi sin^{m-2} as an iv interval, by the exact recursion from Z_2 = pi, Z_3 = 2."""
    z = iv.pi if m % 2 == 0 else iv.mpf(2)
    j = 2 if m % 2 == 0 else 3
    while j < m:
        j += 2
        z = z * iv.mpf(j - 3) / iv.mpf(j - 2)
    return z


def shat(d, t, Zdm1, scale=1):
    t = iv.mpf(t)
    return iv.mpf(scale) * iv.sqrt(7) * (1 - t * t / 7) ** (iv.mpf(d - 2) / 2) / ((d - 2) * t * Zdm1)


def lo(x):
    return mp.mpf(x.a)


def hi(x):
    return mp.mpf(x.b)


def verdict(left, right):
    """CLEAR iff the lower end of `left` exceeds the upper end of `right`.  Absent input -> FAIL (rule 11)."""
    if left is None or right is None:
        return 'FAIL(absent)'
    return 'CLEAR' if lo(left) > hi(right) else 'FAIL'


def S_k(d, k, M, Zdm1, scale=1):
    acc = iv.mpf(0)
    for i in range(1, M):
        a = iv.mpf(i) / M
        g = 1 - (1 + a * a) ** (-iv.mpf(d) / 2)
        F = 1 - (k - 1) * shat(d, a, Zdm1, scale)
        Flo = max(mp.mpf(0), lo(F))
        if Flo == 0:
            continue
        acc += g * iv.mpf([Flo, Flo]) / M
    return k * acc


def big_k(d, K0, a, Zdm1):
    a = iv.mpf(a)
    F = 1 - (d - 1) * shat(d, a, Zdm1)
    g = 1 - (1 + a * a) ** (-iv.mpf(d) / 2)
    return F, K0 * (1 - a) * g * F


def alldh1_blo(d):
    out = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'alldh1_FWROW_shard*of12.txt'))):
        for line in open(f):
            m = re.match(r'ROW d=(\d+) k=(\d+) Blo/T=([0-9.]+)', line)
            if m and int(m.group(1)) == d:
                out[int(m.group(2))] = mp.mpf(m.group(3))
    return out


def fl(x):
    return float((lo(x) + hi(x)) / 2)


def fscan(d, k, M, K0, a):
    """FLOAT evaluation of S_k(d) (k >= 3) or LB(d) (k = None) for the monotonicity ruler."""
    Zd1 = float(mp.sqrt(mp.pi) * mp.gamma(mp.mpf(d - 2) / 2) / mp.gamma(mp.mpf(d - 1) / 2))
    def sh(t):
        return float(mp.sqrt(7) * mp.power(1 - mp.mpf(t) ** 2 / 7, mp.mpf(d - 2) / 2) / ((d - 2) * mp.mpf(t) * Zd1))
    if k is None:
        F = 1 - (d - 1) * sh(a)
        return K0 * (1 - float(a)) * (1 - (1 + float(a) ** 2) ** (-d / 2)) * F
    s = 0.0
    for i in range(1, M):
        t = i / M
        F = 1 - (k - 1) * sh(t)
        if F > 0:
            s += (1 - (1 + t * t) ** (-d / 2)) * F / M
    return k * s


def main():
    out = open(os.path.join(HERE, 'alld_stair.txt'), 'w')
    def w(s=''):
        out.write(s + '\n'); out.flush(); print(s, flush=True)
    w('# alld_stair.py   ENGINE: chain/alld_stair.py')
    w(f'# ENGINE-CONTENT-HASH {ENGINE_HASH} (sha256[:16] of this file; no project-local imports; reads alldh1 records as a ruler)')
    w('# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum (rule 5).')
    w('# TESTED INEQUALITY, IN WORDS: the certified LOWER end of the left side EXCEEDS the UPPER end of 2D/(D-1), strictly.')
    w(f'# held: gamma0 = arccos(3/4) (tan(gamma0/2) = 1/sqrt7 exact), L = 2, iv.prec = {iv.prec}, pieces a_i = i/M on t = cot x')
    fails = 0
    for (D, M, K0, a) in PLAN:
        held = f'|held:D={D},M={M},K0={K0},a={mp.nstr(a, 4)},prec={iv.prec}'
        ZD, ZD1 = Zexact(D), Zexact(D - 1)
        R = iv.mpf(2 * D) / (D - 1)
        w(f'\n## D = {D}')
        # R1 rulers
        Zg = mp.sqrt(mp.pi) * mp.gamma(mp.mpf(D - 1) / 2) / mp.gamma(mp.mpf(D) / 2)
        Tg = 2 * mp.gamma(mp.mpf(D) / 2 + 1) / (mp.sqrt(mp.pi) * mp.gamma(mp.mpf(D + 1) / 2))
        w(f'R1 D={D} Z_D(recursion) in [{mp.nstr(lo(ZD), 20)}, {mp.nstr(hi(ZD), 20)}] gamma-form {mp.nstr(Zg, 20)}; '
          f'T_D Z_D - 2D/(D-1) = {mp.nstr(Tg * Zg - mp.mpf(2 * D) / (D - 1), 3)}; '
          f'Z_(D-1)/Z_D = {mp.nstr(fl(ZD1 / ZD), 12)} <= (D-1)/(D-2) = {mp.nstr(mp.mpf(D - 1) / (D - 2), 12)}: '
          f'{"PASS" if hi(ZD1 / ZD) <= mp.mpf(D - 1) / (D - 2) else "FAIL"}')
        ref = alldh1_blo(D)
        for k in range(3, K0):
            S = S_k(D, k, M, ZD1)
            v = verdict(S, R)
            fails += v != 'CLEAR'
            Bl = (fl(ZD) + fl(S)) * (D - 1) / (2 * D)
            r = ref.get(k)
            rs = (f'alldh1 Blo/T={mp.nstr(r, 8)} cost={mp.nstr(r - Bl, 4)} ' + ('BELOW-OK' if Bl < r else 'ABOVE-FAIL')) if r is not None else 'alldh1 ABSENT'
            if r is not None and not Bl < r:
                fails += 1
            w(f'SMALLK D={D} k={k} S_lo={mp.nstr(lo(S), 10)} > 2D/(D-1)={mp.nstr(hi(R), 10)} ratio={mp.nstr(lo(S) / hi(R), 6)} '
              f'V={v} lemmaB/T={mp.nstr(Bl, 6)} {rs} {held}')
        F, LB = big_k(D, K0, a, ZD1)
        vF = 'CLEAR' if lo(F) > 0 else 'FAIL'
        vL = verdict(LB, R)
        mono = (mp.mpf(D) / (D - 1)) * mp.sqrt(1 - a * a / 7)
        vM = 'CLEAR' if mono < 1 else 'FAIL'
        fails += (vF != 'CLEAR') + (vL != 'CLEAR') + (vM != 'CLEAR')
        w(f'BIGK D={D} k in [{K0}, d] cut a={mp.nstr(a, 4)}: 1-(D-1)shat_lo={mp.nstr(lo(F), 8)} > 0 V={vF}; '
          f'LB_lo={mp.nstr(lo(LB), 10)} > {mp.nstr(hi(R), 10)} ratio={mp.nstr(lo(LB) / hi(R), 6)} V={vL}; '
          f'(M4) (D/(D-1))(1-a^2/7)^(1/2)={mp.nstr(mono, 8)} < 1 V={vM} {held}')
        # gates and plants
        S3 = S_k(D, 3, M, ZD1)
        g1 = verdict(S3, S3 * (1 + mp.mpf('1e-3')))
        g2 = verdict(S_k(D, 2, M, ZD1), R)
        S3p = S_k(D, 3, M, ZD1, scale=mp.mpf('1.01'))
        g3 = lo(S3p) < lo(S3)
        g5 = verdict(None, R)
        ok = g1 == 'FAIL' and g2 == 'FAIL' and g3 and g5 == 'FAIL(absent)'
        fails += not ok
        w(f'GATES D={D}: G1 orientation (threshold S3*(1+1e-3)) -> {g1} [must FAIL]; G2 k=2 -> {g2} [must FAIL]; '
          f'G3 shat*1.01 moved S3 by {mp.nstr(lo(S3p) - lo(S3), 4)} (in units of 2D/(D-1): {mp.nstr((lo(S3p) - lo(S3)) / hi(R), 4)}) '
          f'[must be < 0]; G5 absent -> {g5}: {"PASS" if ok else "FAIL"}')
        # R3 float monotonicity scan
        grid = sorted(set([D, D + 1, D + 2, D + 5, D + 10, D + 25, D + 50, 2 * D, 3 * D, 5 * D, 10 * D, 10**4, 10**5, 10**6]))
        worst = []
        for k in list(range(3, K0)) + [None]:
            v0 = fscan(D, k, M, K0, a)
            vals = [fscan(d, k, M, K0, a) for d in grid]
            worst.append((k, min(v / v0 for v in vals)))
        ok3 = all(r >= 1 - 1e-12 for _, r in worst)
        fails += not ok3
        w(f'R3 D={D} float scan d in {grid}: min over d of value(d)/value(D) per k: '
          + ', '.join(f'{("k=" + str(k)) if k else "bigK"}:{r:.6f}' for k, r in worst) + f' -> {"PASS" if ok3 else "FAIL"}')
    # G4: a D where the lemma must NOT close at k = 3
    D, M = PLANT_D60
    S = S_k(D, 3, M, Zexact(D - 1))
    g4 = verdict(S, iv.mpf(2 * D) / (D - 1))
    fails += g4 != 'FAIL'
    w(f'\nG4 plant D={D} k=3: S_lo/(2D/(D-1)) = {mp.nstr(lo(S) / (mp.mpf(2 * D) / (D - 1)), 6)} -> {g4} [must FAIL]')
    w(f'\n# GATE/VERDICT FAILURES: {fails}')
    w('# END')
    return fails


if __name__ == '__main__':
    sys.exit(1 if main() else 0)
