#!/usr/bin/env python3
"""alldrdh3_B.py -- independent 40-digit evaluation of the FW-only row B(d,k) (alldrd hostile read, task 1).

Helper `alldrdh3` (Opus) of lane `alldrd`. Shares NO code with alldh1/alld engines (written from the
definitions; mpmath only; no project-local imports).

OBJECT (definition evaluated, in words):
  B(d,k) = 1 + k * int_0^{pi/2} (w2(x) - 1) sigma'(x) F_k(x) dx, where
    w2(x)      = min(sec x, csc x)^d,
    sigma'(x)  = sin^{d-2} x / Z_d,  Z_d = int_0^pi sin^{d-2} = sqrt(pi) Gamma((d-1)/2)/Gamma(d/2),
    F_k(x)     = 1 on [0, gamma0/2];  [1 - (k-1) s(alpha(x))]_+ on (gamma0/2, pi/2),
    cos alpha(x) = cot(x)/sqrt7   (= tan(gamma0/2)/tan x, gamma0 = arccos(3/4), tan(gamma0/2) = 1/sqrt7),
    s(alpha)   = normalised cap measure on S^{d-2} = int_0^alpha sin^{d-3} / Z_{d-1}
                 (mcfloor1_MCFLOOR.md Setting line: "s_cap(alpha) the normalised cap measure on S^{d-2}").
  T_d = 2d/((d-1) Z_d).
  The BRIEF's variant s_brief(alpha) = int_0^alpha sin^{d-2}/Z_d (cap on S^{d-1}) is ALSO evaluated, as a
  diagnostic, to show what the brief's formula would give (it is not the source's object).

METHOD: s(alpha) by mpmath betainc (regularised incomplete beta, s = 1/2 I_{sin^2 a}((d-2)/2, 1/2), or the
complement form when sin^2 a > 1/2); checked against direct tanh-sinh quadrature of sin^{d-3} at 12 alpha per d.
The outer integral is a direct quadrature of the ORIGINAL integrand in x (no staircase, no tan/cot nodes),
split at 0, gamma0/2, pi/4, x_k (where (k-1)s = 1) and pi/2, each piece cut into NSUB equal subintervals,
done twice: tanh-sinh and Gauss-Legendre. |difference| is printed as the quadrature error estimate.
"""
import hashlib, sys
import mpmath as mp

DPS = 40
NSUB = 12
mp.mp.dps = DPS

def own_hash():
    return hashlib.sha256(open(__file__, 'rb').read()).hexdigest()[:16]

def Z(n):
    return mp.sqrt(mp.pi) * mp.gamma(mp.mpf(n - 1) / 2) / mp.gamma(mp.mpf(n) / 2)

def T(d):
    return 2 * mp.mpf(d) / ((d - 1) * Z(d))

def capS(n, a):
    """normalised cap measure of angular radius a in [0, pi] on S^{n-1}: int_0^a sin^{n-2} / Z_n, via betainc."""
    if a <= 0:
        return mp.mpf(0)
    if a >= mp.pi:
        return mp.mpf(1)
    if a > mp.pi / 2:
        return 1 - capS(n, mp.pi - a)
    x = mp.sin(a) ** 2
    p = mp.mpf(n - 1) / 2
    if x <= mp.mpf(1) / 2:
        return mp.betainc(p, mp.mpf(1) / 2, 0, x, regularized=True) / 2
    y = mp.cos(a) ** 2
    return (1 - mp.betainc(mp.mpf(1) / 2, p, 0, y, regularized=True)) / 2

def capS_quad(n, a):
    """same object by direct quadrature (kind-different check)."""
    pts = mp.linspace(0, a, 9)
    return mp.quad(lambda t: mp.sin(t) ** (n - 2), pts) / Z(n)

def alpha_of_x(x):
    c = mp.cot(x) / mp.sqrt(7)
    if c >= 1:          # x at/below gamma0/2 up to rounding: alpha = 0
        return mp.mpf(0)
    return mp.acos(c)

def make_F(d, k, which):
    # which = 'src' (S^{d-2}, the source) or 'brief' (S^{d-1}, the brief's formula)
    n = d - 1 if which == 'src' else d
    g2 = mp.acos(mp.mpf(3) / 4) / 2
    def F(x):
        if x <= g2:
            return mp.mpf(1)
        v = 1 - (k - 1) * capS(n, alpha_of_x(x))
        return v if v > 0 else mp.mpf(0)
    # root x_k: (k-1) s(alpha) = 1
    xk = None
    if k >= 3:
        target = mp.mpf(1) / (k - 1)
        if target < mp.mpf(1) / 2:
            lo_, hi_ = mp.mpf(0), mp.pi / 2          # plain bisection: capS is increasing in a
            for _ in range(int(DPS * 3.4) + 10):
                mid = (lo_ + hi_) / 2
                if capS(n, mid) < target:
                    lo_ = mid
                else:
                    hi_ = mid
            a = (lo_ + hi_) / 2
            xk = mp.acot(mp.sqrt(7) * mp.cos(a))
        else:
            xk = mp.pi / 2
    return F, xk

def B(d, k, which='src', method='tanh-sinh', omit_xk=False):
    Zd = Z(d)
    F, xk = make_F(d, k, which)
    def f(x):
        w = (1 / mp.cos(x)) ** d if x <= mp.pi / 4 else (1 / mp.sin(x)) ** d
        return (w - 1) * mp.sin(x) ** (d - 2) / Zd * F(x)
    g2 = mp.acos(mp.mpf(3) / 4) / 2
    br = sorted(set([mp.mpf(0), g2, mp.pi / 4, mp.pi / 2] + ([xk] if xk is not None else [])))
    top = xk if xk is not None else mp.pi / 2
    br = [b for b in br if b <= top]
    if omit_xk and xk is not None and xk < mp.pi / 2:   # control: integrate across the kink unsplit
        br = [b for b in br if b != xk] + [mp.pi / 2]
    tot = mp.mpf(0)
    for lo, hi in zip(br[:-1], br[1:]):
        pts = mp.linspace(lo, hi, NSUB + 1)
        tot += mp.quad(f, pts, method=method)
    return 1 + k * tot, xk

CASES = [(42, 3), (42, 42), (100, 3), (100, 100), (200, 3), (200, 200), (31, 29), (30, 25), (34, 44), (42, 2)]
# alldh1 shard ROW lines (chain/alldh1_FWROW_shard*.txt, engine hash 5984074aa11207e7), quoted (Blo/T, Bhi/T):
ALLDH1 = {(42, 3): ('1.1421266', '1.1421657'), (42, 42): ('2.2258607', '2.2265494'),
          (100, 3): ('1.2660042', '1.2660443'), (100, 100): ('15.4904377', '15.4924924'),
          (200, 3): ('1.3343220', '1.3343623'), (200, 200): ('46.5294872', '46.5336330'),
          (31, 29): ('0.9919300', '0.9923131'), (30, 25): ('1.0010942', '1.0014351'),
          (34, 44): ('0.9615864', '0.9621142'), (42, 2): ('0.9127494', '0.9127624')}

def main():
    out = []
    P = lambda s: (print(s), sys.stdout.flush())
    P("# alldrdh3_B.py   ENGINE: chain/alldrdh3_B.py")
    P("# ENGINE-CONTENT-HASH %s (sha256[:16] of this file; no project-local imports; mpmath %s)" % (own_hash(), mp.__version__))
    P("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum (rule 5).")
    P("# OBJECT: B(d,k) = 1 + k int_0^{pi/2} (min(sec,csc)^d - 1) sin^{d-2}/Z_d * F_k dx; F_k = [1-(k-1)s(alpha)]_+ beyond gamma0/2,")
    P("#   cos alpha = cot x/sqrt7, s = cap measure on S^{d-2} (int_0^a sin^{d-3}/Z_{d-1}); T_d = 2d/((d-1)Z_d).")
    P("# TESTED (containment): alldh1's quoted B_lo/T <= my B/T <= alldh1's B_hi/T (7-digit display of their arb records).")
    P("# TESTED (verdict): my B/T > 1 means B > T_d (strict); printed beside, never used to certify anything.")
    P("# HELD: gamma0 = arccos(3/4) exact; L = 2 (w2 = min(sec,csc)^d); dps = %d; NSUB = %d subintervals per piece;" % (DPS, NSUB))
    P("#   two quadrature rules (tanh-sinh, gauss-legendre); s by betainc, checked vs direct quadrature.")
    P("")
    # s check: betainc vs quadrature
    P("## s-check: cap measure on S^{d-2} by betainc vs direct tanh-sinh quadrature (12 alpha per d)")
    for d in sorted(set(c[0] for c in CASES)):
        worst = mp.mpf(0)
        for j in range(1, 13):
            a = mp.pi / 2 * j / 12
            v1 = capS(d - 1, a); v2 = capS_quad(d - 1, a)
            worst = max(worst, abs(v1 - v2))
        P("SCHECK d=%d max|betainc - quad| over alpha = j*pi/24, j=1..12: %s" % (d, mp.nstr(worst, 3)))
    P("")
    P("## rows")
    fails = 0
    for (d, k) in CASES:
        Td = T(d)
        b1, xk = B(d, k, 'src', 'tanh-sinh')
        b2, _ = B(d, k, 'src', 'gauss-legendre')
        r = b1 / Td
        err = abs(b1 - b2) / Td
        lo, hi = ALLDH1[(d, k)]
        lo = mp.mpf(lo); hi = mp.mpf(hi)
        # the quoted numbers are 7-decimal displays; widen by half an ulp of the display each side
        ulp = mp.mpf(10) ** (-(len(str(ALLDH1[(d, k)][0]).split('.')[1])))
        inside = (lo - ulp / 2 <= r <= hi + ulp / 2)
        if not inside:
            fails += 1
        bb, _ = B(d, k, 'brief', 'tanh-sinh')
        P("ROW d=%d k=%d B/T=%s  |TS-GL|/T=%s  x_k=%s deg  alldh1 [Blo,Bhi]/T=[%s,%s] INSIDE=%s  B>T:%s  "
          "| diagnostic B_briefS/T=%s (brief's s on S^{d-1}) |held:dps=%d,NSUB=%d,g0=acos(3/4),L=2"
          % (d, k, mp.nstr(r, 32), mp.nstr(err, 2), mp.nstr(mp.degrees(xk), 12) if xk is not None else 'none',
             ALLDH1[(d, k)][0], ALLDH1[(d, k)][1], 'YES' if inside else 'NO', 'YES' if r > 1 else 'NO',
             mp.nstr(bb / Td, 10), DPS, NSUB))
    P("")
    # orientation plant: the containment routine must flag a value pushed outside the bracket
    d, k = 42, 3
    lo, hi = [mp.mpf(v) for v in ALLDH1[(d, k)]]
    r_plant = hi + mp.mpf('1e-4')
    caught = not (lo <= r_plant <= hi)
    bk1, _ = B(31, 29, 'src', 'tanh-sinh', omit_xk=True)
    bk2, _ = B(31, 29, 'src', 'gauss-legendre', omit_xk=True)
    P("CONTROL error column: (31,29) with the x_k kink NOT split: |TS-GL|/T = %s, |TS(unsplit)-TS(split)|/T = %s "
      "[must be > 0: shows the |TS-GL| column can move]" % (mp.nstr(abs(bk1 - bk2) / T(31), 3),
                                                       mp.nstr(abs(bk1 - B(31, 29)[0]) / T(31), 3)))
    P("PLANT containment: value Bhi/T + 1e-4 at (42,3) -> %s [must be OUTSIDE]" % ('OUTSIDE' if caught else 'INSIDE'))
    if not caught:
        fails += 1
    P("# CONTAINMENT FAILURES: %d" % fails)
    P("# END")

if __name__ == '__main__':
    main()
