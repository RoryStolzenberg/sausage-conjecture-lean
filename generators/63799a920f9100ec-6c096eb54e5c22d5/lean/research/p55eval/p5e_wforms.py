#!/usr/bin/env python3
"""p5e_wforms.py -- lane p55eval, helper p5e-wform: closed forms and antiderivatives of the (5,5) layer weights.

STATUS: ONE-OFF-REPORT generator (2026-10-12).  Research only: mpmath, no Lean.  The formulas and the
verification numbers are written up in WFORMS.md (same directory).

Objects (Lean names, SausageLean/Small/P55Defs.lean, P55Lift.lean, P55Slice.lean, K4WeightDefs.lean):
  psi~   = liftProf 4 5 (profM 5)  = 2 - K gK4 5                        (K4WeightDefs)
  psi~+  = liftProf 4 5 (profP 5)                                       (closed form below)
  u      = psi~+ * sliceDens 4,  sliceDens 4 t = (2/pi) sqrt(1 - t^2);  Uprim = its antiderivative, Uprim(0) = 0
  psi3   = liftProf 3 5 (profM 5),  psip3 = liftProf 3 5 (profP 5),  W3 = liftProf 3 5 (profXiWin 5)
  wXi 5 1 = psi3/3,  wXi 5 2 = (-psi3/3 - psip3 + W3)/2  (sliceDens 3 = 1/2);  X1, X2 their antiderivatives
  wPsiB 5 2 = -(psi~ + psi~+) sliceDens 4 / 3

Every check compares a closed form with an object computed a different way:
  * DEF checks: the closed form against mpmath quadrature of the Lean DEFINITION of liftProf, with the profile
    evaluated from the Lean definitions in the ANGLE variable (wRad = min(sec, sqrt2, cscCap), psiW, profM,
    profP, profXiWin with its xMinus tests), and projConst computed by quadrature (not the closed value).
  * INT checks: Uprim(b) - Uprim(a) (resp. X1, X2) against mp.quad of the closed-form integrand on [a, b].
  * NEST check: a few intervals of Uprim against the iterated quadrature of the DEFINITION (no closed form of
    psi~+ at all), at lower precision.
  * DIFF checks: mp.diff of the antiderivative against the integrand at interior points.
  * CONT checks: the two adjacent piece formulas evaluated at each breakpoint.
  * Plants: each battery is rerun on a deliberately wrong formula and must FAIL (printed with what it moved).

usage:  python3 -u p5e_wforms.py
"""
import mpmath as mp

mp.mp.dps = 50
K = mp.mpf(16) / 15                       # Sausage.K 5 = kappa 5 / kappa 4
C = (K / 2) ** (mp.mpf(1) / 5)            # c = cos x_- = (8/15)^(1/5)
SG = 1 - C ** 2                           # sigma = sin^2 x_-
SM = mp.sqrt(SG)                          # s_- = sin x_-
H = mp.sqrt(2) / 2


# ============================================================ Lean-literal profiles (angle variable)
def cscCap(x):
    return mp.sqrt(2) if mp.sin(x) == 0 else min(1 / mp.sin(x), mp.sqrt(2))


def wRad2(x):
    """wRad 2 x = min(min(2/2/cos x, sqrt 2), cscCap x) for x < pi/2, else 1 (Kernel.lean)."""
    if x < mp.pi / 2:
        return min(min(1 / mp.cos(x), mp.sqrt(2)), cscCap(x))
    return mp.mpf(1)


def psiW(x):
    return 2 - K * wRad2(x) ** 5


XMINUS = mp.acos((K / 2) ** (mp.mpf(1) / 5))


def profM(x):
    return psiW(x) if x < mp.pi / 2 else mp.mpf(0)


def profP(x):
    return max(psiW(x), 0) if x < mp.pi / 2 else mp.mpf(0)


def profXiWin(b):
    if b < mp.pi / 2:
        lo = psiW(b) if b <= XMINUS else mp.mpf(0)
        return mp.mpf(3) / 2 * ((2 - K) + lo) - mp.mpf(3) / 4 * (K * wRad2(max(b, mp.pi / 2 - XMINUS)) ** 5 - K)
    return mp.mpf(0)


_PC = {}


def projConst(j, d):
    if (j, d) not in _PC:
        _PC[(j, d)] = mp.quad(lambda p: mp.cos(p) ** (j - 1) * mp.sin(p) ** (d - j - 1), [0, mp.pi / 2])
    return _PC[(j, d)]


def liftProf_def(j, d, phi, s):
    """liftProf j d phi s by quadrature of its Lean definition (polar angle psi), split where s cos psi
    crosses s_-, sqrt2/2, c (the profile kinks)."""
    s = mp.mpf(s)
    f = lambda p: phi(mp.acos(mp.cos(p) * s)) * mp.cos(p) ** (j - 1) * mp.sin(p) ** (d - j - 1)
    pts = [mp.mpf(0), mp.pi / 2]
    for y in (SM, H, C):
        if 0 < y < s:
            pts.append(mp.acos(y / s))
    return mp.quad(f, sorted(pts)) / projConst(j, d)


# ============================================================ j = 4 closed forms
def dens4(t):
    return 2 / mp.pi * mp.sqrt(1 - t * t)


def gK4_5(s):
    """gK4 5 (K4WeightDefs.lean)."""
    if s <= H:
        return 1 / (1 - s * s) ** 2
    q = mp.sqrt(2 * s * s - 1)
    return (9 - 42 * s ** 2 + 52 * s ** 4 - 4 * s ** 6) / (2 * s ** 5 * (2 * s ** 5 + (3 - s ** 2) * q ** 3))


def psi4(s):
    """psi~ = liftProf 4 5 (profM 5) = 2 - K gK4 5 on (0, 1)."""
    return 2 - K * gK4_5(s)


def dF(s):
    """The K-part of T2, cancellation-free: sigma^2 (2 + x) / (2 c^4 s^4 (1 + x)^2), x = sqrt(s^2 - sigma)/(c s).
    (= (1 - 3x/2 + x^3/2)/(1 - s^2)^2, the direct evaluation.)"""
    x = mp.sqrt(max(s * s - SG, 0)) / (C * s)
    return SG ** 2 * (2 + x) / (2 * C ** 4 * s ** 4 * (1 + x) ** 2)


def T2(s):
    u2 = mp.sqrt(max(s * s - SG, 0)) / s
    return 2 - 3 * u2 + u2 ** 3 - K * dF(s)


def T1(s):
    u1 = mp.sqrt(max(s * s - C * C, 0)) / s
    return 3 * u1 - u1 ** 3 - 3 * C ** 4 * u1 / s ** 4


def psip4(s):
    """psi~+ = liftProf 4 5 (profP 5) on (0, 1): 2 - K/(1-s^2)^2 on (0, s_-]; T2 on [s_-, c]; T2 + T1 on [c, 1)."""
    s = mp.mpf(s)
    if s <= 0:
        return mp.mpf(0)
    if s <= SM:
        return 2 - K / (1 - s * s) ** 2
    return T2(s) + (T1(s) if s >= C else 0)


def psip4_brief(s):
    """The brief's T2 as STATED (dF = sigma^3 (1/s^2 - rho)/(3 s^4 c^3 (2c^3 + u2 B)), no factor 3/2)."""
    s = mp.mpf(s)
    if s <= SM:
        return 2 - K / (1 - s * s) ** 2
    u2 = mp.sqrt(s * s - SG) / s
    B = 2 - 3 * SG + SG / s ** 2
    rho = 4 - 3 / SG
    d = SG ** 3 * (1 / s ** 2 - rho) / (3 * s ** 4 * C ** 3 * (2 * C ** 3 + u2 * B))
    return 2 - 3 * u2 + u2 ** 3 - K * d + (T1(s) if s >= C else 0)


def u_int(t):
    return psip4(t) * dens4(t)


# ------------------------------------------------------------ Uprim
def _q2(t):
    """sqrt(t^2 - sigma), exactly 0 for t <= s_- (sqrt of a roundoff residue at t = s_- would be ~1e-25)."""
    return mp.mpf(0) if t <= SM else mp.sqrt(t * t - SG)


def _q1(t):
    return mp.mpf(0) if t <= C else mp.sqrt(t * t - C * C)


def _asin(x):
    return mp.asin(min(max(x, mp.mpf(-1)), mp.mpf(1)))


def A1(t):   # arcsin((2t^2 - 1 - sigma)/(1 - sigma)), in [-1, 1] for t in [s_-, 1]
    return _asin((2 * t * t - 1 - SG) / (1 - SG))


def A2(t):   # arcsin(((1 + sigma) t^2 - 2 sigma)/((1 - sigma) t^2)), in [-1, 1] for t in [s_-, 1]
    return _asin(((1 + SG) * t * t - 2 * SG) / ((1 - SG) * t * t))


def B1(t):   # arcsin((2t^2 - 1 - c^2)/(1 - c^2)), in [-1, 1] for t in [c, 1]
    return _asin((2 * t * t - 1 - C * C) / (1 - C * C))


def B2(t):   # arcsin(((1 + c^2) t^2 - 2 c^2)/((1 - c^2) t^2)), in [-1, 1] for t in [c, 1]
    return _asin(((1 + C * C) * t * t - 2 * C * C) / ((1 - C * C) * t * t))


def Dterm(t):
    """D(t) = K (P - t)/r, P = q2 ((4 - 3 sigma) t^2 - sigma)/(4 c^3 t^2), in the cancellation-free form
    D = -sigma c^2 r L(t^2) / (2 t^2 (q2 ((4 - 3 sigma) t^2 - sigma) + 4 c^3 t^3)),
    L(v) = (24 - 39 sigma + 16 sigma^2) v^2 - sigma (9 - 7 sigma) v + sigma^2."""
    v = t * t
    r = mp.sqrt(1 - v)
    q2 = _q2(t)
    L = (24 - 39 * SG + 16 * SG ** 2) * v ** 2 - SG * (9 - 7 * SG) * v + SG ** 2
    return -SG * C ** 2 * r * L / (2 * v * (q2 * ((4 - 3 * SG) * v - SG) + 4 * C ** 3 * t ** 3))


def Dterm_direct(t):
    v = t * t
    q2 = mp.sqrt(v - SG)
    P = q2 * ((4 - 3 * SG) * v - SG) / (4 * C ** 3 * v)
    return K * (P - t) / mp.sqrt(1 - v)


COEF_A2 = SG * SM * (5 - 3 * SG) / 4               # sigma^(3/2) (5 - 3 sigma)/4
COEF_B2 = C * (8 + 4 * SG + 3 * SG ** 2) / 16


def U_low(t):
    """[0, s_-]: -wPrim 5 = (2/pi)(t r + arcsin t - K t / r)."""
    r = mp.sqrt(1 - t * t)
    return 2 / mp.pi * (t * r + mp.asin(t) - K * t / r)


def U_mid(t):
    """[s_-, 1] (T2 part; the whole of Uprim on [s_-, c])."""
    v = t * t
    r = mp.sqrt(1 - v)
    q2 = _q2(t)
    G = (t * r + mp.asin(t) - q2 * r * (2 * v - SG) / (2 * v) + Dterm(t)
         - (A1(t) + mp.pi / 2) / 2 + COEF_A2 * (A2(t) + mp.pi / 2))
    return 2 / mp.pi * G


def U_T1(t):
    """[c, 1]: the T1 part, zero at t = c."""
    v = t * t
    r = mp.sqrt(1 - v)
    q1 = _q1(t)
    alg = q1 * r * (8 * v ** 2 - (7 * C ** 2 + 3 * C ** 4) * v + 6 * C ** 4) / (8 * v ** 2)
    return 2 / mp.pi * (alg + (B1(t) + mp.pi / 2) / 2 - COEF_B2 * (B2(t) + mp.pi / 2))


def Uprim(t):
    t = mp.mpf(t)
    if t <= SM:
        return U_low(t)
    if t <= C:
        return U_mid(t)
    return U_mid(t) + U_T1(t)


UPRIM1 = 1 + SG * SM * (5 - 3 * SG) / 2 - C * (8 + 4 * SG + 3 * SG ** 2) / 8     # Uprim(1) = int_0^1 u


# ============================================================ j = 3 closed forms
def R3(s):
    return (1 - s * s) ** mp.mpf(-1.5)


def psi3(s):
    s = mp.mpf(s)
    if s <= 0:
        return mp.mpf(0)
    if s <= H:
        return 2 - K * R3(s)
    return 2 - K * (8 * s * s - 3) / (2 * s ** 5)


def psip3(s):
    s = mp.mpf(s)
    if s <= 0:
        return mp.mpf(0)
    if s <= SM:
        return 2 - K * R3(s)
    val = 2 * SG ** 2 * SM / s ** 3
    if s >= C:
        val += 2 - 5 * C ** 3 / s ** 3 + 3 * C ** 5 / s ** 5
    return val


def W3(s):
    s = mp.mpf(s)
    if s <= 0:
        return mp.mpf(0)
    if s <= SM:
        return 3 - 3 * K / 4 - 3 * K / 4 * R3(s)
    val = mp.mpf(3) / 2 * SG ** 2 * SM / s ** 3 + mp.mpf(3) / 4 * (2 - K)
    if s >= C:
        val += 3 - mp.mpf(15) / 2 * C ** 3 / s ** 3 + mp.mpf(9) / 2 * C ** 5 / s ** 5
    return val


def wXi1(t):
    return psi3(t) / 3


def wXi2(t):
    return (-psi3(t) / 3 - psip3(t) + W3(t)) / 2


# wXi 5 2 on each piece = alpha + beta R3 + gamma s^-3 + delta s^-5
S52 = SG ** 2 * SM                     # sigma^(5/2)
X2_PIECES = [  # (a, b, alpha, beta, gamma, delta)
    (mp.mpf(0), SM, mp.mpf(1) / 6 - 3 * K / 8, 7 * K / 24, mp.mpf(0), mp.mpf(0)),
    (SM, H, mp.mpf(5) / 12 - 3 * K / 8, K / 6, -S52 / 4, mp.mpf(0)),
    (H, C, mp.mpf(5) / 12 - 3 * K / 8, mp.mpf(0), -S52 / 4 + 2 * K / 3, -K / 4),
    (C, mp.mpf(1), mp.mpf(11) / 12 - 3 * K / 8, mp.mpf(0), -S52 / 4 + 2 * K / 3 - mp.mpf(5) / 4 * C ** 3, C ** 5 / 4),
]


def _Phi(t, al, be, ga, de):
    """an antiderivative of al + be (1-t^2)^(-3/2) + ga t^-3 + de t^-5."""
    out = al * t
    if be:
        out += be * t / mp.sqrt(1 - t * t)
    if ga:
        out += -ga / (2 * t * t)
    if de:
        out += -de / (4 * t ** 4)
    return out


def _x2_consts():
    cs, acc = [], mp.mpf(0)
    for (a, b, al, be, ga, de) in X2_PIECES:
        cst = acc - (_Phi(a, al, be, ga, de) if a > 0 else 0)
        cs.append(cst)
        acc = _Phi(b, al, be, ga, de) + cst
    return cs


X2_CONST = _x2_consts()


def X2(t):
    """int_0^t wXi 5 2."""
    t = mp.mpf(t)
    for (a, b, al, be, ga, de), cst in zip(X2_PIECES, X2_CONST):
        if t <= b:
            return _Phi(t, al, be, ga, de) + cst
    raise ValueError(t)


def X1(t):
    """int_0^t wXi 5 1 = (1/3)(2t - K t/sqrt(1-t^2)) on [0, sqrt2/2]; (1/3)(2t + 2K/t^2 - 3K/(8t^4) - 7K/2) above."""
    t = mp.mpf(t)
    if t <= H:
        return (2 * t - K * t / mp.sqrt(1 - t * t)) / 3
    return (2 * t + 2 * K / t ** 2 - 3 * K / (8 * t ** 4) - 7 * K / 2) / 3


# ============================================================ checks
def report(name, errs, tol, what):
    m = max(errs)
    ok = m < tol
    print(f"  [{'PASS' if ok else 'FAIL'}] {name}: max err {mp.nstr(m, 5)} over {len(errs)} {what} (tol {mp.nstr(tol, 3)})")
    return ok


def def_check(name, closed, j, phi, pts, tol=mp.mpf(10) ** -40):
    errs = [abs(closed(s) - liftProf_def(j, 5, phi, s)) for s in pts]
    return report(name, errs, tol, "points vs quadrature of the liftProf definition"), errs


def int_check(name, F, f, ivs, brk, tol=mp.mpf(10) ** -40):
    errs = []
    for a, b in ivs:
        pts = [a] + [x for x in brk if a < x < b] + [b]
        errs.append(abs((F(b) - F(a)) - mp.quad(f, pts)))
    return report(name, errs, tol, "intervals vs mp.quad of the integrand")


def diff_check(name, F, f, pts, tol=mp.mpf(10) ** -30):
    errs = [abs(mp.diff(F, t) - f(t)) for t in pts]
    return report(name, errs, tol, "points, mp.diff(F) - f")


def cont_check(name, pairs, tol=mp.mpf(10) ** -45):
    errs = []
    for lbl, x, fl, fr in pairs:
        e = abs(fl(x) - fr(x))
        print(f"      {lbl}: |left - right| = {mp.nstr(e, 5)}")
        errs.append(e)
    return report(name, errs, tol, "breakpoints, left formula vs right formula")


def sign_changes(f, n=4000, lo=mp.mpf(10) ** -6, hi=1 - mp.mpf(10) ** -9):
    """sign changes of f on a uniform grid of n+1 points of [lo, hi], each refined by bisection + findroot."""
    xs = [lo + (hi - lo) * i / n for i in range(n + 1)]
    vs = [f(x) for x in xs]
    roots = []
    for i in range(n):
        if vs[i] == 0 or vs[i] * vs[i + 1] < 0:
            a, b = xs[i], xs[i + 1]
            for _ in range(60):
                m = (a + b) / 2
                if f(a) * f(m) <= 0:
                    b = m
                else:
                    a = m
            roots.append(mp.findroot(f, (a, b), solver='anderson'))
    return roots, min(abs(v) for v in vs)


def main():
    allok = True
    print(f"constants: K = {mp.nstr(K, 20)}, c = {mp.nstr(C, 25)}, sigma = {mp.nstr(SG, 25)}, s_- = {mp.nstr(SM, 25)}")
    print(f"  projConst 3 5 = {mp.nstr(projConst(3, 5), 30)} (1/3 err {mp.nstr(abs(projConst(3, 5) - mp.mpf(1)/3), 3)}),"
          f" projConst 4 5 = {mp.nstr(projConst(4, 5), 30)} (2/3 err {mp.nstr(abs(projConst(4, 5) - mp.mpf(2)/3), 3)})")
    print(f"  2 c^5 - K = {mp.nstr(2 * C ** 5 - K, 3)}")

    # ---------------- psi~+ and psi~ against their definition
    print("\n[1] j = 4 lifts against the liftProf DEFINITION (angle-variable profiles, quadrature projConst)")
    P4 = [mp.mpf(x) for x in ("0.05", "0.2", "0.4", "0.47", "0.4717", "0.48", "0.5", "0.55", "0.6", "0.65", "0.7",
                              "0.7071", "0.72", "0.8", "0.85", "0.8817", "0.882", "0.9", "0.95", "0.99", "0.999",
                              "0.999999")] + [SM, C, H]
    ok, _ = def_check("psi~+ closed form (T2 with cancellation-free dF)", psip4, 4, profP, P4)
    allok &= ok
    ok, _ = def_check("psi~ = 2 - K gK4 5", psi4, 4, profM, P4)
    allok &= ok
    eb = [abs(psip4_brief(s) - psip4(s)) for s in P4 if s > SM]
    print(f"  [INFO] the brief's T2 AS STATED (dF without the factor 3/2) differs from the definition by up to "
          f"{mp.nstr(max(eb), 5)}; with dF_brief * 3/2 it agrees (p5e_gen.psip_lift carries the 3/2).")
    eb2 = [abs((T2(s) - (2 - 3 * mp.sqrt(s*s-SG)/s + (mp.sqrt(s*s-SG)/s)**3 - K * (1 - mp.mpf(3)/2 * mp.sqrt(s*s-SG)/(C*s)
           + (mp.sqrt(s*s-SG)/(C*s))**3/2) / (1 - s*s)**2))) for s in P4 if SM < s < mp.mpf("0.999")]
    print(f"  [INFO] cancellation-free dF vs direct (1 - 3x/2 + x^3/2)/(1-s^2)^2: max diff {mp.nstr(max(eb2), 3)}")
    # plant: a wrong T1 coefficient must be detected
    plant = lambda s: psip4(s) + (mp.mpf(10) ** -6 * T1(s) if s >= C else 0)
    pe = [abs(plant(s) - liftProf_def(4, 5, profP, s)) for s in P4 if s > C]
    print(f"  [PLANT] T1 scaled by (1 + 1e-6): moved the error to {mp.nstr(max(pe), 5)} -> "
          f"{'DETECTED' if max(pe) > mp.mpf(10)**-40 else 'NOT DETECTED'}")
    allok &= max(pe) > mp.mpf(10) ** -40

    # ---------------- Uprim
    print("\n[2] Uprim, antiderivative of u = psi~+ (2/pi) sqrt(1 - t^2), Uprim(0) = 0")
    brk = [SM, H, C]
    grid = [mp.mpf(0), mp.mpf("0.1"), mp.mpf("0.3"), mp.mpf("0.45"), SM, mp.mpf("0.5"), mp.mpf("0.6"), H,
            mp.mpf("0.75"), mp.mpf("0.85"), C, mp.mpf("0.9"), mp.mpf("0.95"), mp.mpf("0.99"), mp.mpf("0.9999"),
            1 - mp.mpf(10) ** -8, mp.mpf(1)]
    ivs = []
    for i in range(len(grid)):
        for jj in range(i + 1, len(grid)):
            if jj - i <= 3:
                ivs.append((grid[i], grid[jj]))
    ivs += [(SM - mp.mpf("0.001"), SM + mp.mpf("0.001")), (C - mp.mpf("0.001"), C + mp.mpf("0.001")),
            (mp.mpf(0), mp.mpf(1)), (SM, C), (C, mp.mpf(1)), (mp.mpf("0.999"), 1 - mp.mpf(10) ** -8)]
    allok &= int_check("Uprim(b) - Uprim(a)", Uprim, u_int, ivs, brk)
    print(f"      Uprim(1) = {mp.nstr(Uprim(1), 30)}; closed value 1 + sigma^(3/2)(5-3sigma)/2 - c(8+4sigma+3sigma^2)/8"
          f" = {mp.nstr(UPRIM1, 30)} (diff {mp.nstr(abs(Uprim(1) - UPRIM1), 3)})")
    dpts = [mp.mpf(i) / 64 + mp.mpf(1) / 1000 for i in range(1, 64)]
    dpts = [t for t in dpts if all(abs(t - b) > mp.mpf(10) ** -4 for b in brk) and t < 1]
    allok &= diff_check("d/dt Uprim - u", Uprim, u_int, dpts)
    allok &= cont_check("Uprim continuity", [("s_- (U_low | U_mid)", SM, U_low, U_mid),
                                              ("c   (U_mid | U_mid + U_T1)", C, U_mid, lambda t: U_mid(t) + U_T1(t))])
    ed = [abs(Dterm(t) - Dterm_direct(t)) for t in (mp.mpf("0.5"), mp.mpf("0.7"), mp.mpf("0.9"), mp.mpf("0.99"))]
    print(f"  [INFO] cancellation-free D vs direct K(P - t)/r: max diff {mp.nstr(max(ed), 3)} at t in {{.5,.7,.9,.99}}")
    # arcsin arguments
    def argrange(fa, a, b):
        xs = [a + (b - a) * i / 400 for i in range(401)]
        vals = [fa(x) for x in xs]
        return min(vals), max(vals)
    for nm, fa, a, b in [("A1", lambda t: (2*t*t - 1 - SG)/(1 - SG), SM, mp.mpf(1)),
                         ("A2", lambda t: ((1+SG)*t*t - 2*SG)/((1-SG)*t*t), SM, mp.mpf(1)),
                         ("B1", lambda t: (2*t*t - 1 - C*C)/(1 - C*C), C, mp.mpf(1)),
                         ("B2", lambda t: ((1+C*C)*t*t - 2*C*C)/((1-C*C)*t*t), C, mp.mpf(1))]:
        lo, hi = argrange(fa, a, b)
        print(f"      arcsin argument {nm} on its range: [{mp.nstr(lo, 12)}, {mp.nstr(hi, 12)}]")
    # NEST check: Uprim against the iterated quadrature of the definition (no psi~+ closed form)
    with mp.workdps(20):
        nest = []
        for a, b in [(mp.mpf("0.2"), mp.mpf("0.6")), (mp.mpf("0.45"), mp.mpf("0.9")), (mp.mpf("0.85"), mp.mpf("0.99"))]:
            pts = [a] + [x for x in brk if a < x < b] + [b]
            ref = mp.quad(lambda s: liftProf_def(4, 5, profP, s) * dens4(s), pts)
            nest.append(abs((Uprim(b) - Uprim(a)) - ref))
    allok &= report("NEST Uprim vs iterated quadrature of the definition (dps 20)", nest, mp.mpf(10) ** -15, "intervals")
    # plants for the Uprim batteries
    pU = lambda t: Uprim(t) + (mp.mpf(10) ** -8 * U_T1(t) if t > C else 0)
    pe = max(abs((pU(b) - pU(a)) - mp.quad(u_int, [a] + [x for x in brk if a < x < b] + [b])) for a, b in ivs)
    print(f"  [PLANT] U_T1 scaled by (1 + 1e-8): INT max err {mp.nstr(pe, 5)} -> "
          f"{'DETECTED' if pe > mp.mpf(10)**-40 else 'NOT DETECTED'}")
    allok &= pe > mp.mpf(10) ** -40
    pe = max(abs(mp.diff(pU, t) - u_int(t)) for t in dpts if t > C)
    print(f"  [PLANT] same plant, DIFF max err {mp.nstr(pe, 5)} -> {'DETECTED' if pe > mp.mpf(10)**-30 else 'NOT DETECTED'}")
    allok &= pe > mp.mpf(10) ** -30

    # ---------------- three-code families
    print("\n[3] j = 3 lifts against the liftProf DEFINITION")
    P3 = [mp.mpf(x) for x in ("0.05", "0.2", "0.4", "0.47", "0.48", "0.55", "0.6", "0.7", "0.7071", "0.71", "0.8",
                              "0.88", "0.8818", "0.9", "0.95", "0.99", "0.999999")] + [SM, H, C, mp.mpf(1)]
    for nm, fc, ph in [("psi3 = liftProf 3 5 (profM 5)", psi3, profM), ("psip3 = liftProf 3 5 (profP 5)", psip3, profP),
                       ("W3 = liftProf 3 5 (profXiWin 5)", W3, profXiWin)]:
        ok, _ = def_check(nm, fc, 3, ph, P3)
        allok &= ok
    # the y-form liftProf 3 5 phi s = 3 s^-3 int_0^s phi(arccos y) y^2 dy
    ey = []
    for s in (mp.mpf("0.3"), mp.mpf("0.8"), mp.mpf("0.95")):
        pts = [0] + [y for y in (SM, H, C) if y < s] + [s]
        ey.append(abs(3 / s ** 3 * mp.quad(lambda y: profXiWin(mp.acos(y)) * y * y, pts) - liftProf_def(3, 5, profXiWin, s)))
    allok &= report("y-form 3 s^-3 int_0^s phi(arccos y) y^2 dy vs definition (phi = profXiWin)", ey, mp.mpf(10) ** -40, "points")
    pl = lambda s: W3(s) + (mp.mpf(10) ** -6 if s >= C else 0)
    pe = max(abs(pl(s) - liftProf_def(3, 5, profXiWin, s)) for s in P3 if s >= C)
    print(f"  [PLANT] W3 + 1e-6 on [c,1]: max err {mp.nstr(pe, 5)} -> {'DETECTED' if pe > mp.mpf(10)**-40 else 'NOT DETECTED'}")
    allok &= pe > mp.mpf(10) ** -40

    print("\n[3b] X1 = int_0^t wXi 5 1, X2 = int_0^t wXi 5 2")
    g3 = [mp.mpf(0), mp.mpf("0.2"), mp.mpf("0.45"), SM, mp.mpf("0.55"), mp.mpf("0.65"), H, mp.mpf("0.8"), C,
          mp.mpf("0.92"), mp.mpf("0.99"), 1 - mp.mpf(10) ** -8, mp.mpf(1)]
    iv3 = [(g3[i], g3[jj]) for i in range(len(g3)) for jj in range(i + 1, len(g3)) if jj - i <= 4]
    allok &= int_check("X1(b) - X1(a)", X1, wXi1, iv3, [H])
    allok &= int_check("X2(b) - X2(a)", X2, wXi2, iv3, [SM, H, C])
    allok &= diff_check("d/dt X1 - wXi 5 1", X1, wXi1, dpts)
    allok &= diff_check("d/dt X2 - wXi 5 2", X2, wXi2, dpts)
    hi1 = lambda t: (2 * t + 2 * K / t ** 2 - 3 * K / (8 * t ** 4) - 7 * K / 2) / 3
    lo1 = lambda t: (2 * t - K * t / mp.sqrt(1 - t * t)) / 3
    pairs = [("X1 at sqrt2/2", H, lo1, hi1)]
    for i in range(1, 4):
        a = X2_PIECES[i][0]
        pl_, pr_ = X2_PIECES[i - 1], X2_PIECES[i]
        pairs.append((f"X2 at piece {i} start", a,
                      (lambda t, p=pl_, k=X2_CONST[i - 1]: _Phi(t, *p[2:]) + k),
                      (lambda t, p=pr_, k=X2_CONST[i]: _Phi(t, *p[2:]) + k)))
    allok &= cont_check("X1/X2 continuity (constants set by continuity; this checks the bookkeeping)", pairs)
    # integrand continuity (W3, psip3 at s_-, c; psi3 at sqrt2/2) -- the lifts are continuous
    ic = [abs(wXi2(SM - mp.mpf(10)**-30) - wXi2(SM + mp.mpf(10)**-30)), abs(wXi2(C - mp.mpf(10)**-30) - wXi2(C + mp.mpf(10)**-30)),
          abs(wXi2(H - mp.mpf(10)**-30) - wXi2(H + mp.mpf(10)**-30))]
    print(f"      wXi 5 2 jumps at s_-, c, sqrt2/2 (1e-30 apart): {[mp.nstr(x, 3) for x in ic]}")
    c1 = SM * SG * (2 * SG - 5) / 8
    closed_c = [mp.mpf(0), c1, c1 + 7 * K / 12, c1 + 7 * K / 12 - 15 * C / 16]
    for i, k in enumerate(X2_CONST):
        print(f"      X2 piece {i} constant = {mp.nstr(k, 30)}; closed form {mp.nstr(closed_c[i], 30)} "
              f"(diff {mp.nstr(abs(k - closed_c[i]), 3)})")
    allok &= max(abs(k - cc) for k, cc in zip(X2_CONST, closed_c)) < mp.mpf(10) ** -45
    print(f"      X1(1) = {mp.nstr(X1(1), 30)} (closed: (2 - 15K/8)/3 = 0 since 15K/8 = 2),"
          f"  X2(1) = {mp.nstr(X2(1), 30)}")
    pX = lambda t: X2(t) * (1 + mp.mpf(10) ** -8)
    pe = max(abs((pX(b) - pX(a)) - mp.quad(wXi2, [a] + [x for x in (SM, H, C) if a < x < b] + [b])) for a, b in iv3)
    print(f"  [PLANT] X2 scaled by (1 + 1e-8): INT max err {mp.nstr(pe, 5)} -> {'DETECTED' if pe > mp.mpf(10)**-40 else 'NOT DETECTED'}")
    allok &= pe > mp.mpf(10) ** -40

    print("\n[3c] sign changes on (0,1) (uniform grid of 4001 points on [1e-6, 1 - 1e-9], bisection + findroot)")
    r1, m1 = sign_changes(wXi1)
    print(f"  wXi 5 1: {[mp.nstr(x, 25) for x in r1]}  (min |f| on grid {mp.nstr(m1, 3)})")
    print(f"     exact: sqrt(1 - c^(10/3)) = {mp.nstr(mp.sqrt(1 - C ** (mp.mpf(10) / 3)), 25)}")
    r2, m2 = sign_changes(wXi2)
    print(f"  wXi 5 2: {[mp.nstr(x, 25) for x in r2]}  (min |f| on grid {mp.nstr(m2, 3)})")
    for x in r2:
        print(f"     root {mp.nstr(x, 12)}: f = {mp.nstr(wXi2(x), 3)}, f' = {mp.nstr(mp.diff(wXi2, x), 8)}")
    print(f"     wXi 5 2 at 0+ = {mp.nstr(wXi2(mp.mpf(10)**-20), 12)} (= (2 - K)/12 = {mp.nstr((2 - K) / 12, 12)}), at 1 = {mp.nstr(wXi2(mp.mpf(1)), 12)}")
    for (a, b, al, be, ga, de) in X2_PIECES:
        xs = [a + (b - a) * i / 2000 for i in range(1, 2001)]
        vs = [wXi2(x) for x in xs]
        i0 = min(range(len(vs)), key=lambda i: vs[i])
        print(f"     piece [{mp.nstr(a, 6)}, {mp.nstr(b, 6)}]: min of wXi 5 2 on 2000 points = {mp.nstr(vs[i0], 10)} at {mp.nstr(xs[i0], 8)}")

    print("\n[4] wPsiB 5 2 = -(psi~ + psi~+)(2/pi) sqrt(1-t^2)/3: sign changes on (0,1) (same grid)")
    w52 = lambda t: -(psi4(t) + psip4(t)) * dens4(t) / 3
    r4, m4 = sign_changes(w52)
    print(f"  roots: {[mp.nstr(x, 25) for x in r4]}  (min |f| on grid {mp.nstr(m4, 3)})")
    for x in r4:
        print(f"     root {mp.nstr(x, 12)}: psi~ + psi~+ = {mp.nstr(psi4(x) + psip4(x), 3)}, slope {mp.nstr(mp.diff(lambda t: psi4(t) + psip4(t), x), 8)}")
    # rerun the sum at the roots from the DEFINITION (kind-different)
    for x in r4:
        val = liftProf_def(4, 5, profM, x) + liftProf_def(4, 5, profP, x)
        print(f"     definition-quadrature psi~ + psi~+ at root {mp.nstr(x, 12)} = {mp.nstr(val, 3)}")

    print("\nALL CHECKS (and plants detected):", "PASS" if allok else "FAIL")


if __name__ == "__main__":
    main()
