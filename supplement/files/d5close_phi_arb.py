#!/usr/bin/env python3
"""d5close_phi_arb.py -- a SECOND interval engine for polkproof's continuum-rim
function at d = 5, of a different kind from phicert_phi.py (rule 7).

    Phi_5(R) = (1 - T) C(R - 90deg) [R > 90deg]
               + (1/Z) int_{45deg}^{min(90deg, R)} (csc^5 b - T) sin^3(R - b) db,
    C(x) = I3(x)/Z,  I3(x) = int_0^x sin^3 = 2/3 - cos x + cos^3 x / 3,  Z = 4/3,  T = 15/8.

This is the RIM form (polkproof sec 2.3; hullfloor sec 3.6), not the w-form
phicert certifies; the two are equal by one integration by parts (re-derived in
chain/d5close_AUDIT.md sec 1.2).  NO QUADRATURE: sin^3 x = (3 sin x - sin 3x)/4,
sin(R - b), sin(3R - 3b) are expanded in sin b, cos b, and every term
csc^k b cos^j b has an exact elementary antiderivative:
    int cos/sin^5 = -1/(4 sin^4),           int 1/sin^4 = -cot - cot^3/3,
    int cos^3/sin^5 = -1/(4 sin^4) + 1/(2 sin^2),   int 1/sin^2 = -cot.
Arithmetic: FLINT/arb ball arithmetic (python-flint), working precision PREC bits.
Phi_5' by arb power-series (Taylor) arithmetic on the SAME closed form.

Box covers (no monotone decomposition, unlike phicert):
  VALUE box [R1, R2], centre c, h = R - c in [-r, r]: Taylor with Lagrange remainder,
        Phi_5(R) in c0(c) + c1(c) h + c2(box) h^2, the coefficients c_k = Phi^(k)/k!
        from arb power series on the centre ball and (for c2) on the whole box ball;
        accepted if the lower end exceeds the target.
  SLOPE box: Phi_5'(R) in c1(c) + 2 c2(c) h + 3 c3(box) h^2; accepted if the lower
        end is > 0 AND the box's left end is the right end of an already-accepted
        box (or the interval's left end).
Breakpoint 90 deg (the closed form changes branch there).  Budgets are WORK counts
(box tests, minimum box width); no clock is read (rule 5).

A THIRD evaluator, pointwise only: arb's rigorous adaptive quadrature
(acb.integral) of the rim integrand -- a scheme with a discretisation, but a
certified error bound and no shared code with the closed form.

Run:  <python with python-flint>  -u chain/d5close_phi_arb.py
"""
import hashlib
import os
import sys
from fractions import Fraction

import flint
from flint import acb, arb, arb_series, ctx, fmpq

PREC = 256
ctx.prec = PREC


def content_hash():
    """sha256[:16] of this file (no project-local imports)."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


PI = arb.pi()
T = arb(fmpq(15, 8))
Z = arb(fmpq(4, 3))
SQRT2 = arb(2).sqrt()
TWO_HALF = 4 * SQRT2            # 2^{5/2}
A = TWO_HALF - T                # 2^{5/2} - T > 0


def q(x):
    """exact Fraction / int / decimal string -> fmpq"""
    x = Fraction(x)
    return fmpq(x.numerator, x.denominator)


def deg_pt(x):
    """degrees (exact) -> radians, a thin ball"""
    return arb(q(x)) * PI / 180


def deg_box(x1, x2):
    """degrees [x1, x2] (exact) -> a ball containing every radian value in it"""
    return deg_pt(x1).union(deg_pt(x2))


def I3(x):
    c = x.cos()
    return arb(fmpq(2, 3)) - c + c * c * c / 3


def C(x):
    """C_5 on a ball (or series) x known to lie in [0, pi]"""
    return I3(x) / Z


def F(b, R):
    """antiderivative in b of csc^5 b sin^3(R - b)  (b, R balls or series)"""
    sb, cb = b.sin(), b.cos()
    cot = cb / sb
    s2 = sb * sb
    s4 = s2 * s2
    A1 = -1 / (4 * s4)
    A2 = -cot - cot * cot * cot / 3
    A3 = -1 / (4 * s4) + 1 / (2 * s2)
    A4 = -cot
    sR, cR = R.sin(), R.cos()
    s3R, c3R = (3 * R).sin(), (3 * R).cos()
    return (3 * sR * A1 - 3 * cR * A2 - s3R * (4 * A3 - 3 * A1) + c3R * (3 * A2 - 4 * A4)) / 4


def phi_expr(R, upper_is_R, Tv=T):
    """the closed form on one branch: upper_is_R (R <= 90 deg) or upper = 90 deg"""
    q4 = PI / 4
    if upper_is_R:
        U = R
        tail = 0
    else:
        U = PI / 2
        tail = (1 - Tv) * C(R - PI / 2)
    integral = F(U, R) - F(q4, R) + Tv * (I3(R - U) - I3(R - q4))
    return tail + integral / Z


def branch(x1, x2):
    if x2 <= 90:
        return True
    if x1 >= 90:
        return False
    raise RuntimeError("box straddles the 90 deg breakpoint")


def _series(xc, branch_R_le_90, order, Tv=T):
    """Taylor coefficients c_0..c_{order-1} of Phi_5 about the ball xc (radians)"""
    return phi_expr(arb_series([xc, 1], prec=order), branch_R_le_90, Tv)


def _box(x1, x2):
    """(centre ball, h ball [-r, r], h^2 ball [0, r^2]) for the degree box [x1, x2] in radians"""
    c = deg_pt((Fraction(x1) + Fraction(x2)) / 2)
    r = (deg_pt(Fraction(x2) - Fraction(x1)) / 2).upper()
    h = arb(0, r)
    h2 = arb(r * r / 2, r * r / 2)
    return c, h, h2, deg_box(x1, x2)


def Phi_box(x1, x2, Tv=T):
    """ball enclosing Phi_5 on the degree box [x1, x2] (x1 = x2 allowed).
    Second-order Taylor form with Lagrange remainder:  Phi(R) = c0(c) + c1(c) h + c2(xi) h^2,
    xi in the box, h = R - c in [-r, r]; c2 on the whole box by series arithmetic on the ball."""
    br = branch(x1, x2)
    if x1 == x2:
        return phi_expr(deg_pt(x1), br, Tv)
    c, h, h2, B = _box(x1, x2)
    sc = _series(c, br, 2, Tv)
    sB = _series(B, br, 3, Tv)
    return sc[0] + sc[1] * h + sB[2] * h2


def dPhi_box(x1, x2):
    """ball enclosing Phi_5' (per RADIAN) on the degree box [x1, x2]:
    Phi'(R) = c1(c) + 2 c2(c) h + 3 c3(xi) h^2."""
    br = branch(x1, x2)
    if x1 == x2:
        return _series(deg_pt(x1), br, 2)[1]
    c, h, h2, B = _box(x1, x2)
    sc = _series(c, br, 3)
    sB = _series(B, br, 4)
    return sc[1] + 2 * sc[2] * h + 3 * sB[3] * h2


def Phi_quad(x):
    """THIRD evaluator: acb.integral of the rim integrand at a point R (degrees)"""
    R = deg_pt(x)
    U = R if x <= 90 else PI / 2
    Ra = acb(R)

    def f(b, analytic):
        s = b.sin()
        return (1 / (s ** 5) - acb(T)) * (Ra - b).sin() ** 3
    val = acb.integral(f, acb(PI / 4), acb(U), rel_tol=arb(2) ** (-120))
    out = val.real / Z
    if x > 90:
        out = out + (1 - T) * C(R - PI / 2)
    return out


def one_point():
    """Phi_5(180 deg) closed form: 1/Z - T (1/2 - C(45)) + (1 - T)/2"""
    return 1 / Z - T * (arb(fmpq(1, 2)) - C(PI / 4)) + (1 - T) / 2


# ------------------------------------------------------------------ the prover


def certify(lo, hi, base_hi, mode, breaks=(90,), max_tests=20000, min_width=Fraction(1, 10 ** 9)):
    """Left-to-right cover of [lo, hi] (exact degrees).
    Claim: Phi_5(R) > base for every R in (lo, hi], given Phi_5(lo) >= base, where
    base_hi is an UPPER bound for base (a Python Fraction or an arb's upper end).
    VALUE: Phi_box.lower() > base_hi.   SLOPE (mode 'S' allowed): dPhi_box.lower() > 0,
    left end chained.  Returns dict."""
    pts = [lo] + [b for b in breaks if lo < b < hi] + [hi]
    stack = [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)][::-1]
    boxes, tests = [], 0
    cur = lo
    while stack:
        a, b = stack.pop()
        tests += 1
        if tests > max_tests:
            return dict(ok=False, why="test budget exhausted", at=(a, b), boxes=boxes, tests=tests)
        if a != cur:
            raise RuntimeError("cover order broken")
        v = Phi_box(a, b)
        if v.lower() > base_hi:
            boxes.append((a, b, "V", v.lower()))
            cur = b
            continue
        if mode == "S":
            s = dPhi_box(a, b)
            if s.lower() > 0:
                boxes.append((a, b, "S", s.lower()))
                cur = b
                continue
        if b - a < min_width:
            return dict(ok=False, why="min box width reached", at=(a, b), boxes=boxes, tests=tests)
        mid = (a + b) / 2
        stack.append((mid, b))
        stack.append((a, mid))
    if cur != hi:
        raise RuntimeError("cover incomplete")
    return dict(ok=True, boxes=boxes, tests=tests)


FAILS = []


def gate(ok, what):
    print(f"  [{'PASS' if ok else 'FAIL'}] {what}", flush=True)
    if not ok:
        FAILS.append(what)


def s(x, n=16):
    return x.str(n, radius=False)


def meets(x, y):
    return not (x.upper() < y.lower() or y.upper() < x.lower())


def ab(x, n=17):
    return f"[{x.lower().str(n, radius=False)}, {x.upper().str(n, radius=False)}]"


def gamma_and_rmax():
    g = arb(fmpq(3, 4)).acos()
    Cg = C(g / 2)
    out = {}
    for m in (36, 59, 60):
        y = m * Cg
        # rho = C^{-1}(y) by bisection on exact rationals (radians), C increasing on [0, pi]
        a, b = Fraction(0), Fraction(3)               # 3 < pi, and C(3) > 0.99 > y for m <= 60
        if not (C(arb(q(b))) > y):
            raise RuntimeError("bracket")
        for _ in range(200):
            mid = (a + b) / 2
            cm = C(arb(q(mid)))
            if cm < y:
                a = mid
            elif cm > y:
                b = mid
            else:
                break
        if not (C(arb(q(a))) < y and C(arb(q(b))) > y):
            raise RuntimeError("rho not bracketed")
        rho = arb(q(a)).union(arb(q(b)))
        Rm = (PI + g / 2 - rho) * 180 / PI
        out[m] = (y, rho, Rm)
    return g, Cg, out


def main():
    print(f"# d5close_phi_arb.py  CONTENT-HASH {content_hash()}  (sha256[:16] of this file; no project-local import; python-flint {flint.__version__}, arb ball arithmetic, prec {PREC} bits)")
    print("# Object: Phi_5(R) in the RIM form, closed-form antiderivative (no quadrature); Phi_5' by arb Taylor series on the same closed form; box enclosures by second-order Taylor forms with the remainder coefficient enclosed on the whole box.")
    print("# HELD (rule 19): d = 5; T = 15/8; Z = 4/3; gamma = arccos(3/4); R_h = 85.5637 deg; breakpoint 90 deg; prec 256; box budget 20000 tests; min box width 1e-9 deg; acb.integral rel_tol 2^-120.")
    print("# Every bracket is a rigorous ball enclosure (lower, upper ends printed); decimals are for display, the gates compare balls.")

    print("\n### constants")
    g, Cg, rm = gamma_and_rmax()
    print(f"  gamma = arccos(3/4) = {ab(g * 180 / PI, 15)} deg ;  C_5(gamma/2) = {ab(Cg, 15)}")
    for m in (36, 59, 60):
        y, rho, Rm = rm[m]
        print(f"  m = {m}: m C_5(gamma/2) = {ab(y, 13)};  C_5^-1 = {ab(rho * 180 / PI, 12)} deg;  R_max({m}) = {ab(Rm, 12)} deg")
    gate(rm[59][2].upper() < arb(q("137.9534")), "R_max(59) < 137.9534 deg (phicert's right end of the band)")
    gate(rm[60][2].upper() < arb(q("137.6220")), "R_max(60) < 137.6220 deg (phicert's right end, pointed class)")
    gate(rm[36][2].upper() < arb(q("146.6658")), "R_max(36) < 146.6658 deg (phicert's right end, sign-only class)")
    t2 = (2 / arb(3).sqrt() - 1) / 2
    cRh = deg_pt("85.5637").cos()
    print(f"  t(2) = {ab(t2, 15)};  cos 85.5637 deg = {ab(cRh, 15)};  difference >= {(cRh - t2).lower().str(4, radius=False)}")
    gate(cRh.lower() > t2.upper(), "cos(85.5637 deg) > t(2), so arccos t(2) > 85.5637 deg (cos decreasing on [0, 180])")
    eps5 = A / (5 * TWO_HALF)
    print(f"  corner bound: eps_5 = (2^(5/2) - T)/(5 2^(5/2)) = {ab(eps5 * 180 / PI, 12)} deg")
    gate((deg_pt("3.8304") < eps5), "48.8304 - 45 = 3.8304 deg < eps_5, so the corner hand bound covers (45, 48.8304]")

    print("\n### rulers (rule 7)")
    # (a) closed form vs acb.integral (a different scheme) at levyread's 14 abscissae + the binding point
    pts = ["46", "50", "60", "85.5637", "88", "90", "100", "118.7", "130", "137.953", "146", "146.7167", "150", "180"]
    worst = 0.0
    for x in pts:
        cf = Phi_box(Fraction(x), Fraction(x))
        qd = Phi_quad(Fraction(x))
        ok = meets(cf, qd)
        worst = max(worst, float(abs(cf - qd).upper()))
        print(f"  R = {x:>9}: closed form {ab(cf, 16)}   acb.integral {ab(qd, 16)}   {'MEET' if ok else 'DISJOINT'}")
        if not ok:
            FAILS.append(f"ruler closed form vs acb.integral at {x}")
    print(f"  largest |closed form - acb.integral| upper bound: {worst:.3e}")
    # (b) vs phicert's certified enclosure at the binding point (another lane's interval engine)
    pH = Phi_box(Fraction("85.5637"), Fraction("85.5637"))
    phicert_lo, phicert_hi = q("0.0598161926573134"), q("0.0598161926573135")
    gate(pH.lower() > arb(phicert_lo) and pH.upper() < arb(phicert_hi),
         f"Phi_5(85.5637) = {ab(pH, 20)} lies inside phicert's printed enclosure [0.0598161926573134, 0.0598161926573135]")
    # (c) the one-point closed form at R = 180 (no integral at all)
    p180, op = Phi_box(Fraction(180), Fraction(180)), one_point()
    gate(meets(p180, op), f"R = 180: Phi_5 {ab(p180, 15)} meets the one-point closed form {ab(op, 15)}")
    # (d) phicert's 14 printed 13-decimal values (w-form, mpmath iv), as a ruler from another engine
    PHICERT = {"46": "0.0000000641084", "50": "0.0000361554451", "60": "0.0022719331496", "85.5637": "0.0598161926573",
               "88": "0.0699506822163", "90": "0.0786407592030", "100": "0.1235377571896", "118.7": "0.1719526953284",
               "130": "0.1450556367284", "137.953": "0.0916839858899", "146": "0.0086920470148",
               "146.7167": "-0.0000005975738", "150": "-0.0422557347135", "180": "-0.5161407592030"}
    bad = 0
    for x, v in PHICERT.items():
        cf = Phi_box(Fraction(x), Fraction(x))
        tol = Fraction(1, 2 * 10 ** 13)
        lo_, hi_ = arb(q(Fraction(v) - tol)), arb(q(Fraction(v) + tol))
        if not (cf.upper() >= lo_ and cf.lower() <= hi_):
            bad += 1
            print(f"    MISMATCH at {x}: {ab(cf)} vs phicert {v}")
    gate(bad == 0, f"phicert_phi_d5.txt's 14 printed w-form values (13 decimals) agree with the closed form at all 14 abscissae ({bad} mismatches)")

    print("\n### plants (rule 23)")
    for x in ("85.5637", "120", "170"):
        Tp = T * arb(fmpq(11, 10))
        moved = Phi_box(Fraction(x), Fraction(x), Tp) - Phi_box(Fraction(x), Fraction(x))
        req = -T * arb(fmpq(1, 10)) * C(deg_pt(x) - PI / 4)
        ok = meets(moved, req) and abs(moved).lower() > arb(fmpq(1, 10 ** 6))
        gate(ok, f"T' = 1.1T at R = {x}: moved {ab(moved, 13)}; required -0.1 T C_5(R - 45) = {ab(req, 13)}")
    # derivative plant: the series derivative must equal a centred difference quotient of the value
    for x in ("88", "100", "125"):
        h = Fraction(1, 10 ** 6)
        dq = (Phi_box(Fraction(x) + h, Fraction(x) + h) - Phi_box(Fraction(x) - h, Fraction(x) - h)) / (2 * deg_pt(h))
        dv = dPhi_box(Fraction(x), Fraction(x))
        print(f"  dPhi/dR at R = {x}: series {ab(dv, 12)} per rad; centred difference (h = 1e-6 deg) {ab(dq, 12)}; |diff| {abs(dv - dq).upper().str(3, radius=False)}")
        gate(abs(dv - dq).upper() < arb(fmpq(1, 10 ** 8)) and abs(dv).lower() > arb(fmpq(1, 100)),
             f"SERIES-DERIVATIVE ruler at {x}: agrees with the difference quotient to < 1e-8 (|Phi'| > 0.01, so not a zero-vs-zero match)")

    print("\n### orientation gates (rule 19): each FALSE claim must be refused by the sign the verdict uses")
    gate(pH.upper() < arb(q("0.0599")), "FALSE bound 'Phi_5 >= 0.0599 on the band': Phi_5(85.5637).upper < 0.0599 -> violation certified")
    r = certify(Fraction(125), Fraction(135), Phi_box(Fraction(125), Fraction(125)).upper(), "S", max_tests=200)
    gate(not r["ok"], f"FALSE claim 'Phi_5 >= Phi_5(125) on [125, 135]' (Phi_5 decreases there): prover refuses ({r.get('why')})")
    r = certify(Fraction(146), Fraction("147.5"), arb(0), "V", max_tests=400)
    gate(not r["ok"], f"FALSE claim 'Phi_5 > 0 on [146, 147.5]' (zero at 146.7167): prover refuses ({r.get('why')})")
    r = certify(Fraction(80), Fraction(86), pH.upper(), "V", max_tests=200)
    gate(not r["ok"], f"FALSE claim 'Phi_5 > Phi_5(R_h) on [80, 86]': prover refuses ({r.get('why')})")

    print("\n### CLAIM 1 (the band): Phi_5(R) >= Phi_5(85.5637) for every R in [85.5637, 137.9534] deg")
    print("  tested inequality in words: on each VALUE box the LOWER end of the ball enclosing Phi_5 on the box is GREATER THAN the UPPER end of the ball enclosing Phi_5(85.5637); on each SLOPE box the LOWER end of the ball enclosing Phi_5' is GREATER THAN 0")
    r = certify(Fraction("85.5637"), Fraction("137.9534"), pH.upper(), "S")
    if r["ok"]:
        nS = sum(1 for b in r["boxes"] if b[2] == "S")
        vmin = min((b[3] for b in r["boxes"] if b[2] == "V"), default=None)
        slope_end = max((b[1] for b in r["boxes"] if b[2] == "S"), default=None)
        print(f"  CERTIFIED: {len(r['boxes'])} boxes ({nS} SLOPE, {len(r['boxes']) - nS} VALUE), {r['tests']} tests; slope chain reaches {float(slope_end):.4f} deg; smallest VALUE lower end {vmin.str(8, radius=False)}")
    gate(r["ok"], "CLAIM 1 certified by the second engine")
    gate(pH.lower() > arb(q("0.0598")), f"VERDICT margin: Phi_5(85.5637).lower = {pH.lower().str(16, radius=False)} >= 0.0598 (tested in words: the LOWER end is GREATER THAN 0.0598)")

    print("\n### CLAIM 2 (no hole, sign only): Phi_5 > 0 on [48.8304, 146.6658] deg (and so on [48.8304, 137.6220])")
    p0 = Phi_box(Fraction("48.8304"), Fraction("48.8304"))
    print(f"  Phi_5(48.8304) = {ab(p0, 12)}")
    gate(p0.lower() > 0, "Phi_5(48.8304) > 0 (left end, a point evaluation)")
    print("  tested inequality in words: on each VALUE box the LOWER end of the ball enclosing Phi_5 is GREATER THAN 0; on each SLOPE box the LOWER end of the ball enclosing Phi_5' is GREATER THAN 0, chained from the left end")
    r2 = certify(Fraction("48.8304"), Fraction("146.6658"), arb(0), "S")
    if r2["ok"]:
        nS = sum(1 for b in r2["boxes"] if b[2] == "S")
        vmin = min((b[3] for b in r2["boxes"] if b[2] == "V"), default=None)
        print(f"  CERTIFIED: {len(r2['boxes'])} boxes ({nS} SLOPE, {len(r2['boxes']) - nS} VALUE), {r2['tests']} tests; smallest VALUE lower end {vmin.str(6, radius=False)}")
    gate(r2["ok"], "CLAIM 2 certified by the second engine")
    p_end = Phi_box(Fraction("146.6658"), Fraction("146.6658"))
    print(f"  Phi_5(146.6658) = {ab(p_end, 12)} (phicert: +0.000623271)")

    print("\n### every accepted box, and an INCLUSION probe of this engine's own box enclosures")
    print("  each accepted box's enclosure (VALUE: of Phi_5; SLOPE: of Phi_5') must contain the point values at 101 equally spaced points of the box")
    out_pts, n_pts = 0, 0
    for label, res in (("CLAIM 1", r), ("CLAIM 2", r2)):
        for a, b, kind, lw in res["boxes"]:
            print(f"    {label} [{float(a):12.7f}, {float(b):12.7f}] {kind}  lower {lw.str(9, radius=False)}")
            enc = Phi_box(a, b) if kind == "V" else dPhi_box(a, b)
            for k in range(101):
                x = a + (b - a) * k / 100
                v = Phi_box(x, x) if kind == "V" else dPhi_box(x, x)
                n_pts += 1
                if v.lower() < enc.lower() or v.upper() > enc.upper():
                    out_pts += 1
    gate(out_pts == 0, f"inclusion: {n_pts} point values all inside their box enclosures ({out_pts} outside)")
    # the inclusion probe's plant: drop the Lagrange remainder term (an UNSOUND enclosure) -- it must be caught
    caught = 0
    for a, b, kind, lw in r["boxes"] + r2["boxes"]:
        if kind != "V":
            continue
        c, h, h2, B = _box(a, b)
        sc = _series(c, branch(a, b), 2)
        bad_enc = sc[0] + sc[1] * h
        for k in range(101):
            x = a + (b - a) * k / 100
            v = Phi_box(x, x)
            if v.lower() < bad_enc.lower() or v.upper() > bad_enc.upper():
                caught += 1
                break
    gate(caught > 0, f"inclusion-probe plant: the first-order form WITHOUT its remainder is caught on {caught} VALUE boxes (the probe can fail)")

    print("\n### phicert's 32 band boxes, re-evaluated (a FALSIFICATION probe of its lower bounds)")
    print("  each phicert lower bound must lie BELOW the true function on its box; tested by the closed form at 201 equally spaced points per box (upper ends compared)")
    PC = [("85.5637000", "90.0000000", "S", "2.999780788e-02"), ("90.0000000", "92.9970875", "S", "9.873328767e-02"),
          ("92.9970875", "95.9941750", "S", "9.285974935e-02"), ("95.9941750", "98.9912625", "S", "8.183738627e-02"),
          ("98.9912625", "101.9883500", "S", "6.534985307e-02"), ("101.9883500", "104.9854375", "S", "4.322456306e-02"),
          ("104.9854375", "107.9825250", "S", "1.543851028e-02"), ("107.9825250", "109.4810688", "V", "1.049520902e-01"),
          ("109.4810688", "110.9796125", "V", "1.068118376e-01"), ("110.9796125", "112.4781562", "V", "1.081445752e-01"),
          ("112.4781562", "113.9767000", "V", "1.089073767e-01"), ("113.9767000", "115.4752438", "V", "1.090589159e-01"),
          ("115.4752438", "116.9737875", "V", "1.085597463e-01"), ("116.9737875", "118.4723312", "V", "1.073725701e-01"),
          ("118.4723312", "119.9708750", "V", "1.054624952e-01"), ("119.9708750", "121.4694188", "V", "1.027972790e-01"),
          ("121.4694188", "122.9679625", "V", "9.934755656e-02"), ("122.9679625", "124.4665062", "V", "9.508705294e-02"),
          ("124.4665062", "125.9650500", "V", "8.999277717e-02"), ("125.9650500", "127.4635938", "V", "8.404519742e-02"),
          ("127.4635938", "128.9621375", "V", "7.722839601e-02"), ("128.9621375", "130.4606812", "V", "6.953020329e-02"),
          ("130.4606812", "131.9592250", "V", "6.094230950e-02"), ("131.9592250", "132.7084969", "V", "9.320735032e-02"),
          ("132.7084969", "133.4577688", "V", "8.843146681e-02"), ("133.4577688", "134.2070406", "V", "8.341303490e-02"),
          ("134.2070406", "134.9563125", "V", "7.815232169e-02"), ("134.9563125", "135.7055844", "V", "7.264987144e-02"),
          ("135.7055844", "136.4548563", "V", "6.690650609e-02"), ("136.4548563", "137.2041281", "V", "6.092332524e-02"),
          ("137.2041281", "137.5787641", "V", "7.635379164e-02"), ("137.5787641", "137.9534000", "V", "7.319930342e-02")]
    viol, worst_gap, nchk = 0, None, 0
    for a, b, kind, lb in PC:
        a, b, lb = Fraction(a), Fraction(b), Fraction(lb)
        # phicert's box endpoints are printed to 7 decimals; the 201 points are taken inside the printed box
        for k in range(201):
            x = a + (b - a) * k / 200
            val = Phi_box(x, x) if kind == "V" else dPhi_box(x, x)
            nchk += 1
            gap = val.upper() - arb(q(lb))
            if gap < 0:
                viol += 1
            if worst_gap is None or gap < worst_gap:
                worst_gap, wg_at = gap, (kind, float(x))
    print(f"  {nchk} points; smallest (true value - phicert lower bound), upper end: {worst_gap.str(6, radius=False)} at {wg_at[0]} R = {wg_at[1]:.4f}")
    gate(viol == 0, f"no phicert lower bound lies above the true value at any of {nchk} points ({viol} violations)")
    # the falsification probe's own plant: a lower bound raised past the truth must be flagged
    a, b, kind, lb = PC[-1]
    raised = Fraction(lb) + Fraction(3, 100)
    flagged = any(Phi_box(x, x).upper() < arb(q(raised)) for x in [Fraction(a), Fraction(b)])
    gate(flagged, "probe plant: phicert's last VALUE lower bound raised by +0.03 is flagged (the probe can fail)")

    print(f"\n# GATE FAILURES: {len(FAILS)} {FAILS if FAILS else ''}")
    print("# END")


if __name__ == "__main__":
    main()
