#!/usr/bin/env python3
"""d5close_phid_arb.py -- a SECOND interval engine for polkproof's continuum-rim
function Phi_d at d in [6, 29], of a different kind from phicert_phi.py (rule 7),
plus an independent check of the (ESC-Q) flat-corner cap M_flat(d).

    Phi_d(R) = (1 - T) C_d(R - 90deg) [R > 90deg]
               + (1/Z_d) int_{45deg}^{min(90deg, R)} (csc^d b - T) sin^{d-2}(R - b) db

(the RIM form; phicert certifies the w-form, equal by one integration by parts,
chain/d5close_AUDIT.md sec 1.1).  Differences in kind from phicert:
  * T(d) and Z_d from the Gamma function (arb), not from rational recurrences;
  * C_d(x) = sin^{d-1}x/(d-1) 2F1(1/2, (d-1)/2; (d+1)/2; sin^2 x) / Z_d (x <= 90 deg),
    C_d(x) = 1 - C_d(180 - x) beyond -- a hypergeometric closed form, not the recurrence;
  * the b-integral by arb's rigorous adaptive quadrature (acb.integral), not Taylor models;
  * R-boxes by a second-order Taylor form  Phi(R) in Phi(c) + Phi'(c) h + Phi''(box) [0, r^2]/2,
    Phi'(R) in Phi'(c) + Phi''(box) h, with Phi'' enclosed on the whole box by the same
    quadrature run with R a BALL (every integrand evaluation is an enclosure valid for
    every R in the ball, which is all acb.integral needs: its docstring, "If analytic is
    False ... there are no restrictions on f").  For a box below 90 deg the upper limit
    R is a ball: the integral runs to the box's left end exactly and the sliver
    [R1, R] is bounded by (R2 - R1) x an enclosure of the integrand there.
    No monotone decomposition.

M_flat(d): the (ESC-Q) cap prover1_g2prime.esc_q_arity_cap (L561-567) with 6 -> d
(grind741 sec 4.1), at L = 2 sqrt2, computed BOTH from its defining integral
(acb.integral of sin^{d-2}/cos^d on [0, r], r = min(gamma/2, atan(2/L))) and from
phicert's closed form T(d)(d-1)Z_d 7^{(d-1)/2}/2^{d/2}; both floors compared with
phicert's m0(d) and the quoted columns.

Work budgets only (rule 5): box tests per d, minimum box width.  Run with a python
that has python-flint:  python -u chain/d5close_phid_arb.py
"""
import hashlib
import os
import re
from fractions import Fraction

import flint
from flint import acb, arb, ctx, fmpq

PREC = 128
ctx.prec = PREC
HERE = os.path.dirname(os.path.abspath(__file__))


def content_hash():
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


PI = arb.pi()
SQRT_PI = PI.sqrt()


def q(x):
    x = Fraction(x)
    return fmpq(x.numerator, x.denominator)


def deg_pt(x):
    return arb(q(x)) * PI / 180


def deg_box(x1, x2):
    return deg_pt(x1).union(deg_pt(x2))


class D:
    def __init__(self, d, Tmul=None):
        self.d = d
        self.n = d - 2
        self.T = 2 * arb(fmpq(d + 2, 2)).gamma() / (SQRT_PI * arb(fmpq(d + 1, 2)).gamma())
        if Tmul is not None:
            self.T = self.T * Tmul
        self.Z = SQRT_PI * arb(fmpq(d - 1, 2)).gamma() / arb(fmpq(d, 2)).gamma()
        self.two_half = arb(2) ** fmpq(d, 2)

    # C_d by the hypergeometric closed form
    def _Ilow(self, x):
        """int_0^x sin^n for a ball x inside [0, pi/2]"""
        s = x.sin()
        n = self.n
        return s ** (n + 1) / (n + 1) * (s * s).hypgeom_2f1(arb(fmpq(1, 2)), arb(fmpq(n + 1, 2)), arb(fmpq(n + 3, 2)))

    def C(self, x):
        """C_d on a ball x within [0, pi] (enclosure by endpoints; C is nondecreasing on [0, pi],
        0 below and 1 above)"""
        lo, hi = x.lower(), x.upper()
        return self._Cpt(lo).union(self._Cpt(hi))

    def _J(self, y):
        """int_0^y cos^n for a ball y inside (-pi/2, pi/2): sin y 2F1((1-n)/2, 1/2; 3/2; sin^2 y) (odd in y)"""
        s = y.sin()
        n = self.n
        return s * (s * s).hypgeom_2f1(arb(fmpq(1 - n, 2)), arb(fmpq(1, 2)), arb(fmpq(3, 2)))

    def _Cpt(self, x):
        """C_d at a ball x in [0, pi]: three hypergeometric branches, chosen by the midpoint;
        each branch is an identity valid on the whole ball it is applied to (|x| < pi/2 for
        _Ilow, |pi/2 - x| < pi/2 for _J)"""
        if x.upper() <= 0:
            return arb(0)
        if x.lower() >= PI.upper():
            return arb(1)
        m = x.mid()
        if m <= PI / 4:
            return self._Ilow(x) / self.Z
        if m <= 3 * PI / 4:
            return arb(fmpq(1, 2)) - self._J(PI / 2 - x) / self.Z
        return 1 - self._Ilow(PI - x) / self.Z

    def Ck(self, x, k):
        """k-th derivative of C_d at a ball x in [0, pi]"""
        if k == 0:
            return self.C(x)
        s, c = x.sin(), x.cos()
        n = self.n
        if k == 1:
            return s ** n / self.Z
        return n * s ** (n - 1) * c / self.Z

    def gk(self, b, R, k):
        """d^k/dR^k of (csc^d b - T) sin^n(R - b), as an acb (b complex ball, R real ball)"""
        n, d = self.n, self.d
        Ra = acb(R)
        s, c = (Ra - b).sin(), (Ra - b).cos()
        if k == 0:
            f = s ** n
        elif k == 1:
            f = n * s ** (n - 1) * c
        else:
            f = n * (n - 1) * s ** (n - 2) * c * c - n * s ** n
        return (1 / b.sin() ** d - acb(self.T)) * f

    def Phik(self, x1, x2, k, tol=None):
        """enclosure of Phi_d^{(k)} (per radian^k) for every R in the degree box [x1, x2]"""
        R = deg_pt(x1) if x1 == x2 else deg_box(x1, x2)
        below = x2 <= 90
        if not below and x1 < 90:
            raise RuntimeError("box straddles 90 deg")
        a = acb(PI / 4)
        rel = arb(2) ** (-100 if x1 == x2 else -40)
        if below:
            ub = deg_pt(x1)
            val = acb.integral(lambda b, _: self.gk(b, R, k), a, acb(ub), rel_tol=rel).real
            if x1 != x2:
                # the sliver b in [x1, R], R in [x1, x2]: R - b in [0, x2 - x1]
                bb = deg_box(x1, x2)
                w = deg_pt(Fraction(x2) - Fraction(x1))
                xs = arb(0).union(w)
                n = self.n
                s, c = xs.sin(), xs.cos()
                f = s ** n if k == 0 else (n * s ** (n - 1) * c if k == 1 else n * (n - 1) * s ** (n - 2) * c * c - n * s ** n)
                rem = (1 / bb.sin() ** self.d - self.T) * f * w * arb(0, 1)
                val = val + rem
            tail = arb(0)
        else:
            val = acb.integral(lambda b, _: self.gk(b, R, k), a, acb(PI / 2), rel_tol=rel).real
            tail = (1 - self.T) * self.Ck(R - PI / 2, k)
        return tail + val / self.Z

    def Phi_pt(self, x):
        return self.Phik(x, x, 0)

    def one_point(self):
        """Phi_d(180) closed form: 1/Z - T (1/2 - C(45)) + (1 - T)/2"""
        return 1 / self.Z - self.T * (arb(fmpq(1, 2)) - self._Cpt(PI / 4)) + (1 - self.T) / 2


def box_value(Dd, a, b):
    if a == b:
        return Dd.Phik(a, a, 0)
    c = (Fraction(a) + Fraction(b)) / 2
    r = (deg_pt(Fraction(b) - Fraction(a)) / 2).upper()
    h = arb(0, r)
    h2 = arb(r * r / 2, r * r / 2)
    return Dd.Phik(c, c, 0) + Dd.Phik(c, c, 1) * h + Dd.Phik(a, b, 2) * h2 / 2


def box_slope(Dd, a, b):
    c = (Fraction(a) + Fraction(b)) / 2
    r = (deg_pt(Fraction(b) - Fraction(a)) / 2).upper()
    return Dd.Phik(c, c, 1) + Dd.Phik(a, b, 2) * arb(0, r)


def certify(Dd, lo, hi, base_hi, left_is_base=False, max_tests=3000, min_width=Fraction(1, 10 ** 7)):
    """Claim: Phi_d(R) >= base for every R in [lo, hi].  base_hi is an upper bound of base.
    The SLOPE induction needs Phi_d(lo) >= base: either base IS Phi_d(lo) (left_is_base=True,
    the band claim, base = Phi_d(R_h), lo = R_h), or it is checked here (Phi_d(lo).lower > base_hi)."""
    if not left_is_base and not (Dd.Phik(lo, lo, 0).lower() > base_hi):
        return dict(ok=False, why="left end below the base", at=(lo, lo), boxes=[], tests=0)
    pts = [lo] + ([Fraction(90)] if lo < 90 < hi else []) + [hi]
    stack = [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)][::-1]
    boxes, tests, cur = [], 0, lo
    while stack:
        a, b = stack.pop()
        tests += 1
        if tests > max_tests:
            return dict(ok=False, why="test budget exhausted", at=(a, b), boxes=boxes, tests=tests)
        if a != cur:
            raise RuntimeError("cover order broken")
        v = box_value(Dd, a, b)
        if v.lower() > base_hi:
            boxes.append((a, b, "V", v.lower()))
            cur = b
            continue
        s = box_slope(Dd, a, b)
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


def gamma_struct():
    return arb(fmpq(3, 4)).acos()


def Cinv(Dd, y):
    """rho with C_d(rho) = y, bracketed by exact rationals (radians)"""
    a, b = Fraction(0), Fraction(3)
    if not (Dd._Cpt(arb(q(b))) > y):
        raise RuntimeError("bracket")
    for _ in range(140):
        mid = (a + b) / 2
        cm = Dd._Cpt(arb(q(mid)))
        if cm < y:
            a = mid
        elif cm > y:
            b = mid
        else:
            break
    if not (Dd._Cpt(arb(q(a))) < y and Dd._Cpt(arb(q(b))) > y):
        raise RuntimeError("rho not bracketed")
    return arb(q(a)).union(arb(q(b)))


def M_flat_closed(Dd):
    d = Dd.d
    return Dd.T * (d - 1) * Dd.Z * arb(7) ** fmpq(d - 1, 2) / Dd.two_half


def M_flat_integral(Dd):
    """prover1's esc_q_arity_cap with 6 -> d at L = 2 sqrt2, its integral by acb.integral"""
    d = Dd.d
    L = 2 * arb(2).sqrt()
    g = (1 - 2 / (L * L)).acos()
    if not ((g / 2) < (2 / L).atan()):
        raise RuntimeError("r is not gamma/2")
    r = g / 2
    w = acb.integral(lambda x, _: x.sin() ** (d - 2) / x.cos() ** d, acb(0), acb(r), rel_tol=arb(2) ** (-100)).real / Dd.Z
    return Dd.T / ((L / 2) ** d * w)


FAILS = []


def gate(ok, what):
    print(f"  [{'PASS' if ok else 'FAIL'}] {what}", flush=True)
    if not ok:
        FAILS.append(what)


def ab(x, n=14):
    return f"[{x.lower().str(n, radius=False)}, {x.upper().str(n, radius=False)}]"


def parse_phicert():
    """phicert_phi_d6_29.txt: per d, m0, the certification right end, the Phi_d(R_h) enclosure
    (13 decimals) and Phi_d(right end) (6 decimals) -- quoted as RULERS, never as inputs to a bound."""
    txt = open(os.path.join(HERE, "phicert_phi_d6_29.txt")).read()
    out = {}
    for blk in txt.split("\n## d = ")[1:]:
        d = int(blk.split(".")[0])
        m0 = int(re.search(r"m0 = (\d+) \(the SMALLEST", blk).group(1))
        rhi = re.search(r"certification right end ([\d.]+) deg", blk).group(1)
        ph = re.search(r"Phi_%d\(85\.5637\) in \[\+([\d.]+), \+([\d.]+)\]  ->" % d, blk)
        pr = re.search(r"Phi_%d\(right end [\d.]+\) in \[\+([\d.]+), \+([\d.]+)\]" % d, blk)
        mf = re.search(r"M_flat\(%d\) in \[\+([\d.]+), \+([\d.]+)\] -> floor (\d+)" % d, blk)
        out[d] = dict(m0=m0, rhi=Fraction(rhi), ph=(ph.group(1), ph.group(2)), pr=(pr.group(1), pr.group(2)),
                      mf_floor=int(mf.group(3)))
    return out


M_LENCERT1 = {6: 194, 7: 424, 8: 907, 9: 1909, 10: 3970, 11: 8170, 12: 16675, 13: 33795, 14: 68090, 15: 136483}
M_CERTDP2 = {6: 194, 7: 424, 8: 907, 9: 1909, 10: 3970, 11: 8170, 12: 16675, 13: 33796, 14: 68090, 15: 136484}
# msandwich1's quoted M(d) (certdp2_certdp.M_of) at d >= 16, msandwich1_sand_d13-16.txt L12, msandwich1_sand_d27-29.txt L11
M_MSANDWICH = {16: 272361, 29: 1697718247}


def main():
    print(f"# d5close_phid_arb.py  CONTENT-HASH {content_hash()}  (sha256[:16] of this file; no project-local import; python-flint {flint.__version__}, arb, prec {PREC} bits)")
    print("# Object: polkproof's Phi_d, RIM form, d in [6, 29]; acb.integral quadrature; hypergeometric C_d; Gamma-function T, Z; Taylor-form boxes. Plus M_flat(d) two ways.")
    print("# HELD (rule 19): R_h = 85.5637 deg; gamma = arccos(3/4); breakpoint 90 deg; prec 128; acb.integral rel_tol 2^-100 at points, 2^-40 on boxes; box budget 3000 tests per d; min width 1e-7 deg; right ends = phicert's (re-derived here as an upper bound on R_max(m0)).")
    PC = parse_phicert()
    g = gamma_struct()
    print(f"  gamma = {ab(g * 180 / PI)} deg")
    summary = []
    for d in range(6, 30):
        Dd = D(d)
        P = PC[d]
        print(f"\n## d = {d}: T = {ab(Dd.T, 12)}, Z = {ab(Dd.Z, 12)}; phicert m0 = {P['m0']}, right end {float(P['rhi']):.4f}")
        # ---- M_flat two ways
        Mc, Mi = M_flat_closed(Dd), M_flat_integral(Dd)
        fl_c = int(Mc.lower().floor().unique_fmpz()) if Mc.lower().floor().unique_fmpz() is not None else None
        fl_c_hi = int(Mc.upper().floor().unique_fmpz())
        print(f"  M_flat closed form {ab(Mc, 16)}; defining integral (acb.integral) {ab(Mi, 16)}")
        gate(not (Mc.upper() < Mi.lower() or Mi.upper() < Mc.lower()), f"M_flat({d}): closed form MEETS the defining-integral evaluation")
        gate(fl_c == fl_c_hi and fl_c == P["mf_floor"], f"floor M_flat({d}) = {fl_c} = phicert's floor {P['mf_floor']}")
        gate(P["m0"] <= fl_c, f"phicert's m0({d}) = {P['m0']} <= floor M_flat({d}) = {fl_c} (so every arity > M(d) >= M_flat(d) is >= m0)")
        if d in M_LENCERT1:
            print(f"    quoted: lencert1 {M_LENCERT1[d]}, certdp2 {M_CERTDP2[d]} (closed-form floor {fl_c})")
        if d in M_MSANDWICH:
            gate(M_MSANDWICH[d] == fl_c, f"msandwich1's quoted M({d}) = {M_MSANDWICH[d]} equals the closed-form floor")
        # ---- R_max(m0) two ways
        y = P["m0"] * Dd._Cpt(g / 2)
        rho = Cinv(Dd, y)
        Rm = (PI + g / 2 - rho) * 180 / PI
        gate(Rm.upper() < arb(q(P["rhi"])), f"R_max(m0) = {ab(Rm, 12)} deg < phicert's right end {float(P['rhi']):.4f}")
        # ---- binding point vs phicert's enclosure, plants
        pH = Dd.Phi_pt(Fraction("85.5637"))
        lo_, hi_ = arb(q(P["ph"][0])), arb(q(P["ph"][1]))
        tol = arb(fmpq(1, 2 * 10 ** 13))
        gate(pH.upper() >= lo_ - tol and pH.lower() <= hi_ + tol,
             f"Phi_{d}(85.5637) = {ab(pH, 16)} meets phicert's printed [{P['ph'][0]}, {P['ph'][1]}] (13 decimals)")
        p180, op = Dd.Phi_pt(Fraction(180)), Dd.one_point()
        gate(not (p180.upper() < op.lower() or op.upper() < p180.lower()), f"R = 180: Phi_{d} {ab(p180, 10)} meets the one-point closed form {ab(op, 10)}")
        D11 = D(d, Tmul=arb(fmpq(11, 10)))
        moved = D11.Phi_pt(Fraction("85.5637")) - pH
        req = -Dd.T * arb(fmpq(1, 10)) * Dd._Cpt(deg_pt(Fraction("85.5637")) - PI / 4)
        gate(not (moved.upper() < req.lower() or req.upper() < moved.lower()) and abs(moved).lower() > arb(fmpq(1, 10 ** 8)),
             f"PLANT T' = 1.1T at R_h moved {ab(moved, 10)}; required -0.1 T C_d(R_h - 45) {ab(req, 10)}")
        pR = Dd.Phi_pt(P["rhi"])
        tol6 = arb(fmpq(1, 2 * 10 ** 6))
        gate(pR.upper() >= arb(q(P["pr"][0])) - tol6 and pR.lower() <= arb(q(P["pr"][1])) + tol6,
             f"Phi_{d}(right end) = {ab(pR, 9)} meets phicert's printed [{P['pr'][0]}, {P['pr'][1]}]")
        # ---- orientation gate: a FALSE claim must be refused
        rf = certify(Dd, Fraction(80), Fraction(86), pH.upper(), max_tests=60)
        gate(not rf["ok"], f"ORIENTATION 1: FALSE claim 'Phi_{d} > Phi_{d}(R_h) on [80, 86]' refused ({rf.get('why')})")
        p150 = Dd.Phi_pt(Fraction(150))
        rs = certify(Dd, Fraction(150), Fraction(170), p150.upper(), left_is_base=True, max_tests=200)
        gate(not rs["ok"], f"ORIENTATION 2 (exercises the SLOPE sign): FALSE claim 'Phi_{d} >= Phi_{d}(150) on [150, 170]' (Phi_d decreases past its argmax <= 139 deg) refused ({rs.get('why')})")
        # ---- the claim
        r = certify(Dd, Fraction("85.5637"), P["rhi"], pH.upper(), left_is_base=True)
        if r["ok"]:
            nS = sum(1 for x in r["boxes"] if x[2] == "S")
            vmin = min((x[3] for x in r["boxes"] if x[2] == "V"), default=None)
            print(f"  CERTIFIED: Phi_{d}(R) >= Phi_{d}(85.5637) on [85.5637, {float(P['rhi']):.4f}]: {len(r['boxes'])} boxes ({nS} SLOPE, {len(r['boxes']) - nS} VALUE), {r['tests']} tests; smallest VALUE lower end {vmin.str(6, radius=False) if vmin is not None else '-'}")
            for a, b, kind, lw in r["boxes"]:
                print(f"      [{float(a):12.7f}, {float(b):12.7f}] {kind}  lower {lw.str(8, radius=False)}")
        else:
            print(f"  NOT CERTIFIED: {r['why']} at {r['at']}")
        if r["ok"]:
            # INCLUSION probe of this engine's own box enclosures, and its plant (remainder dropped)
            outside, npts, caught = 0, 0, 0
            for a, b, kind, lw in r["boxes"]:
                enc = box_value(Dd, a, b) if kind == "V" else box_slope(Dd, a, b)
                c = (Fraction(a) + Fraction(b)) / 2
                rr = (deg_pt(Fraction(b) - Fraction(a)) / 2).upper()
                bad = (Dd.Phik(c, c, 0) + Dd.Phik(c, c, 1) * arb(0, rr)) if kind == "V" else Dd.Phik(c, c, 1)
                hit = False
                for k in range(21):
                    x = a + (b - a) * k / 20
                    v = Dd.Phik(x, x, 0 if kind == "V" else 1)
                    npts += 1
                    if v.lower() < enc.lower() or v.upper() > enc.upper():
                        outside += 1
                    if v.lower() < bad.lower() or v.upper() > bad.upper():
                        hit = True
                caught += hit
            gate(outside == 0, f"inclusion: {npts} point values of Phi_{d} / Phi_{d}' inside their box enclosures ({outside} outside)")
            gate(caught > 0, f"inclusion plant: the Taylor form WITHOUT its Phi'' remainder is caught on {caught} of {len(r['boxes'])} boxes (the probe can fail)")
        gate(r["ok"], f"CLAIM d = {d} certified by the second engine (tested in words: VALUE box lower end GREATER THAN the upper end of Phi_{d}(85.5637); SLOPE box lower end of Phi_{d}' GREATER THAN 0)")
        gate(pH.lower() > 0, f"margin Phi_{d}(85.5637).lower = {pH.lower().str(13, radius=False)} > 0")
        summary.append((d, P["m0"], pH, r["ok"], len(r["boxes"]) if r["ok"] else None))
    print("\n## summary: d, m0, Phi_d(85.5637) lower end, certified, boxes")
    for d, m0, pH, ok, nb in summary:
        print(f"  {d:3d} {m0:>11d}  {pH.lower().str(13, radius=False)}  {'CERTIFIED' if ok else 'FAIL'}  {nb}")
    print(f"\n# GATE FAILURES: {len(FAILS)} {FAILS if FAILS else ''}")
    print("# END")


if __name__ == "__main__":
    main()
