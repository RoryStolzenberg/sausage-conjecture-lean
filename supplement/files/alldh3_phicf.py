#!/usr/bin/env python3
"""alldh3_phicf.py -- polkproof's Phi_d (polkproof_POLK.md sec 2.3) at d in [41, 200] (+ samples to d = 1000),
from the TRUE hole arccos zeta_K(d), for lane alld (helper alldh3, 2026-10-06).

THE OBJECT.  Phi_d(R) := (2^{d/2} - T) C_d(R - 45) - int_{45}^{90} d csc^d t cot t C_d(R - t) dt
(polkproof sec 2.3), equal by one integration by parts to the RIM form
    Phi_d(R) = (1 - T) C_d(R - 90) [R > 90] + (1/Z) int_{45}^{min(90, R)} (csc^d b - T) sin^{d-2}(R - b) db.
CLOSED FORM (derived here; checked against both forms to 1e-45 by the third evaluator, below).  In the rim form put
v = cot b: csc^d b sin^{d-2}(R - b) db = -(v sin R - cos R)^{d-2} dv, so the csc^d part integrates exactly, and
    Phi_d(R) = C_d(R - 90) - T C_d(R - 45) + [ (sqrt2 sin(R - 45))^{d-1} - max(0, -cos R)^{d-1} ] / ((d-1) Z_d sin R)
for R in (45, 180), with C_d(x) = 0 for x <= 0 and Z_d = int_0^pi sin^{d-2}.  Its derivative (the two
max(0, -cos R)^{d-2} terms cancel):
    Z_d Phi_d'(R) = -T (u/sqrt2)^{d-2} + u^{d-2} (c + s)/s - (u^{d-1} - v^{d-1}) c / ((d-1) s^2),
    s = sin R, c = cos R, u = s - c = sqrt2 sin(R - 45), v = max(0, -c).

MODES (each a per-d battery; work budgets only, no clock read -- rule 5):
  cf   : a NEW interval engine (mpmath iv, prec 200) on the closed form.  No quadrature, no discretisation.  C_d, T, Z,
         gamma, R_max from chain/phicert_phi.py (imported READ-ONLY: Dim.C by the exact recurrence, T_exact,
         Rmax_enclosure, gamma_enclosure).  Boxes by the mean-value form Phi(mid) + Phi'(box)[-r, r].
  arb  : the frozen engine chain/d5close_phid_arb.py (python-flint arb; RIM form by acb.integral; Gamma-function T, Z;
         hypergeometric C_d; second-order Taylor boxes), imported READ-ONLY and unchanged, driven on the same claims.
  ivw  : the frozen engine chain/phicert_phi.py's own w-form Taylor-model quadrature at pc30h1's settings
         (prec 113, N = 12 + d//2, K = 16) on a stated SAMPLE, to measure where it stops resolving.
Float pre-pass (chooses intervals only): R_z by bisection on the closed form at 60+ digits; R_max(m) from
chain/pc30rdh2_phiruler.py's betainc C_d (imported READ-ONLY).  Third evaluator (rule 7 ruler, float):
pc30rdh2_phiruler.Dim.phi_rim (tanh-sinh quadrature of the rim integral), printed beside every certified point value.

CLAIMS per d (cf and arb):
  hole   h_d := arccos zeta_K(d) rounded DOWN to 1e-6 deg, zeta_K(d) = (T(d)^{1/d} - 1)/2 (fah2 sec 3, L_min = 2);
         certified as cos(h_d) lower end GREATER THAN zeta_K(d) upper end, so h_d < the true hole.
  (P)    m*_d = the least m with Phi_d > 0 on [h_d, R_max(m)] (R_max rounded UP to 1e-6 deg), ONE-SIDED: (S) certified at
         m*_d AND Phi_d certified NEGATIVE at R_max(m*_d - 1) rounded DOWN, a point inside the (m*_d - 1) interval.
  (R)    Phi_d > 0 on [h_d, R_max(d + 1)] (rows to k = d; m_top = d + 1).
  MIN    on each interval: Phi_d >= 0.999 min(Phi_d(left end), Phi_d(right end)) -- certifies WHERE the minimum sits
         (at that end, to 0.1 %); if refused, the certified lower bound of the (S) cover is reported instead.
ORIENTATION (rule 19), every d, verdict ABORTED unless each is detected with the verdict's sign:
  (a') Phi_d(R_max(m*_d - 1) rounded DOWN) certified < 0;  (a) same at rounded UP;
  (b)  FALSE claim 'Phi_d > 0 on [R_max(m*_d), R_max(m*_d - 1)]' REFUSED;
  (cL) FALSE bound 'Phi_d >= 1.001 Phi_d(h_d) on [h_d, h_d + 0.01]' REFUSED;  (cR) the same at the (P) right end;
  (H)  FALSE hole 'h_d + 1e-3 < true hole' REFUSED by the comparison (H) uses.
PLANTS (rule 23), every d: T' = 1.1 T on the (P) interval (moves Phi by exactly -0.1 T C_d(R - 45)), and T' = 2 T on the
(R) interval; each prints what it MOVED at both ends in units of the margin there, and whether it flipped the verdict.

Run:  python3 -u alldh3_phicf.py cf <d_lo> <d_hi> <procs> [extra d ...]
      <python with python-flint> -u alldh3_phicf.py arb <d_lo> <d_hi> <procs> [extra d ...]
      python3 -u alldh3_phicf.py ivw <procs> <d> [<d> ...]
"""
import hashlib
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
IMPORTS = ["phicert_phi.py", "d5close_phid_arb.py", "pc30rdh2_phiruler.py"]

PLACES = 6                      # rounding grid of the interval ends, 10^-6 deg (HELD)
IV_PREC = 200                   # cf engine precision = IV_PREC + 2d bits (HELD): the forward recurrence for C_d(gamma/2) ~ 2^{-1.5d} needs it
CF_MAX_BOXES = 200000           # cf work budget per claim (HELD)
CF_MIN_WIDTH = Fraction(1, 10 ** 9)
ARB_MAX_TESTS = 40000           # arb work budget per claim (HELD)
MIN_FRAC = Fraction(999, 1000)  # MIN claim threshold factor (HELD)
FALSE_FRAC = Fraction(1001, 1000)
# pc30h1_phiwide_{arb,iv}.txt d = 41 rows (the reproduction ruler): R -> printed value
PC30H1_D41 = {"85.5637": "0.002205112336616693", "88.8328": "0.02729324358", "90": "0.06268491895",
              "178.2304": "0.01756343559", "178.2565": "-0.02758518557", "178.2566": "-0.02775718800"}
PC30H1_D41_RMAX = {23: "178.230314322", 22: "178.256532159"}


def content_hash():
    h = hashlib.sha256()
    for name in [os.path.basename(__file__)] + IMPORTS:
        with open(os.path.join(HERE, name), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def sha16(name):
    with open(os.path.join(HERE, name), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def fq(x, nd=6):
    return f"{float(x):.{nd}f}"


def gx(x):
    """the right-end scaling limit (e^x - 1)/x - 2"""
    return math.expm1(x) / x - 2


# ------------------------------------------------------------------ float pre-pass (chooses intervals only)

def float_pre(d):
    import mpmath as mp
    import pc30rdh2_phiruler as R3
    dps = 60 + d // 10
    with mp.workdps(dps):
        D3 = R3.Dim(d)
        T, Z = D3.T, D3.Z

        def phi(Rdeg):
            R = mp.radians(Rdeg)
            s, c = mp.sin(R), mp.cos(R)
            v = max(-c, mp.mpf(0))
            return D3.C(R - mp.pi / 2) - T * D3.C(R - mp.pi / 4) + ((s - c) ** (d - 1) - v ** (d - 1)) / ((d - 1) * s * Z)

        lo, hi = mp.mpf(150), mp.mpf(180) - mp.mpf(10) ** -9
        if not (phi(lo) > 0 > phi(hi)):
            raise RuntimeError(f"float bracket of R_z fails at d = {d}")
        for _ in range(90):
            mid = (lo + hi) / 2
            if phi(mid) > 0:
                lo = mid
            else:
                hi = mid
        Rz = (lo + hi) / 2
        m = 2
        while D3.Rmax(m) is None or D3.Rmax(m) > Rz:
            m += 1
        tau = mp.e ** (mp.log(T) / d)
        hole = mp.degrees(mp.acos((tau - 1) / 2))
        return dict(Rz=Rz, m_f=m, hole=hole, xz=float(d * (mp.pi - mp.radians(Rz))))


def ruler3(d, Rq):
    """third evaluator: pc30rdh2's rim quadrature (float), at R = Rq (exact Fraction)"""
    import mpmath as mp
    import pc30rdh2_phiruler as R3
    with mp.workdps(50 + d // 8):
        return R3.Dim(d).phi_rim(mp.mpf(Rq.numerator) / Rq.denominator)


# ------------------------------------------------------------------ engine cf (closed form, mpmath iv)

class CF:
    def __init__(self, d, Tmul=None):
        import phicert_phi as PA
        from mpmath import iv
        iv.prec = IV_PREC + 2 * d
        self.PA, self.iv = PA, iv
        self.d = d
        self.D = PA.Dim(d)
        self.T = self.D.T if Tmul is None else self.D.T * Tmul
        self.Z = self.D.Z
        self.SQ2 = iv.sqrt(2)

    def phi(self, Rq):
        """Phi_d at an exact R (degrees, Fraction), enclosure"""
        iv, PA, d = self.iv, self.PA, self.d
        R = PA.rad(Rq)
        s, c = iv.sin(R), iv.cos(R)
        u = s - c
        F = u ** (d - 1)
        Cterm = self.iv.mpf(0)
        if Rq > 90:
            v = -c
            F = F - v ** (d - 1)
            Cterm = self.D.C(R - PA.PI / 2)
        return Cterm - self.T * self.D.C(R - PA.PI / 4) + F / ((d - 1) * s * self.Z)

    def dphi_box(self, a, b):
        """enclosure of Phi_d' (per radian) for every R in [a, b] degrees (a box not straddling 90)"""
        iv, PA, d = self.iv, self.PA, self.d
        R = iv.mpf([PA.rad(a).a, PA.rad(b).b])
        s, c = iv.sin(R), iv.cos(R)
        u = s - c
        if a >= 90:
            vt = (-c) ** (d - 1)      # -cos R >= 0 on the box; the enclosure of -c may dip below 0, a superset
        else:
            vt = iv.mpf(0)
        ud2 = u ** (d - 2)
        val = -self.T * (u / self.SQ2) ** (d - 2) + ud2 * (c + s) / s - (ud2 * u - vt) * c / ((d - 1) * s * s)
        return val / self.Z

    def box_lower(self, a, b):
        iv, PA = self.iv, self.PA
        m = (a + b) / 2
        r = PA.rad((b - a) / 2).b
        v = self.phi(m)
        dp = self.dphi_box(a, b)
        bound = max(abs(dp.a), abs(dp.b))
        return (v - iv.mpf(bound) * r).a

    def certify(self, lo, hi, thr, max_boxes=CF_MAX_BOXES, min_width=CF_MIN_WIDTH):
        """Claim: Phi_d(R) > thr for every R in [lo, hi] (thr a number; its upper end is used)."""
        thr = (self.PA.ivq(thr) if isinstance(thr, (Fraction, int)) else self.iv.mpf(thr)).b
        pts = [lo] + ([Fraction(90)] if lo < 90 < hi else []) + [hi]
        stack = [(pts[i], pts[i + 1]) for i in range(len(pts) - 1)][::-1]
        n, tested, minlo, argmin, cur = 0, 0, None, None, lo
        while stack:
            a, b = stack.pop()
            tested += 1
            if tested > max_boxes:
                return dict(ok=False, why="box budget exhausted", at=(a, b), tested=tested)
            if a != cur:
                raise RuntimeError("cover order broken")
            lw = self.box_lower(a, b)
            if lw > thr:
                n += 1
                cur = b
                if minlo is None or lw < minlo:
                    minlo, argmin = lw, (a, b)
                continue
            if b - a < min_width:
                return dict(ok=False, why="min box width reached", at=(a, b), tested=tested)
            mid = (a + b) / 2
            stack.append((mid, b))
            stack.append((a, mid))
        if cur != hi:
            raise RuntimeError("cover incomplete")
        return dict(ok=True, boxes=n, tested=tested, lb=minlo, argmin=argmin)

    def Rmax(self, m, g):
        Rm, y = self.PA.Rmax_enclosure(self.D, m, g)
        return Rm

    def ceil_q(self, x):
        from mpmath import mpf, ceil
        u = self.iv.mpf(x).b
        q = Fraction(int(ceil(mpf(u) * 10 ** PLACES)), 10 ** PLACES)
        if not (self.PA.ivq(q).a >= u):
            raise RuntimeError("ceil check failed")
        return q

    def floor_q(self, x):
        from mpmath import mpf, floor
        u = self.iv.mpf(x).a
        q = Fraction(int(floor(mpf(u) * 10 ** PLACES)), 10 ** PLACES)
        if not (self.PA.ivq(q).b <= u):
            raise RuntimeError("floor check failed")
        return q

    def zK(self):
        iv = self.iv
        tau = iv.exp(iv.log(self.D.T) / self.d)
        return (tau - 1) / 2

    def hole_below(self, h):
        """True iff h (Fraction degrees) is CERTIFIED below the true hole: cos(h).a > zeta_K.b"""
        return bool(self.iv.cos(self.PA.rad(h)).a > self.zK().b)

    def lo_(self, x):
        return float(self.iv.mpf(x).a)

    def enc(self, x, nd=10):
        x = self.iv.mpf(x)
        return f"[{float(x.a):+.{nd}e}, {float(x.b):+.{nd}e}]"

    def neg(self, x):
        return bool(self.iv.mpf(x).b < 0)

    def pos(self, x):
        return bool(self.iv.mpf(x).a > 0)

    def fin(self, x):
        import mpmath
        x = self.iv.mpf(x)
        return bool(mpmath.isfinite(mpmath.mpf(x.a.a)) and mpmath.isfinite(mpmath.mpf(x.b.b)))

    def Cdeg(self, Rr, shift):
        return self.D.C(self.PA.rad(Rr) - self.PA.PI * shift / 180)


# ------------------------------------------------------------------ engine arb (d5close_phid_arb, frozen)

class ARB:
    def __init__(self, d, Tmul=None):
        import d5close_phid_arb as PB
        from flint import arb, fmpq
        self.PB, self.arb, self.fmpq = PB, arb, fmpq
        self.d = d
        self.Dd = PB.D(d, Tmul=Tmul)
        self.T = self.Dd.T

    def phi(self, Rq):
        return self.Dd.Phi_pt(Rq)

    def certify(self, lo, hi, thr, max_tests=ARB_MAX_TESTS):
        arb = self.arb
        thr_hi = arb(self.PB.q(thr)) if isinstance(thr, (Fraction, int)) else arb(thr).upper()
        r = self.PB.certify(self.Dd, lo, hi, thr_hi, max_tests=max_tests)
        if not r["ok"]:
            return dict(ok=False, why=r.get("why"), at=r.get("at"), tested=r.get("tests"))
        vals = [x[3] for x in r["boxes"] if x[2] == "V"]
        left = self.Dd.Phi_pt(lo).lower()
        lb = min(vals + [left], key=lambda z: float(z.mid()))
        nS = sum(1 for x in r["boxes"] if x[2] == "S")
        return dict(ok=True, boxes=len(r["boxes"]), slope=nS, tested=r["tests"], lb=lb)

    def Rmax(self, m, g):
        PB = self.PB
        y = m * self.Dd._Cpt(g / 2)
        if not (y < 1):
            return None
        rho = PB.Cinv(self.Dd, y)
        return (PB.PI + g / 2 - rho) * 180 / PB.PI

    def ceil_q(self, x):
        up = x.upper()
        k = int((up * 10 ** PLACES).floor().unique_fmpz()) + 1
        q = Fraction(k, 10 ** PLACES)
        if not (self.arb(self.PB.q(q)) > up):
            raise RuntimeError("ceil check failed")
        return q

    def floor_q(self, x):
        lo = x.lower()
        k = int((lo * 10 ** PLACES).floor().unique_fmpz())
        q = Fraction(k, 10 ** PLACES)
        if not (self.arb(self.PB.q(q)) < lo):
            q -= Fraction(1, 10 ** PLACES)
        if not (self.arb(self.PB.q(q)) < lo):
            raise RuntimeError("floor check failed")
        return q

    def zK(self):
        tau = (self.Dd.T.log() / self.d).exp()
        return (tau - 1) / 2

    def hole_below(self, h):
        return bool(self.PB.deg_pt(h).cos() > self.zK())

    def lo_(self, x):
        return float(x.lower())

    def enc(self, x, nd=10):
        return f"[{float(x.lower()):+.{nd}e}, {float(x.upper()):+.{nd}e}]"

    def neg(self, x):
        return bool(x.upper() < 0)

    def pos(self, x):
        return bool(x.lower() > 0)

    def fin(self, x):
        return bool(x.is_finite())

    def Cdeg(self, Rr, shift):
        """C_d(R - shift deg) with arb; for an argument beyond 90 deg by 1 - C(180 - x) through the frozen engine's own
        _Ilow (the hypergeometric branch _J returns NaN at large d there, measured at d = 200, x = 134.4 deg)"""
        PB = self.PB
        x = PB.deg_pt(Rr) - PB.PI * shift / 180
        if x.mid() > PB.PI / 2:
            return 1 - self.Dd._Ilow(PB.PI - x) / self.Dd.Z
        return self.Dd._Cpt(x)


# ------------------------------------------------------------------ the per-d battery (shared by cf and arb)

def battery(eng, d, pre):
    out, fails = [], []
    P = out.append

    def gate(ok, what):
        P(f"  [{'PASS' if ok else 'FAIL'}] {what}")
        if not ok:
            fails.append(f"d={d}: {what}")
        return ok

    E = CF(d) if eng == "cf" else ARB(d)
    Tm = (lambda k: CF(d, Tmul=E.PA.ivq(k))) if eng == "cf" else (lambda k: ARB(d, Tmul=E.arb(E.fmpq(*k.as_integer_ratio()))))
    g = E.PA.gamma_enclosure() if eng == "cf" else E.PB.gamma_struct()
    held = (f"prec {IV_PREC} + 2d = {IV_PREC + 2 * d} bits, mean-value boxes, box budget {CF_MAX_BOXES}, min width 1e-9 deg" if eng == "cf" else
            f"prec {E.PB.PREC} bits, acb.integral rel_tol 2^-100 points / 2^-40 boxes, Taylor-2 boxes, test budget {ARB_MAX_TESTS}, min width 1e-7 deg")
    P(f"\n## d = {d} [{eng}].  HELD: L_min = 2; gamma = arccos(3/4); ends rounded to 1e-{PLACES} deg (hole DOWN, R_max UP); "
      f"breakpoint 90; MIN factor 0.999; {held}; float pre-pass m_f = {pre['m_f']}, R_z = {float(pre['Rz']):.8f}, "
      f"x_z = d(pi - R_z) = {pre['xz']:.6f} (choose intervals only)")

    # ---- hole
    h = Fraction(math.floor(float(pre["hole"]) * 10 ** PLACES), 10 ** PLACES)
    k = 0
    while not E.hole_below(h):
        h -= Fraction(1, 10 ** PLACES)
        k += 1
        if k > 5:
            raise RuntimeError("hole rounding failed")
    P(f"  HOLE zeta_K({d}) in {E.enc(E.zK(), 12)}; arccos zeta_K = {float(pre['hole']):.9f} deg (display); left end h_d = {fq(h)} "
      f"certified BELOW the true hole (tested: cos(h_d) lower end GREATER THAN zeta_K upper end)")
    gate(not E.hole_below(h + Fraction(1, 1000)),
         f"ORIENTATION (H): FALSE claim 'h_d + 0.001 = {fq(h + Fraction(1, 1000))} lies below the true hole' REFUSED by the same comparison")

    # ---- R_max and m*_d
    cacheR = {}

    def R(m):
        if m not in cacheR:
            Rm = E.Rmax(m, g)
            cacheR[m] = (Rm, E.ceil_q(Rm), E.floor_q(Rm))
        return cacheR[m]

    m = pre["m_f"]
    mstar, tries, why = None, [], ""
    for _ in range(6):
        Rup = R(m)[1]
        rS = E.certify(h, Rup, 0)
        Rdn1 = R(m - 1)[2]
        p1 = E.phi(Rdn1)
        tries.append((m, rS["ok"], E.enc(p1, 4)))
        if rS["ok"] and E.neg(p1):
            mstar = m
            break
        if not rS["ok"]:
            m += 1
            continue
        if E.pos(p1):
            m -= 1
            continue
        why = f"razor: Phi at R_max({m - 1}) rounded down straddles 0"
        break
    P(f"  m* search (m, (S) certified, Phi_d(R_max(m - 1) rounded DOWN)): {tries}")
    if mstar is None:
        gate(False, f"m*_d NOT DETERMINED ({why or 'tries exhausted'})")
        return out, fails, None
    ms = mstar
    RP, RP1 = R(ms), R(ms - 1)
    RR = R(d + 1) if d + 1 >= ms else None
    P(f"  R_max(m*_d = {ms}) in {E.enc(RP[0], 12)} -> (P) right end {fq(RP[1])};  R_max({ms - 1}) in {E.enc(RP1[0], 12)} -> "
      f"[{fq(RP1[2])}, {fq(RP1[1])}] (down, up)" + (f";  R_max(d + 1 = {d + 1}) in {E.enc(RR[0], 12)} -> (R) right end {fq(RR[1])}" if RR else ""))
    gate(ms == pre["m_f"], f"m*_d = {ms} equals the float pre-pass m_f = {pre['m_f']} (a disagreement is a finding, not an error)")

    # ---- point values
    pts = {"hole h_d": h, "90 deg": Fraction(90), "(P) right end": RP[1], "(a') R_max(m*-1) down": RP1[2], "(a) R_max(m*-1) up": RP1[1]}
    if RR:
        pts["(R) right end"] = RR[1]
    vals = {}
    for lab, Rq in pts.items():
        vals[lab] = E.phi(Rq)
        r3 = ruler3(d, Rq) if eng == "cf" else None
        extra = ""
        if r3 is not None:
            v = vals[lab]
            mid = (float(E.iv.mpf(v).a) + float(E.iv.mpf(v).b)) / 2
            diff = mid - float(r3)
            extra = f";  third evaluator (pc30rdh2 rim quadrature) {float(r3):+.15e}, difference {diff:+.2e}"
            gate(abs(diff) <= 1e-12 * max(1.0, abs(float(r3))), f"RULER 3rd evaluator at {lab}: |difference| <= 1e-12 relative (threshold-free display beside)")
        P(f"  Phi_{d}({fq(Rq)} = {lab}) in {E.enc(vals[lab])}{extra}")
    if eng == "cf":
        # LEMMA L (hand proof in alldh3_REPORT.md sec 2): for R in (45, 90], C_d(x) <= sin^{d-1}x / ((d-1) Z cos x) gives
        # (d-1) Z Phi_d(R) >= sin^{d-1}(R-45) [2^{(d-1)/2}/sin R - T/cos(R-45)] >= sin^{d-1}(R-45) [2^{(d-1)/2} - sqrt2 T] > 0
        # whenever 2^{(d-2)/2} > T(d).  Certify the hypothesis, and print the lemma's bound at h_d beside Phi_d(h_d) (its COST, rule 13).
        iv, PA = E.iv, E.PA
        hyp = iv.mpf(2) ** (d - 2) > E.T * E.T
        Rh = PA.rad(h)
        s1 = iv.sin(Rh - PA.PI / 4)
        bnd = s1 ** (d - 1) * (E.D.two_half / iv.sqrt(2) / iv.sin(Rh) - E.T / iv.cos(Rh - PA.PI / 4)) / ((d - 1) * E.Z)
        gate(bool(hyp), f"LEMMA L hypothesis 2^((d-2)/2) > T(d) certified (tested: 2^(d-2) GREATER THAN T^2): Phi_{d} > 0 on (45, 90] by hand")
        gate(bool(bnd.a > 0) and bool(bnd.b <= vals["hole h_d"].b),
             f"LEMMA L bound at h_d {E.enc(bnd, 6)} is positive and <= Phi_{d}(h_d) {E.enc(vals['hole h_d'], 6)}; cost {float((vals['hole h_d'] - bnd).a):.3e} "
             f"= {float(((vals['hole h_d'] - bnd) / vals['hole h_d']).a):.2%} of Phi_{d}(h_d)")
    gate(E.neg(vals["(a') R_max(m*-1) down"]), f"ORIENTATION (a'): Phi_{d}(R_max({ms - 1}) rounded DOWN) certified NEGATIVE: m*_d - 1 = {ms - 1} cannot be certified")
    gate(E.neg(vals["(a) R_max(m*-1) up"]), f"ORIENTATION (a): Phi_{d}(R_max({ms - 1}) rounded UP) certified NEGATIVE")
    rO = E.certify(RP[1], RP1[1], 0, **({"max_boxes": 4000} if eng == "cf" else {"max_tests": 400}))
    gate(not rO["ok"], f"ORIENTATION (b): FALSE claim 'Phi_{d} > 0 on [{fq(RP[1])}, {fq(RP1[1])}]' REFUSED ({rO.get('why')})")

    # ---- d = 41 reproduction ruler
    if d == 41:
        for Rs, v in PC30H1_D41.items():
            x = E.phi(Fraction(Rs))
            nd = len(v.split(".")[1])
            tol = 0.5 * 10 ** -nd
            gate(E.lo_(x) - tol <= float(v) <= (float(E.iv.mpf(x).b) if eng == "cf" else float(x.upper())) + tol,
                 f"RULER d = 41 vs pc30h1_phiwide record: Phi_41({Rs}) in {E.enc(x, 12)} vs printed {v}")
        for mm, v in PC30H1_D41_RMAX.items():
            x = R(mm)[0]
            gate(E.lo_(x) - 5e-10 <= float(v) <= (float(E.iv.mpf(x).b) if eng == "cf" else float(x.upper())) + 5e-10,
                 f"RULER d = 41: R_max({mm}) in {E.enc(x, 12)} vs pc30h1 {v}")

    # ---- the claims (S) and MIN on (P) and (R)
    summ = dict(d=d, h=h, ms=ms, RP=RP[1], RR=RR[1] if RR else None, xz=pre["xz"])
    for lab, Rr in (("P", RP[1]), ("R", RR[1] if RR else None)):
        if Rr is None:
            P(f"  ({lab}) n/a (d + 1 < m*_d)")
            continue
        rS = E.certify(h, Rr, 0)
        if rS["ok"]:
            P(f"  ({lab}) (S) CERTIFIED Phi_{d}(R) > 0 for every R in [{fq(h)}, {fq(Rr)}]: {rS['boxes']} boxes, {rS['tested']} tested; "
              f"cover's certified lower bound {E.lo_(rS['lb']):+.6e}")
            P(f"      tested inequality in words: on each box the lower end of the enclosure of Phi_{d} is GREATER THAN 0")
        else:
            P(f"  ({lab}) (S) NOT CERTIFIED: {rS['why']} at {rS['at']}")
        gate(rS["ok"], f"({lab}) sign claim on [h_d, R_max({ms if lab == 'P' else d + 1})]")
        vL, vR = E.phi(h), E.phi(Rr)
        endmin = min(E.lo_(vL), E.lo_(vR))
        where = "LEFT end (hole)" if E.lo_(vL) < E.lo_(vR) else "RIGHT end"
        thr = Fraction(endmin) * MIN_FRAC
        rM = E.certify(h, Rr, thr)
        if rM["ok"]:
            P(f"  ({lab}) MIN CERTIFIED Phi_{d}(R) >= 0.999 x {endmin:.6e} on the whole interval: the minimum sits at the {where}, "
              f"min Phi in [{float(thr):.6e}, {endmin:.6e}]; {rM['boxes']} boxes")
            mn = endmin
        else:
            P(f"  ({lab}) MIN claim REFUSED ({rM['why']} at {tuple(fq(x, 7) for x in rM['at'])}): the minimum is INTERIOR or within 0.1% of an end; "
              f"certified lower bound from (S) {E.lo_(rS['lb']) if rS['ok'] else float('nan'):+.6e}")
            where = "INTERIOR (MIN refused)"
            mn = E.lo_(rS["lb"]) if rS["ok"] else None
        summ[lab] = dict(ok=rS["ok"], min=mn, where=where, vL=E.lo_(vL), vR=E.lo_(vR))

        # orientation (cL)/(cR) on the P interval: false bounds just above each end value
        if lab == "P":
            w = Fraction(1, 100)
            rL = E.certify(h, h + w, Fraction(E.lo_(vL)) * FALSE_FRAC, **({"max_boxes": 4000} if eng == "cf" else {"max_tests": 400}))
            gate(not rL["ok"], f"ORIENTATION (cL): FALSE bound 'Phi_{d} > 1.001 Phi_{d}(h_d)' on [h_d, h_d + 0.01] REFUSED ({rL.get('why')})")
            rR = E.certify(Rr - w, Rr, Fraction(E.lo_(vR)) * FALSE_FRAC, **({"max_boxes": 4000} if eng == "cf" else {"max_tests": 400}))
            gate(not rR["ok"], f"ORIENTATION (cR): FALSE bound 'Phi_{d} > 1.001 Phi_{d}(right end)' on [right end - 0.01, right end] REFUSED ({rR.get('why')})")

        # plant
        kmul = Fraction(11, 10) if lab == "P" else Fraction(2)
        Ep = Tm(kmul)
        mvL, mvR = Ep.phi(h) - vL, Ep.phi(Rr) - vR
        # rule 11: every comparison below FAILS on a non-finite enclosure (a NaN compares False both ways)
        if eng == "cf":
            reqR = -E.T * E.PA.ivq(kmul - 1) * E.Cdeg(Rr, 45)
            okreq = E.fin(reqR) and E.fin(mvR) and bool(mvR.a <= reqR.b and reqR.a <= mvR.b)
        else:
            reqR = -E.T * E.arb(E.fmpq(*(kmul - 1).as_integer_ratio())) * E.Cdeg(Rr, 45)
            okreq = E.fin(reqR) and E.fin(mvR) and not (mvR.upper() < reqR.lower() or reqR.upper() < mvR.lower())
        # the flip needs a WITNESS: Phi under T' certified NEGATIVE at the right end, plus the certifier refusing
        flip = Ep.neg(Ep.phi(Rr)) and not Ep.certify(h, Rr, 0, **({"max_boxes": 4000} if eng == "cf" else {"max_tests": 400}))["ok"]
        P(f"  ({lab}) PLANT T' = {float(kmul)}T: moved Phi at the RIGHT end by {E.enc(mvR, 4)} (required {E.enc(reqR, 4)}) = "
          f"{E.lo_(mvR) / E.lo_(vR):+.3g} x its margin; at the LEFT end by {E.enc(mvL, 4)} = {E.lo_(mvL) / E.lo_(vL):+.3g} x its margin "
          f"({'NON-DISCRIMINATING there' if abs(E.lo_(mvL)) < 1e-3 * E.lo_(vL) else 'moves it'}); verdict {'FLIPPED' if flip else 'NOT flipped'}")
        gate(okreq and flip, f"({lab}) PLANT moved Phi at the right end by the required -{float(kmul - 1)} T C_d(R - 45) and FLIPPED the sign verdict")
        summ[lab]["plantR"] = E.lo_(mvR) / E.lo_(vR)
        summ[lab]["plantL"] = E.lo_(mvL) / E.lo_(vL)

    # ---- scaling columns (cf: certified enclosures of Z Phi; the limit is exact arithmetic on x)
    for lab, Rr in (("P", RP[1]), ("R", RR[1] if RR else None)):
        if Rr is None:
            continue
        x = d * (math.pi - float(Rr) * math.pi / 180)
        ZP = (E.Z if eng == "cf" else E.Dd.Z) * E.phi(Rr)
        z = (float(E.iv.mpf(ZP).a) + float(E.iv.mpf(ZP).b)) / 2 if eng == "cf" else float(ZP.mid())
        summ[lab].update(x=x, ZPhi=z, g=gx(x))
        P(f"  SCALING ({lab}) right end: x = d(pi - R) = {x:.6f}; Z_d Phi_d = {z:+.6f}; limit (e^x - 1)/x - 2 = {gx(x):+.6f}; difference {z - gx(x):+.6f}")
    Zf = float(E.iv.mpf(E.Z).a) if eng == "cf" else float(E.Dd.Z.mid())
    Tf = float(E.iv.mpf(E.T).a) if eng == "cf" else float(E.T.mid())
    lead_h = Tf ** -0.5 / ((d - 1) * Zf)
    summ.update(phi_h=E.lo_(vals["hole h_d"]), phi_90=E.lo_(vals["90 deg"]), lead_h=lead_h, lead_90=1 / ((d - 1) * Zf),
                Z=Zf, T=Tf, aprime=E.lo_(vals["(a') R_max(m*-1) down"]))
    P(f"  SCALING left: Phi_d(h_d) / [T^(-1/2) / ((d-1) Z_d)] = {summ['phi_h'] / lead_h:.6f};  Phi_d(90) / [1/((d-1) Z_d)] = {summ['phi_90'] * (d - 1) * Zf:.9f}")
    return out, fails, summ


def job(args):
    eng, d = args
    pre = float_pre(d)
    return battery(eng, d, pre)


def job_ivw(d):
    """phicert's w-form engine at pc30h1's settings: point values at the hole, 90, and the (P) right end, plus the (S)
    claim with its own certifier; reports where it stops resolving."""
    import phicert_phi as PA
    from mpmath import iv
    iv.prec = 113
    pre = float_pre(d)
    out, fails = [], []
    D = PA.Dim(d)
    N, K = PA.NK_for(d)
    g = PA.gamma_enclosure()
    out.append(f"\n## d = {d} [ivw].  HELD: pc30h1 settings, iv.prec 113, N = {N}, K = {K}, box budget 4000, min width 1e-7 deg; m_f = {pre['m_f']} (float)")
    h = Fraction(math.floor(float(pre["hole"]) * 10 ** 4), 10 ** 4)
    Rm, _ = PA.Rmax_enclosure(D, pre["m_f"], g)
    Rup = PA.ceil_q(Rm, 4)
    for lab, Rq in (("hole (1e-4 down)", h), ("90", Fraction(90)), ("(P) right end (1e-4 up)", Rup)):
        v = D.Phi(Rq, N, K)
        out.append(f"  Phi_{d}({fq(Rq, 4)} = {lab}) in {PA.sci(v, 9)}  width {float(v.b - v.a):.2e}")
    r = PA.certify(D, h, Rup, N, K, target=0)
    out.append(f"  (S) on [{fq(h, 4)}, {fq(Rup, 4)}]: {'CERTIFIED, lower bound %+.6e' % float(r['min_value_lower']) if r['ok'] else 'NOT CERTIFIED: ' + r['reason']}, {r['tested']} tested")
    return out, fails, (d, r["ok"])


def main():
    eng = sys.argv[1]
    print(f"# alldh3_phicf.py  mode {eng}  CONTENT-HASH {content_hash()}  (sha256[:16] of this file + "
          + " + ".join(f"{n} ({sha16(n)})" for n in IMPORTS) + ", all imported READ-ONLY)", flush=True)
    print("# Object: polkproof's Phi_d (sec 2.3), closed form in the docstring. Claims per d: hole h_d; (P) m*_d one-sided and Phi_d > 0 on "
          "[h_d, R_max(m*_d)]; (R) Phi_d > 0 on [h_d, R_max(d + 1)]; MIN location on each; orientation (H) (a) (a') (b) (cL) (cR); plants T' = 1.1T (P), 2T (R).", flush=True)
    print("# Every bracket is a rigorous enclosure from the named engine except the float pre-pass and the third-evaluator column; decimals are display only.", flush=True)
    import multiprocessing as mp_
    if eng == "ivw":
        procs = int(sys.argv[2])
        ds = [int(x) for x in sys.argv[3:]]
        with mp_.get_context("fork").Pool(procs) as pool:
            for lines, fails, s in pool.imap(job_ivw, ds):
                for ln in lines:
                    print(ln, flush=True)
        print("\n# GATE FAILURES: 0 (ivw mode is a measurement, it has no gates)", flush=True)
        print("# END", flush=True)
        return
    lo_d, hi_d, procs = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    ds = list(range(lo_d, hi_d + 1)) + [int(x) for x in sys.argv[5:]]
    FAILS, rows = [], []
    with mp_.get_context("fork").Pool(procs) as pool:
        for lines, fails, s in pool.imap(job, [(eng, d) for d in ds]):
            for ln in lines:
                print(ln, flush=True)
            FAILS.extend(fails)
            if s is not None:
                rows.append(s)
    print(f"\n## summary [{eng}]  (min = certified MIN claim value bracket's upper end when MIN certified, else the (S) cover's lower bound)", flush=True)
    print("    d   h_d          m*  (P) right end  (P)  minP          wherePmin  (R) right end  (R)  minR          whereRmin  Phi(h_d)      Phi(90)       Phi(a')       "
          "x_P      ZPhi_P     g(x_P)     x_R      ZPhi_R    g(x_R)    x_z(float)  plantP(R)  plantP(L)", flush=True)
    for s in rows:
        Pp, Rr = s.get("P", {}), s.get("R", {})
        print(f"  {s['d']:4d}  {fq(s['h'])}  {s['ms']:3d}  {fq(s['RP'])}  {'C' if Pp.get('ok') else 'F'}   {Pp.get('min', float('nan')):+.6e}  {Pp.get('where', '-')[:9]:9s}  "
              f"{fq(s['RR']) if s['RR'] else '-':>13}  {'C' if Rr.get('ok') else 'F'}   {Rr.get('min', float('nan')):+.6e}  {Rr.get('where', '-')[:9]:9s}  "
              f"{s['phi_h']:+.6e}  {s['phi_90']:+.6e}  {s['aprime']:+.6e}  {Pp.get('x', 0):.5f}  {Pp.get('ZPhi', 0):+.6f}  {Pp.get('g', 0):+.6f}  "
              f"{Rr.get('x', 0):.5f}  {Rr.get('ZPhi', 0):+.5f}  {Rr.get('g', 0):+.5f}  {s['xz']:.6f}  {Pp.get('plantR', 0):+.3g}  {Pp.get('plantL', 0):+.3g}", flush=True)
    print(f"\n# GATE FAILURES: {len(FAILS)} {FAILS if FAILS else ''}", flush=True)
    print("# END", flush=True)


if __name__ == "__main__":
    main()
