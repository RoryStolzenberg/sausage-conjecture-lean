#!/usr/bin/env python3
"""gradelift_phiwide.py -- certify polkproof's continuum-rim function Phi_d at
d in [6, 29] down to the THRESHOLD arity m*_d, through two existing interval
engines of different kind, imported READ-ONLY (rule 7, a deliberate duplicate):

  engine "iv"  : chain/phicert_phi.py      (mpmath iv; w-form; Taylor-model
                 quadrature; monotone decomposition in R)
  engine "arb" : chain/d5close_phid_arb.py (python-flint arb; rim form;
                 acb.integral; second-order Taylor-form boxes)

phicert and d5close certified, at d in [6, 29], only
    Phi_d(R) >= Phi_d(85.5637)  on  [85.5637, R_max(m0(d))],  m0(d) >= 194,
the (ESC-Q) floor of d6-29.h1-sliver.above-escq.  The count-free route (POL-K)_d
claims every sliver cell with m >= m*_d near claimants (m*_d = 24..39), which
needs the interval [85.5637, R_max(m*_d)].  Per d this driver certifies:

  (S) SIGN    Phi_d(R) > 0                 on [85.5637, R_max(m*_d)]
  (M) MARGIN  Phi_d(R) >= Phi_d(85.5637)   on [85.5637, R_max(m_left(d))]

with R_max(m) = 180 + gamma/2 - C_d^{-1}(m C_d(gamma/2)), gamma = arccos(3/4)
(polkproof Corollary 1), enclosed by each engine and rounded UP to 1e-4 deg
(R_max decreases in m, so every m >= m*_d lies inside (S)'s interval).
m*_d and m_left(d) are QUOTED from levyread_phi.txt (float); they only choose
the intervals.  The certificate is about the interval, whatever chose it, and
an ORIENTATION gate shows the certifier REFUSES the interval of m*_d - 1.

No new Phi_d code: every enclosure is the imported engine's own.  Budgets are
WORK (rule 5): the engines' own box-test budgets and minimum box width; no
clock is read.  Run (nice 10):
    python3 -u gradelift_phiwide.py iv 6 29 <procs>
    <python with python-flint> -u gradelift_phiwide.py arb 6 29 <procs>
"""
import hashlib
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

IMPORTS = ["phicert_phi.py", "d5close_phid_arb.py"]

R_H = Fraction("85.5637")

# levyread_phi.txt (engine c5ec46883d53ad6d), "## m_left(d)" table, columns m*_d and m_left(d).
M_STAR = {6: 39, 7: 39, 8: 37, 9: 35, 10: 34, 11: 32, 12: 31, 13: 29, 14: 28, 15: 28, 16: 27, 17: 26,
          18: 26, 19: 26, 20: 25, 21: 25, 22: 25, 23: 24, 24: 24, 25: 24, 26: 24, 27: 24, 28: 24, 29: 24}
M_LEFT = {6: 51, 7: 48, 8: 44, 9: 41, 10: 38, 11: 36, 12: 33, 13: 32, 14: 30, 15: 29, 16: 28, 17: 28,
          18: 27, 19: 26, 20: 26, 21: 25, 22: 25, 23: 25, 24: 25, 25: 24, 26: 24, 27: 24, 28: 24, 29: 24}
# levyread_phi.txt "## d in [5, 29]" table, d >= 16 rows: the interval right end R_max(m*_d) (3 decimals)
# and the FLOAT minimum of Phi_d on [R_h, R_max(m*_d)] (6 decimals) -- a RULER only.  That minimum is
# min(Phi_d(R_h), Phi_d(right end)) (levyread's argmin column: the right end at d = 16, 17, 18, 20, 23, 24,
# the left end 85.564 elsewhere), so the ruler compares it with THAT, not with the right-end value alone.
LEVY_RSTAR = {16: ("174.639", "0.011638"), 17: ("175.076", "0.002583"), 18: ("175.397", "0.014292"),
              19: ("175.678", "0.020416"), 20: ("175.981", "0.009176"), 21: ("176.200", "0.016472"),
              22: ("176.396", "0.014811"), 23: ("176.620", "0.003165"), 24: ("176.778", "0.009062"),
              25: ("176.922", "0.010815"), 26: ("177.053", "0.009752"), 27: ("177.174", "0.008800"),
              28: ("177.286", "0.007946"), 29: ("177.388", "0.007179")}


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    for name in [os.path.basename(__file__)] + IMPORTS:
        with open(os.path.join(HERE, name), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def sha16(name):
    with open(os.path.join(HERE, name), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def fq(x, nd=4):
    return f"{float(x):.{nd}f}"


# ---------------------------------------------------------------- engine iv (phicert_phi)


def job_iv(d):
    import phicert_phi as PA
    from mpmath import iv
    out, fails = [], []

    def P(s):
        out.append(s)

    def gate(ok, what):
        P(f"  [{'PASS' if ok else 'FAIL'}] {what}")
        if not ok:
            fails.append(f"d={d}: {what}")

    D = PA.Dim(d)
    N, K = PA.NK_for(d)
    g = PA.gamma_enclosure()
    ms, ml = M_STAR[d], M_LEFT[d]
    P(f"\n## d = {d} [iv].  HELD: R_h = 85.5637; gamma = arccos(3/4); quadrature N = {N}, K = {K}; iv.prec = {iv.prec}; "
      f"box budget 4000; min width 1e-7 deg; breakpoint 90; m*_d = {ms}, m_left = {ml} (levyread, float, choose the intervals only)")

    def rhi(m):
        Rm, y = PA.Rmax_enclosure(D, m, g)
        if Rm is None:
            return None, None
        return Rm, PA.ceil_q(Rm, 4)

    Rs, Rs_hi = rhi(ms)
    Rs1, Rs1_hi = rhi(ms - 1)
    Rl, Rl_hi = rhi(ml)
    P(f"  R_max(m*_d = {ms}) in {PA.dec(Rs, 9)} -> right end {fq(Rs_hi)};  R_max(m*_d - 1 = {ms - 1}) in {PA.dec(Rs1, 9)} -> {fq(Rs1_hi)};  "
      f"R_max(m_left = {ml}) in {PA.dec(Rl, 9)} -> {fq(Rl_hi)}")

    PhiH = D.Phi(R_H, N, K)
    gate(PA.within(PhiH, PA.LEVY_PHIH[d]) or PA.within(D.Phi(Fraction(85.5637), N, K), PA.LEVY_PHIH[d]),
         f"RULER Phi_{d}(85.5637) in {PA.dec(PhiH, 13)} vs levyread mp30 {PA.LEVY_PHIH[d]}")
    if d in LEVY_RSTAR:
        rs, vs = LEVY_RSTAR[d]
        a, b = Fraction(rs) - Fraction(1, 2000), Fraction(rs) + Fraction(1, 2000)
        pa, pb = float(D.Phi(a, N, K).mid), float(D.Phi(b, N, K).mid)
        ph = float(PhiH.mid)
        lo_, hi_ = min(ph, pa, pb) - 5e-7, min(ph, max(pa, pb)) + 5e-7
        v = float(vs)
        gate(lo_ <= v <= hi_,
             f"RULER levyread float interval-minimum {vs} (right end R = {rs}, rounded to 1e-3) lies in "
             f"min(Phi_{d}(85.5637), Phi_{d}([{fq(a, 4)}, {fq(b, 4)}])) +- 5e-7 = [{lo_:+.6f}, {hi_:+.6f}] "
             f"(Phi_d decreasing at the right end; the rounding of R is the window)")

    # (S) SIGN on [R_h, R_max(m*)]
    rS = PA.certify(D, R_H, Rs_hi, N, K, target=0)
    if rS["ok"]:
        P(f"  (S) CERTIFIED Phi_{d}(R) > 0 for every R in [85.5637, {fq(Rs_hi)}] deg: {len(rS['boxes'])} VALUE boxes, {rS['tested']} tested; "
          f"certified lower bound of Phi_{d} on the whole interval {float(rS['min_value_lower']):+.6e} (on [{fq(rS['argmin'][0], 5)}, {fq(rS['argmin'][1], 5)}])")
        P(f"      tested inequality in words: on each box the decomposition lower bound of Phi_{d} is GREATER THAN 0")
    else:
        P(f"  (S) NOT CERTIFIED: {rS['reason']} at [{fq(rS['fail_at'][0], 7)}, {fq(rS['fail_at'][1], 7)}] after {rS['tested']} tests")
    gate(rS["ok"], f"(S) sign claim at m*_d = {ms}")
    pS = D.Phi(Rs_hi, N, K)
    P(f"      Phi_{d}(right end {fq(Rs_hi)}) in {PA.dec(pS, 9)}")

    # ORIENTATION: the interval of m*_d - 1 reaches past the zero; the certifier must refuse it
    pS1 = D.Phi(Rs1_hi, N, K)
    gate(pS1.b < 0, f"ORIENTATION (a): Phi_{d}(R_max(m*_d - 1) rounded up = {fq(Rs1_hi)}) in {PA.dec(pS1, 9)} is certified NEGATIVE")
    rO = PA.certify(D, Rs_hi, Rs1_hi, N, K, target=0, max_boxes=400)
    gate(not rO["ok"], f"ORIENTATION (b): FALSE claim 'Phi_{d} > 0 on [{fq(Rs_hi)}, {fq(Rs1_hi)}]' REFUSED ({rO.get('reason')})")

    # PLANT: T' = 1.1 T at the sign claim's right end must move Phi by exactly -0.1 T C_d(R - 45)
    D11 = PA.Dim(d, T_override=D.T * iv.mpf("1.1"))
    moved = D11.Phi(Rs_hi, N, K) - pS
    req = -D.T * iv.mpf("0.1") * D.C(PA.rad(Rs_hi) - PA.PI / 4)
    ok = moved.a <= req.b and req.a <= moved.b
    P(f"  PLANT T' = 1.1T at R = {fq(Rs_hi)}: moved {PA.dec(moved, 9)}, required {PA.dec(req, 9)}; "
      f"in units of the sign claim's margin Phi_{d}(right end) = {float(pS.a):+.6f}: {float(moved.a) / float(pS.a):+.1f}x")
    gate(ok and (pS + moved).b < 0, f"PLANT moved Phi by the required amount and FLIPPED the sign verdict at the right end")

    # (M) MARGIN on [R_h, R_max(m_left)]
    m_used = None
    for m in (ml, ml + 1, ml + 2):
        Rm_, Rhi_ = rhi(m)
        rM = PA.certify(D, R_H, Rhi_, N, K)
        if rM["ok"]:
            m_used = m
            P(f"  (M) CERTIFIED Phi_{d}(R) >= Phi_{d}(85.5637) for every R in [85.5637, {fq(Rhi_)}] = [R_h, R_max({m}) rounded up]: "
              f"{len(rM['boxes'])} boxes ({rM['n_slope']} SLOPE, {rM['n_value']} VALUE), {rM['tested']} tested; margin Phi_{d}(85.5637) >= {float(PhiH.a):.13f}")
            P(f"      tested inequality in words: VALUE box lower bound GREATER THAN the upper end of Phi_{d}(85.5637); SLOPE box lower bound of Phi_{d}' GREATER THAN 0")
            break
        P(f"  (M) at m = {m}: NOT CERTIFIED ({rM['reason']} at [{fq(rM['fail_at'][0], 7)}, {fq(rM['fail_at'][1], 7)}]); trying m + 1")
    gate(m_used is not None, f"(M) margin claim certified at m = {m_used} (levyread's m_left = {ml})")
    summary = (d, ms, fq(Rs_hi), rS["ok"], float(rS["min_value_lower"]) if rS["ok"] else None, m_used, float(PhiH.a))
    return out, fails, summary


# ---------------------------------------------------------------- engine arb (d5close_phid_arb)


def job_arb(d):
    import d5close_phid_arb as PB
    from flint import arb, fmpq
    out, fails = [], []

    def P(s):
        out.append(s)

    def gate(ok, what):
        P(f"  [{'PASS' if ok else 'FAIL'}] {what}")
        if not ok:
            fails.append(f"d={d}: {what}")

    Dd = PB.D(d)
    g = PB.gamma_struct()
    ms, ml = M_STAR[d], M_LEFT[d]
    P(f"\n## d = {d} [arb].  HELD: R_h = 85.5637; gamma = arccos(3/4); prec {PB.PREC}; acb.integral rel_tol 2^-100 at points, 2^-40 on boxes; "
      f"box budget 3000 tests; min width 1e-7 deg; breakpoint 90; m*_d = {ms}, m_left = {ml} (levyread, float, choose the intervals only)")

    def rhi(m):
        y = m * Dd._Cpt(g / 2)
        if not (y < 1):
            return None, None
        rho = PB.Cinv(Dd, y)
        Rm = (PB.PI + g / 2 - rho) * 180 / PB.PI
        up = Rm.upper()
        k = int((up * 10 ** 4).floor().unique_fmpz()) + 1
        R = Fraction(k, 10 ** 4)
        if not (arb(PB.q(R)) > up):
            raise RuntimeError("ceiling check failed")
        return Rm, R

    Rs, Rs_hi = rhi(ms)
    Rs1, Rs1_hi = rhi(ms - 1)
    P(f"  R_max(m*_d = {ms}) in {PB.ab(Rs, 12)} -> right end {fq(Rs_hi)};  R_max(m*_d - 1 = {ms - 1}) in {PB.ab(Rs1, 12)} -> {fq(Rs1_hi)}")
    pH = Dd.Phi_pt(R_H)
    P(f"  Phi_{d}(85.5637) in {PB.ab(pH, 16)}")

    # (S) SIGN
    rS = PB.certify(Dd, R_H, Rs_hi, arb(0))
    if rS["ok"]:
        nS = sum(1 for x in rS["boxes"] if x[2] == "S")
        vmin = min((x[3] for x in rS["boxes"] if x[2] == "V"), default=None)
        P(f"  (S) CERTIFIED Phi_{d}(R) > 0 for every R in [85.5637, {fq(Rs_hi)}] deg: {len(rS['boxes'])} boxes ({nS} SLOPE, {len(rS['boxes']) - nS} VALUE), "
          f"{rS['tests']} tests; smallest VALUE lower end {vmin.str(6, radius=False) if vmin is not None else '-'}")
        P(f"      tested inequality in words: Phi_{d}(85.5637) lower end GREATER THAN 0; each VALUE box lower end GREATER THAN 0; each SLOPE box lower end of Phi_{d}' GREATER THAN 0 (chained from the left end)")
    else:
        P(f"  (S) NOT CERTIFIED: {rS['why']} at {tuple(fq(x, 7) for x in rS['at'])} after {rS['tests']} tests")
    gate(rS["ok"], f"(S) sign claim at m*_d = {ms}")
    pS = Dd.Phi_pt(Rs_hi)
    P(f"      Phi_{d}(right end {fq(Rs_hi)}) in {PB.ab(pS, 10)}")

    # ORIENTATION
    pS1 = Dd.Phi_pt(Rs1_hi)
    gate(pS1.upper() < 0, f"ORIENTATION (a): Phi_{d}(R_max(m*_d - 1) rounded up = {fq(Rs1_hi)}) in {PB.ab(pS1, 10)} is certified NEGATIVE")
    rO = PB.certify(Dd, Rs_hi, Rs1_hi, arb(0), max_tests=400)
    gate(not rO["ok"], f"ORIENTATION (b): FALSE claim 'Phi_{d} > 0 on [{fq(Rs_hi)}, {fq(Rs1_hi)}]' REFUSED ({rO.get('why')})")

    # PLANT
    D11 = PB.D(d, Tmul=arb(fmpq(11, 10)))
    moved = D11.Phi_pt(Rs_hi) - pS
    req = -Dd.T * arb(fmpq(1, 10)) * Dd._Cpt(PB.deg_pt(Rs_hi) - PB.PI / 4)
    ok = not (moved.upper() < req.lower() or req.upper() < moved.lower())
    P(f"  PLANT T' = 1.1T at R = {fq(Rs_hi)}: moved {PB.ab(moved, 10)}, required {PB.ab(req, 10)}")
    gate(ok and (pS + moved).upper() < 0, f"PLANT moved Phi by the required amount and FLIPPED the sign verdict at the right end")

    # (M) MARGIN
    m_used = None
    for m in (ml, ml + 1, ml + 2):
        Rm_, Rhi_ = rhi(m)
        rM = PB.certify(Dd, R_H, Rhi_, pH.upper(), left_is_base=True)
        if rM["ok"]:
            m_used = m
            nS = sum(1 for x in rM["boxes"] if x[2] == "S")
            P(f"  (M) CERTIFIED Phi_{d}(R) >= Phi_{d}(85.5637) for every R in [85.5637, {fq(Rhi_)}] = [R_h, R_max({m}) rounded up]: "
              f"{len(rM['boxes'])} boxes ({nS} SLOPE, {len(rM['boxes']) - nS} VALUE), {rM['tests']} tests")
            break
        P(f"  (M) at m = {m}: NOT CERTIFIED ({rM['why']}); trying m + 1")
    gate(m_used is not None, f"(M) margin claim certified at m = {m_used} (levyread's m_left = {ml})")
    summary = (d, ms, fq(Rs_hi), rS["ok"], None, m_used, None)
    return out, fails, summary


def main():
    eng = sys.argv[1]
    lo_d, hi_d = int(sys.argv[2]), int(sys.argv[3])
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    job = {"iv": job_iv, "arb": job_arb}[eng]
    print(f"# gradelift_phiwide.py  engine {eng}  CONTENT-HASH {content_hash()}  (sha256[:16] of this file + "
          + " + ".join(f"{n} ({sha16(n)})" for n in IMPORTS) + ", both imported READ-ONLY)", flush=True)
    print("# Object: polkproof's Phi_d (sec 2.3) at d in [6, 29]. Claims per d: (S) Phi_d > 0 on [85.5637, R_max(m*_d)]; "
          "(M) Phi_d >= Phi_d(85.5637) on [85.5637, R_max(m_left(d))]. R_max(m) = 180 + gamma/2 - C_d^-1(m C_d(gamma/2)), rounded UP to 1e-4 deg.", flush=True)
    print("# Every bracket is a rigorous enclosure from the named engine; decimals are display only.", flush=True)
    import multiprocessing as mp_
    FAILS, rows = [], []
    with mp_.get_context("fork").Pool(procs) as pool:
        for lines, fails, summ in pool.imap(job, range(lo_d, hi_d + 1)):
            for ln in lines:
                print(ln, flush=True)
            FAILS.extend(fails)
            rows.append(summ)
    print(f"\n## summary [{eng}]: d, m*_d, (S) right end deg, (S) certified, (S) certified lower bound on the interval (iv only), (M) certified at m", flush=True)
    for d, ms, rr, ok, lb, mu, _ in rows:
        print(f"  {d:3d} {ms:4d} {rr:>10}  {'CERTIFIED' if ok else 'FAIL':9}  {('%+.6e' % lb) if lb is not None else '-':>14}  {mu}", flush=True)
    print(f"\n# GATE FAILURES: {len(FAILS)} {FAILS if FAILS else ''}", flush=True)
    print("# END", flush=True)


if __name__ == "__main__":
    main()
