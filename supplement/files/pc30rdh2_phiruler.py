#!/usr/bin/env python3
"""pc30rdh2_phiruler.py -- a THIRD evaluator of polkproof's Phi_d at d in [30, 41], FLOAT (mpmath), a threshold-free
RULER for the two interval records chain/pc30h1_phiwide_iv.txt and chain/pc30h1_phiwide_arb.txt. NOT a certificate.

Written from polkproof_POLK.md sec 2.0-2.4 only; imports NO campaign module (so it shares no code with phicert_phi.py,
d5close_phid_arb.py or levyread_phi.py):
  C_d(r)   = sigma(Cap(r)) on S^{d-1} = I_{sin^2 r}((d-1)/2, 1/2) / 2 for r <= 90 deg, 1 - C_d(180 - r) beyond
             (mpmath betainc, regularized -- closed form, no quadrature);
  Phi_d(R) by TWO formulas: the RIM integral (1/Z) int_0^{R-45} chi(R - a) sin^{d-2} a da (breakpoint at a = R - 90)
             and Lemma A's BY-PARTS form (2^{d/2} - T) C_d(R - 45) - int_{45}^{90} d csc^d t cot t C_d(R - t) dt;
             mpmath tanh-sinh quadrature; their difference is printed as this evaluator's own error proxy;
  R_max(m) = 180 + gamma/2 - C_d^{-1}(m C_d(gamma/2)), gamma = arccos(3/4), C_d^{-1} by bisection (200 steps);
  R_z(d)   = the zero of Phi_d in [170, 179.99] deg, by bisection; m*_d = least m with R_max(m) < R_z.
Per d it compares with every Phi_d value line of both records (85.5637, the (S) right end, the true hole, 90 deg,
the (a) and (a') points, the plant's move) and with both records' R_max digits.  A comparison PASSES when this
evaluator's value lies within the record's printed digits (half a unit in the last printed place) plus this evaluator's
rim-vs-parts difference.  ORIENTATION GATE (rule 19): each run feeds the comparison a record value shifted by
10 units in its last printed place and ABORTS unless the comparison FAILS on it.
Budgets are WORK (grid points, bisection steps); no clock is read.  Run:  python3 -u pc30rdh2_phiruler.py 30 41 <procs>
"""
import hashlib
import os
import re
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
DPS = 50
GRID = 401          # dense grid points on the (S) interval, per d (diagnostic minimum)
R_H = "85.5637"


def content_hash():
    h = hashlib.sha256()
    with open(os.path.abspath(__file__), "rb") as f:
        h.update(f.read())
    return h.hexdigest()[:16]


def sha16(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


class Dim:
    def __init__(self, d, Tmul=1):
        self.d = d
        self.T = 2 * mp.gamma(mp.mpf(d) / 2 + 1) / (mp.sqrt(mp.pi) * mp.gamma(mp.mpf(d + 1) / 2)) * Tmul
        self.Z = mp.sqrt(mp.pi) * mp.gamma(mp.mpf(d - 1) / 2) / mp.gamma(mp.mpf(d) / 2)
        self.A = mp.mpf(2) ** (mp.mpf(d) / 2) - self.T

    def C(self, r):
        if r <= 0:
            return mp.mpf(0)
        if r >= mp.pi:
            return mp.mpf(1)
        if r <= mp.pi / 2:
            return mp.betainc(mp.mpf(self.d - 1) / 2, mp.mpf(1) / 2, 0, mp.sin(r) ** 2, regularized=True) / 2
        return 1 - self.C(mp.pi - r)

    def Cinv(self, y):
        a, b = mp.mpf(0), +mp.pi
        for _ in range(200):
            m = (a + b) / 2
            if self.C(m) < y:
                a = m
            else:
                b = m
        return (a + b) / 2

    def chi(self, beta):
        if beta <= mp.pi / 4:
            return mp.mpf(0)
        c = 1 / mp.sin(beta) if beta < mp.pi / 2 else mp.mpf(1)
        return c ** self.d - self.T

    def phi_rim(self, Rdeg):
        R = mp.radians(Rdeg)
        top = R - mp.pi / 4
        if top <= 0:
            return mp.mpf(0)
        f = lambda a: self.chi(R - a) * mp.sin(a) ** (self.d - 2)
        pts = [mp.mpf(0)] + ([R - mp.pi / 2] if 0 < R - mp.pi / 2 < top else []) + [top]
        return mp.quad(f, pts) / self.Z

    def phi_parts(self, Rdeg):
        R = mp.radians(Rdeg)
        w = lambda t: self.d * mp.csc(t) ** self.d * mp.cot(t) * self.C(R - t)
        hi = min(mp.pi / 2, R)
        pts = [mp.pi / 4] + ([R] if mp.pi / 4 < R < mp.pi / 2 else []) + [mp.pi / 2]
        integ = mp.quad(w, [p for p in pts if p <= hi]) if hi > mp.pi / 4 else mp.mpf(0)
        return self.A * self.C(R - mp.pi / 4) - integ

    def Rmax(self, m):
        g = mp.acos(mp.mpf(3) / 4)
        y = m * self.C(g / 2)
        if y >= 1:
            return None
        return mp.degrees(mp.pi + g / 2 - self.Cinv(y))

    def Rz(self):
        a, b = mp.mpf(170), mp.mpf("179.99")
        if not (self.phi_parts(a) > 0 > self.phi_parts(b)):
            raise RuntimeError("Phi_d zero not bracketed in [170, 179.99]")
        for _ in range(80):
            m = (a + b) / 2
            if self.phi_parts(m) > 0:
                a = m
            else:
                b = m
        return (a + b) / 2


NUM = r"[+-]?\d+\.\d+(?:e[+-]?\d+)?"


def parse(path):
    """Per d: list of (key, R_string or None, lo_string, hi_string) for every Phi value line, plus R_max lines."""
    out, d = {}, None
    with open(path) as f:
        for ln in f:
            m = re.match(r"## d = (\d+) \[", ln)
            if m:
                d = int(m.group(1))
                out[d] = []
                continue
            if d is None:
                continue
            m = re.search(r"R_max\(m\*_d = (\d+)\) in \[(" + NUM + r"), (" + NUM + r")\] -> right end (" + NUM + r");\s+R_max\(m\*_d - 1 = (\d+)\) in \[(" + NUM + r"), (" + NUM + r")\] -> (" + NUM + r")", ln)
            if m:
                out[d].append(("Rmax_mstar", m.group(1), m.group(2), m.group(3)))
                out[d].append(("right_end", m.group(4), None, None))
                out[d].append(("Rmax_mstar_minus1", m.group(5), m.group(6), m.group(7)))
                out[d].append(("a_point", m.group(8), None, None))
                continue
            m = re.search(r"Phi_\d+\((" + NUM + r")\) in \[(" + NUM + r"), (" + NUM + r")\]", ln)
            if m and "RULER" in ln or (m and ln.strip().startswith("Phi_")):
                out[d].append(("phi@Rh", m.group(1), m.group(2), m.group(3)))
                continue
            m = re.search(r"Phi_\d+\(right end (" + NUM + r")\) in \[(" + NUM + r"), (" + NUM + r")\]", ln)
            if m:
                out[d].append(("phi@right", m.group(1), m.group(2), m.group(3)))
                continue
            m = re.search(r"ORIENTATION \(a\): Phi_\d+\(R_max\(m\*_d - 1\) rounded up = (" + NUM + r")\) in \[(" + NUM + r"), (" + NUM + r")\]", ln)
            if m:
                out[d].append(("phi@a", m.group(1), m.group(2), m.group(3)))
                continue
            m = re.search(r"ORIENTATION \(a'\): Phi_\d+\(R_max\(m\*_d - 1\) rounded DOWN = (" + NUM + r"), .*?\) in \[(" + NUM + r"), (" + NUM + r")\]", ln)
            if m:
                out[d].append(("phi@a'", m.group(1), m.group(2), m.group(3)))
                continue
            m = re.search(r"LEFT END Phi_\d+\((" + NUM + r") = (true hole|90 deg).*?\) in \[(" + NUM + r"), (" + NUM + r")\]", ln)
            if m:
                out[d].append(("phi@hole" if m.group(2) == "true hole" else "phi@90", m.group(1), m.group(3), m.group(4)))
                continue
            m = re.search(r"PLANT T' = 1.1T at R = (" + NUM + r"): moved \[(" + NUM + r"), (" + NUM + r")\]", ln)
            if m:
                out[d].append(("plant_move", m.group(1), m.group(2), m.group(3)))
                continue
            m = re.search(r"\(S\) CERTIFIED Phi_\d+\(R\) > 0 for every R in \[(" + NUM + r"), (" + NUM + r")\]", ln)
            if m:
                out[d].append(("S_interval", m.group(1), m.group(2), None))
    return out


def ulp_half(s):
    """half a unit in the last printed decimal place of s."""
    frac = s.split(".")[1].split("e")[0]
    return mp.mpf(10) ** (-len(frac)) / 2


def agrees(mine, err, lo, hi):
    tol = max(ulp_half(lo), ulp_half(hi)) + err
    return mp.mpf(lo) - tol <= mine <= mp.mpf(hi) + tol, tol


def job(d):
    mp.mp.dps = DPS
    lines, fails = [], []

    def P(s):
        lines.append(s)

    D = Dim(d)
    D11 = Dim(d, Tmul=mp.mpf("1.1"))
    recs = {"iv": parse(os.path.join(HERE, "pc30h1_phiwide_iv.txt")).get(d, []),
            "arb": parse(os.path.join(HERE, "pc30h1_phiwide_arb.txt")).get(d, [])}
    P(f"\n## d = {d}.  HELD: dps = {DPS}; gamma = arccos(3/4); R_h = {R_H}; grid {GRID} points; bisection 200 (C^-1) / 80 (R_z) steps; "
      f"T(d) = {mp.nstr(D.T, 15)}")
    Rz = D.Rz()
    ms = None
    for m in range(3, 200):
        r = D.Rmax(m)
        if r is not None and r < Rz:
            ms = m
            break
    R1, R0 = D.Rmax(ms), D.Rmax(ms - 1)
    P(f"  R_z(d) = {mp.nstr(Rz, 12)};  m*_d (least m with R_max(m) < R_z) = {ms};  R_max({ms}) = {mp.nstr(R1, 13)} "
      f"(R_z - R_max = {mp.nstr(Rz - R1, 4)} deg);  R_max({ms - 1}) = {mp.nstr(R0, 13)} (R_max - R_z = {mp.nstr(R0 - Rz, 4)} deg)")
    for eng in ("iv", "arb"):
        rec = recs[eng]
        if not rec:
            P(f"  [FAIL] {eng}: no d = {d} block parsed")
            fails.append(f"d={d} {eng} absent")
            continue
        recd = {}
        for k, a, lo, hi in rec:
            recd.setdefault(k, (a, lo, hi))
        ms_rec = int(recd["Rmax_mstar"][0])
        ok_m = ms_rec == ms
        P(f"  [{'PASS' if ok_m else 'FAIL'}] {eng}: record m*_d = {ms_rec} vs this evaluator's {ms}")
        if not ok_m:
            fails.append(f"d={d} {eng} m* mismatch")
        for key, mine in (("Rmax_mstar", R1), ("Rmax_mstar_minus1", R0)):
            _, lo, hi = recd[key]
            ok, tol = agrees(mine, mp.mpf(10) ** -30, lo, hi)
            P(f"  [{'PASS' if ok else 'FAIL'}] {eng}: {key} record [{lo}, {hi}] vs mine {mp.nstr(mine, 13)} (tol {mp.nstr(tol, 2)})")
            if not ok:
                fails.append(f"d={d} {eng} {key}")
        re_ = mp.mpf(recd["right_end"][0])
        up_ok = re_ >= R1 and re_ - R1 < mp.mpf("1e-4")
        P(f"  [{'PASS' if up_ok else 'FAIL'}] {eng}: (S) right end {recd['right_end'][0]} is R_max(m*_d) ROUNDED UP to 1e-4 (excess {mp.nstr(re_ - R1, 4)} deg)")
        if not up_ok:
            fails.append(f"d={d} {eng} right end not rounded up")
        ap = mp.mpf(recd["a_point"][0])
        P(f"  {eng}: (a) point {recd['a_point'][0]} vs R_max(m*_d - 1) = {mp.nstr(R0, 10)} (excess {mp.nstr(ap - R0, 4)} deg)")
        if "S_interval" in recd:
            s_lo, s_hi = recd["S_interval"][0], recd["S_interval"][1]
            okS = s_lo == R_H and mp.mpf(s_hi) == re_
            P(f"  [{'PASS' if okS else 'FAIL'}] {eng}: (S) CERTIFIED interval [{s_lo}, {s_hi}] = [R_h, rounded-up R_max(m*_d)]")
            if not okS:
                fails.append(f"d={d} {eng} S interval")
        else:
            P(f"  [FAIL] {eng}: no (S) CERTIFIED line")
            fails.append(f"d={d} {eng} no S")
        for key in ("phi@Rh", "phi@right", "phi@hole", "phi@90", "phi@a", "phi@a'"):
            if key not in recd:
                P(f"  [FAIL] {eng}: {key} line ABSENT from record")
                fails.append(f"d={d} {eng} {key} absent")
                continue
            Rs, lo, hi = recd[key]
            pr, pp = D.phi_rim(mp.mpf(Rs)), D.phi_parts(mp.mpf(Rs))
            err = abs(pr - pp)
            ok, tol = agrees(pp, err, lo, hi)
            P(f"  [{'PASS' if ok else 'FAIL'}] {eng}: Phi_{d}({Rs}) record [{lo}, {hi}] vs mine parts {mp.nstr(pp, 14)} rim {mp.nstr(pr, 14)} "
              f"(|rim - parts| {mp.nstr(err, 2)}; diff to record mid {mp.nstr(pp - (mp.mpf(lo) + mp.mpf(hi)) / 2, 2)}; tol {mp.nstr(tol, 2)})")
            if not ok:
                fails.append(f"d={d} {eng} {key}")
        Rs, lo, hi = recd["plant_move"]
        mv = D11.phi_parts(mp.mpf(Rs)) - D.phi_parts(mp.mpf(Rs))
        ok, tol = agrees(mv, mp.mpf(10) ** -30, lo, hi)
        P(f"  [{'PASS' if ok else 'FAIL'}] {eng}: PLANT T' = 1.1T at {Rs}: record move [{lo}, {hi}] vs my move {mp.nstr(mv, 12)}")
        if not ok:
            fails.append(f"d={d} {eng} plant")
    # ORIENTATION GATE: a record value shifted by 10 last-place units must FAIL the same comparison
    Rs, lo, hi = dict((k, (a, l, h)) for k, a, l, h in recs["iv"])["phi@right"]
    pp = D.phi_parts(mp.mpf(Rs))
    shift = 20 * ulp_half(lo)
    bad_lo, bad_hi = mp.nstr(mp.mpf(lo) + shift, 12), mp.nstr(mp.mpf(hi) + shift, 12)
    okb, _ = agrees(pp, abs(D.phi_rim(mp.mpf(Rs)) - pp), lo, hi)
    okf, _ = agrees(pp, abs(D.phi_rim(mp.mpf(Rs)) - pp), str(mp.mpf(lo) + shift), str(mp.mpf(hi) + shift))
    if okf:
        raise SystemExit(f"ORIENTATION GATE: a FALSE record value (shift +{mp.nstr(shift, 2)}) was ACCEPTED at d = {d}; aborting")
    P(f"  [PASS] ORIENTATION GATE: the iv right-end value shifted by +{mp.nstr(shift, 2)} (10 last-place units) is REJECTED by the comparison "
      f"(the true one {'accepted' if okb else 'REJECTED'})")
    # diagnostic: dense grid on the (S) interval, both ends included
    a, b = mp.mpf(R_H), mp.mpf(dict((k, (x, l, h)) for k, x, l, h in recs["arb"])["right_end"][0])
    vals = []
    for i in range(GRID):
        R = a + (b - a) * i / (GRID - 1)
        vals.append((D.phi_parts(R), R))
    vmin, Rmin = min(vals)
    nneg = sum(1 for v, _ in vals if v <= 0)
    sc = sum(1 for i in range(2, GRID) if (vals[i][0] - vals[i - 1][0]) * (vals[i - 1][0] - vals[i - 2][0]) < 0) if GRID > 2 else 0
    P(f"  GRID (float, diagnostic): min Phi_{d} on [{R_H}, {mp.nstr(b, 8)}] over {GRID} points = {mp.nstr(vmin, 8)} at R = {mp.nstr(Rmin, 8)}; "
      f"non-positive points {nneg}; slope sign changes {sc}")
    P(f"  tested inequality in words: each record Phi value's printed digits CONTAIN this evaluator's value up to half a last-place unit plus |rim - parts|")
    return lines, fails, (d, ms, Rz, R1, vmin, Rmin)


def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    print(f"# pc30rdh2_phiruler.py  CONTENT-HASH {content_hash()}  (sha256[:16] of this file; imports no project module)")
    print(f"# records compared: pc30h1_phiwide_iv.txt sha256[:16] {sha16(os.path.join(HERE, 'pc30h1_phiwide_iv.txt'))}, "
          f"pc30h1_phiwide_arb.txt sha256[:16] {sha16(os.path.join(HERE, 'pc30h1_phiwide_arb.txt'))}")
    print("# FLOAT ruler (mpmath), NOT a certificate.  Object: polkproof's Phi_d (sec 2.3), R_max(m) (Corollary 1).")
    import multiprocessing as mpr
    F, rows = [], []
    with mpr.get_context("fork").Pool(procs) as pool:
        for lines, fails, row in pool.imap(job, range(lo, hi + 1)):
            for ln in lines:
                print(ln, flush=True)
            F.extend(fails)
            rows.append(row)
    print("\n## summary: d, m*_d (mine), R_z, R_max(m*_d), R_z - R_max(m*_d) [deg], grid min of Phi_d on the (S) interval, at R")
    for d, ms, Rz, R1, vmin, Rmin in rows:
        print(f"  {d:3d} {ms:4d}  {mp.nstr(Rz, 10):>13}  {mp.nstr(R1, 10):>13}  {mp.nstr(Rz - R1, 4):>10}  {mp.nstr(vmin, 6):>12}  {mp.nstr(Rmin, 8)}")
    print(f"\n# GATE FAILURES: {len(F)} {F if F else ''}")
    print("# END")


if __name__ == "__main__":
    main()
