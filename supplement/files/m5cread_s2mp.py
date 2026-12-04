#!/usr/bin/env python3
r"""m5cread_s2mp.py -- LANE M5CREAD (hostile second read of r1m5b_cert.py).  A rule-7 ruler DIFFERENT IN KIND
(precision, not formula) for the float S^2 kernel r1m5b_caplib.s2_inter that the certified m = 5 engine uses
inside every triple bracket: the SAME Gauss-Bonnet algorithm in mpmath at 60 digits, evaluated at the SAME
float inputs, so that float ROUNDING and BRANCH decisions are the only difference.  Then two targeted
experiments on the grade's stated assumption (r1m5b_CERT.md sec 1.3 item 2: "a wrong branch near a degeneracy
moves the value by an amount of the order of the perturbation"):
  tangency : three equal caps, one pair within eta of external tangency (kap = tan(theta/2)/tan(y) -> 1)
  triple   : three equal caps whose circles are within eps of concurrent (a vertex on the third circle)
and the engine's own guarded wrappers (tri_kernel_bound lo/up) compared with the 60-digit value at the same
float embedding: a LOWER guard above the true value, or an UPPER guard below it, is a violated guard.

STATUS: ONE-OFF probe of lane m5cread; imports r1m5b_caplib and r1m5b_cert READ-ONLY.  Never a proof step.
Usage: python3 -u m5cread_s2mp.py {selfcheck|tangency|triple|triple2|random}
"""
import os, sys, math, hashlib
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import mpmath as mp
from r1m5b_caplib import s2_inter
import r1m5b_cert as C

mp.mp.dps = 60


def content_hash():
    h = hashlib.sha256()
    for fn in ("m5cread_s2mp.py", "r1m5b_caplib.py", "r1m5b_cert.py", "r1m5b_eng.py"):
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------------------------------ mp port
def _frame_mp(c):
    a = [mp.mpf(1), mp.mpf(0), mp.mpf(0)]
    if abs(c[0]) > mp.mpf("0.6"):
        a = [mp.mpf(0), mp.mpf(1), mp.mpf(0)]
    d = a[0] * c[0] + a[1] * c[1] + a[2] * c[2]
    e1 = [a[i] - d * c[i] for i in range(3)]
    n = mp.sqrt(e1[0] ** 2 + e1[1] ** 2 + e1[2] ** 2)
    e1 = [v / n for v in e1]
    e2 = [c[1] * e1[2] - c[2] * e1[1], c[2] * e1[0] - c[0] * e1[2], c[0] * e1[1] - c[1] * e1[0]]
    return e1, e2


def s2_inter_mp(Cf, crf, k, want_gap=False):
    """the same algorithm as r1m5b_caplib.s2_inter, in mpmath, at the float inputs taken EXACTLY.  want_gap: also return
    the BRANCH GAP, the smallest distance (in the kernel's own units) between any decided quantity and its decision
    threshold -- |kap -+ 1|, |rr - l0|, |e - l0|, |rr + lj - 2 pi|, |cv -+ 1|, r sr - 1e-15 -- i.e. how close this call came
    to taking a different branch."""
    TWO_PI = 2 * mp.pi
    gap = mp.mpf(1)
    Cm = [[(Cf[i, a] if isinstance(Cf[i, a], mp.mpf) else mp.mpf(float(Cf[i, a]))) for a in range(3)] for i in range(k)]
    cr = [mp.mpf(float(crf[i])) for i in range(k)]
    sr = [mp.sqrt(max(mp.mpf(0), 1 - cr[i] * cr[i])) for i in range(k)]
    curv = mp.mpf(0); ext2 = mp.mpf(0); narcs = 0
    for i in range(k):
        e1, e2 = _frame_mp(Cm[i])
        full = True; arcs = []; dead = False
        for j in range(k):
            if j == i:
                continue
            cij = sum(Cm[i][a] * Cm[j][a] for a in range(3))
            a_ = sum(e1[a] * Cm[j][a] for a in range(3))
            b_ = sum(e2[a] * Cm[j][a] for a in range(3))
            r = mp.sqrt(a_ * a_ + b_ * b_)
            num = cr[j] - cr[i] * cij
            gap = min(gap, abs(r * sr[i] - mp.mpf("1e-15")))
            if r * sr[i] < mp.mpf("1e-15"):
                if num <= 0:
                    continue
                dead = True; break
            kap = num / (sr[i] * r)
            gap = min(gap, abs(kap + 1), abs(kap - 1))
            if kap <= -1:
                continue
            if kap >= 1:
                dead = True; break
            bet = mp.acos(kap)
            ph = mp.atan2(b_, a_)
            sj = ph - bet
            sj = sj - TWO_PI * mp.floor(sj / TWO_PI)
            lj = 2 * bet
            if full:
                full = False
                arcs = [(sj, lj, j, j)]
                continue
            new = []
            for (s0, l0, j0, j1) in arcs:
                rr = sj - s0
                rr = rr - TWO_PI * mp.floor(rr / TWO_PI)
                gap = min(gap, abs(rr - l0), abs(rr + lj - TWO_PI), abs(rr + lj - l0), abs(rr + lj - TWO_PI - l0))
                if rr < l0:
                    e = rr + lj
                    if e < l0:
                        new.append((s0 + rr, lj, j, j))
                    else:
                        new.append((s0 + rr, l0 - rr, j, j1))
                if rr + lj > TWO_PI:
                    e = rr + lj - TWO_PI
                    if e < l0:
                        new.append((s0, e, j0, j))
                    else:
                        new.append((s0, l0, j0, j1))
            arcs = new
            if not arcs:
                dead = True; break
        if dead:
            continue
        if full:
            curv += TWO_PI * cr[i]; narcs += 1
            continue
        for (s0, l0, j0, j1) in arcs:
            if l0 <= 0:
                continue
            narcs += 1
            curv += l0 * cr[i]
            for jj in (j0, j1):
                cij = sum(Cm[i][a] * Cm[jj][a] for a in range(3))
                cv = (cij - cr[i] * cr[jj]) / (sr[i] * sr[jj])
                gap = min(gap, abs(cv - 1), abs(cv + 1))
                cv = min(mp.mpf(1), max(mp.mpf(-1), cv))
                ext2 += mp.acos(cv)
    area = mp.mpf(0) if narcs == 0 else max(mp.mpf(0), TWO_PI - curv - ext2 / 2)
    if want_gap:
        return area, float(gap)
    return area


# ------------------------------------------------------------------------------------------ helpers
def embed3(G):
    """unit rows realising a 3x3 Gram (float Cholesky, rows renormalised) -- as the engine's embed_chol."""
    X, ok = C.embed_chol(np.array(G, dtype=float))
    return X, ok


def equal_caps_config(t12, t13, t23):
    G = np.array([[1, math.cos(t12), math.cos(t13)], [math.cos(t12), 1, math.cos(t23)], [math.cos(t13), math.cos(t23), 1]])
    X, ok = embed3(G)
    return X, ok


def float_vs_mp(X, y):
    """float kernel (normalised), the engine's lo/up guards at (X, y), and the 60-digit value of the SAME
    float configuration; returns (v_float, lo, up, v_mp) all normalised by 4 pi."""
    c = math.cos(y)
    cr = np.full(3, c)
    vf = s2_inter(X, cr, 3) / (4 * math.pi)
    lo = C.tri_kernel_bound(X, y, False); up = C.tri_kernel_bound(X, y, True)
    vm = s2_inter_mp(X, cr, 3) / (4 * mp.pi)
    # the guards evaluate at caps shrunk / enlarged by EPS_C in cosine: their 60-digit counterparts
    crl = np.full(3, c + C.EPS_C); cru = np.full(3, c - C.EPS_C)
    vml = s2_inter_mp(X, crl, 3) / (4 * mp.pi) if c + C.EPS_C < 1 else mp.mpf(0)
    vmu = s2_inter_mp(X, cru, 3) / (4 * mp.pi)
    return vf, lo, up, vm, vml, vmu


def header(mode):
    print("# generator chain/m5cread_s2mp.py   CONTENT-HASH %s   mode %s   mp.dps %d" % (content_hash(), mode, mp.mp.dps))
    print("# RULER, IN WORDS: the engine's LOWER guard tri_kernel_bound(X, y, lo) must be <= the 60-digit value of the same "
          "float configuration at caps shrunk by EPS_C, and its UPPER guard >= the 60-digit value at caps enlarged by EPS_C; "
          "'VIOLATED' marks a guard on the wrong side of the truth by more than 1e-30.")
    print("# HELD: engine constants GUARD_R=%g GUARD_A=%g EPS_C=%g EPS_G=%g; equal cap radii; k = 3 caps; embedding = the engine's "
          "embed_chol of the float Gram" % (C.GUARD_R, C.GUARD_A, C.EPS_C, C.EPS_G))


def selfcheck():
    header("selfcheck")
    # generic configurations: float vs mp must agree to ~1e-15 (the mp port IS the same algorithm)
    rng = np.random.default_rng(1)
    worst = 0.0
    for n in range(300):
        t = rng.uniform(math.radians(45), math.radians(110), 3)
        X, ok = equal_caps_config(*t)
        if not ok:
            continue
        y = rng.uniform(math.radians(30), math.radians(55))
        vf, lo, up, vm, vml, vmu = float_vs_mp(X, y)
        worst = max(worst, abs(vf - float(vm)))
    print("selfcheck: 300 generic equal-cap triples, max |float - mp| = %.2e (must be ~1e-15: the port is the same algorithm)" % worst)
    # a known value: Q_3 triple on S^2 at radius y, all angles arccos 3/4: compare with r1m5b_cert's G4 anchor style
    X, ok = equal_caps_config(C.GAM, C.GAM, C.GAM)
    vf, lo, up, vm, vml, vmu = float_vs_mp(X, math.radians(55))
    print("Q_3 (gamma, gamma, gamma) at y = 55 deg: float %.15f  mp %s  lo %.15f up %.15f  (lo <= mp_lo: %s, up >= mp_up: %s)"
          % (vf, mp.nstr(vm, 17), lo, up, mp.mpf(lo) <= vml, mp.mpf(up) >= vmu))


def tangency():
    header("tangency")
    print("# EXPERIMENT: pair (1,2) at angle theta = 2y - delta (thin lens, kap -> 1); third centre at 60 deg from both; "
          "delta from 1e-3 down to 1e-16 rad.  Columns: delta, kap-1 (float), float value, mp value, |err|, lo guard, up guard, "
          "VIOLATED if lo > mp(shrunk) or up < mp(enlarged)")
    y = math.radians(50.0)
    nviol = 0
    for e in range(3, 17):
        for sgn in (+1, -1):
            delta = sgn * 10.0 ** (-e)
            t12 = 2 * y - delta
            X, ok = equal_caps_config(t12, math.radians(60), math.radians(60))
            if not ok:
                continue
            vf, lo, up, vm, vml, vmu = float_vs_mp(X, y)
            kap = math.tan(t12 / 2) / math.tan(y)
            vlo = mp.mpf(lo) > vml + mp.mpf("1e-30"); vup = mp.mpf(up) < vmu - mp.mpf("1e-30")
            flag = ("VIOLATED-LO " if vlo else "") + ("VIOLATED-UP" if vup else "")
            nviol += int(vlo) + int(vup)
            print("delta %+.0e  kap-1 %+.2e  float %.16e  mp %s  |err| %.1e  lo %.16e  up %.16e  %s"
                  % (delta, kap - 1, vf, mp.nstr(vm, 12), abs(vf - float(vm)), lo, up, flag))
    print("# tangency: %d guard violations" % nviol)


def circ_radius_mp(theta):
    """circumradius R (angular) of the equilateral spherical triangle with side theta: cos R = cot(theta) * ... ;
    from the spherical law: the three unit centres c_i at pairwise angle theta, the circumcentre n = normalised sum,
    cos R = <c_1, n> = sqrt((1 + 2 cos theta) / 3)."""
    th = mp.mpf(theta)
    return mp.acos(mp.sqrt((1 + 2 * mp.cos(th)) / 3))


def triple():
    header("triple")
    print("# EXPERIMENT: equilateral triple at side theta, radius y = R_circ(theta) + eps: the three circles are within eps of "
          "CONCURRENT at the circumcentre (a vertex of the region on the third circle); eps from 1e-6 down to 1e-17, both "
          "signs.  True area ~ eps^2 (a small triangle) for eps > 0, 0 for eps < 0.")
    nviol = 0; worst = 0.0
    for theta_deg in (70.0, 82.0, 95.0):
        theta = math.radians(theta_deg)
        R = circ_radius_mp(theta)
        X, ok = equal_caps_config(theta, theta, theta)
        for e in range(6, 18):
            for sgn in (+1, -1):
                eps = sgn * mp.mpf(10) ** (-e)
                y = float(R + eps)
                vf, lo, up, vm, vml, vmu = float_vs_mp(X, y)
                vlo = mp.mpf(lo) > vml + mp.mpf("1e-30"); vup = mp.mpf(up) < vmu - mp.mpf("1e-30")
                flag = ("VIOLATED-LO " if vlo else "") + ("VIOLATED-UP" if vup else "")
                nviol += int(vlo) + int(vup); worst = max(worst, abs(vf - float(vm)))
                print("theta %5.1f  eps %+.0e  y-R %+.1e  float %.16e  mp %s  |err| %.1e  lo %.3e up %.3e  %s"
                      % (theta_deg, float(eps), y - float(R), vf, mp.nstr(vm, 12), abs(vf - float(vm)), lo, up, flag))
    print("# triple: %d guard violations, max |float - mp| = %.2e" % (nviol, worst))


def random_near():
    """random configurations at random distances from BOTH degeneracies, to measure how the float error scales
    with the distance (the quantity the grade's assumption is about)."""
    header("random")
    rng = np.random.default_rng(7)
    print("# EXPERIMENT: 4000 equal-cap triples; each has ONE pair placed at |theta/2 - y| = 10^-u (u uniform in [2, 16]) and the "
          "other two pairs generic; the float error |float - mp| is binned by u.  Then the same with the radius placed at "
          "|y - R_circ| = 10^-u for an equilateral triple.")
    bins = {}
    for n in range(4000):
        u = rng.uniform(2, 16); y = rng.uniform(math.radians(35), math.radians(55))
        t12 = 2 * y - rng.choice([-1, 1]) * 10 ** (-u)
        t13, t23 = rng.uniform(math.radians(50), math.radians(100), 2)
        X, ok = equal_caps_config(t12, t13, t23)
        if not ok:
            continue
        vf, lo, up, vm, vml, vmu = float_vs_mp(X, y)
        err = abs(vf - float(vm)); vlo = mp.mpf(lo) > vml + mp.mpf("1e-30"); vup = mp.mpf(up) < vmu - mp.mpf("1e-30")
        b = int(u); bins.setdefault(("tan", b), []).append((err, int(vlo), int(vup)))
    for n in range(4000):
        u = rng.uniform(2, 17); theta = rng.uniform(math.radians(65), math.radians(100))
        R = circ_radius_mp(theta)
        y = float(R + rng.choice([-1, 1]) * mp.mpf(10) ** (-u))
        X, ok = equal_caps_config(theta, theta, theta)
        if not ok:
            continue
        vf, lo, up, vm, vml, vmu = float_vs_mp(X, y)
        err = abs(vf - float(vm)); vlo = mp.mpf(lo) > vml + mp.mpf("1e-30"); vup = mp.mpf(up) < vmu - mp.mpf("1e-30")
        b = int(u); bins.setdefault(("tri", b), []).append((err, int(vlo), int(vup)))
    print("kind  10^-u bin   n    max|err|    median|err|   lo-violations  up-violations")
    for key in sorted(bins):
        v = bins[key]
        errs = sorted(e for e, _, _ in v)
        print("%-4s  1e-%02d      %4d  %.2e   %.2e    %4d  %4d" % (key[0], key[1], len(v), errs[-1], errs[len(errs) // 2],
                                                                 sum(a for _, a, _ in v), sum(b for _, _, b in v)))


def triple2():
    """the same triple-point experiment with the SHIFTED evaluation placed at the degeneracy: the engine's lower
    guard evaluates at cos y + EPS_C, so choose y with cos y + EPS_C = cos(R + eps) exactly in float (and the upper
    at cos y - EPS_C = cos(R + eps))."""
    header("triple2")
    print("# EXPERIMENT: equilateral triple; the LOWER guard's own evaluation point (caps shrunk by EPS_C) is placed within eps of "
          "the concurrency (columns as in 'triple'; y is chosen so that cos y + EPS_C = cos(R + eps)); then the UPPER guard's.")
    nviol = 0; worst = 0.0
    for theta_deg in (70.0, 82.0, 95.0):
        theta = math.radians(theta_deg); R = circ_radius_mp(theta)
        X, ok = equal_caps_config(theta, theta, theta)
        for side in ("lo", "up"):
            for e in range(12, 18):
                for sgn in (+1, -1):
                    eps = sgn * mp.mpf(10) ** (-e)
                    cstar = float(mp.cos(R + eps))
                    c = cstar - C.EPS_C if side == "lo" else cstar + C.EPS_C
                    y = math.acos(c)
                    vf, lo, up, vm, vml, vmu = float_vs_mp(X, y)
                    vlo = mp.mpf(lo) > vml + mp.mpf("1e-30"); vup = mp.mpf(up) < vmu - mp.mpf("1e-30")
                    flag = ("VIOLATED-LO " if vlo else "") + ("VIOLATED-UP" if vup else "")
                    nviol += int(vlo) + int(vup)
                    ref = vml if side == "lo" else vmu
                    print("theta %5.1f  %s-side  eps %+.0e  guard %s %.6e  truth(at the guard's point) %s  %s"
                          % (theta_deg, side, float(eps), side, lo if side == "lo" else up, mp.nstr(ref, 8), flag))
    print("# triple2: %d guard violations" % nviol)


if __name__ == "__main__":
    {"selfcheck": selfcheck, "tangency": tangency, "triple": triple, "triple2": triple2, "random": random_near}[sys.argv[1]]()
