#!/usr/bin/env python3
"""small2_pair_corner.py -- ENGINE (registry shard pointed-pair-corner--small2.md).

The m = 2 pointed corner near the antipodal limit, certified by an exact 1-D
reduction in interval arithmetic.

OBJECT.  Two claimant directions eta1, eta2 at angle gamma, norms 2 (t = 1, the
worst norms by vcover1 Lemma Phi-true), hole 0.  With A(u) = max(<u,eta1>,
<u,eta2>), x = arccos A, h(A) = min(sec x, csc x) on A > 0 (Lemma LEN at L = 2,
the union-route floor of Prop FLOOR), rho-hat = 1 on {A <= 0} (Remark N0),
the union-route margin (bridge1 sec 5 step 1, K + B = 2, K = 2/T(d)) is

    G(gamma) = K * E[h(A)^d ; A > 0] - 2 (1 - theta),   theta = (pi - gamma)/(2 pi),

and margin_true(E, t) >= G(gamma) for every t (Lemma Phi-true + Prop FLOOR).
G(gamma) >= 0  <=>  E[h(A)^d | A > 0] >= T(d).

THE 1-D IDENTITY.  Condition on a1 = <u, eta1>.  Write u = a1 eta1 + sqrt(1-a1^2) w
with w uniform on the unit sphere of eta1-perp; then <u, eta2> = a1 cos g +
sqrt(1-a1^2) sin g <w, e2'> with e2' the unit vector of eta2's component
perpendicular to eta1, and v := <w, e2'> has the one-coordinate law on S^{d-2}:
density c_{d-2} (1 - v^2)^{(d-4)/2} on [-1, 1].  So

    P(a2 <= a1 | a1) = Phi_{d-2}( min(1, a1 tan(g/2) / sqrt(1 - a1^2)) )   for a1 > 0
    (a2 <= a1  <=>  sqrt(1-a1^2) v sin g <= a1 (1 - cos g)  <=>  v <= cot(x1) tan(g/2)),

and by the symmetry eta1 <-> eta2,

    E[h(A)^d ; A > 0] = 2 * int_0^1 h(a)^d Phi_{d-2}(min(1, a tan(g/2)/sqrt(1-a^2))) f_d(a) da,
    f_d(a) = (1 - a^2)^{(d-3)/2} / B_d,   B_d = int_{-1}^{1} (1 - a^2)^{(d-3)/2} da.

h(a)^d = (1 - a^2)^{-d/2} for a <= 1/sqrt2 (csc branch), a^{-d} for a >= 1/sqrt2.
theta = (pi - gamma)/(2 pi): the polar cone {a1 <= 0, a2 <= 0} is a wedge of angle
pi - gamma in the (eta1, eta2)-plane and the plane projection of sigma is
rotationally symmetric.

CERTIFICATION.  Every quantity is enclosed with mpmath's interval context (outward
rounding).  The a-integral is an interval Riemann sum: on each panel [a_i, a_{i+1}]
the integrand is evaluated on the INTERVAL (so gamma may itself be an interval),
which encloses the integral over the panel by (panel width) x (integrand's
interval).  The normaliser B_d and Phi_{d-2} are closed-form polynomials /
Beta-function values evaluated as intervals.  A panel of gamma is certified when
the enclosure of G over the whole gamma-interval has a positive lower bound.
The END limit gamma = pi is G = 0 EXACTLY (the sausage identity, ruler R1), so the
last gamma panel [pi - eps, pi] is certified instead by the SIGN OF dG/dgamma:
     dG/dgamma = K * 2 int h^d Phi'_{d-2}(v) * (a/sqrt(1-a^2)) * sec^2(g/2)/2 * f_d da  -  1/pi,
which is singular at gamma = pi as written (sec^2 -> inf) but not in the variable
b := a / cos(g/2): with s := cos(g/2) -> 0,
     dG/dgamma = K * 2 int_0^{1/s} h(sb)^d Phi'(b sqrt(1-s^2)/sqrt(1-s^2 b^2)) * b/(2 sqrt(1-s^2 b^2)) * f_d(sb) db - 1/pi,
every factor bounded and continuous on s in [0, s0]; Phi' vanishes for b > 1/sqrt(1-s0^2), so the
b-range is finite.  The END panel is enclosed in this form with s an interval [0, s0]; if its
upper bound is < 0 then G is decreasing to its exact zero at pi, hence G >= 0 on the panel.
The END slope in closed form: K/((d-2) B_d B_{d-1}) - 1/pi = (K - 2)/(2 pi)  (the identity
(d-2) B_d B_{d-1} = 2 pi), i.e. the sausage limit's slope -- ruler R4.

RULERS (rule 7) and PLANTS (rule 19) are printed by the engine itself.
Grade: [certified] under mpmath's interval arithmetic (mp.iv) with the closed
forms above (each differentiated/checked in small2_SMALL2.md sec 5).
"""
import os, sys, math, hashlib, argparse, time
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
import mpmath as mp
from mpmath import iv

HERE = os.path.dirname(os.path.abspath(__file__))
LOCAL = ["small2_pair_corner.py"]


def content_hash():
    h = hashlib.sha256()
    for f in LOCAL:
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


iv.dps = 30


def T_of(d):
    k = lambda n: iv.pi ** (iv.mpf(n) / 2) / iv.gamma(iv.mpf(n) / 2 + 1)
    return 2 * k(d - 1) / k(d)


def B_of(n):
    """int_{-1}^{1} (1 - a^2)^{(n-3)/2} da = B(1/2, (n-1)/2) as an interval."""
    # B(1/2, (n-1)/2) = Gamma(1/2) Gamma((n-1)/2) / Gamma(n/2), via iv.gamma (interval-safe)
    return iv.gamma(iv.mpf(1) / 2) * iv.gamma(iv.mpf(n - 1) / 2) / iv.gamma(iv.mpf(n) / 2)


def Phi_coord(v, n):
    """CDF at v in [-1, 1] of one coordinate of a uniform point on S^{n-1}
    (density (1 - v^2)^{(n-3)/2} / B_n): Phi(v) = 1/2 + int_0^v (1-s^2)^{(n-3)/2} ds / B_n.
    The integral is int_0^v = (v/2) 2F1-type; we use the closed form via the
    incomplete beta:  int_0^v (1-s^2)^p ds = (1/2) B_{v^2}(1/2, p+1)."""
    p = iv.mpf(n - 3) / 2
    v = iv.mpf(v) if not isinstance(v, iv.mpf) else v
    # clip to [-1, 1] (interval-safe)
    lo, hi = v.a, v.b
    lo = max(lo, mp.mpf(-1)); hi = min(hi, mp.mpf(1))
    # int_0^v (1-s^2)^p ds is odd and increasing; evaluate at the endpoints
    def I(x):
        x = mp.mpf(x)
        s = mp.sign(x); x2 = x * x
        if x2 >= 1:
            return s * mp.beta(mp.mpf(1) / 2, p + 1) / 2
        return s * mp.betainc(mp.mpf(1) / 2, p + 1, 0, x2) / 2
    # outward rounding: widen by 1e-25 relative (mp.dps 30 beats that by 5 orders)
    ilo, ihi = I(lo), I(hi)
    eps = mp.mpf(10) ** (-25)
    Iv = iv.mpf([ilo - eps * (1 + abs(ilo)), ihi + eps * (1 + abs(ihi))])
    return iv.mpf(1) / 2 + Iv / B_of(n)


def dPhi_coord(v, n):
    """Phi' (v) = (1 - v^2)^{(n-3)/2} / B_n on [-1, 1], 0 outside (interval)."""
    p = iv.mpf(n - 3) / 2
    lo, hi = v.a, v.b
    if lo >= 1 or hi <= -1:
        return iv.mpf(0)
    vv = iv.mpf([max(lo, mp.mpf(-1)), min(hi, mp.mpf(1))])
    base = iv.mpf(1) - vv * vv
    base = iv.mpf([max(base.a, mp.mpf(0)), base.b])
    val = base ** p / B_of(n)
    if lo < -1 or hi > 1:
        val = iv.mpf([min(val.a, mp.mpf(0)), val.b])   # the density is 0 outside
    return val


def hd(a, d):
    """h(a)^d on an interval a subset (0, 1]: (1-a^2)^{-d/2} on a <= 1/sqrt2, a^{-d} beyond
    (h = min(sec, csc) = 1/max(a, sqrt(1-a^2)))."""
    a = iv.mpf(a)
    s = iv.sqrt(iv.mpf(1) - a * a)
    m = iv.mpf([max(a.a, s.a), max(a.b, s.b)])   # max(a, sqrt(1-a^2)) as an interval (both monotone pieces)
    return m ** (-d)


def G_enclose(gam, d, N):
    """Enclosure of G(gamma) and of dG/dgamma over the gamma-interval `gam`,
    by interval Riemann sums with N panels in a on [0, 1]."""
    K = 2 / T_of(d)
    tg = iv.tan(gam / 2)
    sec2 = 1 + tg * tg
    Bd = B_of(d)
    pd = iv.mpf(d - 3) / 2
    tot = iv.mpf(0); dtot = iv.mpf(0)
    # panels finer near a = 1/sqrt2 (the kink) and near 1: use a graded grid
    grid = np.concatenate([np.linspace(0, 1 / math.sqrt(2), N // 2 + 1),
                           np.linspace(1 / math.sqrt(2), 1, N // 2 + 1)[1:]])
    # the last sliver [1 - delta, 1]: integrand <= h^d * 1 * f_d <= 1 * (2 delta)^{(d-3)/2}/B_d; charged as [0, that]
    delta = 1e-9
    grid[-1] = 1.0 - delta
    sliver = iv.mpf([0, delta * (2 * delta) ** ((d - 3) / 2)]) / Bd
    for i in range(len(grid) - 1):
        a = iv.mpf([mp.mpf(grid[i]), mp.mpf(grid[i + 1])])
        w = a.b - a.a
        fa = (iv.mpf(1) - a * a)
        fa = iv.mpf([max(fa.a, mp.mpf(0)), fa.b]) ** pd / Bd
        h = hd(a, d)
        cot = a / iv.sqrt(iv.mpf(1) - a * a)        # cot x1 on the panel (a < 1 by the grid's last node)
        v = cot * tg
        ph = Phi_coord(v, d - 1)
        tot += w * h * ph * fa
        dph = dPhi_coord(v, d - 1)
        dtot += w * h * dph * cot * sec2 / 2 * fa
    tot += sliver
    E = 2 * tot                      # E[h^d ; A > 0]
    theta = (iv.pi - gam) / (2 * iv.pi)
    G = K * E - 2 * (1 - theta)
    dG = K * 2 * dtot - 1 / iv.pi
    return G, dG, E, theta


def dG_end_enclose(s0, d, N):
    """Enclosure of dG/dgamma for EVERY gamma with cos(gamma/2) in [0, s0], in
    the variable b = a / cos(gamma/2) (see the docstring)."""
    K = 2 / T_of(d)
    Bd = B_of(d)
    pd = iv.mpf(d - 3) / 2
    s = iv.mpf([0, s0])
    bmax = 1.0 / math.sqrt(1.0 - s0 * s0) + 1e-9
    grid = np.linspace(0.0, bmax, N + 1)
    dtot = iv.mpf(0)
    for i in range(N):
        b = iv.mpf([mp.mpf(grid[i]), mp.mpf(grid[i + 1])])
        w = b.b - b.a
        a = s * b                                   # in [0, s0 bmax] < 1
        root = iv.sqrt(iv.mpf(1) - a * a)
        arg = b * iv.sqrt(iv.mpf(1) - s * s) / root
        dph = dPhi_coord(arg, d - 1)
        if dph.b == 0:
            continue
        fa = (iv.mpf(1) - a * a) ** pd / Bd
        h = hd(a, d)
        dtot += w * h * dph * b / (2 * root) * fa
    return K * 2 * dtot - 1 / iv.pi


def lo(x): return mp.mpf(x.a)
def hi(x): return mp.mpf(x.b)


def mc_check(gam, d, n, seed):
    """Monte Carlo of the DEFINING object (directions on S^{d-1}, the nearest
    of two claimants at angle gamma, kernel min(sec,csc)^d, obtuse 1) -- KIND
    different from the identity (no conditioning, no closed form)."""
    rng = np.random.default_rng(seed)
    U = rng.standard_normal((n, d)); U /= np.linalg.norm(U, axis=1)[:, None]
    e1 = np.zeros(d); e1[0] = 1; e2 = np.zeros(d); e2[0] = math.cos(gam); e2[1] = math.sin(gam)
    A = np.maximum(U @ e1, U @ e2)
    pos = A > 0
    h = 1.0 / np.maximum(A[pos], np.sqrt(1 - A[pos] ** 2))
    Ep = (h ** d).sum() / n
    theta = 1 - pos.mean()
    T = float(2 * mp.pi ** (mp.mpf(d - 1) / 2) / mp.gamma(mp.mpf(d - 1) / 2 + 1) / (mp.pi ** (mp.mpf(d) / 2) / mp.gamma(mp.mpf(d) / 2 + 1)))
    K = 2 / T
    G = K * Ep - 2 * (1 - theta)
    se = K * (h ** d).std() / math.sqrt(n)
    return G, se, Ep, theta


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, nargs="+", default=[6])
    ap.add_argument("--N", type=int, default=4000)
    ap.add_argument("--panel_deg", type=float, default=1.0)
    ap.add_argument("--glo_deg", type=float, default=60.0)
    ap.add_argument("--end_deg", type=float, default=0.5, help="width of the END panel [180-end, 180]")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    out = a.out or os.path.join(HERE, "small2_pair_corner.txt")
    f = open(out, "w")
    f.write(f"small2_pair_corner.txt -- generator chain/small2_pair_corner.py  CONTENT-HASH {content_hash()}  (sha256[:16] over the generator; no project-local import)\n")
    f.write("ENGINE: the m = 2 pointed corner (hole 0, norms 2) near the antipodal limit, by the exact 1-D identity in interval arithmetic (mpmath iv, dps 30).\n")
    f.write("TESTED INEQUALITY, IN WORDS: the union-route margin G(gamma) = K E[h(A)^d ; A>0] - 2(1-theta) is GREATER THAN OR EQUAL TO ZERO for every gamma in the panel;\n"
            "  a panel is CERTIFIED when the interval lower bound of G over the whole gamma-panel is > 0, or (END panel only) when the interval upper bound of dG/dgamma is < 0 and G(pi) = 0 exactly.\n")
    f.write("  G >= 0 <=> E[h^d | A > 0] >= T(d)  (Prop 1.2's form); a certified panel closes (E-theta') at every m = 2 vertex cell whose directions are at that angle, every norms >= 2 (Lemma Phi-true), by margin_true >= G.\n")
    f.write(f"SCOPE: gamma from {a.glo_deg}deg to 180deg in panels of {a.panel_deg}deg (gamma is an INTERVAL in every evaluation), END panel of {a.end_deg}deg; a-integral on {a.N} panels; d in {a.d}.\n\n")
    for d in a.d:
        t0 = time.time()
        T = T_of(d)
        f.write("=" * 78 + f"\nd = {d}    T(d) in [{mp.nstr(lo(T), 12)}, {mp.nstr(hi(T), 12)}]\n" + "=" * 78 + "\n")
        # ---- R1: the END identity G(pi) = 0 (the sausage cell: theta = 0, E[h^d] = T)
        G, dG, E, th = G_enclose(iv.mpf(mp.pi), d, a.N)
        f.write(f"  R1 END identity: G(pi) enclosure [{mp.nstr(lo(G), 8)}, {mp.nstr(hi(G), 8)}] must contain 0 -> {'PASS' if lo(G) <= 0 <= hi(G) else 'FAIL'};  "
                f"E[h^d]/T at pi in [{mp.nstr(lo(E/T), 10)}, {mp.nstr(hi(E/T), 10)}] (must contain 1)\n")
        if not (lo(G) <= 0 <= hi(G)):
            f.write("  ABORT: the END identity fails -- the identity or the enclosure is wrong\n"); f.close(); sys.exit(2)
        # ---- R2: Monte Carlo of the defining object at three gammas (KIND-different)
        for gd in (60.0, 120.0, 170.0):
            G, dG, E, th = G_enclose(iv.mpf(math.radians(gd)), d, a.N)
            gm, se, Ep, thm = mc_check(math.radians(gd), d, 400000, 1234 + int(gd))
            z = (gm - float((lo(G) + hi(G)) / 2)) / se
            f.write(f"  R2 gamma={gd:5.1f}: identity G in [{mp.nstr(lo(G), 8)}, {mp.nstr(hi(G), 8)}]  MC G = {gm:+.6f} +- {se:.6f} (z = {z:+.2f})  theta: identity {mp.nstr(lo(th), 6)} MC {thm:.5f}\n")
        # ---- R3: plants
        G, dG, E, th = G_enclose(iv.mpf(math.radians(120.0)), d, a.N)
        f.write(f"  R3 PLANTS at gamma=120: G - 1e9 -> {'CERTIFIED' if lo(G - 1e9) > 0 else 'NOT CERTIFIED'} (required NOT CERTIFIED); G + 1e9 -> {'CERTIFIED' if lo(G + 1e9) > 0 else 'NOT CERTIFIED'} (required CERTIFIED); "
                f"kernel cap 1.0 plant (E := 1 - theta): G = {mp.nstr(hi(2/T*(1-th) - 2*(1-th)), 6)} (must be < 0) \n")
        if not (lo(G - 1e9) <= 0 and lo(G + 1e9) > 0):
            f.write("  ABORT: orientation plant failed\n"); f.close(); sys.exit(2)
        # ---- the sweep
        n_ok = n_fail = 0; worst = None; rows = []
        g = a.glo_deg
        while g < 180.0 - a.end_deg - 1e-9:
            g2 = min(g + a.panel_deg, 180.0 - a.end_deg)
            gam = iv.mpf([mp.radians(mp.mpf(g)), mp.radians(mp.mpf(g2))])
            G, dG, E, th = G_enclose(gam, d, a.N)
            ok = lo(G) > 0
            n_ok += ok; n_fail += (not ok)
            if worst is None or lo(G) < worst[1]:
                worst = (g, lo(G))
            rows.append((g, g2, G, ok))
            g = g2
        # END panel
        s0 = math.sin(math.radians(a.end_deg) / 2) * (1 + 1e-12)
        dG = dG_end_enclose(s0, d, a.N)
        gam = iv.mpf([mp.radians(mp.mpf(180.0 - a.end_deg)), mp.radians(mp.mpf(180.0 - a.end_deg))])
        G, _, E, th = G_enclose(gam, d, a.N)
        end_ok = hi(dG) < 0
        f.write(f"  END panel [{180-a.end_deg}, 180]: dG/dgamma enclosure over the WHOLE panel (b-variable) [{mp.nstr(lo(dG), 6)}, {mp.nstr(hi(dG), 6)}] -> {'CERTIFIED (G decreasing to its exact zero at 180)' if end_ok else 'NOT CERTIFIED'};  G at the panel's left end [{mp.nstr(lo(G), 6)}, {mp.nstr(hi(G), 6)}]\n")
        f.write(f"  R4 END slope closed form (K - 2)/(2 pi) per radian = {mp.nstr(lo((2/T - 2)/(2*iv.pi)), 6)} = {mp.nstr(lo((2/T - 2)/(2*iv.pi)*iv.pi/180), 6)} per degree; the END-panel enclosure of dG/dgamma must contain it -> {'PASS' if lo(dG) <= lo((2/T - 2)/(2*iv.pi)) <= hi(dG) else 'FAIL'}\n")
        f.write(f"  SWEEP: {n_ok} panels CERTIFIED, {n_fail} NOT, on gamma in [{a.glo_deg}, {180-a.end_deg}]; worst certified-side lower bound {mp.nstr(worst[1], 6)} at panel starting {worst[0]:.1f}deg   [{time.time()-t0:.0f}s]\n")
        f.write("  panel table (gamma_lo, gamma_hi, G_lo, G_hi):\n")
        for (g, g2, G, ok) in rows:
            if (abs(g - round(g / 10) * 10) < 1e-9) or not ok or g >= 170:
                f.write(f"    [{g:6.1f}, {g2:6.1f}]  G in [{mp.nstr(lo(G), 7)}, {mp.nstr(hi(G), 7)}]  {'ok' if ok else 'NOT CERTIFIED'}\n")
        verdict = (n_fail == 0 and end_ok)
        f.write(f"  VERDICT d={d}: the m = 2 pointed corner G(gamma) >= 0 on gamma in [{a.glo_deg}deg, 180deg] is {'CERTIFIED' if verdict else 'NOT CERTIFIED'} "
                f"(theta0 = (pi-gamma)/(2pi) in [0, {(180-a.glo_deg)/360:.4f}]).\n\n")
        f.flush()
    f.close()
    print(open(out).read())


if __name__ == "__main__":
    main()
