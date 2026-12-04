#!/usr/bin/env python3
"""STATUS: LIVE -- extremal1_g5cert.py, LANE EXTREMAL (agent extremal1, Fable, 2026-09-12).

A CERTIFIED two-sided enclosure of the union measure of k congruent caps whose centres form
a REGULAR SIMPLEX on S^n (pairwise inner product rho), at every cosine threshold c:

    U_k(c; n, rho) := sigma_n( U_{i=1..k} { u in S^n : <u, eta_i> >= c } ),   <eta_i, eta_j> = rho.

THE REDUCTION (exact; every step is an identity).
 (1) Voronoi symmetry.  The permutations of the eta_i extend to isometries of S^n (the Gram
     matrix is permutation-invariant; act by identity on the orthogonal complement of the
     span), they permute the nearest-point Voronoi cells V_i = {u : <u,eta_i> >= <u,eta_j> all j},
     whose pairwise boundaries lie in great hyperspheres (measure zero), so
         U_k = k * sigma_n( C_1 cap V_1 ).
 (2) Slicing along eta_1.  Write u = s eta_1 + sqrt(1-s^2) v with v a unit vector in eta_1^perp.
     On S^n the coordinate s has density phi_n(s) = (1-s^2)^{(n-2)/2} / B_n on [-1, 1] and v is
     uniform on S^{n-1} independent of s.  With eta_j = rho eta_1 + sqrt(1-rho^2) a_j (a_j unit
     in eta_1^perp, pairwise <a_i, a_j> = rho/(1+rho) =: rho'), the cell condition
     <u, eta_1> >= <u, eta_j> reads  <v, a_j> <= kappa(s) := s (1-rho) / (sqrt(1-s^2) sqrt(1-rho^2)),
     which is INCREASING in s.  Hence
         sigma_n(C_1 cap V_1) = int_c^1 phi_n(s) [ 1 - U_{k-1}(kappa(s); n-1, rho') ] ds,
     i.e. the complement of a (k-1)-cap regular-simplex union ONE DIMENSION DOWN.
 (3) Base case on S^1 (n = 1, k = 2): two arcs of half-width r = arccos(kappa) about points at
     angle theta = arccos(rho'): union = (4r - overlap(2r - theta) - overlap(2r - (2pi - theta))) / 2pi,
     each overlap = max(0, .), the whole capped at 1; kappa >= 1 gives 0 and kappa <= -1 gives 1.
For k <= n+1 the chain (k, n) -> (k-1, n-1) -> ... reaches (2, n-k+2); this file implements the
chain down to S^1, which is exactly the case k = n + 1 (five points in R^5 on S^4: (5,4) -> (4,3)
-> (3,2) -> (2,1)); larger n at fixed k would need a two-cap base on S^{n'} (not needed here).

THE CERTIFICATION.  Each level is tabulated as a MONOTONE function on a uniform grid of the
threshold in [-1, 1] as a pair of arrays (lo, hi) with lo <= U <= hi at every node; between
nodes the monotonicity (U non-increasing in its threshold) brackets it by the neighbouring
nodes.  The integral at each level is a sum over the same grid's panels [a, b] of
    width * [phi_min(a,b) * A_lo(a),  phi_max(a,b) * A_hi(b)]
with A(s) = 1 - U_{k-1}(kappa(s)) NON-DECREASING in s (so its panel infimum is at a and its
supremum at b, each bracketed through the lower table with kappa rounded outward) and
phi_n's panel extrema at the endpoints or at s = 0 (phi_n is even and unimodal).  Every
floating operation is guarded by directed rounding (nextafter) or evaluated in mpmath (the
constants pi, the base-case arccos, the DP-grid cosines).  The result is a certified
enclosure [U_lo, U_hi]; ITS WIDTH IS PRINTED (rule 13: the discretisation's cost beside the
value), and the lower end is the floor entry a consumer may use.

RULERS (rule 7, differing in KIND; run in `gates` mode and printed with scope):
  R1 two caps on S^4 (k = 2, direct formula through the chain (2,4)->(1,3)): must match
     2 sigma_cap - lens_hi(species1's certified lens) within the printed widths;
  R2 the disjoint / no-triple-overlap regimes of the tight five-simplex: for x < gamma/2
     U = 5 sigma_cap exactly, for x <= R_circ = 24.09 deg U = 5 sigma_cap - 10 lens (certified
     table values on both sides);
  R3 Monte Carlo of the tight simplex, n = 4e7, must lie inside [lo - 3se, hi + 3se] at
     every DP node -- and a 2 % plant on the MC must be caught.

Run:  python3 -u chain/extremal1_g5cert.py gates
      python3 -u chain/extremal1_g5cert.py table <d> <k> <rho> <N>     (writes extremal1_g5cert_<d>_<k>.txt)
"""
import sys, os, math
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import extremal1_lib as L
import species1_dp_v3 as S    # READ-ONLY: lens_hi, tabof, rdown/rup helpers

mp.mp.dps = 40
PI_LO = float(mp.mpf(mp.pi)) if float(mp.mpf(mp.pi)) <= mp.pi else np.nextafter(float(mp.mpf(mp.pi)), -np.inf)
PI_HI = np.nextafter(PI_LO, np.inf)
assert mp.mpf(PI_LO) <= mp.pi <= mp.mpf(PI_HI)


def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


def mp_lohi(v):
    """Float enclosure of an mpmath value."""
    f = float(v)
    lo = f if mp.mpf(f) <= v else dn(f)
    hi = f if mp.mpf(f) >= v else up(f)
    return lo, hi


# ------------------------------------------------------------ the coordinate density
def phi_consts(n):
    """B_n = int_{-1}^1 (1-s^2)^{(n-2)/2} ds = sqrt(pi) Gamma(n/2) / Gamma((n+1)/2), as an enclosure."""
    B = mp.sqrt(mp.pi) * mp.gamma(mp.mpf(n) / 2) / mp.gamma(mp.mpf(n + 1) / 2)
    return mp_lohi(B)


def phi_lohi(n, s):
    """Enclosure of (1-s^2)^{(n-2)/2} / B_n at float s (vectorised).  n >= 1."""
    Blo, Bhi = phi_consts(n)
    t_lo = dn(1.0 - up(s * s))
    t_hi = up(1.0 - dn(s * s))
    t_lo = np.maximum(t_lo, 0.0)
    t_hi = np.maximum(t_hi, 0.0)
    e = (n - 2) / 2.0
    if n == 2:
        p_lo = np.ones_like(s)
        p_hi = np.ones_like(s)
    elif n == 4:
        p_lo, p_hi = t_lo, t_hi
    elif n == 3:
        p_lo, p_hi = dn(np.sqrt(t_lo)), up(np.sqrt(t_hi))       # sqrt correctly rounded (IEEE), 1-ulp guard
    elif n == 1:
        # (1-s^2)^{-1/2}: singular at |s| = 1; handled by the base case only, never integrated here
        raise ValueError("phi_1 is not integrated numerically")
    else:
        p_lo = dn(np.power(t_lo, e) * (1 - 1e-13))
        p_hi = up(np.power(t_hi, e) * (1 + 1e-13))
    return dn(p_lo / Bhi), up(p_hi / Blo)


# ------------------------------------------------------------ the monotone table
class Table:
    """A non-increasing function of a threshold kappa on the uniform grid kappa_j = -1 + 2j/N,
    stored as enclosures lo[j] <= U(kappa_j) <= hi[j].  Outside [-1, 1]: U = 1 below, 0 above."""

    def __init__(self, N, lo, hi):
        self.N = N
        self.kap = np.linspace(-1.0, 1.0, N + 1)
        self.lo = np.asarray(lo)
        self.hi = np.asarray(hi)

    def bracket(self, k_lo, k_hi):
        """Enclosure of U(kappa) for kappa in [k_lo, k_hi] (vectorised): U is non-increasing, so
        U(kappa) <= U(k_lo) <= hi[floor node at or below k_lo] and
        U(kappa) >= U(k_hi) >= lo[ceil node at or above k_hi]."""
        N = self.N
        j_lo = np.floor((k_lo + 1.0) * N / 2.0).astype(int)      # node <= k_lo
        j_hi = np.ceil((k_hi + 1.0) * N / 2.0).astype(int)       # node >= k_hi
        # guard the float grid arithmetic by one node each way
        j_lo = np.clip(j_lo - 1, -1, N + 1)
        j_hi = np.clip(j_hi + 1, -1, N + 1)
        Uhi = np.where(j_lo < 0, 1.0, np.where(j_lo > N, 0.0, self.hi[np.clip(j_lo, 0, N)]))
        Ulo = np.where(j_hi > N, 0.0, np.where(j_hi < 0, 1.0, self.lo[np.clip(j_hi, 0, N)]))
        # thresholds fully outside [-1, 1]
        Uhi = np.where(k_lo >= 1.0, 0.0, Uhi)
        Ulo = np.where(k_hi <= -1.0, 1.0, Ulo)
        return np.minimum(Ulo, Uhi), Uhi


def base_arcs(N, rho):
    """U_2 on S^1: two arcs of half-width arccos(kappa) about points at angle theta = arccos(rho),
    tabulated on the kappa grid with mpmath (exact up to the final float rounding, then guarded)."""
    kap = np.linspace(-1.0, 1.0, N + 1)
    th = mp.acos(mp.mpf(rho))
    lo = np.empty(N + 1)
    hi = np.empty(N + 1)
    two_pi = 2 * mp.pi
    for j, kj in enumerate(kap):
        kk = mp.mpf(float(kj))
        if kk >= 1:
            v = mp.mpf(0)
        elif kk <= -1:
            v = mp.mpf(1)
        else:
            r = mp.acos(kk)
            ov1 = max(mp.mpf(0), 2 * r - th)
            ov2 = max(mp.mpf(0), 2 * r - (two_pi - th))
            v = min(mp.mpf(1), (4 * r - ov1 - ov2) / two_pi)
        a, b = mp_lohi(v)
        lo[j], hi[j] = max(a, 0.0), min(b, 1.0)
    return Table(N, lo, hi)


def lift(table_below, k, n, rho):
    """From the (k-1)-cap table on S^{n-1} (thresholds kappa) to the k-cap table on S^n:
         U_k(c) = k * int_c^1 phi_n(s) [1 - U_{k-1}(kappa(s))] ds,  kappa(s) = s (1-rho)/(sqrt(1-s^2) sqrt(1-rho^2)).
    Tabulated at the same grid nodes c_j by a top-down cumulative sum of certified panel enclosures."""
    N = table_below.N
    s = np.linspace(-1.0, 1.0, N + 1)
    a, b = s[:-1], s[1:]
    w = up(b - a)
    # kappa at the panel endpoints, enclosed (monotone increasing in s)
    one_m_rho = 1.0 - rho
    srt_lo = dn(np.sqrt(dn(1.0 - up(rho * rho))))
    srt_hi = up(np.sqrt(up(1.0 - dn(rho * rho))))

    def kappa_lohi(sv):
        t_lo = dn(1.0 - up(sv * sv)); t_hi = up(1.0 - dn(sv * sv))
        t_lo = np.maximum(t_lo, 0.0)
        q_lo = dn(np.sqrt(t_lo)); q_hi = up(np.sqrt(np.maximum(t_hi, 0.0)))
        num_lo = dn(sv * dn(one_m_rho)); num_hi = up(sv * up(one_m_rho))
        with np.errstate(divide="ignore", invalid="ignore", over="ignore"):
            # sign-aware division enclosure
            den_lo = dn(q_lo * srt_lo); den_hi = up(q_hi * srt_hi)
            k_lo = np.where(sv >= 0, np.where(den_hi > 0, dn(num_lo / den_hi), np.inf), np.where(den_lo > 0, dn(num_lo / den_lo), -np.inf))
            k_hi = np.where(sv >= 0, np.where(den_lo > 0, up(num_hi / den_lo), np.inf), np.where(den_hi > 0, up(num_hi / den_hi), -np.inf))
        k_lo = np.where(np.abs(sv) >= 1.0, np.where(sv > 0, np.inf, -np.inf), k_lo)
        k_hi = np.where(np.abs(sv) >= 1.0, np.where(sv > 0, np.inf, -np.inf), k_hi)
        return k_lo, k_hi
    ka_lo, ka_hi = kappa_lohi(a)
    kb_lo, kb_hi = kappa_lohi(b)
    # A(s) = 1 - U_{k-1}(kappa(s)) is non-decreasing in s: infimum on the panel at a, supremum at b
    Ua_lo, Ua_hi = table_below.bracket(np.clip(ka_lo, -1.5, 1.5), np.clip(ka_hi, -1.5, 1.5))
    Ub_lo, Ub_hi = table_below.bracket(np.clip(kb_lo, -1.5, 1.5), np.clip(kb_hi, -1.5, 1.5))
    A_lo = np.maximum(dn(1.0 - Ua_hi), 0.0)
    A_hi = np.minimum(up(1.0 - Ub_lo), 1.0)
    # phi_n extrema on the panel: even, unimodal with the maximum at 0
    pa_lo, pa_hi = phi_lohi(n, a)
    pb_lo, pb_hi = phi_lohi(n, b)
    p0_lo, p0_hi = phi_lohi(n, np.zeros(1))
    contains0 = (a < 0) & (b > 0)
    phi_min = np.minimum(pa_lo, pb_lo)
    phi_max = np.where(contains0, p0_hi[0], np.maximum(pa_hi, pb_hi))
    pan_lo = dn(w * dn(phi_min * A_lo))
    pan_hi = up(w * up(phi_max * A_hi))
    # cumulative from the top: int_{c_j}^1 = sum of panels j..N-1  (rounded per step)
    cum_lo = np.zeros(N + 1)
    cum_hi = np.zeros(N + 1)
    acc_lo = 0.0
    acc_hi = 0.0
    for j in range(N - 1, -1, -1):
        acc_lo = dn(acc_lo + pan_lo[j])
        acc_hi = up(acc_hi + pan_hi[j])
        cum_lo[j] = acc_lo
        cum_hi[j] = acc_hi
    lo = np.clip(dn(k * cum_lo), 0.0, 1.0)
    hi = np.clip(up(k * cum_hi), 0.0, 1.0)
    return Table(N, lo, hi)


def base_cap(N, n):
    """U_1 on S^n: a single cap {s >= c} = int_c^1 phi_n, tabulated on the c grid by closed forms
    (n = 1: acos(c)/pi;  n = 2: (1-c)/2;  n = 3: (pi/2 - c sqrt(1-c^2) - asin c)/pi;  n = 4: (2 - 3c + c^3)/4),
    each evaluated in mpmath and enclosed."""
    kap = np.linspace(-1.0, 1.0, N + 1)
    lo = np.empty(N + 1)
    hi = np.empty(N + 1)
    for j, kj in enumerate(kap):
        c = mp.mpf(float(kj))
        if c >= 1:
            v = mp.mpf(0)
        elif c <= -1:
            v = mp.mpf(1)
        elif n == 1:
            v = mp.acos(c) / mp.pi
        elif n == 2:
            v = (1 - c) / 2
        elif n == 3:
            v = (mp.pi / 2 - c * mp.sqrt(1 - c * c) - mp.asin(c)) / mp.pi
        elif n == 4:
            v = (2 - 3 * c + c ** 3) / 4
        else:
            raise ValueError("base_cap: n > 4 not implemented")
        a, b = mp_lohi(v)
        lo[j], hi[j] = max(a, 0.0), min(b, 1.0)
    return Table(N, lo, hi)


def build(d, k, rho, N):
    """The chain for k caps on S^{d-1} (k <= d) at pairwise cosine rho: (k, n) -> (k-1, n-1) -> ...
    ending at (2, 1) (two arcs) when k = d, or at (1, n') (one cap on S^{n'}) when k < d.  Returns
    the top table and the list of (k', n', rho') levels, top first."""
    n = d - 1
    assert 1 <= k <= n + 1
    levels = []
    kk, nn, rr = k, n, rho
    while kk > 1 and not (kk == 2 and nn == 1):
        levels.append((kk, nn, rr))
        rr = rr / (1.0 + rr)
        kk -= 1
        nn -= 1
    levels.append((kk, nn, rr))
    if kk == 2 and nn == 1:
        T = base_arcs(N, rr)
    else:
        T = base_cap(N, nn)
    for (kk, nn, rr) in reversed(levels[:-1]):
        T = lift(T, kk, nn, rr)
    return T, levels


def at_cos(T, x_rad):
    """Enclosure of U at threshold cos(x) for an array of angles (radians), cosines via mpmath."""
    c_lo = np.empty(len(x_rad)); c_hi = np.empty(len(x_rad))
    for i, x in enumerate(x_rad):
        a, b = mp_lohi(mp.cos(mp.mpf(float(x))))
        c_lo[i], c_hi[i] = a, b
    return T.bracket(c_lo, c_hi)


def gates(out):
    import cover5a_floor as C5
    cell = C5.Cell(5, 6, 41.4096, (1, 0, 5))
    xg = cell.xg
    xs = np.minimum(xg, math.pi / 2)
    tab = cell.tab
    N = 200000
    # R1: two caps on S^4 through the chain (2,4)->(1,3)? the chain needs k = d; use k=2 on S^1 base vs. lens on S^1?
    # Instead R1 is run on S^4 with TWO caps by a direct two-level build: U_2(c;4,rho) = 2 int phi_4 [1 - U_1(kappa;3)],
    # U_1 = a single cap on S^3 (tabulated from the cap table via mpmath).
    rho = 0.75
    kap = np.linspace(-1.0, 1.0, N + 1)
    lo1 = np.empty(N + 1); hi1 = np.empty(N + 1)
    B3 = mp.sqrt(mp.pi) * mp.gamma(mp.mpf(3) / 2) / mp.gamma(mp.mpf(2))   # int_{-1}^1 sqrt(1-s^2) = pi/2
    for j, kj in enumerate(kap):
        kk = mp.mpf(float(kj))
        # closed form: int_kappa^1 sqrt(1-t^2) dt = (pi/2 - kappa sqrt(1-kappa^2) - asin kappa) / 2
        v = ((mp.pi / 2 - kk * mp.sqrt(1 - kk * kk) - mp.asin(kk)) / 2) / B3 if -1 < kk < 1 else (mp.mpf(1) if kk <= -1 else mp.mpf(0))
        a, b = mp_lohi(v)
        lo1[j], hi1[j] = max(a - 1e-15, 0.0), min(b + 1e-15, 1.0)
    T1 = Table(N, lo1, hi1)
    T2 = lift(T1, 2, 4, rho)
    lens, exc = S.lens_hi(5, xs, math.acos(rho), n=20000)
    u2_lo, u2_hi = at_cos(T2, xs)
    worst = 0.0
    out("R1 scope: TWO caps on S^4 at 41.41 deg through lift() over a single-cap table on S^3, against 2*sigma_cap - lens_hi at every "
        "DP node x <= 90 deg (species1's certified lens, a Riemann-sum object of a different kind).  Tested: [lo, hi] must contain "
        "2 sigma_cap(x) - lens(x) up to the lens's own printed excess and the cap table's 4-ulp bracket.")
    bad = 0
    for i in range(0, len(xs), 97):
        two_lo = 2 * float(tab.sigma_lo(xs[i])) - float(lens[i])
        two_hi = 2 * float(tab.sigma_hi(xs[i])) - max(float(lens[i]) - float(exc[i]), 0.0)
        ok = (u2_lo[i] <= two_hi + 1e-12) and (u2_hi[i] >= two_lo - 1e-12)
        bad += (not ok)
        worst = max(worst, abs(0.5 * (u2_lo[i] + u2_hi[i]) - two_lo))
        if i % (97 * 4) == 0:
            out("   x=%.2f deg: chain [%.7f, %.7f] (width %.1e)   2sigma-lens [%.7f, %.7f]  %s"
                % (math.degrees(xs[i]), u2_lo[i], u2_hi[i], u2_hi[i] - u2_lo[i], two_lo, two_hi, "OK" if ok else "MISMATCH"))
    out("R1 verdict: %d mismatches of %d nodes -> %s (worst |mid - lens value| %.2e)." % (bad, len(range(0, len(xs), 97)), "PASS" if bad == 0 else "FAIL", worst))
    # R2 + R3: the tight five-simplex
    T5, levels = build(5, 5, 0.75, N)
    out("R2 scope: five caps at the tight simplex (levels %s), against the exact regimes: x < 20.70 deg -> 5 sigma_cap; "
        "20.70 < x <= 24.09 deg (no triple overlap) -> 5 sigma_cap - 10 lens." % str(levels))
    u5_lo, u5_hi = at_cos(T5, xs)
    bad = 0; cnt = 0
    for i in range(len(xs)):
        x = xs[i]
        if x > math.asin(math.sqrt(1.0 / 6.0)) + 1e-9:
            continue
        ex_lo = 5 * float(tab.sigma_lo(x)) - (10 * float(lens[i]) if x > 0.5 * math.acos(rho) else 0.0)
        ex_hi = 5 * float(tab.sigma_hi(x)) - (10 * max(float(lens[i]) - float(exc[i]), 0.0) if x > 0.5 * math.acos(rho) else 0.0)
        ok = (u5_lo[i] <= ex_hi + 1e-12) and (u5_hi[i] >= ex_lo - 1e-12)
        bad += (not ok); cnt += 1
        if cnt % 12 == 1:
            out("   x=%.2f deg: chain [%.7f, %.7f]  exact [%.7f, %.7f]  %s" % (math.degrees(x), u5_lo[i], u5_hi[i], ex_lo, ex_hi, "OK" if ok else "MISMATCH"))
    out("R2 verdict: %d mismatches of %d nodes -> %s." % (bad, cnt, "PASS" if bad == 0 else "FAIL"))
    F = L.gram_points(5, 0.75, 5)
    rng = np.random.default_rng(99)
    G, se = L.G_mc(F, xg, rng, 40000000)
    out("R3 scope: Monte Carlo of the tight simplex, n=4e7 (rng seed 99), at every DP node x <= 90 deg; tested: MC in [lo - 3se, hi + 3se].")
    sel = xs < math.pi / 2 - 1e-12
    inside = np.sum((G[sel] >= u5_lo[sel] - 3 * se[sel]) & (G[sel] <= u5_hi[sel] + 3 * se[sel]))
    plant = np.sum((1.02 * G[sel] >= u5_lo[sel] - 3 * se[sel]) & (1.02 * G[sel] <= u5_hi[sel] + 3 * se[sel]))
    out("   inside: %d of %d nodes -> %s; a 2%% PLANT on the MC would be inside at %d of %d nodes (so the check could fail: %s)."
        % (inside, sel.sum(), "PASS" if inside == sel.sum() else "FAIL", plant, sel.sum(), "yes" if plant < sel.sum() else "NO -- uninformative"))
    for xd in (25, 30, 35, 40, 45, 50, 60, 75, 89):
        i = cell.at(xd)
        out("   x=%5.2f deg: certified [%.7f, %.7f] width %.1e   MC %.7f +- %.1e   z = %+.2f"
            % (math.degrees(xg[i]), u5_lo[i], u5_hi[i], u5_hi[i] - u5_lo[i], G[i], se[i], (G[i] - 0.5 * (u5_lo[i] + u5_hi[i])) / se[i]))


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "gates"
    if what == "gates":
        path = os.path.join(HERE, "extremal1_g5cert_gates.txt")
        fh = open(path, "w")

        def out(s=""):
            fh.write(s + "\n"); fh.flush(); print(s)
        L.header(out, "extremal1_g5cert.py", "GATES for the certified regular-simplex cap-union enclosure (rulers R1-R3, each with scope).")
        gates(out)
        out("DONE -- extremal1_g5cert terminal marker.")
        fh.close()
    elif what == "table":
        d, k, rho, N = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
        import cover5a_floor as C5
        T, levels = build(d, k, rho, N)
        path = os.path.join(HERE, "extremal1_g5cert_%d_%d.txt" % (d, k))
        fh = open(path, "w")

        def out(s=""):
            fh.write(s + "\n"); fh.flush()
        L.header(out, "extremal1_g5cert.py", "CERTIFIED ENCLOSURE of the union of %d congruent caps at the regular simplex with pairwise "
                 "cosine %.9f on S^%d, tabulated at N=%d; levels %s.  Columns: x_deg  lo  hi  width.  lo is the floor entry; "
                 "every entry is a rigorous bound." % (k, rho, d - 1, N, str(levels)))
        # the DP grid of the (d, ., 41.4096) cells
        xg = S.xgrid(math.radians(41.4096) / 2.0, 1200, False)
        xs = np.minimum(xg, math.pi / 2)
        lo, hi = at_cos(T, xs)
        for i in range(len(xg)):
            out("%.10f %.12f %.12f %.3e" % (math.degrees(xg[i]), lo[i], hi[i], hi[i] - lo[i]))
        out("DONE -- extremal1_g5cert terminal marker.")
        fh.close()
        print("wrote", path)


if __name__ == "__main__":
    main()
