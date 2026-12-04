#!/usr/bin/env python3
"""mcleanh5_n3min.py -- helper mcleanh5 of lane mclean (registry shard
chain/registry.d/gamma3-all-triples-min-slack--mcleanh5.md).
A COPY of chain/n3corner1_n3.py (committed; NOT edited).  The ONLY changes:
  (i) LOCAL / the header line name this file;
  (ii) ruler R2's source committed_G2(d) ALSO reads chain/pc30h3_bandC_d<d>.txt,
       exactly as chain/pc30h3_n3corner1_n3.py does (no committed small2 shard
       exists at d >= 30; at d <= 28 no such file exists and R2 is unchanged);
  (iii) NEW OUTPUT ONLY: after the SWEEP verdict the engine prints the certified
       MINIMUM of the lower enclosure of  psi(g12)+psi(g13)+psi(g23) - 1  over
       (a) the in-scope triples (sum of panel upper ends >= 2pi - 4pi theta_max)
       and (b) EVERY panel triple (no scope filter: Lemma gamma3-cert part (b)),
       each with the panel triple where it sits, the full 70-panel psi table, and
       an orientation gate on the margin (a planted eta above the min must FAIL
       "sum psi_lo >= 1 + eta", one below must PASS);
  (iv) the per-d wall time moves from the results file to stderr (rule 5).
None of (i)-(iv) touches psi_enclose, verdict_lines, the rulers or the plants.
Everything below this paragraph is n3corner1's docstring, verbatim.

n3corner1_n3.py -- ENGINE (registry shard n3-pointed-corner--n3corner1.md).

THE N = 3 POINTED CORNER of the covering gap W(d), certified by a decomposition
of the union-route margin into the m = 2 corner's one-dimensional integrals.

OBJECT.  Three claimant directions eta_1, eta_2, eta_3 on S^{d-1} at pairwise
angles gamma_12, gamma_13, gamma_23, norms 2 (t = 1, the worst norms by vcover1
Lemma Phi-true), hole 0.  With x(u) = min_j angle(u, eta_j),
A(u) = max_j <u, eta_j> = cos x(u), h = min(sec x, csc x) on A > 0 (Lemma LEN at
L = 2, the union-route floor of Prop FLOOR), rho-hat = 1 on {A <= 0} (Remark N0),
the union-route margin (bridge1 sec 5 step 1, K + B = 2, K = 2/T(d)) is

    G3 = K * E[h(A)^d ; A > 0] - 2 (1 - theta3),      K = 2/T(d),

and margin_true(E, t) >= G3 for every t (Lemma Phi-true + Prop FLOOR).
G3 >= 0  <=>  E[h(A)^d | A > 0] >= T(d).

At L_min = 2 the uncapped kernel min(sec x, csc x) is <= sqrt(2) pointwise, so
this object is simultaneously the uncapped W1 floor and the sqrt(2)-CAPPED
floor a W2 base needs (farread1 sec 3.1); and it is pointwise the smallest of
the family min((L/2) sec x, csc x [, sqrt 2]) over L >= 2, so certifying it at
L = 2 certifies every L >= 2.

THETA IN CLOSED FORM.  eta_1, eta_2, eta_3 span a subspace V of dim <= 3 and the
polar cone is {u : proj_V u in P_V}, P_V the polar cone inside V; the projection
of sigma onto V is rotationally invariant, so theta3 = the normalised measure of
P_V in S(V).  For three vectors the polar cone's spherical triangle is the polar
(dual) triangle of the eta-triangle, whose angles are pi - gamma_jk, so by
Girard its area is (sum_j (pi - gamma_jk)) - pi = 2 pi - sum gamma, and

    theta3 = (2 pi - gamma_12 - gamma_13 - gamma_23) / (4 pi).

(Degenerate coplanar case included: the formula returns (pi - gamma_max)/(2 pi),
the wedge.  Maximum 1/4 at the regular 60-degree triple; theta3 = 0 exactly when
0 is in conv{eta_j}, i.e. the cell is not pointed.  Checked against Monte Carlo
by the engine, ruler R6.)

LEMMA N3-EXACT (the two-dimensional analogue of small2 sec 5's identity).
Let W(t) = sigma({x <= t}) = sigma(union_j Cap(eta_j, t)).  Then
E[h(A)^d ; A > 0] = int_{[0, pi/2)} h(t)^d dW(t), and inclusion-exclusion gives
    W = sum_j C - sum_{i<j} I(., gamma_ij) + T,
C the cap measure, I(t, gamma) the measure of a two-cap intersection, T(t) the
measure of the triple intersection.  Integrating h^d against each term:

    E3 = 3 * Ecap - sum_{i<j} J(gamma_ij) + R,                            (N3-EXACT)

    Ecap := int_{a>0} h^d dsigma       (one claimant)
    J(gamma) := E[h(min(a_i, a_j))^d ; min(a_i, a_j) > 0]                 (a pair)
    R := E[h(min_j a_j)^d ; min_j a_j > 0]                                (the triple)

because I(t, gamma) = P(max(x_i, x_j) <= t) and T(t) = P(max_j x_j <= t) are the
CDFs of the FARTHEST of the two (resp. three) claimant angles.  Hypotheses: none
beyond eta_j on the sphere -- (N3-EXACT) is an identity, not an inequality, and
holds at every configuration, pointed or not, at every d >= 2.

    Ecap = T(d)/2  EXACTLY.  Proof: int_0^1 h(a)^d f_d(a) da with
    f_d(a) = (1-a^2)^{(d-3)/2}/B(1/2,(d-1)/2) splits at a = 1/sqrt2;
    the csc branch is int_0^{1/sqrt2} (1-a^2)^{-3/2} da = [a/sqrt(1-a^2)] = 1,
    and the sec branch under a = 1/sqrt(1+t^2) becomes int_0^1 t^{d-2} dt =
    1/(d-1); so the integral is (d/(d-1))/B(1/2,(d-1)/2) = Gamma(d/2+1) /
    (sqrt(pi) Gamma((d+1)/2)) = 1/K(d) = T(d)/2.   (Ruler R1 re-checks this
    closed form against an interval quadrature -- an identity against a
    quadrature, kind-different in the sense of rule 7.)

    J(gamma) = 2 int_0^1 h(a)^d Phibar_{d-1}(a tan(gamma/2)/sqrt(1-a^2)) f_d(a) da,
    Phibar = 1 - Phi the UPPER tail of the one-coordinate law on S^{d-2}.  This is
    small2 sec 5's identity with Phi replaced by 1 - Phi: small2 integrates the
    NEAREST of the pair, this engine the FARTHEST, and E2 + J = 2 Ecap = T(d) is
    the identity relating them.  Consequently

        G2(gamma) = K E2 - 2(1 - theta2) = (pi - gamma)/pi - K J(gamma),

    in which BOTH endpoints are exact: J(pi) = 0 (Phibar(inf) = 0) gives
    G2(pi) = 0, the sausage equality, with no derivative argument; and
    J(0) = Ecap gives G2(0) = 0, the one-claimant identity.

LEMMA N3-BONF (what is certified here).  R >= 0 and h^d >= 0, so dropping R from
(N3-EXACT) is a LOWER bound:

    G3 >= sum_{i<j} G2(gamma_ij) - 2 theta3 = sum_{i<j} psi(gamma_ij) - 1,
    psi(gamma) := G2(gamma) + gamma/(2 pi) = 1 - gamma/(2 pi) - K J(gamma).

EQUALITY CASE AND COST (rule 13).  The reduction's cost is EXACTLY K R, and
K R = 0 if and only if the triple cap intersection is empty for every t < pi/2,
i.e. if and only if no u has all three <u, eta_j> > 0, i.e. if and only if
theta3 = 0 -- the FLAT boundary of the region.  So the bound is TIGHT exactly on
the boundary theta3 = 0 and lossy in the interior: rule 13's warning applies in
full, and the engine therefore prints K R beside every configuration it reports,
computed by an INDEPENDENT route (a quadrature over S^2 in the span, not the
one-dimensional integrals), never at the equality case alone.  Two analytic
values of the cost are available as rulers: K R = 0 at theta3 = 0, and
K R = K J(gamma) exactly when eta_3 = eta_1 (the triple intersection is then the
pair intersection) -- ruler R5.

THE VERDICT.  psi is enclosed on gamma-panels (gamma an INTERVAL per panel) by an
interval Riemann sum in a; the region is
    gamma_ij in [GLO, 180 deg] for each pair,   theta3 <= THETA_MAX,
i.e. sum gamma_ij >= 2 pi - 4 pi THETA_MAX.  Realizability of the spherical
triangle is NOT imposed -- dropping it ENLARGES the region, so the verdict covers
more than the geometry admits (a relaxation, stated).  A triple of panels is IN
SCOPE when the sum of its panels' UPPER endpoints reaches the threshold; every
in-scope triple must have psi_lo + psi_lo + psi_lo >= 1.

RULERS (rule 7) and PLANTS (rule 19) are printed by the engine itself and it
ABORTS if any plant fails to fire.  Grade: [certified] under mpmath interval
arithmetic for the psi table and the verdict; the cost column and the Monte
Carlo columns are [float] diagnostics and are labelled as such.
"""
import os, sys, math, hashlib, argparse, time, io, contextlib

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import numpy as np
import mpmath as mp
from mpmath import iv

HERE = os.path.dirname(os.path.abspath(__file__))
LOCAL = ["mcleanh5_n3min.py"]          # no project-local import


def content_hash():
    h = hashlib.sha256()
    for f in LOCAL:
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


iv.dps = 30
mp.mp.dps = 40

GLO_DEG = 41.4096          # the W1 structural separation floor
BIG = mp.mpf(10) ** 30     # stands for tan(gamma/2) at gamma = pi in an interval


# ---------------------------------------------------------------- closed forms
def lo(x):
    return mp.mpf(x.a)


def hi(x):
    return mp.mpf(x.b)


def T_of(d):
    k = lambda n: iv.pi ** (iv.mpf(n) / 2) / iv.gamma(iv.mpf(n) / 2 + 1)
    return 2 * k(d - 1) / k(d)


def B_of(n):
    """int_{-1}^{1} (1-a^2)^{(n-3)/2} da = B(1/2, (n-1)/2), as an interval."""
    return iv.gamma(iv.mpf(1) / 2) * iv.gamma(iv.mpf(n - 1) / 2) / iv.gamma(iv.mpf(n) / 2)


def _Phibar_scalar(x, p):
    """1 - CDF at x of the density prop (1-v^2)^p on [-1,1], as an mp float."""
    x = mp.mpf(x)
    if x >= 1:
        return mp.mpf(0)
    if x <= -1:
        return mp.mpf(1)
    # 1/2 - int_0^x (1-s^2)^p ds / B,  int_0^x = sign(x) * betainc(1/2, p+1, 0, x^2)/2
    s = mp.sign(x)
    I = s * mp.betainc(mp.mpf(1) / 2, p + 1, 0, x * x) / 2
    B = mp.beta(mp.mpf(1) / 2, p + 1)
    return mp.mpf(1) / 2 - I / B


def Phibar(vlo, vhi, n):
    """Enclosure of Phibar_{n}(v) for v in [vlo, vhi]: the upper tail of one
    coordinate of a uniform point on S^{n-1} (density prop (1-v^2)^{(n-3)/2}).
    Phibar is NON-INCREASING, so the enclosure is [Phibar(vhi), Phibar(vlo)]."""
    p = mp.mpf(n - 3) / 2
    eps = mp.mpf(10) ** (-25)
    lo = _Phibar_scalar(vhi, p)
    hi = _Phibar_scalar(vlo, p)
    lo = max(mp.mpf(0), lo - eps)
    hi = min(mp.mpf(1), hi + eps)
    return iv.mpf([lo, hi])


def hd(a, d):
    """h(a)^d = 1/max(a, sqrt(1-a^2))^d on an interval a subset [0, 1]."""
    a = iv.mpf(a)
    s = iv.sqrt(iv.mpf(1) - a * a)
    m = iv.mpf([max(a.a, s.a), max(a.b, s.b)])
    return m ** (-d)


def Ecap_quad(d, N):
    """Interval enclosure of Ecap = int_0^1 h(a)^d f_d(a) da (ruler R1 checks it
    against the closed form T(d)/2)."""
    Bd = B_of(d)
    pd = iv.mpf(d - 3) / 2
    grid = np.concatenate([np.linspace(0, 1 / math.sqrt(2), N // 2 + 1),
                           np.linspace(1 / math.sqrt(2), 1, N // 2 + 1)[1:]])
    delta = 1e-9
    grid[-1] = 1.0 - delta
    tot = iv.mpf(0)
    for i in range(len(grid) - 1):
        a = iv.mpf([mp.mpf(grid[i]), mp.mpf(grid[i + 1])])
        w = a.b - a.a
        fa = iv.mpf(1) - a * a
        fa = iv.mpf([max(fa.a, mp.mpf(0)), fa.b]) ** pd / Bd
        tot += w * hd(a, d) * fa
    tot += iv.mpf([0, delta * (1 - delta) ** (-d) * (2 * delta) ** ((d - 3) / 2)]) / Bd
    return tot


# ---------------------------------------------------------------- psi(gamma)
def psi_enclose(glo_rad, ghi_rad, d, N, kernel_scale=1.0):
    """Enclosure of psi(gamma) = 1 - gamma/(2 pi) - K J(gamma) over the WHOLE
    gamma-interval [glo, ghi].  kernel_scale multiplies h (rule 19 plant P3)."""
    K = 2 / T_of(d)
    Bd = B_of(d)
    pd = iv.mpf(d - 3) / 2
    tg_lo = mp.tan(mp.mpf(glo_rad) / 2)
    tg_hi = BIG if ghi_rad >= math.pi - 1e-15 else mp.tan(mp.mpf(ghi_rad) / 2)
    grid = np.concatenate([np.linspace(0, 1 / math.sqrt(2), N // 2 + 1),
                           np.linspace(1 / math.sqrt(2), 1, N // 2 + 1)[1:]])
    delta = 1e-9
    grid[-1] = 1.0 - delta
    tot = iv.mpf(0)
    for i in range(len(grid) - 1):
        a = iv.mpf([mp.mpf(grid[i]), mp.mpf(grid[i + 1])])
        w = a.b - a.a
        fa = iv.mpf(1) - a * a
        fa = iv.mpf([max(fa.a, mp.mpf(0)), fa.b]) ** pd / Bd
        h = hd(a, d)
        if kernel_scale != 1.0:
            h = h * iv.mpf(kernel_scale) ** d
        # cot x1 = a / sqrt(1-a^2) on the panel (both endpoints, increasing in a)
        cl = mp.mpf(grid[i]) / mp.sqrt(1 - mp.mpf(grid[i]) ** 2)
        ch = mp.mpf(grid[i + 1]) / mp.sqrt(1 - mp.mpf(grid[i + 1]) ** 2)
        ph = Phibar(cl * tg_lo, ch * tg_hi, d - 1)
        tot += w * h * ph * fa
    tot += iv.mpf([0, delta * (1 - delta) ** (-d) * (2 * delta) ** ((d - 3) / 2)]) / Bd
    J = 2 * tot
    gam = iv.mpf([mp.mpf(glo_rad), mp.mpf(ghi_rad)])
    return 1 - gam / (2 * iv.pi) - K * J, J


# ---------------------------------------------------------------- the verdict
def verdict_lines(panels, psi_lo, thr_deg, tag):
    """THE VERDICT PRINTER.  panels: list of (glo_deg, ghi_deg).  psi_lo: list of
    lower bounds, each an mp float or None/NaN for ABSENT (rule 11 sentinel
    clause: an absent input is a FAIL, never a comparison).  A triple of panels
    is IN SCOPE when ghi_i + ghi_j + ghi_k >= thr_deg; every in-scope triple must
    have psi_lo_i + psi_lo_j + psi_lo_k >= 1.
    Returns (ok, lines)."""
    n = len(panels)
    lines = []
    missing = [i for i, v in enumerate(psi_lo)
               if v is None or (isinstance(v, float) and math.isnan(v))
               or (not isinstance(v, (int, float)) and mp.isnan(v))]
    if missing:
        lines.append("  %s VERDICT: NOT CERTIFIED -- %d panel(s) have NO psi value "
                     "(absent input is a FAIL, rule 11 sentinel clause): panels %s"
                     % (tag, len(missing), missing[:8]))
        return False, lines
    gh = [p[1] for p in panels]
    worst = None
    nscope = 0
    bad = []
    for i in range(n):
        for j in range(i, n):
            if gh[i] + gh[j] + gh[n - 1] < thr_deg - 1e-12:
                continue
            for k in range(j, n):
                if gh[i] + gh[j] + gh[k] < thr_deg - 1e-12:
                    continue
                nscope += 1
                s = psi_lo[i] + psi_lo[j] + psi_lo[k]
                if worst is None or s < worst[0]:
                    worst = (s, i, j, k)
                if s < 1:
                    bad.append((s, i, j, k))
    if nscope == 0:
        lines.append("  %s VERDICT: NOT CERTIFIED -- the sweep saw NO in-scope triple "
                     "(a check that ranged over nothing cannot pass)" % tag)
        return False, lines
    lines.append("  %s SCOPE: %d panel triples in scope (sum of panel upper ends >= %.4f deg); "
                 "%d panels on gamma in [%.4f, %.4f] deg"
                 % (tag, nscope, thr_deg, n, panels[0][0], panels[-1][1]))
    if bad:
        b = min(bad)
        lines.append("  %s VERDICT: NOT CERTIFIED -- %d in-scope triples have "
                     "sum psi_lo < 1; worst %.8f at panels [%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f]"
                     % (tag, len(bad), float(b[0]), panels[b[1]][0], panels[b[1]][1],
                        panels[b[2]][0], panels[b[2]][1], panels[b[3]][0], panels[b[3]][1]))
        return False, lines
    s, i, j, k = worst
    lines.append("  %s VERDICT: CERTIFIED -- every in-scope triple has "
                 "psi_lo(g12)+psi_lo(g13)+psi_lo(g23) >= 1, i.e. G3 >= 0; "
                 "worst sum %.8f (slack %+.8f) at panels [%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f]"
                 % (tag, float(s), float(s - 1), panels[i][0], panels[i][1],
                    panels[j][0], panels[j][1], panels[k][0], panels[k][1]))
    return True, lines




# ================================================================ FLOAT DIAGNOSTICS
# Everything below is [float]: the cost column (rule 13), the Monte Carlo rulers
# and the wider-region scan.  None of it enters the certified verdict.
_NR = 4000
_r = (np.arange(_NR) + 0.5) / _NR
_NM = 20001
_mg = np.linspace(0.0, 1.0, _NM)


def _hpow(a, d):
    a = np.asarray(a, float)
    out = np.empty_like(a)
    lo = a <= 1 / math.sqrt(2)
    out[lo] = (1 - a[lo] ** 2) ** (-d / 2.0)
    out[~lo] = a[~lo] ** (-float(d))
    return out


def make_Psi(d):
    """Psi_d(m) = int_0^1 h(r m)^d (1-r^2)^{(d-5)/2} r^2 dr / Z: the r-average of
    the kernel along the ray of the 3-dim span (d >= 5)."""
    w = (1 - _r ** 2) ** ((d - 5) / 2.0) * _r ** 2
    Z = w.sum()
    tab = np.zeros(_NM)
    for s0 in range(1, _NM, 2000):
        mm = _mg[s0:s0 + 2000]
        A = np.outer(mm, _r)
        tab[s0:s0 + 2000] = (_hpow(A.ravel(), d).reshape(A.shape) * w).sum(1) / Z
    tab[0] = 1.0
    return lambda m: np.where(np.asarray(m, float) > 0,
                              np.interp(np.clip(m, 0, 1), _mg, tab), 0.0)


def unit3(g12, g13, g23):
    """Three unit vectors in R^3 with the given pairwise angles (radians), or
    None when the spherical triangle is not realizable."""
    e1 = np.array([0., 0., 1.])
    e2 = np.array([math.sin(g12), 0., math.cos(g12)])
    cz = math.cos(g13)
    cx = (math.cos(g23) - cz * math.cos(g12)) / math.sin(g12)
    s = 1 - cz * cz - cx * cx
    if s < -1e-12:
        return None
    return np.array([e1, e2, np.array([cx, math.sqrt(max(s, 0.0)), cz])])


_NT, _NP = 800, 1600
_th = (np.arange(_NT) + 0.5) * math.pi / _NT
_ph = (np.arange(_NP) + 0.5) * 2 * math.pi / _NP
_ST, _CT = np.sin(_th), np.cos(_th)
_WT = _ST / _ST.sum() / _NP
_OM = np.stack([np.outer(_ST, np.cos(_ph)), np.outer(_ST, np.sin(_ph)),
                np.outer(_CT, np.ones(_NP))], axis=-1)


def G3_direct(g12, g13, g23, d, Psi):
    """[float] G3 and the reduction's cost K*R, by quadrature over S^2 in the
    span -- a route INDEPENDENT of the one-dimensional psi integrals."""
    E = unit3(g12, g13, g23)
    if E is None:
        return None, None, None
    Ms = _OM @ E.T
    W = np.repeat(_WT[:, None], _NP, axis=1)
    E3 = (Psi(Ms.max(-1)) * W).sum()
    R = (Psi(Ms.min(-1)) * W).sum()
    K = float(2 / lo(T_of(d)))
    th3 = (2 * math.pi - (g12 + g13 + g23)) / (4 * math.pi)
    return K * E3 - 2 * (1 - th3), K * R, th3


def G3_mc(g12, g13, g23, d, n, rng):
    """[float] Monte Carlo of the DEFINING object: u uniform on S^{d-1},
    A = max_j <u, eta_j>.  Returns (G3, sigma, theta_mc)."""
    E = unit3(g12, g13, g23)
    if E is None:
        return None, None, None
    z = rng.standard_normal((n, 3))
    rest = rng.chisquare(d - 3, size=n)
    nrm = np.sqrt((z ** 2).sum(1) + rest)
    a = (z @ E.T) / nrm[:, None]
    A = a.max(1)
    val = np.zeros(n)
    pos = A > 0
    val[pos] = _hpow(A[pos], d)
    K = float(2 / lo(T_of(d)))
    th_mc = float((~pos).mean())
    th3 = (2 * math.pi - (g12 + g13 + g23)) / (4 * math.pi)
    g = K * val.mean() - 2 * (1 - th3)
    return g, K * val.std(ddof=1) / math.sqrt(n), th_mc


def cost_2d(g12, g13, g23, d, na=1500, ns=1500):
    """[float] The reduction's cost K*R by LEMMA N3-EXACT's two-dimensional
    conditional form -- conditioning on the coordinate a_j that attains the MIN
    and on one coordinate of the sphere orthogonal to eta_j.  Cross-checks
    G3_direct's S^2 quadrature (a different conditioning, rule 7)."""
    from scipy.special import betainc as _bi, beta as _be
    G = [[0, g12, g13], [g12, 0, g23], [g13, g23, 0]]

    def Phibar_f(x, n):
        p = (n - 3) / 2.0
        x = np.clip(np.asarray(x, float), -1, 1)
        return 1.0 - _bi(p + 1, p + 1, (x + 1) / 2.0)

    a = (np.arange(na) + 0.5) / na
    fa = (1 - a ** 2) ** ((d - 3) / 2.0) / _be(0.5, (d - 1) / 2.0)
    cot = a / np.sqrt(1 - a ** 2)
    tot = 0.0
    for j in range(3):
        k, l = [m for m in range(3) if m != j]
        gjk, gjl, gkl = G[j][k], G[j][l], G[k][l]
        num = math.cos(gkl) - math.cos(gjk) * math.cos(gjl)
        den = math.sin(gjk) * math.sin(gjl)
        cd = max(-1.0, min(1.0, num / den))
        sd = math.sqrt(max(1e-30, 1 - cd * cd))
        t2 = cot * math.tan(gjk / 2)          # v_k >= t2  <=>  a_k >= a_j
        t3 = cot * math.tan(gjl / 2)
        s = (np.arange(ns) + 0.5) / ns * 2 - 1
        gs = (1 - s ** 2) ** ((d - 4) / 2.0) / _be(0.5, (d - 2) / 2.0) * (2.0 / ns)
        arg = (t3[:, None] - cd * s[None, :]) / (sd * np.sqrt(1 - s[None, :] ** 2))
        inner = Phibar_f(arg, d - 2) * gs[None, :]
        inner = np.where(s[None, :] >= t2[:, None], inner, 0.0)
        Q = inner.sum(1)
        tot += (_hpow(a, d) * fa * Q).sum() / na
    K = float(2 / lo(T_of(d)))
    return K * tot


# ================================================================ RULERS / PLANTS
def committed_G2(d):
    """Ruler R2 source: the m = 2 corner's COMMITTED enclosures of G2 at
    gamma = 60, 120, 170 deg, parsed at run time out of another lane's result
    files (small2_pair_corner.py, engine content hash 496e3c8ea0424c9f, run by
    LANE SOAKSTOCK12 on --glo_deg).  Returns (dict gamma_deg -> (lo, hi), files
    with their sha256[:16]).  Absent -> None (rule 11: never a number)."""
    import glob, re
    out, srcs = {}, []
    for f in sorted(glob.glob(os.path.join(HERE, "soakstock12_corner_sub60_*.txt"))
                    + glob.glob(os.path.join(HERE, "small2_pair_corner_d%d.txt" % d))
                    + ([os.path.join(HERE, "small2_pair_corner.txt")] if d == 6 else [])
                    + glob.glob(os.path.join(HERE, "pc30h3_bandC_d%d.txt" % d))):
        if not os.path.exists(f):
            continue
        txt = open(f).read()
        blocks = re.split(r"^d = ", txt, flags=re.M)
        for b in blocks[1:]:
            if int(b.split()[0]) != d:
                continue
            srcs.append((os.path.basename(f),
                         hashlib.sha256(open(f, "rb").read()).hexdigest()[:16]))
            for m in re.finditer(r"R2 gamma=\s*([\d.]+): identity G in \[([-\d.e+]+), ([-\d.e+]+)\]", b):
                out[float(m.group(1))] = (float(m.group(2)), float(m.group(3)))
    return (out if out else None), srcs


# ================================================================ mcleanh5 ADDITION
# NEW OUTPUT ONLY (change (iii) of the header).  Reads the SAME psi_lo list the
# verdict reads; computes nothing about psi.
def _absent(v):
    return v is None or (isinstance(v, float) and math.isnan(v)) or \
        (not isinstance(v, (int, float)) and mp.isnan(v))


def mcleanh5_min(panels, psi_lo, thr_deg):
    """Certified minimum of psi_lo_i + psi_lo_j + psi_lo_k - 1 over panel triples
    i <= j <= k; thr_deg None = EVERY triple, else the in-scope triples (sum of
    panel upper ends >= thr_deg, same 1e-12 tolerance as verdict_lines).
    Returns (min_slack, (i, j, k), n_triples) or None (rule 11: an absent psi or an
    empty range is a REFUSAL, never a number)."""
    if any(_absent(v) for v in psi_lo):
        return None
    n = len(panels)
    gh = [p[1] for p in panels]
    best, arg, cnt = None, None, 0
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                if thr_deg is not None and gh[i] + gh[j] + gh[k] < thr_deg - 1e-12:
                    continue
                cnt += 1
                s = psi_lo[i] + psi_lo[j] + psi_lo[k] - 1
                if best is None or s < best:
                    best, arg = s, (i, j, k)
    if cnt == 0:
        return None
    return best, arg, cnt


def mcleanh5_eta_holds(panels, psi_lo, thr_deg, eta):
    """Independent re-enumeration: True iff EVERY triple in range has
    psi_lo_i + psi_lo_j + psi_lo_k >= 1 + eta.  Absent input -> False."""
    if any(_absent(v) for v in psi_lo):
        return False
    n = len(panels)
    gh = [p[1] for p in panels]
    seen = 0
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                if thr_deg is not None and gh[i] + gh[j] + gh[k] < thr_deg - 1e-12:
                    continue
                seen += 1
                if not (psi_lo[i] + psi_lo[j] + psi_lo[k] >= 1 + eta):
                    return False
    return seen > 0


def mcleanh5_min_block(panels, psi_lo, psi_hi, thr_deg, theta_max, d):
    L = []
    L.append("  MCLEANH5 MIN-SLACK BLOCK (new output; reads the verdict's own psi_lo list):")
    L.append("    TESTED INEQUALITY, IN WORDS: slack = psi_lo(g12) + psi_lo(g13) + psi_lo(g23) - 1, the LOWER")
    L.append("    enclosure of sum psi - 1 on a panel triple; the certified margin eta is its MINIMUM over the")
    L.append("    range, and 'sum psi >= 1 + eta' holds on the range iff every triple's slack >= eta.")
    L.append("    HELD: panels as SCOPE above; triangle inequalities NOT imposed; gamma panels start at %.4f deg"
             % panels[0][0])
    L.append("    (below gamma0 = arccos(3/4) = %s deg, one-sided)."
             % mp.nstr(mp.degrees(mp.acos(mp.mpf(3) / 4)), 12))
    ok_all = True
    for tag, thr, desc in [("(a)", thr_deg, "IN-SCOPE triples, sum of panel upper ends >= %.4f deg "
                            "(theta3 <= %.4f)" % (thr_deg, theta_max)),
                           ("(b)", None, "EVERY panel triple, no scope filter")]:
        r = mcleanh5_min(panels, psi_lo, thr)
        if r is None:
            L.append("    %s MIN: REFUSED -- absent psi or empty range (rule 11)" % tag)
            ok_all = False
            continue
        s, (i, j, k), cnt = r
        L.append("    %s MIN over %d %s: certified min slack %s at panels [%.4f,%.4f]+[%.4f,%.4f]+[%.4f,%.4f]"
                 % (tag, cnt, desc, mp.nstr(s, 15), panels[i][0], panels[i][1], panels[j][0],
                    panels[j][1], panels[k][0], panels[k][1]))
        # orientation gate on the margin: eta just above the min must FAIL, just below must PASS
        up = mcleanh5_eta_holds(panels, psi_lo, thr, s + mp.mpf(10) ** -12)
        dn = mcleanh5_eta_holds(panels, psi_lo, thr, s - mp.mpf(10) ** -12)
        fired = (not up) and dn
        ok_all = ok_all and fired
        L.append("    %s ORIENTATION GATE: 'every slack >= min + 1e-12' -> %s (must be FALSE); "
                 "'every slack >= min - 1e-12' -> %s (must be TRUE) -> %s"
                 % (tag, up, dn, "FIRED" if fired else "*** DID NOT FIRE ***"))
    # identity check for (b): with no scope filter the min is 3 min psi_lo - 1 at (i*, i*, i*)
    imin = min(range(len(psi_lo)), key=lambda t: psi_lo[t])
    L.append("    (b) identity: 3 * min_i psi_lo_i - 1 = %s at panel [%.4f,%.4f] (psi in [%s, %s])"
             % (mp.nstr(3 * psi_lo[imin] - 1, 15), panels[imin][0], panels[imin][1],
                mp.nstr(psi_lo[imin], 15), mp.nstr(psi_hi[imin], 15)))
    L.append("    full psi table (panel, gamma_lo, gamma_hi, psi_lo, psi_hi):")
    for t, (gl, gh) in enumerate(panels):
        L.append("      %2d [%9.4f, %9.4f]  [%s, %s]" % (t, gl, gh, mp.nstr(psi_lo[t], 15),
                                                     mp.nstr(psi_hi[t], 15)))
    L.append("  MCLEANH5 d=%d: min-slack block %s" % (d, "COMPLETE" if ok_all else "*** INCOMPLETE ***"))
    return L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", default="6")
    ap.add_argument("--panel", type=float, default=1.0, help="gamma panel width, deg")
    ap.add_argument("--na", type=int, default=4000, help="a-panels per gamma panel")
    ap.add_argument("--theta_max", type=float, default=0.05)
    ap.add_argument("--glo_deg", type=float, default=GLO_DEG)
    ap.add_argument("--mc", type=int, default=400000)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    ds = []
    for tok in args.d.split(","):
        if "-" in tok:
            a, b = tok.split("-"); ds += list(range(int(a), int(b) + 1))
        else:
            ds.append(int(tok))

    buf = io.StringIO()

    def emit(s=""):
        print(s); buf.write(s + "\n")

    CH = content_hash()
    emit("mcleanh5_n3min.txt -- generator chain/mcleanh5_n3min.py (copy of n3corner1_n3.py)  CONTENT-HASH %s"
         "  (sha256[:16] over the generator; no project-local import)" % CH)
    emit("ENGINE: the N = 3 pointed corner (hole 0, norms 2) of the covering gap, by LEMMA N3-BONF")
    emit("  (the m = 2 corner's own one-dimensional integrals plus the closed-form polar-cone measure),")
    emit("  in interval arithmetic (mpmath iv, dps 30).")
    emit("TESTED INEQUALITY, IN WORDS: the union-route margin")
    emit("  G3 = K E[h(A)^d ; A > 0] - 2 (1 - theta3),  A(u) = max over the THREE claimant directions,")
    emit("  is GREATER THAN OR EQUAL TO ZERO at every pointed 3-point direction set whose pairwise angles")
    emit("  all lie at or above %.4f deg and whose polar-cone measure theta3 is at most %.4f."
         % (args.glo_deg, args.theta_max))
    emit("  The certified sufficient condition, panel by panel, is")
    emit("    psi(g12) + psi(g13) + psi(g23) >= 1,   psi(gamma) = 1 - gamma/(2 pi) - K J(gamma),")
    emit("  and a panel triple is IN SCOPE when the sum of its panels' UPPER endpoints reaches")
    emit("  2 pi - 4 pi theta_max (= %.4f deg), which is the constraint theta3 <= theta_max."
         % (360.0 - 720.0 * args.theta_max))
    emit("  G3 >= 0 <=> E[h^d | A > 0] >= T(d)  (Prop 1.2's form); a certified region closes (E-theta')")
    emit("  at every m = 3 vertex cell in it, at every norms >= 2 (Lemma Phi-true), by margin_true >= G3.")
    emit("SCOPE: gamma panels of %.3f deg on [%.4f, 180] deg (gamma is an INTERVAL in every evaluation);"
         % (args.panel, args.glo_deg))
    emit("  %d a-panels per gamma panel; realizability of the spherical triangle NOT imposed (a RELAXATION:"
         % args.na)
    emit("  the swept region is strictly larger than the geometry admits); d in [%s]."
         % ",".join(str(x) for x in ds))
    emit("")

    THR = 360.0 - 720.0 * args.theta_max

    for d in ds:
        t0 = time.time()
        emit("=" * 78)
        emit("d = %d    T(d) in [%s, %s]" % (d, mp.nstr(lo(T_of(d)), 12), mp.nstr(hi(T_of(d)), 12)))
        emit("=" * 78)
        Kf = float(2 / lo(T_of(d)))

        # ---- panels
        edges = list(np.arange(args.glo_deg, 180.0, args.panel)) + [180.0]
        panels = [(edges[i], edges[i + 1]) for i in range(len(edges) - 1)]
        psi_lo, psi_hi, Jhi = [], [], []
        for (gl, gh) in panels:
            P, J = psi_enclose(math.radians(gl), math.radians(gh), d, args.na)
            psi_lo.append(lo(P)); psi_hi.append(hi(P)); Jhi.append(hi(J))

        # ---- R1: Ecap identity (closed form) vs interval quadrature
        Eq = Ecap_quad(d, args.na)
        half_T = T_of(d) / 2
        r1 = (lo(Eq) <= hi(half_T) and hi(Eq) >= lo(half_T))
        emit("  R1 Ecap identity: closed form T(d)/2 = %s must lie in the quadrature enclosure [%s, %s] -> %s"
             % (mp.nstr(lo(half_T), 10), mp.nstr(lo(Eq), 10), mp.nstr(hi(Eq), 10), "PASS" if r1 else "FAIL"))

        # ---- R2: G2 reproduced against the committed m = 2 corner
        comm, srcs = committed_G2(d)
        if comm is None:
            emit("  R2 committed m = 2 values: ABSENT -> FAIL (rule 11: a missing input is a FAIL)")
            r2 = False
        else:
            r2 = True
            for gdeg, (clo, chi) in sorted(comm.items()):
                P, J = psi_enclose(math.radians(gdeg), math.radians(gdeg), d, args.na)
                g2 = P - iv.mpf(gdeg) / 360
                ov = (float(lo(g2)) <= chi and float(hi(g2)) >= clo)
                r2 = r2 and ov
                emit("  R2 gamma=%6.1f: this engine G2 in [%.8f, %.8f]  committed [%.8f, %.8f] -> %s"
                     % (gdeg, float(lo(g2)), float(hi(g2)), clo, chi, "OVERLAP" if ov else "DISJOINT"))
            emit("     R2 sources (file|sha256[:16]): %s"
                 % "; ".join("%s|%s" % s for s in dict.fromkeys(srcs)))

        # ---- R3: the two exact endpoints
        Pend, Jend = psi_enclose(math.radians(180.0), math.radians(180.0), d, args.na)
        r3a = (float(lo(Jend)) <= 0 <= float(hi(Jend))) and (float(lo(Pend)) <= 0.5 <= float(hi(Pend)))
        P0, J0 = psi_enclose(0.0, 0.0, d, args.na)
        r3b = (float(lo(P0)) <= 0.0 <= float(hi(P0)))
        emit("  R3 END identities: J(180) in [%.3e, %.3e] must contain 0 and psi(180) in [%.8f, %.8f] must "
             "contain 1/2 -> %s;  psi(0) in [%.8f, %.8f] must contain 0 (one-claimant identity) -> %s"
             % (float(lo(Jend)), float(hi(Jend)), float(lo(Pend)), float(hi(Pend)), "PASS" if r3a else "FAIL",
                float(lo(P0)), float(hi(P0)), "PASS" if r3b else "FAIL"))

        # ---- R4/R5: the defining object, the cost, and the cost's two analytic values
        Psi = make_Psi(d)
        rng = np.random.default_rng(20260904 + d)
        emit("  R4 the DEFINING object by Monte Carlo (%d directions on S^{d-1}) against the S^2 quadrature,"
             % args.mc)
        emit("     with the reduction's COST K*R printed beside every configuration (rule 13):")
        emit("     %-22s %8s %11s %11s %11s %11s %8s" %
             ("(g12,g13,g23) deg", "theta3", "G3 direct", "G3 MC", "cost K*R", "G3 bound", "z"))
        r4 = True
        CFG = [(180, 90, 90), (108, 108, 108), (120, 120, 120), (60, 132, 132),
               (41.4096, 150, 150), (90, 90, 90), (60, 60, 60), (41.4096, 41.4096, 41.4096)]
        rows = []
        for cfg in CFG:
            g = [math.radians(x) for x in cfg]
            Gd, cost, th3 = G3_direct(*g, d, Psi)
            if Gd is None:
                emit("     %-22s NOT REALIZABLE" % str(cfg)); continue
            Gm, sg, thm = G3_mc(*g, d, args.mc, rng)
            z = (Gm - Gd) / sg if sg > 0 else 0.0
            r4 = r4 and abs(z) < 5.0 and abs(thm - th3) < 6 * math.sqrt(max(th3, 1e-6) / args.mc) + 1e-3
            rows.append((cfg, th3, Gd, cost))
            emit("     %-22s %8.5f %+11.5f %+11.5f %11.5f %+11.5f %+8.2f"
                 % (str(tuple(round(c, 4) for c in cfg)), th3, Gd, Gm, cost, Gd - cost, z))
        emit("     R4 verdict (|z| < 5 at every configuration and theta3 reproduced by MC): %s"
             % ("PASS" if r4 else "FAIL"))
        # cost at the equality case and at the degenerate triple
        c0 = [c for c in rows if c[1] < 1e-9]
        gtest = 100.0
        Gd2, cost2, th2 = G3_direct(math.radians(gtest), 1e-7, math.radians(gtest), d, Psi)
        Pt, Jt = psi_enclose(math.radians(gtest), math.radians(gtest), d, args.na)
        KJ = Kf * float(lo(Jt)), Kf * float(hi(Jt))
        r5 = (all(abs(c[3]) < 2e-3 for c in c0) and c0
              and KJ[0] - 3e-3 <= cost2 <= KJ[1] + 3e-3)
        emit("  R5 the cost's two ANALYTIC values (rule 13, away from and at the equality case):")
        emit("     theta3 = 0 (flat) -> K*R must be 0: measured %s"
             % ", ".join("%.2e" % c[3] for c in c0))
        emit("     eta_3 = eta_1 at gamma = %.1f deg -> K*R must equal K*J(gamma) exactly: "
             "measured %.6f vs K*J in [%.6f, %.6f] -> %s"
             % (gtest, cost2, KJ[0], KJ[1], "PASS" if r5 else "FAIL"))
        # the 2-D conditional form of the cost (LEMMA N3-EXACT), a second route
        c2d = cost_2d(math.radians(108), math.radians(108), math.radians(108), d)
        cref = [c for c in rows if c[0] == (108, 108, 108)][0][3]
        r5b = abs(c2d - cref) < 5e-3 * max(1.0, abs(cref))
        emit("     the SAME cost by LEMMA N3-EXACT's 2-D conditional form at (108,108,108): "
             "%.6f vs the S^2 quadrature's %.6f -> %s" % (c2d, cref, "PASS" if r5b else "FAIL"))

        # ---- the certified verdict
        ok, vlines = verdict_lines(panels, psi_lo, THR, "SWEEP")
        for L in vlines:
            emit(L)

        # ---- the reach: the largest theta_max this instrument still certifies
        reach = None
        for tm in [x / 1000.0 for x in range(int(args.theta_max * 1000), 351)]:
            if verdict_lines(panels, psi_lo, 360.0 - 720.0 * tm, "R")[0]:
                reach = tm
            else:
                break
        emit("  REACH: LEMMA N3-BONF certifies G3 >= 0 for theta3 <= %s at this d "
             "(the commissioned range is theta3 <= %.4f); beyond it the dropped cost K*R exceeds the slack."
             % ("%.3f" % reach if reach is not None else "NONE", args.theta_max))

        # ---- plants (rule 19); the engine ABORTS if any fails to fire
        emit("  PLANTS (each drives the SAME verdict printer a real run uses; asserted on the PRINTED lines):")
        pl = {}
        bad = list(psi_lo); bad[len(bad) // 2] = bad[len(bad) // 2] - mp.mpf(10) ** 9
        okp, lines = verdict_lines(panels, bad, THR, "PLANT-")
        pl["psi - 1e9 on one panel"] = (not okp) and any("NOT CERTIFIED" in L for L in lines)
        good = [v + mp.mpf(10) ** 9 for v in psi_lo]
        okp, lines = verdict_lines(panels, good, THR, "PLANT+")
        pl["psi + 1e9 on every panel"] = okp and any("VERDICT: CERTIFIED" in L for L in lines)
        sent = list(psi_lo); sent[3] = None
        okp, lines = verdict_lines(panels, sent, THR, "PLANT-SENTINEL")
        pl["absent psi (None) is a FAIL, not a comparison"] = (not okp) and any(
            "NO psi value" in L for L in lines)
        okp, lines = verdict_lines(panels, psi_lo, 1e9, "PLANT-EMPTY")
        pl["a sweep with NO in-scope triple REFUSES a verdict"] = (not okp) and any(
            "NO in-scope triple" in L for L in lines)
        # orientation gate: a deliberately FALSE bound must be caught with the verdict's own sign
        false_bound = [mp.mpf(1) / 3 - mp.mpf("1e-6")] * len(panels)
        okp, lines = verdict_lines(panels, false_bound, THR, "PLANT-ORIENT")
        pl["orientation gate: sum psi_lo = 1 - 3e-6 must FAIL"] = (not okp) and any(
            "NOT CERTIFIED" in L for L in lines)
        # a perturbation of the KERNEL must be CAUGHT, and the engine prints HOW MUCH
        # the perturbation moved psi and the SMALLEST scale that the verdict catches
        # (rule 19: a probe must print how much it actually moved the object, and a
        # plant that does not fire is a measured tolerance, not a silent pass).
        sub = list(range(len(panels)))
        caught = None
        for sc in [1.01, 1.02, 1.03, 1.05, 1.10]:
            pert = []
            for i in sub:
                gl, gh = panels[i]
                P, _J = psi_enclose(math.radians(gl), math.radians(gh), d,
                                    max(400, args.na // 8), sc)
                pert.append(lo(P))
            mv = max(float(psi_lo[i] - pert[i]) for i in sub)
            okp, lines = verdict_lines(panels, pert, THR, "PLANT-KERNEL")
            emit("     kernel h -> %.2f h on all %d panels: psi moved by up to %.6f -> verdict %s"
                 % (sc, len(sub), mv, "CAUGHT (NOT CERTIFIED)" if not okp else "still CERTIFIED"))
            if not okp and any("NOT CERTIFIED" in L for L in lines):
                caught = sc
                break
        pl["a kernel scale <= 1.10 must be CAUGHT (smallest caught: %s)"
           % ("%.2f" % caught if caught else "NONE")] = caught is not None
        pertd = []
        for i in sub:
            gl, gh = panels[i]
            P, _J = psi_enclose(math.radians(gl), math.radians(gh), d,
                                max(400, args.na // 8), 0.98)
            pertd.append(lo(P))
        okd, _ld = verdict_lines(panels, pertd, THR, "PLANT-KERNEL-DOWN")
        pl["kernel h -> 0.98 h (the SAFE direction) must still CERTIFY"] = okd
        for k, v in pl.items():
            emit("     %-58s -> %s" % (k, "FIRED" if v else "*** DID NOT FIRE ***"))
        allpl = all(pl.values())

        gates = {"R1": r1, "R2": r2, "R3": r3a and r3b, "R4": r4, "R5": bool(r5), "R5b": r5b,
                 "PLANTS": allpl}
        emit("  GATES: " + "  ".join("%s=%s" % (k, "PASS" if v else "FAIL") for k, v in gates.items()))
        if not all(gates.values()):
            emit("  *** ABORT: a ruler or a plant did not behave; no verdict is banked for d = %d ***" % d)
            if args.out:
                open(args.out, "w").write(buf.getvalue())
            sys.exit(2)
        emit("  VERDICT d=%d: the N = 3 pointed corner G3 >= 0 on theta3 in [0, %.4f], every pairwise angle "
             ">= %.4f deg, every norms >= 2, hole 0, is %s"
             % (d, args.theta_max, args.glo_deg, "CERTIFIED" if ok else "NOT CERTIFIED"))
        sys.stderr.write("[log] d=%d wall %ds\n" % (d, time.time() - t0))
        emit("  psi panel table (gamma_lo, gamma_hi, psi_lo, psi_hi) every 10th panel:")
        for i in range(0, len(panels), 10):
            emit("    [%7.3f, %7.3f]  psi in [%.8f, %.8f]"
                 % (panels[i][0], panels[i][1], float(psi_lo[i]), float(psi_hi[i])))
        emit("    [%7.3f, %7.3f]  psi in [%.8f, %.8f]"
             % (panels[-1][0], panels[-1][1], float(psi_lo[-1]), float(psi_hi[-1])))
        for L in mcleanh5_min_block(panels, psi_lo, psi_hi, THR, args.theta_max, d):
            emit(L)
        emit("")
        if args.out:
            open(args.out, "w").write(buf.getvalue())

    if args.out:
        open(args.out, "w").write(buf.getvalue())


if __name__ == "__main__":
    main()
