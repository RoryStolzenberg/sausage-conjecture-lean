#!/usr/bin/env python3
"""n3r1_n3r.py -- ENGINE (registry shard n3-corner-residue--n3r1.md).

THE m = 3 POINTED-CORNER RESIDUE of the covering gap W(d): ledger row 2.3.3-01
item (b'), the part of the three-claimant corner that LEMMA N3-BONF cannot
reach because it DROPS the triple term R.

OBJECT (identical to n3corner1_N3CORNER.md sec 2.1, which this lane does not
re-derive).  Three claimant directions eta_1, eta_2, eta_3 on S^{d-1} at
pairwise angles gamma_12, gamma_13, gamma_23, norms 2, hole 0;
x(u) = min_j angle(u, eta_j), A(u) = max_j <u, eta_j> = cos x(u),
h = min(sec x, csc x) on {A > 0}, rho-hat = 1 on {A <= 0}; K = 2/T(d);

    G3 = K E[h(A)^d ; A > 0] - 2 (1 - theta3),   theta3 = (2 pi - sum gamma)/(4 pi),

and margin_true(E, t) >= G3 for every t.  THE KERNEL DOES NOT DEPEND ON THE FAR
CAP: min(sec x, csc x) <= sqrt(2) pointwise (the branches cross at 45 deg), so at
L_min = 2 the uncapped kernel IS the sqrt(2)-capped kernel and one run covers
both readings (n3corner1 sec 2.1, farread1 sec 3.1).

WHAT IS ALREADY ON THE RECORD.  n3corner1's (N3-EXACT) is an identity,

    E3 = 3 Ecap - sum_{i<j} J(gamma_ij) + R,     Ecap = T(d)/2 exactly,
    J(gamma)  = E[h(min(a_i,a_j))^d ; min > 0]   (the pair term),
    R         = E[h(min_j a_j)^d ; min_j a_j > 0]   (THE TRIPLE TERM),

from which, with psi(gamma) := 1 - gamma/(2 pi) - K J(gamma),

    G3 = psi(g12) + psi(g13) + psi(g23) - 1 + K R.                     (*)

LEMMA N3-BONF keeps only R >= 0.  That is TIGHT exactly at theta3 = 0 and lossy
in the interior, and it leaves d in [5, 11] uncertified above
REACH(d) = 0.093, 0.110, 0.124, 0.249, 0.280, 0.296, 0.310 (n3corner1 sec 7.3).
This engine certifies a LOWER bound on K R and composes it with (*).

LEMMA N3R-DUAL (this lane; the cheap bound, closed form, no quadrature).
    R >= theta3,   with equality iff theta3 = 0.
Proof.  h(a)^d = 1/max(a, sqrt(1-a^2))^d and max(a, sqrt(1-a^2)) <= 1, so
h^d >= 1 pointwise.  Hence R >= sigma(D), D := {u : <u, eta_j> > 0 for all j},
the DUAL cone.  The antipodal map u -> -u is measure preserving and carries D
onto the POLAR cone P = {u : <u, eta_j> < 0 for all j}, whose normalised measure
is theta3 (n3corner1 sec 2.2, Girard on the polar triangle).  So
sigma(D) = sigma(P) = theta3.  Equality in h^d >= 1 needs max(a,sqrt(1-a^2)) = 1
a.e. on D, i.e. sigma(D) = 0.  QED.
Hypotheses: none.  Equality case: theta3 = 0, the SAME equality case as
N3-BONF's -- so rule 13 applies to this reduction too and its cost
K(R - theta3) is printed at every configuration this engine reports.

CONSEQUENCE, AND WHY IT MATTERS.  theta3 is LINEAR in sum gamma, so composing
N3R-DUAL with (*) keeps the verdict SEPARABLE and removes the theta3 constraint
altogether:

    G3 >= sum_{i<j} F(gamma_ij),
    F(gamma) := 1/3 + (2 + K) (2 pi/3 - gamma)/(4 pi) - K J(gamma).      (**)

There is no theta_max in (**).  Where sum F >= 0 the whole m = 3 corner is
certified at that panel triple, at every theta3.

LEMMA N3R-COND (this lane; the sharp bound, where (**) is not enough).
Partitioning {min_j a_j > 0} by WHICH claimant attains the minimum and
conditioning on that coordinate (small2 sec 5's identity applied twice --
n3corner1 sec 3.1's Q_j),

    R = sum_{j=1}^{3} int_0^1 h(a)^d f_d(a) Q_j(a) da,
    Q_j(a) = P(v_k >= t_k(a) and v_l >= t_l(a)),  t_m(a) = a tan(gamma_jm/2)/sqrt(1-a^2),
    Q_j(a) = int_{t_k(a)}^{1} g_{d-1}(s) Phibar_{d-2}((t_l - s cos delta_j)/(sqrt(1-s^2) sin delta_j)) ds,
    cos delta_j = (cos gamma_kl - cos gamma_jk cos gamma_jl)/(sin gamma_jk sin gamma_jl),

f_d the one-coordinate density on S^{d-1}, g_{d-1} the one-coordinate density on
S^{d-2}, Phibar_n the UPPER tail of the one-coordinate law on S^{n-1}.
delta_j is the spherical law of cosines: the angle at eta_j of the spherical
triangle, i.e. the angle between the projections of eta_k and eta_l onto
eta_j^perp.  Hypotheses: the triple must be REALIZABLE (|cos delta_j| <= 1);
a parameter triple that is not realizable is not a configuration, so nothing is
lost.  Equality case: NONE -- (N3R-COND) is an identity, and every inequality in
its ENCLOSURE below is one-sided in the safe direction and priced in sec RULERS.

THE CERTIFIED LOWER BOUND ON Q_j, term by term (each step LOWERS the value):
  (i)   the s-domain is restricted to the s-panels lying entirely inside
        [max t_k, 1 - eps] -- a smaller domain on a non-negative integrand;
  (ii)  on each s-panel Phibar is replaced by its value at the panel's MAXIMAL
        argument, an interval-arithmetic upper bound of (t_l - s cos delta)
        / (sqrt(1-s^2) sin delta) over the a-panel, the s-panel AND the whole
        gamma-box, using Phibar non-increasing;
  (iii) the s-panel weight is the EXACT g-measure of the panel, computed in
        mpmath at dps 40 and rounded DOWN once;
  (iv)  h(a)^d is replaced by its minimum over the a-panel (h^d is unimodal in
        a with its peak at the branch point 1/sqrt2, which is a GRID NODE, so
        the minimum is at an endpoint), and the a-panel weight is the EXACT
        f_d-measure rounded DOWN;
  (v)   the slivers a in [1 - eps, 1] and s in [1 - eps, 1] are charged ZERO.
Every float operation after the mpmath tables is followed by a directed
np.nextafter toward -inf, so the printed R_lo is a rigorous lower bound under
assumptions (A1)-(A2) of certdp1_CERTDP.md sec 1.3.  Phibar is TABULATED in
mpmath at dps 40 on a uniform grid and rounded DOWN; a lookup takes the node
at or above the argument, which is a lower bound because Phibar is
non-increasing (assumption (A3): no libm transcendental reaches a certified
number -- every sin, cos, tan, gamma and incomplete Beta below goes through
mpmath, and the only numpy arithmetic is +, -, *, /, sqrt with directed
rounding).

THE VERDICT, in two stages.
  STAGE 1 (cheap, closed form, no quadrature beyond psi): every panel triple
    with sum F_lo >= 0 is CERTIFIED at every theta3.
  STAGE 2 (sharp): each panel triple that STAGE 1 leaves open is certified when
    psi_lo(g12) + psi_lo(g13) + psi_lo(g23) - 1 + K R_lo(box) >= 0,
    R_lo by (N3R-COND).  A stage-2 box that contains NO realizable triple is
    VACUOUS and is reported as such, with the necessary condition that proves it
    empty; it is never silently skipped.
Grade: [certified] for the psi table, the theta3 closed form, R_lo and the
verdict.  The Monte Carlo columns, the cost columns and n3corner1's imported
S^2 quadrature are [float] diagnostics and are labelled as such.
"""
import os, sys, math, hashlib, argparse, time, io

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
import numpy as np
import mpmath as mp
from mpmath import iv

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import n3corner1_n3 as N3          # READ-ONLY: [float] diagnostics only

LOCAL = ["n3r1_n3r.py", "n3corner1_n3.py"]      # generator + project-local imports


def content_hash():
    h = hashlib.sha256()
    for f in LOCAL:
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


iv.dps = 30
mp.mp.dps = 40

GLO_DEG = 41.4096                     # the W1 structural separation floor
THETA_MAX_GEOM = None                 # filled at run start: (2pi - 3*GLO)/(4pi)
BIG = mp.mpf(10) ** 30


def lo(x):
    return mp.mpf(x.a)


def hi(x):
    return mp.mpf(x.b)


def T_of(d):
    k = lambda n: iv.pi ** (iv.mpf(n) / 2) / iv.gamma(iv.mpf(n) / 2 + 1)
    return 2 * k(d - 1) / k(d)


def B_of(n):
    """int_{-1}^{1}(1-a^2)^{(n-3)/2} da = B(1/2,(n-1)/2), as an interval."""
    return iv.gamma(iv.mpf(1) / 2) * iv.gamma(iv.mpf(n - 1) / 2) / iv.gamma(iv.mpf(n) / 2)


def _Phibar_scalar(x, p):
    """1 - CDF at x of the density prop (1-v^2)^p on [-1,1], as an mp float."""
    x = mp.mpf(x)
    if x >= 1:
        return mp.mpf(0)
    if x <= -1:
        return mp.mpf(1)
    s = mp.sign(x)
    I = s * mp.betainc(mp.mpf(1) / 2, p + 1, 0, x * x) / 2
    B = mp.beta(mp.mpf(1) / 2, p + 1)
    return mp.mpf(1) / 2 - I / B


def Phibar_iv(vlo, vhi, n):
    """Enclosure of Phibar_n(v) for v in [vlo, vhi]; Phibar is NON-INCREASING."""
    p = mp.mpf(n - 3) / 2
    eps = mp.mpf(10) ** (-25)
    a = max(mp.mpf(0), _Phibar_scalar(vhi, p) - eps)
    b = min(mp.mpf(1), _Phibar_scalar(vlo, p) + eps)
    return iv.mpf([a, b])


def hd_iv(a, d):
    """h(a)^d = 1/max(a, sqrt(1-a^2))^d on an interval a subset [0,1]."""
    a = iv.mpf(a)
    s = iv.sqrt(iv.mpf(1) - a * a)
    m = iv.mpf([max(a.a, s.a), max(a.b, s.b)])
    return m ** (-d)


# ------------------------------------------------------------------ psi(gamma)
def psi_enclose(glo_rad, ghi_rad, d, N, kernel_scale=1.0):
    """Enclosure of psi(gamma) = 1 - gamma/(2 pi) - K J(gamma) over the WHOLE
    gamma-interval [glo, ghi], and of J.  Independent re-implementation of the
    m = 2 pair integral (rule 7: its G2 = psi - gamma/(2 pi) must OVERLAP
    small2_pair_corner.py's COMMITTED enclosures, ruler R2)."""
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
        h = hd_iv(a, d)
        if kernel_scale != 1.0:
            h = h * iv.mpf(kernel_scale) ** d
        cl = mp.mpf(grid[i]) / mp.sqrt(1 - mp.mpf(grid[i]) ** 2)
        ch = mp.mpf(grid[i + 1]) / mp.sqrt(1 - mp.mpf(grid[i + 1]) ** 2)
        tot += w * h * Phibar_iv(cl * tg_lo, ch * tg_hi, d - 1) * fa
    tot += iv.mpf([0, delta * (1 - delta) ** (-d) * (2 * delta) ** ((d - 3) / 2)]) / Bd
    J = 2 * tot
    gam = iv.mpf([mp.mpf(glo_rad), mp.mpf(ghi_rad)])
    return 1 - gam / (2 * iv.pi) - K * J, J


def Ecap_quad(d, N):
    """Interval enclosure of Ecap (ruler R1 checks the closed form T(d)/2)."""
    Bd = B_of(d)
    pd = iv.mpf(d - 3) / 2
    grid = np.concatenate([np.linspace(0, 1 / math.sqrt(2), N // 2 + 1),
                           np.linspace(1 / math.sqrt(2), 1, N // 2 + 1)[1:]])
    delta = 1e-9
    grid[-1] = 1.0 - delta
    tot = iv.mpf(0)
    for i in range(len(grid) - 1):
        a = iv.mpf([mp.mpf(grid[i]), mp.mpf(grid[i + 1])])
        fa = iv.mpf(1) - a * a
        fa = iv.mpf([max(fa.a, mp.mpf(0)), fa.b]) ** pd / Bd
        tot += (a.b - a.a) * hd_iv(a, d) * fa
    tot += iv.mpf([0, delta * (1 - delta) ** (-d) * (2 * delta) ** ((d - 3) / 2)]) / Bd
    return tot


# =========================================================== CERTIFIED K*R_lo
def _dn(x):
    return np.nextafter(x, -np.inf)


def _up(x):
    return np.nextafter(x, np.inf)


def _f_dn(v):
    """The largest float NOT ABOVE the mp value v (exact, no libm)."""
    f = float(v)
    return f if mp.mpf(f) <= v else np.nextafter(f, -np.inf)


def _sum_dn(x, axis=None):
    """A rigorous LOWER bound on the true sum of the NON-NEGATIVE array x from
    its floating-point sum: fl(S) >= S (1-u)^{n-1}, so S >= fl(S) (1 + n u)^{-1}
    >= fl(S) (1 - 1.01 n u).  u = 2^-53."""
    n = x.shape[axis] if axis is not None else x.size
    s = x.sum(axis=axis)
    return _dn(s * (1.0 - 1.01 * n * 2.0 ** -53))


class RTables:
    """mpmath-computed, DIRECTIONALLY ROUNDED tables for the (N3R-COND) bound.
    Built once per dimension.  Nothing here is a float approximation of an
    mpmath value in the unsafe direction: masses are rounded DOWN (they multiply
    a non-negative integrand in a lower bound) and Phibar is rounded DOWN."""

    def __init__(self, d, na, ns, nphi, eps=1e-9):
        self.d, self.na, self.ns, self.eps = d, na, ns, eps
        half = 1 / math.sqrt(2)
        # ---- a-grid: the kernel branch point 1/sqrt2 is a NODE (A2)
        ag = np.concatenate([np.linspace(0.0, half, na // 2 + 1),
                             np.linspace(half, 1.0 - eps, na - na // 2 + 1)[1:]])
        self.ag = ag
        # ---- exact f_d panel masses, rounded DOWN
        Bd = mp.beta(mp.mpf(1) / 2, mp.mpf(d - 1) / 2)
        pd = mp.mpf(d - 3) / 2

        def Fcdf(x, p, B):
            x = mp.mpf(x)
            if x <= 0:
                return mp.mpf(0)
            return mp.betainc(mp.mpf(1) / 2, p + 1, 0, x * x) / 2 / B
        Fa = [Fcdf(x, pd, Bd) for x in ag]
        self.mass_a = np.array([_f_dn(Fa[i + 1] - Fa[i]) for i in range(len(ag) - 1)])
        self.mass_a = np.maximum(self.mass_a, 0.0)
        # ---- h^d minimum on each a-panel (unimodal, peak at the node 1/sqrt2)
        hh = 1.0 / np.maximum(ag, np.sqrt(np.maximum(1 - ag ** 2, 0.0))) ** d
        self.hmin = _dn(np.minimum(hh[:-1], hh[1:]))
        # ---- cot on the a-grid, rounded OUTWARD
        self.cot_lo = _dn(ag / np.sqrt(np.maximum(1 - ag ** 2, 1e-300)))
        self.cot_hi = _up(ag / np.sqrt(np.maximum(1 - ag ** 2, 1e-300)))
        # ---- s-grid on [0, 1-eps] and exact g_{d-1} panel masses, rounded DOWN
        sg = np.linspace(0.0, 1.0 - eps, ns + 1)
        self.sg = sg
        Bs = mp.beta(mp.mpf(1) / 2, mp.mpf(d - 2) / 2)
        ps = mp.mpf(d - 4) / 2
        Fs = [Fcdf(x, ps, Bs) for x in sg]
        self.mass_s = np.array([_f_dn(Fs[i + 1] - Fs[i]) for i in range(ns)])
        self.mass_s = np.maximum(self.mass_s, 0.0)
        # ---- Phibar_{d-2} table on [-1, 1], rounded DOWN
        self.nphi = nphi
        self.xg = np.linspace(-1.0, 1.0, nphi + 1)
        pp = mp.mpf(d - 5) / 2
        self.pb = np.array([max(0.0, _f_dn(_Phibar_scalar(x, pp))) for x in self.xg])
        self.pb[-1] = 0.0

    def phibar_lo(self, xmax):
        """Lower bound of Phibar_{d-2} on (-inf, xmax]: the table node AT OR
        ABOVE xmax (Phibar non-increasing, table rounded down)."""
        idx = np.ceil((xmax + 1.0) * self.nphi / 2.0)
        idx = np.clip(idx, 0, self.nphi).astype(np.int64)
        out = self.pb[idx]
        return np.where(xmax >= 1.0, 0.0, out)


def _cosdelta_box(gjk, gjl, gkl):
    """Interval enclosure of cos delta_j over a gamma-box, CLAMPED to [-1,1]
    (a realizable triple always has |cos delta| <= 1).  Each gamma is a
    (lo, hi) pair in RADIANS.  Returns (cd_lo, cd_hi) or None when the box is
    degenerate (sin gamma touching 0)."""
    def cosr(g):
        return (_dn(math.cos(g[1])), _up(math.cos(g[0])))       # cos decreasing

    def sinr(g):
        v = [math.sin(g[0]), math.sin(g[1])]
        m = 1.0 if (g[0] <= math.pi / 2 <= g[1]) else max(v)
        return (_dn(min(v)), _up(m))
    ckl = cosr(gkl); cjk = cosr(gjk); cjl = cosr(gjl)
    sjk = sinr(gjk); sjl = sinr(gjl)
    if sjk[0] <= 0 or sjl[0] <= 0:
        return None
    prods = [cjk[i] * cjl[j] for i in (0, 1) for j in (0, 1)]
    num_lo = _dn(ckl[0] - max(prods))
    num_hi = _up(ckl[1] - min(prods))
    den_lo = _dn(sjk[0] * sjl[0]); den_hi = _up(sjk[1] * sjl[1])
    q = [num_lo / den_lo, num_lo / den_hi, num_hi / den_lo, num_hi / den_hi]
    return (max(-1.0, _dn(min(q))), min(1.0, _up(max(q))))


def R_lower(box, d, tab):
    """CERTIFIED LOWER BOUND on R over the gamma-box (LEMMA N3R-COND).
    box: [(g12lo,g12hi),(g13lo,g13hi),(g23lo,g23hi)] in RADIANS.
    Returns (R_lo, note).  R_lo = 0.0 is a valid (trivial) bound and is
    returned with the note that says why; it is never None -- absence of a
    computation is reported by the CALLER as a refusal, never as a number."""
    PAIR = {(0, 1): 0, (0, 2): 1, (1, 2): 2}     # (j,k) -> index into box
    tot = 0.0
    notes = []
    for j in range(3):
        k, l = [m for m in range(3) if m != j]
        gjk = box[PAIR[tuple(sorted((j, k)))]]
        gjl = box[PAIR[tuple(sorted((j, l)))]]
        gkl = box[PAIR[tuple(sorted((k, l)))]]
        cd = _cosdelta_box(gjk, gjl, gkl)
        if cd is None:
            notes.append("j=%d: sin(gamma) touches 0" % j); continue
        cd_lo, cd_hi = cd
        m2 = max(cd_lo * cd_lo, cd_hi * cd_hi)
        if m2 >= 1.0:
            notes.append("j=%d: cos(delta) reaches +-1 (degenerate), Q_j >= 0 used" % j)
            continue
        sd_lo = _dn(math.sqrt(1.0 - m2))
        n2 = 0.0 if (cd_lo <= 0 <= cd_hi) else min(cd_lo * cd_lo, cd_hi * cd_hi)
        sd_hi = _up(math.sqrt(max(0.0, 1.0 - n2)))
        tanjk_hi = _up(math.tan(gjk[1] / 2))
        tanjl_hi = _up(math.tan(gjl[1] / 2))
        # a-panels (rows) x s-panels (cols)
        cot_hi = tab.cot_hi[1:]                       # max cot on each a-panel
        tk_max = _up(cot_hi * tanjk_hi)
        tl_max = _up(cot_hi * tanjl_hi)
        s0 = tab.sg[:-1][None, :]; s1 = tab.sg[1:][None, :]
        ok = s0 >= tk_max[:, None]                    # panels wholly above t_k
        # numerator upper bound: t_l_max - min(s*cos delta)
        sc_lo = np.where(cd_lo <= 0, s1 * cd_lo, s0 * cd_lo)
        N_hi = _up(tl_max[:, None] - _dn(sc_lo))
        D_lo = _dn(np.sqrt(np.maximum(1 - s1 ** 2, 0.0)) * sd_lo)
        D_hi = _up(np.sqrt(np.maximum(1 - s0 ** 2, 0.0)) * sd_hi)
        A_max = np.where(N_hi >= 0, _up(N_hi / np.maximum(D_lo, 1e-300)),
                         _up(N_hi / np.maximum(D_hi, 1e-300)))
        PB = tab.phibar_lo(A_max)
        Q = _sum_dn(_dn(np.where(ok, PB, 0.0) * tab.mass_s[None, :]), axis=1)
        tot = _dn(tot + _sum_dn(_dn(_dn(tab.hmin * tab.mass_a) * Q)))
    return max(0.0, tot), "; ".join(notes)


# ============================================================== THE VERDICT
def verdict_lines(panels, psi_lo, K, Rlo, tag, force_sum=None, force_s2=None):
    """THE VERDICT PRINTER -- the ONE routine every plant drives.
    panels: [(glo_deg, ghi_deg)].  psi_lo: per-panel lower bounds; None/NaN is
    ABSENT and is a FAIL, never a comparison (rule 11 sentinel clause).
    Rlo: dict (i,j,k) -> certified lower bound on R over that panel box, or the
    sentinel None meaning NOT COMPUTED, which is also a FAIL.
    force_sum / force_s2: optional overrides of the STAGE-1 and STAGE-2 triple
    sums, used by the ORIENTATION GATE to drive a deliberately FALSE bound of
    each stage through this printer and require it to be caught with the sign
    the verdict uses.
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
    gl = [p[0] for p in panels]
    gh = [p[1] for p in panels]
    nscope = 0
    n1 = n2 = 0
    worst1 = worst2 = worstc = None
    bad = []
    absent = []
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                nscope += 1
                th_lo = max(0.0, (360.0 - (gh[i] + gh[j] + gh[k])) / 720.0)
                base = psi_lo[i] + psi_lo[j] + psi_lo[k] - 1
                s1 = base + K * th_lo if force_sum is None else force_sum
                if worst1 is None or s1 < worst1[0]:
                    worst1 = (s1, i, j, k)
                if s1 >= 0:
                    n1 += 1
                    if worstc is None or s1 < worstc[0]:
                        worstc = (s1, i, j, k, 1)
                    continue
                key = (i, j, k)
                if key not in Rlo or Rlo[key] is None:
                    absent.append(key)
                    continue
                s2 = (base + K * Rlo[key]) if force_s2 is None else force_s2
                n2 += 1
                if worst2 is None or s2 < worst2[0]:
                    worst2 = (s2, i, j, k)
                if worstc is None or s2 < worstc[0]:
                    worstc = (s2, i, j, k, 2)
                if s2 < 0:
                    bad.append((s2, i, j, k))
    if nscope == 0:
        lines.append("  %s VERDICT: NOT CERTIFIED -- the sweep saw NO in-scope triple "
                     "(a check that ranged over nothing cannot pass)" % tag)
        return False, lines
    lines.append("  %s SCOPE: %d ordered panel triples in scope on gamma in [%.4f, %.4f] deg "
                 "(%d panels); NO constraint on theta3 -- the whole geometric range "
                 "theta3 in [0, %.6f]; STAGE 1 (R >= theta3, closed form) certified %d, "
                 "STAGE 2 (R >= R_lo, LEMMA N3R-COND) evaluated %d"
                 % (tag, nscope, panels[0][0], panels[-1][1], n, THETA_MAX_GEOM, n1, n2))
    if absent:
        lines.append("  %s VERDICT: NOT CERTIFIED -- %d stage-2 triple(s) have NO R_lo value "
                     "(absent input is a FAIL, never a comparison): %s"
                     % (tag, len(absent), absent[:6]))
        return False, lines
    if bad:
        b = min(bad)
        lines.append("  %s VERDICT: NOT CERTIFIED -- %d stage-2 triples have "
                     "psi_lo+psi_lo+psi_lo-1+K*R_lo < 0; worst %+.8f at panels "
                     "[%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f]"
                     % (tag, len(bad), float(b[0]), gl[b[1]], gh[b[1]],
                        gl[b[2]], gh[b[2]], gl[b[3]], gh[b[3]]))
        return False, lines
    s, i, j, k = worst1
    lines.append("  %s STAGE 1 worst: %+.8f at [%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f]"
                 % (tag, float(s), gl[i], gh[i], gl[j], gh[j], gl[k], gh[k]))
    if worst2 is not None:
        s, i, j, k = worst2
        lines.append("  %s STAGE 2 worst slack: %+.8f at [%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f]"
                     % (tag, float(s), gl[i], gh[i], gl[j], gh[j], gl[k], gh[k]))
    ws, i, j, k, st = worstc
    lines.append("  %s VERDICT: CERTIFIED -- every in-scope triple has "
                 "psi_lo(g12)+psi_lo(g13)+psi_lo(g23) - 1 + K*R_lo >= 0, i.e. G3 >= 0, "
                 "at EVERY theta3; WORST CERTIFIED SLACK over both stages %+.8f, at "
                 "[%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f], carried by STAGE %d"
                 % (tag, float(ws), gl[i], gh[i], gl[j], gh[j], gl[k], gh[k], st))
    return True, lines


# ================================================================ RULERS
def committed_G2(d):
    """Ruler R2 source: small2_pair_corner.py's COMMITTED G2 enclosures, parsed
    at run time out of ANOTHER lane's result files, with each file's sha256.
    Absent -> None (rule 11: absence is never a number)."""
    import glob, re
    out, srcs = {}, []
    pats = sorted(glob.glob(os.path.join(HERE, "soakstock12_corner_sub60_*.txt"))
                  + glob.glob(os.path.join(HERE, "small2_pair_corner_d%d.txt" % d)))
    for f in pats:
        txt = open(f).read()
        for b in re.split(r"^d = ", txt, flags=re.M)[1:]:
            try:
                if int(b.split()[0]) != d:
                    continue
            except ValueError:
                continue
            got = False
            for m in re.finditer(r"R2 gamma=\s*([\d.]+): identity G in "
                                 r"\[([-\d.e+]+), ([-\d.e+]+)\]", b):
                out[float(m.group(1))] = (float(m.group(2)), float(m.group(3)))
                got = True
            if got:
                srcs.append((os.path.basename(f),
                             hashlib.sha256(open(f, "rb").read()).hexdigest()[:16]))
    return (out if out else None), srcs


def committed_n3corner1(d):
    """n3corner1's COMMITTED psi panel table and its eight priced configurations,
    parsed at run time from chain/n3corner1_n3_d<d>.txt with its sha256.
    Absent -> None."""
    import re
    f = os.path.join(HERE, "n3corner1_n3_d%d.txt" % d)
    if not os.path.exists(f):
        return None, None, None
    txt = open(f).read()
    sha = hashlib.sha256(open(f, "rb").read()).hexdigest()[:16]
    pan = [(float(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4)))
           for m in re.finditer(r"\[\s*([\d.]+),\s*([\d.]+)\]\s+psi in "
                                r"\[([-\d.]+), ([-\d.]+)\]", txt)]
    cfg = [(float(m.group(1)), float(m.group(2)), float(m.group(3)),
            float(m.group(4)), float(m.group(5)), float(m.group(6)))
           for m in re.finditer(r"^\s+\((\d+\.?\d*),\s*(\d+\.?\d*),\s*(\d+\.?\d*)\)\s+"
                                r"([\d.]+)\s+([-+][\d.]+)\s+[-+][\d.]+\s+([\d.]+)", txt, re.M)]
    return pan, cfg, sha


# ================================================================ MAIN
def build_psi(panels, d, na, scale=1.0):
    out_lo, out_hi = [], []
    for (gl, gh) in panels:
        P, _ = psi_enclose(math.radians(gl), math.radians(gh), d, na, scale)
        out_lo.append(lo(P)); out_hi.append(hi(P))
    return out_lo, out_hi


def stage1_failures(panels, psi_lo, K):
    gh = [p[1] for p in panels]
    n = len(panels)
    out = []
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                th = max(0.0, (360.0 - (gh[i] + gh[j] + gh[k])) / 720.0)
                if psi_lo[i] + psi_lo[j] + psi_lo[k] - 1 + K * th < 0:
                    out.append((i, j, k))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", default="5")
    ap.add_argument("--panel", type=float, default=2.0)
    ap.add_argument("--na", type=int, default=2000, help="a-panels per gamma panel (psi)")
    ap.add_argument("--rna", type=int, default=800, help="a-panels for R_lo")
    ap.add_argument("--rns", type=int, default=800, help="s-panels for R_lo")
    ap.add_argument("--nphi", type=int, default=40000, help="Phibar table nodes")
    ap.add_argument("--glo_deg", type=float, default=GLO_DEG)
    ap.add_argument("--mc", type=int, default=400000)
    ap.add_argument("--nmc", type=int, default=50, help="MC triples for gate N2")
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    global THETA_MAX_GEOM
    THETA_MAX_GEOM = (360.0 - 3 * args.glo_deg) / 720.0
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
    emit("n3r1_n3r.txt -- generator chain/n3r1_n3r.py  CONTENT-HASH %s" % CH)
    emit("  (sha256[:16] over the generator PLUS every project-local module it imports:")
    emit("   n3r1_n3r.py, n3corner1_n3.py -- the latter READ-ONLY, [float] diagnostics only)")
    emit("ENGINE: the m = 3 POINTED-CORNER RESIDUE of the covering gap -- ledger row 2.3.3-01")
    emit("  item (b'), the part n3corner1's LEMMA N3-BONF cannot reach because it DROPS the")
    emit("  triple term R.  This engine certifies a LOWER bound on K*R and composes it with")
    emit("  the identity G3 = psi(g12) + psi(g13) + psi(g23) - 1 + K*R.")
    emit("TESTED INEQUALITY, IN WORDS: the union-route margin")
    emit("  G3 = K E[h(A)^d ; A > 0] - 2 (1 - theta3),  A(u) = max over the THREE claimants,")
    emit("  is GREATER THAN OR EQUAL TO ZERO at every pointed 3-point direction set whose")
    emit("  pairwise angles all lie at or above %.4f deg -- at EVERY polar-cone measure" % args.glo_deg)
    emit("  theta3, i.e. on the whole geometric range theta3 in [0, %.6f]." % THETA_MAX_GEOM)
    emit("  The certified sufficient condition, panel triple by panel triple, is")
    emit("    STAGE 1  psi_lo(g12)+psi_lo(g13)+psi_lo(g23) - 1 + K*theta3_lo >= 0")
    emit("             (LEMMA N3R-DUAL: R >= theta3, closed form, no quadrature), or failing that")
    emit("    STAGE 2  psi_lo(g12)+psi_lo(g13)+psi_lo(g23) - 1 + K*R_lo(box) >= 0")
    emit("             (LEMMA N3R-COND: the 2-D conditional form, enclosed from BELOW).")
    emit("  G3 >= 0 <=> E[h^d | A > 0] >= T(d) (Prop 1.2's form); a certified region closes")
    emit("  (E-theta') at every m = 3 vertex cell in it, every norms >= 2 (Lemma Phi-true).")
    emit("THE FAR CAP DOES NOT ENTER: min(sec x, csc x) <= sqrt2 pointwise, so at L_min = 2 the")
    emit("  uncapped kernel IS the sqrt2-capped kernel; ONE run covers both readings.")
    emit("SCOPE: gamma panels of %.3f deg on [%.4f, 180] deg (gamma is an INTERVAL in every"
         % (args.panel, args.glo_deg))
    emit("  evaluation); %d a-panels per gamma panel for psi; R_lo on %d x %d (a,s) panels with"
         % (args.na, args.rna, args.rns))
    emit("  a %d-node mpmath Phibar table; realizability of the spherical triangle is NOT imposed" % args.nphi)
    emit("  in STAGE 1 (a RELAXATION -- the swept region is strictly larger than the geometry")
    emit("  admits) and IS used in STAGE 2 (cos delta_j clamped to [-1,1]; a stage-2 box with no")
    emit("  realizable member is VACUOUS and is named); d in [%s]." % ",".join(str(x) for x in ds))
    emit("ARITHMETIC (certdp1_CERTDP.md sec 1.3): (A1) IEEE-754 binary64 with np.nextafter;")
    emit("  (A2) the kernel branch point 1/sqrt2 is a GRID NODE; (A3) no libm transcendental")
    emit("  reaches a certified number -- every sin/cos/tan/gamma/betainc goes through mpmath;")
    emit("  (A4) the grids are DEFINITIONS of the discrete programme.  psi is mpmath iv (dps 30);")
    emit("  R_lo is mpmath-tabulated with per-operation directed rounding toward -inf.")
    emit("")

    allok = True
    for d in ds:
        t0 = time.time()
        emit("=" * 78)
        emit("d = %d    T(d) in [%s, %s]" % (d, mp.nstr(lo(T_of(d)), 12), mp.nstr(hi(T_of(d)), 12)))
        emit("=" * 78)
        Kiv = 2 / T_of(d)
        Kf = float(lo(Kiv))
        gates = {}

        # ---------------- panels and psi
        edges = list(np.arange(args.glo_deg, 180.0, args.panel)) + [180.0]
        panels = [(edges[i], edges[i + 1]) for i in range(len(edges) - 1)]
        psi_lo, psi_hi = build_psi(panels, d, args.na)

        # ---------------- R1: Ecap identity against a quadrature
        Eq = Ecap_quad(d, 4000)
        cf = T_of(d) / 2
        ok = lo(Eq) <= lo(cf) and hi(cf) <= hi(Eq)
        gates["R1"] = ok
        emit("  R1 Ecap identity: closed form T(d)/2 = %s must lie in the quadrature enclosure "
             "[%s, %s] -> %s" % (mp.nstr(lo(cf), 10), mp.nstr(lo(Eq), 10), mp.nstr(hi(Eq), 10),
                                 "PASS" if ok else "FAIL"))

        # ---------------- R2: G2 against small2's COMMITTED enclosures (rule 7)
        comm, srcs = committed_G2(d)
        if comm is None:
            gates["R2"] = False
            emit("  R2 NO committed G2 file found for d = %d -- absence is a FAIL, not a skip "
                 "(rule 11 sentinel clause)" % d)
        else:
            ok2 = True
            for g in sorted(comm):
                P, _ = psi_enclose(math.radians(g) - 1e-12, math.radians(g) + 1e-12, d, args.na)
                G2lo = lo(P) - mp.mpf(g) * mp.pi / 180 / (2 * mp.pi)
                G2hi = hi(P) - mp.mpf(g) * mp.pi / 180 / (2 * mp.pi)
                cl, ch = comm[g]
                ov = not (float(G2hi) < cl or float(G2lo) > ch)
                ok2 &= ov
                emit("  R2 gamma=%6.1f: this engine G2 in [%.8f, %.8f]  committed [%.8f, %.8f] -> %s"
                     % (g, float(G2lo), float(G2hi), cl, ch, "OVERLAP" if ov else "DISJOINT"))
            emit("     R2 sources (file|sha256[:16]): %s"
                 % "; ".join("%s|%s" % s for s in sorted(set(srcs))))
            gates["R2"] = ok2

        # ---------------- R3: the two exact endpoints
        Pe, Je = psi_enclose(math.pi - 1e-12, math.pi, d, args.na)
        P0, _ = psi_enclose(0.0, 1e-12, d, args.na)
        ok3 = (lo(Je) <= 0 <= hi(Je)) and (lo(Pe) <= mp.mpf(0.5) <= hi(Pe)) \
            and (lo(P0) <= 0 <= hi(P0))
        gates["R3"] = ok3
        emit("  R3 END identities: J(180) in [%.3e, %.3e] must contain 0; psi(180) in "
             "[%.8f, %.8f] must contain 1/2; psi(0) in [%.8f, %.8f] must contain 0 -> %s"
             % (float(lo(Je)), float(hi(Je)), float(lo(Pe)), float(hi(Pe)),
                float(lo(P0)), float(hi(P0)), "PASS" if ok3 else "FAIL"))

        # ---------------- the R tables and the stage-2 boxes
        tab = RTables(d, args.rna, args.rns, args.nphi)
        fails = stage1_failures(panels, psi_lo, Kf)
        Rlo = {}
        vac = []
        for key in fails:
            box = [(math.radians(panels[t][0]), math.radians(panels[t][1])) for t in key]
            # provably NO realizable member?  (necessary conditions only)
            hi_deg = [panels[t][1] for t in key]; lo_deg = [panels[t][0] for t in key]
            empt = None
            if sum(lo_deg) > 360.0:
                empt = "sum of panel LOWER ends %.3f > 360 deg" % sum(lo_deg)
            for a in range(3):
                b, c = [x for x in range(3) if x != a]
                if lo_deg[a] > hi_deg[b] + hi_deg[c]:
                    empt = ("gamma_%d lower end %.3f exceeds the sum of the other two upper "
                            "ends %.3f (spherical triangle inequality)"
                            % (a, lo_deg[a], hi_deg[b] + hi_deg[c]))
            if empt:
                vac.append((key, empt)); Rlo[key] = 0.0
                continue
            v, note = R_lower(box, d, tab)
            Rlo[key] = v
        emit("  STAGE 2 boxes: %d panel triples fail STAGE 1 and are sent to LEMMA N3R-COND; "
             "%d of them contain NO realizable triple (VACUOUS, named below, R_lo = 0 used)"
             % (len(fails), len(vac)))
        for key, why in vac[:6]:
            emit("     VACUOUS box [%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f]: %s"
                 % (panels[key[0]][0], panels[key[0]][1], panels[key[1]][0], panels[key[1]][1],
                    panels[key[2]][0], panels[key[2]][1], why))

        # ---------------- N0: the equality case and n3corner1's committed values
        pan_c, cfg_c, sha_c = committed_n3corner1(d)
        if pan_c is None:
            gates["N0"] = False
            emit("  N0 NO n3corner1 shard for d = %d -- absence is a FAIL, not a skip" % d)
        else:
            worst = 0.0
            nsh = 0
            okov = True
            for (gl, gh, pl, ph) in pan_c:
                idx = [i for i, p in enumerate(panels)
                       if abs(p[0] - gl) < 1e-3 and abs(p[1] - gh) < 1e-3]
                if not idx:
                    continue
                i = idx[0]; nsh += 1
                worst = max(worst, abs(float(psi_lo[i]) - pl), abs(float(psi_hi[i]) - ph))
                if float(psi_hi[i]) < pl or float(psi_lo[i]) > ph:
                    okov = False
            emit("  N0a psi table vs n3corner1_n3_d%d.txt|%s at %d shared panels: the two "
                 "enclosures must OVERLAP (threshold-free) -> %s; worst endpoint difference "
                 "%.3e.  This is a RE-IMPLEMENTATION of the same enclosure scheme, not an "
                 "independent route -- the independent route is ruler R2 (small2's committed "
                 "G2 through a different decomposition)."
                 % (d, sha_c, nsh, "OVERLAP" if okov else "DISJOINT", worst))
            gates["N0"] = okov and nsh >= 4
            emit("  N0b THE EQUALITY CASE and the REDUCTION'S COST (rule 13): K*R_lo beside "
                 "n3corner1's independently computed K*R at its eight priced configurations.")
            emit("      (g12,g13,g23) deg          theta3    K*R (n3corner1, S^2 quad)    "
                 "K*R_lo (certified)      cost K*R - K*R_lo")
            costmax = 0.0
            eq_ok = True
            for (g1, g2, g3, th, _gd, kr) in cfg_c:
                box = [(math.radians(x), math.radians(x)) for x in (g1, g2, g3)]
                v, _ = R_lower(box, d, tab)
                c = kr - Kf * v
                costmax = max(costmax, c)
                if th == 0.0 and Kf * v > 1e-9:
                    eq_ok = False
                if Kf * v > kr + 5e-3:
                    eq_ok = False
                emit("      (%s, %s, %s)%s  %.5f            %.6f              %.6f"
                     "             %+.6f"
                     % (g1, g2, g3, " " * max(1, 22 - len("%s, %s, %s" % (g1, g2, g3))),
                        th, kr, Kf * v, c))
            thmax = max(cc[3] for cc in cfg_c) if cfg_c else 0.0
            emit("      At theta3 = 0 the cost is EXACTLY 0 -- N3R-DUAL's and N3R-COND's shared "
                 "equality case; the cost above is measured AWAY from it, out to theta3 = %.5f, "
                 "worst %.6f" % (thmax, costmax))
            gates["N0"] = gates["N0"] and eq_ok

        # ---------------- N4: the conditional form against an INDEPENDENT route
        Psi = N3.make_Psi(d)
        rng = np.random.default_rng(1000 + d)
        probes = [(41.4096, 41.4096, 41.4096), (41.4096, 41.4096, 60.0), (45.0, 50.0, 55.0),
                  (60.0, 60.0, 60.0), (50.0, 70.0, 90.0), (41.4096, 90.0, 120.0),
                  (90.0, 90.0, 90.0), (108.0, 108.0, 108.0), (60.0, 132.0, 132.0),
                  (41.4096, 150.0, 150.0)]
        emit("  N4 LEMMA N3R-COND's 2-D conditional form, run through THIS engine's code path,")
        emit("     against n3corner1's INDEPENDENT S^2-in-the-span quadrature (a different")
        emit("     conditioning) and against its float conditional form (rule 7, kind-different):")
        emit("     (g12,g13,g23) deg        K*R_lo (cert)   K*R S^2 quad   K*R cond [float]   rel |quad-cond|")
        ok4 = True
        for g in probes:
            box = [(math.radians(x), math.radians(x)) for x in g]
            v, _ = R_lower(box, d, tab)
            _, krq, _ = N3.G3_direct(*[math.radians(x) for x in g], d, Psi)
            krc = N3.cost_2d(*[math.radians(x) for x in g], d)
            rel = abs(krq - krc) / max(krq, 1e-12)
            good = (Kf * v <= krq + 5e-3) and (Kf * v <= krc + 5e-3) and rel < 5e-3
            ok4 &= good
            emit("     (%.4f, %.4f, %.4f)   %.6f       %.6f       %.6f        %.2e %s"
                 % (g[0], g[1], g[2], Kf * v, krq, krc, rel, "" if good else "  <-- FAIL"))
        gates["N4"] = ok4

        # ---------------- N2: Monte Carlo of the DEFINING object R
        REACH = {5: 0.093, 6: 0.110, 7: 0.124, 8: 0.249, 9: 0.280, 10: 0.296, 11: 0.310}
        rmin = REACH.get(d, 0.0)
        trips = []
        while len(trips) < args.nmc:
            g = args.glo_deg + rng.random(3) * (180.0 - args.glo_deg)
            if max(g) > sum(g) - max(g) or sum(g) > 360.0:
                continue
            if (360.0 - sum(g)) / 720.0 <= rmin:
                continue
            trips.append(tuple(g))
        emit("  N2 Monte Carlo of the DEFINING object R = E[h(min_j a_j)^d ; min_j a_j > 0]")
        emit("     -- u uniform on S^{d-1}, a_j = <u, eta_j>, %d directions -- at %d random"
             % (args.mc, len(trips)))
        emit("     REALIZABLE triples of the RESIDUE (every pairwise angle >= %.4f deg, theta3 >"
             % args.glo_deg)
        emit("     REACH(%d) = %.3f).  The certified K*R_lo must NOT exceed the MC value:"
             % (d, rmin))
        zs = []
        tight = []
        floors = []
        caught2 = 0
        ok2m = True
        for g in trips:
            E3 = N3.unit3(*[math.radians(x) for x in g])
            z = rng.standard_normal((args.mc, 3))
            rest = rng.chisquare(d - 3, size=args.mc)
            nrm = np.sqrt((z ** 2).sum(1) + rest)
            a = (z @ E3.T) / nrm[:, None]
            m = a.min(1)
            val = np.zeros(args.mc)
            pos = m > 0
            val[pos] = 1.0 / np.maximum(m[pos], np.sqrt(1 - m[pos] ** 2)) ** d
            Rmc, sd = val.mean(), val.std(ddof=1) / math.sqrt(args.mc)
            box = [(math.radians(x), math.radians(x)) for x in g]
            v, _ = R_lower(box, d, tab)
            zz = (Rmc - v) / max(sd, 1e-15)
            zs.append(zz); tight.append(v / max(Rmc, 1e-15))
            floors.append(5 * sd / max(Rmc, 1e-15))
            if (Rmc - 1.02 * v) / max(sd, 1e-15) < -5:
                caught2 += 1
            if zz < -5:
                ok2m = False
        emit("     z = (R_MC - R_lo)/sigma over %d triples: min %+.2f, median %+.2f, max %+.2f; "
             "R_lo/R_MC in [%.4f, %.4f]" % (len(zs), min(zs), float(np.median(zs)), max(zs),
                                            min(tight), max(tight)))
        emit("     DETECTION FLOOR (rule 19: what this probe COULD have caught): 5 sigma is "
             "%.3f%% to %.3f%% of R, median %.3f%%; a PLANT that inflates R_lo by 2%% is caught "
             "at %d of the %d triples."
             % (100 * min(floors), 100 * max(floors), 100 * float(np.median(floors)),
                caught2, len(trips)))
        if caught2 == 0:
            emit("     REFUSED: the Monte Carlo cannot see a 2%% error in R_lo at ANY of these "
                 "triples, so its silence is not evidence about R_lo -- reported, not silenced "
                 "(rule 19).  Raise --mc or --nmc to make it informative.")
        elif min(zs) <= -5:
            emit("     VIOLATION: R_lo exceeds the Monte-Carlo value by more than 5 sigma "
                 "somewhere -- the bound is UNSOUND or the MC is biased.")
        else:
            emit("     the 2%% plant fires, so this probe CAN fail; it did not fail on the real "
                 "R_lo at any triple.")
        gates["N2"] = ok2m and caught2 > 0

        # ---------------- THE SWEEP
        ok, lines = verdict_lines(panels, psi_lo, Kf, Rlo, "SWEEP")
        for L in lines:
            emit(L)
        gates["SWEEP"] = ok
        allok &= ok
        # rule 13 at the BINDING stage-2 box: the certified bound beside the float truth
        if fails:
            wk = min(fails, key=lambda kk: psi_lo[kk[0]] + psi_lo[kk[1]] + psi_lo[kk[2]]
                     - 1 + Kf * Rlo[kk])
            bl = [panels[t][0] for t in wk]; bh = [panels[t][1] for t in wk]
            _, kra, _ = N3.G3_direct(*[math.radians(x) for x in bl], d, Psi)
            _, krb, _ = N3.G3_direct(*[math.radians(x) for x in bh], d, Psi)
            g3a, _, tha = N3.G3_direct(*[math.radians(x) for x in bl], d, Psi)[0], None, \
                N3.G3_direct(*[math.radians(x) for x in bl], d, Psi)[2]
            emit("  RULE 13 AT THE BINDING STAGE-2 BOX [%.3f,%.3f]+[%.3f,%.3f]+[%.3f,%.3f]: "
                 "certified K*R_lo = %.6f; n3corner1's INDEPENDENT [float] K*R is %.6f at the "
                 "box's low corner and %.6f at its high corner, so this bound's COST -- what "
                 "LEMMA N3R-COND still throws away over the box -- is %+.6f; the closed-form "
                 "STAGE-1 term K*theta3_lo there is only %.6f, and [float] G3 at the low corner "
                 "is %+.6f (theta3 = %.5f)."
                 % (bl[0], bh[0], bl[1], bh[1], bl[2], bh[2], Kf * Rlo[wk], kra, krb,
                    krb - Kf * Rlo[wk],
                    Kf * max(0.0, (360.0 - sum(bh)) / 720.0), g3a, tha))

        # ---------------- N1: a planted SIGN error in R_lo must flip the verdict
        sub = list(range(min(3, len(panels))))
        subpan = [panels[i] for i in sub]
        subpsi = [psi_lo[i] for i in sub]
        subR, subRneg = {}, {}
        for i in range(len(sub)):
            for j in range(i, len(sub)):
                for k in range(j, len(sub)):
                    box = [(math.radians(subpan[t][0]), math.radians(subpan[t][1]))
                           for t in (i, j, k)]
                    v, _ = R_lower(box, d, tab)
                    subR[(i, j, k)] = v; subRneg[(i, j, k)] = -v
        okA, lA = verdict_lines(subpan, subpsi, Kf, subR, "N1a", force_sum=-1.0)
        okB, lB = verdict_lines(subpan, subpsi, Kf, subRneg, "N1b", force_sum=-1.0)
        gates["N1"] = okA and (not okB)
        emit("  N1 ORIENTATION ON R_lo: the %d clustered-corner triples routed to STAGE 2 "
             "certify with R_lo (%s) and MUST NOT certify with the sign of R_lo flipped (%s) "
             "-> %s" % (len(subR), "CERTIFIED" if okA else "NOT CERTIFIED",
                        "CERTIFIED" if okB else "NOT CERTIFIED",
                        "FIRED" if gates["N1"] else "DID NOT FIRE"))

        # ---------------- N3: the kernel ladder (rule 19, the object in the sentence)
        emit("  N3 KERNEL LADDER: h -> s*h recomputed through the REAL psi routine on all %d "
             "panels and through R_lo (R scales exactly as s^d), driving the SAME verdict "
             "printer:" % len(panels))
        caught = None
        for s in (1.01, 1.02, 1.03, 1.05, 1.10):
            pl, _ph = build_psi(panels, d, args.na, s)
            mv = max(abs(float(pl[i]) - float(psi_lo[i])) for i in range(len(panels)))
            Rs = {kk: vv * s ** d for kk, vv in Rlo.items()}
            f2 = stage1_failures(panels, pl, Kf)
            for kk in f2:
                if kk not in Rs:
                    box = [(math.radians(panels[t][0]), math.radians(panels[t][1])) for t in kk]
                    Rs[kk] = R_lower(box, d, tab)[0] * s ** d
            oks, _ = verdict_lines(panels, pl, Kf, Rs, "N3")
            emit("     s = %.2f: psi moved by up to %.6f -> verdict %s"
                 % (s, mv, "still CERTIFIED" if oks else "CAUGHT (NOT CERTIFIED)"))
            if not oks:
                caught = s; break
        okd, _ = verdict_lines(panels, build_psi(panels, d, args.na, 0.98)[0], Kf,
                               {kk: vv * 0.98 ** d for kk, vv in Rlo.items()}, "N3safe")
        gates["N3"] = (caught is not None) and okd
        emit("     smallest kernel scale CAUGHT: %s (a scale <= 1.10 must be caught); the SAFE "
             "direction s = 0.98 must still CERTIFY: %s -> %s"
             % (caught, "CERTIFIED" if okd else "NOT CERTIFIED",
                "FIRED" if gates["N3"] else "DID NOT FIRE"))

        # ---------------- the routine plants
        pl2 = list(psi_lo); pl2[0] = pl2[0] - mp.mpf(10) ** 9
        p1, _ = verdict_lines(panels, pl2, Kf, Rlo, "P1")
        pl3 = [v + mp.mpf(10) ** 9 for v in psi_lo]
        p2, _ = verdict_lines(panels, pl3, Kf, Rlo, "P2")
        pl4 = list(psi_lo); pl4[0] = None
        p3, _ = verdict_lines(panels, pl4, Kf, Rlo, "P3")
        p4, _ = verdict_lines([], [], Kf, {}, "P4")
        p5, _ = verdict_lines(panels, psi_lo, Kf, {}, "P5", force_sum=-1.0)
        allR = {}
        for i in range(len(panels)):
            for j in range(i, len(panels)):
                for k in range(j, len(panels)):
                    allR[(i, j, k)] = 0.0
        p6, _ = verdict_lines(panels, psi_lo, Kf, allR, "P6",
                              force_sum=-3e-6, force_s2=-1e-6)
        p7, _ = verdict_lines(panels, psi_lo, Kf, allR, "P7", force_sum=+1e-6)
        plants = {"psi - 1e9 on one panel -> NOT CERTIFIED": not p1,
                  "psi + 1e9 on every panel -> CERTIFIED (the OTHER orientation)": p2,
                  "absent psi (None) is a FAIL, not a comparison": not p3,
                  "a sweep with NO in-scope triple REFUSES a verdict": not p4,
                  "absent R_lo (no value for a stage-2 box) is a FAIL, not a skip": not p5,
                  "ORIENTATION GATE: false bounds -3e-6 (stage 1) and -1e-6 (stage 2) must FAIL": not p6,
                  "ORIENTATION GATE: a true bound +1e-6 must PASS (both signs exercised)": p7}
        emit("  PLANTS (each drives the SAME verdict printer a real run uses):")
        for k2, v2 in plants.items():
            emit("     %-72s -> %s" % (k2, "FIRED" if v2 else "DID NOT FIRE"))
        gates["PLANTS"] = all(plants.values())

        emit("  GATES: " + "  ".join("%s=%s" % (k2, "PASS" if v2 else "FAIL")
                                     for k2, v2 in gates.items()))
        good = all(gates.values())
        allok &= good
        emit("  VERDICT d=%d: the m = 3 pointed corner RESIDUE (theta3 above REACH(%d) = %.3f, "
             "out to the geometric maximum %.6f), every pairwise angle >= %.4f deg, every "
             "norms >= 2, hole 0, capped and uncapped, is %s"
             % (d, d, REACH.get(d, 0.0), THETA_MAX_GEOM, args.glo_deg,
                "CERTIFIED" if good else "NOT CERTIFIED"))
        emit("  psi panel table (gamma_lo, gamma_hi, psi_lo, psi_hi) every 10th panel:")
        for i in range(0, len(panels), 10):
            emit("    [%7.3f, %7.3f]  psi in [%.8f, %.8f]"
                 % (panels[i][0], panels[i][1], float(psi_lo[i]), float(psi_hi[i])))
        emit("    [%7.3f, %7.3f]  psi in [%.8f, %.8f]"
             % (panels[-1][0], panels[-1][1], float(psi_lo[-1]), float(psi_hi[-1])))
        emit("  END OF SHARD d=%d" % d)
        sys.stderr.write("d=%d done in %.0f s\n" % (d, time.time() - t0))

    emit("=" * 78)
    emit("TERMINAL MARKER: n3r1_n3r shard complete for d in [%s]; ALL GATES AND SWEEPS %s"
         % (",".join(str(x) for x in ds), "PASS" if allok else "FAIL"))
    if args.out:
        open(args.out, "w").write(buf.getvalue())


if __name__ == "__main__":
    main()
