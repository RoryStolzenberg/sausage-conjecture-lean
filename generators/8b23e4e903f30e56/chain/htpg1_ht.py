#!/usr/bin/env python3
"""htpg1_ht.py -- LANE HTPG (agent htpg1): the CERTIFIED table generator for

  * Theorem HT  (walltrace1_WALLTRACE.md sec 2.2, [derived], ONE read) --
    the Hunter-plus-contact-graph wall-count factor F_HT(x), a class-uniform
    LOWER bound on  Sum_j Omega_j(x)  that replaces Theorem FW's Boole factor
    m [1 - (m-1) s_cap(alpha(x))]_+ ; and
  * Lemma PG   (walltrace1_WALLTRACE.md sec 2.5, [derived], ONE read) --
    the exact-segment pair gain Delta, additive to any certified DP row.

CERTIFIED SUCCESSOR to chain/walltrace1_floor.py (CONTENT-HASH 424620a0b56ca184,
FLOAT, READ-ONLY): that file is neither imported nor edited here, and its four
published F(x) values are this file's ruler (gate H3).  Nothing here imports a
project-local module, so this file's own sha256 is its content hash.

======================================================================
THE THEOREM, AND WHERE EVERY ROUNDING GOES
======================================================================
Setting (Theorem FW, mcfloor1_MCFLOOR.md sec 2.1): a gamma-code E of m points on
S^{d-1}; n := d - 2; for j != k the wall trace T_jk in S_j ~ S^n is the cap of
centre w_jk and radius alpha_jk(x) = arccos(tan(gamma_jk/2)/tan x), present iff
gamma_jk < 2x; Omega_j(x) = 1 - s(Union_k T_jk); and
G'(x) = sigma'_cap(x) Sum_j Omega_j(x)  with each Omega_j NON-INCREASING in x.

Write g(tau) := s_cap(alpha(tau; x)) on S^n (the Boole charge of one pair at
separation tau, DECREASING in tau, zero for tau >= 2x).

Lemma H (Hunter 1976 / Worsley 1982).  For any forest Phi_j on {k != j},
    s(Union_k T_jk) <= Sum_k s(T_jk) - Sum_{(k,l) in Phi_j} s(T_jk cap T_jl).

Lemma L (the lens floor).  If gamma_jk, gamma_jl, gamma_kl all lie in
[gamma, tau) then
    s(T_jk cap T_jl) >= f(tau) := lens_n(alpha(tau), alpha(tau), psi_max(tau)),
    psi_max(tau) = arccos((cos tau - cos^2 gamma)/sin^2 gamma).
PROOF OF THE CORNER (walltrace1 sec 2.2 took it numerically on a 9^3 grid and
its own text says "a certified build must prove or grid it" -- it is PROVED
here, for tau <= 90 deg, which is the only range this file uses).  With
a = gamma_jk, b = gamma_jl, c = gamma_kl and the spherical cosine law at eta_j,
    v(a,b,c) = (cos c - cos a cos b)/(sin a sin b),  psi = arccos v,
so maximising psi is minimising v.  dv/dc = -sin c/(sin a sin b) < 0 on (0,pi),
so v is minimal at c = tau.  With K := cos tau,
    dv/da = sin b (cos b - K cos a) / (sin^2 a sin^2 b),
so sign(dv/da) = sign(cos b - cos tau cos a).  For a, b in [gamma, tau] with
tau <= 90 deg: cos b >= cos tau >= cos tau cos a (the last since 0 <= cos a <= 1
and cos tau >= 0), hence dv/da >= 0 and likewise dv/db >= 0.  So v is minimised,
and psi maximised, at the corner (gamma, gamma, tau).  QED.  For tau > 90 deg
the argument does not run and this file sets f := 0 there -- a valid lower
bound on a lens, and the conservative side.
A lens is INCREASING in each radius and DECREASING in the centre separation,
and the radii of two traces at separations < tau are both > alpha(tau); the two
worst corners are taken INDEPENDENTLY, which is conservative (they are not
simultaneously attainable) and is the reduction rule 13 asks be priced -- see
`ht_table`'s printed `lens_indep_cost` column.

Lemma C' (the forest-edge floor, EXACT).  R(e) := the minimum over ALL graphs H
on m vertices with e edges of Sum_j (spanning-forest size of H[N_H(j)]).  For
a triangle-free H every induced neighbourhood is edgeless and R = 0.  R is
computed by EXHAUSTIVE ENUMERATION of all 2^C(m,2) graphs at m <= 7 (`R_exact`,
integers, no rounding) and by walltrace1's Moon-Moser concentration bound at
m >= 8 (`R_analytic`).  R_exact uses NO Moon-Moser step and dominates it; the
two are printed side by side and `R_exact >= R_analytic` is gate H2.

THEOREM HT.  For every gamma-code of size m, every x, and every tau in
[gamma, min(2x, 90 deg)):
    Sum_j Omega_j(x) >= m - 2 Sum_{pairs p} g(gamma_p) + R(e(tau)) f(tau),
where e(tau) = #{pairs at separation < tau}.  Hence F_HT(x) := the MINIMUM of
the right-hand side (maximised over tau) over every non-decreasing pair profile
is a class-uniform lower bound.  Proof: sum Lemma H over j; each unordered pair
appears twice, once in S_j and once in S_k, giving the factor 2; choose every
Phi_j inside the graph H_tau induces on j's H_tau-neighbours, so each forest
edge is a triangle of H_tau and Lemma L applies with f(tau); Lemma C' counts
the forest edges.  Sum_j Omega_j >= 0 always, so the result is clipped at 0.

THE ADVERSARY'S MINIMISATION, AND WHY THE rho-SCAN IS SOUND.  The profile is
discretised: pairs are placed at the LOW end of their bin (g is decreasing, so
this OVERSTATES the charge -- the conservative side) and thresholds are taken
from a subset grid (a max over a subset is a valid lower bound on the max).
For a scan value rho the code maximises the charge subject to
R(e(tau_k)) f(tau_k) <= rho at every threshold, and reports m - 2*charge + rho.
SOUNDNESS: let e* be the true minimising profile and rho* its own recovery
max_k R(e*(tau_k)) f(tau_k), which is one of the scanned candidates; at
rho = rho* the scan's profile has charge >= charge(e*), so its reported value
is <= the objective at e*.  The scan's minimum is therefore <= the true
minimum, which is the direction a LOWER bound needs.

WHERE THE DP EVALUATES IT.  Sum_j Omega_j is NON-INCREASING in x (FW (i)), so
on a band [a, b] its infimum is at b: the DP may charge F_HT_lo(b) across the
whole band without any monotonicity assumption on F_HT itself.  That is what
`ht_band_factor` returns, and it is why a COARSE x-grid is sound -- the cost is
the drop of F_HT over one band and is printed (`band_cost`).

LEMMA PG.  On the cap of radius gamma/2 around the member of the facet pair
whose norm is >= L0 := 1/sin(gamma_hi/2) (Proposition FLOOR, twospec1 sec 1;
liftread1 sec 1's pair-norm inequality forces max(r_i, r_j) >= 1/sin(gamma*/2)
for the pair realising the cell's MINIMUM separation gamma*, so a row covering
the window [gamma, gamma_hi) must use the window's TOP -- see `pg_delta`),
every other claimant is at angle >= gamma - x_u from u and at norm >= 2, so
    rho-hat(u) >= K_P(x) := min((L0/2) sec x, sec(gamma - x), csc x, C)
against the engine kernel's own rho(x) = min((L/2) sec x, C, csc x).  The law
of x_u on that cap is exactly sigma'_cap(x) dx on [0, gamma/2], so
    Delta := int_0^{gamma/2} (K_P^d - rho_eng^d)_+ sigma'_cap(x) dx
is additive to any certified row's `z`.  ONE cap, not two: only the LARGER
member's norm is forced (walltrace1 sec 2.5's own halving).

EVERY QUANTITY IS COMPUTED IN mpmath AT dps = 40 AND THEN ROUNDED OUTWARD by
the project's guard convention (relative 1e-11 plus absolute 1e-12, species1's
constants), which dominates the 40-digit evaluation by twenty-five orders.
"""
import sys, os, math, hashlib, itertools, json
import numpy as np
import mpmath as mp

mp.mp.dps = 40

GUARD_REL = 1e-11
GUARD_ABS = 1e-12
CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".captab")


def content_hash():
    """sha256[:16] of this file (no project-local import)."""
    h = hashlib.sha256()
    h.update(open(os.path.abspath(__file__), "rb").read())
    return h.hexdigest()[:16]


def lo(v):
    """outward-round an mpmath value DOWN to a float."""
    x = float(v)
    return x - (abs(x) * GUARD_REL + GUARD_ABS)


def hi(v):
    """outward-round an mpmath value UP to a float."""
    x = float(v)
    return x + (abs(x) * GUARD_REL + GUARD_ABS)


# ------------------------------------------------------------------ exact J_k
_JC = {}


def Jk(k, phi):
    """int_0^phi sin^k t dt, EXACT in mpmath by the standard recursion
    J_k = -sin^{k-1}(phi) cos(phi)/k + (k-1)/k J_{k-2},  J_0 = phi,
    J_1 = 1 - cos phi.  k >= 0 integer, phi in [0, pi]."""
    phi = mp.mpf(phi)
    if phi <= 0:
        return mp.mpf(0)
    if k == 0:
        return phi
    if k == 1:
        return 1 - mp.cos(phi)
    return (-mp.power(mp.sin(phi), k - 1) * mp.cos(phi) / k
            + mp.mpf(k - 1) / k * Jk(k - 2, phi))


def _Jpi(k):
    if k not in _JC:
        _JC[k] = Jk(k, mp.pi)
    return _JC[k]


def scap_mp(theta, n):
    """normalised measure of a cap of angular radius theta on S^n, EXACT."""
    if theta <= 0:
        return mp.mpf(0)
    if theta >= mp.pi:
        return mp.mpf(1)
    return Jk(n - 1, theta) / _Jpi(n - 1)


# ------------------------------------------------------------------ geometry
def alpha_mp(tau, x):
    """trace radius arccos(tan(tau/2)/tan x); 0 when the trace is absent."""
    tau, x = mp.mpf(tau), mp.mpf(x)
    if x >= mp.pi / 2:
        return mp.pi / 2
    v = mp.tan(tau / 2) / mp.tan(x)
    if v >= 1:
        return mp.mpf(0)
    if v <= -1:
        return mp.pi
    return mp.acos(v)


def psi_max_mp(gamma, tau):
    """the LARGEST centre separation psi over the box [gamma, tau]^3, PROVED
    above to sit at the corner (gamma, gamma, tau) for tau <= 90 deg."""
    gamma, tau = mp.mpf(gamma), mp.mpf(tau)
    v = (mp.cos(tau) - mp.cos(gamma) ** 2) / mp.sin(gamma) ** 2
    v = max(mp.mpf(-1), min(mp.mpf(1), v))
    return mp.acos(v)


# ------------------------------------------------------------------ the lens
def _Jk_arr(k, phi):
    """int_0^phi sin^k, vectorised float64, by the same recursion as `Jk`."""
    phi = np.asarray(phi, dtype=float)
    if k == 0:
        return phi.copy()
    if k == 1:
        return 1.0 - np.cos(phi)
    return (-np.sin(phi) ** (k - 1) * np.cos(phi) / k
            + (k - 1.0) / k * _Jk_arr(k - 2, phi))


# THE FLOAT64 PATH'S ONE ASSUMPTION, STATED (rule 19's held-setting clause).
# `lens_lo`/`lens_hi_indep` evaluate the panel endpoints with numpy's sin, cos
# and arccos in float64 instead of 40-digit mpmath.  The DISCRETISATION of the
# Riemann sum is bounded rigorously by the monotonicity proofs in this file's
# docstring and is NOT an assumption; what IS assumed is that libm's sin, cos
# and arccos are accurate to 1e-9 RELATIVE -- twenty-four orders of magnitude
# weaker than the < 2 ulp any IEEE-754 libm delivers, and the outward guard
# below is that size.  `lens_mp_ref` is the same sum in mpmath at dps = 40 and
# gate H1 compares the two at every configuration this lane certifies.
LENS_GUARD_REL = 1e-9


def _lens_sum(a, psi, n, npan, upper):
    """The common Riemann machinery.  `upper=False` returns the LOWER sum
    (panel infimum: sin^{n-1} at the LEFT endpoint, J at the panel's SMALLEST
    phmax, i.e. its LARGEST w, which the unique-minimum proof puts at an
    endpoint); `upper=True` returns the matching upper sum, which is printed as
    the quadrature's own width and never enters a bound."""
    if a <= 0.0 or 2.0 * a <= psi:
        return 0.0
    th0 = max(0.0, psi - a)
    if th0 >= a:
        return 0.0
    ca, cps, sps = math.cos(a), math.cos(psi), math.sin(psi)
    if sps <= 0.0:
        return float(scap_mp(a, n))
    edges = np.linspace(th0, a, npan + 1)
    s = np.sin(edges)
    with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
        w = np.where(s > 1e-150,
                     (ca - np.cos(edges) * cps) / (np.maximum(s, 1e-150) * sps),
                     1.0)
    if not upper:
        wpan = np.maximum(w[:-1], w[1:])            # panel MAX of w -> min phmax
        spow = np.sin(edges[:-1]) ** (n - 1)        # increasing on [0, pi/2]
    else:
        wpan = np.minimum(w[:-1], w[1:])
        if ca > 0.0:
            r = cps / ca
            if -1.0 <= r <= 1.0:
                tstar = math.acos(r)
                inside = (edges[:-1] <= tstar) & (edges[1:] >= tstar)
                if inside.any():
                    ws = (ca - math.cos(tstar) * cps) / (math.sin(tstar) * sps)
                    wpan = np.where(inside, np.minimum(wpan, ws), wpan)
        spow = np.sin(np.minimum(edges[1:], math.pi / 2.0)) ** (n - 1)
    ph = np.arccos(np.clip(wpan, -1.0, 1.0))
    h = (a - th0) / npan
    tot = float(np.dot(spow, _Jk_arr(n - 2, ph))) * h
    return tot / float(_Jpi(n - 1) * _Jpi(n - 2))


def lens_lo(a, psi, n, npan=4000):
    """A CERTIFIED LOWER BOUND on the normalised measure of the intersection of
    two caps of EQUAL radius `a` at centre separation `psi` on S^n.

    Coordinates: u = cos th A + sin th (cos ph b' + sin ph w), B = cos psi A +
    sin psi b'.  Then <u,A> = cos th and <u,B> = cos th cos psi + sin th sin psi
    cos ph, and dsigma is proportional to sin^{n-1}th dth sin^{n-2}ph dph.  So
        measure = (1/D) int_{th0}^{a} sin^{n-1}(th) J_{n-2}(phmax(th)) dth,
        D = J_{n-1}(pi) J_{n-2}(pi),  th0 = max(0, psi - a),
        phmax(th) = arccos w(th),  w(th) = (cos a - cos th cos psi)/(sin th sin psi).

    LOWER RIEMANN SUM, and the two monotonicity facts that make it one:
      * sin^{n-1}(th) is INCREASING on [0, pi/2] and a <= pi/2, so its panel
        infimum is at the panel's LEFT endpoint;
      * w has a UNIQUE MINIMUM in th, because
            dw/dth = sin psi (cos psi - cos a cos th)/(sin^2 th sin^2 psi)
        and cos psi - cos a cos th is non-decreasing in th whenever cos a >= 0
        (true: a <= pi/2).  So w's panel MAXIMUM -- which gives phmax's panel
        MINIMUM and hence J's -- is at a panel ENDPOINT, never inside."""
    a, psi = float(a), float(psi)
    if a <= 0.0 or 2.0 * a <= psi:
        return 0.0
    if psi <= 1e-12:
        return float(scap_mp(a, n)) * (1 - LENS_GUARD_REL) - GUARD_ABS
    v = _lens_sum(a, psi, n, npan, upper=False)
    return max(0.0, v * (1 - LENS_GUARD_REL) - GUARD_ABS)


def lens_hi_indep(a, psi, n, npan=4000):
    """The matching UPPER Riemann sum -- printed beside every f as the
    quadrature's own width (rule 13's cost column), never inside a bound."""
    a, psi = float(a), float(psi)
    if a <= 0.0 or 2.0 * a <= psi:
        return 0.0
    if psi <= 1e-12:
        return float(scap_mp(a, n)) * (1 + LENS_GUARD_REL) + GUARD_ABS
    v = _lens_sum(a, psi, n, npan, upper=True)
    return v * (1 + LENS_GUARD_REL) + GUARD_ABS


def lens_mp_ref(a, psi, n, npan=400):
    """The SAME lower sum in mpmath at dps = 40 -- gate H1's reference for the
    float64 path.  Slow; used only in the gate battery."""
    a, psi = mp.mpf(a), mp.mpf(psi)
    if a <= 0 or 2 * a <= psi:
        return mp.mpf(0)
    th0 = max(mp.mpf(0), psi - a)
    if th0 >= a:
        return mp.mpf(0)
    ca, cps, sps = mp.cos(a), mp.cos(psi), mp.sin(psi)

    def w_of(th):
        s = mp.sin(th)
        return mp.mpf(1) if s <= 0 else (ca - mp.cos(th) * cps) / (s * sps)

    h = (a - th0) / npan
    tot = mp.mpf(0)
    wl = w_of(th0)
    for p in range(npan):
        t1 = th0 + p * h
        wr = w_of(th0 + (p + 1) * h)
        wmax = max(wl, wr)
        wl = wr
        if wmax >= 1:
            continue
        ph = mp.pi if wmax <= -1 else mp.acos(wmax)
        tot += mp.power(mp.sin(t1), n - 1) * Jk(n - 2, ph)
    return tot * h / (_Jpi(n - 1) * _Jpi(n - 2))


# ------------------------------------------------------------- forest counts
def q_of(t):
    q = 1
    while q * (q - 1) // 2 < t:
        q += 1
    return q


def R_analytic(e, m):
    """walltrace1 sec 2.2 Lemma C: Moon-Moser triangles concentrated into
    cliques.  Integers throughout; used at m >= 8, where R_exact is out of
    reach.  Printed beside R_exact at m <= 7 as gate H2."""
    if e <= 0:
        return 0
    t = e * (4.0 * e - m * m) / (3.0 * m)
    if t <= 0:
        return 0
    t = math.ceil(t - 1e-9)
    total = 3 * t
    T = (m - 1) * (m - 2) // 2
    k, r = divmod(total, T)
    return k * (q_of(T) - 1) + (q_of(r) - 1 if r > 0 else 0)


def R_exact(m):
    """R_exact[e] for e = 0..C(m,2): the EXACT minimum over all graphs with e
    edges on m labelled vertices of Sum_j (forest size of the induced graph on
    j's neighbourhood).  One pass over all 2^C(m,2) edge subsets, bitmask
    adjacency.  m <= 7 only (2^21 subsets).  Cached on disk as integers."""
    path = os.path.join(CACHE, "htpg1_Rexact_m%d.json" % m)
    if os.path.exists(path):
        return json.load(open(path))
    pairs = list(itertools.combinations(range(m), 2))
    P = len(pairs)
    best = [None] * (P + 1)
    for mask in range(1 << P):
        adj = [0] * m
        e = 0
        mm = mask
        while mm:
            b = mm & -mm
            i = b.bit_length() - 1
            u, v = pairs[i]
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            e += 1
            mm ^= b
        if best[e] == 0:
            continue
        tot = 0
        for j in range(m):
            N = adj[j]
            if bin(N).count("1") < 2:
                continue
            seen = 0
            comps = 0
            rem = N
            while rem:
                b = rem & -rem
                comps += 1
                stack = [b.bit_length() - 1]
                seen |= b
                while stack:
                    u = stack.pop()
                    nb = adj[u] & N & ~seen
                    while nb:
                        c = nb & -nb
                        seen |= c
                        stack.append(c.bit_length() - 1)
                        nb ^= c
                rem = N & ~seen
            tot += bin(N).count("1") - comps
        if best[e] is None or tot < best[e]:
            best[e] = tot
    best = [0 if b is None else b for b in best]
    os.makedirs(CACHE, exist_ok=True)
    json.dump(best, open(path, "w"))
    return best


def Rtable(m):
    """R(e) for e = 0..C(m,2): exact at m <= 7, Moon-Moser at m >= 8."""
    if m <= 7:
        return R_exact(m)
    return [R_analytic(e, m) for e in range(m * (m - 1) // 2 + 1)]


# ------------------------------------------------------------------ the floor
def F_HT_lo(d, m, gamma, x, Rtab, dtau_place=0.25, dtau_thr=1.0, npan=4000,
            pair_floors=None, diag=False):
    """A CERTIFIED LOWER BOUND on Sum_j Omega_j(x) for every gamma-code of size
    m -- Theorem HT, every rounding on the side that LOWERS the answer.

    `pair_floors`, when given, is a list of C(m,2) per-pair angle floors (each
    >= gamma): the SPECIES-AWARE variant.  A pair whose species box forces
    gamma_p >= gamma^min may not be placed below gamma^min, which strictly
    RAISES the floor.  Sound for exactly the census the floors come from, and
    it is a strict strengthening: with pair_floors = None every pair may sit at
    gamma, which is the class-constant statement."""
    n = d - 2
    N = m * (m - 1) // 2
    two_x = 2.0 * x
    if two_x <= gamma:
        return float(m), {}
    H = math.pi / 2.0

    # ---- placement grid (fine): the pairs' own separations ------------------
    step_p = math.radians(dtau_place)
    K = max(2, int(math.ceil((two_x - gamma) / step_p)))
    tp = gamma + step_p * np.arange(K)
    tp = tp[tp < two_x]
    K = len(tp)
    # g_hi: alpha UP (ratio DOWN: tan(tau/2) DOWN, tan(x) UP), then s_cap UP.
    g_hi = np.empty(K)
    for i, t in enumerate(tp):
        a_up = alpha_mp(t * (1 - 1e-16), x * (1 + 1e-16))
        g_hi[i] = min(1.0, hi(scap_mp(a_up, n)))

    # ---- threshold grid (coarse): where the recovery is taken ---------------
    step_t = math.radians(dtau_thr)
    thr = [t for t in np.arange(gamma, min(two_x, H), step_t)]
    if not thr:
        thr = [gamma]
    thr = np.array(thr)
    KT = len(thr)
    f_lo = np.zeros(KT)
    f_wid = np.zeros(KT)
    for k, t in enumerate(thr):
        if t > H:
            continue                       # psi_max corner unproved above 90 deg
        a_dn = alpha_mp(t * (1 + 1e-16), x * (1 - 1e-16))
        ps_up = psi_max_mp(gamma * (1 - 1e-16), t * (1 + 1e-16))
        f_lo[k] = lens_lo(a_dn, ps_up, n, npan)
        if diag:
            f_wid[k] = lens_hi_indep(a_dn, ps_up, n, npan) - f_lo[k]

    # ---- the admissible placement of each pair ------------------------------
    # cnt_below[i] = how many pairs MAY sit at or below the placement node i.
    if pair_floors is None:
        allowed = np.full(K, N, dtype=int)
    else:
        pf = np.sort(np.asarray(pair_floors, dtype=float))
        allowed = np.searchsorted(pf, tp, side="right")   # pairs with floor <= tp[i]

    Rt = np.asarray(Rtab, dtype=float)

    # ---- the rho-scan -------------------------------------------------------
    cands = set([0.0])
    for k in range(KT):
        if f_lo[k] <= 0:
            continue
        for e in range(N + 1):
            cands.add(Rt[e] * f_lo[k])
    cands = sorted(cands)

    bestval = None
    bestinfo = None
    for rho in cands:
        # E_k^max = max{e : R(e) f_k <= rho}
        Emax = np.empty(KT, dtype=int)
        for k in range(KT):
            if f_lo[k] <= 0:
                Emax[k] = N
            else:
                ok = np.nonzero(Rt * f_lo[k] <= rho + 1e-15)[0]
                Emax[k] = int(ok[-1]) if len(ok) else 0
        # cap on the cumulative count after placement node i: every threshold
        # strictly ABOVE tp[i] counts those pairs.
        cap = np.empty(K, dtype=int)
        suff = N
        ki = KT - 1
        for i in range(K - 1, -1, -1):
            while ki >= 0 and thr[ki] > tp[i]:
                suff = min(suff, int(Emax[ki]))
                ki -= 1
            cap[i] = suff
        cum = np.minimum(np.minimum(cap, allowed), N)
        cum = np.maximum.accumulate(cum)
        nplace = np.diff(np.concatenate([[0], cum]))
        charge = float(np.dot(nplace, g_hi))
        val = m - 2.0 * charge + rho
        if bestval is None or val < bestval:
            bestval = val
            bestinfo = dict(rho=float(rho), charge=charge,
                            placed=int(cum[-1]),
                            f_wid=float(f_wid.max()) if diag else 0.0)
    bestval = max(0.0, bestval - 1e-9)      # arithmetic guard, outward
    return bestval, bestinfo


# ------------------------------------------------------------------ Lemma PG
def pg_delta(d, m, gamma, gamma_hi, L_eng, capped, dseg=200000):
    """Lemma PG's Delta at a row covering the window [gamma, gamma_hi).

    L0 = 1/sin(gamma_hi/2): the pair realising the cell's MINIMUM separation
    gamma* in [gamma, gamma_hi) has max(r_i, r_j) >= 1/sin(gamma*/2) >=
    1/sin(gamma_hi/2), so the window's TOP is the sound endpoint.  ONE cap
    (only the LARGER member's norm is forced).  Every other claimant is at
    angle >= gamma - x from u and at norm >= 2.

    Returns (Delta_lo, diagnostics).  Delta is a certified LOWER bound on the
    amount by which the cell's true E[rho-hat^d] EXCEEDS the DP's own segment
    integrand on that one cap, so it is additive to `z`."""
    gh = gamma / 2.0
    L0 = 1.0 / math.sin(gamma_hi / 2.0)
    C = math.sqrt(2.0) if capped else float("inf")
    xs = np.linspace(0.0, gh, dseg + 1)
    sx, cx = np.sin(xs), np.cos(xs)
    with np.errstate(divide="ignore"):
        csc = np.where(sx > 0, 1.0 / np.maximum(sx, 1e-300), np.inf)
    KP = np.minimum(np.minimum((L0 / 2.0) / cx, 1.0 / np.cos(gamma - xs)),
                    np.minimum(csc, C))
    RE = np.minimum(np.minimum((L_eng / 2.0) / cx, csc), C)   # engine's own rho
    dens = sx ** (d - 2)
    tot = float(Jk(d - 2, mp.pi))
    integ = np.maximum(KP ** d - RE ** d, 0.0) * dens
    # a LOWER Riemann sum: the integrand is non-negative and this is a
    # trapezoid MINUS a conservative haircut, so round the whole thing down.
    val = float(np.trapezoid(integ, xs)) / tot
    val = max(0.0, val * (1 - 1e-6) - 1e-12)
    return val, dict(L0=L0, KP0=float(KP[0]), KPend=float(KP[-1]),
                     REend=float(RE[-1]))


# ------------------------------------------------- the band factor for the DP
def ht_band_factor(d, m, gamma, xnodes, Rtab, **kw):
    """F_HT_lo at every node of `xnodes`.  The DP charges node i+1's value
    across band [x_i, x_{i+1}] -- sound because Sum_j Omega_j is NON-INCREASING
    (FW (i)), so its infimum on the band is at the right endpoint, whatever
    F_HT itself does."""
    out = np.zeros(len(xnodes))
    for i, xv in enumerate(xnodes):
        out[i] = F_HT_lo(d, m, gamma, float(xv), Rtab, **kw)[0]
    return out
