"""ajp1_measure.py -- the A_j MEASURE bound for the escaping residue.

Agent ajp1, 2026-08-08. Namespace chain/ajp1_*. Registered in
ENGINE-REGISTRY.md at b8a07b5 before first write (rule 12).

THE OBJECT (ETH26-FRUNG-notes.md READ-THIS-FIRST, PROVER26-HANDOFF.md §2).
An admissible cell is a finite unit-ball packing {y_j}, |y_j| >= 2, pairwise
|y_j - y_l| >= 2, 0 in conv{yhat_j}.  Inverted variables z_j = 2 y_j/|y_j|^2,
t_j = |z_j| = 2/L_j, S(u) = max_j <u,z_j>, j* the argmax, and

    F = 1/max(S, sin phi_{j*}),   (F)  E_u[F^d] >= 2/K(d),  K(d) = kappa_d/kappa_{d-1}.

A_j = {u : j = argmax} is a spherical polytope; cap_j is its inscribed cap,
of angular radius Phi_j, and m_res = 1 - sum_j sigma(cap_j).

THE MISSING CERTIFICATE, which this file supplies:

    sum_j int_{A_j \ cap_j} F^d  >=  c * m_res,
    c required = (2/K(d) - sum_j int_{cap_j} F^d) / m_res.

ETH26 §6.2 states why no pointwise floor can give it: A_j is contained in
{phi_j <= Psi_j} and there F >= 1/max(t_j, sin Psi_j), which at t_j = 1 -- the
whole dense band -- is F >= 1 and worth nothing.

THE MECHANISM.  On A_j the kernel is exactly a radial function about zhat_j,

    F = h_t(phi_j) := 1/max(t_j cos phi_j, sin phi_j)          (ETH26 §3a)

so the integral over A_j \ cap_j is the integral of a radial function over a
set of known measure containing a known cap.  Two elementary ingredients:

  (R) CAP REARRANGEMENT.  Let E in S^{d-1} with cap(v,Phi) subset E, |E| = a,
      and let g be non-decreasing on the angles E attains.  Then
          int_{E \ cap(v,Phi)} g(angle(u,v)) dsigma
              >= int_{cap(v,rho) \ cap(v,Phi)} g dsigma,   sigma_cap(rho) = a.
      Proof: both regions have equal measure; on E'\C' the angle is >= rho so
      g >= g(rho), on C'\E' the angle is <= rho so g <= g(rho), and the two
      set differences have equal measure.  Four lines, no convexity, every d.

  (M) A NON-DECREASING MINORANT.  h_t rises on [0, arctan t] and falls after,
      so (R) is applied not to h_t^d but to its largest non-decreasing minorant
      on [Phi_j, Psi_j],
          psi(phi) = min( h_t(min(phi, arctan t))^d , h_t(Psi_j)^d ).
      This is where the CIRCUMRADIUS Psi_j enters -- i.e. exactly the
      "knows that A_j does not reach phi_j = 90 deg" that ETH26 §6.2 asks for.
      Without it the largest non-decreasing minorant on [Phi, 90deg] is the
      constant 1 and the bound degenerates to (CAP+).

The per-cell bound is then

    LAMBDA(d, t, Phi, Psi, a) = int_{Phi}^{rho(a)} psi dsigma_cap,
                                sigma_cap(rho(a)) = a,

and it is EXACT (equality) iff A_j is itself a cap -- which is why rule 13
applies to it and why every driver here prints the REDUCTION COST, the gap
between LAMBDA and the true integral, at every configuration reported.

Closed forms used, both re-derived here and checked against quadrature:
    int_{phi<=beta} h_t^d dsigma = (1/K)[1/t - ((d-1)/d) cot beta],  beta >= arctan t
                                 = tan^{d-1}(beta) / (d K t^d),      beta <= arctan t
(eth24_capform's cap identity; the second branch specialises at d=5,t=1 to
(3/16) tan^4 beta, which is the antiderivative the D5 shell driver uses.)
"""

import numpy as np
import mpmath as mp

mp.mp.dps = 40

# ---------------------------------------------------------------- basics


def kappa(d):
    """Volume of the unit ball in R^d."""
    return mp.pi ** (mp.mpf(d) / 2) / mp.gamma(mp.mpf(d) / 2 + 1)


def Kd(d):
    """K(d) = kappa_d / kappa_{d-1}."""
    return kappa(d) / kappa(d - 1)


def target(d):
    """2/K(d) -- the (F) rung's target.  1.875 exactly at d = 5."""
    return 2 / Kd(d)


def _cap_raw(d, r):
    """int_0^r sin^{d-2}(x) dx."""
    return mp.quad(lambda x: mp.sin(x) ** (d - 2), [0, r])


def sigma_cap(d, r):
    """Normalised measure of a spherical cap of angular radius r in S^{d-1}.

    Closed form via the regularised incomplete beta:
    sigma_cap(r) = (1/2) I_{sin^2 r}((d-1)/2, 1/2) for r <= pi/2, and
    1 - sigma_cap(pi - r) above.  sigma_cap_quad() is the same by quadrature."""
    r = mp.mpf(r)
    if r <= 0:
        return mp.mpf(0)
    if r >= mp.pi:
        return mp.mpf(1)
    if r > mp.pi / 2:
        return 1 - sigma_cap(d, mp.pi - r)
    x = mp.sin(r) ** 2
    return mp.betainc(mp.mpf(d - 1) / 2, mp.mpf(1) / 2, 0, x, regularized=True) / 2


def sigma_cap_quad(d, r):
    """The same cap measure by direct quadrature -- an independent ruler."""
    if r <= 0:
        return mp.mpf(0)
    if r >= mp.pi:
        return mp.mpf(1)
    return _cap_raw(d, r) / _cap_raw(d, mp.pi)


def sigma_cap_inv(d, a):
    """Angular radius of the cap of measure a."""
    a = mp.mpf(a)
    if a <= 0:
        return mp.mpf(0)
    if a >= 1:
        return mp.pi
    return mp.findroot(lambda r: sigma_cap(d, r) - a, mp.pi / 4,
                       solver='bisect', tol=mp.mpf(10) ** (-30),
                       maxsteps=400, verify=False) if False else _bisect_cap(d, a)


def _bisect_cap(d, a):
    lo, hi = mp.mpf(0), mp.pi
    for _ in range(200):
        mid = (lo + hi) / 2
        if sigma_cap(d, mid) < a:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def h(t, phi):
    """The one-neighbour kernel on A_j:  F = 1/max(t cos phi, sin phi)."""
    return 1 / max(t * mp.cos(phi), mp.sin(phi))


# ------------------------------------------------- the cap identity (CAP)


def cap_int_closed(d, t, beta):
    """int_{phi <= beta} h_t(phi)^d dsigma, closed form (eth24_capform)."""
    t, beta = mp.mpf(t), mp.mpf(beta)
    K = Kd(d)
    if beta <= mp.atan(t):
        return mp.tan(beta) ** (d - 1) / (d * K * t ** d)
    return (1 / t - mp.mpf(d - 1) / d / mp.tan(beta)) / K


def cap_int_quad(d, t, beta):
    """The same integral by direct quadrature -- an independent ruler."""
    t, beta = mp.mpf(t), mp.mpf(beta)
    norm = _cap_raw(d, mp.pi)
    f = lambda x: h(t, x) ** d * mp.sin(x) ** (d - 2)
    br = sorted({0, float(min(beta, mp.atan(t))), float(beta)})
    return mp.quad(f, br) / norm


# --------------------------------------------------- the measure bound


def minorant(d, t, Psi):
    """psi(phi): the largest non-decreasing minorant of h_t^d on [0, Psi]."""
    t, Psi = mp.mpf(t), mp.mpf(Psi)
    beta = mp.atan(t)
    cap_val = h(t, Psi) ** d if Psi > beta else None

    def psi(phi):
        v = h(t, min(phi, beta)) ** d
        return v if cap_val is None else min(v, cap_val)

    return psi


def Lambda(d, t, Phi, Psi, a, return_parts=False):
    """Lower bound on int_{A_j \\ cap_j} h_t(phi_j)^d dsigma.

    d    ambient dimension (sphere S^{d-1})
    t    t_j = 2/L_j in (0,1]
    Phi  inradius of A_j about zhat_j (cap_j's angular radius); 0 if none
    Psi  an UPPER BOUND on the circumradius of A_j about zhat_j
    a    |A_j|, the normalised measure of the argmax cell

    Requires cap(Phi) subset A_j subset cap(Psi), hence
    sigma_cap(Phi) <= a <= sigma_cap(Psi).
    """
    t, Phi, Psi, a = mp.mpf(t), mp.mpf(Phi), mp.mpf(Psi), mp.mpf(a)
    sPhi = sigma_cap(d, Phi)
    if a <= sPhi:                      # degenerate: no residue in this cell
        return (mp.mpf(0), mp.mpf(0)) if return_parts else mp.mpf(0)
    rho = _bisect_cap(d, a)            # equivalent-cap radius; rho <= Psi
    psi = minorant(d, t, Psi)
    norm = _cap_raw(d, mp.pi)
    beta = mp.atan(t)
    # Break the quadrature at beta and at the minorant's level crossing.
    # The break points MUST stay mpf: an earlier version rounded them to float
    # to build the list, and mp.quad then silently dropped an endpoint that
    # compared below Phi, returning 0.  That bug was caught by Lambda_closed
    # disagreeing with this routine -- the rule-7 pair doing its job.
    pts = [Phi]
    if Phi < beta < rho:
        pts.append(beta)
    cc = max(t * mp.cos(Psi), mp.sin(Psi)) / t
    if Psi > beta and cc < 1:
        phi_c = mp.acos(cc)
        if Phi < phi_c < rho:
            pts.append(phi_c)
    pts.append(rho)
    pts = sorted(set(pts))
    val = mp.quad(lambda x: psi(x) * mp.sin(x) ** (d - 2), pts) / norm
    if return_parts:
        return val, rho
    return val


# --------------------------------------------- assembled configuration bound


def Lambda_closed(d, t, Phi, Psi, a):
    """Lambda in CLOSED FORM -- no quadrature anywhere.

    The minorant psi is h_t^d on [0, phi_c] and the constant h_t(Psi)^d above
    it, where phi_c <= arctan t is the point at which the rising branch of
    h_t^d reaches that constant.  Both pieces integrate in closed form: the
    first is the cap identity, the second is a constant times a cap measure.
    Kept alongside Lambda() (which quadratures the same object) so the two are
    a rule-7 pair -- an exact antiderivative against a numerical integral."""
    t, Phi, Psi, a = mp.mpf(t), mp.mpf(Phi), mp.mpf(Psi), mp.mpf(a)
    sPhi = sigma_cap(d, Phi)
    if a <= sPhi:
        return mp.mpf(0)
    rho = _bisect_cap(d, a)
    beta = mp.atan(t)
    if Psi <= beta:                       # h_t still rising at the far edge
        return cap_int_closed(d, t, rho) - cap_int_closed(d, t, Phi)
    ceil = h(t, Psi) ** d                 # the minorant's flat level
    cc = max(t * mp.cos(Psi), mp.sin(Psi)) / t     # cos of the crossing angle
    if cc >= 1:                           # crossing below Phi: minorant flat throughout
        return ceil * (a - sPhi)
    phi_c = mp.acos(cc)
    if rho <= phi_c:
        return cap_int_closed(d, t, rho) - cap_int_closed(d, t, Phi)
    lo = max(Phi, phi_c)
    rise = (cap_int_closed(d, t, lo) - cap_int_closed(d, t, Phi)) if lo > Phi else mp.mpf(0)
    return rise + ceil * (a - sigma_cap(d, lo))


def circumradius_all(Z, tol=1e-10, chunk=200000, only=None):
    """Psi_j for every j, by vectorised extreme-ray enumeration.  See
    circumradius() for the argument that the minimum of a nonnegative linear
    functional over a cone section is attained at an extreme ray."""
    from itertools import combinations
    Z = np.asarray(Z, float)
    m, d = Z.shape
    out = np.full(m, np.pi / 2)
    for j in (range(m) if only is None else only):
        v = Z[j] / np.linalg.norm(Z[j])
        W = np.array([Z[j] - Z[l] for l in range(m) if l != j])
        W = W[np.linalg.norm(W, axis=1) > 1e-12]
        if len(W) < d - 1:
            out[j] = np.pi / 2
            continue
        idx = np.array(list(combinations(range(len(W)), d - 1)), dtype=np.int64)
        best = 1.0
        for s in range(0, len(idx), chunk):
            blk = idx[s:s + chunk]
            A = W[blk]                                  # (C, d-1, d)
            sv = np.linalg.svd(A, compute_uv=True)
            U = sv[2][:, -1, :]                         # (C, d) null directions
            nondeg = sv[1][:, -1] > 1e-9
            M = W @ U.T                                 # (nW, C)
            g = U @ v                                   # (C,)
            for sgn in (1.0, -1.0):
                ok = (sgn * M).min(axis=0) >= -tol
                ok &= nondeg
                if ok.any():
                    best = min(best, float((sgn * g)[ok].min()))
        out[j] = float(np.arccos(np.clip(best, -1.0, 1.0)))
    return out


def assemble(d, cells):
    """Assemble the (F)-rung lower bound from per-cell data.

    cells: list of dicts with keys t, Phi, Psi, a  (a = |A_j|, sum_j a = 1).

    Returns a dict with, in target-normalised and absolute units:
      cap_int   sum_j int_{cap_j} F^d
      resid     sum_j LAMBDA_j                (the new term)
      capplus   sum_j int_{cap_j} F^d + m_res (the (CAP+) baseline it beats)
      bound     cap_int + resid
      c_bound   resid / m_res                 (the c the certificate delivers)
      c_req     (target - cap_int) / m_res    (the c the obligation needs)
    """
    tgt = target(d)
    cap_tot = mp.mpf(0)
    res_tot = mp.mpf(0)
    m_res = mp.mpf(1)
    memo = {}
    for c in cells:
        Phi = mp.mpf(c['Phi'])
        if Phi > 0:
            cap_tot += cap_int_closed(d, c['t'], Phi)
            m_res -= sigma_cap(d, Phi)
        key = (float(c['t']), float(Phi), float(c['Psi']), float(c['a']))
        if key not in memo:
            memo[key] = Lambda_closed(d, c['t'], Phi, c['Psi'], c['a'])
        res_tot += memo[key]
    out = dict(target=tgt, cap_int=cap_tot, resid=res_tot, m_res=m_res,
               capplus=cap_tot + m_res, bound=cap_tot + res_tot)
    out['c_bound'] = res_tot / m_res if m_res > 0 else mp.inf
    out['c_req'] = (tgt - cap_tot) / m_res if m_res > 0 else mp.mpf(0)
    out['ratio'] = out['bound'] / tgt
    out['capplus_ratio'] = out['capplus'] / tgt
    return out


# ------------------------------------------------------ configuration side


def inradius_cap(Z):
    """Phi_j for every claimant, from the packing geometry (ETH26 §3a(ii)):
    sin Phi_j = min_{l != j} <zhat_j, (z_j - z_l)/|z_j - z_l|>.
    Returns radians; negative entries mean the claimant owns no cap."""
    Z = np.asarray(Z, float)
    m = len(Z)
    t = np.linalg.norm(Z, axis=1)
    Zh = Z / t[:, None]
    out = np.empty(m)
    for j in range(m):
        w = Z[j] - Z                       # rows j - l
        nw = np.linalg.norm(w, axis=1)
        s = np.full(m, np.inf)
        ok = nw > 1e-14
        s[ok] = (w[ok] @ Zh[j]) / nw[ok]
        s[j] = np.inf
        out[j] = np.arcsin(np.clip(s.min(), -1.0, 1.0))
    return out


def cell_measures(Z, n=400000, seed=0):
    """|A_j| for every claimant, by Monte Carlo on the sphere.

    Monte Carlo makes these ESTIMATES, not bounds; the drivers that need a
    certificate use exact measures (symmetry) or an interval.  Returns
    (a, se) with se the binomial standard error."""
    Z = np.asarray(Z, float)
    d = Z.shape[1]
    rng = np.random.default_rng(seed)
    U = rng.standard_normal((n, d))
    U /= np.linalg.norm(U, axis=1)[:, None]
    j = np.argmax(U @ Z.T, axis=1)
    a = np.bincount(j, minlength=len(Z)) / n
    return a, np.sqrt(a * (1 - a) / n)


def circumradius(Z, j, tol=1e-12):
    """EXACT circumradius of A_j about zhat_j, by extreme-ray enumeration.

    A_j = {u : <u, z_j - z_l> >= 0 for all l}, a polyhedral cone section; a
    linear functional that is >= 0 on it attains its minimum at an extreme
    ray, so max_{u in A_j} angle(u, zhat_j) is attained at one.  Extreme rays
    come from (d-1)-subsets of the constraint normals.  Exact for d = 5 at the
    sizes used here; returns pi/2 if enumeration finds nothing (vacuous but
    sound: A_j is always inside the hemisphere about zhat_j)."""
    from itertools import combinations
    Z = np.asarray(Z, float)
    d = Z.shape[1]
    v = Z[j] / np.linalg.norm(Z[j])
    W = np.array([Z[j] - Z[l] for l in range(len(Z)) if l != j])
    W = W[np.linalg.norm(W, axis=1) > 1e-12]
    best = 1.0
    idx = range(len(W))
    for S in combinations(idx, d - 1):
        A = W[list(S)]
        _, s, Vt = np.linalg.svd(A)
        if s[-1] < 1e-9:                   # degenerate subset
            continue
        u = Vt[-1]
        for sgn in (1.0, -1.0):
            uu = sgn * u
            if (W @ uu).min() >= -tol:
                best = min(best, float(uu @ v))
    return float(np.arccos(np.clip(best, -1.0, 1.0)))


def true_residue(Z, n=2000000, seed=1, Phi=None):
    """Monte Carlo truth: (E[F^d], sum_j int_{cap_j} F^d, sum_j int_{A_j\\cap_j} F^d,
    m_res).  Used only as a RULER and to price the reduction (rule 13)."""
    Z = np.asarray(Z, float)
    d = Z.shape[1]
    if Phi is None:
        Phi = inradius_cap(Z)
    rng = np.random.default_rng(seed)
    Ef = 0.0
    Ecap = 0.0
    Eres = 0.0
    mres = 0.0
    done = 0
    chunk = 250000
    while done < n:
        k = min(chunk, n - done)
        U = rng.standard_normal((k, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        P = U @ Z.T
        j = np.argmax(P, axis=1)
        S = P[np.arange(k), j]
        tj = np.linalg.norm(Z, axis=1)[j]
        cosphi = np.clip(S / tj, -1, 1)
        sinphi = np.sqrt(np.maximum(0.0, 1 - cosphi ** 2))
        F = 1.0 / np.maximum(S, sinphi)
        Fd = F ** d
        incap = np.arccos(cosphi) <= np.maximum(Phi[j], 0.0)
        Ef += Fd.sum()
        Ecap += Fd[incap].sum()
        Eres += Fd[~incap].sum()
        mres += (~incap).sum()
        done += k
    return Ef / n, Ecap / n, Eres / n, mres / n
