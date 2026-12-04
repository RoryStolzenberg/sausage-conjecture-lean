"""The per-neighbour closed form for the F rung, and its verification.

DECOMPOSITION BY ARGMAX.  A_j := {u : j = argmax_l <u,z_l>} is the radial
projection of the facet the neighbour j contributes to the Dirichlet cell, and
the A_j partition the sphere.  On A_j the kernel is a ONE-NEIGHBOUR function,

    F = 1/max(t_j cos phi_j, sin phi_j),   phi_j = angle(u, yhat_j),

so  E[F^d] = sum_j I_j,  I_j = int_{A_j} F^d dsigma,  sum_j sigma(A_j) = 1.

THE CLOSED FORM [proof].  If A is the CAP {phi_j <= beta} with
beta >= arctan(t) (the branch crossover is at tan phi = t), then

    int_{phi<=beta} F(t cos phi, t)^d dsigma  =  (1/K(d)) [ 1/t - ((d-1)/d) cot beta ]

and in particular the full hemisphere beta = pi/2 gives EXACTLY (1/t)/K(d).

Derivation: with dsigma = sin^{d-2}phi dphi / Z, Z = int_0^pi sin^{d-2},
the outer branch contributes int sin^{-2} = cot(arctan t) - cot beta = 1/t - cot beta
and the inner branch t^{-d} int_0^{arctan t} tan^{d-2} sec^2 = 1/((d-1) t).
Summing and using Z = (d-1)/(d K(d)) gives the display.

WHAT IT SAYS.  A neighbour at distance L = 2/t that is the argmax on its whole
hemisphere contributes exactly (L/2)/K(d) -- the half-chain value scaled by
half its distance.  Two touching antipodal neighbours: 2 x 1/K(d) = 2/K(d),
the target, with equality.  THIS IS THE PRICING OF THE DISTANT-ARGMAX
DIRECTIONS the ETH23 handoff asked for, and it is exact rather than a bound:
distance enters linearly and multiplies the whole contribution.

The cot beta term is the cost of not owning the full hemisphere.  Note it is
t-INDEPENDENT: the outer annulus {beta <= phi <= 90} contributes
((d-1)/(d K)) cot beta whatever the neighbour's distance, because out there
F = 1/sin phi with no t in it.  So a neighbour's distance is worth nothing
except through the part of its cap it actually owns.
"""

import math

import numpy as np


def K(d):
    lk = lambda m: (m / 2.0) * math.log(math.pi) - math.lgamma(m / 2.0 + 1.0)
    return math.exp(lk(d) - lk(d - 1))


def closed_form(d, t, beta):
    """(1/K)[1/t - ((d-1)/d) cot beta], valid for beta >= arctan t."""
    return (1.0 / K(d)) * (1.0 / t - ((d - 1.0) / d) / math.tan(beta))


def mc(d, t, beta, n=4_000_000, seed=5):
    """int over the cap {phi <= beta} of F(t cos phi, t)^d, by Monte Carlo on
    the sphere -- an independent spelling, no shared code with closed_form."""
    rng = np.random.default_rng(seed)
    tot = 0.0
    tot2 = 0.0
    done = 0
    while done < n:
        m = min(500_000, n - done)
        U = rng.standard_normal((m, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        c = U[:, 0]                       # cos phi against yhat = e_1
        s = np.sqrt(np.maximum(1.0 - c * c, 0.0))
        F = 1.0 / np.maximum(t * c, s)
        v = np.where(c >= math.cos(beta), F ** d, 0.0)
        tot += v.sum()
        tot2 += (v * v).sum()
        done += m
    mean = tot / n
    return mean, math.sqrt(max(tot2 / n - mean * mean, 0.0) / n)


def quad(d, t, beta, n=4_000_001):
    """The same cap integral by 1-D Simpson quadrature in phi.

    Sphere MC is VACUOUS at small t: the 1/S branch lives in a cone of angular
    width arctan(t), whose measure is ~ t^{d-1}, so at t = 0.05, d = 12 the MC
    sees the binding region with probability ~1e-14 and reports a confident
    wrong number.  Quadrature resolves it because the integrand is a smooth
    1-D function of phi once the sphere measure is written out.
    """
    Z = math.exp(math.lgamma(0.5) + math.lgamma((d - 1) / 2.0)
                 - math.lgamma(d / 2.0))          # int_0^pi sin^{d-2}
    phi = np.linspace(0.0, beta, n)
    c, s = np.cos(phi), np.sin(phi)
    f = (1.0 / np.maximum(t * c, s)) ** d * s ** (d - 2)
    w = np.ones(n)
    w[1:-1:2] = 4.0
    w[2:-1:2] = 2.0
    return (beta / (n - 1)) / 3.0 * float(w @ f) / Z


# ---------------------------------------------------------------- rearrangement

def psi(d, t, m, tol=1e-13):
    """min{ int_A F(t cos phi,t)^d dsigma : A subset of the hemisphere,
    sigma(A) = m }.

    F is smallest at phi = 90 deg and largest at phi = arctan t, so the
    minimising A of given measure is the OUTER ANNULUS {beta <= phi <= 90},
    whose integral is ((d-1)/(d K)) cot beta by the closed form.  m = 1/2 is
    the full hemisphere and returns (1/t)/K.
    """
    if m >= 0.5 - tol:
        return (1.0 / t) / K(d)
    Z = math.exp(math.lgamma(0.5) + math.lgamma((d - 1) / 2.0)
                 - math.lgamma(d / 2.0))
    def meas(beta):                      # sigma({phi >= beta}) on the sphere
        x = np.linspace(beta, math.pi / 2, 200001)
        return float(np.trapezoid(np.sin(x) ** (d - 2), x)) / Z
    lo, hi = 0.0, math.pi / 2
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if meas(mid) > m:
            lo = mid
        else:
            hi = mid
    beta = 0.5 * (lo + hi)
    if beta < math.atan(t):              # annulus reaches past the crossover
        return (1.0 / t) / K(d) - closed_form(d, t, math.atan(t)) \
            + closed_form(d, t, max(beta, 1e-12))
    return ((d - 1.0) / (d * K(d))) / math.tan(beta)


def rearrangement_table(dims=(5, 6, 8)):
    """The shape-free bound  E[F^d] >= n psi(1/n)  and where it stops closing.

    A_j subset of the hemisphere of z_j and sum_j sigma(A_j) = 1, so with no
    information beyond the measures the adversary sets every t_j = 1 (psi is
    decreasing in t) and, psi being convex, splits the sphere equally.
    """
    print("\nSHAPE-FREE REARRANGEMENT BOUND  n*psi(1/n) / (2/K(d))")
    print("  n:      " + "".join("%9d" % n for n in range(2, 11)))
    for d in dims:
        T = 2.0 / K(d)
        print("  d=%-2d    " % d + "".join(
            "%9.4f" % (n * psi(d, 1.0, 1.0 / n) / T) for n in range(2, 11)))
    print("  n=2 is the chain and the bound is EXACT there; it closes nothing else.")


if __name__ == "__main__":
    print("Per-neighbour cap integral: closed form vs Monte Carlo")
    print("%3s %6s %7s | %12s %12s %9s %7s" %
          ("d", "t", "beta", "closed", "MC", "se", "sigma"))
    for d in (5, 6, 8, 12):
        for t in (1.0, 0.5, 0.05):
            for bdeg in (90.0, 75.0, 60.0, 45.0):
                b = math.radians(bdeg)
                if b < math.atan(t) - 1e-12:
                    continue
                cf = closed_form(d, t, b)
                m, se = mc(d, t, b)
                z = (m - cf) / se if se > 0 else 0.0
                print("%3d %6.2f %7.1f | %12.6f %12.6f %9.2e %7.2f%s"
                      % (d, t, bdeg, cf, m, se, z,
                         "  <-- MISMATCH" if abs(z) > 4 else ""))
    print()
    print("ANCHOR: two hemispheres at t=1 must be exactly 2/K(d) (the chain).")
    for d in (5, 8, 12, 24):
        print("  d=%2d  2 x closed_form(t=1, 90deg) = %.10f   2/K(d) = %.10f"
              % (d, 2 * closed_form(d, 1.0, math.pi / 2), 2.0 / K(d)))
    rearrangement_table()
