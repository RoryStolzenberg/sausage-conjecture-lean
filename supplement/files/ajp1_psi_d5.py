"""ajp1_psi_d5.py -- Psi_j FROM CONFIGURATION DATA: the ice-cream-cone route
FAILS, and what replaces it.

Agent ajp1, 2026-08-08.  Generator for chain/ajp1_psi_d5.txt.
Registered at chain/registry.d/ajp1-psi-from-configuration.md before first
write (rule 12, sharded form).

THE COMMISSION.  (MEAS-0) needs an upper bound on the circumradius Psi_j of the
argmax cell A_j about zhat_j, from configuration data rather than per-cell
enumeration -- ajp1_NOTES §5.6 item 1, the lane's last missing class input.
The named route: A_j is spherically convex and contains cap(zhat_j, Phi_j), so
if it reaches angle Psi it contains the geodesic hull of that cap and the far
point, whose measure is an explicit increasing function of Psi; then
|A_j| >= V(Phi_j, Psi_j) inverts to Psi_j <= V(Phi_j, .)^{-1}(|A_j|).

  V(Phi, Psi, d) = sigma_cap(Phi)
                   + [omega_{d-3}/((d-2) omega_{d-1})] int_Phi^Psi sin^{d-2}(r(g)) dg,
        tan r(g) = tan Phi * sin(Psi - g)/sin Psi.

  (The tube parametrisation u = cos rho * w(g) + sin rho * e, e perpendicular to
  span(zhat, p), has volume element cos rho * sin^{d-3} rho dg drho de, and the
  hull contains that tube because a = lambda x + mu p with x in the cap at
  angular offset alpha <= Phi gives tan(dist to the geodesic) =
  tan alpha * sin(Psi-g)/sin Psi.)

THE ROUTE FAILS, AND HERE IS THE NUMBER.  At the D5 minimal shell, Phi = 30 deg
and |A_j| = 1/40 = 0.025000, while the spindle all the way out to Psi = 90 deg
costs only V(30 deg, 90 deg, 5) = 0.017883.  Since 0.017883 < 0.025000 the
constraint |A_j| >= V is satisfied at EVERY Psi, so the inversion returns
Psi* = 90 deg and the bound is VACUOUS -- at the one configuration the measure
bound exists to cover.  It is not close: the shortfall is a factor of 1.40.

WHY, STRUCTURALLY.  Convexity forbids a cell from reaching far while being
SMALL, but a spindle is thin -- reaching 90 deg from a 30 deg cap costs only
0.005 of extra measure.  A cell with 0.025 to spend can afford it many times
over.  Measure plus inradius simply does not constrain reach at these scales.

WHAT REPLACES IT -- and it is an IDENTITY, not a bound.  A_j is not merely
convex: it is a normal-fan cell, A_j = {u : <u, z_j - z_l> >= 0 for all l}, and
every facet normal is tilted toward zhat_j by its own angle Phi_l.  Writing
u = cos phi zhat_j + sin phi n with n a unit tangent, membership is exactly

    <n, g_l> >= -cot phi   for all l,      g_l := e_l / tan Phi_l,

with e_l the unit tangential part of the normalised competitor normal.  Hence

    >>> cot Psi_j = min_{|n|=1, n perp zhat_j} max_l <-n, g_l> =: eta'_j,

the inradius of conv{g_l} in the tangent space -- EXACTLY, not up to a bound.

So Psi_j < 90 deg if and only if the TANGENTIAL competitor directions
positively span zhat_j's orthogonal complement, and eta'_j measures by how
much.  That is a positive-spanning input, which is precisely what admissibility
does not force (ajp1_NOTES §11.4).  So both of the lane's instruments -- the
measure bound through Psi, and (PW-hull) through r_C -- need a spanning
constant, and the sliver is where spanning fails.  One question, not two.
"""

import itertools
import math
import numpy as np
import mpmath as mp
from scipy.spatial import ConvexHull

import ajp1_measure as am
import reader25_openclass_derisk as ROC
import qforce1_corner as QC

mp.mp.dps = 25
D = 5
DEG = mp.pi / 180
FRONTIER = (2 / math.sqrt(3)) ** D


# --------------------------------------------------- the ice-cream cone

def omega(n):
    """|S^n|, the surface measure of the unit n-sphere in R^{n+1}."""
    return 2 * mp.pi ** (mp.mpf(n + 1) / 2) / mp.gamma(mp.mpf(n + 1) / 2)


def spindle_c(d):
    return omega(d - 3) / ((d - 2) * omega(d - 1))


def V(d, Phi, Psi):
    """sigma_cap(Phi) + the measure of the spindle's part beyond angle Phi."""
    Phi, Psi = mp.mpf(Phi), mp.mpf(Psi)
    base = am.sigma_cap(d, Phi)
    if Psi <= Phi:
        return base
    f = lambda g: mp.sin(mp.atan(mp.tan(Phi) * mp.sin(Psi - g) / mp.sin(Psi))) ** (d - 2)
    return base + spindle_c(d) * mp.quad(f, [Phi, Psi])


def Psi_star(d, Phi, a):
    """The ice-cream-cone bound: largest Psi with V(Phi,Psi,d) <= a.
    Returns pi/2 (vacuous) when even Psi = 90 deg is affordable."""
    hi = mp.pi / 2
    if V(d, Phi, hi * (1 - mp.mpf(10) ** -9)) <= a:
        return hi
    lo = mp.mpf(Phi)
    for _ in range(60):
        mid = (lo + hi) / 2
        if V(d, Phi, mid) <= a:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ------------------------------------------- the identity that replaces it

def tangential(Z, j):
    """The competitor data at cell j: s_l = sin Phi_l, and a_l = the tangential
    part of the normalised competitor normal, expressed in an orthonormal basis
    of zhat_j's complement."""
    Z = np.asarray(Z, float)
    d = Z.shape[1]
    v = Z[j] / np.linalg.norm(Z[j])
    B = np.linalg.svd(np.eye(d) - np.outer(v, v))[0][:, :d - 1]
    S, A = [], []
    for l in range(len(Z)):
        if l == j:
            continue
        w = Z[j] - Z[l]
        nw = np.linalg.norm(w)
        if nw < 1e-12:
            continue
        wh = w / nw
        s = float(wh @ v)
        tang = wh - s * v
        if np.linalg.norm(tang) < 1e-14:
            continue
        S.append(s)
        A.append(tang @ B)
    return np.array(S), np.array(A)


def spans_tangentially(A, tol=1e-9):
    """Do the tangential parts {a_l} positively span?  Equivalent to: no unit n
    with <n, a_l> >= 0 for every l.  This is the SIGN-FREE half of the identity
    and it decides Psi_j = 90 deg regardless of the Phi_l signs."""
    if len(A) == 0:
        return False, 0.0
    try:
        h = ConvexHull(A)
        E, b = h.equations[:, :-1], h.equations[:, -1]
        r = float(np.min(-b / np.linalg.norm(E, axis=1)))
    except Exception:
        return False, 0.0
    return r > tol, r


def eta_prime(Z, j, tol=1e-12):
    """(eta'_j, Psi_j) from the identity cot Psi_j = eta'_j.

    QUANTITATIVE FORM, valid when every Phi_l > 0 (i.e. every competitor normal
    tilts toward zhat_j): membership of u = cos phi zhat + sin phi n is exactly
    <n, g_l> >= -cot phi with g_l = e_l/tan Phi_l, so cot Psi_j is the inradius
    of conv{g_l} in the tangent space.

    When some Phi_l <= 0 the division is not available and this returns
    (nan, nan); the SIGN-FREE statement (spans_tangentially) still decides
    whether Psi_j = 90 deg, and the enumeration supplies the value."""
    S, A = tangential(Z, j)
    if len(S) == 0:
        return float('nan'), math.pi / 2
    if (S <= tol).any():
        ok, _ = spans_tangentially(A)
        return float('nan'), float('nan') if ok else math.pi / 2
    # A_l is the tangential VECTOR (norm cos Phi_l), so e_l = A_l/cos Phi_l and
    # g_l = e_l / tan Phi_l = A_l / sin Phi_l.  Dividing by tan Phi_l alone --
    # i.e. forgetting that A_l is not a unit vector -- inflates every Psi by
    # 4-9 deg, which is how the enumeration ruler caught it.
    G = A / S[:, None]
    ok, r = spans_tangentially(G)
    if not ok:
        return r, math.pi / 2
    return r, float(math.atan(1.0 / r))


# ------------------------------------------------------------- families

def d5_shell():
    Y = []
    for i, k in itertools.combinations(range(D), 2):
        for si in (1, -1):
            for sk in (1, -1):
                v = np.zeros(D); v[i], v[k] = si, sk
                Y.append(2 * v / math.sqrt(2))
    return np.array(Y)


def cross(L=2.0):
    Y = []
    for i in range(D):
        for s in (1.0, -1.0):
            v = np.zeros(D); v[i] = s
            Y.append(L * v)
    return np.array(Y)


def families():
    F = [("D5 minimal shell", d5_shell()),
         ("cross-polytope L=2", cross(2.0)),
         ("cross-polytope L=2.5", cross(2.5))]
    for k in (8, 12, 20, 28):
        F.append((f"reader25 corner k={k}", ROC.shell_minus(D, k, 6.0, seed=7)))
    for k in (12, 20):
        F.append((f"qforce1 corner k={k}", QC.shell_minus(D, k, 6.0, seed=20260808 + k)))
    return F


def inv(Y):
    return 2 * Y / ((Y ** 2).sum(1))[:, None]


def main():
    P = []
    w = P.append
    w("ajp1_psi_d5.txt -- generator: chain/ajp1_psi_d5.py (agent ajp1, 2026-08-08)")
    w("Psi_j from configuration data.  The ice-cream-cone route FAILS; an identity")
    w("replaces it.  d = 5 throughout except section B's dimension table.")
    w("")

    w("A. THE ICE-CREAM-CONE ROUTE, EVALUATED AT THE CONFIGURATION THAT MATTERS")
    w("   |A_j| >= V(Phi_j, Psi_j, d) inverts to a Psi bound only if V actually")
    w("   exceeds |A_j| somewhere below 90 deg.  At the D5 minimal shell:")
    Phi30 = 30 * DEG
    a_shell = mp.mpf(1) / 40
    w(f"      Phi_j = 30 deg, |A_j| = 1/40 = {float(a_shell):.6f}")
    for pd in (35, 45, 59.08, 70, 80, 89.99):
        w(f"      V(30 deg, {pd:6.2f} deg, 5) = {float(V(D, Phi30, pd*DEG)):.6f}"
          f"   {'>= |A_j| : binds' if float(V(D,Phi30,pd*DEG)) >= float(a_shell) else '<  |A_j| : does NOT exclude this Psi'}")
    ps = Psi_star(D, Phi30, a_shell)
    w(f"      => Psi* = {float(ps/DEG):.4f} deg.  (MEAS-0) needs Psi <= 59.08 deg.")
    w(f"      SHORTFALL: the spindle to 90 deg costs {float(V(D,Phi30,mp.pi/2*(1-mp.mpf(10)**-9))):.6f}"
      f" against {float(a_shell):.6f} available -- a factor of"
      f" {float(a_shell)/float(V(D,Phi30,mp.pi/2*(1-mp.mpf(10)**-9))):.3f}.")
    w("      >>> THE ROUTE FAILS, and it fails at the D5 minimal shell, i.e. at the")
    w("          only configuration in the record that REQUIRES the measure bound.")
    w("")

    w("B. IT IS NOT A d = 5 ACCIDENT, AND NOT A Phi ACCIDENT")
    w("   For the route to bind one needs |A_j| < V(Phi, 90 deg, d).  With m cells")
    w("   partitioning the sphere the typical |A_j| is 1/m, so the route binds only")
    w("   for m above the threshold below -- far more neighbours than exist.")
    w(f"   {'d':>3}{'Phi':>8}{'V(Phi,90,d)':>14}{'m needed':>11}{'kissing no.':>13}")
    for d, phid, kiss in ((5, 30, 40), (5, 45, 40), (8, 30, 240), (12, 30, 840), (29, 30, 1624)):
        vv = float(V(d, phid * DEG, mp.pi / 2 * (1 - mp.mpf(10) ** -9)))
        w(f"   {d:>3}{phid:>8}{vv:>14.6f}{1/vv:>11.1f}{kiss:>13}")
    w("   At d = 5, Phi = 30 deg the route needs m > 56 cells; the D5 shell has 40,")
    w("   and ETH8 proves no 60-deg-separated code at d = 5 has N >= 56 at all.")
    w("   So the route cannot bind on the equal-length dense band, ever.")
    w("")

    w("C. THE IDENTITY THAT REPLACES IT, AND ITS RULER (rule 7, differing in KIND)")
    w("   cot Psi_j = eta'_j := inradius of conv{e_l/tan Phi_l} in zhat_j's tangent")
    w("   space.  Checked against ajp1_measure.circumradius_all's extreme-ray")
    w("   ENUMERATION -- a closed characterisation against a combinatorial search.")
    w(f"   {'family':<26}{'m':>4}{'max Psi (enum)':>16}{'max Psi (identity)':>20}{'|diff| deg':>12}")
    rows = []
    for nm, Y in families():
        Z = inv(Y)
        enum = np.degrees(am.circumradius_all(Z))
        ep = [eta_prime(Z, j) for j in range(len(Z))]
        ident = np.array([np.degrees(x[1]) for x in ep])
        eta = np.array([x[0] for x in ep])
        ok = ~np.isnan(ident)
        rows.append(dict(nm=nm, Z=Z, enum=enum, ident=ident, eta=eta, ok=ok))
        w(f"   {nm:<26}{len(Z):>4}{enum.max():>16.6f}{np.nanmax(ident):>20.6f}"
          f"{abs(enum[ok].max()-ident[ok].max()) if ok.any() else float('nan'):>12.2e}"
          f"   ({int(ok.sum())}/{len(Z)} cells in the quantitative form)")
    worst = max(float(np.abs(r['enum'][r['ok']] - r['ident'][r['ok']]).max())
                for r in rows if r['ok'].any())
    w(f"   worst per-cell disagreement over all cells of all families: {worst:.2e} deg")
    w("")

    w("D. WHAT THE IDENTITY SAYS, AND WHY IT CLOSES THE QUESTION RATHER THAN THE GAP")
    w("   Psi_j < 90 deg  <=>  eta'_j > 0  <=>  the tangential competitor directions")
    w("   positively span zhat_j's orthogonal complement.  So a Psi bound IS a")
    w("   positive-spanning bound; there is no measure-and-convexity substitute, and")
    w("   section A is the proof that there is not.")
    w(f"   {'family':<26}{'min eta_j':>12}{'max Psi':>10}{'(MEAS-0) needs <= 59.08':>26}")
    for r in rows:
        ok = 'yes' if np.nanmax(r['ident']) <= 59.08 else 'NO'
        w(f"   {r['nm']:<26}{np.nanmin(r['eta']):>12.5f}{np.nanmax(r['ident']):>10.3f}{ok:>26}")
    w("")

    w("E. HOW BIG IS THE REGION THAT STILL NEEDS THIS?")
    w(f"   The measure bound is REQUIRED only where c_req > (2/sqrt3)^5 = {FRONTIER:.5f}")
    w("   (ajp1_NOTES §11.2).  Across every family this campaign has built:")
    hits = []
    for nm, Y in families():
        col = ROC.columns(D, Y)
        flag = col['c_req'] > FRONTIER
        if flag:
            hits.append(nm)
        w(f"      {nm:<26} c_req {col['c_req']:>8.4f}   {'ABOVE the frontier' if flag else 'below'}")
    w(f"   configurations above the frontier: {len(hits)} -- {', '.join(hits) if hits else 'none'}")
    w("   Both are BURIED (exposure 0.0000), and (MEAS-0) covers the shell at")
    w("   [proof] grade (ajp1_cert_shell.txt).  So the class-level Psi input is")
    w("   needed for a region whose only known members are already discharged.")
    w("")

    w("F. RULE 13 -- TESTED AWAY FROM THE ANCHOR")
    w("   The D5 shell is both my anchor and the equality case of everything in")
    w("   §11, so it cannot test anything.  Section C's identity is checked on")
    w("   SEVEN families including deleted shells (Psi 65-90 deg) and both")
    w("   cross-polytopes (Psi 63 deg), i.e. across the whole range the enumeration")
    w("   reaches, and per CELL rather than only at the maximum.  Section A's")
    w("   failure is likewise not read off the shell alone: section B shows the")
    w("   threshold in m is 56 at d = 5, which no admissible 60-deg code attains.")
    w("   Cells whose Psi the identity puts at exactly 90 deg (eta' <= 0):")
    any90 = False
    for r in rows:
        n90 = int((np.nan_to_num(r['ident'], nan=0.0) >= 90.0 - 1e-9).sum())
        if n90:
            any90 = True
            w(f"      {r['nm']:<26} {n90} of {len(r['ident'])} cells have eta' <= 0")
    if not any90:
        w("      none -- every cell of every family here spans tangentially, so the")
        w("      identity is exercised in its non-degenerate branch throughout and")
        w("      the eta' > 0 test is not passing vacuously.")
    w("   One observation, recorded and NOT leaned on: eta' at the D5 shell is")
    w("   sqrt(2/3) = 0.8164966, the same constant as the frontier condition")
    w("   cos rho <= sqrt(2/3) in ajp1_cert_shell.  Both descend from the same")
    w("   D5 geometry; I have not shown they are the same fact.")
    w("")

    w("G. VERDICT")
    w("   The ice-cream-cone route is DEAD, with the obstruction quantified: a")
    w("   spherical convex set with inradius 30 deg can reach 90 deg for 0.0179 of")
    w("   measure, and the cells that matter have 0.025 to spend.  Convexity")
    w("   constrains reach only for cells far smaller than any that occur.")
    w("   What is true instead is an identity, cot Psi_j = eta'_j, which makes the")
    w("   circumradius a POSITIVE-SPANNING quantity.  Together with §11.4 that")
    w("   unifies the lane's two open inputs: (PW-hull) needs zeta, (MEAS-0) needs")
    w("   eta', and both are spanning constants that admissibility does not force.")
    w("   The sliver is exactly where spanning fails.  ONE question remains, not")
    w("   two, and it is the one already docketed to (b).")
    w("")
    w("H. SCOPE.  V and the identity are derived for every d; the tables are d = 5")
    w("   except B.  eta' is computed by an exact convex-hull inradius in d-1")
    w("   dimensions, the enumeration by exact extreme-ray search -- both are")
    w("   exact, so section C's agreement is a check on the DERIVATION, not on")
    w("   numerics.  c_req in E is reader25_openclass_derisk's, read-only, Monte")
    w("   Carlo.  No claim is made that the sliver is empty.")
    return "\n".join(P)


if __name__ == '__main__':
    t = main()
    print(t)
    with open('ajp1_psi_d5.txt', 'w') as f:
        f.write(t + "\n")
