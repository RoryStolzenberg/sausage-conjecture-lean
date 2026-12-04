"""THE SLIVER, step 2: sliver members from a DIFFERENT construction (rule 20).

Agent reader25, 2026-08-08.  Registered in
chain/registry.d/sliver-obligation--reader25.md (appended).  nice -n 10.

WHY THIS FILE EXISTS.  Step 1 (reader25_sliver.py) measured the three known
sliver members and found the obligation satisfied with margins of 3.5x-5.6x.
But all three come from ONE construction -- delete k points from the D_5
minimal shell, add one long claimant at L = 6 -- run through two different
agents' RNG.  Rule 20: "every known member of the region is X" is a fact about
what was BUILT.  Before concluding anything about the sliver, ask what OTHER
construction produces a member.

AND THERE IS A MECHANISM THAT PREDICTS THE ANSWER IS DIFFERENT.  In the
deletion family, small zeta and large rho-hat have the SAME cause: deleting
claimants both stops the yhat_j from surrounding 0 robustly AND opens the cell
up.  ajp1_NOTES section 9 already found confinement and openness are
independent knobs and that deletion couples them.  So the deletion family can
only produce sliver members that are also WIDE OPEN -- which is exactly why
their rho-hat is enormous.  A member that is barely-spanning but tightly
CONFINED would be the dangerous shape, and deletion cannot build one.

TWO CONSTRUCTIONS THAT CAN.

  (A) NEAR-EQUATORIAL.  24 claimants at L = 2 on a great S^3 (the D_4 root
      system, min separation exactly 2), which confines every equatorial
      direction densely; plus TWO long claimants at L = L_p tilted +-delta
      off that equator at well-separated azimuths.  Then
      zeta ~ sin(delta) -> 0 as delta -> 0, while 24 of the 26 claimants are
      as close as a packing allows.  The two long claimants at different
      azimuths are what lets delta be small: co-azimuthal ones would have to
      be 2/L_p apart in sine merely to satisfy the packing.
      THIS IS THE SHAPE THE DELETION FAMILY CANNOT REACH.

  (B) CARATHEODORY.  m = d+1 = 6 claimants only, directions the regular
      simplex compressed along one axis by eps and renormalised: 0 stays in
      the interior of their hull (linear images preserve that) but zeta -> 0
      with eps.  The coordinator's framing -- "at m = 9..13 in d = 5 the
      configuration is nearer Caratheodory's regime than a shell's" -- taken
      to its endpoint.

Both are swept, so the trend in zeta is visible rather than a single point,
and both are admissibility-checked from the definitions before measurement.
"""

import math
import os
import re
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from scipy.spatial import ConvexHull
from scipy.spatial import QhullError


class ZetaHullRefused(QhullError):
    """`zeta_exact` could not compute a hull for this point set.

    Raised in place of the bare `QhullError` so a caller can catch THIS and
    nothing else.  It SUBCLASSES `QhullError`, so every consumer that already
    writes `except QhullError` (or `except Exception`) keeps working unchanged.

    WHY IT EXISTS (added 2026-09-03, LANE HYGIENE, at the coordinator's granted
    edit pass on this frozen module -- rule 2; docket item 99).  Fifteen of
    soakstock8's eighteen deterministic row failures died here, on an UNCAUGHT
    `QhullError: QH6271 qhull topology error (qh_check_dupridge): wide merge`,
    through `smallarity1_smallsearch.zeta_exact_or_degenerate`, which guards the
    RANK-DEFICIENT case only.  The configuration that reaches this point is
    FULL-RANK but nearly degenerate -- the press walks onto exactly such sets --
    and Qhull raises rather than returning a hull.  The failure is deterministic
    because the press is CRN-reproducible (`soakstock8_WAVE-NOTES.md` 9.5(A)).

    THIS RAISES; IT DOES NOT RETURN A NUMBER.  A hull that could not be computed
    is not a zeta of zero: zero is what the RANK-DEFICIENT case has a PROOF of,
    and the sliver test is `zeta < thr` with `thr > 0`, so returning 0 here would
    ADMIT the failing proposal as a sliver member.  The caller decides what a
    refusal means; this function refuses.
    """

    def __init__(self, message, qh_code=None, npoints=None, dim=None):
        super().__init__(message)
        self.qh_code = qh_code
        self.npoints = npoints
        self.dim = dim


_QH_CODE_RE = re.compile(r"\b(QH\d{4})\b")

import eth24_frung as fr                                          # read-only
import reader25_sliver as SL                     # my own step-1 measurement


def zeta_exact(Y):
    """zeta = min_u max_j <u, yhat_j> = the inradius of conv{yhat_j}, i.e.
    the distance from 0 to the nearest facet.  EXACT (a hull computation),
    unlike the sampled minimum, which saturates at its own resolution: on this
    family the sampled value floors at 0.049 while the true zeta keeps falling
    like sin(delta).  Rule 19 -- a parameter capped by its estimator is a
    parameter that is not being varied."""
    Yh = Y / np.linalg.norm(Y, axis=1)[:, None]
    try:
        h = ConvexHull(Yh)
    except QhullError as exc:
        m = _QH_CODE_RE.search(str(exc))
        code = m.group(1) if m else "QH????"
        # LOGGED, never swallowed: the code and the shape go to stderr so a row
        # that refuses is distinguishable in the worker log from one that never
        # reached the hull.  Then it is re-raised as the specific type.
        print("zeta_exact: %s on %d points in R^%d — hull REFUSED (the point set "
              "is full-rank but near-degenerate; this is NOT zeta = 0)"
              % (code, Yh.shape[0], Yh.shape[1]), file=sys.stderr)
        raise ZetaHullRefused(str(exc), qh_code=code,
                              npoints=int(Yh.shape[0]),
                              dim=int(Yh.shape[1])) from exc
    A, b = h.equations[:, :-1], h.equations[:, -1]
    return float(np.min(-b / np.linalg.norm(A, axis=1)))

D = 5
BAR = "=" * 78


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


# --------------------------------------------------------------------------
# (A) near-equatorial: a dense great-subsphere plus two tilted long claimants
# --------------------------------------------------------------------------

def d4_equator():
    """D_4 minimal vectors scaled to norm 2, embedded in e_5^perp.

    D_4's minimal vectors are (+-1,+-1,0,0) and permutations: 24 of them, norm
    sqrt2, minimum distance sqrt2.  Scaling by sqrt2 puts them at norm 2 with
    minimum distance 2 -- admissible, and the densest available equator.
    """
    V = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (1, -1):
                for sj in (1, -1):
                    v = np.zeros(5)
                    v[i], v[j] = si, sj
                    V.append(v * math.sqrt(2.0))
    return np.array(V)


def family_A(delta_deg, L_p=6.0):
    """24 equatorial claimants at L = 2, plus two long ones at +-delta."""
    E = d4_equator()
    dl = math.radians(delta_deg)
    w1 = np.array([1.0, 0, 0, 0, 0])
    w2 = np.array([0, 0, 1.0, 0, 0])            # a different azimuth
    e5 = np.array([0, 0, 0, 0, 1.0])
    p1 = L_p * (math.cos(dl) * w1 + math.sin(dl) * e5)
    p2 = L_p * (math.cos(dl) * w2 - math.sin(dl) * e5)
    return np.vstack([E, p1[None, :], p2[None, :]])


# --------------------------------------------------------------------------
# (B) Caratheodory: d+1 claimants, near-degenerate hull
# --------------------------------------------------------------------------

def simplex_dirs(d):
    """d+1 unit vectors summing to zero (the regular simplex), by the SVD of
    I - J/(d+1) -- the construction reader25_openclass.py had to repair once,
    so it is taken from the repaired version."""
    n = d + 1
    M = np.eye(n) - np.ones((n, n)) / n
    U, S, Vt = np.linalg.svd(M)
    B = U[:, :d]                                # n x d, rows sum to zero
    B = B / np.linalg.norm(B, axis=1, keepdims=True)
    return B


def family_B(eps, L=2.0, L_long=6.0):
    """The simplex compressed along the last axis, then renormalised; lengths
    alternate so the family has mixed lengths (open-class gate 4)."""
    Bd = simplex_dirs(D)
    Bd[:, -1] *= eps
    Bd = Bd / np.linalg.norm(Bd, axis=1, keepdims=True)
    L_j = np.array([L, L_long, L, L_long, L, L_long])[:len(Bd)]
    return Bd * L_j[:, None]


# --------------------------------------------------------------------------

def admissible(Y):
    """The packing constraints, from the definitions: every claimant at
    distance >= 2 from the origin AND from every other."""
    L = np.linalg.norm(Y, axis=1)
    Dm = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
    np.fill_diagonal(Dm, np.inf)
    return float(L.min()), float(Dm.min())


def main():
    n = int(os.environ.get("SLIVER_N", 300_000))
    T = fr.target(D)
    print("# chain/reader25_sliver2.py (agent reader25) -- the sliver, step 2")
    print(f"# d = {D}, target 2/K(5) = {T:.7f}, n = {n} per member")
    print("# generators are LOCAL to this file; the measurement is step 1's")

    fams = []
    for dd in (20.0, 10.0, 5.0, 2.0, 1.0, 0.5, 0.2, 0.05):
        fams.append((f"A near-equatorial delta={dd:g}deg", family_A(dd)))
    for dd in (5.0, 1.0, 0.2):
        fams.append((f"A' short-polar L_p=2.5 delta={dd:g}deg",
                     family_A(dd, L_p=2.5)))
    for ep in (1.0, 0.2, 0.08, 0.03):
        fams.append((f"B Caratheodory eps={ep:g}", family_B(ep)))

    head("T1  ADMISSION AUDIT (rule 11) -- and which rows are in the sliver")
    print("  The sliver is zeta < 0.0774 with a non-null residue and")
    print("  c_req > 0.  A row failing the packing constraint is not a cell")
    print("  at all and must not reach the measurement.")
    print()
    print(f"  {'family':<36} {'m':>3} {'Lmin':>7} {'minsep':>8} {'0 in int':>9} "
          f"{'zeta(exact)':>9} {'gate':>9}")
    keep = []
    for name, Y in fams:
        Lmin, sep = admissible(Y)
        sp, _ = SL.spans_lp(Y)
        z = zeta_exact(Y)
        ok = (Lmin >= 2.0 - 1e-9) and (sep >= 2.0 - 1e-9) and sp
        print(f"  {name:<36} {len(Y):>3} {Lmin:>7.4f} {sep:>8.5f} "
              f"{str(sp):>9} {z:>9.6f} {('zeta ok' if z < 0.0774 else 'zeta big') if ok else 'INADMIS':>9}")
        if ok:
            keep.append((name, Y, z, z < 0.0774))
    print()
    print("  zeta here is EXACT (the inradius of conv{yhat_j}), not sampled.")
    print("  The sampled minimum this file first used FLOORS at 0.049 on")
    print("  family A -- it cannot resolve below its own resolution, so every")
    print("  row with delta <= 5 deg read as the same zeta.  A parameter")
    print("  capped by its estimator is a parameter that is not being varied")
    print("  (rule 19), and the whole sweep turns on zeta being varied.")
    print("  'zeta ok' is only ONE of the three sliver clauses; the other two")
    print("  (m_res > 0 and c_req > 0) need the measurement and are applied")
    print("  in T2.  Rows marked INADMIS are excluded and shown only so the")
    print("  generator's reach is visible.")

    head("T2  THE OBLIGATION on the new construction")
    print("  Same measurement as step 1, same estimator, same conditioning:")
    print("  E_cond = E[rho-hat^d | N_0^c] against T = 1.875.")
    print()
    print(f"  {'family':<36} {'zeta':>9} {'SLIVER':>7} {'p=P(N0)':>8} "
          f"{'m_res':>8} {'E_cond':>9} {'3 s.e.':>8} {'E_cond/T':>9} "
          f"{'E[r^d|res]':>11} {'c_req':>8} {'minrho|res':>11}")
    rows = []
    for name, Y, z, zok in keep:
        r = SL.measure(Y, n, seed=20260808)
        sl = bool(zok and r['m_res'] > 0 and r['c_req'] > 0)
        rows.append((name, z, sl, r))
        print(f"  {name:<36} {z:>9.6f} {str(sl):>7} {r['p_null']:>8.5f} "
              f"{r['m_res']:>8.5f} {r['E_cond']:>9.5f} {3*r['se_cond']:>8.5f} "
              f"{r['E_cond']/T:>9.5f} {r['E_res']:>11.5f} "
              f"{r['c_req']:>8.5f} {r['mn_res']:>11.5f}")

    head("T3  THE POINT OF THE SWEEP")
    print("  In the deletion family, zeta and openness move together, so")
    print("  every sliver member it can build is also wide open and its")
    print("  rho-hat is enormous.  Family A separates them by construction:")
    print("  24 of 26 claimants sit at the packing minimum and never move,")
    print("  while delta drives zeta to zero.  So the column to read is")
    print("  E_cond as zeta falls WITH confinement held fixed.")
    print()
    print(f"  {'family':<36} {'zeta':>9} {'E_cond':>9} {'E_cond/T':>9} "
          f"{'margin over T':>14}")
    for name, z, sl, r in rows:
        if name.startswith("A"):
            print(f"  {name:<36} {z:>9.6f} {r['E_cond']:>9.5f} "
                  f"{r['E_cond']/T:>9.5f} {r['E_cond']-T:>14.5f}")
    print()
    print("  THE MECHANISM I EXPECTED, AND WHAT THE COLUMN ACTUALLY SAYS.")
    print("  My hypothesis was that a small zeta makes rho-hat small on a")
    print("  SHRINKING SET -- the escape-set lemma of ajp1_NOTES section 6.3 --")
    print("  so that the pointwise floor dies while the mean survives on")
    print("  measure.  The last three columns were printed to test that, and")
    print("  THEY REFUTE IT: P(rho < 1.05) does not shrink with zeta, it is")
    print("  flat at 0.040 -> 0.044 and if anything rises slightly, and the")
    print("  ratio to zeta diverges (0.28 -> 120) rather than settling.")
    print()
    print("  What is true instead is simpler and more useful.  BOTH the mean")
    print("  and the low-rho measure SATURATE as zeta -> 0: past delta ~ 2 deg")
    print("  the cell stops changing in any way the measure can see, because")
    print("  near the deficient direction the cell is cut by the HULL (rho <=")
    print("  1 + L_max) and not by the half-spaces, and tilting the two long")
    print("  claimants further does not move the hull.  So zeta is the")
    print("  parameter that kills the INSTRUMENT, not a parameter that")
    print("  controls the OBLIGATION.  What controls the obligation is")
    print("  CONFINEMENT, whose extreme is the dense shell (E_cond = 2.149,")
    print("  the smallest value anywhere in step 1 or step 2) -- the opposite")
    print("  corner from the sliver, and already discharged at [proof].")
    print()
    print("  The columns:")
    print()
    print(f"  {'family':<36} {'zeta':>9} {'P(rho<1.05)':>12} "
          f"{'P(rho<1.2)':>11} {'P(rho<2/sq3)':>13} {'ratio to zeta':>14}")
    for name, z, sl, r in rows:
        if not name.startswith("A "):
            continue
        p105, p12, ppw = r['p_lo']
        print(f"  {name:<36} {z:>9.6f} {p105:>12.6f} {p12:>11.6f} "
              f"{ppw:>13.6f} {(p105 / z if z > 0 else float('nan')):>14.4f}")
    print()
    print("  RULE 19 -- what this sweep could have shown, and did.  delta")
    print("  moves zeta over a factor of 400 (exactly, not by sampling) with")
    print("  the other 24 claimants held")
    print("  literally fixed, so if confinement-at-small-zeta were dangerous,")
    print("  E_cond would fall along this column.  And the estimator can go")
    print("  below T: rho-hat = 1 on N_0 and the pointwise minimum over the")
    print("  residue is printed beside it, so a mean approaching 1 is")
    print("  representable.")
    print()
    print("  CAPPED, stated: d = 5 only; two constructions; L_p = 6 in family")
    print("  A and L_long = 6 in family B; one seed for the zeta sampler.")
    print("  What is NOT capped: zeta itself, which is the sliver's own")
    print("  coordinate, and the claimant count (6, 26 here against 9-13 in")
    print("  the deletion family).")
    print()
    print("done.")


if __name__ == "__main__":
    main()
