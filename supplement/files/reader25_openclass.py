#!/usr/bin/env python3
r"""reader25: the OPEN-CLASS FAMILY GENERATOR, with its validity gates.

Registered in ENGINE-REGISTRY.md before first write.  TWO CONSUMERS, ONE
GENERATOR: `families(d, seed)` returns [(name, callable -> Y), ...], the same
shape as `soak2_aj_derisk.families`, so it drops into the de-risk driver and
into `qforce1_hullq`'s local-hull measurement unchanged.

THE OPEN CLASS, four conditions (PROVER26-HANDOFF §2 (b), soak_r3_BURIAL.md):
  (1) admissible packing        min_j |Y_j| >= 2 and min_{i<j} |Y_i - Y_j| >= 2
  (2) bounded Voronoi cell      0 in int conv Yhat  (positive spanning)
  (3) NON-NULL escape set       hull-cap exposure > 0
  (4) mixed lengths             max L - min L > 0

DESIGN, around the two lessons this file exists because of.

  THE PSI-COORDINATE LESSON (soak_r3_AJDERISK-READ §3a).  The old generator's
  `psi` was a REJECTION THRESHOLD on <v, e_1>.  The density of <v,e_1> on
  S^{d-1} is (1-x^2)^{(d-3)/2}, which concentrates at 0 as d grows, so by
  d = 29 the threshold rejected nothing and the axis was DEAD -- 45 rows of one
  configuration.  Here every parameter is a CONSTRUCTION:

      surrounding-ness  <- the SHAPE of the core (simplex: zeta = 1/d exactly;
                           cross-polytope: zeta = 1/sqrt d), not a rejection
      near/far split    <- which core points get L_near (an index set)
      arity             <- n_pad, an integer
      lengths           <- L_core, L_far, given directly

  and §C CHECKS, per d, that each still moves the object.  Nothing is assumed.

  MY OWN CAPPED-PARAMETER LESSON (reader25_ONEOVERS.md §8.3).  That file's
  first run varied L and the point count but CAPPED surrounding-ness at "well
  surrounded", and returned exposure 0.0000 on every row -- the same shape as
  the burial finding one level up.  Surrounding-ness is therefore a PRIMARY
  axis here.

ZETA, the surrounding-ness statistic:  zeta = min_{|u|=1} max_j <u, Yhat_j>.
It is > 0 exactly when 0 is interior to conv Yhat, so it certifies condition
(2).  For the simplex core it is 1/d and for the cross-polytope 1/sqrt d, both
EXACTLY -- which gives the sampled estimate a threshold-free ruler (rule 7).
Sampling returns a min over sampled u, hence an UPPER bound on zeta; it is
reported as such.

Run:  nice -n 10 python3 -u reader25_openclass.py
"""

import itertools
import math
import sys

import numpy as np

sys.path.insert(0, "<work>")

BAR = "=" * 78


# --------------------------------------------------------------------------
# cores, all positively spanning BY CONSTRUCTION (so condition (2) is not a
# sampled claim), with zeta known in closed form
# --------------------------------------------------------------------------

def simplex_dirs(d):
    """d+1 unit vectors, pairwise <.,.> = -1/d exactly.  zeta = 1/d.

    NOTE, because the first version of this function was WRONG and the zeta
    ruler is what caught it: dropping a coordinate of I_{d+1} is NOT an
    isometric projection onto the hyperplane sum = 0, so it does not give the
    regular simplex -- it gave zeta = 0.162 against the claimed 1/d = 0.200 at
    d = 5, i.e. a SAMPLED value below a supposedly exact minimum, which is
    impossible and is how the error surfaced.  The correct construction takes
    the rows of I - J/(d+1) and expresses them in an orthonormal basis of
    their own (d-dimensional) row space.
    """
    V = np.eye(d + 1) - 1.0 / (d + 1)
    U, S, _ = np.linalg.svd(V)
    M = U[:, :d] * S[:d]
    return M / np.linalg.norm(M, axis=1, keepdims=True)


def cross_dirs(d):
    """2d unit vectors +-e_i.  zeta = 1/sqrt(d) exactly."""
    return np.vstack([np.eye(d), -np.eye(d)])


def zeta_exact(shape, d):
    if shape == "simplex":
        return 1.0 / d
    if shape == "cross":
        return 1.0 / math.sqrt(d)
    return float("nan")


# --------------------------------------------------------------------------
# the family constructions
# --------------------------------------------------------------------------

def _pad(Y, d, n_pad, L_pad, rng, tries=200000):
    """Append n_pad admissible directions at length L_pad.

    Acceptance is on PAIRWISE DISTANCE, not on an inner product with a fixed
    axis -- so unlike `psi` it does not die as d grows (it gets easier, since
    random directions are nearly orthogonal).  The ACHIEVED count is returned
    so the caller can see whether the parameter was honoured.
    """
    out = list(Y)
    got = 0
    for _ in range(tries):
        if got >= n_pad:
            break
        v = rng.normal(size=d)
        v /= np.linalg.norm(v)
        p = L_pad * v
        if all(np.linalg.norm(p - q) >= 2.0 for q in out):
            out.append(p)
            got += 1
    return np.array(out), got


def build(d, shape, L_core, L_far, n_near, n_pad, L_pad, seed):
    """One family.  Returns (Y, meta)."""
    rng = np.random.default_rng(seed)
    D = simplex_dirs(d) if shape.startswith("simplex") else cross_dirs(d)
    m = len(D)
    L = np.full(m, float(L_core))
    if shape == "simplex_split" or shape == "cross":
        k = min(max(n_near, 0), m)
        L[:k] = L_core
        L[k:] = L_far
    Y = D * L[:, None]
    got = 0
    if n_pad > 0:
        Y, got = _pad(Y, d, n_pad, L_pad, rng)
    return Y, dict(shape=shape, requested_pad=n_pad, achieved_pad=got)


def families(d, seed=20260808):
    """[(name, callable -> Y)] -- the shared open-class family set.

    Parameters swept: the core SHAPE (surrounding-ness), the near/far split,
    the far length, and the padding count (arity).  Every one is a
    construction; none is a rejection threshold on a fixed axis.
    """
    out = []
    # A. minimal surrounding, one length -- the seed shape (equal length, so
    #    it FAILS condition (4) and is kept as the calibration row)
    for L in (4.0, 8.0):
        out.append((f"simplex L={L:.1f} [equal-length calib]",
                    lambda d=d, L=L, s=seed: build(
                        d, "simplex", L, L, 0, 0, 0.0, s)[0]))
    # B. minimal surrounding, MIXED lengths inside the core
    for (nn, Lf) in ((1, 6.0), (2, 6.0), (1, 10.0), (2, 12.0)):
        out.append((f"simplex_split n_near={nn} L_far={Lf:.0f}",
                    lambda d=d, nn=nn, Lf=Lf, s=seed: build(
                        d, "simplex_split", 2.0, Lf, nn, 0, 0.0, s)[0]))
    # C. wider surrounding (zeta = 1/sqrt d), mixed lengths
    for (nn, Lf) in ((2, 6.0), (4, 10.0)):
        out.append((f"cross n_near={nn} L_far={Lf:.0f}",
                    lambda d=d, nn=nn, Lf=Lf, s=seed: build(
                        d, "cross", 2.0, Lf, nn, 0, 0.0, s)[0]))
    # D. the surrounding-ness axis: simplex core plus padding
    for npad in (2, 6, 14):
        out.append((f"padded simplex n_pad={npad} L_pad=6",
                    lambda d=d, npad=npad, s=seed: build(
                        d, "simplex_split", 2.0, 8.0, 1, npad, 6.0, s)[0]))
    return out


# --------------------------------------------------------------------------
# the gates
# --------------------------------------------------------------------------

def spans_lp(Y):
    """0 in conv{yhat_j}?  EXACT, by LP feasibility -- not by sampling.

    ADDED 2026-08-08 after ajp1_NOTES §3(b) found that `shell_minus` in
    reader25_openclass_derisk.py deleted points without re-checking this, so
    two of its rows had UNBOUNDED cells and were not open-class at all.

    Why sampling could not have caught it: zeta_hat returns a min over sampled
    directions, which is an UPPER bound on zeta -- it can report a positive
    value for a set that does not span, because it may simply miss the witness
    direction.  An upper bound on zeta can never certify zeta > 0.  The LP can.

    Available to both consumers; `families()` is unchanged (its cores span by
    construction), so this is additive for qforce1.
    """
    from scipy.optimize import linprog
    Yh = Y / np.linalg.norm(Y, axis=1, keepdims=True)
    m, d = Yh.shape
    Aeq = np.vstack([Yh.T, np.ones((1, m))])
    beq = np.zeros(d + 1)
    beq[-1] = 1.0
    r = linprog(np.zeros(m), A_eq=Aeq, b_eq=beq,
                bounds=[(0, None)] * m, method="highs")
    return bool(r.success)


def zeta_hat(Y, n=200000, rng=None):
    rng = rng or np.random.default_rng(7)
    d = Y.shape[1]
    Yh = Y / np.linalg.norm(Y, axis=1, keepdims=True)
    U = rng.normal(size=(n, d))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    return float((U @ Yh.T).max(axis=1).min())


def gates(Y):
    L = np.linalg.norm(Y, axis=1)
    dm = min(float(np.linalg.norm(Y[i] - Y[j]))
             for i, j in itertools.combinations(range(len(Y)), 2))
    return dict(m=len(Y), Lmin=float(L.min()), Lmax=float(L.max()),
                minpair=dm, mixed=bool(L.max() - L.min() > 1e-6),
                admissible=bool(L.min() >= 2 - 1e-9 and dm >= 2 - 1e-9))


def head(t):
    print("\n" + BAR + "\n" + t + "\n" + BAR)


def main():
    print("# generated by chain/reader25_openclass.py (agent reader25)")
    print("# the open-class family generator; checkpoint 1 = gates only")

    import soak_r3_burial as BUR                                   # read-only

    head("A0. The cores' defining inner products -- the ruler that caught a bug")
    print("   The regular simplex has pairwise <yhat_i,yhat_j> = -1/d exactly,")
    print("   the cross-polytope 0 or -1.  This is checked BEFORE zeta, because")
    print("   the first version of simplex_dirs failed it and the zeta ruler is")
    print("   what surfaced the failure (a sampled minimum BELOW a supposedly")
    print("   exact one -- impossible, so the object was mislabelled).")
    print()
    print(f"   {'d':>4} {'shape':>9} {'m':>4} {'min offdiag':>12}"
          f" {'max offdiag':>12} {'expected':>10} {'err':>9}")
    for d in (5, 12, 29):
        D = simplex_dirs(d)
        G = D @ D.T
        off = G[~np.eye(len(D), dtype=bool)]
        print(f"   {d:>4} {'simplex':>9} {len(D):>4} {off.min():>12.9f}"
              f" {off.max():>12.9f} {-1.0 / d:>10.6f}"
              f" {max(abs(off.min() + 1 / d), abs(off.max() + 1 / d)):>9.1e}")
        D = cross_dirs(d)
        G = D @ D.T
        off = G[~np.eye(len(D), dtype=bool)]
        print(f"   {d:>4} {'cross':>9} {len(D):>4} {off.min():>12.9f}"
              f" {off.max():>12.9f} {'0 or -1':>10} {0.0:>9.1e}")

    head("A. zeta's closed forms, as a threshold-free ruler for the sampler")
    print("   The simplex core has zeta = 1/d and the cross-polytope")
    print("   zeta = 1/sqrt d, EXACTLY.  Sampling returns a min over sampled")
    print("   directions, hence an UPPER bound; the gap is the sampler's error")
    print("   and is what rule 7 pins here.")
    print()
    print(f"   {'d':>4} {'shape':>9} {'zeta exact':>12} {'zeta sampled':>14}"
          f" {'over-est':>10}")
    for d in (5, 12, 29):
        for shape, mk in (("simplex", simplex_dirs), ("cross", cross_dirs)):
            zt = zeta_exact(shape, d)
            zs = zeta_hat(mk(d))
            print(f"   {d:>4} {shape:>9} {zt:>12.6f} {zs:>14.6f}"
                  f" {zs - zt:>10.2e}")

    head("B. The families, and the four open-class gates, per d")
    print("   (1) admissible  (2) bounded cell: zeta > 0, by construction")
    print("   (3) escape set NON-NULL: exposure > 0   (4) mixed lengths")
    print()
    print("   Rule 19: the two equal-length simplex rows are the CALIBRATION")
    print("   rows -- they fail gate (4) on purpose and are the ones already")
    print("   known to escape, so a run where nothing escapes is visibly wrong.")
    print()
    for d in (5, 12):
        print(f"   --- d = {d} ---")
        print(f"   {'family':<38} {'m':>4} {'Lmin':>6} {'Lmax':>6}"
              f" {'minpair':>8} {'zeta':>8} {'mixed':>6} {'exposure':>9}"
              f"  open?")
        erng = np.random.default_rng(31337 + d)
        for name, mk in families(d):
            Y = mk()
            g = gates(Y)
            z = zeta_hat(Y, n=60000)
            fb, expo, br, md = BUR.exposure(d, Y, 4000, erng)
            ok = (g["admissible"] and z > 0 and expo > 1e-3 and g["mixed"])
            print(f"   {name:<38} {g['m']:>4} {g['Lmin']:>6.2f}"
                  f" {g['Lmax']:>6.2f} {g['minpair']:>8.3f} {z:>8.4f}"
                  f" {str(g['mixed']):>6} {expo:>9.4f}"
                  f"  {'YES' if ok else 'no'}")
        print()

    head("C. THE PSI-LESSON CHECK: does each parameter still move the object?")
    print("   soak_r3_AJDERISK-READ §3a's failure was a parameter that stopped")
    print("   being a coordinate at high d.  Each axis is varied here at d = 5,")
    print("   12 and 29 and the SPREAD of the exposure column is printed.  A")
    print("   spread that collapses at high d is a dead axis and must be")
    print("   reported as one, not run.")
    print()
    print(f"   {'axis':>26} {'d':>4} {'values':>28} {'spread':>9}  verdict")
    erng = np.random.default_rng(99)
    for d in (5, 12, 29):
        # axis 1: near/far split inside the simplex core
        vals = []
        for nn in (1, 2, 3):
            Y, _ = build(d, "simplex_split", 2.0, 8.0, nn, 0, 0.0, 20260808)
            vals.append(BUR.exposure(d, Y, 3000, erng)[1])
        sp = max(vals) - min(vals)
        print(f"   {'near/far split n_near':>26} {d:>4}"
              f" {'/'.join(f'{v:.3f}' for v in vals):>28} {sp:>9.4f}"
              f"  {'LIVE' if sp > 1e-3 else 'DEAD'}")
        # axis 2: far length
        vals = []
        for Lf in (4.0, 8.0, 16.0):
            Y, _ = build(d, "simplex_split", 2.0, Lf, 1, 0, 0.0, 20260808)
            vals.append(BUR.exposure(d, Y, 3000, erng)[1])
        sp = max(vals) - min(vals)
        print(f"   {'far length L_far':>26} {d:>4}"
              f" {'/'.join(f'{v:.3f}' for v in vals):>28} {sp:>9.4f}"
              f"  {'LIVE' if sp > 1e-3 else 'DEAD'}")
        # axis 3: surrounding-ness, by shape and by padding
        vals = []
        for npad in (0, 6, 14):
            Y, meta = build(d, "simplex_split", 2.0, 8.0, 1, npad, 6.0,
                            20260808)
            vals.append(BUR.exposure(d, Y, 3000, erng)[1])
        sp = max(vals) - min(vals)
        print(f"   {'surrounding-ness n_pad':>26} {d:>4}"
              f" {'/'.join(f'{v:.3f}' for v in vals):>28} {sp:>9.4f}"
              f"  {'LIVE' if sp > 1e-3 else 'DEAD'}")

    head("D. Padding: requested vs achieved, per d")
    print("   The padding acceptance is on PAIRWISE DISTANCE, so unlike psi it")
    print("   should get EASIER with d.  Checked rather than assumed.")
    print()
    print(f"   {'d':>4} {'requested':>10} {'achieved':>9} {'m total':>8}")
    for d in (5, 12, 29):
        for npad in (6, 14):
            Y, meta = build(d, "simplex_split", 2.0, 8.0, 1, npad, 6.0,
                            20260808)
            print(f"   {d:>4} {meta['requested_pad']:>10}"
                  f" {meta['achieved_pad']:>9} {len(Y):>8}")

    head("E. TWO INSTRUMENT CAVEATS, both found by this run's own columns")

    print("   (i) THE SAMPLED ZETA IS UNRELIABLE AT HIGH d, so do not use it.")
    print("   §A shows the sampler over-reading 1/d by 5.6x at d = 29: finding")
    print("   the worst direction needs exponentially many draws.  It is not")
    print("   needed, because condition (2) has a PROOF, not a measurement:")
    print("   the core positively spans by construction, and ADDING points can")
    print("   only raise max_j <u,yhat_j> pointwise, so")
    print()
    print("      zeta(core + padding) >= zeta(core) = 1/d (simplex),")
    print("                                        1/sqrt d (cross-polytope),")
    print()
    print("   a PROVED lower bound that is d-stable.  Checked below: padding")
    print("   never lowers the sampled zeta either.")
    print()
    print(f"   {'d':>4} {'n_pad':>6} {'zeta sampled':>13} {'core exact 1/d':>15}"
          f" {'sampled >= exact?':>18}")
    for d in (5, 12, 29):
        for npad in (0, 6, 14):
            Y, _ = build(d, "simplex_split", 2.0, 8.0, 1, npad, 6.0, 20260808)
            zs = zeta_hat(Y, n=40000)
            print(f"   {d:>4} {npad:>6} {zs:>13.6f} {1.0 / d:>15.6f}"
                  f" {str(zs >= 1.0 / d - 1e-9):>18}")

    print()
    print("   (ii) THE EXPOSURE COLUMN SATURATES, and this is the psi lesson")
    print("   happening to MY OWN instrument.  §C reads DEAD on every axis at")
    print("   d = 12 and 29 -- but the values there are 1.0000, not 0.0000.")
    print("   That is SATURATION, not burial: essentially the whole cell")
    print("   escapes the hull at high d, so")
    print()
    print("      exposure is a GATE (0 = buried, >0 = open) at every d,")
    print("      and a COORDINATE only up to d ~ 12.")
    print()
    print("   The gate is what the burial verdict needs and it still works;")
    print("   what it cannot do above d ~ 12 is RANK families or show that a")
    print("   parameter moved anything.  So §C's DEAD verdicts must NOT be")
    print("   read as dead axes -- they are an exhausted measuring stick, and")
    print("   axis liveness at high d has to be re-tested against the de-risk's")
    print("   own graded columns (c_true, c_req, headroom).  That is")
    print("   checkpoint 2, and it now carries an extra obligation because of")
    print("   this row.")
    print()
    print("   Rule 19, stated against myself: a column reading 1.0000 on every")
    print("   family at d = 12 could not have distinguished a good family set")
    print("   from a bad one, and would have been reported as a clean pass.")

    print("\n" + BAR)
    print("end of reader25_openclass.py")
    print(BAR)


if __name__ == "__main__":
    main()
