"""ajp1_confine_d5.py -- IS THE Psi <-> OPENNESS COUPLING REAL, OR THE GENERATOR'S?

Agent ajp1, 2026-08-08.  Generator for chain/ajp1_confine_d5.txt.
Commissioned by the coordinator from ajp1_NOTES.md §8 item 1.

THE QUESTION.  Checkpoint 2 (ajp1_NOTES §6) found the measure bound failing on
the open class because the minorant ceiling h_t(Psi_j)^d collapses to 1 as a
cell reaches phi_j = 90 deg, and read the failure as structural.  But BOTH
existing open-class generators (reader25_openclass_derisk.shell_minus and
qforce1_corner.shell_minus) reach openness by DELETING from a dense shell, and
deletion moves confinement and openness together by construction.  That is
rule 19's capped-parameter hazard: a coupling observed along the only axis ever
varied is not evidence that the coupling is structural.

THE DECOUPLING, which is why a non-deletion generator can settle it.  For an
EQUAL-LENGTH configuration the two are controlled by different things:

  * Psi_j <= arccos(zeta_z / t_j), and for equal lengths zeta_z/t_j = zeta_yhat
    exactly -- so CONFINEMENT depends only on the DIRECTIONS, not on L.
  * Escape needs the cell to poke out of conv C + B, i.e. roughly
    |x| = L/(2 g(u)) > r_C(u) + 1 = L r(u) + 1 -- so OPENNESS is controlled by
    the SCALE L at fixed directions.

So (directions, L) are two independent knobs where deletion offers one.  The
D5-direction shell has zeta_yhat = 0.6325, hence Psi_max = 50.77 deg at EVERY
L, and the crude estimate above predicts it opens at about L = 6.3.

THE THIRD CONDITION is what makes this non-trivial: a configuration must also
be BINDING (c_req > 0), and stretching L makes the inscribed caps carry the
whole target, so (CAP) closes it and c_req goes negative.  The real question is
therefore whether the TRIPLE corner

        confined (Psi_max small)  AND  open (exposure > 0)  AND  binding (c_req > 0)

is inhabited.  This file sweeps it with generators that never delete a point.

READ-ONLY IMPORTS: reader25_openclass_derisk.columns (c_req, c_true, exposure),
qforce1_hullq.objects (the rho_hull column, for the coordinator's Q amendment:
whether the pointwise-vs-measure split is itself Q-dependent).
"""

import itertools
import math
import sys

import numpy as np
import mpmath as mp
from scipy.optimize import linprog
from scipy.spatial import ConvexHull

import ajp1_measure as am
import reader25_openclass_derisk as ROC
import qforce1_hullq as QH

mp.mp.dps = 25
D = 5
DEG = mp.pi / 180
N_A = 600_000
N_PW = 200_000


# --------------------------------------------------------------- cores

def d5_dirs():
    V = []
    for i, k in itertools.combinations(range(D), 2):
        for si in (1, -1):
            for sk in (1, -1):
                v = np.zeros(D); v[i], v[k] = si, sk
                V.append(v / math.sqrt(2))
    return np.array(V)


def cross_dirs():
    V = []
    for i in range(D):
        for s in (1.0, -1.0):
            v = np.zeros(D); v[i] = s
            V.append(v)
    return np.array(V)


def simplex_dirs():
    """Regular simplex: rows of I - J/(d+1) in an orthonormal basis of their
    own row space (reader25_OPENCLASS-NOTES §3's correction, re-derived)."""
    n = D + 1
    M = np.eye(n) - np.ones((n, n)) / n
    U, s, Vt = np.linalg.svd(M)
    B = Vt[:D]
    V = M @ B.T
    return V / np.linalg.norm(V, axis=1)[:, None]


CORES = {'D5(40)': d5_dirs, 'cross(10)': cross_dirs, 'simplex(6)': simplex_dirs}


# ------------------------------------------------------- length profiles

def uniform(V, L):
    return L * V


def two_scale(V, L_near, L_far, axis=0, frac=0.5):
    """Non-deletion: EVERY direction is kept; a geometric half is pushed out.
    The split is by <yhat, e>, so it is a property of the configuration and
    not a random choice."""
    proj = V[:, axis]
    thr = np.quantile(proj, 1.0 - frac)
    L = np.where(proj >= thr, L_far, L_near)
    return L[:, None] * V


def graded(V, L_near, L_far, axis=0):
    w = (V[:, axis] + 1.0) / 2.0
    L = L_near + (L_far - L_near) * w
    return L[:, None] * V


# ------------------------------------------------------------- measures

class ZetaOfRefused(ValueError):
    """`zeta_of` has no value for this point set and refuses to invent one."""


def zeta_of(X, on_degenerate="nan"):
    """min_u max_j <u, x_j> = inradius of conv{x_j} about 0 (negative if 0 is
    outside).  Exact via the hull's facet distances.  When the hull is
    DEGENERATE this REFUSES -- it returns NaN, or raises with
    `on_degenerate="raise"`.

    THE FALLBACK THIS REPLACES, and why it had to go (docket item 63 item (i);
    repaired 2026-09-03 by LANE HYGIENE at the coordinator's granted rule-2 edit
    pass).  The original fallback returned a 200 000-direction Monte-Carlo
    max-min.  That number is not this function's object at all: a SAMPLED max-min
    over a finite direction set is POSITIVE WITH PROBABILITY 1 on a degenerate
    hull, where the true value is 0.  The clause that consumes it reads
    `zeta_z > 0` and means "the cell is bounded", so the fallback made EVERY
    rank-deficient -- hence unbounded -- configuration PASS a boundedness test,
    with a message that says "(unbounded cell)" in the branch it never took.
    `smallarity1_smallsearch.py` piece D3 measures this directly, and the ledger's
    section 1 dictionary separates the two objects (zeta_yhat vs zeta_z;
    `org2_ZETA-COORD.md` section 0).

    NaN IS THE DEFAULT BECAUSE IT FAILS SAFE AT THE CONSUMER, not because it is
    gentler.  The committed clause is `if span_floor and not (zz > 0.0): reject`,
    and `not (nan > 0.0)` is True, so a refusal REJECTS the configuration.  A
    caller that would rather stop than continue passes `on_degenerate="raise"`.
    """
    X = np.asarray(X, float)
    try:
        h = ConvexHull(X)
    except Exception as exc:
        msg = ("zeta_of: the hull of %d points in R^%d is degenerate (%s: %s) — "
               "REFUSED. The Monte-Carlo fallback that used to run here returned "
               "a sampled max-min, which is positive with probability 1 and is "
               "not this function's object."
               % (X.shape[0], X.shape[1] if X.ndim > 1 else 0,
                  type(exc).__name__, str(exc).split("\n")[0][:80]))
        if on_degenerate == "raise":
            raise ZetaOfRefused(msg) from exc
        if on_degenerate != "nan":
            raise ValueError("zeta_of: on_degenerate must be 'nan' or 'raise', "
                             "not %r" % (on_degenerate,))
        print(msg, file=sys.stderr)
        return float("nan")
    A, b = h.equations[:, :-1], h.equations[:, -1]
    return float(np.min(-b / np.linalg.norm(A, axis=1)))


def admissible(Y):
    Yh = Y / np.linalg.norm(Y, axis=1)[:, None]
    m, d = Yh.shape
    A_eq = np.vstack([Yh.T, np.ones(m)])
    b_eq = np.concatenate([np.zeros(d), [1.0]])
    ok = linprog(np.zeros(m), A_eq=A_eq, b_eq=b_eq,
                 bounds=[(0, None)] * m, method='highs').status == 0
    return ok, zeta_of(Yh)


def packing_ok(Y):
    Dm = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2) + np.eye(len(Y)) * 99
    return float(Dm.min()) >= 2.0 - 1e-9 and float(np.linalg.norm(Y, axis=1).min()) >= 2.0 - 1e-9


def pointwise_floors(Y, Phi, n=N_PW, seed=31):
    """min F^d and min rho_hull^d over the RESIDUE region, i.e. the two
    pointwise floors the coordinator's Q amendment is about.  rho_hull comes
    from qforce1_hullq.objects read-only and is a LOWER bound on the truth, so
    the hull column understates."""
    rng = np.random.default_rng(seed)
    Z = 2.0 * Y / (np.linalg.norm(Y, axis=1) ** 2)[:, None]
    t = np.linalg.norm(Z, axis=1)
    mnF = mnH = np.inf
    done = 0
    while done < n:
        b = min(20000, n - done)
        U = rng.standard_normal((b, D))
        U /= np.linalg.norm(U, axis=1)[:, None]
        o = QH.objects(U, Y, fw_screen=150)
        Pr = U @ Z.T
        j = Pr.argmax(axis=1)
        a = np.clip(Pr.max(axis=1) / t[j], -1.0, 1.0)
        res = np.arccos(a) > np.maximum(Phi[j], 0.0)
        if res.any():
            mnF = min(mnF, float(o['F'][res].min()))
            mnH = min(mnH, float(o['hull'][res].min()))
        done += b
    return mnF ** D, mnH ** D


def score(name, Y):
    if not packing_ok(Y):
        return dict(name=name, skip='packing violated')
    adm, zy = admissible(Y)
    Z = 2.0 * Y / (np.linalg.norm(Y, axis=1) ** 2)[:, None]
    t = np.linalg.norm(Z, axis=1)
    zz = zeta_of(Z)
    # Psi_j <= arccos(zeta_z / t_j): SOUND upper bound, cheap.  Values > 1 mean
    # the bound is vacuous for that claimant.
    ratio = np.clip(zz / t, -1.0, 1.0)
    Psi = np.arccos(ratio)
    Psi = np.where(zz / t > 1.0, 0.0, Psi)
    Phi = am.inradius_cap(Z)
    a, se = am.cell_measures(Z, n=N_A, seed=777)
    a_lo = np.maximum(a - 3 * se, 0.0)
    for j in range(len(Z)):
        a_lo[j] = max(a_lo[j], float(am.sigma_cap(D, max(Phi[j], 0.0))))
    cells = [dict(t=float(t[j]), Phi=max(float(Phi[j]), 0.0),
                  Psi=float(Psi[j]), a=float(a_lo[j])) for j in range(len(Z))]
    R = am.assemble(D, cells)
    col = ROC.columns(D, Y)
    pwF, pwH = pointwise_floors(Y, Phi)
    return dict(name=name, m=len(Y), adm=adm, zy=zy, zz=zz,
                Lmin=float((2 / t).min()), Lmax=float((2 / t).max()),
                Psimax=float(np.degrees(Psi).max()),
                expo=col['expo'], c_req=col['c_req'], c_true=col['c_true'],
                c_bnd=float(R['c_bound']), ratio=float(R['ratio']),
                capplus=float(R['capplus_ratio']), truth=col['ratio'],
                pwF=pwF, pwH=pwH, skip=None)


def main():
    P = []
    w = P.append
    w("ajp1_confine_d5.txt -- generator: chain/ajp1_confine_d5.py (agent ajp1, 2026-08-08)")
    w("Psi_max against exposure over NON-DELETION generators, d = 5.")
    w("Commissioned from ajp1_NOTES.md §8 item 1.  Psi is the SOUND upper bound")
    w("arccos(zeta_z/t_j); exposure, c_req, c_true from reader25_openclass_derisk")
    w("read-only; the rho_hull column from qforce1_hullq read-only.")
    w("")
    w("CONFINED means Psi_max <= 59.08 deg, the threshold at which the certificate")
    w("stops clearing on the D5 shell (ajp1_NOTES §3.1).  OPEN means hull-cap")
    w("exposure > 1e-3.  BINDING means c_req > 0.")
    w("")
    fams = []
    V5, Vx, Vs = d5_dirs(), cross_dirs(), simplex_dirs()
    for L in (2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 6.5, 7.0, 8.0, 10.0):
        fams.append((f"D5 dirs uniform L={L}", uniform(V5, L)))
    for L in (2.0, 3.0, 4.0, 6.0, 8.0):
        fams.append((f"cross dirs uniform L={L}", uniform(Vx, L)))
    for L in (2.0, 4.0, 8.0):
        fams.append((f"simplex dirs uniform L={L}", uniform(Vs, L)))
    for lf in (2.5, 3.0, 4.0, 6.0, 8.0):
        for fr in (0.25, 0.5):
            fams.append((f"D5 two-scale frac={fr} L_far={lf}", two_scale(V5, 2.0, lf, frac=fr)))
    for lf in (3.0, 5.0, 8.0):
        fams.append((f"D5 graded L_far={lf}", graded(V5, 2.0, lf)))
    for lf in (3.0, 6.0):
        fams.append((f"cross two-scale L_far={lf}", two_scale(Vx, 2.0, lf, frac=0.5)))

    rows = []
    w(f"{'family':<32}{'m':>4}{'ADM':>5}{'Lmin':>6}{'Lmax':>6}{'zeta_z':>8}"
      f"{'Psimax':>8}{'expo':>8}{'c_req':>9}{'c_bnd':>8}{'bound':>8}{'truth':>8}"
      f"{'CONF':>6}{'OPEN':>6}{'BIND':>6}")
    for nm, Y in fams:
        r = score(nm, Y)
        if r.get('skip'):
            w(f"{nm:<32} SKIPPED: {r['skip']}")
            continue
        rows.append(r)
        conf = r['Psimax'] <= 59.08
        opn = r['expo'] > 1e-3
        bind = r['c_req'] > 0
        r.update(conf=conf, opn=opn, bind=bind)
        w(f"{nm:<32}{r['m']:>4}{('y' if r['adm'] else '*N*'):>5}{r['Lmin']:>6.2f}"
          f"{r['Lmax']:>6.2f}{r['zz']:>8.4f}{r['Psimax']:>8.2f}{r['expo']:>8.4f}"
          f"{r['c_req']:>9.3f}{r['c_bnd']:>8.3f}{r['ratio']:>8.4f}{r['truth']:>8.3f}"
          f"{('Y' if conf else '.'):>6}{('Y' if opn else '.'):>6}{('Y' if bind else '.'):>6}")
    w("")

    w("A. THE DECOUPLING TEST -- does confinement move independently of openness?")
    eq = [r for r in rows if r['Lmax'] - r['Lmin'] < 1e-9 and r['adm']]
    byc = {}
    for r in eq:
        byc.setdefault(r['name'].split(' uniform')[0], []).append(r)
    for core, rs in byc.items():
        ps = sorted({round(x['Psimax'], 2) for x in rs})
        es = [x['expo'] for x in sorted(rs, key=lambda x: x['Lmin'])]
        w(f"   {core:<16} equal-length, L from {min(x['Lmin'] for x in rs):.1f} to"
          f" {max(x['Lmin'] for x in rs):.1f}:")
        w(f"       Psi_max takes {len(ps)} distinct values {ps}  <- set by the DIRECTIONS")
        w(f"       exposure runs {min(es):.4f} .. {max(es):.4f}          <- set by the SCALE")
    w("   Rule 19: both columns move, so neither is a constant reported N times.")
    w("   If Psi_max is one value while exposure sweeps its whole range, then")
    w("   confinement and openness are INDEPENDENT knobs and the deletion axis")
    w("   was conflating them.")
    w("")

    w("B. THE TRIPLE CORNER -- confined AND open AND binding")
    trip = [r for r in rows if r['adm'] and r['conf'] and r['opn'] and r['bind']]
    co = [r for r in rows if r['adm'] and r['conf'] and r['opn']]
    w(f"   confined AND open:                 {len(co)} of {len(rows)} rows")
    w(f"   confined AND open AND binding:     {len(trip)} of {len(rows)} rows")
    if co:
        w("   confined AND open rows, with c_req beside them:")
        for r in co:
            w(f"      {r['name']:<32} Psi {r['Psimax']:6.2f}  expo {r['expo']:.4f}"
              f"  c_req {r['c_req']:+9.3f}  c_bnd {r['c_bnd']:8.3f}"
              f"  bound {r['ratio']:.4f}  {'BINDING' if r['bind'] else '(CAP) already closes it'}")
    if trip:
        w("   >>> THE TRIPLE CORNER IS INHABITED.  On each member, does the")
        w("       certificate clear?")
        for r in trip:
            w(f"      {r['name']:<32} c_bnd {r['c_bnd']:.3f} vs c_req {r['c_req']:.3f}"
              f"   -> {'COVERED' if r['c_bnd'] >= r['c_req'] else 'NOT covered'}")
    else:
        w("   >>> THE TRIPLE CORNER IS EMPTY on this generator.  Every confined-")
        w("       and-open row has c_req <= 0, i.e. the inscribed caps already")
        w("       carry the target and (CAP) closes it without any A_j bound.")
    w("")

    w("C. THE COORDINATOR'S Q AMENDMENT -- is the pointwise/measure split Q-dependent?")
    w("   (min F)^5 and (min rho_hull)^5 on the RESIDUE region, against c_req.")
    w("   A row where the hull floor clears c_req is discharged POINTWISE with the")
    w("   larger Q and needs no measure bound at all.")
    w(f"   {'family':<32}{'c_req':>9}{'(min F)^5':>11}{'(min rho)^5':>13}{'GAIN':>9}"
      f"{'F pw?':>7}{'hull pw?':>10}{'measure?':>10}")
    for r in rows:
        if not r['adm'] or r['c_req'] <= 0:
            continue
        w(f"   {r['name']:<32}{r['c_req']:>9.3f}{r['pwF']:>11.4f}{r['pwH']:>13.4f}"
          f"{r['pwH']-r['pwF']:>9.4f}{('yes' if r['pwF']>=r['c_req'] else 'no'):>7}"
          f"{('yes' if r['pwH']>=r['c_req'] else 'no'):>10}"
          f"{('yes' if r['c_bnd']>=r['c_req'] else 'no'):>10}")
    w("")
    w("D. SCOPE AND CAPPED PARAMETERS")
    w("   d = 5 only.  Three direction cores (D5 40, cross 10, simplex 6) and three")
    w("   length profiles (uniform, two-scale by a geometric half, graded along an")
    w("   axis).  Psi is the zeta-based UPPER bound, so every c_bnd here is")
    w("   CONSERVATIVE against the exact enumeration -- a row that clears really")
    w("   clears; a row that fails might clear with the exact Psi.  |A_j| is Monte")
    w("   Carlo at a 3-s.e. lower bound.  rho_hull is a Frank-Wolfe lower bound, so")
    w("   the hull column understates.  No configuration here is a search result:")
    w("   these are constructions, and a construction bounds the corner from BELOW")
    w("   (it can show inhabited, never empty).")
    return "\n".join(P)


if __name__ == '__main__':
    t = main()
    print(t)
    with open('ajp1_confine_d5.txt', 'w') as f:
        f.write(t + "\n")
