#!/usr/bin/env python3
"""WIDTH1 -- the COUPLED credit-free enclosure, and the term-by-term reading of the committed one.

STATUS: LIVE (prototype module; certifies nothing by itself).  LANE WIDTH, agent `width1`,
2026-09-12.  Registry shard chain/registry.d/enclosure-width-mechanism-cluster--width1.md.
Imports READ-ONLY (rule 2): smalldesign2_lcds (the tables), splitwave1_t6tree (ilo_at, exact_SS,
lift_SS, pair_rect_feasible -- the fleet's pinned engine, CONTENT-HASH 8b90487262d01a7b).

THE OBJECT.  The committed credit-free bound at an angle box B = prod_p [glo_p, ghi_p] is

    I_lo(B) = sum_b lo_( max( max_k [A_k(b) - c_k SL_b], Cb_b, 0 ) - SS_b ),
    A_k(b) = 2m/(k+1) Cb_b,   c_k = 2/(k(k+1)),
    SL_b = sum_p Lam_b(glo_p)            -- the Dawson-Sankoff pair sum, read at the LOWER angles,
    SS_b = max over norm profiles r feasible under the packing constraint AT THE UPPER ANGLES
           of sum_j Ssm_b(r_j)           -- the Boole small-cap sum.

Every band term is non-increasing in SL_b and in SS_b, so reading SL at the lower corner and
SS at the upper corner is sound.  IT IS ALSO THE WHOLE WIDTH LOSS at the cluster boxes: the
two readings sit at OPPOSITE corners, and NO configuration attains both, because a pair at
angle gamma_p forces its members' norms to satisfy the packing inequality

    r_i^2 + r_j^2 - 2 r_i r_j cos gamma_p >= 4,   i.e.   gamma_p >= gamma_min(r_i, r_j),

and gamma_min is NON-INCREASING in each norm (d/dr_i of its cosine is proportional to
r_i^2 - r_j^2 + 4 >= 0 on [2, 2 sqrt 2]^2).  A small pair angle therefore needs LARGE norms,
and large norms make SS SMALL.  The adversary who maximises SL by putting every pair at the
box's lower angle is forced to a profile that minimises SS, and vice versa.

THE COUPLED ENCLOSURE.  Partition [L_min, 2 sqrt 2] into K cells per claimant (exact_SS's own
partition).  For a cell assignment u in [K]^m, with cell u_j = [e_u, e_{u+1}]:
  * feasible iff for every pair the rectangle contains a packing at the box's upper angle
    (pair_rect_feasible, the engine's own four-corner test -- exact for a convex q);
  * SS_b(u) := sum_j Ssm_b(e_{u_j})          -- the sup over the cell (Ssm non-increasing in r);
  * SL_b(u) := sum_p Lam_b( max(glo_p, gamma_min(e_{u_i+1}, e_{u_j+1})) )
                                             -- the sup over the cell: inside the cell every
                                                configuration's pair angle is >= glo_p AND
                                                >= gamma_min at the cell's UPPER corner (the
                                                smallest floor in the cell), and Lam is
                                                non-increasing in the angle.
  * M_{b,k} := hi_( max over feasible u of c_k SL_b(u) + SS_b(u) ).
Then, since min over configurations of a max is at least the max of the mins,

    I_lo^coupled(B) = sum_b lo_( max( max_k lo_(A_k(b) - M_{b,k}), Cb_b - SSmax_b, -SSmax_b ) )

is a lower bound on the committed bound's value at EVERY angle vector of the box (PSD or
not), hence a sound box enclosure of the same object; it is >= the committed I_lo(B) up to
the cell discretisation, and the prototype takes max(committed, coupled) so it is never
below the parent.  It equals inf over the box of the POINT value up to the discretisation,
because for fixed r the adversary's best angle on every pair is its floor.

WHAT IS NOT CLAIMED.  Nothing about theta; nothing about PSD-ness (both evaluations ignore
it, as the committed point evaluation does).  The enumeration is over K^m cells and is
exact for the cell objective; no branch-and-bound heuristic is load-bearing.
"""
import hashlib
import itertools
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import smalldesign2_lcds as sd2            # READ-ONLY (rule 2)
import splitwave1_t6tree as eng            # READ-ONLY (rule 2): ilo_at, exact_SS, lift_SS

SQRT8 = sd2.SQRT8


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    files = [os.path.abspath(__file__)]
    for mod in ("smalldesign2_lcds", "splitwave1_t6tree", "smalldesign3_lcds2",
                "thetacert1_theta_cert_v2", "theta6a_t6batch"):
        p = os.path.join(HERE, mod + ".py")
        if os.path.exists(p):
            files.append(p)
    for f in sorted(files):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ the committed bound, split
def ilo_split(tb, m, L_min, g_SL, g_SS, exact=True):
    """The committed assembly with the SL term read at angles g_SL and the SS term (packing
    constraint) read at angles g_SS.  ilo_at(glo, ghi) == ilo_split(glo, ghi); the corner
    point == ilo_split(ghi, ghi).  Returns (I_lo, SL vector, SS vector, kvec)."""
    SL = np.zeros(tb.NB)
    for g in g_SL:
        SL = SL + tb.lam_hi(g)
    SL = sd2.hi_(SL, m * m)
    if exact:
        SS, prof, _ok, _np = eng.exact_SS(tb, m, L_min, tuple(g_SS))
        SSl, _R, _e2, _nf2 = eng.lift_SS(tb, m, L_min, tuple(g_SS))
        SS = np.minimum(SS, SSl)
    else:
        SS, _R, _e, _nf = eng.lift_SS(tb, m, L_min, tuple(g_SS))
    val, kvec = sd2.ints_lo_from(tb, m, SL, SS)
    return float(val), SL, SS, kvec


def band_terms(tb, m, SL, SS):
    """Per band: the winning candidate and the assembled term (before the final lo_)."""
    Cb = tb.Cb_lo
    kmax = m + 3
    ks = np.arange(1, kmax + 1, dtype=np.float64)
    cand = (2.0 * m / (ks[:, None] + 1.0)) * Cb[None, :] \
        - (2.0 / (ks[:, None] * (ks[:, None] + 1.0))) * SL[None, :]
    cand = sd2.lo_(cand, 8.0)
    allc = np.vstack([cand, Cb[None, :], np.zeros((1, tb.NB))])
    jj = np.argmax(allc, axis=0)
    best = allc[jj, np.arange(tb.NB)]
    return best - SS, jj + 1


# ------------------------------------------------------------------ the coupled enclosure
def _bcast(tab, axes, m, K):
    """A (K, K) (or (K,)) table placed on the named axes of a (K,)*m array."""
    shape = [1] * m
    for ax in axes:
        shape[ax] = K
    return tab.reshape(shape)


def coupled_ilo(tb, m, L_min, glo, ghi, K=8, plant="off", return_argmax=False):
    """(I_lo^coupled, info).  info: dict with per-band M, kvec, SSmax, npop (feasible cells),
    and the argmax cell's floors (an angle vector INSIDE the box at which the point value
    should sit within the discretisation of the coupled value -- the rule-7 check's sharpest
    point).

    plant: 'off' | 'floor-lower' (read gamma_min at the cell's LOWER corner -- a LARGER floor,
    a SMALLER Lam, an UNSOUND bound that the point check must catch) | 'ss-upper' (read Ssm at
    the cell's UPPER edge -- an unsound SS)."""
    npair = m * (m - 1) // 2
    prs = list(itertools.combinations(range(m), 2))
    E = np.array([L_min + (SQRT8 - L_min) * k / K for k in range(K + 1)])
    lo_e, up_e = E[:-1], E[1:]
    # gamma_min at the cell pair's UPPER corner (the smallest floor in the cell)
    # PLANTS (rule 19): 'floor-lower' reads the floor at the cell's LOWER norm corner (a larger
    # floor, a smaller Lam: unsound); 'ss-upper' reads Ssm at the cell's UPPER edge (unsound);
    # 'both-in' does both -- each term at the corner most favourable to the bound, which no
    # single configuration of the cell attains, so the exact-configuration value at the cell's
    # upper norm corner with angles at the TRUE floors must lie BELOW it at any K.  That is the
    # plant the soundness check must catch without depending on the discretisation.
    corner = lo_e if plant in ("floor-lower", "both-in") else up_e
    c = (corner[:, None] ** 2 + corner[None, :] ** 2 - 4.0) / (2.0 * corner[:, None] * corner[None, :])
    gmin = np.arccos(np.clip(c, -1.0, 1.0))                      # (K, K)
    # per-cell SS sup: Ssm at the cell's lower edge  -> (NB, K)
    ss_edge = up_e if plant in ("ss-upper", "both-in") else lo_e
    ssm = np.stack([tb.ssm_hi(float(e)) for e in ss_edge], axis=1)   # (NB, K)
    # per pair: feasibility (K, K) by the engine's own four-corner test, and the Lam index
    feas = []
    J = []
    for q in range(npair):
        cg = math.cos(min(math.pi, max(0.0, ghi[q])))
        F = np.zeros((K, K), dtype=bool)
        for u in range(K):
            for v in range(K):
                F[u, v] = eng.pair_rect_feasible(E[u], E[u + 1], E[v], E[v + 1], cg)
        feas.append(F)
        gfl = np.maximum(glo[q], gmin)
        J.append(np.minimum(np.floor(np.maximum(0.0, gfl) / tb.dgam).astype(int), tb.NPSI))
    shape = (K,) * m
    mask = np.ones(shape, dtype=bool)
    for q, (i, j) in enumerate(prs):
        mask &= _bcast(feas[q], (i, j), m, K)
    npop = int(mask.sum())
    if npop == 0:
        return None, {"npop": 0, "reason": "no feasible cell: the box holds no packing"}
    # ---- PER CELL, the committed assembly at the cell's own (SL sup, SS sup); then the MIN
    # over feasible cells.  Every configuration of the box lies in some feasible cell, and the
    # cell's assembled value is a lower bound at every configuration of that cell (each band
    # term is non-increasing in SL_b and SS_b), so the min over cells is a lower bound over the
    # whole box.  Taking the min of the TOTAL (not per band, not per k) removes the two
    # "adversary picks a different configuration per band / per k" losses that a per-band
    # componentwise maximum would pay.
    kmax = m + 3
    ks = np.arange(1, kmax + 1, dtype=np.float64)
    ck = 2.0 / (ks * (ks + 1.0))
    ak = 2.0 * m / (ks + 1.0)
    Cb = tb.Cb_lo
    flat = np.flatnonzero(mask)
    total = np.zeros(npop)
    SLcells = []
    SScells = []
    for b in range(tb.NB):
        SLa = np.zeros(shape)
        for q, (i, j) in enumerate(prs):
            SLa += _bcast(tb.Lam_hi[b][J[q]], (i, j), m, K)
        SLm = sd2.hi_(SLa.reshape(-1)[flat], m * m)          # the feasible cells only, flat
        SSa = np.zeros(shape)
        for j in range(m):
            SSa += _bcast(ssm[b], (j,), m, K)
        SSm = sd2.hi_(SSa.reshape(-1)[flat], m + 2.0)
        best = np.full(npop, float(Cb[b]))                     # the onecap candidate
        best = np.maximum(best, 0.0)                           # the zero candidate
        for t in range(kmax):
            best = np.maximum(best, sd2.lo_(ak[t] * Cb[b] - ck[t] * SLm, 8.0))
        total += best - SSm
        SLcells.append(SLm)
        SScells.append(SSm)
    total = sd2.lo_(total, 2 * tb.NB + 4.0)
    imin = int(np.argmin(total))
    val = float(total[imin])
    arg = np.unravel_index(int(flat[imin]), shape)
    info = {"npop": npop, "K": K, "plant": plant,
            "SL_argmin": np.array([s[imin] for s in SLcells]),
            "SS_argmin": np.array([s[imin] for s in SScells])}
    if return_argmax:
        # the argmin cell's floors: an angle vector inside the box, and the cell's norm corner
        floors = []
        for q, (i, j) in enumerate(prs):
            floors.append(float(max(glo[q], gmin[arg[i], arg[j]])))
        info["argmin_cells"] = tuple(int(a) for a in arg)
        info["argmin_norms_lo"] = tuple(float(lo_e[a]) for a in arg)
        info["argmin_norms_hi"] = tuple(float(up_e[a]) for a in arg)
        info["argmin_floors"] = floors
    return val, info


def split_children(lo, hi, split_rad=math.radians(60.0)):
    """The tree's own split rule: widest coordinate, at 60 deg if it straddles, else midpoint."""
    w = [h - l for l, h in zip(lo, hi)]
    k = int(np.argmax(w))
    mid = 0.5 * (lo[k] + hi[k])
    fired = False
    if lo[k] < split_rad < hi[k]:
        mid = split_rad
        fired = True
    c0 = (tuple(lo), tuple(hi[:k]) + (mid,) + tuple(hi[k + 1:]))
    c1 = (tuple(lo[:k]) + (mid,) + tuple(lo[k + 1:]), tuple(hi))
    return k, fired, c0, c1


if __name__ == "__main__":
    print(content_hash())
