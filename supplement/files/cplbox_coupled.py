#!/usr/bin/env python3
"""chain/cplbox_coupled.py -- LANE CPLBOX.  A CERTIFIED COUPLED BOX READING of the degree-3 union
bound: the cubic form's Gram-dependent part, y2 S2 + y3 S3 (y2 < 0 < y3), bounded below over an
angle box with S2 and S3 read at the SAME Gram, instead of s3cert's corner reading (S2 at the
box's lower corner, S3 at its upper corner), which throws the candidate's credit away by
half-width 8-12 deg (chain/s3cert_S3CERT.md sec 4.1).

Registry shard chain/registry.d/coupled-s2s3-box-reading--cplbox.md (written before this file).
chain/s3cert_triple.py and chain/smalldesign2_lcds.py are imported READ-ONLY (rule 2): the cubic
family, the uniform-B^3 triple volume Lambda3 and Theorem M are s3cert's; the tables are the
engine's.  This file adds NO theorem.  It adds an identity and a partition:

=========================================================================================
(1) THE DECOMPOSITION BY TRIPLES (an identity).  Per v-band, S2 = sum_{pairs p} Lam2(gamma_p) and
    S3 = sum_{triples t} Lam3(gamma_t), gamma_t the triple's three pair angles.  Every pair lies
    in exactly m - 2 triples, so
        y2 S2 + y3 S3  =  sum_t phi_t,     phi_t(a, b, c) = y3 Lam3(a, b, c) + (y2 / (m - 2)) (Lam2(a) + Lam2(b) + Lam2(c)).
    Hence, over a box B with per-triple projections B_t,
        min_B (y2 S2 + y3 S3)  >=  sum_t min_{B_t} phi_t,
    a RELAXATION (the ten triples' minimisers need not be consistent on shared pairs); its cost
    is measured in chain/cplbox_width_d5.txt against a float minimisation of the unrelaxed form
    (rule 13) and is printed beside the reading.

(2) THE CELL READING (a partition + s3cert's monotonicity).  Cut B_t into cells C.  On a cell,
    Lam2 is non-increasing in its angle (the engine's table, read at the cell's LOWER angle is
    an upper bound on the cell; y2 < 0 wants an upper bound) and Lam3 is non-increasing in each
    pair angle on the realizable set (Theorem M; read at the cell's clamped UPPER corner it is a
    lower bound on the cell; y3 > 0 wants a lower bound).  So on every cell
        phi_t  >=  y3 Lam3_lo(clamped upper corner of C) + (y2 / (m - 2)) sum Lam2_hi(lower corner of C)   =: phi_lo(C),
    and the true triple angles lie in SOME cell, so  min_{B_t} phi_t >= min_C phi_lo(C), PER BAND
    (the inequality holds at every v, so it integrates band by band; the componentwise min over
    cells is sound because each band's inequality holds separately).  With ONE cell this is
    s3cert's corner reading, exactly (ruler R-ONECELL); with nested refinement the reading never
    decreases (ruler R-REFINE) and converges to the relaxed minimum of (1).

(3) THE LATTICE TABLE.  For the tree, Lam3_lo is tabulated once per band at the lattice triples
    theta_k = g0 + k * delta, k = 0..N, over the root range [g0, GHI] = [41.4096, 110.7048] deg.
    NOT every triple in that range is realizable: a > b + c occurs once a exceeds 2 g0 = 82.8 deg
    (the first smoke test of this file tripped on (41.4, 41.4, 87.6) deg).  What IS true in the
    range, and asserted at import, is that the sum constraint a + b + c <= 2 pi is inactive
    (3 * 110.7 < 360, and 2 pi - 2 g0 = 277 deg > GHI), so s3cert's clamped corner
    (hi_a <- min(hi_a, hi_b + hi_c, 2 pi - lo_b - lo_c), iterated) depends on the cell's UPPER
    corner alone.  The table therefore stores, at every lattice triple U, Lam3_lo at clamp(U) --
    exactly the value s3cert's s3_box reads for any box whose clamped upper corner is U -- and
    the clamp's soundness is s3cert's (every realizable point below U is below clamp(U)).
    A CELL WITH NO REALIZABLE TRIPLE IS SKIPPED, not read: a cell [lo, hi]^3 meets the realizable
    set iff lo_a <= hi_b + hi_c for each of its three angles (if the hi corner fails a <= b + c,
    then (hi_b + hi_c, hi_b, hi_c) is realizable and lies in the cell exactly when
    lo_a <= hi_b + hi_c; at most one of the three can fail at the hi corner, and the sum
    constraint is inactive), which is the tree's own T2 test applied to the cell.  The true
    triple angles are realizable and lie in some unskipped cell, so the min over unskipped cells
    is sound; a triple ALL of whose cells are skipped means the box itself holds no Gram (the
    tree's T2 discards such a box before any reading; ruler R-INV's random boxes are not
    screened), and that triple is then read over ALL its cells -- s3cert's reading, a valid
    bound and not a sentinel -- and counted as `empty_triples` in the held line.
    A box is SNAPPED OUTWARD to the lattice (a larger box has a smaller minimum: sound) and read
    at a STRIDE s >= 1 lattice steps per cell (any stride is a partition, so any stride is
    sound; the stride is chosen so a box has about CELLS_PER_AXIS cells per axis, and it floors
    at 1 as the tree deepens).

The direction of every input, in words: Lam2 UPPER at the cell's lower corner, Lam3 LOWER at the
cell's upper corner, the per-band minimum over cells, outward float inflation on every sum.

HELD in every result line: d = 5 only (s3cert_triple refuses any other d), the lattice (N, delta
or 'memo'), the stride rule, the cubic indices, and s3cert_triple's own held line.
"""
import hashlib
import itertools
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import smalldesign2_lcds as sd2          # READ-ONLY (rule 2)
import s3cert_triple as s3t              # READ-ONLY (rule 2)

G0 = sd2.gamma_min(sd2.SQRT8, sd2.SQRT8)      # 41.4096 deg, the arithmetic floor
GHI = math.radians(110.7048)                   # the root range's upper angle (pointfix2 manifests)
CELLS_PER_AXIS = 24                            # target cells per axis of a triple's box (table mode)
# the range premise of docstring (3): the 2 pi clamp is inactive everywhere in [G0, GHI]^3
assert 3.0 * GHI < 2.0 * math.pi and GHI < 2.0 * math.pi - 2.0 * G0
STATS = {"boxes": 0, "cells": 0, "snapped": 0, "clamped_cells": 0, "nonreal_cells": 0, "empty_triples": 0}


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    files = [os.path.abspath(__file__)]
    for mod in ("s3cert_triple", "smalldesign2_lcds", "smalldesign1_probe", "smalldesign1_ds",
                "soakstock6_remsearch_v2"):
        p = os.path.join(HERE, mod + ".py")
        if os.path.exists(p):
            files.append(p)
    for f in sorted(files):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ============================================================ (1) the triple structure
def triple_struct(m):
    """(pairs, triples_as_pair_index_triples)."""
    pairs = list(itertools.combinations(range(m), 2))
    idx = {p: q for q, p in enumerate(pairs)}
    trip = [(idx[(a, b)], idx[(a, c)], idx[(b, c)]) for (a, b, c) in itertools.combinations(range(m), 3)]
    return pairs, trip


# ============================================================ (3) the lattice table
class Lam3Table:
    """Lam3_lo[band] at every lattice triple k1 <= k2 <= k3 of theta_k = G0 + k * delta.

    Built by `build(...)` (parallel over k1 slabs) and saved as an npz whose header names the
    generator's content hash; `load(...)` refuses a file whose s3cert_triple hash differs."""

    def __init__(self, N, table=None, hashes=None, NB=None):
        self.N = int(N)
        self.delta = (GHI - G0) / self.N
        self.theta = G0 + self.delta * np.arange(self.N + 1)
        self.table = table              # (n_triples, NB) float64, LOWER bounds
        self.hashes = hashes
        self.NB = NB
        n1 = self.N + 1
        # flat index of sorted (k1 <= k2 <= k3): a tetrahedral numbering
        self._off1 = np.array([self._tri_count(n1) - self._tri_count(n1 - k1) for k1 in range(n1)], dtype=np.int64)

    @staticmethod
    def _tri_count(n):
        return n * (n + 1) * (n + 2) // 6

    def n_entries(self):
        return self._tri_count(self.N + 1)

    def flat(self, k1, k2, k3):
        """Flat index of the SORTED triple (arrays ok)."""
        k1 = np.asarray(k1, dtype=np.int64)
        k2 = np.asarray(k2, dtype=np.int64)
        k3 = np.asarray(k3, dtype=np.int64)
        n1 = self.N + 1
        # within slab k1: pairs (k2, k3) with k1 <= k2 <= k3 < n1, numbered by (k2 - k1, k3 - k2)
        a = k2 - k1
        b = k3 - k2
        w = n1 - k1                       # width of the slab's triangle
        off2 = a * w - a * (a - 1) // 2   # rows before a: sum_{j<a} (w - j)
        return self._off1[k1] + off2 + b

    @classmethod
    def build(cls, tb, N, nproc=1, out=print, ns3=None, k1_range=None):
        """Evaluate Lam3_lo at every lattice triple; returns the (n_triples, NB) array (float64)."""
        t = cls(N, NB=tb.NB)
        n1 = N + 1
        tot = t.n_entries()
        arr = np.zeros((tot, tb.NB))
        k1s = range(n1) if k1_range is None else range(*k1_range)
        t0 = time.time()
        done = 0
        for k1 in k1s:
            for k2 in range(k1, n1):
                for k3 in range(k2, n1):
                    raw = (float(t.theta[k1]), float(t.theta[k2]), float(t.theta[k3]))
                    corner = s3t.clamp_corner(raw, (G0, G0, G0))     # the 2 pi term is inactive in range
                    if corner is None:
                        raise RuntimeError(f"lattice triple {raw} has no realizable clamp: the range premise is false")
                    lo, _hi = s3t.lambda3_corner(tb, corner, ns3)
                    arr[t.flat(k1, k2, k3)] = lo
                    done += 1
            if (k1 % 8) == 0 or k1 == n1 - 1:
                out(f"# build N={N} slab k1={k1}/{N} entries {done}/{tot} secs={time.time() - t0:.0f}")
        t.table = arr
        return t

    def save(self, path, extra=""):
        np.savez_compressed(path, N=self.N, NB=self.NB, table=self.table,
                            hashes=np.array([content_hash(), s3t.content_hash(), sd2.content_hash()]),
                            held=np.array([s3t.held_line() + " | " + extra]))

    @classmethod
    def load(cls, path, tb):
        z = np.load(path, allow_pickle=False)
        hashes = [str(x) for x in z["hashes"]]
        if hashes[1] != s3t.content_hash():
            raise RuntimeError(f"table {path} was built with s3cert_triple {hashes[1]}, this process has {s3t.content_hash()}")
        t = cls(int(z["N"]), table=z["table"], hashes=hashes, NB=int(z["NB"]))
        if t.NB != tb.NB:
            raise RuntimeError("table NB differs from the engine tables")
        return t

    def held(self):
        return f"lattice N={self.N} delta={math.degrees(self.delta):.4f}deg range=[{math.degrees(G0):.4f},{math.degrees(GHI):.4f}]deg"


# ============================================================ (2) the cell reading
def _lam2_hi_at(tb, angles):
    """UPPER bounds of Lam2 per band at each angle of a 1-D array -> (n, NB)."""
    return np.stack([tb.lam_hi(float(g)) for g in angles], axis=0)


def coupled_H_lo(tb, m, glo, ghi, delta=None, table=None, stride=None, ns3=None):
    """Per cubic index i, a per-band LOWER bound H_lo[i] (NB,) of  y2(i) S2 + y3(i) S3  over the
    angle box (glo, ghi) -- the cell reading of docstring (2), summed over triples (1).

    delta=None and table=None: ONE cell per triple (s3cert's corner reading).
    delta=x (radians), table=None: cells of size <= x per axis on the box's own grid, Lam3 by
        s3cert_triple.lambda3_corner (memoised), the clamped corner as s3cert reads it.
    table=Lam3Table: lattice cells at `stride` steps (None = CELLS_PER_AXIS rule), the box
        snapped OUTWARD to the lattice.
    Returns (H_lo: dict i -> (NB,), info dict)."""
    pairs, trip = triple_struct(m)
    coeffs = s3t.poly3_coeffs(m)
    NB = tb.NB
    Hsum = {i: np.zeros(NB) for (i, _, _, _) in coeffs}
    ncell_tot = 0
    STATS["boxes"] += 1
    for q in trip:
        lo = [float(glo[x]) for x in q]
        hi = [float(min(math.pi, ghi[x])) for x in q]
        if table is not None:
            # snap outward to the lattice
            klo = [max(0, int(math.floor((l - G0) / table.delta + 1e-12))) for l in lo]
            khi = [min(table.N, int(math.ceil((h - G0) / table.delta - 1e-12))) for h in hi]
            for x in range(3):
                if khi[x] <= klo[x]:
                    khi[x] = klo[x] + 1
                if khi[x] > table.N:
                    khi[x] = table.N
                    klo[x] = table.N - 1
            if any(table.theta[k] > l + 1e-15 for k, l in zip(klo, lo)) or \
               any(table.theta[k] < h - 1e-15 for k, h in zip(khi, hi)):
                STATS["snapped"] += 1
            if stride is None:
                s = max(1, int(math.ceil(max(khi[x] - klo[x] for x in range(3)) / CELLS_PER_AXIS)))
            else:
                s = int(stride)
            # cell edges in lattice indices: klo, klo+s, ..., >= khi (last cell may overshoot: sound)
            edges = []
            for x in range(3):
                e = list(range(klo[x], khi[x], s)) + [khi[x]]
                # a cell [e_j, e_{j+1}] with e_{j+1} possibly < e_j + s at the end is fine; but if
                # the last step overshoots N, cap at N (the lattice ends at GHI, the root's end)
                edges.append(e)
            E1, E2, E3 = (np.array(e, dtype=np.int64) for e in edges)
            # cell lower corners (lattice) and upper corners
            L1, L2, L3 = np.meshgrid(E1[:-1], E2[:-1], E3[:-1], indexing="ij")
            U1, U2, U3 = np.meshgrid(E1[1:], E2[1:], E3[1:], indexing="ij")
            L1, L2, L3, U1, U2, U3 = (a.ravel() for a in (L1, L2, L3, U1, U2, U3))
            # T2 on the cell: keep only cells holding a realizable triple (docstring (3))
            th = table.theta
            keep = ((th[L1] <= th[U2] + th[U3] + 1e-12) & (th[L2] <= th[U1] + th[U3] + 1e-12)
                    & (th[L3] <= th[U1] + th[U2] + 1e-12))
            STATS["nonreal_cells"] += int(np.sum(~keep))
            if not np.any(keep):
                # every cell fails the triangle inequality: the triple's box holds no realizable
                # triple, so the whole box holds no Gram (the tree's T2 discards it before any
                # reading; a ruler feeding random boxes does not).  Read ALL cells, which is
                # s3cert's reading (Lam3 at clamped corners, never below 0): a valid bound on an
                # empty box, not a sentinel; counted.
                STATS["empty_triples"] += 1
                keep[:] = True
            L1, L2, L3, U1, U2, U3 = (a[keep] for a in (L1, L2, L3, U1, U2, U3))
            Uk = np.sort(np.stack([U1, U2, U3], axis=1), axis=1)
            lam3 = table.table[table.flat(Uk[:, 0], Uk[:, 1], Uk[:, 2])]          # (ncell, NB)
            # Lam2_hi at the cell's lower angles: a lookup per distinct lattice index
            lam2_1 = np.stack([tb.lam_hi(float(table.theta[k])) for k in E1[:-1]], axis=0)
            lam2_2 = np.stack([tb.lam_hi(float(table.theta[k])) for k in E2[:-1]], axis=0)
            lam2_3 = np.stack([tb.lam_hi(float(table.theta[k])) for k in E3[:-1]], axis=0)
            i1 = np.searchsorted(E1[:-1], L1)
            i2 = np.searchsorted(E2[:-1], L2)
            i3 = np.searchsorted(E3[:-1], L3)
            lam2 = lam2_1[i1] + lam2_2[i2] + lam2_3[i3]                            # (ncell, NB)
            lam2 = s3t.hi3(lam2, 4.0)
        else:
            if delta is None:
                n = [1, 1, 1]
            else:
                n = [max(1, int(math.ceil((h - l) / delta - 1e-12))) for l, h in zip(lo, hi)]
            edges = [np.linspace(l, h, k + 1) for l, h, k in zip(lo, hi, n)]
            E1, E2, E3 = edges
            L1, L2, L3 = np.meshgrid(E1[:-1], E2[:-1], E3[:-1], indexing="ij")
            U1, U2, U3 = np.meshgrid(E1[1:], E2[1:], E3[1:], indexing="ij")
            L1, L2, L3, U1, U2, U3 = (a.ravel() for a in (L1, L2, L3, U1, U2, U3))
            keep = ((L1 <= U2 + U3 + 1e-12) & (L2 <= U1 + U3 + 1e-12) & (L3 <= U1 + U2 + 1e-12))
            STATS["nonreal_cells"] += int(np.sum(~keep))
            if not np.any(keep):
                STATS["empty_triples"] += 1          # as above: the box is empty; read all cells (s3cert's reading)
                keep[:] = True
            L1, L2, L3, U1, U2, U3 = (a[keep] for a in (L1, L2, L3, U1, U2, U3))
            ncell = L1.size
            lam3 = np.zeros((ncell, NB))
            for c in range(ncell):
                corner = s3t.clamp_corner((U1[c], U2[c], U3[c]), (L1[c], L2[c], L3[c]))
                if corner is None:
                    STATS["clamped_cells"] += 1          # Lam3 >= 0: read 0, sound (never in range)
                    continue
                lam3[c] = s3t.lambda3_corner(tb, corner, ns3)[0]
            lam2_1 = _lam2_hi_at(tb, E1[:-1])
            lam2_2 = _lam2_hi_at(tb, E2[:-1])
            lam2_3 = _lam2_hi_at(tb, E3[:-1])
            i1 = np.searchsorted(E1[:-1], L1)
            i2 = np.searchsorted(E2[:-1], L2)
            i3 = np.searchsorted(E3[:-1], L3)
            lam2 = s3t.hi3(lam2_1[i1] + lam2_2[i2] + lam2_3[i3], 4.0)
        ncell_tot += lam3.shape[0]
        STATS["cells"] += lam3.shape[0]
        for (i, _y1, y2, y3) in coeffs:
            phi = s3t.lo3(y3 * lam3 + (y2 / (m - 2)) * lam2, 4.0)          # (ncell, NB), per-cell lower bound
            Hsum[i] = Hsum[i] + np.min(phi, axis=0)                       # per-band min over cells
    H = {i: s3t.lo3(Hsum[i], len(trip) + 2.0) for i in Hsum}
    return H, {"cells": ncell_tot, "triples": len(trip)}


def ints_lo_from_coupled(tb, m, SLam_hi, SSsm_hi, H_lo, S3_lo_corner=None, kmax=None):
    """sd2.ints_lo_from's candidates (Dawson-Sankoff per k, one cap, zero) plus, per cubic index
    i, the COUPLED candidate  y1(i) m Cb_lo + H_lo[i]  and, when S3_lo_corner is given, s3cert's
    corner candidate  y1 m Cb_lo + y2 SLam_hi + y3 S3_lo_corner  (both valid; the max is).
    Returns (Ints_lo, kvec): kvec[band] as in s3cert_triple.ints_lo_from3 for the parent's and
    the corner candidates (1..kmax DS, kmax+1 cap, kmax+2 zero, kmax+2+i corner cubic i), and
    kmax+2+(m-1)+i for the coupled cubic i."""
    Cb = tb.Cb_lo
    kmax = kmax or (m + 3)
    ks = np.arange(1, kmax + 1, dtype=np.float64)
    cand = (2.0 * m / (ks[:, None] + 1.0)) * Cb[None, :] \
        - (2.0 / (ks[:, None] * (ks[:, None] + 1.0))) * SLam_hi[None, :]
    opts = [sd2.lo_(cand, 8.0), Cb[None, :], np.zeros((1, tb.NB))]
    coeffs = s3t.poly3_coeffs(m)
    for (i, y1, y2, y3) in coeffs:
        if S3_lo_corner is not None:
            opts.append(sd2.lo_(y1 * m * Cb + y2 * SLam_hi + y3 * S3_lo_corner, 8.0)[None, :])
        else:
            opts.append(np.full((1, tb.NB), -np.inf))
    for (i, y1, y2, y3) in coeffs:
        opts.append(sd2.lo_(y1 * m * Cb + H_lo[i], 8.0)[None, :])
    allc = np.vstack(opts)
    jj = np.argmax(allc, axis=0)
    best = allc[jj, np.arange(tb.NB)]
    return float(sd2.lo_(np.sum(best - SSsm_hi), 2 * tb.NB + 4.0)), jj + 1


def cand_names(m, kmax=None):
    kmax = kmax or (m + 3)
    names = {k: f"DS{k}" for k in range(1, kmax + 1)}
    names[kmax + 1] = "cap"
    names[kmax + 2] = "0"
    for i in range(1, m):
        names[kmax + 2 + i] = f"C{i}"
        names[kmax + 2 + (m - 1) + i] = f"K{i}"     # K = the coupled cubic
    return names


# ============================================================ exact point values (diagnostics + rulers)
def h_point(tb, m, g, ns3=None):
    """Per cubic index i, the cubic form's Gram part at an exact point: (lo, hi) per band, with
    Lam2 from the engine's UPPER table at the point and Lam3 from s3cert's enclosure at the point.
    lo uses (Lam2_hi, Lam3_lo) [what a certificate would read at a point box]; hi uses
    (Lam2_hi, Lam3_hi) [an upper reference]."""
    S3lo, S3hi = s3t.s3_point(tb, m, g, ns3)
    SL = np.zeros(tb.NB)
    for x in g:
        SL = SL + tb.lam_hi(float(x))
    SL = sd2.hi_(SL, m * m)
    out = {}
    for (i, _y1, y2, y3) in s3t.poly3_coeffs(m):
        out[i] = (y2 * SL + y3 * S3lo, y2 * SL + y3 * S3hi)
    return out


# ============================================================ RULERS (rule 7 / 19 / 23), abort on a miss
def ruler_decomp(m=5, nrand=200, seed=20260928, out=print):
    """R-DECOMP: the identity sum_t (1/(m-2)) sum_{p in t} f(gamma_p) = sum_p f(gamma_p), at random
    angle vectors and a random f (a table of random values)."""
    rng = np.random.default_rng(seed)
    pairs, trip = triple_struct(m)
    worst = 0.0
    for _ in range(nrand):
        f = rng.uniform(0.0, 1.0, len(pairs))
        lhs = sum(sum(f[x] for x in q) for q in trip) / (m - 2)
        worst = max(worst, abs(lhs - f.sum()))
    ok = worst < 1e-12
    out(f"R-DECOMP: m={m}, {nrand} random pair-value vectors: |sum over triples of the (1/(m-2))-shared "
        f"pair sum minus the pair sum| at most {worst:.2e}; tested: 'the triple decomposition is an "
        f"identity' -> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_onecell(tb, m, boxes, out=print, ns3=None):
    """R-ONECELL: with one cell per triple the coupled candidate equals s3cert's corner candidate
    y1 m Cb + y2 SLam_hi(lo) + y3 S3_lo(clamped hi) per band to float rounding (1e-12 relative),
    and never exceeds it by more than that."""
    worst = 0.0
    worst_above = -1.0
    for (glo, ghi) in boxes:
        H, _ = coupled_H_lo(tb, m, glo, ghi, delta=None, table=None, ns3=ns3)
        S3lo, _ = s3t.s3_box(tb, m, glo, ghi, ns3)
        SL = np.zeros(tb.NB)
        for x in glo:
            SL = SL + tb.lam_hi(float(x))
        SL = sd2.hi_(SL, m * m)
        for (i, _y1, y2, y3) in s3t.poly3_coeffs(m):
            ref = y2 * SL + y3 * S3lo
            d = H[i] - ref
            worst = max(worst, float(np.max(np.abs(d))))
            worst_above = max(worst_above, float(np.max(d)))
    ok = worst < 1e-9 and worst_above <= 1e-9
    out(f"R-ONECELL: {len(boxes)} boxes, one cell per triple: |coupled H_lo - s3cert's corner reading "
        f"(y2 SLam_hi(lo) + y3 S3_lo(clamped hi))| at most {worst:.2e} per band, coupled above the "
        f"corner by at most {worst_above:+.2e}; tested: 'one cell IS the corner reading, to rounding' "
        f"-> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_refine(tb, m, boxes, deltas_deg, out=print, ns3=None, table=None):
    """R-REFINE: nested refinement never LOWERS the reading (per band, per i), and it MOVES it
    (a refinement that changes nothing is reported as NON-DISCRIMINATING, rule 23)."""
    ok = True
    moved = 0.0
    for (glo, ghi) in boxes:
        prev = None
        for dd in deltas_deg:
            H, _ = coupled_H_lo(tb, m, glo, ghi, delta=math.radians(dd), table=None, ns3=ns3)
            if prev is not None:
                for i in H:
                    drop = float(np.min(H[i] - prev[i]))
                    if drop < -1e-9:
                        ok = False
                    moved = max(moved, float(np.max(H[i] - prev[i])))
            prev = H
    out(f"R-REFINE: {len(boxes)} boxes, cells {deltas_deg} deg (each dividing the last): the reading "
        f"never fell by more than 1e-9 -> {'PASS' if ok else 'FAIL'}; largest rise seen {moved:.3e} "
        f"({'DISCRIMINATING' if moved > 1e-6 else 'NON-DISCRIMINATING: refinement moved nothing'})")
    return ok


def ruler_sample(tb, m, boxes, nsamp=60, seed=20260928, out=print, ns3=None, delta_deg=1.0,
                 table=None, plant=1.0):
    """R-SAMPLE (the orientation gate of a MINIMUM): at random Grams INSIDE each box the exact
    per-band cubic Gram part (Lam2_hi at the point, Lam3 enclosure at the point) must never fall
    below the certified box reading; with plant != 1 the reading's Lam3 term is scaled (UNSOUND)
    and the gate must FAIL, printing how far it moved."""
    rng = np.random.default_rng(seed)
    worst = -1e9           # max over samples of (reading - point value): must be <= 0
    nfail = 0
    ntest = 0
    for (glo, ghi) in boxes:
        H, _ = coupled_H_lo(tb, m, glo, ghi, delta=math.radians(delta_deg), table=table, ns3=ns3)
        if plant != 1.0:
            # the plant: pretend Lam3 were `plant` times larger in the reading (unsound if > 1)
            SLl = np.zeros(tb.NB)
            for x in glo:
                SLl = SLl + tb.lam_hi(float(x))
            for (i, _y1, y2, y3) in s3t.poly3_coeffs(m):
                # reading's S3 part is >= H - y2 SLam(lo) (SLam(lo) is the largest S2 on the box), so
                # scaling that part by `plant` moves the reading up by (plant - 1) * that part
                s3part = H[i] - y2 * SLl
                H[i] = H[i] + (plant - 1.0) * s3part
        _pairs, _trip = triple_struct(m)
        got = 0
        tries = 0
        while got < nsamp and tries < 100 * nsamp:
            tries += 1
            g = [float(rng.uniform(l, min(math.pi, h))) for l, h in zip(glo, ghi)]
            if not all(s3t.realizable((g[q[0]], g[q[1]], g[q[2]])) for q in _trip):
                continue                      # only Grams whose every triple is realizable are points of the object
            got += 1
            pt = h_point(tb, m, g, ns3)
            for i in H:
                d = float(np.max(H[i] - pt[i][1]))     # reading must be <= the point's UPPER value
                worst = max(worst, d)
                ntest += 1
                if d > 1e-9:
                    nfail += 1
    ok = nfail == 0
    out(f"R-SAMPLE{'' if plant == 1.0 else f'(PLANT Lam3 x {plant})'}: {len(boxes)} boxes x {nsamp} random Grams "
        f"inside, {ntest} (point, i) checks: max over samples of (certified box reading - exact point "
        f"value) = {worst:+.3e} (must be <= 0); violations {nfail}; tested: 'no point of the box lies "
        f"below the certified minimum' -> {'PASS' if ok else 'FAIL'}")
    return ok, worst


def run_rulers(tb, m, boxes, out=print, ns3=None, table=None):
    out(f"# chain/cplbox_coupled.py CONTENT-HASH {content_hash()} | s3cert_triple {s3t.content_hash()} | "
        f"{s3t.held_line(ns3)}")
    oks = [ruler_decomp(m, out=out), ruler_onecell(tb, m, boxes, out=out, ns3=ns3),
           ruler_refine(tb, m, boxes, [4.0, 2.0, 1.0], out=out, ns3=ns3)]
    ok_s, w_s = ruler_sample(tb, m, boxes, out=out, ns3=ns3, table=table)
    oks.append(ok_s)
    ok_p, w_p = ruler_sample(tb, m, boxes, out=out, ns3=ns3, table=table, plant=1.5)
    # the plant must FAIL and must have moved the worst excursion
    plant_fires = (not ok_p) and (w_p - w_s > 1e-6)
    out(f"R-SAMPLE-PLANT: the Lam3 x 1.5 plant {'FIRED' if plant_fires else 'DID NOT FIRE'}: worst excursion "
        f"moved from {w_s:+.3e} to {w_p:+.3e} ({w_p - w_s:+.3e}); tested: 'an unsound reading is caught "
        f"by the sampled-point gate' -> {'PASS' if plant_fires else 'FAIL'}")
    oks.append(plant_fires)
    out(f"# cplbox rulers ran: R-DECOMP R-ONECELL R-REFINE R-SAMPLE R-SAMPLE-PLANT -> all PASS = {all(oks)}; "
        f"stats={dict(STATS)}")
    return all(oks)


def held_line(delta=None, table=None):
    lat = table.held() if table is not None else (f"cells<={math.degrees(delta):.3f}deg on the box grid" if delta else "ONE cell (corner)")
    return (f"CPL: coupled (S2,S3) cell reading, triples share each pair 1/(m-2), Lam2 UPPER at cell lower "
            f"corner, Lam3 LOWER at cell clamped upper corner, per-band min over cells; {lat}; "
            f"stride rule cells_per_axis={CELLS_PER_AXIS}; stats={dict(STATS)}")


if __name__ == "__main__":
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument("--build-table", type=int, default=0, help="N lattice steps; writes chain/cplbox_lam3_N<N>.npz")
    p.add_argument("--k1", default=None, help="k1 slab range a:b for a parallel shard (writes a shard file)")
    p.add_argument("--merge", type=int, default=0, help="merge the k1 shards of N into the table file")
    p.add_argument("--rulers", action="store_true")
    a = p.parse_args()
    tb = sd2.Tables(5, NB=16, NS=1024, NPSI=16000, NR=1201)
    print(f"# chain/cplbox_coupled.py CONTENT-HASH {content_hash()}; tables built in {tb.build_seconds:.1f}s")
    if a.build_table:
        N = a.build_table
        if a.k1:
            k1a, k1b = (int(x) for x in a.k1.split(":"))
            t = Lam3Table.build(tb, N, out=print, k1_range=(k1a, k1b))
            np.savez_compressed(os.path.join(HERE, f"cplbox_lam3_N{N}_k1_{k1a}_{k1b}.npz"),
                                table=t.table, N=N, k1a=k1a, k1b=k1b,
                                hashes=np.array([content_hash(), s3t.content_hash(), sd2.content_hash()]))
        else:
            t = Lam3Table.build(tb, N, out=print)
            t.save(os.path.join(HERE, f"cplbox_lam3_N{N}.npz"))
    if a.merge:
        N = a.merge
        t = Lam3Table(N, NB=tb.NB)
        arr = np.zeros((t.n_entries(), tb.NB))
        filled = np.zeros(N + 1, dtype=bool)
        import glob
        for f in sorted(glob.glob(os.path.join(HERE, f"cplbox_lam3_N{N}_k1_*.npz"))):
            z = np.load(f, allow_pickle=False)
            hs = [str(x) for x in z["hashes"]]
            if hs[1] != s3t.content_hash():
                raise RuntimeError(f"shard {f} has s3cert_triple hash {hs[1]}")
            k1a, k1b = int(z["k1a"]), int(z["k1b"])
            for k1 in range(k1a, k1b):
                lo_i = t.flat(k1, k1, k1)
                hi_i = t.flat(k1, N, N) + 1
                arr[lo_i:hi_i] = z["table"][lo_i:hi_i]
                filled[k1] = True
        if not filled.all():
            raise RuntimeError(f"missing slabs: {np.nonzero(~filled)[0].tolist()}")
        t.table = arr
        t.save(os.path.join(HERE, f"cplbox_lam3_N{N}.npz"), extra="merged from k1 shards")
        print(f"# merged N={N}: {t.n_entries()} entries, min {arr.min():.3e} max {arr.max():.3e}")
    if a.rulers:
        g = [math.radians(59.0)] * 4 + [math.radians(60.0)] * 6
        boxes = []
        for w in (2.0, 5.0, 9.0):
            wr = math.radians(w)
            boxes.append((tuple(max(G0, x - wr) for x in g), tuple(min(GHI, x + wr) for x in g)))
        ok = run_rulers(tb, 5, boxes)
        sys.exit(0 if ok else 3)
