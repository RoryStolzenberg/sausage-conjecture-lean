#!/usr/bin/env python3
"""STATUS: LIVE -- sixcap1_lib.py, LANE SIXCAP1 (agent sixcap1, Fable 5.1, 2026-09-18).

A CERTIFIED lower (and upper) bound on sigma_4(union of k <= 6 caps of common radius x on S^4)
for GENERIC centres, tight enough to be tabulated on the DP grid.  Imports apply1_sigma (Level:
the slicing geometry) and apply1_lib READ-ONLY (rule 2).

THE SCHEME.  Slice S^4 -> S^3 (polar angle theta about a fixed generic axis) -> S^2 (polar angle
phi about a second fixed generic axis).  In each slice a cap stays a cap: on S^{n-1} inside the
slice at angle t the cap {<m,u> >= c} becomes {<w, v> >= (c - a cos t)/(b sin t)} with m = a e + b w.
Over a panel [t0, t1] every sub-threshold is enclosed by its exact extremes (the endpoints and the
one interior critical point cos t* = a/c), OUTWARD-rounded with an explicit error term; the union
is monotone in each threshold, so the S^2 union at the panel's most restrictive thresholds is a
LOWER bound of the slice union everywhere on the panel and at the most permissive thresholds an
UPPER bound (apply1_sigma.py's first-order enclosure, levels 4 and 3).  At the S^2 level the union
of caps with FIXED centres and per-panel thresholds is computed EXACTLY in closed form
(Gauss-Bonnet in the spherical-shoelace form over the boundary arcs), so the two innermost levels
of apply1's scheme -- which carried 11 % of its width -- cost nothing and the leaf is not a
discretisation.  The theta- and phi-panels are allocated ADAPTIVELY from a coarse product-grid
pass: the first-order width of a panel is h * (variation of the slice union over it), so panels
go where the union varies (the allocation only changes tightness, never validity).

THE S^2 AREA (exact).  For a region U bounded by arcs of the boundary circles of the caps, with
U on the left of every boundary arc,
    Area(U) = sum over boundary arcs a on circle i of
              [ beta_a (1 - c_i)  -  Delta(w_i, P_a, Q_a)  +  Delta(R, P_a, Q_a) ]   (mod 4 pi),
beta_a the arc's angle about the centre w_i, P_a/Q_a its endpoints, Delta the SIGNED area of a
spherical triangle (2 atan2(a.(b x c), 1 + a.b + b.c + c.a)), R any fixed generic reference
point; the first two terms are the circular segment between the arc and its chord, the third the
fan of the chord polygon from R (additive over boundary cycles, so components and holes need no
bookkeeping), and the value is pinned modulo 4 pi by max_i area(cap_i) <= Area(U) <= min(4 pi,
sum_i area(cap_i)).  Boundary arcs: the circle-circle intersection points on circle i sorted by
angle; an arc between consecutive vertices is either inside or outside every other cap, decided
at its midpoint.  EVERY combinatorial predicate is decided with an explicit margin (vertex
existence, angular separation, midpoint-in-cap, antipodal chord/reference) and an instance with
any predicate inside its margin is AMBIGUOUS and falls back to the trivial bound (largest single
cap for the lower bound, the capped cap sum for the upper), which is always valid; the count of
ambiguous instances is returned so it can be printed.  Every floating step is guarded outward by
an error term stated at the step.

Nothing here is a sample: no MC, no PRNG in any bound (the generic axes and R are fixed-seed
constants recorded in the header, and the bound is valid for ANY axis).
"""
import os, sys, math, hashlib, json, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import apply1_lib as A            # READ-ONLY: tag_of, D/M/GD, BLOCKERS
import apply1_sigma as AS         # READ-ONLY: Level (slicing geometry), mc_union, hoeff_lo, pair_bounds

# ------------------------------------------------------------------ provenance (rule 15)
_HASHED = ("sixcap1_lib.py", "apply1_lib.py", "apply1_sigma.py", "apply1_b6dp.py") + \
          tuple(p for p in A._HASHED if p != "apply1_lib.py")


def content_hash(script):
    h = hashlib.sha256()
    for p in (script,) + tuple(x for x in _HASHED if x != script):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def header_lines(script, what):
    return ["### %s  CONTENT-HASH %s  (sha256[:16] of this file plus %s -- rule 15; the tree may "
            "be dirty, so this hash and not git HEAD is the load-bearing line)"
            % (script, content_hash(script), ", ".join(p for p in _HASHED if p != script)),
            "### GENERATOR: chain/%s.  LANE SIXCAP1, agent sixcap1." % script,
            "### %s" % what,
            "### No wall-clock or environment datum in this file (rule 5); runtimes go to the log."]


# ------------------------------------------------------------------ constants (all HELD, printed by drivers)
AXIS_SEED = 20260918          # generic perturbation of the centroid axis at each level
PERTURB = 0.05                # size of that perturbation (the bound is valid for any axis)
REF_SEED = 424242             # the fan reference point R and the frame helper on S^2
EPS_Q = 1e-8                  # vertex existence: radicand q must be > EPS_Q (else ambiguous if |q| <= EPS_Q)
EPS_ANG = 1e-8                # angular separation of consecutive vertices on a circle
EPS_IN = 1e-10                # midpoint-in-cap margin
EPS_ANTI = 1e-8               # antipodal margins for chords and the reference point
EPS_FULL = 1e-9               # thresholds are clamped to >= -1 + EPS_FULL (a smaller cap: safe below)
EPS_EMPTY = 1e-9              # thresholds > 1 - EPS_EMPTY are treated as empty (safe below)
GUARD_AREA = 1e-9             # per-instance guard on the closed-form area fraction (rounding)
GUARD_THR = 1e-12             # relative + absolute guard on every enclosed threshold
GUARD_W = 1e-12               # relative guard on panel weights
AREA_TOL = 1e-7               # tolerance (fraction of 4 pi) when pinning the area modulo 4 pi


def _unit(v):
    v = np.asarray(v, dtype=float)
    return v / np.linalg.norm(v)


def generic_axis(centres, level_seed):
    """centroid + a fixed-seed perturbation of size PERTURB, renormalised; refused (and the
    perturbation doubled) while any centre is within 1e-3 of +-axis (a degenerate slicing)."""
    m = np.asarray(centres, dtype=float)
    cen = m.mean(axis=0)
    if np.linalg.norm(cen) < 1e-9:
        cen = np.zeros(m.shape[1]); cen[0] = 1.0
    cen = _unit(cen)
    rng = np.random.default_rng(AXIS_SEED + 1000 * level_seed + m.shape[1])
    pert = rng.normal(size=m.shape[1])
    s = PERTURB
    for _ in range(20):
        ax = _unit(cen + s * pert)
        if np.min(1.0 - np.abs(m @ ax)) > 1e-3 and np.min(np.linalg.norm(m - np.outer(m @ ax, ax), axis=1)) > 1e-3:
            return ax
        s *= 2.0
    raise RuntimeError("generic_axis: no admissible axis")


# ================================================================== the exact S^2 union
from numba import njit


@njit(cache=True, fastmath=False)
def _tri3(ax, ay, az, bx, by, bz, cx, cy, cz):
    """signed spherical triangle area 2 atan2(a.(b x c), 1 + a.b + b.c + c.a)."""
    nx = by * cz - bz * cy; ny = bz * cx - bx * cz; nz = bx * cy - by * cx
    num = ax * nx + ay * ny + az * nz
    den = 1.0 + (ax * bx + ay * by + az * bz) + (bx * cx + by * cy + bz * cz) + (cx * ax + cy * ay + cz * az)
    return 2.0 * math.atan2(num, den)


@njit(cache=True, fastmath=False)
def _s2_kernel(C, w, e1, e2, R, eps_q, eps_ang, eps_in, eps_anti, eps_full, eps_empty, guard, area_tol,
               out_lo, out_hi, out_amb):
    M, k = C.shape
    four_pi = 4.0 * math.pi
    two_pi = 2.0 * math.pi
    c = np.empty(k); s = np.empty(k); act = np.zeros(k, dtype=np.bool_)
    vx = np.empty((k, k, 2)); vy = np.empty((k, k, 2)); vz = np.empty((k, k, 2))
    vex = np.zeros((k, k), dtype=np.bool_)
    ang = np.empty(2 * k)
    for m in range(M):
        amb = False
        n_act = 0; A_min = 0.0; A_sum = 0.0
        for i in range(k):
            ci = C[m, i]
            if ci < -1.0 + eps_full:
                ci = -1.0 + eps_full
            if ci < 1.0 - eps_empty:
                act[i] = True; c[i] = ci; s[i] = math.sqrt(max(1.0 - ci * ci, 0.0))
                n_act += 1
                a = two_pi * (1.0 - ci)
                A_sum += a
                if a > A_min:
                    A_min = a
            else:
                act[i] = False; c[i] = 2.0; s[i] = 0.0
        A_max = min(four_pi, A_sum)
        if n_act == 0:
            out_lo[m] = 0.0; out_hi[m] = 0.0; out_amb[m] = False
            continue
        # ---- vertices of every active pair
        for i in range(k):
            for j in range(k):
                vex[i, j] = False
        for i in range(k):
            if not act[i]:
                continue
            for j in range(i + 1, k):
                if not act[j]:
                    continue
                g = w[i, 0] * w[j, 0] + w[i, 1] * w[j, 1] + w[i, 2] * w[j, 2]
                inv = 1.0 / (1.0 - g * g)
                al = (c[i] - g * c[j]) * inv
                be = (c[j] - g * c[i]) * inv
                q = 1.0 - al * c[i] - be * c[j]
                if abs(q) <= eps_q:
                    amb = True
                if q > eps_q:
                    t = math.sqrt(q * inv)
                    nx = w[i, 1] * w[j, 2] - w[i, 2] * w[j, 1]
                    ny = w[i, 2] * w[j, 0] - w[i, 0] * w[j, 2]
                    nz = w[i, 0] * w[j, 1] - w[i, 1] * w[j, 0]
                    bx = al * w[i, 0] + be * w[j, 0]; by = al * w[i, 1] + be * w[j, 1]; bz = al * w[i, 2] + be * w[j, 2]
                    vx[i, j, 0] = bx + t * nx; vy[i, j, 0] = by + t * ny; vz[i, j, 0] = bz + t * nz
                    vx[i, j, 1] = bx - t * nx; vy[i, j, 1] = by - t * ny; vz[i, j, 1] = bz - t * nz
                    vex[i, j] = True; vex[j, i] = True
                    vx[j, i, 0] = vx[i, j, 0]; vy[j, i, 0] = vy[i, j, 0]; vz[j, i, 0] = vz[i, j, 0]
                    vx[j, i, 1] = vx[i, j, 1]; vy[j, i, 1] = vy[i, j, 1]; vz[j, i, 1] = vz[i, j, 1]
                    for v in range(2):
                        rv = R[0] * vx[i, j, v] + R[1] * vy[i, j, v] + R[2] * vz[i, j, v]
                        if abs(1.0 + rv) < eps_anti:
                            amb = True
        # ---- boundary arcs per circle
        S = 0.0
        anyb = False
        for i in range(k):
            if not act[i]:
                continue
            nv = 0
            for j in range(k):
                if j != i and vex[i, j]:
                    for v in range(2):
                        px = vx[i, j, v]; py = vy[i, j, v]; pz = vz[i, j, v]
                        a1 = px * e1[i, 0] + py * e1[i, 1] + pz * e1[i, 2]
                        a2 = px * e2[i, 0] + py * e2[i, 1] + pz * e2[i, 2]
                        ang[nv] = math.atan2(a2, a1); nv += 1
            # insertion sort of ang[:nv]
            for a_ in range(1, nv):
                key = ang[a_]; b_ = a_ - 1
                while b_ >= 0 and ang[b_] > key:
                    ang[b_ + 1] = ang[b_]; b_ -= 1
                ang[b_ + 1] = key
            narc = nv if nv > 0 else 1
            for a_ in range(narc):
                if nv == 0:
                    st = 0.0; en = two_pi
                else:
                    st = ang[a_]
                    en = ang[a_ + 1] if a_ + 1 < nv else ang[0] + two_pi
                beta = en - st
                if beta < eps_ang:
                    amb = True
                pm = 0.5 * (st + en)
                cpm = math.cos(pm); spm = math.sin(pm)
                mx = c[i] * w[i, 0] + s[i] * (cpm * e1[i, 0] + spm * e2[i, 0])
                my = c[i] * w[i, 1] + s[i] * (cpm * e1[i, 1] + spm * e2[i, 1])
                mz = c[i] * w[i, 2] + s[i] * (cpm * e1[i, 2] + spm * e2[i, 2])
                inside = False
                for j in range(k):
                    if j == i or not act[j]:
                        continue
                    dj = mx * w[j, 0] + my * w[j, 1] + mz * w[j, 2] - c[j]
                    if abs(dj) < eps_in:
                        amb = True
                    if dj > 0.0:
                        inside = True
                if inside:
                    continue
                anyb = True
                cs = math.cos(st); ss = math.sin(st); ce = math.cos(en); se = math.sin(en)
                Px = c[i] * w[i, 0] + s[i] * (cs * e1[i, 0] + ss * e2[i, 0])
                Py = c[i] * w[i, 1] + s[i] * (cs * e1[i, 1] + ss * e2[i, 1])
                Pz = c[i] * w[i, 2] + s[i] * (cs * e1[i, 2] + ss * e2[i, 2])
                Qx = c[i] * w[i, 0] + s[i] * (ce * e1[i, 0] + se * e2[i, 0])
                Qy = c[i] * w[i, 1] + s[i] * (ce * e1[i, 1] + se * e2[i, 1])
                Qz = c[i] * w[i, 2] + s[i] * (ce * e1[i, 2] + se * e2[i, 2])
                if abs(1.0 + Px * Qx + Py * Qy + Pz * Qz) < eps_anti:
                    amb = True
                seg = beta * (1.0 - c[i]) - _tri3(w[i, 0], w[i, 1], w[i, 2], Px, Py, Pz, Qx, Qy, Qz)
                fan = _tri3(R[0], R[1], R[2], Px, Py, Pz, Qx, Qy, Qz)
                S += seg + fan
        # ---- pin modulo 4 pi
        if not anyb:
            Aval = four_pi
        else:
            kk = math.floor((0.5 * (A_min + A_max) - S) / four_pi + 0.5)
            Aval = S + four_pi * kk
            if Aval < A_min - area_tol * four_pi or Aval > A_max + area_tol * four_pi:
                amb = True
        if amb:
            lo = A_min / four_pi - guard; hi = A_max / four_pi + guard
        else:
            lo = Aval / four_pi - guard; hi = Aval / four_pi + guard
        out_lo[m] = min(max(lo, 0.0), 1.0); out_hi[m] = min(max(hi, 0.0), 1.0); out_amb[m] = amb


class Sphere2Union:
    """Exact area fraction of the union of caps {<u, w_i> >= C_i} on S^2 for FIXED unit centres
    w (k x 3) and per-instance thresholds C (M x k).  bounds(C) returns (lo, hi, n_ambiguous):
    lo <= exact union fraction <= hi at every instance (see the module docstring)."""

    def __init__(self, w):
        w = np.asarray(w, dtype=float)
        assert w.ndim == 2 and w.shape[1] == 3
        self.k = k = len(w)
        self.w = np.ascontiguousarray(w / np.linalg.norm(w, axis=1, keepdims=True))
        rng = np.random.default_rng(REF_SEED)
        self.R = np.ascontiguousarray(_unit(rng.normal(size=3)))
        helper = _unit(rng.normal(size=3))
        e1 = helper[None, :] - (self.w @ helper)[:, None] * self.w
        nrm = np.linalg.norm(e1, axis=1)
        if np.min(nrm) < 1e-6:
            helper = _unit(rng.normal(size=3))
            e1 = helper[None, :] - (self.w @ helper)[:, None] * self.w
            nrm = np.linalg.norm(e1, axis=1)
        e1 /= nrm[:, None]
        e2 = np.cross(self.w, e1)
        assert np.max(np.abs(np.cross(e1, e2) - self.w)) < 1e-12      # (e1, e2, w) right-handed
        self.e1 = np.ascontiguousarray(e1); self.e2 = np.ascontiguousarray(e2)
        g = self.w @ self.w.T
        iu = np.triu_indices(k, 1)
        assert k < 2 or np.all(np.abs(g[iu]) < 1.0 - 1e-9), "coincident or antipodal centres"

    def bounds(self, C):
        C = np.ascontiguousarray(np.asarray(C, dtype=float))
        M = len(C)
        lo = np.empty(M); hi = np.empty(M); amb = np.zeros(M, dtype=np.bool_)
        _s2_kernel(C, self.w, self.e1, self.e2, self.R, EPS_Q, EPS_ANG, EPS_IN, EPS_ANTI, EPS_FULL, EPS_EMPTY,
                   GUARD_AREA, AREA_TOL, lo, hi, amb)
        return lo, hi, int(amb.sum())


# ================================================================== panel extremes with explicit guards
def sub_thr_endpoint(a, b, c, t):
    """threshold in the slice at angle t (arrays broadcast), +-inf where sin t = 0."""
    ct, st = np.cos(t), np.sin(t)
    num = c - a * ct
    den = b * st
    with np.errstate(divide="ignore", invalid="ignore"):
        v = num / den
    bad = ~np.isfinite(v) | (den <= 0)
    v = np.where(bad, np.where(num >= 0, np.inf, -np.inf), v)
    # explicit rounding error of the formula: |a| 4e-16/|den| + |v| 6e-16, both covered below
    err = np.where(bad, 0.0, (np.abs(a) + np.abs(c) + 1.0) * 1e-15 / np.maximum(den, 1e-300) + np.abs(v) * 1e-15)
    return v, err


def panel_extremes(level, c_lo, c_hi, t0, t1):
    """Over panels [t0, t1] (shape [M]) and threshold intervals [c_lo, c_hi] (shape [M, k]) the
    OUTWARD-rounded min and max of the sub-threshold (c - a cos t)/(b sin t) in the slice:
    candidates are the two endpoints and the single interior critical point cos t* = a/c.
    Returns (lo [M,k], hi [M,k]); lo <= every sub-threshold on the panel <= hi."""
    a, b = level.a[None, :], level.b[None, :]
    t0 = np.asarray(t0, dtype=float)[:, None]; t1 = np.asarray(t1, dtype=float)[:, None]
    out = []
    for c, side in ((c_hi, +1), (c_lo, -1)):
        v0, e0 = sub_thr_endpoint(a, b, c, t0)
        v1, e1 = sub_thr_endpoint(a, b, c, t1)
        with np.errstate(divide="ignore", invalid="ignore"):
            ratio = a / c
        inside = np.isfinite(ratio) & (np.abs(ratio) < 1.0)
        ts = np.where(inside, np.arccos(np.clip(ratio, -1.0, 1.0)), 0.0)
        inpanel = inside & (ts > t0) & (ts < t1)
        vs, es = sub_thr_endpoint(a, b, c, np.where(inpanel, ts, 0.5 * (t0 + t1)))
        # the critical point is a minimum for c > 0 and a maximum for c < 0; taking it as a
        # candidate on both sides is harmless (max/min of a superset of candidates)
        if side > 0:
            v = np.maximum(np.maximum(v0 + e0, v1 + e1), np.where(inpanel, vs + es, -np.inf))
            v = np.where(np.isfinite(v), v + GUARD_THR * np.abs(v) + GUARD_THR, v)
        else:
            v = np.minimum(np.minimum(v0 - e0, v1 - e1), np.where(inpanel, vs - es, np.inf))
            v = np.where(np.isfinite(v), v - GUARD_THR * np.abs(v) - GUARD_THR, v)
        out.append(v)
    return out[1], out[0]


def panel_weights(level, t0, t1):
    """(W_lo, W_hi): the slice weight integral over [t0, t1], guarded."""
    W = np.array([level.panel_weight(u, v) for u, v in zip(np.atleast_1d(t0), np.atleast_1d(t1))])
    W = np.maximum(W, 0.0)
    return W * (1.0 - GUARD_W), W * (1.0 + GUARD_W) + 1e-300


# ================================================================== the S^4 enclosure for one target
class SixCap:
    """One target: centres E (k x 5).  bound(c, ...) -> certified [LO, HI] of sigma_4(union of caps
    with common cosine threshold c), with the adaptive two-level panel scheme."""

    def __init__(self, E):
        E = np.asarray(E, dtype=float)
        E = E / np.linalg.norm(E, axis=1, keepdims=True)
        self.E = E
        self.L4 = AS.Level(E, axis=generic_axis(E, 4))
        self.L3 = AS.Level(self.L4.w, axis=generic_axis(self.L4.w, 3))
        assert not np.any(self.L4.degenerate) and not np.any(self.L3.degenerate)
        self.S2 = Sphere2Union(self.L3.w)
        self.k = len(E)

    # -------------------------------------------------- evaluate a list of (theta, phi) panels
    def _panels(self, c, th0, th1, ph0, ph1, want_hi, chunk=1 << 15):
        """For panel arrays [M]: returns (lo_val [M], hi_val [M] or None, n_amb, n_eval).
        lo_val/hi_val are the S^2 union bounds at the panel's extreme thresholds (NOT weighted)."""
        M = len(th0)
        k = self.k
        c0 = np.full((M, k), float(c))
        c3lo, c3hi = panel_extremes(self.L4, c0, c0, th0, th1)
        c2lo, c2hi = panel_extremes(self.L3, c3lo, c3hi, ph0, ph1)
        lo = np.zeros(M); hi = np.zeros(M) if want_hi else None
        # trivially decided panels
        full_lo = np.any(c2hi <= -1.0 + EPS_FULL, axis=1)     # some cap full even at its most restrictive
        empty_hi = np.all(c2lo >= 1.0 - EPS_EMPTY, axis=1)    # every cap empty even at its most permissive
        lo[full_lo] = 1.0 - GUARD_AREA
        need_lo = ~full_lo & ~np.all(c2hi >= 1.0 - EPS_EMPTY, axis=1)
        n_amb = 0; n_eval = 0
        idx = np.nonzero(need_lo)[0]
        for s in range(0, len(idx), chunk):
            ii = idx[s:s + chunk]
            l, _, na = self.S2.bounds(c2hi[ii])
            lo[ii] = l; n_amb += na; n_eval += len(ii)
        if want_hi:
            full_hi = np.any(c2lo <= -1.0 + EPS_FULL, axis=1)
            hi[full_hi] = 1.0
            need_hi = ~full_hi & ~empty_hi
            idx = np.nonzero(need_hi)[0]
            for s in range(0, len(idx), chunk):
                ii = idx[s:s + chunk]
                _, h, na = self.S2.bounds(c2lo[ii])
                hi[ii] = h; n_amb += na; n_eval += len(ii)
        return lo, hi, n_amb, n_eval

    def bound(self, c, N4, N3, P4=256, P3=128, want_hi=True, coarse_only=False):
        """Certified enclosure at cosine threshold c.  Coarse product pass P4 x P3, then an adaptive
        pass with about N4 theta-panels and N3 phi-panels per theta-panel, allocated in proportion
        to the square root of the coarse first-order width (the allocation that minimises the sum
        of width/n at fixed total n).  Returns dict(lo, hi, lo_coarse, hi_coarse, n_eval, n_amb)."""
        # ---- coarse pass (product grid)
        te = np.linspace(0.0, math.pi, P4 + 1); pe = np.linspace(0.0, math.pi, P3 + 1)
        T0, T1 = te[:-1], te[1:]; F0, F1 = pe[:-1], pe[1:]
        W4lo, W4hi = panel_weights(self.L4, T0, T1)
        W3lo, W3hi = panel_weights(self.L3, F0, F1)
        th0 = np.repeat(T0, P3); th1 = np.repeat(T1, P3)
        ph0 = np.tile(F0, P4); ph1 = np.tile(F1, P4)
        lo, hi, n_amb, n_eval = self._panels(c, th0, th1, ph0, ph1, True)
        lo = lo.reshape(P4, P3); hi = hi.reshape(P4, P3)
        Wlo = W4lo[:, None] * W3lo[None, :]; Whi = W4hi[:, None] * W3hi[None, :]
        LOc = float((lo * Wlo).sum()); HIc = float((hi * Whi).sum())
        LOc = max(LOc * (1 - GUARD_W) - 1e-13, 0.0); HIc = min(HIc * (1 + GUARD_W) + 1e-13, 1.0)
        res = dict(lo_coarse=LOc, hi_coarse=HIc, n_eval=n_eval, n_amb=n_amb, n_panels_coarse=P4 * P3)
        if coarse_only:
            res["lo"], res["hi"] = LOc, HIc
            return res
        width = np.maximum(hi - lo, 0.0) * Whi                                  # [P4, P3]
        # ---- allocation
        wp = width.sum(axis=1)
        sq = np.sqrt(wp)
        if sq.sum() <= 0:
            n_p = np.ones(P4, dtype=int)
        else:
            n_p = np.maximum(1, np.round(N4 * sq / sq.sum()).astype(int))
        TH0 = []; TH1 = []; PH0 = []; PH1 = []; W4L = []; W4H = []; W3L = []; W3H = []
        for p in range(P4):
            sub = np.linspace(T0[p], T1[p], n_p[p] + 1)
            w4l, w4h = panel_weights(self.L4, sub[:-1], sub[1:])
            sqq = np.sqrt(width[p])
            if sqq.sum() <= 0:
                m_q = np.ones(P3, dtype=int)
            else:
                m_q = np.maximum(1, np.round(N3 * sqq / sqq.sum()).astype(int))
            phis0 = []; phis1 = []
            for q in range(P3):
                subq = np.linspace(F0[q], F1[q], m_q[q] + 1)
                phis0.append(subq[:-1]); phis1.append(subq[1:])
            phis0 = np.concatenate(phis0); phis1 = np.concatenate(phis1)
            w3l, w3h = panel_weights(self.L3, phis0, phis1)
            nq = len(phis0)
            TH0.append(np.repeat(sub[:-1], nq)); TH1.append(np.repeat(sub[1:], nq))
            PH0.append(np.tile(phis0, n_p[p])); PH1.append(np.tile(phis1, n_p[p]))
            W4L.append(np.repeat(w4l, nq)); W4H.append(np.repeat(w4h, nq))
            W3L.append(np.tile(w3l, n_p[p])); W3H.append(np.tile(w3h, n_p[p]))
        th0 = np.concatenate(TH0); th1 = np.concatenate(TH1); ph0 = np.concatenate(PH0); ph1 = np.concatenate(PH1)
        W4L = np.concatenate(W4L); W4H = np.concatenate(W4H); W3L = np.concatenate(W3L); W3H = np.concatenate(W3H)
        lo, hi, na, ne = self._panels(c, th0, th1, ph0, ph1, want_hi)
        LO = float((lo * W4L * W3L).sum())
        LO = max(LO * (1 - GUARD_W) - 1e-13, 0.0)
        res.update(lo=max(LO, LOc), n_eval=n_eval + ne, n_amb=n_amb + na, n_panels_fine=len(th0),
                   n_theta=int(n_p.sum()))
        if want_hi:
            HI = float((hi * W4H * W3H).sum())
            HI = min(HI * (1 + GUARD_W) + 1e-13, 1.0)
            res["hi"] = min(HI, HIc)
        else:
            res["hi"] = None
        return res


# ================================================================== helpers for the drivers
def load_snapped_targets(c):
    """crown1's targets SNAPPED by apply1 (E_snapped in apply1_sigma_<tag>.json), with apply1's
    n = 1e9 MC point value at the decade's grid node.  Returns [(x_deg, E, mc_point, mc_se, hoeff_lo)]."""
    tag = A.tag_of(c)
    with open(os.path.join(HERE, "apply1_sigma_%s.json" % tag)) as fh:
        J = json.load(fh)
    out = []
    for k, rec in sorted(J["decades"].items(), key=lambda kv: float(kv[0])):
        if rec.get("status") != "OK":
            continue
        out.append((float(k), np.asarray(rec["E_snapped"], dtype=float), rec["mc_point"], rec["mc_se"], rec["hoeff_lo"]))
    return out, J


def admit_target(E, LIM, slack=1e-9):
    """rule 11: every pairwise cosine of the target must exceed its census floor by >= slack."""
    G = E @ E.T
    iu = np.triu_indices(len(E), 1)
    ms = float(np.min((G - LIM)[iu]))
    return ms >= slack, ms
