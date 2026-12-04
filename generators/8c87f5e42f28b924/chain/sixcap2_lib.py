#!/usr/bin/env python3
"""STATUS: LIVE -- sixcap2_lib.py, LANE SIXCAP2 (agent sixcap2, Opus 5, 2026-09-18).

THE SAME BOUND AS sixcap1_lib.py UNDER DIRECTED ROUNDING.  sixcap1's evaluator of
sigma_4(union of k <= 6 caps of common radius x on S^4) is floating point with explicit a-priori
error terms plus three fixed guards, two of which (GUARD_W on panel weights, GUARD_AREA on the
S^2 leaf) are ASSERTED rather than derived -- lane sixread1's second read
(chain/sixread1_SIXREAD1.md sec 2f) found GUARD_W short by a factor ~3 at the 1e-12 level on
near-polar panels and no rounding analysis written for GUARD_AREA at all, and found the campaign's
definition of [certified] (THEOREM-LEDGER.prose.md L19: "outward-rounded interval or
exact-rational arithmetic") not met by that style.  This module removes BOTH guards by replacing
the arithmetic, not the mathematics:

  * the S^2 leaf (_s2_kernel_iv) is INTERVAL arithmetic, np.nextafter OUTWARD at every operation;
  * panel thresholds and panel weights are interval-valued, nextafter outward at every operation;
  * the two weighted panel sums are accumulated with nextafter outward at every add and multiply.

GUARD_AREA and GUARD_W DO NOT APPEAR ANYWHERE IN THIS FILE.  GUARD_THR does not either: the
threshold's explicit error term is replaced by the interval it bounds.  What replaces them is a
computed enclosure whose WIDTH the engine prints at every node, so a reader sees the arithmetic's
actual cost instead of an assertion about it.

EVERYTHING ELSE IS sixcap1's, IMPORTED READ-ONLY (rule 2): the S^2 closed form (Gauss-Bonnet in
the spherical-shoelace form; the proof is sixread1 sec 2e), the enclosure directions (sixread1
sec 2g), the combinatorial predicates and their margins, the ambiguous-instance fallback, the
adaptive two-level panel allocation, the axes and the reference point (the same fixed seeds, so
this module and sixcap1 evaluate THE SAME instances and their bounds are comparable node by node),
the target admission and the DP/cover pipeline.  This is a DELIBERATE rule-7 duplicate registered
in chain/registry.d/d5-window-follow-through--sixcap2.md.

THE ROUNDING MODEL, stated (this is what "certified" rests on here).
  (R1) +  -  *  /  and sqrt are correctly rounded (IEEE 754 binary64, round-to-nearest).  One
       np.nextafter outward of a correctly rounded result is therefore a rigorous outward bound.
       fastmath=False on every kernel, so no reassociation or contraction is licensed.
  (R2) sin, cos, atan from libm are accurate to <= 1 ulp.  Two nextafter outward of a <= 1 ulp
       result is a rigorous outward bound.  This is the ONE assumption in the file that is not a
       theorem about IEEE arithmetic; it is the assumption every directed-rounding instrument in
       this campaign makes (species1_dp_v3.rdown/rup, extremal1_g5cert) and it is stated here
       rather than folded into a guard.  TRANS_ULP = 2 is the widening; raising it to 8 moves no
       reported digit (the engine's --trans-ulp switch measures that, rule 19).
  (R3) For an interval [a, b] of arguments, |cos b - cos a| <= b - a and |sin b - sin a| <= b - a;
       the interval of cos over [a, b] is therefore covered by cos(a) +- (b - a), widened by (R2).
       Sharper monotone case analysis is unnecessary: every argument interval here has width
       ~1e-16 and this rule is exact to first order.
  (R4) The SLICE DECOMPOSITION is not exact in floating point.  apply1_sigma.Level stores
       a_i = <m_i, e>, b_i = |m_i - a_i e| and w_i (the residual's unit vector in the Qp frame);
       the reconstruction a_i e + b_i (Qp w_i) differs from m_i by a residual r_i.  Since
       |<r_i, u>| <= |r_i| for any unit u, the cap {<m_i, u> >= c} CONTAINS
       {<w_i, v> >= (c - a_i cos t + rho)/(b_i sin t)} with rho = max_i |r_i| -- so rho enters the
       UPPER end of every sub-threshold and -rho the lower end, and the bound stays valid.  rho is
       MEASURED per level per node (typically ~1e-16) and printed.  Neither sixcap1 nor apply1
       accounts for this term; it is derived here and costs nothing.
  (R5) Qp (the orthonormal frame of e-perp) is orthonormal only to rounding: delta_Q =
       max |Qp^T Qp - I|.  The slice parametrisation u = cos t e + sin t (Qp v) then leaves the
       sphere by <= delta_Q, and the change-of-variables Jacobian sin^{n-1} t is relative-correct
       to <= (n-1) delta_Q / 2 + O(delta_Q^2).  The engine subtracts 3 (n-1) delta_Q, measured per
       level per node, from the lower bound and adds it to the upper.  Derived, measured, and
       printed -- not asserted.

Nothing here is a sample: no MC, no PRNG in any bound.
"""
import os, sys, math, hashlib, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import apply1_lib as A            # READ-ONLY
import apply1_sigma as AS         # READ-ONLY: Level
import sixcap1_lib as S1          # READ-ONLY: generic_axis, Sphere2Union, load_snapped_targets, ...

# numba's SSA pass recurses once per basic-block predecessor chain, and the interval kernel below
# has enough blocks to exceed CPython's default 1000-frame limit while COMPILING (a compiler
# limitation, not a property of the computation).
sys.setrecursionlimit(20000)
from numba import njit

# ------------------------------------------------------------------ provenance (rule 15)
_HASHED = ("sixcap2_lib.py",) + S1._HASHED


def content_hash(script):
    h = hashlib.sha256()
    for p in (script,) + tuple(x for x in _HASHED if x != script):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def header_lines(script, what):
    return ["### %s  CONTENT-HASH %s  (sha256[:16] of this file plus %s -- rule 15)"
            % (script, content_hash(script), ", ".join(p for p in _HASHED if p != script)),
            "### GENERATOR: chain/%s.  LANE SIXCAP2, agent sixcap2.  %s" % (script, what),
            "### No wall-clock or environment datum in this file (rule 5).",
            "### ARITHMETIC: interval, np.nextafter outward at every operation; transcendentals",
            "### widened by TRANS_ULP nextafter each side under a <= 1 ulp libm assumption (R2).",
            "### GUARD_AREA, GUARD_W and GUARD_THR do not appear in chain/sixcap2_lib.py."]


# ---- the ONLY tunable, and it is a WIDENING (raising it can only loosen the bound)
TRANS_ULP = 2                 # nextafter applications each side for sin, cos, atan (model R2)

# ---- combinatorial predicate margins: sixcap1's, UNCHANGED, so the combinatorics is identical
EPS_Q = S1.EPS_Q
EPS_ANG = S1.EPS_ANG
EPS_IN = S1.EPS_IN
EPS_ANTI = S1.EPS_ANTI
EPS_FULL = S1.EPS_FULL
EPS_EMPTY = S1.EPS_EMPTY
AREA_TOL = S1.AREA_TOL
AXIS_SEED = S1.AXIS_SEED
REF_SEED = S1.REF_SEED


# ================================================================== interval primitives (numba)
@njit(cache=True, fastmath=False, inline="always")
def _rd(x):
    return np.nextafter(x, -np.inf)


@njit(cache=True, fastmath=False, inline="always")
def _ru(x):
    return np.nextafter(x, np.inf)


@njit(cache=True, fastmath=False, inline="always")
def _rdn(x, n):
    for _ in range(n):
        x = np.nextafter(x, -np.inf)
    return x


@njit(cache=True, fastmath=False, inline="always")
def _run(x, n):
    for _ in range(n):
        x = np.nextafter(x, np.inf)
    return x


@njit(cache=True, fastmath=False, inline="always")
def i_add(al, ah, bl, bh):
    return _rd(al + bl), _ru(ah + bh)


@njit(cache=True, fastmath=False, inline="always")
def i_sub(al, ah, bl, bh):
    return _rd(al - bh), _ru(ah - bl)


@njit(cache=True, fastmath=False, inline="always")
def i_mul(al, ah, bl, bh):
    p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
    lo = p1
    if p2 < lo: lo = p2
    if p3 < lo: lo = p3
    if p4 < lo: lo = p4
    hi = p1
    if p2 > hi: hi = p2
    if p3 > hi: hi = p3
    if p4 > hi: hi = p4
    return _rd(lo), _ru(hi)


@njit(cache=True, fastmath=False, inline="always")
def i_div(al, ah, bl, bh):
    """requires 0 not in [bl, bh]; the caller checks."""
    p1 = al / bl; p2 = al / bh; p3 = ah / bl; p4 = ah / bh
    lo = p1
    if p2 < lo: lo = p2
    if p3 < lo: lo = p3
    if p4 < lo: lo = p4
    hi = p1
    if p2 > hi: hi = p2
    if p3 > hi: hi = p3
    if p4 > hi: hi = p4
    return _rd(lo), _ru(hi)


@njit(cache=True, fastmath=False, inline="always")
def i_sqrt(al, ah, nu):
    lo = 0.0 if al <= 0.0 else _rd(math.sqrt(al))
    hi = 0.0 if ah <= 0.0 else _ru(math.sqrt(ah))
    return lo, hi


@njit(cache=True, fastmath=False, inline="always")
def i_atan(al, ah, nu):
    return _rdn(math.atan(al), nu), _run(math.atan(ah), nu)


@njit(cache=True, fastmath=False, inline="always")
def i_cos(al, ah, nu):
    """model R3: |cos x - cos al| <= x - al on [al, ah]."""
    d = _ru(ah - al)
    c = math.cos(al)
    return _rd(_rdn(c, nu) - d), _ru(_run(c, nu) + d)


@njit(cache=True, fastmath=False, inline="always")
def i_sin(al, ah, nu):
    d = _ru(ah - al)
    c = math.sin(al)
    return _rd(_rdn(c, nu) - d), _ru(_run(c, nu) + d)


@njit(cache=True, fastmath=False, inline="always")
def i_tri3(axl, axh, ayl, ayh, azl, azh,
           bxl, bxh, byl, byh, bzl, bzh,
           cxl, cxh, cyl, cyh, czl, czh, nu):
    """interval of the signed spherical triangle area 2 atan2(a.(b x c), 1 + a.b + b.c + c.a).
    Returns (lo, hi, ok); ok is False when the denominator interval straddles 0 (antipodal-ish),
    in which case the caller must declare the instance ambiguous."""
    # n = b x c
    t1l, t1h = i_mul(byl, byh, czl, czh)
    t2l, t2h = i_mul(bzl, bzh, cyl, cyh)
    nxl, nxh = i_sub(t1l, t1h, t2l, t2h)
    t1l, t1h = i_mul(bzl, bzh, cxl, cxh)
    t2l, t2h = i_mul(bxl, bxh, czl, czh)
    nyl, nyh = i_sub(t1l, t1h, t2l, t2h)
    t1l, t1h = i_mul(bxl, bxh, cyl, cyh)
    t2l, t2h = i_mul(byl, byh, cxl, cxh)
    nzl, nzh = i_sub(t1l, t1h, t2l, t2h)
    # num = a . n
    p1l, p1h = i_mul(axl, axh, nxl, nxh)
    p2l, p2h = i_mul(ayl, ayh, nyl, nyh)
    p3l, p3h = i_mul(azl, azh, nzl, nzh)
    sl, sh = i_add(p1l, p1h, p2l, p2h)
    numl, numh = i_add(sl, sh, p3l, p3h)
    # den = 1 + a.b + b.c + c.a
    d1l, d1h = i_mul(axl, axh, bxl, bxh)
    d2l, d2h = i_mul(ayl, ayh, byl, byh)
    d3l, d3h = i_mul(azl, azh, bzl, bzh)
    sl2, sh2 = i_add(d1l, d1h, d2l, d2h)
    abl, abh = i_add(sl2, sh2, d3l, d3h)
    d1l, d1h = i_mul(bxl, bxh, cxl, cxh)
    d2l, d2h = i_mul(byl, byh, cyl, cyh)
    d3l, d3h = i_mul(bzl, bzh, czl, czh)
    sl2, sh2 = i_add(d1l, d1h, d2l, d2h)
    bcl, bch = i_add(sl2, sh2, d3l, d3h)
    d1l, d1h = i_mul(cxl, cxh, axl, axh)
    d2l, d2h = i_mul(cyl, cyh, ayl, ayh)
    d3l, d3h = i_mul(czl, czh, azl, azh)
    sl2, sh2 = i_add(d1l, d1h, d2l, d2h)
    cal, cah = i_add(sl2, sh2, d3l, d3h)
    denl, denh = i_add(1.0, 1.0, abl, abh)
    denl, denh = i_add(denl, denh, bcl, bch)
    denl, denh = i_add(denl, denh, cal, cah)
    # 2 atan2(num, den) = 4 atan(num / (r + den)) with r = hypot(num, den) -- the half-angle form.
    # It is valid on the whole plane except the negative real axis (num = 0, den < 0), which is
    # exactly the antipodal degeneracy the caller's eps_anti predicates already flag, and unlike a
    # quadrant case analysis it is smooth, so the interval stays tight.  A DENOMINATOR THAT GOES
    # NEGATIVE IS ORDINARY HERE (a large spherical triangle) and must NOT be refused.
    q1l, q1h = i_mul(numl, numh, numl, numh)
    q2l, q2h = i_mul(denl, denh, denl, denh)
    ssl, ssh = i_add(q1l, q1h, q2l, q2h)
    if ssl < 0.0:
        ssl = 0.0
    rl, rh = i_sqrt(ssl, ssh, nu)
    sl_, sh_ = i_add(rl, rh, denl, denh)
    if sl_ <= 1e-13:
        return 0.0, 0.0, False
    tl, th = i_div(numl, numh, sl_, sh_)
    al2, ah2 = i_atan(tl, th, nu)
    return _rd(4.0 * al2), _ru(4.0 * ah2), True


# ================================================================== the S^2 leaf, in intervals
@njit(cache=True, fastmath=False, inline="always")
def _pt(cli, chi, sli, shi, wi, e1i, e2i, ccl, cch, ssl_, ssh_):
    """one coordinate of c_i w_i + s_i (cos(t) e1_i + sin(t) e2_i), in intervals."""
    u1l, u1h = i_mul(ccl, cch, e1i, e1i)
    u2l, u2h = i_mul(ssl_, ssh_, e2i, e2i)
    gl, gh = i_add(u1l, u1h, u2l, u2h)
    gl, gh = i_mul(sli, shi, gl, gh)
    t1l, t1h = i_mul(cli, chi, wi, wi)
    return i_add(t1l, t1h, gl, gh)


@njit(cache=True, fastmath=False)
def _s2_kernel_iv(C, w, e1, e2, R, eps_q, eps_ang, eps_in, eps_anti, eps_full, eps_empty,
                  area_tol, nu, out_lo, out_hi, out_amb, out_wid):
    """Interval enclosure of the area fraction of the union of caps {<u, w_i> >= C[m, i]} on S^2.

    Structurally sixcap1_lib._s2_kernel line for line -- same formula, same predicates, same
    margins, same fallback, same modulo-4pi pin -- with every arithmetic operation replaced by an
    outward-rounded interval operation.  out_wid records the enclosure width per instance (the
    number GUARD_AREA was standing in for)."""
    M, k = C.shape
    fpl = _rd(4.0 * math.pi); fph = _ru(4.0 * math.pi)
    tpl = _rd(2.0 * math.pi); tph = _ru(2.0 * math.pi)
    cl = np.empty(k); ch = np.empty(k)
    sl = np.empty(k); sh = np.empty(k)
    act = np.zeros(k, dtype=np.bool_)
    vxl = np.empty((k, k, 2)); vxh = np.empty((k, k, 2))
    vyl = np.empty((k, k, 2)); vyh = np.empty((k, k, 2))
    vzl = np.empty((k, k, 2)); vzh = np.empty((k, k, 2))
    vex = np.zeros((k, k), dtype=np.bool_)
    angl = np.empty(2 * k); angh = np.empty(2 * k); angm = np.empty(2 * k)

    for m in range(M):
        amb = False
        n_act = 0
        Aminl = 0.0; Aminh = 0.0          # lower bound of max_i area_i  (interval)
        Asuml = 0.0; Asumh = 0.0
        for i in range(k):
            ci = C[m, i]
            if ci < -1.0 + eps_full:
                ci = -1.0 + eps_full
            if ci < 1.0 - eps_empty:
                act[i] = True
                cl[i] = ci; ch[i] = ci
                q1l, q1h = i_mul(ci, ci, ci, ci)
                q2l, q2h = i_sub(1.0, 1.0, q1l, q1h)
                if q2l < 0.0:
                    q2l = 0.0
                sl[i], sh[i] = i_sqrt(q2l, q2h, nu)
                n_act += 1
                onel, oneh = i_sub(1.0, 1.0, ci, ci)
                al_, ah_ = i_mul(tpl, tph, onel, oneh)
                Asuml, Asumh = i_add(Asuml, Asumh, al_, ah_)
                if al_ > Aminl:
                    Aminl = al_; Aminh = ah_
            else:
                act[i] = False
                cl[i] = 2.0; ch[i] = 2.0
                sl[i] = 0.0; sh[i] = 0.0
        Amaxh = fph
        if Asumh < Amaxh:
            Amaxh = Asumh
        if n_act == 0:
            out_lo[m] = 0.0; out_hi[m] = 0.0; out_amb[m] = False; out_wid[m] = 0.0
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
                g1l, g1h = i_mul(w[i, 0], w[i, 0], w[j, 0], w[j, 0])
                g2l, g2h = i_mul(w[i, 1], w[i, 1], w[j, 1], w[j, 1])
                g3l, g3h = i_mul(w[i, 2], w[i, 2], w[j, 2], w[j, 2])
                gl, gh = i_add(g1l, g1h, g2l, g2h)
                gl, gh = i_add(gl, gh, g3l, g3h)
                g2l_, g2h_ = i_mul(gl, gh, gl, gh)
                dl, dh = i_sub(1.0, 1.0, g2l_, g2h_)
                if dl <= 0.0:
                    amb = True
                    continue
                invl, invh = i_div(1.0, 1.0, dl, dh)
                t1l, t1h = i_mul(gl, gh, ch[j], ch[j])
                nl, nh = i_sub(cl[i], ch[i], t1l, t1h)
                all_, alh_ = i_mul(nl, nh, invl, invh)
                t1l, t1h = i_mul(gl, gh, ch[i], ch[i])
                nl, nh = i_sub(cl[j], ch[j], t1l, t1h)
                bel_, beh_ = i_mul(nl, nh, invl, invh)
                t1l, t1h = i_mul(all_, alh_, cl[i], ch[i])
                t2l, t2h = i_mul(bel_, beh_, cl[j], ch[j])
                ql, qh = i_sub(1.0, 1.0, t1l, t1h)
                ql, qh = i_sub(ql, qh, t2l, t2h)
                if ql <= eps_q and qh >= -eps_q:
                    amb = True
                if ql > eps_q:
                    prl, prh = i_mul(ql, qh, invl, invh)
                    if prl < 0.0:
                        prl = 0.0
                    tl, th = i_sqrt(prl, prh, nu)
                    p1l, p1h = i_mul(w[i, 1], w[i, 1], w[j, 2], w[j, 2])
                    p2l, p2h = i_mul(w[i, 2], w[i, 2], w[j, 1], w[j, 1])
                    nxl, nxh = i_sub(p1l, p1h, p2l, p2h)
                    p1l, p1h = i_mul(w[i, 2], w[i, 2], w[j, 0], w[j, 0])
                    p2l, p2h = i_mul(w[i, 0], w[i, 0], w[j, 2], w[j, 2])
                    nyl, nyh = i_sub(p1l, p1h, p2l, p2h)
                    p1l, p1h = i_mul(w[i, 0], w[i, 0], w[j, 1], w[j, 1])
                    p2l, p2h = i_mul(w[i, 1], w[i, 1], w[j, 0], w[j, 0])
                    nzl, nzh = i_sub(p1l, p1h, p2l, p2h)
                    q1l, q1h = i_mul(all_, alh_, w[i, 0], w[i, 0])
                    q2l, q2h = i_mul(bel_, beh_, w[j, 0], w[j, 0])
                    bxl, bxh = i_add(q1l, q1h, q2l, q2h)
                    q1l, q1h = i_mul(all_, alh_, w[i, 1], w[i, 1])
                    q2l, q2h = i_mul(bel_, beh_, w[j, 1], w[j, 1])
                    byl, byh = i_add(q1l, q1h, q2l, q2h)
                    q1l, q1h = i_mul(all_, alh_, w[i, 2], w[i, 2])
                    q2l, q2h = i_mul(bel_, beh_, w[j, 2], w[j, 2])
                    bzl, bzh = i_add(q1l, q1h, q2l, q2h)
                    t1l, t1h = i_mul(tl, th, nxl, nxh)
                    vxl[i, j, 0], vxh[i, j, 0] = i_add(bxl, bxh, t1l, t1h)
                    vxl[i, j, 1], vxh[i, j, 1] = i_sub(bxl, bxh, t1l, t1h)
                    t1l, t1h = i_mul(tl, th, nyl, nyh)
                    vyl[i, j, 0], vyh[i, j, 0] = i_add(byl, byh, t1l, t1h)
                    vyl[i, j, 1], vyh[i, j, 1] = i_sub(byl, byh, t1l, t1h)
                    t1l, t1h = i_mul(tl, th, nzl, nzh)
                    vzl[i, j, 0], vzh[i, j, 0] = i_add(bzl, bzh, t1l, t1h)
                    vzl[i, j, 1], vzh[i, j, 1] = i_sub(bzl, bzh, t1l, t1h)
                    vex[i, j] = True; vex[j, i] = True
                    for v in range(2):
                        vxl[j, i, v] = vxl[i, j, v]; vxh[j, i, v] = vxh[i, j, v]
                        vyl[j, i, v] = vyl[i, j, v]; vyh[j, i, v] = vyh[i, j, v]
                        vzl[j, i, v] = vzl[i, j, v]; vzh[j, i, v] = vzh[i, j, v]
                        r1l, r1h = i_mul(R[0], R[0], vxl[i, j, v], vxh[i, j, v])
                        r2l, r2h = i_mul(R[1], R[1], vyl[i, j, v], vyh[i, j, v])
                        r3l, r3h = i_mul(R[2], R[2], vzl[i, j, v], vzh[i, j, v])
                        rl, rh = i_add(r1l, r1h, r2l, r2h)
                        rl, rh = i_add(rl, rh, r3l, r3h)
                        ol, oh = i_add(1.0, 1.0, rl, rh)
                        if ol <= eps_anti and oh >= -eps_anti:
                            amb = True

        # ---- boundary arcs per circle
        Sl = 0.0; Sh = 0.0
        anyb = False
        for i in range(k):
            if not act[i]:
                continue
            nv = 0
            for j in range(k):
                if j != i and vex[i, j]:
                    for v in range(2):
                        a1l, a1h = i_mul(vxl[i, j, v], vxh[i, j, v], e1[i, 0], e1[i, 0])
                        a2l, a2h = i_mul(vyl[i, j, v], vyh[i, j, v], e1[i, 1], e1[i, 1])
                        a3l, a3h = i_mul(vzl[i, j, v], vzh[i, j, v], e1[i, 2], e1[i, 2])
                        Xl, Xh = i_add(a1l, a1h, a2l, a2h)
                        Xl, Xh = i_add(Xl, Xh, a3l, a3h)
                        a1l, a1h = i_mul(vxl[i, j, v], vxh[i, j, v], e2[i, 0], e2[i, 0])
                        a2l, a2h = i_mul(vyl[i, j, v], vyh[i, j, v], e2[i, 1], e2[i, 1])
                        a3l, a3h = i_mul(vzl[i, j, v], vzh[i, j, v], e2[i, 2], e2[i, 2])
                        Yl, Yh = i_add(a1l, a1h, a2l, a2h)
                        Yl, Yh = i_add(Yl, Yh, a3l, a3h)
                        # atan2(Y, X) as an interval: the argument's own rounding is bounded by
                        # a 1-ulp libm model plus the interval of Y/X (or of X/Y off-axis)
                        Xm = 0.5 * (Xl + Xh); Ym = 0.5 * (Yl + Yh)
                        amid = math.atan2(Ym, Xm)
                        # |grad atan2| = 1 / radius, so the angle's interval is covered by
                        # amid +- sqrt(2) * max(width) / (radius at the midpoint - sqrt(2) * max
                        # width), the denominator being a LOWER bound of the radius on the box
                        dxy = _ru(1.4142135623730951 * max(Xh - Xl, Yh - Yl))
                        radm = math.sqrt(Xm * Xm + Ym * Ym)
                        radlo = _rd(_rd(radm) - dxy)
                        if radlo <= 1e-12:
                            amb = True
                            dang = 4.0
                        else:
                            dang = _ru(dxy / radlo)
                        angl[nv] = _rd(_rdn(amid, nu) - dang)
                        angh[nv] = _ru(_run(amid, nu) + dang)
                        angm[nv] = amid
                        nv += 1
            # insertion sort on the midpoints, carrying the interval
            for a_ in range(1, nv):
                km = angm[a_]; kl = angl[a_]; kh = angh[a_]; b_ = a_ - 1
                while b_ >= 0 and angm[b_] > km:
                    angm[b_ + 1] = angm[b_]; angl[b_ + 1] = angl[b_]; angh[b_ + 1] = angh[b_]
                    b_ -= 1
                angm[b_ + 1] = km; angl[b_ + 1] = kl; angh[b_ + 1] = kh
            narc = nv if nv > 0 else 1
            for a_ in range(narc):
                if nv == 0:
                    stl = 0.0; sth = 0.0; enl = tpl; enh = tph
                else:
                    stl = angl[a_]; sth = angh[a_]
                    if a_ + 1 < nv:
                        enl = angl[a_ + 1]; enh = angh[a_ + 1]
                    else:
                        enl, enh = i_add(angl[0], angh[0], tpl, tph)
                betal, betah = i_sub(enl, enh, stl, sth)
                if betal < eps_ang:
                    amb = True
                    if betal < 0.0:
                        betal = 0.0
                pml, pmh = i_mul(0.5, 0.5, i_add(stl, sth, enl, enh)[0], i_add(stl, sth, enl, enh)[1])
                cpl, cph = i_cos(pml, pmh, nu)
                spl, sph = i_sin(pml, pmh, nu)
                # midpoint of the arc on the sphere
                mxl, mxh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 0], e1[i, 0], e2[i, 0], cpl, cph, spl, sph)
                myl, myh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 1], e1[i, 1], e2[i, 1], cpl, cph, spl, sph)
                mzl, mzh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 2], e1[i, 2], e2[i, 2], cpl, cph, spl, sph)
                inside = False
                for j in range(k):
                    if j == i or not act[j]:
                        continue
                    d1l, d1h = i_mul(mxl, mxh, w[j, 0], w[j, 0])
                    d2l, d2h = i_mul(myl, myh, w[j, 1], w[j, 1])
                    d3l, d3h = i_mul(mzl, mzh, w[j, 2], w[j, 2])
                    djl, djh = i_add(d1l, d1h, d2l, d2h)
                    djl, djh = i_add(djl, djh, d3l, d3h)
                    djl, djh = i_sub(djl, djh, cl[j], ch[j])
                    if djl < eps_in and djh > -eps_in:
                        amb = True
                    if djl > 0.0:
                        inside = True
                if inside:
                    continue
                anyb = True
                csl, csh = i_cos(stl, sth, nu); ssl, ssh = i_sin(stl, sth, nu)
                cel, ceh = i_cos(enl, enh, nu); sel, seh = i_sin(enl, enh, nu)
                # P
                Pxl, Pxh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 0], e1[i, 0], e2[i, 0], csl, csh, ssl, ssh)
                Pyl, Pyh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 1], e1[i, 1], e2[i, 1], csl, csh, ssl, ssh)
                Pzl, Pzh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 2], e1[i, 2], e2[i, 2], csl, csh, ssl, ssh)
                Qxl, Qxh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 0], e1[i, 0], e2[i, 0], cel, ceh, sel, seh)
                Qyl, Qyh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 1], e1[i, 1], e2[i, 1], cel, ceh, sel, seh)
                Qzl, Qzh = _pt(cl[i], ch[i], sl[i], sh[i], w[i, 2], e1[i, 2], e2[i, 2], cel, ceh, sel, seh)
                # antipodal chord margin
                z1l, z1h = i_mul(Pxl, Pxh, Qxl, Qxh)
                z2l, z2h = i_mul(Pyl, Pyh, Qyl, Qyh)
                z3l, z3h = i_mul(Pzl, Pzh, Qzl, Qzh)
                zl, zh = i_add(z1l, z1h, z2l, z2h)
                zl, zh = i_add(zl, zh, z3l, z3h)
                zl, zh = i_add(1.0, 1.0, zl, zh)
                if zl < eps_anti and zh > -eps_anti:
                    amb = True
                onel, oneh = i_sub(1.0, 1.0, cl[i], ch[i])
                segl, segh = i_mul(betal, betah, onel, oneh)
                t1l, t1h, ok = i_tri3(w[i, 0], w[i, 0], w[i, 1], w[i, 1], w[i, 2], w[i, 2],
                                      Pxl, Pxh, Pyl, Pyh, Pzl, Pzh, Qxl, Qxh, Qyl, Qyh, Qzl, Qzh, nu)
                if not ok:
                    amb = True
                segl, segh = i_sub(segl, segh, t1l, t1h)
                f1l, f1h, ok2 = i_tri3(R[0], R[0], R[1], R[1], R[2], R[2],
                                       Pxl, Pxh, Pyl, Pyh, Pzl, Pzh, Qxl, Qxh, Qyl, Qyh, Qzl, Qzh, nu)
                if not ok2:
                    amb = True
                Sl, Sh = i_add(Sl, Sh, segl, segh)
                Sl, Sh = i_add(Sl, Sh, f1l, f1h)

        # ---- pin modulo 4 pi (sixcap1's choice of kk, from the interval midpoint)
        if not anyb:
            Avl = fpl; Avh = fph
        else:
            Smid = 0.5 * (Sl + Sh)
            kk = math.floor((0.5 * (Aminl + Amaxh) - Smid) / (4.0 * math.pi) + 0.5)
            t1l, t1h = i_mul(fpl, fph, kk, kk)
            Avl, Avh = i_add(Sl, Sh, t1l, t1h)
            win = area_tol * 4.0 * math.pi
            if Avl < Aminl - win or Avh > Amaxh + win:
                amb = True
            # uniqueness of the pin: the next candidate must be outside the window
            if Avh + 4.0 * math.pi <= Amaxh + win or Avl - 4.0 * math.pi >= Aminl - win:
                amb = True
        if amb:
            lo, _ = i_div(Aminl, Aminl, fpl, fph)
            _, hi = i_div(Amaxh, Amaxh, fpl, fph)
        else:
            lo, hi = i_div(Avl, Avh, fpl, fph)
        out_wid[m] = hi - lo
        if lo < 0.0: lo = 0.0
        if lo > 1.0: lo = 1.0
        if hi < 0.0: hi = 0.0
        if hi > 1.0: hi = 1.0
        out_lo[m] = lo; out_hi[m] = hi; out_amb[m] = amb


class Sphere2UnionIV:
    """sixcap1_lib.Sphere2Union with the kernel replaced by the interval one.  Same centres, same
    frame, same reference point (the same fixed seeds), so instance for instance the two classes
    bound the SAME number and their enclosures are directly comparable."""

    def __init__(self, w):
        self.ref = S1.Sphere2Union(w)       # READ-ONLY: reuse its frame construction verbatim
        self.k = self.ref.k
        self.w = self.ref.w
        self.e1 = self.ref.e1
        self.e2 = self.ref.e2
        self.R = self.ref.R
        self.max_width = 0.0

    def bounds(self, C, trans_ulp=None):
        nu = TRANS_ULP if trans_ulp is None else int(trans_ulp)
        C = np.ascontiguousarray(np.asarray(C, dtype=float))
        M = len(C)
        lo = np.empty(M); hi = np.empty(M)
        amb = np.zeros(M, dtype=np.bool_); wid = np.zeros(M)
        _s2_kernel_iv(C, self.w, self.e1, self.e2, self.R, EPS_Q, EPS_ANG, EPS_IN, EPS_ANTI,
                      EPS_FULL, EPS_EMPTY, AREA_TOL, nu, lo, hi, amb, wid)
        if M:
            self.max_width = max(self.max_width, float(np.max(wid[~amb])) if (~amb).any() else 0.0)
        return lo, hi, int(amb.sum())


# ================================================================== outward-rounded numpy helpers
def nrd(x):
    x = np.asarray(x, dtype=float)
    return np.where(np.isfinite(x), np.nextafter(x, -np.inf), x)


def nru(x):
    x = np.asarray(x, dtype=float)
    return np.where(np.isfinite(x), np.nextafter(x, np.inf), x)


def nrdn(x, n):
    for _ in range(n):
        x = nrd(x)
    return x


def nrun(x, n):
    for _ in range(n):
        x = nru(x)
    return x


def a_mul(al, ah, bl, bh):
    p = np.stack([al * bl, al * bh, ah * bl, ah * bh])
    return nrd(np.min(p, axis=0)), nru(np.max(p, axis=0))


def a_sub(al, ah, bl, bh):
    return nrd(al - bh), nru(ah - bl)


def a_add(al, ah, bl, bh):
    return nrd(al + bl), nru(ah + bh)


def a_div(al, ah, bl, bh):
    with np.errstate(divide="ignore", invalid="ignore"):
        p = np.stack([al / bl, al / bh, ah / bl, ah / bh])
    return nrd(np.min(p, axis=0)), nru(np.max(p, axis=0))


def a_cos(al, ah, nu=TRANS_ULP):
    d = nru(ah - al)
    c = np.cos(al)
    return nrd(nrdn(c, nu) - d), nru(nrun(c, nu) + d)


def a_sin(al, ah, nu=TRANS_ULP):
    d = nru(ah - al)
    c = np.sin(al)
    return nrd(nrdn(c, nu) - d), nru(nrun(c, nu) + d)


# ================================================================== level provenance (R4, R5)
def level_slop(level):
    """(rho, delta_Q): rho bounds |m_i - (a_i e + b_i Qp w_i)| over the caps (model R4), delta_Q
    bounds |Qp^T Qp - I| (model R5).  Both MEASURED from the stored matrices, rounded up.

    The residual is computed in float too, so it is itself only accurate to ~1e-16; it is
    multiplied by 4 and floored at 8e-16 below, which covers that and the norm's own rounding."""
    Qp = np.asarray(level.Qp, dtype=float)
    e = np.asarray(level.e, dtype=float)
    rec = np.outer(level.a, e) + level.b[:, None] * (level.w @ Qp.T)
    rho = float(np.max(np.linalg.norm(rec - level._centres, axis=1)))
    rho = max(4.0 * rho, 8e-16)
    G = Qp.T @ Qp
    dq = max(4.0 * float(np.max(np.abs(G - np.eye(G.shape[0])))), 8e-16)
    return float(nru(rho)), float(nru(dq))


def make_level(centres, axis):
    """apply1_sigma.Level with the input centres retained so R4's residual is measurable."""
    L = AS.Level(centres, axis=axis)
    L._centres = np.array(centres, dtype=float)
    return L


# ================================================================== panel thresholds, no GUARD_THR
def panel_extremes_dr(level, c_lo, c_hi, t0, t1, rho, nu=TRANS_ULP):
    """Outward-rounded min and max of the sub-threshold (c - a cos t)/(b sin t) over panels
    [t0, t1] and threshold intervals [c_lo, c_hi], with model R4's residual rho folded into the
    numerator.  Candidates: the two endpoints plus the interior critical point cos t* = a/c
    (a superset of the extremum's candidates, which is harmless).  Interval arithmetic, no
    a-priori error term and no GUARD_THR."""
    a = level.a[None, :]
    b = level.b[None, :]
    t0 = np.asarray(t0, dtype=float)[:, None]
    t1 = np.asarray(t1, dtype=float)[:, None]
    shp = np.broadcast_shapes(t0.shape, c_lo.shape)
    a = np.broadcast_to(a, shp); b = np.broadcast_to(b, shp)
    t0 = np.broadcast_to(t0, shp); t1 = np.broadcast_to(t1, shp)

    def thr(cl, ch, ul, uh):
        """interval of (c - a cos t)/(b sin t) for t in [ul, uh], c in [cl, ch], with model R4's
        residual rho in the numerator.  Where the denominator interval reaches 0 (a panel end at
        t = 0 or pi) the sub-threshold is unbounded ABOVE when the numerator is positive and
        unbounded BELOW when it is negative: the singular candidate then constrains only the
        side it actually reaches, which is sixcap1's rule and is why the panel's finite endpoint
        still gives the other side."""
        ctl, cth = a_cos(ul, uh, nu)
        stl, sth = a_sin(ul, uh, nu)
        pl, ph = a_mul(a, a, ctl, cth)
        numl, numh = a_sub(cl, ch, pl, ph)
        numl = nrd(numl - rho); numh = nru(numh + rho)
        denl, denh = a_mul(b, b, stl, sth)
        ok = denl > 0.0
        vl, vh = a_div(numl, numh, np.where(ok, denl, 1.0), np.where(ok, denh, 1.0))
        # not ok: +inf whenever the numerator can be positive, -inf whenever it can be negative;
        # a candidate set to +inf cannot lower the min and one set to -inf cannot raise the max
        vl = np.where(ok, vl, np.where(numl < 0.0, -np.inf, np.inf))
        vh = np.where(ok, vh, np.where(numh > 0.0, np.inf, -np.inf))
        return vl, vh

    v0l, v0h = thr(c_lo, c_hi, t0, t0)
    v1l, v1h = thr(c_lo, c_hi, t1, t1)
    # critical point t* = arccos(a/c) as an interval; include the candidate whenever it meets
    # the panel (a superset of candidates is safe on both sides)
    with np.errstate(divide="ignore", invalid="ignore"):
        rl, rh = a_div(a, a, np.minimum(c_lo, c_hi), np.maximum(c_lo, c_hi))
    fin = np.isfinite(rl) & np.isfinite(rh) & (np.abs(rl) < 1.0) & (np.abs(rh) < 1.0)
    tsl = np.where(fin, nrdn(np.arccos(np.clip(rh, -1.0, 1.0)), nu), 0.0)
    tsh = np.where(fin, nrun(np.arccos(np.clip(rl, -1.0, 1.0)), nu), 0.0)
    meets = fin & (tsh > t0) & (tsl < t1)
    ul = np.where(meets, np.maximum(tsl, t0), t0)
    uh = np.where(meets, np.minimum(tsh, t1), t0)
    uh = np.maximum(uh, ul)
    vsl, vsh = thr(c_lo, c_hi, ul, uh)
    lo = np.minimum(np.minimum(v0l, v1l), np.where(meets, vsl, np.inf))
    hi = np.maximum(np.maximum(v0h, v1h), np.where(meets, vsh, -np.inf))
    return lo, hi


def panel_weights_dr(level, t0, t1, nu=TRANS_ULP):
    """(W_lo, W_hi) for the slice weight integral over [t0, t1], interval arithmetic on the EXACT
    antiderivative, nextafter outward at every operation.  No GUARD_W: the weight's error is
    ABSOLUTE here, which is exactly the case a relative guard cannot cover (sixread1 sec 2f ii)."""
    n = level.n
    t0 = np.asarray(t0, dtype=float); t1 = np.asarray(t1, dtype=float)

    def F(t):
        cl, ch = a_cos(t, t, nu)
        if n == 4:                       # f = -cos t + cos^3 t / 3
            q1l, q1h = a_mul(cl, ch, cl, ch)
            q2l, q2h = a_mul(q1l, q1h, cl, ch)
            d3l, d3h = a_div(q2l, q2h, np.full_like(q2l, 3.0), np.full_like(q2h, 3.0))
            return a_sub(d3l, d3h, cl, ch)
        if n == 3:                       # f = (t - sin t cos t) / 2
            sl, sh = a_sin(t, t, nu)
            pl, ph = a_mul(sl, sh, cl, ch)
            ml, mh = a_sub(t, t, pl, ph)
            return a_div(ml, mh, np.full_like(ml, 2.0), np.full_like(mh, 2.0))
        if n == 2:                       # f = -cos t
            return nrd(-ch), nru(-cl)
        raise ValueError("n = %d" % n)

    f0l, f0h = F(t0)
    f1l, f1h = F(t1)
    dl, dh = a_sub(f1l, f1h, f0l, f0h)
    Bn = level.Bn
    Bl = nrd(np.full_like(dl, Bn)); Bh = nru(np.full_like(dh, Bn))
    if n == 3:
        Bl = nrdn(np.full_like(dl, math.pi / 2.0), 2); Bh = nrun(np.full_like(dh, math.pi / 2.0), 2)
    if n == 4:
        Bl = nrd(np.full_like(dl, 4.0 / 3.0)); Bh = nru(np.full_like(dh, 4.0 / 3.0))
    Wl, Wh = a_div(dl, dh, Bl, Bh)
    return np.maximum(Wl, 0.0), np.maximum(Wh, 0.0)


# ================================================================== outward-rounded weighted sum
@njit(cache=True, fastmath=False)
def _wsum_lo(v, w1, w2):
    """sum_i v_i w1_i w2_i, rounded DOWN at every operation (v, w1, w2 >= 0)."""
    s = 0.0
    for i in range(v.shape[0]):
        p = np.nextafter(v[i] * w1[i], -np.inf)
        p = np.nextafter(p * w2[i], -np.inf)
        s = np.nextafter(s + p, -np.inf)
    return s


@njit(cache=True, fastmath=False)
def _wsum_hi(v, w1, w2):
    s = 0.0
    for i in range(v.shape[0]):
        p = np.nextafter(v[i] * w1[i], np.inf)
        p = np.nextafter(p * w2[i], np.inf)
        s = np.nextafter(s + p, np.inf)
    return s


# ================================================================== the S^4 enclosure, one target
class SixCapDR:
    """sixcap1_lib.SixCap with the arithmetic replaced.  Same axes (S1.generic_axis, same seeds),
    same allocation, same panel scheme; the returned enclosure carries no asserted guard."""

    def __init__(self, E, trans_ulp=None):
        E = np.asarray(E, dtype=float)
        E = E / np.linalg.norm(E, axis=1, keepdims=True)
        self.E = E
        self.nu = TRANS_ULP if trans_ulp is None else int(trans_ulp)
        self.L4 = make_level(E, S1.generic_axis(E, 4))
        self.L3 = make_level(self.L4.w, S1.generic_axis(self.L4.w, 3))
        assert not np.any(self.L4.degenerate) and not np.any(self.L3.degenerate)
        self.S2 = Sphere2UnionIV(self.L3.w)
        self.k = len(E)
        self.rho4, self.dq4 = level_slop(self.L4)
        self.rho3, self.dq3 = level_slop(self.L3)
        # model R5: the parametrisation slop, DERIVED from the measured frame defect
        self.slop_param = float(nru(nru(3.0 * (3.0 * self.dq4 + 2.0 * self.dq3))))

    # ---------------------------------------------------------------- panel evaluation
    def _panels(self, c, th0, th1, ph0, ph1, want_hi, chunk=1 << 15):
        M = len(th0)
        k = self.k
        c0 = np.full((M, k), float(c))
        c3lo, c3hi = panel_extremes_dr(self.L4, c0, c0, th0, th1, self.rho4, self.nu)
        c2lo, c2hi = panel_extremes_dr(self.L3, c3lo, c3hi, ph0, ph1, self.rho3, self.nu)
        lo = np.zeros(M); hi = np.zeros(M) if want_hi else None
        full_lo = np.any(c2hi <= -1.0 + EPS_FULL, axis=1)
        empty_hi = np.all(c2lo >= 1.0 - EPS_EMPTY, axis=1)
        lo[full_lo] = 1.0
        need_lo = ~full_lo & ~np.all(c2hi >= 1.0 - EPS_EMPTY, axis=1)
        n_amb = 0; n_eval = 0
        idx = np.nonzero(need_lo)[0]
        for s in range(0, len(idx), chunk):
            ii = idx[s:s + chunk]
            l, _, na = self.S2.bounds(c2hi[ii], self.nu)
            lo[ii] = l; n_amb += na; n_eval += len(ii)
        if want_hi:
            full_hi = np.any(c2lo <= -1.0 + EPS_FULL, axis=1)
            hi[full_hi] = 1.0
            need_hi = ~full_hi & ~empty_hi
            idx = np.nonzero(need_hi)[0]
            for s in range(0, len(idx), chunk):
                ii = idx[s:s + chunk]
                _, h, na = self.S2.bounds(c2lo[ii], self.nu)
                hi[ii] = h; n_amb += na; n_eval += len(ii)
        return lo, hi, n_amb, n_eval

    def bound(self, c, N4, N3, P4=256, P3=128, want_hi=True, coarse_only=False):
        te = np.linspace(0.0, math.pi, P4 + 1); pe = np.linspace(0.0, math.pi, P3 + 1)
        T0, T1 = te[:-1], te[1:]; F0, F1 = pe[:-1], pe[1:]
        W4lo, W4hi = panel_weights_dr(self.L4, T0, T1, self.nu)
        W3lo, W3hi = panel_weights_dr(self.L3, F0, F1, self.nu)
        th0 = np.repeat(T0, P3); th1 = np.repeat(T1, P3)
        ph0 = np.tile(F0, P4); ph1 = np.tile(F1, P4)
        lo, hi, n_amb, n_eval = self._panels(c, th0, th1, ph0, ph1, True)
        loR = lo.reshape(P4, P3); hiR = hi.reshape(P4, P3)
        w1lo = np.repeat(W4lo, P3); w2lo = np.tile(W3lo, P4)
        w1hi = np.repeat(W4hi, P3); w2hi = np.tile(W3hi, P4)
        LOc = _wsum_lo(lo, w1lo, w2lo)
        HIc = _wsum_hi(hi, w1hi, w2hi)
        LOc = max(float(nrd(LOc - self.slop_param)), 0.0)
        HIc = min(float(nru(HIc + self.slop_param)), 1.0)
        res = dict(lo_coarse=LOc, hi_coarse=HIc, n_eval=n_eval, n_amb=n_amb,
                   n_panels_coarse=P4 * P3, leaf_width=self.S2.max_width,
                   rho4=self.rho4, rho3=self.rho3, slop_param=self.slop_param)
        if coarse_only:
            res["lo"], res["hi"] = LOc, HIc
            return res
        # the panel's first-order width TIMES its full weight W4hi x W3hi -- sixcap1's expression,
        # which drives the adaptive allocation.  Dropping the phi factor here changes only
        # TIGHTNESS, never validity, but it cost 1.5e-05 to 7.8e-05 of floor at the decades when
        # this line carried only W4hi; gate R7A in sixcap2_cert.py is what found that.
        width = np.maximum(hiR - loR, 0.0) * (W4hi[:, None] * W3hi[None, :])
        wp = width.sum(axis=1)
        sq = np.sqrt(wp)
        if sq.sum() <= 0:
            n_p = np.ones(P4, dtype=int)
        else:
            n_p = np.maximum(1, np.round(N4 * sq / sq.sum()).astype(int))
        TH0 = []; TH1 = []; PH0 = []; PH1 = []; W4L = []; W4H = []; W3L = []; W3H = []
        for p in range(P4):
            sub = np.linspace(T0[p], T1[p], n_p[p] + 1)
            w4l, w4h = panel_weights_dr(self.L4, sub[:-1], sub[1:], self.nu)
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
            w3l, w3h = panel_weights_dr(self.L3, phis0, phis1, self.nu)
            nq = len(phis0)
            TH0.append(np.repeat(sub[:-1], nq)); TH1.append(np.repeat(sub[1:], nq))
            PH0.append(np.tile(phis0, n_p[p])); PH1.append(np.tile(phis1, n_p[p]))
            W4L.append(np.repeat(w4l, nq)); W4H.append(np.repeat(w4h, nq))
            W3L.append(np.tile(w3l, n_p[p])); W3H.append(np.tile(w3h, n_p[p]))
        th0 = np.concatenate(TH0); th1 = np.concatenate(TH1)
        ph0 = np.concatenate(PH0); ph1 = np.concatenate(PH1)
        W4L = np.concatenate(W4L); W4H = np.concatenate(W4H)
        W3L = np.concatenate(W3L); W3H = np.concatenate(W3H)
        lo, hi, na, ne = self._panels(c, th0, th1, ph0, ph1, want_hi)
        LO = _wsum_lo(lo, W4L, W3L)
        LO = max(float(nrd(LO - self.slop_param)), 0.0)
        res.update(lo=max(LO, LOc), n_eval=n_eval + ne, n_amb=n_amb + na,
                   n_panels_fine=len(th0), n_theta=int(n_p.sum()),
                   leaf_width=self.S2.max_width)
        if want_hi:
            HI = _wsum_hi(hi, W4H, W3H)
            HI = min(float(nru(HI + self.slop_param)), 1.0)
            res["hi"] = min(HI, HIc)
        else:
            res["hi"] = None
        return res
