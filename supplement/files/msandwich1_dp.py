#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""msandwich1_dp.py -- THE ARITY-INTERVAL SANDWICH around the certified DP.

LANE MSANDWICH.  Registry shard
chain/registry.d/arity-sandwich-dp--msandwich1.md, committed before the first
line of this file (rule 12).  Report: chain/msandwich1_MSANDWICH.md.

THE GAP THIS CLOSES.  Every certified (H1) DP row carries the standing caveat
"NOTHING between ladder points above m = 60 -- the single-crossing assumption,
UNVERIFIED" (certdp1_CERTDP.md sec 1.4 item 6; certdp2_CERTDP2.md sec 1.7
item 1; lencert1_LENCERT.md sec 8).  Arities are swept at every integer of
[d+1, 60] and then only at the points of a 1.30-geometric ladder up to M(d).
Nothing on the record makes the DP's bound monotone in m -- certdp2 sec 5.5's
upper-ladder residue is a counter-example -- so an off-ladder integer between
two clearing ladder points is not covered by either of them.

PROVENANCE AND RULE 2.  chain/certdp2_certdp.py (CONTENT-HASH
368f8901b799170a) is a FROZEN shared module.  It is IMPORTED READ-ONLY here
and is neither edited nor copied: the cap table, the two kernels, the directed
rounding, the memoised shift matrix, the band-local sup-sigma' routine, T_of,
M_of, ladder2, s_max_hi, the lambda grid and the two-species reduction all
come from it by import.  Exactly ONE routine is re-written -- the recursion
driver dp() -- because the class it optimises over is a different one.  The
re-write is a TRANSCRIPTION of certdp2_certdp.dp with three marked changes
and nothing else, which is why gate S0 (m_lo = m_hi) can demand BIT-IDENTITY
rather than agreement to a tolerance.

THE OBJECT.  For an integer arity interval [m_lo, m_hi], the RELAXED class

    C[m_lo, m_hi] := { G : (EX) holds for SOME m in [m_lo, m_hi],
                           (UB) and the DONE set are evaluated at m_hi,
                           (LV) and (HL) as they stand }

contains C(m) for every integer m in [m_lo, m_hi] (Proposition SANDWICH,
chain/msandwich1_MSANDWICH.md sec 2).  So ONE certified run on
C[m_lo, m_hi] lower-bounds inf F at EVERY integer arity of the interval,
and a ladder of such intervals covering (60, M(d)] discharges the caveat.

WHERE m ENTERS certdp2_certdp.dp, AND IN WHICH DIRECTION (the audit, sec 1 of
the report; `grep -n "\bm\b"` over the function body, RUN -- these are the
only sites, mode 'cert'):

  L536-537  Gs_lo = rdown(m*f_down(sg)); Gs_hi = rup(m*f_up(sg))
            (EX) at x = gamma/2, an EQUALITY.  It fixes the DP's start index
            j0 = floor((theta_lo(Gs_lo) - gamma/2)/dU).  theta is increasing,
            so j0 is NON-DECREASING in m: the true start of an arity in the
            interval lies in [j0(m_lo), j0(m_hi)].
            CHANGE 1: the start is the MINIMUM of V over that index range.

  L562,567  seg = rdown(m * ...); segU = rup(m * ...)
            the exact integral of phi dG over [0, gamma/2], LINEAR AND
            INCREASING in m (its measure is m dsigma_cap, by (EX)).
            CHANGE 2: evaluated at m_lo.

  L585      ms_hi = min(rup(m*sigma_hi(xg)), 1.0)  ->  ceil_idx, done_ok
            (UB), the union bound.  A ceiling that RELAXES as m grows, and a
            DONE set that GROWS with m.
            CHANGE 3: evaluated at m_hi.  This also carries lever b, whose
            per-band gaps g_i are read off these same ceilings (cfull), so
            the band-local slop is evaluated at m_hi too -- the conservative
            direction, since g is non-decreasing in the ceiling.

  (nothing else)  The band infima b, TV(b), b[0], the global slop, the
            kernels, the far cap, the obtuse value, lever a's 90deg
            truncation, the two-species budget min(1, k sigma_cap(x_thr)) and
            the Lagrange charge lambda*S_max are all INDEPENDENT of m.
            Theorem FW -- whose floor m[1 - (m-1)s_cap(alpha)]_+ is NOT
            monotone in m (fwread1_FWREAD.md sec 4.3) -- is NOT IN THIS
            ENGINE AT ALL (`grep -c "fw\|FW" chain/certdp2_certdp.py` -> 0,
            run), so the one non-monotone clause on the record does not
            arise on this base.  Above m = 60 it is also inert: its bracket
            vanishes for m beyond roughly 1 + 1/s_cap(alpha).

GRADE.  Rows labelled [certified] are rigorous under certdp1_CERTDP.md sec
1.3's (A1)-(A4) AND Proposition SANDWICH, and discharge an (H1) cell only
modulo the [derived] model pieces certdp1 sec 1.4 / certdp2 sec 1.7 name.
No wall-clock or environment datum is written into any results file (rule 5).
"""

import argparse
import hashlib
import math
import os
import sys

import numpy as np
from mpmath import mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import certdp2_certdp as C2          # READ-ONLY, never edited (rule 2)

rdown, rup, f_down, f_up = C2.rdown, C2.rup, C2.f_down, C2.f_up
BIG = C2.BIG
GAMMA_STRUCT = C2.GAMMA_STRUCT
T_HOLE = C2.T_HOLE


def content_hash():
    """rule 15: sha256[:16] over this file plus every project-local module it
    imports.  It imports exactly one: certdp2_certdp.py."""
    h = hashlib.sha256()
    for p in (os.path.abspath(__file__),
              os.path.abspath(C2.__file__)):
        with open(p, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def engine_hash():
    """sha256[:16] of certdp2_certdp.py alone, so a reader can check that the
    frozen module is the committed one."""
    h = hashlib.sha256()
    with open(os.path.abspath(C2.__file__), "rb") as f:
        h.update(f.read())
    return h.hexdigest()[:16]


# ===================================================== the sandwich recursion


def dp_sand(d, m_lo, m_hi, gamma, t, ker, tab, mode="cert", nx=1200, nU=2400,
            sph=None, nseg=4001, lever_a=False, lever_b=False):
    """A TRANSCRIPTION of certdp2_certdp.dp with the three marked changes.

    In mode 'cert', 'zlo' - 'slop_cert' is a rigorous lower bound on inf F
    over C(m) for EVERY integer m in [m_lo, m_hi] (Proposition SANDWICH).
    At m_lo == m_hi every change is the identity and the returned dict is
    bit-identical to certdp2_certdp.dp's (gate S0)."""
    if m_hi < m_lo:
        raise ValueError("m_hi < m_lo")
    gh = gamma / 2.0
    xg = C2.xgrid(gh, nx, lever_a)
    Ug = np.linspace(0.0, math.pi, nU)
    dU = float(Ug[1] - Ug[0])
    cert = (mode == "cert")

    # ---- band infimum coefficients (exact, one-sided) -- NO m -------------
    b = ker.binf_vec(xg, ("x", nx, lever_a))

    # ---- start of the DP -------------------------------------------------
    # msandwich1 CHANGE 1.  (EX) pins G(gamma/2) = m sigma_cap(gamma/2)
    # EXACTLY, so the start index is a function of m; over the interval it
    # ranges over [j0_lo, j0_hi] and the DP takes the MINIMUM of V there.
    if cert:
        sg = tab.sigma_mp(gh)                       # sigma_cap(gamma/2), 30 dig
        Gs_lo = rdown(m_lo * f_down(sg))
        Gs_hi = rup(m_hi * f_up(sg))
        if Gs_hi >= 1.0:
            raise ValueError("degenerate cell: m_hi*sigma_cap(gamma/2) >= 1")
        U0 = rdown(tab.theta_lo(Gs_lo) - gh)
        j0 = max(int(math.floor(U0 / dU)), 0)
        Gs_lo_hi = rdown(m_hi * f_down(sg))
        U0_hi = rdown(tab.theta_lo(Gs_lo_hi) - gh)
        j0_top = max(int(math.floor(U0_hi / dU)), 0)
    else:
        Gs = m_lo * float(sph.cap(gh))
        Gs_hi = m_hi * float(sph.cap(gh))
        if Gs_hi >= 1.0:
            raise ValueError("degenerate cell")
        U0 = float(sph.theta(Gs)) - gh
        j0 = int(np.floor(U0 / dU))
        U0_hi = float(sph.theta(Gs_hi)) - gh
        j0_top = int(np.floor(U0_hi / dU))
        Gs_lo = Gs

    # ---- exact segment [0, gamma/2] --------------------------------------
    # msandwich1 CHANGE 2.  seg is m * (a fixed positive number), so the
    # interval's lower bound is its value at m_lo.
    if cert:
        jend = int(np.searchsorted(tab.th, gh, side="right") - 1)
        idx = np.unique(np.linspace(0, jend, min(jend + 1, nseg)).astype(int))
        nodes = np.append(tab.th[idx], gh)
        cl = np.append(tab.cum_lo[idx], f_down(sg))
        ch = np.append(tab.cum_hi[idx], f_up(sg))
        binf_seg = ker.binf_vec(nodes, ("seg", nseg))
        dg = np.maximum(rdown(cl[1:] - ch[:-1]), 0.0)
        seg = rdown(m_lo * rdown(float(np.sum(rdown(binf_seg * dg)))
                                 * (1.0 - 1e-11)))
        binf_sup = np.array([ker.band_sup(nodes[k], nodes[k + 1])
                             for k in range(len(nodes) - 1)])
        segU = rup(m_lo * float(np.sum(rup(binf_sup * rup(ch[1:] - cl[:-1])))))
        seg_width = segU - seg
        # rule 13: what CHANGE 2 costs -- the same integral at m_hi.
        seg_top = rdown(m_hi * rdown(float(np.sum(rdown(binf_seg * dg)))
                                     * (1.0 - 1e-11)))
    else:
        from scipy import integrate
        xx = np.linspace(0, gh, nseg)
        base = integrate.trapezoid(
            ker.phi_float(xx) * np.sin(xx) ** (d - 2), xx) / sph.total
        seg = m_lo * base
        seg_top = m_hi * base
        seg_width = 0.0

    # ---- ceilings and the DONE set ---------------------------------------
    # msandwich1 CHANGE 3.  (UB) is a ceiling that RELAXES as m grows and the
    # DONE set GROWS with m, so both are evaluated at m_hi; every arity of
    # the interval is then admitted.  Lever b reads its per-band gaps off
    # `cfull` below, so the band-local slop is evaluated at m_hi too, which
    # is the direction that can only INFLATE it.
    theta0 = None
    cfull = None
    if t is not None:
        theta0 = f_down(mp.acos(mp.mpf(str(t)))) if cert else math.acos(t)
    PI_HI = rup(math.pi)
    ceil_idx = np.empty(len(xg), dtype=int)
    done_ok = np.zeros(len(xg), dtype=bool)
    if cert:
        ms_hi = np.minimum(rup(m_hi * tab.sigma_hi(xg)), 1.0)
        thi = tab.theta_hi(ms_hi)
        c = np.where(ms_hi < 1.0, rup(thi - xg), np.inf)
        if theta0 is not None:
            c = np.where(xg < theta0, np.minimum(c, rup(PI_HI - theta0)), c)
        c = np.maximum(np.minimum(c, rup(PI_HI - xg)), 0.0)
        ceil_idx = np.minimum(
            np.ceil(rup(np.minimum(c, math.pi) / dU)).astype(int), nU - 1)
        done_ok = (ms_hi >= 1.0)
        if theta0 is not None:
            done_ok &= (xg >= theta0)
        cfull = c
    else:
        msf = np.minimum(m_hi * sph.cap(xg), 1.0)
        c = np.where(msf < 1.0, sph.theta(msf) - xg, np.inf)
        if theta0 is not None:
            c = np.where(xg < theta0, np.minimum(c, math.pi - theta0), c)
        c = np.maximum(np.minimum(c, math.pi - xg), 0.0)
        ceil_idx = np.minimum(
            np.ceil(np.minimum(c, math.pi) / dU).astype(int), nU - 1)
        done_ok = (msf >= 1.0)
        if theta0 is not None:
            done_ok &= (xg >= theta0)

    # ---- the backward recursion (verbatim; the shift matrix does not
    #      depend on m, which is certdp2's own comment at L613-620) --------
    SC = C2._shift_matrix(tab if cert else sph, cert, xg, Ug,
                          (d, float(gh), nx, nU, bool(lever_a), cert))
    sc = SC[-1]
    V = np.full(nU, BIG) if lever_a else np.zeros(nU)
    for i in range(len(xg) - 2, -1, -1):
        sc_next = sc
        sc = SC[i]
        if cert:
            W = rdown(V + rdown(b[i] * sc_next))
        else:
            W = V + b[i] * sc_next
        hi, lo = ceil_idx[i + 1], 0
        if hi + 1 < nU:
            W[hi + 1:] = BIG
        W = np.minimum.accumulate(W[::-1])[::-1]
        if cert:
            V = rdown(W - rup(b[i] * sc))
        else:
            V = W - b[i] * sc
        if done_ok[i + 1]:
            dcost = rdown(b[i] * rdown(1.0 - sc)) if cert else b[i] * (1.0 - sc)
            V = np.minimum(V, dcost)
        if ceil_idx[i] + 1 < nU:
            V[ceil_idx[i] + 1:] = BIG
        V = np.minimum(V, BIG)

    ja, jb = min(j0, nU - 1), min(j0_top, nU - 1)
    vstart = V[ja] if ja == jb else float(np.min(V[ja:jb + 1]))
    z = rdown(seg + vstart) if cert else seg + vstart
    # rule 13, the start half: what CHANGE 1 costs at this cell.
    start_cost = float(V[ja] - vstart)

    # ---- the slop, three ways (m enters ONLY through cfull, lever b) -----
    TV = rup(float(np.sum(np.abs(np.diff(b)))) * (1.0 + 1e-11))
    slop_glob = float("nan")
    gsup = float("nan")
    if cert:
        max_gap = rup(dU * tab.sup_sigma_prime)
        gap_eff = rup(max_gap + tab.eps_cap)
        slop_cert = rup(gap_eff * rup(TV + b[0]))
        slop_glob = slop_cert
        if lever_b:
            thi = np.minimum(rup(cfull + xg), math.pi)
            g = np.array([rup(tab.eps_cap
                              + rup(dU * C2._supsig_local(tab, d, xg[i],
                                                          thi[i])))
                          for i in range(len(xg))])
            gsup = float(np.max(g))
            db = np.abs(np.diff(b))
            slop_loc = rup(rup(b[0] * g[0])
                           + rup(float(np.sum(rup(db * g[1:len(b)])))
                                 * (1.0 + 1e-11)))
            slop_cert = min(slop_cert, slop_loc)
    else:
        max_gap = 0.849 * dU if d == 6 else float(
            np.max(np.sin(np.linspace(0, math.pi, 512)) ** (d - 2))
            / sph.total * dU)
        slop_cert = float("nan")
    mg_ref = 0.849 * dU if d == 6 else float(
        np.max(np.sin(np.linspace(0, math.pi, 512)) ** (d - 2))
        / tab.total_lo * dU)
    slop_prover = TV * mg_ref + 8.0 * mg_ref
    slop_lencert = TV * mg_ref + f_up(ker.sup) * mg_ref

    return dict(z=float(z), seg=float(seg), seg_width=float(seg_width),
                slop_cert=float(slop_cert), slop_prover=float(slop_prover),
                slop_lencert=float(slop_lencert), TV=float(TV),
                b0=float(b[0]), blast=float(b[-1]), sup=float(ker.sup),
                slop_glob=float(slop_glob), gsup=float(gsup),
                lever_a=bool(lever_a), lever_b=bool(lever_b),
                max_gap=float(max_gap), j0=int(j0), U0=float(U0),
                Gstart=float(Gs_hi), nx=len(xg), nU=nU, dU=dU,
                eps_cap=float(tab.eps_cap if cert else 0.0),
                j0_top=int(j0_top), seg_top=float(seg_top),
                start_cost=float(start_cost))


def row_sand(d, m_lo, m_hi, L, capped, gamma=None, t=None, mode="cert",
             obtuse="committed", ker=None, **kw):
    gamma = GAMMA_STRUCT if gamma is None else gamma
    t = T_HOLE(L) if t is None else t
    ker = C2.Kernel(d, L, capped, obtuse) if ker is None else ker
    r = dp_sand(d, m_lo, m_hi, gamma, t, ker, C2.tabof(d), mode=mode,
                sph=(C2.sphof(d) if mode == "plain" else None), **kw)
    r.update(d=d, m_lo=m_lo, m_hi=m_hi, L=L, capped=capped, gamma=gamma,
             t=t, obtuse=obtuse)
    return r


# ============================================================ the intervals


def intervals(lo, hi, ratio):
    """Consecutive integer intervals [a, b] whose union is EXACTLY the
    integers of [lo, hi], with b/a about `ratio`."""
    out = []
    a = int(lo)
    while a <= hi:
        b = max(a, int(math.floor(a * ratio)))
        b = min(b, int(hi))
        out.append((a, b))
        a = b + 1
    return out


# ================================================================== reports


def say(f, s=""):
    print(s)
    if f is not None:
        f.write(s + "\n")
        f.flush()


def header(f, what):
    say(f, "### msandwich1_dp  DRIVER+ENGINE CONTENT-HASH "
           f"{content_hash()}  (sha256[:16] over msandwich1_dp.py + "
           "certdp2_certdp.py, its only project-local import)")
    say(f, f"### FROZEN MODULE certdp2_certdp.py ENGINE-HASH {engine_hash()} "
           "-- IMPORTED READ-ONLY, neither edited nor copied (rule 2).")
    say(f, "### THE OBJECT: an ARITY-INTERVAL relaxation of the certified DP "
           "class.  One row bounds inf F at EVERY INTEGER arity of "
           "[m_lo, m_hi] (Proposition SANDWICH, msandwich1_MSANDWICH.md "
           "sec 2), not only at the two endpoints.")
    say(f, "###")
    say(f, "### TESTED INEQUALITY, IN WORDS, EVERY ROW: the sandwich DP's "
           "certified lower bound Z*_lo MINUS THE CERTIFIED SLOP, both taken "
           "over the RELAXED class C[m_lo, m_hi], is GREATER THAN OR EQUAL "
           "TO T(d).  A row that does NOT clear is NOT a claim that any cell "
           "is inhabited or that the obligation fails -- it is the ABSENCE "
           "OF A CERTIFICATE over that interval.")
    say(f, "###")
    say(f, f"### {what}")
    say(f, "=" * 78)


def clears(val, T):
    return val >= T


def orient(f, T):
    """rule 19's orientation gate: the verdict routine is fed a deliberately
    FALSE bound in BOTH directions and the run ABORTS unless the violation is
    detected with the sign the verdict uses."""
    say(f, "  ORIENTATION GATE (rule 19).  In words: a planted bound of -1e9 "
           "must be")
    say(f, "  reported as 'DOES NOT CLEAR' and a planted bound of +1e9 as "
           "'CLEARS'.")
    ok = True
    for planted, want in ((-1e9, False), (+1e9, True)):
        got = clears(planted, T)
        ok &= (got == want)
        say(f, f"    planted Z*-slop = {planted:+.0e} vs T = {float(T):.6f} "
               f"-> {'CLEARS' if got else 'DOES NOT CLEAR'} "
               f"(required {'CLEARS' if want else 'DOES NOT CLEAR'}) "
               f"{'ok' if got == want else 'FAIL'}")
    if not ok:
        say(f, "  ORIENTATION GATE FAILED -- ABORT")
        sys.exit(2)
