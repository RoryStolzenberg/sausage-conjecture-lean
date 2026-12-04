#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""nx3read_probe.py -- the L_min class-inclusion argument, probed at the two
d = 6 entry points lane lminread did not run.  LANE NX3READ (bounded reader),
coordinator coordH.  Registry shard
chain/registry.d/lmin-class-inclusion-read--nx3read.md, committed 8353fa96
before this file.  Report: chain/nx3read_READ.md.

NOT AN ENGINE.  It imports chain/mcfloor1e_dp_v2.py (frozen) READ-ONLY and
chain/lminread_probe.py READ-ONLY for its L-free stand-in LemmaK2, and builds
no bound of its own.

THE CLAIM UNDER TEST.  A certified row at L_min = 2.00 bounds every sliver
cell whose near claimants have minimum norm L in [2, 2 sqrt2] because every
such cell is in the class the 2.00 row certifies.  The engine side of that
argument needs the row's certified number to depend on L ONLY through (i) the
kernel's band values, which must be Lemma LEN's right-hand side at L_min = 2,
and (ii) the hole t(2).  It fails if L reaches the number by another route.

THE TWO ENTRY POINTS.
  NX3   -- soakstock20_nx3drive.py's cellval(): E.row(6, 9, 2.00, cap,
           gamma = GAMMA_STRUCT, t = T_HOLE(2.00), mode 'cert', obtuse
           'true', nx, nU, lever_a OFF, lever_b, fw ON, fw_nsub 64).  The
           closure rows are at nU = 38400: nx = 4800 lever b ON (1.000004),
           nx = 9600 lever b ON (1.000262), nx = 9600 lever b OFF (1.000134)
           (soakstock20_nx3_d6_nU38400.txt L124, L125, L120).
  FRONT -- mcfloor1e_drive.py's _p1(): the frontier rows go through
           rung_row with RungKernel(d, L, cap, 'true', R = 1).at([1e6], [1])
           and rung_bound(..., rung_budget(d, 0, L, 1)) -- NOT through row().
           RungKernel carries L by routes Kernel does not: a SECOND branch
           kernel, the rung ladder rung_angles(L0, R) (atan(L0/2)) and the
           budget S_r.  The m >= 10 rows at d = 6, gamma = 41.4096 deg,
           L_min = 2.00 are the object.

PARTS (one per process):
  small  -- plants at a cheap grid, then FRONT at every m in [10, 15].
  nx4800 -- NX3's nx = 4800 closure row, engine against stand-in, plus the
            L = 2.30 plant AT THE CLOSURE GRID (rule 23: re-measured there).
  nx9600 -- NX3's two nx = 9600 closure rows, engine against stand-in.
  abl    -- rule 10 and the gamma float, engine only, nx = 9600, nU = 38400,
            lever b ON: (a) hole WITHHELD at the dp level; (b) gamma =
            41.4096 deg (3.86e-07 rad BELOW arccos(3/4)) in place of the
            float acos(0.75) (5.33e-17 rad ABOVE).

No wall-clock or environment datum is written into any results file (rule 5).
"""

import argparse
import hashlib
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import mcfloor1e_dp_v2 as E          # READ-ONLY, frozen (rule 2)  # noqa: E402
import lminread_probe as LP          # READ-ONLY: LemmaK2           # noqa: E402

FILES = ("nx3read_probe.py", "mcfloor1e_dp_v2.py", "lminread_probe.py",
         "certdp2_certdp.py", "msandwich1_dp.py")
D = 6
L2 = 2.00
T2 = E.T_HOLE(L2)
GAM_NX3 = E.GAMMA_STRUCT                      # soakstock20_nx3drive L191
GAM_D6 = math.radians(41.4096)                # mcfloor1e_drive _p1: radians(gd)
NSUB = 64
MU0 = 1e6                                     # mcfloor1e_drive L99
# FALSE holes (a hole hypothesis stronger than any real cell obeys): the dp's
# hole clause is a ceiling min(c, pi - acos(t)) on x < acos(t); -0.5 puts it
# at 60 deg, -0.9 at 25.8 deg, -0.97 at 14.1 deg.  The plant FIRES if the
# strongest one moves the row (a move to the infeasible value BIG counts).
T_PLANTS = (-0.5, -0.9, -0.97)
T_PLANT = T_PLANTS[-1]
T6 = float(E.T_of(D))                         # both drivers' normaliser

# soakstock20_nx3_d6_nU38400.txt L120/L124/L125 (cap none; the cap-sqrt2
# lines L130/L134/L135 print the same values) -- the rule-7 rulers
NX3_ROWS = {(4800, 1): 1.000004, (9600, 1): 1.000262, (9600, 0): 1.000134}
# mcfloor1e_gfront_d6.txt L42-L50, column 41.41, the value after '->'
# (FW ON), L_min = 2.00, UNCAPPED, hole t(2)
FRONT_VALS = {10: 1.0040, 11: 1.0159, 12: 1.0264, 13: 1.0369, 14: 1.0474,
              15: 1.0564}


def content_hash():
    h = hashlib.sha256()
    for fn in FILES:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def file_hash(fn):
    with open(os.path.join(HERE, fn), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


class Out:
    def __init__(self, path):
        self.f = open(path, "w")

    def __call__(self, s=""):
        print(s, flush=True)
        self.f.write(s + "\n")
        self.f.flush()

    def close(self):
        self.f.close()


def header(out, part, extra):
    out(f"### nx3read_probe  CONTENT-HASH {content_hash()}  (sha256[:16] over "
        + " + ".join(FILES) + "; this file plus every project-local module "
        "it loads, lminread_probe's own imports included)")
    out(f"### mcfloor1e_dp_v2.py ENGINE-HASH {E.content_hash()} (the one "
        f"soakstock20_nx3_d6_nU38400.txt and mcfloor1e_gfront_d6.txt name: "
        f"b0175870a6a79ade); lminread_probe.py alone "
        f"{file_hash('lminread_probe.py')}.  Both imported READ-ONLY.")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle "
        "class: generated.  NOT an engine; certifies nothing new.")
    out(f"### PART {part}.  {extra}")
    out("=" * 78)


def ratio(r):
    return (r["z"] - r["slop_cert"]) / T6


def orientation_gate(out):
    """rule 19: the verdict routine must report a planted false bound with
    the sign the verdict uses, or the part aborts."""
    def clears(v):
        return v >= 1.0
    ok = (not clears(-1e9)) and clears(1e9)
    out("ORIENTATION GATE: tested inequality in words -- (Z*-slop)/T(6) is "
        "GREATER THAN OR EQUAL TO 1.  planted -1e9 -> "
        f"{'CLEARS' if clears(-1e9) else 'DOES NOT CLEAR'} (required DOES NOT "
        f"CLEAR); planted +1e9 -> {'CLEARS' if clears(1e9) else 'DOES NOT CLEAR'}"
        f" (required CLEARS) -> {'FIRES' if ok else 'DEAD'}")
    if not ok:
        raise SystemExit("ABORT: orientation gate dead")
    return clears


def ident(ra, rb):
    return all(ra[k] == rb[k] for k in ("z", "slop_cert", "seg"))


def cmp_line(out, name, r_eng, r_rep, stand):
    ok = ident(r_eng, r_rep)
    out(f"  {name}")
    out(f"    engine Kernel(L=2.00):  (Z*-slop)/T = {ratio(r_eng):.9f}   "
        f"z = {r_eng['z']!r}  slop = {r_eng['slop_cert']!r}")
    out(f"    L-free LemmaK2:         (Z*-slop)/T = {ratio(r_rep):.9f}   "
        f"z = {r_rep['z']!r}  slop = {r_rep['slop_cert']!r}")
    out(f"    BIT-IDENTICAL on (z, slop_cert, seg): {ok};  |diff| = "
        f"{abs(ratio(r_eng) - ratio(r_rep)):.3e} T")
    out(f"    kernel attributes the dp READ: {sorted(stand.used)};  unknown "
        f"attributes REQUESTED: {sorted(stand.missing) or 'none'}")
    return ok and not stand.missing


def bvec_check(out, nx, lever_a=False):
    """object identity of the band values the recursion reads: engine
    Kernel(6, 2.0) UNCAPPED and CAPPED against the L-free stand-in, on the
    exact x-grid dp builds at this nx."""
    xg = E.xgrid(GAM_NX3 / 2.0, nx, lever_a)
    tag = ("x", nx, lever_a)
    bs = LP.LemmaK2(D, 1).binf_vec(xg, tag)
    res = []
    for cap in (False, True):
        be = np.asarray(E.Kernel(D, L2, cap, "true").binf_vec(xg, tag))
        nd = int(np.sum(be != bs))
        res.append(nd)
        out(f"    band-infimum vector on dp's x-grid (nx = {nx}): engine "
            f"Kernel(6, 2.00, far cap {'sqrt2' if cap else 'none'}) vs "
            f"LemmaK2: {nd} of {len(be)} bands differ")
    for cap in (False, True):
        k = E.Kernel(D, L2, cap, "true")
        out(f"    sup: engine far cap {'sqrt2' if cap else 'none '} "
            f"{float(k.sup)!r}  vs LemmaK2 {LP.LemmaK2(D, 1).sup!r}")
    return all(n == 0 for n in res)


def nx3_engine(nx, nU, lb, cap=False, gamma=GAM_NX3, hole=True, t=None):
    """soakstock20_nx3drive.cellval, verbatim in its arguments (hole=True).
    hole=False runs at the dp level with t as given: t = None WITHHOLDS (HL)
    (row() would read None as t(L_min)); any other t is a PLANTED hole."""
    if hole:
        return E.row(D, 9, L2, bool(cap), gamma=gamma, t=T2, mode="cert",
                     obtuse="true", nx=nx, nU=nU, lever_a=False,
                     lever_b=bool(lb), fw=True, fw_nsub=NSUB)
    return E.dp(D, 9, gamma, t, E.Kernel(D, L2, bool(cap), "true"),
                E.tabof(D), mode="cert", nx=nx, nU=nU, lever_a=False,
                lever_b=bool(lb), fw=True, fw_nsub=NSUB)


def nx3_stand(stand, nx, nU, lb):
    return E.dp(D, 9, GAM_NX3, T2, stand, E.tabof(D), mode="cert", nx=nx,
                nU=nU, lever_a=False, lever_b=bool(lb), fw=True, fw_nsub=NSUB)


# ============================================================ FRONT pieces


def rung_standin(KL, K2, drop=()):
    """RungKernel rebuilt WITHOUT any attribute that carries L: no L0, no
    rung angles `a`, no `capped`.  KL and K2 are L-free stand-ins; c = [1.0]
    is sec^d(a_0) with a_0 = 0, the value RungKernel computes at R = 1 for
    EVERY L0; mu = [MU0], alpha = [1.0], xgap = 45 deg as in the engine.  Any
    engine method that reaches for an attribute not set here raises."""
    v = E.RungKernel.__new__(E.RungKernel)
    attrs = dict(d=D, R=1, KL=KL, K2=K2, c=[1.0], mu=[MU0], alpha=[1.0],
                 xgap=math.pi / 4.0)
    for k in drop:
        attrs.pop(k)
    v.__dict__.update(attrs)
    return v


class LemmaK2K(LP.LemmaK2):
    """LemmaK2 plus the one method RungKernel's binf_vec needs from a branch
    kernel -- key(), for _binf_memo -- returning an L-FREE key unique to this
    instance, so the memo cannot serve an engine kernel's vector to it."""
    _DEFINED = LP.LemmaK2._DEFINED + ("key",)

    def __getattribute__(self, name):
        if name == "key":
            object.__getattribute__(self, "used").add("key")
        return LP.LemmaK2.__getattribute__(self, name)

    def key(self):
        return ("nx3read-LemmaK2", object.__getattribute__(self, "_d"),
                id(self))


def front_engine(m, cap, hole=True, fw=True, t_plant=None):
    """mcfloor1e_drive._p1, verbatim (t_plant=None)."""
    g = GAM_D6
    t = (E.T_HOLE(L2) if hole else None)
    if t_plant is not None:
        t = t_plant
    ker = E.RungKernel(D, L2, cap, "true", R=1).at([MU0], [1.0])
    r = E.rung_row(D, m, L2, cap, ker, gamma=g, t=t, nx=1200, nU=2400,
                   mode="cert", fw=fw, fw_nsub=NSUB)
    v = E.rung_bound(r, ker, E.rung_budget(D, 0, L2, 1))
    return r, v / T6


def front_stand(m, rk, hole=True):
    t = (T2 if hole else None)
    r = E.rung_row(D, m, L2, None, rk, gamma=GAM_D6, t=t, nx=1200, nU=2400,
                   mode="cert", fw=True, fw_nsub=NSUB)
    v = E.rung_bound(r, rk, [0.0])
    return r, v / T6


def front_row(m, cap):
    """gate P1R's twin: the one-species entry point row()."""
    r = E.row(D, m, L2, cap, gamma=GAM_D6, t=T2, mode="cert", obtuse="true",
              fw=True, fw_nsub=NSUB)
    return r, ratio(r)


# ================================================================== parts


def part_small(out):
    header(out, "small", "Plants at a cheap grid; then mcfloor1e's d = 6 "
           "frontier rows m in [10, 15] through their OWN entry point.")
    clears = orientation_gate(out)
    out("HELD (rule 19): d = 6, L_min = 2.00, obtuse c = 1, FW ON, nsub = 64, "
        "mode cert, lever a OFF.  Plants: m = 9, gamma = acos(0.75) float, "
        "nx = 1200, nU = 2400, lever b ON, hole t(2).  FRONT: gamma = "
        "radians(41.4096), nx = 1200, nU = 2400, levers OFF, hole t(2) "
        "unless stated, R = 1, mu = 1e6, alpha = 1, k = 0.")
    out("")
    ok = True
    out("PLANTS on the NX3 call shape (the replay must be able to fail):")
    r_eng = nx3_engine(1200, 2400, 1)
    st = LP.LemmaK2(D, 1)
    r_rep = nx3_stand(st, 1200, 2400, 1)
    ok &= cmp_line(out, "baseline (6, 9), nx = 1200, nU = 2400, b on", r_eng,
                   r_rep, st)
    stp = LP.LemmaK2(D, 1, planted_L=2.30)
    r_pl = nx3_stand(stp, 1200, 2400, 1)
    mv = ratio(r_pl) - ratio(r_eng)
    out(f"  P1 (stand-in carrying the L = 2.30 wall): moved (Z*-slop)/T by "
        f"{mv:+.6f} T -> {'FIRES' if mv != 0 else 'DID NOT MOVE -- ABORT'}")
    if mv == 0:
        raise SystemExit("ABORT: P1 did not move")
    st2 = LP.LemmaK2(D, 1, drop=("binf_vec",))
    try:
        nx3_stand(st2, 1200, 2400, 1)
        raise SystemExit("ABORT: P2 dp completed without binf_vec")
    except AttributeError as e:
        out(f"  P2 (binf_vec withheld): REFUSED ({e}) -> FIRES")
    out("")

    out("FRONT (mcfloor1e_drive._p1's call: rung_row + RungKernel(R=1, "
        "mu=1e6) + rung_bound), d = 6, gamma = 41.4096 deg, L_min = 2.00")
    out("  columns: [F] frontier's own call (engine RungKernel); [S] the same "
        "call with the rung kernel rebuilt L-FREE (no L0, no rung angles, "
        "KL = K2 = LemmaK2); [R] the one-species row() twin; ruler = "
        "mcfloor1e_gfront_d6.txt 41.41 column, FW ON, 4 decimals")
    # FRONT plants first
    rk_p = rung_standin(LemmaK2K(D, 1, planted_L=2.30), LemmaK2K(D, 1))
    _, vpl = front_stand(10, rk_p)
    rF, vF = front_engine(10, False)
    out(f"  FP1 (rung stand-in whose KL carries the L = 2.30 wall), m = 10: "
        f"moved {vpl - vF:+.6f} T -> "
        f"{'FIRES' if vpl != vF else 'DID NOT MOVE -- ABORT'}")
    if vpl == vF:
        raise SystemExit("ABORT: FP1 did not move")
    rk_d = rung_standin(LemmaK2K(D, 1), LemmaK2K(D, 1), drop=("c",))
    try:
        front_stand(10, rk_d)
        raise SystemExit("ABORT: FP2 completed without c")
    except AttributeError as e:
        out(f"  FP2 (rung stand-in missing its ladder constant c): REFUSED "
            f"({e}) -> FIRES")
    out(f"  budget: rung_budget(6, 0, 2.00, 1) = "
        f"{E.rung_budget(D, 0, L2, 1)} (k = 0; the stand-in passes [0.0])")
    out("")
    for m in range(10, 16):
        for cap in (False, True):
            rF, vF = front_engine(m, cap)
            KL, K2 = LemmaK2K(D, 1), LemmaK2K(D, 1)
            rk = rung_standin(KL, K2)
            rS, vS = front_stand(m, rk)
            rR, vR = front_row(m, cap)
            st = LP.LemmaK2(D, 1)
            rD = E.dp(D, m, GAM_D6, T2, st, E.tabof(D), mode="cert", nx=1200,
                      nU=2400, fw=True, fw_nsub=NSUB)
            vD = ratio(rD)
            idFS = (vF == vS) and ident(rF, rS)
            idRD = ident(rR, rD)
            used = sorted(KL.used | K2.used)
            miss = sorted(KL.missing | K2.missing | st.missing)
            rul = (FRONT_VALS[m] if not cap else None)
            rtxt = ("" if rul is None else
                    f"  ruler {rul:.4f} -> "
                    f"{'REPRODUCED' if round(vF, 4) == rul else 'DIFFERS'}")
            out(f"  m = {m:2d} far cap {'sqrt2' if cap else 'none '}  "
                f"[F] {vF:.12f}  [S] {vS:.12f}  [R] {vR:.12f}  "
                f"[F]==[S] bit-identical: {idFS}  [R]==[dp LemmaK2] "
                f"bit-identical: {idRD}  [R]-[F] = {vR - vF:.3e} T  "
                f"{'CLEARS' if clears(vF) else 'DOES NOT CLEAR'}{rtxt}")
            out(f"         branch-kernel attributes read: {used}; unknown "
                f"requested: {miss or 'none'}")
            ok &= idFS and idRD and not miss and clears(vF)
            if rul is not None:
                ok &= round(vF, 4) == rul
    out("")
    out("TP (rule 19/23: is t CONSUMED at these entry points?  FALSE, "
        f"over-strong holes t in {list(T_PLANTS)} (theta0 = acos(t) = 120, "
        "154 and 166 deg) in place of t(2); the strongest must MOVE the row, or the "
        "hole ablation below is a tautology):")
    v9 = ratio(nx3_engine(1200, 2400, 1))
    _, v10 = front_engine(10, False)
    fired = True
    for tp in T_PLANTS:
        v9p = ratio(nx3_engine(1200, 2400, 1, hole=False, t=tp))
        _, v10p = front_engine(10, False, t_plant=tp)
        out(f"  t = {tp:+.2f}:  NX3 call (6, 9), nx = 1200, nU = 2400, b on: "
            f"{v9:.9f} -> {v9p:.9f}, moved {v9p - v9:+.6e} T;   FRONT call "
            f"(6, 10): {v10:.9f} -> {v10p:.9f}, moved {v10p - v10:+.6e} T")
        if tp == T_PLANT:
            fired = (v9p != v9) and (v10p != v10)
    out(f"  TP at t = {T_PLANT}: {'FIRES at both entry points' if fired else 'DID NOT MOVE -- ABORT'}")
    if not fired:
        raise SystemExit("ABORT: TP did not move; t is not consumed")
    out("")
    out("FRONT, hole WITHHELD (t = None at the dp level, which is how _p1's "
        "'hole 0' already runs), uncapped, engine rung call:")
    for m in range(10, 16):
        _, vh = front_engine(m, False, hole=True)
        _, v0 = front_engine(m, False, hole=False)
        out(f"  m = {m:2d}  hole t(2) {vh:.9f}   hole withheld {v0:.9f}   "
            f"cost of withholding {vh - v0:.3e} T   "
            f"{'CLEARS' if clears(v0) else 'FAILS'} without (HL)")
    out("")
    out(f"PART small VERDICT: {'ALL IDENTICAL, ALL RULERS REPRODUCED, ALL CLEAR' if ok else 'NOT ALL -- see rows'}")
    out("DONE -- nx3read_probe part small terminal marker.")


def part_big(out, nx, rows, plant):
    header(out, f"nx{nx}", f"NX3's closure rows at nx = {nx}, nU = 38400, "
           "engine Kernel against the L-free stand-in.")
    clears = orientation_gate(out)
    out(f"HELD (rule 19): d = 6, m = 9, L_min = 2.00, gamma = acos(0.75) float "
        f"(GAMMA_STRUCT), hole t(2) = {T2!r} passed explicitly, obtuse c = 1, "
        f"FW ON, nsub = 64, mode cert, lever a OFF, nU = 38400, nx = {nx}.  "
        "VARIED: lever b as listed.  Far cap: the engine dp runs at cap none; "
        "cap sqrt2 is covered by the band-vector identity below and by the "
        "committed shard's cap-sqrt2 lines.")
    out("")
    ok = bvec_check(out, nx)
    out("")
    for lb in rows:
        r_eng = nx3_engine(nx, 38400, lb)
        st = LP.LemmaK2(D, 1)
        r_rep = nx3_stand(st, nx, 38400, lb)
        ok &= cmp_line(out, f"(6, 9) nx = {nx}, nU = 38400, lever b "
                       f"{'on' if lb else 'off'}", r_eng, r_rep, st)
        want = NX3_ROWS[(nx, lb)]
        v = ratio(r_eng)
        rep = round(v, 6) == want
        out(f"    RULER (rule 7): soakstock20_nx3_d6_nU38400.txt value "
            f"{want:.6f}; here {v:.6f} -> "
            f"{'REPRODUCED' if rep else 'DIFFERS'};  "
            f"{'CLEARS' if clears(v) else 'DOES NOT CLEAR'} by "
            f"{v - 1.0:+.6e} T")
        ok &= rep
        if plant and lb == 1:
            stp = LP.LemmaK2(D, 1, planted_L=2.30)
            r_pl = nx3_stand(stp, nx, 38400, lb)
            mv = ratio(r_pl) - v
            out(f"    P1 AT THE CLOSURE GRID (rule 23): stand-in carrying the "
                f"L = 2.30 wall moved (Z*-slop)/T by {mv:+.6f} T -> "
                f"{'FIRES' if mv != 0 else 'DID NOT MOVE'}")
            ok &= (mv != 0)
    out("")
    out(f"PART nx{nx} VERDICT: {'ALL BIT-IDENTICAL, RULERS REPRODUCED' if ok else 'NOT ALL -- see rows'}")
    out(f"DONE -- nx3read_probe part nx{nx} terminal marker.")


def part_abl(out):
    header(out, "abl", "Rule 10 (hole withheld) and the gamma float, NX3's "
           "strongest row, engine only.")
    clears = orientation_gate(out)
    out("HELD (rule 19): d = 6, m = 9, L_min = 2.00, obtuse c = 1, FW ON, "
        "nsub = 64, mode cert, lever a OFF, lever b ON, far cap none, "
        "nx = 9600, nU = 38400.")
    out("")
    want = NX3_ROWS[(9600, 1)]
    base = ratio(nx3_engine(9600, 38400, 1))
    out(f"  BASE, this process: hole t(2), gamma = acos(0.75): {base:.12f}  "
        f"(ruler: soakstock20_nx3_d6_nU38400.txt L125 {want:.6f} -> "
        f"{'REPRODUCED' if round(base, 6) == want else 'DIFFERS'})")
    vp = ratio(nx3_engine(9600, 38400, 1, hole=False, t=T_PLANT))
    out(f"  TP AT THE CLOSURE GRID: a FALSE hole t = {T_PLANT} in place of "
        f"t(2) moved the row by {vp - base:+.6e} T -> "
        f"{'FIRES (t is consumed here)' if vp != base else 'DID NOT MOVE -- the hole ablation below is NON-DISCRIMINATING'}")
    v = ratio(nx3_engine(9600, 38400, 1, hole=False, t=None))
    out(f"  (a) HOLE WITHHELD (t = None at the dp level), gamma = acos(0.75): "
        f"{v:.12f}   cost of withholding {base - v:+.3e} T   "
        f"{'CLEARS' if clears(v) else 'FAILS'} without (HL), by {v - 1:+.6e} T")
    v = ratio(nx3_engine(9600, 38400, 1, gamma=GAM_D6))
    out(f"  (b) gamma = radians(41.4096) = {GAM_D6!r} (3.86e-07 rad below "
        f"arccos(3/4)), hole t(2): {v:.12f}   moved {v - base:+.3e} T against "
        f"the float-gamma row   {'CLEARS' if clears(v) else 'FAILS'} by "
        f"{v - 1:+.6e} T")
    out("DONE -- nx3read_probe part abl terminal marker.")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("part", choices=["small", "nx4800", "nx9600", "abl"])
    a = p.parse_args()
    out = Out(os.path.join(HERE, f"nx3read_{a.part}.txt"))
    if a.part == "small":
        part_small(out)
    elif a.part == "nx4800":
        part_big(out, 4800, [1], plant=True)
    elif a.part == "nx9600":
        part_big(out, 9600, [1, 0], plant=False)
    else:
        part_abl(out)
    out.close()


if __name__ == "__main__":
    main()
