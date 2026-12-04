#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""lminread_probe.py -- the L_min class-inclusion argument, probed at the
engines' own entry points.  LANE LMINREAD (hostile read), coordinator coordH.
Registry shard chain/registry.d/lmin-class-inclusion-read--lminread.md,
committed 14f948f2 before this file.  Report: chain/lminread_READ.md.

NOT AN ENGINE.  It imports chain/certdp2_certdp.py, chain/msandwich1_dp.py and
chain/mcfloor1e_dp_v2.py READ-ONLY (rule 2) and builds no bound of its own.

THE CLAIM UNDER TEST.  One certified row at L_min = 2.00 bounds every sliver
cell whose near claimants have minimum norm L in [2, 2 sqrt2], because every
such cell is a member of the class the 2.00 row certifies.  The argument
needs the 2.00 row's certified number to depend on L ONLY through (i) the
kernel, which must be Lemma LEN's right-hand side at L_min = 2, and (ii) the
hole t(2).  It fails if L reaches the number by any other route.

PARTS (each writes its own results file; run one part per process):

  replay  -- every closure-path entry point, run twice at L_min = 2.00: once
             with the engine's own Kernel object, once with LemmaK2, an
             L-FREE stand-in written here (Lemma LEN's right-hand side at
             L_min = 2, min(sec x, csc x), with NO attribute naming L; every
             attribute access is logged and any unknown attribute RAISES).
             Equal outputs mean the certified number is a function of the
             lemma's band values, t and L-free settings, and nothing else.
             Two plants: a stand-in carrying the L = 2.30 kernel must MOVE the
             value; a stand-in missing binf_vec must be REFUSED.
  d6      -- rule 10: subcert1's d = 6 corner rows (6,7), (6,8) with the hole
             withheld (t = None at the dp level) and with the far cap flipped.
  sand    -- rule 10: msandwich1's (60, M(d)] ladder at L_min = 2.00 with the
             hole withheld, at the closure's own nU, one d per process.
  low     -- rule 10: the [d+1, 60] block (band R's certdp2 row and band FW's
             mcfloor1e row, best of the two per arity) with the hole withheld.

No wall-clock or environment datum is written into any results file (rule 5);
runtimes go to chain/lminread_logs/.
"""

import argparse
import hashlib
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import certdp2_certdp as C2          # READ-ONLY, frozen (rule 2)  # noqa: E402
import msandwich1_dp as MS           # READ-ONLY                   # noqa: E402
import mcfloor1e_dp_v2 as E          # READ-ONLY, frozen (rule 2)  # noqa: E402
import mpmath as mpm                 # noqa: E402

FILES = ("lminread_probe.py", "certdp2_certdp.py", "msandwich1_dp.py",
         "mcfloor1e_dp_v2.py")
NX = 1200
NSUB = 64
GAM = C2.GAMMA_STRUCT                      # arccos(3/4), float
GAM_FW = math.radians(math.degrees(E.GAMMA_STRUCT))   # soakstock14's route
GAM_D6 = 41.4096 * math.pi / 180.0         # subcert1_consumer's float
T2 = C2.T_HOLE(2.0)
# the L_min = 2.00 column's own nU at each closure dimension
# (msandwich1 sec 4.3b as sandread s3.1 reads it: EMPTY at 2400 for d <= 23,
# 4800 for d = 24-26, 9600 for d = 27-29)
NU_CLOSE = {**{d: 2400 for d in range(13, 24)}, 24: 4800, 25: 4800,
            26: 4800, 27: 9600, 28: 9600, 29: 9600}
# committed column minima of (Z*-slop)/T at L_min = 2.00, cap none, hole t(L),
# printed to 4 decimals in the artifacts named (the rule-7 ruler for part sand)
COMMITTED_MIN = {24: ("msandwich1_sand_nU4800_d23-26.txt", 1.1544),
                 25: ("msandwich1_sand_nU4800_d23-26.txt", 1.1440),
                 26: ("msandwich1_sand_nU4800_d23-26.txt", 1.1291),
                 27: ("msandwich1_sand_d27_nU9600.txt", 1.2072),
                 28: ("msandwich1_sand_d28-29_nU9600.txt", 1.2002),
                 29: ("msandwich1_sand_d28-29_nU9600.txt", 1.1896)}
# subcert1_consumer.txt L42/L44, the certified SUB-d rows (rule-7 anchors)
D6_ANCHOR = {7: 1.016444, 8: 1.015362}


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
    out(f"### lminread_probe  CONTENT-HASH {content_hash()}  (sha256[:16] over "
        + " + ".join(FILES) + "; every project-local module it imports)")
    out(f"### frozen certdp2_certdp.py alone {file_hash('certdp2_certdp.py')} "
        f"(committed ENGINE-HASH 368f8901b799170a); msandwich1_dp.py alone "
        f"{file_hash('msandwich1_dp.py')}; mcfloor1e_dp_v2.py alone "
        f"{file_hash('mcfloor1e_dp_v2.py')}.  All three imported READ-ONLY.")
    out("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle "
        "class: generated.  NOT an engine; certifies nothing new.")
    out(f"### PART {part}.  {extra}")
    out("=" * 78)


# ============================================================ the stand-in


class LemmaK2:
    """Lemma LEN's right-hand side at L_min = 2 (lencert1_LENCERT.md L129-L141,
    part (iii): min(sec x, csc x) on the acute set), written here from the
    lemma's text and NOT from the engine's Kernel class.  It has NO attribute
    naming L; an access to any attribute not defined below RAISES and is
    recorded, so a dp that reads L (or anything else) off its kernel cannot
    complete silently.  `c` is the obtuse radius (1 = the exact rho-hat of
    lencert1 Remark N0; sqrt2 = the 'committed' convention)."""

    _DEFINED = ("binf_vec", "band_inf", "band_sup", "sup", "phi_float",
                "phi_arr")

    def __init__(self, d, c=1, planted_L=None, drop=()):
        object.__setattr__(self, "_d", int(d))
        object.__setattr__(self, "_c", mpm.mpf(c))
        object.__setattr__(self, "_pL", None if planted_L is None
                           else mpm.mpf(str(planted_L)))
        object.__setattr__(self, "_drop", tuple(drop))
        object.__setattr__(self, "used", set())
        object.__setattr__(self, "missing", set())

    def __getattribute__(self, name):
        if name in object.__getattribute__(self, "_drop"):
            object.__getattribute__(self, "missing").add(name)
            raise AttributeError(f"LemmaK2: '{name}' withheld (plant)")
        if name in LemmaK2._DEFINED:
            object.__getattribute__(self, "used").add(name)
        return object.__getattribute__(self, name)

    def __getattr__(self, name):
        # reached only for names NOT defined on the class: an unexpected route
        object.__getattribute__(self, "missing").add(name)
        raise AttributeError(f"LemmaK2 has no attribute '{name}' -- an "
                             "unexpected route into the kernel object")

    # -- the lemma's radius
    def _rho(self, x):
        x = mpm.mpf(x)
        h = mpm.pi / 2
        if x >= h:
            return self._c
        sec = mpm.sec(x)
        if self._pL is not None:                 # PLANT: another class's wall
            sec = (self._pL / 2) * sec
        if x <= 0:
            return sec
        return min(sec, mpm.csc(x))

    def band_inf(self, a, b):
        """infimum of rho^d on [a, b): rho = sec (increasing) then csc
        (decreasing) on the acute set, so the infimum is at an end; the
        acute branch tends to csc(90deg) = 1 at the right end; the obtuse
        constant applies beyond 90deg."""
        A, B = mpm.mpf(a), mpm.mpf(b)
        h = mpm.pi / 2
        if A >= h:
            return C2.f_down(mpm.power(self._c, self._d))
        cand = [self._rho(A)]
        top = min(B, h)
        if top > A:
            cand.append(self._rho(top) if top < h else mpm.mpf(1))
        if B > h:
            cand.append(self._c)
        return C2.f_down(mpm.power(min(cand), self._d))

    def band_sup(self, a, b):
        A, B = mpm.mpf(a), mpm.mpf(b)
        h = mpm.pi / 2
        cand = [self._rho(A), self._rho(min(B, h)) if B < h else mpm.mpf(1)]
        peak = mpm.atan(2 / self._pL) if self._pL is not None else mpm.pi / 4
        if A <= peak <= B:
            cand.append(self._rho(peak))
        if B >= h:
            cand.append(self._c)
        return C2.f_up(mpm.power(max(cand), self._d))

    def binf_vec(self, nodes, tag):
        return np.array([self.band_inf(nodes[i], nodes[i + 1])
                         for i in range(len(nodes) - 1)])

    @property
    def sup(self):
        pk = (mpm.sqrt(2) if self._pL is None
              else mpm.sqrt(1 + (self._pL / 2) ** 2))
        return float(max(mpm.power(pk, self._d), mpm.power(self._c, self._d)))

    def phi_float(self, x):
        raise AttributeError("LemmaK2.phi_float: mode 'plain' is not replayed")

    phi_arr = phi_float


def ratio(r, T):
    return (r["z"] - r["slop_cert"]) / T


def cmp_line(out, name, r_eng, r_rep, T, stand):
    keys = ("z", "slop_cert", "seg")
    ident = all(r_eng[k] == r_rep[k] for k in keys)
    out(f"  {name}")
    out(f"    engine Kernel(L=2.00):  (Z*-slop)/T = {ratio(r_eng, T):.9f}   "
        f"z = {r_eng['z']!r}  slop = {r_eng['slop_cert']!r}")
    out(f"    L-free LemmaK2:         (Z*-slop)/T = {ratio(r_rep, T):.9f}   "
        f"z = {r_rep['z']!r}  slop = {r_rep['slop_cert']!r}")
    out(f"    BIT-IDENTICAL on (z, slop_cert, seg): {ident};  "
        f"|diff| = {abs(ratio(r_eng, T) - ratio(r_rep, T)):.3e} T")
    out(f"    kernel attributes the dp READ: {sorted(stand.used)};  "
        f"unknown attributes REQUESTED: {sorted(stand.missing) or 'none'}")
    return ident and not stand.missing


def bvec_diff(ker_eng, stand, xg, tag):
    be = np.asarray(ker_eng.binf_vec(xg, tag))
    bs = stand.binf_vec(xg, tag)
    nd = int(np.sum(be != bs))
    ulp = float(np.max(np.abs(be - bs) / np.spacing(np.maximum(np.abs(be),
                                                               1e-300))))
    return nd, ulp, len(be)


# ================================================================ PART replay


def part_replay(out):
    header(out, "replay", "Each closure-path entry point at L_min = 2.00, run "
           "with the engine's Kernel and with the L-free LemmaK2.")
    out("TESTED, IN WORDS: the certified (Z*-slop) computed with the engine's "
        "own L = 2.00 Kernel is EQUAL (bit for bit) to the one computed with a "
        "kernel object that has NO L attribute and carries Lemma LEN's "
        "right-hand side at L_min = 2.  Equality means L reaches the certified "
        "number only through the band values of that right-hand side (and t, "
        "passed explicitly).  A missing-attribute request means an L route.")
    out("HELD at every row and printed here (rule 19): gamma = arccos(3/4) "
        "(float) except the d = 6 corner rows (41.4096 deg, subcert1's float); "
        "hole t(2.00) passed EXPLICITLY; obtuse c = 1; nx = 1200; k = 0.")
    out("")
    ok_all = True

    # ---- plants first (rule 19: the comparison must be able to fail)
    out("PLANTS (run first; the replay comparison must be able to fail):")
    d, m = 13, 14
    tab = C2.tabof(d)
    T = float(C2.Tup(d))
    r_eng = C2.dp(d, m, GAM, T2, C2.Kernel(d, 2.0, False, "true"), tab,
                  nx=NX, nU=2400, lever_a=True, lever_b=True)
    st = LemmaK2(d, 1, planted_L=2.30)
    r_pl = C2.dp(d, m, GAM, T2, st, tab, nx=NX, nU=2400, lever_a=True,
                 lever_b=True)
    moved = ratio(r_pl, T) - ratio(r_eng, T)
    out(f"  P1 (a stand-in carrying the L = 2.30 wall, certdp2.dp, d = {d}, "
        f"m = {m}): moved (Z*-slop)/T by {moved:+.6f} -> "
        f"{'FIRES (the comparison can fail)' if moved != 0 else 'DID NOT MOVE'}")
    if moved == 0:
        out("  ABORT: plant P1 did not move the value; the replay cannot "
            "discriminate.")
        return False
    st2 = LemmaK2(d, 1, drop=("binf_vec",))
    try:
        C2.dp(d, m, GAM, T2, st2, tab, nx=NX, nU=2400, lever_a=True,
              lever_b=True)
        out("  P2 (binf_vec withheld): the dp COMPLETED -- the refusal "
            "detector does NOT fire.  ABORT.")
        return False
    except AttributeError as e:
        out(f"  P2 (binf_vec withheld): REFUSED ({e}); recorded as "
            f"missing = {sorted(st2.missing)} -> FIRES")
    out("")

    # ---- band R (certdp2_residue.py's row shape: row(..., obtuse='true',
    #      lever_a=True, lever_b=True), hole t(L_min) by default)
    out("E1  certdp2_certdp.dp -- band R's row shape (certdp2_residue.py "
        "L94-95: E.row(d, m, L, cap, obtuse='true', lever_a=True, "
        "lever_b=True)), nU = 2400")
    for d, m in ((13, 14), (13, 40), (29, 30), (29, 60)):
        tab = C2.tabof(d)
        T = float(C2.Tup(d))
        for cap in (False, True):
            r_eng = C2.row(d, m, 2.0, cap, obtuse="true", lever_a=True,
                           lever_b=True)
            st = LemmaK2(d, 1)
            r_rep = C2.dp(d, m, GAM, T2, st, tab, nx=NX, nU=2400,
                          lever_a=True, lever_b=True)
            ok_all &= cmp_line(out, f"d = {d}, m = {m}, far cap "
                               f"{'sqrt2' if cap else 'none '}", r_eng, r_rep,
                               T, st)
        ker = C2.Kernel(d, 2.0, False, "true")
        xg = C2.xgrid(GAM / 2.0, NX, True)
        nd, ulp, n = bvec_diff(ker, LemmaK2(d, 1), xg, ("x", NX, True))
        out(f"    band-infimum vector, engine vs LemmaK2, d = {d}: {nd} of "
            f"{n} bands differ, max {ulp:.1f} ulp")
    out("")

    # ---- the sandwich (msandwich1_sweep.py's call: MS.dp_sand at the dp
    #      level, levers a+b, obtuse 'true')
    out("E2  msandwich1_dp.dp_sand -- msandwich1_sweep.py L91's call, levers "
        "a+b, obtuse 'true', each d at its closure nU, the column's binding "
        "interval [61, 79]")
    for d in (13, 29):
        nU = NU_CLOSE[d]
        tab = C2.tabof(d)
        T = float(C2.Tup(d))
        for cap in (False, True):
            r_eng = MS.dp_sand(d, 61, 79, GAM, T2,
                               C2.Kernel(d, 2.0, cap, "true"), tab, nx=NX,
                               nU=nU, lever_a=True, lever_b=True)
            st = LemmaK2(d, 1)
            r_rep = MS.dp_sand(d, 61, 79, GAM, T2, st, tab, nx=NX, nU=nU,
                               lever_a=True, lever_b=True)
            ok_all &= cmp_line(out, f"d = {d}, [61, 79], nU = {nU}, far cap "
                               f"{'sqrt2' if cap else 'none '}", r_eng, r_rep,
                               T, st)
    out("")

    # ---- band FW (soakstock14_fwdrive.py's cell(): E.row(..., gamma =
    #      radians(degrees(GAMMA_STRUCT)), obtuse='true', lever_b, fw))
    out("E3  mcfloor1e_dp_v2.dp -- band FW's row shape (soakstock14_fwdrive.py "
        "L80-83), FW clause ON, lever b ON, lever a OFF, nU = 2400")
    for d, m in ((13, 14), (29, 30)):
        tab = E.tabof(d)
        T = float(E.Tup(d))
        for cap in (False, True):
            r_eng = E.row(d, m, 2.0, cap, gamma=GAM_FW, t=E.T_HOLE(2.0),
                          mode="cert", obtuse="true", nx=NX, nU=2400,
                          lever_b=True, fw=True, fw_nsub=NSUB)
            st = LemmaK2(d, 1)
            r_rep = E.dp(d, m, GAM_FW, E.T_HOLE(2.0), st, tab, mode="cert",
                         nx=NX, nU=2400, lever_b=True, fw=True, fw_nsub=NSUB)
            ok_all &= cmp_line(out, f"d = {d}, m = {m}, far cap "
                               f"{'sqrt2' if cap else 'none '}", r_eng, r_rep,
                               T, st)
    out("")

    # ---- the d = 6 corner rows (subcert1_consumer.py's dp_value)
    out("E4  mcfloor1e_dp_v2.dp -- subcert1_consumer.py's dp_value (L97-103): "
        "gamma = 41.4096 deg, hole t(2.00), uncapped, obtuse 'true', FW ON, "
        "ext_floor = the certified SUB-d floor glo_d6, levers OFF, nU = 2400")
    efs = d6_floors()
    tab = E.tabof(6)
    T = float(E.T_of(6))           # subcert1_consumer's own normaliser
    for m in (7, 8):
        E._FWIDX.clear()
        r_eng = E.row(6, m, 2.0, False, gamma=GAM_D6, t=E.T_HOLE(2.0),
                      mode="cert", obtuse="true", nx=NX, nU=2400, fw=True,
                      fw_nsub=NSUB, ext_floor=efs["glo"])
        E._FWIDX.clear()
        st = LemmaK2(6, 1)
        r_rep = E.dp(6, m, GAM_D6, E.T_HOLE(2.0), st, tab, mode="cert",
                     nx=NX, nU=2400, fw=True, fw_nsub=NSUB,
                     ext_floor=efs["glo"])
        ok_all &= cmp_line(out, f"(6,{m}) corner", r_eng, r_rep, T, st)
        v = ratio(r_eng, T)
        out(f"    RULER (rule 7): committed subcert1_consumer.txt value "
            f"{D6_ANCHOR[m]:.6f}; here {v:.6f} -> "
            f"{'REPRODUCED' if round(v, 6) == D6_ANCHOR[m] else 'DIFFERS'}")
    out("")
    out(f"REPLAY VERDICT: {'ALL BIT-IDENTICAL, NO UNKNOWN ATTRIBUTE' if ok_all else 'NOT ALL IDENTICAL -- see rows'}")
    return True


# ==================================================================== d6


KEEP = []


def d6_floors():
    Z = np.load(os.path.join(HERE, "subcert1_qdfloor.npz"))
    xg = Z["xg"]
    xge = E.xgrid(GAM_D6 / 2.0, NX)
    if not np.array_equal(xg, xge):
        raise SystemExit("REFUSED: subcert1_qdfloor.npz's grid is not the "
                         "engine's grid at 41.4096 deg")
    out = {}
    for key in ("glo", "ghi"):
        tabf = {float(x): float(v) for x, v in zip(xg, Z[f"{key}_d6"])}

        def ef(x, tabf=tabf, key=key):
            v = tabf.get(float(x))
            if v is None:
                raise KeyError(f"{key}: ext_floor called off its grid at {x!r}")
            return v
        KEEP.append(ef)
        out[key] = ef
    return out


def part_d6(out):
    header(out, "d6", "Rule-10 ablations of subcert1's d = 6 corner rows.")
    out("TESTED, IN WORDS: withholding the hole hypothesis (t = None at the dp "
        "level -- NOT through row(), which reads None as t(L_min), leverread1 "
        "Q3) and flipping the far cap each leave (Z*-slop)/T(6) GREATER THAN OR "
        "EQUAL TO 1; the cost of each is printed beside the row.")
    out("HELD (rule 19): gamma = 41.4096 deg (subcert1's float, 3.86e-07 rad "
        "BELOW arccos(3/4), the conservative side); L_min = 2.00; obtuse c = 1; "
        "nx = 1200; nU = 2400; nsub = 64; FW ON; ext_floor = glo_d6 (the "
        "certified lower enclosure); levers a, b OFF; mode cert.")
    efs = d6_floors()
    tab = E.tabof(6)
    T = float(E.T_of(6))
    out("ORIENTATION GATE (rule 19): the verdict routine 'v >= 1' fed -1e9 must "
        "read FAILS and +1e9 CLEARS: "
        f"{'FAILS' if not (-1e9 >= 1) else 'CLEARS'} / "
        f"{'CLEARS' if (1e9 >= 1) else 'FAILS'} -> ok")
    out("")
    out("   m | hole   | cap   | (Z*-slop)/T | cost vs row (t(2), none) | verdict")
    for m in (7, 8):
        base = None
        for t, tn in ((E.T_HOLE(2.0), "t(2) "), (None, "none ")):
            for cap in (False, True):
                E._FWIDX.clear()
                r = E.dp(6, m, GAM_D6, t, E.Kernel(6, 2.0, cap, "true"), tab,
                         mode="cert", nx=NX, nU=2400, fw=True, fw_nsub=NSUB,
                         ext_floor=efs["glo"])
                v = ratio(r, T)
                if base is None:
                    base = v
                out(f"   {m} | {tn}  | {'sqrt2' if cap else 'none '} | "
                    f"{v:11.6f} | {v - base:+.3e} T{'':13s} | "
                    f"{'CLEARS' if v >= 1.0 else 'FAILS'}")
        E._FWIDX.clear()
        r0 = E.dp(6, m, GAM_D6, None, E.Kernel(6, 2.0, False, "true"), tab,
                  mode="cert", nx=NX, nU=2400, fw=True, fw_nsub=NSUB)
        out(f"   {m} | none   | none  | {ratio(r0, T):11.6f} | "
            "PLANT: the SUB-d floor withheld as well (the lambda = 0 FW anchor) "
            "-- must FAIL, and moves the row by "
            f"{ratio(r0, T) - base:+.4f} T")
    return True


# ================================================================== sand


def part_sand(out, d):
    nU = NU_CLOSE[d]
    header(out, f"sand d = {d}", f"The (60, M(d)] ladder at L_min = 2.00, nU = "
           f"{nU}, hole t(2) AND hole withheld, side by side.")
    T = float(C2.Tup(d))
    M = C2.M_of(d)
    out("TESTED, IN WORDS: for every interval of the 1.30 ladder over "
        f"(60, M({d}) = {M}], the sandwich's certified (Z*-slop) is GREATER "
        f"THAN OR EQUAL TO T({d}) = {T:.9f} (rounded up) WITH THE HOLE "
        "HYPOTHESIS WITHHELD (t = None, no (HL) clause); a failing interval is "
        "bisected to single arities, as msandwich1_sweep.py does.")
    out(f"HELD (rule 19): L_min = 2.00; far cap none (the sqrt2 kernel is "
        f"bit-identical at 2.00: part replay); gamma = arccos(3/4); obtuse "
        f"c = 1; nx = 1200; nU = {nU}; levers a+b; k = 0; ratio 1.30; "
        "refinement budget 600 calls.")
    out(f"ORIENTATION GATE: MS.clears(-1e9, T) = {MS.clears(-1e9, T)} (want "
        f"False), MS.clears(+1e9, T) = {MS.clears(1e9, T)} (want True)")
    if MS.clears(-1e9, T) or not MS.clears(1e9, T):
        out("ABORT: orientation gate failed")
        return False
    tab = C2.tabof(d)
    ker = C2.Kernel(d, 2.0, False, "true")
    kw = dict(mode="cert", nx=NX, nU=nU, lever_a=True, lever_b=True)
    ivs = MS.intervals(61, M, 1.30)
    calls = [0]

    def val(a, b, t):
        calls[0] += 1
        r = MS.dp_sand(d, a, b, GAM, t, ker, tab, **kw)
        return r["z"] - r["slop_cert"]

    def resid(a, b, t):
        v = val(a, b, t)
        if MS.clears(v, T):
            return []
        if a == b or calls[0] >= 600:
            return [(a, b)]
        mid = (a + b) // 2
        return resid(a, mid, t) + resid(mid + 1, b, t)

    wt = wn = None
    maxdiff = 0.0
    fails = []
    for (a, b) in ivs:
        vt = val(a, b, T2)
        vn = val(a, b, None)
        maxdiff = max(maxdiff, abs(vt - vn))
        wt = vt if wt is None else min(wt, vt)
        wn = vn if wn is None else min(wn, vn)
        if not MS.clears(vn, T):
            fails.extend(resid(a, b, None))
    src, cmin = COMMITTED_MIN[d]
    out(f"  intervals {len(ivs)}; hole t(2): min (Z*-slop)/T = {wt / T:.6f}; "
        f"hole WITHHELD: min = {wn / T:.6f}; max |t(2) - withheld| over the "
        f"intervals = {maxdiff / T:.3e} T")
    out(f"  hole WITHHELD: failing intervals after bisection: "
        f"{fails if fails else 'NONE -- the column is EMPTY without (HL)'}")
    out(f"  RULER (rule 7): committed {src}, d = {d}, L_min = 2.00, cap none, "
        f"hole t(L): min {cmin:.4f}; recomputed {wt / T:.4f} -> "
        f"{'REPRODUCED' if round(wt / T, 4) == cmin else 'DIFFERS'}")
    return True


# =================================================================== low


def part_low(out, d):
    header(out, f"low d = {d}", "The [d+1, 60] block at L_min = 2.00, nU = "
           "2400: band R's certdp2 row and band FW's mcfloor1e row, hole t(2) "
           "AND hole withheld.")
    T = float(C2.Tup(d))
    out(f"TESTED, IN WORDS: at every integer m in [{d + 1}, 60], the BEST of "
        f"band R's and band FW's certified (Z*-slop) is GREATER THAN OR EQUAL "
        f"TO T({d}) = {T:.9f} (rounded up), with the hole t(2) and with the "
        "hole WITHHELD at the dp level.")
    out("HELD (rule 19): L_min = 2.00; far cap none; obtuse c = 1; nx = 1200; "
        "nU = 2400; band R = certdp2.dp, gamma = arccos(3/4), levers a+b; "
        "band FW = mcfloor1e.dp, gamma = radians(degrees(arccos(3/4))), FW "
        "clause ON, lever b ON, lever a OFF, nsub = 64; k = 0.")
    out(f"ORIENTATION GATE: (-1e9 >= T) = {-1e9 >= T} (want False), "
        f"(1e9 >= T) = {1e9 >= T} (want True)")
    tabC, tabE = C2.tabof(d), E.tabof(d)
    kC = C2.Kernel(d, 2.0, False, "true")
    kE = E.Kernel(d, 2.0, False, "true")
    out("     m |  R t(2)   FW t(2)  | R none    FW none  | best t(2)  best none "
        "| cost of withholding (T)")
    unc_t, unc_n, worst = [], [], None
    for m in range(d + 1, 61):
        vals = {}
        for t, tn in ((T2, "t"), (None, "n")):
            rr = C2.dp(d, m, GAM, t, kC, tabC, nx=NX, nU=2400, lever_a=True,
                       lever_b=True)
            rf = E.dp(d, m, GAM_FW, (E.T_HOLE(2.0) if t is not None else None),
                      kE, tabE, mode="cert", nx=NX, nU=2400, lever_b=True,
                      fw=True, fw_nsub=NSUB)
            vals[tn] = (ratio(rr, T), ratio(rf, T))
        bt, bn = max(vals["t"]), max(vals["n"])
        if bt < 1.0:
            unc_t.append(m)
        if bn < 1.0:
            unc_n.append(m)
        worst = bn if worst is None else min(worst, bn)
        out(f"   {m:3d} | {vals['t'][0]:8.4f} {vals['t'][1]:8.4f} | "
            f"{vals['n'][0]:8.4f} {vals['n'][1]:8.4f} | {bt:9.4f} {bn:9.4f} | "
            f"{bn - bt:+.3e}")
    out(f"  UNCOVERED with hole t(2): {unc_t or 'NONE'};  UNCOVERED with the "
        f"hole WITHHELD: {unc_n or 'NONE'};  worst best-of-two without (HL): "
        f"{worst:.4f} T")
    out("  RULER (rule 7): oblig5_TRIAGE.md s2 reports 0 uncovered arities in "
        "[d+1, 60] at L_min = 2.00 (band R + band FW); the hole-t(2) column "
        f"here has {len(unc_t)} -> {'AGREES' if not unc_t else 'DISAGREES'}")
    return True


# ================================================================== main


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", required=True,
                    choices=("replay", "d6", "sand", "low"))
    ap.add_argument("--d", type=int, default=None)
    a = ap.parse_args()
    tag = a.part + (f"_d{a.d}" if a.d is not None else "")
    out = Out(os.path.join(HERE, f"lminread_{tag}.txt"))
    if a.part == "replay":
        ok = part_replay(out)
    elif a.part == "d6":
        ok = part_d6(out)
    elif a.part == "sand":
        ok = part_sand(out, a.d)
    else:
        ok = part_low(out, a.d)
    out("")
    out("DONE -- lminread_probe terminal marker." if ok else
        "ABORTED -- lminread_probe terminal marker (see above).")
    out.close()


if __name__ == "__main__":
    main()
