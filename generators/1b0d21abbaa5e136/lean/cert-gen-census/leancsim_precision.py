#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""leancsim_precision.py -- one-off lane leancsim (Opus 5.5), for lane leanscope, 2026-10-10.  STATUS: LIVE.

Brief: chain/mailbox/briefs/20261010-1149-leancsim-brief.md.  Registry: chain/registry.d/census-kern-precision-sim--leancsim.md.
Record: lean/plans/census.md section 10.

WHAT.  A Python replay, operation for operation in big integers, of the interval arithmetic that a Lean row-semantics
check of the d = 5 census rows would run, at scale 2^p.  It is run against every shipped semantic constant of the 343
queued uni5 A = EMPTY rows (rows/_rows/*.json with source uni5, minus the two superseded J38400 rows, exactly
queue_rows.py's selection).  The question is whether the check certifies the constants AS SHIPPED, or fails although
they are valid, because its enclosure is wider than their slack.

MIRRORED (Lean source -> function here; each one is checked line by line against the Lean text):
  Cert/Dyadic.lean   fdiv cdiv add sub minI maxI ofInt ofRat mul divPos divNat halve pow sqrtIter/sqrtLo/sqrtHi/sqrtNN
                     piI (20-digit pi)
  Cert/Trig.lean     sinPSAux cosPSAux
  Cert/Fast.lean     sinU cosU sinCosTab (the 404-node table at scale 2^64, PARSED from Fast.lean's `tab`; the lookup
                     is a dict by node index, not the BST walk, see APPROXIMATIONS)
  Small/DPRow.lean   gridX capEnclOf (d = 5) clamp01 gridCheck (one table entry)
  Census/NormKernel  kern = min{wRad(2c)^5, min_r (K_r^5 + mu_r)}, K_r = max{wRad(2c1), min{sec a_(r-1), wRad(2c)}},
                     phi = kern - nu 1[x < pi/4]; band rule phi_band_lower (rem:kern-bands), split at pi/4
  Kernel.lean        wRad L x = min{min{L/2 / cos x, sqrt2}, cscCap x} for x < pi/2, else 1

THE CHECKS SIMULATED (shipped constant -> the Lean inequality, all at scale 2^p; "lo"/"hi" are interval ends):
  b_i   band bound      b_i 2^(p-40) <= lo( min over the band's ends of Kern - nu )   [ends: x_i, x_(i+1), pi/4, pi/2]
  s     panel sum       s 2^(p-40) <= lo( m * sum_j phi(t_j) (C5(t_(j+1)) - C5(t_j)) ), t_j = x_0 j / NSEG
  g_i   slope bound     hi( mult h (3/4) sin^3(top h) ) <= g_i 2^(p-40)
  theta q_theta         hi(t(L1)) <= lo(cos(q_theta h))                (q_theta h <= theta_0)
        c_i, inD        lo(cos(m_i h)) > hi(t(L1)) wherever the row uses "x_i < theta_0" (a c_i that Boole does not
                        already certify, or an i >= 1 outside D that k Cbar[m_i].hi < 1 does not already exclude)
  rung  a_th            hi(c cos a_R) <= lo(sin a_R)                    (tan a_R >= c, NormKernel.Valid.a_th)
  Cbar  grid table      gridCheck: Cbar[q] contains clamp01(halve(capEnclOf(p', X, S, C), p' - 40)), p' = p (and 48)
EXACT (no transcendental; recomputed in Python integers/fractions from the shipped table, no precision question):
  charge (from Cbar[q_r].hi, mu, tau), target, deltaHi (from b, g), j_s and its certificate, the Boole ceilings M_i.
NOT SIMULATED (scope, rule 19): the floors f_i / a_i (FW, DS, Bonferroni: lane leancensus2 measured their least slack,
1.8e-8, i.e. 2e4 units of 2^-40, plans/census.md 9.1); the class code facts (gamma, x_0 <= gamma/2, k C(gamma/2) < 1);
the DP walk itself (Lean's decide re-checks every P/S literal exactly).

APPROXIMATIONS (stated, rule 19):
  * Tab.find is replaced by a dict lookup by node index.  The two agree when the BST is well formed; Fast.lean's
    tab_ok does not prove that, but d <= 7 famCheck runs of gridCheck at J = 600 found every node 0..201 [M there].
  * p = 80: sinCosTab's guard `p <= 64` returns the trivial pair [-1, 1], so the LITERAL p = 80 check fails every
    trigonometric constant.  Row "80*" is a HYPOTHETICAL: the same algorithm with a table at scale 2^96 built here in
    mpmath (rounded outward by 1 unit) and the guard raised to 96.  piI is still 20 digits (~2^-66), unchanged.
  * x < pi/4 (4 q < J): the csc term is dropped from wRad, because cscCap x = sqrt2 there (sin x <= 1/sqrt2).  This
    is how a Lean check must treat x = 0, where the sin enclosure straddles 0 and divPos is unspecified.
  * Setting "48w4" is p = 48 with every sin/cos enclosure widened outward by 4 units of 2^-48: it models shipping
    per-family sin/cos tables at 2^48, rounded outward as uni5 rounded C-bar, instead of recomputing them per row.

REFERENCE (the "true" values that slack is measured against): uni5_engine.Kernel.band_inf in mpmath at 40 digits,
the generator's own function; IDENTITY GATE: every shipped b_i must equal lo_int(v) (or 2^40 when v = 1) for that v, and
every b_i in the sidecar must equal the b literal of the row's Lean data module (BandBar), else REFUSE.

ORIENTATION GATE (rule 19): at every p, every band is re-checked with a PLANTED FALSE constant floor(v 2^40) + 1, which
exceeds the true band infimum v by less than one ulp; the simulator must REJECT every one of them (a single acceptance is
a soundness bug in this simulator and aborts the run).  And a planted VALID constant b_i - 1000 must be accepted wherever
the shipped b_i is.  TESTED INEQUALITY, IN WORDS: a constant PASSES at p when the shipped integer, scaled to 2^p, is at
most the lower end of the simulated enclosure (for an upper constant: at least the upper end).

BUDGET (rule 5): by work (rows x nodes x panels); no wall clock in the result file.
"""
import argparse, glob, hashlib, json, math, os, re, sys
from fractions import Fraction
from multiprocessing import Pool

HERE = os.path.dirname(os.path.realpath(__file__))
LEAN = os.path.dirname(HERE)
REPO = os.path.dirname(LEAN)
sys.path.insert(0, HERE)
import mpmath as mp
import uni5_engine as U          # READ-ONLY: reference values (Kernel.band_inf, lo_int) and the class table

FAST = os.path.join(LEAN, 'SausageLean', 'Cert', 'Fast.lean')
SUPERSEDED = {'R_W_m6_c5_0_1_J38400_s16_15_60s4', 'R_W_m8_c2_3_3_J38400_s16_15_60s4'}
PS = [40, 48, 56, 64, 80]
# (key, p, hypothetical 2^96 table, outward widening of every sin/cos enclosure in units of 2^-p).  "48w4" models a
# design that SHIPS sin/cos tables at 2^48 rounded outward by 4 units (as uni5 shipped C-bar at 2^40) instead of
# recomputing them in every row.
SETTINGS = [(str(pp), pp, False, 0) for pp in PS[:2]] + [('48w4', 48, False, 4)] + \
    [(str(pp), pp, False, 0) for pp in PS[2:]] + [('80*', 80, True, 0)]
NSEG = 4096
D = 5


def content_hash():
    h = hashlib.sha256()
    for f in [os.path.abspath(__file__), os.path.join(HERE, 'uni5_engine.py'), FAST]:
        with open(f, 'rb') as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ================================================================ Cert/Dyadic.lean ===============================
def twoPow(p): return 1 << p
def fdiv(n, d): return n // d                       # Int.ediv, d > 0
def cdiv(n, d): return (n + d - 1) // d
def add(I, J): return (I[0] + J[0], I[1] + J[1])
def sub(I, J): return (I[0] - J[1], I[1] - J[0])
def minI(I, J): return (min(I[0], J[0]), min(I[1], J[1]))
def maxI(I, J): return (max(I[0], J[0]), max(I[1], J[1]))
def ofInt(p, n): return (n << p, n << p)
def ofRat(p, num, den): return (fdiv(num << p, den), cdiv(num << p, den))


def mul(p, I, J):
    a, b, c, d = I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1]
    return (fdiv(min(a, b, c, d), 1 << p), cdiv(max(a, b, c, d), 1 << p))


def divPos(p, I, J):
    assert J[0] > 0, 'divPos: divisor lower end <= 0 (unspecified in Lean)'
    a, b = I[0] << p, I[1] << p
    return (min(fdiv(a, J[1]), fdiv(a, J[0]), fdiv(b, J[1]), fdiv(b, J[0])),
            max(cdiv(a, J[1]), cdiv(a, J[0]), cdiv(b, J[1]), cdiv(b, J[0])))


def divNat(I, n): return (fdiv(I[0], n), cdiv(I[1], n))
def halve(I, k): return (fdiv(I[0], 1 << k), cdiv(I[1], 1 << k))


def pow_(p, I, n):
    r = ofInt(p, 1)
    for _ in range(n):
        r = mul(p, r, I)
    return r


def sqrtIter(n, fuel, x):
    for _ in range(fuel):
        y = (x + n // x) // 2
        if y < x:
            x = y
        else:
            return x
    return x


def sqrtStart(n): return 2 ** ((n.bit_length() - 1 if n > 0 else 0) // 2 + 1)     # Nat.log2 0 = 0


def sqrtLo(n):
    r = sqrtIter(n, 64, sqrtStart(n))
    return r if r * r <= n else 0


def sqrtHi(n):
    r = sqrtIter(n, 64, sqrtStart(n)) + 1
    return r if n <= r * r else n


def sqrtNN(p, I):
    return (sqrtLo(max(I[0], 0) * (1 << p)), sqrtHi(max(I[1], 0) * (1 << p)))


def piI(p):
    return (fdiv(314159265358979323846 * (1 << p), 10 ** 20), cdiv(314159265358979323847 * (1 << p), 10 ** 20))


# ================================================================ Cert/Trig.lean, Cert/Fast.lean =================
def sinPSAux(p, X2, n, k, acc):
    s, t = acc
    for _ in range(n):
        t = divNat(mul(p, t, X2), (2 * k + 2) * (2 * k + 3))
        s = sub(s, t) if k % 2 == 0 else add(s, t)
        k += 1
    return s, t


def cosPSAux(p, X2, n, k, acc):
    s, t = acc
    for _ in range(n):
        t = divNat(mul(p, t, X2), (2 * k + 1) * (2 * k + 2))
        s = sub(s, t) if k % 2 == 0 else add(s, t)
        k += 1
    return s, t


def trivial(p): return (-(1 << p), 1 << p)


def sinU(p, X, m):
    if 0 <= X[0] and X[1] <= (1 << p):
        s, t = sinPSAux(p, mul(p, X, X), 2 * m, 0, (X, X))
        return (s[0] - t[1], s[1])
    return trivial(p)


def cosU(p, X, m):
    if 0 <= X[0] and X[1] <= (1 << p):
        s, t = cosPSAux(p, mul(p, X, X), 2 * m, 0, (ofInt(p, 1), ofInt(p, 1)))
        return (s[0] - t[1], s[1])
    return trivial(p)


def parse_tab():
    """Fast.lean's `tab`: 404 entries (j, sl, sh, cl, ch) at scale 2^64."""
    txt = open(FAST).read()
    a, b = txt.index('def tab : Tab :='), txt.index('theorem tab_ok')
    body = txt[a:b]
    num = r'\(\.(ofNat|negSucc) (\d+)\)'
    pat = re.compile(r'(\d+) ' + num + ' ' + num + r'\s*' + num + ' ' + num)
    val = lambda k, v: int(v) if k == 'ofNat' else -int(v) - 1
    tab = {}
    for mm in pat.finditer(body):
        g = mm.groups()
        tab[int(g[0])] = (val(g[1], g[2]), val(g[3], g[4]), val(g[5], g[6]), val(g[7], g[8]))
    assert len(tab) == 404 and sorted(tab) == list(range(404)), len(tab)
    return tab


TAB64 = None
TAB96 = None


def build_tab96():
    """HYPOTHETICAL table at scale 2^96 (p = 80*): mpmath at 50 digits, outward by one unit."""
    mp.mp.dps = 50
    t = {}
    for j in range(404):
        x = mp.mpf(j) / 64
        s, c = mp.sin(x), mp.cos(x)
        t[j] = (int(mp.floor(s * 2 ** 96)) - 1, int(mp.ceil(s * 2 ** 96)) + 1,
                int(mp.floor(c * 2 ** 96)) - 1, int(mp.ceil(c * 2 ** 96)) + 1)
    mp.mp.dps = 40
    return t


def widenSC(sc, k):
    if not k:
        return sc
    (S, C) = sc
    return (S[0] - k, S[1] + k), (C[0] - k, C[1] + k)


def sinCosTab(p, X, m=2, hyp=False):
    """Fast.sinCosTab; hyp = True is the hypothetical 2^96 table with the guard raised to 96 (p = 80*)."""
    TS = 96 if hyp else 64
    tab = TAB96 if hyp else TAB64
    if 6 <= p and p <= TS and 0 <= X[0]:
        e = tab.get(fdiv(X[0], 1 << (p - 6)))
        if e is not None:
            j = fdiv(X[0], 1 << (p - 6))
            n = j << (p - 6)
            H = (X[0] - n, X[1] - n)
            sh, ch = sinU(p, H, m), cosU(p, H, m)
            sn, cn = halve((e[0], e[1]), TS - p), halve((e[2], e[3]), TS - p)
            return add(mul(p, sn, ch), mul(p, cn, sh)), sub(mul(p, cn, ch), mul(p, sn, sh))
    return trivial(p), trivial(p)


# ================================================================ Small/DPRow.lean ================================
def gridX(p, J, m): return divNat(mul(p, ofInt(p, m), piI(p)), J)


def capEncl5(p, C):
    return divNat(add(sub(ofInt(p, 2), mul(p, ofInt(p, 3), C)), pow_(p, C, 3)), 4)


def clamp01(I): return (max(I[0], 0), min(I[1], 1 << 40))


# ================================================================ the simulated checks ============================
class Ctx:
    """Per (p, hyp): the sin/cos cache keyed by (J, q) on the grid q pi / J, and the constants."""

    def __init__(self, p, hyp, widen=0):
        self.p, self.hyp, self.widen = p, hyp, widen
        self.sc = {}
        self.sqrt2 = sqrtNN(p, ofInt(p, 2))
        self.sqrt3 = sqrtNN(p, ofInt(p, 3))
        self.one = ofInt(p, 1)

    def SC(self, J, q):
        k = (J, q)
        v = self.sc.get(k)
        if v is None:
            v = self.sc[k] = widenSC(sinCosTab(self.p, gridX(self.p, J, q), 2, self.hyp), self.widen)
        return v

    def tI(self, L1):
        p = self.p
        return divPos(p, sub(divPos(p, ofInt(p, 2), self.sqrt3), self.one), ofRat(p, L1.numerator, L1.denominator))


def lean_ok_pos(I):
    return I[0] > 0


class KernSim:
    """Kern at grid points q pi / J (Census/NormKernel `kern`), as an interval at 2^p.  None = the check cannot be
    formed (a divisor enclosure not positive) -> FAIL."""

    def __init__(self, ctx, J, sc, L1, L0, rungs, mu, tau):
        self.ctx, self.J = ctx, J
        p = ctx.p
        self.sc = sc
        self.c1I = ofRat(p, L1.numerator, 2 * L1.denominator)
        self.cI = self.c1I if L0 is None else ofRat(p, L0.numerator, 2 * L0.denominator)
        self.rungs = rungs
        self.muI = [ofRat(p, v.numerator, v.denominator) for v in mu]
        mus = list(mu) + [Fraction(0)]
        nu = sum((1 - tau[r]) * (mus[r] - mus[r + 1]) for r in range(len(rungs)))
        self.nuI = ofRat(p, nu.numerator, nu.denominator)
        self.secI = [ctx.one]
        for q in rungs:
            C = sc(J, q)[1]
            self.secI.append(divPos(p, ctx.one, C) if lean_ok_pos(C) else None)
        self.cache = {}

    def wRad(self, cI, q, S, C):
        p = self.ctx.p
        if not lean_ok_pos(C):
            return None
        t = minI(divPos(p, cI, C), self.ctx.sqrt2)
        if 4 * q > self.J:                         # x > pi/4: cscCap; x <= pi/4: cscCap = sqrt2, dropped
            if not lean_ok_pos(S):
                return None
            t = minI(t, minI(divPos(p, self.ctx.one, S), self.ctx.sqrt2))
        return t

    def kern(self, q):
        if q in self.cache:
            return self.cache[q]
        p = self.ctx.p
        if 2 * q >= self.J:
            v = self.ctx.one
        else:
            S, C = self.sc(self.J, q)
            pL, p2 = self.wRad(self.cI, q, S, C), self.wRad(self.c1I, q, S, C)
            if pL is None or p2 is None or any(s is None for s in self.secI):
                v = None
            else:
                v = pow_(p, pL, D)
                for r in range(len(self.rungs)):
                    Kr = maxI(p2, minI(self.secI[r], pL))
                    v = minI(v, add(pow_(p, Kr, D), self.muI[r]))
        self.cache[q] = v
        return v

    def band_lo(self, qa, qb):
        """lo of the band rule on [qa h, qb h] (phi_band_lower, split at pi/4), or None."""
        J = self.J
        if 2 * qa >= J:
            return 1 << self.ctx.p
        parts = []
        if 4 * qa < J:
            a, b = self.kern(qa), self.kern(min(qb, J // 4))
            if a is None or b is None:
                return None
            parts.append(sub(minI(a, b), self.nuI)[0])
        if 4 * qb > J:
            a, b = self.kern(max(qa, J // 4)), self.kern(min(qb, J // 2))
            if a is None or b is None:
                return None
            parts.append(min(a[0], b[0]))
        return min(parts)


def row_meta(rec):
    sc = json.load(open(os.path.join(REPO, rec['sidecar'])))
    mm = re.match(r'^(W|B3a|B3b)_m(\d+)_c(\d+)-(\d+)-(\d+)$', sc['class'])
    cls = U.Census(mm.group(1), int(mm.group(2)), (int(mm.group(3)), int(mm.group(4)), int(mm.group(5))))
    return sc, cls


def lean_b_literals(rec):
    """(b, m, a, c, inD) per band from the row's Lean data modules (BandBar literals), plus sL/deltaHi/target/js."""
    bands, top = {}, {}
    pat = re.compile(r'^noncomputable def B(\d+) : BandBar := ⟨(-?\d+), (\d+), [^,]+, [^,]+, (\d+), (\d+), (true|false)⟩')
    pt = re.compile(r'^def (js|sL|deltaHi|target) : (?:Nat|Int) := (-?\d+)')
    for mod in rec['data_modules']:
        with open(os.path.join(REPO, mod)) as f:
            for ln in f:
                if ln.startswith('noncomputable def B'):
                    mm = pat.match(ln)
                    assert mm, ln[:120]
                    bands[int(mm.group(1))] = (int(mm.group(2)), int(mm.group(3)), int(mm.group(4)), int(mm.group(5)),
                                               mm.group(6) == 'true')
                elif ln.startswith('def '):
                    mm = pt.match(ln)
                    if mm:
                        top[mm.group(1)] = int(mm.group(2))
    return [bands[i] for i in range(len(bands))], top


def fam_cbar(path):
    out = []
    with open(path) as f:
        for ln in f:
            mm = re.match(r'^int_pair_list_def Cbar(?:_s\d+)? := "([^"]*)"', ln)
            if mm:
                v = [int(x) for x in mm.group(1).split()]
                out += list(zip(v[0::2], v[1::2]))
    return out


def s_lower(ctx, ks, J, m0, m, R, nseg):
    """lo of m * sum_j phi(t_j) (C5(t_(j+1)) - C5(t_j)), t_j = x_0 j / nseg (left endpoints: phi is non-decreasing on
    [0, x_0], rem:dp-x0), at 2^p; None if an enclosure cannot be formed.  t_j < pi/4, so wRad = min{c sec, sqrt2}."""
    p, hyp = ctx.p, ctx.hyp
    tot = (0, 0)
    prevC = phi_prev = None
    for j in range(nseg + 1):
        S, C = widenSC(sinCosTab(p, gridX(p, nseg * J, m0 * j), 2, hyp), ctx.widen)
        CI = capEncl5(p, C)
        if j > 0:
            tot = add(tot, mul(p, phi_prev, sub(CI, prevC)))
        if j < nseg:
            if not lean_ok_pos(C) or any(x is None for x in ks.secI):
                return None
            pL = minI(divPos(p, ks.cI, C), ctx.sqrt2)
            p2 = minI(divPos(p, ks.c1I, C), ctx.sqrt2)
            v = pow_(p, pL, D)
            for rr in range(R):
                Kr = maxI(p2, minI(ks.secI[rr], pL))
                v = minI(v, add(pow_(p, Kr, D), ks.muI[rr]))
            phi_prev = sub(v, ks.nuI)
        prevC = CI
    return mul(p, ofInt(p, m), tot)[0]


# ---------------------------------------------------------------- per row --------------------------------------
def sim_row(args):
    """All simulated checks of one row at every (p, hyp).  Returns a dict of per-p results + reference data."""
    rec, cbar = args
    global TAB64, TAB96
    if TAB64 is None:
        TAB64 = parse_tab()
        TAB96 = build_tab96()
    sc, cls = row_meta(rec)
    J, nodes, n = sc['J'], sc['nodes'], sc['n']
    m, b, g = cls.m, sc['b'], sc['g']
    L1 = Fraction(sc['L1'])
    L0 = None if sc['L0'] is None else Fraction(sc['L0'])
    rungs = list(sc['rungs'])
    mu = [Fraction(v) for v in sc['mu']]
    tau = [Fraction(v) for v in sc['tau']]
    assert J % 4 == 0 and len(nodes) == n + 1 and len(b) == n and len(cbar) == J + 1
    out = {'name': rec['name'], 'J': J, 'n': n, 'class': sc['class'], 'R': len(rungs), 'nu': sc['nu'],
           'refuse': []}

    # ---- identity gates: Lean literals == sidecar; shipped b == generator's rounding of the reference value
    lb, top = lean_b_literals(rec)
    if [x[0] for x in lb] != b or [x[1] for x in lb] != nodes[:n]:
        out['refuse'].append('Lean BandBar b/m != sidecar')
    if [x[2] for x in lb] != sc['a'][:n] or [x[3] for x in lb] != sc['c'][:n] or \
            [x[4] for x in lb] != sc['inD'][:n]:
        out['refuse'].append('Lean BandBar a/c/inD != sidecar (BandBar i carries a_i, c_i, inD_i)')
    for k_, v_ in (('js', sc['js']), ('sL', sc['s']), ('deltaHi', sc['deltaHi']), ('target', sc['target'])):
        if top.get(k_) != v_:
            out['refuse'].append('Lean %s %r != sidecar %r' % (k_, top.get(k_), v_))
    grid = U.Grid.__new__(U.Grid)              # only h and x are needed by Kernel; avoid rebuilding tables
    grid.h = U.PI / J
    kern_ref = U.Kernel(L1, L0, rungs, mu, tau, grid) if L0 is not None else U.Kernel(L1)
    vref, slack = [], []
    for i in range(n):
        A, B = nodes[i] * grid.h, nodes[i + 1] * grid.h
        if A >= U.PI / 2:
            v = mp.mpf(1)
            bb = U.TWO_P
        else:
            v = kern_ref.band_inf(A, B)
            bb = U.lo_int(v) if v != 1 else U.TWO_P
        if bb != b[i]:
            out['refuse'].append('b[%d] %d != reference rounding %d' % (i, b[i], bb))
        vref.append(v)
        slack.append(float(v * U.TWO_P - b[i]))
    out['slack_b'] = slack
    out['exact1'] = [v == 1 for v in vref]           # b_i = 2^40 with ZERO slack: the band rule's value is exactly 1
    # ---- exact constants (integers / fractions on the shipped table)
    tp = 1 << 40
    exact = []
    if L0 is not None:
        k_less = cls.k_less(L0)
        mus = mu + [Fraction(0)]
        tot = sum(tau[r] * (mus[r] - mus[r + 1]) * min(Fraction(tp), k_less * Fraction(cbar[rungs[r]][1]))
                  for r in range(len(rungs)))
        ch = int(math.ceil(tot)) + U.ULP
    else:
        ch = 0
    exact.append(('charge', ch == sc['charge']))
    exact.append(('target', U.target_int(sc['charge']) == sc['target']))
    exact.append(('deltaHi', U.delta_hi(b, g) == sc['deltaHi']))
    m0, js = nodes[0], sc['js']
    exact.append(('js', all(cbar[m0 + j][1] <= m * cbar[m0][0] for j in range(1, js + 1))
                  and m * cbar[m0][1] <= cbar[m0 + js + 2][0]))
    bo = []
    for i in range(n + 1):
        q = nodes[i]
        kC = m * cbar[q][1]
        if kC < tp:
            Mi = sc['M'][i]
            bo.append(Mi >= q and cbar[Mi][0] >= kC)
    exact.append(('boole_M', all(bo)))
    out['exact'] = exact

    # which i rely on theta_0 (the c_i that Boole does not certify; the i >= 1 outside D that Boole does not exclude)
    need_theta_c, need_theta_D = [], []
    for i in range(n + 1):
        q = nodes[i]
        kC = m * cbar[q][1]
        boole_ok = kC < tp and sc['c'][i] >= sc['M'][i] - q
        if sc['c'][i] < J and not boole_ok:
            need_theta_c.append(i)
        if i >= 1 and not sc['inD'][i] and not kC < tp:
            need_theta_D.append(i)
    # g windows (row_structure)
    half = J // 2
    gtop = []
    for i in range(n + 1):
        t_ = min(m0 + js + 2, half) if i == 0 else min(nodes[i] + sc['c'][i], half)
        t_ = max(t_, nodes[i]) if i else t_
        gtop.append(nodes[i] if nodes[i] >= half else t_)

    res = {}
    for (key, p, hyp, wd) in SETTINGS:
        ctx = Ctx(p, hyp, wd)
        sc_ = ctx.SC
        ks = KernSim(ctx, J, sc_, L1, L0, rungs, mu, tau)
        sh = p - 40
        r = {}
        # b_i
        fails, margins, plant_acc, plant_valid_bad = 0, [], 0, 0
        for i in range(n):
            lo = ks.band_lo(nodes[i], nodes[i + 1])
            if lo is None:
                fails += 1
                margins.append(None)
                continue
            mg = Fraction(lo, 1 << sh) - b[i] if sh >= 0 else None
            margins.append(float(mg))
            if b[i] << sh > lo:
                fails += 1
            # orientation gate: a constant false by < 1 ulp (v < b' = floor(v 2^40) + 1) must be rejected
            if vref[i] != 1 and nodes[i] * 2 < J:
                bf = int(mp.floor(vref[i] * U.TWO_P)) + 1
                if (bf << sh) <= lo:
                    plant_acc += 1
            if ((b[i] - 1000) << sh) > lo and (b[i] << sh) <= lo:
                plant_valid_bad += 1
        r['b_fail'], r['b_margin'] = fails, margins
        r['plant_false_accepted'], r['plant_valid_rejected'] = plant_acc, plant_valid_bad
        # tan a_R >= c
        if rungs:
            S, C = sc_(J, rungs[-1])
            lhs = mul(p, ks.cI, C)
            r['rung_ok'] = lhs[1] <= S[0] and 2 * rungs[-1] < J
            r['rung_margin'] = float(Fraction(S[0] - lhs[1], 1 << sh)) if sh >= 0 else None
        else:
            r['rung_ok'], r['rung_margin'] = True, None
        # theta_0
        tI = ctx.tI(L1)
        Cq = sc_(J, sc['q_theta'])[1]
        r['qtheta_ok'] = tI[1] <= Cq[0]
        r['qtheta_margin'] = float(Fraction(Cq[0] - tI[1], 1 << sh))
        thc = [sc_(J, nodes[i])[1][0] - tI[1] for i in need_theta_c]
        thd = [sc_(J, nodes[i])[1][0] - tI[1] for i in need_theta_D]
        r['theta_c_fail'] = sum(1 for v in thc if v <= 0)
        r['theta_D_fail'] = sum(1 for v in thd if v <= 0)
        r['theta_min_margin'] = float(Fraction(min(thc + thd), 1 << sh)) if (thc + thd) else None
        r['theta_n'] = len(thc) + len(thd)
        # g_i
        gf, gmin = 0, None
        hI = divNat(piI(p), J)
        for i in range(n + 1):
            mult = 2 if i == 0 else 1
            S = sc_(J, gtop[i])[0]
            if S[0] < 0:
                S = (0, S[1])     # sin >= 0 on [0, pi]; Lean: sin^3 at a grid point <= pi/2, lo clamp is a proof step
            G = mul(p, mul(p, ofRat(p, 3 * mult, 4), hI), pow_(p, S, 3))
            mg = Fraction((g[i] << sh) - G[1], 1 << sh)
            gmin = mg if gmin is None or mg < gmin else gmin
            if G[1] > (g[i] << sh):
                gf += 1
        r['g_fail'], r['g_min_margin'] = gf, float(gmin)
        # s: panel lower sum
        sl = s_lower(ctx, ks, J, m0, m, len(rungs), NSEG)
        if sl is None:
            r['s_ok'], r['s_margin'] = False, None
        else:
            r['s_ok'] = (sc['s'] << sh) <= sl
            r['s_margin'] = float(Fraction(sl, 1 << sh) - sc['s'])
        res[key] = r
    out['res'] = res
    return out


def table_check(args):
    """gridCheck of one family table at precision pp (halved to 40): count of entries NOT certified, least margin."""
    J, cbar, pp, hyp = args
    global TAB64, TAB96
    if TAB64 is None:
        TAB64 = parse_tab()
        TAB96 = build_tab96()
    bad, mmin = 0, None
    for q in range(J + 1):
        X = gridX(pp, J, q)
        S, C = sinCosTab(pp, X, 2, hyp)
        E = clamp01(halve(capEncl5(pp, C), pp - 40))
        g = cbar[q]
        ok = g[0] <= E[0] and E[1] <= g[1]
        if not ok:
            bad += 1
        mg = min(E[0] - g[0], g[1] - E[1])
        if 0 < q < J:                                  # Cbar[0], Cbar[J] are clamped to the exact ends (margin 0)
            mmin = mg if mmin is None or mg < mmin else mmin
    return J, pp, hyp, bad, mmin


# ---------------------------------------------------------------- auxiliary measurements (--aux) ----------------
AUX_NSEG = [256, 512, 1024, 2048, 4096]


def aux_row(args):
    """At p = 48: Lean's panel lower sum with fewer panels against the shipped s (a coarser lower sum is still a valid
    lower sum, phi being non-decreasing on [0, x_0]; it is SMALLER, so it may fail)."""
    rec, cbar = args
    global TAB64, TAB96
    if TAB64 is None:
        TAB64 = parse_tab()
        TAB96 = build_tab96()
    sc, cls = row_meta(rec)
    J, nodes = sc['J'], sc['nodes']
    L1 = Fraction(sc['L1'])
    L0 = None if sc['L0'] is None else Fraction(sc['L0'])
    rungs = list(sc['rungs'])
    ctx = Ctx(48, False)
    ks = KernSim(ctx, J, ctx.SC, L1, L0, rungs, [Fraction(v) for v in sc['mu']], [Fraction(v) for v in sc['tau']])
    out = {}
    for ns in AUX_NSEG:
        sl = s_lower(ctx, ks, J, nodes[0], cls.m, len(rungs), ns)
        out[ns] = None if sl is None else float(Fraction(sl, 1 << 8) - sc['s'])
    return rec['name'], out


OPS = {}


def _counted(name, f):
    def g(*a, **k):
        OPS[name] = OPS.get(name, 0) + 1
        return f(*a, **k)
    return g


def op_counts(rec):
    """DI operations per sinCosTab, per Kern evaluation (by R) and per s check, at p = 48 (interpreter counts of the
    mirrored functions; the kernel cost of each kind is NOT measured here)."""
    global TAB64, TAB96
    if TAB64 is None:
        TAB64 = parse_tab()
        TAB96 = build_tab96()
    names = ['mul', 'divPos', 'divNat', 'halve', 'add', 'sub', 'minI', 'maxI', 'ofRat', 'ofInt', 'sqrtNN', 'piI']
    orig = {n: globals()[n] for n in names}
    for n in names:
        globals()[n] = _counted(n, orig[n])
    try:
        res = []
        sc, cls = row_meta(rec)
        J = sc['J']
        L1 = Fraction(sc['L1'])
        L0 = None if sc['L0'] is None else Fraction(sc['L0'])
        rungs = list(sc['rungs'])
        ctx = Ctx(48, False)
        OPS.clear()
        sinCosTab(48, gridX(48, J, J // 6), 2)
        res.append(('one gridX + sinCosTab', dict(OPS)))
        ks = KernSim(ctx, J, ctx.SC, L1, L0, rungs, [Fraction(v) for v in sc['mu']], [Fraction(v) for v in sc['tau']])
        ctx.SC(J, J // 6)
        OPS.clear()
        ks.kern(J // 6)
        res.append(('one Kern (trig cached), R = %d' % len(rungs), dict(OPS)))
        OPS.clear()
        s_lower(ctx, ks, J, sc['nodes'][0], cls.m, len(rungs), NSEG)
        res.append(('one s check, NSEG = %d, R = %d' % (NSEG, len(rungs)), dict(OPS)))
        return res
    finally:
        for n in names:
            globals()[n] = orig[n]


def table_audit(J, cbar):
    """Interior entries of a family table at p' = 48 with ZERO margin: are they all clamp cases (Cbar.lo = 0)?"""
    zero, clamp = 0, 0
    for q in range(1, J):
        S, C = sinCosTab(48, gridX(48, J, q), 2)
        E = clamp01(halve(capEncl5(48, C), 8))
        g = cbar[q]
        if min(E[0] - g[0], g[1] - E[1]) == 0:
            zero += 1
            clamp += (g[0] == 0 and E[0] == 0) or (g[1] == 1 << 40 and E[1] == 1 << 40)
    return zero, clamp


def aux_main(recs, fams, workers, path):
    global TAB64, TAB96
    TAB64 = parse_tab()
    TAB96 = build_tab96()
    L = ['# leancsim_precision.py --aux CONTENT-HASH %s; %d rows; p = 48 held for every line below' % (content_hash(), len(recs))]
    L.append('## s with fewer panels at p = 48: rows failing / %d, worst margin (units of 2^-40); TESTED: shipped s * 2^8 '
             '<= lo(Lean lower sum with N panels)' % len(recs))
    with Pool(workers) as pool:
        rr = pool.map(aux_row, [(r, fams[r['fam']]) for r in recs], chunksize=1)
    for ns in AUX_NSEG:
        v = [o[ns] for _, o in rr]
        bad = sum(1 for x in v if x is None or x < 0)
        L.append('  N = %5d: FAIL %3d, worst margin %s' % (ns, bad, '%.1f' % min(x for x in v if x is not None)))
    L.append('## DI operation counts (interpreter calls of the mirrored functions, p = 48)')
    seen = set()
    for r in recs:
        R = len(json.load(open(os.path.join(REPO, r['sidecar'])))['rungs'])
        if R in seen:
            continue
        seen.add(R)
        for what, ops in op_counts(r):
            L.append('  %s (%s): %s' % (what, r['name'], ', '.join('%s %d' % kv for kv in sorted(ops.items()))))
    L.append('## family tables at p\' = 48: interior entries with ZERO margin, and how many of them are clamp cases '
             '(Cbar.lo = 0 = clamped E.lo, or Cbar.hi = 2^40 = clamped E.hi)')
    for fam, cb in sorted(fams.items()):
        z, c = table_audit(len(cb) - 1, cb)
        L.append('  %s: zero-margin %d, clamp %d' % (fam, z, c))
    open(path, 'w').write('\n'.join(L) + '\n')
    print('\n'.join(L))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--only', action='append')
    ap.add_argument('--workers', type=int, default=6)
    ap.add_argument('--out', required=True)
    ap.add_argument('--json', required=True)
    ap.add_argument('--aux', help='run the auxiliary measurements instead, writing this file')
    a = ap.parse_args()
    recs = []
    for pth in sorted(glob.glob(os.path.join(HERE, 'rows', '_rows', 'R_*.json'))):
        if pth.endswith('.refused.json'):
            continue
        r = json.load(open(pth))
        if r['source'] != 'uni5' or r['name'] in SUPERSEDED:
            continue
        if a.only and r['name'] not in a.only:
            continue
        recs.append(r)
    fams = {}
    for r in recs:
        if r['fam'] not in fams:
            fams[r['fam']] = fam_cbar(os.path.join(REPO, r['fam_module']))
    if a.aux:
        aux_main(recs, fams, a.workers, a.aux)
        return
    H = content_hash()
    with Pool(a.workers) as pool:
        tjobs = []
        for fam, cb in sorted(fams.items()):
            J = len(cb) - 1
            for pp in [48] + PS:
                tjobs.append((J, cb, pp, False))
            tjobs.append((J, cb, 80, True))
        tabres = pool.map(table_check, tjobs, chunksize=1)
        rows = pool.map(sim_row, [(r, fams[r['fam']]) for r in recs], chunksize=1)
    json.dump({'hash': H, 'rows': rows, 'tables': tabres}, open(a.json, 'w'))
    report(H, recs, rows, tabres, a.out, sorted(set(fams)))


def report(H, recs, rows, tabres, path, famnames):
    L = []
    w = L.append
    w('# leancsim_precision.py CONTENT-HASH %s (over leancsim_precision.py + uni5_engine.py + SausageLean/Cert/Fast.lean)' % H)
    w('# rows: %d uni5 A = EMPTY rows (queue_rows.py selection); families: %s' % (len(recs), ', '.join(famnames)))
    w('# HELD (not varied): sinCosTab term pairs m = 2; table Fast.tab (404 nodes at 2^64); piI 20 digits; NSEG = %d; '
      'd = 5; shipped scale 40; p = 80* = hypothetical 2^96 table; 48w4 = p 48 with every sin/cos enclosure widened outward by 4 units of 2^-48 (a shipped-table design); wRad drops csc for 4q <= J' % NSEG)
    w('# TESTED INEQUALITY, IN WORDS: a lower constant (b_i, s) PASSES at p when (constant * 2^(p-40)) <= lo(simulated '
      'enclosure); an upper constant (g_i) when hi(enclosure) <= constant * 2^(p-40); theta/rung facts as stated in the '
      'docstring.  Margins are in units of 2^-40; a negative margin is a FAIL.')
    refused = [(r['name'], r['refuse']) for r in rows if r['refuse']]
    w('# IDENTITY GATES: Lean BandBar literals == sidecar, js/sL/deltaHi/target == sidecar, b_i == lo_int(reference): '
      '%s' % ('ALL PASS over %d rows, %d bands' % (len(rows), sum(r['n'] for r in rows)) if not refused
              else 'REFUSED %d rows: %r' % (len(refused), refused[:5])))
    exf = {}
    for r in rows:
        for k, ok in r['exact']:
            exf[k] = exf.get(k, 0) + (0 if ok else 1)
    w('# EXACT constants re-derived (failures / %d rows): %s' % (len(rows), ', '.join('%s %d' % kv for kv in exf.items())))
    allsl = [s for r in rows for s in r['slack_b']]
    w('# shipped slack of b_i above the true band infimum (units of 2^-40): min %.4f, max %.4f over %d bands'
      % (min(allsl), max(allsl), len(allsl)))
    w('')
    w('## grid tables (gridCheck: Cbar[q] contains clamp01(halve(capEnclOf(p\'), p\' - 40))), entries NOT certified / least margin (units 2^-40)')
    for (J, pp, hyp, bad, mmin) in tabres:
        w('  J %5d  p\' %-3s  not certified %5d / %d   least margin %s' % (J, '80*' if hyp else pp, bad, J + 1, mmin))
    w('')
    w('## per p: failure counts over all rows (constant count in brackets) and the worst margin (units of 2^-40)')
    keys = [k for (k, _, _, _) in SETTINGS]
    nb = sum(r['n'] for r in rows)
    for k in keys:
        R = [r['res'][k] for r in rows]
        bm = [x for row in rows for i, x in enumerate(row['res'][k]['b_margin']) if x is not None and not row['exact1'][i]]
        e1 = [(x is not None and x >= 0) for row in rows for i, x in enumerate(row['res'][k]['b_margin'])
              if row['exact1'][i]]
        bnone = sum(1 for r in R for x in r['b_margin'] if x is None)
        sm = [r['s_margin'] for r in R if r['s_margin'] is not None]
        gm = [r['g_min_margin'] for r in R]
        thm = [r['theta_min_margin'] for r in R if r['theta_min_margin'] is not None]
        rm = [r['rung_margin'] for r in R if r['rung_margin'] is not None]
        qm = [r['qtheta_margin'] for r in R]
        w('p = %-3s  b_i FAIL %6d [%d] (unformable %d), worst margin %s | s FAIL %3d [%d], worst %s | g_i FAIL %d, worst %s'
          % (k, sum(r['b_fail'] for r in R), nb, bnone, ('%.4f' % min(bm)) if bm else 'n/a',
             sum(1 for r in R if not r['s_ok']), len(R), ('%.1f' % min(sm)) if sm else 'n/a',
             sum(r['g_fail'] for r in R), '%.4f' % min(gm)))
        w('         bands with value exactly 1 (b = 2^40, zero slack; Lean needs lo(Kern(x_i)) >= 1 and Kern(pi/2) = 1 '
          'exactly): %d, certified %d' % (len(e1), sum(e1)))
        w('         q_theta FAIL %d [%d], worst %.4f | theta c_i/inD FAIL %d/%d [%d uses], worst %s | rung tan a_R >= c FAIL %d [%d], worst %s'
          % (sum(1 for r in R if not r['qtheta_ok']), len(R), min(qm),
             sum(r['theta_c_fail'] for r in R), sum(r['theta_D_fail'] for r in R), sum(r['theta_n'] for r in R),
             ('%.4f' % min(thm)) if thm else 'n/a',
             sum(1 for r in R if not r['rung_ok']), sum(1 for r in rows if r['R']), ('%.4f' % min(rm)) if rm else 'n/a'))
        w('         ORIENTATION GATE: planted b\' = floor(v 2^40) + 1 (false by < 1 ulp) ACCEPTED %d times (must be 0); '
          'planted b - 1000 rejected where b passes: %d (must be 0)'
          % (sum(r['plant_false_accepted'] for r in R), sum(r['plant_valid_rejected'] for r in R)))
    w('')
    w('## enclosure error of the b_i check: (true v - simulated lo) in units of 2^-40, i.e. slack - margin, quantiles')
    for k in keys:
        errs = sorted(r['slack_b'][i] - r['res'][k]['b_margin'][i] for r in rows for i in range(r['n'])
                      if r['res'][k]['b_margin'][i] is not None and not r['exact1'][i])
        if errs:
            q = lambda f: errs[min(len(errs) - 1, int(f * len(errs)))]
            w('  p = %-3s  median %.4g  p99 %.4g  max %.4g  (n = %d)' % (k, q(0.5), q(0.99), errs[-1], len(errs)))
    w('')
    w('## worst 10 b_i at p = 48, value != 1 (row, band, slack, margin)')
    wl = sorted(((r['res']['48']['b_margin'][i], r['name'], i, r['slack_b'][i]) for r in rows for i in range(r['n'])
                 if r['res']['48']['b_margin'][i] is not None and not r['exact1'][i]))[:10]
    for (mg, nm, i, sl) in wl:
        w('  %s band %d: slack %.4f, margin %.4f' % (nm, i, sl, mg))
    w('')
    w('## rows failing b_i at p = 40 (first 20 of %d)' % sum(1 for r in rows if r['res']['40']['b_fail']))
    for r in [r for r in rows if r['res']['40']['b_fail']][:20]:
        w('  %s: %d / %d bands' % (r['name'], r['res']['40']['b_fail'], r['n']))
    open(path, 'w').write('\n'.join(L) + '\n')
    print('\n'.join(L))
    bad_gate = any(r['res'][k]['plant_false_accepted'] or r['res'][k]['plant_valid_rejected'] for r in rows for k in keys)
    if bad_gate:
        sys.exit('ORIENTATION GATE FAILED: the simulator accepted a false constant (or rejected a valid one): ABORT')


if __name__ == '__main__':
    main()
