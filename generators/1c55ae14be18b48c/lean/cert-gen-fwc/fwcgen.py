#!/usr/bin/env python3
r"""fwcgen.py -- the tables of `lem:fw-cert` (lane leanfwc, 2026-10-12).  STATUS: LIVE.

Brief: chain/mailbox/briefs/20261012-0019-leanfwc-brief.md.  Registry:
chain/registry.d/fw-cert-tcoord-tables--leanfwc.md.  Record: lean/plans/alld.md (lane H section).

WHAT.  For d in [42, 99] it builds the piece table checked by `Sausage.AllD.FWCert.FwcG`
(SausageLean/AllD/FWCertCore.lean): Riemann lower sums of Z_d B(d,k) - Z_d in s = tan x on [0, pi/4]
and t = cot x on [pi/4, pi/2), the cap C_{d-1} bounded by DPMid/Eval.lean's reduction-formula
evaluators.  Every shipped number is produced by an operation-for-operation integer MIRROR of the
Lean checker (the primitives are lean/research/leanfwfix/fw_mirror.py's, imported read-only; the
FWCertCore functions are mirrored here), and the table is emitted only if the mirror accepts every
piece and every k.

GRID.  Per part, points at scale 2^64 placed by the density sqrt(|f'|) + floor of the k = 3
integrand f (float64, scipy), N points per part.  N is a parameter; `plan` picks, per d, the least
N in a doubling ladder whose certified margin is at least FRAC of the margin at the finest rung.

VERDICT (printed per k, in words): "1.1421 * 2d/(d-1) <= Z_lo + k * S_k", i.e. B(d,k) >= 1.1421 T_d.
ORIENTATION GATE: every run also evaluates the k = 3 gate at a deliberately FALSE threshold just above
the certified value and ABORTS unless the mirror refuses it.

Usage:
  python3 -u fwcgen.py measure <d> [--n1 N] [--n2 N]     margins only, no file
  python3 -u fwcgen.py plan <d>[,<d>...]                  the doubling ladder, chosen N per d
  python3 -u fwcgen.py emit <d> [--n1 N] [--n2 N]        writes rows/FWCert/D<d>.lean
Work budget (rule 5): N1 + N2 pieces per d; no wall clock anywhere.
"""
import argparse, hashlib, importlib.util, math, os, sys
from fractions import Fraction

import numpy as np
from scipy.special import betainc, gammaln

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
MIRROR = os.path.join(LEAN, 'research', 'leanfwfix', 'fw_mirror.py')
_spec = importlib.util.spec_from_file_location('fw_mirror', MIRROR)
fm = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fm)

MIRRORED = [os.path.join(LEAN, 'SausageLean', *p) for p in
            (('AllD', 'FWCertCore.lean'), ('DPMid', 'Eval.lean'), ('DPMid', 'Gates.lean'),
             ('Cert', 'Dyadic.lean'), ('Cert', 'Fast.lean'), ('DPMid', 'Data.lean'))]
OUT = os.path.join(HERE, 'rows', 'FWCert')
PM = 48
ONE = 1 << 64
BSIZE = 256                      # pieces per block theorem
FRAC = 0.5                       # plan: keep >= FRAC of the finest rung's margin
LADDER = [128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768]
THRESH = Fraction(11421, 10000)  # lem:fw-cert


def content_hash():
    """sha256 (16 hex) of this file, the mirror it imports, and the Lean sources mirrored (rule 15)."""
    h = hashlib.sha256()
    for f in [os.path.abspath(__file__), MIRROR] + MIRRORED:
        with open(f, 'rb') as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------ mirror of FWCertCore.lean
def isqrt_floor(n): return math.isqrt(n) if n > 0 else 0
def isqrt_ceil(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def jsOdd(p, S2, C, k):
    r = (fm.sub(fm.ofInt(p, 1), C), fm.clamp0(S2))
    for i in range(k):
        r = (fm.divNat(fm.sub(fm.mulNatI(r[0], 2 * i + 2), fm.mul(p, r[1], C)), 2 * i + 3),
             fm.mulPos(p, r[1], fm.clamp0(S2)))
    return r


def jsEven(p, T, S, S2, C, k):
    r = (T, fm.clamp0(S))
    for i in range(k):
        r = (fm.divNat(fm.sub(fm.mulNatI(r[0], 2 * i + 1), fm.mul(p, r[1], C)), 2 * i + 2),
             fm.mulPos(p, r[1], fm.clamp0(S2)))
    return r


def jsinG(p, n, T, S, S2, C):
    return jsOdd(p, S2, C, n // 2)[0] if n % 2 == 1 else jsEven(p, T, S, S2, C, n // 2)[0]


def zEncl(d):
    """`DPMid.zEncl d` at 2^64: Jsin (d-2) 0 pi."""
    return jsinG(64, d - 2, fm.piI(64), (0, 0), (0, 0), (-ONE, -ONE))


def invCheck(p, X, V):
    return X[0] > 0 and V[0] * X[1] <= (1 << p) * (1 << p) and (1 << p) * (1 << p) <= V[1] * X[0]


def sqrtCheck(p, X, S):
    return S[0] >= 0 and S[1] >= 0 and S[0] * S[0] <= X[0] * (1 << p) and X[1] * (1 << p) <= S[1] * S[1]


def sqrt_witness(p, X):
    return (isqrt_floor(X[0] * (1 << p)), isqrt_ceil(X[1] * (1 << p)))


def invOnePlusSq(a):
    return fm.divPos(64, fm.ofInt(64, 1), fm.add(fm.ofInt(64, 1), fm.mulPos(64, (a, a), (a, a))))


def sinSqOf(z): return fm.clamp0(fm.sub(fm.ofInt(64, 1), fm.mulPos(64, z, z)))


class Tab:
    """One d: the constants of `FwcG` and the per-piece mirror."""

    def __init__(self, d):
        self.d = d
        x = fm.ofRat(64, 1, 7)
        self.tg = sqrt_witness(64, x)
        assert sqrtCheck(64, x, self.tg)
        zl = zEncl(d - 1)
        self.izl = ((1 << 128) // zl[1], -((-(1 << 128)) // zl[0]))
        assert invCheck(64, zl, self.izl)
        self.zlo = zEncl(d)[0]

    def capEnc(self, z, th, sl, sh):
        d = self.d
        if (d - 3) % 2 == 1:
            Jv = fm.jsOddP(64, sinSqOf(z), z, (d - 3) // 2)[0]
        else:
            Jv = fm.jsEvenP(64, (0, th), (sl, sh), sinSqOf(z), z, (d - 3) // 2)[0]
        return fm.mul(64, Jv, self.izl)

    def capSide(self, z, th, sl, sh):
        if not (0 <= z[0] and z[1] <= ONE):
            return False
        if (self.d - 3) % 2 == 1:
            return True
        return (0 <= th and th <= fm.piI(64)[0] and fm.sinCosPt(64, th)[1][1] <= z[0]
                and sqrtCheck(64, sinSqOf(z), (sl, sh)))

    def theta_witness(self, z):
        """For odd d: th >= arccos z with cos(th).hi <= z.lo (sinCosPt), and [sl, sh] ∋ sqrt(1 - z^2)."""
        if (self.d - 3) % 2 == 1:
            return 0, 0, 0
        S2 = sinSqOf(z)
        sl, sh = sqrt_witness(64, S2)
        zl = Fraction(z[0], ONE)
        th0 = math.ceil(math.acos(min(1.0, float(zl))) * ONE)
        for pad in (2 ** 12, 2 ** 16, 2 ** 20, 2 ** 24, 2 ** 28, 2 ** 32):
            th = th0 + pad
            if fm.sinCosPt(64, th)[1][1] <= z[0]:
                return th, sl, sh
        raise RuntimeError('no theta witness at z.lo = %r' % z[0])

    def p1(self, b, b2):
        """Piece [b, b2] of the s part. Returns the shipped tuple (w, u, rl, rh, th, sl, sh)."""
        d = self.d
        Y = invOnePlusSq(b)
        rl, rh = sqrt_witness(64, Y)
        P = fm.powSqP(64, (rl, rh), 8, d)
        G = fm.mulPos(64, fm.mulPos(64, fm.powSqP(64, (b, b), 8, d - 2), fm.clamp0(fm.sub(fm.ofInt(64, 1), P))),
                      (b2 - b, b2 - b))
        w = fm.halve(G, 16)[0]
        z = fm.divPos(64, self.tg, (b2, b2))
        if ONE <= z[0]:
            return (w, 0, rl, rh, 0, 0, 0)
        th, sl, sh = self.theta_witness(z)
        u = fm.halve(self.capEnc(z, th, sl, sh), 16)[1]
        return (w, u, rl, rh, th, sl, sh)

    def p2(self, a, a2):
        d = self.d
        Y = invOnePlusSq(a)
        rl, rh = sqrt_witness(64, Y)
        P = fm.powSqP(64, (rl, rh), 8, d)
        G = fm.mulPos(64, fm.clamp0(fm.sub(fm.ofInt(64, 1), P)), (a2 - a, a2 - a))
        w = fm.halve(G, 16)[0]
        z = fm.mulPos(64, self.tg, (a, a))
        th, sl, sh = self.theta_witness(z)
        u = fm.halve(self.capEnc(z, th, sl, sh), 16)[1]
        return (w, u, rl, rh, th, sl, sh)

    # the Boolean pieces, conjunct for conjunct (FWCertCore.p1Ok / p2Ok)
    def p1Ok(self, b, b2, w, u, rl, rh, th, sl, sh):
        d = self.d
        P = fm.powSqP(64, (rl, rh), 8, d)
        G = fm.mulPos(64, fm.mulPos(64, fm.powSqP(64, (b, b), 8, d - 2), fm.clamp0(fm.sub(fm.ofInt(64, 1), P))),
                      (b2 - b, b2 - b))
        z = fm.divPos(64, self.tg, (b2, b2))
        return (0 < b and b < b2 and b2 <= ONE and sqrtCheck(64, invOnePlusSq(b), (rl, rh)) and 0 <= w
                and w <= fm.halve(G, 16)[0] and 0 <= u
                and (ONE <= z[0] or (self.capSide(z, th, sl, sh)
                                      and fm.halve(self.capEnc(z, th, sl, sh), 16)[1] <= u)))

    def p2Ok(self, a, a2, w, u, rl, rh, th, sl, sh):
        d = self.d
        P = fm.powSqP(64, (rl, rh), 8, d)
        G = fm.mulPos(64, fm.clamp0(fm.sub(fm.ofInt(64, 1), P)), (a2 - a, a2 - a))
        z = fm.mulPos(64, self.tg, (a, a))
        return (0 < a and a < a2 and a2 <= ONE and sqrtCheck(64, invOnePlusSq(a), (rl, rh)) and 0 <= w
                and w <= fm.halve(G, 16)[0] and self.capSide(z, th, sl, sh)
                and fm.halve(self.capEnc(z, th, sl, sh), 16)[1] <= u)


def sumK(k, ws, us):
    tp = 1 << PM
    return sum(w * max(0, tp - (k - 1) * u) for w, u in zip(ws, us))


def kgate(d, zlo, k, s1, s2, thresh=THRESH):
    """FWCertCore.kOk at threshold `thresh` (11421/10000 in the Lean gate)."""
    tp2 = (1 << PM) * (1 << PM)
    lhs = thresh.numerator * (2 * d) * (tp2 * ONE)
    rhs = thresh.denominator * (d - 1) * (zlo * tp2 + k * (s1 + s2) * ONE)
    return lhs <= rhs


def certified_ratio(d, zlo, k, s1, s2):
    """The certified lower bound of B(d,k)/T_d: (Z_lo + k S_k) (d-1)/(2d) at exact scale."""
    tp2 = (1 << PM) * (1 << PM)
    zb = Fraction(zlo, ONE) + Fraction(k * (s1 + s2), tp2)
    return zb * Fraction(d - 1, 2 * d)


# ------------------------------------------------------------ the grid (float64 design, exact ints)
S7 = math.sqrt(7.0)


def _Carc(n, z):
    z = np.clip(z, 0, 1)
    return 0.5 * betainc((n - 1) / 2, 0.5, 1 - z * z)


def _f1(d, s, k=3):
    with np.errstate(divide='ignore'):
        z = np.where(s > 0, 1 / (S7 * np.maximum(s, 1e-300)), 1.0)
    U = np.where(z >= 1, 0.0, _Carc(d - 1, z))
    return s ** (d - 2) * (1 - (1 + s * s) ** (-d / 2)) * np.maximum(0, 1 - (k - 1) * U)


def _f2(d, t, k=3):
    return (1 - (1 + t * t) ** (-d / 2)) * np.maximum(0, 1 - (k - 1) * _Carc(d - 1, t / S7))


def grid(fun, N, fine=400_000):
    """N + 1 points 0 = x_0 < ... < x_N = 1 by the density sqrt|f'| + 5% of its mean, as ints at 2^64."""
    x = np.linspace(0, 1, fine + 1)
    y = fun(x)
    g = np.sqrt(np.abs(np.gradient(y, x)))
    dens = g + 0.05 * g.mean()
    c = np.concatenate([[0], np.cumsum((dens[1:] + dens[:-1]) / 2 * np.diff(x))])
    c /= c[-1]
    xs = np.interp(np.linspace(0, 1, N + 1), c, x)
    pts = sorted(set(int(round(v * 2 ** 40)) << 24 for v in xs[1:-1]))  # dyadic 2^-40, as 2^64 ints
    pts = [p for p in pts if 0 < p < ONE] + [ONE]
    return pts


def build(d, n1, n2):
    T = Tab(d)
    P1 = grid(lambda s: _f1(d, s), n1)
    P2 = grid(lambda t: _f2(d, t), n2)
    # keep the s points off the z = 1 boundary: z's enclosure must not straddle 2^64
    P1b = []
    for b in P1:
        z = fm.divPos(64, T.tg, (b, b))
        while z[0] < ONE < z[1]:
            b += 1 << 24
            z = fm.divPos(64, T.tg, (b, b))
        P1b.append(b)
    P1 = sorted(set(P1b))
    D1 = [T.p1(P1[i], P1[i + 1]) for i in range(len(P1) - 1)]
    D2 = [T.p2(P2[i], P2[i + 1]) for i in range(len(P2) - 1)]
    bad1 = [i for i in range(len(D1)) if not T.p1Ok(P1[i], P1[i + 1], *D1[i])]
    bad2 = [i for i in range(len(D2)) if not T.p2Ok(P2[i], P2[i + 1], *D2[i])]
    if bad1 or bad2:
        raise RuntimeError('mirror refuses pieces: s %r, t %r' % (bad1[:5], bad2[:5]))
    return T, P1, D1, P2, D2


def margins(T, D1, D2):
    d = T.d
    w1, u1 = [x[0] for x in D1], [x[1] for x in D1]
    w2, u2 = [x[0] for x in D2], [x[1] for x in D2]
    out = []
    for k in range(3, d + 1):
        s1, s2 = sumK(k, w1, u1), sumK(k, w2, u2)
        ok = kgate(d, T.zlo, k, s1, s2)
        r = certified_ratio(d, T.zlo, k, s1, s2)
        out.append((k, ok, r, s1, s2))
    return out


def orientation_gate(T, out):
    """Feed the k-gate a FALSE threshold just above the least certified ratio; it must refuse."""
    k, ok, r, s1, s2 = min(out, key=lambda x: x[2])
    false_t = Fraction(math.ceil(float(r) * 10 ** 9) + 1, 10 ** 9)
    refused = not kgate(T.d, T.zlo, k, s1, s2, thresh=false_t)
    true_ok = kgate(T.d, T.zlo, k, s1, s2)
    if not refused:
        raise SystemExit('ORIENTATION GATE FAILED: the false bound %s at k=%d was ACCEPTED' % (false_t, k))
    return k, false_t, refused, true_ok


def held(n1, n2):
    return '|held: PM=%d, scale 2^64, grid dyadic 2^-40, density sqrt|f_3\'|+5%%, BSIZE=%d, N1=%d, N2=%d' % (
        PM, BSIZE, n1, n2)


def measure(d, n1, n2, quiet=False):
    T, P1, D1, P2, D2 = build(d, n1, n2)
    out = margins(T, D1, D2)
    k, ft, refused, _ = orientation_gate(T, out)
    worst = min(out, key=lambda x: x[2])
    allok = all(o[1] for o in out)
    if not quiet:
        print('d=%d pieces s=%d t=%d: min_k certified B/T = %.7f at k=%d (threshold 1.1421; margin %+.3e rel) '
              'all k in [3,%d] %s  [verdict: 1.1421*2d/(d-1) <= Z_lo + k*S_k]  orientation: false %s at k=%d %s %s'
              % (d, len(D1), len(D2), float(worst[2]), worst[0], float(worst[2] / THRESH - 1), d,
                 'CLEAR' if allok else 'FAIL', float(ft), k, 'REFUSED' if refused else 'ACCEPTED', held(n1, n2)),
              flush=True)
    return T, P1, D1, P2, D2, out, allok, worst


def plan(ds):
    for d in ds:
        rows = []
        for N in LADDER:
            *_, out, allok, worst = measure(d, N, N, quiet=True)
            rows.append((N, allok, float(worst[2] / THRESH - 1)))
            print('  d=%d N=%d: %s margin %+.3e' % (d, N, 'CLEAR' if allok else 'FAIL', rows[-1][2]), flush=True)
            if len(rows) >= 2 and allok and rows[-2][1] and rows[-1][2] - rows[-2][2] < 0.25 * rows[-1][2]:
                break
        best = rows[-1][2]
        pick = next(N for N, ok, m in rows if ok and m >= FRAC * best)
        print('PLAN d=%d N=%d (margin %+.3e; finest rung N=%d %+.3e)%s' % (
            d, pick, dict((N, m) for N, _, m in rows)[pick], rows[-1][0], best, held(pick, pick)), flush=True)


# ------------------------------------------------------------ emission
def ints(xs): return ' '.join(str(v) for v in xs)


def blocks(P, D):
    """Blocks of BSIZE pieces; each block's point list has one more entry and starts at the
    previous block's last point."""
    out = []
    for q0 in range(0, len(D), BSIZE):
        q1 = min(q0 + BSIZE, len(D))
        out.append((P[q0:q1 + 1], D[q0:q1]))
    return out


def emit(d, n1, n2, probe=None, probe_out=None):
    T, P1, D1, P2, D2, out, allok, worst = measure(d, n1, n2)
    if not allok:
        raise SystemExit('not emitted: some k fails')
    h = content_hash()
    B1, B2 = blocks(P1, D1), blocks(P2, D2)
    if probe is not None:
        return emit_probe(d, T, h, B1, B2, probe, probe_out)
    ns = 'Sausage.AllD.FWCert.T.D%d' % d
    L = ['import SausageLean.AllD.FWCertSound', 'import SausageLean.Small.IntLit', '',
         '/-! GENERATED by the `lem:fw-cert` table generator fwcgen (CONTENT-HASH %s): the piece table of d = %d, '
         '%d pieces in s = tan x (%d blocks) and %d in t = cot x (%d blocks); least certified B(d,k)/T_d = %.7f at '
         'k = %d. Do not edit; regenerate. -/' % (h, d, len(D1), len(B1), len(D2), len(B2), float(worst[2]),
                                                 worst[0]),
         '', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '', 'namespace ' + ns, '',
         'open Sausage.AllD.FWCert', '']
    names = ('W', 'U', 'RL', 'RH', 'TH', 'SL', 'SH')
    for part, BB in (('1', B1), ('2', B2)):
        for b, (Pb, Db) in enumerate(BB):
            L.append('int_list_def P%s_%d := "%s"' % (part, b, ints(Pb)))
            for j, nm in enumerate(names):
                L.append('int_list_def %s%s_%d := "%s"' % (nm, part, b, ints(x[j] for x in Db)))

    def lst(nm, part, BB): return '[%s]' % ', '.join('%s%s_%d' % (nm, part, b) for b in range(len(BB)))
    fields = []
    for part, BB in (('1', B1), ('2', B2)):
        fields += [lst(nm, part, BB) for nm in ('P',) + names]
    L += ['', 'noncomputable def W : FwcG := ⟨%d, (%d, %d), (%d, %d), %d, %s⟩' % (
        d, T.tg[0], T.tg[1], T.izl[0], T.izl[1], T.zlo, ', '.join(fields)), '',
        'theorem head_ok : W.head = true := by decide +kernel', '']
    for part, BB in (('1', B1), ('2', B2)):
        for b in range(len(BB)):
            args = ' '.join('%s%s_%d' % (nm, part, b) for nm in ('P',) + names)
            L.append('theorem b%s_%d : W.blk%s %s = true := by decide +kernel' % (part, b, part, args))
    L.append('')
    for k in range(3, d + 1):
        L.append('theorem k%d : W.kOk %d = true := by decide +kernel' % (k, k))
    L += ['', 'theorem kAll_ok : ∀ k, 3 ≤ k → k ≤ W.d → W.kOk k = true := by',
          '  intro k hk hk\'',
          '  change k ≤ %d at hk\'' % d,
          '  interval_cases k',
          '  exacts [%s]' % ', '.join('k%d' % k for k in range(3, d + 1)), '']
    for part, BB in (('1', B1), ('2', B2)):
        L.append('theorem all%s_ok : FwcG.allBlk W.blk%s W.P%s W.W%s W.U%s W.RL%s W.RH%s W.TH%s W.SL%s W.SH%s = '
                 'true := by' % ((part,) * 10))
        L.append('  change FwcG.allBlk W.blk%s %s = true' % (
            part, ' '.join(lst(nm, part, BB) for nm in ('P',) + names)))
        for b in range(len(BB)):
            L.append('  refine FwcG.allBlk_cons.2 ⟨b%s_%d, ?_⟩' % (part, b))
        L.append('  rfl')
        L.append('')
    L += ['theorem tabCheck_ok : W.tabCheck = true := by',
          '  unfold FwcG.tabCheck',
          '  rw [head_ok, all1_ok, all2_ok]',
          '  rfl', '',
          '/-- `lem:fw-cert` at `d = %d`. -/' % d,
          'theorem fw_cert_D%d {k : ℕ} (hk : 3 ≤ k) (hk\' : k ≤ %d) : 1.1421 * T %d ≤ Bfw %d k :=' % (d, d, d, d),
          '  FwcG.fw_cert_of_check W tabCheck_ok kAll_ok rfl hk hk\'', '', 'end ' + ns, '']
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(OUT, 'D%d.lean' % d)
    tmp = path + '.tmp'
    with open(tmp, 'w') as fh:
        fh.write('\n'.join(L))
    os.replace(tmp, path)
    print('wrote %s (%d bytes, CONTENT-HASH %s)' % (path, os.path.getsize(path), h), flush=True)


def emit_probe(d, T, h, B1, B2, sel, path):
    """A COST PROBE (not a certificate): the data of the selected blocks and their block theorems
    only, importing the checker alone. `sel` = list of (part, block)."""
    names = ('W', 'U', 'RL', 'RH', 'TH', 'SL', 'SH')
    L = ['import SausageLean.AllD.FWCertCore', 'import SausageLean.Small.IntLit', '',
         '/-! COST PROBE from fwcgen (CONTENT-HASH %s), d = %d, blocks %s. Not a certificate. -/' % (h, d, sel),
         '', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
         'namespace Sausage.AllD.FWCert.Probe.D%d' % d, '', 'open Sausage.AllD.FWCert', '']
    for part, b in sel:
        Pb, Db = (B1 if part == '1' else B2)[b]
        L.append('int_list_def P%s_%d := "%s"' % (part, b, ints(Pb)))
        for j, nm in enumerate(names):
            L.append('int_list_def %s%s_%d := "%s"' % (nm, part, b, ints(x[j] for x in Db)))
    L += ['', 'noncomputable def W : FwcG := ⟨%d, (%d, %d), (%d, %d), %d, %s⟩' % (
        d, T.tg[0], T.tg[1], T.izl[0], T.izl[1], T.zlo, ', '.join(['[]'] * 16)), '']
    for part, b in sel:
        args = ' '.join('%s%s_%d' % (nm, part, b) for nm in ('P',) + names)
        L.append('theorem b%s_%d : W.blk%s %s = true := by decide +kernel' % (part, b, part, args))
    L += ['', 'end Sausage.AllD.FWCert.Probe.D%d' % d, '']
    with open(path, 'w') as fh:
        fh.write('\n'.join(L))
    print('wrote probe %s (%d bytes)' % (path, os.path.getsize(path)), flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['measure', 'plan', 'emit', 'hash'])
    ap.add_argument('d', nargs='?', default='42')
    ap.add_argument('--n1', type=int, default=1024)
    ap.add_argument('--n2', type=int, default=1024)
    ap.add_argument('--probe', default=None, help='part:block,... (cost probe; emit only)')
    ap.add_argument('--probe-out', default=None)
    a = ap.parse_args()
    print('# fwcgen CONTENT-HASH %s' % content_hash(), flush=True)
    ds = [int(x) for x in a.d.split(',')]
    if a.cmd == 'hash':
        return
    if a.cmd == 'plan':
        plan(ds)
        return
    for d in ds:
        if a.cmd == 'measure':
            measure(d, a.n1, a.n2)
        elif a.probe:
            sel = [tuple(x.split(':')) for x in a.probe.split(',')]
            emit(d, a.n1, a.n2, probe=[(p, int(b)) for p, b in sel], probe_out=a.probe_out)
        else:
            emit(d, a.n1, a.n2)
    print('# END', flush=True)


if __name__ == '__main__':
    main()
