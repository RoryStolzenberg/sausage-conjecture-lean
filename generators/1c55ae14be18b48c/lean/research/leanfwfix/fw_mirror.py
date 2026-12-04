#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""fw_mirror.py -- lane leanfwfix (Opus 5.5), 2026-10-10.  STATUS: LIVE.

Brief: chain/mailbox/briefs/20261010-1621-leanfwfix-brief.md.  Registry: chain/registry.d/midfw-piece-mirror--leanfwfix.md.
Record: lean/plans/dpmid.md section 8.

WHAT.  A big-integer replay, operation for operation, of the MidFW table gate `FwG.pieceOk` and the per-block walk
`FwG.blockOk` (SausageLean/DPMid/FW.lean), run on an EMITTED table file rows/MidFW/D<d>.lean.  Per piece it evaluates
every conjunct of `pieceOk` and the integer MARGIN of each inequality (positive = holds, in units of the scale the
inequality is stated at), so a failing table is located to the piece and the conjunct, and a passing one carries its
slack.

MIRRORED (Lean source -> function here; checked line by line against the Lean text at the sha this file names):
  Cert/Dyadic.lean   twoPow fdiv cdiv isub(=-) ile(<=) add sub ofInt ofRat mul divPos divNat halve pow
  Cert/Fast.lean     sinPt cosPt sinCosPt (the 404-entry table `tab`, PARSED from Fast.lean; lookup by node index,
                     which is what `Tab.find` returns: it matches on `j = i` and the caller uses the returned `j`)
  DPMid/Eval.lean    clamp0 mulPos powSqP jsOddP jsEvenP sqrtCheck
  DPMid/FW.lean      FwG.pieceOk, FwG.blockOk/pieceWalk (one sinCosPt per point, shared by adjacent pieces)
  DPMid/Data.lean    PM = 48

Usage:
  python3 -u fw_mirror.py <table.lean> [--blocks a:b] [--pieces-csv out.csv]
prints one line per failing piece and a per-table summary (counts per conjunct, min margins, worst pieces).
"""
import argparse, hashlib, os, re, sys

HERE = os.path.dirname(os.path.realpath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
FAST = os.path.join(LEAN, 'SausageLean', 'Cert', 'Fast.lean')
MIRRORED = [os.path.join(LEAN, 'SausageLean', *p) for p in
            (('Cert', 'Dyadic.lean'), ('Cert', 'Fast.lean'), ('DPMid', 'Eval.lean'), ('DPMid', 'FW.lean'),
             ('DPMid', 'Data.lean'))]
PM = 48


def content_hash():
    """sha256 (16 hex) over this file plus the Lean sources it mirrors (rule 15)."""
    h = hashlib.sha256()
    for f in [os.path.abspath(__file__)] + MIRRORED:
        with open(f, 'rb') as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ---------------------------------------------------------------- Cert/Dyadic.lean
def twoPow(p): return 1 << p
def fdiv(n, d): return n // d                 # Int `/` is ediv; every divisor here is > 0, where ediv = floor
def cdiv(n, d): return (n + d - 1) // d
def ile(a, b): return a <= b
def add(I, J): return (I[0] + J[0], I[1] + J[1])
def sub(I, J): return (I[0] - J[1], I[1] - J[0])
def ofInt(p, n): return (n * twoPow(p), n * twoPow(p))
def ofRat(p, num, den): return (fdiv(num * twoPow(p), den), cdiv(num * twoPow(p), den))


def mul(p, I, J):
    a, b, c, d = I[0] * J[0], I[0] * J[1], I[1] * J[0], I[1] * J[1]
    return (fdiv(min(min(a, b), min(c, d)), twoPow(p)), cdiv(max(max(a, b), max(c, d)), twoPow(p)))


def divPos(p, I, J):
    a, b = I[0] * twoPow(p), I[1] * twoPow(p)
    assert J[0] > 0 and J[1] > 0, 'divPos with a nonpositive divisor end: Int ediv semantics differ, not mirrored'
    return (min(min(fdiv(a, J[1]), fdiv(a, J[0])), min(fdiv(b, J[1]), fdiv(b, J[0]))),
            max(max(cdiv(a, J[1]), cdiv(a, J[0])), max(cdiv(b, J[1]), cdiv(b, J[0]))))


def divNat(I, n): return (fdiv(I[0], n), cdiv(I[1], n))
def halve(I, k): return (fdiv(I[0], twoPow(k)), cdiv(I[1], twoPow(k)))


def pow_(p, I, n):
    r = ofInt(p, 1)
    for _ in range(n):
        r = mul(p, r, I)
    return r


def piI(p):
    return (fdiv(314159265358979323846 * twoPow(p), 10 ** 20), cdiv(314159265358979323847 * twoPow(p), 10 ** 20))


# ---------------------------------------------------------------- Cert/Fast.lean
def parse_tab():
    """Fast.lean's `tab`: 404 entries j -> (sl, sh, cl, ch) at scale 2^64."""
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


TAB = parse_tab()


def trivial(p): return (-twoPow(p), twoPow(p))


def sinPt(p, t):
    if ile(0, t) and ile(t, twoPow(p)):
        u = t * t
        u2 = u * u
        pos = 362880 * twoPow(8 * p) + 3024 * u2 * twoPow(4 * p)
        neg = 60480 * u * twoPow(6 * p) + 72 * (u2 * u) * twoPow(2 * p)
        d = 362880 * twoPow(8 * p)
        return (fdiv(t * (pos - neg), d), cdiv(t * ((pos - neg) + u2 * u2), d))
    return trivial(p)


def cosPt(p, t):
    if ile(0, t) and ile(t, twoPow(p)):
        u = t * t
        u2 = u * u
        pos = 40320 * twoPow(8 * p) + 1680 * u2 * twoPow(4 * p)
        neg = 20160 * u * twoPow(6 * p) + 56 * (u2 * u) * twoPow(2 * p)
        d = 40320 * twoPow(7 * p)
        return (fdiv(pos - neg, d), cdiv((pos - neg) + u2 * u2, d))
    return trivial(p)


def sinCosPt(p, y):
    if 6 <= p and p <= 64 and 0 <= y:
        i = fdiv(y, twoPow(p - 6))
        e = TAB.get(i)
        if e is not None:
            j = i
            t = y - j * twoPow(p - 6)
            sh, ch = sinPt(p, t), cosPt(p, t)
            sn, cn = halve((e[0], e[1]), 64 - p), halve((e[2], e[3]), 64 - p)
            return add(mul(p, sn, ch), mul(p, cn, sh)), sub(mul(p, cn, ch), mul(p, sn, sh))
    return trivial(p), trivial(p)


# ---------------------------------------------------------------- DPMid/Eval.lean
def clamp0(I): return (max(I[0], 0), I[1])
def mulPos(p, I, J): return (fdiv(I[0] * J[0], twoPow(p)), cdiv(I[1] * J[1], twoPow(p)))
def mulNatI(I, n): return (I[0] * n, I[1] * n)


def powSqP(p, I, f, n):
    if f == 0:
        return pow_(p, I, n)
    if n == 0:
        return ofInt(p, 1)
    h = powSqP(p, I, f - 1, n // 2)
    h2 = mulPos(p, h, h)
    return h2 if n % 2 == 0 else mulPos(p, h2, I)


def jsOddP(p, S2, C, k):
    r = (sub(ofInt(p, 1), C), clamp0(S2))
    for i in range(k):
        r = (divNat(sub(mulNatI(r[0], 2 * i + 2), mulPos(p, r[1], C)), 2 * i + 3), mulPos(p, r[1], clamp0(S2)))
    return r


def jsEvenP(p, T, S, S2, C, k):
    r = (T, clamp0(S))
    for i in range(k):
        r = (divNat(sub(mulNatI(r[0], 2 * i + 1), mulPos(p, r[1], C)), 2 * i + 2), mulPos(p, r[1], clamp0(S2)))
    return r


def sqrtCheck_margins(p, X, S):
    """The four conjuncts of `sqrtCheck p X S` as margins (>= 0 iff the conjunct holds)."""
    return (S[0], S[1], X[0] * twoPow(p) - S[0] * S[0], S[1] * S[1] - X[1] * twoPow(p))


# ---------------------------------------------------------------- DPMid/FW.lean
class Table:
    """The FwG literal W of an emitted rows/MidFW/D<d>.lean, and its per-block lists."""

    def __init__(self, path):
        txt = open(path).read()
        self.path = path
        self.hdr_hash = (re.search(r'CONTENT-HASH ([0-9a-f]+)', txt) or [None, None])[1]
        lists = {}
        for m in re.finditer(r'^int_list_def (A|B|TH|SL|SH)(\d+) := "([^"]*)"', txt, re.M):
            lists[(m.group(1), int(m.group(2)))] = [int(v) for v in m.group(3).split()]
        m = re.search(r'noncomputable def W : Sausage\.AllD\.DPMid\.FwG := ⟨(\d+), (-?\d+), (-?\d+), (\d+), '
                      r'.*\((-?\d+), (-?\d+)\), \((-?\d+), (-?\d+)\), \((-?\d+), (-?\d+)\)⟩', txt)
        g = [int(v) for v in m.groups()]
        self.d, self.y0, self.dl, self.Q = g[0], g[1], g[2], g[3]
        self.tg, self.izd, self.izl = (g[4], g[5]), (g[6], g[7]), (g[8], g[9])
        nb = 1 + max(b for (_, b) in lists)
        self.blocks = []
        for b in range(nb):
            self.blocks.append({nm: lists[(nm, b)] for nm in ('A', 'B', 'TH', 'SL', 'SH')})
        # the block theorems' start indices, read from the file (`W.blockOk q0 A<b> ...`)
        self.starts = {int(m.group(2)): int(m.group(1))
                       for m in re.finditer(r'W\.blockOk (\d+) A(\d+) ', txt)}

    def y(self, q): return self.y0 + q * self.dl


CONJ = ('A>=0', 'A<=Aenc.lo', 'cos(yb).lo>0', 'tanb.lo>0', 'z.lo>=0', 'z.hi<=1',
        'th>=0', 'th<=pi.lo', 'cos(th).hi<=z.lo', 'sqrt.lo>=0', 'sqrt.hi>=0', 'sl^2<=S2.lo', 'S2.hi<=sh^2',
        'Benc.hi<=B')


def piece(W, SCa, SCb, A, B, th, sl, sh):
    """`FwG.pieceOk` term by term. Returns (ok, {conjunct: margin}, Benc_hi_at_PM). The odd-`d − 3` branch
    disjunct `decide ((d − 3) % 2 = 1)` short-circuits the TH/sqrt conjuncts; they are then reported as None."""
    d = W.d
    IZd, IZl, TGI = W.izd, W.izl, W.tg
    Aenc = mul(64, powSqP(64, clamp0(SCa[0]), 8, d - 2), IZd)
    tanb = divPos(64, SCb[0], SCb[1])
    z = divPos(64, TGI, tanb)
    S2 = clamp0(sub(ofInt(64, 1), mulPos(64, z, z)))
    if (d - 3) % 2 == 1:
        Jv = jsOddP(64, S2, z, (d - 3) // 2)[0]
    else:
        Jv = jsEvenP(64, (0, th), (sl, sh), S2, z, (d - 3) // 2)[0]
    Benc = mul(64, Jv, IZl)
    Ahalf = halve(Aenc, 16)
    Bhi = halve(Benc, 16)[1]
    mg = {'A>=0': A, 'A<=Aenc.lo': Ahalf[0] - A, 'cos(yb).lo>0': SCb[1][0] - 1, 'tanb.lo>0': tanb[0] - 1,
          'z.lo>=0': z[0], 'z.hi<=1': twoPow(64) - z[1]}
    if (d - 3) % 2 == 1:
        for c in CONJ[6:13]:
            mg[c] = None
    else:
        mg['th>=0'] = th
        mg['th<=pi.lo'] = piI(64)[0] - th
        mg['cos(th).hi<=z.lo'] = z[0] - sinCosPt(64, th)[1][1]
        s4 = sqrtCheck_margins(64, S2, (sl, sh))
        for c, v in zip(CONJ[9:13], s4):
            mg[c] = v
    mg['Benc.hi<=B'] = B - Bhi
    ok = all(v is None or v >= 0 for v in mg.values())
    return ok, mg, Bhi


def run_block(W, b):
    """`blockOk q0 A B TH SL SH` of block b, piece by piece (one sinCosPt per point, as `pieceWalk`)."""
    L = W.blocks[b]
    q0 = W.starts[b]
    SCa = sinCosPt(64, W.y(q0))
    out = []
    for i in range(len(L['A'])):
        q = q0 + i
        SCb = sinCosPt(64, W.y(q + 1))
        ok, mg, Bhi = piece(W, SCa, SCb, L['A'][i], L['B'][i], L['TH'][i], L['SL'][i], L['SH'][i])
        out.append((q, ok, mg, Bhi))
        SCa = SCb
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('table')
    ap.add_argument('--blocks', default=None, help='a:b (block range), default all')
    ap.add_argument('--pieces-csv', default=None)
    a = ap.parse_args()
    W = Table(a.table)
    print('# fw_mirror.py CONTENT-HASH %s (self + %s)' % (content_hash(), ' '.join(os.path.relpath(f, LEAN) for f in MIRRORED)))
    print('# table %s  d=%d Q=%d blocks=%d  table header CONTENT-HASH %s' % (os.path.relpath(a.table, LEAN), W.d, W.Q,
                                                                            len(W.blocks), W.hdr_hash))
    print('# tested, per piece: every conjunct of FwG.pieceOk; margin = (right side) - (left side), in units of the'
          ' scale the conjunct is stated at (2^-48 for A and B, 2^-64 for the rest); a conjunct HOLDS iff margin >= 0')
    lo, hi = 0, len(W.blocks)
    if a.blocks:
        lo, hi = (int(v) for v in a.blocks.split(':'))
    fails = {c: 0 for c in CONJ}
    minm = {c: None for c in CONJ}
    nP = 0
    badblocks = []
    csv = open(a.pieces_csv, 'w') if a.pieces_csv else None
    if csv:
        csv.write('d,block,q,ok,' + ','.join(CONJ) + ',Bhi\n')
    for b in range(lo, hi):
        res = run_block(W, b)
        bok = True
        for (q, ok, mg, Bhi) in res:
            nP += 1
            for c in CONJ:
                v = mg[c]
                if v is None:
                    continue
                if v < 0:
                    fails[c] += 1
                if minm[c] is None or v < minm[c][0]:
                    minm[c] = (v, q)
            if not ok:
                bok = False
                print('FAIL d=%d block=%d q=%d %s' % (W.d, b, q, ' '.join('%s:%d' % (c, mg[c]) for c in CONJ
                                                                       if mg[c] is not None and mg[c] < 0)))
            if csv:
                csv.write('%d,%d,%d,%d,%s,%d\n' % (W.d, b, q, ok, ','.join('' if mg[c] is None else str(mg[c])
                                                                         for c in CONJ), Bhi))
        if not bok:
            badblocks.append(b)
    for c in CONJ:
        if minm[c] is not None:
            print('CONJ d=%d %-18s fails=%d min_margin=%d at q=%d' % (W.d, c, fails[c], minm[c][0], minm[c][1]))
    print('SUMMARY d=%d pieces=%d blocks=%d..%d failing_blocks=%s verdict=%s' % (
        W.d, nP, lo, hi - 1, badblocks if badblocks else '[]', 'PASS' if not badblocks else 'FAIL'))


if __name__ == '__main__':
    main()
