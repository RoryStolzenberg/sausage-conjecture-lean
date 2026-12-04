#!/usr/bin/env python3
r"""price_reg.py -- helper cnsreg (lane censem), 2026-10-14.  STATUS: LIVE.

Phase 1 of the 10 regular d = 5 census rows (lean/plans/census.md section 9.2 item 5, section 19 U9):
re-derive the regular-simplex floor on the uniform-x grid at the EXACT class cosine, combine it with the
shipped A = EMPTY floors, re-certify the DP, price.

Per row (sidecar chain/gen5_out/rows/R_<class>_J600_s1.json):
  1. rho_bar = max over pairs of DISTINCT POSITIONS of A_types of sepCos(rho_a, rho_b) =
     (rho_a^2 + rho_b^2 - 4)/(2 rho_a rho_b), EXACT (types 0, 1 of block W have rational radii 51/25, 11/5);
  2. the uni5 grid, row structure and A = EMPTY floors recomputed by uni5_engine (READ-ONLY) and compared
     with the sidecar field by field (f_fw, f_ds, f_bf, c, M, inD, js, g): a mismatch is a REFUSAL;
  3. the shipped certificate reproduced: f = combine_floor(base, G_lo + lambda at the kept nodes) must equal
     the sidecar's f, and certify() must reproduce the sidecar's value;
  4. for each M of the ladder (multiples of J): regsimplex.Tables(5, 5, M, rho_bar), the floor at EVERY DP
     node with m_i <= J/2:  fReg_i = floor((2^64 - U_0[m_i M / J]) / 2^24)  (scale 2^40, Core.floorWalk's
     inequality fReg * 2^24 <= 2^64 - U_0[Q]); f = gen5_census.combine_floor(base, fReg) (running max,
     capped at 2^40, f_n = 2^40); a = uni5_engine.a_from_f; the DP re-certified (certify + check_cert, the
     row's kernel spec and grid kept).  lambda is NOT added (the Lean floor theorem has no lambda term).
Printed per row and M: margin (T units) and verdict, the shipped margin, the M -> 2M drift (rule 7
refinement drift), and the reduction costs (rule 13): the one-sided table width at the used nodes and the
margin with the floor replaced by the table's UPPER end (a diagnostic, not a bound); the lambda ablation
(margin with lambda added back at the gen5 kept nodes); the 'every node vs kept nodes only' ablation.
Rule 7 ruler: gen5h1's shipped G_lo (uniform-s tables at a dyadic rho' >= rho_bar, M = 16000) against my
bracket [1 - U_0[Q], 1 - L_0[Q]] at the kept nodes: G_lo must not exceed my upper end.
Orientation gate (rule 19): the verdict "value >= target" is fed a planted FALSE floor (+2^-10 at every
node <= pi/2) whose recomputed a must raise the value, and a target raised above the value must read
NOT CLEARED.

Usage: python3 -u price_reg.py [--rows W_m6_c1-4-1,...] [--Ms 1200,2400,...]
"""
import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
CENSUS = os.path.join(LEAN, 'cert-gen-census')
REPO = os.path.dirname(LEAN)
sys.path.insert(0, HERE)
sys.path.insert(0, CENSUS)
import regsimplex as R          # noqa: E402
import uni5_engine as U         # noqa: E402  READ-ONLY
import gen5_census as G5        # noqa: E402  READ-ONLY (combine_floor)

ROWS = ['W_m6_c1-4-1', 'W_m6_c2-3-1', 'W_m6_c3-2-1', 'W_m6_c4-1-1', 'W_m6_c5-0-1',
        'W_m7_c3-2-2', 'W_m7_c4-1-2', 'W_m7_c5-0-2', 'W_m8_c4-1-3', 'W_m8_c5-0-3']
TWO_P = U.TWO_P
SHIFT = R.P - R.PP


def content_hash():
    h = hashlib.sha256()
    for fn in (os.path.abspath(__file__), os.path.join(HERE, 'regsimplex.py'),
               os.path.join(CENSUS, 'uni5_engine.py'), os.path.join(CENSUS, 'gen5_census.py'),
               os.path.join(CENSUS, 'gen5_slice.py'), os.path.join(CENSUS, 'gen5h1_simplex.py')):
        with open(fn, 'rb') as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def sidecar_path(cls):
    return os.path.join(REPO, 'chain', 'gen5_out', 'rows', 'R_%s_J600_s1.json' % cls)


def parse_class(name):
    blk, m, c = name.split('_')
    return blk, int(m[1:]), tuple(int(v) for v in c[1:].split('-'))


def radius_sq(cls, t):
    return {0: Fraction(cls.L2) ** 2, 1: Fraction(cls.L3) ** 2}[t]


def rho_bar_exact(cls, A_types):
    """max over pairs of distinct positions of sepCos; refused if a type-2 point (radius 2 sqrt 2) is in A."""
    R.need(all(t in (0, 1) for t in A_types), 'A_types holds type 2: sepCos irrational')
    best = None
    for i in range(len(A_types)):
        for j in range(i + 1, len(A_types)):
            a2, b2 = radius_sq(cls, A_types[i]), radius_sq(cls, A_types[j])
            # (r^2 + r'^2 - 4) / (2 r r'), r r' rational since r, r' are
            ra = Fraction(cls.L2) if A_types[i] == 0 else Fraction(cls.L3)
            rb = Fraction(cls.L2) if A_types[j] == 0 else Fraction(cls.L3)
            v = (a2 + b2 - 4) / (2 * ra * rb)
            best = v if best is None or v > best else best
    return best


def spec_of(sc):
    if sc['L0'] is None:
        return None
    return {'L0': Fraction(sc['L0']), 'rungs': tuple(sc['rungs']), 'mu': tuple(Fraction(v) for v in sc['mu']),
            'tau': tuple(int(v) for v in sc['tau'])}


_tables = {}


def tables(rho, M):
    key = (rho, M)
    if key not in _tables:
        tb = R.Tables(5, 5, M, rho, verbose=False)
        tb.report = R.self_check(tb) + [R.check_constants(tb)]
        _tables[key] = tb
    return _tables[key]


def reg_floor(tb, g):
    """fReg over every node (0 beyond J/2), and the two-sided bracket width at the used nodes (scale 2^40)."""
    half = g.J // 2
    f, wmax, fhi = [], 0, []
    for i in range(g.n + 1):
        mi = g.m[i]
        if mi > half:
            f.append(0); fhi.append(0); continue
        R.need(mi * tb.M % g.J == 0, 'M not a multiple of J')
        Q = mi * tb.M // g.J
        lo = (TWO_P_64 - tb.U[0][Q]) >> SHIFT
        hi = (TWO_P_64 - tb.L[0][Q]) >> SHIFT
        R.need(lo * (1 << SHIFT) <= TWO_P_64 - tb.U[0][Q], 'floorWalk inequality')
        f.append(lo); fhi.append(hi)
        wmax = max(wmax, hi - lo)
    return f, fhi, wmax


TWO_P_64 = 1 << R.P


def certify_with(cls, g, stg, spec, f):
    st2 = dict(stg)
    st2['floors'] = dict(stg['floors'])
    st2['floors']['f'] = f
    st2['a'] = U.a_from_f(g, f)
    c = U.certify(cls, g, st2, spec)
    ok, why = U.check_cert(g, c['b'], c['st'], c['Pt'], c['St'], c['s'], c['deltaHi'], c['target'])
    return c, ok, why


def run_row(name, Ms, out):
    sc = json.load(open(sidecar_path(name)))
    blk, m, counts = parse_class(name)
    cls = U.Census(blk, m, counts)
    g = U.Grid(sc['J'], int(sc['grid'].split('_s')[1]), cls.gamma)
    R.need(g.name == sc['grid'] and list(g.m) == sc['nodes'], 'grid mismatch')
    stg = U.row_structure(cls, g, None)
    for key in ('f_fw', 'f_ds', 'f_bf'):
        R.need(list(stg['floors'][key]) == sc[key], '%s mismatch' % key)
    for key in ('c', 'M', 'inD', 'js', 'g', 'q_theta'):
        R.need((list(stg[key]) if isinstance(stg[key], list) else stg[key]) == sc[key], '%s mismatch' % key)
    base = stg['floors']['f']
    spec = spec_of(sc)
    fc = sc['floor_cert']
    keep = sorted(int(i) for i in fc['nodes'])
    lam = {int(i): v for i, v in fc['lambda'].items()}
    # shipped certificate reproduced
    f_cert = [0] * (g.n + 1)
    for i in keep:
        f_cert[i] = min(TWO_P, fc['nodes'][str(i)]['G_lo'] + lam[i])
    f_ship = G5.combine_floor(g, base, f_cert)
    R.need(f_ship == sc['f'], 'shipped f not reproduced')
    c0, ok0, why0 = certify_with(cls, g, stg, spec, f_ship)
    R.need(c0['value'] == sc['value'] and c0['target'] == sc['target'] and ok0, 'shipped value not reproduced')
    R.need(c0['st']['a'] == sc['a'], 'shipped a not reproduced')
    rho = rho_bar_exact(cls, fc['A_types'])
    rho_ship = Fraction(fc['regular']['rho_bar'])
    out('ROW %s n=%d kernel %s A=%s B=%s rho_bar=%s (%.9f; shipped dyadic %.9f, excess %.2e) lambda>0 at %s'
        % (name, g.n, c0['instrument'], fc['A_types'], fc['B_types'], rho, float(rho), float(rho_ship),
           float(rho_ship - rho), [i for i in keep if lam[i] > 0] or 'none'))
    out('  shipped (reproduced): margin %+.6f T value %d target %d recheck %s; kept nodes %d (stride %s)'
        % (c0['margin_T'], c0['value'], c0['target'], why0, len(keep), sc['held']['stride']))
    R.need(rho <= rho_ship, 'exact rho_bar above the shipped dyadic one')
    res = {}
    prev = None
    for M in Ms:
        tb = tables(rho, M)
        fR, fRhi, wmax = reg_floor(tb, g)
        f = G5.combine_floor(g, base, fR)
        c, ok, why = certify_with(cls, g, stg, spec, f)
        # rule 13 cost: the floor at the table's UPPER end (not a bound) -- what the width costs
        c_hi, _, _ = certify_with(cls, g, stg, spec, G5.combine_floor(g, base, fRhi))
        # lambda added back at the gen5 kept nodes
        fRl = list(fR)
        for i in keep:
            fRl[i] = min(TWO_P, fR[i] + lam[i])
        c_l, _, _ = certify_with(cls, g, stg, spec, G5.combine_floor(g, base, fRl))
        # kept nodes only
        fRk = [fR[i] if i in set(keep) else 0 for i in range(g.n + 1)]
        c_k, _, _ = certify_with(cls, g, stg, spec, G5.combine_floor(g, base, fRk))
        # rule 7 ruler: gen5h1's G_lo <= my upper end at the kept nodes (both at scale 2^40)
        over = min(fRhi[i] - fc['nodes'][str(i)]['G_lo'] for i in keep)
        mid = max(abs((fR[i] + fRhi[i]) / 2 - fc['nodes'][str(i)]['G_lo']) for i in keep) / TWO_P
        drift = ''
        if prev is not None:
            fp, cp = prev
            dmax = max(abs(a - b) for a, b in zip(fR, fp)) / TWO_P
            drift = ' | drift vs M/2: floor max %.2e, margin %+.2e T' % (dmax, c['margin_T'] - cp['margin_T'])
        nreg = sum(1 for i in range(g.n + 1) if g.m[i] <= g.J // 2)
        nwin = sum(1 for i in range(g.n + 1) if fR[i] > base[i])
        out('  M=%6d: margin %+.6f T (vs shipped %+.6f) %s recheck %s | %d nodes <= pi/2, reg floor above base at %d'
            ' | width max %.2e -> cost %.2e T | +lambda %+.2e T | kept-only %+.2e T | ruler gen5h1 G_lo <= my hi: min gap'
            ' %+d units (%s), max |mid - G_lo| %.2e%s'
            % (M, c['margin_T'], c0['margin_T'], 'CLEARS' if c['clears'] else 'NOT CLEARED', why, nreg, nwin,
               wmax / TWO_P, c_hi['margin_T'] - c['margin_T'], c_l['margin_T'] - c['margin_T'],
               c_k['margin_T'] - c['margin_T'], over, 'AGREE' if over >= 0 else 'DISAGREE', mid, drift))
        res[M] = {'margin': c['margin_T'], 'clears': bool(c['clears'] and ok), 'value': c['value'],
                  'target': c['target'], 'f': f, 'fReg': fR, 'a': c['st']['a'], 'c': c}
        prev = (fR, c)
    # orientation gate at the largest M: a planted false floor must move the value up; a raised target must refuse
    Mg = Ms[-1]
    fR = res[Mg]['fReg']
    fpl = [min(TWO_P, v + (TWO_P >> 10)) if g.m[i] <= g.J // 2 else v for i, v in enumerate(fR)]
    c_pl, _, _ = certify_with(cls, g, stg, spec, G5.combine_floor(g, base, fpl))
    cc = res[Mg]['c']
    false_target_refused = not (cc['value'] >= cc['value'] + 1)
    out('  GATE (M=%d): tested "value >= target"; planted false floor +2^-10 moved margin %+.3e T (%s); '
        'target := value + 1 reads %s' % (Mg, c_pl['margin_T'] - cc['margin_T'],
                                          'moves' if c_pl['margin_T'] > cc['margin_T'] else 'NON-DISCRIMINATING',
                                          'NOT CLEARED (gate fires)' if false_target_refused else 'CLEARS (gate DEAD)'))
    R.need(false_target_refused, 'orientation gate dead')
    return {'name': name, 'rho': rho, 'res': res, 'ship': c0['margin_T'], 'n': g.n, 'nreg': nreg, 'sc': sc,
            'g': g, 'cls': cls, 'stg': stg, 'spec': spec}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--rows', default=','.join(ROWS))
    ap.add_argument('--Ms', default='1200,2400,4800,9600,19200,38400')
    args = ap.parse_args()
    Ms = [int(v) for v in args.Ms.split(',')]
    print('# price_reg.py CONTENT-HASH %s  regsimplex %s  uni5_engine %s | HELD: d = p = 5, P = 64, PP = 40, '
          'W = 1000, PAD = 64, grid uniform in x, the shipped grid J600_s1 and kernel spec per row, lambda dropped, '
          'floor at every node m_i <= J/2 | VARIED: M in %s'
          % (content_hash(), R.content_hash(), U.content_hash(), Ms))
    print('# verdict: CLEARS iff value >= target = ceil((1 + 5e-5) T_5 2^40) + 1 + charge (uni5_engine.target_int); '
          'margin = (value - charge)/T_5/2^40 - 1')
    sys.stdout.flush()

    def out(s):
        print(s)
        sys.stdout.flush()

    summary = []
    for name in args.rows.split(','):
        summary.append(run_row(name, Ms, out))
    for (rho, M), tb in sorted(_tables.items()):
        out('TABLES rho=%s M=%d: %s' % (rho, M, ' ; '.join(tb.report)))
    out('SUMMARY (margin in T units per M; least clearing M)')
    for s in summary:
        cl = [M for M in Ms if s['res'][M]['clears']]
        out('  %-12s rho=%-10s shipped %+.6f | %s | least clearing M: %s'
            % (s['name'], s['rho'], s['ship'], ' '.join('%d:%+.6f' % (M, s['res'][M]['margin']) for M in Ms),
               cl[0] if cl else 'NONE'))
    out('DONE')


if __name__ == '__main__':
    main()
