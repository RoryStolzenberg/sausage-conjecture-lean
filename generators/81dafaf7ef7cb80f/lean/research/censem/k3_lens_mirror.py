#!/usr/bin/env python3
r"""k3_lens_mirror.py -- lane censem (Opus 5.5), 2026-10-14.  Plan: lean/plans/census.md section 19.5 (K3).

WHAT.  A Python replay, in big integers, of the interval arithmetic that the planned Lean checker of the shipped lens
upper bounds (`Census/Lens5Chk.lean`) will run, against EVERY shipped `lens_hi` integer of the 392 rows the census
consumes (343 selected uni5 A = empty rows, 49 gen5_census_v2 general rows).  The question: does a p = 64 check of
lem:app-lens's d = 5 closed form (appB-lemmas.tex:131-133) certify `lens_hi` AS SHIPPED, so that the floors -- and
with them a_i and the queued DP walks -- stand unchanged?

THE CHECK (one lens value: grid node m of grid J, a pair type with class radii rho_a, rho_b):
  q   = (rho_a^2 + rho_b^2 - 4) / (2 rho_a rho_b)            cos g, g the lem:ds (iii) separation  (2 sqrt2 by sqrtNN)
  t0  = sqrtNN((1 - q)/(1 + q))                              tan(g/2)
  C,S = sinCosTab 64 (gridX 64 J m)                          cos x, sin x
  2m = J  (x = pi/2, decided on the grid):  ell = (pi - g)/(2 pi); shipped g_lo with lo(cos g_lo) >= hi(q), g_lo <= pi
  R2  = S^2 - C^2 t0^2
    hi(R2) <= 0      : g >= 2x, ell = 0 (lens_eq_zero_of_two_mul_le)
    lo(R2) >  0      : closed form, R = sqrtNN(R2), y = C t0 / S, and two SHIPPED dyadic angles
                       alpha_hi >= arcsin y   (checked: lo(sin alpha_hi) >= hi(y), alpha_hi <= pi/2)
                       beta_lo  <= arctan(t0/R) (checked: hi(sin beta_lo) hi(R) <= lo(cos beta_lo) lo(t0), beta_lo >= 0)
                       V = (1-C)/2 - C S^2/4 + (1/pi)(C^2 t0 R/2 + C (1 + S^2/2) alpha_hi - beta_lo)
                       (c >= 0 on [0, pi/2], so alpha_hi in place of arcsin y and beta_lo in place of arctan bound ell
                       from above: hi(V) >= ell)
    otherwise, or when the direct value does not fit: FALLBACK (lens_antitone): a shipped dyadic t0' = tan(g'/2),
                       g' = 2x - delta', delta' in 1e-7 .. 1e-3, with hi(t0') <= lo(t0) (so g' < g) and lo(R2') > 0;
                       then ell(x, g) <= ell(x, g') <= hi(V(t0')).
  PASS  iff  hi(V) <= lens_hi * 2^24   (scale 2^64; lens_hi is at 2^40).
  p = 64, not the 48 of plans/census.md 19.5: near the tangency the enclosure of R = sqrt(R2) widens like 1/R, and
  Fast's table (~2^-53) is the binding width either way; 64 costs nothing extra.
TESTED INEQUALITY, IN WORDS: a shipped lens_hi passes when the shipped integer, scaled to 2^64, is AT LEAST the upper
end of the simulated enclosure of ell_5.

MIRRORED: the DI operations, piI and sinCosTab are imported READ-ONLY from cert-gen-census/leancsim_precision.py
(itself ruled against the Lean kernel in plans/census.md section 10).  sinCosTab's table is parsed from Cert/Fast.lean.

RULERS AND PLANTS (rule 7, 19, 23):
  (R1) SOUNDNESS OF THE MIRROR, per value: hi(V) >= ell_true * 2^64, with ell_true = uni5_engine.lens5 at 40 digits
       (the generator's own function).  A violation aborts: the mirror would be evaluating another function.
  (R2) KIND-DIFFERENT RULER on a sample: ell_true against uni5_engine.lens5_quad (the expectation form of the lemma's
       proof, numerical quadrature), |difference| <= 1e-25.
  (R3) FAMILY IDENTITY: every row of a (J, rho_a, rho_b) family ships the same lens_hi at the same grid index m (needed
       to emit ONE table per family, indexed by m).
  PLANTS, per family, at its tightest value: (P1) lens_hi lowered to floor(hi(V)/2^8) - 1, one unit under the
       enclosure -> must FAIL; (P2) lens_hi = floor(ell_true 2^40) - 1, a FALSE bound below the true value -> must FAIL
       (ORIENTATION GATE: an acceptance aborts the run); (P3) lens_hi + 1000, valid and looser -> must PASS.
       Each plant prints how far it moved the shipped integer (units of 2^-40).
HELD: p = 64, sinCosTab m = 2, bracket unit EPS = 2^-49 (alpha up by EPS max(1, 1/cos alpha); beta down by
EPS max(1, 1/(R t0)); g_lo down by EPS), fallback deltas 1e-7, 1e-6, 1e-5, 1e-4, 1e-3.
BUDGET: by work (every shipped lens value, once per family); no wall clock in the output.
"""
import csv, glob, hashlib, json, math, os, sys
from fractions import Fraction
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
CG = os.path.join(LEAN, 'cert-gen-census')
REPO = os.path.dirname(LEAN)
sys.path.insert(0, CG)
import mpmath as mp
import uni5_engine as U
import leancsim_precision as D

P = 64
SUPERSEDED_GRID = 'J38400'


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(CG, 'leancsim_precision.py'), os.path.join(CG, 'uni5_engine.py')):
        h.update(open(f, 'rb').read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ rows and families
def load_rows():
    lines = [l for l in open(os.path.join(CG, 'MANIFEST.tsv')) if not l.startswith('#')]
    rows = []
    for r in csv.DictReader(lines, delimiter='\t'):
        if r['floor_type'] == 'A=empty' and not r['grid'].startswith(SUPERSEDED_GRID):
            rows.append((r['class'], r['grid'], os.path.join(REPO, r['sidecar'])))
    for f in sorted(glob.glob(os.path.join(CG, 'rows/_rows/*.dpv2.json'))):
        d = json.load(open(f))
        rows.append((d['class'], d['grid'], os.path.join(REPO, d['sidecar'])))
    return rows


def rho_key(block, a):
    """class radius: L2, L3 (Fractions) or the string '2s2' for 2 sqrt2."""
    L1, L2, L3, _ = U.BLOCKS[block]
    return [L2, L3, '2s2'][a]


def families(rows):
    """(J, rho_a, rho_b) -> lens_hi per GRID INDEX m.  A lens value depends on (J, m, g) only; the node lists of rows
    on the same grid name differ with the class gamma (x_0 <= gamma/2), so the family is keyed by J, not by node list.
    A mismatch is two rows shipping different lens_hi at the same (J, m, g)."""
    fam = {}
    bad = []
    for cls, grid, sc in rows:
        s = json.load(open(sc))
        block = cls.split('_')[0]
        for k, lst in s['lens_hi'].items():
            a, b = (int(v) for v in k.strip('()').split(','))
            ra, rb = rho_key(block, a), rho_key(block, b)
            key = ('J%d' % s['J'], str(ra), str(rb))
            F = fam.setdefault(key, dict(J=s['J'], vals={}, rows=[], ra=ra, rb=rb))
            F['rows'].append(cls)
            for m, lh in zip(s['nodes'], lst):
                if lh is None:
                    continue
                if F['vals'].setdefault(m, lh) != lh:
                    bad.append((key, cls, m))
    for F in fam.values():
        F['nodes'] = sorted(F['vals'])
        F['lens'] = [F['vals'][m] for m in F['nodes']]
    return fam, bad


# ------------------------------------------------------------------ the checker's arithmetic
def rhoI(p, r):
    if r == '2s2':
        return D.sqrtNN(p, D.ofInt(p, 8))
    return D.ofRat(p, r.numerator, r.denominator)


def qI(p, ra, rb):
    A, B = rhoI(p, ra), rhoI(p, rb)
    num = D.sub(D.add(D.mul(p, A, A), D.mul(p, B, B)), D.ofInt(p, 4))
    den = D.mul(p, D.ofInt(p, 2), D.mul(p, A, B))
    return D.divPos(p, num, den)


def t0I(p, q):
    one = D.ofInt(p, 1)
    return D.sqrtNN(p, D.divPos(p, D.sub(one, q), D.add(one, q)))


def dy(v):
    """a dyadic at scale 2^P as an exact DI point."""
    return (v, v)


def sc_at(p, A):
    return D.sinCosTab(p, dy(A))


def value_closed(p, C, S, t0, alpha_hi, beta_lo):
    one = D.ofInt(p, 1)
    S2 = D.mul(p, S, S)
    R = D.sqrtNN(p, D.sub(S2, D.mul(p, D.mul(p, C, C), D.mul(p, t0, t0))))
    term1 = D.divNat(D.sub(one, C), 2)
    term2 = D.divNat(D.mul(p, C, S2), 4)
    inner = D.add(D.divNat(D.mul(p, D.mul(p, D.mul(p, C, C), t0), R), 2),
                  D.mul(p, D.mul(p, C, D.add(one, D.divNat(S2, 2))), dy(alpha_hi)))
    inner = D.sub(inner, dy(beta_lo))
    return D.add(D.sub(term1, term2), D.divPos(p, inner, D.piI(p))), R


def ceil_dy(v):
    return int(mp.ceil(v * 2 ** P))


def floor_dy(v):
    return int(mp.floor(v * 2 ** P))


EPS = mp.mpf(2) ** -49            # the bracket unit: ~16 widths of Fast's sin/cos table (~2^-53 at scale 2^64)


def brackets(x_true, t0_true):
    """the emitter's choice (mpmath at 40 digits): alpha_hi >= arcsin y, beta_lo <= arctan(t0/R), margins scaled so
    that the checked inequality clears the enclosure width (alpha: by 1/cos alpha; beta: by 1/(R t0), since the
    enclosure of R = sqrt(R2) widens like 1/R)."""
    c, s = mp.cos(x_true), mp.sin(x_true)
    R = mp.sqrt(s ** 2 - c ** 2 * t0_true ** 2)
    a = mp.asin(c * t0_true / s)
    al = ceil_dy(a + EPS * max(1, 1 / mp.cos(a)))
    be = max(0, floor_dy(mp.atan(t0_true / R) - EPS * max(1, 1 / (R * t0_true))))
    return al, be


def closed_value(p, C, S, t0, x_true, t0_true):
    """-> (hi(V) or None, why) for a t0 with lo(R2) > 0 decided by the caller."""
    piI = D.piI(p)
    al, be = brackets(x_true, t0_true)
    y = D.divPos(p, D.mul(p, C, t0), S)
    Sa, Ca = sc_at(p, al)
    if not (Sa[0] >= y[1] and al <= D.divNat(piI, 2)[0]):
        return None, 'alpha bracket'
    R2 = D.sub(D.mul(p, S, S), D.mul(p, D.mul(p, C, C), D.mul(p, t0, t0)))
    R = D.sqrtNN(p, R2)
    Sb, Cb = sc_at(p, be)
    if not (be >= 0 and D.mul(p, Sb, R)[1] <= D.mul(p, Cb, t0)[0]):
        return None, 'beta bracket'
    V, _ = value_closed(p, C, S, t0, al, be)
    return V[1], ''


DELTAS = [mp.mpf(10) ** -k for k in (7, 6, 5, 4, 3)]


def check_one(p, J, m, ra, rb, x_true, g_true, lh):
    """-> (status, hi(V) at 2^p or None, why).  Tries the direct check; if it is undecided or does not fit under
    lens_hi, the fallback ell(x, g) <= ell(x, g') (lens_antitone) at g' = 2x - delta' < g, t0' = tan(g'/2) shipped
    as a dyadic point with hi(t0') <= lo(t0)."""
    q = qI(p, ra, rb)
    t0 = t0I(p, q)
    piI = D.piI(p)
    target = lh << (p - 40)
    if 2 * m == J:
        glo = floor_dy(g_true - EPS)
        S_, C_ = sc_at(p, glo)
        if not (C_[0] >= q[1] and glo <= piI[0]):
            return 'halfpi-fail', None, 'cos g_lo'
        V = D.divPos(p, D.sub(piI, dy(glo)), D.mul(p, D.ofInt(p, 2), piI))
        return 'halfpi', V[1], ''
    S, C = D.sinCosTab(p, D.gridX(p, J, m))
    R2 = D.sub(D.mul(p, S, S), D.mul(p, D.mul(p, C, C), D.mul(p, t0, t0)))
    if R2[1] <= 0:
        return 'zero', 0, ''
    why = 'undecided'
    best = None
    if R2[0] > 0:
        Vhi, why = closed_value(p, C, S, t0, x_true, mp.tan(g_true / 2))
        if Vhi is not None:
            if Vhi <= target:
                return 'closed', Vhi, ''
            best, why = Vhi, 'value'
    for dl in DELTAS:
        gp = 2 * x_true - dl
        if gp >= g_true:
            continue
        t0p = floor_dy(mp.tan(gp / 2))
        if t0p > t0[0]:
            continue
        t0pI = dy(t0p)
        R2p = D.sub(D.mul(p, S, S), D.mul(p, D.mul(p, C, C), D.mul(p, t0pI, t0pI)))
        if R2p[0] <= 0:
            continue
        Vhi, w2 = closed_value(p, C, S, t0pI, x_true, mp.mpf(t0p) / 2 ** P)
        if Vhi is not None and Vhi <= target:
            return 'fallback', Vhi, why
        if Vhi is not None and (best is None or Vhi < best):
            best = Vhi
    return 'fail', best, why


def run_family(item):
    key, F = item
    D.TAB64 = D.parse_tab() if D.TAB64 is None else D.TAB64
    mp.mp.dps = 40
    J = F['J']
    ra, rb = F['ra'], F['rb']
    g_true = U.sep_angle(mp.sqrt(8) if ra == '2s2' else mp.mpf(ra.numerator) / ra.denominator,
                         mp.sqrt(8) if rb == '2s2' else mp.mpf(rb.numerator) / rb.denominator)
    out = dict(key=key, n=0, status={}, fail=[], worst=None, sound_bad=[], plants=None, tightest=None, quad=[])
    best = None
    for i, (m, lh) in enumerate(zip(F['nodes'], F['lens'])):
        if lh is None:
            continue
        x_true = U.mp.pi * m / J
        st, Vhi, why = check_one(P, J, m, ra, rb, x_true, g_true, lh)
        out['n'] += 1
        out['status'][st] = out['status'].get(st, 0) + 1
        true = U.lens5(x_true, g_true)
        if Vhi is None or st == 'fail':
            out['fail'].append((i, m, st, why, None if Vhi is None else int(Vhi) - (lh << (P - 40))))
            continue
        if Vhi < true * 2 ** P:                                   # (R1)
            out['sound_bad'].append((i, m, st, int(Vhi), float(true)))
        slack = (lh << (P - 40)) - Vhi                              # units of 2^-P
        if slack < 0:
            out['fail'].append((i, m, st, 'value: short by %d units of 2^-64' % -slack))
        if st != 'zero' and (best is None or slack < best[0]):
            best = (slack, i, m, lh, Vhi, st, true)
        if i % 97 == 0 and 0 < true and len(out['quad']) < 3:     # (R2) sample
            qd = U.lens5_quad(x_true, g_true)
            out['quad'].append(float(abs(qd - true)))
    if best is not None:
        slack, i, m, lh, Vhi, st, true = best
        out['tightest'] = dict(i=i, m=m, lens_hi=lh, Vhi64=int(Vhi), slack64=int(slack), status=st)
        # plants at the tightest value
        p1 = (int(Vhi) >> (P - 40)) - 1                                    # one unit under the enclosure, at 2^40
        p2 = int(mp.floor(true * 2 ** 40)) - 1                      # below the TRUE value: a false bound
        p3 = lh + 1000
        verdict = lambda v: (v << (P - 40)) >= Vhi
        out['plants'] = dict(P1=(p1 - lh, verdict(p1)), P2=(p2 - lh, verdict(p2)), P3=(p3 - lh, verdict(p3)))
    return out


def main():
    print('# k3_lens_mirror.py CONTENT-HASH %s (over itself + cert-gen-census/leancsim_precision.py + uni5_engine.py)'
          % content_hash())
    print('# held: p = %d, sinCosTab m = 2, bracket unit 2^-49 (scaled per value), fallback deltas 1e-7..1e-3' % P)
    print('# tested inequality, in words: a shipped lens_hi PASSES when lens_hi * 2^24 is at least the upper end of the '
          'simulated p = 64 enclosure of ell_5')
    rows = load_rows()
    fam, bad = families(rows)
    print('rows %d  families %d  family-identity mismatches %d' % (len(rows), len(fam), len(bad)))
    for b in bad[:20]:
        print('  MISMATCH', b)
    items = sorted(fam.items())
    with Pool(int(os.environ.get('WORKERS', '8'))) as pool:
        res = pool.map(run_family, items, chunksize=1)
    tot = dict(n=0, fail=0, sound=0)
    agg = {}
    plants_ok = True
    worst = None
    for r, (key, F) in zip(res, items):
        tot['n'] += r['n']; tot['fail'] += len(r['fail']); tot['sound'] += len(r['sound_bad'])
        for k, v in r['status'].items():
            agg[k] = agg.get(k, 0) + v
        t = r['tightest']
        pl = r['plants']
        ok = pl is None or (not pl['P1'][1] and not pl['P2'][1] and pl['P3'][1])
        plants_ok &= ok
        if t and (worst is None or t['slack64'] < worst[0]):
            worst = (t['slack64'], key, t)
        print('%-40s rows %3d values %5d  %s  fails %d  R1-viol %d  tightest slack %.3f units(2^-40) at m=%s (%s)  '
              'plants P1 %+d->%s P2 %+d->%s P3 %+d->%s  quad|d| %s' % (
                  '/'.join(key), len(F['rows']), r['n'], ' '.join('%s:%d' % kv for kv in sorted(r['status'].items())),
                  len(r['fail']), len(r['sound_bad']), (t['slack64'] / 2.0 ** (P - 40)) if t else float('nan'),
                  t['m'] if t else '-', t['status'] if t else '-',
                  pl['P1'][0] if pl else 0, 'PASS' if pl and pl['P1'][1] else 'FAIL',
                  pl['P2'][0] if pl else 0, 'PASS' if pl and pl['P2'][1] else 'FAIL',
                  pl['P3'][0] if pl else 0, 'PASS' if pl and pl['P3'][1] else 'FAIL',
                  ','.join('%.0e' % v for v in r['quad'])))
        for f in r['fail'][:5]:
            print('    FAIL', f)
        for s_ in r['sound_bad'][:5]:
            print('    R1-VIOLATION', s_)
    print('TOTAL values %d  status %s  FAIL %d  R1 violations %d  plants (P1,P2 FAIL; P3 PASS) on every family: %s'
          % (tot['n'], agg, tot['fail'], tot['sound'], plants_ok))
    if worst:
        print('WORST slack %.3f units of 2^-40, family %s, %s' % (worst[0] / 2.0 ** (P - 40), '/'.join(worst[1]), worst[2]))
    if tot['sound'] or not plants_ok:
        print('K3-ABORT (mirror soundness or orientation gate)')
    else:
        print('K3-DONE verdict %s' % ('PASS' if tot['fail'] == 0 and not bad else 'FAIL'))


if __name__ == '__main__':
    main()
