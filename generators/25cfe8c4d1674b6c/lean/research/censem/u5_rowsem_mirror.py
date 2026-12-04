#!/usr/bin/env python3
r"""u5_rowsem_mirror.py -- lane censem (U5), 2026-10-14.  Plan: lean/plans/census.md section 19 (T5).

WHAT.  A big-integer replay of `rowSemChk` (lean/SausageLean/Census/RowChk.lean), the per-row semantic check of
the d = 5 census rows, against every row the census consumes (343 selected uni5 A = empty + 49 gen5_census_v2
general).  It extends lane leancsim's simulation (cert-gen-census/leancsim_precision.py, imported READ-ONLY for the
DI operations, sinCosTab and gridX) from the 343 uni5 rows to all 392, and to the checks leancsim did not replay
(class gamma, x_0 <= gamma/2, k C_5(gamma/2) < 1, the c_i and D decisions, j_s, charge, target, the rung fact of the
R = 0 -> R = 1 conversion, the s sum with min-of-endpoints panels).

THE CHECKS (p = 48 for every transcendental; shipped integers at 2^40 are compared after a shift of 8):
  kernel   R in {1, 2} (R = 0 rows become R = 1 with mu_1 = 0, c = c1 = L1/2, a_1 = the least grid index with
           hi(c cos a) <= lo(sin a), so Kern = w_{L1}^5 and charge = 0); tau = 1 throughout (nu = 0).
  b_i      lo of the band rule (phi_band_lower; split at pi/4; Kern = 1 for 2q >= J) >= b_i 2^8.
  s        4096 panels, panel value minI(Kern(t_j), Kern(t_{j+1})), m * sum >= s 2^8.
  gamma    the pair type (ga, gb) of least separation: present, and hi(sepCos(a, b)) <= lo(sepCos(ga, gb)) for
           every other present pair; lo(cos x_0) >= hi(cos(gamma/2)); hi(k C_5(gamma/2)) < 2^48.
  theta    lo(cos(q_theta h)) >= hi(t(L1)).
  c_i      c_i >= J - m_i, or Boole (k Cbar[m_i].hi < 2^40, k Cbar[m_i].hi <= Cbar[m_i + c_i].lo), or theta
           (lo(cos(m_i h)) > hi(t), c_i >= J - q_theta).
  D        i >= 1 outside D: k Cbar[m_i].hi < 2^40 or lo(cos(m_i h)) > hi(t); lastInD = true.
  a_i      a_i + m_i <= J, 0 <= Cbar[m_i + a_i].hi <= 2^40.
  g_i      g_i 2^8 >= hi(mult (3/4)(pi/J) sin^3(top h)), the uni5 window top.
  js       Cbar[m0 + js].hi <= k Cbar[m0].lo, k Cbar[m0].hi <= Cbar[m0 + js + 2].lo.
  Delta    |b0| g0 + sum |b_{i-1} - b_i| g_i <= deltaHi 2^40 (exact).
  charge   sum_r (mu_r - mu_{r+1}) min(2^40, k^< Cbar[a_r].hi) <= charge (exact rationals).
  target   target - charge >= ceil((1 + 5e-5)(15/8) 2^40) + 1.
PLANTS (rule 19, 23), per row: b_i + 2^20 at the tightest band must FAIL; s + 2^30 must FAIL; and the orientation of
the b check: a b_i one unit above the reference infimum floor must FAIL (leancsim's gate).
TESTED INEQUALITY, IN WORDS: a lower constant passes when the shipped integer scaled to 2^48 is at most the lower end
of the simulated enclosure; an upper constant when it is at least the upper end.
BUDGET: by work (every row once); no wall clock in the output.
REVISION (censem fork B, 2026-10-15): Kern by kernOf (fifth powers by squaring, taken once per point,
K_r^5 = max{p2^5, min{sec^5, pL^5}}) and C_5 by cap5F, as RowChk after the segment speed-up; the segment by seg_accs (8 chunks of 512 panels, each
started from sinCosTab and advanced by the rotation by t_1 at scale 2^64, C_5 differences at 2^64 halved to 2^48); output now
u5_rowsem_mirror_v2.out (the first record, u5_rowsem_mirror.out, stays as written); the 10 regular rows
(cnsreg sidecars, rows/_rows/*.dpreg.json) are added, so the scope is 402 rows.
"""
import csv, glob, hashlib, json, math, os, re, sys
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

P = 48
SH = P - 40
NSEG = 4096
TP = 1 << 40


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(CG, 'leancsim_precision.py'), os.path.join(CG, 'uni5_engine.py')):
        h.update(open(f, 'rb').read())
    return h.hexdigest()[:16]


def load_rows():
    lines = [l for l in open(os.path.join(CG, 'MANIFEST.tsv')) if not l.startswith('#')]
    rows = []
    for r in csv.DictReader(lines, delimiter='\t'):
        if r['floor_type'] == 'A=empty' and not r['grid'].startswith('J38400'):
            rows.append(dict(src='uni5', sidecar=r['sidecar'], fam=r['fam_module']))
    for f in sorted(glob.glob(os.path.join(CG, 'rows/_rows/*.dpv2.json'))):
        d = json.load(open(f))
        rows.append(dict(src='v2', sidecar=d['sidecar'], fam=d['fam_module']))
    for f in sorted(glob.glob(os.path.join(CG, 'rows/_rows/*.dpreg.json'))):
        d = json.load(open(f))
        rows.append(dict(src='reg', sidecar=d['sidecar'], fam=d['fam_module']))
    return rows


def rat(v):
    return Fraction(v)


def ofRatF(p, F):
    return D.ofRat(p, F.numerator, F.denominator)


class Row:
    def __init__(self, rec):
        s = json.load(open(os.path.join(REPO, rec['sidecar'])))
        self.s = s
        self.name = os.path.basename(rec['sidecar'])[:-5]
        mm = re.match(r'^(W|B3a|B3b)_m(\d+)_c(\d+)-(\d+)-(\d+)$', s['class'])
        self.cls = U.Census(mm.group(1), int(mm.group(2)), (int(mm.group(3)), int(mm.group(4)), int(mm.group(5))))
        self.cbar = D.fam_cbar(os.path.join(REPO, rec['fam']))
        self.J, self.nodes, self.n = s['J'], s['nodes'], s['n']
        self.k = self.cls.m
        self.L1 = rat(s['L1'])
        self.plain = s['L0'] is None
        self.L0 = self.L1 if self.plain else rat(s['L0'])
        self.tau = [rat(v) for v in s['tau']]


def sc(J, q):
    return D.sinCosTab(P, D.gridX(P, J, q), 2)


def pos(I):
    return I[0] > 0


def kern_I(row, J, q, cI, c1I, secs, mus, sqrt2, one):
    """Kern at grid point q pi / J (or None)."""
    if 2 * q >= J:
        return one
    S, C = sc(J, q)
    if not pos(C):
        return None
    pL = D.minI(D.divPos(P, cI, C), sqrt2)
    p2 = D.minI(D.divPos(P, c1I, C), sqrt2)
    if 4 * q > J:
        if not pos(S):
            return None
        cs = D.minI(D.divPos(P, one, S), sqrt2)
        pL, p2 = D.minI(pL, cs), D.minI(p2, cs)
    return kern_of(pL, p2, secs, mus)


def pow5(I):
    """RowChk.pow5: I^5 by squaring."""
    I2 = D.mul(P, I, I)
    return D.mul(P, D.mul(P, I2, I2), I)


def kern_of(pL, p2, secs, mus):
    """RowChk.kernOf: min{pL^5, min_r (max{p2^5, min{sec_r^5, pL^5}} + mu_r)}."""
    pL5, p25 = pow5(pL), pow5(p2)
    v = pL5
    for r in range(len(mus)):
        v = D.minI(v, D.add(D.maxI(p25, D.minI(pow5(secs[r]), pL5)), mus[r]))
    return v


PR = 64


def cap5P(p, C):
    """RowChk.cap5P: (2 - 3c + c c^2)/4 at scale 2^p with 3c exact."""
    return D.divNat(D.add(D.sub(D.ofInt(p, 2), (3 * C[0], 3 * C[1])), D.mul(p, C, D.mul(p, C, C))), 4)


def seg_accs(J, m0, cI, c1I, secs, mus, sqrt2):
    """RowChk.segGo m0 512 8 0 <0, 0>: per chunk w, the walk from sinCosTab at t_{512 w}, advanced by the
    rotation by t_1 at scale 2^64; Kern at 2^48 from the cosine halved by 16; the panel term
    minI(K_j, K_{j+1}) * halve(C5_{j+1} - C5_j, 16).  Returns ([acc_0 .. acc_8], ok)."""
    def scP(j):
        return D.sinCosTab(PR, D.gridX(PR, NSEG * J, m0 * j), 2)

    def kC(C):
        h = D.halve(C, 16)
        return kern_of(D.minI(D.divPos(P, cI, h), sqrt2), D.minI(D.divPos(P, c1I, h), sqrt2), secs, mus)
    step = scP(1)
    acc = (0, 0)
    accs = [acc]
    for w in range(8):
        sc = scP(w * 512)
        if not pos(D.halve(sc[1], 16)):
            return accs, False
        k, c5 = kC(sc[1]), cap5P(PR, sc[1])
        for _ in range(512):
            S, C = sc
            sc = (D.add(D.mul(PR, S, step[1]), D.mul(PR, C, step[0])),
                  D.sub(D.mul(PR, C, step[1]), D.mul(PR, S, step[0])))
            if not pos(D.halve(sc[1], 16)):
                return accs, False
            k2, c52 = kC(sc[1]), cap5P(PR, sc[1])
            acc = D.add(acc, D.mul(P, D.minI(k, k2), D.halve(D.sub(c52, c5), 16)))
            k, c5 = k2, c52
        accs.append(acc)
    return accs, True


def cap5F(C):
    """RowChk.cap5F: (2 - 3c + c c^2)/4 with 3c exact."""
    return D.divNat(D.add(D.sub(D.ofInt(P, 2), (3 * C[0], 3 * C[1])), D.mul(P, C, D.mul(P, C, C))), 4)


def check_row(rec):
    D.TAB64 = D.parse_tab() if D.TAB64 is None else D.TAB64
    mp.mp.dps = 40
    row = Row(rec)
    s, J, nodes, n, k, cbar = row.s, row.J, row.nodes, row.n, row.k, row.cbar
    fails = []
    out = dict(name=row.name, n=n, J=J)
    one, sqrt2 = D.ofInt(P, 1), D.sqrtNN(P, D.ofInt(P, 2))
    if J % 4 or len(cbar) != J + 1 or len(nodes) != n + 1 or nodes[-1] != J:
        fails.append('shape')
    if any(t != 1 for t in row.tau):
        fails.append('tau != 1')
    # ---- kernel parameters
    c1I = D.ofRat(P, row.L1.numerator, 2 * row.L1.denominator)
    cI = D.ofRat(P, row.L0.numerator, 2 * row.L0.denominator)
    if row.plain:
        q = 1
        while True:
            S, C = sc(J, q)
            if D.mul(P, cI, C)[1] <= S[0]:
                break
            q += 1
        rungs, mu, kless = [q], [Fraction(0)], 0
    else:
        rungs, mu = list(s['rungs']), [rat(v) for v in s['mu']]
        kless = s['k_less']
    out['R'] = len(rungs)
    if len(rungs) not in (1, 2) or not all(0 < a for a in rungs) or any(rungs[i] >= rungs[i + 1] for i in range(len(rungs) - 1)):
        fails.append('rungs shape')
    if 2 * rungs[-1] >= J:
        fails.append('a_R >= pi/2')
    S, C = sc(J, rungs[-1])
    if not D.mul(P, cI, C)[1] <= S[0]:
        fails.append('a_th')
    if not (all(mu[i] >= mu[i + 1] for i in range(len(mu) - 1)) and mu[-1] >= 0):
        fails.append('mu order')
    if not (row.L1 >= 2 and row.L1 <= row.L0 and row.L0 * row.L0 <= 8):
        fails.append('L order')
    secs = [one]
    for q in rungs[:-1]:
        S, C = sc(J, q)
        secs.append(D.divPos(P, one, C) if pos(C) else None)
    mus = [ofRatF(P, v) for v in mu]
    if any(x is None for x in secs):
        fails.append('sec')
    cache = {}

    def K(q):
        if q not in cache:
            cache[q] = kern_I(row, J, q, cI, c1I, secs, mus, sqrt2, one)
        return cache[q]

    # ---- class gamma
    cls = row.cls
    present = [pt for pt in U.PAIR_TYPES if pt in cls.pairs]
    rad = [D.ofRat(P, Fraction(cls.L2).numerator, Fraction(cls.L2).denominator),
           D.ofRat(P, Fraction(cls.L3).numerator, Fraction(cls.L3).denominator), D.sqrtNN(P, D.ofInt(P, 8))]

    def Q(a, b):
        A, B = rad[a], rad[b]
        num = D.sub(D.add(D.mul(P, A, A), D.mul(P, B, B)), D.ofInt(P, 4))
        den = D.mul(P, D.ofInt(P, 2), D.mul(P, A, B))
        assert den[0] >= 1
        return D.divPos(P, num, den)
    g = min(present, key=lambda pt: cls.g[pt])
    Qg = Q(*g)
    for pt in present:
        if pt != g and not Q(*pt)[1] <= Qg[0]:
            fails.append('gamma pair order %s vs %s' % (pt, g))
    if not (D.add(one, Qg)[0] >= 1 and D.sub(one, Qg)[0] >= 1):
        fails.append('qOk')
    cH = D.sqrtNN(P, D.divNat(D.add(one, Qg), 2))
    m0 = nodes[0]
    S0, C0 = sc(J, m0)
    if not (m0 >= 1 and C0[0] >= cH[1] and 4 * m0 <= J):
        fails.append('x0 <= gamma/2')
    small = D.mul(P, D.ofInt(P, k), D.divNat(D.add(D.sub(D.ofInt(P, 2), D.mul(P, D.ofInt(P, 3), cH)), D.pow_(P, cH, 3)), 4))
    if not small[1] < (1 << P):
        fails.append('small')
    # ---- theta
    tI = D.divPos(P, D.sub(D.divPos(P, D.ofInt(P, 2), D.sqrtNN(P, D.ofInt(P, 3))), one),
                  D.ofRat(P, row.L1.numerator, row.L1.denominator))
    qt = s['q_theta']
    if not sc(J, qt)[1][0] >= tI[1]:
        fails.append('q_theta')
    # ---- bands
    b, a, c, inD, gl = s['b'], s['a'], s['c'], s['inD'], s['g']
    js = s['js']
    half = J // 2
    bmin = None
    btight = None
    for i in range(n):
        mi, mi1 = nodes[i], nodes[i + 1]
        # b
        if 2 * mi >= J:
            lo = 1 << P
        else:
            parts = []
            if 4 * mi < J:
                x, y = K(mi), K(min(mi1, J // 4))
                if x is None or y is None:
                    parts.append(None)
                else:
                    parts.append(D.minI(x, y)[0])
            if 4 * mi1 > J:
                x, y = K(max(mi, J // 4)), K(min(mi1, J // 2))
                if x is None or y is None:
                    parts.append(None)
                else:
                    parts.append(min(x[0], y[0]))
            lo = None if None in parts else min(parts)
        if lo is None or (b[i] << SH) > lo:
            fails.append('b %d' % i)
        elif b[i] != TP:
            mg = lo - (b[i] << SH)
            if bmin is None or mg < bmin:
                bmin, btight = mg, i
        # a
        if not (a[i] + mi <= J and (a[i] == 0 or 0 <= cbar[mi + a[i]][1] <= TP)):
            fails.append('a %d' % i)
        # c
        kC = k * cbar[mi][1]
        cosm = sc(J, mi)[1][0]
        alt1 = c[i] >= J - mi
        alt2 = kC < TP and mi + c[i] <= J and kC <= cbar[mi + c[i]][0]
        alt3 = cosm > tI[1] and c[i] >= J - qt
        if not (alt1 or alt2 or alt3):
            fails.append('c %d' % i)
        # D
        if i >= 1 and not inD[i] and not (kC < TP or cosm > tI[1]):
            fails.append('D %d' % i)
        # g
        if i == 0:
            top, mult = min(m0 + js + 2, half), 2
        else:
            top = mi if mi >= half else min(mi + c[i], half)
            mult = 1
        Ssin = sc(J, top)[0]
        Ssin = (max(Ssin[0], 0), Ssin[1])
        G = D.mul(P, D.mul(P, D.ofRat(P, 3 * mult, 4), D.divNat(D.piI(P), J)), D.pow_(P, Ssin, 3))
        if G[1] > (gl[i] << SH):
            fails.append('g %d' % i)
    if not inD[n]:
        fails.append('lastInD')
    # js
    if not (m0 + js + 2 <= J and cbar[m0 + js][1] <= k * cbar[m0][0] and k * cbar[m0][1] <= cbar[m0 + js + 2][0]):
        fails.append('js')
    # Delta
    tot = abs(b[0]) * gl[0] + sum(abs(b[i - 1] - b[i]) * gl[i] for i in range(1, n))
    if tot > s['deltaHi'] * TP:
        fails.append('Delta')
    # s
    accs, okseg = seg_accs(J, m0, cI, c1I, secs, mus, sqrt2)
    out['accs'] = accs
    if not okseg:
        fails.append('s cos')
    ssum = accs[-1]
    slo = D.mul(P, D.ofInt(P, k), ssum)[0]
    if (s['s'] << SH) > slo:
        fails.append('s')
    out['s_margin_units40'] = (slo - (s['s'] << SH)) / 256.0
    # charge
    mus_ext = mu + [Fraction(0)]
    ch = sum((mus_ext[r] - mus_ext[r + 1]) * min(TP, kless * cbar[rungs[r]][1]) for r in range(len(rungs)))
    if ch > s['charge']:
        fails.append('charge')
    if s['target'] - s['charge'] < int(math.ceil(Fraction(100005, 100000) * Fraction(15, 8) * TP)) + 1:
        fails.append('target')
    out['b_margin_units40'] = None if bmin is None else bmin / 256.0
    # plants
    pl = {}
    if btight is not None:
        pl['b+2^20'] = bmin - (1 << (20 + SH)) < 0           # the b check would now fail
    pl['s+2^30'] = (s['s'] + (1 << 30)) << SH > slo
    out['plants'] = pl
    out['fails'] = fails
    out['ga_gb'] = g
    out['plain'] = row.plain
    out['rungs'] = rungs
    return out


def main():
    print('# u5_rowsem_mirror.py CONTENT-HASH %s (over itself + cert-gen-census/leancsim_precision.py + uni5_engine.py)'
          % content_hash())
    print('# held: p = %d, NSEG = %d, sinCosTab m = 2' % (P, NSEG))
    print('# tested inequality, in words: a lower constant passes when the shipped integer scaled to 2^48 is at most '
          'the lower end of the simulated enclosure; an upper one when at least the upper end')
    rows = load_rows()
    with Pool(int(os.environ.get('WORKERS', '8'))) as pool:
        res = pool.map(check_row, rows, chunksize=1)
    nf = 0
    plants_ok = True
    worst_b = worst_s = None
    for r in res:
        nf += bool(r['fails'])
        ok = all(r['plants'].values())
        plants_ok &= ok
        if r['b_margin_units40'] is not None and (worst_b is None or r['b_margin_units40'] < worst_b[0]):
            worst_b = (r['b_margin_units40'], r['name'])
        if worst_s is None or r['s_margin_units40'] < worst_s[0]:
            worst_s = (r['s_margin_units40'], r['name'])
        print('%-36s n %4d R %d plain %d gamma-pair %s  b-margin %.3f  s-margin %.4g  plants %s  %s' % (
            r['name'], r['n'], r['R'], r['plain'], r['ga_gb'], -1 if r['b_margin_units40'] is None else r['b_margin_units40'],
            r['s_margin_units40'], 'OK' if ok else 'NON-DISCRIMINATING', 'FAIL ' + ';'.join(r['fails'][:6]) if r['fails'] else 'PASS'))
    print('TOTAL rows %d  failing %d  plants discriminating on every row: %s' % (len(res), nf, plants_ok))
    print('WORST b margin (bands with b_i < 2^40) %.3f units of 2^-40 (%s); WORST s margin %.4g (%s)' % (worst_b + worst_s))
    print('U5-MIRROR-DONE verdict %s' % ('PASS' if nf == 0 and plants_ok else 'FAIL'))


if __name__ == '__main__':
    main()
