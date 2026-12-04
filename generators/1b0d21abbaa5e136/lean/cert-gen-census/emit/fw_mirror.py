#!/usr/bin/env python3
r"""fw_mirror.py -- helper cnsfw (Opus 5.5) of lane censem, 2026-10-14.  Plan: lean/plans/census.md section 19 (U4, T4).
Brief: chain/mailbox/briefs/20261014-2227-cnsfw-brief.md.

WHAT.  A big-integer replay of the Lean checker `Census/FWChk.lean` (`fwFamCheck`, `fwRowCheck`) over the 22 (grid, class
gamma) FW piece families of the 392 consumed census rows (K4's families: 343 uni5 A = empty + 49 gen5_census_v2 general),
plus the WITNESS GENERATOR the emitter uses (fw_emit.py imports this file).  The question: does a p = 64 check accept
every shipped piece (w, A, B) UNCHANGED, and does the generator's integer recursion, run from the family table, give
every row's shipped `f_fw` bit for bit?

THE CHECK (d = 5; gamma = arccos q, q = sepCos(rho_a, rho_b) of the pair type of least separation present):
  head    Q = sepCosI(radI rho_a, radI rho_b), qOk; CH = cosHalfI Q ~ cos(gamma/2); TG = tanHalfI Q ~ tan(gamma/2),
          shipped as `tg` (an enclosure containing TG); a shipped dyadic bracket g2lo <= gamma/2 <= g2hi (scale 2^64),
          checked by cos(g2lo).lo >= CH.hi and cos(g2hi).hi <= CH.lo (sinCosPt); 2 g2hi <= pi.lo;
          x_0 = m_0 pi/J with gridXc(m_0).hi <= g2lo (x_0 <= gamma/2, lem:constraints (i));
          c0 = Cbar[m_0].lo with c0 2^24 <= cap5Encl(cos x_0).lo; cg2 = lo_int(C_5(gamma/2)) with cg2 2^24 <= cap5Encl(CH).lo;
          nodes strictly increasing, J > 0.
  band i  (nodes m_i < m_{i+1}, 2 m_{i+1} <= J): L = g2hi (i = 0) or gridXc(m_i).hi (i >= 1), H = gridXc(m_{i+1}).lo,
          g2hi <= L <= H, w >= 0; the 64 piece points P_l = L + floor(l (H - L)/64), l = 0..64 (dyadic, scale 2^64;
          P_0 = L, P_64 = H <= x_{i+1} <= pi/2, and P_64 < pi/2 since pi is irrational).
  piece l (shipped w, A, B; witness TH):  w 2^24 <= P_{l+1} - P_l;  0 <= A,  A 2^24 <= lo((3/4) sin^3 P_l);
          0 <= TH <= pi.lo and EITHER cos(TH).hi <= 0 (TH >= pi/2 >= arccos z, since z > 0 on (0, pi/2): the
          last piece of a band ending at pi/2, where cos P_{l+1} is not certified positive) OR sin, cos P_{l+1} >= 1 unit,
          tan = sin/cos, z = TG/tan P_{l+1}, cos(TH).hi <= z.lo (so TH >= arccos z);
          hi((TH - sin TH cos TH)/pi) <= B 2^24   (C_4(arccos z) <= C_4(TH), C_4(t) = (t - sin t cos t)/pi).
          Then on [P_l, P_{l+1}] the FW integrand of eq:fw-pointwise is >= k C_5'(P_l)[1 - (k-1) C_4(beta(P_{l+1}))]_+.
  row     f_fw[0] <= k c0; acc = k cg2; per band acc += sum_l floor(w k A max(0, 2^40 - (k-1) B)/2^80),
          f_fw[i+1] <= min(acc, 2^40); after the FW bands f_fw[j] <= the last value.
TESTED INEQUALITIES, IN WORDS: a piece PASSES when the shipped A (scaled to 2^64) is AT MOST the lower end of the
enclosure of C_5'(P_l), the shipped B (scaled) is AT LEAST the upper end of the enclosure of C_4(TH), and the shipped
width (scaled) is AT MOST the dyadic piece length.  The printed slack is (bound - shipped) in units of 2^-40, so a
NEGATIVE slack is a failure.

MIRRORED: the DI operations and piI/sinCosTab/gridX are imported READ-ONLY from cert-gen-census/leancsim_precision.py
(ruled against the Lean kernel in plans/census.md section 10); sinPt/cosPt/sinCosPt (Cert/Fast.lean) are transcribed
here, with Fast's table parsed from the Lean source.  ChkCore's radI/sepCosI/qOk/tanHalfI/cosHalfI/cap5Encl likewise.

RULERS AND PLANTS (rules 7, 19, 23):
  (R1) MIRROR SOUNDNESS: every sinCosPt enclosure used contains mpmath's sin/cos at 40 digits (else ABORT); every
       A-enclosure contains (3/4) sin^3 P_l and every B-enclosure's upper end is >= the TRUE C_4(arccos(tan(gamma/2)/
       tan P_{l+1})) (mpmath), so the mirror evaluates the function in the sentence.
  (R2) BIT IDENTITY: the recursion's node values equal every row's shipped f_fw (K4's Q2, re-run on the checker's
       arithmetic path).
  PLANTS per family, at its tightest A and its tightest B: (A+) A raised to one unit above the enclosure -> must FAIL;
       (B-) B lowered to one unit below -> must FAIL; (Aorient) A = ceil(true C_5'(P_l) 2^40) + 1, a FALSE bound above
       the true value -> must FAIL; (Borient) B = floor(true C_4 2^40) - 1 -> must FAIL (ORIENTATION GATE: an acceptance
       ABORTS the run); (Aloose) A - 1000 and (Bloose) B + 1000 -> must PASS.  Row plant: one f_fw[i] + 1 at a node
       where it equals the recursion value -> must FAIL; f_fw[i] - 1000 -> must PASS.  Each plant prints how far it
       moved the shipped integer (units of 2^-40).
HELD: p = 64, NSUB = 64, sinCosTab m = 2 (x_0 only), witness margin EPS = 2^-50 (TH up by EPS max(1, 1/sin theta);
g2 bracket +-EPS).  BUDGET: by work (every piece of every family once); no wall clock in the output.
"""
import hashlib, json, os, sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
CG = os.path.join(LEAN, 'cert-gen-census')
CENSEM = os.path.join(LEAN, 'research', 'censem')
REPO = os.path.dirname(LEAN)
sys.path.insert(0, CG)
sys.path.insert(0, CENSEM)
import mpmath as mp
import uni5_engine as U
import gen5_census_v2 as G
import leancsim_precision as D
import k4_fw_identity as K4

P = 64
NSUB = 64
TWO40 = 1 << 40
SH = P - 40                      # 24: shipped integers are at 2^40, the checker works at 2^64
EPS = mp.mpf(2) ** -50


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(CG, 'leancsim_precision.py'), os.path.join(CG, 'uni5_engine.py'),
              os.path.join(CG, 'gen5_census_v2.py'), os.path.join(CENSEM, 'k4_fw_identity.py')):
        h.update(open(f, 'rb').read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ Cert/Fast.lean: sinPt, cosPt, sinCosPt
fdiv, cdiv = D.fdiv, D.cdiv


def tab():
    if D.TAB64 is None:
        D.TAB64 = D.parse_tab()
    return D.TAB64


def sinPt(p, t):
    if 0 <= t <= (1 << p):
        u = t * t
        u2 = u * u
        pos = 362880 * (1 << (8 * p)) + 3024 * u2 * (1 << (4 * p))
        neg = 60480 * u * (1 << (6 * p)) + 72 * (u2 * u) * (1 << (2 * p))
        d = 362880 * (1 << (8 * p))
        return (fdiv(t * (pos - neg), d), cdiv(t * (pos - neg + u2 * u2), d))
    return D.trivial(p)


def cosPt(p, t):
    if 0 <= t <= (1 << p):
        u = t * t
        u2 = u * u
        pos = 40320 * (1 << (8 * p)) + 1680 * u2 * (1 << (4 * p))
        neg = 20160 * u * (1 << (6 * p)) + 56 * (u2 * u) * (1 << (2 * p))
        d = 40320 * (1 << (7 * p))
        return (fdiv(pos - neg, d), cdiv(pos - neg + u2 * u2, d))
    return D.trivial(p)


def sinCosPt(p, y):
    if 6 <= p <= 64 and 0 <= y:
        j = fdiv(y, 1 << (p - 6))
        e = tab().get(j)
        if e is not None:
            t = y - (j << (p - 6))
            sh, ch = sinPt(p, t), cosPt(p, t)
            sn, cn = D.halve((e[0], e[1]), 64 - p), D.halve((e[2], e[3]), 64 - p)
            return (D.add(D.mul(p, sn, ch), D.mul(p, cn, sh)), D.sub(D.mul(p, cn, ch), D.mul(p, sn, sh)))
    return D.trivial(p), D.trivial(p)


# ------------------------------------------------------------------ Census/ChkCore.lean
def radI(p, r):
    """RadLit: ('rat', num, den) or ('2s2',)."""
    if r[0] == 'rat':
        return D.ofRat(p, r[1], r[2])
    return D.sqrtNN(p, D.ofInt(p, 8))


def rad_val(r):
    return mp.mpf(r[1]) / r[2] if r[0] == 'rat' else 2 * mp.sqrt(2)


def sepCosI(p, A, B):
    return D.divPos(p, D.sub(D.add(D.mul(p, A, A), D.mul(p, B, B)), D.ofInt(p, 4)), D.mul(p, D.ofInt(p, 2), D.mul(p, A, B)))


def sepCosOk(p, A, B):
    return 1 <= D.mul(p, D.ofInt(p, 2), D.mul(p, A, B))[0]


def qOk(p, Q):
    return 1 <= D.add(D.ofInt(p, 1), Q)[0] and 1 <= D.sub(D.ofInt(p, 1), Q)[0]


def tanHalfI(p, Q):
    return D.sqrtNN(p, D.divPos(p, D.sub(D.ofInt(p, 1), Q), D.add(D.ofInt(p, 1), Q)))


def cosHalfI(p, Q):
    return D.sqrtNN(p, D.divNat(D.add(D.ofInt(p, 1), Q), 2))


def cap5Encl(p, C):
    return D.divNat(D.add(D.sub(D.ofInt(p, 2), D.mul(p, D.ofInt(p, 3), C)), D.pow_(p, C, 3)), 4)


def gridXc(p, J, m):
    return D.gridX(p, J, m)


# ------------------------------------------------------------------ Census/FWChk.lean, transcribed
def piece_pt(L, H, l):
    return L + fdiv(l * (H - L), 64)


def dens5(p, S):
    """(3/4) sin^3 from an enclosure S of sin."""
    return D.divNat(D.mul(p, D.ofInt(p, 3), D.pow_(p, S, 3)), 4)


def cap4_at(p, T):
    """(T - sin T cos T)/pi at the dyadic point T."""
    S, C = sinCosPt(p, T)
    return D.divPos(p, D.sub((T, T), D.mul(p, S, C)), D.piI(p)), (S, C)


def zcheck(TG, SCb, cosT_hi):
    """the z-branch of the B check: sin, cos P_b > 0 certified, z = TG/tan P_b, cos(TH).hi <= z.lo.  -> (ok, z.lo)"""
    p = P
    if not (1 <= SCb[1][0] and 1 <= SCb[0][0]):
        return False, None
    tanb = D.divPos(p, SCb[0], SCb[1])
    if not 1 <= tanb[0]:
        return False, None
    z = D.divPos(p, TG, tanb)
    return cosT_hi <= z[0], z[0]


def piece_eval(TG, w, Pa, Pb, SCa, SCb, A, B, T):
    """-> (ok, dict of the enclosure ends) for pieceOk.  The B check takes TH >= arccos z either from cos(TH).hi <= 0
    (TH >= pi/2 >= arccos z, as z > 0 on (0, pi/2)) or from cos(TH).hi <= z.lo (the z-branch)."""
    p = P
    A5 = dens5(p, SCa[0])
    C4, SCT = cap4_at(p, T)
    out = dict(A5lo=A5[0], len=Pb - Pa, cosThi=SCT[1][1], C4hi=C4[1])
    half = SCT[1][1] <= 0
    zok = half or zcheck(TG, SCb, SCT[1][1])[0]
    out['branch'] = 'half' if half else 'z'
    ok = (w * (1 << SH) <= Pb - Pa and 0 <= A and A * (1 << SH) <= A5[0] and 0 <= T and T <= D.piI(p)[0] and zok
          and C4[1] <= B * (1 << SH))
    return ok, out


def head_eval(F):
    p = P
    A, B = radI(p, F['ra']), radI(p, F['rb'])
    ok = sepCosOk(p, A, B)
    Q = sepCosI(p, A, B)
    ok = ok and qOk(p, Q)
    CH, TG = cosHalfI(p, Q), tanHalfI(p, Q)
    ns = F['nodes']
    x0 = gridXc(p, F['J'], ns[0])
    S0, C0 = D.sinCosTab(p, x0, 2)
    checks = dict(
        J=F['J'] > 0, inc=all(a < b for a, b in zip(ns, ns[1:])), tg=F['tg'][0] <= TG[0] and TG[1] <= F['tg'][1],
        g2=0 <= F['g2lo'] <= F['g2hi'] and 2 * F['g2hi'] <= D.piI(p)[0],
        g2lo=CH[1] <= sinCosPt(p, F['g2lo'])[1][0], g2hi=sinCosPt(p, F['g2hi'])[1][1] <= CH[0],
        x0=x0[1] <= F['g2lo'], c0=F['c0'] * (1 << SH) <= cap5Encl(p, C0)[0],
        cg2=F['cg2'] * (1 << SH) <= cap5Encl(p, CH)[0], q=ok)
    slack = dict(c0=(cap5Encl(p, C0)[0] - F['c0'] * (1 << SH)) / 2.0 ** SH,
                 cg2=(cap5Encl(p, CH)[0] - F['cg2'] * (1 << SH)) / 2.0 ** SH)
    return all(checks.values()), checks, slack


def band_LH(F, i):
    ns = F['nodes']
    L = F['g2hi'] if i == 0 else gridXc(P, F['J'], ns[i])[1]
    H = gridXc(P, F['J'], ns[i + 1])[0]
    return L, H


def termG(k, w, A, B):
    return w * k * A * max(0, TWO40 - (k - 1) * B) // (TWO40 * TWO40)


def row_values(F, k):
    """the recursion's node values (fwRowCheck compares the shipped f_fw against these, <=)."""
    v = [k * F['c0']]
    acc = k * F['cg2']
    for w, As, Bs in zip(F['W'], F['A'], F['B']):
        acc += sum(termG(k, w, a, b) for a, b in zip(As, Bs))
        v.append(min(acc, TWO40))
    while len(v) < len(F['nodes']):
        v.append(v[-1])
    return v


# ------------------------------------------------------------------ witnesses (the emitter's choices, mpmath 40 digits)
def ceil64(v):
    return int(mp.ceil(v * 2 ** P))


def floor64(v):
    return int(mp.floor(v * 2 ** P))


def th_witness(TG_true, TG, Pb):
    """TH >= arccos(tan(gamma/2)/tan P_b): the z-branch value arccos z + EPS max(1, 1/sin theta) when the checker's
    z-branch guards hold there; otherwise (P_b within the enclosure width of pi/2) the half-branch value pi/2 + EPS."""
    tb = mp.mpf(Pb) / 2 ** P
    z = TG_true / mp.tan(tb)
    if 0 < z < 1:
        th = min(ceil64(mp.acos(z) + EPS * max(1, 1 / mp.sin(mp.acos(z)))), D.piI(P)[0])
        if zcheck(TG, sinCosPt(P, Pb), sinCosPt(P, th)[1][1])[0]:
            return th
    return ceil64(mp.pi / 2 + EPS)


# ------------------------------------------------------------------ families
def pair_rad(block, a):
    L1, L2, L3, _ = U.BLOCKS[block]
    if a == 2:
        return ('2s2',)
    f = [L2, L3][a]
    return ('rat', f.numerator, f.denominator)


def rad_tag(r):
    return '2s2' if r[0] == '2s2' else '%do%d' % (r[1], r[2])


def load_families():
    """(grid, ra, rb) -> family dict with the sidecar data and the rows (class, k, f_fw).  K4's identity is re-asserted."""
    fams = {}
    for cls_name, sc in K4.load_rows():
        s = json.load(open(sc))
        cls = G.census_of(s['class'])
        g = G.grid_of(s, cls)
        pt = min(cls.pairs, key=lambda q: cls.g[q])
        assert cls.g[pt] == cls.gamma
        block = cls.name.split('_')[0]
        ra, rb = pair_rad(block, pt[0]), pair_rad(block, pt[1])
        key = (s['grid'], rad_tag(ra), rad_tag(rb))
        F = fams.get(key)
        if F is None:
            F = fams[key] = dict(key=key, grid=s['grid'], J=s['J'], nodes=list(s['nodes']), ra=ra, rb=rb,
                                 gamma=cls.gamma, pieces=s['fw_pieces'], nfw=s['nfw'], c0=int(g.Clo[g.m[0]]),
                                 cg2=max(0, U.lo_int(U.cap5(cls.gamma / 2))), rows=[])
        else:
            assert F['pieces'] == s['fw_pieces'] and F['nodes'] == s['nodes'] and F['c0'] == int(g.Clo[g.m[0]]), key
            assert abs(F['gamma'] - cls.gamma) < mp.mpf(10) ** -35, key
        F['rows'].append(dict(cls=cls_name, k=cls.m, f_fw=s['f_fw'], sidecar=os.path.relpath(sc, REPO)))
    return fams


def build_family(F):
    """the FwFam literal: witnesses added, (w, A, B) split into W (one per band; asserted constant) and A, B lists."""
    mp.mp.dps = 40
    q_true = (rad_val(F['ra']) ** 2 + rad_val(F['rb']) ** 2 - 4) / (2 * rad_val(F['ra']) * rad_val(F['rb']))
    g_true = mp.acos(q_true)
    assert abs(g_true - F['gamma']) < mp.mpf(10) ** -35
    A_, B_ = radI(P, F['ra']), radI(P, F['rb'])
    TG = tanHalfI(P, sepCosI(P, A_, B_))
    F['tg'] = TG
    F['g2lo'], F['g2hi'] = floor64(g_true / 2 - EPS), ceil64(g_true / 2 + EPS)
    TG_true = mp.tan(g_true / 2)
    W, AA, BB, TH = [], [], [], []
    for i, band in enumerate(F['pieces']):
        assert len(band) == NSUB, (F['key'], i, len(band))
        ws = {pc[0] for pc in band}
        assert len(ws) == 1, (F['key'], i, 'widths differ within a band')
        W.append(band[0][0])
        AA.append([pc[1] for pc in band])
        BB.append([pc[2] for pc in band])
        L, H = band_LH(F, i)
        TH.append([th_witness(TG_true, TG, piece_pt(L, H, l + 1)) for l in range(NSUB)])
    F['W'], F['A'], F['B'], F['TH'] = W, AA, BB, TH
    return F


def check_family(F, plants=True):
    """the checker on F; slack per piece; R1; plants at the tightest A and B."""
    mp.mp.dps = 40
    tab()
    res = dict(key=F['key'], rows=len(F['rows']), bands=len(F['W']), pieces=0, fail=[], r1=[], minA=None, minB=None,
               minW=None, plants={}, row_bad=[], row_plants=None)
    hok, hchk, hslack = head_eval(F)
    res['head'] = (hok, {k: v for k, v in hchk.items() if not v}, hslack)
    g_true = F['gamma']
    TG_true = mp.tan(g_true / 2)
    TG = (F['tg'][0], F['tg'][1])
    tightA = tightB = None
    for i in range(len(F['W'])):
        L, H = band_LH(F, i)
        mi, mj = F['nodes'][i], F['nodes'][i + 1]
        bok = 2 * mj <= F['J'] and F['g2hi'] <= L <= H and F['W'][i] >= 0
        if not bok:
            res['fail'].append((i, 'band'))
        w = F['W'][i]
        SCa = sinCosPt(P, L)
        for l in range(NSUB):
            Pa, Pb = piece_pt(L, H, l), piece_pt(L, H, l + 1)
            SCb = sinCosPt(P, Pb)
            A, B, T = F['A'][i][l], F['B'][i][l], F['TH'][i][l]
            ok, o = piece_eval(TG, w, Pa, Pb, SCa, SCb, A, B, T)
            res['pieces'] += 1
            if not ok:
                res['fail'].append((i, l, o))
            ta, tb = mp.mpf(Pa) / 2 ** P, mp.mpf(Pb) / 2 ** P
            # R1: enclosures contain the true values of the objects in the sentence
            sa, ca = mp.sin(ta), mp.cos(ta)
            if not (SCa[0][0] <= sa * 2 ** P <= SCa[0][1] and SCa[1][0] <= ca * 2 ** P <= SCa[1][1]):
                res['r1'].append((i, l, 'sinCosPt'))
            dens_true = 3 * sa ** 3 / 4
            if o['A5lo'] > dens_true * 2 ** P:
                res['r1'].append((i, l, 'A5'))
            z_true = TG_true / mp.tan(tb)
            c4_true = U.cap4(mp.acos(z_true)) if z_true < 1 else mp.mpf(0)
            if o['C4hi'] < c4_true * 2 ** P:
                res['r1'].append((i, l, 'C4'))
            sA = (o['A5lo'] - A * (1 << SH)) / 2.0 ** SH
            sW = (o['len'] - w * (1 << SH)) / 2.0 ** SH
            sB = (B * (1 << SH) - o['C4hi']) / 2.0 ** SH
            res.setdefault('branches', {}).setdefault(o['branch'], 0)
            res['branches'][o['branch']] += 1
            if tightA is None or sA < tightA[0]:
                tightA = (sA, i, l, Pa, Pb, SCa, SCb, A, B, T, w, dens_true)
            if tightB is None or sB < tightB[0]:
                tightB = (sB, i, l, Pa, Pb, SCa, SCb, A, B, T, w, c4_true)
            if res['minW'] is None or sW < res['minW'][0]:
                res['minW'] = (sW, i, l)
            SCa = SCb
    res['minA'] = tightA[:3]
    res['minB'] = tightB[:3]
    # R2: bit identity of the recursion against every row's shipped f_fw
    for r in F['rows']:
        v = row_values(F, r['k'])
        if v != r['f_fw']:
            res['row_bad'].append(r['cls'])
    if plants:
        def run(t, A=None, B=None):
            sA_, i, l, Pa, Pb, SCa_, SCb_, A0, B0, T, w, _ = t
            return piece_eval(TG, w, Pa, Pb, SCa_, SCb_, A0 if A is None else A, B0 if B is None else B, T)[0]
        t = tightA
        A0 = t[7]
        A5lo = piece_eval(TG, t[10], t[3], t[4], t[5], t[6], A0, t[8], t[9])[1]['A5lo']
        a_up = (A5lo >> SH) + 1
        a_or = int(mp.ceil(t[11] * TWO40)) + 1
        res['plants']['A+'] = (a_up - A0, run(t, A=a_up))
        res['plants']['Aorient'] = (a_or - A0, run(t, A=a_or))
        res['plants']['Aloose'] = (-1000, run(t, A=A0 - 1000))
        t = tightB
        B0 = t[8]
        C4hi = piece_eval(TG, t[10], t[3], t[4], t[5], t[6], t[7], B0, t[9])[1]['C4hi']
        b_dn = -((-C4hi) >> SH) - 1
        b_or = int(mp.floor(t[11] * TWO40)) - 1
        res['plants']['B-'] = (b_dn - B0, run(t, B=b_dn))
        res['plants']['Borient'] = (b_or - B0, run(t, B=b_or))
        res['plants']['Bloose'] = (1000, run(t, B=B0 + 1000))
        r = F['rows'][0]
        v = row_values(F, r['k'])
        i = next((j for j in range(1, len(v)) if v[j] == r['f_fw'][j] and v[j] < TWO40), None)
        if i is not None:
            up = list(r['f_fw']); up[i] += 1
            dn = list(r['f_fw']); dn[i] -= 1000
            okf = lambda f: all(a <= b for a, b in zip(f, v)) and len(f) == len(v)
            res['row_plants'] = dict(row=r['cls'], node=i, up=(1, okf(up)), down=(-1000, okf(dn)))
    return res


def run_one(key_F):
    key, F = key_F
    return check_family(build_family(F))


def main():
    print('# fw_mirror.py CONTENT-HASH %s (over itself + leancsim_precision.py + uni5_engine.py + gen5_census_v2.py + '
          'k4_fw_identity.py)' % content_hash())
    print('# held: p = %d, NSUB = %d, witness margin 2^-50, sinCosTab m = 2 at x_0; the shipped (w, A, B) unchanged' % (P, NSUB))
    print('# tested inequality, in words: a piece PASSES when A*2^24 <= lo(C5\'(P_l)), B*2^24 >= hi(C4(TH)) and '
          'w*2^24 <= P_{l+1} - P_l; slack = bound - shipped in units of 2^-40 (negative = FAIL)')
    fams = load_families()
    print('families %d  rows %d' % (len(fams), sum(len(F['rows']) for F in fams.values())))
    items = sorted(fams.items())
    with Pool(int(os.environ.get('WORKERS', '8'))) as pool:
        res = pool.map(run_one, items, chunksize=1)
    tot_p = tot_f = tot_r1 = tot_rowbad = 0
    plants_ok = True
    worstA = worstB = worstW = None
    for r in res:
        tot_p += r['pieces']; tot_f += len(r['fail']); tot_r1 += len(r['r1']); tot_rowbad += len(r['row_bad'])
        pl = r['plants']
        ok = (not pl['A+'][1] and not pl['Aorient'][1] and pl['Aloose'][1] and not pl['B-'][1] and not pl['Borient'][1]
              and pl['Bloose'][1])
        rp = r['row_plants']
        ok = ok and rp is not None and not rp['up'][1] and rp['down'][1]
        plants_ok &= ok
        if worstA is None or r['minA'][0] < worstA[0]:
            worstA = (r['minA'][0], r['key'], r['minA'][1:])
        if worstB is None or r['minB'][0] < worstB[0]:
            worstB = (r['minB'][0], r['key'], r['minB'][1:])
        if worstW is None or r['minW'][0] < worstW[0]:
            worstW = (r['minW'][0], r['key'], r['minW'][1:])
        print('%-30s rows %3d bands %4d pieces %6d head %s  FAIL %d  R1-viol %d  row-mismatch %d  min slack A %.6f B %.6f '
              'w %.1f  head slack c0 %.1f cg2 %.1f  plants ' % (
                  '/'.join(r['key']), r['rows'], r['bands'], r['pieces'], 'ok' if r['head'][0] else 'FAIL %s' % r['head'][1],
                  len(r['fail']), len(r['r1']), len(r['row_bad']), r['minA'][0], r['minB'][0], r['minW'][0],
                  r['head'][2]['c0'], r['head'][2]['cg2'])
              + ' branches %s ' % r.get('branches')
              + ' '.join('%s %+d->%s' % (k, v[0], 'PASS' if v[1] else 'FAIL') for k, v in pl.items())
              + ('  row %s node %d +1->%s -1000->%s' % (rp['row'], rp['node'], 'PASS' if rp['up'][1] else 'FAIL',
                                                        'PASS' if rp['down'][1] else 'FAIL') if rp else '  row plant ABSENT'))
        for f in r['fail'][:5]:
            print('    FAIL', f)
        for f in r['r1'][:5]:
            print('    R1-VIOLATION', f)
        if not r['head'][0]:
            tot_f += 1
    print('TOTAL pieces %d  FAIL %d  R1 violations %d  row f_fw mismatches %d  plants as required on every family: %s'
          % (tot_p, tot_f, tot_r1, tot_rowbad, plants_ok))
    print('WORST slack A %.6f units of 2^-40 at %s band/piece %s' % (worstA[0], '/'.join(worstA[1]), worstA[2]))
    print('WORST slack B %.6f units of 2^-40 at %s band/piece %s' % (worstB[0], '/'.join(worstB[1]), worstB[2]))
    print('WORST slack w %.6f units of 2^-40 at %s band/piece %s' % (worstW[0], '/'.join(worstW[1]), worstW[2]))
    if tot_r1 or not plants_ok:
        print('FWMIRROR-ABORT (mirror soundness or orientation gate)')
    else:
        print('FWMIRROR-DONE verdict %s' % ('PASS' if tot_f == 0 and tot_rowbad == 0 else 'FAIL'))


if __name__ == '__main__':
    main()
