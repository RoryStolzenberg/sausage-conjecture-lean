#!/usr/bin/env python3
r"""flr_emit.py -- lane censem (fork C), 2026-10-15.  The floor-assembly emitter of the d = 5 census rows.

WHAT.  For every census row the DP certificate uses thresholds C̄[m_i + a_i].hi at its nodes (a_i the certificate's).
Each must be covered by a floor at a node m_j <= m_i (Census/FloorAsmChk.lean, Census/FloorAsm.lean).  This script
  * loads the 402 rows: 343 selected uni5 A = empty rows (MANIFEST.tsv), 49 gen5_census_v2 general rows
    (rows/_rows/*.dpv2.json), 10 regular rows (rows/_rows/*.dpreg.json, cnsreg's re-derived sidecars);
  * builds the lens families (K3's keying, extended to the regular rows) and the FW families (cnsfw's loader,
    extended to the regular rows);
  * per row, takes as free sources the FW floor list (every node; the row's fwRowCheck) and the regular floors (the
    regular rows' floor module), and adds AUXILIARY entries -- Dawson-Sankoff (kind 0), sequential Bonferroni along
    the classes in order (kind 1), general node (kind 2) -- only where a threshold is not yet covered, choosing at each
    uncovered node the largest candidate value at a node <= it (one entry per grid index);
  * replays the Lean checkers walkChk / auxChk operation for operation in Python (the MIRROR) and refuses a row
    whose replay fails;
  * runs three plants per row through the mirror (rule 19): (P1) the threshold of the tightest covered node raised
    to the next grid index past the covering floor, (P2) the covering auxiliary entry of a node moved to a later grid
    index, (P3) a lens bound read by an auxiliary entry raised by 2^20 units;
  * emits (--emit) Gen5Flr/<row>.lean per row, the lens family modules (--emit-lens) and the FW family modules
    (--emit-fw).
TESTED INEQUALITY, IN WORDS: a node passes when the shipped threshold integer C̄[m_i + a_i].hi is AT MOST the running
maximum of the source floors with grid index <= m_i; an auxiliary entry passes when its shipped value is AT MOST its
formula's value.
BUDGET: by work (every row once); no wall clock in the output.

usage: python3 -u flr_emit.py [--rows PATTERN] [--emit] [--emit-lens] [--emit-fw] [--out DIR] [--plant-row NAME]
"""
import argparse, csv, glob, hashlib, json, os, re, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
CG = os.path.join(LEAN, 'cert-gen-census')
REPO = os.path.dirname(LEAN)
RES = os.path.join(LEAN, 'research')
for p in (HERE, CG, os.path.join(RES, 'cnsfw'), os.path.join(RES, 'cnslchk'), os.path.join(RES, 'cnscontr')):
    sys.path.insert(0, p)
import k3_lens_mirror as K3          # noqa: E402
import lens_emit as LE               # noqa: E402
import fw_mirror as FWM              # noqa: E402
import fw_emit as FWE                # noqa: E402
import floor_mirror as FM            # noqa: E402
import uni5_engine as U              # noqa: E402
import gen5_census_v2 as G           # noqa: E402

TWO_P = 2 ** 40
PAIRS6 = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
BLOCK_LIT = {'W': (2, 1, 51, 25, 11, 5), 'B3a': (51, 25, 21, 10, 11, 5), 'B3b': (21, 10, 11, 5, 12, 5)}
OUT = os.path.join(CG, 'rows')


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), K3.__file__, LE.__file__, FWM.__file__, FWE.__file__, FM.__file__,
              os.path.join(CG, 'uni5_engine.py'), os.path.join(CG, 'gen5_census_v2.py'),
              os.path.join(CG, 'leancsim_precision.py')):
        h.update(open(os.path.abspath(f), 'rb').read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ rows
def load_rows():
    rows = []
    lines = [l for l in open(os.path.join(CG, 'MANIFEST.tsv')) if not l.startswith('#')]
    for r in csv.DictReader(lines, delimiter='\t'):
        if r['floor_type'] == 'A=empty' and not r['grid'].startswith('J38400'):
            rows.append(dict(src='uni5', cls=r['class'], name=os.path.basename(r['data_top'])[:-5],
                             sidecar=os.path.join(REPO, r['sidecar']), fam=os.path.join(REPO, r['fam_module'])))
    for f in sorted(glob.glob(os.path.join(CG, 'rows/_rows/*.dpv2.json'))):
        d = json.load(open(f))
        rows.append(dict(src='v2', cls=d['class'], name=d['name'], sidecar=os.path.join(REPO, d['sidecar']),
                         fam=os.path.join(REPO, d['fam_module']),
                         leaf=os.path.join(CG, 'rows/_rows', d['name'] + '.leaf.json')))
    for f in sorted(glob.glob(os.path.join(CG, 'rows/_rows/*.dpreg.json'))):
        d = json.load(open(f))
        rows.append(dict(src='reg', cls=d['class'], name=d['name'], sidecar=os.path.join(REPO, d['sidecar']),
                         fam=os.path.join(REPO, d['fam_module']), floor_module=d['floor_module']))
    return rows


_fam = {}


def fam_table(path):
    """The row's own grid table C̄ (lo, hi) from its Gen5Fam module (never a rebuild: cnscontr finding 1)."""
    if path not in _fam:
        txt = open(path).read()
        parts = re.findall(r'int_pair_list_def Cbar(?:_s(\d+))? := "([^"]*)"', txt)
        if not (parts):
            raise ValueError(repr(path))
        v = []
        for _, body in sorted(parts, key=lambda t: int(t[0]) if t[0] else -1):
            v += [int(t) for t in body.split()]
        _fam[path] = list(zip(v[0::2], v[1::2]))
    return _fam[path]


def fam_const(path):
    n = os.path.basename(path)[:-5]
    return 'Gen5Fam.%s' % n, 'Sausage.Small.DP.Gen5Fam.%s.Cbar' % n


def rho_key(block, a):
    return K3.rho_key(block, a)


def present(cnt, a, b):
    return a <= b and cnt[a] >= 1 and cnt[b] >= 1 and (a != b or cnt[a] >= 2)


# ------------------------------------------------------------------ families
def lens_families(rows):
    fam, bad = K3.families([(r['cls'], None, r['sidecar']) for r in rows])
    if bad:
        raise SystemExit('lens family identity mismatches: %d (first %s)' % (len(bad), bad[:3]))
    return fam


def fw_families(rows):
    """cnsfw's loader (fw_mirror.load_families) over these rows."""
    mp = FWM.mp
    fams = {}
    for r in rows:
        s = json.load(open(r['sidecar']))
        cls = G.census_of(s['class'])
        g = G.grid_of(s, cls)
        pt = min(cls.pairs, key=lambda q: cls.g[q])
        block = cls.name.split('_')[0]
        ra, rb = FWM.pair_rad(block, pt[0]), FWM.pair_rad(block, pt[1])
        key = (s['grid'], FWM.rad_tag(ra), FWM.rad_tag(rb))
        F = fams.get(key)
        if F is None:
            F = fams[key] = dict(key=key, grid=s['grid'], J=s['J'], nodes=list(s['nodes']), ra=ra, rb=rb,
                                 gamma=cls.gamma, pieces=s['fw_pieces'], nfw=s['nfw'], c0=int(g.Clo[g.m[0]]),
                                 cg2=max(0, U.lo_int(U.cap5(cls.gamma / 2))), rows=[])
        else:
            if not (F['pieces'] == s['fw_pieces'] and F['nodes'] == s['nodes'] and F['c0'] == int(g.Clo[g.m[0]])):
                raise ValueError(repr(key))
            if not (abs(F['gamma'] - cls.gamma) < mp.mpf(10) ** -35):
                raise ValueError(repr(key))
        F['rows'].append(dict(cls=r['cls'], k=cls.m, f_fw=s['f_fw'], sidecar=os.path.relpath(r['sidecar'], REPO)))
        r['fwkey'] = key
        r['gpair'] = pt
    return fams


# ------------------------------------------------------------------ the mirror of FloorAsmChk.lean
def lh_vec(row, lfam, m):
    """the six lens bounds at grid index m: the table value for present pairs, 2^40 otherwise; None if missing."""
    vs = []
    for (a, b) in PAIRS6:
        if present(row['cnt'], a, b):
            key = ('J%d' % row['J'], str(rho_key(row['block'], a)), str(rho_key(row['block'], b)))
            v = lfam[key]['vals'].get(m)
            if v is None:
                return None
            vs.append(v)
        else:
            vs.append(TWO_P)
    return vs


def lh_dict(vs):
    return {p: vs[i] for i, p in enumerate(PAIRS6)}


def canon(cnt):
    return [0] * cnt[0] + [1] * cnt[1] + [2] * cnt[2]


def aux_val(row, e, clo, vs):
    """auxVal: the formula value of an entry (None if the entry is malformed)."""
    lh = lh_dict(vs)
    k = sum(row['cnt'])
    if e['kind'] == 0:
        return FM.dsInt(k, clo, FM.s2Int(row['cnt'], lh))
    if e['kind'] == 1:
        return FM.bfInt(canon(row['cnt']), clo, lh)
    if e['kind'] == 2:
        tb = e['ty'] + e['bty']
        if len(e['ty']) > 7 or [tb.count(a) for a in range(3)] != list(row['cnt']):
            return None
        return min(TWO_P, e['Glo'] + FM.lamInt(e['ty'], e['bty'], clo, lh))
    return None


def aux_chk(row, lfam, aux, lens_override=None):
    """auxChk: entries strictly increasing in m, 2m <= J, value <= formula.  -> index of the first refused entry or None.
    lens_override: {(m, pair_index): value} replaces table values (plant P3)."""
    lo = 0
    for t, e in enumerate(aux):
        if not (lo <= e['m'] and 2 * e['m'] <= row['J']) or e['m'] >= len(row['Cbar']):
            return t
        vs = lh_vec(row, lfam, e['m'])
        if vs is None:
            return t
        if lens_override:
            vs = [lens_override.get((e['m'], i), v) for i, v in enumerate(vs)]
        f = aux_val(row, e, row['Cbar'][e['m']][0], vs)
        if f is None or not e['v'] <= f:
            return t
        lo = e['m'] + 1
    return None


def walk_chk(row, srcs, aL=None):
    """walkChk: nodes strictly increasing; at 1 <= idx < n with a != 0, C̄[m + a].hi <= running max of the source
    floors with key <= m.  -> index of the first failing node or None."""
    aL = row['aL'] if aL is None else aL
    if len(aL) + 1 != len(row['nodes']):
        return -1
    ptr = [0] * len(srcs)
    b, lo = 0, 0
    for idx, (m, a) in enumerate(zip(row['nodes'], aL)):
        if m < lo:
            return idx
        for s_, L in enumerate(srcs):
            while ptr[s_] < len(L) and L[ptr[s_]][0] <= m:
                b = max(b, L[ptr[s_]][1])
                ptr[s_] += 1
        if idx != 0 and a != 0:
            q = m + a
            if q >= len(row['Cbar']) or not row['Cbar'][q][1] <= b:
                return idx
        lo = m + 1
    return None


# ------------------------------------------------------------------ per-row data and selection
def row_data(r, lfam, fwf):
    s = json.load(open(r['sidecar']))
    cls = G.census_of(s['class'])
    row = dict(r)
    row.update(J=s['J'], nodes=list(s['nodes']), n=s['n'], aL=list(s['a'][:s['n']]), block=cls.block,
               cnt=tuple(cls.counts), k=cls.m, f_fw=s['f_fw'], f_ds=s['f_ds'], f_bf=s['f_bf'],
               Cbar=fam_table(r['fam']), lens_hi=s['lens_hi'])
    if not (len(row['Cbar']) == row['J'] + 1):
        raise ValueError('identity gate failed')
    F = fwf[r['fwkey']]
    if not (F['nodes'] == row['nodes']):
        raise ValueError('identity gate failed')
    row['fwsrc'] = list(zip(F['nodes'], row['f_fw']))
    row['regsrc'] = []
    if r['src'] == 'reg':
        path = os.path.join(CG, 'rows', r['floor_module'].replace('.', '/') + '.lean')
        txt = open(path).read()
        ms = [int(t) for t in re.search(r'def ms : List Nat := \[([^\]]*)\]', txt).group(1).split(',')]
        fs = [int(t) for t in re.search(r'def fs : List Int := \[([^\]]*)\]', txt).group(1).split(',')]
        row['regsrc'] = list(zip(ms, fs))
        row['reg_mod'] = r['floor_module']
    # candidates
    cands = {}      # m -> list of entries
    half = row['J'] // 2
    for j, m in enumerate(row['nodes']):
        if 2 * m > row['J']:
            continue
        vs = lh_vec(row, lfam, m)
        if vs is None:
            continue
        clo = row['Cbar'][m][0]
        for kind in (0, 1):
            e = dict(m=m, kind=kind, Glo=0, ty=[], bty=[], node=j)
            e['v'] = aux_val(row, e, clo, vs)
            cands.setdefault(m, []).append(e)
        # sanity against the shipped floors
        if not (cands[m][0]['v'] == row['f_ds'][j]):
            raise ValueError(repr((row['name'], j, 'ds')))
        if not (cands[m][1]['v'] <= row['f_bf'][j]):
            raise ValueError(repr((row['name'], j, 'bf')))
    row['gen'] = {}
    if r['src'] == 'v2':
        fc = s['floor_cert_v2']
        leaf = json.load(open(r['leaf']))
        lnodes = {n_['node']: n_ for n_ in leaf['nodes']}
        for key, nd in fc['nodes'].items():
            j = int(key)
            m = row['nodes'][j]
            ty = list(fc['targets'][nd['target']]['types'])
            bty = list(fc['B_types'])
            ln = lnodes[j]
            if not (ln['m'] == m and ln['J'] == row['J'] and ln['G_lo'] == nd['G_lo']):
                raise ValueError(repr((row['name'], j)))
            e = dict(m=m, kind=2, Glo=nd['G_lo'], ty=ty, bty=bty, node=j,
                     leaf_ns='Sausage.Census.Gen5Leaf.%s.N%d' % (leaf['module_root'].split('.')[-1], j),
                     leaf_mods=[mm['module'] for mm in ln['modules'] if mm['module'].endswith(('.Pts', '.Glue'))])
            vs = lh_vec(row, lfam, m)
            if not (vs is not None):
                raise ValueError('identity gate failed')
            e['v'] = aux_val(row, e, row['Cbar'][m][0], vs)
            lam = FM.lamInt(ty, bty, row['Cbar'][m][0], lh_dict(vs))
            if not (lam == fc['lambda'].get(key, 0)):
                raise ValueError(repr((row['name'], j, lam, fc['lambda'].get(key))))
            cands.setdefault(m, []).append(e)
            row['gen'][m] = e
    row['cands'] = cands
    return row


def select(row):
    """greedy: free sources FW + REG; at each uncovered node take the largest candidate at a node <= it."""
    chosen = {}                     # m -> entry
    free = sorted(row['fwsrc'] + row['regsrc'])
    cand_list = sorted(((m, e) for m, es in row['cands'].items() for e in es), key=lambda t: t[0])
    b = 0
    fp = cp = 0
    bestc = None                    # the best candidate with key <= current m
    for idx, (m, a) in enumerate(zip(row['nodes'], row['aL'])):
        while fp < len(free) and free[fp][0] <= m:
            b = max(b, free[fp][1]); fp += 1
        while cp < len(cand_list) and cand_list[cp][0] <= m:
            e = cand_list[cp][1]
            if bestc is None or e['v'] > bestc['v']:
                bestc = e
            cp += 1
        if idx == 0 or a == 0:
            continue
        T = row['Cbar'][m + a][1]
        if T <= b:
            continue
        if bestc is None or bestc['v'] < T:
            raise SystemExit('%s: node %d (m %d) threshold %d not coverable (best candidate %s, sources %d)'
                             % (row['name'], idx, m, T, bestc and bestc['v'], b))
        old = chosen.get(bestc['m'])
        if old is None or bestc['v'] > old['v']:
            chosen[bestc['m']] = bestc
        b = max(b, bestc['v'])
    return [chosen[m] for m in sorted(chosen)]


def srcs_of(row, aux):
    return [row['fwsrc'], [(e['m'], e['v']) for e in aux], row['regsrc']]


def plants(row, lfam, aux):
    """(P1) threshold raised past its cover, (P2) a covering entry moved later, (P3) a lens bound raised.  Each must
    be REFUSED; returns (label, moved, refused)."""
    out = []
    srcs = srcs_of(row, aux)
    # running max per node, to find the tightest node and its cover
    ptr = [0] * 3
    b = 0
    tight = None
    for idx, (m, a) in enumerate(zip(row['nodes'], row['aL'])):
        for s_, L in enumerate(srcs):
            while ptr[s_] < len(L) and L[ptr[s_]][0] <= m:
                b = max(b, L[ptr[s_]][1]); ptr[s_] += 1
        if idx and a and m + a + 1 <= row['J'] and row['Cbar'][m + a + 1][1] > b:
            if tight is None or b - row['Cbar'][m + a][1] < tight[0]:
                tight = (b - row['Cbar'][m + a][1], idx, m, a)
    if tight is not None:
        _, idx, m, a = tight
        aL = list(row['aL']); aL[idx] = a + 1
        refused = walk_chk(row, srcs, aL) is not None
        out.append(('P1 threshold node %d a %d -> %d (C̄ hi +%d units)' % (idx, a, a + 1,
                    row['Cbar'][m + a + 1][1] - row['Cbar'][m + a][1]), refused))
    else:
        out.append(('P1 ABSENT (no node whose next threshold exceeds its cover)', None))
    # P2: an auxiliary entry that is the only cover of some node, moved to the next node after that node
    done = False
    for t, e in enumerate(aux):
        aux2 = [dict(x) for x in aux]
        later = [m for m in row['nodes'] if m > e['m'] and 2 * m <= row['J'] and m not in {x['m'] for x in aux}]
        if not later:
            continue
        aux2[t]['m'] = later[0]
        aux2.sort(key=lambda x: x['m'])
        if walk_chk(row, srcs_of(row, aux2)) is not None:
            out.append(('P2 entry m %d moved to m %d' % (e['m'], later[0]), True))
            done = True
            break
    if not done:
        out.append(('P2 NON-DISCRIMINATING (no single moved entry uncovers a node)' if aux else 'P2 ABSENT (no aux)', None))
    # P3: a lens bound read by a DS/BF/GEN entry raised by 2^20, at an entry whose value is its formula's
    done = False
    for t, e in enumerate(aux):
        vs = lh_vec(row, lfam, e['m'])
        for i, (pa, pb) in enumerate(PAIRS6):
            if not present(row['cnt'], pa, pb):
                continue
            ov = {(e['m'], i): vs[i] + 2 ** 20}
            if aux_chk(row, lfam, aux, ov) is not None:
                out.append(('P3 lens (%d,%d) at m %d +2^20' % (pa, pb, e['m']), True))
                done = True
                break
        if done:
            break
    if not done:
        out.append(('P3 NON-DISCRIMINATING' if aux else 'P3 ABSENT (no aux)', None))
    return out


# ------------------------------------------------------------------ Lean text
def ints(xs):
    return ' '.join(str(int(x)) for x in xs)


def aux_flat(aux):
    out = []
    for e in aux:
        out += [e['m'], e['v'], e['kind'], e['Glo'], len(e['ty'])] + list(e['ty']) + [len(e['bty'])] + list(e['bty'])
    return out


def lens_fam_name(row, a, b):
    return LE.fam_name(row['J'], rho_key(row['block'], a), rho_key(row['block'], b))


def lens_chunks(lfam, key, chunk):
    n = len(lfam[key]['nodes'])
    return (n + chunk - 1) // chunk


def ident(name):
    return re.sub(r'[^A-Za-z0-9_]', '_', name)



FW_FAM_CHUNK = 5     # the band chunk of the FW family modules (cnsfw fw_emit.family_text(F, H, 5))
TWO40 = 1 << 40


def fw_row_chunks(row, F, fw_name):
    """The FW row recursion of Census/FWChk.lean (rowGo) split at the family's band chunks: per chunk the node and
    floor slices and the state (acc, prev) reached, recomputed here exactly; the tail after the last FW band.
    Refuses (raises) if a node floor exceeds the recursion's value, i.e. if fwRowCheck would fail."""
    k = row['k']
    nodes, fL = F['nodes'], row['f_fw']
    if len(nodes) != len(fL):
        raise ValueError('FW floor list length differs from the node list')
    W = [band[0][0] for band in F['pieces']]
    A = [[pc[1] for pc in band] for band in F['pieces']]
    B = [[pc[2] for pc in band] for band in F['pieces']]
    for band in F['pieces']:
        if len({pc[0] for pc in band}) != 1:
            raise ValueError('band widths not constant')
    if fL[0] > k * F['c0']:
        raise ValueError('f_0 exceeds k c0')
    acc, prev = k * F['cg2'], k * F['c0']
    ms, fs = nodes[1:], fL[1:]
    chunks = []
    for bands in FWE.chunk_plan(len(W), FW_FAM_CHUNK):
        st0 = (acc, prev)
        for i in bands:
            acc += sum((W[i] * k * a * max(0, TWO40 - (k - 1) * b)) // (TWO40 * TWO40) for a, b in zip(A[i], B[i]))
            prev = min(acc, TWO40)
            if fs[i] > prev:
                raise ValueError('FW floor at band %d exceeds the recursion' % i)
        chunks.append(dict(bands=bands, st0=st0, st1=(acc, prev), M=ms[bands[0]:bands[-1] + 1],
                           FF=fs[bands[0]:bands[-1] + 1]))
    nb = len(W)
    tail_M, tail_F = ms[nb:], fs[nb:]
    for f in tail_F:
        if f > prev:
            raise ValueError('FW floor beyond the bands exceeds the last value')
    return chunks, (acc, prev), tail_M, tail_F, fL[0], nodes[0]


def fw_row_text(row, F, fw_name):
    """Lean lines: the slices, one rowGoS theorem per family chunk, the tail, the node identity and fw_ok."""
    fam = 'Sausage.Census.Gen5FW.%s' % fw_name
    chunks, stT, tM, tF, f0, m0 = fw_row_chunks(row, F, fw_name)
    k = row['k']
    D, T = [], []
    for c, ch in enumerate(chunks):
        D.append('int_list_def FM%d := "%s"' % (c, ints(ch['M'])))
        D.append('int_list_def FF%d := "%s"' % (c, ints(ch['FF'])))
    D.append('int_list_def FMt := "%s"' % ints(tM))
    D.append('int_list_def FFt := "%s"' % ints(tF))
    parts = ['FF%d' % c for c in range(len(chunks))] + ['FFt']
    fl = parts[-1]
    for p_ in reversed(parts[:-1]):
        fl = '%s ++ (%s)' % (p_, fl)
    D.append('/-- The FW floor list of the row (the generator\'s f_fw), in the family\'s band chunks. -/')
    D.append('noncomputable def fL : List Int := %d :: (%s)' % (f0, fl))
    for c, ch in enumerate(chunks):
        a0, p0 = ch['st0']
        a1, p1 = ch['st1']
        T.append('theorem fw%d : rowGoS %d %d %d (FM%d.map Int.toNat) FF%d %s.W%d [%s] [%s] = some (%d, %d) := by\n'
                 '  decide +kernel' % (c, k, a0, p0, c, c, fam, c,
                                       ', '.join('%s.A%d' % (fam, i) for i in ch['bands']),
                                       ', '.join('%s.B%d' % (fam, i) for i in ch['bands']), a1, p1))
    T.append('theorem fwt : rowGo %d %d %d (FMt.map Int.toNat) FFt [] [] [] = true := by decide +kernel'
             % (k, stT[0], stT[1]))
    ms_parts = ['(FM%d.map Int.toNat)' % c for c in range(len(chunks))] + ['(FMt.map Int.toNat)']
    mm = ms_parts[-1]
    for p_ in reversed(ms_parts[:-1]):
        mm = '%s ++ (%s)' % (p_, mm)
    T.append('theorem fw_hn : %s.F.nodes = %d :: (%s) := by decide +kernel' % (fam, m0, mm))
    chain = 'fwt'
    for c in reversed(range(len(chunks))):
        chain = ('rowGo_append %d _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel) fw%d\n      (%s)' % (k, c, chain))
    T.append('/-- The FW row check, from the chunks (`rowGo_append`, `fwRowCheck_of_parts`). -/')
    T.append('theorem fw_ok : fwRowCheck %s.F %d fL = true :=\n  fwRowCheck_of_parts fw_hn rfl (by decide +kernel)\n'
             '    (%s)' % (fam, k, chain))
    return D, T


def module_text(row, aux, lfam, H, lens_chunk, fw_name, aux_override=None, Ffw=None):
    name = ident(row['name'])
    famimp, famconst = fam_const(row['fam'])
    imps = ['SausageLean.Census.FloorAsmChk', 'SausageLean.Census.FWRowChk', 'SausageLean.Small.IntLit', famimp,
            'Gen5Fam.FW.%s' % fw_name]
    gens = [e for e in (aux if aux_override is None else aux_override) if e['kind'] == 2]
    for e in gens:
        pm = [x for x in e['leaf_mods'] if x.endswith('.Pts')][0]
        if pm not in imps:
            imps.append(pm)
    lt = []
    for (a, b) in PAIRS6:
        if present(row['cnt'], a, b):
            ln = lens_fam_name(row, a, b)
            key = ('J%d' % row['J'], str(rho_key(row['block'], a)), str(rho_key(row['block'], b)))
            nc = lens_chunks(lfam, key, lens_chunk)
            if 'Gen5Lens.%s' % ln not in imps:
                imps.append('Gen5Lens.%s' % ln)
            lt.append(' ++ '.join('lensTabOf Sausage.Census.Gen5Lens.%s.D%d' % (ln, c) for c in range(nc)))
        else:
            lt.append('[]')
    n1, d1, n2, d2, n3, d3 = BLOCK_LIT[row['block']]
    av = aux if aux_override is None else aux_override
    L = ['import %s' % i for i in imps]
    L += ['', '/-! Generated by flr_emit (CONTENT-HASH %s): the floor assembly of the census row %s (lem:five-norms; '
          'class %s, grid J = %d, %d nodes): the FW floors of its family, %d auxiliary floors (Dawson-Sankoff, sequential '
          'Bonferroni, general node) checked against the row grid table and the lens tables of lem:app-lens, %d regular '
          'floors, and the node walk that covers every threshold of the certificate. Do not edit; regenerate. -/'
          % (H, row['name'], row['cls'], row['J'], len(row['nodes']), len(av), len(row['regsrc'])),
          '', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
          'namespace Sausage.Census.Gen5Flr.%s' % name, 'open Sausage.Census Sausage.Census.FloorAsm', '']
    L.append('int_list_def nodesI := "%s"' % ints(row['nodes']))
    L.append('int_list_def aI := "%s"' % ints(row['aL']))
    L.append('int_list_def auxI := "%s"' % ints(aux_flat(av)))
    L.append('int_list_def regI := "%s"' % ints([x for p in row['regsrc'] for x in p]))
    L += fw_row_text(row, Ffw, fw_name)[0]
    L.append('')
    L.append('/-- The row data the floor assembly reads. -/')
    L.append('noncomputable def fr : FRow := ⟨⟨%d, %d, %d, %d, %d, %d⟩, %d, %d, %d, %d, nodesI.map Int.toNat, '
             'aI.map Int.toNat, %s⟩' % (n1, d1, n2, d2, n3, d3, row['cnt'][0], row['cnt'][1], row['cnt'][2],
                                        row['J'], famconst))
    L.append('/-- The lens tables of the present pairs (order (0,0), (0,1), (0,2), (1,1), (1,2), (2,2)). -/')
    L.append('noncomputable def lt : List (List (Nat × Int × LensWit)) :=\n  [%s]' % (',\n   '.join(lt)))
    L.append('/-- The auxiliary floors. -/')
    L.append('noncomputable def aux : List AuxE := auxOf auxI')
    L.append('/-- The regular floors (none outside the regular rows). -/')
    L.append('noncomputable def reg : List (Nat × Int) := pairsOf regI')
    L.append('')
    fwD, fwT = fw_row_text(row, Ffw, fw_name)
    L += fwT
    L.append('theorem aux_ok : auxChk fr lt aux = true := by decide +kernel')
    L.append('/-- The leaves of the general entries: node, leaf bound, target points. -/')
    L.append('noncomputable def genL : List (Nat × Int × List Int) := [%s]' % ', '.join(
        '(%d, %d, %s.pts)' % (e['m'], e['Glo'], e['leaf_ns']) for e in gens))
    L.append('theorem gen_ok : genCovChk fr aux genL = true := by decide +kernel')
    L.append('theorem walk_ok : walkChk fr [Sausage.Census.Gen5FW.%s.F.nodes.zip fL, auxSrc aux, reg] = true := by\n'
             '  decide +kernel' % fw_name)
    L += ['', 'end Sausage.Census.Gen5Flr.%s' % name, '']
    return '\n'.join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--rows', default=None, help='regex on row names')
    ap.add_argument('--emit', action='store_true')
    ap.add_argument('--emit-lens', action='store_true')
    ap.add_argument('--emit-fw', action='store_true')
    ap.add_argument('--out', default=OUT)
    ap.add_argument('--lens-chunk', type=int, default=200)
    ap.add_argument('--plant-row', default=None, help='write a plant module (aux value +1) for this row')
    ap.add_argument('--plant-dir', default=os.path.join(REPO, 'scratch', 'censem', 'flr_plants'))
    a = ap.parse_args()
    H = content_hash()
    print('# flr_emit.py CONTENT-HASH %s (over itself + k3_lens_mirror, lens_emit, fw_mirror, fw_emit, floor_mirror, '
          'uni5_engine, gen5_census_v2, leancsim_precision)' % H)
    print('# held: lens chunk %d entries; free sources FW (every node) + regular; aux kinds DS/BF/GEN' % a.lens_chunk)
    print('# tested inequality, in words: a node passes when C̄[m_i + a_i].hi is AT MOST the running maximum of the source '
          'floors with grid index <= m_i; an aux entry passes when its value is AT MOST its formula')
    rows_all = load_rows()
    print('rows %d (uni5 %d, v2 %d, reg %d)' % (len(rows_all), sum(r['src'] == 'uni5' for r in rows_all),
                                                sum(r['src'] == 'v2' for r in rows_all),
                                                sum(r['src'] == 'reg' for r in rows_all)))
    lfam = lens_families(rows_all)
    fwf = fw_families(rows_all)
    print('lens families %d, FW families %d' % (len(lfam), len(fwf)))
    rows = [r for r in rows_all if a.rows is None or re.search(a.rows, r['name'])]
    tot = dict(aux=0, ds=0, bf=0, gen=0, fail=0, plants_bad=0)
    for r in rows:
        row = row_data(r, lfam, fwf)
        aux = select(row)
        fa = aux_chk(row, lfam, aux)
        fw = walk_chk(row, srcs_of(row, aux))
        pl = plants(row, lfam, aux)
        bad = [lab for lab, ref in pl if ref is False]
        kinds = [e['kind'] for e in aux]
        tot['aux'] += len(aux); tot['ds'] += kinds.count(0); tot['bf'] += kinds.count(1); tot['gen'] += kinds.count(2)
        ok = fa is None and fw is None
        tot['fail'] += not ok
        tot['plants_bad'] += len(bad)
        print('%-36s %-4s J %5d nodes %5d aux %3d (ds %d bf %d gen %d) reg %3d  aux_chk %s walk %s  plants: %s'
              % (row['name'], row['src'], row['J'], len(row['nodes']), len(aux), kinds.count(0), kinds.count(1),
                 kinds.count(2), len(row['regsrc']), 'PASS' if fa is None else 'FAIL@%d' % fa,
                 'PASS' if fw is None else 'FAIL@%s' % fw,
                 '; '.join('%s %s' % (lab, {True: 'REFUSED', False: 'ACCEPTED!', None: ''}[ref]) for lab, ref in pl)),
              flush=True)
        if not ok:
            continue
        fw_name = FWE.fam_name(r['fwkey'])
        if a.emit:
            d = os.path.join(a.out, 'Gen5Flr')
            os.makedirs(d, exist_ok=True)
            open(os.path.join(d, ident(row['name']) + '.lean'), 'w').write(
                module_text(row, aux, lfam, H, a.lens_chunk, fw_name, Ffw=fwf[r['fwkey']]))
            rec = dict(row=row['name'], cls=row['cls'], src=row['src'], module='Gen5Flr.%s' % ident(row['name']),
                       emitter_hash=H, fw_family=fw_name, fw_module='Gen5Fam.FW.%s' % fw_name,
                       lens_modules=sorted({'Gen5Lens.%s' % lens_fam_name(row, x, y) for (x, y) in PAIRS6
                                            if present(row['cnt'], x, y)}),
                       reg_module=row.get('reg_mod'), gen=[dict(m=e['m'], node=e['node'], leaf_ns=e['leaf_ns'],
                                                                leaf_modules=e['leaf_mods']) for e in aux
                                                           if e['kind'] == 2],
                       aux=len(aux), sidecar=os.path.relpath(row['sidecar'], REPO),
                       sidecar_sha256=hashlib.sha256(open(row['sidecar'], 'rb').read()).hexdigest())
            json.dump(rec, open(os.path.join(a.out, '_rows', ident(row['name']) + '.flr.json'), 'w'), indent=1)
        if a.plant_row and row['name'] == a.plant_row and aux:
            aux2 = [dict(e) for e in aux]
            aux2[0]['v'] += 1
            os.makedirs(a.plant_dir, exist_ok=True)
            txt = module_text(row, aux, lfam, H, a.lens_chunk, fw_name, aux_override=aux2, Ffw=fwf[r['fwkey']])
            txt = txt.replace('namespace Sausage.Census.Gen5Flr.', 'namespace Sausage.Census.Gen5FlrPlant.').replace(
                'end Sausage.Census.Gen5Flr.', 'end Sausage.Census.Gen5FlrPlant.')
            path = os.path.join(a.plant_dir, 'Plant_' + ident(row['name']) + '.lean')
            open(path, 'w').write(txt)
            print('plant module (aux[0] value +1 at m %d) -> %s' % (aux[0]['m'], path))
    print('TOTAL rows %d  aux %d (ds %d, bf %d, gen %d)  FAIL %d  plants accepted %d'
          % (len(rows), tot['aux'], tot['ds'], tot['bf'], tot['gen'], tot['fail'], tot['plants_bad']))
    if a.emit_lens:
        emit_lens(lfam, a, H)
    if a.emit_fw:
        emit_fw(fwf, a)
    print('FLR-DONE %s' % ('PASS' if tot['fail'] == 0 and tot['plants_bad'] == 0 else 'FAIL'))


def emit_lens(lfam, a, H):
    """every lens family, through lens_emit's witnesses and twin (each entry replayed; an orientation gate per family)."""
    LE.D.TAB64 = LE.D.parse_tab() if LE.D.TAB64 is None else LE.D.TAB64
    mp = LE.mp
    mp.mp.dps = 40
    HL = LE.content_hash()
    rv = lambda r: mp.sqrt(8) if r == '2s2' else mp.mpf(r.numerator) / r.denominator
    for key, F in sorted(lfam.items()):
        J, ra, rb = F['J'], F['ra'], F['rb']
        g_true = U.sep_angle(rv(ra), rv(rb))
        tab, tight = [], None
        for m, lh in zip(F['nodes'], F['lens']):
            x_true = U.mp.pi * m / J
            w = LE.witness(J, m, ra, rb, x_true, g_true)
            ok, V = LE.lens_chk(J, m, ra, rb, lh, w)
            if not ok:
                raise SystemExit('emit_lens %s m = %d REFUSED by the twin' % ('/'.join(key), m))
            if V < U.lens5(x_true, g_true) * 2 ** 64:
                raise SystemExit('emit_lens %s m = %d below lens5 (R1)' % ('/'.join(key), m))
            if w[0] == 'closed' and (tight is None or (lh << 24) - V < tight[0]):
                tight = ((lh << 24) - V, len(tab), m, lh, V)
            tab.append((m, lh, w))
        if tight is not None:
            _, ti, m, lh, V = tight
            if LE.lens_chk(J, m, ra, rb, (V >> 24) - 1, tab[ti][2])[0]:
                raise SystemExit('emit_lens %s: ORIENTATION GATE accepted an entry under its enclosure' % '/'.join(key))
        name, text = LE.emit_module(J, ra, rb, tab, a.lens_chunk, key, HL, len(set(F['rows'])))
        d = os.path.join(a.out, 'Gen5Lens')
        os.makedirs(d, exist_ok=True)
        open(os.path.join(d, name + '.lean'), 'w').write(text)
        print('lens family %-28s entries %5d chunks %2d  tightest slack %s' % (
            '/'.join(key), len(tab), (len(tab) + a.lens_chunk - 1) // a.lens_chunk,
            '%.3f' % (tight[0] / 2.0 ** 24) if tight else '-'), flush=True)


def emit_fw(fwf, a):
    HF = FWE.content_hash()
    for key, F0 in sorted(fwf.items()):
        F = FWM.build_family(F0)
        res = FWM.check_family(F, plants=False)
        if not res['head'][0] or res['fail'] or res['r1'] or res['row_bad']:
            raise SystemExit('emit_fw: MIRROR REFUSES %s' % '/'.join(key))
        name, text = FWE.family_text(F, HF, 5)
        out = os.path.join(a.out, 'Gen5Fam', 'FW', name + '.lean')
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, 'w').write(text)
        print('FW family %-26s nodes %5d bands %4d rows %3d' % ('/'.join(key), len(F['nodes']), len(F['W']),
                                                               len(F['rows'])), flush=True)


if __name__ == '__main__':
    main()
