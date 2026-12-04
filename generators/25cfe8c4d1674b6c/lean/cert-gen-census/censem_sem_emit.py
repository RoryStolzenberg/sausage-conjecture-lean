#!/usr/bin/env python3
r"""censem_sem_emit.py -- lane censem, 2026-10-15.  The production emitter of the census row-semantics certificate
modules (lean/plans/census.md sections 19.U, 19.V).

For every row the census consumes -- the 343 selected uni5 A = empty rows (records rows/_rows/<row>.json, selected
from MANIFEST.tsv: floor_type A=empty, grid not J38400), the 49 gen5_census_v2 general rows (rows/_rows/*.dpv2.json)
and the 10 regular rows (rows/_rows/*.dpreg.json) -- it writes, under rows/Gen5Sem/<row>/:
    Data.lean    the row literal `row : CRow` (Census/RowChk.lean) and the segment accumulators `accs`
    Head.lean    head_ok   : row.headOk = true
    B<w>.lean    b<w>      : row.bandChunkOk (w * 256) (min 256 (row.n - w * 256)) = true
    S<v>.lean    s<w>      : row.segChunk m0 512 w accs[w] = some accs[w + 1], chunks 4v .. 4v + 3
    Match.lean   match_ok  : row.censusBandsMatch cert = true;  cbar_eq : cert.Cbar = row.Cbar
    Sem.lean     sem_ok    : row.rowSemChk = true, and
                 bundle    : row.rowSemChk = true ∧ famGridChkFrom row.J 0 row.Cbar = true ∧
                             row.censusBandsMatch cert = true ∧ cert.Cbar = row.Cbar ∧ dpCheckBar cert = true
                 -- every hypothesis of RowSem's `CRow.census_row_bound` except the floors (`FloorsOk`).
and, once per grid-table family, rows/Gen5Sem/Fam/<fam>/F<k>.lean (chunks of 1000 entries) and Glue.lean
    fam_ok : famGridChkFrom J 0 Cbar = true.
The literals are the row's sidecar; the plain w_{L1} kernels become R = 1 with mu_1 = 0, L0 = L1, a_1 the least grid
index with hi(c cos a) <= lo(sin a), k^< = k (Census/RowSem.lean `census_list_bound` needs k^< >= the near count).
The segment accumulators and every other check come from the big-integer replay lean/research/censem/
u5_rowsem_mirror.py (imported), which must PASS on the row, else the row is REFUSED.

REFUSALS (nothing is written for a refused row): sidecar sha256 differs from its record; engine or emitter hash
outside the allowlists (the pooled sets are printed); the mirror fails the row; the cert's scalars (js, sL, deltaHi,
target) parsed from its data module differ from the sidecar's.  The cert's band literals are compared in the kernel
by match_ok.

Usage:
  python3 -u censem_sem_emit.py emit [--rows R1,R2,...] [--out DIR] [--plant b|s] [--workers N]
  python3 -u censem_sem_emit.py list                 the 402 rows with kind, J, bands, family
"""
import argparse, csv, glob, hashlib, json, os, re, sys
from fractions import Fraction
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
REPO = os.path.dirname(LEAN)
RS = os.path.join(LEAN, 'research', 'censem')
sys.path.insert(0, RS)
sys.path.insert(0, HERE)
import u5_rowsem_mirror as M
import leancsim_precision as D

ROWS = os.path.join(HERE, 'rows')
BLOCK = {'W': (2, 1, 51, 25, 11, 5), 'B3a': (51, 25, 21, 10, 11, 5), 'B3b': (21, 10, 11, 5, 12, 5)}
ENGINES = {'uni5': {'c618b69a0b3134ca'}, 'v2': {'327e2e2939188442'}, 'reg': {'8b23e4e903f30e56'}}
EMITTERS = {'uni5': {'03d8c92019749eb9', '49a8f412a53c9b82'}, 'v2': {'0a936fe6040f369e'}, 'reg': {'34115fe933848297'}}
NSP = {'uni5': ('Gen5Data', 'Gen5Thm', 'Sausage.Small.DP.Gen5Row'),
       'v2': ('Gen5Data.V2', 'Gen5Thm.V2', 'Sausage.Small.DP.Gen5RowV2'),
       'reg': ('Gen5Data.Reg', 'Gen5Thm.Reg', 'Sausage.Small.DP.Gen5RowReg')}
BB = 256          # bands per band-chunk theorem
SB, SW, SPM = 512, 8, 4   # panels per segment chunk, chunks, chunks per module
FW = 1000         # grid-table entries per family chunk


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(RS, 'u5_rowsem_mirror.py'),
              os.path.join(HERE, 'leancsim_precision.py'), os.path.join(HERE, 'uni5_engine.py')):
        h.update(open(f, 'rb').read())
    return h.hexdigest()[:16]


def sha256(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def records():
    """The 402 consumed rows: (kind, record dict)."""
    out = []
    lines = [l for l in open(os.path.join(HERE, 'MANIFEST.tsv')) if not l.startswith('#')]
    for r in csv.DictReader(lines, delimiter='\t'):
        if r['floor_type'] == 'A=empty' and not r['grid'].startswith('J38400'):
            name = os.path.basename(r['thm_top'])[:-5]
            out.append(('uni5', json.load(open(os.path.join(ROWS, '_rows', name + '.json')))))
    for f in sorted(glob.glob(os.path.join(ROWS, '_rows', '*.dpv2.json'))):
        out.append(('v2', json.load(open(f))))
    for f in sorted(glob.glob(os.path.join(ROWS, '_rows', '*.dpreg.json'))):
        out.append(('reg', json.load(open(f))))
    return out


def mod_of(path):
    return path.split('rows/')[1][:-5].replace('/', '.')


def ints(xs):
    return ' '.join(str(int(x)) for x in xs)


def parse_scalars(data_top):
    txt = open(os.path.join(REPO, data_top)).read()
    out = {}
    for k in ('js', 'sL', 'deltaHi', 'target'):
        m = re.search(r'^def %s : (?:Nat|Int) := (-?\d+)$' % k, txt, re.M)
        out[k] = int(m.group(1)) if m else None
    return out


def header(what, rowname, sidecar_sha, h):
    return ('/-! Generated by cert-gen-census/censem_sem_emit.py (CONTENT-HASH %s): the row-semantics checks '
            '(Census/RowChk.lean; lem:dp-sound, prop:norm-kernel (iii), lem:norm-classes) of census row %s, from its '
            'sidecar (sha256 %s). Do not edit. THIS MODULE: %s -/' % (h, rowname, sidecar_sha, what))


def emit_row(job):
    kind, rec, outdir, plant, h = job
    D.TAB64 = D.parse_tab() if D.TAB64 is None else D.TAB64
    name = rec['name']
    sc = os.path.join(REPO, rec['sidecar'])
    why = []
    if sha256(sc) != rec['sidecar_sha256']:
        why.append('sidecar sha256')
    if rec['engine_hash'] not in ENGINES[kind]:
        why.append('engine hash %s' % rec['engine_hash'])
    if rec['emitter_hash'] not in EMITTERS[kind]:
        why.append('emitter hash %s' % rec['emitter_hash'])
    mrec = dict(src=kind, sidecar=rec['sidecar'], fam=rec['fam_module'])
    out = M.check_row(mrec)
    if out['fails']:
        why.append('mirror: ' + ';'.join(out['fails'][:4]))
    row = M.Row(mrec)
    s, J, n, cls = row.s, row.J, row.n, row.cls
    dpre, tpre, nsp = NSP[kind]
    data_top = 'lean/cert-gen-census/rows/%s/%s.lean' % (dpre.replace('.', '/'), name)
    thm_top = 'lean/cert-gen-census/rows/%s/%s.lean' % (tpre.replace('.', '/'), name)
    if not os.path.exists(os.path.join(REPO, data_top)) or not os.path.exists(os.path.join(REPO, thm_top)):
        why.append('cert modules missing')
    else:
        sca = parse_scalars(data_top)
        if (sca['js'], sca['sL'], sca['deltaHi'], sca['target']) != (s['js'], s['s'], s['deltaHi'], s['target']):
            why.append('cert scalars %s' % sca)
    if why:
        return dict(name=name, kind=kind, refused=why)
    fam_mod = mod_of(rec['fam_module'])
    fam_ns = 'Sausage.Small.DP.Gen5Fam.' + fam_mod.split('.')[-1]
    cert = '%s.%s.cert' % (nsp, name)
    if row.plain:
        rungs, mu, kless = out['rungs'], [(0, 1)], cls.m
        L0 = row.L1
    else:
        rungs, kless = list(s['rungs']), s['k_less']
        mu = [(Fraction(v).numerator, Fraction(v).denominator) for v in s['mu']]
        L0 = row.L0
    ga, gb = out['ga_gb']
    b = list(s['b'])
    accs = out['accs']
    tag = ''
    if plant == 'b':
        cand = [i for i in range(n) if b[i] != 1 << 40]
        i0 = cand[len(cand) // 2]
        b[i0] += 1 << 20
        tag = ' PLANT: b[%d] + 2^20.' % i0
    if plant == 's':
        accs = list(accs)
        accs[SW] = (accs[SW][0] + (1 << 40), accs[SW][1] + (1 << 40))
        tag = ' PLANT: the last segment accumulator raised by 2^40.'
    shash = rec['sidecar_sha256']
    root = 'Gen5Sem.%s' % name
    ns = 'Sausage.Census.Gen5Sem.%s' % name
    d = os.path.join(outdir, 'Gen5Sem', name)
    os.makedirs(d, exist_ok=True)
    files = {}
    pre = ['set_option maxRecDepth 100000', '', 'namespace %s' % ns,
           'open Sausage.Census.RowChk Sausage.Census.Chk', '']
    # Data
    L = ['import SausageLean.Census.RowChk', 'import SausageLean.Small.IntLit', 'import %s' % fam_mod, '',
         header('the row literal `row` and the segment accumulators `accs`.' + tag, name, shash, h), ''] + pre
    L += ['int_list_def nodesI := "%s"' % ints(s['nodes']),
          'int_list_def bI := "%s"' % ints(b),
          'int_list_def aI := "%s"' % ints(s['a'][:n]),
          'int_list_def cI := "%s"' % ints(s['c'][:n]),
          'int_list_def dI := "%s"' % ints(int(v) for v in s['inD'][:n]),
          'int_list_def gI := "%s"' % ints(s['g']), '',
          'noncomputable def row : CRow where',
          '  blk := ⟨%d, %d, %d, %d, %d, %d⟩' % BLOCK[cls.block],
          '  c0 := %d' % cls.counts[0], '  c1 := %d' % cls.counts[1], '  c2 := %d' % cls.counts[2],
          '  J := %d' % J, '  nodes := nodesI.map Int.toNat', '  Cbar := %s.Cbar' % fam_ns,
          '  L0n := %d' % L0.numerator, '  L0d := %d' % L0.denominator,
          '  rungs := [%s]' % ', '.join(str(q) for q in rungs),
          '  mu := [%s]' % ', '.join('(%d, %d)' % m for m in mu),
          '  kless := %d' % kless, '  ga := %d' % ga, '  gb := %d' % gb,
          '  bL := bI', '  aL := aI.map Int.toNat', '  cL := cI.map Int.toNat', '  inDL := dI.map (· == 1)',
          '  lastInD := %s' % ('true' if s['inD'][n] else 'false'),
          '  sL := %d' % s['s'], '  deltaHi := %d' % s['deltaHi'], '  target := %d' % s['target'],
          '  charge := %d' % s['charge'], '  gL := gI', '  qth := %d' % s['q_theta'], '  js := %d' % s['js'], '',
          'def accs : List Sausage.Cert.DI := [%s]' % ', '.join('⟨%d, %d⟩' % a_ for a_ in accs), '',
          'end %s' % ns]
    files['Data'] = L
    L = ['import %s.Data' % root, '', header('head_ok.', name, shash, h), ''] + pre
    L += ['theorem head_ok : row.headOk = true := by decide +kernel', '', 'end %s' % ns]
    files['Head'] = L
    W = (n + BB - 1) // BB
    for w in range(W):
        L = ['import %s.Data' % root, '', header('band chunk %d of %d.' % (w, W), name, shash, h), ''] + pre
        L += ['theorem b%d : row.bandChunkOk (%d * %d) (min %d (row.n - %d * %d)) = true := by decide +kernel'
              % (w, w, BB, BB, w, BB), '', 'end %s' % ns]
        files['B%d' % w] = L
    m0 = s['nodes'][0]
    NV = SW // SPM
    for v in range(NV):
        L = ['import %s.Data' % root, '', header('segment chunks %d to %d.' % (SPM * v, SPM * v + SPM - 1), name,
                                                 shash, h), ''] + pre
        for w in range(SPM * v, SPM * v + SPM):
            L += ['theorem s%d : row.segChunk %d %d %d ⟨%d, %d⟩ = some ⟨%d, %d⟩ := by'
                  % (w, m0, SB, w, accs[w][0], accs[w][1], accs[w + 1][0], accs[w + 1][1]), '  decide +kernel']
        L += ['', 'end %s' % ns]
        files['S%d' % v] = L
    L = ['import %s.Data' % root, 'import %s' % mod_of(data_top), '', header('match_ok, cbar_eq.', name, shash, h),
         ''] + pre
    L += ['theorem match_ok : row.censusBandsMatch %s = true := by decide +kernel' % cert, '',
          'theorem cbar_eq : %s.Cbar = row.Cbar := rfl' % cert, '', 'end %s' % ns]
    files['Match'] = L
    imps = (['import SausageLean.Census.RowGlue', 'import %s.Head' % root] +
            ['import %s.B%d' % (root, w) for w in range(W)] + ['import %s.S%d' % (root, v) for v in range(NV)] +
            ['import %s.Match' % root, 'import %s' % mod_of(thm_top),
             'import Gen5Sem.Fam.%s.Glue' % fam_mod.split('.')[-1]])
    L = imps + ['', header('the assembly sem_ok and the bundle of the row-bound hypotheses.', name, shash, h),
                ''] + pre
    L += ['theorem bands_ok : allIdxB row.bandCheckAt row.n = true :=',
          '  CRow.bands_of_chunks (B := %d) (W := %d) (by norm_num) (by decide +kernel)' % (BB, W),
          '    (fun w hw => by',
          '      interval_cases w',
          '      exacts [%s])' % ', '.join('b%d' % w for w in range(W)), '',
          'theorem s_ok : row.sOk = true :=',
          '  CRow.sOk_of_chunks (m0 := %d) (by decide +kernel) accs rfl' % m0,
          '    (fun w hw => by',
          '      interval_cases w',
          '      exacts [%s])' % ', '.join('⟨_, _, rfl, rfl, s%d⟩' % w for w in range(SW)),
          '    ⟨_, rfl, by decide +kernel⟩', '',
          'theorem sem_ok : row.rowSemChk = true := CRow.rowSemChk_of head_ok bands_ok s_ok', '',
          '/-- Every hypothesis of the row bound except the floors. -/',
          'theorem bundle : row.rowSemChk = true ∧ famGridChkFrom row.J 0 row.Cbar = true ∧',
          '    row.censusBandsMatch %s = true ∧ %s.Cbar = row.Cbar ∧' % (cert, cert),
          '    Sausage.Small.DP.dpCheckBar %s = true :=' % cert,
          '  ⟨sem_ok, Sausage.Census.Gen5Sem.Fam.%s.fam_ok, match_ok, cbar_eq, %s.%s.dpCheck_ok⟩'
          % (fam_mod.split('.')[-1], nsp, name), '', 'end %s' % ns]
    files['Sem'] = L
    for k, L in files.items():
        open(os.path.join(d, k + '.lean'), 'w').write('\n'.join(L) + '\n')
    order = ['Data', 'Head'] + ['B%d' % w for w in range(W)] + ['S%d' % v for v in range(NV)] + ['Match', 'Sem']
    return dict(name=name, kind=kind, refused=None, J=J, n=n, W=W, fam=fam_mod.split('.')[-1], famJ=J,
                modules=['%s.%s' % (root, k) for k in order], deps=[mod_of(data_top), mod_of(thm_top), fam_mod],
                b_margin=out['b_margin_units40'], s_margin=out['s_margin_units40'])


def emit_family(fam, J, outdir, h):
    fam_mod = 'Gen5Fam.' + fam
    fam_ns = 'Sausage.Small.DP.Gen5Fam.' + fam
    ns = 'Sausage.Census.Gen5Sem.Fam.%s' % fam
    d = os.path.join(outdir, 'Gen5Sem', 'Fam', fam)
    os.makedirs(d, exist_ok=True)
    K = (J + 1 + FW - 1) // FW
    hdr = ('/-! Generated by cert-gen-census/censem_sem_emit.py (CONTENT-HASH %s): the grid-table check '
           '(Census/RowChk.lean famGridChkFrom) of the census grid-table family %s (J = %d). Do not edit. '
           'THIS MODULE: %%s -/' % (h, fam, J))
    mods = []
    for k in range(K):
        L = ['import SausageLean.Census.RowChk', 'import %s' % fam_mod, '', hdr % ('entries %d to %d.' % (
            k * FW, min(J, k * FW + FW - 1))), '', 'set_option maxRecDepth 100000', '', 'namespace %s' % ns,
             'open Sausage.Census.RowChk', '',
             'theorem f%d : famGridChkFrom %d (0 + %d * %d) ((%s.Cbar.drop (%d * %d)).take %d) = true := by'
             % (k, J, k, FW, fam_ns, k, FW, FW), '  decide +kernel', '', 'end %s' % ns]
        open(os.path.join(d, 'F%d.lean' % k), 'w').write('\n'.join(L) + '\n')
        mods.append('Gen5Sem.Fam.%s.F%d' % (fam, k))
    L = (['import SausageLean.Census.RowGlue'] + ['import Gen5Sem.Fam.%s.F%d' % (fam, k) for k in range(K)] +
         ['', hdr % 'the assembly fam_ok.', '', 'namespace %s' % ns, 'open Sausage.Census.RowChk', '',
          'theorem fam_ok : famGridChkFrom %d 0 %s.Cbar = true :=' % (J, fam_ns),
          '  famGridChkFrom_of_chunks (W := %d) (by norm_num) %d 0 _ (by decide +kernel)' % (FW, K),
          '    (fun k hk => by', '      interval_cases k', '      exacts [%s])' % ', '.join('f%d' % k for k in range(K)),
          '', 'end %s' % ns])
    open(os.path.join(d, 'Glue.lean'), 'w').write('\n'.join(L) + '\n')
    mods.append('Gen5Sem.Fam.%s.Glue' % fam)
    return mods


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['emit', 'list'])
    ap.add_argument('--rows', default=None)
    ap.add_argument('--out', default=ROWS)
    ap.add_argument('--plant', default=None, choices=[None, 'b', 's'])
    ap.add_argument('--workers', type=int, default=8)
    ap.add_argument('--records', default=None, help='write the per-row emission records (JSON) here')
    a = ap.parse_args()
    h = content_hash()
    recs = records()
    print('# censem_sem_emit.py CONTENT-HASH %s; rows %d (uni5 %d, v2 %d, reg %d)' % (
        h, len(recs), sum(k == 'uni5' for k, _ in recs), sum(k == 'v2' for k, _ in recs),
        sum(k == 'reg' for k, _ in recs)))
    print('# pooled engine hashes %s; emitter hashes %s' % (
        sorted({r['engine_hash'] for _, r in recs}), sorted({r['emitter_hash'] for _, r in recs})))
    if a.rows:
        want = set(a.rows.split(','))
        recs = [x for x in recs if x[1]['name'] in want]
    if a.cmd == 'list':
        for k, r in recs:
            print(k, r['name'], r['J'], r.get('fam'))
        return
    with Pool(a.workers) as pool:
        res = pool.map(emit_row, [(k, r, a.out, a.plant, h) for k, r in recs], chunksize=1)
    fams = {}
    nref = 0
    for r in res:
        if r['refused']:
            nref += 1
            print('REFUSED %s (%s): %s' % (r['name'], r['kind'], '; '.join(r['refused'])))
        else:
            fams[r['fam']] = r['famJ']
            print('EMITTED %s (%s) J %d n %d band-chunks %d modules %d b-margin %.3f s-margin %.4g' % (
                r['name'], r['kind'], r['J'], r['n'], r['W'], len(r['modules']), r['b_margin'] or -1, r['s_margin']))
    fam_mods = {f: emit_family(f, J, a.out, h) for f, J in sorted(fams.items())}
    for f, ms in fam_mods.items():
        print('FAMILY %s modules %d' % (f, len(ms)))
    if a.records:
        json.dump(dict(content_hash=h, rows=res, families=fam_mods), open(a.records, 'w'), indent=1)
    print('SEM-EMIT-DONE emitted %d refused %d families %d' % (len(res) - nref, nref, len(fam_mods)))


if __name__ == '__main__':
    main()
