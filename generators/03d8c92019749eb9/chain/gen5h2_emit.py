#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5h2_emit.py -- helper gen5h2 for lane gen5, 2026-10-09.  STATUS: LIVE.

Writes the d = 5 census DP rows as Lean modules in leansmall5's `DPCertBar` format (the FORMAT AUTHORITY:
chain/registry.d/dpcertbar-format--leansmall5.md, incl. its 2026-10-09 REVISION), from the sidecar JSONs of
uni5 (chain/uni5_out/emit/UniRow/R_<class>_<grid>.json, the A = EMPTY rows) and gen5 (chain/gen5_out/rows/, the
closure classes: the same DP keys plus an opaque `floor_cert`).

Shape (the authority's revision, and lean/cert-gen-small/dpgen48.py, its generator for J = 4800 rows, which is
the measured instance: lean/plans/small.md section 3f):
  * every list is data through `int_list_def` / `int_pair_list_def` (lean/SausageLean/Small/IntLit.lean), every
    data definition `noncomputable`; literal modules SEPARATE from theorem modules;
  * one grid table per (J, table content): Gen5Fam/CbarJ<J>_<h8>.lean (`Cbar`, `tp`), h8 = sha256 of the table;
  * a band of J + 1 cells is checked in pieces of CHUNK = 1000 cells (`cellsPart`, Small/DPChunk.lean), chained by
    `cellsFull_split` / `cellsEnd_split` -- the exact take/drop shape of dpgen48.py; J + 1 <= 1000 keeps the
    authority's one-declaration-per-band template;
  * a row whose cells fit one module (<= CELLS_PER_MODULE) is TWO modules: Gen5Data/<Name>.lean (P, S, bands,
    `cert`) and Gen5Thm/<Name>.lean (band theorems, `walk_ok`, `dpCheck_ok : dpCheckBar cert = true`);
    a larger row is split into band GROUPS: Gen5Data/<Name>/D<g>.lean (P, S, B of group g),
    Gen5Data/<Name>.lean (`cert`, imports every D<g>), Gen5Thm/<Name>/T<g>.lean (group g's band theorems; imports
    D<g> and D<g+1>, the next band's data), Gen5Thm/<Name>.lean (the assembly).
    CELLS_PER_MODULE = 560 000 is dpgen48's measured band group (116 bands x 4801 cells: 1 891 s, 3.2 GB peak);
  * a list longer than SEG = 4801 entries (the longest list any compiled row carries: dpgen48's J = 4800 bands)
    is written as <= SEG-entry `int_list_def` segments joined by `++` (only the J >= 9600 rows) -- a form NOBODY
    HAS COMPILED; the alternative, one 38 401-entry literal, is equally uncompiled.
The module roots are Gen5Fam / Gen5Data / Gen5Thm (not bare Fam / Data / Thm, which could collide with another
lean_lib's top-level names in the one lake workspace).  A lakefile entry would read:
  [[lean_lib]] name = "Gen5Rows"  srcDir = "../chain/gen5_out/lean"  roots = []
               globs = ["Gen5Fam.+", "Gen5Data.+", "Gen5Thm.+"]

Soundness path: P, S are not stored in a sidecar; they are REBUILT by uni5_engine.dp_exact (deterministic in
(b, Cbar, a, c, inD)), the rebuilt verdict integer s + P_0(j_s) - Delta must EQUAL the sidecar's `value`, and
uni5_engine.check_cert (Python big integers, a separate code path) must pass at the sidecar's target, before
any file is written.  Any mismatch or missing key is a REFUSAL (rule 11): the row is not emitted, a
`_rows/<Name>.refused.json` record says why, and the run exits non-zero.  Refusals are raised, never asserted
(asserts vanish under -O).

Usage:
  python3 -u gen5h2_emit.py [--glob G ...] [--out DIR] [--only NAME ...] [--max-rows N] [--skip-existing]
Default globs: uni5_out/emit/UniRow/R_*.json and gen5_out/rows/R_*.json (relative to chain/).  Rows are emitted
in increasing cell count (the J = 38400 rows last).  Budget: --max-rows (rows), no wall clock (rule 5).
Per-row timings go to <out>/gen5h2_emit.log (a log, never a result file).
"""
import argparse, glob, hashlib, json, math, os, resource, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import uni5_engine as U   # noqa: E402  (read-only import)
import mpmath as mp       # noqa: E402

OUT_DEFAULT = os.path.join(HERE, 'gen5_out', 'lean')
DEFAULT_GLOBS = [os.path.join(HERE, 'uni5_out', 'emit', 'UniRow', 'R_*.json'),
                 os.path.join(HERE, 'gen5_out', 'rows', 'R_*.json')]
CHUNK = 1000                # cells per piece declaration (dpgen48.py's CHUNK)
CELLS_PER_MODULE = 560000   # cells per theorem module (dpgen48.py's measured band group, 116 x 4801)
SEG = 4801                  # longest single int_list_def (dpgen48.py's J = 4800 band lists)
# mpmath precision of the run that produced a sidecar, by its engine content hash.  The uni5 v1 shards
# (c618b69a0b3134ca) ran at 30 digits (uni5_emit.py's comment: v1's lens ruler imported species1_dp_v3, which set
# mp.dps = 30 at import); v2 (db4b80cff565bc02) pins 40.  gen5 sidecars carry `mp_dps` explicitly, which wins.
KNOWN_DPS = {'c618b69a0b3134ca': 30, 'db4b80cff565bc02': 40}
NS_ROW = 'Sausage.Small.DP.Gen5Row'
NS_FAM = 'Sausage.Small.DP.Gen5Fam'


class Refuse(Exception):
    pass


def refuse(msg):
    raise Refuse(msg)


def content_hash(extra=()):
    """sha256[:16] of this file plus uni5_engine.py (its one project-local import; rule 15), plus `extra` files
    (a caller that imports this module passes itself)."""
    h = hashlib.sha256()
    for fn in tuple(extra) + (os.path.abspath(__file__), os.path.join(HERE, 'uni5_engine.py')):
        with open(fn, 'rb') as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 22), b''):
            h.update(blk)
    return h.hexdigest()


def tree_sha(paths, root=REPO):
    """sha256 over 'relpath<TAB>sha256(file)<LF>' for each path, in the given order (the manifest's tree hash)."""
    h = hashlib.sha256()
    for p in paths:
        h.update(('%s\t%s\n' % (os.path.relpath(p, root), sha256_file(p))).encode())
    return h.hexdigest()


def sanitize(s):
    return s.replace('-', '_').replace('.', 'p')


def row_name(sc):
    return sanitize('R_%s_%s' % (sc['class'], sc['grid']))


def source_of(path):
    return 'gen5' if os.path.sep + 'gen5_out' + os.path.sep in os.path.abspath(path) else 'uni5'


# ---------------------------------------------------------------- rebuild + recheck ------------------------------
REQUIRED = ('class', 'grid', 'J', 'nodes', 'n', 'b', 'a', 'c', 'inD', 'js', 's', 'deltaHi', 'target', 'value',
            'clears', 'P', 'ULP', 'content_hash', 'kernel', 'k_less', 'charge')


def select_dps(sc):
    if 'mp_dps' in sc:
        return int(sc['mp_dps'])
    h = sc.get('content_hash')
    if h in KNOWN_DPS:
        return KNOWN_DPS[h]
    refuse('no mp_dps and unknown engine hash %r: the rebuild precision is not determined' % h)


_TABS = {}


def cbar_table(J, dps):
    """The grid table exactly as uni5_engine.Grid builds it (and uni5_emit.py rebuilds it), at `dps` digits."""
    key = (J, dps)
    if key not in _TABS:
        mp.mp.dps = dps
        h = U.PI / J
        Cbar = [U.encl(U.cap5(q * h), clamp01=True) for q in range(J + 1)]
        Cbar[J] = (U.TWO_P - U.ULP, U.TWO_P)
        Cbar[0] = (0, U.ULP)
        _TABS[key] = (h, Cbar)
    return _TABS[key]


def make_grid(J, dps, nodes):
    h, Cbar = cbar_table(J, dps)
    g = U.Grid.__new__(U.Grid)
    g.J, g.h = J, h
    g.Cbar = Cbar
    g.Clo = np.array([c[0] for c in Cbar], dtype=np.int64)
    g.Chi = np.array([c[1] for c in Cbar], dtype=np.int64)
    g.m, g.n = list(nodes), len(nodes) - 1
    return g


def validate(sc):
    for k in REQUIRED:
        if k not in sc:
            refuse('sidecar lacks key %r' % k)
    if sc['P'] != U.P or sc['ULP'] != U.ULP:
        refuse('scale P = %r, ULP = %r differ from the engine (%d, %d)' % (sc['P'], sc['ULP'], U.P, U.ULP))
    J, n, nodes = sc['J'], sc['n'], sc['nodes']
    if len(nodes) != n + 1 or nodes[-1] != J or any(nodes[i] >= nodes[i + 1] for i in range(n)) or nodes[0] < 0:
        refuse('node list is not 0 <= m_0 < ... < m_n = J with n + 1 entries')
    if len(sc['b']) != n or not (len(sc['a']) == len(sc['c']) == len(sc['inD']) == n + 1):
        refuse('b has %d entries (want n = %d); a, c, inD %d, %d, %d (want n + 1)'
               % (len(sc['b']), n, len(sc['a']), len(sc['c']), len(sc['inD'])))
    if not (0 <= sc['js'] <= J):
        refuse('js = %r outside [0, J]' % sc['js'])
    if any(not (0 <= v <= J) for v in sc['a']) or any(not (0 <= v <= J) for v in sc['c']):
        refuse('some a_i or c_i outside [0, J]')
    if J % 2:
        refuse('J = %d is odd' % J)


def rebuild(sc):
    """(grid, st, Pt, St, value, dps) for a sidecar, or a Refuse."""
    validate(sc)
    dps = select_dps(sc)
    g = make_grid(sc['J'], dps, sc['nodes'])
    st = {'a': list(sc['a']), 'c': list(sc['c']), 'inD': list(sc['inD']), 'js': sc['js']}
    b = [int(v) for v in sc['b']]
    try:
        Pt, St = U.dp_exact(g, b, st)
    except AssertionError as e:
        refuse('dp_exact range assertion: %s' % e)
    value = int(sc['s']) + int(Pt[0][sc['js']]) - int(sc['deltaHi'])
    if value != sc['value']:
        refuse('rebuilt verdict integer %d differs from the sidecar value %d' % (value, sc['value']))
    ok, why = U.check_cert(g, b, st, Pt, St, int(sc['s']), int(sc['deltaHi']), int(sc['target']))
    if not ok:
        refuse('big-integer recheck failed: %s' % why)
    if sc['clears'] is not True:
        refuse('sidecar clears = %r' % sc['clears'])
    if not value >= sc['target']:
        refuse('value %d below target %d' % (value, sc['target']))
    return g, st, Pt, St, value, dps


# ---------------------------------------------------------------- Lean text --------------------------------------
def ints(xs):
    if isinstance(xs, np.ndarray):
        xs = xs.tolist()
    return ' '.join(str(int(v)) for v in xs)


def pairs(xs):
    return ' '.join('%d %d' % (int(a), int(b)) for (a, b) in xs)


def segments(L):
    """Split [0, L) into k = ceil(L / SEG) near-equal pieces."""
    k = -(-L // SEG)
    w = -(-L // k)
    return [(s, min(s + w, L)) for s in range(0, L, w)]


def list_def(name, xs, is_pair=False):
    """`int_list_def` (or `int_pair_list_def`) lines defining `name`; > SEG entries become segments joined by ++."""
    cmd, ty, fmt = (('int_pair_list_def', 'List (Int × Int)', pairs) if is_pair
                    else ('int_list_def', 'List Int', ints))
    L = len(xs)
    if L <= SEG:
        return ['%s %s := "%s"' % (cmd, name, fmt(xs))]
    out, names = [], []
    for k, (lo, hi) in enumerate(segments(L)):
        nm = '%s_s%d' % (name, k)
        names.append(nm)
        out.append('%s %s := "%s"' % (cmd, nm, fmt(xs[lo:hi])))
    expr = names[-1]
    for nm in reversed(names[:-1]):
        expr = '%s ++ (%s)' % (nm, expr)
    out.append('noncomputable def %s : %s := %s' % (name, ty, expr))
    return out


def lint(v):
    v = int(v)
    return '(%d)' % v if v < 0 else '%d' % v


def lbool(v):
    return 'true' if v else 'false'


def doc(text):
    return '/-! %s -/' % text.replace('-/', '- /')


def fam_name(J, Cbar):
    h = hashlib.sha256(pairs(Cbar).encode()).hexdigest()
    return 'CbarJ%d_%s' % (J, h[:8]), h


def drops(c, x):
    for _ in range(c):
        x = '(List.drop %d %s)' % (CHUNK, x)
    return x


def j0(c):
    return '0' + ' + %d' % CHUNK * c if c else '0'


def band_theorems(i, n, J, lastInD):
    """The cell-check declarations of band i: the authority's template for J + 1 <= CHUNK, else dpgen48.py's
    pieces (`cellsPart` on take/drop, chained by cellsFull_split / cellsEnd_split)."""
    K = -(-(J + 1) // CHUNK)
    t = []
    if i < n - 1:
        X = ['(bandG Cbar B%d.m)' % i, 'B%d.P' % i, 'B%d.S' % i, '(bandG Cbar B%d.m)' % (i + 1), 'B%d.P' % (i + 1)]
        head = 'tp B%d.b B%d.a B%d.c B%d.inD' % (i, i + 1, i + 1, i + 1)
        stmt = 'cellsFull %s 0 %s = true' % (head, ' '.join(X))
        if K == 1:
            return ['theorem w%d : %s := by decide +kernel' % (i, stmt)]
        for c in range(K):
            if c < K - 1:
                args = ' '.join('(List.take %d %s)' % (CHUNK, drops(c, x)) for x in X)
                t.append('theorem w%d_%d : cellsPart %s (List.drop %d %s).head? (%s) %s = true := by\n'
                         '  decide +kernel' % (i, c, head, CHUNK, drops(c, X[2]), j0(c), args))
            else:
                args = ' '.join(drops(c, x) for x in X)
                t.append('theorem w%d_%d : cellsFull %s (%s) %s = true := by\n  decide +kernel'
                         % (i, c, head, j0(c), args))
        proof = 'w%d_%d' % (i, K - 1)
        for c in range(K - 2, -1, -1):
            proof = 'cellsFull_split %d w%d_%d (%s)' % (CHUNK, i, c, proof)
        t.append('theorem w%d : %s :=\n  %s\n' % (i, stmt, proof))
    else:
        X = ['(bandG Cbar B%d.m)' % i, 'B%d.P' % i]
        head = 'tp B%d.b %s' % (i, lastInD)
        stmt = 'cellsEnd %s %s = true' % (head, ' '.join(X))
        if K == 1:
            return ['theorem wEnd : %s := by decide +kernel' % stmt]
        for c in range(K):
            if c < K - 1:
                args = ' '.join('(List.take %d %s)' % (CHUNK, drops(c, x)) for x in X)
            else:
                args = ' '.join(drops(c, x) for x in X)
            t.append('theorem wEnd_%d : cellsEnd %s %s = true := by\n  decide +kernel' % (c, head, args))
        proof = 'wEnd_%d' % (K - 1)
        for c in range(K - 2, -1, -1):
            proof = 'cellsEnd_split %d wEnd_%d (%s)' % (CHUNK, c, proof)
        t.append('theorem wEnd : %s :=\n  %s\n' % (stmt, proof))
    return t


def assembly(n, lastInD):
    a = ['theorem walk_ok : walk tp %s (B0.toBand Cbar) [%s] = true := by'
         % (lastInD, ', '.join('B%d.toBand Cbar' % i for i in range(1, n)))]
    for i in range(n - 1):
        a.append('  refine (walk_cons_iff ..).2 ⟨w%d, ?_⟩' % i)
    a.append('  exact wEnd\n')
    a.append('theorem dpCheck_ok : dpCheckBar cert = true :=\n'
             '  dpCheckBar_of_walk cert rfl (by decide +kernel) (by decide +kernel) walk_ok\n')
    return a


def write_atomic(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + '.tmp%d' % os.getpid()
    with open(tmp, 'w') as f:
        f.write(text)
    os.replace(tmp, path)
    return path


def gate_record(sc):
    if 'gate_fires' in sc:
        return ('orientation gate (sidecar `gate_fires`): %s; held settings %s'
                % (sc['gate_fires'], json.dumps(sc.get('held'), sort_keys=True)))
    return ('orientation gate: NOT RECORDED in this sidecar (uni5 v1 rows carry no gate field; the generating '
            'engine run logs it, uni5_REPORT.md section 1.6)')


def groups_for(n, J):
    gsz = max(1, CELLS_PER_MODULE // (J + 1))
    return [list(range(g, min(g + gsz, n))) for g in range(0, n, gsz)]


def emit_row(sidecar_path, outdir, log):
    t0 = time.process_time()
    raw = open(sidecar_path, 'rb').read()
    sc_sha = hashlib.sha256(raw).hexdigest()
    sc = json.loads(raw)
    del raw
    name = row_name(sc) if 'class' in sc and 'grid' in sc else os.path.basename(sidecar_path)
    rec_dir = os.path.join(outdir, '_rows')
    try:
        g, st, Pt, St, value, dps = rebuild(sc)
    except Refuse as e:
        write_atomic(os.path.join(rec_dir, name + '.refused.json'),
                     json.dumps({'name': name, 'sidecar': os.path.relpath(sidecar_path, REPO),
                                 'sidecar_sha256': sc_sha, 'refused': str(e), 'emitter_hash': content_hash()},
                                indent=1, sort_keys=True) + '\n')
        log('REFUSED %s (%s): %s' % (name, os.path.relpath(sidecar_path, REPO), e))
        return None
    t1 = time.process_time()
    J, n, nodes, b = sc['J'], sc['n'], sc['nodes'], [int(v) for v in sc['b']]
    lastInD = lbool(sc['inD'][n])
    myh = content_hash()
    fam, fam_sha = fam_name(J, g.Cbar)
    famp = os.path.join(outdir, 'Gen5Fam', fam + '.lean')
    if not os.path.exists(famp):
        s = ['import SausageLean.Small.IntLit\n',
             doc('Generated by chain/gen5h2_emit.py (CONTENT-HASH %s, over gen5h2_emit.py + uni5_engine.py): the grid '
                 'table of the d = 5 census rows at J = %d. Cbar[q] = outward enclosure of C_5(q pi / J) '
                 '(uni5_engine.cap5 = (2 - 3 cos t + cos^3 t)/4 in mpmath at %d digits, floor/ceil at 2^%d then '
                 'minus/plus ULP = %d units, clamped to [0, 2^%d]; Cbar[0] = (0, %d), Cbar[J] = (2^%d - %d, 2^%d)), '
                 'q = 0..%d. Table sha256 %s; first written from a %d-digit rebuild -- the file is named by its CONTENT, '
                 'so every row whose rebuilt table has this sha256 imports it, at any precision. Do not edit.'
                 % (myh, J, dps, U.P, U.ULP, U.P, U.ULP, U.P, U.ULP, U.P, J, fam_sha, dps)),
             '\nset_option maxHeartbeats 0\n',
             'namespace %s.%s\n' % (NS_FAM, fam)]
        s += list_def('Cbar', g.Cbar, is_pair=True)
        s.append('def tp : Int := ((2 ^ %d : Nat) : Int)\n' % U.P)
        s.append('end %s.%s\n' % (NS_FAM, fam))
        write_atomic(famp, '\n'.join(s))
    ns = '%s.%s' % (NS_ROW, name)
    opens = 'open Sausage.Small.DP %s.%s\n' % (NS_FAM, fam)
    K = -(-(J + 1) // CHUNK)
    groups = groups_for(n, J)
    cells = n * (J + 1)
    hdr = ('Generated by chain/gen5h2_emit.py (CONTENT-HASH %s over gen5h2_emit.py + uni5_engine.py) from the %s '
           'sidecar %s (sha256 %s; sidecar engine %s hash %s; rebuilt at mpmath %d digits): census class %s '
           '(lem:five-norms, lem:norm-classes), grid %s (J = %d, n = %d bands, nodes on the U-grid, %d cells, '
           '%s), kernel %s (prop:norm-kernel (iii), generalised), k^< = %d, charge %d, s %d, Delta %d, '
           'target %d, certified value %d (value >= target is the verdict: target <= s + P_0(j_s) - Delta). '
           '%s. The P_i, S_i below were REBUILT by uni5_engine.dp_exact, the rebuilt value checked equal to the '
           "sidecar's and uni5_engine.check_cert passed (big integers) before this file was written. Semantic "
           'literals (b_i, floors and their ingredients) are in the sidecar%s. Do not edit.'
           % (myh, source_of(sidecar_path), os.path.relpath(sidecar_path, REPO), sc_sha, sc.get('generator', '?'),
              sc['content_hash'], dps, sc['class'], sc['grid'], J, n, cells,
              ('one declaration per band' if K == 1 else 'each band in %d pieces of <= %d cells' % (K, CHUNK)),
              sc['kernel'], sc['k_less'], sc['charge'], sc['s'], sc['deltaHi'], sc['target'], value,
              gate_record(sc), (' and the floor certificate in %s.floor_cert.json' % name) if 'floor_cert' in sc
              else ''))
    data_mods, thm_mods = [], []
    band_line = lambda i: ('noncomputable def B%d : BandBar := ⟨%s, %d, P%d, %s, %d, %d, %s⟩'
                           % (i, lint(b[i]), nodes[i], i, ('S%d' % i) if i < n - 1 else '[]', sc['a'][i],
                              sc['c'][i], lbool(sc['inD'][i])))

    def band_data(i):
        out = list_def('P%d' % i, Pt[i])
        if i < n - 1:
            out += list_def('S%d' % i, St[i])
        out.append(band_line(i))
        return out

    scalars = ['def js : Nat := %d' % sc['js'], 'def sL : Int := %s' % lint(sc['s']),
               'def deltaHi : Int := %s' % lint(sc['deltaHi']), 'def target : Int := %s\n' % lint(sc['target'])]
    cert_line = ('noncomputable def cert : DPCertBar := ⟨%d, %d, js, sL, deltaHi, target, Cbar, [%s], %s⟩\n'
                 % (U.P, J, ', '.join('B%d' % i for i in range(n)), lastInD))
    dtop = os.path.join(outdir, 'Gen5Data', name + '.lean')
    ttop = os.path.join(outdir, 'Gen5Thm', name + '.lean')
    if len(groups) == 1:
        s = ['import SausageLean.Small.DPCertBarDefs\nimport SausageLean.Small.IntLit\nimport Gen5Fam.%s\n' % fam,
             doc(hdr + ' THIS MODULE: the data (P<i>, S<i>, B<i>, cert).'), '\nset_option maxHeartbeats 0\n',
             'namespace %s\n%s' % (ns, opens)] + scalars
        for i in range(n):
            s += band_data(i)
        s += [cert_line, 'end %s\n' % ns]
        data_mods.append(write_atomic(dtop, '\n'.join(s)))
        t = ['import Gen5Data.%s\n' % name,
             doc(hdr + ' THIS MODULE: the band cell checks, `walk_ok` and `dpCheck_ok`.'),
             '\nset_option maxHeartbeats 0\n', 'namespace %s\n%s' % (ns, opens)]
        for i in range(n):
            t += band_theorems(i, n, J, lastInD)
        t += assembly(n, lastInD)
        t.append('end %s\n' % ns)
        thm_mods.append(write_atomic(ttop, '\n'.join(t)))
    else:
        for gi, bands in enumerate(groups):
            s = ['import SausageLean.Small.DPCertBarDefs\nimport SausageLean.Small.IntLit\n',
                 doc('Generated by chain/gen5h2_emit.py (CONTENT-HASH %s): row %s, the data of bands %d..%d (group %d '
                     'of %d). The row header is in Gen5Data/%s.lean. Do not edit.'
                     % (myh, name, bands[0], bands[-1], gi, len(groups), name)),
                 '\nset_option maxHeartbeats 0\n', 'namespace %s\nopen Sausage.Small.DP\n' % ns]
            for i in bands:
                s += band_data(i)
            s.append('end %s\n' % ns)
            data_mods.append(write_atomic(os.path.join(outdir, 'Gen5Data', name, 'D%d.lean' % gi), '\n'.join(s)))
        s = [''.join('import Gen5Data.%s.D%d\n' % (name, gi) for gi in range(len(groups)))
             + 'import Gen5Fam.%s\n' % fam,
             doc(hdr + ' THIS MODULE: the row certificate `cert` over the %d data groups.' % len(groups)),
             '\nset_option maxHeartbeats 0\n', 'namespace %s\n%s' % (ns, opens)] + scalars + [cert_line,
                                                                                             'end %s\n' % ns]
        data_mods.append(write_atomic(dtop, '\n'.join(s)))
        for gi, bands in enumerate(groups):
            imps = 'import Gen5Data.%s.D%d\n' % (name, gi)
            if gi + 1 < len(groups):
                imps += 'import Gen5Data.%s.D%d\n' % (name, gi + 1)
            t = [imps + 'import Gen5Fam.%s\n' % fam,
                 doc('Generated by chain/gen5h2_emit.py (CONTENT-HASH %s): row %s, the cell checks of bands %d..%d '
                     '(group %d of %d), %s. The row header is in Gen5Thm/%s.lean. Do not edit.'
                     % (myh, name, bands[0], bands[-1], gi, len(groups),
                        'one declaration per band' if K == 1 else
                        'each band in %d pieces of <= %d cells (`cellsPart`), chained by `cellsFull_split` / '
                        '`cellsEnd_split`' % (K, CHUNK), name)),
                 '\nset_option maxHeartbeats 0\n', 'namespace %s\n%s' % (ns, opens)]
            for i in bands:
                t += band_theorems(i, n, J, lastInD)
            t.append('end %s\n' % ns)
            thm_mods.append(write_atomic(os.path.join(outdir, 'Gen5Thm', name, 'T%d.lean' % gi), '\n'.join(t)))
        t = ['import Gen5Data.%s\n' % name + ''.join('import Gen5Thm.%s.T%d\n' % (name, gi)
                                                      for gi in range(len(groups))),
             doc(hdr + ' THIS MODULE: the assembly `walk_ok`, `dpCheck_ok` over the %d theorem groups.' % len(groups)),
             '\nset_option maxHeartbeats 0\n', 'namespace %s\n%s' % (ns, opens)]
        t += assembly(n, lastInD)
        t.append('end %s\n' % ns)
        thm_mods.append(write_atomic(ttop, '\n'.join(t)))
    fc_path = None
    if 'floor_cert' in sc:
        fc_path = write_atomic(os.path.join(outdir, 'Gen5Data', name + '.floor_cert.json'),
                               json.dumps(sc['floor_cert'], sort_keys=True, separators=(',', ':')) + '\n')
    t2 = time.process_time()
    rel = lambda p: os.path.relpath(p, REPO)
    nbytes = sum(os.path.getsize(p) for p in data_mods + thm_mods)
    rec = {'name': name, 'class': sc['class'], 'grid': sc['grid'], 'source': source_of(sidecar_path),
           'sidecar': rel(sidecar_path), 'sidecar_sha256': sc_sha, 'engine_hash': sc['content_hash'],
           'generator': sc.get('generator'), 'emitter_hash': myh, 'mp_dps': dps, 'J': J, 'n': n,
           'cells': cells, 'K': K, 'groups': len(groups), 'fam': fam, 'fam_module': rel(famp),
           'fam_sha256_table': fam_sha, 'data_modules': [rel(p) for p in data_mods],
           'thm_modules': [rel(p) for p in thm_mods], 'floor_cert': rel(fc_path) if fc_path else None,
           'value': value, 'target': sc['target'], 'margin_T': sc.get('margin_T'),
           'ints_PS': int(sum(len(x) for x in Pt) + sum(len(x) for x in St if x is not None)),
           'kernel': sc['kernel'], 'charge': sc['charge'],
           'floor_type': floor_type(sc), 'lean_bytes': nbytes}
    write_atomic(os.path.join(rec_dir, name + '.json'), json.dumps(rec, indent=1, sort_keys=True) + '\n')
    rp = os.path.join(rec_dir, name + '.refused.json')
    if os.path.exists(rp):
        os.remove(rp)
    log('EMIT %s J=%d n=%d cells=%d K=%d groups=%d modules=%d bytes=%d rebuild_cpu_s=%.1f write_cpu_s=%.1f '
        'maxrss_MB=%d' % (name, J, n, cells, K, len(groups), len(data_mods) + len(thm_mods), nbytes, t1 - t0,
                          t2 - t1, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024))
    return rec


def floor_type(sc):
    fc = sc.get('floor_cert')
    if fc is None:
        return 'A=empty'
    kinds = sorted({v.get('kind') for v in fc.get('nodes', {}).values()})
    if not kinds:
        return 'unknown'
    return 'general' if 'general' in kinds else '+'.join(kinds)


def sidecar_cells(path):
    """n (J + 1) without parsing the whole file: n and J sit in the first 2 kB of every sidecar."""
    import re
    head = open(path, 'rb').read(4096).decode('utf-8', 'replace')
    mJ, mn = re.search(r'"J":\s*(\d+)', head), re.search(r'"n":\s*(\d+)', head)
    if not (mJ and mn):
        return float('inf')
    return int(mn.group(1)) * (int(mJ.group(1)) + 1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--glob', action='append', help='sidecar glob(s); default: the uni5 and gen5 row trees')
    ap.add_argument('--out', default=OUT_DEFAULT)
    ap.add_argument('--only', action='append', help='emit only these row names (R_..., sanitised)')
    ap.add_argument('--max-rows', type=int, default=None, help='work budget in rows (rule 5)')
    ap.add_argument('--max-cells', type=int, default=None, help='skip rows above this many cells')
    ap.add_argument('--min-cells', type=int, default=0, help='skip rows below this many cells')
    ap.add_argument('--skip-existing', action='store_true',
                    help='skip a row whose record exists with the same sidecar sha256 and emitter hash')
    args = ap.parse_args()
    globs = args.glob or DEFAULT_GLOBS
    paths = sorted({p for gl in globs for p in glob.glob(gl)})
    paths.sort(key=lambda p: (sidecar_cells(p), p))
    os.makedirs(args.out, exist_ok=True)
    logf = open(os.path.join(args.out, 'gen5h2_emit.log'), 'a')

    def log(msg):
        print(msg, flush=True)
        logf.write(msg + '\n')
        logf.flush()

    myh = content_hash()
    log('# gen5h2_emit START emitter %s globs %s rows %d CHUNK %d CELLS_PER_MODULE %d SEG %d out %s'
        % (myh, globs, len(paths), CHUNK, CELLS_PER_MODULE, SEG, os.path.relpath(args.out, REPO)))
    done = refused = skipped = 0
    for p in paths:
        if args.max_rows is not None and done + refused >= args.max_rows:
            log('# budget --max-rows %d reached' % args.max_rows)
            break
        cells = sidecar_cells(p)
        if (args.max_cells is not None and cells > args.max_cells) or cells < args.min_cells:
            continue
        if args.only:
            nm = sanitize(os.path.basename(p)[:-5])
            if nm not in args.only:
                continue
        if args.skip_existing:
            nm = sanitize(os.path.basename(p)[:-5])
            rp = os.path.join(args.out, '_rows', nm + '.json')
            if os.path.exists(rp):
                r = json.load(open(rp))
                if r.get('emitter_hash') == myh and r.get('sidecar_sha256') == sha256_file(p):
                    skipped += 1
                    continue
        rec = emit_row(p, args.out, log)
        if rec is None:
            refused += 1
        else:
            done += 1
    log('# gen5h2_emit END emitted %d refused %d skipped %d' % (done, refused, skipped))
    sys.exit(1 if refused else 0)


if __name__ == '__main__':
    main()
