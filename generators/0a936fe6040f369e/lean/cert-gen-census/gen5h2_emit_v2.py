#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5h2_emit_v2.py -- lane leancfix, 2026-10-12: a versioned copy of gen5h2_emit.py (helper gen5h2 for lane gen5,
2026-10-09), which stays unchanged because its content hash is stamped in every DP row already emitted.  STATUS: LIVE.

THIS VERSION reads the sidecars of gen5_census_v2.py (the general-floor classes re-certified on the integrated S^2
leaf): the same DP keys as a gen5 sidecar, with `floor_cert_v2` (the leaf panels, emitted as Lean by
gen5leaf_emit.py into Gen5Leaf.<row>) in place of v1's opaque `floor_cert`.  Changes against gen5h2_emit.py, and
nothing else: (1) module roots Gen5Data.V2.<row> / Gen5Thm.V2.<row> (files Gen5Data/V2/, Gen5Thm/V2/) and namespace
Sausage.Small.DP.Gen5RowV2.<row> -- a v2 row whose re-selected grid equals its v1 grid has the v1 row's name but
different b, so the v1 roots would collide (the lakefile's Gen5Data.+ / Gen5Thm.+ globs already cover V2); (2) the
records are _rows/<row>.dpv2.json (refusals _rows/<row>.dpv2.refused.json) and the log gen5h2_emit_v2.log; (3) the
rebuild precision of the v2 generator (KNOWN_DPS); (4) a sidecar without `floor_cert_v2`, or from another
generator, is refused; the header names the Gen5Leaf tree instead of a floor_cert copy, and the gate record says
where the v2 generator's gate is logged; (5) no default glob.  The rest of this docstring is the copied emitter's.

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
  [[lean_lib]] name = "Gen5Rows"  srcDir = "cert-gen-census/rows"  roots = []
               globs = ["Gen5Fam.+", "Gen5Data.+", "Gen5Thm.+"]

Soundness path: P, S are not stored in a sidecar; they are REBUILT by uni5_engine.dp_exact (deterministic in
(b, Cbar, a, c, inD)), the rebuilt verdict integer s + P_0(j_s) - Delta must EQUAL the sidecar's `value`, and
uni5_engine.check_cert (Python big integers, a separate code path) must pass at the sidecar's target, before
any file is written.  Any mismatch or missing key is a REFUSAL (rule 11): the row is not emitted, a
`_rows/<Name>.dpv2.refused.json` record says why, and the run exits non-zero.  Refusals are raised, never asserted
(asserts vanish under -O).

Usage:
  python3 -u gen5h2_emit_v2.py --glob G [--glob G ...] [--out DIR] [--only NAME ...] [--max-rows N] [--skip-existing]
Default globs: uni5_out/emit/UniRow/R_*.json and gen5_out/rows/R_*.json (relative to chain/).  Rows are emitted
in increasing cell count (the J = 38400 rows last).  Budget: --max-rows (rows), no wall clock (rule 5).
Per-row timings go to <out>/gen5h2_emit_v2.log (a log, never a result file).
"""
import argparse, glob, hashlib, json, math, os, resource, sys, time
import numpy as np

HERE = os.path.dirname(os.path.realpath(__file__))
CHAIN = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'chain')   # campaign data and READ-ONLY rulers
LEAN = os.path.dirname(HERE)           # the Lean package root: module headers cite paths relative to it
REPO = os.path.dirname(LEAN)
sys.path.insert(0, HERE)
import uni5_engine as U   # noqa: E402  (read-only import)
import mpmath as mp       # noqa: E402

OUT_DEFAULT = os.path.join(HERE, 'rows')
CHUNK = 1000                # cells per piece declaration (dpgen48.py's CHUNK)
CELLS_PER_MODULE = 560000   # cells per theorem module (dpgen48.py's measured band group, 116 x 4801)
SEG = 4801                  # longest single int_list_def (dpgen48.py's J = 4800 band lists)
CHUNK_FORM = True           # J + 1 > CHUNK: literal chunks (Simplex/RowChunk.lean), not take/drop pieces
# mpmath precision of the run that produced a sidecar, by its engine content hash.  The uni5 v1 shards
# (c618b69a0b3134ca) ran at 30 digits (uni5_emit.py's comment: v1's lens ruler imported species1_dp_v3, which set
# mp.dps = 30 at import); v2 (db4b80cff565bc02) pins 40.  gen5 sidecars carry `mp_dps` explicitly, which wins.
# gen5_census_v2.py sidecars carry no `mp_dps`; its grids are built at uni5_engine's import-time setting, 40 digits
# (the generator never calls gen5_slice_v2.rulers, the one place that lowers it).  The rebuild's exact value equality
# and check_cert confirm it per row; an unknown generator hash is refused.
KNOWN_DPS = {'327e2e2939188442': 40}
GENERATOR_V2 = 'lean/cert-gen-census/gen5_census_v2.py'
NS_ROW = 'Sausage.Small.DP.Gen5RowV2'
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
    return 'gen5_census_v2'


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
    if sc.get('generator') != GENERATOR_V2 or 'floor_cert_v2' not in sc:
        refuse('not a gen5_census_v2.py sidecar (generator %r, floor_cert_v2 %s)'
               % (sc.get('generator'), 'present' if 'floor_cert_v2' in sc else 'absent'))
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



# ---------------------------------------------------------------- the chunk form (J + 1 > CHUNK) ----------------------
RECDEPTH = 'set_option maxRecDepth 1000000\n'


def nest(names):
    """Right-nested append `a ++ (b ++ (... ++ z))` of Lean names."""
    return names[-1] if len(names) == 1 else '%s ++ (%s)' % (names[0], nest(names[1:]))


def chunk_lens(J):
    K = -(-(J + 1) // CHUNK)
    return [CHUNK] * (K - 1) + [J + 1 - CHUNK * (K - 1)]


def emit_cbar_chunks(outdir, fam, Cbar, myh):
    """Gen5Fam/<fam>_cb.lean: the grid table in aligned literal chunks `Cb_q` of CHUNK entries, and `CbPad`
    (2 CHUNK copies of the last entry: `bandG` pads with it, and a slice can start up to CHUNK - 1 entries
    into the padding).  Nothing here is trusted: each band's `hG_i : bandG Cbar m_i = G_i` is decided against
    the family's own `Cbar`."""
    p = os.path.join(outdir, 'Gen5Fam', fam + '_cb.lean')
    if os.path.exists(p):
        return p
    Q = -(-len(Cbar) // CHUNK)
    s = ['import SausageLean.Small.IntLit\n',
         doc('Generated by cert-gen-census/gen5h2_emit_v2.py (CONTENT-HASH %s): the grid table of family %s in '
             'literal chunks of %d entries, for the band slices of the chunk-form rows. Do not edit.'
             % (myh, fam, CHUNK)),
         '\n' + RECDEPTH, 'namespace %s.%s\n' % (NS_FAM, fam)]
    for q in range(Q):
        s.append('int_pair_list_def Cb_%d := "%s"' % (q, pairs(Cbar[CHUNK * q:CHUNK * (q + 1)])))
    s.append('noncomputable def CbPad : List (Int × Int) := List.replicate %d (%d, %d)'
             % ((2 * CHUNK,) + tuple(int(v) for v in Cbar[-1])))
    s.append('\nend %s.%s\n' % (NS_FAM, fam))
    return write_atomic(p, '\n'.join(s))


def gslice(Cbar, m, c, L):
    """The Lean expression of `take L (drop (CHUNK c) (bandG Cbar m))` on the chunks of `Cbar`, checked here
    against the same slice of `bandG` (`Cbar.drop m ++ replicate (min m |Cbar|) last`)."""
    Q = -(-len(Cbar) // CHUNK)
    o = m + CHUNK * c
    q, rr = divmod(o, CHUNK)
    last = tuple(Cbar[-1])
    if q >= Q:
        expr, lst, rr = 'CbPad', [last] * (2 * CHUNK), 0      # the slice lies wholly in the padding
    elif q == Q - 1:
        expr, lst = 'Cb_%d ++ CbPad' % q, [tuple(v) for v in Cbar[CHUNK * q:]] + [last] * (2 * CHUNK)
    else:
        expr = 'Cb_%d ++ (Cb_%d ++ CbPad)' % (q, q + 1)
        lst = [tuple(v) for v in Cbar[CHUNK * q:CHUNK * (q + 2)]] + [last] * (2 * CHUNK)
    band = [tuple(v) for v in Cbar[m:]] + [last] * min(m, len(Cbar))
    if not (lst[rr:rr + L] == band[CHUNK * c:CHUNK * c + L] and len(lst[rr:rr + L]) == L):
        refuse('gslice mismatch at m=%d chunk %d' % (m, c))
    return 'List.take %d (List.drop %d (%s))' % (L, rr, expr)


def band_checks_chunk(i, n, K, lastInD):
    """Band i's pieces on its literal chunks (Simplex/RowChunk.lean), and the band theorem, of the statement of
    `band_theorems`, by `cellsFull_chunk` after rewriting both `bandG` by `hG`."""
    t = []
    if i < n - 1:
        head = 'tp B%d.b B%d.a B%d.c B%d.inD' % (i, i + 1, i + 1, i + 1)
        for c in range(K):
            args = 'g%d_%d P%d_%d S%d_%d g%d_%d P%d_%d' % (i, c, i, c, i, c, i + 1, c, i + 1, c)
            if c < K - 1:
                t.append('theorem w%d_%d : cellsPart %s (S%d_%d).head? %d %s = true := by decide +kernel'
                         % (i, c, head, i, c + 1, CHUNK * c, args))
            else:
                t.append('theorem w%d_%d : cellsFull %s %d %s = true := by decide +kernel' % (i, c, head, CHUNK * c, args))
        proof = 'w%d_%d' % (i, K - 1)
        for c in range(K - 2, -1, -1):
            proof = 'Sausage.Simplex.RowChunk.cellsFull_chunk w%d_%d (%s)' % (i, c, proof)
        t.append('theorem w%d : cellsFull %s 0 (bandG Cbar B%d.m) B%d.P B%d.S (bandG Cbar B%d.m) B%d.P = true := by\n'
                 '  rw [hG%d, hG%d]\n  exact %s\n' % (i, head, i, i, i, i + 1, i + 1, i, i + 1, proof))
    else:
        head = 'tp B%d.b %s' % (i, lastInD)
        for c in range(K):
            t.append('theorem wEnd_%d : cellsEnd %s g%d_%d P%d_%d = true := by decide +kernel' % (c, head, i, c, i, c))
        proof = 'wEnd_%d' % (K - 1)
        for c in range(K - 2, -1, -1):
            proof = 'Sausage.Simplex.RowChunk.cellsEnd_chunk (by decide +kernel) wEnd_%d (%s)' % (c, proof)
        t.append('theorem wEnd : cellsEnd %s (bandG Cbar B%d.m) B%d.P = true := by\n  rw [hG%d]\n  exact %s\n'
                 % (head, i, i, i, proof))
    return t


def emit_chunked(outdir, name, fam, Cbar, J, n, nodes, b, sc, Pt, St, lastInD, hdr, scalars, cert_line, ns, opens,
                 myh):
    """The chunk-form modules of a row with J + 1 > CHUNK, always in band groups, so that the row's scalars (s,
    Delta, target) sit only in the top data module and the assembly, never in a module the cell walks import:
      Gen5Data/<Name>/D<g>.lean  P_i, S_i in literal chunks, the band slices g_i_c of the table, G_i, hG_i, B_i;
      Gen5Thm/<Name>/T<g>.lean   the cell checks of the group's bands on the chunks (`cellsPart`), each band
                                 assembled by `RowChunk.cellsFull_chunk`; imports D<g> and D<g+1>;
      Gen5Data/<Name>.lean       js, sL, deltaHi, target, `cert`;
      Gen5Thm/<Name>.lean        `walk_ok`, `dpCheck_ok`."""
    K = -(-(J + 1) // CHUNK)
    lens = chunk_lens(J)
    cuts = lambda L: [L[CHUNK * c:CHUNK * c + lens[c]] for c in range(K)]
    groups = groups_for(n, J)
    cbp = emit_cbar_chunks(outdir, fam, Cbar, myh)
    data_mods, thm_mods = [], []
    for gi, bands in enumerate(groups):
        s = ['import SausageLean.Small.DPCertBarDefs\nimport SausageLean.Small.IntLit\nimport Gen5Fam.%s\n'
             'import Gen5Fam.%s_cb\n' % (fam, fam),
             doc('Generated by cert-gen-census/gen5h2_emit_v2.py (CONTENT-HASH %s): row %s, the data of bands %d..%d '
                 '(group %d of %d): P_i, S_i in literal chunks of %d cells, the band slices of the grid table and '
                 'B_i. The row header is in Gen5Data/V2/%s.lean. Do not edit.'
                 % (myh, name, bands[0], bands[-1], gi, len(groups), CHUNK, name)),
             '\nset_option maxHeartbeats 0\n' + RECDEPTH, 'namespace %s\n%s' % (ns, opens)]
        for i in bands:
            for nm, L in (('P', Pt[i]), ('S', St[i] if i < n - 1 else None)):
                if L is None:
                    continue
                if len(L) != J + 1:
                    refuse('band %d list %s has %d entries, not J + 1' % (i, nm, len(L)))
                for c, ch in enumerate(cuts(list(L))):
                    s.append('int_list_def %s%d_%d := "%s"' % (nm, i, c, ints(ch)))
                s.append('noncomputable def %s%d : List Int := %s' % (nm, i, nest(['%s%d_%d' % (nm, i, c) for c in range(K)])))
            for c in range(K):
                s.append('noncomputable def g%d_%d : List (Int × Int) := %s' % (i, c, gslice(Cbar, nodes[i], c, lens[c])))
            s.append('noncomputable def G%d : List (Int × Int) := %s' % (i, nest(['g%d_%d' % (i, c) for c in range(K)])))
            s.append('noncomputable def B%d : BandBar := ⟨%s, %d, P%d, %s, %d, %d, %s⟩'
                     % (i, lint(b[i]), nodes[i], i, ('S%d' % i) if i < n - 1 else '[]', sc['a'][i], sc['c'][i],
                        lbool(sc['inD'][i])))
            s.append('theorem hG%d : bandG Cbar B%d.m = G%d := by decide +kernel' % (i, i, i))
        s.append('end %s\n' % ns)
        data_mods.append(write_atomic(os.path.join(outdir, 'Gen5Data', 'V2', name, 'D%d.lean' % gi), '\n'.join(s)))
    for gi, bands in enumerate(groups):
        imps = ('import SausageLean.Small.DPChunk\nimport SausageLean.Simplex.RowChunk\nimport Gen5Fam.%s\n'
                'import Gen5Data.V2.%s.D%d\n' % (fam, name, gi))
        if gi + 1 < len(groups):
            imps += 'import Gen5Data.V2.%s.D%d\n' % (name, gi + 1)
        t = [imps, doc('Generated by cert-gen-census/gen5h2_emit_v2.py (CONTENT-HASH %s): row %s, the cell checks of '
                       'bands %d..%d (group %d of %d), each band in literal chunks of %d cells (`cellsPart`), '
                       'assembled by `cellsFull_chunk`. The row header is in Gen5Thm/V2/%s.lean. Do not edit.'
                       % (myh, name, bands[0], bands[-1], gi, len(groups), CHUNK, name)),
             '\nset_option maxHeartbeats 0\n' + RECDEPTH, 'namespace %s\n%s' % (ns, opens)]
        for i in bands:
            t += band_checks_chunk(i, n, K, lastInD)
        t.append('end %s\n' % ns)
        thm_mods.append(write_atomic(os.path.join(outdir, 'Gen5Thm', 'V2', name, 'T%d.lean' % gi), '\n'.join(t)))
    s = [''.join('import Gen5Data.V2.%s.D%d\n' % (name, gi) for gi in range(len(groups))) + 'import Gen5Fam.%s\n' % fam,
         doc(hdr + ' THIS MODULE: the row scalars and the certificate `cert` over the %d data groups (chunk form).'
             % len(groups)),
         '\nset_option maxHeartbeats 0\n' + RECDEPTH, 'namespace %s\n%s' % (ns, opens)] + scalars + [cert_line,
                                                                                               'end %s\n' % ns]
    data_mods.append(write_atomic(os.path.join(outdir, 'Gen5Data', 'V2', name + '.lean'), '\n'.join(s)))
    t = ['import Gen5Data.V2.%s\n' % name + ''.join('import Gen5Thm.V2.%s.T%d\n' % (name, gi) for gi in range(len(groups))),
         doc(hdr + ' THIS MODULE: the assembly `walk_ok`, `dpCheck_ok` over the %d theorem groups (chunk form).'
             % len(groups)),
         '\nset_option maxHeartbeats 0\n' + RECDEPTH, 'namespace %s\n%s' % (ns, opens)]
    t += assembly(n, lastInD)
    t.append('end %s\n' % ns)
    thm_mods.append(write_atomic(os.path.join(outdir, 'Gen5Thm', 'V2', name + '.lean'), '\n'.join(t)))
    return data_mods, thm_mods, cbp

def write_atomic(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + '.tmp%d' % os.getpid()
    with open(tmp, 'w') as f:
        f.write(text)
    os.replace(tmp, path)
    return path


def gate_record(sc):
    if 'floor_cert_v2' in sc:
        return ('orientation gate and checker mirror: in the gen5_census_v2.py run log (its RESULT-LINE), not in the '
                'sidecar; held settings %s' % json.dumps(sc.get('held'), sort_keys=True))
    if 'gate_fires' in sc:
        return ('orientation gate (sidecar `gate_fires`): %s; held settings %s'
                % (sc['gate_fires'], json.dumps(sc.get('held'), sort_keys=True)))
    return ('orientation gate: NOT RECORDED in this sidecar (uni5 v1 rows carry no gate field; the generating '
            'engine run logs it)')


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
        write_atomic(os.path.join(rec_dir, name + '.dpv2.refused.json'),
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
             doc('Generated by cert-gen-census/gen5h2_emit_v2.py (CONTENT-HASH %s, over gen5h2_emit_v2.py + uni5_engine.py): the grid '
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
    hdr = ('Generated by cert-gen-census/gen5h2_emit_v2.py (CONTENT-HASH %s over gen5h2_emit_v2.py + uni5_engine.py) from the %s '
           'sidecar %s (sha256 %s; sidecar engine %s hash %s; rebuilt at mpmath %d digits): census class %s '
           '(lem:five-norms, lem:norm-classes), grid %s (J = %d, n = %d bands, nodes on the U-grid, %d cells, '
           '%s), kernel %s (prop:norm-kernel (iii), generalised), k^< = %d, charge %d, s %d, Delta %d, '
           'target %d, certified value %d (value >= target is the verdict: target <= s + P_0(j_s) - Delta). '
           '%s. The P_i, S_i below were REBUILT by uni5_engine.dp_exact, the rebuilt value checked equal to the '
           "sidecar's and uni5_engine.check_cert passed (big integers) before this file was written. Semantic "
           'literals (b_i, floors and their ingredients) are in the sidecar%s. Do not edit.'
           % (myh, source_of(sidecar_path), os.path.basename(sidecar_path)[:-len('.json')], sc_sha,
              'cert-gen-census/' + os.path.basename(sc.get('generator', '?')),
              sc['content_hash'], dps, sc['class'], sc['grid'], J, n, cells,
              ('one declaration per band' if K == 1 else 'each band in %d pieces of <= %d cells' % (K, CHUNK)),
              sc['kernel'], sc['k_less'], sc['charge'], sc['s'], sc['deltaHi'], sc['target'], value,
              gate_record(sc), ('; the general-node floors (floor_cert_v2) are certified by the Gen5Leaf.%s modules '
                                '(gen5leaf_emit.py) from the same sidecar' % name)))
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
    dtop = os.path.join(outdir, 'Gen5Data', 'V2', name + '.lean')
    ttop = os.path.join(outdir, 'Gen5Thm', 'V2', name + '.lean')
    cb_mod = None
    if K > 1 and CHUNK_FORM:
        data_mods, thm_mods, cb_mod = emit_chunked(outdir, name, fam, g.Cbar, J, n, nodes, b, sc, Pt, St, lastInD,
                                                   hdr, scalars, cert_line, ns, opens, myh)
    elif len(groups) == 1:
        s = ['import SausageLean.Small.DPCertBarDefs\nimport SausageLean.Small.IntLit\nimport Gen5Fam.%s\n' % fam,
             doc(hdr + ' THIS MODULE: the data (P<i>, S<i>, B<i>, cert).'), '\nset_option maxHeartbeats 0\n',
             'namespace %s\n%s' % (ns, opens)] + scalars
        for i in range(n):
            s += band_data(i)
        s += [cert_line, 'end %s\n' % ns]
        data_mods.append(write_atomic(dtop, '\n'.join(s)))
        t = ['import Gen5Data.V2.%s\n' % name,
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
                 doc('Generated by cert-gen-census/gen5h2_emit_v2.py (CONTENT-HASH %s): row %s, the data of bands %d..%d (group %d '
                     'of %d). The row header is in Gen5Data/V2/%s.lean. Do not edit.'
                     % (myh, name, bands[0], bands[-1], gi, len(groups), name)),
                 '\nset_option maxHeartbeats 0\n', 'namespace %s\nopen Sausage.Small.DP\n' % ns]
            for i in bands:
                s += band_data(i)
            s.append('end %s\n' % ns)
            data_mods.append(write_atomic(os.path.join(outdir, 'Gen5Data', 'V2', name, 'D%d.lean' % gi), '\n'.join(s)))
        s = [''.join('import Gen5Data.V2.%s.D%d\n' % (name, gi) for gi in range(len(groups)))
             + 'import Gen5Fam.%s\n' % fam,
             doc(hdr + ' THIS MODULE: the row certificate `cert` over the %d data groups.' % len(groups)),
             '\nset_option maxHeartbeats 0\n', 'namespace %s\n%s' % (ns, opens)] + scalars + [cert_line,
                                                                                             'end %s\n' % ns]
        data_mods.append(write_atomic(dtop, '\n'.join(s)))
        for gi, bands in enumerate(groups):
            imps = 'import Gen5Data.V2.%s.D%d\n' % (name, gi)
            if gi + 1 < len(groups):
                imps += 'import Gen5Data.V2.%s.D%d\n' % (name, gi + 1)
            t = [imps + 'import Gen5Fam.%s\n' % fam,
                 doc('Generated by cert-gen-census/gen5h2_emit_v2.py (CONTENT-HASH %s): row %s, the cell checks of bands %d..%d '
                     '(group %d of %d), %s. The row header is in Gen5Thm/V2/%s.lean. Do not edit.'
                     % (myh, name, bands[0], bands[-1], gi, len(groups),
                        'one declaration per band' if K == 1 else
                        'each band in %d pieces of <= %d cells (`cellsPart`), chained by `cellsFull_split` / '
                        '`cellsEnd_split`' % (K, CHUNK), name)),
                 '\nset_option maxHeartbeats 0\n', 'namespace %s\n%s' % (ns, opens)]
            for i in bands:
                t += band_theorems(i, n, J, lastInD)
            t.append('end %s\n' % ns)
            thm_mods.append(write_atomic(os.path.join(outdir, 'Gen5Thm', 'V2', name, 'T%d.lean' % gi), '\n'.join(t)))
        t = ['import Gen5Data.V2.%s\n' % name + ''.join('import Gen5Thm.V2.%s.T%d\n' % (name, gi)
                                                      for gi in range(len(groups))),
             doc(hdr + ' THIS MODULE: the assembly `walk_ok`, `dpCheck_ok` over the %d theorem groups.' % len(groups)),
             '\nset_option maxHeartbeats 0\n', 'namespace %s\n%s' % (ns, opens)]
        t += assembly(n, lastInD)
        t.append('end %s\n' % ns)
        thm_mods.append(write_atomic(ttop, '\n'.join(t)))
    t2 = time.process_time()
    rel = lambda p: os.path.relpath(p, REPO)
    nbytes = sum(os.path.getsize(p) for p in data_mods + thm_mods)
    rec = {'name': name, 'class': sc['class'], 'grid': sc['grid'], 'source': source_of(sidecar_path),
           'sidecar': rel(sidecar_path), 'sidecar_sha256': sc_sha, 'engine_hash': sc['content_hash'],
           'generator': sc.get('generator'), 'emitter_hash': myh, 'mp_dps': dps, 'J': J, 'n': n,
           'cells': cells, 'K': K, 'groups': len(groups), 'fam': fam, 'fam_module': rel(famp),
           'form': 'chunk' if cb_mod else ('one-declaration-per-band' if K == 1 else 'take-drop'),
           'cb_module': rel(cb_mod) if cb_mod else None,
           'fam_sha256_table': fam_sha, 'data_modules': [rel(p) for p in data_mods],
           'thm_modules': [rel(p) for p in thm_mods], 'leaf_root': 'Gen5Leaf.%s' % name,
           'value': value, 'target': sc['target'], 'margin_T': sc.get('margin_T'),
           'ints_PS': int(sum(len(x) for x in Pt) + sum(len(x) for x in St if x is not None)),
           'kernel': sc['kernel'], 'charge': sc['charge'],
           'floor_type': floor_type(sc), 'lean_bytes': nbytes}
    write_atomic(os.path.join(rec_dir, name + '.dpv2.json'), json.dumps(rec, indent=1, sort_keys=True) + '\n')
    rp = os.path.join(rec_dir, name + '.dpv2.refused.json')
    if os.path.exists(rp):
        os.remove(rp)
    log('EMIT %s J=%d n=%d cells=%d K=%d groups=%d modules=%d bytes=%d rebuild_cpu_s=%.1f write_cpu_s=%.1f '
        'maxrss_MB=%d' % (name, J, n, cells, K, len(groups), len(data_mods) + len(thm_mods), nbytes, t1 - t0,
                          t2 - t1, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024))
    return rec


def floor_type(sc):
    fc = sc.get('floor_cert_v2')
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
    ap.add_argument('--glob', action='append', required=True, help='gen5_census_v2.py sidecar glob(s)')
    ap.add_argument('--out', default=OUT_DEFAULT)
    ap.add_argument('--only', action='append', help='emit only these row names (R_..., sanitised)')
    ap.add_argument('--max-rows', type=int, default=None, help='work budget in rows (rule 5)')
    ap.add_argument('--max-cells', type=int, default=None, help='skip rows above this many cells')
    ap.add_argument('--min-cells', type=int, default=0, help='skip rows below this many cells')
    ap.add_argument('--skip-existing', action='store_true',
                    help='skip a row whose record exists with the same sidecar sha256 and emitter hash')
    args = ap.parse_args()
    globs = args.glob
    paths = sorted({p for gl in globs for p in glob.glob(gl)})
    paths.sort(key=lambda p: (sidecar_cells(p), p))
    os.makedirs(args.out, exist_ok=True)
    logf = open(os.path.join(args.out, 'gen5h2_emit_v2.log'), 'a')

    def log(msg):
        print(msg, flush=True)
        logf.write(msg + '\n')
        logf.flush()

    myh = content_hash()
    log('# gen5h2_emit_v2 START emitter %s globs %s rows %d CHUNK %d CELLS_PER_MODULE %d SEG %d out %s'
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
            rp = os.path.join(args.out, '_rows', nm + '.dpv2.json')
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
    log('# gen5h2_emit_v2 END emitted %d refused %d skipped %d' % (done, refused, skipped))
    sys.exit(1 if refused else 0)


if __name__ == '__main__':
    main()
