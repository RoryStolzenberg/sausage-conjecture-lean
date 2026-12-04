#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5h2_manifest.py -- helper gen5h2 for lane gen5, 2026-10-09.  STATUS: LIVE.

Walks the d = 5 census sidecars (uni5's A = EMPTY rows, chain/uni5_out/emit/UniRow/; gen5's closure rows,
chain/gen5_out/rows/) and the emission records gen5h2_emit.py wrote (<lean>/_rows/<Name>.json), and writes
chain/gen5_out/MANIFEST.tsv: one line per census class of the 402 (uni5_engine.load_classes, the committed
mcleanh1 census table), in table order, plus one line per extra sidecar of a class that has several.

A class with no sidecar is listed as MISSING; a sidecar with no emission record as NOT-EMITTED; a record whose
sidecar sha256 no longer matches the sidecar on disk as STALE; a refused row as REFUSED (with the reason) --
never silently omitted (rule 11).  Every file hash is recomputed here from disk, not copied from the record.

Columns: class, route (uni5 = the A = EMPTY floor, gen5 = the union-evaluator closure floor), state, census_status
(DIRECT / CLOSURE in the committed census table), grid, J, step, layout, n_bands, cells, K (pieces per band),
groups (theorem modules of the row; 1 = the two-module shape), engine_hash, sidecar, sidecar_sha256, fam_module,
fam_sha256, data_top, data_modules, data_tree_sha256, thm_top, thm_modules, thm_tree_sha256, floor_cert,
floor_cert_sha256, value_minus_target (Ints at 2^40), margin_T, floor_type, lean_bytes.
Tree hash = sha256 over 'relpath<TAB>sha256(file)<LF>' of the row's modules in the listed order
(gen5h2_emit.tree_sha); gen5h2_verify.py recomputes it.

Usage:  python3 -u gen5h2_manifest.py [--lean DIR] [--out FILE] [--glob G ...]
"""
import argparse, glob, json, os, re, sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.realpath(__file__))
CHAIN = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'chain')   # campaign data and READ-ONLY rulers
sys.path.insert(0, HERE)
import gen5h2_emit as E   # noqa: E402  (read-only import)
import uni5_engine as U   # noqa: E402

COLS = ['class', 'route', 'state', 'census_status', 'grid', 'J', 'step', 'layout', 'n_bands', 'cells', 'K', 'groups',
        'engine_hash', 'sidecar', 'sidecar_sha256', 'fam_module', 'fam_sha256', 'data_top', 'data_modules',
        'data_tree_sha256', 'thm_top', 'thm_modules', 'thm_tree_sha256', 'floor_cert', 'floor_cert_sha256',
        'value_minus_target', 'margin_T', 'floor_type', 'lean_bytes']
MS_CELL, MS_CELL_SPLIT, MS_LIT = 1.7, 3.4, 0.1   # leansmall5's measured rates (lean/plans/small.md 5a, 3f)


def my_hash():
    return E.content_hash(extra=(os.path.abspath(__file__),))


def parse_grid(g):
    m = re.match(r'^J(\d+)_s(\d+)(?:_(.*))?$', g)
    if not m:
        return '?', '?', g
    return int(m.group(1)), int(m.group(2)), (m.group(3) or '-')


def class_name(r):
    return '%s_m%d_c%d-%d-%d' % ((r['block'], r['m']) + tuple(r['counts']))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lean', default=E.OUT_DEFAULT)
    ap.add_argument('--out', default=os.path.join(HERE, 'MANIFEST.tsv'))
    ap.add_argument('--glob', action='append')
    args = ap.parse_args()
    globs = args.glob or E.DEFAULT_GLOBS
    side = sorted({p for gl in globs for p in glob.glob(gl)})
    classes = U.load_classes()
    order = [class_name(r) for r in classes]
    status = {class_name(r): r['status'] for r in classes}
    by_class = defaultdict(list)
    extra = []
    for p in side:
        head = open(p, 'rb').read(4096).decode('utf-8', 'replace')
        mc = re.search(r'"class":\s*"([^"]+)"', head)
        cl = mc.group(1) if mc else '?'
        by_class[cl].append(p)
        if cl not in status:
            extra.append(cl)
    rec_dir = os.path.join(args.lean, '_rows')
    lines = []
    tot = Counter()
    fams = {}
    largest_mod = (0, None)
    largest_row = (0, None)
    tier_mods = Counter()
    states = Counter()
    lean_bytes = 0
    emit_rows = Counter()   # (emitter_hash of the emission record, J class, route) -> EMITTED rows
    for cl in order + sorted(set(extra)):
        ps = by_class.get(cl, [])
        if not ps:
            row = {c: '-' for c in COLS}
            row.update({'class': cl, 'route': '-', 'state': 'MISSING', 'census_status': status.get(cl, '?')})
            lines.append(row)
            states['MISSING'] += 1
            continue
        for p in ps:
            sc_sha = E.sha256_file(p)
            name = E.sanitize(os.path.basename(p)[:-5])
            route = E.source_of(p)
            row = {c: '-' for c in COLS}
            row.update({'class': cl, 'route': route, 'census_status': status.get(cl, 'NOT-IN-TABLE'),
                        'sidecar': os.path.relpath(p, E.REPO), 'sidecar_sha256': sc_sha})
            rp = os.path.join(rec_dir, name + '.json')
            fp = os.path.join(rec_dir, name + '.refused.json')
            if os.path.exists(fp) and not os.path.exists(rp):
                r = json.load(open(fp))
                row['state'] = 'REFUSED: ' + r['refused'].replace('\t', ' ')
                lines.append(row)
                states['REFUSED'] += 1
                continue
            if not os.path.exists(rp):
                row['state'] = 'NOT-EMITTED'
                lines.append(row)
                states['NOT-EMITTED'] += 1
                continue
            r = json.load(open(rp))
            if r['sidecar_sha256'] != sc_sha:
                row['state'] = 'STALE (record sidecar sha256 %s)' % r['sidecar_sha256'][:16]
                lines.append(row)
                states['STALE'] += 1
                continue
            J, step, layout = parse_grid(r['grid'])
            dm = [os.path.join(E.REPO, x) for x in r['data_modules']]
            tm = [os.path.join(E.REPO, x) for x in r['thm_modules']]
            fm = os.path.join(E.REPO, r['fam_module'])
            fsha = E.sha256_file(fm)
            fams[r['fam_module']] = (fsha, r['J'])
            fc = r.get('floor_cert')
            nbytes = sum(os.path.getsize(x) for x in dm + tm)
            lean_bytes += nbytes
            for x in dm + tm:
                sz = os.path.getsize(x)
                if sz > largest_mod[0]:
                    largest_mod = (sz, os.path.relpath(x, E.REPO))
            if r['cells'] > largest_row[0]:
                largest_row = (r['cells'], r['name'])
            tier = 'tier1 (2 modules)' if r['groups'] == 1 else 'tier2 (grouped)'
            tier_mods[(tier, 'rows')] += 1
            tier_mods[(tier, 'data')] += len(dm)
            tier_mods[(tier, 'thm')] += len(tm)
            row.update({'state': 'EMITTED', 'grid': r['grid'], 'J': J, 'step': step, 'layout': layout,
                        'n_bands': r['n'], 'cells': r['cells'], 'K': r['K'], 'groups': r['groups'],
                        'engine_hash': r['engine_hash'], 'fam_module': r['fam_module'], 'fam_sha256': fsha,
                        'data_top': r['data_modules'][-1], 'data_modules': len(dm), 'data_tree_sha256': E.tree_sha(dm),
                        'thm_top': r['thm_modules'][-1], 'thm_modules': len(tm), 'thm_tree_sha256': E.tree_sha(tm),
                        'floor_cert': fc or '-', 'floor_cert_sha256': E.sha256_file(os.path.join(E.REPO, fc)) if fc
                        else '-', 'value_minus_target': r['value'] - r['target'],
                        'margin_T': ('%.6f' % r['margin_T']) if r.get('margin_T') is not None else '-',
                        'floor_type': r['floor_type'], 'lean_bytes': nbytes})
            lines.append(row)
            states['EMITTED'] += 1
            tot['cells'] += r['cells']
            tot['ints_PS'] += r['ints_PS']
            tot['kernel_ms'] += r['cells'] * (MS_CELL if r['K'] == 1 else MS_CELL_SPLIT)
            tot['cells_split'] += r['cells'] if r['K'] > 1 else 0
            tot['max_decl'] = max(tot['max_decl'], min(r['J'] + 1, E.CHUNK))
            emit_rows[(r.get('emitter_hash') or 'NONE', 'J600' if r['J'] <= 600 else 'J>=1200', route)] += 1
    fam_pairs = sum(J + 1 for (_, J) in fams.values())
    fam_bytes = sum(os.path.getsize(os.path.join(E.REPO, f)) for f in fams)
    lean_bytes += fam_bytes
    for f in fams:
        sz = os.path.getsize(os.path.join(E.REPO, f))
        if sz > largest_mod[0]:
            largest_mod = (sz, f)
    lits = tot['ints_PS'] + 2 * fam_pairs
    # the emitter hash every module's own header names (rule 15: print the hash SET this manifest pools);
    # a module whose header names none is counted as NONE, never dropped
    emit_mods = Counter()
    for x in sorted(glob.glob(os.path.join(args.lean, 'Gen5*', '**', '*.lean'), recursive=True)):
        with open(x, 'rb') as fh:   # the header follows the imports: an assembly module has ~50 import lines
            mh = re.search(r'gen5h2_emit\.py \(CONTENT-HASH ([0-9a-f]{16})', fh.read(32768).decode('utf-8', 'replace'))
        emit_mods[(mh.group(1) if mh else 'NONE', os.path.relpath(x, args.lean).split(os.sep)[0])] += 1
    ncls = len(order)
    covered = len([c for c in order if any(l['class'] == c and l['state'] == 'EMITTED' for l in lines)])
    out = ['# gen5h2_manifest.py CONTENT-HASH %s (over gen5h2_manifest.py + gen5h2_emit.py + uni5_engine.py); '
           'emission records %s; sidecar globs %s' % (my_hash(), os.path.relpath(rec_dir, E.REPO),
                                                     [os.path.relpath(g, E.REPO) for g in globs]),
           '# class universe: the %d classes of uni5_engine.load_classes() (chain/mcleanh1_census_margin.txt FULL TABLE), '
           'table order; extra sidecar classes not in the table: %d' % (ncls, len(set(extra))),
           '\t'.join(COLS)]
    for row in lines:
        out.append('\t'.join(str(row[c]) for c in COLS))
    out.append('# FAMILIES (grid tables): module, sha256, J')
    for f in sorted(fams):
        out.append('# FAM\t%s\t%s\t%d' % (f, fams[f][0], fams[f][1]))
    out += ['# TOTALS',
            '# classes: %d in the table; %d with an EMITTED row; states over all lines: %s'
            % (ncls, covered, ', '.join('%s %d' % kv for kv in sorted(states.items()))),
            '# rows by route: %s' % ', '.join('%s %d' % kv for kv in sorted(Counter(
                l['route'] for l in lines if l['state'] == 'EMITTED').items())),
            '# cells (DP cells over emitted rows): %d (of which in split bands, K > 1: %d)'
            % (tot['cells'], tot['cells_split']),
            '# literals: P+S integers %d + Cbar pairs %d (%d grid tables) = %d integers'
            % (tot['ints_PS'], fam_pairs, len(fams), lits),
            '# projected kernel: %.1f core-h at %.1f ms/cell (K = 1 bands) and %.1f ms/cell (split bands) '
            '[leansmall5 measured rates, lean/plans/small.md 5a / 3f; a PROJECTION, not a measurement]'
            % (tot['kernel_ms'] / 3.6e6, MS_CELL, MS_CELL_SPLIT),
            '# projected literal elaboration: %.1f core-h at %.1f ms per integer' % (lits * MS_LIT / 3.6e6, MS_LIT),
            '# modules: %s; grid-table modules %d'
            % ('; '.join('%s: %d rows, %d data + %d thm modules' % (t, tier_mods[(t, 'rows')], tier_mods[(t, 'data')],
                                                                    tier_mods[(t, 'thm')])
                         for t in sorted({k[0] for k in tier_mods})), len(fams)),
            '# total .lean bytes: %d (%.2f GB)' % (lean_bytes, lean_bytes / 1e9),
            '# largest single module: %s (%d bytes)' % (largest_mod[1], largest_mod[0]),
            '# largest row: %s (%d cells)' % (largest_row[1], largest_row[0]),
            '# largest single declaration: %d cells (CHUNK = %d; a band of J + 1 <= %d cells is one declaration)'
            % (tot['max_decl'], E.CHUNK, E.CHUNK),
            '# emitter hashes pooled: %s' % ', '.join(sorted({k[0] for k in emit_rows} | {k[0] for k in emit_mods})),
            '# emitter hash by EMITTED row (record emitter_hash, J class, route): %s'
            % '; '.join('%s %s %s: %d' % (k + (n,)) for k, n in sorted(emit_rows.items())),
            '# emitter hash by module header (hash, directory): %s'
            % '; '.join('%s %s: %d' % (k + (n,)) for k, n in sorted(emit_mods.items()))]
    tmp = args.out + '.tmp%d' % os.getpid()
    with open(tmp, 'w') as f:
        f.write('\n'.join(out) + '\n')
    os.replace(tmp, args.out)
    for l in out[-15:]:
        print(l)
    print('wrote %s (%d lines)' % (os.path.relpath(args.out, E.REPO), len(lines)))


if __name__ == '__main__':
    main()
