#!/usr/bin/env python3
"""gen5_collect.py -- lane gen5, 2026-10-09.  STATUS: LIVE.  Pools the per-class terminal records
chain/gen5_out/logs/<class>.txt (one RESULT line each) and the sidecars chain/gen5_out/rows/*.json into
chain/gen5_out/gen5_census_table.txt: class | committed | grid | n | margin | |A| types | targets used (kind x nodes) |
nodes kept | general leaves | engine hash.  Dev runs (test*, *_v*) are excluded.  Prints the engine-hash SET pooled
(rule 15) and the NOT CLEARED list."""
import glob, json, os, re, sys

HERE = os.path.dirname(os.path.realpath(__file__))
CHAIN = os.path.join(os.path.dirname(os.path.dirname(HERE)), 'chain')   # campaign data and READ-ONLY rulers
LOGS = os.path.join(CHAIN, 'gen5_out', 'logs')
ROWS = os.path.join(CHAIN, 'gen5_out', 'rows')
OUT = os.path.join(CHAIN, 'gen5_out', 'gen5_census_table.txt')

rows = {}
for fn in sorted(glob.glob(os.path.join(LOGS, '*.txt'))):
    base = os.path.basename(fn)[:-4]
    if base.startswith('test') or re.search(r'_v\d+$', base) or base.startswith('gen5h2'):
        continue
    res = None; kept = None; leaves = None; targets = None; hashes = set()
    for ln in open(fn):
        if ln.startswith('  RESULT '):
            res = ln.strip()
        elif ln.startswith('  nodes kept:'):
            kept = ln.strip()
        elif ln.startswith('  CERTIFY ') and 'general leaves' in ln:
            leaves = int(ln.split('general leaves')[1].split(']')[0])
        elif ln.startswith('# generator') and 'CONTENT-HASH' in ln:
            hashes.add(ln.split('CONTENT-HASH ')[1].split()[0])
    if res is None:
        rows[base] = ('RUNNING', None, None, None, hashes); continue
    rows[base] = (res, kept, leaves, None, hashes)
side = {}
for fn in glob.glob(os.path.join(ROWS, 'R_*.json')):
    d = json.load(open(fn))
    side[d['class']] = d
lines = ['# generator lean/cert-gen-census/gen5_collect.py over chain/gen5_out/logs/*.txt and gen5_out/rows/*.json; engine CONTENT-HASH set pooled: %s' % sorted(set().union(*[r[4] for r in rows.values()]) if rows else set()),
         '# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum (rule 5).',
         '# columns: class | committed | grid n margin(T) | subset | targets used | nodes kept | general leaves | sidecar engine hash']
cleared, notc, running = [], [], []
for cls, (res, kept, leaves, _, hashes) in sorted(rows.items()):
    if res == 'RUNNING':
        running.append(cls); lines.append('%-18s RUNNING' % cls); continue
    m = re.search(r'committed ([\d.]+)', res)
    com = m.group(1) if m else '-'
    if 'CLEARS' in res:
        g = re.search(r'CLEARS on (\S+) \(n = (\d+)\) at margin ([+\-\d.]+) T with (.*?); \|A\| = (\d+) (\([^)]*\))', res)
        sc = side.get(cls)
        h = sc['content_hash'] if sc else '-'
        tk = kept.split('targets used: ')[1] if kept and 'targets used' in kept else '-'
        nk = kept.split('nodes kept: ')[1].split(' ')[0] if kept else '-'
        lines.append('%-18s rec %s | %s n=%s margin %s | |A|=%s %s | %s | nodes %s | leaves %s | %s' % (
            cls, com, g.group(1), g.group(2), g.group(3), g.group(5), g.group(6), tk, nk, leaves, h))
        cleared.append((cls, float(g.group(3))))
    else:
        lines.append('%-18s rec %s | %s' % (cls, com, res.split(': ', 1)[1]))
        notc.append(cls)
lines.append('== SUMMARY: %d CLEARED, %d NOT CLEARED (%s), %d RUNNING (%s); least margin %s' % (
    len(cleared), len(notc), ' '.join(notc), len(running), ' '.join(running),
    ('%s %+.6f' % min(cleared, key=lambda t: t[1])) if cleared else '-'))
open(OUT, 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines[-1:]))
print('wrote', OUT)
