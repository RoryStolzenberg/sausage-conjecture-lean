#!/usr/bin/env python3
"""uni5_collect.py -- pool the uni5 sweep shards (chain/uni5_out/sweep_*of*.txt) into one table: per class the ladder
(float margin at every rung), the certified grid and margin, the instrument, the plants, and the same-object rulers
(the committed capped value of mcleanh1_census_margin.txt; census2's second-engine rows where they exist).
Writes chain/uni5_out/uni5_census_table.txt.  Refuses to pool shards whose generator hash differs (rule 15)."""
import glob, os, re, sys, collections

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'uni5_out')
files = sorted(glob.glob(os.path.join(OUT, 'sweep_*of*.txt')))
hashes = set()
classes = collections.OrderedDict()
cur = None
for fn in files:
    for ln in open(fn):
        m = re.match(r'# generator chain/uni5_engine.py CONTENT-HASH (\w+)', ln)
        if m:
            hashes.add(m.group(1)); continue
        m = re.match(r'class (\S+)\s+gamma ([\d.]+) deg.*committed ([\d.-]+)', ln)
        if m:
            cur = classes.setdefault(m.group(1), {'gamma': float(m.group(2)), 'committed': m.group(3), 'ladder': [],
                                                  'status': '',
                                                  'cert': None, 'plants': [], 'gate': None, 'rulerB': None,
                                                  'search': None, 'shard': os.path.basename(fn)})
            continue
        m = re.match(r'\s+(\S+)\s+(DIRECT|CLOSURE)\s+([\d.]+)\s', ln)
        if m and m.group(1) in classes:
            classes[m.group(1)]['status'] = m.group(2)
        if cur is None:
            continue
        m = re.match(r'\s+search grid \S+ \(n = \d+\): one-species value ([\d.]+) T', ln)
        if m:
            cur['one_species_J600'] = float(m.group(1))
        m = re.match(r'\s+ladder search \((\d+) instruments, (\w+)\): best (.*?) -> ([\d.]+) T', ln)
        if m:
            cur['search'] = (m.group(2), m.group(3), float(m.group(4)))
        m = re.match(r'\s+ladder (\S+)\s+n =\s+(\d+)\s+cells ([\d.e+]+)\s+value ([\d.-]+) T\s+margin ([+\-\d.]+)', ln)
        if m:
            cur['ladder'].append((m.group(1), int(m.group(2)), float(m.group(3)), float(m.group(5))))
        m = re.match(r'\s+CERTIFY \S+ on (\S+): value (-?\d+)\s+target (\d+)\s+margin ([+\-\d.]+) T\s+clears (\w+)\s+recheck (\w+)\s+\[Delta ([\d.e+-]+) T, charge ([\d.e+-]+) T, s-sum cost ([\d.e+-]+) T\]', ln)
        if m:
            cur['cert_try'] = cur.get('cert_try', []) + [(m.group(1), float(m.group(4)), m.group(5), m.group(6), float(m.group(7)), float(m.group(8)), float(m.group(9)))]
        m = re.match(r'\s+ORIENTATION GATE: .*=> (\w+)', ln)
        if m:
            cur['gate'] = m.group(1)
        m = re.match(r'\s+PLANT (FLOOR-UP|BUDGET)[^:]*: margin ([+\-\d.]+) T, moved ([+\-\d.e]+) T -> (.*)', ln)
        if m:
            cur['plants'].append((m.group(1), float(m.group(3)), m.group(4).strip()))
        m = re.match(r'RULER B band infima .*-> (\w+)', ln)
        if m:
            cur['rulerB'] = m.group(1)
        m = re.match(r'\s+RESULT \S+: CLEARS on (\S+) \(n = (\d+)\) at margin ([+\-\d.]+) T with (.*?); committed', ln)
        if m:
            cur['cert'] = (m.group(1), int(m.group(2)), float(m.group(3)), m.group(4))
        m = re.match(r'\s+RESULT \S+: NOT CLEARED uniformly.*best float margin ([+\-\d.]+) T', ln)
        if m:
            cur['cert'] = ('NONE', 0, float(m.group(1)), '')

# the ruler pass (uni5_ruler_*of12: J38400 float values, both layouts, every class)
rul = {}
rhash = set()
for fn in sorted(glob.glob(os.path.join(OUT, 'ruler_*of*.txt'))):
    cur = None
    for ln in open(fn):
        m = re.match(r'# generator chain/uni5_engine.py CONTENT-HASH (\w+)', ln)
        if m:
            rhash.add(m.group(1)); continue
        m = re.match(r'class (\S+)\s+gamma', ln)
        if m:
            cur = m.group(1); rul.setdefault(cur, {}); continue
        m = re.match(r'\s+ladder (J38400\S*)\s+n =\s+(\d+)\s+cells \S+\s+value ([\d.-]+) T', ln)
        if m and cur:
            rul[cur][m.group(1)] = (int(m.group(2)), float(m.group(3)))
        m = re.match(r'\s+ladder search \((\d+) instruments, (\w+)\): best (.*?) -> ([\d.]+) T', ln)
        if m and cur:
            rul[cur]['search'] = (m.group(2), m.group(3))

# census2's rows (second engine, one-species) as a ruler
c2 = {}
for fn in glob.glob(os.path.join(HERE, 'census2_rows_*_nU38400.txt')):
    blk = re.search(r'census2_rows_(W|B3a|B3b)_m(\d+)_', os.path.basename(fn))
    for ln in open(fn):
        m = re.match(r'census \((\d+), (\d+), (\d+)\): arity (\d+).*?->\s+([\d.]+)\s+(CLEARS|FAILS)', ln)
        if m:
            c2['%s_m%s_c%s-%s-%s' % (blk.group(1), m.group(4), m.group(1), m.group(2), m.group(3))] = float(m.group(5))

lines = []
o = lines.append
o('# generator chain/uni5_collect.py over %d shard files; engine CONTENT-HASH set pooled: %s%s' % (
    len(files), sorted(hashes), '  -- REFUSED (hash set not a singleton)' if len(hashes) != 1 else ''))
o('# STATUS: GENERATED-ARTIFACT (regenerate, do not edit). No wall-clock datum (rule 5).')
o('# columns: class | record capped value (mcleanh1) | census2 (one-species 2nd engine, nU 38400) | uni5 certified '
  'grid, n, margin (T) | instrument | float ladder margins by rung | gate | plants moved (T) | ruler B')
if len(hashes) != 1:
    o('REFUSED to pool: engine hash set %s' % sorted(hashes))
rungs = []
for c in classes.values():
    for r in c['ladder']:
        if r[0] not in rungs:
            rungs.append(r[0])
tier = collections.Counter()
cells_total = 0.0
not_cleared = []
for name, c in classes.items():
    cert = c['cert']
    if cert is None:
        o('%-22s INCOMPLETE (shard %s)' % (name, c['shard'])); continue
    lad = ' '.join('%s:%+.5f' % (r[0].replace('J', ''), r[3]) for r in c['ladder'])
    pl = ' '.join('%s:%+.1e:%s' % (p[0], p[1], 'OK' if p[2] == 'moves' else 'NONDISC') for p in c['plants'])
    o('%-22s rec %s  c2 %s  | %s n=%d margin %s | %s | %s | gate %s | %s | B %s' % (
        name, c['committed'], ('%.6f' % c2[name]) if name in c2 else '-', cert[0], cert[1],
        ('%+.6f' % cert[2]) if cert[0] != 'NONE' else 'NOT CLEARED (best %+.6f)' % cert[2], cert[3] or c['search'],
        lad, c['gate'], pl, c['rulerB']))
    if cert[0] == 'NONE':
        not_cleared.append(name)
    else:
        tier[cert[0]] += 1
        J = int(re.match(r'J(\d+)', cert[0]).group(1))
        cells_total += cert[1] * (J + 1)
o('')
o('== TIERS (certified grid -> classes) ==')
for k, v in sorted(tier.items(), key=lambda t: (int(re.match(r'J(\d+)', t[0]).group(1)), t[0])):
    o('  %-26s %3d' % (k, v))
o('  total DP cells over certified classes: %.3e' % cells_total)
o('  NOT CLEARED uniformly (%d): %s' % (len(not_cleared), ', '.join(not_cleared)))
o('  classes seen: %d of 402' % len(classes))
# rulers: uni5 at its certified grid vs census2 / committed -- NOT same grid, so only a sign/sanity ruler; the
# same-grid ruler is the J38400 ladder rung against the record's nU 38400 value
o('')
o('== SAME-OBJECT RULER (uni5_ruler_*of12, engine hash set %s): float value at J38400, uniform step 16 (925 bands) '
  'and 15-60:4 dense (2497 bands), A = EMPTY floors, best instrument of the J600 coarse search; vs the committed '
  'capped value (nx 1200 adapted, nU 38400; for closure classes the committed value carries a UNION floor, so uni5 '
  'below it is expected there) and census2 (one-species second engine, nU 38400); diff = uni5 dense - record (T) ==' % sorted(rhash))
diffs = []
for name, c in classes.items():
    r = rul.get(name, {})
    if 'J38400_s16' not in r or 'J38400_s16_15-60s4' not in r:
        o('  %-22s RULER ABSENT' % name); continue
    u16, ud = r['J38400_s16'][1], r['J38400_s16_15-60s4'][1]
    rec = float(c['committed'])
    cc = c2.get(name)
    diffs.append((ud - rec, name, u16, ud, rec, cc, c.get('status', '')))
diffs.sort()
direct_d, c2_d = [], []
for d, name, u16, ud, rec, cc, stt in diffs:
    o('  %-22s uni5 s16 %.6f  dense %.6f  rec %.6f  diff %+.6f%s' % (
        name, u16, ud, rec, d, ('  c2 %.6f  diff %+.6f' % (cc, ud - cc)) if cc else ''))
    if cc:
        c2_d.append(ud - cc)
if diffs:
    o('  n = %d; vs committed: min %+.6f max %+.6f; vs census2 (n = %d): min %+.6f max %+.6f, mean %+.6f' % (
        len(diffs), diffs[0][0], diffs[-1][0], len(c2_d), min(c2_d), max(c2_d), sum(c2_d) / len(c2_d)))
    below = [t for t in diffs if t[0] < -1e-6]
    o('  classes where uni5 dense < committed by > 1e-6: %d (closure-floored classes are expected here)' % len(below))
with open(os.path.join(OUT, 'uni5_census_table.txt'), 'w') as f:
    f.write('\n'.join(lines) + '\n')
print('\n'.join(lines[-40:]))
print('written', os.path.join(OUT, 'uni5_census_table.txt'))
