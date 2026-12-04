#!/usr/bin/env python3
r"""k4_fw_identity.py -- lane censem (Opus 5.5), 2026-10-14.  Plan: lean/plans/census.md section 19.5 (K4).

WHAT.  The planned Lean FW floor check verifies ONE piece table per (grid, class gamma) family and recomputes every
row's `f_fw` from it by the generator's exact integer recursion (uni5_engine.floors):
    f_fw[0] = m Cbar[m_0].lo;   acc = m Cg2_lo,  Cg2_lo = lo_int(C_5(gamma/2));
    per FW band i, per piece (w, A, B):  acc += (w m A max(0, 2^40 - (m-1) B)) // 2^80;   f_fw[i+1] = min(acc, 2^40);
    beyond the FW bands f_fw repeats its last value.
Two questions, both over the 392 consumed rows (343 selected uni5 A = empty + 49 gen5_census_v2 general):
  (Q1) IDENTITY: is `fw_pieces` (and `nfw`) byte-identical across the rows of each family?
  (Q2) RECOMPUTATION: does the recursion above, from the family table, m, Cbar and Cg2_lo, reproduce every row's
       shipped `f_fw` exactly?
PLANTS (rule 19, 23): (P1) one piece of one row's copy altered (B + 2^24 units of 2^-40, i.e. 1.5e-5) -> Q1 must report that row;
  (P2) the same altered table fed to Q2 -> the recomputed f_fw must DIFFER from the shipped one, and the script prints
  by how many units the plant moved f_fw at the last node.  TESTED, IN WORDS: Q1 passes when every row's pieces equal
  the family's; Q2 passes when the recomputed integers equal the shipped ones at every node.
HELD: uni5_engine at 40 digits (Cg2_lo, Cbar).  BUDGET: by work (every row once).
"""
import copy, csv, glob, hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
CG = os.path.join(LEAN, 'cert-gen-census')
REPO = os.path.dirname(LEAN)
sys.path.insert(0, CG)
import uni5_engine as U
import gen5_census_v2 as G

TWO_P = 2 ** 40


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(CG, 'uni5_engine.py'), os.path.join(CG, 'gen5_census_v2.py')):
        h.update(open(f, 'rb').read())
    return h.hexdigest()[:16]


def load_rows():
    lines = [l for l in open(os.path.join(CG, 'MANIFEST.tsv')) if not l.startswith('#')]
    rows = []
    for r in csv.DictReader(lines, delimiter='\t'):
        if r['floor_type'] == 'A=empty' and not r['grid'].startswith('J38400'):
            rows.append((r['class'], os.path.join(REPO, r['sidecar'])))
    for f in sorted(glob.glob(os.path.join(CG, 'rows/_rows/*.dpv2.json'))):
        d = json.load(open(f))
        rows.append((d['class'], os.path.join(REPO, d['sidecar'])))
    return rows


def recompute(m, n, Cbar_m0_lo, Cg2_lo, pieces):
    f = [m * Cbar_m0_lo]
    acc = m * Cg2_lo
    for band in pieces:
        for (w, A, B) in band:
            acc += (w * m * A * max(0, TWO_P - (m - 1) * B)) // (TWO_P * TWO_P)
        f.append(min(acc, TWO_P))
    while len(f) < n + 1:
        f.append(f[-1])
    return f


def main():
    print('# k4_fw_identity.py CONTENT-HASH %s (over itself + uni5_engine.py + gen5_census_v2.py)' % content_hash())
    rows = load_rows()
    fam = {}
    q1_bad, q2_bad = [], []
    per = []
    for cls_name, sc in rows:
        s = json.load(open(sc))
        cls = G.census_of(s['class'])
        g = G.grid_of(s, cls)
        key = (s['grid'], str(U.mp.nstr(cls.gamma, 30)))
        pcs = s['fw_pieces']
        if key not in fam:
            fam[key] = dict(pieces=pcs, nfw=s['nfw'], rows=[cls_name], gamma=cls.gamma)
        elif fam[key]['pieces'] != pcs or fam[key]['nfw'] != s['nfw']:
            q1_bad.append((key, cls_name))
        else:
            fam[key]['rows'].append(cls_name)
        per.append((cls_name, key, cls.m, s['n'], int(g.Clo[g.m[0]]), s['f_fw']))
    print('rows %d  families %d' % (len(rows), len(fam)))
    print('Q1 identity mismatches: %d' % len(q1_bad))
    for b in q1_bad[:10]:
        print('  Q1 MISMATCH', b)
    cg2 = {k: max(0, U.lo_int(U.cap5(F['gamma'] / 2))) for k, F in fam.items()}
    for cls_name, key, m, n, c0, ffw in per:
        f = recompute(m, n, c0, cg2[key], fam[key]['pieces'])
        if f != ffw:
            q2_bad.append((cls_name, key, next(i for i, (a, b) in enumerate(zip(f, ffw)) if a != b)))
    print('Q2 recomputation mismatches: %d of %d rows' % (len(q2_bad), len(per)))
    for b in q2_bad[:10]:
        print('  Q2 MISMATCH', b)
    for k in sorted(fam):
        F = fam[k]
        print('  family %-22s gamma %.12f deg  nfw %4d  pieces %6d  rows %3d' % (
            k[0], float(F['gamma'] / U.DEG), F['nfw'], sum(len(b) for b in F['pieces']), len(F['rows'])))
    # plants, on the family with the most rows, at its first row
    k = max(fam, key=lambda kk: len(fam[kk]['rows']))
    pl = copy.deepcopy(fam[k]['pieces'])
    bi = next(i for i, b in enumerate(pl) if b)
    j = len(pl[bi]) // 2
    pl[bi][j] = [pl[bi][j][0], pl[bi][j][1], pl[bi][j][2] + 2 ** 24]
    p1 = pl != fam[k]['pieces']
    row = next(r for r in per if r[1] == k)
    cls_name, key, m, n, c0, ffw = row
    f_pl = recompute(m, n, c0, cg2[key], pl)
    moved_nodes = sum(1 for a, b in zip(f_pl, ffw) if a != b)
    print('PLANT P1 (family %s, band %d piece %d, B + 2^24 units): Q1 detects: %s' % (k[0], bi, j, 'YES' if p1 else 'NO'))
    print('PLANT P2 (same table into Q2, row %s, m = %d): recomputed f_fw differs at %d nodes; last node moved by %+d '
          'units of 2^-40 (shipped %d); detected: %s' % (cls_name, m, moved_nodes, f_pl[-1] - ffw[-1], ffw[-1],
                                                         'YES' if moved_nodes else 'NO'))
    ok = not q1_bad and not q2_bad and p1 and moved_nodes > 0
    print('K4-DONE verdict %s' % ('PASS' if ok else 'FAIL'))


if __name__ == '__main__':
    main()
