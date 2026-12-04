#!/usr/bin/env python3
r"""floor_mirror.py -- helper cnscontr (Opus 5.5) for lane censem, 2026-10-14.  Plan: lean/plans/census.md section 19.C.

WHAT.  A Python mirror of the kernel-evaluated integer floors of `lean/SausageLean/Census/FloorChk.lean`, written
structurally like the Lean definitions (`dsGo`, `seqGo`, `pairSum`, `s1Int`, `s2Int`, `orderOk`), run against the
SHIPPED integers of the 392 consumed census rows (343 selected uni5 A = empty rows of MANIFEST.tsv minus J38400, and
the 49 gen5_census_v2 general rows of rows/_rows/*.dpv2.json).  Per row and per node with m <= J/2:
  (D)  dsInt(k, Clo, s2Int(cnt, lh))                      == the sidecar's f_ds[i]
  (B)  max over the generator's order set of bfInt(order) == the sidecar's f_bf[i]; the argmax order is recorded
       (first attaining order in sorted order), and orderOk(cnt, argmax) must be true
  (L)  v2 rows: lamInt(A_types, B_types, Clo, lh)         == floor_cert_v2.lambda[i] at every node it lists
  and f_ds = f_bf = 0 at every node with m > J/2.
Clo = Cbar[m_i].lo read from the row's OWN family module (`fam_module` of MANIFEST.tsv / the dpv2 record: the
table the Lean rows import; the uni5 rows use 30-digit tables whose Cbar[J/2].lo is 1 unit below a 40-digit
rebuild's), with the grid rebuilt by gen5_census_v2.grid_of only for the node list (it asserts it equals the
sidecar's); the number of indices where the module and the rebuilt grid differ is printed; lh(a, b) = lens_hi['(a, b)'][i] for a <= b.  An lh of a pair type the class does not contain is ABSENT:
it is None here, and the mirror RAISES if any formula reads it with nonzero weight (rule 11).
TESTED, IN WORDS: a value passes when the recomputed integer EQUALS the shipped integer.

PLANTS (rules 19, 23), per row at the node of largest unclipped f_ds (else the last node <= J/2):
  (P1) every present pair type's lh raised by +1 in turn: prints how many units each of dsInt, bfInt(argmax),
       lamInt moved, and whether it moved at all; a value clipped at 2^40 cannot move (reported as CLIPPED).
  (P1-lambda) at every node with lambda > 0, each pair type lamInt reads (A x B and B x B) raised by +1 in turn.
  (P2) the argmax order with one entry replaced by another type: orderOk must REFUSE (abort otherwise).
  (P3) lh + 2^20 for the pair type of largest weight: dsInt must move (it is unclipped at that node).
HELD: the generator's order set (6 block permutations + round robin); TWO_P = 2^40.  BUDGET: by work (every node of
every row once).  No wall clock in the output.
"""
import csv, glob, hashlib, itertools, json, os, re, sys
from collections import Counter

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


# ------------------------------------------------------------------ the mirror of FloorChk.lean
def fdiv(a, b):
    assert b > 0
    return a // b                      # Lean `Int.ediv` with a positive divisor = floor division


def lhs(lh, a, b):
    v = lh[(a, b)] if a <= b else lh[(b, a)]
    if v is None:
        raise ValueError('absent lh read at pair type %s' % ((a, b),))
    return v


def dsGo(S1, S2, k):
    # dsGo S1 S2 0 = 0; dsGo S1 S2 (k+1) = max (dsGo S1 S2 k) ((2 S1 (k+1) - 2 S2) / ((k+1)(k+2)))
    v = 0
    for kk in range(1, k + 1):
        v = max(v, fdiv(2 * S1 * kk - 2 * S2, kk * (kk + 1)))
    return v


def s2Int(cnt, lh):
    tot = 0
    for a in range(3):
        for b in range(a, 3):
            w = cnt[a] * (cnt[a] - 1) // 2 if a == b else cnt[a] * cnt[b]
            if w:
                tot += w * lhs(lh, a, b)
    return tot


def dsInt(k, Clo, S2):
    return min(TWO_P, dsGo(k * Clo, S2, k))


def aSum(lh, A, b):
    return sum(lhs(lh, b, a) for a in A)


def seqGo(lh, Clo, A, prior, rest):
    tot = 0
    prior = list(prior)
    for b in rest:
        tot += max(0, Clo - aSum(lh, A, b) - aSum(lh, prior, b))
        prior.append(b)
    return tot


def bfInt(order, Clo, lh):
    return min(TWO_P, seqGo(lh, Clo, [], [], order))


def s1Int(lh, Clo, A, B):
    return sum(max(0, Clo - aSum(lh, A, b)) for b in B)


def pairSum(f, l):
    return sum(f(l[p], l[q]) for p in range(len(l)) for q in range(p + 1, len(l)))


def lamInt(A, B, Clo, lh):
    return dsGo(s1Int(lh, Clo, A, B), pairSum(lambda a, b: lhs(lh, a, b), B), len(B))


def orderOk(cnt, order):
    return all(order.count(a) == cnt[a] for a in range(3))


# ------------------------------------------------------------------ rows
def load_rows():
    lines = [l for l in open(os.path.join(CG, 'MANIFEST.tsv')) if not l.startswith('#')]
    rows = []
    for r in csv.DictReader(lines, delimiter='\t'):
        if r['floor_type'] == 'A=empty' and not r['grid'].startswith('J38400'):
            rows.append(('uni5', r['class'], os.path.join(REPO, r['sidecar']), os.path.join(REPO, r['fam_module'])))
    for f in sorted(glob.glob(os.path.join(CG, 'rows/_rows/*.dpv2.json'))):
        d = json.load(open(f))
        rows.append(('v2', d['class'], os.path.join(REPO, d['sidecar']), os.path.join(REPO, d['fam_module'])))
    return rows


_fam_cache = {}


def fam_Clo(path):
    if path not in _fam_cache:
        txt = open(path).read()
        parts = re.findall(r'int_pair_list_def Cbar(?:_s(\d+))? := "([^"]*)"', txt)
        assert parts, path
        v = []
        for _, body in sorted(parts, key=lambda t: int(t[0]) if t[0] else -1):   # Cbar_s0 ++ Cbar_s1 ++ ...
            v += [int(t) for t in body.split()]
        _fam_cache[path] = v[0::2]
    return _fam_cache[path]


def gen_orders(counts):
    orders = set()
    for perm in itertools.permutations(range(3)):
        orders.add(tuple(c for c in perm for _ in range(counts[c])))
    rr, rem = [], list(counts)
    while sum(rem):
        for c in range(3):
            if rem[c]:
                rr.append(c); rem[c] -= 1
    orders.add(tuple(rr))
    return sorted(orders)


def lh_at(s, i):
    lh = {(a, b): None for a in range(3) for b in range(a, 3)}
    for key, col in s['lens_hi'].items():
        a, b = (int(v) for v in key.strip('()').split(','))
        lh[(a, b)] = col[i]
    return lh


def main():
    print('# floor_mirror.py CONTENT-HASH %s (over itself + uni5_engine.py + gen5_census_v2.py)' % content_hash())
    rows = load_rows()
    print('rows %d (uni5 %d, v2 %d)' % (len(rows), sum(r[0] == 'uni5' for r in rows), sum(r[0] == 'v2' for r in rows)))
    bad = []
    nds = nbf = nlam = nbeyond = 0
    argmax_hist = Counter()
    p1 = Counter()          # (quantity, outcome) -> count
    p1_moves = {'ds': Counter(), 'bf': Counter(), 'lam': Counter()}
    p1_lampos = Counter()
    p2_refused = p2_total = 0
    p3_moved = p3_total = 0
    fam_diff = Counter()
    for kind, cname, sc, fam in rows:
        s = json.load(open(sc))
        cls = G.census_of(s['class'])
        g = G.grid_of(s, cls)
        CL = fam_Clo(fam)
        assert len(CL) == g.J + 1
        fam_diff[os.path.basename(fam)] = sum(1 for q in range(g.J + 1) if CL[q] != int(g.Cbar[q][0]))
        cnt = list(cls.counts)
        k = cls.m
        assert k == sum(cnt)
        half = g.J // 2
        orders = gen_orders(cnt)
        lamd = {}
        A = B = None
        if kind == 'v2':
            fc = s['floor_cert_v2']
            A, B = list(fc['A_types']), list(fc['B_types'])
            assert Counter(A) + Counter(B) == Counter(cls.point_classes())
            lamd = {int(kk): v for kk, v in fc['lambda'].items()}
        best_node, best_val = None, -1
        argmax_of = {}
        for i in range(s['n'] + 1):
            if g.m[i] > half:
                nbeyond += 1
                if s['f_ds'][i] != 0 or s['f_bf'][i] != 0:
                    bad.append((cname, i, 'beyond-half nonzero'))
                if i in lamd and lamd[i] != 0:
                    bad.append((cname, i, 'beyond-half lambda nonzero'))
                continue
            Clo = CL[g.m[i]]
            lh = lh_at(s, i)
            v = dsInt(k, Clo, s2Int(cnt, lh))
            nds += 1
            if v != s['f_ds'][i]:
                bad.append((cname, i, 'f_ds', v, s['f_ds'][i]))
            if v < TWO_P and v > best_val:
                best_node, best_val = i, v
            vals = [(bfInt(o, Clo, lh), o) for o in orders]
            vb = max(x for x, _ in vals)
            o_arg = next(o for x, o in vals if x == vb)
            argmax_of[i] = o_arg
            nbf += 1
            if vb != s['f_bf'][i]:
                bad.append((cname, i, 'f_bf', vb, s['f_bf'][i]))
            if not orderOk(cnt, list(o_arg)):
                bad.append((cname, i, 'orderOk refuses argmax'))
            argmax_hist[orders.index(o_arg)] += 1
            if i in lamd:
                vl = lamInt(A, B, Clo, lh)
                nlam += 1
                if vl != lamd[i]:
                    bad.append((cname, i, 'lambda', vl, lamd[i]))
        if kind == 'v2':
            missing = [i for i in lamd if g.m[i] <= half and i not in argmax_of]
            if missing:
                bad.append((cname, 'lambda keys not visited', missing[:5]))
            # P1-lambda: at every node with lambda > 0, each pair type that lamInt reads (A x B or B x B) gets +1
            for i in sorted(lamd):
                if lamd[i] <= 0:
                    continue
                Clo = CL[g.m[i]]
                lh = lh_at(s, i)
                read = {tuple(sorted((b, a))) for b in B for a in A}
                read |= {tuple(sorted((B[p], B[q]))) for p in range(len(B)) for q in range(p + 1, len(B))}
                for pt in sorted(read):
                    lh2 = dict(lh); lh2[pt] = lh[pt] + 1
                    d = lamInt(A, B, Clo, lh2) - lamd[i]
                    p1_lampos[d] += 1
        # plants
        i = best_node if best_node is not None else max(argmax_of)
        Clo = CL[g.m[i]]
        lh = lh_at(s, i)
        o_arg = list(argmax_of[i])
        base = {'ds': dsInt(k, Clo, s2Int(cnt, lh)), 'bf': bfInt(o_arg, Clo, lh),
                'lam': lamInt(A, B, Clo, lh) if kind == 'v2' else None}
        present = [pt for pt, v in lh.items() if v is not None]
        for pt in present:
            lh2 = dict(lh); lh2[pt] = lh[pt] + 1
            new = {'ds': dsInt(k, Clo, s2Int(cnt, lh2)), 'bf': bfInt(o_arg, Clo, lh2),
                   'lam': lamInt(A, B, Clo, lh2) if kind == 'v2' else None}
            for q in ('ds', 'bf', 'lam'):
                if base[q] is None:
                    continue
                d = new[q] - base[q]
                if base[q] >= TWO_P and d == 0:
                    p1[(q, 'CLIPPED')] += 1
                else:
                    p1[(q, 'moved' if d else 'unmoved')] += 1
                p1_moves[q][d] += 1
        # P2: wrong multiset
        o_bad = list(o_arg)
        o_bad[0] = (o_bad[0] + 1) % 3
        p2_total += 1
        if not orderOk(cnt, o_bad):
            p2_refused += 1
        else:
            bad.append((cname, 'P2 orderOk accepted a wrong multiset'))
        # P3: big plant on the heaviest pair type
        if best_node is not None:
            wts = {pt: (cnt[pt[0]] * (cnt[pt[0]] - 1) // 2 if pt[0] == pt[1] else cnt[pt[0]] * cnt[pt[1]])
                   for pt in present}
            pt = max(wts, key=lambda t: (wts[t], t))
            lh3 = dict(lh); lh3[pt] = lh[pt] + 2 ** 20
            p3_total += 1
            if dsInt(k, Clo, s2Int(cnt, lh3)) != base['ds']:
                p3_moved += 1
            else:
                bad.append((cname, 'P3 dsInt did not move'))
    print('values compared: f_ds %d, f_bf %d, lambda %d; nodes beyond pi/2 checked zero: %d' % (nds, nbf, nlam, nbeyond))
    print('family modules used: %d; indices where the module Cbar.lo differs from the 40-digit grid rebuild: %s'
          % (len(fam_diff), dict(sorted(fam_diff.items()))))
    print('MISMATCHES: %d' % len(bad))
    for b in bad[:20]:
        print('  MISMATCH', b)
    print('argmax order index histogram (index into the sorted generator order set): %s' % dict(sorted(argmax_hist.items())))
    print('PLANT P1 (lh +1 at one present pair type, per row at its largest unclipped-f_ds node):')
    for q in ('ds', 'bf', 'lam'):
        outs = {o: p1[(q, o)] for o in ('moved', 'unmoved', 'CLIPPED')}
        print('  %-3s %s  move distribution (units of 2^-40): %s' % (q, outs, dict(sorted(p1_moves[q].items()))))
    print('PLANT P1-lambda (lh +1 at each pair type lamInt reads, at every node with lambda > 0): move distribution %s'
          % dict(sorted(p1_lampos.items())))
    print('PLANT P2 (argmax order, one entry changed to another type): orderOk refused %d of %d' % (p2_refused, p2_total))
    print('PLANT P3 (lh + 2^20 on the heaviest pair type): dsInt moved in %d of %d rows' % (p3_moved, p3_total))
    ok = not bad and p2_refused == p2_total and p3_moved == p3_total
    print('FLOOR-MIRROR-DONE verdict %s' % ('PASS' if ok else 'FAIL'))


if __name__ == '__main__':
    main()
