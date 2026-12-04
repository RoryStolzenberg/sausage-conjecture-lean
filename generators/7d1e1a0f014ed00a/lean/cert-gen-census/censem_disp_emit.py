#!/usr/bin/env python3
r"""censem_disp_emit.py -- lane censem (Opus 5.5), 2026-10-15.  The dispatch of lem:five-norms (plans/census.md §19).

For each of the 402 census rows (343 uni5 A = empty, 49 gen5_census_v2 general, 10 regular), one ROOT-SIDE module
`Gen5Disp.<row>` that applies the soundness theorems to the row's certificate modules:

    lens_facts  : LensFacts fr lt                   (the row's lens tables, from the lens family chunk theorems)
    floors      : row.FloorsOk                      (FloorAsm.floorsOk_of: FW family, aux entries, leaves, regular)
    rowBound    : RowBoundFor <block> ![c0, c1, c2]  (CRow.rowBoundFor from the row's semantic bundle)

`Gen5Disp.Main{W,B3a,B3b}` (the row bounds of each block over its slice of `classTriples`) and `Gen5Disp.Main`:
`rows_all` (the 402 row bounds over `classTriples`) and
`five_norms_proof` (lem:five-norms written out; Expr check vs the frozen one: research/zsorry/gen/five_norms_fidelity.lean).

These modules import soundness modules; they are the dispatch, not certificate rows, and nothing imports them but
`Gen5Disp.Main`.  Inputs: the semantic emitter's records (research/censem/sem_emit_records.json) and the floor modules
(rows/Gen5Flr/<row>.lean), parsed for their FW family, lens tables, leaves and regular source.  A row whose inputs are
missing or inconsistent is REFUSED and nothing is written for it.

Usage: python3 -u censem_disp_emit.py [--rows NAME,...]   (default: all 402 + Main)
"""
import argparse, hashlib, json, os, re, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
ROWS = os.path.join(HERE, 'rows')
OUT = os.path.join(ROWS, 'Gen5Disp')
REC = os.path.join(LEAN, 'research', 'censem', 'sem_emit_records.json')

BLOCKS = {  # BlockLit (n1, d1, n2, d2, n3, d3) -> (Lean block name, index, L1, L2, L3)
    (2, 1, 51, 25, 11, 5): ('blockW', 0, Fraction(2), Fraction(51, 25), Fraction(11, 5)),
    (51, 25, 21, 10, 11, 5): ('blockB3a', 1, Fraction(51, 25), Fraction(21, 10), Fraction(11, 5)),
    (21, 10, 11, 5, 12, 5): ('blockB3b', 2, Fraction(21, 10), Fraction(11, 5), Fraction(12, 5)),
}
PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]


def content_hash():
    return hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:16]


def class_triples():
    """classTriples of Census/Classes.lean, in its order."""
    out = []
    for i in range(3):
        for k in range(12):
            for c0 in range(12):
                for c1 in range(12):
                    adm = 6 <= k <= 11 and (i == 0 or (i == 1 and k <= 9) or (i == 2 and k == 6))
                    if adm and 1 <= c0 and c0 + c1 <= k:
                        out.append((i, k, c0, c1, k - c0 - c1))
    return out


def parse_flr(row):
    p = os.path.join(ROWS, 'Gen5Flr', row + '.lean')
    s = open(p).read()
    m = re.search(r'noncomputable def fr : FRow := ⟨⟨(\d+), (\d+), (\d+), (\d+), (\d+), (\d+)⟩, (\d+), (\d+), (\d+), (\d+),', s)
    blk = tuple(int(v) for v in m.groups()[:6])
    c0, c1, c2, J = (int(v) for v in m.groups()[6:10])
    fw = re.search(r'theorem fw_ok : fwRowCheck (\S+)\.F (\d+) fL', s).group(1)
    lt_body = s[s.index('noncomputable def lt'):s.index('noncomputable def aux')]
    # each pair entry is either "[]" or a "lensTabOf X.D0 ++ lensTabOf X.D1 ..." expression, in PAIRS order
    body = lt_body.split(':=', 1)[1].split('/--')[0].strip()
    assert body.startswith('[') and body.rstrip().endswith(']'), row
    inner = body.strip()[1:-1]
    parts, depth, cur = [], 0, ''
    for ch in inner:
        if ch == '[':
            depth += 1
        elif ch == ']':
            depth -= 1
        if ch == ',' and depth == 0:
            parts.append(cur.strip()); cur = ''
        else:
            cur += ch
    parts.append(cur.strip())
    assert len(parts) == 6, (row, len(parts))
    lens = []
    for pt in parts:
        if pt == '[]':
            lens.append(None)
        else:
            tabs = [t.strip() for t in pt.split('++')]
            ns = set()
            chunks = []
            for t in tabs:
                mm = re.fullmatch(r'lensTabOf (\S+)\.D(\d+)', t)
                assert mm, (row, t)
                ns.add(mm.group(1)); chunks.append(int(mm.group(2)))
            assert len(ns) == 1 and chunks == list(range(len(chunks))), (row, pt)
            lens.append((ns.pop(), len(chunks)))
    genl = re.search(r'noncomputable def genL : List \(Nat × Int × List Int\) := (.*)', s).group(1)
    leaves = re.findall(r'Sausage\.Census\.Gen5Leaf\.(\S+?)\.(N\d+)\.pts', genl)
    reg = 'regI' in s and re.search(r'int_list_def regI := "\s*"', s) is None
    return dict(blk=blk, c=(c0, c1, c2), J=J, fw=fw, lens=lens, leaves=leaves, reg_nonempty=reg)


def parse_sem(row):
    p = os.path.join(ROWS, 'Gen5Sem', row, 'Data.lean')
    s = open(p).read()
    g = lambda k: re.search(r'\n  %s := (\S+)' % k, s).group(1)
    return dict(L0n=int(g('L0n')), L0d=int(g('L0d')), kless=int(g('kless')), c0=int(g('c0')), c1=int(g('c1')),
                c2=int(g('c2')))


def present(c, a, b):
    if c[a] < 1 or c[b] < 1:
        return False
    return a != b or c[a] >= 2


def emit_row(row, kind, h):
    f = parse_flr(row)
    sm = parse_sem(row)
    if (sm['c0'], sm['c1'], sm['c2']) != f['c']:
        raise ValueError('counts differ between Sem and Flr')
    bname, bidx, L1, L2, L3 = BLOCKS[f['blk']]
    c = f['c']
    flr = 'Sausage.Census.Gen5Flr.%s' % row
    sem = 'Sausage.Census.Gen5Sem.%s' % row
    imports = ['SausageLean.Census.FiveNorms', 'SausageLean.Census.FloorAsmGen', 'SausageLean.Census.Lens5ChkSound',
               'Gen5Sem.%s.Sem' % row, 'Gen5Flr.%s' % row]
    # lens bullets, in fin_cases order (a, b) over Fin 3 x Fin 3; absent pairs and a > b are closed by simp
    bullets = []
    for a in range(3):
        for b in range(3):
            if a > b or not present(c, a, b):
                continue
            ent = f['lens'][PAIRS.index((a, b))]
            if ent is None:
                raise ValueError('present pair (%d,%d) without a lens table' % (a, b))
            ns, nch = ent
            app = 'exact lensTab_sound (by norm_num) (by simp [Chk.RadLit.ok]) (by simp [Chk.RadLit.ok]) %s.chk%d e he'
            if nch == 1:
                bullets.append('  · ' + app % (ns, 0))
            else:
                pat = ' | '.join(['he'] * nch)
                lines = ['  · rcases he with %s' % pat]
                for j in range(nch):
                    lines.append('    · ' + app % (ns, j))
                bullets.append('\n'.join(lines))
    for a in range(3):
        for b in range(3):
            ent = f['lens'][PAIRS.index((min(a, b), max(a, b)))]
            if a <= b and not present(c, a, b) and ent is not None:
                raise ValueError('absent pair (%d,%d) with a lens table' % (a, b))
    # general leaves
    if f['leaves']:
        for (r2, node) in f['leaves']:
            if r2 != row:
                raise ValueError('leaf of another row')
            imports.append('Gen5Leaf.%s.%s.Glue' % (row, node))
        chain = ''
        for (r2, node) in reversed(f['leaves']):
            nd = 'Sausage.Census.Gen5Leaf.%s.%s' % (row, node)
            inner = '⟨%s.chunks, %s.node, %s.hchunks⟩' % (nd, nd, nd)
            chain = 'List.forall_mem_cons.2 ⟨%s, %s⟩' % (inner, chain if chain else 'List.forall_mem_nil _')
        leafproof = '(%s)' % chain
    else:
        leafproof = '(by simp [%s.genL])' % flr
    # regular source
    if kind == 'reg':
        rmod = 'Gen5Thm.Reg.%s_floor' % row
        rns = 'Sausage.Census.Reg.Row.%s' % row
        imports.append(rmod)
        regproof = ('    have e : %s.reg = %s.ms.zip %s.fs := by decide +kernel\n'
                    '    rw [e]\n'
                    '    refine reg_fact (fun i hi Ecode hE => %s.floors i hi Ecode ?_)\n'
                    '    have hfb : (%s.fr).blk = ⟨%d, %d, %d, %d, %d, %d⟩ := rfl\n'
                    '    have hc : (%s.fr).cls = censusClass %s ![%d, %d, %d] := by\n'
                    '      unfold FRow.cls\n'
                    '      rw [BlockLit.toBlock_eq (X := %s) (by rw [hfb]; norm_num [%s]) (by rw [hfb]; norm_num [%s])\n'
                    '        (by rw [hfb]; norm_num [%s])]\n'
                    '      congr 1\n'
                    '      funext j; fin_cases j <;> rfl\n'
                    '    rwa [hc] at hE') % ((flr, rns, rns, rns, flr) + f['blk'] +
                                         (flr, bname, c[0], c[1], c[2], bname, bname, bname, bname))
    else:
        if f['reg_nonempty']:
            raise ValueError('non-regular row with regular entries')
        regproof = '    intro e he\n    simp [%s.reg, %s.regI, pairsOf] at he' % (flr, flr)
    # the near-list bound
    L0 = Fraction(sm['L0n'], sm['L0d'])
    if L0 == L2 and sm['kless'] >= c[0]:
        hk = 'Or.inl ⟨CRow.two_cR_eq (by rw [hd]; decide) (by rw [hn, hd]; norm_num [%s]), by decide⟩' % bname
    elif L0 == L3 and sm['kless'] >= c[0] + c[1]:
        hk = 'Or.inr (Or.inl ⟨CRow.two_cR_eq (by rw [hd]; decide) (by rw [hn, hd]; norm_num [%s]), by decide⟩)' % bname
    elif L0 <= L1:
        hk = 'Or.inr (Or.inr (le_of_eq (CRow.two_cR_eq (by rw [hd]; decide) (by rw [hn, hd]; norm_num [%s]))))' % bname
    else:
        raise ValueError('kernel L0 %s matches no near-list bound' % L0)
    txt = []
    txt += ['import %s' % m for m in imports]
    txt.append('')
    txt.append('/-! Generated by cert-gen-census/censem_disp_emit.py (CONTENT-HASH %s): the dispatch of census row %s '
               '(%s, class counts (%d, %d, %d); lem:five-norms, lem:norm-classes, prop:norm-kernel (iii), '
               'lem:dp-sound, lem:contraction-bound). It applies the soundness theorems to the row\'s certificate '
               'modules and is imported only by the dispatch. Do not edit. -/' % (h, row, bname, c[0], c[1], c[2]))
    txt.append('')
    txt.append('set_option maxRecDepth 10000')
    txt.append('')
    txt.append('namespace Sausage.Census.Gen5Disp.%s' % row)
    txt.append('')
    txt.append('open Sausage.Census Sausage.Census.FloorAsm Sausage.Census.RowChk')
    txt.append('')
    txt.append('theorem lens_facts : LensFacts %s.fr %s.lt := by' % (flr, flr))
    txt.append('  intro a b hp e he')
    txt.append('  fin_cases a <;> fin_cases b <;>')
    txt.append('    simp (config := { decide := true }) [FRow.presentP, FRow.cnt, %s.fr, %s.lt, pidx] at hp he ⊢'
               % (flr, flr))
    txt += bullets
    txt.append('')
    txt.append('theorem floors : %s.row.FloorsOk := by' % sem)
    txt.append('  have hb := %s.bundle' % sem)
    txt.append('  refine floorsOk_of (fr := %s.fr) rfl hb.1 (CRow.cbarOk_of_bundle hb) (by decide) %s.fam_ok' % (flr, f['fw']))
    txt.append('    %s.fw_ok rfl rfl rfl %s.aux_ok lens_facts ?_ (reg := %s.reg) ?_ %s.walk_ok' % (flr, flr, flr, flr))
    txt.append('  · exact genFacts_of (by decide) (by decide) (by decide) %s.aux_ok' % flr)
    txt.append('      (leafOk_of_list %s.gen_ok %s)' % (flr, leafproof))
    txt.append('  · ' + regproof.lstrip())
    txt.append('')
    txt.append('/-- The row\'s bound for its class. -/')
    txt.append('theorem rowBound : RowBoundFor %s ![%d, %d, %d] := by' % (bname, c[0], c[1], c[2]))
    txt.append('  have hblk : %s.row.blk = ⟨%d, %d, %d, %d, %d, %d⟩ := rfl' % ((sem,) + f['blk']))
    txt.append('  have hn : %s.row.L0n = %d := rfl' % (sem, sm['L0n']))
    txt.append('  have hd : %s.row.L0d = %d := rfl' % (sem, sm['L0d']))
    txt.append('  exact CRow.rowBoundFor %s.bundle floors' % sem)
    txt.append('    (BlockLit.toBlock_eq (by rw [hblk]; norm_num [%s]) (by rw [hblk]; norm_num [%s])' % (bname, bname))
    txt.append('      (by rw [hblk]; norm_num [%s]))' % bname)
    txt.append('    (by funext j; fin_cases j <;> rfl) (CRow.L1_eq (by rw [hblk]; norm_num [%s]))' % bname)
    txt.append('    (%s)' % hk)
    txt.append('')
    txt.append('end Sausage.Census.Gen5Disp.%s' % row)
    return '\n'.join(txt) + '\n', (bidx, sum(c), c)


BLOCK_PART = {0: 'W', 1: 'B3a', 2: 'B3b'}


def emit_part(order, h, i):
    """Gen5Disp.Main<part>: the row bounds of one block, over the block's slice of classTriples."""
    part = BLOCK_PART[i]
    sub = [(e, r) for e, r in order if e[0] == i]
    txt = ['import SausageLean.Census.FiveNorms']
    txt += ['import Gen5Disp.%s' % r for _, r in sub]
    txt.append('')
    txt.append('/-! Generated by cert-gen-census/censem_disp_emit.py (CONTENT-HASH %s): the %d census row bounds of '
               'block %s (lem:five-norms, rem:class-count), in the order of classTriples. Do not edit. -/'
               % (h, len(sub), part))
    txt.append('')
    txt.append('set_option maxRecDepth 100000')
    txt.append('')
    txt.append('namespace Sausage.Census.Gen5Disp')
    txt.append('')
    txt.append('open Sausage.Census')
    txt.append('')
    txt.append('/-- The census classes of block %s, in the order of classTriples. -/' % part)
    txt.append('def classes%s : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=\n  [%s]'
               % (part, ', '.join('(%d, %d, %d, %d, %d)' % e for e, _ in sub)))
    txt.append('')
    chain = 'List.forall_mem_nil _'
    for e, r in reversed(sub):
        chain = 'List.forall_mem_cons.2 ⟨Sausage.Census.Gen5Disp.%s.rowBound,\n  %s⟩' % (r, chain)
    txt.append('/-- The row bounds of block %s. -/' % part)
    txt.append('theorem rows%s : ∀ e ∈ classes%s,' % (part, part))
    txt.append('    RowBoundFor (blockOf e.1) ![e.2.2.1, e.2.2.2.1, e.2.2.2.2] :=')
    txt.append('  ' + chain)
    txt.append('')
    txt.append('end Sausage.Census.Gen5Disp')
    return '\n'.join(txt) + '\n'


def emit_main(order, h):
    txt = ['import SausageLean.Census.FiveNorms']
    txt += ['import Gen5Disp.Main%s' % BLOCK_PART[i] for i in range(3)]
    txt.append('')
    txt.append('/-! Generated by cert-gen-census/censem_disp_emit.py (CONTENT-HASH %s): lem:five-norms from the 402 '
               'census row bounds (rem:class-count), the three blocks in the order of classTriples. Do not edit. -/' % h)
    txt.append('')
    txt.append('namespace Sausage.Census.Gen5Disp')
    txt.append('')
    txt.append('open Sausage.Census')
    txt.append('')
    txt.append('theorem classTriples_eq : classTriples = classesW ++ (classesB3a ++ classesB3b) := by decide +kernel')
    txt.append('')
    txt.append('/-- The 402 row bounds, one per census class. -/')
    txt.append('theorem rows_all : ∀ e ∈ classTriples,')
    txt.append('    RowBoundFor (blockOf e.1) ![e.2.2.1, e.2.2.2.1, e.2.2.2.2] := by')
    txt.append('  rw [classTriples_eq]')
    txt.append('  exact List.forall_mem_append.2 ⟨rowsW, List.forall_mem_append.2 ⟨rowsB3a, rowsB3b⟩⟩')
    txt.append('')
    txt.append('/-- **`lem:five-norms`**: "Let `d = 5`, let `6 ≤ k ≤ 11`, and let `Q` be an admissible list in `ℝ⁵` with `k` vectors and `L_Q < L₀`, where `L₀` is as in `lem:dp-bounds` (b). Then `𝔐(Q) ≥ 1.0·10⁻⁴`" (`L₀ = L0five k`, `𝔐(Q) = Mcap 5 c Q`). -/')
    txt.append('theorem five_norms_proof {k : ℕ} (hk : 6 ≤ k) (hk\' : k ≤ 11) (c : E 5) (Q : Finset (E 5))\n'
               '    (hQ : IsAdmissibleList c Q) (hcard : Q.card = k) (hL : listL c Q < L0five k) :\n'
               '    (0.0001 : ℝ) ≤ Mcap 5 c Q :=')
    txt.append('  five_norms_of_rows rows_all hk hk\' c Q hQ hcard hL')
    txt.append('')
    txt.append('end Sausage.Census.Gen5Disp')
    return '\n'.join(txt) + '\n'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--rows', default='')
    ap.add_argument('--no-main', action='store_true')
    a = ap.parse_args()
    h = content_hash()
    print('# censem_disp_emit.py CONTENT-HASH %s' % h)
    recs = json.load(open(REC))['rows']
    want = set(a.rows.split(',')) if a.rows else None
    os.makedirs(OUT, exist_ok=True)
    bycls = {}
    refused = 0
    for r in recs:
        if r.get('refused'):
            print('REFUSED (semantic emitter) %s' % r['name']); refused += 1; continue
        if want and r['name'] not in want:
            continue
        try:
            txt, key = emit_row(r['name'], r['kind'], h)
        except Exception as ex:
            print('REFUSED %s: %s' % (r['name'], ex)); refused += 1; continue
        k = (key[0], key[1], key[2][0], key[2][1], key[2][2])
        if k in bycls:
            print('REFUSED %s: class %s already has row %s' % (r['name'], k, bycls[k])); refused += 1; continue
        bycls[k] = r['name']
        open(os.path.join(OUT, r['name'] + '.lean'), 'w').write(txt)
    print('rows written %d  refused %d' % (len(bycls), refused))
    if want is None and not a.no_main:
        order = []
        for e in class_triples():
            if e not in bycls:
                print('MAIN NOT WRITTEN: class %s has no row' % (e,)); return
            order.append((e, bycls[e]))
        assert len(order) == 402
        for i in range(3):
            open(os.path.join(OUT, 'Main%s.lean' % BLOCK_PART[i]), 'w').write(emit_part(order, h, i))
        open(os.path.join(OUT, 'Main.lean'), 'w').write(emit_main(order, h))
        print('Main written over %d classes (parts W, B3a, B3b)' % len(order))


if __name__ == '__main__':
    main()
