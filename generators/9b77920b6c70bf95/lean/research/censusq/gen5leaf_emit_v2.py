#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gen5leaf_emit_v2.py -- lane censusq, 2026-10-13: a version-suffixed copy of cert-gen-census/gen5leaf_emit.py
(CONTENT-HASH 5e50e7ee8d7a8714, reviewed and frozen; lane leancemit, 2026-10-11, cover-pair refusal by leancfix,
2026-10-12) with ONE change: the per-panel allowance of the chunk claims is a parameter, --panel-allowance-log2
(default -38, which reproduces the original's modules byte for byte apart from the provenance comment).
Why: the generator ships G_lo = G_sum - npanels x 2^-38, where G_sum is the arb lower bound of the node TOTAL, not
the sum of the per-panel lo48. At nodes with >= 2916 panels the sum of lo48 falls below G_sum x 2^8 by up to ~0.3
units of 2^-48 per panel, so claims of sum (lo48 - 2^-38) cannot reach G_lo and the original refuses the node
(lean/research/censusq/RESULT.md s2). A smaller allowance (e.g. 2^-39) raises every claim and leaves G_lo, hence
the sidecar, the DP certificate and the row margin, untouched; the checker does not contain the allowance (chunkChk
only tests the chunk's value sum >= claimed), so the kernel still decides every chunk. The generator's checker
mirror puts every panel within 26 units of 2^-48 below lo48 on the rows this was written for, against 512 at 2^-39.
The original docstring follows.

STATUS: LIVE (the production emitter of the census leaf-checker modules; promoted from
lean/research/leancensusbl/bl_emit.py's `emit` mode, which stays the TEST emitter).

Input: a gen5_census_v2.py sidecar (`floor_cert_v2`, the contract of lean/plans/census.md s14.5).
Output, per general node <i> of the row, under <out>/Gen5Leaf/<ROW>/N<i>/  (ROW = the sidecar name, '-' -> '_'):
  Pts.lean    the target's flat point data  pts = [k, n0 d0 ... n4 d4 (point 1), ...]  (dyadic rationals num/den),
              ONE constant shared by every module of the node, so the chunk theorems and the node theorem
              name the same `pts` (nodeChk_sound's `hchunks` quantifies over chunk checks AT the node's pts);
  C<k>.lean   the chunk modules: the panel list cut into maximal subtrees of the bisection tree of [0, pi]^2
              with <= --chunk-panels panels AND a predicted peak private memory <= --mem-budget-mb, the
              prediction being the MEASURED linear model --mem-model (base + per panel, per value panel, per
              B value panel, per bracket, per inscribed cap; lean/plans/census.md s17 has the fit); per chunk an `int_list_def` flat list in segments of <= SEG ints
              (per panel: q dq r dr flag kind tri n_order order.. n_pairs (8 each).. n_caps3 (10 each)..) and
                  theorem chunk : chunkChk 64 48 pts m J box n data claimed = true := by decide +kernel
              with claimed = sum over the chunk's panels of (lo48 - 2^10) (the per-panel allowance 2^-38 at 2^48);
              --pack > 1 puts up to --pack chunk theorems in one module (C<k> then holds chunks k, k+1, ...);
  Node.lean   `chunks : List (Box x Int)`, the chunk boxes with their claimed sums in DFS order, and
                  theorem node : nodeChk 64 48 pts m J 40 G_lo chunks = true := by decide +kernel
              (imports only Pts: nodeChk re-walks the chunk boxes as a bisection tree and sums the claims);
  Glue.lean   imports Node and every chunk module and proves
                  theorem hchunks : forall c in chunks, exists n data, chunkChk 64 48 pts m J c.1 n data c.2 = true
              by List.forall_mem_cons / List.forall_mem_nil over the chunk theorems: exactly nodeChk_sound's
              `hchunks` hypothesis, so a later row-semantics module applies nodeChk_sound to (node, hchunks).
Every module imports only SausageLean.Census.BonfLeaf, SausageLean.Small.IntLit and this node's own modules: never
a module holding `sorry`s (BonfLeafSound is NOT imported; the consumer of nodeChk_sound lives downstream).
The emission record <out>/_rows/<ROW>.leaf.json lists every module with its sha256, box, panel count, int count and
claimed sum.  Refusals: (1) before anything is written, any node holding a cover panel (kind 3) whose cover-pair list
does not have exactly one entry -- the generator writes `pairs = []` when its theta form finds a two-cap cover that no
kappa-certified pair confirms, and the checker's coverChk refuses every such panel, so its chunk could only fail in the
kernel; the count is printed per node, refused or not; (2) at the node concerned (earlier nodes' files are then on
disk and the terminal line is absent): a node whose panels are not a bisection tiling of [0, pi]^2, or whose claimed
sums fall below G_lo * 2^8 (the node theorem could not pass).
Nothing here is on the soundness path: the kernel re-checks every byte.  No wall-clock datum in any output (rule 5).
"""
import argparse, hashlib, json, os, sys

HERE = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.realpath(__file__)))), 'cert-gen-census')
LEAN = os.path.dirname(HERE)            # this copy lives in lean/research/censusq/; HERE is the original's directory
LEAN_P = 48                     # the DATA scale of the sidecar (brackets, radii, lo48)
KERNEL_P = 64                   # the checker's working scale (Census/BonfLeaf.lean, chunkVal p pD)
G_P = 40                        # the scale of G_lo
ALLOW = 1 << (LEAN_P - 38)      # the per-panel allowance 2^-38, in units of 2^-48 (main() resets it from the CLI)
SEG = 4000                      # ints per `int_list_def` segment: a longer literal overflows the kernel's recursion depth
IMPORTS = ('SausageLean.Census.BonfLeaf', 'SausageLean.Small.IntLit')
NS_ROOT = 'Sausage.Census.Gen5Leaf'
CHECKER = os.path.join(LEAN, 'SausageLean', 'Census', 'BonfLeaf.lean')


def content_hash():
    """sha256 (16 hex) of this file: it imports no project-local module."""
    h = hashlib.sha256()
    with open(os.path.realpath(__file__), 'rb') as f:
        h.update(f.read())
    return h.hexdigest()[:16]


def file_sha(fn, n=None):
    h = hashlib.sha256()
    with open(fn, 'rb') as f:
        for blk in iter(lambda: f.read(1 << 20), b''):
            h.update(blk)
    return h.hexdigest()[:n] if n else h.hexdigest()


def num_den(v):
    """A sidecar coordinate as an exact (num, den); the sidecar ships dyadic rationals as floats or 'n/d' strings."""
    from fractions import Fraction
    fr = Fraction(v)
    return fr.numerator, fr.denominator


def flat_points(points):
    out = [len(points)]
    for p in points:
        for v in p:
            out += list(num_den(v))
    return out


def flat_panel(e):
    q, dq, r, dr, lo48, flag, kind, order, tri, pairs, caps3 = e
    out = [q, dq, r, dr, flag, kind, int(tri), len(order)] + list(order) + [len(pairs)]
    for b in pairs:
        if len(b) == 2:            # a cover pair (kind 3): the tag alone, padded to the bracket layout
            b = list(b) + [0] * 6
        if len(b) != 8:
            raise ValueError('bracket entry of length %d' % len(b))
        out += list(b)
    out += [len(caps3)]
    for c in caps3:
        if len(c) != 10:
            raise ValueError('inscribed-cap entry of length %d' % len(c))
        out += list(c)
    return out


def walk_tree(box, pans):
    """The bisection tree: ('empty', box) / ('leaf', box, panel) / ('cut', box, lo, hi); raises ValueError if the
    panels are not a bisection tiling under `box` (the checker's boxWalk would refuse them)."""
    Q, D, R, Dr = box
    if not pans:
        return ('empty', box)
    if len(pans) == 1 and tuple(pans[0][:4]) == (Q, D, R, Dr):
        return ('leaf', box, pans[0])
    if all(e[1] > D for e in pans):
        lo = [e for e in pans if (e[0] + 1) * 2 * D <= (2 * Q + 1) * e[1]]
        hi = [e for e in pans if e[0] * 2 * D >= (2 * Q + 1) * e[1]]
        if len(lo) + len(hi) != len(pans):
            raise ValueError('a panel crosses the t-midline of %r' % (box,))
        return ('cut', box, walk_tree((2 * Q, 2 * D, R, Dr), lo), walk_tree((2 * Q + 1, 2 * D, R, Dr), hi))
    if all(e[3] > Dr for e in pans):
        lo = [e for e in pans if (e[2] + 1) * 2 * Dr <= (2 * R + 1) * e[3]]
        hi = [e for e in pans if e[2] * 2 * Dr >= (2 * R + 1) * e[3]]
        if len(lo) + len(hi) != len(pans):
            raise ValueError("a panel crosses the t'-midline of %r" % (box,))
        return ('cut', box, walk_tree((Q, D, 2 * R, 2 * Dr), lo), walk_tree((Q, D, 2 * R + 1, 2 * Dr), hi))
    raise ValueError('not a bisection tiling at %r' % (box,))


def leaves(node):
    if node[0] == 'empty':
        return []
    if node[0] == 'leaf':
        return [node[2]]
    return leaves(node[2]) + leaves(node[3])


MODEL_KEYS = ('base', 'panel', 'value', 'B', 'pair', 'cap3')


def parse_model(s):
    """--mem-model 'base=..,panel=..,value=..,B=..,pair=..,cap3=..' (MB): the measured linear model of a chunk
    theorem's peak private memory, base + sum over its panels of panel_mb."""
    kv = dict(x.split('=') for x in s.split(','))
    if set(kv) != set(MODEL_KEYS):
        raise SystemExit('REFUSED: --mem-model needs exactly the keys %s' % ', '.join(MODEL_KEYS))
    return {k: float(v) for k, v in kv.items()}


def panel_mb(e, model):
    """Predicted private memory (MB) one panel adds to its chunk theorem: every panel, plus a value panel, plus a
    value panel on the integrated leaf B, plus each shipped bracket and each inscribed cap."""
    v = model['panel']
    if e[6] == 0:
        v += model['value'] + (model['B'] if e[5] == 1 else 0)
    return v + model['pair'] * len(e[9]) + model['cap3'] * len(e[10])


def chunk_mb(ls, model):
    return model['base'] + sum(panel_mb(e, model) for e in ls)


def chunks_of(node, cap, model, budget):
    """Maximal subtrees with <= cap panels and predicted peak <= budget MB, DFS order (empty subtrees dropped:
    nodeChk's walk gives them 0). A single panel over the budget is still one chunk (reported by the caller)."""
    ls = leaves(node)
    if node[0] == 'leaf' or (len(ls) <= cap and chunk_mb(ls, model) <= budget):
        return [(node[1], ls)] if ls else []
    return chunks_of(node[2], cap, model, budget) + chunks_of(node[3], cap, model, budget)


def lean_box(b):
    return '⟨%d, %d, %d, %d⟩' % tuple(b)


def ints_str(xs):
    return ' '.join(str(int(v)) for v in xs)


def data_defs(name, xs):
    """`int_list_def` segments `<name>_s<i>` of <= SEG ints and `noncomputable def <name> := s0 ++ s1 ++ ...`."""
    segs = [xs[i:i + SEG] for i in range(0, max(len(xs), 1), SEG)]
    text = ''
    for i, seg in enumerate(segs):
        text += 'int_list_def %s_s%d := "%s"\n' % (name, i, ints_str(seg))
    text += 'noncomputable def %s : List Int := %s\n\n' % (name, ' ++ '.join('%s_s%d' % (name, i) for i in range(len(segs))))
    return text


OPEN = 'open Sausage.Census.BonfLeaf\n\n'


def pts_def(pts):
    return 'int_list_def pts := "%s"\n\n' % ints_str(pts)


def chunk_thm(m, J, box, n, claimed):
    return ('theorem chunk : chunkChk %d %d pts %d %d %s %d data (%d) = true := by\n  decide +kernel\n\n'
            % (KERNEL_P, LEAN_P, m, J, lean_box(box), n, claimed))


def chunks_def(entries):
    """entries: [(box, claimed)] in DFS order."""
    return 'def chunks : List (Box × Int) :=\n  [%s]\n\n' % ',\n    '.join('(%s, %d)' % (lean_box(b), c) for b, c in entries)


def node_thm(m, J, G_lo):
    return ('theorem node : nodeChk %d %d pts %d %d %d (%d) chunks = true := by\n  decide +kernel\n\n'
            % (KERNEL_P, LEAN_P, m, J, G_P, G_lo))


def hchunks_thm(m, J, sizes):
    """forall_mem_cons.2 <h_0, forall_mem_cons.2 <h_1, ... forall_mem_nil _>>, h_k = <n_k, K<k>.data, K<k>.chunk>."""
    proof = 'List.forall_mem_nil _'
    for k in reversed(range(len(sizes))):
        proof = 'List.forall_mem_cons.2 ⟨⟨%d, K%d.data, K%d.chunk⟩,\n    %s⟩' % (sizes[k], k, k, proof)
    return ('theorem hchunks : ∀ c ∈ chunks, ∃ n data, chunkChk %d %d pts %d %d c.1 n data c.2 = true :=\n  %s\n\n'
            % (KERNEL_P, LEAN_P, m, J, proof))


def glue_rec_depth(nchunks):
    return max(512, 64 * nchunks)


def write_atomic(fn, text):
    os.makedirs(os.path.dirname(fn), exist_ok=True)
    with open(fn + '.tmp', 'w') as f:
        f.write(text)
    os.replace(fn + '.tmp', fn)


def header(imports, what, prov):
    return ('\n'.join('import ' + m for m in imports) + '\n\n'
            '/-! Generated by research/censusq/gen5leaf_emit_v2.py (CONTENT-HASH %s) from the gen5_census_v2.py sidecar %s '
            '(sha256 %s; sidecar generator hash %s), for the checker Census/BonfLeaf.lean (git blob %s): census row %s '
            '(lem:five-norms), general node %s (x = %d pi / %d), target %s. THIS MODULE: %s. The checker is the '
            'structure-free integrated S^2 leaf (rem:union-general, lem:slice); every value below is re-checked by the '
            'kernel. Do not edit. -/\n\n' % (prov['emitter'], prov['sidecar'], prov['sidecar_sha'], prov['gen_hash'],
                                              prov['checker_blob'], prov['row'], prov['node'], prov['m'], prov['J'],
                                              prov['target'], what))


def git_blob(fn):
    with open(fn, 'rb') as f:
        data = f.read()
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def bad_covers(pans):
    """The cover panels (kind 3) whose cover-pair list does not have exactly one entry: coverChk refuses them."""
    return sum(1 for e in pans if e[6] == 3 and len(e[9]) != 1)


def emit_node(d, node_id, nd, tgt, out, row, prov0, chunk_cap, pack, model, budget):
    J = d['J']
    m = d['nodes'][int(node_id)]
    pans = nd['panel_list']
    if len(pans) != nd['panels']:
        raise ValueError('node %s: panel_list has %d entries, panels = %d' % (node_id, len(pans), nd['panels']))
    tree = walk_tree((0, 1, 0, 1), pans)
    chunks = chunks_of(tree, chunk_cap, model, budget)
    if sum(len(c[1]) for c in chunks) != len(pans):
        raise ValueError('node %s: chunks do not cover the panels' % node_id)
    claimed = [sum(e[4] - ALLOW for e in ls) for _, ls in chunks]
    if sum(claimed) < nd['G_lo'] << (LEAN_P - G_P):
        raise ValueError('node %s: claimed sum %d < G_lo * 2^8 = %d' % (node_id, sum(claimed), nd['G_lo'] << 8))
    base = os.path.join(out, 'Gen5Leaf', row, 'N%s' % node_id)
    mod = 'Gen5Leaf.%s.N%s' % (row, node_id)
    ns = '%s.%s.N%s' % (NS_ROOT, row, node_id)
    prov = dict(prov0, node=node_id, m=m, J=J, target=nd['target'])
    pts = flat_points(tgt['points'])
    rec = {'node': int(node_id), 'm': m, 'J': J, 'target': nd['target'], 'G_lo': nd['G_lo'], 'panels': len(pans),
           'claimed_total': sum(claimed), 'cover_panels': sum(1 for e in pans if e[6] == 3),
           'bad_cover_panels': bad_covers(pans), 'modules': []}

    def put(name, text, kind, **kw):
        fn = os.path.join(base, name + '.lean')
        write_atomic(fn, text)
        rec['modules'].append(dict(module='%s.%s' % (mod, name), kind=kind, bytes=len(text.encode()),
                                   sha256=file_sha(fn), **kw))

    put('Pts', header(IMPORTS, 'the point data `pts` of the target, shared by every module of this node', prov)
        + 'namespace %s\n\n' % ns + pts_def(pts) + 'end %s\n' % ns, 'pts')
    chunk_mods = []                 # (module name, [(chunk index, box, n, claimed)])
    for g in range(0, len(chunks), pack):
        grp = list(range(g, min(g + pack, len(chunks))))
        name = 'C%d' % g
        text = header(IMPORTS + ('%s.Pts' % mod,),
                      'chunk%s %s of the node (%d panels), the leaf values summed over a bisection subtree' % (
                          's' if len(grp) > 1 else '', ', '.join(str(k) for k in grp),
                          sum(len(chunks[k][1]) for k in grp)), prov)
        text += OPEN
        ents, nints = [], 0
        for k in grp:
            box, ls = chunks[k]
            data = []
            for e in ls:
                data += flat_panel(e)
            nints += len(data)
            sub = '%s.K%d' % (ns, k)
            text += 'namespace %s\n\n' % sub
            text += data_defs('data', data)
            text += chunk_thm(m, J, box, len(ls), claimed[k])
            text += 'end %s\n\n' % sub
            ents.append(dict(chunk=k, box=list(box), panels=len(ls), ints=len(data), claimed=claimed[k],
                             value=sum(1 for e in ls if e[6] == 0), B=sum(1 for e in ls if e[6] == 0 and e[5] == 1),
                             tri=sum(1 for e in ls if e[8]),
                             caps3=sum(len(e[10]) for e in ls), pairs=sum(len(e[9]) for e in ls),
                             pred_mb=round(chunk_mb(ls, model))))
        put(name, text, 'chunks', chunks=ents, ints=nints)
        chunk_mods.append((name, grp))
    put('Node', header(IMPORTS + ('%s.Pts' % mod,),
                       'the node check: the %d chunk boxes tile [0, pi]^2 and their claimed sums reach G_lo' % len(chunks),
                       prov)
        + OPEN + 'namespace %s\n\n' % ns
        + chunks_def([(chunks[k][0], claimed[k]) for k in range(len(chunks))])
        + node_thm(m, J, nd['G_lo']) + 'end %s\n' % ns, 'node', chunks=len(chunks))
    put('Glue', header(IMPORTS + ('%s.Node' % mod,) + tuple('%s.%s' % (mod, n) for n, _ in chunk_mods),
                       'the chunk list in the form of the hypothesis `hchunks` of nodeChk_sound', prov)
        + 'set_option maxRecDepth %d\n\n' % glue_rec_depth(len(chunks)) + OPEN + 'namespace %s\n\n' % ns
        + hchunks_thm(m, J, [len(ls) for _, ls in chunks]) + 'end %s\n' % ns, 'glue')
    return rec, chunks


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('sidecar')
    ap.add_argument('--out', default=os.path.join(HERE, 'rows'))
    ap.add_argument('--chunk-panels', type=int, required=True,
                    help='max panels per chunk theorem (memory: lean/plans/census.md s17 gives the measured rule)')
    ap.add_argument('--mem-model', required=True, help="'base=..,panel=..,value=..,B=..,pair=..,cap3=..' (MB)")
    ap.add_argument('--mem-budget-mb', type=float, required=True, help='max predicted peak of one chunk theorem')
    ap.add_argument('--pack', type=int, default=1, help='chunk theorems per chunk module')
    ap.add_argument('--nodes', default='all')
    ap.add_argument('--panel-allowance-log2', type=int, default=-38,
                    help='per-panel allowance of the chunk claims, log2, in [-48, -38] (the original: -38)')
    a = ap.parse_args()
    global ALLOW
    if not -48 <= a.panel_allowance_log2 <= -38:
        sys.exit('REFUSED: --panel-allowance-log2 %d outside [-48, -38]' % a.panel_allowance_log2)
    ALLOW = 1 << (LEAN_P + a.panel_allowance_log2)
    model = parse_model(a.mem_model)
    d = json.load(open(a.sidecar))
    fc = d['floor_cert_v2']
    if fc['lean_p'] != LEAN_P or fc['panel_allowance_log2'] != -38:
        sys.exit('REFUSED: sidecar lean_p %r / allowance %r, this emitter needs 48 / -38'
                 % (fc['lean_p'], fc['panel_allowance_log2']))
    side = os.path.basename(a.sidecar)
    side = side[:-5] if side.endswith('.json') else side
    row = side.replace('-', '_')
    prov = dict(emitter=content_hash(), sidecar=side, sidecar_sha=file_sha(a.sidecar), gen_hash=d['content_hash'],
                checker_blob=git_blob(CHECKER)[:16], row=side)
    nodes = sorted(fc['nodes'].items(), key=lambda kv: int(kv[0]))
    if a.nodes != 'all':
        want = set(a.nodes.split(','))
        nodes = [(i, nd) for i, nd in nodes if i in want]
    print('# gen5leaf_emit_v2.py CONTENT-HASH %s; sidecar %s sha256 %s (generator %s); checker blob %s; held: p %d, '
          'pD %d, pG %d, sidecar G_lo allowance 2^-38 per panel, segment %d ints; varied: claim allowance 2^%d per panel, chunk-panels %d, mem-budget %.0f MB, '
          'mem-model %s, pack %d; %d general nodes'
          % (prov['emitter'], side, prov['sidecar_sha'][:16], prov['gen_hash'], prov['checker_blob'], KERNEL_P,
             LEAN_P, G_P, SEG, a.panel_allowance_log2, a.chunk_panels, a.mem_budget_mb, a.mem_model, a.pack, len(nodes)))
    bad = [(i, bad_covers(nd['panel_list']), sum(1 for e in nd['panel_list'] if e[6] == 3)) for i, nd in nodes]
    for i, b, c in bad:
        print('node %s: cover panels %d, without exactly one cover pair %d' % (i, c, b))
    nbad = sum(b for _, b, _ in bad)
    print('cover panels without exactly one cover pair: %d over %d nodes (%d nodes affected)'
          % (nbad, len(bad), sum(1 for _, b, _ in bad if b)))
    if nbad:
        sys.exit('REFUSED: %d cover panels without exactly one cover pair (nodes %s); nothing written'
                 % (nbad, ','.join(i for i, b, _ in bad if b)))
    recs = []
    for i, nd in nodes:
        rec, chunks = emit_node(d, i, nd, fc['targets'][nd['target']], a.out, row, prov, a.chunk_panels, a.pack,
                                model, a.mem_budget_mb)
        recs.append(rec)
        sizes = [len(ls) for _, ls in chunks]
        mbs = [chunk_mb(ls, model) for _, ls in chunks]
        over = sum(1 for v in mbs if v > a.mem_budget_mb)
        print('node %s: %d panels -> %d chunks (panels min %d max %d; predicted peak max %.0f MB, %d single-panel '
              'chunks over the budget), %d modules; claimed %d >= G_lo*2^8 %d (the node theorem needs >=)'
              % (i, rec['panels'], len(chunks), min(sizes), max(sizes), max(mbs), over, len(rec['modules']),
                 rec['claimed_total'], nd['G_lo'] << 8))
    record = dict(row=side, module_root='Gen5Leaf.%s' % row, emitter='research/censusq/gen5leaf_emit_v2.py',
                  emitter_hash=prov['emitter'], sidecar=side, sidecar_sha256=prov['sidecar_sha'],
                  sidecar_generator_hash=prov['gen_hash'], checker_blob=prov['checker_blob'],
                  panel_allowance_log2=a.panel_allowance_log2, chunk_panels=a.chunk_panels, mem_model=model, mem_budget_mb=a.mem_budget_mb, pack=a.pack,
                  bad_cover_panels=nbad, nodes=recs)
    write_atomic(os.path.join(a.out, '_rows', row + '.leaf.json'), json.dumps(record, indent=1) + '\n')
    print('GEN5LEAF-EMIT-DONE %s nodes %d modules %d' % (row, len(recs), sum(len(r['modules']) for r in recs)))


if __name__ == '__main__':
    main()
