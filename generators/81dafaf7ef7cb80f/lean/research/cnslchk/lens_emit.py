#!/usr/bin/env python3
r"""lens_emit.py -- helper cnslchk (Opus 5.5) of lane censem, 2026-10-14.  STATUS: LIVE.
Brief: chain/mailbox/briefs/20261014-2227-cnslchk-brief.md.  Plan: lean/plans/census.md sections 19.5 (K3), 19.10, 19.K.

WHAT.  The emitter of the census lens family tables: for ONE (J, rho_a, rho_b) family of the 392 consumed census rows
(K3's keying, lean/research/censem/k3_lens_mirror.py `families`), it writes a Lean module whose data are the shipped
`lens_hi` integers with one witness each, and whose theorems are `lensTabCheck J ra rb (lensTabOf D<k>) = true` by
`decide +kernel` (checker `SausageLean/Census/Lens5Chk.lean`, soundness `lensTab_sound` in `Census/Lens5ChkSound.lean`).

WITNESSES.  Exactly the K3 mirror's bracket choices (imported READ-ONLY): the x = pi/2 lune when 2m = J (g_lo =
floor((g - 2^-49) 2^64)); `zero` when hi(R2) <= 0; otherwise `closed` with `brackets(x, tan(g/2))` (alpha_hi up by
2^-49 max(1, 1/cos alpha), beta_lo down by 2^-49 max(1, 1/(R t0))).  The mirror's fallback (lens_antitone at g' < g) is
NOT emitted: a value that would need it aborts the emission.

BEFORE WRITING, every entry is replayed by `lens_chk_py`, an operation-for-operation Python twin of `lensChk` (the
DI operations of cert-gen-census/leancsim_precision.py), and must PASS; the replay's upper end must also equal the K3
mirror's `check_one` value on the same entry (the twin adds only guards: 0 < lo(S), 0 <= alpha_hi, beta_lo <= pi/2,
the q guards of ChkCore).  TESTED INEQUALITY, IN WORDS: an entry passes when the shipped lens_hi, scaled to 2^64, is AT
LEAST the upper end of the p = 64 enclosure of ell_5.  ORIENTATION GATE: each run feeds the twin the tightest entry
with lens_hi lowered to one unit under its enclosure and aborts unless that entry is REFUSED.

DATA FORM.  One `int_list_def D<k>` per chunk, five integers per entry: m, lens_hi, tag, a, b with tag 0 = zero (a = b
= 0), 1 = closed (a = alpha_hi, b = beta_lo), 2 = lune (a = g_lo, b = 0).  Chunks hold <= --chunk entries (default
200 = 10^3 integers, cost trap "<= 10^3 cells per declaration").

PLANTS (--plant FILE): a module of theorems `lensTabCheck ... = false`, each a refused table: (P1) the chunk holding
the tightest closed entry with that entry's lens_hi lowered by 6 units; (P2) the lune entry lowered by 6; (P3) a zero
entry with lens_hi = -1; (P4) an entry with 2m > J; (P5) the tightest closed entry re-tagged zero; (P6) the lune
witness at a grid index with 2m != J.  It must BUILD (every refusal is then a kernel-checked fact).

usage: python3 -u lens_emit.py --list
       python3 -u lens_emit.py --family J600/11/5/2s2 [--chunk 500] [--out DIR] [--plant FILE]
"""
import argparse, hashlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(LEAN, 'research', 'censem'))
import k3_lens_mirror as M          # noqa: E402  (also puts cert-gen-census on sys.path)
import leancsim_precision as D      # noqa: E402
import uni5_engine as U             # noqa: E402
mp = M.mp

P = 64
DEFAULT_OUT = os.path.join(LEAN, 'cert-gen-census', 'rows')


def content_hash():
    """sha256[:16] over this file and every project-local module it imports."""
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.abspath(M.__file__), os.path.join(M.CG, 'leancsim_precision.py'),
              os.path.join(M.CG, 'uni5_engine.py')):
        h.update(open(f, 'rb').read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ the Python twin of Census/Lens5Chk.lean
def ile(a, b):
    return a <= b


def lensR2(S, C, T):
    return D.sub(D.mul(P, S, S), D.mul(P, D.mul(P, C, C), D.mul(P, T, T)))


def lensVal(S, C, T, R, al, be):
    S2 = D.mul(P, S, S)
    one = D.ofInt(P, 1)
    head = D.sub(D.divNat(D.sub(one, C), 2), D.divNat(D.mul(P, C, S2), 4))
    inner = D.sub(D.add(D.divNat(D.mul(P, D.mul(P, D.mul(P, C, C), T), R), 2),
                        D.mul(P, D.mul(P, C, D.add(one, D.divNat(S2, 2))), (al, al))), (be, be))
    return D.add(head, D.divPos(P, inner, D.piI(P)))


def lensLuneVal(g):
    return D.divPos(P, D.sub(D.piI(P), (g, g)), D.mul(P, D.ofInt(P, 2), D.piI(P)))


def lens_core(J, m, Q, T, lh, w):
    """-> (ok, upper end at 2^64 or None).  Short-circuits in the order of the Lean `&&` chain."""
    tag = w[0]
    target = lh * (1 << 24)
    if tag == 'zero':
        S, C = D.sinCosTab(P, D.gridX(P, J, m))
        hi = lensR2(S, C, T)[1]
        return (ile(hi, 0) and ile(0, lh)), 0
    if tag == 'closed':
        al, be = w[1], w[2]
        S, C = D.sinCosTab(P, D.gridX(P, J, m))
        R2 = lensR2(S, C, T)
        if not (ile(1, R2[0]) and ile(1, S[0])):
            return False, None
        R = D.sqrtNN(P, R2)
        y = D.divPos(P, D.mul(P, C, T), S)
        Sa, _ = D.sinCosTab(P, (al, al))
        Sb, Cb = D.sinCosTab(P, (be, be))
        halfPi = D.divNat(D.piI(P), 2)[0]
        if not (ile(0, al) and ile(al, halfPi) and ile(y[1], Sa[0]) and ile(0, be) and ile(be, halfPi)
                and ile(D.mul(P, Sb, R)[1], D.mul(P, Cb, T)[0])):
            return False, None
        V = lensVal(S, C, T, R, al, be)[1]
        return ile(V, target), V
    if tag == 'lune':
        g = w[1]
        if not (2 * m == J):
            return False, None
        _, Cg = D.sinCosTab(P, (g, g))
        if not (ile(Q[1], Cg[0]) and ile(g, D.piI(P)[0])):
            return False, None
        V = lensLuneVal(g)[1]
        return ile(V, target), V
    return False, None


def radI(r):
    return M.rhoI(P, r)


def lens_chk(J, m, ra, rb, lh, w):
    A, B = radI(ra), radI(rb)
    if not (ile(1, D.mul(P, D.ofInt(P, 2), D.mul(P, A, B))[0])):           # sepCosOk
        return False, None
    Q = M.qI(P, ra, rb)                                                     # = sepCosI 64 A B
    if not (ile(1, D.add(D.ofInt(P, 1), Q)[0]) and ile(1, D.sub(D.ofInt(P, 1), Q)[0])):   # qOk
        return False, None
    return lens_core(J, m, Q, M.t0I(P, Q), lh, w)


def lens_tab_check(J, ra, rb, tab):
    """-> index of the first refused entry, or None."""
    for i, (m, lh, w) in enumerate(tab):
        if not (2 * m <= J and lens_chk(J, m, ra, rb, lh, w)[0]):
            return i
    return None


# ------------------------------------------------------------------ witnesses (the K3 mirror's choices)
def witness(J, m, ra, rb, x_true, g_true):
    if 2 * m == J:
        return ('lune', M.floor_dy(g_true - M.EPS))
    Q = M.qI(P, ra, rb)
    T = M.t0I(P, Q)
    S, C = D.sinCosTab(P, D.gridX(P, J, m))
    R2 = lensR2(S, C, T)
    if R2[1] <= 0:
        return ('zero',)
    if R2[0] > 0:
        al, be = M.brackets(x_true, mp.tan(g_true / 2))
        return ('closed', al, be)
    raise SystemExit('lens_emit: m = %d is undecided (lo(R2) <= 0 < hi(R2)); the fallback is not emitted' % m)


def enc(w):
    return {'zero': lambda: (0, 0, 0), 'closed': lambda: (1, w[1], w[2]), 'lune': lambda: (2, w[1], 0)}[w[0]]()


# ------------------------------------------------------------------ Lean text
def rad_lean(r):
    return 'Chk.RadLit.twoSqrt2' if r == '2s2' else '(Chk.RadLit.rat %d %d)' % (r.numerator, r.denominator)


def rad_tag(r):
    return '2s2' if r == '2s2' else '%dd%d' % (r.numerator, r.denominator)


def rad_disp(r):
    return '2 sqrt 2' if r == '2s2' else '%d/%d' % (r.numerator, r.denominator)


def fam_name(J, ra, rb):
    return 'F_J%d_%s_%s' % (J, rad_tag(ra), rad_tag(rb))


def flat(entries):
    return ' '.join('%d %d %d %d %d' % ((m, lh) + enc(w)) for m, lh, w in entries)


def emit_module(J, ra, rb, tab, chunk, key, H, nrows):
    name = fam_name(J, ra, rb)
    ns = 'Sausage.Census.Gen5Lens.' + name
    head = ('import SausageLean.Census.Lens5Chk\nimport SausageLean.Small.IntLit\n\n'
            '/-! Generated by lens_emit (CONTENT-HASH %s): the census lens family %s (grid J = %d, class radii '
            '%s and %s; %d entries, the shipped lens_hi of %d census rows of lem:five-norms). Each entry m, lh, '
            'tag, a, b certifies lh/2^40 >= ell_5(m pi/J, arccos q), q the pair cosine bound of lem:ds (iii), by the '
            'closed form of lem:app-lens (tag 1, angles a, b), the lune at x = pi/2 (tag 2, angle a) or the empty '
            'lens (tag 0); every value is re-checked by the kernel. Do not edit. -/\n\nnamespace %s\n'
            % (H, '/'.join(key), J, rad_disp(ra), rad_disp(rb), len(tab), nrows, ns))
    parts = [head]
    for k in range(0, len(tab), chunk):
        c = k // chunk
        parts.append('\nint_list_def D%d := "%s"\n' % (c, flat(tab[k:k + chunk])))
        parts.append('\ntheorem chk%d : lensTabCheck %d %s %s (lensTabOf D%d) = true := by\n  decide +kernel\n'
                     % (c, J, rad_lean(ra), rad_lean(rb), c))
    parts.append('\nend %s\n' % ns)
    return name, ''.join(parts)


def emit_plants(J, ra, rb, tab, chunk, key, H, tight_i):
    """theorems `... = false`; returns (text, list of (label, what moved))."""
    name = 'Plant_' + fam_name(J, ra, rb)
    ns = 'Sausage.Census.Gen5Lens.' + name
    out = ['import SausageLean.Census.Lens5Chk\nimport SausageLean.Small.IntLit\n\n'
           '/-! Generated by lens_emit (CONTENT-HASH %s): PLANTS for the census lens family %s. Every theorem states '
           'that a corrupted table is REFUSED. -/\n\nnamespace %s\n' % (H, '/'.join(key), ns)]
    moved = []

    def add(label, entries, why):
        bad = lens_tab_check(J, ra, rb, entries)
        if bad is None:
            raise SystemExit('lens_emit: plant %s is ACCEPTED by the Python twin (%s)' % (label, why))
        out.append('\n-- %s\nint_list_def %s := "%s"\n\ntheorem %s_refused : lensTabCheck %d %s %s (lensTabOf %s) '
                   '= false := by\n  decide +kernel\n' % (why, label, flat(entries), label, J, rad_lean(ra),
                                                          rad_lean(rb), label))
        moved.append((label, why))

    c0 = (tight_i // chunk) * chunk
    ch = [list(e) for e in tab[c0:c0 + chunk]]
    m, lh, w = ch[tight_i - c0]
    ch[tight_i - c0] = (m, lh - 6, w)
    add('P1', [tuple(e) for e in ch], 'P1: chunk %d with the tightest closed entry m = %d lowered by 6 units (%d -> %d)'
        % (tight_i // chunk, m, lh, lh - 6))
    lune = [e for e in tab if e[2][0] == 'lune']
    if lune:
        m, lh, w = lune[0]
        add('P2', [(m, lh - 6, w)], 'P2: the lune entry m = %d lowered by 6 units (%d -> %d)' % (m, lh, lh - 6))
    zero = [e for e in tab if e[2][0] == 'zero']
    if zero:
        m, lh, w = zero[0]
        add('P3', [(m, -1, w)], 'P3: the zero entry m = %d with lens_hi -1 (from %d)' % (m, lh))
    m, lh, w = tab[-1]
    mm = J // 2 + 1
    add('P4', [(mm, lh, w)], 'P4: the last entry moved to m = %d > J/2 (from m = %d)' % (mm, m))
    m, lh, w = tab[tight_i]
    add('P5', [(m, lh, ('zero',))], 'P5: the tightest closed entry m = %d (lens_hi %d kept) re-tagged zero' % (m, lh))
    lm, llh, lw = lune[0] if lune else (None, None, None)
    if lune:
        add('P6', [(m, llh, lw)], 'P6: the lune witness and lens_hi of m = %d moved to m = %d (2m != J)' % (lm, m))
    out.append('\nend %s\n' % ns)
    return ''.join(out), moved


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--family')
    ap.add_argument('--chunk', type=int, default=200)
    ap.add_argument('--out', default=DEFAULT_OUT)
    ap.add_argument('--plant')
    a = ap.parse_args()
    H = content_hash()
    print('# lens_emit.py CONTENT-HASH %s (over itself + censem/k3_lens_mirror.py + leancsim_precision.py + '
          'uni5_engine.py)' % H)
    print('# held: p = %d, sinCosTab m = 2, bracket unit 2^-49 (the K3 mirror\'s), chunk %d entries' % (P, a.chunk))
    print('# tested inequality, in words: an entry PASSES when lens_hi * 2^24 is at least the upper end of the '
          'p = 64 enclosure of ell_5')
    fam, bad = M.families(M.load_rows())
    if bad:
        raise SystemExit('lens_emit: family-identity mismatches: %d' % len(bad))
    if a.list:
        for key, F in sorted(fam.items()):
            print('%-24s values %5d rows %3d' % ('/'.join(key), len(F['nodes']), len(set(F['rows']))))
        return
    keys = {'/'.join(k): k for k in fam}
    if a.family not in keys:
        raise SystemExit('lens_emit: no family %r' % a.family)
    key = keys[a.family]
    F = fam[key]
    J, ra, rb = F['J'], F['ra'], F['rb']
    D.TAB64 = D.parse_tab() if D.TAB64 is None else D.TAB64
    mp.mp.dps = 40
    rv = lambda r: mp.sqrt(8) if r == '2s2' else mp.mpf(r.numerator) / r.denominator
    g_true = U.sep_angle(rv(ra), rv(rb))
    tab, stat, tight = [], {}, None
    for m, lh in zip(F['nodes'], F['lens']):
        x_true = U.mp.pi * m / J
        w = witness(J, m, ra, rb, x_true, g_true)
        ok, V = lens_chk(J, m, ra, rb, lh, w)
        if not ok:
            raise SystemExit('lens_emit: m = %d (%s) is REFUSED by the twin' % (m, w[0]))
        st, Vm, _ = M.check_one(P, J, m, ra, rb, x_true, g_true, lh)        # the K3 mirror on the same entry
        if {'zero': 'zero', 'closed': 'closed', 'lune': 'halfpi'}[w[0]] != st or int(Vm) != int(V):
            raise SystemExit('lens_emit: m = %d: twin (%s, %s) != K3 mirror (%s, %s)' % (m, w[0], V, st, Vm))
        if V < U.lens5(x_true, g_true) * 2 ** P:
            raise SystemExit('lens_emit: m = %d: the upper end is BELOW the generator lens5 (R1)' % m)
        stat[w[0]] = stat.get(w[0], 0) + 1
        slack = (lh << 24) - V
        if w[0] == 'closed' and (tight is None or slack < tight[0]):
            tight = (slack, len(tab), m, lh, V)
        tab.append((m, lh, w))
    # orientation gate: the tightest closed entry one unit under its enclosure must be refused
    slack, ti, m, lh, V = tight
    p1 = (V >> 24) - 1
    if lens_chk(J, m, ra, rb, p1, tab[ti][2])[0]:
        raise SystemExit('lens_emit: ORIENTATION GATE: an entry one unit under its enclosure was ACCEPTED')
    print('family %s  J %d  entries %d  status %s  rows %d' % (a.family, J, len(tab), stat, len(set(F['rows']))))
    print('tightest closed entry m = %d: slack %.3f units of 2^-40; orientation gate: lens_hi %d -> %d (moved %d) '
          'REFUSED' % (m, slack / 2.0 ** 24, lh, p1, p1 - lh))
    print('K3-mirror identity: twin upper end == check_one upper end on %d/%d entries' % (len(tab), len(tab)))
    name, text = emit_module(J, ra, rb, tab, a.chunk, key, H, len(set(F['rows'])))
    d = os.path.join(a.out, 'Gen5Lens')
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, name + '.lean')
    with open(path, 'w') as fh:
        fh.write(text)
    print('wrote %s  (%d chunks, %d bytes)' % (os.path.relpath(path, LEAN), (len(tab) + a.chunk - 1) // a.chunk,
                                              len(text)))
    if a.plant:
        text, moved = emit_plants(J, ra, rb, tab, a.chunk, key, H, ti)
        with open(a.plant, 'w') as fh:
            fh.write(text)
        for lab, why in moved:
            print('plant %s' % why)
        print('wrote %s' % os.path.relpath(a.plant, LEAN))


if __name__ == '__main__':
    main()
