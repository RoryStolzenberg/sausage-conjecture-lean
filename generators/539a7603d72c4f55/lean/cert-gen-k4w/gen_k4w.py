#!/usr/bin/env python3
"""STATUS: LIVE -- lane k4wt, 2026-10-12.

Generator of the k = 4 master-weight certificates: lean/SausageLean/Small/K4WeightGrid.lean (the master
grid) and lean/SausageLean/Small/K4Weight{5,6,7}.lean (per d: cell plans, shipped weight pairs, and the
kernel check `weightChk 48 40 d musMaster plans Wp Wm = true`), for the checker of
lean/SausageLean/Small/K4WeightCheck.lean.

The objects. w_d(t) = wK4 d t = (K_d G_d(t) - 2) (2/pi) sqrt(1 - t^2) on (0, 1) (liftPsi_eq_gK4), with
the closed-form antiderivative wPrim d (integral_wK4_eq). Master grid: 128 uniform t-cells on
[0, T_END], T_END = 1/sqrt(1 + tan^2(gamma0/2)), plus a node at mu = 4, nodes rounded to dyadic
mu = t/sqrt(1 - t^2) at 2^-30, 130 cells, the last [tau(mu = 4), 1] -- the grid of
lean/research/leank4/k4_gen.py `master_grid` (reproduced here and compared, `--ruler`).

Per cell the plan is one piece of kind 0 (w <= 0) or 1 (w >= 0), except
  * the cell holding the sign change t0 = sqrt(1 - sqrt(K_d/2)): kinds 0, 2, 1 with the kind-2 piece
    [t0 - 2^-36, t0 + 2^-36] (dyadic ends) and M a certified bound on |w| there;
  * d = 5's last cell, where w_5 -> 0 at t = 1 (K_5 G_5(1) = 2 exactly): kinds 1, 2 with the kind-2
    piece [1 - 2^-TAILK, 1].
Each piece's sign-check subdivision is found by bisection against an EXACT integer mirror of the
checker's interval evaluators (`liftDI`, `wDI`: same operations, same rounding). The shipped pairs are
the mpmath (60 digits) values of the piece integrals widened by WMARG on each side, plus the kind-2
pieces' [0, M len] / [-M len, 0]; the kernel recomputes every integral (through `acosFastPt`) and
checks that its enclosure lies inside the shipped pair.

Usage: python3 -u lean/cert-gen-k4w/gen_k4w.py [--ruler] [--cell D A]   (writes the four files)
  --ruler     also compare the grid with k4_gen.master_grid and the weights with leanmprobe's scipy
              cell weights (mp_gen.cell_weights), printing max |difference| per d
  --cell D A  also write lean/research/k4wt/K4WeightCell.lean: cell A of dimension D alone, for a
              one-cell kernel timing (research, not shipped)
"""
import hashlib
import math
import os
import sys

import mpmath as mp

mp.mp.dps = 60
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "SausageLean", "Small")

P = 48                  # scale 2^P
SL = 40                 # acosFastPt slack exponent: arccos enclosures widened by 2^-SL
T = 1 << P
WMARG = mp.mpf("1e-11")  # outward widening of each shipped weight end, in M units
ROOTW = 36              # the sign-change piece is [t0 - 2^-ROOTW, t0 + 2^-ROOTW]
TAILK = 24              # d = 5: the last piece is [1 - 2^-TAILK, 1]
M_MASTER = 128
MU_RES = 1 << 30
MU_LAST = 4
GAM0 = mp.acos(mp.mpf(3) / 4)
T_END = 1 / mp.sqrt(1 + mp.tan(GAM0 / 2) ** 2)
KD = {5: mp.mpf(16) / 15, 6: 5 * mp.pi / 16, 7: mp.mpf(32) / 35}
WORD = {5: "five", 6: "six", 7: "seven"}


def code_hash():
    h = hashlib.sha256()
    h.update(open(os.path.abspath(__file__), "rb").read())
    return h.hexdigest()[:16]


# ------------------------------------------------------------------ exact mirror of Cert/Dyadic.lean
def fdiv(n, d):
    return n // d


def cdiv(n, d):
    return (n + d - 1) // d


class DI:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __repr__(self):
        return f"DI({self.lo}, {self.hi})"


def ofInt(n):
    return DI(n * T, n * T)


def ofRat(num, den):
    return DI(fdiv(num * T, den), cdiv(num * T, den))


def add(I, J):
    return DI(I.lo + J.lo, I.hi + J.hi)


def sub(I, J):
    return DI(I.lo - J.hi, I.hi - J.lo)


def mul(I, J):
    c = (I.lo * J.lo, I.lo * J.hi, I.hi * J.lo, I.hi * J.hi)
    return DI(fdiv(min(c), T), cdiv(max(c), T))


def divPos(I, J):
    assert J.lo > 0
    a, b = I.lo * T, I.hi * T
    return DI(min(fdiv(a, J.hi), fdiv(a, J.lo), fdiv(b, J.hi), fdiv(b, J.lo)),
              max(cdiv(a, J.hi), cdiv(a, J.lo), cdiv(b, J.hi), cdiv(b, J.lo)))


def powI(I, n):
    r = ofInt(1)
    for _ in range(n):
        r = mul(r, I)
    return r


def sqrtNN(I):
    lo = math.isqrt(max(I.lo, 0) * T)
    hi = math.isqrt(max(I.hi, 0) * T) + 1
    return DI(lo, hi)


def hull(I, J):
    return DI(min(I.lo, J.lo), max(I.hi, J.hi))


PI = DI(fdiv(314159265358979323846 * T, 10 ** 20), cdiv(314159265358979323847 * T, 10 ** 20))


def halfRt2():
    return sqrtNN(ofRat(1, 2))


def sqI(X):
    return mul(X, X)


def rootR(X):
    return sqrtNN(sub(ofInt(1), sqI(X)))


def rootQ(X):
    return sqrtNN(sub(add(sqI(X), sqI(X)), ofInt(1)))


def twoPiInv():
    return divPos(ofInt(2), PI)


def hornerI(X, cs):
    acc = ofInt(0)
    for c in cs:
        acc = add(mul(acc, X), ofInt(c))
    return acc


def gLowDI(X):
    D = powI(sub(ofInt(1), sqI(X)), 2)
    if D.lo < 1:
        return None
    return divPos(ofInt(1), D)


def gHighDI(d, X):
    S = sqI(X)
    Q = rootQ(X)
    if d == 5:
        N = hornerI(S, [-4, 52, -42, 9])
        T5 = mul(ofInt(2), powI(X, 5))
        D = mul(T5, add(T5, mul(sub(ofInt(3), S), powI(Q, 3))))
    elif d == 6:
        N = sub(mul(ofInt(5), S), ofInt(2))
        D = powI(X, 6)
    elif d == 7:
        N = hornerI(S, [-284, 1112, -1412, 824, -230, 25])
        T7 = mul(ofInt(2), powI(X, 7))
        D = mul(T7, add(T7, mul(hornerI(S, [-12, 32, -23, 5]), Q)))
    else:
        return None
    if D.lo < 1:
        return None
    return divPos(N, D)


def gK4DI(d, X):
    S = halfRt2()
    if X.hi <= S.lo:
        return gLowDI(X)
    if S.hi <= X.lo:
        return gHighDI(d, X)
    a = gLowDI(DI(X.lo, S.hi))
    b = gHighDI(d, DI(S.lo, X.hi))
    if a is None or b is None:
        return None
    return hull(a, b)


def Kdi(d):
    if d == 5:
        return ofRat(16, 15)
    if d == 6:
        return mul(PI, ofRat(5, 16))
    return ofRat(32, 35)


def liftDI(d, X):
    g = gK4DI(d, X)
    if g is None:
        return None
    return sub(mul(Kdi(d), g), ofInt(2))


def wDI(d, X):
    l = liftDI(d, X)
    if l is None:
        return None
    return mul(l, mul(twoPiInv(), rootR(X)))


def tauDI(mu):
    M = DI(mu, mu)
    S = sqrtNN(add(ofInt(1), mul(M, M)))
    assert S.lo >= 1 and mu >= 0
    return divPos(M, S)


def sign_ok(d, kind, M, X):
    if kind == 0:
        l = liftDI(d, X)
        return l is not None and l.hi <= 0
    if kind == 1:
        l = liftDI(d, X)
        return l is not None and 0 <= l.lo
    w = wDI(d, X)
    return w is not None and -M <= w.lo and w.hi <= M


def subdivide(d, kind, M, lo, hi, depth=0):
    """interior points s_1 < ... < s_k with every [lo, s_1], ..., [s_k, hi] passing sign_ok."""
    if sign_ok(d, kind, M, DI(lo, hi)):
        return []
    if depth > 60 or hi - lo < 2:
        raise RuntimeError(f"sign check cannot pass: d={d} kind={kind} [{lo}, {hi}]")
    mid = (lo + hi) // 2
    return subdivide(d, kind, M, lo, mid, depth + 1) + [mid] + subdivide(d, kind, M, mid, hi, depth + 1)


# ------------------------------------------------------------------ the closed forms (mpmath)
S2 = 1 / mp.sqrt(2)


def G(d, t):
    if t <= S2:
        return 1 / (1 - t * t) ** 2
    q = mp.sqrt(2 * t * t - 1)
    if d == 5:
        return (9 - 42 * t ** 2 + 52 * t ** 4 - 4 * t ** 6) / (2 * t ** 5 * (2 * t ** 5 + (3 - t * t) * q ** 3))
    if d == 6:
        return (5 * t * t - 2) / t ** 6
    return ((25 - 230 * t ** 2 + 824 * t ** 4 - 1412 * t ** 6 + 1112 * t ** 8 - 284 * t ** 10) /
            (2 * t ** 7 * (2 * t ** 7 + (5 - 23 * t ** 2 + 32 * t ** 4 - 12 * t ** 6) * q)))


def H(d, t):
    r = mp.sqrt(1 - t * t)
    if t <= S2:
        return t / r
    q = mp.sqrt(2 * t * t - 1)
    if d == 6:
        return mp.mpf(8) / 5 - r ** 3 * (7 * t * t - 2) / (5 * t ** 5)
    th = mp.asin(q / t)
    if d == 5:
        return r / (t + q) + q * r * (13 * t * t - 6) / (16 * t ** 4) + mp.mpf(15) / 16 * th
    return r / (t + q) + q * r * (203 * t ** 4 - 186 * t ** 2 + 40) / (96 * t ** 6) + mp.mpf(35) / 32 * th


def wPrim(d, t):
    t = mp.mpf(t)
    return 2 / mp.pi * (KD[d] * H(d, t) - (t * mp.sqrt(1 - t * t) + mp.asin(t)))


def wK4(d, t):
    t = mp.mpf(t)
    return (KD[d] * G(d, t) - 2) * 2 / mp.pi * mp.sqrt(1 - t * t)


def root(d):
    return mp.sqrt(1 - mp.sqrt(KD[d] / 2))


# ------------------------------------------------------------------ the grid
def master_mus():
    tn = [T_END * j / M_MASTER for j in range(M_MASTER + 1)]
    mus = [int(mp.nint(t / mp.sqrt(1 - t * t) * MU_RES)) for t in tn]
    mus.append(MU_LAST * MU_RES)
    mus = sorted(set(mus))
    assert len(mus) == M_MASTER + 2 and mus[0] == 0
    return mus


def tau_of(mu30):
    m = mp.mpf(mu30) / MU_RES
    return m / mp.sqrt(1 + m * m)


def build(d, mus30):
    """per-cell plans and shipped pairs for dimension d."""
    n = len(mus30)
    mus = [m << (P - 30) for m in mus30]
    taus = [tau_of(m) for m in mus30] + [mp.mpf(1)]
    encl = [tauDI(m) for m in mus] + [ofInt(1)]
    S = halfRt2()
    for X in encl:
        assert X.hi <= S.lo or S.hi <= X.lo, "a grid node's enclosure contains sqrt(2)/2"
    t0 = root(d)
    cells = []
    for a in range(n):
        ta, tb = taus[a], taus[a + 1]
        Xa, Xb = encl[a], encl[a + 1]
        if tb < t0:
            pieces = [(0, 0)]; cuts = []
        elif ta > t0 and not (d == 5 and a == n - 1):
            pieces = [(1, 0)]; cuts = []
        elif ta > t0:          # d = 5, last cell
            c = T - (T >> TAILK)
            wb = wDI(d, DI(c, T))
            M = max(-wb.lo, wb.hi) + 1
            pieces = [(1, 0), (2, M)]; cuts = [c]
        else:                  # the sign-change cell
            c1 = int(mp.floor((t0 - mp.mpf(2) ** -ROOTW) * T))
            c2 = int(mp.ceil((t0 + mp.mpf(2) ** -ROOTW) * T))
            assert Xa.hi < c1 < c2 < Xb.lo
            wb = wDI(d, DI(c1, c2))
            M = max(-wb.lo, wb.hi) + 1
            pieces = [(0, 0), (2, M), (1, 0)]; cuts = [c1, c2]
        # sign-check subdivisions
        ends = [Xa] + [DI(c, c) for c in cuts] + [Xb]
        plan = []
        for j, (kind, M) in enumerate(pieces):
            subs = subdivide(d, kind, M, ends[j].lo, ends[j + 1].hi)
            plan.append((kind, M, subs))
        # shipped pairs: piece integrals (mpmath) +- WMARG, kind-2 pieces as [0, M len]
        pts = [ta] + [mp.mpf(c) / T for c in cuts] + [tb]
        sp = mp.mpf(0); sm = mp.mpf(0); extra = mp.mpf(0)
        for j, (kind, M, _) in enumerate(plan):
            I = wPrim(d, pts[j + 1]) - wPrim(d, pts[j])
            if kind == 0:
                sm += I
            elif kind == 1:
                sp += I
            else:
                extra += mp.mpf(M) / T * (pts[j + 1] - pts[j])
        wp = (int(mp.floor((sp - WMARG) * T)), int(mp.ceil((sp + extra + WMARG) * T)))
        wm = (int(mp.floor((sm - extra - WMARG) * T)), int(mp.ceil((sm + WMARG) * T)))
        kinds = [k for (k, _, _) in plan]
        if all(k == 0 for k in kinds):      # no piece adds to the max part: the kernel's sum is exactly 0
            wp = (0, 0)
        if all(k == 1 for k in kinds):      # no piece adds to the min part
            wm = (0, 0)
        cells.append(dict(plan=plan, cuts=cuts, wp=wp, wm=wm, sp=sp, sm=sm, ta=ta, tb=tb))
    return mus, cells


def flat_plans(cells):
    out = []
    for c in cells:
        out.append(len(c["plan"]))
        for kind, M, subs in c["plan"]:
            out += [kind, M, len(subs)] + subs
        out += c["cuts"]
    return out


def header(title, body, hsh):
    return (f"/-!\n# {title}\n\nSTATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-k4w/gen_k4w.py`, "
            f"do not edit) — lane k4wt, 2026-10-12. Generator content hash `{hsh}` (sha256 of `gen_k4w.py`, "
            f"16-hex prefix; it imports no project module).\n\n{body}\n-/\n")


def write_grid(mus, hsh):
    body = ("The master `t`-grid of the k = 4 point value: 130 nodes `μ_a` (scale `2^48`, dyadic at `2^-30`), "
            "`τ_a = μ_a/√(1 + μ_a²)`; cells `[τ_a, τ_{a+1}]` and the last `[τ_129, 1]`. Nodes 0–128 are the "
            "uniform `t`-grid on `[0, 1/√(1 + tan²(γ₀/2))]` rounded in `μ`, node 129 is `μ = 4`.")
    s = "import SausageLean.Small.IntLit\n\n" + header("The k = 4 master grid", body, hsh)
    s += "\nnamespace Sausage.Small.K4\n\n-- The master grid nodes `μ_a` at scale `2^48`.\n"
    s += 'int_list_def musMaster := "' + " ".join(str(m) for m in mus) + '"\n\nend Sausage.Small.K4\n'
    open(os.path.join(OUT, "K4WeightGrid.lean"), "w").write(s)


def write_d(d, cells, hsh, stats):
    w = WORD[d]
    body = (f"The master cell weights of `w_{d} = wK4 {d}`: for each of the 130 cells `[τ_a, τ_(a+1)]`, the pair "
            f"`Wp{d}[a]` encloses `∫ max(w_{d}, 0)` and `Wm{d}[a]` encloses `∫ min(w_{d}, 0)` (`weightChk`, sound by "
            f"`weightChk_sound`). Sign change at `t₀ = {mp.nstr(root(d), 17)}`; scale `2^{P}`, `acosFastPt` slack "
            f"`2^-{SL}`, shipped ends widened by `{mp.nstr(WMARG, 3)}`. Plans: {stats['pieces']} pieces, "
            f"{stats['subs']} sign-check sub-points.\n\nTESTED INEQUALITY, IN WORDS: a cell passes when the "
            f"kernel's enclosure of each of its two integrals lies INSIDE the shipped pair (shipped lower end at "
            f"most the computed lower end, computed upper end at most the shipped upper end).")
    s = ("import SausageLean.Small.K4WeightCheck\nimport SausageLean.Small.K4WeightGrid\n\n" +
         header(f"The k = 4 master cell weights at d = {d}", body, hsh))
    s += "\nnamespace Sausage.Small.K4\n\n"
    s += f'int_list_def plans{w} := "' + " ".join(str(x) for x in flat_plans(cells)) + '"\n\n'
    s += f'int_pair_list_def Wp{w} := "' + " ".join(f"{c['wp'][0]} {c['wp'][1]}" for c in cells) + '"\n\n'
    s += f'int_pair_list_def Wm{w} := "' + " ".join(f"{c['wm'][0]} {c['wm'][1]}" for c in cells) + '"\n\n'
    s += ("-- `decide +kernel` on the whole grid runs past the default heartbeat budget; the option is scoped\n"
          "-- to the declaration.\n")
    s += (f"set_option maxHeartbeats 0 in\ntheorem weights_{w}_ok : weightChk {P} {SL} {d} musMaster plans{w} Wp{w} "
          f"Wm{w} = true := by\n  decide +kernel\n\nend Sausage.Small.K4\n")
    open(os.path.join(OUT, f"K4Weight{d}.lean"), "w").write(s)


def main():
    hsh = code_hash()
    mus30 = master_mus()
    mus = [m << (P - 30) for m in mus30]
    write_grid(mus, hsh)
    print(f"gen_k4w {hsh}: grid of {len(mus)} nodes; P={P} SL={SL} WMARG={mp.nstr(WMARG, 3)} ROOTW={ROOTW} TAILK={TAILK}")
    allcells = {}
    for d in (5, 6, 7):
        _, cells = build(d, mus30)
        allcells[d] = cells
        npieces = sum(len(c["plan"]) for c in cells)
        nsubs = sum(len(s) for c in cells for (_, _, s) in c["plan"])
        tot = sum(c["sp"] + c["sm"] for c in cells)
        maxsubs = max(sum(len(s) for (_, _, s) in c["plan"]) for c in cells)
        write_d(d, cells, hsh, dict(pieces=npieces, subs=nsubs))
        print(f"d={d}: t0={mp.nstr(root(d), 12)} pieces={npieces} subs={nsubs} (max per cell {maxsubs}) "
              f"sum W (closed form, all cells) = {mp.nstr(tot, 5)}")
    if "--cell" in sys.argv:
        i = sys.argv.index("--cell")
        d, a = int(sys.argv[i + 1]), int(sys.argv[i + 2])
        write_cell(d, a, mus, allcells[d][a], hsh)
    if "--ruler" in sys.argv:
        ruler(mus30, allcells)


def write_cell(d, a, mus, c, hsh):
    w = WORD[d]
    Ta = f"(tauDI {P} {mus[a]}).1"
    Tb = f"(tauDI {P} {mus[a + 1]}).1" if a + 1 < len(mus) else f"(ofInt {P} 1)"
    plan = flat_plans([c])
    body = f"One cell (d = {d}, cell {a}) of the master-weight certificate, alone, for a kernel timing."
    s = ("import SausageLean.Small.K4WeightCheck\nimport SausageLean.Small.IntLit\n\n" + header("One master cell", body, hsh) +
         "\nnamespace Sausage.Small.K4\n\nopen Sausage.Cert Sausage.Cert.DI\n\n")
    s += f'int_list_def planCell := "' + " ".join(str(x) for x in plan) + '"\n\n'
    s += (f"set_option maxHeartbeats 0 in\ntheorem cell_ok : (match Kd {P} {d}, decodeCells 1 planCell with\n"
          f"    | some K, some [pl] => cellChk {P} {SL} {d} K {Ta} {Tb} pl ({c['wp'][0]}, {c['wp'][1]}) "
          f"({c['wm'][0]}, {c['wm'][1]})\n    | _, _ => false) = true := by\n  decide +kernel\n\nend Sausage.Small.K4\n")
    open(os.path.join(HERE, "..", "research", "k4wt", "K4WeightCell.lean"), "w").write(s)
    print(f"wrote K4WeightCell.lean (d={d}, cell {a}, {sum(len(s) for (_, _, s) in c['plan'])} sub-points)")


def ruler(mus30, allcells):
    sys.path.insert(0, os.path.join(HERE, "..", "research", "leank4"))
    sys.path.insert(0, os.path.join(HERE, "..", "research", "leanmprobe"))
    import k4_gen
    import mp_gen
    import mp_float
    kmus, _, kt = k4_gen.master_grid()
    print("ruler: grid equals k4_gen.master_grid:", kmus == mus30)
    for d in (5, 6, 7):
        K = mp_float.kappa_ratio(d)
        roots = mp_gen.sign_changes(d, 4, K)
        bounds = kt + [1.0]
        dp = dm = 0.0
        for a, c in enumerate(allcells[d]):
            wp, wm = mp_gen.cell_weights(d, 4, K, bounds[a], bounds[a + 1], roots)
            dp = max(dp, abs(wp - float(c["sp"])))
            dm = max(dm, abs(wm - float(c["sm"])))
        print(f"ruler d={d}: scipy roots {roots} vs closed form t0 {mp.nstr(root(d), 15)}; "
              f"max |W+ scipy - closed| = {dp:.3e}, max |W- scipy - closed| = {dm:.3e}")


if __name__ == "__main__":
    main()
