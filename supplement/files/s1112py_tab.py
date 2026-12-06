#!/usr/bin/env python3
r"""s1112py_tab.py -- lane s1112py: the hypothesis of lem:layer-box (a) for the S.12 step table, independently.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

STATEMENT (paper ssec:four-point S.12 (a); lem:layer-box (a) with Phi = N, k = 4, d = 5): with
gamma_min = arccos(3/4 + 2^-22) and c the published 22-step function (steps [l_n, h_n) at scale 2^-48, values v_n),
    c(angle(x_i, x_i')) <= R^N_{ii'}(X)
for every 4-tuple X of S^4 with linearly independent triples and all six angles >= gamma_min, and every pair.

METHOD (the paper's own lemmas; my own partitions and arithmetic):
  * per step n, the pair cosine g lies in [cos h_n, cos l_n]; lem:tau-floor on my own pieces of that range gives a
    floor f_n <= tau_m, tau_m' (or none where D <= 0 on a piece);
  * R^N_{ii'}(X) depends on X through g, tau_m, tau_m', theta = angle(n_m, n_m') (lem:wall-parts, eq:layer-rate);
    over a box of (tau, tau', cos theta) it is bounded below by lem:parts-mono (c) and the display after it, on a
    partition of [0, pi/2] with x_-, pi/4, pi/2 - x_- never interior, J^N bounded in the best of three
    representations ((b, a, v2), (v0, v1, v2), (b, v0, v2));
  * the shipped split tree of [f_n, inf)^2 x [-1, 1] (C<n>D.lean) is re-walked by my own implementation of its
    prefix code (a split's halves cover their parent for any cut, so the leaves cover the root), the walked leaves
    must equal the shipped list, and my bound must be >= v_n on every leaf.  (A cover of my own choosing was tried
    first and did not converge within its budget with the split rule tried; the partition is input data, as the
    paper says of every subdivision, and every check on it is mine.)
v2 = vol(B_rho cap H cap H') by lem:parts-mono (b) (divergence theorem) with a sphere-lens area that is valid in
every case after clamping its arccos arguments, and the exact forms at theta = 0, pi; bounds of v2 at a point are
taken by nudging the point in the direction of the monotonicity of lem:parts-mono (c) when a ball is undecided.
"""
import argparse
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1112py_core as C  # noqa: E402
from s1112py_core import arb, PI  # noqa: E402

SRC = [os.path.join(HERE, f) for f in ("s1112py_tab.py", "s1112py_core.py")]
D = 5
PIN = "33ead0dd9"
GRAMCAP = arb(3) / 4 + arb(2) ** -22
NX = 48                 # x-cells per segment (4 segments)
TF_PIECES = 256         # tau-floor pieces per step
EPS = arb(2) ** -40
HELD = ("d=5; prec=%d; %d x-cells per segment of [0,pi/2] (4 segments); tau-floor on %d pieces of each step's cosine "
        "range; the SHIPPED parameter cover (C<n>D.lean tree and leaves) re-walked and re-bounded; v2 nudge 2^-40*4^k"
        % (C.PREC, NX, TF_PIECES))


def shash():
    return C.src_hash(SRC)


def sq(x):
    return x * x


def clamp1(z):
    return z.max(arb(-1)).min(arb(1))


def acos_c(z):
    """arccos of z clamped to [-1, 1], as the hull of arccos at the clamped EXACT ends of z (arccos is decreasing);
    a ball clamped by max/min can still poke past +-1 after rounding, and arccos of it is nan."""
    if z.is_finite() is False:
        return arb.nan()
    lo, hi = z.lower(), z.upper()
    lo = arb(-1) if lo < -1 else (arb(1) if lo > 1 else lo)
    hi = arb(-1) if hi < -1 else (arb(1) if hi > 1 else hi)
    return lo.acos().union(hi.acos())


# ------------------------------------------------------------------ volumes

def a_cap(rho, t):
    tc = t.max(-rho).min(rho)
    h = rho - tc
    return PI / 3 * (h * h) * (2 * rho + tc)


def b_ball(rho):
    return 4 * PI / 3 * (rho * rho * rho)


def lens_area(cr1, sr1, cr2, sr2, cd, sd):
    """Area of the intersection of two caps of the unit sphere (radii r1, r2 in (0, pi), centres at angle d in
    (0, pi)); one Gauss-Bonnet formula with clamped arccos arguments, continuous across every case."""
    a1 = acos_c((cr2 - cd * cr1) / (sd * sr1))
    a2 = acos_c((cr1 - cd * cr2) / (sd * sr2))
    P = acos_c((cd - cr1 * cr2) / (sr1 * sr2))
    return 2 * PI - 2 * P - 2 * cr1 * a1 - 2 * cr2 * a2


def seg(r, h):
    """Area of {u in disc of radius r : u.e >= h}."""
    hc = h.max(-r).min(r)
    return sq(r) * acos_c(hc / r) - hc * (sq(r) - sq(hc)).nonnegative_part().sqrt()


def v2_exact(rho, t, tp, ct):
    """vol(B_rho cap {<w,n> >= t} cap {<w,n'> >= t'}), cos angle(n, n') = ct (exact +-1 for parallel normals);
    raises Ambiguous where a ball cannot be placed in one regime (the caller nudges)."""
    lt = C.lt
    if ct == 1:
        return a_cap(rho, t.max(tp))
    if ct == -1:
        # {t <= <w,n> <= -t'}
        if lt(-tp, t):
            return arb(0)
        return a_cap(rho, t) - a_cap(rho, -tp)
    if not (ct > -1 and ct < 1):
        raise C.Ambiguous("theta end")
    if not rho > 0:
        if rho == 0:
            return arb(0)
        raise C.Ambiguous("rho")
    for u in (t, tp):
        if not (u < rho or u >= rho) or not (u > -rho or u <= -rho):
            raise C.Ambiguous("t ~ rho")
    if t >= rho or tp >= rho:
        return arb(0)
    if t <= -rho:
        return a_cap(rho, tp)
    if tp <= -rho:
        return a_cap(rho, t)
    st = (1 - sq(ct)).sqrt()
    c1, c2 = t / rho, tp / rho
    s1, s2 = (1 - sq(c1)).sqrt(), (1 - sq(c2)).sqrt()
    A0 = sq(rho) * lens_area(c1, s1, c2, s2, ct, st)
    r1 = (sq(rho) - sq(t)).sqrt()
    r2 = (sq(rho) - sq(tp)).sqrt()
    A = seg(r1, (tp - t * ct) / st)
    Ap = seg(r2, (t - tp * ct) / st)
    return (rho * A0 - t * A - tp * Ap) / 3


def v2_bound(rho, t, tp, ct, upper):
    """A lower (upper=False) or upper bound of v2 at the point; nudges rho (v2 non-decreasing), t, t' (non-increasing)
    and cos theta (non-decreasing) in the safe direction when a ball is undecided."""
    s = 1 if upper else -1
    for k in range(40):
        if k == 0:
            r, a, b, c = rho, t, tp, ct
        else:
            e = EPS * (4 ** k)
            r = (rho + s * e).max(arb(0))
            a, b = t - s * e, tp - s * e
            c = ct + s * e
            if c >= 1:
                c = arb(1)
            elif c <= -1:
                c = arb(-1)
        try:
            v = v2_exact(r, a, b, c)
            return v.upper() if upper else v.lower()
        except C.Ambiguous:
            continue
    raise C.Ambiguous("v2 nudge exhausted")


# ------------------------------------------------------------------ the rate bound R^N over a box

class Rate4:
    def __init__(self, nx=NX):
        K = C.K_const(D)
        xm = C.x_minus(D)
        self.K = K
        bps = [arb(0), xm, PI / 4, PI / 2 - xm, PI / 2]
        self.cells = []
        for sgi in range(4):
            a0, a1 = bps[sgi], bps[sgi + 1]
            outer = sgi in (0, 3)
            for k in range(nx):
                xa = a0 + (a1 - a0) * k / nx if k else a0
                xb = a0 + (a1 - a0) * (k + 1) / nx if k + 1 < nx else a1
                w = lambda x: (x.cos().max(x.sin())) ** (-D)
                self.cells.append((xa, xb, outer, w(xb) - w(xa)))
        self.norm = 1 / (5 * (8 * PI ** 2 / 15))

    @staticmethod
    def rho(x, g):
        if g is None:
            return arb(0)
        return (1 - 2 * sq(x.cos()) / (1 + g)).nonnegative_part().sqrt()

    @staticmethod
    def J_bounds(outer, b_lo, b_hi, a_lo, a_hi, v2_lo, v2_hi, v0_lo, v0_hi):
        """(J^-, J^+) from volume brackets, best of three representations."""
        z = arb(0)
        v1_lo = (a_lo - 2 * v2_hi).max(b_lo - v0_hi - v2_hi).max(z)
        v1_hi = (a_hi - 2 * v2_lo).min(b_hi - v0_lo - v2_lo)
        if outer:   # -4/3 V0 + 2/3 V1 - 1/3 V2
            lo = [-arb(4) / 3 * b_hi + 2 * a_lo - 3 * v2_hi,
                  -arb(4) / 3 * v0_hi + arb(2) / 3 * v1_lo - v2_hi / 3,
                  arb(2) / 3 * b_lo - 2 * v0_hi - v2_hi]
            hi = [-arb(4) / 3 * b_lo + 2 * a_hi - 3 * v2_lo,
                  -arb(4) / 3 * v0_lo + arb(2) / 3 * v1_hi - v2_lo / 3,
                  arb(2) / 3 * b_hi - 2 * v0_lo - v2_lo]
        else:       # -4/3 V0 + 1/3 V1
            lo = [-arb(4) / 3 * b_hi + arb(5) / 3 * a_lo - 2 * v2_hi,
                  -arb(4) / 3 * v0_hi + v1_lo / 3,
                  b_lo / 3 - arb(5) / 3 * v0_hi - v2_hi / 3]
            hi = [-arb(4) / 3 * b_lo + arb(5) / 3 * a_hi - 2 * v2_lo,
                  -arb(4) / 3 * v0_lo + v1_hi / 3,
                  b_hi / 3 - arb(5) / 3 * v0_lo - v2_lo / 3]
        Jm = lo[0].lower()
        for x in lo[1:]:
            Jm = Jm.max(x.lower())
        Jp = hi[0].upper()
        for x in hi[1:]:
            Jp = Jp.min(x.upper())
        return Jm, Jp

    def brackets(self, rm, rp, tm, tp, um, up, clo, chi):
        """Volume brackets on a cell (lem:parts-mono (c)); t in [tm, tp], t' in [um, up], cos theta in [clo, chi]
        (theta_+ <-> clo, theta_- <-> chi)."""
        b_lo, b_hi = b_ball(rm).lower(), b_ball(rp).upper()
        a_lo = (a_cap(rm, tp) + a_cap(rm, up)).lower()
        a_hi = (a_cap(rp, tm) + a_cap(rp, um)).upper()
        v2_lo = v2_bound(rm, tp, up, clo, False)
        v2_hi = v2_bound(rp, tm, um, chi, True)
        # v0 = b - a(t) - a(t') + v2 ; lower at (rm, tm, um, thp), upper at (rp, tp, up, thm)
        v0_lo = (b_ball(rm) - a_cap(rm, tm) - a_cap(rm, um)).lower() + v2_bound(rm, tm, um, clo, False)
        v0_hi = (b_ball(rp) - a_cap(rp, tp) - a_cap(rp, up)).upper() + v2_bound(rp, tp, up, chi, True)
        return b_lo, b_hi, a_lo, a_hi, v2_lo, v2_hi, v0_lo.max(arb(0)), v0_hi

    def lower(self, g1, g2, k_lo, k_hi, l_lo, l_hi, c_lo, c_hi):
        """Lower bound of R^N over g in [g1, g2], tau in [k_lo, k_hi], tau' in [l_lo, l_hi] (None = infinite end),
        cos theta in [c_lo, c_hi]."""
        K = self.K
        # x = pi/2: rho = 1, t = t' = 0
        br = self.brackets(arb(1), arb(1), arb(0), arb(0), arb(0), arb(0), c_lo, c_hi)
        Jpi2, _ = self.J_bounds(True, *br)
        tot = (2 - K) * Jpi2
        for (xa, xb, outer, delta) in self.cells:
            rm = self.rho(xa, g1)
            rp = self.rho(xb, g2)
            ca, cb = xa.cos(), xb.cos()

            def tr(lo, hi):
                tm = arb(-1) if lo is None else (lo * ca).min(lo * cb).lower()
                tp = arb(1) if hi is None else (hi * ca).max(hi * cb).upper()
                return tm.max(arb(-1)), tp.min(arb(1))
            tm, tp = tr(k_lo, k_hi)
            um, up = tr(l_lo, l_hi)
            br = self.brackets(rm, rp, tm, tp, um, up, c_lo, c_hi)
            Jm, Jp = self.J_bounds(outer, *br)
            if delta > 0:
                tot += K * delta * Jm
            elif delta < 0:
                tot += K * delta * Jp
            else:
                tot += K * (delta * Jm).min(delta * Jp)
        return (tot * self.norm).lower()


# ------------------------------------------------------------------ the tau-floor

def tau_floor(g1, g2, pieces=TF_PIECES):
    """lem:tau-floor over g in [g1, g2] (cosines of the pair), C = 3/4 + 2^-22: the least bound over my pieces, or
    None if some piece has D <= 0."""
    Cc = GRAMCAP
    best = None
    for k in range(pieces):
        a = g1 + (g2 - g1) * k / pieces
        b = g1 + (g2 - g1) * (k + 1) / pieces
        a, b = a.lower(), b.upper()
        if not a > -1:
            return None          # the lemma needs g_1 > -1
        nu = 1 - 2 * Cc / (1 + a)
        if nu >= 0:
            f = nu.lower()
        elif nu < 0:
            X1, X2 = Cc, 1 + a - Cc
            def Dv(x, y, g):
                return 1 - g * g - x * x - y * y + 2 * g * x * y
            Dmin = None
            for (x, y) in ((X1, X1), (X1, X2), (X2, X1)):
                for g in (a, b):
                    v = Dv(x, y, g)
                    Dmin = v if Dmin is None else Dmin.min(v)
            if not Dmin > 0:
                return None
            Delta = 1 if (a <= 0 and b >= 0) else (1 - sq(a)).max(1 - sq(b))
            f = (nu * (Delta / Dmin).sqrt()).lower()
        else:
            raise C.Ambiguous("nu")
        best = f if best is None else best.min(f)
    return best


# ------------------------------------------------------------------ one step

def git_show(repo, path):
    import subprocess
    p = subprocess.run(["git", "-C", repo, "show", "%s:%s" % (PIN, path)], capture_output=True)
    return p.stdout.decode() if p.returncode == 0 else None


TAB = "lean/cert-gen-p55/table/out/P55Tab"


def read_steps(repo):
    pat = re.compile(r"cellG 48 \((-?\d+)\) \((-?\d+)\)\) grid \((-?\d+)\)")
    patf = re.compile(r"tableCellOk 48 \((-?\d+)\) \((-?\d+)\) (\(some \((-?\d+)\)\)|none)")
    steps = []
    n = 0
    while True:
        txt = git_show(repo, "%s/C%d.lean" % (TAB, n))
        if txt is None:
            break
        found = set(pat.findall(txt))
        ff = patf.findall(txt)
        if len(found) != 1 or len(ff) != 1:
            raise SystemExit("step %d: %d headers / %d floors" % (n, len(found), len(ff)))
        lo, hi, v = (int(x) for x in found.pop())
        fl = None if ff[0][2] == "none" else int(ff[0][3])
        if (int(ff[0][0]), int(ff[0][1])) != (lo, hi):
            raise SystemExit("step %d: floor line for another cell" % n)
        steps.append((lo, hi, v, fl))
        n += 1
    for a, b in zip(steps, steps[1:]):
        if a[1] != b[0]:
            raise SystemExit("table not contiguous")
    return steps


def read_cover(repo, n):
    """The shipped split tree and leaf boxes of step n (C<n>D.lean)."""
    txt = git_show(repo, "%s/C%dD.lean" % (TAB, n))
    tree = [int(x) for x in re.search(r'int_list_def tree_c%d := "([^"]*)"' % n, txt).group(1).split()]
    opt = r"(none|\(some \((-?\d+)\)\))"
    pb = re.compile(r"def box_c%d_(\d+) : Box4 := ⟨%s, %s, %s, %s, \((-?\d+)\), \((-?\d+)\)⟩" % (n, opt, opt, opt, opt))
    boxes = {}
    for m in pb.finditer(txt):
        g = m.groups()
        vals = [None if g[1 + 2 * i] == "none" else int(g[2 + 2 * i]) for i in range(4)]
        boxes[int(g[0])] = tuple(vals) + (int(g[9]), int(g[10]))
    return tree, [boxes[k] for k in sorted(boxes)]


def walk_cover(tree, root):
    """coverMatch semantics, re-implemented: prefix code, 0 a leaf, 1 k v a split at v along k (left half first).
    Returns the leaf boxes in order (they cover the root: a split's halves cover their parent for any v)."""
    out = []
    pos = 0
    stack = [root]
    while stack:
        B = stack.pop(0) if False else stack.pop()
        tag = tree[pos]
        if tag == 0:
            pos += 1
            out.append(B)
        elif tag == 1:
            k, v = tree[pos + 1], tree[pos + 2]
            pos += 3
            kl, kh, ll, lh, cl, ch = B
            if k == 0:
                L, R = (kl, v, ll, lh, cl, ch), (v, kh, ll, lh, cl, ch)
            elif k == 1:
                L, R = (kl, kh, ll, v, cl, ch), (kl, kh, v, lh, cl, ch)
            else:
                L, R = (kl, kh, ll, lh, cl, v), (kl, kh, ll, lh, v, ch)
            stack.append(R)
            stack.append(L)
        else:
            raise SystemExit("bad cover code")
    if pos != len(tree):
        raise SystemExit("cover code not consumed")
    return out


def check_step_shipped(R4, repo, n, lo, hi, v, fl, vshift=0):
    """Step n on the shipped cover: my tau-floor must reach the shipped floor; the tree re-walked from the root
    [f, inf)^2 x [-1, 1] must reproduce the shipped leaves; my rate bound must be >= v + vshift on each."""
    g1 = C.dy(hi).cos().lower() if C.dy(hi) < PI else arb(-1)
    g2 = C.dy(lo).cos().upper()
    glo = g1 if g1 > -1 else None
    myf = tau_floor(g1, g2) if fl is not None else None
    if fl is not None and (myf is None or not myf >= C.dy(fl)):
        return dict(ok=False, why="tau floor: mine %s below the shipped %s" % (myf, fl))
    tree, shipped = read_cover(repo, n)
    T = 1 << 48
    root = (fl, None, fl, None, -T, T)
    walked = walk_cover(tree, root)
    if walked != shipped:
        return dict(ok=False, why="walked leaves differ from the shipped list")
    worst = None
    bad = 0
    vv = C.dy(v) + vshift
    for b in walked:
        kl, kh, ll, lh, cl, ch = b
        for a_, b_ in ((kl, kh), (ll, lh)):
            if a_ is not None and b_ is not None and a_ > b_:
                return dict(ok=False, why="inverted box")
        if cl > ch:
            return dict(ok=False, why="inverted box")
        cv = lambda x: None if x is None else C.dy(x)
        r = R4.lower(glo, g2, cv(kl), cv(kh), cv(ll), cv(lh), C.dy(cl), C.dy(ch))
        if not r >= vv:
            bad += 1
        worst = r if worst is None else worst.min(r)
    return dict(ok=bad == 0, boxes=len(walked), bad=bad, worst=worst, f=myf)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    steps = read_steps(a.repo)
    R4 = Rate4()
    h = shash()
    gmin = GRAMCAP.acos()
    dom = dict(start_le_gamma_min=bool(C.dy(steps[0][0]) <= gmin), end_ge_pi=bool(C.dy(steps[-1][1]) >= PI))
    with open(a.out + ".tmp", "w") as f:
        f.write(json.dumps(dict(header=True, program="s1112py_tab.py", source_hash=h, pin=PIN, held=HELD,
                                nsteps=len(steps), domain=dom)) + "\n")
        # orientation gate: step 0 at v + 1/8 (above every rate bound on its first leaves) must be refused
        g = check_step_shipped(R4, a.repo, 0, *steps[0], vshift=arb(1) / 8)
        gate = (g.get("ok") is False) and (g.get("bad", 0) > 0)
        f.write(json.dumps(dict(gate=True, tested="R_lower >= v on every leaf; PASS iff no leaf fails",
                                planted="v + 1/8 at step 0", failing_leaves=g.get("bad"), refused=gate)) + "\n")
        if not gate:
            f.write(json.dumps(dict(terminal=True, status="ABORT gate")) + "\n")
            os.replace(a.out + ".tmp", a.out)
            raise SystemExit("gate failed")
        for n, (lo, hi, v, fl) in enumerate(steps):
            res = check_step_shipped(R4, a.repo, n, lo, hi, v, fl)
            rec = dict(step=n, lo=lo, hi=hi, v=v, floor=fl, ok=res["ok"], boxes=res.get("boxes"), bad=res.get("bad"),
                       my_floor=None if res.get("f") is None else res["f"].str(10, radius=False),
                       worst_minus_v=None if res.get("worst") is None else (res["worst"] - C.dy(v)).str(8, radius=False),
                       why=res.get("why"))
            f.write(json.dumps(rec) + "\n")
            f.flush()
            print(rec, flush=True)
        f.write(json.dumps(dict(terminal=True, status="DONE")) + "\n")
    os.replace(a.out + ".tmp", a.out)


if __name__ == "__main__":
    main()
