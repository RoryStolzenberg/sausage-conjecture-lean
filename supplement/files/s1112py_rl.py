#!/usr/bin/env python3
r"""s1112py_rl.py -- lane s1112py: S.12 region boxes (lem:region3 with lem:layer-box (b)), independently.

STATUS: LIVE -- lane s1112py (Opus 5.5), 2026-12-06.

For a region box (lo, hi) of the (5,5) tree and its four shipped triple corners F_m (triple m = the points other
than m; its pairs are TRIPAIR[m] in the box's pair order), the check is
   sum_m [ Xi_lower(F_m) - sum_q (hi_{p(m,q)} - gamma^{F_m}_q) max(0, -R_lower(m,q)) ]
       - (1/2) sum_p lambda_upper(gamma^lo_p) - 2^-48  >=  0,
with (all certified here, none taken from the generator):
  * Xi_lower(F_m): a lower bound of Xi(T) = 2/3 M_2 + 1/3 M_3 - P_3 + 3/2 Phat - 3/4 Chat at the corner (d = 5), by
    the S^3 reduction of s1112py_core with three points:  Xi = sum_i int s [ (2/3) Phi_psi a_{i,>=1}
    + ( (1/6) pp_hi - (7/12) pp_lo + (1/3) pm + (3/4)(2-K) ) a_{i,>=2} ] dth  (kernels of s1112py_wk.py);
  * R_lower(m,q): a lower bound of the rate R^Xi_{ii'}(X) over every 3-tuple X with linearly independent
    triples and angles in [gamma^{F_m}, gamma^hi], by lem:parts-mono (c) and the display after it, on a
    partition of [0, pi/2] (breakpoints x_-, pi/4, pi/2 - x_- never interior), with tau_m enclosed by ball
    arithmetic on sub-boxes of the three cosine ranges (the minimum over sub-boxes is taken);
  * lambda_upper(gamma): lambda(gamma) = int phi_Phat d ell_5(., gamma) = 2 int Phi_Phat s * 2 pi (1 - cot th
    tan(gamma/2))_+ dth, Phi_Phat = (2-K) + pp_hi >= 0, bracketed from above on the 4096-cell grid
    (lambda is non-increasing, so lambda(gamma_p) <= lambda(gamma^lo_p) for every code in the box).
Corner checks: F_m distinct, det Gram > 0, <f_i, f_j> >= cos gamma^lo for its three pairs.
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import s1112py_core as C  # noqa: E402
import s1112py_weights as WGT  # noqa: E402
import s1112py_wk as WK  # noqa: E402
from s1112py_core import arb, PI, dy, Ambiguous  # noqa: E402

SRC = [os.path.join(HERE, f) for f in ("s1112py_rl.py", "s1112py_core.py", "s1112py_weights.py", "s1112py_wk.py")]
D = 5
PIN = "33ead0dd9"
FLOOR = arb(2) ** -48
TRIPAIR = [[3, 4, 5], [1, 2, 5], [0, 2, 4], [0, 1, 3]]
LOCAL = [(0, 1), (0, 2), (1, 2)]
XI_LEVELS = (256, 1024, 4096)
EFFORT = [(256, 32, 1), (1024, 64, 2), (4096, 128, 4)]   # (Xi grid cells, rate x-cells per segment, sub-box split)
HELD = ("d=5; prec=%d; effort levels (Xi cells, rate x-cells per segment of 4, cosine sub-box split) %s, the first "
        "that passes is reported; lambda on the 4096 grid; floor 2^-48" % (C.PREC, EFFORT))


def shash():
    return C.src_hash(SRC)


# ------------------------------------------------------------------ three-point frames

class Frame3:
    """Point i of a 3-code: the other two centres on f_i^perp (cap intersection areas on S^2)."""

    def __init__(self, G, i):
        o = [k for k in range(3) if k != i]
        sg = {k: C.sqrt_nn(1 - G[i][k] ** 2) for k in o}
        self.tanhalf = [C.sqrt_nn((1 - G[i][k]) / (1 + G[i][k])) for k in o]
        c = (G[o[0]][o[1]] - G[i][o[0]] * G[i][o[1]]) / (sg[o[0]] * sg[o[1]])
        self.cdel = [[None, c], [c, None]]
        s = C.sqrt_nn(1 - c * c)
        self.sdel = [[None, s], [s, None]]

    def layers(self, cot_t):
        tau = [cot_t * th for th in self.tanhalf]
        live = []
        for k in range(2):
            if tau[k] < 1:
                live.append(k)
            elif not tau[k] >= 1:
                raise Ambiguous("tau ~ 1")
        sin_r = [C.sqrt_nn(1 - t ** 2) if k in live else None for k, t in enumerate(tau)]
        cap = sum((C.TWO_PI * (1 - tau[k]) for k in live), arb(0))
        lens = C.region_area((0, 1), tau, sin_r, self.cdel, self.sdel, None) if len(live) == 2 else arb(0)
        return (cap - lens, lens, arb(0))


def gram3(X):
    rows = [X[3 * i:3 * i + 3] for i in range(3)]
    dots = [[sum(rows[i][t] * rows[j][t] for t in range(3)) for j in range(3)] for i in range(3)]
    nrm = [arb(dots[i][i]).sqrt() for i in range(3)]
    return [[arb(1) if i == j else arb(dots[i][j]) / (nrm[i] * nrm[j]) for j in range(3)] for i in range(3)]


# ------------------------------------------------------------------ weights

class Weights:
    def __init__(self, psi_path, wk_path):
        self.wmeta, wpsi = WGT.load(psi_path)
        self.kmeta, wk = WK.load(wk_path)
        NMAX = self.wmeta["NMAX"]
        self.NMAX = NMAX
        self.nodes = C.grid_nodes(NMAX)
        K = C.K_const(D)
        Wpsi, Npsi = wpsi[D]
        fhi, Whi = wk[D]["pp_hi"]
        flo, Wlo = wk[D]["pp_lo"]
        fpm, Wpm = wk[D]["pm"]
        th = [C.THETA_S] + [n for n in self.nodes[1:-1]] + [PI / 2]
        th = [C.THETA_S + (PI / 2 - C.THETA_S) * k / NMAX for k in range(NMAX)] + [PI / 2]
        Smass = [WGT.s_mass(th[k], th[k + 1]) for k in range(NMAX)]
        S0 = WGT.s_mass(arb(0), C.THETA_S)
        two_k = 2 - K
        third = arb(1) / 3
        # Xi kernels: layer 1 (2/3) psi ; layer 2 (1/6) pp_hi - (7/12) pp_lo + (1/3) pm + (3/4)(2-K)
        A1 = ([2 * third * w for w in Wpsi], [2 * third * n for n in Npsi])
        A1f = (2 * third * (fhi + flo - fpm), 2 * third * fpm)
        A2 = ([Whi[k] / 6 - 7 * Wlo[k] / 12 + Wpm[k] / 3 + 3 * two_k * Smass[k] / 4 for k in range(NMAX)],
              [7 * Wlo[k] / 12 for k in range(NMAX)])
        A2f = (fhi / 6 - 7 * flo / 12 + fpm / 3 + 3 * two_k * S0 / 4, 7 * flo / 12)
        self.xi = {}
        for N in XI_LEVELS:
            s = NMAX // N
            ks = []
            for (W, Nn), (wf, nf) in ((A1, A1f), (A2, A2f)):
                ks.append(([wf] + [sum(W[k * s:(k + 1) * s], arb(0)) for k in range(N)],
                           [nf] + [sum(Nn[k * s:(k + 1) * s], arb(0)) for k in range(N)]))
            self.xi[N] = (s, ks)
        # lambda: kernel Phat = (2-K) + pp_hi >= 0 on the full grid (and the first cell)
        self.lam_W = [two_k * S0 + fhi] + [two_k * Smass[k] + Whi[k] for k in range(NMAX)]
        self.th = [arb(0)] + th


def lam_upper(Wt, g_lo):
    """Upper bound of lambda(gamma) at gamma = g_lo (arb): 2 points, a(th) = 2 pi (1 - cot th tan(g/2))_+."""
    th2 = (g_lo / 2).tan()
    tot = arb(0)
    for k in range(len(Wt.lam_W)):
        t1 = Wt.th[k + 1]
        cot = arb(0) if k + 1 == len(Wt.th) - 1 else t1.cot()
        a = C.TWO_PI * (1 - cot * th2)
        a = a.max(arb(0))
        tot += a.upper() * Wt.lam_W[k]
    return 2 * tot.upper()


def xi_lower(Wt, frames, cache, N):
    s, ks = Wt.xi[N]
    idx = [k * s for k in range(N + 1)]
    lo_t = arb(0)
    hi_t = arb(0)
    for i in range(3):
        for m in idx:
            if m not in cache[i]:
                cache[i][m] = C.layer_bracket_at(frames[i], Wt.nodes[m])
        for j in range(2):
            alo = [arb(0)] + [cache[i][m][0][j] for m in idx]
            ahi = [arb(0)] + [cache[i][m][1][j] for m in idx]
            l, h = C.bracket(ks[j][0], ks[j][1], alo, ahi)
            lo_t += l
            hi_t += h
    return lo_t.lower(), hi_t.upper()


# ------------------------------------------------------------------ rates (lem:parts-mono (c), k = 3)

def a_cap(rho, t):
    """a(rho, t) = vol(B_rho cap {<w,n> >= t}), t clamped to [-rho, rho] (continuous)."""
    tc = t.max(-rho).min(rho)
    h = rho - tc
    return PI / 3 * (h * h) * (2 * rho + tc)       # h*h, not h**2: arb's power is nan on a ball centred at 0


def b_ball(rho):
    return 4 * PI / 3 * (rho * rho * rho)


def rho_of(x, g):
    """(1 - 2 cos^2 x / (1 + g))_+^{1/2}; g = None means the limit g -> -1 (rho = 0)."""
    if g is None:
        return arb(0)
    v = 1 - 2 * x.cos() ** 2 / (1 + g)
    return v.nonnegative_part().sqrt()


class RateGrid:
    def __init__(self, NXC):
        K = C.K_const(D)
        xm = C.x_minus(D)
        self.K = K
        bps = [arb(0), xm, PI / 4, PI / 2 - xm, PI / 2]
        coef = [arb(1) / 2, arb(1), arb(1), arb(5) / 4]   # J^Xi = -(2/3) b + coef * a on each segment
        self.cells = []
        for sgi in range(4):
            a0, a1 = bps[sgi], bps[sgi + 1]
            for k in range(NXC):
                xa = a0 + (a1 - a0) * k / NXC
                xb = a0 + (a1 - a0) * (k + 1) / NXC
                if sgi == 0 and k == 0:
                    xa = arb(0)
                w = lambda x: (x.cos().max(x.sin())) ** (-D) if True else None
                # w_2(x) = min(sec, csc)^d = (max(cos, sin))^{-d}
                delta = w(xb) - w(xa)
                self.cells.append((xa, xb, coef[sgi], delta))
        self.norm = 1 / (5 * (8 * PI ** 2 / 15))       # 1 / (d kappa_d), kappa_5 = 8 pi^2 / 15

    def lower(self, g_lo, g_hi, tau_lo, tau_hi):
        """Lower bound of R^Xi over g in [g_lo, g_hi] (g_lo may be None = -1 limit), tau in [tau_lo, tau_hi]
        (None = unbounded)."""
        K = self.K
        Jpi2 = -arb(2) / 3 * b_ball(arb(1)) + arb(1) / 2 * a_cap(arb(1), arb(0))
        tot = (2 - K) * Jpi2
        for (xa, xb, cf, delta) in self.cells:
            rm = rho_of(xa, g_lo)
            rp = rho_of(xb, g_hi)
            ca, cb = xa.cos(), xb.cos()
            tp = arb(1) if tau_hi is None else (tau_hi * ca).max(tau_hi * cb)
            tm = arb(-1) if tau_lo is None else (tau_lo * ca).min(tau_lo * cb)
            Jm = -arb(2) / 3 * b_ball(rp) + cf * a_cap(rm, tp)
            Jp = -arb(2) / 3 * b_ball(rm) + cf * a_cap(rp, tm)
            if delta > 0:
                tot += K * delta * Jm
            elif delta < 0:
                tot += K * delta * Jp
            else:
                tot += K * (delta * Jm).min(delta * Jp)
        return (tot * self.norm).lower()


def ball_of(lo, hi):
    return lo.union(hi)


def tau_range(g, gim, gjm):
    """Enclosure of tau_m = (1 - (gim + gjm)/(1+g)) / c_m over the balls; None ends when c_m^2 may vanish."""
    c2 = (1 - g * g - gim * gim - gjm * gjm + 2 * g * gim * gjm) / (1 - g * g)
    nu = 1 - (gim + gjm) / (1 + g)
    if not c2 > 0:
        lo = None if not nu >= 0 else nu      # c_m <= 1 so tau >= nu when nu >= 0
        return lo, None
    tau = nu / c2.sqrt()
    return tau.lower(), tau.upper()


def rate_lower(RG, gr, gF, n):
    """Lower bound of R^Xi for a pair of a triple whose cosines lie in [gr[p], gF[p]] (p = the pair, then the two
    pairs through the third point): the minimum over n^3 sub-boxes."""
    best = None
    if True:
        worst = None
        for i0 in range(n):
            for i1 in range(n):
                for i2 in range(n):
                    def piece(p, i):
                        lo, hi = gr[p], gF[p]
                        return lo + (hi - lo) * i / n, lo + (hi - lo) * (i + 1) / n
                    g = piece(0, i0)
                    a = piece(1, i1)
                    b = piece(2, i2)
                    tl, th = tau_range(ball_of(*g), ball_of(*a), ball_of(*b))
                    glo = g[0] if g[0] > -1 else None
                    v = RG.lower(glo, g[1], tl, th)
                    worst = v if worst is None or v < worst else worst
        best = worst if best is None or worst > best else best
    return best


# ------------------------------------------------------------------ one region box

def region_box(Wt, RGS, L, floor=FLOOR):
    lo, hi = L["lo"], L["hi"]
    rec = L["rec"]
    tris = []
    for m in range(4):
        t = rec["tri"][m]
        G = gram3(t["X"])
        pairs = TRIPAIR[m]
        gF = []
        for q, (i, j) in enumerate(LOCAL):
            g = G[i][j]
            if not g < 1:
                return dict(ok=False, why="triple %d not distinct" % m)
            if not g >= dy(lo[pairs[q]]).cos():
                return dict(ok=False, why="triple %d corner refused at pair %d" % (m, q))
            gF.append(g)
        det = 1 - G[0][1] ** 2 - G[0][2] ** 2 - G[1][2] ** 2 + 2 * G[0][1] * G[0][2] * G[1][2]
        if not det > 0:
            return dict(ok=False, why="triple %d not independent" % m)
        tris.append((G, gF, [Frame3(G, i) for i in range(3)], [dict() for _ in range(3)]))
    lam = sum((lam_upper(Wt, dy(lo[p])) for p in range(6)), arb(0))
    res = None
    for (N, nxc, nsub) in EFFORT:
        RG = RGS[nxc]
        total = arb(0)
        detail = []
        for m, (G, gF, frames, cache) in enumerate(tris):
            pairs = TRIPAIR[m]
            xl, xu = xi_lower(Wt, frames, cache, N)
            charge = arb(0)
            rates = []
            for q, (i, j) in enumerate(LOCAL):
                k = 3 - i - j
                pq = [q, LOCAL.index(tuple(sorted((i, k)))), LOCAL.index(tuple(sorted((j, k))))]
                gr = [dy(hi[pairs[p]]).cos().lower() for p in pq]
                gU = [gF[p].upper() for p in pq]
                R = rate_lower(RG, gr, gU, nsub)
                rates.append(R)
                angF = gF[q].upper().acos()       # a lower end of gamma^F (cos decreasing)
                span = dy(hi[pairs[q]]) - angF
                if not R >= 0:
                    charge += span * (-R)
            total += xl - charge.upper()
            detail.append(dict(m=m, xi_lower=xl.str(12, radius=False), xi_upper=xu.str(12, radius=False),
                               rates=[r.str(10, radius=False) for r in rates],
                               charge=charge.upper().str(10, radius=False)))
        mg = total - lam / 2 - floor
        res = dict(ok=bool(mg.lower() > 0), margin=mg.lower(), lam=lam.upper(), effort=[N, nxc, nsub], detail=detail)
        if res["ok"]:
            break
    return res


def fmt(x, n=12):
    return x.str(n, radius=False) if isinstance(x, arb) else x


def run_shard(a):
    with open(a.leaves) as f:
        R = json.load(f)["R"]
    Wt = Weights(a.psi, a.wk)
    RG = {nxc: RateGrid(nxc) for (_, nxc, _) in EFFORT}
    sub = R[a.start:a.stop]
    h = shash()
    r0 = region_box(Wt, RG, sub[0])
    # orientation gate: the true value of the left side minus the floor is below r0's margin + 1 (every term is
    # bounded: |Xi| < 4, charges and lambdas below 4), so a floor raised by 64 must be refused.
    rf = region_box(Wt, RG, sub[0], floor=FLOOR + 64)
    gate = (r0.get("ok") is True) and (rf.get("ok") is False) and (rf["margin"] < 0)
    with open(a.out + ".tmp", "w") as f:
        f.write(json.dumps(dict(header=True, program="s1112py_rl.py", source_hash=h, pin=PIN,
                                psi_hash=Wt.wmeta["source_hash"], wk_hash=Wt.kmeta["source_hash"], start=a.start,
                                stop=a.stop, held=HELD,
                                orientation_gate=dict(tested="margin = sum Xi_lower - rate charges - lambda/2 - floor, "
                                                             "PASS iff its lower end > 0",
                                                      true_floor_margin=fmt(r0.get("margin")),
                                                      false_floor="2^-48 + 64", false_floor_margin=fmt(rf.get("margin")),
                                                      refused=gate))) + "\n")
        if not gate:
            f.write(json.dumps(dict(terminal=True, status="ABORT orientation gate not detected")) + "\n")
            os.replace(a.out + ".tmp", a.out)
            raise SystemExit("orientation gate failed")
        nfail = 0
        for j, L in enumerate(sub):
            try:
                r = region_box(Wt, RG, L)
            except Ambiguous as e:
                r = dict(ok=False, why="ambiguous %s" % e)
            out = dict(i=a.start + j, unit=L["unit"], id=L["id"], ok=r.get("ok"))
            if "margin" in r:
                out.update(margin=fmt(r["margin"]), lam=fmt(r["lam"]), effort=r["effort"], detail=r["detail"])
            else:
                out["why"] = r.get("why")
            nfail += 0 if r.get("ok") else 1
            f.write(json.dumps(out) + "\n")
            f.flush()
        f.write(json.dumps(dict(terminal=True, status="DONE", n=len(sub), fail=nfail)) + "\n")
    os.replace(a.out + ".tmp", a.out)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--leaves", required=True)
    ap.add_argument("--psi", required=True)
    ap.add_argument("--wk", required=True)
    ap.add_argument("--start", type=int, required=True)
    ap.add_argument("--stop", type=int, required=True)
    ap.add_argument("--out", required=True)
    run_shard(ap.parse_args())
