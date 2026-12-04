#!/usr/bin/env python3
"""wrest_pair_eval.py -- lane wrest, helper `pair`: HOSTILE SECOND READ of band C,
the sub-60 deg m = 2 pointed corner  G(gamma) >= 0  on gamma in [41.4096 deg, 60 deg].

NOT AN ENGINE.  Registry: chain/registry.d/w-cell-rest-capped-column-and-m1-reads--wrest.md
item 3, and chain/registry.d/pointed-pair-corner--wrest-pair.md.

OBJECT (small2_SMALL2.md sec 5; bridge1_BRIDGE.md sec 5 Step 1):
    two unit claimant directions eta1, eta2 at angle gamma, u uniform on S^{d-1},
    A = max(<u,eta1>, <u,eta2>), rho = h(A) = 1/max(A, sqrt(1-A^2)) on A > 0,
    rho = 1 on the polar cone {A <= 0}, K = 2/T(d), B = 2 - K,
    G(gamma) = K E[rho^d] - 2 + B theta,   theta = sigma{A <= 0}
             = K E[h^d ; A > 0] - 2 (1 - theta)                (K + B = 2).

PART A -- a deterministic FLOAT quadrature in a DIFFERENT parametrisation from
small2's 1-D conditioning identity: project u onto the plane of the pair,
u_plane = r (cos phi, sin phi), phi uniform on [0, 2pi), independent of r, whose
law is p(r) dr = (d-2) r (1-r^2)^{(d-4)/2} dr;  with s = sqrt(1 - r^2) this is
(d-2) s^{d-3} ds on [0, 1].  A = r cos psi with psi the circular distance from
phi to the nearer of {0, gamma}.  On the inner arc (length gamma) psi covers
[0, gamma/2] twice; on the outer arc (length 2pi - gamma) psi covers
[0, pi - gamma/2] twice; A > 0 iff psi < pi/2.  Hence
    E[h^d ; A > 0] = (1/pi) [ int_0^{gamma/2} g(psi) dpsi + int_0^{pi/2} g(psi) dpsi ],
    g(psi) = int_0^1 (d-2) s^{d-3} h( sqrt(1-s^2) cos psi )^d ds,
    theta = (1/2pi) * 2 (pi - gamma/2 - pi/2) = (pi - gamma)/(2 pi).
scipy adaptive Gauss-Kronrod, breakpoints at the kink a = 1/sqrt2 (s_k) and psi = pi/4.

PART B -- Monte Carlo of the DEFINING pre-collapse object (no collapse, polar
term carried with its coefficient B): per sample X = K rho^d - 2 + B 1[A <= 0];
(u1, u2) drawn by their exact law (g1, g2 normal, R^2 = g1^2 + g2^2 + chi2_{d-2});
a full-vector S^{d-1} draw at two configurations checks that law.

PART C -- the committed engine small2_pair_corner.py, IMPORTED READ-ONLY (no
edit, no copy): its own G_enclose on (i) the shards' own sub-60 panel layout
(the panels are NOT printed in the shards -- the engine's table prints only
gamma near a multiple of 10 or >= 170, never a 41.4096 + k*step start), (ii) the
point gamma.  Each run twice: in the engine's own mp context (53 bits, exactly
as the shards ran) and inside mpmath.mp.workdps(40) (the precision repair, see
PART D).

PART D -- precision audit of the engine's Phi_coord: it evaluates mp.betainc in
the mp context (never raised above 53 bits; only iv.dps = 30 is set) and widens
by 1e-25 relative; the audit counts containment failures against a 60-digit
reference.

RULERS: small2's committed G(60 deg) enclosures; vcover1_exhibit.txt S3's m = 2
M_route(E,1) column at d = 6 (another lane's Monte Carlo of the same object,
which reaches 41.41 deg).  PLANT: kernel h -> 0.99 h.  ORIENTATION GATE: a
deliberately false certified lower bound must be flagged.  FLOAT grade for A, B.
"""
import os, sys, math, hashlib, time, re
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from scipy.integrate import quad
import multiprocessing as mpc

HERE = os.path.dirname(os.path.abspath(__file__))
LOCAL = ["wrest_pair_eval.py", "small2_pair_corner.py"]
OUT = os.path.join(HERE, "wrest_pair_eval.txt")

# ---------------- held / varied parameters (printed in every section) ----------
D_EVAL = [5, 6, 7, 12, 17, 29]
G_EVAL = [41.4096, 43.0, 45.0, 50.0, 55.0, 59.9]
D_ALL = list(range(5, 30))
N_MC = 20_000_000            # samples per (d, gamma), exact two-coordinate law
N_MC_FULL = 2_000_000        # full-vector law check
MC_CHUNK = 1_000_000
QTOL = 1e-13                 # quadrature tolerance (abs and rel)
QTOL_COARSE = 1e-9           # second tolerance, for the detection floor
PLANT_SCALE = 0.99           # kernel h -> 0.99 h
SCAN_STEP = 0.5              # deg, the float scan of [41.4096, 60] at every d
NWORK = 8
GAMMA_W1 = math.degrees(math.acos(0.75))   # arccos(3/4), the W1 floor
HELD = (f"HELD: shard panel layout (glo 41.4096 deg; panel 2.0 deg / N = 4000 at d != 6; 1.0 deg / N = 8000 at d = 6); "
        f"norms 2 (t = 1), hole 0, m = 2; kernel min(sec, csc) uncapped (= sqrt2-capped: h <= sqrt2); "
        f"N_MC = {N_MC}; QTOL = {QTOL}; plant scale {PLANT_SCALE}")


def content_hash():
    h = hashlib.sha256()
    for f in LOCAL:
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


# ---------------- PART A: the 2-D quadrature (independent of the engine) -----------
def T_of(d):
    lk = lambda n: (n / 2) * math.log(math.pi) - math.lgamma(n / 2 + 1)
    return 2 * math.exp(lk(d - 1) - lk(d))


def Hk(a, scale=1.0):
    return scale / max(a, math.sqrt(max(0.0, 1 - a * a)))


def g_psi(psi, d, tol, scale=1.0, kernel_one=False):
    c = math.cos(psi)
    if kernel_one:
        f = lambda s: (d - 2) * s ** (d - 3)
    else:
        f = lambda s: (d - 2) * s ** (d - 3) * Hk(math.sqrt(1 - s * s) * c, scale) ** d
    pts = None
    if c > 1 / math.sqrt(2):
        pts = [math.sqrt(1 - 1 / (2 * c * c))]
    return quad(f, 0, 1, points=pts, epsabs=tol, epsrel=tol, limit=400)[0]


def G_quad(gam, d, tol=QTOL, scale=1.0, kernel_one=False):
    """Returns (G, E[h^d ; A>0], theta) by the plane-of-the-pair quadrature."""
    K = 2 / T_of(d)

    def outer(a, b):
        pts = [math.pi / 4] if a < math.pi / 4 < b else None
        return quad(lambda p: g_psi(p, d, tol, scale, kernel_one), a, b, points=pts,
                    epsabs=tol, epsrel=tol, limit=400)[0]
    E = (outer(0, gam / 2) + outer(0, math.pi / 2)) / math.pi
    # theta from the same phi-partition: the outer arc's psi in (pi/2, pi - gamma/2], counted twice
    theta = 2 * max(0.0, (math.pi - gam / 2) - math.pi / 2) / (2 * math.pi)
    return K * E - 2 * (1 - theta), E, theta


# ---------------- PART B: Monte Carlo of the defining object --------------------
def mc_G(gam, d, n, seed, full=False):
    rng = np.random.default_rng(seed)
    K = 2 / T_of(d); B = 2 - K
    c, s = math.cos(gam), math.sin(gam)
    S1 = 0.0; S2 = 0.0; npol = 0; done = 0
    while done < n:
        m = min(MC_CHUNK if not full else 200_000, n - done)
        if full:
            U = rng.standard_normal((m, d)); U /= np.linalg.norm(U, axis=1)[:, None]
            u1, u2 = U[:, 0], U[:, 1]
        else:
            g1 = rng.standard_normal(m); g2 = rng.standard_normal(m)
            R = np.sqrt(g1 * g1 + g2 * g2 + rng.chisquare(d - 2, m))
            u1, u2 = g1 / R, g2 / R
        a1 = u1; a2 = u1 * c + u2 * s
        A = np.maximum(a1, a2)
        pol = A <= 0
        Ap = np.where(pol, 0.5, A)                 # placeholder on the polar cone, overwritten below
        rho = 1.0 / np.maximum(Ap, np.sqrt(1 - Ap * Ap))
        rho = np.where(pol, 1.0, rho)              # rho-hat = 1 on the polar cone
        X = K * rho ** d - 2 + B * pol
        S1 += X.sum(); S2 += (X * X).sum(); npol += int(pol.sum()); done += m
    mean = S1 / n; var = S2 / n - mean * mean
    return mean, math.sqrt(var / n), npol / n


# ---------------- PART C/D: the committed engine, imported read-only -----------
def _engine():
    sys.path.insert(0, HERE)
    import small2_pair_corner as E
    return E


def shard_panels(d, upto=60.0):
    """The engine's own gamma-panel sequence (same float arithmetic as its main())."""
    step, N = (1.0, 8000) if d == 6 else (2.0, 4000)
    end = 4.0 if d == 6 else 5.0
    out = []; g = 41.4096
    while g < 180.0 - end - 1e-9 and g < upto:
        g2 = min(g + step, 180.0 - end)
        out.append((g, g2)); g = g2
    return out, N


def engine_task(args):
    kind, d, g_lo, g_hi, N, prec = args
    E = _engine()
    import mpmath as mp
    from mpmath import iv

    def run():
        gam = iv.mpf([mp.radians(mp.mpf(g_lo)), mp.radians(mp.mpf(g_hi))])
        G, _, _, _ = E.G_enclose(gam, d, N)
        return (float(mp.mpf(G.a)), float(mp.mpf(G.b)), mp.nstr(mp.mpf(G.a), 20), mp.nstr(mp.mpf(G.b), 20))
    t = time.time()
    if prec == 53:
        r = run()
    else:
        with mp.workdps(prec):
            r = run()
    return (kind, d, g_lo, g_hi, N, prec, r, time.time() - t)


def phi_audit():
    E = _engine()
    import mpmath as mp
    from mpmath import iv
    rng = np.random.default_rng(7)
    res = {}
    for prec in (53, 40):
        fails = 0; tot = 0; mx = mp.mpf(0)
        for n in (4, 5, 6, 11, 16, 28):
            for x in rng.random(200):
                x = float(x)
                v = iv.mpf([x, x])
                if prec == 53:
                    enc = E.Phi_coord(v, n)
                else:
                    with mp.workdps(prec):
                        enc = E.Phi_coord(v, n)
                with mp.workdps(60):
                    p = mp.mpf(n - 3) / 2
                    I = mp.betainc(mp.mpf(1) / 2, p + 1, 0, mp.mpf(x) ** 2) / 2
                    tru = mp.mpf(1) / 2 + I / mp.beta(mp.mpf(1) / 2, mp.mpf(n - 1) / 2)
                    lo_, hi_ = mp.mpf(enc.a), mp.mpf(enc.b)
                    ex = max(lo_ - tru, tru - hi_, mp.mpf(0))
                tot += 1; fails += (ex > 0); mx = max(mx, ex)
        res[prec] = (fails, tot, float(mx))
    return res


# ---------------- comparisons, with the orientation gate --------------------------
def sound(cert_lo, g_true, tol):
    """The tested inequality: the certified LOWER bound must be <= the true value (within tol).
    Returns True when it HOLDS."""
    return cert_lo <= g_true + tol


def main():
    t00 = time.time()
    L = []
    w = L.append
    H = content_hash()
    w(f"wrest_pair_eval.txt -- generator chain/wrest_pair_eval.py  CONTENT-HASH {H}  "
      f"(sha256[:16] over wrest_pair_eval.py + small2_pair_corner.py, its only project-local import, read-only)")
    w("GRADE: PARTS A, B FLOAT; PART C is the committed engine's interval enclosure re-run read-only; PART D an audit.")
    w(HELD)
    w(f"VARIED: d in {D_EVAL} (A, B, C), d in {D_ALL[0]}..{D_ALL[-1]} (scan, re-enclosure); gamma in {G_EVAL} deg + 60 deg ruler.")
    w("TESTED INEQUALITIES, IN WORDS:")
    w("  (S) soundness: the engine's certified LOWER bound of G over the panel containing gamma is LESS THAN OR EQUAL TO")
    w("      the independent value G(gamma) (plus the quadrature floor); a violation means the certificate overstates G.")
    w("  (P) containment: the engine's POINT enclosure at gamma CONTAINS the independent G(gamma).")
    w("  (V) the band C verdict: G(gamma) is GREATER THAN ZERO.")
    w("")

    # ---- the band's left end
    w("=" * 100)
    w("0. COVERAGE OF THE LEFT END")
    w("=" * 100)
    import mpmath as mp
    w(f"  arccos(3/4) = {GAMMA_W1:.10f} deg; the shards' first panel starts at 41.4096 deg; "
      f"41.4096 <= arccos(3/4): {41.4096 <= GAMMA_W1} (by {GAMMA_W1 - 41.4096:.3e} deg); "
      f"in the engine's 53-bit radians: {float(mp.radians(mp.mpf(41.4096))):.15f} <= {math.acos(0.75):.15f}: "
      f"{float(mp.radians(mp.mpf(41.4096))) <= math.acos(0.75)}")
    for d in (5, 6):
        ps, N = shard_panels(d)
        gaps = [(a2, b1) for (a1, a2), (b1, b2) in zip(ps, ps[1:]) if a2 != b1]
        w(f"  d = {d}: {len(ps)} panels below 60 deg ({ps[0][0]} .. {ps[-1][1]}), N = {N}; adjacent endpoints identical floats: {not gaps}")
    w("")

    # ---- launch the engine tasks in the background pool first (the slow part)
    tasks = []
    for d in D_ALL:
        ps, N = shard_panels(d)
        for (a, b) in ps:
            tasks.append(("panel", d, a, b, N, 40))
            if d in D_EVAL:
                tasks.append(("panel", d, a, b, N, 53))
    for d in D_EVAL:
        _, N = shard_panels(d)
        for gd in G_EVAL + [60.0]:
            tasks.append(("point", d, gd, gd, N, 53))
    ctx = mpc.get_context("fork")
    pool = ctx.Pool(NWORK)
    async_res = pool.map_async(engine_task, tasks, chunksize=1)
    print(f"[log] {len(tasks)} engine tasks launched on {NWORK} workers", flush=True)

    # ---- PART A: quadrature
    w("=" * 100)
    w("A. G(gamma) BY THE PLANE-OF-THE-PAIR QUADRATURE (FLOAT, independent of the engine)")
    w("=" * 100)
    w("  " + HELD)
    Q = {}
    floor = 0.0
    w("  self-checks (internal, NOT rulers): kernel := 1 must give sigma{A>0} = (pi+gamma)/(2pi); E[h^d]/T at gamma = pi must be 1.")
    for d in D_EVAL:
        for gd in G_EVAL + [60.0]:
            gam = math.radians(gd)
            G, E, th = G_quad(gam, d)
            Gc, _, _ = G_quad(gam, d, tol=QTOL_COARSE)
            floor = max(floor, abs(G - Gc))
            Q[(d, gd)] = (G, E, th)
        E1 = G_quad(math.radians(50.0), d, kernel_one=True)[1]
        Epi = G_quad(math.pi, d)[1]
        w(f"  d = {d:2d}: kernel-1 at 50 deg: {E1:.15f} vs {(math.pi + math.radians(50)) / (2 * math.pi):.15f} "
          f"(diff {E1 - (math.pi + math.radians(50)) / (2 * math.pi):+.1e});  E[h^d]/T at pi = {Epi / T_of(d):.15f}")
    QFLOOR = max(10 * floor, 1e-10)
    w(f"  QUADRATURE DETECTION FLOOR: max |G(tol {QTOL}) - G(tol {QTOL_COARSE})| = {floor:.2e}; used tolerance {QFLOOR:.1e}")
    w("")
    w("   d   gamma     G_quad          E[h^d;A>0]     theta")
    for d in D_EVAL:
        for gd in G_EVAL + [60.0]:
            G, E, th = Q[(d, gd)]
            w(f"  {d:2d}  {gd:7.4f}  {G:+.10f}  {E:.10f}  {th:.6f}")
    w("")

    # ---- the float scan at every d
    w("  FLOAT SCAN of [41.4096, 60] deg at every d in [5, 29], step 0.5 deg plus both ends (quadrature):")
    scan_min = {}
    for d in D_ALL:
        gs = [41.4096] + [41.5 + SCAN_STEP * k for k in range(int((60 - 41.5) / SCAN_STEP) + 1)]
        vals = [(G_quad(math.radians(g), d)[0], g) for g in gs]
        mn = min(vals)
        scan_min[d] = mn
        w(f"    d = {d:2d}: min G = {mn[0]:+.6f} at {mn[1]:.4f} deg; G(41.4096) = {vals[0][0]:+.6f}, G(60) = {vals[-1][0]:+.6f}; "
          f"monotone increasing on the grid: {all(b[0] >= a[0] for a, b in zip(vals, vals[1:]))}")
    w("")

    # ---- PART B: Monte Carlo
    w("=" * 100)
    w("B. MONTE CARLO OF THE DEFINING PRE-COLLAPSE OBJECT  K E[rho^d] - 2 + B theta  (rho = 1 on {A <= 0})")
    w("=" * 100)
    w("  " + HELD)
    w(f"  sample budget: {N_MC} per (d, gamma) x {len(D_EVAL) * len(G_EVAL)} configurations; seeds 1000 + 100 d + index")
    w("   d   gamma    G_MC         se         G_quad       z      theta_MC   theta_exact")
    MC = {}
    zmax = 0.0
    for d in D_EVAL:
        for i, gd in enumerate(G_EVAL):
            m, se, thm = mc_G(math.radians(gd), d, N_MC, 1000 + 100 * d + i)
            G = Q[(d, gd)][0]
            z = (m - G) / se
            zmax = max(zmax, abs(z))
            MC[(d, gd)] = (m, se)
            w(f"  {d:2d}  {gd:7.4f}  {m:+.6f}  {se:.6f}  {G:+.6f}  {z:+6.2f}  {thm:.6f}  {Q[(d, gd)][2]:.6f}")
    w(f"  max |z| over {len(MC)} configurations = {zmax:.2f}  (expected O(1); > 4 would be a disagreement)")
    w("  full-vector law check (U = gaussian/|gaussian| in R^d, every coordinate drawn):")
    for (d, gd, sd) in ((6, 50.0, 77), (29, 41.4096, 78)):
        m, se, thm = mc_G(math.radians(gd), d, N_MC_FULL, sd, full=True)
        G = G_quad(math.radians(gd), d)[0]
        w(f"    d = {d}, gamma = {gd}: G_MC(full) = {m:+.6f} +- {se:.6f}, G_quad = {G:+.6f}, z = {(m - G) / se:+.2f}")
    w("")

    # ---- rulers
    w("=" * 100)
    w("R. RULERS (rule 7): other lanes' values of the same object")
    w("=" * 100)
    w("  R-a  small2's committed G(60 deg) enclosure (R2 line of small2_pair_corner[_d<d>].txt, engine 496e3c8ea0424c9f) must CONTAIN G_quad(60):")
    for d in D_EVAL:
        fn = "small2_pair_corner.txt" if d == 6 else f"small2_pair_corner_d{d}.txt"
        txt = open(os.path.join(HERE, fn)).read()
        mm = re.search(r"R2 gamma= 60\.0: identity G in \[([0-9.eE+-]+), ([0-9.eE+-]+)\]", txt)
        lo, hi = float(mm.group(1)), float(mm.group(2))
        G = Q[(d, 60.0)][0]
        w(f"    d = {d:2d}: committed [{lo:.8f}, {hi:.8f}]  G_quad(60) = {G:.8f}  -> {'INSIDE' if lo <= G <= hi else 'OUTSIDE'}  "
          f"(distance to nearer end {min(G - lo, hi - G):+.2e})")
    w("  R-b  vcover1_exhibit.txt S3, m = 2 column M_route(E,1), d = 6 (Monte Carlo, 4e5 samples, its own generator 42303873624de342):")
    txt = open(os.path.join(HERE, "vcover1_exhibit.txt")).read()
    for mm in re.finditer(r"^\s*2\s+([0-9.]+)\s+[0-9.]+\s+[0-9.]+\s+([+-][0-9.]+)\+-([0-9.]+)", txt, re.M):
        gd, v, se = float(mm.group(1)), float(mm.group(2)), float(mm.group(3))
        if gd < GAMMA_W1 - 0.01 or gd > 60.0:
            continue
        G = G_quad(math.radians(gd), 6)[0]
        w(f"    gamma = {gd:6.2f}: vcover1 {v:+.4f} +- {se:.4f}   G_quad = {G:+.6f}   z = {(v - G) / se:+.2f}")
    w("")

    # ---- engine results
    res = async_res.get()
    pool.close(); pool.join()
    tot_cpu = sum(r[7] for r in res)
    print(f"[log] engine tasks done, total task CPU {tot_cpu:.0f}s", flush=True)
    P40 = {}; P53 = {}; PT = {}
    for (kind, d, a, b, N, prec, r, _) in res:
        if kind == "panel":
            (P40 if prec == 40 else P53)[(d, a, b)] = r
        else:
            PT[(d, a)] = r

    # orientation gate
    w("=" * 100)
    w("C. THE ENGINE'S ENCLOSURES vs THE INDEPENDENT VALUE (engine imported read-only)")
    w("=" * 100)
    w("  " + HELD)
    gate_bad = sound(0.30 + 0.05 + 10 * QFLOOR, 0.30, QFLOOR)       # a lower bound ABOVE the truth: must FAIL
    gate_good = sound(0.30 - 0.05, 0.30, QFLOOR)                       # a lower bound below the truth: must HOLD
    vgate = (-(abs(Q[(6, 50.0)][0]) + 0.01)) > 0                       # a negative value: verdict (V) must FAIL
    w(f"  ORIENTATION GATE: false lower bound 0.35+ above truth 0.30 -> (S) {'HOLDS' if gate_bad else 'VIOLATED'} (required VIOLATED); "
      f"true lower bound 0.25 -> (S) {'HOLDS' if gate_good else 'VIOLATED'} (required HOLDS); "
      f"planted negative G -> (V) {'PASS' if vgate else 'FAIL'} (required FAIL)")
    if gate_bad or not gate_good or vgate:
        w("  ABORT: orientation gate failed"); open(OUT, "w").write("\n".join(L) + "\n"); sys.exit(2)
    w("")
    w("   d   gamma    panel [lo, hi] deg       cert_lo(53-bit)   cert_lo(40-dps)   G_quad      slack(S)   (S)    point enclosure (53-bit)        (P)")
    nS = nP = 0; badS = badP = 0
    for d in D_EVAL:
        ps, N = shard_panels(d)
        for gd in G_EVAL + [60.0]:
            pan = [p for p in ps if p[0] <= gd <= p[1]][0]
            c53 = P53[(d, pan[0], pan[1])]; c40 = P40[(d, pan[0], pan[1])]
            G = Q[(d, gd)][0]
            okS = sound(c53[0], G, QFLOOR) and sound(c40[0], G, QFLOOR)
            pt = PT[(d, gd)]
            okP = pt[0] - QFLOOR <= G <= pt[1] + QFLOOR
            nS += 1; nP += 1; badS += (not okS); badP += (not okP)
            w(f"  {d:2d}  {gd:7.4f}  [{pan[0]:8.4f}, {pan[1]:8.4f}]  {c53[0]:+.8f}      {c40[0]:+.8f}      {G:+.8f}  {G - c40[0]:+.5f}   "
              f"{'ok' if okS else 'VIOL'}   [{pt[0]:+.8f}, {pt[1]:+.8f}]  {'in' if okP else 'OUT'}")
    w(f"  (S) violations: {badS} of {nS};  (P) outside: {badP} of {nP}")
    w("")

    # ---- PART D: precision audit
    w("=" * 100)
    w("D. PRECISION AUDIT OF THE ENGINE'S Phi_coord (mp.betainc in the mp context, widening 1e-25 relative)")
    w("=" * 100)
    aud = phi_audit()
    for prec in (53, 40):
        f, t, mx = aud[prec]
        lab = "engine as committed (mp at its default 53 bits)" if prec == 53 else "inside mp.workdps(40)"
        w(f"  {lab}: point enclosures NOT containing the 60-digit Phi: {f} of {t}; max excess {mx:.2e}")
    dmax = 0.0
    for k in P53:
        dmax = max(dmax, abs(P53[k][0] - P40[k][0]), abs(P53[k][1] - P40[k][1]))
    w(f"  what the repair MOVED: max |enclosure end (53-bit) - enclosure end (40-dps)| over {len(P53)} panels = {dmax:.2e}")
    w("")

    # ---- the 40-dps re-enclosure of every sub-60 panel at every d
    w("=" * 100)
    w("E. RE-ENCLOSURE OF EVERY SUB-60 SHARD PANEL AT EVERY d IN [5, 29], INSIDE mp.workdps(40) (engine read-only)")
    w("=" * 100)
    w("  " + HELD)
    w("  tested inequality, in words: the interval LOWER bound of G over the whole gamma-panel is GREATER THAN ZERO.")
    allok = True
    for d in D_ALL:
        ps, N = shard_panels(d)
        los = [P40[(d, a, b)][0] for (a, b) in ps]
        ok = all(x > 0 for x in los)
        allok &= ok
        worst = min(range(len(ps)), key=lambda i: los[i])
        w(f"  d = {d:2d}: {sum(x > 0 for x in los)} of {len(ps)} panels certified on [{ps[0][0]}, {ps[-1][1]}] deg (N = {N}); "
          f"worst lower bound {los[worst]:+.6f} on [{ps[worst][0]:.4f}, {ps[worst][1]:.4f}]; float-scan min {scan_min[d][0]:+.6f}")
    w(f"  RE-ENCLOSURE VERDICT: every sub-60 panel certified at every d: {allok}")
    w("")

    # ---- PLANT
    w("=" * 100)
    w(f"F. PLANT: kernel h -> {PLANT_SCALE} h (1 % kernel perturbation, downward = the unsafe direction for (S))")
    w("=" * 100)
    w("   d   gamma    G_quad      G_plant     MOVED       point-enclosure width   exits point enclosure (P)?   z vs MC")
    det = 0; n = 0
    for d in D_EVAL:
        for gd in (41.4096, 50.0, 59.9):
            G = Q[(d, gd)][0]
            Gp = G_quad(math.radians(gd), d, scale=PLANT_SCALE)[0]
            pt = PT[(d, gd)]
            out_ = not (pt[0] <= Gp <= pt[1])
            m, se = MC[(d, gd)]
            n += 1; det += out_
            w(f"  {d:2d}  {gd:7.4f}  {G:+.6f}  {Gp:+.6f}  {Gp - G:+.6f}   {pt[1] - pt[0]:.6f}                {'DETECTED' if out_ else 'not detected'}                 {(m - Gp) / se:+8.1f}")
    w(f"  plant detected by the point-containment ruler at {det} of {n}; every row's MOVED is in units of G (the threshold is G = 0).")
    w("")

    # ---- verdict
    w("=" * 100)
    w("VERDICT")
    w("=" * 100)
    posq = all(Q[(d, gd)][0] > 0 for d in D_EVAL for gd in G_EVAL)
    w(f"  (V) G_quad > 0 at every (d, gamma) of PART A: {posq}; float-scan min over d in [5,29], gamma in [41.4096, 60]: "
      f"{min(v[0] for v in scan_min.values()):+.6f}")
    w(f"  (S) certified lower bounds <= independent value: {nS - badS} of {nS}; (P) point enclosures contain it: {nP - badP} of {nP}; MC max |z| {zmax:.2f}")
    w(f"  (E) 40-digit re-enclosure of every sub-60 panel at every d in [5, 29] certifies: {allok}")
    w("DONE -- wrest_pair_eval terminal marker.")
    open(OUT, "w").write("\n".join(L) + "\n")
    print("\n".join(L))
    print(f"[log] wall {time.time() - t00:.0f}s", flush=True)


if __name__ == "__main__":
    main()
