#!/usr/bin/env python3
"""clb1_reenc.py -- helper clb1 of lane closeout (item B1).  NOT AN ENGINE.

A DRIVER of the committed engine chain/small2_pair_corner.py (engine hash
496e3c8ea0424c9f), IMPORTED READ-ONLY (no copy, no edit).  Registry shard:
chain/registry.d/pointed-pair-corner--clb1.md.

WHY.  The engine's Phi_coord evaluates mp.betainc in the `mp` context, which the
engine never raises above mpmath's default 53 bits (only iv.dps = 30 is set),
and then widens by 1e-25 relative -- a widening that is itself computed in the
53-bit mp context, where `ilo - 1e-25 * (1 + |ilo|)` rounds back to `ilo`, so at
53 bits the widening is ZERO and the endpoint conversion mp.mpf(<103-bit iv
endpoint>) also rounds.  Inside mpmath.mp.workdps(40) (136 bits) all three
are repaired: the iv endpoints (103 bits) convert exactly, betainc is evaluated
to ~1e-40, and the 1e-25 widening survives and dominates the evaluation error.

WHAT.  Re-encloses EVERY committed [60 deg, 180 deg] panel at every d in [5, 29]
inside mp.workdps(40), on the committed shards' own layout (SCOPE line of
chain/small2_pair_corner[_d<d>].txt):
    d = 6 : 1 deg gamma-panels on [60, 176], END panel [176, 180], N = 8000 a-panels
    d != 6: 2 deg gamma-panels on [60, 175] (last [174, 175]), END [175, 180], N = 4000
EVERY enclosure the certificate consumes is redone at 40 digits: the panel G
enclosures (G_enclose) and the END-panel dG/dgamma enclosure (dG_end_enclose),
plus the anchor G(pi) (R1) and the closed-form END slope (R4).

MODES.
  shard --d D --out F   : all panels + END + anchor + checks at one d (one shard file)
  agg   --out F         : aggregate every chain/clb1_reenc_d*.txt; REFUSES mixed hashes

CHECKS per d (in the shard):
  (C) containment: 40-digit Phi_coord enclosures on v-intervals the engine actually
      forms must CONTAIN the 60-digit Phi at both ends of v (also run at 53 bits,
      to show the gap being repaired);
  (M) what the repair MOVED: 3 panels re-run in the engine's own 53-bit mp context;
  (Q) ruler of a different KIND: wrest_pair_eval.G_quad (a 2-D plane-of-the-pair
      FLOAT quadrature, imported read-only) at gamma in GQ_EVAL, at d in D_QUAD:
      the 40-digit certified lower bound of the panel containing gamma must be
      <= G_quad (+ floor); in the END panel the implied lower bound is 0 (G >= G(pi) = 0)
      and G_quad's difference quotients must lie inside the END dG enclosure (MVT);
  (P) plant: kernel h -> 0.99 h (engine's `hd` monkeypatched IN MEMORY in this
      process only, after all real results are written), at the last sweep
      panel, a mid panel, the anchor, and the END: must lose the verdict somewhere.
Work budget: panels (116 at d = 6, 58 otherwise, + END) -- no wall-clock budget.
"""
import os, sys, math, hashlib, argparse, re, glob
os.environ.setdefault("OMP_NUM_THREADS", "1")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import mpmath as mp
from mpmath import iv
import small2_pair_corner as E        # READ-ONLY import of the committed engine

LOCAL = ["clb1_reenc.py", "small2_pair_corner.py", "wrest_pair_eval.py"]
ENGINE_HASH = "496e3c8ea0424c9f"
DPS = 40
PLANT_SCALE = "0.99"
GQ_EVAL = [60.0, 75.0, 90.0, 120.0, 150.0, 170.0, 174.5]
GQ_END = [176.5, 177.5, 178.5, 179.5]   # inside every d's END panel ([175,180] or [176,180])
D_QUAD = [5, 6, 7, 12, 17, 23, 29]
QFLOOR = 1e-9                                 # >= 10x wrest_pair_eval's measured quadrature floor


def content_hash():
    h = hashlib.sha256()
    for f in LOCAL:
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def engine_hash():
    return hashlib.sha256(open(os.path.join(HERE, "small2_pair_corner.py"), "rb").read()).hexdigest()[:16]


def layout(d):
    """The committed [60, 180] layout (same float arithmetic as the engine's main())."""
    step, N, end = (1.0, 8000, 4.0) if d == 6 else (2.0, 4000, 5.0)
    out = []; g = 60.0
    while g < 180.0 - end - 1e-9:
        g2 = min(g + step, 180.0 - end)
        out.append((g, g2)); g = g2
    return out, N, end


# ---- the tested comparisons (one place; the orientation gate exercises these) ----
def panel_certified(G_lo):
    """TESTED INEQUALITY: the interval LOWER bound of G over the whole gamma-panel is GREATER THAN ZERO.
    Absence (None) is FAIL, never a comparison (rule 11)."""
    return G_lo is not None and G_lo > 0


def end_certified(dG_hi):
    """END panel: the interval UPPER bound of dG/dgamma over the whole END panel is LESS THAN ZERO."""
    return dG_hi is not None and dG_hi < 0


def sound(cert_lo, g_true, tol):
    """RULER (Q): the certified LOWER bound is LESS THAN OR EQUAL TO the independent value (+ tol)."""
    return cert_lo <= g_true + tol


def orientation_gate():
    r = []
    r.append(("panel_certified(-1e-30) [false bound below 0]", panel_certified(mp.mpf("-1e-30")), False))
    r.append(("panel_certified(+1e-30)", panel_certified(mp.mpf("1e-30")), True))
    r.append(("panel_certified(None) [absent]", panel_certified(None), False))
    r.append(("end_certified(+1e-30) [false slope above 0]", end_certified(mp.mpf("1e-30")), False))
    r.append(("end_certified(-1e-30)", end_certified(mp.mpf("-1e-30")), True))
    r.append(("sound(0.35, 0.30) [lower bound ABOVE truth]", sound(0.35, 0.30, QFLOOR), False))
    r.append(("sound(0.25, 0.30)", sound(0.25, 0.30, QFLOOR), True))
    ok = all(got == want for (_, got, want) in r)
    return ok, r


def s(x, n=25):
    """Decimal print at n significant digits, converted at 60 digits (so a 136-bit value is not first
    rounded to the ambient 53 bits).  Round-to-nearest in the last printed digit; every verdict this
    driver reads back from a print depends only on a SIGN, which the print preserves."""
    with mp.workdps(60):
        return mp.nstr(mp.mpf(x), n)


def gam_iv(g, g2):
    return iv.mpf([mp.radians(mp.mpf(g)), mp.radians(mp.mpf(g2))])


def phi60(v, n):
    """60-digit Phi_coord at a point v (clipped to [-1, 1])."""
    with mp.workdps(60):
        v = mp.mpf(v)
        v = max(min(v, mp.mpf(1)), mp.mpf(-1))
        p = mp.mpf(n - 3) / 2
        sg = mp.sign(v)
        I = sg * mp.betainc(mp.mpf(1) / 2, p + 1, 0, v * v) / 2
        return mp.mpf(1) / 2 + I / mp.beta(mp.mpf(1) / 2, mp.mpf(n - 1) / 2)


def contain_check(d, prec, gpanels, a_idx, N):
    """Phi_coord enclosures on the v-intervals G_enclose forms (same grid code) vs 60-digit Phi."""
    grid = np.concatenate([np.linspace(0, 1 / math.sqrt(2), N // 2 + 1),
                           np.linspace(1 / math.sqrt(2), 1, N // 2 + 1)[1:]])
    grid[-1] = 1.0 - 1e-9
    rows = []
    for (g, g2) in gpanels:
        for i in a_idx:
            def run():
                gam = gam_iv(g, g2)
                tg = iv.tan(gam / 2)
                a = iv.mpf([mp.mpf(grid[i]), mp.mpf(grid[i + 1])])
                v = a / iv.sqrt(iv.mpf(1) - a * a) * tg
                return v, E.Phi_coord(v, d - 1)
            if prec == 53:
                v, enc = run()
            else:
                with mp.workdps(prec):
                    v, enc = run()
            with mp.workdps(60):
                lo_t = phi60(mp.mpf(v.a), d - 1); hi_t = phi60(mp.mpf(v.b), d - 1)
                elo, ehi = mp.mpf(enc.a), mp.mpf(enc.b)
                slack = min(lo_t - elo, ehi - hi_t)         # >= 0 iff contained
            rows.append((g, g2, i, mp.mpf(v.a), mp.mpf(v.b), slack))
    return rows


def shard(d, out, smoke=False):
    H = content_hash()
    EH = engine_hash()
    L = []
    w = L.append
    pan, N, endw = layout(d)
    if smoke:                     # SMOKE TEST ONLY (never a certificate): 3 panels
        pan = [pan[0], pan[len(pan) // 2], pan[-1]]
        w("SMOKE TEST -- NOT A CERTIFICATE (3 panels only)")
    w(f"clb1_reenc shard d = {d} -- generator chain/clb1_reenc.py  CONTENT-HASH {H}  "
      f"(sha256[:16] over clb1_reenc.py + small2_pair_corner.py + wrest_pair_eval.py, both imported read-only)")
    w(f"ENGINE small2_pair_corner.py sha256[:16] = {EH} (committed {ENGINE_HASH}: {'MATCH' if EH == ENGINE_HASH else 'MISMATCH'})")
    if EH != ENGINE_HASH:
        w("ABORT: engine hash mismatch"); open(out, "w").write("\n".join(L) + "\n"); sys.exit(2)
    w(f"HELD: mp.workdps({DPS}) for every certificate evaluation (iv.dps = 30 as the engine sets it); norms 2, hole 0, m = 2; "
      f"kernel min(sec, csc); a-sliver delta = 1e-9; committed layout: {len(pan)} panels of {pan[0][1]-pan[0][0]:.0f} deg on "
      f"[{pan[0][0]}, {pan[-1][1]}], END [{180-endw}, 180], N = {N}")
    w("TESTED INEQUALITY, IN WORDS: a panel is CERTIFIED when the interval LOWER bound of G over the WHOLE gamma-panel is GREATER THAN ZERO; "
      "the END panel is CERTIFIED when the interval UPPER bound of dG/dgamma over the whole END panel is LESS THAN ZERO (and G(pi) = 0 exactly).")
    ok, gate = orientation_gate()
    w("ORIENTATION GATE: " + "; ".join(f"{n} -> {got} (required {want})" for (n, got, want) in gate)
      + f"  => {'PASS' if ok else 'FAIL'}")
    if not ok:
        w("ABORT: orientation gate failed"); open(out, "w").write("\n".join(L) + "\n"); sys.exit(2)
    print(f"[log] d={d} start, {len(pan)} panels", flush=True)

    # ---- the sweep at 40 digits
    w("PANELS (idx, gamma_lo_deg, gamma_hi_deg, G_lo, G_hi, certified) -- 40-digit re-enclosure:")
    ivs = []
    los = []
    for k, (g, g2) in enumerate(pan):
        with mp.workdps(DPS):
            gam = gam_iv(g, g2)
            G, dG, Ex, th = E.G_enclose(gam, d, N)
            Glo, Ghi = mp.mpf(G.a), mp.mpf(G.b)
        ivs.append(gam); los.append(Glo)
        w(f"PANEL {d} {k} {g:.4f} {g2:.4f} {s(Glo)} {s(Ghi)} {'ok' if panel_certified(Glo) else 'NOT_CERTIFIED'}")
        if k % 10 == 0:
            print(f"[log] d={d} panel {k}/{len(pan)}", flush=True)

    # ---- coverage (contiguity in radians, and the END junction)
    contig = all(mp.mpf(ivs[k + 1].a) <= mp.mpf(ivs[k].b) for k in range(len(ivs) - 1))
    s0 = math.sin(math.radians(endw) / 2) * (1 + 1e-12)
    with mp.workdps(DPS):
        cos_last = iv.cos(iv.mpf(ivs[-1].b) / 2)
    junction = mp.mpf(cos_last.b) <= mp.mpf(s0)
    w(f"COVERAGE: consecutive panels overlap-or-touch in radians: {contig}; first panel starts at "
      f"{s(mp.degrees(mp.mpf(ivs[0].a)), 20)} deg (the sub-60 band's last panel runs past 60 deg: "
      f"{'61.4096' if d != 6 else '60.4096'}); END junction cos(gamma_last_hi/2) upper {s(cos_last.b, 20)} <= s0 = {s(s0, 20)}: {junction}")

    # ---- END panel and anchors at 40 digits
    with mp.workdps(DPS):
        dG = E.dG_end_enclose(s0, d, N)
        T = E.T_of(d)
        slope = (2 / T - 2) / (2 * iv.pi)
        # the anchor point: gamma* = pi - 1e-20, an iv point whose UPPER end is < pi.  (iv.pi itself
        # straddles pi, so tan(gamma/2) straddles its pole and the enclosure's lower end is the
        # vacuous -2 -- a check that cannot fail on that side; measured in the smoke run.)
        gpi = iv.mpf(mp.pi - mp.mpf("1e-20"))
        assert mp.mpf(gpi.b) < mp.pi
        G0, _, E0, _ = E.G_enclose(gpi, d, N)
        Gl, _, _, _ = E.G_enclose(gam_iv(180.0 - endw, 180.0 - endw), d, N)
    dlo, dhi = mp.mpf(dG.a), mp.mpf(dG.b)
    r1 = mp.mpf(G0.a) <= 0 <= mp.mpf(G0.b)
    r4 = dlo <= mp.mpf(slope.a) and mp.mpf(slope.b) <= dhi
    w(f"END {d} {180-endw:.1f} 180 dG_lo {s(dlo)} dG_hi {s(dhi)} {'CERTIFIED' if end_certified(dhi) else 'NOT_CERTIFIED'}  "
      f"(G at the END panel's left end in [{s(Gl.a, 10)}, {s(Gl.b, 10)}])")
    w(f"R1 {d} anchor G(pi) = 0 (exact): G at gamma* = pi - 1e-20 (true G(gamma*) ~ 1.5e-21) in [{s(G0.a, 15)}, {s(G0.b, 15)}] must contain 0 -> "
      f"{'PASS' if r1 else 'FAIL'};  E[h^d]/T there in [{s((E0 / T).a, 12)}, {s((E0 / T).b, 12)}] (must contain 1)")
    w(f"R4 {d} closed-form END slope (K-2)/(2pi) in [{s(slope.a, 15)}, {s(slope.b, 15)}] inside END dG enclosure -> {'PASS' if r4 else 'FAIL'}")

    # ---- (C) containment at a printed sample of points
    sp = [pan[0], pan[len(pan) // 2], pan[-1]]
    a_idx = [0, N // 8, N // 4, N // 2 - 1, N // 2, (5 * N) // 8, (3 * N) // 4, N - 2, N - 1]
    c40 = contain_check(d, DPS, sp, a_idx, N)
    c53 = contain_check(d, 53, sp, a_idx, N)
    n40 = sum(r[5] < 0 for r in c40); n53 = sum(r[5] < 0 for r in c53)
    w(f"CONTAIN {d}: Phi_coord enclosures on engine v-intervals ({len(sp)} gamma-panels x {len(a_idx)} a-panels = {len(c40)} intervals) "
      f"NOT containing the 60-digit Phi at both ends: 40-digit {n40}/{len(c40)} (min slack {s(min(r[5] for r in c40), 4)}), "
      f"53-bit {n53}/{len(c53)} (min slack {s(min(r[5] for r in c53), 4)})")
    for r in c40[:: max(1, len(c40) // 6)]:
        w(f"  CONTAIN-SAMPLE d={d} gamma [{r[0]:.1f}, {r[1]:.1f}] a-panel {r[2]}: v in [{s(r[3], 12)}, {s(r[4], 12)}]  "
          f"slack(40-digit) {s(r[5], 4)}  (>= 0 = contained; the widening is 1e-25 relative)")

    # ---- (M) what the repair moved: 3 panels in the engine's own 53-bit context
    for k in (0, len(pan) // 2, len(pan) - 1):
        g, g2 = pan[k]
        G53, _, _, _ = E.G_enclose(gam_iv(g, g2), d, N)
        with mp.workdps(60):
            dif = mp.mpf(G53.a) - los[k]
        w(f"MOVED {d} {k} {g:.4f} {g2:.4f} G_lo(53-bit) {s(G53.a)} G_lo(40-digit) {s(los[k])} diff {s(dif, 4)}")

    # ---- (Q) ruler of a different KIND
    if d in D_QUAD:
        import wrest_pair_eval as W
        for gd in GQ_EVAL:
            ks = [i for i, p in enumerate(pan) if p[0] <= gd <= p[1]]
            if not ks and smoke:
                continue
            k = ks[0]
            Gq = W.G_quad(math.radians(gd), d)[0]
            ok_ = sound(float(los[k]), Gq, QFLOOR)
            w(f"RULERQ {d} gamma {gd:.2f} panel [{pan[k][0]:.1f}, {pan[k][1]:.1f}] cert_lo {float(los[k]):+.10f} G_quad {Gq:+.10f} "
              f"slack {Gq - float(los[k]):+.3e} -> {'ok' if ok_ else 'VIOL'}")
        qs = [(gd, W.G_quad(math.radians(gd), d)[0]) for gd in GQ_END]
        for gd, Gq in qs:
            w(f"RULERQ-END {d} gamma {gd:.2f} implied certified lower bound 0 (G >= G(pi) = 0 by the END sign) G_quad {Gq:+.10f} "
              f"-> {'ok' if sound(0.0, Gq, QFLOOR) else 'VIOL'}")
        Gpi = W.G_quad(math.pi, d)[0]
        w(f"RULERQ-ANCHOR {d} G_quad(pi) = {Gpi:+.3e} (exact 0)")
        pts = [(180.0 - endw, W.G_quad(math.radians(180.0 - endw), d)[0])] + qs + [(180.0, Gpi)]
        for (g1, q1), (g2, q2) in zip(pts, pts[1:]):
            dq = (q2 - q1) / math.radians(g2 - g1)
            tol = 2 * QFLOOR / math.radians(g2 - g1)
            inside = float(dlo) - tol <= dq <= float(dhi) + tol
            w(f"RULERQ-SLOPE {d} [{g1:.1f}, {g2:.1f}] G_quad difference quotient {dq:+.8f} per rad; END dG enclosure "
              f"[{float(dlo):+.6f}, {float(dhi):+.6f}] -> {'inside' if inside else 'OUTSIDE'}")

    # ---- (P) plant, after all real results: kernel h -> 0.99 h (in memory only)
    orig = E.hd
    sc = iv.mpf(PLANT_SCALE)
    E.hd = lambda a, dd: orig(a, dd) * sc ** dd
    try:
        for k in (len(pan) // 2, len(pan) - 1):
            g, g2 = pan[k]
            with mp.workdps(DPS):
                Gp, _, _, _ = E.G_enclose(gam_iv(g, g2), d, N)
            w(f"PLANT {d} panel {k} [{g:.1f}, {g2:.1f}] G_lo {s(los[k], 8)} -> {s(Gp.a, 8)} MOVED {s(mp.mpf(Gp.a) - los[k], 6)} "
              f"(units of G; threshold G_lo > 0) -> {'certified' if panel_certified(mp.mpf(Gp.a)) else 'VERDICT LOST'}")
        with mp.workdps(DPS):
            G0p, _, _, _ = E.G_enclose(gpi, d, N)
            dGp = E.dG_end_enclose(s0, d, N)
        r1p = mp.mpf(G0p.a) <= 0 <= mp.mpf(G0p.b)
        w(f"PLANT {d} anchor G(pi) -> [{s(G0p.a, 8)}, {s(G0p.b, 8)}] MOVED lower {s(mp.mpf(G0p.a) - mp.mpf(G0.a), 6)} upper {s(mp.mpf(G0p.b) - mp.mpf(G0.b), 6)} -> R1 {'PASS' if r1p else 'FAIL (anchor caught)'}")
        w(f"PLANT {d} END dG_hi {s(dhi, 8)} -> {s(dGp.b, 8)} MOVED {s(mp.mpf(dGp.b) - dhi, 6)} (units of dG/dgamma per rad; threshold dG_hi < 0) "
          f"-> {'END still certified (the plant lowers the slope; the anchor is what it breaks)' if end_certified(mp.mpf(dGp.b)) else 'END NOT CERTIFIED'}")
    finally:
        E.hd = orig

    nok = sum(panel_certified(x) for x in los)
    wk = min(range(len(los)), key=lambda i: los[i])
    w(f"SUMMARY {d}: {nok} of {len(pan)} panels CERTIFIED at 40 digits; worst lower bound {s(los[wk], 10)} on "
      f"[{pan[wk][0]:.1f}, {pan[wk][1]:.1f}] deg; END {'CERTIFIED' if end_certified(dhi) else 'NOT CERTIFIED'}; R1 {'PASS' if r1 else 'FAIL'}; "
      f"R4 {'PASS' if r4 else 'FAIL'}; coverage {'OK' if (contig and junction) else 'GAP'}")
    w(f"DONE clb1_reenc shard d = {d} -- terminal marker.")
    open(out + ".tmp", "w").write("\n".join(L) + "\n")
    os.replace(out + ".tmp", out)
    print(f"[log] d={d} done", flush=True)


def committed_rows(d):
    fn = os.path.join(HERE, "small2_pair_corner.txt" if d == 6 else f"small2_pair_corner_d{d}.txt")
    txt = open(fn).read()
    hm = re.search(r"CONTENT-HASH (\w+)", txt).group(1)
    rows = {}
    for m in re.finditer(r"^\s+\[\s*([0-9.]+),\s*([0-9.]+)\]\s+G in \[([0-9.eE+-]+), ([0-9.eE+-]+)\]", txt, re.M):
        rows[(float(m.group(1)), float(m.group(2)))] = (float(m.group(3)), float(m.group(4)))
    sw = re.search(r"worst certified-side lower bound ([0-9.eE+-]+) at panel starting ([0-9.]+)deg", txt)
    end = re.search(r"END panel \[[0-9.]+, 180\]: dG/dgamma enclosure .*?\[([0-9.eE+-]+), ([0-9.eE+-]+)\]", txt)
    return hm, rows, (float(sw.group(1)), float(sw.group(2))), (float(end.group(1)), float(end.group(2)))


def agg(out):
    H = content_hash()
    L = []
    w = L.append
    w(f"clb1_reenc_AGG.txt -- generator chain/clb1_reenc.py (mode agg)  CONTENT-HASH {H}  "
      f"(sha256[:16] over clb1_reenc.py + small2_pair_corner.py + wrest_pair_eval.py)")
    files = sorted(glob.glob(os.path.join(HERE, "clb1_reenc_d*.txt")))
    hashes = {}
    data = {}
    for f in files:
        txt = open(f).read()
        hm = re.search(r"CONTENT-HASH (\w+)", txt).group(1)
        dd = int(re.search(r"shard d = (\d+)", txt).group(1))
        hashes.setdefault(hm, []).append(os.path.basename(f))
        data[dd] = txt
    w(f"POOLED {len(files)} shard files; shard hash set = {sorted(hashes)}")
    if len(hashes) != 1:
        w("REFUSE: mixed shard content hashes -- not pooling: " + repr(hashes))
        open(out, "w").write("\n".join(L) + "\n"); sys.exit(2)
    if list(hashes)[0] != H:
        w(f"REFUSE: shard hash {list(hashes)[0]} != this generator's hash {H} (the driver changed after the shards ran)")
        open(out, "w").write("\n".join(L) + "\n"); sys.exit(2)
    ok, gate = orientation_gate()
    w("ORIENTATION GATE: " + "; ".join(f"{n} -> {got} (required {want})" for (n, got, want) in gate) + f"  => {'PASS' if ok else 'FAIL'}")
    if not ok:
        w("ABORT"); open(out, "w").write("\n".join(L) + "\n"); sys.exit(2)
    w("TESTED INEQUALITY, IN WORDS: panel CERTIFIED iff the 40-digit interval LOWER bound of G over the whole gamma-panel is GREATER THAN ZERO; "
      "END CERTIFIED iff the UPPER bound of dG/dgamma over the END panel is LESS THAN ZERO.")
    w("SCOPE: d in [5, 29], gamma in [60 deg, 180 deg], the committed panel layout (d = 6: 1 deg on [60,176] + END [176,180], N = 8000; "
      "else 2 deg on [60,175] + END [175,180], N = 4000).")
    w("")
    w(" d  panels  cert  worst G_lo (40-digit)         at panel      committed worst (printed)   max|new-committed| (printed rows, n)   END dG_hi          END  R1   R4   cov  contain40  contain53  moved(53->40) max")
    allv = True
    for d in range(5, 30):
        if d not in data:
            w(f"{d:2d}  ABSENT -- no shard file: FAIL"); allv = False; continue
        txt = data[d]
        if "DONE clb1_reenc shard" not in txt:
            w(f"{d:2d}  shard has no terminal marker: FAIL"); allv = False; continue
        pan, N, endw = layout(d)
        P = {}
        for m in re.finditer(r"^PANEL (\d+) (\d+) ([0-9.]+) ([0-9.]+) (\S+) (\S+) (\S+)$", txt, re.M):
            k = int(m.group(2))
            if k in P:
                w(f"{d:2d}  duplicate panel {k}: FAIL"); allv = False
            P[k] = (float(m.group(3)), float(m.group(4)), mp.mpf(m.group(5)), mp.mpf(m.group(6)))
        missing = [k for k in range(len(pan)) if k not in P or (P[k][0], P[k][1]) != pan[k]]
        los = [P[k][2] if k in P else None for k in range(len(pan))]
        nok = sum(panel_certified(x) for x in los)
        valid = [k for k in range(len(pan)) if los[k] is not None]
        wk = min(valid, key=lambda i: los[i])
        hm, crow, cworst, cend = committed_rows(d)
        diffs = [abs(float(P[k][2]) - crow[pan[k]][0]) for k in range(len(pan)) if k in P and pan[k] in crow]
        em = re.search(r"^END \d+ \S+ 180 dG_lo (\S+) dG_hi (\S+)", txt, re.M)
        dhi = mp.mpf(em.group(2)) if em else None
        r1 = re.search(rf"^R1 {d} .* -> PASS", txt, re.M) is not None
        r4 = re.search(rf"^R4 {d} .* -> PASS", txt, re.M) is not None
        cov = "coverage OK" in txt
        cm = re.search(r"40-digit (\d+)/(\d+) .*?53-bit (\d+)/(\d+)", txt)
        mv = [abs(float(x)) for x in re.findall(rf"^MOVED {d} .* diff (\S+)$", txt, re.M)]
        v = (not missing) and nok == len(pan) and end_certified(dhi) and r1 and r4 and cov and cm and cm.group(1) == "0"
        allv &= bool(v)
        w(f"{d:2d}  {len(pan):5d}  {nok:4d}  {s(los[wk], 12):>26}  [{pan[wk][0]:5.1f},{pan[wk][1]:5.1f}]  "
          f"{cworst[0]:.6g} @ {cworst[1]:.1f} (hash {hm})  {max(diffs):.2e} (n={len(diffs)})   {s(dhi, 8):>14}  "
          f"{'OK ' if end_certified(dhi) else 'NO '}  {'P' if r1 else 'F'}    {'P' if r4 else 'F'}    {'OK' if cov else 'GAP'}  "
          f"{cm.group(1)}/{cm.group(2)}      {cm.group(3)}/{cm.group(4)}      {max(mv):.2e}   {'' if not missing else 'MISSING ' + str(missing)}")
    w("")
    # rulers and plants across d
    rq = re.findall(r"^RULERQ \d+ .* -> (ok|VIOL)$", "\n".join(data.values()), re.M)
    rqe = re.findall(r"^RULERQ-END \d+ .* -> (ok|VIOL)$", "\n".join(data.values()), re.M)
    rqs = re.findall(r"^RULERQ-SLOPE \d+ .* -> (inside|OUTSIDE)$", "\n".join(data.values()), re.M)
    slacks = [float(x) for x in re.findall(r"^RULERQ \d+ .* slack (\S+) ->", "\n".join(data.values()), re.M)]
    w(f"RULER (Q) wrest_pair_eval.G_quad (2-D quadrature, different KIND), d in {D_QUAD}, gamma in {GQ_EVAL}: "
      f"certified lower bound <= G_quad at {rq.count('ok')} of {len(rq)} (slack min {min(slacks):+.3e}, max {max(slacks):+.3e}); "
      f"END-panel implied bound 0 <= G_quad at {rqe.count('ok')} of {len(rqe)}; G_quad difference quotients inside the END dG enclosure at "
      f"{rqs.count('inside')} of {len(rqs)}")
    pl = re.findall(r"^PLANT (\d+) panel \d+ \[(\S+), (\S+)\] .* MOVED (\S+) .* -> (certified|VERDICT LOST)$", "\n".join(data.values()), re.M)
    lost_d = sorted({int(p[0]) for p in pl if p[4] == "VERDICT LOST"})
    an = re.findall(r"^PLANT (\d+) anchor .* -> R1 (PASS|FAIL)", "\n".join(data.values()), re.M)
    mvs = [float(p[3]) for p in pl]
    w(f"PLANT kernel h -> {PLANT_SCALE} h: panel G_lo moved by {min(mvs):+.4f} .. {max(mvs):+.4f} (units of G); verdict LOST at d in {lost_d} "
      f"({len(lost_d)} of 25 d); anchor R1 caught (FAIL) at {sum(a[1] == 'FAIL' for a in an)} of {len(an)} d")
    w(f"VERDICT: every committed [60, 180] panel and END panel re-enclosed at 40 digits certifies at every d in [5, 29]: {allv}")
    w("DONE clb1_reenc_AGG -- terminal marker.")
    open(out + ".tmp", "w").write("\n".join(L) + "\n")
    os.replace(out + ".tmp", out)
    print("\n".join(L))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["shard", "agg"])
    ap.add_argument("--d", type=int)
    ap.add_argument("--out")
    ap.add_argument("--smoke", action="store_true")
    a = ap.parse_args()
    if a.mode == "shard":
        shard(a.d, a.out or os.path.join(HERE, f"clb1_reenc_d{a.d:02d}.txt"), a.smoke)
    else:
        agg(a.out or os.path.join(HERE, "clb1_reenc_AGG.txt"))
