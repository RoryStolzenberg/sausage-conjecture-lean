#!/usr/bin/env python3
"""STATUS: LIVE -- lane leanphi, 2026-10-12.

Generator of the per-d kernel certificates of lem:phi-cert, in the consumed form of
`AllD.Phi_cert_low` (a: integer d in [8, 41], 0 < Phi_d on [arccos t(2), R_max(m*_d, gamma0)])
and `AllD.Phi_cert_high` (b: integer d in [42, 129], 0 < Phi_d on [pi/2, R_max(d + 1, gamma0)]),
on the d-generic panel checker Cert1D/PhiGen.lean (checkPhiRange; phiStartGuard at d = 8, 9) and
the glue of AllD/PhiCertK.lean (KgenDI, inclDI, twoThirdsGuard, endGuard, phi_block_int,
phi_join, Phi_pos_head_low/high). d = 5, 6, 7 are Cert1D/PhiCert{5,6,7}.lean (lane leancert1d's
generator lean/cert-gen-1d/gen_phi_cert.py); the low assembly dispatches to them.

Writes (lean_lib PhiRows, srcDir lean/cert-gen-phi/rows):
  rows/PhiLow/D<d>.lean  (d = 8..41)   theorem Sausage.AllD.PhiCert.Low.D<d>.pos
  rows/PhiHigh/D<d>.lean (d = 42..129) theorem Sausage.AllD.PhiCert.High.D<d>.pos
  rows/PhiLow/Assemble.lean, rows/PhiHigh/Assemble.lean: Phi_cert_low_aux, Phi_cert_high_aux,
      statements identical to the two sorries.
  plans/D<d>.json: the planned grid (input of `emit`; carries the planning generator's hash).

THE COVER. At d >= 10 the interval up to 2pi/3 is covered by hand (lem:phi-left on (pi/4, pi/2],
regime (i) of lem:phi-right's proof on [pi/2, 2pi/3], valid once X_d < 1/6, i.e. d >= 10), and the
panels start at R_s = floor(2pi/3 2^10)/2^10 (twoThirdsGuard). At d = 8, 9 they start at
R_s = floor(arccos t(2) 2^10)/2^10 (phiStartGuard). They end at the first grid point
>= pi + g_hi/2 - r0 >= R_max (endGuard: gamma0 in [g_lo, g_hi] by two cos checks, and
C_d(r0) <= m C_d(g_lo/2) at the dyadic point r0, compared as the unnormalized Jsin integrals, at a
scale 2^pe that resolves C_d(gamma0/2) ~ 0.35^d with 48 + log2 d bits to spare).

WHY NOT FROM pi/2 AT LARGE d, AND WHY A NEW END GUARD: Cert/Dyadic.lean's pi is the 20-digit
enclosure of Mathlib's pi_gt_d20/pi_lt_d20, and the forward Jsin recursion carries the absolute
uncertainty of its first term (1 - cos x, x = R - pi/4) into C_d; times sqrt2^d this is 0.065 at
d = 129 near R = pi/2, where Phi_d ~ 0.03 (measured natively 2026-10-12: every panel of the first
block failed by that offset against the model), and it swamps C_d(gamma0/2) in
Cert1D.phiEndGuards from d ~ 35 on. Above 2pi/3 Phi_d >= 1 at d >= 41 and the offset is harmless.

THE GRID. Scale 2^p with p = max(48, 40 + ceil(d/2)) (the panel bound A(a) - I(b) is a difference
of terms of size up to 2^(d/2)); m = the least number of term pairs with (4m+1)! > 2^(p+8) (the
sin/cos brackets of Cert/Trig.lean on [0, 1]). Panels [i, i+1] 2^-k with k in [KMIN, KMAX],
chosen greedily from the left end on the mpmath model of the checker's own quantity
(phi_model.Dim.panel_lb = A(a) - I(b), exact): the widest ALIGNED panel (left end a multiple of
2^-k, k at most 2 below the previous panel's) whose model bound is >= MARGIN * Phi_d(a) and
>= 2^-20. Runs of equal width are blocks; each block is cut into checkPhiRange declarations of at
most nmax(d) panels (the kernel's retained memory grows ~ (60 + 0.95 d) MB per panel within one
declaration and is released between declarations: measured 2026-10-12 at d = 24, 42, 100, 129).
K_d enters every panel as the literal KL = KgenDI p d (a Python mirror computes it exactly),
checked once per d (K_incl).

Usage (from math/ or anywhere):
  python3 -u gen_phi_alld.py plan D...      plan grids (mpmath; ~2 min for all 122 d)
  python3 -u gen_phi_alld.py emit D...      write rows/Phi{Low,High}/D<d>.lean from plans/D<d>.json
  python3 -u gen_phi_alld.py assemble       write the two Assemble.lean modules (every d of the range)
  python3 -u gen_phi_alld.py native DIR D...  write DIR/native_D<d>.lean: #eval of the guards, K_incl
                                            and the declarations of the four tightest planned
                                            panels and of the first and last declaration
  python3 -u gen_phi_alld.py plants DIR D... write DIR/plants.lean: per d, three inputs whose verdict
                                            must be false (the orientation gate of the pre-check)
  python3 -u gen_phi_alld.py summary        one line per planned d
  D... = integers, ranges a-b, 'low' (8-41) or 'high' (42-129).
"""
import hashlib
import json
import math
import os
import sys

import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import phi_model as pm  # noqa: E402

ROWS = os.path.join(HERE, "rows")
PLANS = os.path.join(HERE, "plans")

KMIN, KMAX = 4, 24
MARGIN = mp.mpf("0.2")
ABS_FLOOR = mp.mpf(2) ** -20
KSTART = 10          # alignment level of the left end
FUEL = 64
LOW, HIGH = range(8, 42), range(42, 130)
HEAD_FROM = 10       # from d = 10 on, [R_*, 2pi/3] is covered by hand (PhiCertK.Phi_pos_head_*)


def content_hash():
    h = hashlib.sha256()
    for f in ("gen_phi_alld.py", "phi_model.py"):
        with open(os.path.join(HERE, f), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def params(d):
    p = max(48, 40 + (d + 1) // 2)
    return p, mterms(p)


def nmax(d):
    return max(8, int(2500 // (60 + 0.95 * d)))


def kwallis(d):
    """Python mirror of PhiCertK.kWallis."""
    if d <= 2:
        return [(1, 1), (2, 1), (1, 2)][d]
    a, b = kwallis(d - 2)
    return a * (d - 1), b * d


def kd_literal(d, p):
    """Python mirror of PhiCertK.KgenDI p d (Cert.DI's ofRat, mul and piI, exact integer ops),
    so KL = KgenDI p d and K_incl holds with equality; checked against the mpmath K_d."""
    num, den = kwallis(d)
    tp = 2 ** p
    q = ((num * tp) // den, (num * tp + den - 1) // den)
    if d % 2 == 1:
        lo, hi = q
    else:
        pi = ((314159265358979323846 * tp) // 10 ** 20, (314159265358979323847 * tp + 10 ** 20 - 1) // 10 ** 20)
        prods = [x * y for x in pi for y in q]
        lo, hi = min(prods) // tp, (max(prods) + tp - 1) // tp
    K = pm.Dim(d).K * tp
    assert lo <= K <= hi, f"KgenDI mirror does not contain K_{d}"
    return lo, hi


def mterms(p):
    m = 1
    while math.factorial(4 * m + 1) <= 2 ** (p + 8):
        m += 1
    return m


def kind_of(d):
    return "lowfull" if d < HEAD_FROM else ("low" if d <= 41 else "high")


def plan(d):
    D = pm.Dim(d)
    kind = kind_of(d)
    p, m = params(d)
    mst = pm.mstar(d) if d <= 41 else d + 1
    R_lo = pm.RSTAR if kind == "lowfull" else 2 * pm.PI / 3
    rmax = D.Rmax(mst)
    # end guard: scale pe resolves C_d(gamma0/2) with 48 + log2(d) bits to spare
    cg = D.C(pm.G0 / 2)
    pe = max(p, int(mp.ceil(-mp.log(cg, 2))) + 48 + int(mp.ceil(mp.log(d, 2))))
    me = mterms(pe)
    with mp.workdps(pe // 3 + 40):      # gamma0 to well below 2^-pe
        g0 = mp.acos(mp.mpf(3) / 4)
        glo = int(mp.floor((g0 - mp.mpf(2) ** -(pe - 16)) * 2 ** pe))
        ghi = int(mp.ceil((g0 + mp.mpf(2) ** -(pe - 16)) * 2 ** pe))
    target = mst * D.C(mp.mpf(glo) / 2 ** pe / 2) * (1 - mp.mpf(2) ** -30)
    r0 = int(mp.floor(D.Cinv(target) * 2 ** pe))
    assert D.C(mp.mpf(r0) / 2 ** pe) <= target
    Rend = pm.PI + mp.mpf(ghi) / 2 ** (pe + 1) - mp.mpf(r0) / 2 ** pe   # >= R_max
    unit = mp.mpf(2) ** -KMAX
    i = int(mp.floor(R_lo * 2 ** KSTART)) * 2 ** (KMAX - KSTART)
    end = Rend + mp.mpf(2) ** -40
    panels = []           # (index at level KMAX, k, model lb, model Phi(a))
    kprev = KSTART
    while i * unit < end:
        a = i * unit
        phia = D.Phi(a)
        k = max(KMIN, kprev - 2)
        while True:
            if k > KMAX:
                raise RuntimeError(f"d={d}: no panel width works at R={a}")
            if i % (2 ** (KMAX - k)) == 0:
                lb = D.panel_lb(a, a + mp.mpf(2) ** -k)
                if lb >= MARGIN * phia and lb >= ABS_FLOOR:
                    break
            k += 1
        panels.append((i, k, lb, phia))
        i += 2 ** (KMAX - k)
        kprev = k
    blocks = []           # [k, lo, hi] in level-k panel indices
    for (i2, k, _, _) in panels:
        j = i2 >> (KMAX - k)
        if blocks and blocks[-1][0] == k and blocks[-1][2] == j:
            blocks[-1][2] = j + 1
        else:
            blocks.append([k, j, j + 1])
    klo, khi = kd_literal(d, p)
    worst = min(panels, key=lambda t: t[2] / t[3])
    return dict(
        d=d, kind=kind, p=p, m=m, mst=mst, klo=klo, khi=khi, pe=pe, me=me,
        glo=glo, ghi=ghi, r0=r0, Rmax=mp.nstr(rmax, 12), Rend=mp.nstr(Rend, 12),
        nmax=nmax(d), blocks=blocks, panels=len(panels), last=i,
        min_lb=mp.nstr(min(t[2] for t in panels), 6), min_ratio=mp.nstr(worst[2] / worst[3], 4),
        min_phi=mp.nstr(min(t[3] for t in panels), 6),
        tight=[[t[0], t[1], mp.nstr(t[2], 6)] for t in sorted(panels, key=lambda t: t[2])[:4]],
        generator_hash=content_hash())


def decls_of(pl):
    """[(block number, W, [(name, a, b)])] -- checkPhiRange declarations per block."""
    out = []
    for bn, (k, lo, hi) in enumerate(pl["blocks"], 1):
        W = 2 ** (pl["p"] - k)
        pieces, a, j = [], lo, 1
        while a < hi:
            b = min(a + pl["nmax"], hi)
            pieces.append((f"b{bn}_{j}", a, b))
            a, j = b, j + 1
        out.append((bn, W, pieces))
    return out


def emit(pl, h):
    d, p, m = pl["d"], pl["p"], pl["m"]
    kind = pl["kind"]
    low = kind != "high"
    sub = "Low" if low else "High"
    ns = f"Sausage.AllD.PhiCert.{sub}.D{d}"
    blocks = decls_of(pl)
    A0 = pl["blocks"][0][1] * 2 ** (p - pl["blocks"][0][0])
    ends = [hi * 2 ** (p - k) for (k, lo, hi) in pl["blocks"]]
    B = ends[-1]
    L = ["import SausageLean.AllD.PhiCertK\n"]
    if low:
        title = (f"`Φ_{{{d}}} > 0` on `[arccos t(2), R_max(m*_{{{d}}}, γ₀)]` (`lem:phi-cert` (a) at "
                 f"`d = {d}`)")
    else:
        title = f"`Φ_{{{d}}} > 0` on `[π/2, R_max({d + 1}, γ₀)]` (`lem:phi-cert` (b) at `d = {d}`)"
    if kind == "lowfull":
        cover = "The panels cover\n`[R_s, B]` with `R_s ≤ arccos t(2)` (`phiStartGuard`)."
    elif kind == "low":
        cover = ("`[R_*, 2π/3]` is\ncovered by hand (`Phi_pos_head_low`: `lem:phi-left` and regime (i) of "
                 "`lem:phi-right`'s\nproof, valid at `d ≥ 10`); the panels cover `[R_s, B]` with "
                 "`R_s ≤ 2π/3` (`twoThirdsGuard`).")
    else:
        cover = ("`[π/2, 2π/3]` is\ncovered by hand (`Phi_pos_head_high`: regime (i) of `lem:phi-right`'s "
                 "proof, valid at\n`d ≥ 10`); the panels cover `[R_s, B]` with `R_s ≤ 2π/3` "
                 "(`twoThirdsGuard`).")
    npan = sum(hi - lo for (k, lo, hi) in pl["blocks"])
    ndecl = sum(len(pc) for (_, _, pc) in blocks)
    L.append(f"""/-!
# The kernel-checked certificate: {title}

STATUS: GENERATED-ARTIFACT — GENERATED by `gen_phi_alld.py` (CONTENT-HASH {h}; plan made by
`{pl["generator_hash"]}`); regenerate with `python3 -u lean/cert-gen-phi/gen_phi_alld.py emit {d}`,
do not edit. Consumed form:
`0 < Φ_d`. {cover}
The panel checker is `Cert1D.checkPhiRange` (`Φ_d = A − I`, both monotone in `R`, in closed form
by `lem:phi-closed`); a panel `[a, b]` is certified when the lower end of the enclosure of
`A(a) − I(b)` is positive.

Scale `2^{p}`, `m = {m}` term pairs, `sin` with two halvings. {npan} panels in {len(pl["blocks"])}
blocks of widths `2^-k`, {ndecl} `checkPhiRange` declarations of at most {pl["nmax"]} panels.
`R_max = {pl["Rmax"]}` (rad) `≤ π + g_hi/2 − r₀ = {pl["Rend"]} ≤ B/2^{p}` by `endGuard` at scale
`2^{pl["pe"]}` (`m = {pl["me"]}`, `γ₀ ∈ [g_lo, g_hi]`, `C_d(r₀) ≤ {pl["mst"]} C_d(g_lo/2)`). Planned least
panel bound `{pl["min_lb"]}`, least ratio of panel bound to `Φ_d` at the panel's left end
`{pl["min_ratio"]}` (mpmath model of the checker's quantity).

Deliverable: `pos`, `{"Phi_cert_low" if low else "Phi_cert_high"}` at `d = {d}`.
-/
""")
    L.append("-- `decide +kernel` on the guards and on each panel tree runs past the default heartbeat")
    L.append("-- budget.")
    L.append("set_option maxHeartbeats 0\n")
    L.append("open Real Sausage Sausage.Cert Sausage.Cert.DI Sausage.Cert1D Sausage.AllD.PhiCert\n")
    L.append(f"namespace {ns}\n")
    L.append(f"/-- `K_{{{d}}}` at scale `2^{p}`: a literal superset of `KgenDI {p} {d}` (`K_incl`). -/")
    L.append(f"def KL : DI := ⟨{pl['klo']}, {pl['khi']}⟩\n")
    L.append(f"theorem K_incl : inclDI (KgenDI {p} {d}) KL = true := by decide +kernel\n")
    if kind == "lowfull":
        L.append(f"theorem start : phiStartGuard {p} {m} {A0} = true := by decide +kernel\n")
    else:
        L.append(f"theorem start : twoThirdsGuard {p} {A0} = true := by decide +kernel\n")
    L.append(f"theorem endg : endGuard {pl['pe']} {pl['me']} {d} {pl['mst']}")
    L.append(f"    {pl['glo']}")
    L.append(f"    {pl['ghi']}")
    L.append(f"    {pl['r0']}")
    L.append(f"    {p} {B} = true := by")
    L.append("  decide +kernel\n")
    L.append(f"theorem hK : Mem {p} KL (Sausage.K {d}) :=")
    L.append(f"  mem_of_inclDI (mem_KgenDI {p} (by norm_num)) K_incl\n")
    L.append(f"theorem hT : T {d} ≤ √2 ^ {d} := (T_lt_sqrt_two_pow (by norm_num)).le\n")
    # one checkPhiRange declaration per piece; each piece is turned into an interval of R
    # (phi_block_int) and joined to the cover so far (phi_join), so every item has a fixed shape
    pieces = [(name, W, a, b) for (bn, W, pc) in blocks for (name, a, b) in pc]
    prev, acc = A0, None
    for (name, W, a, b) in pieces:
        A, Bp = a * W, b * W
        L.append(f"theorem {name} : checkPhiRange {p} {m} {d} KL {W} {FUEL} {a} {b} = true := by")
        L.append("  decide +kernel\n")
        L.append(f"theorem c_{name} : ∀ R : ℝ, ({A} : ℝ) / 2 ^ {p} ≤ R →")
        L.append(f"    R ≤ ({Bp} : ℝ) / 2 ^ {p} → 0 < Phi {d} R :=")
        L.append(f"  phi_block_int (by norm_num) hK hT (by norm_num) (by norm_num)")
        L.append(f"    (checkPhiRange_sound {FUEL} {a} {b} {name}) (by norm_num) (by norm_num)\n")
        assert A == prev
        if acc is None:
            acc = f"c_{name}"
        else:
            L.append(f"theorem u_{name} : ∀ R : ℝ, ({A0} : ℝ) / 2 ^ {p} ≤ R →")
            L.append(f"    R ≤ ({Bp} : ℝ) / 2 ^ {p} → 0 < Phi {d} R :=")
            L.append(f"  phi_join {acc} c_{name}\n")
            acc = f"u_{name}"
        prev = Bp
    assert prev == B
    L.append(f"/-- The panels: `0 < Φ_{{{d}}}` on `[R_s, B] / 2^{p}`. -/")
    L.append(f"theorem panels : ∀ R : ℝ, ({A0} : ℝ) / 2 ^ {p} ≤ R →")
    L.append(f"    R ≤ ({B} : ℝ) / 2 ^ {p} → 0 < Phi {d} R :=")
    L.append(f"  {acc}\n")
    if low:
        L.append(f"/-- **`lem:phi-cert` (a) at `d = {d}`**, consumed form (`AllD.Phi_cert_low` at")
        L.append(f"`d = {d}`). -/")
        L.append("theorem pos {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)")
        L.append(f"    (h2 : R ≤ Rmax {d} (mstar {d}) gamma0) : 0 < Phi {d} R := by")
        L.append(f"  have hm : mstar {d} = {pl['mst']} := by decide")
        L.append("  rw [hm] at h2")
    else:
        L.append(f"/-- **`lem:phi-cert` (b) at `d = {d}`**, consumed form (`AllD.Phi_cert_high` at")
        L.append(f"`d = {d}`). -/")
        L.append("theorem pos {R : ℝ} (h1 : π / 2 ≤ R)")
        L.append(f"    (h2 : R ≤ Rmax {d} ({d} + 1) gamma0) : 0 < Phi {d} R := by")
    L.append("  have hB := h2.trans (endGuard_sound (by norm_num) endg)")
    if kind == "lowfull":
        L.append("  exact panels R ((phiStartGuard_sound start).trans h1) hB")
    else:
        L.append("  rcases le_total R (2 * π / 3) with h | h")
        head = "Phi_pos_head_low" if low else "Phi_pos_head_high"
        L.append(f"  · exact {head} (by norm_num) h1 h")
        L.append("  · exact panels R ((twoThirdsGuard_sound start).trans h) hB")
    L.append("")
    if low:
        L.append(f"/-- Shape identity with `AllD.Phi_cert_low` at `d = {d}`. -/")
        L.append(f"example : ∀ {{R : ℝ}} (_ : Real.arccos (tHole 2) ≤ R)")
        L.append(f"    (_ : R ≤ Rmax {d} (mstar {d}) gamma0),")
        L.append(f"    0 < Phi {d} R := @pos\n")
    else:
        L.append(f"/-- Shape identity with `AllD.Phi_cert_high` at `d = {d}`. -/")
        L.append(f"example : ∀ {{R : ℝ}} (_ : π / 2 ≤ R) (_ : R ≤ Rmax {d} ({d} + 1) gamma0),")
        L.append(f"    0 < Phi {d} R := @pos\n")
    L.append(f"end {ns}")
    return "\n".join(L) + "\n"


def emit_assemble(kind, h):
    if kind == "low":
        ds = list(LOW)
        imps = ["SausageLean.Cert1D.PhiCert5", "SausageLean.Cert1D.PhiCert6",
                "SausageLean.Cert1D.PhiCert7"] + [f"PhiLow.D{d}" for d in ds]
    else:
        ds = list(HIGH)
        imps = ["SausageLean.AllD.PhiRChecks"] + [f"PhiHigh.D{d}" for d in ds]
    L = [f"import {i}" for i in imps] + [""]
    if kind == "low":
        L.append(f"""/-!
# `lem:phi-cert` (a), consumed form, at every integer `d ∈ [5, 41]`

STATUS: GENERATED-ARTIFACT — GENERATED by `gen_phi_alld.py` (CONTENT-HASH {h}); regenerate with
`python3 -u lean/cert-gen-phi/gen_phi_alld.py assemble`, do not edit. The dispatch over `d` of the
per-`d` certificates:
`d = 5, 6, 7` from `Cert1D` (`Phi_pos_five`, `_six`, `_seven`), `d ∈ [8, 41]` from
`PhiLow.D<d>`. `Phi_cert_low_aux` has the statement of the `sorry` `AllD.Phi_cert_low`.
-/
""")
    else:
        L.append(f"""/-!
# `lem:phi-cert` (b), consumed form, at every integer `d ∈ [42, Dphi − 1] = [42, 129]`

STATUS: GENERATED-ARTIFACT — GENERATED by `gen_phi_alld.py` (CONTENT-HASH {h}); regenerate with
`python3 -u lean/cert-gen-phi/gen_phi_alld.py assemble`, do not edit. The dispatch over `d` of the
per-`d` certificates `PhiHigh.D<d>`. `Phi_cert_high_aux` has the statement of the `sorry` `AllD.Phi_cert_high`.
-/
""")
    L.append("open Real Sausage\n")
    L.append("namespace Sausage.AllD.PhiCert\n")
    if kind == "low":
        L.append("/-- **`lem:phi-cert` (a)**, consumed form: `Φ_d > 0` on `[R_*, R_max(m*_d, γ₀)]`, "
                 "every integer `d ∈ [5, 41]`. -/")
        L.append("theorem Phi_cert_low_aux {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 41) {R : ℝ}")
        L.append("    (h1 : Real.arccos (tHole 2) ≤ R) (h2 : R ≤ Rmax d (mstar d) gamma0) : 0 < Phi d R := by")
        L.append("  interval_cases d")
        L.append("  · exact Sausage.Cert1D.Phi_pos_five h1 h2")
        L.append("  · exact Sausage.Cert1D.Phi_pos_six h1 h2")
        L.append("  · exact Sausage.Cert1D.Phi_pos_seven h1 h2")
        for d in ds:
            L.append(f"  · exact Low.D{d}.pos h1 h2")
    else:
        L.append("/-- **`lem:phi-cert` (b)**, consumed form: `Φ_d > 0` on `[π/2, R_max(d + 1, γ₀)]`, "
                 "every integer `d ∈ [42, Dphi − 1]`. -/")
        L.append("theorem Phi_cert_high_aux {d : ℕ} (hd : 42 ≤ d) (hd' : d < Dphi) {R : ℝ} (h1 : π / 2 ≤ R)")
        L.append("    (h2 : R ≤ Rmax d (d + 1) gamma0) : 0 < Phi d R := by")
        L.append("  have hd'' : d < 130 := by simpa [Dphi] using hd'")
        L.append("  interval_cases d")
        for d in ds:
            L.append(f"  · exact High.D{d}.pos h1 h2")
    L.append("\nend Sausage.AllD.PhiCert")
    return "\n".join(L) + "\n"


def native_file(pl):
    """#eval of the guards, K_incl and the declarations holding the four tightest planned panels
    plus the first and last declaration (the extreme blocks): the checker run natively on its own
    inputs before any kernel time is spent."""
    d, p, m = pl["d"], pl["p"], pl["m"]
    blocks = decls_of(pl)
    want = set()
    for (i, k, _) in pl["tight"]:
        j = i >> (KMAX - k)
        for (bn, W, pieces) in blocks:
            if pl["blocks"][bn - 1][0] != k:
                continue
            for (name, a, b) in pieces:
                if a <= j < b:
                    want.add(name)
    allp = [(bn, W, x) for (bn, W, pieces) in blocks for x in pieces]
    want.add(allp[0][2][0])
    want.add(allp[-1][2][0])
    A0 = pl["blocks"][0][1] * 2 ** (p - pl["blocks"][0][0])
    L = ["import SausageLean.AllD.PhiCertK",
         "open Sausage.Cert Sausage.Cert.DI Sausage.Cert1D Sausage.AllD.PhiCert", ""]
    kl = f"(⟨{pl['klo']}, {pl['khi']}⟩ : DI)"
    L.append(f'#eval s!"NATIVE d={d} K_incl {{inclDI (KgenDI {p} {d}) {kl}}}"')
    B = pl["blocks"][-1][2] * 2 ** (p - pl["blocks"][-1][0])
    if pl["kind"] == "lowfull":
        L.append(f'#eval s!"NATIVE d={d} start {{phiStartGuard {p} {m} {A0}}}"')
    else:
        L.append(f'#eval s!"NATIVE d={d} start {{twoThirdsGuard {p} {A0}}}"')
    L.append(f'#eval s!"NATIVE d={d} endg {{endGuard {pl["pe"]} {pl["me"]} {d} {pl["mst"]} {pl["glo"]} {pl["ghi"]} {pl["r0"]} {p} {B}}}"')
    for (bn, W, (name, a, b)) in allp:
        if name in want:
            L.append(f'#eval s!"NATIVE d={d} {name} {{checkPhiRange {p} {m} {d} {kl} {W} {FUEL} {a} {b}}}"')
    return "\n".join(L) + "\n", len(want)


def plants_file(ds):
    """Orientation gate (rule 19) for the native pre-check: per d, three inputs whose verdict MUST be
    false -- a panel [0.8, 2.6] (A(a) ~ 0, I(b) >> 0, so the panel bound is negative), the end guard
    with m = 1 (C_d(r0) <= C_d(g_lo/2) is false for r0 > g_lo/2), and K_incl against K_{d+1}."""
    L = ["import SausageLean.AllD.PhiCertK",
         "open Sausage.Cert Sausage.Cert.DI Sausage.Cert1D Sausage.AllD.PhiCert", ""]
    for d in ds:
        pl = load(d)
        p, m = pl["p"], pl["m"]
        kl = f"(⟨{pl['klo']}, {pl['khi']}⟩ : DI)"
        B = pl["blocks"][-1][2] * 2 ** (p - pl["blocks"][-1][0])
        ra, rb = int(mp.floor(mp.mpf("0.8") * 2 ** p)), int(mp.floor(mp.mpf("2.6") * 2 ** p))
        L.append(f'#eval s!"PLANT d={d} panel {{checkPhiPanel {p} {m} {d} {kl} {ra} {rb}}}"')
        L.append(f'#eval s!"PLANT d={d} endg {{endGuard {pl["pe"]} {pl["me"]} {d} 1 {pl["glo"]} {pl["ghi"]} {pl["r0"]} {p} {B}}}"')
        L.append(f'#eval s!"PLANT d={d} K_incl {{inclDI (KgenDI {p} {d + 1}) {kl}}}"')
    return "\n".join(L) + "\n"


def parse_ds(args):
    out = []
    for a in args:
        if a == "low":
            out += list(LOW)
        elif a == "high":
            out += list(HIGH)
        elif "-" in a:
            x, y = a.split("-")
            out += list(range(int(x), int(y) + 1))
        else:
            out.append(int(a))
    for d in out:
        if d not in LOW and d not in HIGH:
            raise SystemExit(f"d = {d} outside [8, 129]")
    return out


def load(d):
    with open(os.path.join(PLANS, f"D{d}.json")) as f:
        return json.load(f)


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    cmd, rest = sys.argv[1], sys.argv[2:]
    h = content_hash()
    if cmd == "plan":
        os.makedirs(PLANS, exist_ok=True)
        for d in parse_ds(rest):
            pl = plan(d)
            with open(os.path.join(PLANS, f"D{d}.json"), "w") as f:
                json.dump(pl, f, indent=1)
            print(f"planned d={d} p={pl['p']} m={pl['m']} panels={pl['panels']} "
                  f"blocks={len(pl['blocks'])} min_ratio={pl['min_ratio']} min_phi={pl['min_phi']}",
                  flush=True)
    elif cmd == "emit":
        for d in parse_ds(rest):
            pl = load(d)
            if pl["generator_hash"] != h:
                print(f"WARNING d={d}: plan made by generator {pl['generator_hash']}, now {h}")
            sub = "PhiHigh" if pl["kind"] == "high" else "PhiLow"
            os.makedirs(os.path.join(ROWS, sub), exist_ok=True)
            path = os.path.join(ROWS, sub, f"D{d}.lean")
            with open(path, "w") as f:
                f.write(emit(pl, h))
            print("wrote", os.path.relpath(path, HERE))
    elif cmd == "assemble":
        for kind, sub in (("low", "PhiLow"), ("high", "PhiHigh")):
            os.makedirs(os.path.join(ROWS, sub), exist_ok=True)
            path = os.path.join(ROWS, sub, "Assemble.lean")
            with open(path, "w") as f:
                f.write(emit_assemble(kind, h))
            print("wrote", os.path.relpath(path, HERE))
    elif cmd == "native":
        outdir = rest[0]
        for d in parse_ds(rest[1:]):
            s, n = native_file(load(d))
            path = os.path.join(outdir, f"native_D{d}.lean")
            with open(path, "w") as f:
                f.write(s)
            print(f"wrote {path} ({n} panel declarations + 3 guards)")
    elif cmd == "plants":
        path = os.path.join(rest[0], "plants.lean")
        with open(path, "w") as f:
            f.write(plants_file(parse_ds(rest[1:])))
        print("wrote", path)
    elif cmd == "summary":
        tot = 0
        for f in sorted(os.listdir(PLANS), key=lambda s: int(s[1:-5])):
            pl = json.load(open(os.path.join(PLANS, f)))
            nd = sum(len(pc) for (_, _, pc) in decls_of(pl))
            tot += pl["panels"]
            print(f"d={pl['d']:3d} {pl['kind']:4s} p={pl['p']} m={pl['m']} panels={pl['panels']:4d} "
                  f"decls={nd:3d} blocks={len(pl['blocks']):2d} min_ratio={pl['min_ratio']} "
                  f"min_phi={pl['min_phi']} hash={pl['generator_hash']}")
        print(f"total panels {tot}")
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
