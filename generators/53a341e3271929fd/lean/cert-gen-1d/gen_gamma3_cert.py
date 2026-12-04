#!/usr/bin/env python3
"""STATUS: LIVE -- lane leancert1d, 2026-10-07.

Generator of lean/SausageLean/Cert1D/Gamma3Cert7.lean: the kernel certificate for lem:gamma3-cert
at d = 7, in the consumed form M(E, 2) > 0, through the stage-1 bound of Cert1D/TripleBridge.lean:
M(E, 2) >= sum F(gamma_ij), and F > 0 on [gamma0, pi] certified by Cert1D/Gamma3Gen.lean. The
deliverable is F_pos_seven; Gamma3All.triple_rung_cert (the proof of AllD.triple_rung_cert) applies
Cert1D.triple_rung_of_F to it at d = 7.

Grid: scale p = 48, m = 2; acute side: boxes of 2^-9 rad on [0, 402/512] (Riemann lower sum of
Ghat by the cancellation-free closed form), N = 109 panels of P = 2 boxes (2^-7 rad) from
370/512 = 0.72266 <= gamma0 to 806/512 = 1.5742 >= pi/2; obtuse side: 402 panels of 2^-8 rad from
403/256 = 1.5742 (> pi/2) to 805/256 = 3.1445 >= pi. Native pre-check (scratch g3ruler.lean):
d = 7 passes with minimal F lower bound 0.0109 at the first acute panel (the record n3r1's
+0.0144 for the SUM of three, i.e. 0.0048 per summand on 2-degree panels); d = 6 and d = 5 FAIL
at the clustered corner (4 and 18 acute panels, minima -0.0066 and -0.0255), as the record's
stage 1 does -- they need the 2-D stage 2 and are not generated.

The emitted header names this file and its CONTENT HASH (sha256 of this file, 16-hex prefix; it
imports no project module), computed at run time (rule 15).

Usage: python3 -u lean/cert-gen-1d/gen_gamma3_cert.py
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "SausageLean", "Cert1D")

P = 48
H = 2 ** 39
N0, PP, N = 185, 2, 109
WO, OLO, OHI = 2 ** 40, 403, 805

DS = {7: dict(word="seven", Kval="32/35")}


def code_hash():
    """sha256 of this file, 16-hex prefix: the generator content hash the header carries."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def gen(d):
    c = DS[d]
    w = c["word"]
    hsh = code_hash()
    return f'''import SausageLean.Cert1D.Gamma3Gen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = {d}` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_gamma3_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `{hsh}` (sha256 of
`gen_gamma3_cert.py`, 16-hex prefix; it imports no project module). `lem:gamma3-cert` at `d = {d}`,
in the consumed form `𝔐(E, 2) > 0`: `𝔐(E, 2) ≥ Σ_{{i<j}} F(γ_ij)` (`TripleBridge.lean`,
`Mnear_triple_ge`) and `F > 0` on `[γ₀, π]` by the walk and the obtuse range of `Gamma3Gen.lean`;
`K {d} = {c["Kval"]}` (`Cert1D/KConst.lean`).

Grid: scale `2^48`, `m = 2`; acute boxes of `2^-9` rad, `{N}` panels of `{PP}` boxes from
`2·{N0}/512 ≤ γ₀` to `2·{N0 + N * PP}/512 ≥ π/2`; obtuse panels of `2^-8` rad on
`[{OLO}, {OHI}]/256 ⊇ (π/2, π]`.

Cross-check: an independent stage-1 aggregate on 2° panels gives `Σ F ≥ +0.0144` at the
clustered corner `[41.41°, 43.41°]³` at `d = 7`; this certificate's lower bound of `F` on its
first panel `[41.41°, 42.30°]` is `0.0109` per summand (native evaluation of the same walk),
consistent with `0.0048` per summand on the coarser panel. The same walk at `d = 6` and `d = 5`
FAILS at the corner (minima `−0.0066`, `−0.0255`), where the 2-D stage-2 certificates of `G3/`
take over.

Deliverable at `d = {d}`: `F_pos_{w}`. `Gamma3All.triple_rung_cert` (the proof of
`AllD.triple_rung_cert`) applies `triple_rung_of_F` to it.
-/

open Real Sausage.Cert Sausage.Cert.DI InnerProductGeometry Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards, the 402-box walk and the 402 obtuse panels runs well past
-- the default heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem gamma3{w}_guards :
    gamma3Guards {P} 2 (K{w}DI {P}) {H} {N0} {PP} {N} {WO} {OLO} {OHI} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gamma3{w}_walk :
    (walk3 {P} 2 {d} (K{w}DI {P}) {H} {N0} {PP} 64 0 ({N0} + ({N} - 1) * {PP} + 1) 0).2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gamma3{w}_obtuse : checkObtRange {P} 2 (K{w}DI {P}) {WO} 64 {OLO} {OHI} = true := by
  decide +kernel

/-- `0 < F` on `[γ₀, π]` at `d = {d}`. -/
theorem F_pos_{w} : ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Fgam {d} γ :=
  gamma3_cover_sound (by norm_num) (mem_K{w}DI {P}) gamma3{w}_guards gamma3{w}_walk
    gamma3{w}_obtuse

end Sausage.Cert1D
'''


def main():
    for d in sorted(DS):
        path = os.path.join(OUT, f"Gamma3Cert{d}.lean")
        with open(path, "w") as f:
            f.write(gen(d))
        print("wrote", os.path.normpath(path))


if __name__ == "__main__":
    sys.exit(main())
