import SausageLean.Cert1D.Gamma3Gen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 7` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_gamma3_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `53a341e3271929fd` (sha256 of
`gen_gamma3_cert.py`, 16-hex prefix; it imports no project module). `lem:gamma3-cert` at `d = 7`,
in the consumed form `𝔐(E, 2) > 0`: `𝔐(E, 2) ≥ Σ_{i<j} F(γ_ij)` (`TripleBridge.lean`,
`Mnear_triple_ge`) and `F > 0` on `[γ₀, π]` by the walk and the obtuse range of `Gamma3Gen.lean`;
`K 7 = 32/35` (`Cert1D/KConst.lean`).

Grid: scale `2^48`, `m = 2`; acute boxes of `2^-9` rad, `109` panels of `2` boxes from
`2·185/512 ≤ γ₀` to `2·403/512 ≥ π/2`; obtuse panels of `2^-8` rad on
`[403, 805]/256 ⊇ (π/2, π]`.

Cross-check: an independent stage-1 aggregate on 2° panels gives `Σ F ≥ +0.0144` at the
clustered corner `[41.41°, 43.41°]³` at `d = 7`; this certificate's lower bound of `F` on its
first panel `[41.41°, 42.30°]` is `0.0109` per summand (native evaluation of the same walk),
consistent with `0.0048` per summand on the coarser panel. The same walk at `d = 6` and `d = 5`
FAILS at the corner (minima `−0.0066`, `−0.0255`), where the 2-D stage-2 certificates of `G3/`
take over.

Deliverable at `d = 7`: `F_pos_seven`. `Gamma3All.triple_rung_cert` (the proof of
`AllD.triple_rung_cert`) applies `triple_rung_of_F` to it.
-/

open Real Sausage.Cert Sausage.Cert.DI InnerProductGeometry Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards, the 402-box walk and the 402 obtuse panels runs well past
-- the default heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem gamma3seven_guards :
    gamma3Guards 48 2 (KsevenDI 48) 549755813888 185 2 109 1099511627776 403 805 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gamma3seven_walk :
    (walk3 48 2 7 (KsevenDI 48) 549755813888 185 2 64 0 (185 + (109 - 1) * 2 + 1) 0).2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gamma3seven_obtuse : checkObtRange 48 2 (KsevenDI 48) 1099511627776 64 403 805 = true := by
  decide +kernel

/-- `0 < F` on `[γ₀, π]` at `d = 7`. -/
theorem F_pos_seven : ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Fgam 7 γ :=
  gamma3_cover_sound (by norm_num) (mem_KsevenDI 48) gamma3seven_guards gamma3seven_walk
    gamma3seven_obtuse

end Sausage.Cert1D
