import SausageLean.Cert1D.Gamma2Gen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Γ₂ > 0` on `[γ₀, 90°]` at `d = 7` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_gamma2_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `6b9f811be37c7f6a`
(sha256 of `gen_gamma2_cert.py`, 16-hex prefix; it imports no project module).
`lem:gamma2-cert` at `d = 7` in the form `AllD.pair_rung_cert` consumes, `Γ₂ > 0` (the lemma's bound
`Γ₂ ≥ 0.1199` is not stated here), through the rank-2 reduction
`𝔐({η, η′}, 2) = (K_7/π) ∫_0^{γ/2} Ĝ − γ/π` (`PairAcute.lean`) and the closed form of `Ĝ`
below `45°` (`GhatClosed.lean`); `K 7 = 32/35` (`Cert1D/KConst.lean`).

Grid (`Gamma2Gen.lean`): scale `p = 48`, `m = 2`, boxes of `2^-9` rad, `28` panels of `2^-5` rad
from `0.72266 ≤ γ₀` to `1.598 ≥ π/2`; one `decide +kernel` for the guards, one for the walk.

Cross-check against an independent record of `Γ₂` on 2° panels: the record (same layout) is the comparand; this certificate's lower bounds run from `0.09706` at `[41.41°, 43.20°]` to `0.16998` at `[89.75°, 91.54°]`.
The certified lower bounds of `𝔐` per panel (native evaluation of the same walk) run from
`0.09706` on the first panel to `0.16998` on the last.

Deliverables at `d = 7`, in the shape `AllD.pair_rung_cert` consumes (`≥ 0`, and
strict): `pair_rung_cert_seven`, `pair_rung_cert_pos_seven`.
-/

open Real Sausage.Cert Sausage.Cert.DI InnerProductGeometry Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards and on the 402-box walk runs well past the default
-- heartbeat budget.
set_option maxHeartbeats 0 in
theorem gamma2seven_guards : gamma2Guards 48 2 (KsevenDI 48) g2h g2n0 g2P g2N = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gamma2seven_walk :
    (walk 48 2 7 (KsevenDI 48) g2h g2n0 g2P 64 0 (g2n0 + (g2N - 1) * g2P + 1) 0).2 = true := by
  decide +kernel

/-- **`lem:gamma2-cert` at `d = 7`, strict** (the consumed form `Γ₂ > 0`). -/
theorem pair_rung_cert_pos_seven {η η' : E 7} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η')
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) : 0 < Mnear 7 {η, η'} 2 :=
  gamma2_cover_sound (by norm_num) (mem_KsevenDI 48) gamma2seven_guards gamma2seven_walk hη hη' hne h1 h2

/-- **`lem:gamma2-cert` at `d = 7`, non-strict** (`Γ₂ ≥ 0`). -/
theorem pair_rung_cert_seven {η η' : E 7} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η')
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) : 0 ≤ Mnear 7 {η, η'} 2 :=
  (pair_rung_cert_pos_seven hη hη' hne h1 h2).le

/-- Shape identity with `Cert1D.pair_rung_cert_le_seven` and `Cert1D.pair_rung_cert_pos_le_seven` at `d = 7`
(the binders `hd`, `hd'` instantiated). -/
example : ∀ {η η' : E 7} (_ : ‖η‖ = 1) (_ : ‖η'‖ = 1) (_ : η ≠ η') (_ : gamma0 ≤ angle η η')
    (_ : angle η η' ≤ π / 2), 0 ≤ Mnear 7 {η, η'} 2 := @pair_rung_cert_seven
example : ∀ {η η' : E 7} (_ : ‖η‖ = 1) (_ : ‖η'‖ = 1) (_ : η ≠ η') (_ : gamma0 ≤ angle η η')
    (_ : angle η η' ≤ π / 2), 0 < Mnear 7 {η, η'} 2 := @pair_rung_cert_pos_seven

/-- info: 'Sausage.Cert1D.pair_rung_cert_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_seven

/-- info: 'Sausage.Cert1D.pair_rung_cert_pos_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_pos_seven

end Sausage.Cert1D
