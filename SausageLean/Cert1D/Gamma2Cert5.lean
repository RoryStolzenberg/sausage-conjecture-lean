import SausageLean.Cert1D.Gamma2Gen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Γ₂ > 0` on `[γ₀, 90°]` at `d = 5` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_gamma2_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `6b9f811be37c7f6a`
(sha256 of `gen_gamma2_cert.py`, 16-hex prefix; it imports no project module).
`lem:gamma2-cert` at `d = 5` in the form `AllD.pair_rung_cert` consumes, `Γ₂ > 0` (the lemma's bound
`Γ₂ ≥ 0.0671` is not stated here), through the rank-2 reduction
`𝔐({η, η′}, 2) = (K_5/π) ∫_0^{γ/2} Ĝ − γ/π` (`PairAcute.lean`) and the closed form of `Ĝ`
below `45°` (`GhatClosed.lean`); `K 5 = 16/15` (`Cert1D/KConst.lean`).

Grid (`Gamma2Gen.lean`): scale `p = 48`, `m = 2`, boxes of `2^-9` rad, `28` panels of `2^-5` rad
from `0.72266 ≤ γ₀` to `1.598 ≥ π/2`; one `decide +kernel` for the guards, one for the walk.

Cross-check against an independent record of `Γ₂` on 2° panels: the record's panel `[88°, 90°]`: `G ∈ [0.14682, 0.17318]`; this certificate's lower bound on `[87.96°, 89.75°]` is `0.12773`, below the record's upper bound (a lower bound above a certified upper bound would be the unsound sign); at `[60°, 62°]` the record has `[0.10481, 0.13378]`, this certificate `0.08589` on `[59.31°, 61.10°]`.
The certified lower bounds of `𝔐` per panel (native evaluation of the same walk) run from
`0.05108` on the first panel to `0.12856` on the last.

Deliverables at `d = 5`, in the shape `AllD.pair_rung_cert` consumes (`≥ 0`, and
strict): `pair_rung_cert_five`, `pair_rung_cert_pos_five`.
-/

open Real Sausage.Cert Sausage.Cert.DI InnerProductGeometry Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards and on the 402-box walk runs well past the default
-- heartbeat budget.
set_option maxHeartbeats 0 in
theorem gamma2five_guards : gamma2Guards 48 2 (KfiveDI 48) g2h g2n0 g2P g2N = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gamma2five_walk :
    (walk 48 2 5 (KfiveDI 48) g2h g2n0 g2P 64 0 (g2n0 + (g2N - 1) * g2P + 1) 0).2 = true := by
  decide +kernel

/-- **`lem:gamma2-cert` at `d = 5`, strict** (the consumed form `Γ₂ > 0`). -/
theorem pair_rung_cert_pos_five {η η' : E 5} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η')
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) : 0 < Mnear 5 {η, η'} 2 :=
  gamma2_cover_sound (by norm_num) (mem_KfiveDI 48) gamma2five_guards gamma2five_walk hη hη' hne h1 h2

/-- **`lem:gamma2-cert` at `d = 5`, non-strict** (`Γ₂ ≥ 0`). -/
theorem pair_rung_cert_five {η η' : E 5} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η')
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) : 0 ≤ Mnear 5 {η, η'} 2 :=
  (pair_rung_cert_pos_five hη hη' hne h1 h2).le

/-- Shape identity with `Cert1D.pair_rung_cert_le_seven` and `Cert1D.pair_rung_cert_pos_le_seven` at `d = 5`
(the binders `hd`, `hd'` instantiated). -/
example : ∀ {η η' : E 5} (_ : ‖η‖ = 1) (_ : ‖η'‖ = 1) (_ : η ≠ η') (_ : gamma0 ≤ angle η η')
    (_ : angle η η' ≤ π / 2), 0 ≤ Mnear 5 {η, η'} 2 := @pair_rung_cert_five
example : ∀ {η η' : E 5} (_ : ‖η‖ = 1) (_ : ‖η'‖ = 1) (_ : η ≠ η') (_ : gamma0 ≤ angle η η')
    (_ : angle η η' ≤ π / 2), 0 < Mnear 5 {η, η'} 2 := @pair_rung_cert_pos_five

/-- info: 'Sausage.Cert1D.pair_rung_cert_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_five

/-- info: 'Sausage.Cert1D.pair_rung_cert_pos_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_pos_five

end Sausage.Cert1D
