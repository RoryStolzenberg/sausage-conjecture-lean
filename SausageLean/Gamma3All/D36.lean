import SausageLean.Cert1D.Gamma3Gen
import SausageLean.Gamma3All.KWallis

/-!
# The kernel-checked certificate: `F_36 > 0` on `[γ₀, π]` (`lem:gamma3-cert` at `d = 36`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/g3all_gen.py`, do not
edit) — lane `g3all`, 2026-10-12. Generator content hash `497c2ef6e1d54efc`
(sha256 of `g3all_gen.py`, 16-hex prefix; it imports no project module).
By the bridge identity of `lem:gamma3-exact`,
`𝔐(E, 2) ≥ Σ_{i<j} F_d(γ_ij)` for three unit vectors (`Cert1D.Mnear_triple_ge`), so `F_d > 0` on
`[γ₀, π]` gives `lem:gamma3-cert` at `d = 36` in the consumed form `𝔐(E, 2) > 0`
(`Gamma3All.triple_rung_cert`). `F_d > 0` is `Cert1D.gamma3_cover_sound` applied to three kernel
checks: the guards, the acute walk and the obtuse range.

Grid (the `d = 7` certificate's, unchanged): scale `2^48`, `m = 2`; acute boxes of `2^-9` rad,
`109` panels of `2` boxes from `2·185/512 ≤ γ₀` to `2·403/512 ≥ π/2`; obtuse panels
of `2^-8` rad on `[403, 805]/256 ⊇ (π/2, π]`. `K_36` enters as the literal `Klit`, checked to
contain the Wallis enclosure `KgenDI 48 36`.
-/

open Real Sausage Sausage.Cert Sausage.Cert.DI Sausage.Cert1D Sausage.Gamma3All

namespace Sausage.Gamma3All.D36

/-- A literal enclosure of `K_36` at scale `2^48`. -/
def Klit : DI := ⟨116778509880579, 116778509880580⟩

theorem Klit_incl : inclDI (KgenDI 48 36) Klit = true := by
  decide +kernel

theorem mem_Klit : Mem 48 Klit (Sausage.K 36) :=
  mem_of_inclDI (mem_KgenDI 48 (by norm_num)) Klit_incl

set_option maxHeartbeats 0 in
theorem guards : gamma3Guards 48 2 Klit 549755813888 185 2 109 1099511627776 403 805 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem walk : (walk3 48 2 36 Klit 549755813888 185 2 64 0 (185 + (109 - 1) * 2 + 1) 0).2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem obtuse : checkObtRange 48 2 Klit 1099511627776 64 403 805 = true := by
  decide +kernel

/-- `0 < F_36` on `[γ₀, π]`. -/
theorem F_pos : ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Fgam 36 γ :=
  gamma3_cover_sound (by norm_num) mem_Klit guards walk obtuse

end Sausage.Gamma3All.D36
