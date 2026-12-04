import SausageLean.Cert1D.PhiGen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Φ_6 > 0` on `[arccos t(2), R_max(m*_6, γ₀)]` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_phi_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `12628dee2e210457`
(sha256 of `gen_phi_cert.py`, 16-hex prefix; it imports no project module).
`lem:phi-cert` (a) at `d = 6` on the lemma's interval `[R_*, R_max(m*, γ₀)]`, `R_* = arccos t(2)`, in the
form `AllD.Phi_cert_low` consumes, `Φ_6 > 0` (the lemma's bound `Φ_d ≥ 0.00024` is not stated here);
`m*_6 = 39` (`mstar`), through `Φ_d = A − I` with both terms monotone in `R` and in closed
form (`PhiClosed.lean`: `capMeasure_eq_Jsin`, `phi_integral_eq`).

Grid (scale `2^48`, `m = 2`, `sin` with two halvings): `R_s = 382/256 ≤ arccos t(2)`
(`phiStartGuard`); block 1 panels of `2^-8` rad on `[382, 641]/2^8`, block 2 of `2^-11` on
`[5128, 5488]/2^11`, block 3 of `2^-14` on `[43904, 44483]/2^14 ∋ R_e`; `R_max = 2.715006359 (155.5584°)`
and `R_e = 764208499115342/2^48` with `R_max ≤ R_e` by `phiEndGuards` (`γ₀ ∈ [203431605309130, 203431605833419]/2^48`).
Each `checkPhiRange` declaration covers ≤ 120 panels (kernel state is retained per declaration).

Deliverable, in the shape of `AllD.Phi_cert_low` at `d = 6`: `Phi_pos_six`.
-/

open Real Sausage.Cert Sausage.Cert.DI Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards and on each ≤ 120-panel tree runs well past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem phisix_start : phiStartGuard 48 2 420013441810432 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_end : phiEndGuards 48 2 6 39 203431605309130 203431605833419 764208499115342 = true := by
  decide +kernel

theorem T_six_le : T 6 ≤ √2 ^ 6 := by
  unfold T
  rw [div_le_iff₀ (K_pos 6)]
  linarith [K_six_sqrt2, mul_comm (Sausage.K 6) (√2 ^ 6)]

set_option maxHeartbeats 0 in
theorem phisix_b1_1 : checkPhiRange 48 2 6 (KsixDI 48) 1099511627776 64 382 502 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b1_2 : checkPhiRange 48 2 6 (KsixDI 48) 1099511627776 64 502 622 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b1_3 : checkPhiRange 48 2 6 (KsixDI 48) 1099511627776 64 622 641 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b2_1 : checkPhiRange 48 2 6 (KsixDI 48) 137438953472 64 5128 5248 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b2_2 : checkPhiRange 48 2 6 (KsixDI 48) 137438953472 64 5248 5368 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b2_3 : checkPhiRange 48 2 6 (KsixDI 48) 137438953472 64 5368 5488 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b3_1 : checkPhiRange 48 2 6 (KsixDI 48) 17179869184 64 43904 44024 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b3_2 : checkPhiRange 48 2 6 (KsixDI 48) 17179869184 64 44024 44144 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b3_3 : checkPhiRange 48 2 6 (KsixDI 48) 17179869184 64 44144 44264 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b3_4 : checkPhiRange 48 2 6 (KsixDI 48) 17179869184 64 44264 44384 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phisix_b3_5 : checkPhiRange 48 2 6 (KsixDI 48) 17179869184 64 44384 44483 = true := by
  decide +kernel

theorem phisix_block1 : ∀ i : ℕ, 382 ≤ i → i < 641 →
    checkPhiPanel 48 2 6 (KsixDI 48) (i * 1099511627776) ((i + 1) * 1099511627776) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 502 with h | h
  · exact checkPhiRange_sound 64 382 502 phisix_b1_1 i (by omega) h
  rcases Nat.lt_or_ge i 622 with h | h
  · exact checkPhiRange_sound 64 502 622 phisix_b1_2 i (by omega) h
  · exact checkPhiRange_sound 64 622 641 phisix_b1_3 i (by omega) h2

theorem phisix_block2 : ∀ i : ℕ, 5128 ≤ i → i < 5488 →
    checkPhiPanel 48 2 6 (KsixDI 48) (i * 137438953472) ((i + 1) * 137438953472) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 5248 with h | h
  · exact checkPhiRange_sound 64 5128 5248 phisix_b2_1 i (by omega) h
  rcases Nat.lt_or_ge i 5368 with h | h
  · exact checkPhiRange_sound 64 5248 5368 phisix_b2_2 i (by omega) h
  · exact checkPhiRange_sound 64 5368 5488 phisix_b2_3 i (by omega) h2

theorem phisix_block3 : ∀ i : ℕ, 43904 ≤ i → i < 44483 →
    checkPhiPanel 48 2 6 (KsixDI 48) (i * 17179869184) ((i + 1) * 17179869184) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 44024 with h | h
  · exact checkPhiRange_sound 64 43904 44024 phisix_b3_1 i (by omega) h
  rcases Nat.lt_or_ge i 44144 with h | h
  · exact checkPhiRange_sound 64 44024 44144 phisix_b3_2 i (by omega) h
  rcases Nat.lt_or_ge i 44264 with h | h
  · exact checkPhiRange_sound 64 44144 44264 phisix_b3_3 i (by omega) h
  rcases Nat.lt_or_ge i 44384 with h | h
  · exact checkPhiRange_sound 64 44264 44384 phisix_b3_4 i (by omega) h
  · exact checkPhiRange_sound 64 44384 44483 phisix_b3_5 i (by omega) h2

/-- **`lem:phi-cert` (a) at `d = 6`**, consumed form `Φ_6 > 0` (`AllD.Phi_cert_low` at `d = 6`). -/
theorem Phi_pos_six {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)
    (h2 : R ≤ Rmax 6 (mstar 6) gamma0) : 0 < Phi 6 R := by
  have hd : (3 : ℕ) ≤ 6 := by norm_num
  have hm : mstar 6 = 39 := by decide
  rw [hm] at h2
  have hs := phiStartGuard_sound phisix_start
  have he := phiEndGuards_sound (by norm_num) phisix_end
  have hR1 : ((382 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48 ≤ R := by
    refine le_trans (le_of_eq ?_) (hs.trans h1)
    norm_num
  have hR2 : R ≤ ((44483 : ℕ) : ℝ) * ((17179869184 : Int) : ℝ) / 2 ^ 48 := by
    refine (h2.trans he).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  have hb1 : ((641 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48 =
      ((5128 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48 := by norm_num
  have hb2 : ((5488 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48 =
      ((43904 : ℕ) : ℝ) * ((17179869184 : Int) : ℝ) / 2 ^ 48 := by norm_num
  rcases le_or_gt R (((641 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48) with hc1 | hc1
  · exact phi_block_sound hd (mem_KsixDI 48) T_six_le (by norm_num) (by norm_num)
      phisix_block1 R hR1 hc1
  rcases le_or_gt R (((5488 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48) with hc2 | hc2
  · exact phi_block_sound hd (mem_KsixDI 48) T_six_le (by norm_num) (by norm_num)
      phisix_block2 R (by rw [← hb1]; exact hc1.le) hc2
  · exact phi_block_sound hd (mem_KsixDI 48) T_six_le (by norm_num) (by norm_num)
      phisix_block3 R (by rw [← hb2]; exact hc2.le) hR2

/-- Shape identity with `AllD.Phi_cert_low` at `d = 6` (the binders `hd`, `hd'` instantiated). -/
example : ∀ {R : ℝ} (_ : Real.arccos (tHole 2) ≤ R) (_ : R ≤ Rmax 6 (mstar 6) gamma0),
    0 < Phi 6 R := @Phi_pos_six

/-- info: 'Sausage.Cert1D.Phi_pos_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_pos_six

end Sausage.Cert1D
