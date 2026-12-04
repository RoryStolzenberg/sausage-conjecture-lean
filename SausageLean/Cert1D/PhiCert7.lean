import SausageLean.Cert1D.PhiGen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Φ_7 > 0` on `[arccos t(2), R_max(m*_7, γ₀)]` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_phi_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `12628dee2e210457`
(sha256 of `gen_phi_cert.py`, 16-hex prefix; it imports no project module).
`lem:phi-cert` (a) at `d = 7` on the lemma's interval `[R_*, R_max(m*, γ₀)]`, `R_* = arccos t(2)`, in the
form `AllD.Phi_cert_low` consumes, `Φ_7 > 0` (the lemma's bound `Φ_d ≥ 0.00024` is not stated here);
`m*_7 = 39` (`mstar`), through `Φ_d = A − I` with both terms monotone in `R` and in closed
form (`PhiClosed.lean`: `capMeasure_eq_Jsin`, `phi_integral_eq`).

Grid (scale `2^48`, `m = 2`, `sin` with two halvings): `R_s = 382/256 ≤ arccos t(2)`
(`phiStartGuard`); block 1 panels of `2^-8` rad on `[382, 666]/2^8`, block 2 of `2^-11` on
`[5328, 5689]/2^11`, block 3 of `2^-14` on `[45512, 46089]/2^14 ∋ R_e`; `R_max = 2.813037678 (161.1752°)`
and `R_e = 791801862361824/2^48` with `R_max ≤ R_e` by `phiEndGuards` (`γ₀ ∈ [203431605309130, 203431605833419]/2^48`).
Each `checkPhiRange` declaration covers ≤ 120 panels (kernel state is retained per declaration).

Deliverable, in the shape of `AllD.Phi_cert_low` at `d = 7`: `Phi_pos_seven`.
-/

open Real Sausage.Cert Sausage.Cert.DI Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards and on each ≤ 120-panel tree runs well past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem phiseven_start : phiStartGuard 48 2 420013441810432 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_end : phiEndGuards 48 2 7 39 203431605309130 203431605833419 791801862361824 = true := by
  decide +kernel

theorem T_seven_le : T 7 ≤ √2 ^ 7 := by
  unfold T
  rw [div_le_iff₀ (K_pos 7)]
  linarith [K_seven_sqrt2, mul_comm (Sausage.K 7) (√2 ^ 7)]

set_option maxHeartbeats 0 in
theorem phiseven_b1_1 : checkPhiRange 48 2 7 (KsevenDI 48) 1099511627776 64 382 502 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b1_2 : checkPhiRange 48 2 7 (KsevenDI 48) 1099511627776 64 502 622 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b1_3 : checkPhiRange 48 2 7 (KsevenDI 48) 1099511627776 64 622 666 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b2_1 : checkPhiRange 48 2 7 (KsevenDI 48) 137438953472 64 5328 5448 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b2_2 : checkPhiRange 48 2 7 (KsevenDI 48) 137438953472 64 5448 5568 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b2_3 : checkPhiRange 48 2 7 (KsevenDI 48) 137438953472 64 5568 5688 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b2_4 : checkPhiRange 48 2 7 (KsevenDI 48) 137438953472 64 5688 5689 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b3_1 : checkPhiRange 48 2 7 (KsevenDI 48) 17179869184 64 45512 45632 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b3_2 : checkPhiRange 48 2 7 (KsevenDI 48) 17179869184 64 45632 45752 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b3_3 : checkPhiRange 48 2 7 (KsevenDI 48) 17179869184 64 45752 45872 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b3_4 : checkPhiRange 48 2 7 (KsevenDI 48) 17179869184 64 45872 45992 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phiseven_b3_5 : checkPhiRange 48 2 7 (KsevenDI 48) 17179869184 64 45992 46089 = true := by
  decide +kernel

theorem phiseven_block1 : ∀ i : ℕ, 382 ≤ i → i < 666 →
    checkPhiPanel 48 2 7 (KsevenDI 48) (i * 1099511627776) ((i + 1) * 1099511627776) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 502 with h | h
  · exact checkPhiRange_sound 64 382 502 phiseven_b1_1 i (by omega) h
  rcases Nat.lt_or_ge i 622 with h | h
  · exact checkPhiRange_sound 64 502 622 phiseven_b1_2 i (by omega) h
  · exact checkPhiRange_sound 64 622 666 phiseven_b1_3 i (by omega) h2

theorem phiseven_block2 : ∀ i : ℕ, 5328 ≤ i → i < 5689 →
    checkPhiPanel 48 2 7 (KsevenDI 48) (i * 137438953472) ((i + 1) * 137438953472) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 5448 with h | h
  · exact checkPhiRange_sound 64 5328 5448 phiseven_b2_1 i (by omega) h
  rcases Nat.lt_or_ge i 5568 with h | h
  · exact checkPhiRange_sound 64 5448 5568 phiseven_b2_2 i (by omega) h
  rcases Nat.lt_or_ge i 5688 with h | h
  · exact checkPhiRange_sound 64 5568 5688 phiseven_b2_3 i (by omega) h
  · exact checkPhiRange_sound 64 5688 5689 phiseven_b2_4 i (by omega) h2

theorem phiseven_block3 : ∀ i : ℕ, 45512 ≤ i → i < 46089 →
    checkPhiPanel 48 2 7 (KsevenDI 48) (i * 17179869184) ((i + 1) * 17179869184) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 45632 with h | h
  · exact checkPhiRange_sound 64 45512 45632 phiseven_b3_1 i (by omega) h
  rcases Nat.lt_or_ge i 45752 with h | h
  · exact checkPhiRange_sound 64 45632 45752 phiseven_b3_2 i (by omega) h
  rcases Nat.lt_or_ge i 45872 with h | h
  · exact checkPhiRange_sound 64 45752 45872 phiseven_b3_3 i (by omega) h
  rcases Nat.lt_or_ge i 45992 with h | h
  · exact checkPhiRange_sound 64 45872 45992 phiseven_b3_4 i (by omega) h
  · exact checkPhiRange_sound 64 45992 46089 phiseven_b3_5 i (by omega) h2

/-- **`lem:phi-cert` (a) at `d = 7`**, consumed form `Φ_7 > 0` (`AllD.Phi_cert_low` at `d = 7`). -/
theorem Phi_pos_seven {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)
    (h2 : R ≤ Rmax 7 (mstar 7) gamma0) : 0 < Phi 7 R := by
  have hd : (3 : ℕ) ≤ 7 := by norm_num
  have hm : mstar 7 = 39 := by decide
  rw [hm] at h2
  have hs := phiStartGuard_sound phiseven_start
  have he := phiEndGuards_sound (by norm_num) phiseven_end
  have hR1 : ((382 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48 ≤ R := by
    refine le_trans (le_of_eq ?_) (hs.trans h1)
    norm_num
  have hR2 : R ≤ ((46089 : ℕ) : ℝ) * ((17179869184 : Int) : ℝ) / 2 ^ 48 := by
    refine (h2.trans he).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  have hb1 : ((666 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48 =
      ((5328 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48 := by norm_num
  have hb2 : ((5689 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48 =
      ((45512 : ℕ) : ℝ) * ((17179869184 : Int) : ℝ) / 2 ^ 48 := by norm_num
  rcases le_or_gt R (((666 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48) with hc1 | hc1
  · exact phi_block_sound hd (mem_KsevenDI 48) T_seven_le (by norm_num) (by norm_num)
      phiseven_block1 R hR1 hc1
  rcases le_or_gt R (((5689 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48) with hc2 | hc2
  · exact phi_block_sound hd (mem_KsevenDI 48) T_seven_le (by norm_num) (by norm_num)
      phiseven_block2 R (by rw [← hb1]; exact hc1.le) hc2
  · exact phi_block_sound hd (mem_KsevenDI 48) T_seven_le (by norm_num) (by norm_num)
      phiseven_block3 R (by rw [← hb2]; exact hc2.le) hR2

/-- Shape identity with `AllD.Phi_cert_low` at `d = 7` (the binders `hd`, `hd'` instantiated). -/
example : ∀ {R : ℝ} (_ : Real.arccos (tHole 2) ≤ R) (_ : R ≤ Rmax 7 (mstar 7) gamma0),
    0 < Phi 7 R := @Phi_pos_seven

/-- info: 'Sausage.Cert1D.Phi_pos_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_pos_seven

end Sausage.Cert1D
