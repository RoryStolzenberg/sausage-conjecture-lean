import SausageLean.Cert1D.PhiGen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Φ_5 > 0` on `[arccos t(2), R_max(m*_5, γ₀)]` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_phi_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `12628dee2e210457`
(sha256 of `gen_phi_cert.py`, 16-hex prefix; it imports no project module).
`lem:phi-cert` (a) at `d = 5` on the lemma's interval `[R_*, R_max(m*, γ₀)]`, `R_* = arccos t(2)`, in the
form `AllD.Phi_cert_low` consumes, `Φ_5 > 0` (the lemma's bound `Φ_d ≥ 0.00024` is not stated here);
`m*_5 = 36` (`mstar`), through `Φ_d = A − I` with both terms monotone in `R` and in closed
form (`PhiClosed.lean`: `capMeasure_eq_Jsin`, `phi_integral_eq`).

Grid (scale `2^48`, `m = 2`, `sin` with two halvings): `R_s = 382/256 ≤ arccos t(2)`
(`phiStartGuard`); block 1 panels of `2^-8` rad on `[382, 601]/2^8`, block 2 of `2^-11` on
`[4808, 5170]/2^11`, block 3 of `2^-14` on `[41360, 41940]/2^14 ∋ R_e`; `R_max = 2.559800456 (146.6658°)`
and `R_e = 720521921208981/2^48` with `R_max ≤ R_e` by `phiEndGuards` (`γ₀ ∈ [203431605309130, 203431605833419]/2^48`).
Each `checkPhiRange` declaration covers ≤ 120 panels (kernel state is retained per declaration).

Deliverable, in the shape of `AllD.Phi_cert_low` at `d = 5`: `Phi_pos_five`.
-/

open Real Sausage.Cert Sausage.Cert.DI Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards and on each ≤ 120-panel tree runs well past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem phifive_start : phiStartGuard 48 2 420013441810432 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_end : phiEndGuards 48 2 5 36 203431605309130 203431605833419 720521921208981 = true := by
  decide +kernel

theorem T_five_le : T 5 ≤ √2 ^ 5 := by
  unfold T
  rw [div_le_iff₀ (K_pos 5)]
  linarith [K_five_sqrt2, mul_comm (Sausage.K 5) (√2 ^ 5)]

set_option maxHeartbeats 0 in
theorem phifive_b1_1 : checkPhiRange 48 2 5 (KfiveDI 48) 1099511627776 64 382 502 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b1_2 : checkPhiRange 48 2 5 (KfiveDI 48) 1099511627776 64 502 601 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b2_1 : checkPhiRange 48 2 5 (KfiveDI 48) 137438953472 64 4808 4928 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b2_2 : checkPhiRange 48 2 5 (KfiveDI 48) 137438953472 64 4928 5048 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b2_3 : checkPhiRange 48 2 5 (KfiveDI 48) 137438953472 64 5048 5168 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b2_4 : checkPhiRange 48 2 5 (KfiveDI 48) 137438953472 64 5168 5170 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b3_1 : checkPhiRange 48 2 5 (KfiveDI 48) 17179869184 64 41360 41480 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b3_2 : checkPhiRange 48 2 5 (KfiveDI 48) 17179869184 64 41480 41600 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b3_3 : checkPhiRange 48 2 5 (KfiveDI 48) 17179869184 64 41600 41720 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b3_4 : checkPhiRange 48 2 5 (KfiveDI 48) 17179869184 64 41720 41840 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem phifive_b3_5 : checkPhiRange 48 2 5 (KfiveDI 48) 17179869184 64 41840 41940 = true := by
  decide +kernel

theorem phifive_block1 : ∀ i : ℕ, 382 ≤ i → i < 601 →
    checkPhiPanel 48 2 5 (KfiveDI 48) (i * 1099511627776) ((i + 1) * 1099511627776) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 502 with h | h
  · exact checkPhiRange_sound 64 382 502 phifive_b1_1 i (by omega) h
  · exact checkPhiRange_sound 64 502 601 phifive_b1_2 i (by omega) h2

theorem phifive_block2 : ∀ i : ℕ, 4808 ≤ i → i < 5170 →
    checkPhiPanel 48 2 5 (KfiveDI 48) (i * 137438953472) ((i + 1) * 137438953472) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 4928 with h | h
  · exact checkPhiRange_sound 64 4808 4928 phifive_b2_1 i (by omega) h
  rcases Nat.lt_or_ge i 5048 with h | h
  · exact checkPhiRange_sound 64 4928 5048 phifive_b2_2 i (by omega) h
  rcases Nat.lt_or_ge i 5168 with h | h
  · exact checkPhiRange_sound 64 5048 5168 phifive_b2_3 i (by omega) h
  · exact checkPhiRange_sound 64 5168 5170 phifive_b2_4 i (by omega) h2

theorem phifive_block3 : ∀ i : ℕ, 41360 ≤ i → i < 41940 →
    checkPhiPanel 48 2 5 (KfiveDI 48) (i * 17179869184) ((i + 1) * 17179869184) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 41480 with h | h
  · exact checkPhiRange_sound 64 41360 41480 phifive_b3_1 i (by omega) h
  rcases Nat.lt_or_ge i 41600 with h | h
  · exact checkPhiRange_sound 64 41480 41600 phifive_b3_2 i (by omega) h
  rcases Nat.lt_or_ge i 41720 with h | h
  · exact checkPhiRange_sound 64 41600 41720 phifive_b3_3 i (by omega) h
  rcases Nat.lt_or_ge i 41840 with h | h
  · exact checkPhiRange_sound 64 41720 41840 phifive_b3_4 i (by omega) h
  · exact checkPhiRange_sound 64 41840 41940 phifive_b3_5 i (by omega) h2

/-- **`lem:phi-cert` (a) at `d = 5`**, consumed form `Φ_5 > 0` (`AllD.Phi_cert_low` at `d = 5`). -/
theorem Phi_pos_five {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)
    (h2 : R ≤ Rmax 5 (mstar 5) gamma0) : 0 < Phi 5 R := by
  have hd : (3 : ℕ) ≤ 5 := by norm_num
  have hm : mstar 5 = 36 := by decide
  rw [hm] at h2
  have hs := phiStartGuard_sound phifive_start
  have he := phiEndGuards_sound (by norm_num) phifive_end
  have hR1 : ((382 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48 ≤ R := by
    refine le_trans (le_of_eq ?_) (hs.trans h1)
    norm_num
  have hR2 : R ≤ ((41940 : ℕ) : ℝ) * ((17179869184 : Int) : ℝ) / 2 ^ 48 := by
    refine (h2.trans he).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  have hb1 : ((601 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48 =
      ((4808 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48 := by norm_num
  have hb2 : ((5170 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48 =
      ((41360 : ℕ) : ℝ) * ((17179869184 : Int) : ℝ) / 2 ^ 48 := by norm_num
  rcases le_or_gt R (((601 : ℕ) : ℝ) * ((1099511627776 : Int) : ℝ) / 2 ^ 48) with hc1 | hc1
  · exact phi_block_sound hd (mem_KfiveDI 48) T_five_le (by norm_num) (by norm_num)
      phifive_block1 R hR1 hc1
  rcases le_or_gt R (((5170 : ℕ) : ℝ) * ((137438953472 : Int) : ℝ) / 2 ^ 48) with hc2 | hc2
  · exact phi_block_sound hd (mem_KfiveDI 48) T_five_le (by norm_num) (by norm_num)
      phifive_block2 R (by rw [← hb1]; exact hc1.le) hc2
  · exact phi_block_sound hd (mem_KfiveDI 48) T_five_le (by norm_num) (by norm_num)
      phifive_block3 R (by rw [← hb2]; exact hc2.le) hR2

/-- Shape identity with `AllD.Phi_cert_low` at `d = 5` (the binders `hd`, `hd'` instantiated). -/
example : ∀ {R : ℝ} (_ : Real.arccos (tHole 2) ≤ R) (_ : R ≤ Rmax 5 (mstar 5) gamma0),
    0 < Phi 5 R := @Phi_pos_five

/-- info: 'Sausage.Cert1D.Phi_pos_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_pos_five

end Sausage.Cert1D
