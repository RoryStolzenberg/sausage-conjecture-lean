import SausageLean.Analytic

/-!
# The rate `q̂_d` of `lem:box-ineq`

`lem:box-ineq` bounds the change of `𝔐(·, 2)` between a 4-tuple and a more clustered one by
`Σ_{i<j} ∫_{γ^F_ij}^{γ^E_ij} q̂_d`, with the closed form
`q̂_d(γ) = (2 − K_d + K_d (2 cos γ / (1 + cos γ))^{d/2}) / (2π)` for `0 ≤ γ ≤ π/2` and
`q̂_d(γ) = (2 − K_d)/(2π)` for `π/2 ≤ γ ≤ π`. `qhat` below is that function, continued by the
constant beyond `π`; it is antitone on `[0, ∞)` and, for `0 ≤ K_d ≤ 2`, non-negative there. The
certificate never integrates it: it bounds `∫_{g₀}^{g₁} q̂_d` by `(g₁ − g₀) q̂_d(g₀)`.
-/

namespace Sausage.Small.K4

open Real Set

/-- **The rate `q̂_d` of `lem:box-ineq`** (the constant branch also beyond `π`). -/
noncomputable def qhat (d : ℕ) (γ : ℝ) : ℝ :=
  if γ ≤ π / 2 then (2 - Sausage.K d + Sausage.K d * (2 * cos γ / (1 + cos γ)) ^ ((d : ℝ) / 2)) /
    (2 * π)
  else (2 - Sausage.K d) / (2 * π)

/-- `K_d` lies in `[0, 2]` for `d ≥ 2`. -/
theorem K_mem_Icc {d : ℕ} (hd : 2 ≤ d) : 0 ≤ Sausage.K d ∧ Sausage.K d ≤ 2 :=
  ⟨(div_pos (Sausage.kappa_pos d) (Sausage.kappa_pos (d - 1))).le, (Sausage.K_lt_two hd).le⟩

/-- `c ↦ 2c / (1 + c)` is monotone on `[0, ∞)`. -/
theorem two_mul_div_one_add_le {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') :
    2 * c / (1 + c) ≤ 2 * c' / (1 + c') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem two_mul_div_one_add_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ 2 * c / (1 + c) :=
  div_nonneg (by linarith) (by linarith)

theorem two_mul_div_one_add_le_one {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : 2 * c / (1 + c) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

/-- The constant branch is the least value on `[0, ∞)`. -/
theorem qhat_ge_const {d : ℕ} (hK : 0 ≤ Sausage.K d) {γ : ℝ} (hγ : 0 ≤ γ) :
    (2 - Sausage.K d) / (2 * π) ≤ qhat d γ := by
  unfold qhat
  split_ifs with h
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have hc : 0 ≤ cos γ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h
    have := rpow_nonneg (two_mul_div_one_add_nonneg hc) ((d : ℝ) / 2)
    nlinarith
  · exact le_rfl

theorem qhat_nonneg {d : ℕ} (hK : 0 ≤ Sausage.K d) (hK2 : Sausage.K d ≤ 2) {γ : ℝ}
    (hγ : 0 ≤ γ) : 0 ≤ qhat d γ :=
  (div_nonneg (by linarith) (by positivity)).trans (qhat_ge_const hK hγ)

/-- **`q̂_d` is antitone on `[0, ∞)`.** -/
theorem qhat_antitoneOn {d : ℕ} (hK : 0 ≤ Sausage.K d) : AntitoneOn (qhat d) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  by_cases hyp : y ≤ π / 2
  · have hxp : x ≤ π / 2 := hxy.trans hyp
    have hcy : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hyp
    have hcxy : cos y ≤ cos x := cos_le_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos]) hxy
    unfold qhat
    rw [ite_eq_left hxp, ite_eq_left hyp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := rpow_le_rpow (two_mul_div_one_add_nonneg hcy) (two_mul_div_one_add_le hcy hcxy)
      (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)
    nlinarith
  · have : qhat d y = (2 - Sausage.K d) / (2 * π) := by unfold qhat; rw [ite_eq_right hyp]
    rw [this]
    exact qhat_ge_const hK hx

theorem qhat_intervalIntegrable {d : ℕ} (hK : 0 ≤ Sausage.K d) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (qhat d) MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  refine (qhat_antitoneOn hK).mono ?_
  intro x hx
  simp only [mem_Ici]
  exact le_trans (le_min ha hb) hx.1

/-- **One piece of an upper Riemann sum**: `∫_{g₀}^{g₁} q̂_d ≤ (g₁ − g₀) q̂_d(g₀)`. -/
theorem integral_qhat_le {d : ℕ} (hK : 0 ≤ Sausage.K d) {g0 g1 : ℝ} (h0 : 0 ≤ g0)
    (h01 : g0 ≤ g1) : ∫ γ in g0..g1, qhat d γ ≤ (g1 - g0) * qhat d g0 := by
  have hi := qhat_intervalIntegrable hK h0 (h0.trans h01)
  calc ∫ γ in g0..g1, qhat d γ ≤ ∫ _ in g0..g1, qhat d g0 := by
        apply intervalIntegral.integral_mono_on h01 hi intervalIntegrable_const
        intro x hx
        exact qhat_antitoneOn hK (mem_Ici.2 h0) (mem_Ici.2 (h0.trans hx.1)) hx.1
    _ = (g1 - g0) * qhat d g0 := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- **Enlarging the interval** of a `q̂_d` integral (`q̂_d ≥ 0`). -/
theorem integral_qhat_mono {d : ℕ} (hK : 0 ≤ Sausage.K d) (hK2 : Sausage.K d ≤ 2) {a x y b : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    ∫ γ in x..y, qhat d γ ≤ ∫ γ in a..b, qhat d γ := by
  apply intervalIntegral.integral_mono_interval hax hxy hyb
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    exact qhat_nonneg hK hK2 (ha.trans ht.1.le)
  · exact qhat_intervalIntegrable hK ha (ha.trans (hax.trans (hxy.trans hyb)))

/-- `y^{d/2} = y^⌊d/2⌋ · √y^{[d odd]}` for `y ≥ 0` (the form the certificate evaluates). -/
theorem rpow_half_eq {y : ℝ} (hy : 0 ≤ y) (d : ℕ) :
    y ^ ((d : ℝ) / 2) = y ^ (d / 2) * (if d % 2 = 1 then √y else 1) := by
  have hd : (d : ℝ) / 2 = ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) / 2 := by
    have := Nat.div_add_mod d 2
    have h' : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + ((d % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    rw [h']; ring
  have hmod : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
  rcases hy.lt_or_eq with hy0 | hy0
  · rw [hd, rpow_add hy0, rpow_natCast]
    rcases hmod with h | h
    · simp [h]
    · rw [ite_eq_left h, h, sqrt_eq_rpow]; norm_num
  · subst hy0
    rcases hmod with h | h
    · rw [ite_eq_right (by omega), mul_one, hd, h]
      simp only [Nat.cast_zero, zero_div, add_zero, rpow_natCast]
    · rw [ite_eq_left h, sqrt_zero, mul_zero, zero_rpow]
      have : (d : ℝ) ≠ 0 := by
        have : d ≠ 0 := by omega
        exact_mod_cast this
      positivity

end Sausage.Small.K4
