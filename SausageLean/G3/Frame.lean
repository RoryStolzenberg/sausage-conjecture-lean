import SausageLean.PairClosed

/-!
# The Gram–Schmidt frame of a unit triple (lane `leang3`; helper `leang3-frame`)

STATUS: LIVE — lane `leang3`, 2026-10-07. Statements are FROZEN;
the helper proves them.

For unit vectors `η₁, η₂, η₃` of `E d` (`d ≥ 3`) with `γ₁₂ = ∠(η₁, η₂)`, `γ₁₃ = ∠(η₁, η₃)` in
`(0, π)` and `γ₂₃ = ∠(η₂, η₃)`, there is an orthonormal triple `b₁ = η₁, b₂, b₃` with

`η₂ = cos γ₁₂ · b₁ + sin γ₁₂ · b₂`,
`η₃ = cos γ₁₃ · b₁ + sin γ₁₃ cos δ · b₂ + sin γ₁₃ sin δ · b₃`,

`cos δ = (cos γ₂₃ − cos γ₁₂ cos γ₁₃)/(sin γ₁₂ sin γ₁₃)` (the spherical law of cosines: the angle at
`η₁` between the projections of `η₂`, `η₃` onto `η₁^⊥`), `sin δ = √(1 − cos² δ) ≥ 0`.

Construction: `b₂ = (η₂ − cos γ₁₂ · η₁)/sin γ₁₂` (unit, `⊥ η₁`, by `⟪η₁, η₂⟫ = cos γ₁₂` —
`InnerProductGeometry.cos_angle` with unit norms); `⟪b₂, η₃⟫ = (cos γ₂₃ − cos γ₁₂ cos γ₁₃)/sin γ₁₂`,
so `|cos δ| ≤ 1` is Cauchy–Schwarz for `b₂` against `(η₃ − cos γ₁₃ · η₁)/sin γ₁₃` (both unit, both
`⊥ η₁`); the remainder `r = η₃ − cos γ₁₃ · η₁ − sin γ₁₃ cos δ · b₂` is `⊥ η₁, b₂` with
`‖r‖ = sin γ₁₃ sin δ`; `b₃ = r/‖r‖` when `r ≠ 0`, else any unit vector `⊥ η₁, b₂` (which exists
for `d ≥ 3`: the orthogonal complement of a 2-dimensional subspace is nontrivial).
-/

open InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.G3

open Sausage

variable {d : ℕ}

/-- `cos δ` of the spherical law of cosines. -/
def cosDelta (γ₁₂ γ₁₃ γ₂₃ : ℝ) : ℝ :=
  (Real.cos γ₂₃ - Real.cos γ₁₂ * Real.cos γ₁₃) / (Real.sin γ₁₂ * Real.sin γ₁₃)

/-- `sin δ = √(1 − cos² δ) ≥ 0`. -/
def sinDelta (γ₁₂ γ₁₃ γ₂₃ : ℝ) : ℝ := √(1 - cosDelta γ₁₂ γ₁₃ γ₂₃ ^ 2)

/-- In `E d` with `d ≥ 3`, a vector `r` orthogonal to `u₁, u₂` is `‖r‖ • b` for a unit `b`
orthogonal to `u₁, u₂` (any unit vector of `span{u₁, u₂}ᗮ` when `r = 0`). -/
private lemma aux_fr_unit (hd : 3 ≤ d) (u₁ u₂ r : E d) (h1 : ⟪u₁, r⟫ = 0) (h2 : ⟪u₂, r⟫ = 0) :
    ∃ b : E d, ‖b‖ = 1 ∧ ⟪u₁, b⟫ = 0 ∧ ⟪u₂, b⟫ = 0 ∧ r = ‖r‖ • b := by
  by_cases hr : r = 0
  · set K : Submodule ℝ (E d) := Submodule.span ℝ (Set.range ![u₁, u₂]) with hK
    have hKle : Module.finrank ℝ K ≤ 2 := by
      have : Set.finrank ℝ (Set.range ![u₁, u₂]) ≤ 2 :=
        (finrank_range_le_card (R := ℝ) ![u₁, u₂]).trans (by simp)
      exact this
    have hsum := K.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hsum
    have hne : Kᗮ ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hsum
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hu1 : u₁ ∈ K := Submodule.subset_span ⟨0, rfl⟩
    have hu2 : u₂ ∈ K := Submodule.subset_span ⟨1, rfl⟩
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hu1 hv, mul_zero]
    · rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hu2 hv, mul_zero]
    · rw [hr, norm_zero, zero_smul]
  · have hrn : 0 < ‖r‖ := norm_pos_iff.2 hr
    refine ⟨‖r‖⁻¹ • r, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrn.ne']
    · rw [real_inner_smul_right, h1, mul_zero]
    · rw [real_inner_smul_right, h2, mul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hrn.ne', one_smul]

/-- The Gram–Schmidt core: `b₂` and the remainder `r` of `η₃`. -/
private lemma aux_fr_core {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h12 : 0 < angle η₁ η₂) (h12' : angle η₁ η₂ < π) (h13 : 0 < angle η₁ η₃)
    (h13' : angle η₁ η₃ < π) :
    ∃ b₂ r : E d, ‖b₂‖ = 1 ∧ ⟪η₁, b₂⟫ = 0 ∧
      η₂ = Real.cos (angle η₁ η₂) • η₁ + Real.sin (angle η₁ η₂) • b₂ ∧
      η₃ = Real.cos (angle η₁ η₃) • η₁ +
        (Real.sin (angle η₁ η₃) * cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃)) • b₂ + r ∧
      ⟪η₁, r⟫ = 0 ∧ ⟪b₂, r⟫ = 0 ∧
      ‖r‖ ^ 2 = Real.sin (angle η₁ η₃) ^ 2 *
        (1 - cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃) ^ 2) := by
  set c12 := Real.cos (angle η₁ η₂) with hc12
  set s12 := Real.sin (angle η₁ η₂) with hs12
  set c13 := Real.cos (angle η₁ η₃) with hc13
  set s13 := Real.sin (angle η₁ η₃) with hs13
  set c23 := Real.cos (angle η₂ η₃) with hc23
  set cD := cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃) with hcD
  have hs12p : 0 < s12 := Real.sin_pos_of_pos_of_lt_pi h12 h12'
  have hs13p : 0 < s13 := Real.sin_pos_of_pos_of_lt_pi h13 h13'
  have hsc12 : s12 ^ 2 + c12 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsc13 : s13 ^ 2 + c13 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have i11 : ⟪η₁, η₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have i33 : ⟪η₃, η₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₃, one_pow]
  have i22 : ⟪η₂, η₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have i12 : ⟪η₁, η₂⟫ = c12 := by rw [hc12, cos_angle, h₁, h₂, mul_one, div_one]
  have i13 : ⟪η₁, η₃⟫ = c13 := by rw [hc13, cos_angle, h₁, h₃, mul_one, div_one]
  have i23 : ⟪η₂, η₃⟫ = c23 := by rw [hc23, cos_angle, h₂, h₃, mul_one, div_one]
  have i21 : ⟪η₂, η₁⟫ = c12 := by rw [real_inner_comm, i12]
  have i31 : ⟪η₃, η₁⟫ = c13 := by rw [real_inner_comm, i13]
  have i32 : ⟪η₃, η₂⟫ = c23 := by rw [real_inner_comm, i23]
  have hcDe : s13 * cD = (c23 - c12 * c13) / s12 := by
    rw [hcD, cosDelta, ← hs12, ← hs13, ← hc12, ← hc13, ← hc23]; field_simp
  set b₂ : E d := s12⁻¹ • (η₂ - c12 • η₁) with hb₂
  set r : E d := η₃ - c13 • η₁ - (s13 * cD) • b₂ with hr
  have j1 : ⟪η₁, b₂⟫ = 0 := by
    rw [hb₂, real_inner_smul_right, inner_sub_right, real_inner_smul_right, i11, i12]; ring
  have j1' : ⟪b₂, η₁⟫ = 0 := by rw [real_inner_comm, j1]
  have j3 : ⟪b₂, η₃⟫ = (c23 - c12 * c13) / s12 := by
    rw [hb₂, real_inner_smul_left, inner_sub_left, real_inner_smul_left, i23, i13]
    field_simp
  have j22 : ⟪b₂, b₂⟫ = 1 := by
    rw [hb₂, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, i11, i12, i21, i22]
    field_simp
    nlinarith
  refine ⟨b₂, r, ?_, j1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, j22, one_pow]
  · rw [hb₂, smul_smul, mul_inv_cancel₀ hs12p.ne', one_smul]; abel
  · rw [hr]; abel
  · rw [hr, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      i11, i13, j1]; ring
  · rw [hr, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      j1', j3, j22, hcDe]; ring
  · have r1 : ⟪r, η₁⟫ = 0 := by
      rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        i11, i31, j1']; ring
    have r2 : ⟪r, b₂⟫ = 0 := by
      rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm b₂ η₃, j3, j22, j1, hcDe]; ring
    have r3 : ⟪r, η₃⟫ = 1 - c13 ^ 2 - (s13 * cD) * (s13 * cD) := by
      rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        i33, i13, j3, hcDe]; ring
    rw [← real_inner_self_eq_norm_sq]
    calc ⟪r, r⟫ = ⟪r, η₃ - c13 • η₁ - (s13 * cD) • b₂⟫ := rfl
      _ = 1 - c13 ^ 2 - (s13 * cD) * (s13 * cD) := by
        rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, r1,
          r2, r3]; ring
      _ = s13 ^ 2 * (1 - cD ^ 2) := by linear_combination -hsc13

/-- **The frame.** -/
theorem exists_frame (hd : 3 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h12 : 0 < angle η₁ η₂) (h12' : angle η₁ η₂ < π) (h13 : 0 < angle η₁ η₃)
    (h13' : angle η₁ η₃ < π) :
    ∃ b₂ b₃ : E d, ‖b₂‖ = 1 ∧ ‖b₃‖ = 1 ∧ ⟪η₁, b₂⟫ = 0 ∧ ⟪η₁, b₃⟫ = 0 ∧ ⟪b₂, b₃⟫ = 0 ∧
      η₂ = Real.cos (angle η₁ η₂) • η₁ + Real.sin (angle η₁ η₂) • b₂ ∧
      η₃ = Real.cos (angle η₁ η₃) • η₁ +
        (Real.sin (angle η₁ η₃) * cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃)) • b₂ +
        (Real.sin (angle η₁ η₃) * sinDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃)) • b₃ := by
  obtain ⟨b₂, r, hb₂, h1b₂, hη₂, hη₃, h1r, h2r, hrn⟩ :=
    aux_fr_core h₁ h₂ h₃ h12 h12' h13 h13'
  obtain ⟨b₃, hb₃, h1b₃, h2b₃, hrb₃⟩ := aux_fr_unit hd η₁ b₂ r h1r h2r
  refine ⟨b₂, b₃, hb₂, hb₃, h1b₂, h1b₃, h2b₃, hη₂, ?_⟩
  have hs13 : 0 ≤ Real.sin (angle η₁ η₃) := (Real.sin_pos_of_pos_of_lt_pi h13 h13').le
  have hnr : ‖r‖ = Real.sin (angle η₁ η₃) *
      sinDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃) := by
    rw [sinDelta, ← Real.sqrt_sq hs13, ← Real.sqrt_mul (sq_nonneg _), ← hrn,
      Real.sqrt_sq (norm_nonneg _)]
  rw [← hnr, ← hrb₃]
  exact hη₃

/-- `|cos δ| ≤ 1` for an actual triple. -/
theorem abs_cosDelta_le_one (hd : 3 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h12 : 0 < angle η₁ η₂) (h12' : angle η₁ η₂ < π) (h13 : 0 < angle η₁ η₃)
    (h13' : angle η₁ η₃ < π) :
    |cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃)| ≤ 1 := by
  obtain ⟨_, r, -, -, -, -, -, -, hrn⟩ := aux_fr_core h₁ h₂ h₃ h12 h12' h13 h13'
  have hs13 : 0 < Real.sin (angle η₁ η₃) := Real.sin_pos_of_pos_of_lt_pi h13 h13'
  have h0 : 0 ≤ 1 - cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃) ^ 2 := by
    have : 0 ≤ Real.sin (angle η₁ η₃) ^ 2 *
        (1 - cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃) ^ 2) := hrn ▸ sq_nonneg _
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
  rw [← sq_le_one_iff_abs_le_one]
  linarith

#print axioms exists_frame
#print axioms abs_cosDelta_le_one

end Sausage.G3
