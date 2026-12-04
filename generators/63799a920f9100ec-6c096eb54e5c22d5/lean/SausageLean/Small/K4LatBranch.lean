import SausageLean.Small.K4LatLens

/-!
# The linear branch of `ov` is constant on a band free of breakpoints

STATUS: LIVE — lane `k4fin`, 2026-10-12 (helper `k4f-branch`). On the latitude circle at height
`z ∈ (−1, 1)`, parametrised by the angle `θ` from the centre `u₁` of arc 1 (`v(θ) = cos θ u₁ + sin θ u₁⊥`,
`u₁⊥` the unit vector of `n₀ᗮ` orthogonal to `u₁` on the side of `u₂`, so that
`u₂ = cos δ u₁ + sin δ u₁⊥`), the point `w = z n₀ + √(1 − z²) v(θ)` has `⟨w, n₁⟩ = z h₁ + √(1 − z²) ρ₁ cos θ`
and `⟨w, n₂⟩ = z h₂ + √(1 − z²) ρ₂ cos(θ − δ)`. So `w ∈ ∂C₁ ∩ ∂C₂` iff `cos θ = κ₁(z)` and
`cos(θ − δ) = κ₂(z)`, and a common endpoint of the two arcs — a zero of one of the four branch forms
`β₁ − β₂ − δ`, `β₁ − β₂ + δ`, `β₁ + β₂ − δ`, `β₁ + β₂ + δ − 2π` — is such a point. Hence on an open band
containing no vertex height the four forms do not vanish, and by continuity (intermediate value) their signs
are those read at any one point of the band. This is what makes the evaluator's midpoint branch decision
sound.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4Lat

/-- In `E 3`, a vector `r` orthogonal to `u₁, u₂` is `‖r‖ • b` for a unit `b` orthogonal to `u₁, u₂`
(any unit vector of `span{u₁, u₂}ᗮ` when `r = 0`, which exists by a dimension count). -/
private lemma unit_perp (u₁ u₂ r : E 3) (h1 : ⟪u₁, r⟫ = 0) (h2 : ⟪u₂, r⟫ = 0) :
    ∃ b : E 3, ‖b‖ = 1 ∧ ⟪u₁, b⟫ = 0 ∧ ⟪u₂, b⟫ = 0 ∧ r = ‖r‖ • b := by
  by_cases hr : r = 0
  · set K : Submodule ℝ (E 3) := Submodule.span ℝ (Set.range ![u₁, u₂]) with hK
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

/-- The unit projection `u = ρ⁻¹ (n − h n₀)` of a unit `n` to `n₀ᗮ` (`h = ⟨n₀, n⟩ ∈ (−1, 1)`,
`ρ = √(1 − h²)`): `u ⊥ n₀`, `‖u‖ = 1`, and `n = h n₀ + ρ u`. -/
private lemma unit_proj {n₀ n : E 3} (h0 : ‖n₀‖ = 1) (hn : ‖n‖ = 1)
    (hh : ⟪n₀, n⟫ ∈ Ioo (-1 : ℝ) 1) :
    0 < √(1 - ⟪n₀, n⟫ ^ 2) ∧
    ⟪n₀, (√(1 - ⟪n₀, n⟫ ^ 2))⁻¹ • (n - ⟪n₀, n⟫ • n₀)⟫ = 0 ∧
    ⟪(√(1 - ⟪n₀, n⟫ ^ 2))⁻¹ • (n - ⟪n₀, n⟫ • n₀),
      (√(1 - ⟪n₀, n⟫ ^ 2))⁻¹ • (n - ⟪n₀, n⟫ • n₀)⟫ = 1 ∧
    n = ⟪n₀, n⟫ • n₀ + √(1 - ⟪n₀, n⟫ ^ 2) • ((√(1 - ⟪n₀, n⟫ ^ 2))⁻¹ • (n - ⟪n₀, n⟫ • n₀)) := by
  have h00 : ⟪n₀, n₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hpos : 0 < 1 - ⟪n₀, n⟫ ^ 2 := by nlinarith [hh.1, hh.2]
  have hρ := Real.sqrt_pos.2 hpos
  have hρsq : √(1 - ⟪n₀, n⟫ ^ 2) ^ 2 = 1 - ⟪n₀, n⟫ ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨hρ, ?_, ?_, ?_⟩
  · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, h00]; ring
  · rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, h00, hnn, real_inner_comm n₀ n]
    field_simp
    rw [hρsq]
    ring
  · rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]; abel

/-- **An arc endpoint on both circles is a vertex.** If `cos θ = κ₁(z)` and `cos(θ − δ) = κ₂(z)` for
some angle `θ`, there is a unit `w` at height `z` on both circle boundaries. -/
theorem exists_vertex_of_endpoint {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1) {c₁ c₂ z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) {θ : ℝ} (hθ1 : cos θ = kap ⟪n₀, n₁⟫ c₁ z)
    (hθ2 : cos (θ - arccos (cosDelta n₀ n₁ n₂)) = kap ⟪n₀, n₂⟫ c₂ z) :
    ∃ w : E 3, ‖w‖ = 1 ∧ ⟪w, n₁⟫ = c₁ ∧ ⟪w, n₂⟫ = c₂ ∧ ⟪w, n₀⟫ = z := by
  have h00 : ⟪n₀, n₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  -- the unit projections `u_j = ρ_j⁻¹ (n_j − h_j n₀)` of `n₁, n₂` to `n₀ᗮ`
  obtain ⟨hρ1, hu1n0, hu1u1, hn1⟩ := unit_proj h0 h1 hh1
  obtain ⟨hρ2, hu2n0, hu2u2, hn2⟩ := unit_proj h0 h2 hh2
  have hcd : ⟪(√(1 - ⟪n₀, n₁⟫ ^ 2))⁻¹ • (n₁ - ⟪n₀, n₁⟫ • n₀),
      (√(1 - ⟪n₀, n₂⟫ ^ 2))⁻¹ • (n₂ - ⟪n₀, n₂⟫ • n₀)⟫ = cosDelta n₀ n₁ n₂ := by
    simp only [cosDelta, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h00, real_inner_comm n₀ n₁]
    field_simp
    ring
  generalize (√(1 - ⟪n₀, n₁⟫ ^ 2))⁻¹ • (n₁ - ⟪n₀, n₁⟫ • n₀) = u₁ at hu1n0 hu1u1 hn1 hcd
  generalize (√(1 - ⟪n₀, n₂⟫ ^ 2))⁻¹ • (n₂ - ⟪n₀, n₂⟫ • n₀) = u₂ at hu2n0 hu2u2 hn2 hcd
  set cd := cosDelta n₀ n₁ n₂ with hcd_def
  -- the unit `b ⊥ n₀, u₁` with `u₂ = cos δ u₁ + sin δ b`
  have hr1 : ⟪u₁, u₂ - cd • u₁⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hcd, hu1u1]; ring
  have hr0 : ⟪n₀, u₂ - cd • u₁⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hu1n0, hu2n0]; ring
  obtain ⟨b, hb, hbn0, hbu1, hrb⟩ := unit_perp n₀ u₁ (u₂ - cd • u₁) hr0 hr1
  have hrsq : ‖u₂ - cd • u₁‖ ^ 2 = 1 - cd ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hu2u2, hu1u1, real_inner_comm u₁ u₂, hcd]
    ring
  have hcd1 : cd ∈ Icc (-1 : ℝ) 1 := by
    have := sq_nonneg ‖u₂ - cd • u₁‖
    rw [hrsq] at this
    constructor <;> nlinarith
  have hcosδ : cos (arccos cd) = cd := cos_arccos hcd1.1 hcd1.2
  have hsinδ : sin (arccos cd) = ‖u₂ - cd • u₁‖ := by
    rw [sin_arccos, ← hrsq, Real.sqrt_sq (norm_nonneg _)]
  have hu2 : u₂ = cd • u₁ + sin (arccos cd) • b := by
    rw [hsinδ, ← hrb]; abel
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hu1n0' : ⟪u₁, n₀⟫ = 0 := by rw [real_inner_comm]; exact hu1n0
  have hbn0' : ⟪b, n₀⟫ = 0 := by rw [real_inner_comm]; exact hbn0
  have hbu1' : ⟪b, u₁⟫ = 0 := by rw [real_inner_comm]; exact hbu1
  -- the inner products of `u₁, b` with `n₁, n₂`
  have hu1n1 : ⟪u₁, n₁⟫ = √(1 - ⟪n₀, n₁⟫ ^ 2) := by
    conv_lhs => rw [hn1]
    simp only [inner_add_right, real_inner_smul_right, hu1n0', hu1u1]; ring
  have hbn1 : ⟪b, n₁⟫ = 0 := by
    conv_lhs => rw [hn1]
    simp only [inner_add_right, real_inner_smul_right, hbn0', hbu1']; ring
  have hu1n2 : ⟪u₁, n₂⟫ = √(1 - ⟪n₀, n₂⟫ ^ 2) * cd := by
    conv_lhs => rw [hn2, hu2]
    simp only [inner_add_right, real_inner_smul_right, hu1n0', hu1u1, hbu1]; ring
  have hbn2 : ⟪b, n₂⟫ = √(1 - ⟪n₀, n₂⟫ ^ 2) * sin (arccos cd) := by
    conv_lhs => rw [hn2, hu2]
    simp only [inner_add_right, real_inner_smul_right, hbn0', hbu1', hbb]; ring
  -- the point `w = z n₀ + √(1 − z²) (cos θ u₁ + sin θ b)`
  have hzpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hs := Real.sqrt_pos.2 hzpos
  have hssq : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hzpos.le
  set w := z • n₀ + √(1 - z ^ 2) • (cos θ • u₁ + sin θ • b) with hw
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · have hw2 : ‖w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [hw, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h00, hu1n0, hu1n0', hbn0, hbn0', hu1u1, hbu1, hbu1', hbb]
      linear_combination (cos θ ^ 2 + sin θ ^ 2) * hssq + (1 - z ^ 2) * sin_sq_add_cos_sq θ
    rw [← Real.sqrt_sq (norm_nonneg w), hw2, Real.sqrt_one]
  · have key : √(1 - z ^ 2) * √(1 - ⟪n₀, n₁⟫ ^ 2) * cos θ = c₁ - z * ⟪n₀, n₁⟫ := by
      rw [hθ1, kap_def]; field_simp
    simp only [hw, inner_add_left, real_inner_smul_left, hu1n1, hbn1]
    linear_combination key
  · have key : √(1 - z ^ 2) * √(1 - ⟪n₀, n₂⟫ ^ 2) * (cos θ * cd + sin θ * sin (arccos cd)) =
        c₂ - z * ⟪n₀, n₂⟫ := by
      have hsub : cos θ * cd + sin θ * sin (arccos cd) = cos (θ - arccos cd) := by
        rw [cos_sub, hcosδ]
      rw [hsub, hθ2, kap_def]; field_simp
    simp only [hw, inner_add_left, real_inner_smul_left, hu1n2, hbn2]
    linear_combination key
  · simp only [hw, inner_add_left, real_inner_smul_left, h00, hu1n0', hbn0']; ring

/-- **The four branch forms do not vanish off the vertex heights.** At a height `z ∈ (−1, 1)` where both
arcs are decided (`κ_j(z) ∈ [−1, 1]`) and through which no point of `∂C₁ ∩ ∂C₂` passes, none of
`β₁ − β₂ − δ`, `β₁ − β₂ + δ`, `β₁ + β₂ − δ`, `β₁ + β₂ + δ − 2π` is zero. -/
theorem forms_ne_zero {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1) {c₁ c₂ z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) (hκ1 : kap ⟪n₀, n₁⟫ c₁ z ∈ Icc (-1 : ℝ) 1)
    (hκ2 : kap ⟪n₀, n₂⟫ c₂ z ∈ Icc (-1 : ℝ) 1)
    (hnov : ∀ w : E 3, ‖w‖ = 1 → ⟪w, n₁⟫ = c₁ → ⟪w, n₂⟫ = c₂ → ⟪w, n₀⟫ ≠ z) :
    beta ⟪n₀, n₁⟫ c₁ z - beta ⟪n₀, n₂⟫ c₂ z - arccos (cosDelta n₀ n₁ n₂) ≠ 0 ∧
    beta ⟪n₀, n₁⟫ c₁ z - beta ⟪n₀, n₂⟫ c₂ z + arccos (cosDelta n₀ n₁ n₂) ≠ 0 ∧
    beta ⟪n₀, n₁⟫ c₁ z + beta ⟪n₀, n₂⟫ c₂ z - arccos (cosDelta n₀ n₁ n₂) ≠ 0 ∧
    beta ⟪n₀, n₁⟫ c₁ z + beta ⟪n₀, n₂⟫ c₂ z + arccos (cosDelta n₀ n₁ n₂) - 2 * π ≠ 0 := by
  -- any angle on both circles at height `z` would give a vertex there
  have key : ∀ θ : ℝ, cos θ = kap ⟪n₀, n₁⟫ c₁ z →
      cos (θ - arccos (cosDelta n₀ n₁ n₂)) = kap ⟪n₀, n₂⟫ c₂ z → False := by
    intro θ hθ1 hθ2
    obtain ⟨w, hw, hw1, hw2, hw0⟩ := exists_vertex_of_endpoint h0 h1 h2 hh1 hh2 hz hθ1 hθ2
    exact hnov w hw hw1 hw2 hw0
  have hb1 : cos (beta ⟪n₀, n₁⟫ c₁ z) = kap ⟪n₀, n₁⟫ c₁ z := cos_arccos hκ1.1 hκ1.2
  have hb2 : cos (beta ⟪n₀, n₂⟫ c₂ z) = kap ⟪n₀, n₂⟫ c₂ z := cos_arccos hκ2.1 hκ2.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine key (beta ⟪n₀, n₁⟫ c₁ z) hb1 ?_
    rw [show beta ⟪n₀, n₁⟫ c₁ z - arccos (cosDelta n₀ n₁ n₂) = beta ⟪n₀, n₂⟫ c₂ z by linarith, hb2]
  · refine key (-beta ⟪n₀, n₁⟫ c₁ z) (by rw [cos_neg, hb1]) ?_
    rw [show -beta ⟪n₀, n₁⟫ c₁ z - arccos (cosDelta n₀ n₁ n₂) = -beta ⟪n₀, n₂⟫ c₂ z by linarith,
      cos_neg, hb2]
  · refine key (beta ⟪n₀, n₁⟫ c₁ z) hb1 ?_
    rw [show beta ⟪n₀, n₁⟫ c₁ z - arccos (cosDelta n₀ n₁ n₂) = -beta ⟪n₀, n₂⟫ c₂ z by linarith,
      cos_neg, hb2]
  · refine key (-beta ⟪n₀, n₁⟫ c₁ z) (by rw [cos_neg, hb1]) ?_
    rw [show -beta ⟪n₀, n₁⟫ c₁ z - arccos (cosDelta n₀ n₁ n₂) = beta ⟪n₀, n₂⟫ c₂ z - 2 * π by
      linarith, cos_sub_two_pi, hb2]

/-- `β_j = arccos ∘ κ_j` is continuous on `(−1, 1)`. -/
theorem continuousOn_beta (h c : ℝ) : ContinuousOn (beta h c) (Ioo (-1 : ℝ) 1) :=
  continuous_arccos.comp_continuousOn (continuousOn_kap h c)

/-- **Sign constancy.** A function continuous and nowhere zero on an open interval has, at every point, the
sign it has at one point `m`. -/
theorem sign_const_of_ne_zero {F : ℝ → ℝ} {a b : ℝ} (hF : ContinuousOn F (Ioo a b))
    (hne : ∀ z ∈ Ioo a b, F z ≠ 0) {m : ℝ} (hm : m ∈ Ioo a b) :
    (0 < F m → ∀ z ∈ Ioo a b, 0 < F z) ∧ (F m < 0 → ∀ z ∈ Ioo a b, F z < 0) := by
  have hpc : IsPreconnected (Ioo a b) := isPreconnected_Ioo
  refine ⟨fun hpos z hz => ?_, fun hneg z hz => ?_⟩
  · by_contra hle
    push Not at hle
    obtain ⟨x, hx, hx0⟩ := hpc.intermediate_value hz hm hF ⟨hle, hpos.le⟩
    exact hne x hx hx0
  · by_contra hle
    push Not at hle
    obtain ⟨x, hx, hx0⟩ := hpc.intermediate_value hm hz hF ⟨hneg.le, hle⟩
    exact hne x hx hx0

end Sausage.Small.K4Lat
