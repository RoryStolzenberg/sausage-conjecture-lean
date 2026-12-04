import SausageLean.Small.K4LatReal

/-!
# The heights of the two points of `∂C₁ ∩ ∂C₂`

STATUS: LIVE — lane `k4fin`, 2026-10-12 (helper `k4f-vertex`). A unit `w` with `⟨w, n₁⟩ = c₁` and
`⟨w, n₂⟩ = c₂` (a point on both circle boundaries) decomposes as `α n₁ + β n₂ + r` with `r ⊥ n₁, n₂`,
`‖r‖² = γ² = 1 − α c₁ − β c₂`; and `n₀ = a n₁ + b n₂ + r₀` with `‖r₀‖² = det G/(1 − g²)`. The orthogonal
complement of `span{n₁, n₂}` in `E 3` is a line, so `⟨r, r₀⟩ = ±‖r‖ ‖r₀‖` and
`⟨w, n₀⟩ = α h₁ + β h₂ ± √γ² √(det G/(1 − g²))`. The evaluator encloses these two heights as its vertex
breakpoints (`regionLat3`, kind `6`), and refuses a node where `γ²`'s sign is undecided.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4Lat

/-- In `E 3`, two vectors orthogonal to both of `n₁, n₂` (unit, `⟨n₁, n₂⟩ ∈ (−1, 1)`) are
proportional: the orthogonal complement of `span{n₁, n₂}` is a line. So `⟨r, s⟩² = ‖r‖² ‖s‖²`. -/
private theorem inner_sq_of_perp {n₁ n₂ r s : E 3} (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (hg : ⟪n₁, n₂⟫ ∈ Ioo (-1 : ℝ) 1) (hr1 : ⟪n₁, r⟫ = 0) (hr2 : ⟪n₂, r⟫ = 0)
    (hs1 : ⟪n₁, s⟫ = 0) (hs2 : ⟪n₂, s⟫ = 0) :
    ⟪r, s⟫ ^ 2 = ⟪r, r⟫ * ⟪s, s⟫ := by
  have h11 : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪n₂, n₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hD : 0 < 1 - ⟪n₁, n₂⟫ ^ 2 := by nlinarith [hg.1, hg.2]
  have hli : LinearIndependent ℝ ![n₁, n₂] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e1 : ⟪n₁, a • n₁ + b • n₂⟫ = 0 := by rw [hab, inner_zero_right]
    have e2 : ⟪n₂, a • n₁ + b • n₂⟫ = 0 := by rw [hab, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h11] at e1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h22,
      real_inner_comm n₁ n₂] at e2
    have ha : a * (1 - ⟪n₁, n₂⟫ ^ 2) = 0 := by linear_combination e1 - ⟪n₁, n₂⟫ * e2
    have hb : b * (1 - ⟪n₁, n₂⟫ ^ 2) = 0 := by linear_combination e2 - ⟪n₁, n₂⟫ * e1
    exact ⟨(mul_eq_zero.1 ha).resolve_right hD.ne', (mul_eq_zero.1 hb).resolve_right hD.ne'⟩
  set K := Submodule.span ℝ (Set.range ![n₁, n₂]) with hK
  have hfK : Module.finrank ℝ K = 2 := by rw [finrank_span_eq_card hli]; simp
  have hfKo : Module.finrank ℝ Kᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [hfK, finrank_euclideanSpace_fin] at this
    omega
  have hmem : ∀ v : E 3, ⟪n₁, v⟫ = 0 → ⟪n₂, v⟫ = 0 → v ∈ Kᗮ := by
    intro v hv1 hv2
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
    rw [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp [hv1, hv2]
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hsK : (⟨s, hmem s hs1 hs2⟩ : Kᗮ) ≠ 0 := by
    intro h; exact hs0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hsK).1 hfKo ⟨r, hmem r hr1 hr2⟩
  have hrc : r = c • s := by
    have := congrArg Subtype.val hc
    simpa using this.symm
  rw [hrc, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Vertex heights.** For unit `n₀, n₁, n₂, w` with `g = ⟨n₁, n₂⟩ ∈ (−1, 1)`, `⟨w, n₁⟩ = c₁`,
`⟨w, n₂⟩ = c₂`: `γ² ≥ 0`, `det G ≥ 0`, and `⟨w, n₀⟩` is one of `zc ± off`. -/
theorem vertex_height {n₀ n₁ n₂ w : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (hw : ‖w‖ = 1) (hg : ⟪n₁, n₂⟫ ∈ Ioo (-1 : ℝ) 1) {c₁ c₂ : ℝ} (hw1 : ⟪w, n₁⟫ = c₁)
    (hw2 : ⟪w, n₂⟫ = c₂) :
    0 ≤ vGam2 ⟪n₁, n₂⟫ c₁ c₂ ∧ 0 ≤ detG ⟪n₀, n₁⟫ ⟪n₀, n₂⟫ ⟪n₁, n₂⟫ ∧
    (⟪w, n₀⟫ = vZc ⟪n₀, n₁⟫ ⟪n₀, n₂⟫ ⟪n₁, n₂⟫ c₁ c₂ + vOff ⟪n₀, n₁⟫ ⟪n₀, n₂⟫ ⟪n₁, n₂⟫ c₁ c₂ ∨
     ⟪w, n₀⟫ = vZc ⟪n₀, n₁⟫ ⟪n₀, n₂⟫ ⟪n₁, n₂⟫ c₁ c₂ - vOff ⟪n₀, n₁⟫ ⟪n₀, n₂⟫ ⟪n₁, n₂⟫ c₁ c₂) := by
  have h00 : ⟪n₀, n₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
  have h11 : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪n₂, n₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have h21 : ⟪n₂, n₁⟫ = ⟪n₁, n₂⟫ := real_inner_comm _ _
  have h10 : ⟪n₁, n₀⟫ = ⟪n₀, n₁⟫ := real_inner_comm _ _
  have h20 : ⟪n₂, n₀⟫ = ⟪n₀, n₂⟫ := real_inner_comm _ _
  have h1w : ⟪n₁, w⟫ = c₁ := by rw [real_inner_comm]; exact hw1
  have h2w : ⟪n₂, w⟫ = c₂ := by rw [real_inner_comm]; exact hw2
  have h0w : ⟪n₀, w⟫ = ⟪w, n₀⟫ := real_inner_comm _ _
  -- abbreviations
  generalize hgg : ⟪n₁, n₂⟫ = g at *
  generalize hH1 : ⟪n₀, n₁⟫ = h₁ at *
  generalize hH2 : ⟪n₀, n₂⟫ = h₂ at *
  have hD : 0 < 1 - g ^ 2 := by nlinarith [hg.1, hg.2]
  have hDne : 1 - g ^ 2 ≠ 0 := hD.ne'
  -- `w = α n₁ + β n₂ + r`
  set α := vAlpha g c₁ c₂ with hα
  set β := vBeta g c₁ c₂ with hβ
  have hαβ1 : α + β * g = c₁ := by
    rw [hα, hβ]; unfold vAlpha vBeta; field_simp; ring
  have hαβ2 : α * g + β = c₂ := by
    rw [hα, hβ]; unfold vAlpha vBeta; field_simp; ring
  set r := w - α • n₁ - β • n₂ with hr
  have hr1 : ⟪n₁, r⟫ = 0 := by
    rw [hr, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h11,
      hgg, h1w]
    linarith
  have hr2 : ⟪n₂, r⟫ = 0 := by
    rw [hr, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h22,
      h21, h2w]
    linarith
  have hrr : ⟪r, r⟫ = vGam2 g c₁ c₂ := by
    have : ⟪r, r⟫ = ⟪w, r⟫ - α * ⟪n₁, r⟫ - β * ⟪n₂, r⟫ := by
      conv_lhs => rw [hr]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hr]
    rw [this, hr1, hr2, hr, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hww, hw1, hw2]
    unfold vGam2; rw [← hα, ← hβ]; ring
  -- `n₀ = a n₁ + b n₂ + r₀`
  set a := (h₁ - g * h₂) / (1 - g ^ 2) with ha
  set b := (h₂ - g * h₁) / (1 - g ^ 2) with hb
  have hab1 : a + b * g = h₁ := by rw [ha, hb]; field_simp; ring
  have hab2 : a * g + b = h₂ := by rw [ha, hb]; field_simp; ring
  set r₀ := n₀ - a • n₁ - b • n₂ with hr₀
  have hs1 : ⟪n₁, r₀⟫ = 0 := by
    rw [hr₀, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h11,
      hgg, h10]
    linarith
  have hs2 : ⟪n₂, r₀⟫ = 0 := by
    rw [hr₀, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h22,
      h21, h20]
    linarith
  have hss : ⟪r₀, r₀⟫ = detG h₁ h₂ g / (1 - g ^ 2) := by
    have : ⟪r₀, r₀⟫ = ⟪n₀, r₀⟫ - a * ⟪n₁, r₀⟫ - b * ⟪n₂, r₀⟫ := by
      conv_lhs => rw [hr₀]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hr₀]
    rw [this, hs1, hs2, hr₀, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, h00, hH1, hH2]
    rw [ha, hb]; unfold detG; field_simp; ring
  -- the height
  have hz : ⟪w, n₀⟫ = vZc h₁ h₂ g c₁ c₂ + ⟪r, r₀⟫ := by
    have hwn : w = α • n₁ + β • n₂ + r := by rw [hr]; abel
    have hrn : ⟪r, n₀⟫ = ⟪r, r₀⟫ := by
      rw [hr₀, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm n₁ r, real_inner_comm n₂ r, hr1, hr2]
      ring
    rw [hwn, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h10, h20,
      hrn]
    unfold vZc; rw [← hα, ← hβ]
  have hγ : 0 ≤ vGam2 g c₁ c₂ := hrr ▸ real_inner_self_nonneg
  have hq : 0 ≤ detG h₁ h₂ g / (1 - g ^ 2) := hss ▸ real_inner_self_nonneg
  have hdet : 0 ≤ detG h₁ h₂ g := by
    have := mul_nonneg hq hD.le
    rwa [div_mul_cancel₀ _ hDne] at this
  refine ⟨hγ, hdet, ?_⟩
  have hsq : ⟪r, r₀⟫ ^ 2 = vOff h₁ h₂ g c₁ c₂ ^ 2 := by
    rw [inner_sq_of_perp h1 h2 (by rw [hgg]; exact hg) hr1 hr2 hs1 hs2, hrr, hss]
    unfold vOff
    rw [mul_pow, sq_sqrt hγ, sq_sqrt hq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact Or.inl (by rw [hz, h])
  · exact Or.inr (by rw [hz, h]; ring)

end Sausage.Small.K4Lat
