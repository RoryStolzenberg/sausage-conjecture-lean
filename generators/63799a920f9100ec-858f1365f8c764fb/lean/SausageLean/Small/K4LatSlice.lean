import SausageLean.Small.K4LatReal

/-!
# The latitude slice of `C₁ ∩ C₂ ∩ C₀ᶜ` about `n₀`

STATUS: LIVE — lane `k4fin`, 2026-10-12 (helper `k4f-slice`). Two theorems. `omegaOf_two_arcs`: on
the circle `S(n₀ᗮ)` the set of directions inside two arcs `{⟨v, u₁⟩ ≥ κ₁}`, `{⟨v, u₂⟩ ≥ κ₂}` has
normalised measure `ov(arccos κ₁, arccos κ₂, δ)/(2π)` with `cos δ = ⟨u₁, u₂⟩` (`integral_circle`
parametrises the circle by one angle). `tb_eq_integral`:
`4π · s(C₁ ∩ C₂ ∩ C₀ᶜ) = ∫_{−1}^{c₀} ov(β₁(z), β₂(z), δ) dz` — the paper's `lem:slice`
(`it:slice-int`, `it:slice-cap`) about `n₀` at `n = 3`: `measureReal_geodPolar` at `d = 3`, the
section at angle `x` read at height `z = cos x` (the computation of `psi_eq` in
`Census/S2Caps.lean`, for each of the two caps), the substitution `z = cos x`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace
open Sausage.Census.BonfLeaf.S2

noncomputable section

namespace Sausage.Small.K4Lat

/-! ### Arcs of the parameter circle -/

/-- On `[−π, π]`, `cos b ≤ cos θ ⟺ |θ| ≤ b` (`b ∈ [0, π]`). -/
private lemma slice_cos_ge_iff {b θ : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ π) (hθ : θ ∈ Icc (-π) π) :
    cos b ≤ cos θ ↔ θ ∈ Icc (-b) b := by
  rw [← Real.cos_abs θ]
  have ha : |θ| ∈ Icc 0 π := ⟨abs_nonneg _, abs_le.2 ⟨hθ.1, hθ.2⟩⟩
  rw [StrictAntiOn.le_iff_ge Real.strictAntiOn_cos ⟨hb0, hbπ⟩ ha, mem_Icc, ← abs_le]

/-- On `[−2π, π]`, `cos b ≤ cos t ⟺ t ∈ [−b, b] ∨ t + 2π ∈ [−b, b]` (`b ∈ [0, π]`). -/
private lemma slice_cos_ge_iff' {b t : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ π) (ht : t ∈ Icc (-2 * π) π) :
    cos b ≤ cos t ↔ t ∈ Icc (-b) b ∨ t + 2 * π ∈ Icc (-b) b := by
  rcases le_or_gt (-π) t with h | h
  · rw [slice_cos_ge_iff hb0 hbπ ⟨h, ht.2⟩]
    refine ⟨Or.inl, ?_⟩
    rintro (h' | h')
    · exact h'
    · exact ⟨by linarith [h'.2], by linarith [h'.2, pi_pos]⟩
  · rw [← Real.cos_add_two_pi t,
      slice_cos_ge_iff hb0 hbπ ⟨by linarith [ht.1, pi_pos], by linarith⟩]
    refine ⟨Or.inr, ?_⟩
    rintro (h' | h')
    · exfalso; linarith [h'.1]
    · exact h'

/-- The length of `{θ ∈ [−π, π] : cos θ ≥ cos b₁, cos(θ − δ) ≥ cos b₂}` is `ov(b₁, b₂, δ)`. -/
private lemma slice_vol_arcs {b₁ b₂ δ : ℝ} (h1 : b₁ ∈ Icc 0 π) (h2 : b₂ ∈ Icc 0 π)
    (hδ : δ ∈ Icc 0 π) :
    volume.real (Icc (-π) π ∩ {θ | cos b₁ ≤ cos θ ∧ cos b₂ ≤ cos (θ - δ)}) = ovR b₁ b₂ δ := by
  have hset : Icc (-π) π ∩ {θ | cos b₁ ≤ cos θ ∧ cos b₂ ≤ cos (θ - δ)} =
      (Icc (-b₁) b₁ ∩ Icc (δ - b₂) (δ + b₂)) ∪
        (Icc (-b₁) b₁ ∩ Icc (δ - b₂ - 2 * π) (δ + b₂ - 2 * π)) := by
    ext θ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hθ, hc1, hc2⟩
      have hA := (slice_cos_ge_iff h1.1 h1.2 hθ).1 hc1
      rcases (slice_cos_ge_iff' h2.1 h2.2
          ⟨by linarith [hθ.1, hδ.2], by linarith [hθ.2, hδ.1]⟩).1 hc2 with h | h
      · exact Or.inl ⟨hA, by constructor <;> linarith [h.1, h.2]⟩
      · exact Or.inr ⟨hA, by constructor <;> linarith [h.1, h.2]⟩
    · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩) <;>
      · have hθ : θ ∈ Icc (-π) π := ⟨by linarith [hA.1, h1.2], by linarith [hA.2, h1.2]⟩
        refine ⟨hθ, (slice_cos_ge_iff h1.1 h1.2 hθ).2 hA, ?_⟩
        refine (slice_cos_ge_iff' h2.1 h2.2
          ⟨by linarith [hθ.1, hδ.2], by linarith [hθ.2, hδ.1]⟩).2 ?_
        first
        | exact Or.inl ⟨by linarith [hB.1], by linarith [hB.2]⟩
        | exact Or.inr ⟨by linarith [hB.1], by linarith [hB.2]⟩
  have hnull : volume.real ((Icc (-b₁) b₁ ∩ Icc (δ - b₂) (δ + b₂)) ∩
      (Icc (-b₁) b₁ ∩ Icc (δ - b₂ - 2 * π) (δ + b₂ - 2 * π))) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have hsub : (Icc (-b₁) b₁ ∩ Icc (δ - b₂) (δ + b₂)) ∩
        (Icc (-b₁) b₁ ∩ Icc (δ - b₂ - 2 * π) (δ + b₂ - 2 * π)) ⊆
          Icc (δ - b₂) (δ + b₂ - 2 * π) :=
      fun θ hθ => ⟨hθ.1.2.1, hθ.2.2.2⟩
    refine (measureReal_mono hsub measure_Icc_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc, max_eq_right (by linarith [h2.2])]
  have hu := measureReal_union_add_inter (μ := volume)
    (s := Icc (-b₁) b₁ ∩ Icc (δ - b₂) (δ + b₂))
    (measurableSet_Icc.inter measurableSet_Icc :
      MeasurableSet (Icc (-b₁) b₁ ∩ Icc (δ - b₂ - 2 * π) (δ + b₂ - 2 * π)))
    ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
    ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
  rw [hnull, add_zero] at hu
  rw [hset, hu, Icc_inter_Icc, Icc_inter_Icc, Real.volume_real_Icc, Real.volume_real_Icc,
    max_eq_left (show δ - b₂ - 2 * π ≤ -b₁ by linarith [h1.2, h2.1, hδ.2]),
    min_eq_right (show δ + b₂ - 2 * π ≤ b₁ by linarith [h1.1, h2.2, hδ.2]), ovR, max_comm,
    max_comm (δ + b₂ - 2 * π - -b₁)]
  ring_nf

/-- `κ ≤ cos y ⟺ cos(arccos κ) ≤ cos y` for `κ ≤ 1` (below `−1` both sides hold). -/
private lemma slice_le_cos_iff {κ : ℝ} (hκ : κ ≤ 1) (y : ℝ) :
    κ ≤ cos y ↔ cos (arccos κ) ≤ cos y := by
  rcases le_or_gt (-1) κ with h | h
  · rw [cos_arccos h hκ]
  · rw [arccos_of_le_neg_one h.le, cos_pi]
    exact ⟨fun _ => neg_one_le_cos y, fun _ => h.le.trans (neg_one_le_cos y)⟩

/-- `ov(0, b, δ) = 0`. -/
private lemma slice_ovR_zero_left {b δ : ℝ} (hb : b ∈ Icc 0 π) (hδ : δ ∈ Icc 0 π) :
    ovR 0 b δ = 0 := by
  have h1 := min_le_left (0 : ℝ) (δ + b)
  have h2 := le_max_left (-0 : ℝ) (δ - b)
  rw [ovR, max_eq_left (by linarith), max_eq_left (by linarith [hb.2, hδ.2])]
  norm_num

/-- `ov(b, 0, δ) = 0`. -/
private lemma slice_ovR_zero_right {b δ : ℝ} (hb : b ∈ Icc 0 π) (hδ : δ ∈ Icc 0 π) :
    ovR b 0 δ = 0 := by
  have h1 := min_le_right b (δ + 0)
  have h2 := le_max_right (-b) (δ - 0)
  rw [ovR, max_eq_left (by linarith), max_eq_left (by linarith [hb.2, hδ.2])]
  norm_num

/-- The length of `{θ ∈ [−π, π] : cos θ ≥ κ₁, cos(θ − δ) ≥ κ₂}` is `ov(arccos κ₁, arccos κ₂, δ)` for
every `κ₁, κ₂` (the clamped `arccos`). -/
private lemma slice_vol_arcs' {δ : ℝ} (hδ : δ ∈ Icc 0 π) (κ₁ κ₂ : ℝ) :
    volume.real (Icc (-π) π ∩ {θ | κ₁ ≤ cos θ ∧ κ₂ ≤ cos (θ - δ)}) =
      ovR (arccos κ₁) (arccos κ₂) δ := by
  have hb : ∀ κ, arccos κ ∈ Icc 0 π := fun κ => ⟨arccos_nonneg κ, arccos_le_pi κ⟩
  rcases lt_or_ge 1 κ₁ with hk1 | hk1
  · have he : Icc (-π) π ∩ {θ | κ₁ ≤ cos θ ∧ κ₂ ≤ cos (θ - δ)} = ∅ :=
      eq_empty_of_forall_notMem fun θ hθ => by linarith [hθ.2.1, cos_le_one θ]
    rw [he, measureReal_empty, arccos_of_one_le hk1.le, slice_ovR_zero_left (hb κ₂) hδ]
  rcases lt_or_ge 1 κ₂ with hk2 | hk2
  · have he : Icc (-π) π ∩ {θ | κ₁ ≤ cos θ ∧ κ₂ ≤ cos (θ - δ)} = ∅ :=
      eq_empty_of_forall_notMem fun θ hθ => by linarith [hθ.2.2, cos_le_one (θ - δ)]
    rw [he, measureReal_empty, arccos_of_one_le hk2.le, slice_ovR_zero_right (hb κ₁) hδ]
  rw [← slice_vol_arcs (hb κ₁) (hb κ₂) hδ]
  congr 2
  ext θ
  simp only [mem_ofPred_eq, slice_le_cos_iff hk1, slice_le_cos_iff hk2]

/-! ### The circle `S(n₀ᗮ)` -/

private lemma slice_finrank_orth {n₀ : E 3} (h0 : ‖n₀‖ = 1) :
    Module.finrank ℝ (ℝ ∙ n₀)ᗮ = 2 := by
  have hn0 : n₀ ≠ 0 := by rintro rfl; simp at h0
  have : Fact (Module.finrank ℝ (E 3) = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact Submodule.finrank_orthogonal_span_singleton hn0

/-- A unit vector of the plane `n₀ᗮ` orthogonal to a given nonzero `u ∈ n₀ᗮ`. -/
private lemma slice_exists_unit_orth {n₀ : E 3} (h0 : ‖n₀‖ = 1) {u : (ℝ ∙ n₀)ᗮ} (hu : u ≠ 0) :
    ∃ e : (ℝ ∙ n₀)ᗮ, ‖e‖ = 1 ∧ ⟪u, e⟫ = 0 := by
  have hfr := slice_finrank_orth h0
  have : Fact (Module.finrank ℝ (ℝ ∙ n₀)ᗮ = 1 + 1) := ⟨by rw [hfr]⟩
  have hW : Module.finrank ℝ (ℝ ∙ u)ᗮ = 1 := Submodule.finrank_orthogonal_span_singleton hu
  have : Nontrivial (ℝ ∙ u)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ u)ᗮ)
  have hw' : (w : (ℝ ∙ n₀)ᗮ) ≠ 0 := fun h => hw (Subtype.ext h)
  refine ⟨‖(w : (ℝ ∙ n₀)ᗮ)‖⁻¹ • (w : (ℝ ∙ n₀)ᗮ), ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw')]
  · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2,
      mul_zero]

/-- The frame of the circle: `e ⊥ u₁` unit in `n₀ᗮ` with `⟨e, u₂⟩ = √(1 − ⟨u₁, u₂⟩²) ≥ 0`. -/
private lemma slice_exists_frame {n₀ : E 3} (h0 : ‖n₀‖ = 1) {u₁ u₂ : (ℝ ∙ n₀)ᗮ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ∃ e : (ℝ ∙ n₀)ᗮ, ‖e‖ = 1 ∧ ⟪u₁, e⟫ = 0 ∧ ⟪e, u₂⟫ = √(1 - ⟪u₁, u₂⟫ ^ 2) := by
  have hu11 : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁]; norm_num
  have hu22 : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂]; norm_num
  have hu21 : ⟪u₂, u₁⟫ = ⟪u₁, u₂⟫ := real_inner_comm u₁ u₂
  have hwu₁ : ⟪u₁, u₂ - ⟪u₁, u₂⟫ • u₁⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hu11]; ring
  have hww : ⟪u₂ - ⟪u₁, u₂⟫ • u₁, u₂ - ⟪u₁, u₂⟫ • u₁⟫ = 1 - ⟪u₁, u₂⟫ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hu11, hu22, hu21]
    ring
  have hnw : ‖u₂ - ⟪u₁, u₂⟫ • u₁‖ = √(1 - ⟪u₁, u₂⟫ ^ 2) := by
    rw [← hww, real_inner_self_eq_norm_sq, sqrt_sq (norm_nonneg _)]
  have hred : ∀ e : (ℝ ∙ n₀)ᗮ, ⟪u₁, e⟫ = 0 → ⟪e, u₂⟫ = ⟪e, u₂ - ⟪u₁, u₂⟫ • u₁⟫ := by
    intro e he
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm u₁ e, he, mul_zero, sub_zero]
  by_cases hw0 : u₂ - ⟪u₁, u₂⟫ • u₁ = 0
  · have hu0 : u₁ ≠ 0 := by rintro rfl; simp at hu₁
    obtain ⟨e, he, hue⟩ := slice_exists_unit_orth h0 hu0
    refine ⟨e, he, hue, ?_⟩
    rw [hred e hue, ← hnw, hw0, inner_zero_right, norm_zero]
  · set w := u₂ - ⟪u₁, u₂⟫ • u₁ with hw
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [real_inner_smul_right, hwu₁, mul_zero]
    · rw [hred _ (by rw [real_inner_smul_right, hwu₁, mul_zero]), real_inner_smul_left,
        real_inner_self_eq_norm_sq, ← hnw]
      field_simp

/-- The normalised measure on a circle `S(K)`, `K = span{e₁, e₂}` (orthonormal), of a set cut out
by a measurable `S ⊆ E 3`: the normalised length of the angles `θ ∈ [−π, π]` with
`cos θ e₁ + sin θ e₂ ∈ S`. -/
private lemma slice_omegaOf_plane {K : Submodule ℝ (E 3)} {e₁ e₂ : E 3} (h₁ : ‖e₁‖ = 1)
    (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0) (hK : plane2 e₁ e₂ = K) {S : Set (E 3)}
    (hS : MeasurableSet S) :
    (omegaOf K).real {v : sphere (0 : K) 1 | ((v : K) : E 3) ∈ S} =
      volume.real (Icc (-π) π ∩ {θ | cos θ • e₁ + sin θ • e₂ ∈ S}) / (2 * π) := by
  subst hK
  set T : Set (sphere (0 : plane2 e₁ e₂) 1) := {v | ((v : plane2 e₁ e₂) : E 3) ∈ S} with hT
  have hTm : MeasurableSet T :=
    hS.preimage (continuous_subtype_val.comp continuous_subtype_val).measurable
  have hg : Measurable (T.indicator (1 : sphere (0 : plane2 e₁ e₂) 1 → ℝ)) :=
    measurable_one.indicator hTm
  have hM : ∀ v, |T.indicator (1 : sphere (0 : plane2 e₁ e₂) 1 → ℝ) v| ≤ 1 := by
    intro v; by_cases hv : v ∈ T <;> simp [hv]
  have h := integral_circle h₁ h₂ h₁₂ hg hM
  rw [integral_indicator_one hTm] at h
  rw [h]
  congr 1
  have hU : MeasurableSet {θ : ℝ | cos θ • e₁ + sin θ • e₂ ∈ S} :=
    hS.preimage (by fun_prop : Continuous fun θ : ℝ => cos θ • e₁ + sin θ • e₂).measurable
  have hfun : (fun θ => T.indicator (1 : sphere (0 : plane2 e₁ e₂) 1 → ℝ)
      (circlePt e₁ e₂ h₁ h₂ h₁₂ θ)) =
      {θ : ℝ | cos θ • e₁ + sin θ • e₂ ∈ S}.indicator (1 : ℝ → ℝ) := by
    funext θ
    by_cases hθ : cos θ • e₁ + sin θ • e₂ ∈ S
    · rw [indicator_of_mem (show θ ∈ {θ : ℝ | cos θ • e₁ + sin θ • e₂ ∈ S} from hθ),
        indicator_of_mem (show circlePt e₁ e₂ h₁ h₂ h₁₂ θ ∈ T from hθ)]
      rfl
    · rw [indicator_of_notMem (show θ ∉ {θ : ℝ | cos θ • e₁ + sin θ • e₂ ∈ S} from hθ),
        indicator_of_notMem (show circlePt e₁ e₂ h₁ h₂ h₁₂ θ ∉ T from hθ)]
  rw [hfun, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← integral_Icc_eq_integral_Ioc, integral_indicator_one hU, measureReal_restrict_apply hU,
    inter_comm]

/-- **Two arcs of a circle.** For unit `u₁, u₂` in the plane `n₀ᗮ` and any `κ₁, κ₂`, the normalised
measure of `{v ∈ S(n₀ᗮ) : κ₁ ≤ ⟨v, u₁⟩ ∧ κ₂ ≤ ⟨v, u₂⟩}` is
`ov(arccos κ₁, arccos κ₂, arccos ⟨u₁, u₂⟩)/(2π)` (the clamped `arccos` makes the empty and full arcs
come out right). -/
theorem omegaOf_two_arcs {n₀ : E 3} (h0 : ‖n₀‖ = 1) {u₁ u₂ : (ℝ ∙ n₀)ᗮ} (hu₁ : ‖u₁‖ = 1)
    (hu₂ : ‖u₂‖ = 1) (κ₁ κ₂ : ℝ) :
    (omegaOf (ℝ ∙ n₀)ᗮ).real {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 |
        κ₁ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u₁⟫ ∧ κ₂ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u₂⟫} =
      ovR (arccos κ₁) (arccos κ₂) (arccos ⟪u₁, u₂⟫) / (2 * π) := by
  obtain ⟨e, he, hue, heu₂⟩ := slice_exists_frame h0 hu₁ hu₂
  have hgI : ⟪u₁, u₂⟫ ∈ Icc (-1 : ℝ) 1 := by
    have h := abs_real_inner_le_norm u₁ u₂
    rw [hu₁, hu₂, one_mul] at h
    exact abs_le.1 h
  have h₁ : ‖(u₁ : E 3)‖ = 1 := by rw [Submodule.norm_coe]; exact hu₁
  have h₂ : ‖(e : E 3)‖ = 1 := by rw [Submodule.norm_coe]; exact he
  have h₁₂ : ⟪(u₁ : E 3), (e : E 3)⟫ = 0 := by rw [← Submodule.coe_inner]; exact hue
  have hK : plane2 (u₁ : E 3) (e : E 3) = (ℝ ∙ n₀)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact u₁.2
      · exact e.2
    · rw [finrank_plane2 h₁ h₂ h₁₂, slice_finrank_orth h0]
  have hS : MeasurableSet {x : E 3 | κ₁ ≤ ⟪x, (u₁ : E 3)⟫ ∧ κ₂ ≤ ⟪x, (u₂ : E 3)⟫} := by
    change MeasurableSet ({x : E 3 | κ₁ ≤ ⟪x, (u₁ : E 3)⟫} ∩ {x : E 3 | κ₂ ≤ ⟪x, (u₂ : E 3)⟫})
    have hm : ∀ u : E 3, Measurable fun x : E 3 => ⟪x, u⟫ := fun u =>
      (continuous_id.inner continuous_const).measurable
    exact (measurableSet_le measurable_const (hm _)).inter
      (measurableSet_le measurable_const (hm _))
  have hset : {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 |
      κ₁ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u₁⟫ ∧ κ₂ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u₂⟫} =
      {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | ((v : (ℝ ∙ n₀)ᗮ) : E 3) ∈
        {x : E 3 | κ₁ ≤ ⟪x, (u₁ : E 3)⟫ ∧ κ₂ ≤ ⟪x, (u₂ : E 3)⟫}} := by
    ext v
    simp only [mem_ofPred_eq, Submodule.coe_inner]
  rw [hset, slice_omegaOf_plane h₁ h₂ h₁₂ hK hS]
  congr 1
  have hθ : {θ : ℝ | cos θ • (u₁ : E 3) + sin θ • (e : E 3) ∈
      {x : E 3 | κ₁ ≤ ⟪x, (u₁ : E 3)⟫ ∧ κ₂ ≤ ⟪x, (u₂ : E 3)⟫}} =
      {θ | κ₁ ≤ cos θ ∧ κ₂ ≤ cos (θ - arccos ⟪u₁, u₂⟫)} := by
    have hu11 : ⟪(u₁ : E 3), (u₁ : E 3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, h₁]; norm_num
    have he1 : ⟪(e : E 3), (u₁ : E 3)⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
    have hu12 : ⟪(u₁ : E 3), (u₂ : E 3)⟫ = ⟪u₁, u₂⟫ := (Submodule.coe_inner _ _ _).symm
    have he2 : ⟪(e : E 3), (u₂ : E 3)⟫ = √(1 - ⟪u₁, u₂⟫ ^ 2) := by
      rw [← Submodule.coe_inner]; exact heu₂
    ext θ
    simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left, hu11, he1, hu12, he2,
      cos_sub, cos_arccos hgI.1 hgI.2, sin_arccos]
    ring_nf
  rw [hθ, slice_vol_arcs' ⟨arccos_nonneg _, arccos_le_pi _⟩]

/-! ### The latitude slice about `n₀` -/

private lemma slice_sqrt_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - t ^ 2) :=
  sqrt_pos.2 (by nlinarith [ht.1, ht.2])

private lemma slice_inner_self {n : E 3} (h : ‖n‖ = 1) : ⟪n, n⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h]; norm_num

/-- `u_j = ρ_j⁻¹ (n_j − h_j n₀)`: the unit projection of `n_j` to the plane `n₀ᗮ`. -/
private def slice_u {n₀ : E 3} (h0 : ‖n₀‖ = 1) (n : E 3) : (ℝ ∙ n₀)ᗮ :=
  ⟨(√(1 - ⟪n₀, n⟫ ^ 2))⁻¹ • (n - ⟪n₀, n⟫ • n₀), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, slice_inner_self h0]
    ring⟩

private lemma slice_coe_u {n₀ : E 3} (h0 : ‖n₀‖ = 1) (n : E 3) :
    ((slice_u h0 n : (ℝ ∙ n₀)ᗮ) : E 3) = (√(1 - ⟪n₀, n⟫ ^ 2))⁻¹ • (n - ⟪n₀, n⟫ • n₀) := rfl

/-- `⟨v, n_j⟩ = ρ_j ⟨v, u_j⟩` for `v ⊥ n₀`. -/
private lemma slice_inner_v {n₀ n : E 3} (h0 : ‖n₀‖ = 1) (hh : ⟪n₀, n⟫ ∈ Ioo (-1 : ℝ) 1)
    (v : (ℝ ∙ n₀)ᗮ) : ⟪(v : E 3), n⟫ = √(1 - ⟪n₀, n⟫ ^ 2) * ⟪v, slice_u h0 n⟫ := by
  have hv : ⟪(v : E 3), n₀⟫ = 0 := by rw [real_inner_comm]; exact inner_orthogonal_singleton v
  rw [Submodule.coe_inner, slice_coe_u, real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (slice_sqrt_pos hh).ne', one_mul, inner_sub_right, real_inner_smul_right, hv,
    mul_zero, sub_zero]

private lemma slice_norm_u {n₀ n : E 3} (h0 : ‖n₀‖ = 1) (hn : ‖n‖ = 1)
    (hh : ⟪n₀, n⟫ ∈ Ioo (-1 : ℝ) 1) : ‖slice_u h0 n‖ = 1 := by
  have hr := slice_sqrt_pos hh
  have hnorm : ‖n - ⟪n₀, n⟫ • n₀‖ = √(1 - ⟪n₀, n⟫ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    congr 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, slice_inner_self h0,
      slice_inner_self hn, real_inner_comm n₀ n]
    ring
  rw [← Submodule.norm_coe, slice_coe_u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
    hnorm, inv_mul_cancel₀ hr.ne']

/-- `⟨u₁, u₂⟩ = cos δ = (g₁₂ − h₁ h₂)/(ρ₁ ρ₂)`. -/
private lemma slice_inner_u {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1)
    (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1) :
    ⟪slice_u h0 n₁, slice_u h0 n₂⟫ = cosDelta n₀ n₁ n₂ := by
  have hr1 := slice_sqrt_pos hh1
  have hr2 := slice_sqrt_pos hh2
  rw [Submodule.coe_inner, slice_coe_u, slice_coe_u, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, slice_inner_self h0, real_inner_comm n₀ n₁,
    cosDelta]
  field_simp
  ring

/-- At angle `x ∈ (0, π)` from `n₀`, the point `cos x n₀ + sin x v` lies in `capT n_j c_j` iff
`κ_j(cos x) ≤ ⟨v, u_j⟩`. -/
private lemma slice_mem_capT_iff {n₀ n : E 3} (h0 : ‖n₀‖ = 1) (hh : ⟪n₀, n⟫ ∈ Ioo (-1 : ℝ) 1)
    (c : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) (v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1) :
    geodPolar n₀ h0 (v, x) ∈ capT n c ↔
      kap ⟪n₀, n⟫ c (cos x) ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), slice_u h0 n⟫ := by
  have hr := slice_sqrt_pos hh
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hsx : √(1 - cos x ^ 2) = sin x := by rw [← sin_sq, sqrt_sq hs.le]
  change c ≤ ⟪((geodPolar n₀ h0 (v, x) : sphere (0 : E 3) 1) : E 3), n⟫ ↔ _
  rw [coe_geodPolar, geod, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    slice_inner_v h0 hh, kap_def, hsx, div_le_iff₀ (mul_pos hs hr)]
  constructor <;> intro h <;> nlinarith

/-- The section of `C₁ ∩ C₂ ∩ C₀ᶜ` at angle `x ∈ (0, π)` from `n₀` has normalised measure
`F(cos x)/(2π)` below the height `c₀`, and is empty above it. -/
private lemma slice_section_eq {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1) (c₁ c₂ c₀ : ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 π) :
    (omegaOf (ℝ ∙ n₀)ᗮ).real
        {v | geodPolar n₀ h0 (v, x) ∈ capT n₁ c₁ ∩ capT n₂ c₂ ∩ (capT n₀ c₀)ᶜ} =
      (if cos x < c₀ then bandF n₀ n₁ n₂ c₁ c₂ (cos x) else 0) / (2 * π) := by
  have hcos : ∀ v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1,
      ⟪((geodPolar n₀ h0 (v, x) : sphere (0 : E 3) 1) : E 3), n₀⟫ = cos x := fun v => by
    rw [coe_geodPolar]; exact inner_geod_left h0 (inner_orthogonal_singleton _) x
  split_ifs with hc
  · have hset : {v | geodPolar n₀ h0 (v, x) ∈ capT n₁ c₁ ∩ capT n₂ c₂ ∩ (capT n₀ c₀)ᶜ} =
        {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 |
          kap ⟪n₀, n₁⟫ c₁ (cos x) ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), slice_u h0 n₁⟫ ∧
            kap ⟪n₀, n₂⟫ c₂ (cos x) ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), slice_u h0 n₂⟫} := by
      ext v
      have h0c : geodPolar n₀ h0 (v, x) ∉ capT n₀ c₀ := by
        change ¬ (c₀ ≤ _)
        rw [hcos]
        exact not_le.2 hc
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, slice_mem_capT_iff h0 hh1 c₁ hx,
        slice_mem_capT_iff h0 hh2 c₂ hx]
      tauto
    rw [hset, omegaOf_two_arcs h0 (slice_norm_u h0 h1 hh1) (slice_norm_u h0 h2 hh2),
      slice_inner_u h0 hh1 hh2]
    rfl
  · have he : {v | geodPolar n₀ h0 (v, x) ∈ capT n₁ c₁ ∩ capT n₂ c₂ ∩ (capT n₀ c₀)ᶜ} = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => hv.2 ?_
      change c₀ ≤ _
      rw [hcos]
      exact not_lt.1 hc
    rw [he, measureReal_empty, zero_div]

/-- `0 ≤ ov(b₁, b₂, δ) ≤ 3π` for `b₁, b₂, δ ∈ [0, π]`. -/
private lemma slice_ovR_abs_le {b₁ b₂ δ : ℝ} (h1 : b₁ ∈ Icc 0 π) (h2 : b₂ ∈ Icc 0 π)
    (hδ : δ ∈ Icc 0 π) : |ovR b₁ b₂ δ| ≤ 3 * π := by
  have hm1 := min_le_left b₁ (δ + b₂)
  have hm2 := le_max_left (-b₁) (δ - b₂)
  have hA : max 0 (min b₁ (δ + b₂) - max (-b₁) (δ - b₂)) ≤ 2 * π :=
    max_le (by linarith [pi_pos]) (by linarith [h1.2])
  have hB : max 0 (b₁ + b₂ + δ - 2 * π) ≤ π :=
    max_le pi_pos.le (by linarith [h1.2, h2.2, hδ.2])
  rw [ovR, abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))]
  linarith

private lemma slice_measurable_bandF (n₀ n₁ n₂ : E 3) (c₁ c₂ : ℝ) :
    Measurable (bandF n₀ n₁ n₂ c₁ c₂) := by
  have hk : ∀ h c : ℝ, Measurable (kap h c) := fun h c => by
    unfold kap Sausage.Census.BonfLeaf.LensDeriv.kab
    fun_prop
  have hov : Continuous fun p : ℝ × ℝ => ovR p.1 p.2 (arccos (cosDelta n₀ n₁ n₂)) := by
    unfold ovR
    fun_prop
  exact hov.measurable.comp ((continuous_arccos.measurable.comp (hk _ _)).prodMk
    (continuous_arccos.measurable.comp (hk _ _)))

/-- **The slice formula for `T_b`.** For unit `n₀, n₁, n₂` with `h_j = ⟨n₀, n_j⟩ ∈ (−1, 1)`, any
thresholds `c₁, c₂` and `c₀ ∈ [−1, 1]`: `4π · s(C₁ ∩ C₂ ∩ C₀ᶜ) = ∫_{−1}^{c₀} ov(β₁(z), β₂(z), δ) dz`
(`C_j = capT n_j c_j`). -/
theorem tb_eq_integral {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1) (c₁ c₂ : ℝ) {c₀ : ℝ}
    (hc0 : c₀ ∈ Icc (-1 : ℝ) 1) :
    4 * π * (omega 3).real (capT n₁ c₁ ∩ capT n₂ c₂ ∩ (capT n₀ c₀)ᶜ) =
      ∫ z in (-1 : ℝ)..c₀, bandF n₀ n₁ n₂ c₁ c₂ z := by
  have hA : MeasurableSet (capT n₁ c₁ ∩ capT n₂ c₂ ∩ (capT n₀ c₀)ᶜ) :=
    ((measurableSet_capT _ _).inter (measurableSet_capT _ _)).inter (measurableSet_capT _ _).compl
  set G : ℝ → ℝ := fun z => if z < c₀ then bandF n₀ n₁ n₂ c₁ c₂ z else 0 with hG
  have hGm : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (slice_measurable_bandF n₀ n₁ n₂ c₁ c₂) measurable_const
  have hGb : ∀ z, |G z| ≤ 3 * π := by
    intro z
    simp only [hG]
    split_ifs
    · exact slice_ovR_abs_le ⟨arccos_nonneg _, arccos_le_pi _⟩
        ⟨arccos_nonneg _, arccos_le_pi _⟩ ⟨arccos_nonneg _, arccos_le_pi _⟩
    · rw [abs_zero]; positivity
  have hGint : ∀ a b, IntervalIntegrable G volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := 3 * π)).mono_fun hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖G z‖ ≤ ‖3 * π‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 3 * π)]
    exact hGb z
  rw [measureReal_geodPolar (by norm_num : 2 ≤ 3) h0 hA]
  have h2pi : ∫ t in (0 : ℝ)..π, sin t ^ (3 - 2) = 2 := by
    simp only [show (3 : ℕ) - 2 = 1 by norm_num, pow_one, integral_sin, cos_zero, cos_pi]; norm_num
  rw [h2pi]
  have hcongr : ∫ x in (0 : ℝ)..π, (omegaOf (ℝ ∙ n₀)ᗮ).real
      {w | geodPolar n₀ h0 (w, x) ∈ capT n₁ c₁ ∩ capT n₂ c₂ ∩ (capT n₀ c₀)ᶜ} * sin x ^ (3 - 2) =
      ∫ x in (0 : ℝ)..π, (G ∘ cos) x * (-sin x) / (-(2 * π)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le pi_pos.le] at hx
    simp only [show (3 : ℕ) - 2 = 1 by norm_num, pow_one, Function.comp]
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h; simp
    rcases eq_or_lt_of_le hx.2 with h' | h'
    · subst h'; simp
    rw [slice_section_eq h0 h1 h2 hh1 hh2 c₁ c₂ c₀ ⟨h, h'⟩, mul_neg, neg_div_neg_eq]
    ring
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := π)
    (f := cos) (f' := fun x => -sin x) (g := G) continuous_cos.continuousOn
    (fun x _ => hasDerivAt_cos x) (fun x hx => by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at hx
      exact neg_nonpos.2 (sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
  rw [cos_zero, cos_pi] at hsub
  have hsplit : ∫ z in (-1 : ℝ)..1, G z = ∫ z in (-1 : ℝ)..c₀, bandF n₀ n₁ n₂ c₁ c₂ z := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hGint (-1) c₀) (hGint c₀ 1)]
    have hR : ∫ z in c₀..1, G z = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall fun z hz => ?_)).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hc0.2] at hz
      simp only [hG, not_lt.2 hz.1.le, ite_false]
    have hL : ∫ z in (-1 : ℝ)..c₀, G z = ∫ z in (-1 : ℝ)..c₀, bandF n₀ n₁ n₂ c₁ c₂ z := by
      rw [intervalIntegral.integral_of_le hc0.1, intervalIntegral.integral_of_le hc0.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      simp only [hG, hz.2, ite_true]
    rw [hL, hR, add_zero]
  rw [hcongr, intervalIntegral.integral_div, hsub, intervalIntegral.integral_symm (-1 : ℝ) 1,
    hsplit]
  field_simp
  ring

end Sausage.Small.K4Lat
