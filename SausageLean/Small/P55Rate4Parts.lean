import SausageLean.Small.P55Rate4Div

/-!
# The two-cut parts of a wall in `ℝ³`: bounds, monotonicity, reflections

`lem:parts-mono` (pass-7c label) for two cuts, the case of a 4-code pair. The wall is the ball
`B_ρ` of `ℝ³`, cut by `H_k = {w₀ ≥ t_k}` and `H_l = {⟨w, n_θ⟩ ≥ t_l}`,
`n_θ = cos θ e₀ + sin θ e₁`. `v₂ = vol(B_ρ ∩ H_k ∩ H_l)` is `v2part`; `v₀`, the part outside both
cuts, is `v0part`.

* `cap_theta_eq`: `vol(B_ρ ∩ H_l) = cap(ρ, t_l)`, by the reflection of `ℝ³` swapping `e₀` and `n_θ`.
* `v2part_le_left`, `v2part_le_right`, and inclusion–exclusion `v0part_eq`.
* `it:pm-mono`: `v₂` is non-decreasing in `ρ` and non-increasing in `t_k`, `t_l` (`v2part_mono`),
  `v₀` non-decreasing in all three (`v0part_mono`), by inclusion of the sets; and `v₂` is
  non-increasing in `θ ∈ [0, π]` for every sign of the thresholds (`v2part_anti_theta`), by
  two-point symmetrisation: the reflection exchanging `n_{θ₁}` and `n_{θ₂}` carries the part of the
  `θ₂`-body outside the `θ₁`-body into the part of the `θ₁`-body outside the `θ₂`-body.
* the sign reflections `v2part_refl_right`, `v2part_refl_left`, `v0part_eq_neg`, by the coordinate
  reflections and `w ↦ −w`; the planes bounding the cuts are null.
* the remark after `it:pm-mono`: clamping a threshold to `[−1, 1]` changes nothing when `ρ ≤ 1`
  (`v2part_clamp_left`, `v2part_clamp_right`).
* `measurable_v2part_comp`: `v₂` is measurable in its parameters.
-/

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage

/-- `v₀`, the part of the wall outside both cuts. -/
def v0part (ρ tk tl θ : ℝ) : ℝ :=
  (volume (closedBall (0 : E 3) ρ ∩ {w | w 0 < tk} ∩
    {w | Real.cos θ * w 0 + Real.sin θ * w 1 < tl})).toReal

/-! ### Measure-theoretic tools -/

private lemma aux_pm_fin {ρ : ℝ} {S : Set (E 3)} (h : S ⊆ closedBall (0 : E 3) ρ) :
    volume S ≠ ⊤ :=
  measure_ne_top_of_subset h (measure_closedBall_lt_top (x := (0 : E 3)) (r := ρ)).ne

/-- A linear isometry carries a measurable set to one of the same volume. -/
private lemma aux_pm_iso (σ : E 3 ≃ₗᵢ[ℝ] E 3) {S T : Set (E 3)} (hT : MeasurableSet T)
    (h : ∀ w, w ∈ S ↔ σ w ∈ T) : volume S = volume T := by
  have : S = σ ⁻¹' T := Set.ext h
  rw [this, σ.measurePreserving.measure_preimage hT.nullMeasurableSet]

/-- A plane `{⟨w, n⟩ = c}`, `n ≠ 0`, is null. -/
private lemma aux_pm_plane_null {n : E 3} (hn : n ≠ 0) (f : E 3 → ℝ) (hf : ∀ w, f w = ⟪w, n⟫)
    (c : ℝ) : volume {w : E 3 | f w = c} = 0 := by
  have hnn : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.2 hn
  set p : E 3 := (c / ⟪n, n⟫) • n
  have hp : ⟪p, n⟫ = c := by
    simp only [p, real_inner_smul_left]; field_simp
  refine measure_mono_null (t := (AffineSubspace.mk' p (ℝ ∙ n)ᗮ : Set (E 3))) ?_
    (Measure.addHaar_affineSubspace _ _ ?_)
  · intro w hw
    simp only [mem_ofPred_eq, hf] at hw
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_comm w n,
      real_inner_comm p n, hw, hp, sub_self]
  · intro htop
    have : p + n ∈ AffineSubspace.mk' p (ℝ ∙ n)ᗮ := by rw [htop]; exact AffineSubspace.mem_top _ _ _
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact hnn this

/-- Two sets that differ by a null set have the same volume. -/
private lemma aux_pm_ae {S T N : Set (E 3)} (h1 : S ⊆ T) (h2 : T ⊆ S ∪ N) (hN : volume N = 0) :
    volume S = volume T :=
  le_antisymm (measure_mono h1)
    ((measure_mono h2).trans ((measure_union_le _ _).trans (by rw [hN, add_zero])))

private lemma aux_pm_e0_ne : e3 0 ≠ 0 := ne_zero_of_norm_ne_zero (by rw [norm_e3]; norm_num)

private lemma aux_pm_n_ne (θ : ℝ) : nTheta θ ≠ 0 :=
  ne_zero_of_norm_ne_zero (by rw [norm_nTheta]; norm_num)

private lemma aux_pm_null0 (c : ℝ) : volume {w : E 3 | w 0 = c} = 0 :=
  aux_pm_plane_null aux_pm_e0_ne _ (fun w => (inner_e3 w 0).symm) c

private lemma aux_pm_nullθ (θ c : ℝ) :
    volume {w : E 3 | Real.cos θ * w 0 + Real.sin θ * w 1 = c} = 0 :=
  aux_pm_plane_null (aux_pm_n_ne θ) _ (fun w => (inner_nTheta w θ).symm) c

private lemma aux_pm_abs_le (w : E 3) {n : E 3} (hn : ‖n‖ = 1) : |⟪w, n⟫| ≤ ‖w‖ := by
  have := abs_real_inner_le_norm w n; rwa [hn, mul_one] at this

private lemma aux_pm_ball (σ : E 3 ≃ₗᵢ[ℝ] E 3) (ρ : ℝ) (w : E 3) :
    σ w ∈ closedBall (0 : E 3) ρ ↔ w ∈ closedBall (0 : E 3) ρ := by
  simp only [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]

private lemma aux_pm_meas (ρ tk tl θ : ℝ) :
    MeasurableSet (closedBall (0 : E 3) ρ ∩ {w | tk ≤ w 0} ∩
      {w | tl ≤ Real.cos θ * w 0 + Real.sin θ * w 1}) :=
  (measurableSet_closedBall.inter (measurableSet_le measurable_const (by fun_prop))).inter
    (measurableSet_le measurable_const (by fun_prop))

/-! ### Reflections -/

private lemma aux_pm_refl_flip (K : Submodule ℝ (E 3)) [K.HasOrthogonalProjection] (w x : E 3) :
    ⟪K.reflection w, x⟫ = ⟪w, K.reflection x⟫ := by
  rw [LinearIsometryEquiv.inner_map_eq_flip, Submodule.reflection_symm]

/-- The reflection across `m^⊥`: `⟨σw, x⟩ = ⟨w, x⟩ − 2 (⟨m, w⟩/‖m‖²) ⟨m, x⟩`. -/
private lemma aux_pm_refl_inner (m w x : E 3) :
    ⟪(ℝ ∙ m)ᗮ.reflection w, x⟫ = ⟪w, x⟫ - 2 * (⟪m, w⟫ / ‖m‖ ^ 2) * ⟪m, x⟫ := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [inner_neg_left, inner_sub_left, real_inner_smul_left, two_smul, inner_add_left,
    RCLike.ofReal_real_eq_id, id]
  ring

/-- The coordinate reflection `w_i ↦ −w_i`. -/
private lemma aux_pm_refl_coord (i j : Fin 3) (w : E 3) :
    ((ℝ ∙ e3 i)ᗮ.reflection w) j = if i = j then -w j else w j := by
  rw [← inner_e3, aux_pm_refl_inner, norm_e3, inner_e3_e3, real_inner_comm w (e3 i), inner_e3,
    inner_e3]
  split_ifs with h
  · subst h; ring
  · ring

/-- The reflection swapping `e₀` and `n_θ`. -/
private lemma aux_pm_swap (θ : ℝ) : ∃ σ : E 3 ≃ₗᵢ[ℝ] E 3, ∀ w, (σ w) 0 = ⟪w, nTheta θ⟫ := by
  refine ⟨(ℝ ∙ (nTheta θ - e3 0))ᗮ.reflection, fun w => ?_⟩
  have h : (ℝ ∙ (nTheta θ - e3 0))ᗮ.reflection (nTheta θ) = e3 0 :=
    Submodule.reflection_sub (by rw [norm_nTheta, norm_e3])
  have h' := congrArg (ℝ ∙ (nTheta θ - e3 0))ᗮ.reflection h
  rw [Submodule.reflection_reflection] at h'
  rw [← inner_e3, aux_pm_refl_flip, ← h']

/-! ### Non-negativity, one-cut bounds, inclusion–exclusion -/

theorem v2part_nonneg (ρ tk tl θ : ℝ) : 0 ≤ v2part ρ tk tl θ := ENNReal.toReal_nonneg

theorem v0part_nonneg (ρ tk tl θ : ℝ) : 0 ≤ v0part ρ tk tl θ := ENNReal.toReal_nonneg

/-- **The cut `{t_l ≤ ⟨w, n_θ⟩}` of the ball has the cap's volume** (`lem:parts-mono` `it:pm-cap`,
pass-7c label): the reflection of `ℝ³` exchanging `e₀` and `n_θ` carries it onto
`B_ρ ∩ {w₀ ≥ t_l}`. -/
theorem cap_theta_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (tl θ : ℝ) :
    (volume (closedBall (0 : E 3) ρ ∩ {w | tl ≤ Real.cos θ * w 0 + Real.sin θ * w 1})).toReal =
      capF ρ tl := by
  obtain ⟨σ, hσ⟩ := aux_pm_swap θ
  rw [← cap3_eq hρ, cap3]
  congr 1
  refine aux_pm_iso σ (measurableSet_closedBall.inter
    (measurableSet_le measurable_const (by fun_prop))) fun w => ?_
  simp only [mem_inter_iff, mem_ofPred_eq, aux_pm_ball, hσ, inner_nTheta]

theorem v2part_le_left {ρ : ℝ} (hρ : 0 ≤ ρ) (tk tl θ : ℝ) : v2part ρ tk tl θ ≤ capF ρ tk := by
  rw [← cap3_eq hρ, cap3, v2part]
  exact ENNReal.toReal_mono (aux_pm_fin inter_subset_left) (measure_mono inter_subset_left)

theorem v2part_le_right {ρ : ℝ} (hρ : 0 ≤ ρ) (tk tl θ : ℝ) : v2part ρ tk tl θ ≤ capF ρ tl := by
  rw [← cap_theta_eq hρ tl θ, v2part]
  exact ENNReal.toReal_mono (aux_pm_fin inter_subset_left)
    (measure_mono fun w ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩)

/-- **Inclusion–exclusion**: `v₀ = vol − cap(ρ, t_k) − cap(ρ, t_l) + v₂`. -/
theorem v0part_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (tk tl θ : ℝ) :
    v0part ρ tk tl θ = capF ρ (-ρ) - capF ρ tk - capF ρ tl + v2part ρ tk tl θ := by
  set B := closedBall (0 : E 3) ρ
  set Hk : Set (E 3) := {w | tk ≤ w 0}
  set Hl : Set (E 3) := {w | tl ≤ Real.cos θ * w 0 + Real.sin θ * w 1}
  have hHk : MeasurableSet Hk := measurableSet_le measurable_const (by fun_prop)
  have hHl : MeasurableSet Hl := measurableSet_le measurable_const (by fun_prop)
  have e1 := measure_inter_add_sdiff (μ := volume) B (hHk.union hHl)
  have e2 := measure_union_add_inter (μ := volume) (t := B ∩ Hl) (B ∩ Hk)
    (measurableSet_closedBall.inter hHl)
  rw [inter_union_distrib_left] at e1
  have hv0 : B \ (Hk ∪ Hl) = B ∩ {w | w 0 < tk} ∩
      {w | Real.cos θ * w 0 + Real.sin θ * w 1 < tl} := by
    ext w; simp only [B, Hk, Hl, mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq, not_or,
      not_le, and_assoc]
  have hv2 : B ∩ Hk ∩ (B ∩ Hl) = B ∩ Hk ∩ Hl := by
    ext w; simp only [mem_inter_iff]; tauto
  rw [hv0] at e1
  rw [hv2] at e2
  have fB : volume B ≠ ⊤ := aux_pm_fin subset_rfl
  have fU : volume (B ∩ Hk ∪ B ∩ Hl) ≠ ⊤ := aux_pm_fin (union_subset inter_subset_left
    inter_subset_left)
  have f0 : volume (B ∩ {w | w 0 < tk} ∩ {w | Real.cos θ * w 0 + Real.sin θ * w 1 < tl}) ≠ ⊤ :=
    aux_pm_fin (inter_subset_left.trans inter_subset_left)
  have f2 : volume (B ∩ Hk ∩ Hl) ≠ ⊤ := aux_pm_fin (inter_subset_left.trans inter_subset_left)
  have fk : volume (B ∩ Hk) ≠ ⊤ := aux_pm_fin inter_subset_left
  have fl : volume (B ∩ Hl) ≠ ⊤ := aux_pm_fin inter_subset_left
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_add fU f0] at r1
  rw [ENNReal.toReal_add fU f2, ENNReal.toReal_add fk fl] at r2
  have hvol : (volume B).toReal = capF ρ (-ρ) := vol3_eq hρ
  have hk : (volume (B ∩ Hk)).toReal = capF ρ tk := cap3_eq hρ tk
  have hl : (volume (B ∩ Hl)).toReal = capF ρ tl := cap_theta_eq hρ tl θ
  unfold v0part v2part
  linarith

/-! ### `it:pm-mono` -/

/-- **`lem:parts-mono` `it:pm-mono`** (pass-7c label): `v₂` is non-decreasing in `ρ` and
non-increasing in `t_k`, `t_l`; the sets are nested. -/
theorem v2part_mono {ρ ρ' tk tk' tl tl' : ℝ} (hρ : ρ ≤ ρ') (hk : tk' ≤ tk) (hl : tl' ≤ tl)
    (θ : ℝ) : v2part ρ tk tl θ ≤ v2part ρ' tk' tl' θ := by
  unfold v2part
  refine ENNReal.toReal_mono (aux_pm_fin (ρ := ρ')
    (inter_subset_left.trans inter_subset_left)) (measure_mono ?_)
  rintro w ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨closedBall_subset_closedBall hρ h1, le_trans hk h2⟩, le_trans hl h3⟩

/-- **`lem:parts-mono` `it:pm-mono`** (pass-7c label): `v₀` is non-decreasing in `ρ`, `t_k`,
`t_l`; the sets are nested. -/
theorem v0part_mono {ρ ρ' tk tk' tl tl' : ℝ} (hρ : ρ ≤ ρ') (hk : tk ≤ tk') (hl : tl ≤ tl')
    (θ : ℝ) : v0part ρ tk tl θ ≤ v0part ρ' tk' tl' θ := by
  unfold v0part
  refine ENNReal.toReal_mono (aux_pm_fin (ρ := ρ')
    (inter_subset_left.trans inter_subset_left)) (measure_mono ?_)
  rintro w ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨closedBall_subset_closedBall hρ h1, lt_of_lt_of_le h2 hk⟩, lt_of_lt_of_le h3 hl⟩

/-- **`lem:parts-mono` `it:pm-mono` in `θ`** (pass-7c label): `v₂` is non-increasing in
`θ ∈ [0, π]`, for every sign of `t_k`, `t_l`. Two-point symmetrisation: with `m = n_{θ₂} − n_{θ₁}`
and `σ` the reflection across `m^⊥`, `σ` fixes the ball, exchanges `n_{θ₁}` and `n_{θ₂}`, and does
not decrease `w₀` on `{⟨w, m⟩ > 0}` (as `⟨e₀, m⟩ = cos θ₂ − cos θ₁ ≤ 0`); so it carries the part of
the `θ₂`-body outside the `θ₁`-body into the part of the `θ₁`-body outside the `θ₂`-body. -/
theorem v2part_anti_theta {ρ tk tl θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hπ : θ₂ ≤ π) :
    v2part ρ tk tl θ₂ ≤ v2part ρ tk tl θ₁ := by
  set P₁ := closedBall (0 : E 3) ρ ∩ {w | tk ≤ w 0} ∩
    {w | tl ≤ Real.cos θ₁ * w 0 + Real.sin θ₁ * w 1}
  set P₂ := closedBall (0 : E 3) ρ ∩ {w | tk ≤ w 0} ∩
    {w | tl ≤ Real.cos θ₂ * w 0 + Real.sin θ₂ * w 1}
  have hP₁ : MeasurableSet P₁ := aux_pm_meas ρ tk tl θ₁
  have hP₂ : MeasurableSet P₂ := aux_pm_meas ρ tk tl θ₂
  set m : E 3 := nTheta θ₂ - nTheta θ₁
  set σ := (ℝ ∙ m)ᗮ.reflection
  have hσ2 : σ (nTheta θ₂) = nTheta θ₁ :=
    Submodule.reflection_sub (by rw [norm_nTheta, norm_nTheta])
  have hσ1 : σ (nTheta θ₁) = nTheta θ₂ := by rw [← hσ2, Submodule.reflection_reflection]
  have hσin : ∀ w x, ⟪σ w, x⟫ = ⟪w, x⟫ - 2 * (⟪m, w⟫ / ‖m‖ ^ 2) * ⟪m, x⟫ :=
    aux_pm_refl_inner m
  have hσfl : ∀ w x, ⟪σ w, x⟫ = ⟪w, σ x⟫ := aux_pm_refl_flip _
  have hme : ⟪m, e3 0⟫ ≤ 0 := by
    rw [real_inner_comm, inner_sub_right, inner_nTheta, inner_nTheta]
    simp only [e3, PiLp.single_apply]
    norm_num
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 hπ h12
  have hsub : P₂ \ P₁ ⊆ σ ⁻¹' (P₁ \ P₂) := by
    rintro w ⟨⟨⟨hb, hk⟩, hl⟩, hn⟩
    simp only [P₁, mem_inter_iff, mem_ofPred_eq, hb, hk, true_and, not_le] at hn
    simp only [mem_ofPred_eq, ← inner_nTheta] at hl hn
    have hmw : 0 < ⟪m, w⟫ := by
      rw [real_inner_comm, inner_sub_right]; linarith
    have hx0 : w 0 ≤ (σ w) 0 := by
      rw [← inner_e3 (σ w) 0, hσin, inner_e3]
      have : 0 ≤ ⟪m, w⟫ / ‖m‖ ^ 2 := div_nonneg hmw.le (sq_nonneg _)
      nlinarith
    simp only [P₁, P₂, mem_preimage, mem_sdiff, mem_inter_iff, mem_ofPred_eq, aux_pm_ball,
      ← inner_nTheta, hσfl, hσ1, hσ2, not_and, not_le]
    exact ⟨⟨⟨hb, hk.trans hx0⟩, hl⟩, fun _ => hn⟩
  have e1 := measure_inter_add_sdiff (μ := volume) P₂ hP₁
  have e2 := measure_inter_add_sdiff (μ := volume) P₁ hP₂
  have hle : volume (P₂ \ P₁) ≤ volume (P₁ \ P₂) := by
    refine (measure_mono hsub).trans (le_of_eq ?_)
    exact σ.measurePreserving.measure_preimage (hP₁.diff hP₂).nullMeasurableSet
  have hmain : volume P₂ ≤ volume P₁ := by
    rw [← e1, ← e2, inter_comm]
    exact add_le_add le_rfl hle
  exact ENNReal.toReal_mono (aux_pm_fin (inter_subset_left.trans inter_subset_left)) hmain

/-! ### The sign reflections -/

/-- **Reflecting the second cut**: `v₂(t_k, t_l, θ) = cap(ρ, t_k) − v₂(t_k, −t_l, π − θ)`. The part
of `B_ρ ∩ H_k` outside `H_l` is carried onto `B_ρ ∩ H_k ∩ {⟨w, n_{π−θ}⟩ > −t_l}` by
`w₁ ↦ −w₁`; its boundary plane is null. -/
theorem v2part_refl_right {ρ : ℝ} (hρ : 0 ≤ ρ) (tk tl θ : ℝ) :
    v2part ρ tk tl θ = capF ρ tk - v2part ρ tk (-tl) (π - θ) := by
  set B := closedBall (0 : E 3) ρ
  set Hk : Set (E 3) := {w | tk ≤ w 0}
  set Hl : Set (E 3) := {w | tl ≤ Real.cos θ * w 0 + Real.sin θ * w 1}
  have hHl : MeasurableSet Hl := measurableSet_le measurable_const (by fun_prop)
  have e1 := measure_inter_add_sdiff (μ := volume) (B ∩ Hk) hHl
  set T' : Set (E 3) := B ∩ Hk ∩ {w | -tl < Real.cos (π - θ) * w 0 + Real.sin (π - θ) * w 1}
  set T : Set (E 3) := B ∩ Hk ∩ {w | -tl ≤ Real.cos (π - θ) * w 0 + Real.sin (π - θ) * w 1}
  have hT' : MeasurableSet T' := (measurableSet_closedBall.inter
    (measurableSet_le measurable_const (by fun_prop))).inter
      (measurableSet_lt measurable_const (by fun_prop))
  have h1 : volume ((B ∩ Hk) \ Hl) = volume T' := by
    refine aux_pm_iso (ℝ ∙ e3 1)ᗮ.reflection hT' fun w => ?_
    simp only [T', B, Hk, Hl, mem_sdiff, mem_inter_iff, mem_ofPred_eq, aux_pm_ball,
      Real.cos_pi_sub, Real.sin_pi_sub, not_le]
    have c0 : ((ℝ ∙ e3 1)ᗮ.reflection w) 0 = w 0 := by rw [aux_pm_refl_coord]; simp
    have c1 : ((ℝ ∙ e3 1)ᗮ.reflection w) 1 = -w 1 := by rw [aux_pm_refl_coord]; simp
    rw [c0, c1]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have h2 : volume T' = volume T := by
    refine aux_pm_ae (N := {w | Real.cos (π - θ) * w 0 + Real.sin (π - θ) * w 1 = -tl})
      (fun w ⟨a, b⟩ => ⟨a, mem_ofPred.2 (le_of_lt b)⟩) ?_ (aux_pm_nullθ _ _)
    rintro w ⟨a, b⟩
    rcases lt_or_eq_of_le (mem_ofPred.1 b) with b | b
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr b.symm
  rw [h1, h2] at e1
  have r := congrArg ENNReal.toReal e1
  rw [ENNReal.toReal_add (aux_pm_fin (inter_subset_left.trans inter_subset_left))
    (aux_pm_fin (inter_subset_left.trans inter_subset_left))] at r
  have hk : (volume (B ∩ Hk)).toReal = capF ρ tk := cap3_eq hρ tk
  unfold v2part
  linarith

/-- **Reflecting the first cut**: `v₂(t_k, t_l, θ) = cap(ρ, t_l) − v₂(−t_k, t_l, π − θ)`. The part
of `B_ρ ∩ H_l` outside `H_k` is carried onto `B_ρ ∩ {w₀ > −t_k} ∩ {⟨w, n_{π−θ}⟩ ≥ t_l}` by
`w₀ ↦ −w₀`; its boundary plane is null. -/
theorem v2part_refl_left {ρ : ℝ} (hρ : 0 ≤ ρ) (tk tl θ : ℝ) :
    v2part ρ tk tl θ = capF ρ tl - v2part ρ (-tk) tl (π - θ) := by
  set B := closedBall (0 : E 3) ρ
  set Hk : Set (E 3) := {w | tk ≤ w 0}
  set Hl : Set (E 3) := {w | tl ≤ Real.cos θ * w 0 + Real.sin θ * w 1}
  have hHk : MeasurableSet Hk := measurableSet_le measurable_const (by fun_prop)
  have e1 := measure_inter_add_sdiff (μ := volume) (B ∩ Hl) hHk
  have hA : B ∩ Hl ∩ Hk = B ∩ Hk ∩ Hl := by ext w; simp only [mem_inter_iff]; tauto
  rw [hA] at e1
  set T' : Set (E 3) := B ∩ {w | -tk < w 0} ∩
    {w | tl ≤ Real.cos (π - θ) * w 0 + Real.sin (π - θ) * w 1}
  set T : Set (E 3) := B ∩ {w | -tk ≤ w 0} ∩
    {w | tl ≤ Real.cos (π - θ) * w 0 + Real.sin (π - θ) * w 1}
  have hT' : MeasurableSet T' := (measurableSet_closedBall.inter
    (measurableSet_lt measurable_const (by fun_prop))).inter
      (measurableSet_le measurable_const (by fun_prop))
  have h1 : volume ((B ∩ Hl) \ Hk) = volume T' := by
    refine aux_pm_iso (ℝ ∙ e3 0)ᗮ.reflection hT' fun w => ?_
    simp only [T', B, Hk, Hl, mem_sdiff, mem_inter_iff, mem_ofPred_eq, aux_pm_ball,
      aux_pm_refl_coord, Real.cos_pi_sub, Real.sin_pi_sub, not_le]
    norm_num
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
  have h2 : volume T' = volume T := by
    refine aux_pm_ae (N := {w | w 0 = -tk})
      (fun w ⟨⟨a, b⟩, c⟩ => ⟨⟨a, mem_ofPred.2 (le_of_lt b)⟩, c⟩) ?_
      (aux_pm_null0 _)
    rintro w ⟨⟨a, b⟩, c⟩
    rcases lt_or_eq_of_le (mem_ofPred.1 b) with b | b
    · exact Or.inl ⟨⟨a, b⟩, c⟩
    · exact Or.inr b.symm
  rw [h1, h2] at e1
  have r := congrArg ENNReal.toReal e1
  rw [ENNReal.toReal_add (aux_pm_fin (inter_subset_left.trans inter_subset_left))
    (aux_pm_fin (inter_subset_left.trans inter_subset_left))] at r
  have hl : (volume (B ∩ Hl)).toReal = capF ρ tl := cap_theta_eq hρ tl θ
  unfold v2part
  linarith

/-- **`v₀` is a `v₂` of the opposite thresholds**: `w ↦ −w`; the boundary planes are null. -/
theorem v0part_eq_neg {ρ : ℝ} (hρ : 0 ≤ ρ) (tk tl θ : ℝ) :
    v0part ρ tk tl θ = v2part ρ (-tk) (-tl) θ := by
  have _ := hρ
  set B := closedBall (0 : E 3) ρ
  set T' : Set (E 3) := B ∩ {w | w 0 ≤ tk} ∩ {w | Real.cos θ * w 0 + Real.sin θ * w 1 ≤ tl}
  have h1 : volume (B ∩ {w | w 0 < tk} ∩ {w | Real.cos θ * w 0 + Real.sin θ * w 1 < tl}) =
      volume T' := by
    refine aux_pm_ae (N := {w | w 0 = tk} ∪ {w | Real.cos θ * w 0 + Real.sin θ * w 1 = tl})
      (fun w ⟨⟨a, b⟩, c⟩ => ⟨⟨a, mem_ofPred.2 (le_of_lt b)⟩, mem_ofPred.2 (le_of_lt c)⟩) ?_
      (measure_union_null (aux_pm_null0 _) (aux_pm_nullθ _ _))
    rintro w ⟨⟨a, b⟩, c⟩
    rcases lt_or_eq_of_le (mem_ofPred.1 b) with b | b
    · rcases lt_or_eq_of_le (mem_ofPred.1 c) with c | c
      · exact Or.inl ⟨⟨a, b⟩, c⟩
      · exact Or.inr (Or.inr c)
    · exact Or.inr (Or.inl b)
  have h2 : volume T' = volume (B ∩ {w | -tk ≤ w 0} ∩
      {w | -tl ≤ Real.cos θ * w 0 + Real.sin θ * w 1}) := by
    refine aux_pm_iso (LinearIsometryEquiv.neg ℝ) (aux_pm_meas ρ (-tk) (-tl) θ) fun w => ?_
    simp only [T', B, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff,
      LinearIsometryEquiv.coe_neg, PiLp.neg_apply, norm_neg]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith⟩
  unfold v0part v2part
  rw [h1, h2]

/-! ### Clamping the thresholds to `[−1, 1]` -/

private lemma aux_pm_capF_zero {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : ρ ≤ t) : capF ρ t = 0 := by
  have : tClamp ρ t = ρ := by
    unfold tClamp; rw [min_eq_right ht, max_eq_right (by linarith)]
  rw [capF, this]; ring

private lemma aux_pm_low_left {ρ a b : ℝ} (ha : a ≤ -ρ) (hb : b ≤ -ρ) (tl θ : ℝ) :
    v2part ρ a tl θ = v2part ρ b tl θ := by
  unfold v2part
  congr 2
  ext w
  simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
  have hw : -‖w‖ ≤ w 0 := by
    have := aux_pm_abs_le w (norm_e3 0); rw [inner_e3] at this; exact neg_le_of_abs_le this
  constructor <;> rintro ⟨⟨h1, _⟩, h3⟩ <;> exact ⟨⟨h1, by linarith⟩, h3⟩

private lemma aux_pm_low_right {ρ a b : ℝ} (ha : a ≤ -ρ) (hb : b ≤ -ρ) (tk θ : ℝ) :
    v2part ρ tk a θ = v2part ρ tk b θ := by
  unfold v2part
  congr 2
  ext w
  simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
  have hw : -‖w‖ ≤ Real.cos θ * w 0 + Real.sin θ * w 1 := by
    have := aux_pm_abs_le w (norm_nTheta θ); rw [inner_nTheta] at this
    exact neg_le_of_abs_le this
  constructor <;> rintro ⟨h1, _⟩ <;> exact ⟨h1, by linarith [h1.1]⟩

/-- **Clamping `t_k` to `[−1, 1]` changes nothing when `ρ ≤ 1`** (the remark after
`lem:parts-mono` `it:pm-mono`, pass-7c label). -/
theorem v2part_clamp_left {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (tk tl θ : ℝ) :
    v2part ρ (max (-1) (min tk 1)) tl θ = v2part ρ tk tl θ := by
  rcases le_total tk 1 with h1 | h1
  · rcases le_total (-1) tk with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
    · rw [min_eq_left h1, max_eq_left h2]
      exact aux_pm_low_left (by linarith) (by linarith) tl θ
  · rw [min_eq_right h1, max_eq_right (by norm_num)]
    have z1 := v2part_le_left hρ 1 tl θ
    have z2 := v2part_le_left hρ tk tl θ
    rw [aux_pm_capF_zero hρ hρ1] at z1
    rw [aux_pm_capF_zero hρ (hρ1.trans h1)] at z2
    linarith [v2part_nonneg ρ 1 tl θ, v2part_nonneg ρ tk tl θ]

/-- **Clamping `t_l` to `[−1, 1]` changes nothing when `ρ ≤ 1`** (the remark after
`lem:parts-mono` `it:pm-mono`, pass-7c label). -/
theorem v2part_clamp_right {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (tk tl θ : ℝ) :
    v2part ρ tk (max (-1) (min tl 1)) θ = v2part ρ tk tl θ := by
  rcases le_total tl 1 with h1 | h1
  · rcases le_total (-1) tl with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
    · rw [min_eq_left h1, max_eq_left h2]
      exact aux_pm_low_right (by linarith) (by linarith) tk θ
  · rw [min_eq_right h1, max_eq_right (by norm_num)]
    have z1 := v2part_le_right hρ tk 1 θ
    have z2 := v2part_le_right hρ tk tl θ
    rw [aux_pm_capF_zero hρ hρ1] at z1
    rw [aux_pm_capF_zero hρ (hρ1.trans h1)] at z2
    linarith [v2part_nonneg ρ tk 1 θ, v2part_nonneg ρ tk tl θ]

/-! ### Measurability in the parameters -/

/-- `x ↦ v₂(r(x), a(x), b(x), θ)` is measurable for measurable `r`, `a`, `b`: the set
`{(x, w) : ‖w‖ ≤ r(x), a(x) ≤ w₀, b(x) ≤ ⟨w, n_θ⟩}` is measurable in `ℝ × ℝ³`. -/
theorem measurable_v2part_comp {r a b : ℝ → ℝ} (hr : Measurable r) (ha : Measurable a)
    (hb : Measurable b) (θ : ℝ) : Measurable fun x => v2part (r x) (a x) (b x) θ := by
  set S : Set (ℝ × E 3) := {p | ‖p.2‖ ≤ r p.1} ∩ {p | a p.1 ≤ p.2 0} ∩
    {p | b p.1 ≤ Real.cos θ * p.2 0 + Real.sin θ * p.2 1}
  have hS : MeasurableSet S :=
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have h := measurable_measure_prodMk_left (ν := (volume : Measure (E 3))) hS
  have heq : ∀ x, Prod.mk x ⁻¹' S = closedBall (0 : E 3) (r x) ∩ {w | a x ≤ w 0} ∩
      {w | b x ≤ Real.cos θ * w 0 + Real.sin θ * w 1} := by
    intro x; ext w
    simp only [S, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
  simp only [heq] at h
  exact ENNReal.measurable_toReal.comp h

end Sausage.Small.P55
