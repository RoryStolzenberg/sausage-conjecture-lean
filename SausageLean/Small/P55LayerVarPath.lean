import SausageLean.Small.P55Defs
import SausageLean.Csikos.GramPath

/-!
# The Gram path of `lem:layer-var`: independent triples, the pair angles, and the charge

For tuples `F` (at `s = 0`) and `E` (at `s = 1`) with `⟨f_i, f_j⟩ ≥ ⟨e_i, e_j⟩`, a path `X(s)`
realising `A(s) = (1 − s)H₀ + sH₁` (`H₀`, `H₁` the Gram matrices of `F`, `E`):

* **Independent triples** (`lem:layer-var` `it:lv-path`): if three of the `f_i` are linearly
  independent, so are the corresponding three `x_i(s)` for `0 ≤ s < 1`, since
  `‖Σ c_i x_i(s)‖² = (1 − s)‖Σ c_i f_i‖² + s‖Σ c_i e_i‖²` (`linearIndependent_three_of_gramSeg`,
  `GP3_of_gramSeg`). The hypothesis is on the start configuration `F`.
* **The pair angles** `γ(s) = arccos((1 − s)g₀ + s g₁)` (`pathAngle`): continuous on `[0, 1]`,
  differentiable on `[0, 1)` with `γ′ = −(g₁ − g₀)/√(1 − A²) ≥ 0`, strictly increasing when
  `g₁ < g₀`.
* **The charge** (the proof of `lem:layer-box` `it:lb-table`): a function on `[0, 1]` whose
  derivative is at least `−Σ_q γ_q′ h(γ_q)` for a bounded Borel `h ≥ 0` loses at most
  `Σ_q ∫_{γ_q(0)}^{γ_q(1)} h` (`charge_le`), by `sub_le_integral_of_hasDeriv_right_of_le` and the
  change of variables `∫₀¹ h(γ)γ′ = ∫_{γ(0)}^{γ(1)} h`, valid for every bounded Borel `h`.
-/

open MeasureTheory Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Csikos

/-! ### Independent triples along the path -/

/-- `‖Σ_i c_i z_i‖² = Σ_i Σ_j c_i c_j ⟨z_i, z_j⟩`. -/
theorem norm_sq_sum_smul {d n : ℕ} (z : Fin n → E d) (c : Fin n → ℝ) :
    ‖∑ i, c i • z i‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪z i, z j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- **Independent triples persist on `[0, 1)`** (`lem:layer-var` `it:lv-path`): if `f_a, f_b, f_c`
are linearly independent and `X` realises `(1 − s)H₀ + sH₁` with `0 ≤ s < 1`, then
`x_a, x_b, x_c` are linearly independent. -/
theorem linearIndependent_three_of_gramSeg {d k : ℕ} {Y₀ Y₁ X : Fin k → E d} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hX : Matrix.gram ℝ X = gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s) {a b c : Fin k}
    (h : LinearIndependent ℝ ![Y₀ a, Y₀ b, Y₀ c]) : LinearIndependent ℝ ![X a, X b, X c] := by
  set σ : Fin 3 → Fin k := ![a, b, c]
  have hX' : ∀ Z : Fin k → E d, ![Z a, Z b, Z c] = Z ∘ σ := fun Z => by
    funext i; fin_cases i <;> rfl
  rw [hX'] at h ⊢
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have hent : ∀ i j, ⟪X (σ i), X (σ j)⟫ =
      (1 - s) * ⟪Y₀ (σ i), Y₀ (σ j)⟫ + s * ⟪Y₁ (σ i), Y₁ (σ j)⟫ := by
    intro i j
    have := congrFun (congrFun hX (σ i)) (σ j)
    simpa [Matrix.gram_apply, gramSeg_apply] using this
  have hnorm : ‖∑ i, g i • (X ∘ σ) i‖ ^ 2 =
      (1 - s) * ‖∑ i, g i • (Y₀ ∘ σ) i‖ ^ 2 + s * ‖∑ i, g i • (Y₁ ∘ σ) i‖ ^ 2 := by
    rw [norm_sq_sum_smul, norm_sq_sum_smul, norm_sq_sum_smul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, hent]
    ring
  rw [hg, norm_zero] at hnorm
  have h1 : 0 ≤ ‖∑ i, g i • (Y₁ ∘ σ) i‖ ^ 2 := sq_nonneg _
  have h0 : 0 ≤ ‖∑ i, g i • (Y₀ ∘ σ) i‖ ^ 2 := sq_nonneg _
  have hz : ‖∑ i, g i • (Y₀ ∘ σ) i‖ ^ 2 = 0 := by nlinarith
  exact h g (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)) i

/-- **(H3) persists on `[0, 1)`**: `GP3 F` gives `GP3 (X s)` for `0 ≤ s < 1`. -/
theorem GP3_of_gramSeg {d k : ℕ} {Y₀ Y₁ X : Fin k → E d} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hX : Matrix.gram ℝ X = gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s) (h : GP3 Y₀) :
    GP3 X :=
  fun a b c hab hbc => linearIndependent_three_of_gramSeg hs0 hs1 hX (h a b c hab hbc)

/-- The first two of three linearly independent unit vectors have `|⟨u, v⟩| < 1`. -/
theorem abs_inner_lt_one_of_li {d : ℕ} {u v w : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : LinearIndependent ℝ ![u, v, w]) : |⟪u, v⟫| < 1 := by
  have hz := Fintype.linearIndependent_iff.1 h
  have hle : |⟪u, v⟫| ≤ 1 := by
    have := abs_real_inner_le_norm u v
    rwa [hu, hv, one_mul] at this
  refine lt_of_le_of_ne hle fun heq => ?_
  rcases abs_eq (zero_le_one' ℝ) |>.1 heq with h1 | h1
  · have h3 : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, h1]; ring
    have huv := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
    have := hz ![1, -1, 0] (by simp [Fin.sum_univ_three, huv]) 0
    simp at this
  · have h3 : ‖u + v‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu, hv, h1]; ring
    have huv := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    have := hz ![1, 1, 0] (by simp [Fin.sum_univ_three, huv]) 0
    simp at this

/-! ### The pair angles along the path -/

/-- `γ(s) = arccos((1 − s)g₀ + s g₁)`, the angle of a pair on the Gram path. -/
def pathAngle (g₀ g₁ s : ℝ) : ℝ := Real.arccos ((1 - s) * g₀ + s * g₁)

/-- `γ′(s) = −(g₁ − g₀)/√(1 − A(s)²)`. -/
def pathAngleDeriv (g₀ g₁ s : ℝ) : ℝ :=
  -(g₁ - g₀) / √(1 - ((1 - s) * g₀ + s * g₁) ^ 2)

theorem continuous_pathAngle (g₀ g₁ : ℝ) : Continuous (pathAngle g₀ g₁) :=
  Real.continuous_arccos.comp (by fun_prop)

private lemma aux_lv_arg_mem {g₀ g₁ s : ℝ} (h0 : -1 < g₀ ∧ g₀ < 1) (h1 : -1 ≤ g₁)
    (hle : g₁ ≤ g₀) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    -1 < (1 - s) * g₀ + s * g₁ ∧ (1 - s) * g₀ + s * g₁ < 1 := by
  constructor <;> nlinarith

/-- `γ` is differentiable on `[0, 1)`, with derivative `pathAngleDeriv`. -/
theorem hasDerivAt_pathAngle {g₀ g₁ s : ℝ} (h0 : -1 < g₀ ∧ g₀ < 1) (h1 : -1 ≤ g₁)
    (hle : g₁ ≤ g₀) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (pathAngle g₀ g₁) (pathAngleDeriv g₀ g₁ s) s := by
  obtain ⟨ha, hb⟩ := aux_lv_arg_mem h0 h1 hle hs0 hs1
  have hA : HasDerivAt (fun s => (1 - s) * g₀ + s * g₁) (g₁ - g₀) s := by
    have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const g₀).add
      ((hasDerivAt_id s).mul_const g₁)
    exact h.congr_deriv (by simp; ring)
  have h := (Real.hasDerivAt_arccos ha.ne' hb.ne).comp s hA
  refine h.congr_deriv ?_
  unfold pathAngleDeriv
  ring

theorem pathAngleDeriv_nonneg {g₀ g₁ : ℝ} (hle : g₁ ≤ g₀) (s : ℝ) : 0 ≤ pathAngleDeriv g₀ g₁ s :=
  div_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem pathAngleDeriv_eq_zero (g s : ℝ) : pathAngleDeriv g g s = 0 := by
  simp [pathAngleDeriv]

/-- `γ` is strictly increasing on `[0, 1]` when `g₁ < g₀`. -/
theorem strictMonoOn_pathAngle {g₀ g₁ : ℝ} (h0 : -1 < g₀ ∧ g₀ < 1) (h1 : -1 ≤ g₁)
    (hlt : g₁ < g₀) : StrictMonoOn (pathAngle g₀ g₁) (Icc 0 1) := by
  intro s hs t ht hst
  unfold pathAngle
  apply Real.arccos_lt_arccos <;> nlinarith [hs.1, hs.2, ht.1, ht.2]

theorem pathAngle_zero (g₀ g₁ : ℝ) : pathAngle g₀ g₁ 0 = Real.arccos g₀ := by
  simp [pathAngle]

theorem pathAngle_one (g₀ g₁ : ℝ) : pathAngle g₀ g₁ 1 = Real.arccos g₁ := by
  simp [pathAngle]

/-- The angle of a pair of the realised path is `pathAngle` of the end Gram entries. -/
theorem angle_eq_pathAngle {d k : ℕ} {Y₀ Y₁ X : Fin k → E d} (hY₀ : ∀ i, ‖Y₀ i‖ = 1)
    (hY₁ : ∀ i, ‖Y₁ i‖ = 1) {s : ℝ}
    (hX : Matrix.gram ℝ X = gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s) (i j : Fin k) :
    angle (X i) (X j) = pathAngle ⟪Y₀ i, Y₀ j⟫ ⟪Y₁ i, Y₁ j⟫ s := by
  have hn := norm_eq_one_of_gram_eq_gramSeg hY₀ hY₁ hX
  have e := congrFun (congrFun hX i) j
  simp only [Matrix.gram_apply, gramSeg_apply] at e
  rw [angle, hn i, hn j, mul_one, div_one, e, pathAngle]

/-- The Gram entries of the realised path lie between the end ones. -/
theorem inner_mem_of_gramSeg {d k : ℕ} {Y₀ Y₁ X : Fin k → E d} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hX : Matrix.gram ℝ X = gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s) {i j : Fin k}
    (hle : ⟪Y₁ i, Y₁ j⟫ ≤ ⟪Y₀ i, Y₀ j⟫) :
    ⟪Y₁ i, Y₁ j⟫ ≤ ⟪X i, X j⟫ ∧ ⟪X i, X j⟫ ≤ ⟪Y₀ i, Y₀ j⟫ := by
  have e := congrFun (congrFun hX i) j
  simp only [Matrix.gram_apply, gramSeg_apply] at e
  rw [e]
  constructor <;> nlinarith [hs.1, hs.2]

/-! ### The charge -/

private lemma aux_lv_image_Ioo {g₀ g₁ : ℝ} (h0 : -1 < g₀ ∧ g₀ < 1) (h1 : -1 ≤ g₁)
    (hlt : g₁ < g₀) :
    pathAngle g₀ g₁ '' Ioo 0 1 = Ioo (Real.arccos g₀) (Real.arccos g₁) := by
  have hm := strictMonoOn_pathAngle h0 h1 hlt
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩
    rw [← pathAngle_zero g₀ g₁, ← pathAngle_one g₀ g₁]
    exact ⟨hm ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hs) hs.1,
      hm (Ioo_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩ hs.2⟩
  · rw [← pathAngle_zero g₀ g₁, ← pathAngle_one g₀ g₁]
    exact intermediate_value_Ioo zero_le_one (continuous_pathAngle g₀ g₁).continuousOn

/-- **Change of variables along one pair** (the proof of `lem:layer-box` `it:lb-table`): for a
bounded Borel `h`, `s ↦ γ′(s) h(γ(s))` is integrable on `[0, 1]` and integrates to
`∫_{γ(0)}^{γ(1)} h`. -/
theorem integral_pathAngle_comp {g₀ g₁ : ℝ} (h0 : -1 < g₀ ∧ g₀ < 1) (h1 : -1 ≤ g₁)
    (hle : g₁ ≤ g₀) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ y, |h y| ≤ C) :
    IntegrableOn (fun s => pathAngleDeriv g₀ g₁ s * h (pathAngle g₀ g₁ s)) (Icc 0 1) ∧
      ∫ s in (0 : ℝ)..1, pathAngleDeriv g₀ g₁ s * h (pathAngle g₀ g₁ s) =
        ∫ y in Real.arccos g₀..Real.arccos g₁, h y := by
  rcases hle.lt_or_eq with hlt | heq
  · have hder : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (pathAngle g₀ g₁) (pathAngleDeriv g₀ g₁ s) (Ioo 0 1) s :=
      fun s hs => (hasDerivAt_pathAngle h0 h1 hle hs.1.le hs.2).hasDerivWithinAt
    have hinj : InjOn (pathAngle g₀ g₁) (Ioo 0 1) :=
      (strictMonoOn_pathAngle h0 h1 hlt).injOn.mono Ioo_subset_Icc_self
    have habs : ∀ s, |pathAngleDeriv g₀ g₁ s| = pathAngleDeriv g₀ g₁ s :=
      fun s => abs_of_nonneg (pathAngleDeriv_nonneg hle s)
    have hab : Real.arccos g₀ ≤ Real.arccos g₁ := Real.arccos_le_arccos hle
    have hint : IntegrableOn h (Ioo (Real.arccos g₀) (Real.arccos g₁)) :=
      Measure.integrableOn_of_bounded (M := C) (measure_Ioo_lt_top).ne hh.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC y)
    have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj
      h).1 (by rw [aux_lv_image_Ioo h0 h1 hlt]; exact hint)
    simp only [habs, smul_eq_mul] at hI
    refine ⟨(integrableOn_Icc_iff_integrableOn_Ioo).2 hI, ?_⟩
    have hE := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj h
    simp only [habs, smul_eq_mul, aux_lv_image_Ioo h0 h1 hlt] at hE
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hE]
  · subst heq
    simp [pathAngleDeriv_eq_zero]

/-- **The charge** (`lem:layer-box`, the step after `lem:layer-var` `it:lv-rate`): let `φ` be
continuous on `[0, 1]` and differentiable on `(0, 1)` with
`φ′(s) ≥ −Σ_q γ_q′(s) h_q(γ_q(s))`, `γ_q = pathAngle (g₀ q) (g₁ q)`, for bounded Borel `h_q`.
Then `φ(1) ≥ φ(0) − Σ_q ∫_{γ_q(0)}^{γ_q(1)} h_q`. -/
theorem charge_le {ι : Type*} [Fintype ι] {g₀ g₁ : ι → ℝ} (h0 : ∀ q, -1 < g₀ q ∧ g₀ q < 1)
    (h1 : ∀ q, -1 ≤ g₁ q) (hle : ∀ q, g₁ q ≤ g₀ q) {h : ι → ℝ → ℝ}
    (hh : ∀ q, Measurable (h q)) {C : ℝ} (hC : ∀ q y, |h q y| ≤ C) {φ φ' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc 0 1)) (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1,
      -∑ q, pathAngleDeriv (g₀ q) (g₁ q) s * h q (pathAngle (g₀ q) (g₁ q) s) ≤ φ' s) :
    φ 0 - ∑ q, ∫ y in Real.arccos (g₀ q)..Real.arccos (g₁ q), h q y ≤ φ 1 := by
  have hq := fun q => integral_pathAngle_comp (h0 q) (h1 q) (hle q) (hh q) (hC q)
  have hint : IntegrableOn (fun s => ∑ q, pathAngleDeriv (g₀ q) (g₁ q) s *
      h q (pathAngle (g₀ q) (g₁ q) s)) (Icc 0 1) :=
    integrable_finsetSum _ fun q _ => (hq q).1
  have hmain := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one
    hcont.neg (fun s hs => (hderiv s hs).neg.hasDerivWithinAt) hint
    (fun s hs => by have := hbound s hs; simp only [neg_le] at this ⊢; linarith)
  rw [intervalIntegral.integral_finsetSum fun q _ =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 (hq q).1] at hmain
  simp only [Pi.neg_apply] at hmain
  rw [Finset.sum_congr rfl fun q _ => (hq q).2] at hmain
  linarith

end Sausage.Small.P55
