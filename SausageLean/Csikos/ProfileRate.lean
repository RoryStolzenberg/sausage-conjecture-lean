import SausageLean.Csikos.Cprime

/-!
# `lem:profile-rate` along the Gram path

The quantitative form of the union inequality of `lem:Cprime`: when a `p`-tuple, `p ≤ d`, is
spread from `F` to `E`, the union of its caps of radius `x ≤ π/2` grows by at most
`Σ_{i<j} ∫_{γ^F_ij}^{γ^E_ij} v_d(x, γ) dγ`. The proof is the paper's: along the Gram path,
`Υ(s) = ω(⋃ cap(x_i(s), x)) − Σ_{i<j} ∫_{γ^F_ij}^{d_ij(s)} v_d(x, γ) dγ`, `d_ij = arccos A_ij`,
has `Υ′ = Σ_{i<j} (g_ij′/sin d_ij)(v_d(x, d_ij) − ν_ij) ≥ 0` by `cor:first-variation`, because
the uncovered part `W⁰_ij` of each wall lies in the wall ball `Ĥ_i ∩ Ĥ_j ∩ B^d`, whose volume
over `d κ_d` is `v_d(x, d_ij)`.

## The fixed statements

1. `vdRate d x γ` (def): `v_d(x, γ) = (1/2π)(1 − cos²x / cos²(γ/2))₊^{(d−2)/2}` for `γ < π`, and
   `0` for `γ ≥ π`; with `vdRate_nonneg`, `vdRate_le` (`≤ 1/2π`),
   `vdRate_le_vdRate_pi_div_two`, `measurable_vdRate`, `intervalIntegrable_vdRate`,
   `continuousAt_vdRate` (on `(0, π)`).
2. `neg_integral_pairJump_any_le`: the wall bound, `V_{d−2}(W⁰_ij) ≤ V_{d−2}(Ĥ_i ∩ Ĥ_j ∩ B^d)`,
   in the form the derivative of `cor:first-variation` carries it.
3. `profile_rate_of_pos_of_lt`: the inequality for `0 < x < π/2`.
4. `profile_rate_gram`: **`lem:profile-rate`** for every `x ∈ [0, π/2]`; at `x = 0` every cap is
   a null point, and `x = π/2` follows by continuity from below. Its statement is that of the
   cited `profile_rate` with `vdRate` for the identical definition `vd`; the hypothesis `1 ≤ p`
   is kept for that reason.
-/

open MeasureTheory Metric Set Filter Topology InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Csikos

/-! ### The wall rate `v_d` -/

/-- **`v_d(x, γ)` of `lem:profile-rate`**:
`v_d(x, γ) = (1/2π) (1 − cos²x / cos²(γ/2))₊^{(d−2)/2}` for `γ < π`, and `0` for `γ ≥ π`. -/
def vdRate (d : ℕ) (x γ : ℝ) : ℝ :=
  if γ < π then (max 0 (1 - Real.cos x ^ 2 / Real.cos (γ / 2) ^ 2)) ^ (((d : ℝ) - 2) / 2) / (2 * π)
  else 0

theorem vdRate_nonneg (d : ℕ) (x γ : ℝ) : 0 ≤ vdRate d x γ := by
  unfold vdRate
  split_ifs
  · exact div_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (by positivity)
  · exact le_rfl

theorem vdRate_le {d : ℕ} (hd : 2 ≤ d) (x γ : ℝ) : vdRate d x γ ≤ 1 / (2 * π) := by
  unfold vdRate
  split_ifs
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have hb : max 0 (1 - Real.cos x ^ 2 / Real.cos (γ / 2) ^ 2) ≤ 1 :=
      max_le zero_le_one
        (by have := div_nonneg (sq_nonneg (Real.cos x)) (sq_nonneg (Real.cos (γ / 2))); linarith)
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_one (le_max_left _ _) hb (by linarith)
  · positivity

/-- At `x = π/2` the rate is its maximum `1/(2π)` below `γ = π`, so `v_d(x, ·) ≤ v_d(π/2, ·)`. -/
theorem vdRate_le_vdRate_pi_div_two {d : ℕ} (hd : 2 ≤ d) (x γ : ℝ) :
    vdRate d x γ ≤ vdRate d (π / 2) γ := by
  by_cases hγ : γ < π
  · have h := vdRate_le hd x γ
    have h2 : vdRate d (π / 2) γ = 1 / (2 * π) := by
      simp [vdRate, hγ]
    rw [h2]
    exact h
  · simp [vdRate, hγ]

theorem measurable_vdRate (d : ℕ) (x : ℝ) : Measurable (vdRate d x) := by
  have h : vdRate d x = fun γ => if γ < π then
      (max 0 (1 - Real.cos x ^ 2 / Real.cos (γ / 2) ^ 2)) ^ (((d : ℝ) - 2) / 2) / (2 * π)
      else 0 := by
    funext γ; rfl
  rw [h]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const
  fun_prop

theorem intervalIntegrable_vdRate {d : ℕ} (hd : 2 ≤ d) (x a b : ℝ) :
    IntervalIntegrable (vdRate d x) volume a b := by
  refine (intervalIntegrable_const (c := 1 / (2 * π))).mono_fun
    (measurable_vdRate d x).aestronglyMeasurable (Eventually.of_forall fun γ => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (vdRate_nonneg d x γ),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  exact vdRate_le hd x γ

/-- `v_d(x, ·)` is continuous on `(0, π)`. -/
theorem continuousAt_vdRate {d : ℕ} (hd : 2 ≤ d) (x : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) :
    ContinuousAt (vdRate d x) γ := by
  have hcos : Real.cos (γ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hev : (fun γ => (max 0 (1 - Real.cos x ^ 2 / Real.cos (γ / 2) ^ 2)) ^
      (((d : ℝ) - 2) / 2) / (2 * π)) =ᶠ[𝓝 γ] vdRate d x := by
    filter_upwards [Iio_mem_nhds hγπ] with γ' hγ'
    simp [vdRate, show γ' < π from hγ']
  refine ContinuousAt.congr ?_ hev
  refine ContinuousAt.div_const ?_ _
  refine ContinuousAt.rpow_const ?_ (Or.inr ?_)
  · refine continuousAt_const.max (continuousAt_const.sub (continuousAt_const.div ?_ ?_))
    · exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).continuousAt
    · exact pow_ne_zero 2 hcos
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith

/-! ### The wall bound -/

variable {d : ℕ}

/-- **The wall bound of `lem:profile-rate`.** For the union (`Δ_ijΛ = −1[r = 0]`), minus the wall
integral of `cor:first-variation` is the `(d − 2)`-volume of the part `W⁰_ij` of the wall not
covered by the other caps, at most the volume of the whole wall ball `Ĥ_i ∩ Ĥ_j ∩ B^d`. -/
theorem neg_integral_pairJump_any_le (hd : 3 ≤ d) {k : ℕ} {Y : Fin k → E d} {i j : Fin k}
    (hij : i ≠ j) (hYi : ‖Y i‖ = 1) (hYj : ‖Y j‖ = 1) (hg : |⟪Y i, Y j⟫| < 1) (x : ℝ) :
    -(∫ u, (ball (0 : E d) 1).indicator
        (pairJump (fun v => decide (∃ m, v m = true)) Y x i j) u
        ∂planeMeasure (wallDir (Y i) (Y j)) (wallCentre (Y i) (Y j) (Real.cos x) (Real.cos x))) ≤
      (planeMeasure (wallDir (Y i) (Y j))
        (wallCentre (Y i) (Y j) (Real.cos x) (Real.cos x)) (closedBall 0 1)).toReal := by
  set μ := planeMeasure (wallDir (Y i) (Y j)) (wallCentre (Y i) (Y j) (Real.cos x) (Real.cos x))
  have hK : 0 < Module.finrank ℝ (wallDir (Y i) (Y j)) := by
    rw [finrank_wallDir hYi hYj hg, finrank_euclideanSpace_fin]; omega
  have hfin : μ (closedBall 0 1) ≠ ⊤ := by
    rw [planeMeasure_closedBall hK (fun k hk => inner_wallCentre_of_mem_wallDir hk _ _)
      zero_le_one]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [← integral_neg, ← measureReal_def, ← integral_indicator_one measurableSet_closedBall]
  have hpt : ∀ u, -(ball (0 : E d) 1).indicator
      (pairJump (fun v => decide (∃ m, v m = true)) Y x i j) u =
      (ball (0 : E d) 1).indicator (fun u => if ∀ m', m' ≠ i → m' ≠ j →
        capHalfVec Y (fun _ => x) u m' = false then (1 : ℝ) else 0) u := by
    intro u
    by_cases hu : u ∈ ball (0 : E d) 1
    · rw [indicator_of_mem hu, indicator_of_mem hu, pairJump, secondDiff_any hij, neg_neg]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, neg_zero]
  refine integral_mono_of_nonneg (Eventually.of_forall fun u => ?_)
    ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hfin))
    (Eventually.of_forall fun u => ?_)
  · change (0 : ℝ) ≤ _
    simp only [hpt u]
    refine indicator_nonneg (fun _ _ => ?_) u
    split_ifs <;> norm_num
  · simp only [hpt u]
    by_cases hu : u ∈ ball (0 : E d) 1
    · rw [indicator_of_mem hu, indicator_of_mem (ball_subset_closedBall hu), Pi.one_apply]
      split_ifs <;> norm_num
    · rw [indicator_of_notMem hu]
      exact indicator_nonneg (fun _ _ => zero_le_one) u

/-! ### The rate inequality for `0 < x < π/2` -/

/-- `∠(y_i, y_j) = arccos ⟨y_i, y_j⟩` for unit vectors. -/
theorem angle_eq_arccos_inner {y z : E d} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    angle y z = Real.arccos ⟪y, z⟫ := by
  unfold angle
  rw [hy, hz, mul_one, div_one]

/-- `lem:profile-rate` at a radius `0 < x < π/2`: the paper's proof. Along the Gram path the
function `Υ(s) = ω(⋃ cap(x_i(s), x)) − Σ_{i<j} ∫_{γ^F_ij}^{d_ij(s)} v_d(x, γ) dγ`,
`d_ij(s) = arccos A(s)_ij`, has `Υ′ = Σ_{i<j} (g_ij′/sin d_ij) (v_d(x, d_ij) − ν_ij) ≥ 0`, where
`ν_ij = V_{d−2}(W⁰_ij)/(d κ_d) ≤ V_{d−2}(Ĥ_i ∩ Ĥ_j ∩ B^d)/(d κ_d) = v_d(x, d_ij)`. -/
theorem profile_rate_of_pos_of_lt (hd : 3 ≤ d) {p : ℕ} (hpd : p ≤ d) (η f : Fin p → E d)
    (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {x : ℝ}
    (hx0 : 0 < x) (hx : x < π / 2) :
    (omega d).real (⋃ i, cap (η i) x) - (omega d).real (⋃ i, cap (f i) x) ≤
      ∑ i, ∑ j, if i < j then ∫ γ in angle (f i) (f j)..angle (η i) (η j), vdRate d x γ else 0 := by
  have hxπ : x < π := by linarith [Real.pi_pos]
  have hx2 : x ≠ π / 2 := hx.ne
  have hd2 : 2 ≤ d := by omega
  set Λ : (Fin p → Bool) → Bool := fun v => decide (∃ m, v m = true) with hΛ
  have hk : Fintype.card (Fin p) ≤ Module.finrank ℝ (E d) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]; exact hpd
  obtain ⟨X, hX0, hX1, hX⟩ := exists_gramPath η f hk
  set H₀ := Matrix.gram ℝ η with hH₀
  set H₁ := Matrix.gram ℝ f with hH₁
  set I : Fin p → Fin p → ℝ → ℝ := fun i j y => ∫ γ in angle (f i) (f j)..y, vdRate d x γ
    with hI
  set Θ : ℝ → ℝ := fun s => (omega d).real (capCombo (X s) (fun _ => x) Λ) with hΘ
  set R : ℝ → ℝ := fun s => ∑ i, ∑ j,
    if i < j then I i j (Real.arccos (gramSeg H₀ H₁ s i j)) else 0 with hR
  -- entries of the Gram matrices
  have hH₀e : ∀ i j, H₀ i j = ⟪η i, η j⟫ := fun i j => by rw [hH₀, Matrix.gram_apply]
  have hH₁e : ∀ i j, H₁ i j = ⟪f i, f j⟫ := fun i j => by rw [hH₁, Matrix.gram_apply]
  have hH₀lo : ∀ i j, -1 ≤ H₀ i j := fun i j => by
    rw [hH₀e]
    have := neg_le_of_abs_le (abs_real_inner_le_norm (η i) (η j))
    rwa [hη, hη, mul_one] at this
  have hH₁hi : ∀ i j, H₁ i j ≤ 1 := fun i j => by
    rw [hH₁e]
    have := real_inner_le_norm (f i) (f j)
    rwa [hf, hf, mul_one] at this
  -- continuity of `Υ = Θ − R` on `[0, 1]`
  have hΘc : ContinuousOn Θ (Icc 0 1) :=
    continuousOn_comp_gramPath (continuousOn_measureReal_capCombo hd2 Λ x)
      (fun L Y => measureReal_capCombo_linearIsometryEquiv L Y _ Λ) hη hf hX
  have hIc : ∀ i j, Continuous (I i j) := fun i j =>
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_vdRate hd2 x a b) _
  have hRc : Continuous R := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact (hIc i j).comp (Real.continuous_arccos.comp
        ((continuous_apply j).comp ((continuous_apply i).comp (continuous_gramSeg H₀ H₁))))
    · simp only [hij, ite_false]
      exact continuous_const
  -- the derivative of each pair term of `R`
  have hpair : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i j : Fin p, HasDerivAt
      (fun s => if i < j then I i j (Real.arccos (gramSeg H₀ H₁ s i j)) else 0)
      (if i < j then vdRate d x (Real.arccos (gramSeg H₀ H₁ s i j)) *
        (-(1 / √(1 - gramSeg H₀ H₁ s i j ^ 2)) * (H₁ i j - H₀ i j)) else 0) s := by
    intro s hs i j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      rcases (show H₀ i j ≤ H₁ i j by rw [hH₀e, hH₁e]; exact hle i j hij).eq_or_lt with hc | hc
      · have hconst : (fun s => I i j (Real.arccos (gramSeg H₀ H₁ s i j))) =
            fun _ => I i j (Real.arccos (H₀ i j)) := by
          funext s'
          rw [gramSeg_apply, ← hc]
          ring_nf
        rw [hconst, hc, sub_self, mul_zero, mul_zero]
        exact hasDerivAt_const _ _
      · have ha : gramSeg H₀ H₁ s i j = H₀ i j + s * (H₁ i j - H₀ i j) := by
          rw [gramSeg_apply]; ring
        have hlo : -1 < gramSeg H₀ H₁ s i j := by
          rw [ha]; nlinarith [hH₀lo i j, hs.1, sub_pos.2 hc]
        have hhi : gramSeg H₀ H₁ s i j < 1 := by
          rw [ha]; nlinarith [hH₁hi i j, hs.2, sub_pos.2 hc]
        have harc := (Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp s
          (hasDerivAt_gramSeg_apply H₀ H₁ i j s)
        have hint := intervalIntegral.integral_hasDerivAt_right
          (intervalIntegrable_vdRate hd2 x (angle (f i) (f j))
            (Real.arccos (gramSeg H₀ H₁ s i j)))
          (measurable_vdRate d x).stronglyMeasurable.stronglyMeasurableAtFilter
          (continuousAt_vdRate hd2 x (Real.arccos_pos.2 hhi) (Real.arccos_lt_pi.2 hlo))
        exact hint.comp s harc
    · simp only [hij, ite_false]
      exact hasDerivAt_const _ _
  -- the derivative of `Υ = Θ − R` on `(0, 1)` is `≥ 0`
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ D, 0 ≤ D ∧ HasDerivAt (fun s => Θ s - R s) D s := by
    intro s hs
    have hΘd := hasDerivAt_measureReal_capCombo_gramPath hd Λ hx0 hxπ hη hf hηi hfi hX hs
      (fun h => absurd h hx2) (fun h => absurd h hx2)
    have hRd : HasDerivAt R (∑ i, ∑ j, if i < j then
        vdRate d x (Real.arccos (gramSeg H₀ H₁ s i j)) *
          (-(1 / √(1 - gramSeg H₀ H₁ s i j ^ 2)) * (H₁ i j - H₀ i j)) else 0) s :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hpair s hs i j
    refine ⟨_, ?_, hΘd.sub hRd⟩
    have hXs := hX s (Ioo_subset_Icc_self hs)
    have hXu : ∀ i, ‖X s i‖ = 1 := norm_eq_one_of_gram_eq_gramSeg hη hf hXs
    have hXe : ∀ i j, ⟪X s i, X s j⟫ = gramSeg H₀ H₁ s i j := fun i j => by
      rw [← Matrix.gram_apply, hXs]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i < j
    swap
    · simp [hij]
    rcases (show H₀ i j ≤ H₁ i j by rw [hH₀e, hH₁e]; exact hle i j hij).eq_or_lt with hc | hc
    · have h0 : ⟪f i, f j⟫ - ⟪η i, η j⟫ = 0 := by rw [← hH₀e, ← hH₁e, hc, sub_self]
      simp [hc, h0, Matrix.gram_apply]
    have ha : gramSeg H₀ H₁ s i j = H₀ i j + s * (H₁ i j - H₀ i j) := by
      rw [gramSeg_apply]; ring
    have hlo : -1 < gramSeg H₀ H₁ s i j := by
      rw [ha]; nlinarith [hH₀lo i j, hs.1, sub_pos.2 hc]
    have hhi : gramSeg H₀ H₁ s i j < 1 := by
      rw [ha]; nlinarith [hH₁hi i j, hs.2, sub_pos.2 hc]
    have hanti : X s j ≠ -X s i := by
      intro h
      have := hXe i j
      rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hXu i] at this
      linarith
    have hg : |⟪X s i, X s j⟫| < 1 := by rw [hXe]; exact abs_lt.2 ⟨hlo, hhi⟩
    -- the wall ball over `d κ_d` is `v_d(x, d_ij)`
    have hwall := wallBall_div_sphereArea (hXu i) (hXu j) hg
      (by rw [finrank_euclideanSpace_fin]; exact hd) x
    rw [finrank_euclideanSpace_fin, angle_eq_arccos_inner (hXu i) (hXu j), hXe] at hwall
    have hvd : vdRate d x (Real.arccos (gramSeg H₀ H₁ s i j)) =
        (planeMeasure (wallDir (X s i) (X s j))
          (wallCentre (X s i) (X s j) (Real.cos x) (Real.cos x)) (closedBall 0 1)).toReal /
            (d * kappa d) := by
      rw [hwall, vdRate, ite_eq_left (Real.arccos_lt_pi.2 hlo)]
    have hbound := neg_integral_pairJump_any_le hd hij.ne (hXu i) (hXu j) hg x
    set Iw := ∫ u, (ball (0 : E d) 1).indicator (pairJump Λ (X s) x i j) u
      ∂planeMeasure (wallDir (X s i) (X s j)) (wallCentre (X s i) (X s j) (Real.cos x)
        (Real.cos x))
    set V := (planeMeasure (wallDir (X s i) (X s j))
      (wallCentre (X s i) (X s j) (Real.cos x) (Real.cos x)) (closedBall 0 1)).toReal
    set q := (H₁ i j - H₀ i j) / √(1 - gramSeg H₀ H₁ s i j ^ 2)
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.2 hc.le) (Real.sqrt_nonneg _)
    have hdk : 0 < (d : ℝ) * kappa d := by
      have := kappa_pos d; have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    have hterm : (if i < j ∧ X s j ≠ -X s i then
        (Matrix.gram ℝ f i j - Matrix.gram ℝ η i j) / √(1 - ⟪X s i, X s j⟫ ^ 2) * Iw else 0) =
        q * Iw := by
      rw [ite_eq_left ⟨hij, hanti⟩, hXe]
    rw [hterm, ite_eq_left hij, hvd]
    have hlin : ((d : ℝ) * kappa d)⁻¹ * (q * Iw) -
        V / (d * kappa d) * (-(1 / √(1 - gramSeg H₀ H₁ s i j ^ 2)) * (H₁ i j - H₀ i j)) =
        q * ((Iw + V) / (d * kappa d)) := by
      simp only [q]; field_simp; ring
    rw [hlin]
    exact mul_nonneg hq (div_nonneg (by linarith) hdk.le)
  have hmono : MonotoneOn (fun s => Θ s - R s) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hΘc.sub hRc.continuousOn) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, -, hD⟩ := hderiv s hs
      exact hD.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, hD0, hD⟩ := hderiv s hs
      rw [hD.deriv]; exact hD0
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hR0 : R 0 = ∑ i, ∑ j,
      if i < j then ∫ γ in angle (f i) (f j)..angle (η i) (η j), vdRate d x γ else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [gramSeg_zero, hH₀e, ← angle_eq_arccos_inner (hη i) (hη j)]
  have hR1 : R 1 = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [gramSeg_one, hH₁e, ← angle_eq_arccos_inner (hf i) (hf j)]
    simp [hI]
  simp only [hΘ, hX0, hX1, hR0, hR1] at h01
  rw [← capCombo_any_eq_iUnion, ← capCombo_any_eq_iUnion]
  linarith

end Sausage.Csikos

namespace Sausage.Csikos

/-! ### `lem:profile-rate` -/

set_option linter.unusedVariables false in
/-- **`lem:profile-rate`**: "Let `1 ≤ p ≤ d`, and let `E = (η_1, …, η_p)` and `F = (f_1, …, f_p)`
be `p`-tuples of pairwise distinct points of `S^{d−1}` with `⟨f_i, f_j⟩ ≥ ⟨η_i, η_j⟩` for all
`i < j`. Write `γ^E_ij = ∠(η_i, η_j)` and `γ^F_ij = ∠(f_i, f_j)` [...]. Then for every
`x ∈ [0, π/2]`,
`ω(⋃_i cap(η_i, x)) − ω(⋃_i cap(f_i, x)) ≤ Σ_{i<j} ∫_{γ^F_ij}^{γ^E_ij} v_d(x, γ) dγ`."
The radii `0 < x < π/2` are `profile_rate_of_pos_of_lt`; at `x = 0` every cap is a null point;
`x = π/2` follows by continuity from below, as `v_d(x, ·) ≤ v_d(π/2, ·)`. -/
theorem profile_rate_gram {d p : ℕ} (hd : 3 ≤ d) (hp : 1 ≤ p) (hpd : p ≤ d) (η f : Fin p → E d)
    (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    (omega d).real (⋃ i, cap (η i) x) - (omega d).real (⋃ i, cap (f i) x) ≤
      ∑ i, ∑ j, if i < j then ∫ γ in angle (f i) (f j)..angle (η i) (η j), vdRate d x γ else 0 := by
  have hd2 : 2 ≤ d := by omega
  have hπ := Real.pi_pos
  have hγ : ∀ i j, i < j → angle (f i) (f j) ≤ angle (η i) (η j) := fun i j hij => by
    rw [angle_eq_arccos_inner (hf i) (hf j), angle_eq_arccos_inner (hη i) (hη j)]
    exact Real.arccos_le_arccos (hle i j hij)
  have hRnn : ∀ y, 0 ≤ ∑ i, ∑ j, if i < j then
      ∫ γ in angle (f i) (f j)..angle (η i) (η j), vdRate d y γ else 0 := fun y =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs with hij
      · exact intervalIntegral.integral_nonneg (hγ i j hij) fun γ _ => vdRate_nonneg d y γ
      · exact le_rfl
  rcases hx0.eq_or_lt with rfl | hx0'
  · -- `x = 0`: every cap is a point, of measure `C_d(0) = 0`
    have h0 : (omega d).real (⋃ i, cap (η i) 0) ≤ 0 := by
      refine (measureReal_iUnion_fintype_le _).trans
        (le_of_eq (Finset.sum_eq_zero fun i _ => ?_))
      rw [omega_cap hd2 (hη i) le_rfl hπ.le, capMeasure_zero]
    linarith [measureReal_nonneg (μ := omega d) (s := ⋃ i, cap (f i) 0), hRnn 0]
  rcases hx.eq_or_lt with rfl | hx'
  · -- `x = π/2`: by continuity from below
    have hc : ∀ Y : Fin p → E d, (∀ i, ‖Y i‖ = 1) →
        ContinuousOn (fun y => (omega d).real (⋃ i, cap (Y i) y)) (Icc 0 (π / 2)) := by
      intro Y hY
      have h := continuousOn_measureReal_capCombo_radius hd2
        (fun v => decide (∃ m, v m = true)) hY
      simp only [capCombo_any_eq_iUnion] at h
      exact h.mono (Icc_subset_Icc_right (by linarith))
    exact le_on_Icc_of_le_on_Ioo_ne (a := 0) (b := π / 2) (c := π / 4)
      (g := fun y => (omega d).real (⋃ i, cap (η i) y) - (omega d).real (⋃ i, cap (f i) y))
      (h := fun _ => ∑ i, ∑ j, if i < j then
        ∫ γ in angle (f i) (f j)..angle (η i) (η j), vdRate d (π / 2) γ else 0)
      (by positivity) (by linarith) ((hc η hη).sub (hc f hf)) continuousOn_const
      (fun y hy _ => (profile_rate_of_pos_of_lt hd hpd η f hη hf hηi hfi hle hy.1 hy.2).trans
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          split_ifs with hij
          · exact intervalIntegral.integral_mono_on (hγ i j hij)
              (intervalIntegrable_vdRate hd2 _ _ _) (intervalIntegrable_vdRate hd2 _ _ _)
              fun γ _ => vdRate_le_vdRate_pi_div_two hd2 y γ
          · exact le_rfl))
      (π / 2) ⟨by positivity, le_rfl⟩
  exact profile_rate_of_pos_of_lt hd hpd η f hη hf hηi hfi hle hx0' hx'

end Sausage.Csikos
