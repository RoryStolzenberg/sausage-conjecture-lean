import SausageLean.Small.P55LayerVarParts
import SausageLean.Small.P55LayerVarPath
import SausageLean.Csikos.Cprime

/-!
# The rate of a layer functional along the Gram path (`lem:layer-var` `it:lv-formula`, `it:lv-rate`)

A functional in the parts form of `lem:layer-id` `it:li-parts`,
`Φ(Y) = (2 − K)·L_end(Y, π/2) + K ∫₀^{π/2} w₂′(x) L(Y, x) dx`, `L(Y, x) = Σ_j c_j(x) G_{Y,j}(x)`
(`phiParts`), is followed along a path `X(s)` realising `(1 − s)H₀ + sH₁`:

* **Per radius** (`it:lv-formula`): `∂_s G_{X(s),j}(x)` is the first-variation formula of
  `cor:first-variation` for the layer Boolean, `(dκ_d)⁻¹ Σ_{i<i'} γ′_{ii'} W_j` with
  `W_j = −∫ 1_B Δ_{ii'}(layer j)` over the wall (`hasDerivAt_layerG_path`).
* **The rate** (`it:lv-rate`): if, at every configuration of the path, the layer combination of
  the wall integrals is a kernel `J_{ii'}(x)` (`Σ_j c_j(x) ∫ 1_B Δ_{ii'}(layer j) = −J_{ii'}(x)`),
  bounded and measurable in `x`, then
  `(Φ ∘ X)′(s) = Σ_{i<i'} γ′_{ii'}(s) [(2 − K)J^{end}_{ii'} + K ∫₀^{π/2} w₂′ J_{ii'}]/(dκ_d)`
  (`hasDerivAt_phiParts_path`). The `s`-derivative is taken under the `x`-integral, dominated by
  `40·Σ_{i<i'} sup γ′ · sup |J|` on a compact neighbourhood of `s`.
* **Continuity** on `[0, 1]` (`it:lv-path`): `Φ` is Lipschitz in the configuration, uniformly in
  `x`, and invariant under isometries (`continuousOn_phiParts_path`).
-/

open MeasureTheory Set InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Csikos

/-- A layer functional in the parts form of `lem:layer-id` `it:li-parts`. -/
def phiParts {k : ℕ} (coefEnd coef : ℕ → ℝ → ℝ) (Y : Fin k → E 5) : ℝ :=
  (2 - K 5) * layerL coefEnd Y (π / 2) +
    K 5 * ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * layerL coef Y x

/-- The wall integral of the layer label of `cor:first-variation` `it:fvc-table`:
`∫_{Ĥ_i ∩ Ĥ_{i'} ∩ B} Δ_{ii'}(layer j) dV_{d−2}`. -/
def wallW {k : ℕ} (Y : Fin k → E 5) (j : ℕ) (x : ℝ) (i i' : Fin k) : ℝ :=
  ∫ u, (Metric.ball (0 : E 5) 1).indicator (pairJump (layerΛ j) Y x i i') u
    ∂planeMeasure (wallDir (Y i) (Y i')) (wallCentre (Y i) (Y i') (Real.cos x) (Real.cos x))

/-! ### The layers as functions of the radius -/

theorem monotone_layerG {k : ℕ} (Y : Fin k → E 5) (j : ℕ) : Monotone (layerG Y j) := by
  intro x x' hxx'
  refine measureReal_mono fun u hu => ?_
  simp only [capCombo, layerΛ, mem_ofPred_eq, decide_eq_true_eq] at hu ⊢
  refine hu.trans (Finset.card_le_card fun m hm => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hm ⊢
  exact le_trans hm hxx'

theorem abs_layerG_le {k : ℕ} (Y : Fin k → E 5) (j : ℕ) (x : ℝ) :
    |layerG Y j x| ≤ (omega 5).real univ := by
  rw [layerG, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

theorem measurable_layerL {k : ℕ} {coef : ℕ → ℝ → ℝ} (hcm : ∀ j, Measurable (coef j))
    (Y : Fin k → E 5) : Measurable (layerL coef Y) :=
  Finset.measurable_sum _ fun j _ => (hcm j).mul (monotone_layerG Y j).measurable

theorem abs_layerL_le {k : ℕ} {coef : ℕ → ℝ → ℝ} (hcb : ∀ j x, |coef j x| ≤ 1)
    (Y : Fin k → E 5) (x : ℝ) : |layerL coef Y x| ≤ (k + 1) * (omega 5).real univ := by
  unfold layerL
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j ∈ Finset.range (k + 1), |coef j x * layerG Y j x| ≤ (omega 5).real univ := by
    intro j _
    rw [abs_mul]
    have h1 := hcb j x
    have h2 := abs_layerG_le Y j x
    have h3 := abs_nonneg (layerG Y j x)
    nlinarith [abs_nonneg (coef j x)]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-! ### The first variation of one layer along the path -/

/-- **`lem:layer-var` `it:lv-formula`** for one layer, from `cor:first-variation` along the Gram
path: the derivative of `s ↦ G_{X(s),j}(x)` at an interior `s₀`, for `0 < x ≤ π/2`. -/
theorem hasDerivAt_layerG_path {k : ℕ} {Y₀ Y₁ : Fin k → E 5} (hY₀ : ∀ i, ‖Y₀ i‖ = 1)
    (hY₁ : ∀ i, ‖Y₁ i‖ = 1) (hi₀ : Function.Injective Y₀) (hi₁ : Function.Injective Y₁)
    {X : ℝ → Fin k → E 5}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, Matrix.gram ℝ (X s) =
      gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hanti : ∀ i i', i ≠ i' → X s₀ i ≠ -X s₀ i')
    (hT : ∀ a b c : Fin k, a < b → b < c → LinearIndependent ℝ ![X s₀ a, X s₀ b, X s₀ c])
    (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) :
    HasDerivAt (fun s => layerG (X s) j x)
      ((5 * kappa 5)⁻¹ * ∑ i, ∑ i', if i < i' then
        -pathAngleDeriv ⟪Y₀ i, Y₀ i'⟫ ⟪Y₁ i, Y₁ i'⟫ s₀ * wallW (X s₀) j x i i' else 0) s₀ := by
  have h := hasDerivAt_measureReal_capCombo_gramPath (d := 5) (by norm_num) (layerΛ j) hx0
    (by linarith [Real.pi_pos]) hY₀ hY₁ hi₀ hi₁ hX hs₀ (fun _ i i' h => hanti i i' h)
    (fun _ => hT)
  refine h.congr_deriv ?_
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  by_cases hii : i < i'
  · have hne : X s₀ i' ≠ -X s₀ i := hanti i' i (ne_of_gt hii)
    rw [ite_eq_left ⟨hii, hne⟩, ite_eq_left hii]
    have e := congrFun (congrFun (hX s₀ (Ioo_subset_Icc_self hs₀)) i) i'
    simp only [Matrix.gram_apply, gramSeg_apply] at e
    rw [Matrix.gram_apply, Matrix.gram_apply, e, pathAngleDeriv, wallW]
    ring
  · rw [ite_eq_right (fun h => hii h.1), ite_eq_right hii]

/-! ### The rate -/

/-- The derivative of the layer combination at radius `x`, once the wall integrals are a
kernel: `(dκ_d)⁻¹ Σ_{i<i'} γ′_{ii'} J_{ii'}(x)`. -/
def rateDensity {k : ℕ} (g₀ g₁ : Fin k → Fin k → ℝ) (lam : Fin k → Fin k → ℝ → ℝ) (s x : ℝ) :
    ℝ :=
  (5 * kappa 5)⁻¹ * ∑ i, ∑ i', if i < i' then pathAngleDeriv (g₀ i i') (g₁ i i') s * lam i i' x
    else 0

/-- The layer combination has derivative `rateDensity` when its wall integrals are the kernel. -/
theorem hasDerivAt_layerL_path {k : ℕ} {Y₀ Y₁ : Fin k → E 5} (hY₀ : ∀ i, ‖Y₀ i‖ = 1)
    (hY₁ : ∀ i, ‖Y₁ i‖ = 1) (hi₀ : Function.Injective Y₀) (hi₁ : Function.Injective Y₁)
    {X : ℝ → Fin k → E 5}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, Matrix.gram ℝ (X s) =
      gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hanti : ∀ i i', i ≠ i' → X s₀ i ≠ -X s₀ i')
    (hT : ∀ a b c : Fin k, a < b → b < c → LinearIndependent ℝ ![X s₀ a, X s₀ b, X s₀ c])
    (coef : ℕ → ℝ → ℝ) (lam : Fin k → Fin k → ℝ → ℝ) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2)
    (hI : ∀ i i', i < i' → ∑ j ∈ Finset.range (k + 1), coef j x * wallW (X s₀) j x i i' =
      -lam i i' x) :
    HasDerivAt (fun s => layerL coef (X s) x)
      (rateDensity (fun i i' => ⟪Y₀ i, Y₀ i'⟫) (fun i i' => ⟪Y₁ i, Y₁ i'⟫) lam s₀ x) s₀ := by
  have h := HasDerivAt.sum (u := Finset.range (k + 1)) fun j _ =>
    (hasDerivAt_layerG_path hY₀ hY₁ hi₀ hi₁ hX hs₀ hanti hT j hx0 hx).const_mul (coef j x)
  unfold layerL
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · unfold rateDensity
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases hii : i < i'
    · simp only [ite_eq_left hii]
      have := hI i i' hii
      have e : ∑ j ∈ Finset.range (k + 1), coef j x * ((5 * kappa 5)⁻¹ *
          (-pathAngleDeriv ⟪Y₀ i, Y₀ i'⟫ ⟪Y₁ i, Y₁ i'⟫ s₀ * wallW (X s₀) j x i i')) =
          (5 * kappa 5)⁻¹ * (-pathAngleDeriv ⟪Y₀ i, Y₀ i'⟫ ⟪Y₁ i, Y₁ i'⟫ s₀) *
            ∑ j ∈ Finset.range (k + 1), coef j x * wallW (X s₀) j x i i' := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, this]
      ring
    · simp [ite_eq_right hii]
  · simp

theorem continuousOn_pathAngleDeriv {g₀ g₁ : ℝ} (h0 : -1 < g₀ ∧ g₀ < 1) (h1 : -1 ≤ g₁)
    (hle : g₁ ≤ g₀) {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    ContinuousOn (pathAngleDeriv g₀ g₁) (Icc a b) := by
  unfold pathAngleDeriv
  refine continuousOn_const.div (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
    fun s hs => ?_
  have h2 : -1 < (1 - s) * g₀ + s * g₁ ∧ (1 - s) * g₀ + s * g₁ < 1 := by
    have := hs.1; have := hs.2
    constructor <;> nlinarith
  exact (Real.sqrt_pos.2 (by nlinarith)).ne'

/-- `rateDensity` is measurable in the radius; it enters `F′`, the integrand of the derivative
of `∫ w₂′ L`. -/
private lemma aux_lv_measurable_rateDensity {k : ℕ} (g₀ g₁ : Fin k → Fin k → ℝ)
    {lam : Fin k → Fin k → ℝ → ℝ} (hlm : ∀ i i', Measurable (lam i i')) (s : ℝ) :
    Measurable (rateDensity g₀ g₁ lam s) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ =>
    Measurable.ite (MeasurableSet.const _) (measurable_const.mul (hlm i i')) measurable_const)

private lemma aux_lv_abs_rateDensity_le {k : ℕ} (g₀ g₁ : Fin k → Fin k → ℝ)
    {lam : Fin k → Fin k → ℝ → ℝ} {M : ℝ} (hlb : ∀ i i' x, |lam i i' x| ≤ M)
    (s x : ℝ) :
    |rateDensity g₀ g₁ lam s x| ≤ (5 * kappa 5)⁻¹ * ((∑ i, ∑ i', if i < i' then
      |pathAngleDeriv (g₀ i i') (g₁ i i') s| else 0) * M) := by
  have hk : 0 < (5 * kappa 5)⁻¹ := inv_pos.2 (by have := kappa_pos 5; positivity)
  unfold rateDensity
  rw [abs_mul, abs_of_pos hk]
  refine mul_le_mul_of_nonneg_left ?_ hk.le
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hlb i i' x) (abs_nonneg _)
  · simp

/-- **`lem:layer-var` `it:lv-rate` along the path**: the derivative of `s ↦ Φ(X(s))` at an
interior `s₀` is `Σ_{i<i'} γ′_{ii'}(s₀) [(2 − K)J^{end}_{ii'} + K∫₀^{π/2} w₂′ J_{ii'}]/(dκ_d)`,
given that at every interior configuration the layer combinations of the wall integrals are the
kernels `J` (radii `0 < x ≤ π/2`) and `J^{end}` (radius `π/2`). -/
theorem hasDerivAt_phiParts_path {k : ℕ} {Y₀ Y₁ : Fin k → E 5} (hY₀ : ∀ i, ‖Y₀ i‖ = 1)
    (hY₁ : ∀ i, ‖Y₁ i‖ = 1) (hi₀ : Function.Injective Y₀) (hi₁ : Function.Injective Y₁)
    (hg : ∀ i i', i < i' → (-1 < ⟪Y₀ i, Y₀ i'⟫ ∧ ⟪Y₀ i, Y₀ i'⟫ < 1) ∧ -1 ≤ ⟪Y₁ i, Y₁ i'⟫ ∧
      ⟪Y₁ i, Y₁ i'⟫ ≤ ⟪Y₀ i, Y₀ i'⟫)
    {X : ℝ → Fin k → E 5}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, Matrix.gram ℝ (X s) =
      gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s)
    (hanti : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i i', i ≠ i' → X s i ≠ -X s i')
    (hT : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ a b c : Fin k, a < b → b < c →
      LinearIndependent ℝ ![X s a, X s b, X s c])
    {coefEnd coef : ℕ → ℝ → ℝ} (hcm : ∀ j, Measurable (coef j)) (hcb : ∀ j x, |coef j x| ≤ 1)
    (lam : (Fin k → E 5) → Fin k → Fin k → ℝ → ℝ) (lamEnd : (Fin k → E 5) → Fin k → Fin k → ℝ)
    (hlm : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i i', Measurable (lam (X s) i i')) {M : ℝ} (hM : 0 ≤ M)
    (hlb : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i i' x, |lam (X s) i i' x| ≤ M)
    (hI : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i i', i < i' → ∀ x ∈ Ioc 0 (π / 2),
      ∑ j ∈ Finset.range (k + 1), coef j x * wallW (X s) j x i i' = -lam (X s) i i' x)
    (hIend : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i i', i < i' →
      ∑ j ∈ Finset.range (k + 1), coefEnd j (π / 2) * wallW (X s) j (π / 2) i i' =
        -lamEnd (X s) i i')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => phiParts coefEnd coef (X s))
      (∑ i, ∑ i', if i < i' then pathAngleDeriv ⟪Y₀ i, Y₀ i'⟫ ⟪Y₁ i, Y₁ i'⟫ s₀ *
        (((2 - K 5) * lamEnd (X s₀) i i' +
          K 5 * ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * lam (X s₀) i i' x) /
            (5 * kappa 5)) else 0) s₀ := by
  set g₀ : Fin k → Fin k → ℝ := fun i i' => ⟪Y₀ i, Y₀ i'⟫
  set g₁ : Fin k → Fin k → ℝ := fun i i' => ⟪Y₁ i, Y₁ i'⟫
  have hpi : 0 < π / 2 := by linarith [Real.pi_pos]
  -- the end term
  have hEnd := hasDerivAt_layerL_path hY₀ hY₁ hi₀ hi₁ hX hs₀ (hanti s₀ hs₀) (hT s₀ hs₀) coefEnd
    (fun i i' _ => lamEnd (X s₀) i i') hpi le_rfl (fun i i' h => hIend s₀ hs₀ i i' h)
  -- the integral term, by domination on a compact neighbourhood of `s₀`
  set a := s₀ / 2
  set b := (1 + s₀) / 2
  have ha : 0 ≤ a := by have := hs₀.1; positivity
  have hb : b < 1 := by have := hs₀.2; simp only [b]; linarith
  have hab : Icc a b ⊆ Ioo 0 1 := fun s hs => ⟨by
    have := hs₀.1; have := hs.1; simp only [a] at *; linarith, lt_of_le_of_lt hs.2 hb⟩
  have hnhds : Icc a b ∈ 𝓝 s₀ := Icc_mem_nhds (by have := hs₀.1; simp only [a]; linarith)
    (by have := hs₀.2; simp only [b]; linarith)
  set Gf : ℝ → ℝ := fun s => ∑ i, ∑ i', if i < i' then
    |pathAngleDeriv (g₀ i i') (g₁ i i') s| else 0
  have hGc : ContinuousOn Gf (Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun i' _ => ?_
    by_cases hii : i < i'
    · simp only [hii, ite_true]
      obtain ⟨h0, h1, hle⟩ := hg i i' hii
      exact (continuousOn_pathAngleDeriv h0 h1 hle ha hb).abs
    · simp only [hii, ite_false]
      exact continuousOn_const
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  set μ := volume.restrict (Ioc (0 : ℝ) (π / 2))
  set F : ℝ → ℝ → ℝ := fun s x => deriv (wKernel 5 2) x * layerL coef (X s) x
  set F' : ℝ → ℝ → ℝ := fun s x =>
    deriv (wKernel 5 2) x * rateDensity g₀ g₁ (fun i i' x => lam (X s) i i' x) s x
  have hwm : Measurable (deriv (wKernel 5 2)) := measurable_deriv _
  have hFm : ∀ s, AEStronglyMeasurable (F s) μ := fun s =>
    (hwm.mul (measurable_layerL hcm (X s))).aestronglyMeasurable
  have hFi : Integrable (F s₀) μ := by
    refine Integrable.of_bound (hFm s₀) (40 * ((k + 1) * (omega 5).real univ))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_deriv_wKernel_five_le hx.1.le hx.2) (abs_layerL_le hcb _ x)
      (abs_nonneg _) (by norm_num)
  have hF'm : AEStronglyMeasurable (F' s₀) μ :=
    (hwm.mul (aux_lv_measurable_rateDensity g₀ g₁ (fun i i' => hlm s₀ hs₀ i i')
      s₀)).aestronglyMeasurable
  set B := 40 * ((5 * kappa 5)⁻¹ * (G * M))
  have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Icc a b, ‖F' s x‖ ≤ B := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s hs => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_deriv_wKernel_five_le hx.1.le hx.2
    have h2 := aux_lv_abs_rateDensity_le g₀ g₁ (fun i i' x => hlb s (hab hs) i i' x) s x
    have h3 : Gf s ≤ G := by
      have := hG s hs
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hk : 0 < (5 * kappa 5)⁻¹ := inv_pos.2 (by have := kappa_pos 5; positivity)
    have h4 : (5 * kappa 5)⁻¹ * (Gf s * M) ≤ (5 * kappa 5)⁻¹ * (G * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hM) hk.le
    exact mul_le_mul h1 (h2.trans h4) (abs_nonneg _) (by norm_num)
  have hdiff : ∀ᵐ x ∂μ, ∀ s ∈ Icc a b, HasDerivAt (F · x) (F' s x) s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx s hs => ?_
    have hs' := hab hs
    exact (hasDerivAt_layerL_path hY₀ hY₁ hi₀ hi₁ hX hs' (hanti s hs') (hT s hs') coef
      (fun i i' x => lam (X s) i i' x) hx.1 hx.2
      (fun i i' h => hI s hs' i i' h x hx)).const_mul _
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Eventually.of_forall hFm) hFi hF'm hbound (integrable_const B) hdiff).2
  -- assemble
  have hphi : (fun s => phiParts coefEnd coef (X s)) = fun s =>
      (2 - K 5) * layerL coefEnd (X s) (π / 2) + K 5 * ∫ x, F s x ∂μ := by
    funext s
    rw [phiParts, intervalIntegral.integral_of_le hpi.le]
  rw [hphi]
  refine ((hEnd.const_mul (2 - K 5)).add (hInt.const_mul (K 5))).congr_deriv ?_
  -- the value
  have hterm : ∀ i i', IntegrableOn (fun x => deriv (wKernel 5 2) x * lam (X s₀) i i' x)
      (Ioc 0 (π / 2)) := fun i i' =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1
      (intervalIntegrable_deriv_wKernel_five_mul (hlm s₀ hs₀ i i') (hlb s₀ hs₀ i i'))
  have hF'eq : ∀ x, F' s₀ x = ∑ i, ∑ i', if i < i' then (5 * kappa 5)⁻¹ *
      pathAngleDeriv (g₀ i i') (g₁ i i') s₀ * (deriv (wKernel 5 2) x * lam (X s₀) i i' x)
      else 0 := by
    intro x
    simp only [F', rateDensity, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    split_ifs <;> ring
  have hti : ∀ i i', Integrable (fun x => if i < i' then (5 * kappa 5)⁻¹ *
      pathAngleDeriv (g₀ i i') (g₁ i i') s₀ * (deriv (wKernel 5 2) x * lam (X s₀) i i' x)
      else 0) μ := by
    intro i i'
    split_ifs
    · exact (hterm i i').const_mul _
    · exact integrable_zero _ _ _
  have hIF : ∫ x, F' s₀ x ∂μ = ∑ i, ∑ i', if i < i' then (5 * kappa 5)⁻¹ *
      pathAngleDeriv (g₀ i i') (g₁ i i') s₀ *
        ∫ x, deriv (wKernel 5 2) x * lam (X s₀) i i' x ∂μ else 0 := by
    simp_rw [hF'eq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hti i i']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => hti i i']
    refine Finset.sum_congr rfl fun i' _ => ?_
    split_ifs
    · exact integral_const_mul _ _
    · simp
  rw [hIF]
  simp only [rateDensity, intervalIntegral.integral_of_le hpi.le, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  split_ifs
  · simp only [g₀, g₁, μ]
    field_simp
  · ring

/-! ### Continuity on `[0, 1]` (`lem:layer-var` `it:lv-path`) -/

theorem layerG_linearIsometryEquiv {k : ℕ} (L : E 5 ≃ₗᵢ[ℝ] E 5) (Y : Fin k → E 5) (j : ℕ)
    (x : ℝ) : layerG (fun i => L (Y i)) j x = layerG Y j x :=
  measureReal_capCombo_linearIsometryEquiv L Y _ _

theorem phiParts_linearIsometryEquiv {k : ℕ} (coefEnd coef : ℕ → ℝ → ℝ) (L : E 5 ≃ₗᵢ[ℝ] E 5)
    (Y : Fin k → E 5) : phiParts coefEnd coef (fun i => L (Y i)) = phiParts coefEnd coef Y := by
  simp only [phiParts, layerL, layerG_linearIsometryEquiv]

/-- The Lipschitz bound of the layer combination in the configuration, uniform in the radius. -/
private lemma aux_lv_abs_layerL_sub_le {k : ℕ} {coef : ℕ → ℝ → ℝ} (hcb : ∀ j x, |coef j x| ≤ 1)
    {Y Y' : Fin k → E 5} (hY : ∀ m, ‖Y m‖ = 1) (hY' : ∀ m, ‖Y' m‖ = 1) (x : ℝ) :
    |layerL coef Y x - layerL coef Y' x| ≤
      (k + 1) * (2 * (π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (5 - 2))) *
        ∑ m, ‖Y m - Y' m‖) := by
  unfold layerL
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j ∈ Finset.range (k + 1), |coef j x * layerG Y j x - coef j x * layerG Y' j x| ≤
      2 * (π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (5 - 2))) * ∑ m, ‖Y m - Y' m‖ := by
    intro j _
    rw [← mul_sub, abs_mul]
    have h1 := abs_measureReal_capCombo_sub_le_norm (d := 5) (by norm_num) (layerΛ j) x hY hY'
    have h2 := hcb j x
    have h3 := abs_nonneg (layerG Y j x - layerG Y' j x)
    calc |coef j x| * |layerG Y j x - layerG Y' j x| ≤ 1 * |layerG Y j x - layerG Y' j x| :=
          mul_le_mul_of_nonneg_right h2 h3
      _ ≤ _ := by rw [one_mul]; exact h1
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-- **`Φ` is continuous on the unit configurations.** -/
theorem continuousOn_phiParts {k : ℕ} (coefEnd : ℕ → ℝ → ℝ) {coef : ℕ → ℝ → ℝ}
    (hcm : ∀ j, Measurable (coef j)) (hcb : ∀ j x, |coef j x| ≤ 1) :
    ContinuousOn (phiParts coefEnd coef) {Y : Fin k → E 5 | ∀ i, ‖Y i‖ = 1} := by
  have hEnd : ContinuousOn (fun Y : Fin k → E 5 => layerL coefEnd Y (π / 2))
      {Y | ∀ i, ‖Y i‖ = 1} :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
      (continuousOn_measureReal_capCombo (d := 5) (by norm_num) (layerΛ j) (π / 2))
  have hpi : 0 ≤ π / 2 := by linarith [Real.pi_pos]
  set C := (k + 1) * (2 * (π / (∫ t in (0 : ℝ)..π, Real.sin t ^ (5 - 2))))
  have hI : ContinuousOn (fun Y : Fin k → E 5 =>
      ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * layerL coef Y x) {Y | ∀ i, ‖Y i‖ = 1} := by
    intro Y₀ hY₀
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun Y : Fin k → E 5 => π / 2 * (40 * (C * ∑ m, ‖Y m - Y₀ m‖)))
        (𝓝[{Y | ∀ i, ‖Y i‖ = 1}] Y₀) (𝓝 0) := by
      have hc : Continuous fun Y : Fin k → E 5 => π / 2 * (40 * (C * ∑ m, ‖Y m - Y₀ m‖)) := by
        fun_prop
      have h0 : (fun Y : Fin k → E 5 => π / 2 * (40 * (C * ∑ m, ‖Y m - Y₀ m‖))) Y₀ = 0 := by
        simp
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with Y hY
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (intervalIntegrable_deriv_wKernel_five_mul (measurable_layerL hcm Y) (abs_layerL_le hcb Y))
      (intervalIntegrable_deriv_wKernel_five_mul (measurable_layerL hcm Y₀) (abs_layerL_le hcb Y₀))]
    have hb : ∀ x ∈ Set.uIoc (0 : ℝ) (π / 2), ‖deriv (wKernel 5 2) x * layerL coef Y x -
        deriv (wKernel 5 2) x * layerL coef Y₀ x‖ ≤ 40 * (C * ∑ m, ‖Y m - Y₀ m‖) := by
      intro x hx
      rw [Set.uIoc_of_le hpi] at hx
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have h1 := abs_deriv_wKernel_five_le hx.1.le hx.2
      have h2 := aux_lv_abs_layerL_sub_le hcb hY hY₀ x
      exact mul_le_mul h1 (by simpa only [C, mul_assoc] using h2) (abs_nonneg _) (by norm_num)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hpi] at this
    linarith
  exact (continuousOn_const.mul hEnd).add (continuousOn_const.mul hI)

/-- **Continuity along the Gram path** (`lem:layer-var` `it:lv-path`): `s ↦ Φ(X(s))` is
continuous on `[0, 1]`. -/
theorem continuousOn_phiParts_path {k : ℕ} (coefEnd : ℕ → ℝ → ℝ) {coef : ℕ → ℝ → ℝ}
    (hcm : ∀ j, Measurable (coef j)) (hcb : ∀ j x, |coef j x| ≤ 1) {Y₀ Y₁ : Fin k → E 5}
    (hY₀ : ∀ i, ‖Y₀ i‖ = 1) (hY₁ : ∀ i, ‖Y₁ i‖ = 1) {X : ℝ → Fin k → E 5}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, Matrix.gram ℝ (X s) =
      gramSeg (Matrix.gram ℝ Y₀) (Matrix.gram ℝ Y₁) s) :
    ContinuousOn (fun s => phiParts coefEnd coef (X s)) (Icc 0 1) :=
  continuousOn_comp_gramPath (continuousOn_phiParts coefEnd hcm hcb)
    (phiParts_linearIsometryEquiv coefEnd coef) hY₀ hY₁ hX

end Sausage.Small.P55
