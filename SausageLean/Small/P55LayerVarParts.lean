import SausageLean.Small.P55Subcode
import SausageLean.Small.P55PartsX
import SausageLean.Small.P55Region3
import SausageLean.Csikos.MovingCap

/-!
# The by-parts form of the layer functionals on tuples: `lem:layer-id` `it:li-parts`

For a tuple `Y` of `k` points of `S⁴` (multiplicity counted), the layer
`G_{Y,j}(x) = ω{u : #{m : u ∈ cap(Y m, x)} ≥ j}` (`layerG`, `eq:layers`) is a Boolean
combination of caps, so the moving-cap derivative applies to it. This file writes `𝔑` (on
4-tuples) and `Ξ` (on 3-tuples) as Stieltjes integrals against the layers, integrated by parts
(`lem:layer-id` `it:li-parts`):

* **(A)** for an injective tuple the tuple layer is the order-statistic layer,
  `G_{Y,j}(x) = ω{β_j ≤ x}` (`layerG_eq_kthAngle`);
* **(B)** `𝔑(Y) = (2 − K) L(π/2) + K ∫₀^{π/2} w₂′(x) L(x) dx` with
  `L = Σ_j c_j(x) G_{Y,j}(x)` the layer form of `𝔑 = −M₁ + ⅓M₂ − ⅓P₃` (`PsiB_eq_parts`), and the
  same for `Ξ = ⅔M₂ + ⅓M₃ − P₃ + (3/2)P̂ − (3/4)Ĉ` (`Xi2_eq_parts`);
* **(C)** `|w₂′| ≤ 40` on `[0, π/2]` (`abs_deriv_wKernel_five_le`), so `w₂′ g` is
  interval-integrable for every bounded measurable `g`.

The proof of (B) is pointwise in the order statistic `β`: for `β ∈ [0, π] ∖ {π/2}` each profile
is `A·1[β ≤ π/2] + K Σ_i c_i ∫_{a_i}^{b_i} w₂′(x) 1[β ≤ x] dx` over the three windows
`[0, x₋]`, `[x₋, π/2 − x₋]`, `[π/2 − x₋, π/2]` (`profM_parts`, `profP_parts`,
`profXiWin_parts`), by the fundamental theorem for `w₂` across its kink at `π/4`
(`integral_deriv_wKernel`) and `K w₂(x₋) = K w₂(π/2 − x₋) = 2`, `w₂(π/2) = 1`. Integrating over
`u` with Fubini (`integral_window_swap`) gives the layer form (`integral_prof_parts`); the boundary
`{β = π/2}` is `ω`-null, since it lies in the union of the great spheres `{∠(u, Y m) = π/2}`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage

/-! ### The layers of a tuple -/

/-- The layer Boolean `#true ≥ j`. -/
def layerΛ {k : ℕ} (j : ℕ) : (Fin k → Bool) → Bool :=
  fun v => decide (j ≤ (Finset.univ.filter fun m => v m = true).card)

/-- `G_{Y,j}(x)` of a TUPLE (multiplicity counted): `ω{u : #{m : u ∈ cap(Y m, x)} ≥ j}`
(`eq:layers`). -/
def layerG {k : ℕ} (Y : Fin k → E 5) (j : ℕ) (x : ℝ) : ℝ :=
  (omega 5).real (Csikos.capCombo Y (fun _ => x) (layerΛ j))

/-- The layer coefficients of `𝔑 = −M₁ + ⅓M₂ − ⅓P₃` (outer windows and `π/2`: `(−1, ⅓, −⅓)`;
band `(x₋, π/2 − x₋)`: `(−1, ⅓, 0)`). -/
def coefPsi (j : ℕ) (x : ℝ) : ℝ :=
  if j = 1 then -1 else if j = 2 then 1 / 3 else
  if j = 3 then (if xMinus 5 < x ∧ x < π / 2 - xMinus 5 then 0 else -(1 / 3)) else 0

/-- The layer coefficients of `Ξ = ⅔M₂ + ⅓M₃ − P₃ + (3/2)P̂ − (3/4)Ĉ` on `(0, π/2)`: G₂ `⅔`;
G₃ `5/6` on `[0, x₋]`, `⅓` on the band, `1/12` on `[π/2 − x₋, π/2)`. -/
def coefXi (j : ℕ) (x : ℝ) : ℝ :=
  if j = 2 then 2 / 3 else
  if j = 3 then (if x ≤ xMinus 5 then 5 / 6 else if x < π / 2 - xMinus 5 then 1 / 3 else 1 / 12)
  else 0

/-- `Ξ`'s coefficients at the end point `π/2` (`P̂` contributes there, `Ĉ` does not): G₂ `⅔`,
G₃ `5/6`. -/
def coefXiEnd (j : ℕ) : ℝ := if j = 2 then 2 / 3 else if j = 3 then 5 / 6 else 0

/-- The layer form `L(x) = Σ_j c_j(x) G_{Y,j}(x)` of a functional with coefficients `c`. -/
def layerL {k : ℕ} (coef : ℕ → ℝ → ℝ) (Y : Fin k → E 5) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), coef j x * layerG Y j x

/-- **(A) The tuple layer is the order-statistic layer** for an injective tuple:
`G_{Y,j}(x) = ω{β_j ≤ x}`, `1 ≤ j ≤ k`. -/
theorem layerG_eq_kthAngle {k : ℕ} (Y : Fin k → E 5) (hinj : Function.Injective Y)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (x : ℝ) :
    layerG Y j x =
      (omega 5).real {u : sphere (0 : E 5) 1 | kthAngle (Finset.univ.image Y) j (u : E 5) ≤ x} := by
  classical
  have hcard : (Finset.univ.image Y).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  unfold layerG
  congr 1
  ext u
  change layerΛ j (fun m => decide (u ∈ cap (Y m) x)) = true ↔
    kthAngle (Finset.univ.image Y) j (u : E 5) ≤ x
  rw [kthAngle_le_iff (u : E 5) hj1 (hcard.symm ▸ hjk) x, countWithin, Finset.filter_image,
    Finset.card_image_of_injective _ hinj, layerΛ, decide_eq_true_iff]
  rw [Finset.filter_congr fun m _ => show (decide (u ∈ cap (Y m) x) = true) ↔
      (fun m => angle (u : E 5) (Y m) ≤ x) m by
    simp only [cap, mem_ofPred_eq]
    exact decide_eq_true_iff]

/-! ### `w₂′` at `d = 5`: the bound and the fundamental theorem across the kink -/

private lemma aux_lvp_hasDerivAt_sec {x : ℝ} (hc : Real.cos x ≠ 0) :
    HasDerivAt (fun y => (Real.cos y)⁻¹ ^ 5) (dSec x) x := by
  refine (((Real.hasDerivAt_cos x).inv hc).pow 5).congr_deriv ?_
  simp only [Pi.inv_apply, inv_pow, dSec]
  field_simp
  push_cast
  ring

private lemma aux_lvp_hasDerivAt_csc {x : ℝ} (hs : Real.sin x ≠ 0) :
    HasDerivAt (fun y => (Real.sin y)⁻¹ ^ 5) (dCsc x) x := by
  refine (((Real.hasDerivAt_sin x).inv hs).pow 5).congr_deriv ?_
  simp only [Pi.inv_apply, inv_pow, dCsc]
  field_simp
  push_cast
  ring

/-- On `[0, π/4]`, `w₂′` is `dSec` wherever `w₂` is differentiable (and `0` elsewhere, by the
convention of `deriv`). -/
private lemma aux_lvp_deriv_sec {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    deriv (wKernel 5 2) x = dSec x ∨ deriv (wKernel 5 2) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (wKernel 5 2) x
  · left
    have hc : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    have h2 : HasDerivWithinAt (wKernel 5 2) (dSec x) (Icc 0 (π / 4)) x :=
      (aux_lvp_hasDerivAt_sec hc).hasDerivWithinAt.congr (fun y hy => wKernel_sec hy.1 hy.2)
        (wKernel_sec h0 h1)
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by positivity) x ⟨h0, h1⟩)
      hd.hasDerivAt.hasDerivWithinAt h2
  · exact Or.inr (deriv_zero_of_not_differentiableAt hd)

/-- On `[π/4, π/2]`, `w₂′` is `dCsc` wherever `w₂` is differentiable. -/
private lemma aux_lvp_deriv_csc {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) :
    deriv (wKernel 5 2) x = dCsc x ∨ deriv (wKernel 5 2) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (wKernel 5 2) x
  · left
    have hs : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).ne'
    have h2 : HasDerivWithinAt (wKernel 5 2) (dCsc x) (Icc (π / 4) (π / 2)) x :=
      (aux_lvp_hasDerivAt_csc hs).hasDerivWithinAt.congr (fun y hy => wKernel_csc hy.1 hy.2)
        (wKernel_csc h0 h1)
    exact UniqueDiffWithinAt.eq_deriv _
      (uniqueDiffOn_Icc (by linarith [Real.pi_pos]) x ⟨h0, h1⟩) hd.hasDerivAt.hasDerivWithinAt h2
  · exact Or.inr (deriv_zero_of_not_differentiableAt hd)

private lemma aux_lvp_half_le_sq {t : ℝ} (ht : √2 / 2 ≤ t) : 1 / 2 ≤ t ^ 2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  nlinarith

private lemma aux_lvp_eighth_le {t : ℝ} (ht : √2 / 2 ≤ t) : 1 / 8 ≤ t ^ 6 := by
  have h := pow_le_pow_left₀ (by norm_num) (aux_lvp_half_le_sq ht) 3
  rw [← pow_mul] at h
  norm_num at h ⊢
  exact h

private lemma aux_lvp_abs_dSec {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : |dSec x| ≤ 40 := by
  have hcc : Real.cos (π / 4) ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_four] at hcc
  have h6 := aux_lvp_eighth_le hcc
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hs1 : Real.sin x ≤ 1 := Real.sin_le_one x
  have hp : 0 < Real.cos x ^ 6 := by linarith
  unfold dSec
  rw [abs_of_nonneg (div_nonneg (by positivity) hp.le), div_le_iff₀ hp]
  nlinarith

private lemma aux_lvp_abs_dCsc {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) : |dCsc x| ≤ 40 := by
  have hss : Real.sin (π / 4) ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h0
  rw [Real.sin_pi_div_four] at hss
  have h6 := aux_lvp_eighth_le hss
  have hc0 : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hp : 0 < Real.sin x ^ 6 := by linarith
  unfold dCsc
  rw [abs_neg, abs_of_nonneg (div_nonneg (by positivity) hp.le), div_le_iff₀ hp]
  nlinarith

/-- **(C) `|w₂′| ≤ 40` on `[0, π/2]`** at `d = 5` (`5 sin/cos⁶` and `5 cos/sin⁶` are at most
`5·8` on their sides of `π/4`; at a point where `w₂` is not differentiable `deriv` is `0`). -/
theorem abs_deriv_wKernel_five_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    |deriv (wKernel 5 2) x| ≤ 40 := by
  rcases le_total x (π / 4) with h | h
  · rcases aux_lvp_deriv_sec hx0 h with e | e
    · rw [e]; exact aux_lvp_abs_dSec hx0 h
    · rw [e, abs_zero]; norm_num
  · rcases aux_lvp_deriv_csc h hx with e | e
    · rw [e]; exact aux_lvp_abs_dCsc h hx
    · rw [e, abs_zero]; norm_num

/-- **(C) `w₂′ g` is interval-integrable on `[0, π/2]`** for every bounded measurable `g`. -/
theorem intervalIntegrable_deriv_wKernel_five_mul {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    IntervalIntegrable (fun x => deriv (wKernel 5 2) x * g x) volume 0 (π / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
  refine Measure.integrableOn_of_bounded (M := 40 * C) measure_Ioc_lt_top.ne
    ((measurable_deriv _).mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_deriv_wKernel_five_le hx.1.le hx.2) (hC x) (abs_nonneg _) (by norm_num)

/-- `w₂′ g` is interval-integrable on every `[a, b] ⊆ [0, π/2]`. -/
theorem intervalIntegrable_deriv_wKernel_five_mul_of {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (fun x => deriv (wKernel 5 2) x * g x) volume a b :=
  (intervalIntegrable_deriv_wKernel_five_mul hg hC).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le Real.pi_div_two_pos.le]
    exact Icc_subset_Icc ha hb)

private lemma aux_lvp_iI {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    IntervalIntegrable (deriv (wKernel 5 2)) volume a b := by
  have h := intervalIntegrable_deriv_wKernel_five_mul_of (g := fun _ => 1) measurable_const
    (C := 1) (fun _ => by norm_num) ha hab hb
  simpa using h

/-- **The fundamental theorem for `w₂` on `[0, π/2]`** at `d = 5`, across the kink at `π/4`:
`∫_a^b w₂′ = w₂(b) − w₂(a)` for `0 ≤ a ≤ b ≤ π/2`. -/
theorem integral_deriv_wKernel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    ∫ x in a..b, deriv (wKernel 5 2) x = wKernel 5 2 b - wKernel 5 2 a := by
  have hsec : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π / 4 →
      ∫ x in a..b, deriv (wKernel 5 2) x = wKernel 5 2 b - wKernel 5 2 a := by
    intro a b ha hab hb
    rw [← integral_dSec ha hab hb]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (π / 4)).ae_notMem volume] with x hx hxab
    rw [uIoc_of_le hab] at hxab
    exact deriv_wKernel_sec (ha.trans_lt hxab.1)
      (lt_of_le_of_ne (hxab.2.trans hb) fun h => hx (by rw [h]; rfl))
  have hcsc : ∀ {a b : ℝ}, π / 4 ≤ a → a ≤ b → b ≤ π / 2 →
      ∫ x in a..b, deriv (wKernel 5 2) x = wKernel 5 2 b - wKernel 5 2 a := by
    intro a b ha hab hb
    rw [← integral_dCsc ha hab hb]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (π / 2)).ae_notMem volume] with x hx hxab
    rw [uIoc_of_le hab] at hxab
    exact deriv_wKernel_csc (ha.trans_lt hxab.1)
      (lt_of_le_of_ne (hxab.2.trans hb) fun h => hx (by rw [h]; rfl))
  rcases le_total b (π / 4) with h1 | h1
  · exact hsec ha hab h1
  rcases le_total (π / 4) a with h2 | h2
  · exact hcsc h2 hab hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 4) (aux_lvp_iI ha h2 (by
    linarith [Real.pi_pos])) (aux_lvp_iI (by positivity) h1 hb), hsec ha h2 le_rfl,
    hcsc le_rfl h1 hb]
  ring

/-! ### The window integrals `∫_a^b w₂′(x) 1[β ≤ x] dx` -/

/-- `I_{[a,b]}(β) = ∫_a^b w₂′(x) 1[β ≤ x] dx`. -/
def winI (a b β : ℝ) : ℝ := ∫ x in a..b, deriv (wKernel 5 2) x * (if β ≤ x then 1 else 0)

theorem winI_of_le {a b β : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) (hβ : β ≤ a) :
    winI a b β = wKernel 5 2 b - wKernel 5 2 a := by
  unfold winI
  rw [← integral_deriv_wKernel ha hab hb]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  simp only [ite_eq_left (hβ.trans hx.1), mul_one]

theorem winI_of_gt {a b β : ℝ} (hab : a ≤ b) (hβ : b < β) : winI a b β = 0 := by
  unfold winI
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]
  · simp
  rw [uIcc_of_le hab] at hx
  simp only [ite_eq_right (not_le.2 (hx.2.trans_lt hβ)), mul_zero]

theorem winI_of_mem {a b β : ℝ} (ha : 0 ≤ a) (haβ : a ≤ β) (hβb : β ≤ b) (hb : b ≤ π / 2) :
    winI a b β = wKernel 5 2 b - wKernel 5 2 β := by
  have hint : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ π / 2 →
      IntervalIntegrable (fun x => deriv (wKernel 5 2) x * (if β ≤ x then (1 : ℝ) else 0))
        volume c d := fun hc hcd hd =>
    intervalIntegrable_deriv_wKernel_five_mul_of
      (Measurable.ite measurableSet_Ici measurable_const measurable_const) (C := 1)
      (fun x => by split_ifs <;> norm_num) hc hcd hd
  unfold winI
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint ha haβ (hβb.trans hb))
    (hint (ha.trans haβ) hβb hb)]
  have h1 : ∫ x in a..β, deriv (wKernel 5 2) x * (if β ≤ x then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    filter_upwards [(countable_singleton β).ae_notMem volume] with x hx hxab
    rw [uIoc_of_le haβ] at hxab
    have : ¬ β ≤ x := fun h => hx (by rw [le_antisymm hxab.2 h]; rfl)
    simp [this]
  have h2 : ∫ x in β..b, deriv (wKernel 5 2) x * (if β ≤ x then (1 : ℝ) else 0) =
      wKernel 5 2 b - wKernel 5 2 β := by
    rw [← integral_deriv_wKernel (ha.trans haβ) hβb hb]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hβb] at hx
    simp only [ite_eq_left hx.1, mul_one]
  rw [h1, h2, zero_add]

/-! ### The three windows `[0, x₋]`, `[x₋, π/2 − x₋]`, `[π/2 − x₋, π/2]` -/

private lemma aux_lvp_xm_pos : 0 < xMinus 5 := xMinus_pos (by norm_num)

private lemma aux_lvp_xm_lt : xMinus 5 < π / 4 := xMinus_lt_quarter (by norm_num)

private lemma aux_lvp_w_half_pi : wKernel 5 2 (π / 2) = 1 := by
  rw [wKernel, wRad_of_half_pi_le le_rfl, one_pow]

/-- A coefficient constant on each window: `c₁` on `[0, x₋]`, `c₂` on `(x₋, π/2 − x₋)`, `c₃`
from `π/2 − x₋` on. -/
def win (c1 c2 c3 x : ℝ) : ℝ :=
  if x ≤ xMinus 5 then c1 else if x < π / 2 - xMinus 5 then c2 else c3

/-- `c₁ I_{[0,x₋]}(β) + c₂ I_{[x₋, π/2−x₋]}(β) + c₃ I_{[π/2−x₋, π/2]}(β)`. -/
def winSum (c1 c2 c3 β : ℝ) : ℝ :=
  c1 * winI 0 (xMinus 5) β + c2 * winI (xMinus 5) (π / 2 - xMinus 5) β +
    c3 * winI (π / 2 - xMinus 5) (π / 2) β

theorem measurable_win (c1 c2 c3 : ℝ) : Measurable (win c1 c2 c3) :=
  Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

theorem abs_win_le (c1 c2 c3 x : ℝ) : |win c1 c2 c3 x| ≤ |c1| + |c2| + |c3| := by
  have := abs_nonneg c1
  have := abs_nonneg c2
  have := abs_nonneg c3
  unfold win
  split_ifs <;> linarith

theorem win_const (c x : ℝ) : win c c c x = c := by
  unfold win
  split_ifs <;> rfl

theorem win_half_pi (c1 c2 c3 : ℝ) : win c1 c2 c3 (π / 2) = c3 := by
  have h0 := aux_lvp_xm_pos
  have h4 := aux_lvp_xm_lt
  rw [win, ite_eq_right (by linarith [Real.pi_pos]), ite_eq_right (by linarith)]

/-- Splitting `∫₀^{π/2} w₂′ · c · F` at the window ends, for a window coefficient `c`. -/
theorem integral_win {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (c1 c2 c3 : ℝ) :
    ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * (win c1 c2 c3 x * F x) =
      c1 * (∫ x in (0 : ℝ)..xMinus 5, deriv (wKernel 5 2) x * F x) +
        c2 * (∫ x in xMinus 5..(π / 2 - xMinus 5), deriv (wKernel 5 2) x * F x) +
        c3 * ∫ x in (π / 2 - xMinus 5)..(π / 2), deriv (wKernel 5 2) x * F x := by
  have h0 := aux_lvp_xm_pos
  have h4 := aux_lvp_xm_lt
  have hπ := Real.pi_pos
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hI : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ π / 2 →
      IntervalIntegrable (fun x => deriv (wKernel 5 2) x * (win c1 c2 c3 x * F x)) volume a b :=
    fun ha hab hb => intervalIntegrable_deriv_wKernel_five_mul_of
      ((measurable_win c1 c2 c3).mul hF) (C := (|c1| + |c2| + |c3|) * C) (fun x => by
        change |win c1 c2 c3 x * F x| ≤ _
        rw [abs_mul]
        exact mul_le_mul (abs_win_le c1 c2 c3 x) (hC x) (abs_nonneg _) (by positivity))
      ha hab hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := xMinus 5)
      (hI le_rfl h0.le (by linarith)) (hI h0.le (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (a := xMinus 5) (b := π / 2 - xMinus 5)
      (hI h0.le (by linarith) (by linarith)) (hI (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, add_assoc]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h0.le] at hx
    simp only [win, ite_eq_left hx.2]
    ring
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton (π / 2 - xMinus 5)).ae_notMem volume] with x hx hxab
    rw [uIoc_of_le (by linarith)] at hxab
    have h1 : ¬ x ≤ xMinus 5 := not_le.2 hxab.1
    have h2 : x < π / 2 - xMinus 5 := lt_of_le_of_ne hxab.2 fun h => hx (by rw [h]; rfl)
    simp only [win, ite_eq_right h1, ite_eq_left h2]
    ring
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    have h1 : ¬ x ≤ xMinus 5 := fun h => by linarith [hx.1]
    have h2 : ¬ x < π / 2 - xMinus 5 := not_lt.2 hx.1
    simp only [win, ite_eq_right h1, ite_eq_right h2]
    ring

/-! #### `winSum` in closed form on the four regions of `β` -/

theorem winSum_low {c1 c2 c3 β : ℝ} (h0 : 0 ≤ β) (h : β ≤ xMinus 5) :
    winSum c1 c2 c3 β = c1 * (wKernel 5 2 (xMinus 5) - wKernel 5 2 β) +
      c2 * (wKernel 5 2 (π / 2 - xMinus 5) - wKernel 5 2 (xMinus 5)) +
      c3 * (1 - wKernel 5 2 (π / 2 - xMinus 5)) := by
  have hx0 := aux_lvp_xm_pos
  have hx4 := aux_lvp_xm_lt
  have hπ := Real.pi_pos
  rw [winSum, winI_of_mem le_rfl h0 h (by linarith),
    winI_of_le hx0.le (by linarith) (by linarith) h,
    winI_of_le (by linarith) (by linarith) le_rfl (by linarith), aux_lvp_w_half_pi]

theorem winSum_band {c1 c2 c3 β : ℝ} (h1 : xMinus 5 < β) (h2 : β ≤ π / 2 - xMinus 5) :
    winSum c1 c2 c3 β = c2 * (wKernel 5 2 (π / 2 - xMinus 5) - wKernel 5 2 β) +
      c3 * (1 - wKernel 5 2 (π / 2 - xMinus 5)) := by
  have hx0 := aux_lvp_xm_pos
  have hx4 := aux_lvp_xm_lt
  have hπ := Real.pi_pos
  rw [winSum, winI_of_gt hx0.le h1, winI_of_mem hx0.le h1.le h2 (by linarith),
    winI_of_le (by linarith) (by linarith) le_rfl h2, aux_lvp_w_half_pi]
  ring

theorem winSum_high {c1 c2 c3 β : ℝ} (h1 : π / 2 - xMinus 5 < β) (h2 : β ≤ π / 2) :
    winSum c1 c2 c3 β = c3 * (1 - wKernel 5 2 β) := by
  have hx0 := aux_lvp_xm_pos
  have hx4 := aux_lvp_xm_lt
  have hπ := Real.pi_pos
  rw [winSum, winI_of_gt hx0.le (by linarith), winI_of_gt (by linarith) h1,
    winI_of_mem (by linarith) h1.le h2 le_rfl, aux_lvp_w_half_pi]
  ring

theorem winSum_top {c1 c2 c3 β : ℝ} (h : π / 2 < β) : winSum c1 c2 c3 β = 0 := by
  have hx0 := aux_lvp_xm_pos
  have hx4 := aux_lvp_xm_lt
  have hπ := Real.pi_pos
  rw [winSum, winI_of_gt hx0.le (by linarith), winI_of_gt (by linarith) (by linarith),
    winI_of_gt (by linarith) h]
  ring

/-! #### The profiles at one point (`lem:layer-id` `it:li-parts` at one order statistic) -/

/-- `ψ ≤ 0` on the band `(x₋, π/2 − x₋]`. -/
private lemma aux_lvp_psiW_band {β : ℝ} (h1 : xMinus 5 < β) (h2 : β ≤ π / 2 - xMinus 5) :
    psiW 5 β ≤ 0 := by
  have hx0 := aux_lvp_xm_pos
  have hx4 := aux_lvp_xm_lt
  have hπ := Real.pi_pos
  have hK := K_pos 5
  unfold psiW
  rcases le_total β (π / 4) with h | h
  · have hKL := K_mul_wKernel_xMinus (d := 5) (by norm_num)
    have hw : wKernel 5 2 (xMinus 5) ≤ wKernel 5 2 β := by
      rw [wKernel_sec hx0.le (by linarith), wKernel_sec (by linarith) h]
      have hcb : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hcab : Real.cos β ≤ Real.cos (xMinus 5) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) h1.le
      exact pow_le_pow_left₀ (inv_nonneg.2 (hcb.le.trans hcab)) (inv_anti₀ hcb hcab) 5
    nlinarith
  · have hKU := K_mul_wKernel_upper (d := 5) (by norm_num)
    have hw : wKernel 5 2 (π / 2 - xMinus 5) ≤ wKernel 5 2 β := by
      rw [wKernel_csc (by linarith) (by linarith), wKernel_csc h (by linarith)]
      have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsab : Real.sin β ≤ Real.sin (π / 2 - xMinus 5) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2
      exact pow_le_pow_left₀ (inv_nonneg.2 (hsb.le.trans hsab)) (inv_anti₀ hsb hsab) 5
    nlinarith

/-- `ψ ≥ 0` on `[π/2 − x₋, π/2)`. -/
private lemma aux_lvp_psiW_high {β : ℝ} (h1 : π / 2 - xMinus 5 ≤ β) (h2 : β < π / 2) :
    0 ≤ psiW 5 β := by
  have hK := K_pos 5
  have hKU := K_mul_wKernel_upper (d := 5) (by norm_num)
  have hw := wKernel_anti_high (d := 5) (by norm_num) le_rfl h1 h2
  unfold psiW
  nlinarith

/-- **`M_j`'s profile by parts**: `ψ(β)1[β < π/2] = (2 − K)1[β ≤ π/2] + K∫₀^{π/2} w₂′ 1[β ≤ x]`
for `β ≥ 0`, `β ≠ π/2`. -/
theorem profM_parts {β : ℝ} (h0 : 0 ≤ β) (hne : β ≠ π / 2) :
    profM 5 β = (2 - K 5) * (if β ≤ π / 2 then 1 else 0) + K 5 * winSum 1 1 1 β := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [profM, ite_eq_left hlt, ite_eq_left hlt.le, psiW]
    rcases le_or_gt β (xMinus 5) with r1 | r1
    · rw [winSum_low h0 r1]; ring
    rcases le_or_gt β (π / 2 - xMinus 5) with r2 | r2
    · rw [winSum_band r1 r2]; ring
    · rw [winSum_high r2 hlt.le]; ring
  · rw [profM, ite_eq_right (not_lt.2 hgt.le), ite_eq_right (not_le.2 hgt), winSum_top hgt]
    ring

/-- **`P_j`'s profile by parts**: `ψ₊(β)1[β < π/2] = (2 − K)1[β ≤ π/2] +
K∫_{[0,x₋] ∪ [π/2−x₋, π/2]} w₂′ 1[β ≤ x]` for `β ≥ 0`, `β ≠ π/2`. -/
theorem profP_parts {β : ℝ} (h0 : 0 ≤ β) (hne : β ≠ π / 2) :
    profP 5 β = (2 - K 5) * (if β ≤ π / 2 then 1 else 0) + K 5 * winSum 1 0 1 β := by
  have hKL := K_mul_wKernel_xMinus (d := 5) (by norm_num)
  have hKU := K_mul_wKernel_upper (d := 5) (by norm_num)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [profP, ite_eq_left hlt, ite_eq_left hlt.le]
    rcases le_or_gt β (xMinus 5) with r1 | r1
    · rw [winSum_low h0 r1, max_eq_left (psiW_nonneg_low (by norm_num) h0 r1), psiW]
      linear_combination hKU - hKL
    rcases le_or_gt β (π / 2 - xMinus 5) with r2 | r2
    · rw [winSum_band r1 r2, max_eq_right (aux_lvp_psiW_band r1 r2)]
      linear_combination hKU
    · rw [winSum_high r2 hlt.le, max_eq_left (aux_lvp_psiW_high r2.le hlt), psiW]
      ring
  · rw [profP, ite_eq_right (not_lt.2 hgt.le), ite_eq_right (not_le.2 hgt), winSum_top hgt]
    ring

/-- **`Ξ`'s window profile by parts**: `(3/2)P̂ − (3/4)Ĉ` at `β` is
`(3/2)(2 − K)1[β ≤ π/2] + K[(3/2)∫₀^{x₋} + (3/4)∫_{π/2−x₋}^{π/2}] w₂′ 1[β ≤ x]`. -/
theorem profXiWin_parts {β : ℝ} (h0 : 0 ≤ β) (hne : β ≠ π / 2) :
    profXiWin 5 β =
      3 / 2 * (2 - K 5) * (if β ≤ π / 2 then 1 else 0) + K 5 * winSum (3 / 2) 0 (3 / 4) β := by
  have hKL := K_mul_wKernel_xMinus (d := 5) (by norm_num)
  have hx0 := aux_lvp_xm_pos
  have hx4 := aux_lvp_xm_lt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [profXiWin, ite_eq_left hlt, ite_eq_left hlt.le]
    rcases le_or_gt β (xMinus 5) with r1 | r1
    · rw [winSum_low h0 r1, ite_eq_left r1, max_eq_right (by linarith), psiW]
      linear_combination (-3 / 2 : ℝ) * hKL
    rcases le_or_gt β (π / 2 - xMinus 5) with r2 | r2
    · rw [winSum_band r1 r2, ite_eq_right (not_le.2 r1), max_eq_right r2]
      ring
    · rw [winSum_high r2 hlt.le, ite_eq_right (not_le.2 r1), max_eq_left r2.le]
      ring
  · rw [profXiWin, ite_eq_right (not_lt.2 hgt.le), ite_eq_right (not_le.2 hgt), winSum_top hgt]
    ring

/-! ### Integrating over `u`: the order-statistic layers and Fubini -/

/-- The order-statistic layer `G_j(x) = ω{β_j ≤ x}` of a code. -/
def layerGc (S : Finset (E 5)) (j : ℕ) (x : ℝ) : ℝ :=
  (omega 5).real {u : sphere (0 : E 5) 1 | kthAngle S j (u : E 5) ≤ x}

theorem measurable_layerGc (S : Finset (E 5)) (j : ℕ) : Measurable (layerGc S j) :=
  Monotone.measurable fun _ _ hxy =>
    measureReal_mono fun u (hu : kthAngle S j (u : E 5) ≤ _) => hu.trans hxy

theorem abs_layerGc_le (S : Finset (E 5)) (j : ℕ) (x : ℝ) :
    |layerGc S j x| ≤ (omega 5).real univ := by
  rw [layerGc, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

/-- `{β_j = π/2}` is `ω`-null for a code of unit vectors: `β_j` is `π` or an angle `∠(u, η)`,
and each great sphere `{∠(u, η) = π/2}` is null. -/
theorem ae_kthAngle_ne_half_pi (S : Finset (E 5)) (hS : ∀ η ∈ S, ‖η‖ = 1) (j : ℕ) :
    ∀ᵐ u : sphere (0 : E 5) 1 ∂(omega 5), kthAngle S j (u : E 5) ≠ π / 2 := by
  have hsub : {u : sphere (0 : E 5) 1 | ¬ kthAngle S j (u : E 5) ≠ π / 2} ⊆
      ⋃ η ∈ (S : Set (E 5)), {u : sphere (0 : E 5) 1 | angle (u : E 5) η = π / 2} := by
    intro u hu
    simp only [mem_ofPred_eq, not_not] at hu
    simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_coe]
    unfold kthAngle at hu
    split_ifs at hu with h
    · obtain ⟨η, hη, he⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.min'_mem _ h)).1
      exact ⟨η, hη, he.trans hu⟩
    · exfalso
      linarith [Real.pi_pos]
  rw [ae_iff]
  exact measure_mono_null hsub ((measure_biUnion_null_iff S.countable_toSet).2 fun η hη =>
    omega_angle_eq_null (by norm_num) (hS η hη) (by positivity) (by linarith [Real.pi_pos]))

/-- **Fubini on one window**: `∫_ω I_{[a,b]}(β_j) = ∫_a^b w₂′ G_j` for `[a, b] ⊆ [0, π/2]`, and
`u ↦ I_{[a,b]}(β_j(u))` is integrable. -/
theorem integral_window_swap (S : Finset (E 5)) (j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π / 2) :
    Integrable (fun u : sphere (0 : E 5) 1 => winI a b (kthAngle S j (u : E 5))) (omega 5) ∧
      ∫ u, winI a b (kthAngle S j (u : E 5)) ∂(omega 5) =
        ∫ x in a..b, deriv (wKernel 5 2) x * layerGc S j x := by
  set β : sphere (0 : E 5) 1 → ℝ := fun u => kthAngle S j (u : E 5) with hβ
  have hβm : Measurable β := measurable_kthAngle S j
  set F : ℝ → sphere (0 : E 5) 1 → ℝ :=
    fun x u => deriv (wKernel 5 2) x * (if β u ≤ x then 1 else 0) with hFdef
  have hF : Integrable (Function.uncurry F) ((volume.restrict (uIoc a b)).prod (omega 5)) := by
    rw [uIoc_of_le hab]
    refine Integrable.of_bound ?_ 40 ?_
    · exact (((measurable_deriv _).comp measurable_fst).mul
          (Measurable.ite (measurableSet_le (hβm.comp measurable_snd) measurable_fst)
            measurable_const measurable_const)).aestronglyMeasurable
    · have h := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc a b))
        (ν := omega 5)).ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [h] with q hq
      change ‖deriv (wKernel 5 2) q.1 * (if β q.2 ≤ q.1 then (1 : ℝ) else 0)‖ ≤ 40
      have := abs_deriv_wKernel_five_le (ha.trans hq.1.le) (hq.2.trans hb)
      split_ifs
      · rwa [mul_one, Real.norm_eq_abs]
      · rw [mul_zero, norm_zero]
        norm_num
  have hwin : ∀ u, winI a b (β u) = ∫ x in a..b, F x u := fun u => rfl
  refine ⟨?_, ?_⟩
  · refine hF.integral_prod_right.congr (Filter.Eventually.of_forall fun u => ?_)
    change ∫ x in uIoc a b, F x u = winI a b (β u)
    rw [hwin, intervalIntegral.integral_of_le hab, uIoc_of_le hab]
  · change ∫ u, (∫ x in a..b, F x u) ∂(omega 5) = _
    rw [← intervalIntegral_integral_swap hF]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hFdef]
    rw [integral_const_mul]
    congr 1
    have hs : MeasurableSet {u : sphere (0 : E 5) 1 | β u ≤ x} :=
      measurableSet_le hβm measurable_const
    have h := integral_indicator_const (μ := omega 5) (1 : ℝ) hs
    rw [smul_eq_mul, mul_one] at h
    rw [layerGc, ← h]
    rfl

/-- **One layer by parts**: if a profile `φ` is `A·1[β ≤ π/2] + K Σ_i c_i I_i(β)` off
`β = π/2`, then `∫ φ(β_j) dω = A G_j(π/2) + K∫₀^{π/2} w₂′ c G_j` (`lem:layer-id`
`it:li-parts` for one layer). -/
theorem integral_prof_parts (S : Finset (E 5)) (hS : ∀ η ∈ S, ‖η‖ = 1) (j : ℕ) {φ : ℝ → ℝ}
    {A c1 c2 c3 : ℝ}
    (hφ : ∀ β, 0 ≤ β → β ≠ π / 2 →
      φ β = A * (if β ≤ π / 2 then 1 else 0) + K 5 * winSum c1 c2 c3 β) :
    ∫ u, φ (kthAngle S j (u : E 5)) ∂(omega 5) =
      A * layerGc S j (π / 2) +
        K 5 * ∫ x in (0 : ℝ)..(π / 2),
          deriv (wKernel 5 2) x * (win c1 c2 c3 x * layerGc S j x) := by
  have h0 := aux_lvp_xm_pos
  have h4 := aux_lvp_xm_lt
  have hπ := Real.pi_pos
  have hβm : Measurable fun u : sphere (0 : E 5) 1 => kthAngle S j (u : E 5) :=
    measurable_kthAngle S j
  obtain ⟨i1, e1⟩ := integral_window_swap S j (a := 0) (b := xMinus 5) le_rfl h0.le (by linarith)
  obtain ⟨i2, e2⟩ := integral_window_swap S j (a := xMinus 5) (b := π / 2 - xMinus 5) h0.le
    (by linarith) (by linarith)
  obtain ⟨i3, e3⟩ := integral_window_swap S j (a := π / 2 - xMinus 5) (b := π / 2)
    (by linarith) (by linarith) le_rfl
  have hs : MeasurableSet {u : sphere (0 : E 5) 1 | kthAngle S j (u : E 5) ≤ π / 2} :=
    measurableSet_le hβm measurable_const
  have hind : (fun u : sphere (0 : E 5) 1 =>
      (if kthAngle S j (u : E 5) ≤ π / 2 then (1 : ℝ) else 0)) =
      {u : sphere (0 : E 5) 1 | kthAngle S j (u : E 5) ≤ π / 2}.indicator 1 := by
    funext u
    simp only [Set.indicator, mem_ofPred_eq, Pi.one_apply]
  have iA : Integrable (fun u : sphere (0 : E 5) 1 =>
      A * (if kthAngle S j (u : E 5) ≤ π / 2 then (1 : ℝ) else 0)) (omega 5) := by
    have := ((integrable_const (μ := omega 5) (1 : ℝ)).indicator hs).const_mul A
    exact this.congr (Filter.Eventually.of_forall fun u => by
      simp only [Set.indicator, mem_ofPred_eq])
  have eA : ∫ u, A * (if kthAngle S j (u : E 5) ≤ π / 2 then (1 : ℝ) else 0) ∂(omega 5) =
      A * layerGc S j (π / 2) := by
    rw [integral_const_mul, hind]
    have h := integral_indicator_const (μ := omega 5) (1 : ℝ) hs
    rw [smul_eq_mul, mul_one] at h
    rw [layerGc, ← h]
    rfl
  have i1' : Integrable (fun u : sphere (0 : E 5) 1 =>
      c1 * winI 0 (xMinus 5) (kthAngle S j (u : E 5))) (omega 5) := i1.const_mul c1
  have i2' : Integrable (fun u : sphere (0 : E 5) 1 =>
      c2 * winI (xMinus 5) (π / 2 - xMinus 5) (kthAngle S j (u : E 5))) (omega 5) :=
    i2.const_mul c2
  have i3' : Integrable (fun u : sphere (0 : E 5) 1 =>
      c3 * winI (π / 2 - xMinus 5) (π / 2) (kthAngle S j (u : E 5))) (omega 5) :=
    i3.const_mul c3
  have i12 : Integrable (fun u : sphere (0 : E 5) 1 =>
      c1 * winI 0 (xMinus 5) (kthAngle S j (u : E 5)) +
        c2 * winI (xMinus 5) (π / 2 - xMinus 5) (kthAngle S j (u : E 5))) (omega 5) :=
    i1'.add i2'
  have iW : Integrable (fun u : sphere (0 : E 5) 1 =>
      K 5 * (c1 * winI 0 (xMinus 5) (kthAngle S j (u : E 5)) +
        c2 * winI (xMinus 5) (π / 2 - xMinus 5) (kthAngle S j (u : E 5)) +
        c3 * winI (π / 2 - xMinus 5) (π / 2) (kthAngle S j (u : E 5)))) (omega 5) :=
    (i12.add i3').const_mul _
  rw [integral_congr_ae (g := fun u : sphere (0 : E 5) 1 =>
      A * (if kthAngle S j (u : E 5) ≤ π / 2 then (1 : ℝ) else 0) +
        K 5 * (c1 * winI 0 (xMinus 5) (kthAngle S j (u : E 5)) +
          c2 * winI (xMinus 5) (π / 2 - xMinus 5) (kthAngle S j (u : E 5)) +
          c3 * winI (π / 2 - xMinus 5) (π / 2) (kthAngle S j (u : E 5)))) ?_]
  · rw [integral_add iA iW, eA, integral_const_mul, integral_add i12 i3', integral_add i1' i2',
      integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, e3,
      integral_win (measurable_layerGc S j) (abs_layerGc_le S j) c1 c2 c3]
  · filter_upwards [ae_kthAngle_ne_half_pi S hS j] with u hu
    exact hφ _ (kthAngle_nonneg _ _ _) hu

/-! ### Assembly: `𝔑` and `Ξ` in layer form (`lem:layer-id` `it:li-parts`) -/

private lemma aux_lvp_iint (c1 c2 c3 : ℝ) (S : Finset (E 5)) (j : ℕ) :
    IntervalIntegrable (fun x => deriv (wKernel 5 2) x * (win c1 c2 c3 x * layerGc S j x))
      volume 0 (π / 2) :=
  intervalIntegrable_deriv_wKernel_five_mul ((measurable_win c1 c2 c3).mul (measurable_layerGc S j))
    (C := (|c1| + |c2| + |c3|) * (omega 5).real univ) fun x => by
      rw [abs_mul]
      exact mul_le_mul (abs_win_le c1 c2 c3 x) (abs_layerGc_le S j x) (abs_nonneg _)
        (by positivity)

private lemma aux_lvp_lin4 {f1 f2 f3 f4 : ℝ → ℝ} (a1 a2 a3 a4 : ℝ)
    (h1 : IntervalIntegrable (fun x => deriv (wKernel 5 2) x * f1 x) volume 0 (π / 2))
    (h2 : IntervalIntegrable (fun x => deriv (wKernel 5 2) x * f2 x) volume 0 (π / 2))
    (h3 : IntervalIntegrable (fun x => deriv (wKernel 5 2) x * f3 x) volume 0 (π / 2))
    (h4 : IntervalIntegrable (fun x => deriv (wKernel 5 2) x * f4 x) volume 0 (π / 2)) :
    ∫ x in (0 : ℝ)..(π / 2),
        deriv (wKernel 5 2) x * (a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x) =
      a1 * (∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * f1 x) +
        a2 * (∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * f2 x) +
        a3 * (∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * f3 x) +
        a4 * ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * f4 x := by
  set w' := deriv (wKernel 5 2)
  have g1 : IntervalIntegrable (fun x => a1 * (w' x * f1 x)) volume 0 (π / 2) := h1.const_mul a1
  have g2 : IntervalIntegrable (fun x => a2 * (w' x * f2 x)) volume 0 (π / 2) := h2.const_mul a2
  have g3 : IntervalIntegrable (fun x => a3 * (w' x * f3 x)) volume 0 (π / 2) := h3.const_mul a3
  have g4 : IntervalIntegrable (fun x => a4 * (w' x * f4 x)) volume 0 (π / 2) := h4.const_mul a4
  have g12 : IntervalIntegrable (fun x => a1 * (w' x * f1 x) + a2 * (w' x * f2 x)) volume 0
      (π / 2) := g1.add g2
  have g123 : IntervalIntegrable (fun x => a1 * (w' x * f1 x) + a2 * (w' x * f2 x) +
      a3 * (w' x * f3 x)) volume 0 (π / 2) := g12.add g3
  have e : (fun x => w' x * (a1 * f1 x + a2 * f2 x + a3 * f3 x + a4 * f4 x)) =
      fun x => a1 * (w' x * f1 x) + a2 * (w' x * f2 x) + a3 * (w' x * f3 x) +
        a4 * (w' x * f4 x) := by
    funext x
    ring
  rw [e, intervalIntegral.integral_add g123 g4, intervalIntegral.integral_add g12 g3,
    intervalIntegral.integral_add g1 g2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private lemma aux_lvp_unit_image {k : ℕ} (Y : Fin k → E 5) (hY : ∀ i, ‖Y i‖ = 1) :
    ∀ η ∈ Finset.univ.image Y, ‖η‖ = 1 := by
  intro η hη
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
  exact hY i

/-- **(B) `lem:layer-id` `it:li-parts` for `𝔑`** on an injective unit 4-tuple:
`𝔑(Y) = (2 − K) L(π/2) + K∫₀^{π/2} w₂′ L` with `L = Σ_j c_j G_{Y,j}`, `c = coefPsi`. -/
theorem PsiB_eq_parts (Y : Fin 4 → E 5) (hY : ∀ i, ‖Y i‖ = 1) (hinj : Function.Injective Y) :
    PsiB 5 (Finset.univ.image Y) =
      (2 - K 5) * layerL coefPsi Y (π / 2) +
        K 5 * ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * layerL coefPsi Y x := by
  set S := Finset.univ.image Y with hSdef
  have hS := aux_lvp_unit_image Y hY
  have hx0 := aux_lvp_xm_pos
  have hL : ∀ x, layerL coefPsi Y x =
      (-1) * (win 1 1 1 x * layerGc S 1 x) + 1 / 3 * (win 1 1 1 x * layerGc S 2 x) +
        (-(1 / 3)) * (win 1 0 1 x * layerGc S 3 x) + 0 * (win 1 1 1 x * layerGc S 1 x) := by
    intro x
    have c3 : coefPsi 3 x = -(1 / 3) * win 1 0 1 x := by
      by_cases h1 : x ≤ xMinus 5
      · have : ¬ (xMinus 5 < x ∧ x < π / 2 - xMinus 5) := fun h => absurd h.1 (not_lt.2 h1)
        rw [coefPsi, win, ite_eq_left h1, ite_eq_right this]
        norm_num
      · by_cases h2 : x < π / 2 - xMinus 5
        · rw [coefPsi, win, ite_eq_right h1, ite_eq_left h2,
            ite_eq_left (show xMinus 5 < x ∧ x < π / 2 - xMinus 5 from ⟨not_le.1 h1, h2⟩)]
          norm_num
        · have : ¬ (xMinus 5 < x ∧ x < π / 2 - xMinus 5) := fun h => h2 h.2
          rw [coefPsi, win, ite_eq_right h1, ite_eq_right h2, ite_eq_right this]
          norm_num
    simp only [layerL, Finset.sum_range_succ, Finset.sum_range_zero, win_const]
    rw [layerG_eq_kthAngle Y hinj le_rfl (by norm_num), layerG_eq_kthAngle Y hinj (j := 2)
      (by norm_num) (by norm_num), layerG_eq_kthAngle Y hinj (j := 3) (by norm_num)
      (by norm_num), c3]
    simp only [coefPsi, layerGc]
    norm_num
    ring
  simp_rw [hL]
  rw [aux_lvp_lin4 _ _ _ _ (aux_lvp_iint 1 1 1 S 1) (aux_lvp_iint 1 1 1 S 2)
    (aux_lvp_iint 1 0 1 S 3) (aux_lvp_iint 1 1 1 S 1)]
  rw [PsiB, Mnear_two_eq_neg_Mlay (by norm_num), Mlay, Mlay, Play,
    integral_prof_parts S hS 1 fun β h0 hne => profM_parts h0 hne,
    integral_prof_parts S hS 2 fun β h0 hne => profM_parts h0 hne,
    integral_prof_parts S hS 3 fun β h0 hne => profP_parts h0 hne,
    win_half_pi, win_half_pi]
  ring

/-- **(B) `lem:layer-id` `it:li-parts` for `Ξ`** on an injective unit 3-tuple:
`Ξ(Y) = (2 − K) L_end(π/2) + K∫₀^{π/2} w₂′ L` with `L = Σ_j c_j G_{Y,j}`, `c = coefXi`, and
end coefficients `coefXiEnd`. -/
theorem Xi2_eq_parts (Y : Fin 3 → E 5) (hY : ∀ i, ‖Y i‖ = 1) (hinj : Function.Injective Y) :
    Xi2 5 (Finset.univ.image Y) =
      (2 - K 5) * layerL (fun j _ => coefXiEnd j) Y (π / 2) +
        K 5 * ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * layerL coefXi Y x := by
  set S := Finset.univ.image Y with hSdef
  have hS := aux_lvp_unit_image Y hY
  have hG2 := layerG_eq_kthAngle Y hinj (j := 2) (by norm_num) (by norm_num)
  have hG3 := layerG_eq_kthAngle Y hinj (j := 3) (by norm_num) (by norm_num)
  have hL : ∀ x, layerL coefXi Y x =
      2 / 3 * (win 1 1 1 x * layerGc S 2 x) + 1 / 3 * (win 1 1 1 x * layerGc S 3 x) +
        (-1) * (win 1 0 1 x * layerGc S 3 x) + 1 * (win (3 / 2) 0 (3 / 4) x * layerGc S 3 x) := by
    intro x
    have c3 : coefXi 3 x = 1 / 3 * win 1 1 1 x - win 1 0 1 x + win (3 / 2) 0 (3 / 4) x := by
      simp only [coefXi, win]
      split_ifs <;> first | omega | norm_num
    simp only [layerL, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hG2, hG3, c3]
    simp only [coefXi, layerGc, win_const]
    norm_num
    ring
  have hE : layerL (fun j _ => coefXiEnd j) Y (π / 2) =
      2 / 3 * layerGc S 2 (π / 2) + 5 / 6 * layerGc S 3 (π / 2) := by
    simp only [layerL, Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hG2, hG3]
    simp only [coefXiEnd, layerGc]
    norm_num
    rfl
  rw [hE]
  simp_rw [hL]
  rw [aux_lvp_lin4 _ _ _ _ (aux_lvp_iint 1 1 1 S 2) (aux_lvp_iint 1 1 1 S 3)
    (aux_lvp_iint 1 0 1 S 3) (aux_lvp_iint (3 / 2) 0 (3 / 4) S 3)]
  rw [Xi2, Mlay, Mlay, Play,
    integral_prof_parts S hS 2 fun β h0 hne => profM_parts h0 hne,
    integral_prof_parts S hS 3 fun β h0 hne => profM_parts h0 hne,
    integral_prof_parts S hS 3 fun β h0 hne => profP_parts h0 hne,
    integral_prof_parts S hS 3 fun β h0 hne => profXiWin_parts h0 hne]
  ring

end Sausage.Small.P55
