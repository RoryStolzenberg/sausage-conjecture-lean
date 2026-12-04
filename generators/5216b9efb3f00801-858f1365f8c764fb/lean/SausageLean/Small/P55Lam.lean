import SausageLean.Small.P55WeightDefs

/-!
# `λ(γ)` as an order-statistic integral, and in closed form at `d = 5`

`lem:region3`'s pair functional `λ` (pass-7c label; `Lam`) is
`λ(γ) = (2 − K)ℓ(π/2, γ) + K ∫_0^{x₋} w₂′ ℓ(x, γ) dx`, `ℓ(x, γ) = lens d x γ`, the measure of the
points within `x` of both points of a pair at angle `γ`. For the pair code `T = {e₀, e₁}` that is
`ℓ(x, γ) = ω{β₂ ≤ x}`, `β₂` the larger of the two angles (`kthAngle T 2`, `eq:layers`, pass-7c
label), so by Fubini (`w₂′ ≥ 0` on `[0, x₋]`, `K w₂(x₋) = 2`)
`λ(γ) = ∫ profLam(β₂) dω`, `profLam(β) = (2 − K)·[β ≤ π/2] + ψ(β)·[β ≤ x₋]` (`Lam_eq_kth`).

At `d = 5` the pair lifts to `S¹` (`lem:R1-lift`, `j = 2`: `R² ~ Beta(1, 3/2)`), where the lift of
`profLam` is `(2 − K) + 2(1 − c²/s²)^{5/2}·[s ≥ c]` (`c = cos x₋`), and the slice of the pair
(`integral_kthCos_pair`: density `1/(π√(1 − t²))`, `t < cos(γ/2)`) gives
`λ(γ) = (2 − K)(1/2 − γ/2π) + ∫_c^{max(c, cos(γ/2))} lamDens` with
`lamDens t = 2(1 − c²/t²)^{5/2}/(π√(1 − t²))` (`Lam_five_eq`). `λ` is non-increasing in
`γ ∈ (0, π]` (`Lam_antitone`).
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Small.K4

/-- The pair profile of `λ`: `(2 − K)·[β ≤ π/2] + ψ(β)·[β ≤ x₋]`. -/
def profLam (d : ℕ) (β : ℝ) : ℝ :=
  (if β ≤ π / 2 then 2 - K d else 0) + (if β ≤ xMinus d then psiW d β else 0)

/-- The density of `λ`'s window term at `d = 5`: `2(1 − c²/t²)^{5/2}/(π√(1 − t²))` (`0` for
`t < c`, where `√` of a negative number is `0`). -/
def lamDens (t : ℝ) : ℝ :=
  2 * ((1 - cM ^ 2 / t ^ 2) ^ 2 * √(1 - cM ^ 2 / t ^ 2)) / (π * √(1 - t ^ 2))

/-- `λ` at `d = 5` in closed form. -/
def lamC (γ : ℝ) : ℝ :=
  (2 - 16 / 15) * (1 / 2 - γ / (2 * π)) + ∫ t in cM..max cM (cos (γ / 2)), lamDens t

open InnerProductGeometry Metric
open scoped RealInnerProductSpace Interval

/-! ### The constants `c = cos x₋`, `x₋` -/

private lemma aux_lam_c5 : cM ^ 5 = 8 / 15 := by
  unfold cM
  rw [show (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private lemma aux_lam_c0 : 0 < cM := by unfold cM; positivity

private lemma aux_lam_c1 : cM < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 5
  rw [one_pow, aux_lam_c5] at this
  norm_num at this

/-- `c² > 1/2`: otherwise `c⁵ ≤ 1/4 < 8/15`. -/
private lemma aux_lam_c_sq : 1 / 2 < cM ^ 2 := by
  have h0 := aux_lam_c0
  by_contra h
  replace h := not_lt.1 h
  have h4 : cM ^ 4 ≤ 1 / 4 := by nlinarith
  have hc1 : cM ≤ 1 := aux_lam_c1.le
  have : cM ^ 5 ≤ 1 / 4 := by
    calc cM ^ 5 = cM * cM ^ 4 := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hc1 h4 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [aux_lam_c5]

private lemma aux_lam_half_lt_c : √2 / 2 < cM := by
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith [Real.sqrt_nonneg 2, aux_lam_c0, aux_lam_c_sq]

/-- `K c⁻⁵ = 2`. -/
private lemma aux_lam_K_c : 16 / 15 * (cM⁻¹) ^ 5 = 2 := by
  rw [inv_pow, aux_lam_c5]; norm_num

/-- `x₋ = arccos c` at `d = 5`. -/
private lemma aux_lam_xMinus : xMinus 5 = arccos cM := by
  unfold xMinus cM
  rw [K_five]
  norm_num

private lemma aux_lam_x_pos : 0 < xMinus 5 := by
  rw [aux_lam_xMinus]; exact arccos_pos.2 aux_lam_c1

private lemma aux_lam_x_lt : xMinus 5 < π / 4 := by
  rw [aux_lam_xMinus]
  have h := arccos_lt_arccos (by linarith [Real.sqrt_nonneg 2] : (-1 : ℝ) ≤ √2 / 2)
    aux_lam_half_lt_c aux_lam_c1.le
  rwa [← Real.cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])] at h

private lemma aux_lam_cos_x : cos (xMinus 5) = cM := by
  rw [aux_lam_xMinus, cos_arccos (by linarith [aux_lam_c0]) aux_lam_c1.le]

/-! ### `w₂ = sec⁵` on `[0, π/4]` and its derivative -/

private lemma aux_lam_wK {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 4) :
    wKernel 5 2 x = (cos x)⁻¹ ^ 5 := by
  rw [wKernel, wRad_two_eq_sec hx0 hx, one_div]

/-- The derivative `w₂′ = 5 sin/cos⁶` on `[0, x₋]`, written bounded on all of `ℝ`. -/
private def gB (x : ℝ) : ℝ := 5 * sin x / max (cos x) cM ^ 6

private lemma aux_lam_max_pos (x : ℝ) : 0 < max (cos x) cM :=
  lt_max_of_lt_right aux_lam_c0

private lemma aux_lam_gB_cont : Continuous gB :=
  Continuous.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero 6 (aux_lam_max_pos x).ne'

private lemma aux_lam_cos_ge {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ xMinus 5) : cM ≤ cos x := by
  rw [← aux_lam_cos_x]
  exact cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith [aux_lam_x_lt, pi_pos]) hx

private lemma aux_lam_gB_eq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ xMinus 5) :
    gB x = 5 * sin x / cos x ^ 6 := by
  rw [gB, max_eq_left (aux_lam_cos_ge hx0 hx)]

private lemma aux_lam_gB_bound (x : ℝ) : |gB x| ≤ 5 / cM ^ 6 := by
  have hm := aux_lam_max_pos x
  have hm6 : cM ^ 6 ≤ max (cos x) cM ^ 6 :=
    pow_le_pow_left₀ aux_lam_c0.le (le_max_right _ _) 6
  have hs : |5 * sin x| ≤ 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; nlinarith [abs_sin_le_one x]
  rw [gB, abs_div, abs_of_pos (pow_pos hm 6)]
  calc |5 * sin x| / max (cos x) cM ^ 6 ≤ 5 / max (cos x) cM ^ 6 :=
        div_le_div_of_nonneg_right hs (pow_pos hm 6).le
    _ ≤ 5 / cM ^ 6 := div_le_div_of_nonneg_left (by norm_num) (pow_pos aux_lam_c0 6) hm6

private lemma aux_lam_hasDerivAt_sec {x : ℝ} (hc : cos x ≠ 0) :
    HasDerivAt (fun y => (cos y)⁻¹ ^ 5) (5 * sin x / cos x ^ 6) x := by
  have h := ((hasDerivAt_cos x).inv hc).pow 5
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, inv_pow]
  field_simp
  push_cast
  ring

private lemma aux_lam_deriv {x : ℝ} (hx0 : 0 < x) (hx : x ≤ xMinus 5) :
    deriv (wKernel 5 2) x = gB x := by
  have hx4 : x < π / 4 := lt_of_le_of_lt hx aux_lam_x_lt
  have heq : wKernel 5 2 =ᶠ[nhds x] fun y => (cos y)⁻¹ ^ 5 := by
    filter_upwards [Ioo_mem_nhds hx0 hx4] with y hy
    exact aux_lam_wK hy.1.le hy.2.le
  have hc : cos x ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
  rw [((aux_lam_hasDerivAt_sec hc).congr_of_eventuallyEq heq).deriv, aux_lam_gB_eq hx0.le hx]

/-- FTC for `w₂′` on `[b, x₋]`. -/
private lemma aux_lam_ftc {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ xMinus 5) :
    ∫ x in b..xMinus 5, gB x = (cos (xMinus 5))⁻¹ ^ 5 - (cos b)⁻¹ ^ 5 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (cos y)⁻¹ ^ 5)
    (fun x hx => ?_) (aux_lam_gB_cont.intervalIntegrable _ _)
  rw [uIcc_of_le hb] at hx
  have hc : 0 < cos x := lt_of_lt_of_le aux_lam_c0 (aux_lam_cos_ge (hb0.trans hx.1) hx.2)
  exact (aux_lam_hasDerivAt_sec hc.ne').congr_deriv (aux_lam_gB_eq (hb0.trans hx.1) hx.2).symm

/-- **The inner `x`-integral**: `∫_0^{x₋} w₂′(x) 1[b ≤ x] dx = (w₂(x₋) − w₂(b)) 1[b ≤ x₋]`. -/
private lemma aux_lam_inner {b : ℝ} (hb0 : 0 ≤ b) :
    ∫ x in Ioc 0 (xMinus 5), gB x * (if b ≤ x then 1 else 0) =
      if b ≤ xMinus 5 then (cos (xMinus 5))⁻¹ ^ 5 - (cos b)⁻¹ ^ 5 else 0 := by
  have hind : (fun x => gB x * (if b ≤ x then (1 : ℝ) else 0)) = (Ici b).indicator gB := by
    funext x
    by_cases h : b ≤ x <;> simp [Set.indicator, h]
  rw [hind, setIntegral_indicator measurableSet_Ici]
  split_ifs with hbx
  · rw [← aux_lam_ftc hb0 hbx, intervalIntegral.integral_of_le hbx]
    rcases hb0.eq_or_lt with h0 | hpos
    · subst h0
      have : Ioc 0 (xMinus 5) ∩ Ici 0 = Ioc 0 (xMinus 5) := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ici]
        constructor
        · rintro ⟨h, -⟩; exact h
        · intro h; exact ⟨h, h.1.le⟩
      rw [this]
    · have : Ioc 0 (xMinus 5) ∩ Ici b = Icc b (xMinus 5) := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
      rw [this, integral_Icc_eq_integral_Ioc]
  · have : Ioc 0 (xMinus 5) ∩ Ici b = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h2⟩, h3⟩
      exact hbx (h3.trans h2)
    rw [this, Measure.restrict_empty, integral_zero_measure]

/-! ### The canonical pair -/

private lemma aux_lam_lp1 (γ : ℝ) :
    (lensPair 5 γ).1 = EuclideanSpace.single (0 : Fin 5) (1 : ℝ) := by
  simp [lensPair]

private lemma aux_lam_lp2 (γ : ℝ) :
    (lensPair 5 γ).2 = cos γ • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
      sin γ • EuclideanSpace.single (1 : Fin 5) (1 : ℝ) := by
  simp [lensPair]

private lemma aux_lam_inner11 (γ : ℝ) : ⟪(lensPair 5 γ).1, (lensPair 5 γ).1⟫ = 1 := by
  rw [aux_lam_lp1]; simp

private lemma aux_lam_inner12 (γ : ℝ) : ⟪(lensPair 5 γ).1, (lensPair 5 γ).2⟫ = cos γ := by
  rw [aux_lam_lp1, aux_lam_lp2]
  simp [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]

private lemma aux_lam_inner22 (γ : ℝ) : ⟪(lensPair 5 γ).2, (lensPair 5 γ).2⟫ = 1 := by
  rw [aux_lam_lp2]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left]
  simp
  nlinarith [sin_sq_add_cos_sq γ]

private lemma aux_lam_ne_zero {v : E 5} (h : ⟪v, v⟫ = 1) : v ≠ 0 := by
  rintro rfl; simp at h

private lemma aux_lam_pair_ne {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ π) :
    (lensPair 5 γ).1 ≠ (lensPair 5 γ).2 := by
  intro h
  have h1 := aux_lam_inner12 γ
  rw [← h, aux_lam_inner11] at h1
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hγ hγ0
  rw [cos_zero] at this
  linarith

private lemma aux_lam_T (γ : ℝ) :
    Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2] =
      {(lensPair 5 γ).1, (lensPair 5 γ).2} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h) <;> simp [← h]
  · rintro (h | h) <;> simp [h]

private lemma aux_lam_card {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ π) :
    (Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2]).card = 2 := by
  rw [aux_lam_T, Finset.card_pair (aux_lam_pair_ne hγ0 hγ)]

/-- The lens of the canonical pair is the measure of `{β₂ ≤ x}`. -/
private lemma aux_lam_lens_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ π) (x : ℝ) :
    lens 5 x γ = (omega 5).real {u : sphere (0 : E 5) 1 |
      kthAngle (Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2]) 2 (u : E 5) ≤ x} := by
  unfold lens
  congr 1
  ext u
  simp only [mem_inter_iff, cap, mem_ofPred_eq]
  rw [kthAngle_le_iff _ one_le_two (aux_lam_card hγ0 hγ).ge x, countWithin, aux_lam_T,
    Finset.filter_insert, Finset.filter_singleton]
  have hne := aux_lam_pair_ne hγ0 hγ
  by_cases h1 : angle (u : E 5) (lensPair 5 γ).1 ≤ x <;>
    by_cases h2 : angle (u : E 5) (lensPair 5 γ).2 ≤ x <;>
    simp [h1, h2, Finset.card_pair hne]

/-- **`λ` as an order-statistic integral** over the canonical pair. -/
theorem Lam_eq_kth {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ π) :
    Lam 5 γ = ∫ u, profLam 5 (kthAngle (Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2]) 2
      (u : E 5)) ∂(omega 5) := by
  set T := Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2] with hT
  set β : sphere (0 : E 5) 1 → ℝ := fun u => kthAngle T 2 (u : E 5) with hβ
  have hβm : Measurable β := measurable_kthAngle T 2
  have hβ0 : ∀ u, 0 ≤ β u := fun u => kthAngle_nonneg _ _ _
  -- the lens as an integral of the indicator of `{β₂ ≤ x}`
  have hlens : ∀ x, lens 5 x γ = ∫ u, (if β u ≤ x then (1 : ℝ) else 0) ∂(omega 5) := by
    intro x
    rw [aux_lam_lens_eq hγ0 hγ x]
    have hs : MeasurableSet {u : sphere (0 : E 5) 1 | β u ≤ x} :=
      measurableSet_le hβm measurable_const
    have h := integral_indicator_const (μ := omega 5) (1 : ℝ) hs
    rw [smul_eq_mul, mul_one] at h
    rw [← h]
    congr 1
  -- Fubini: the window integral as an `ω`-integral of the inner `x`-integral
  have hwin : ∫ x in (0 : ℝ)..xMinus 5, deriv (wKernel 5 2) x * lens 5 x γ =
      ∫ u, (if β u ≤ xMinus 5 then (cos (xMinus 5))⁻¹ ^ 5 - (cos (β u))⁻¹ ^ 5 else 0)
        ∂(omega 5) := by
    rw [intervalIntegral.integral_of_le aux_lam_x_pos.le]
    have h1 : ∫ x in Ioc 0 (xMinus 5), deriv (wKernel 5 2) x * lens 5 x γ =
        ∫ x in Ioc 0 (xMinus 5), ∫ u, gB x * (if β u ≤ x then (1 : ℝ) else 0) ∂(omega 5) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [aux_lam_deriv hx.1 hx.2, hlens x, integral_const_mul]
    rw [h1, integral_integral_swap]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun u => aux_lam_inner (hβ0 u))
    · refine Integrable.of_bound ?_ (5 / cM ^ 6) (Filter.Eventually.of_forall fun q => ?_)
      · exact ((aux_lam_gB_cont.measurable.comp measurable_fst).mul
          (Measurable.ite (measurableSet_le (hβm.comp measurable_snd) measurable_fst)
            measurable_const measurable_const)).aestronglyMeasurable
      · show ‖gB q.1 * (if β q.2 ≤ q.1 then (1 : ℝ) else 0)‖ ≤ 5 / cM ^ 6
        split_ifs
        · rw [mul_one, Real.norm_eq_abs]; exact aux_lam_gB_bound _
        · rw [mul_zero, norm_zero]; positivity
  -- assemble
  have hK := K_five
  have hm1 : Measurable fun b : ℝ => if b ≤ π / 2 then 2 - K 5 else 0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hm2 : Measurable fun b : ℝ => if b ≤ xMinus 5 then psiW 5 b else 0 :=
    Measurable.ite measurableSet_Iic (measurable_psiW 5) measurable_const
  have hi1 := integrable_prof hm1 (C := |2 - K 5|) (fun b _ _ => by
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _) T 2
  have hi2 := integrable_prof hm2 (C := 2 + K 5 * √2 ^ 5) (fun b h0 hπ => by
    split_ifs
    · exact abs_psiW_le h0 hπ
    · rw [abs_zero]; exact psiW_bound_nonneg 5) T 2
  have hsplit : ∫ u, profLam 5 (β u) ∂(omega 5) =
      ∫ u, (if β u ≤ π / 2 then 2 - K 5 else 0) ∂(omega 5) +
        ∫ u, (if β u ≤ xMinus 5 then psiW 5 (β u) else 0) ∂(omega 5) := by
    rw [← integral_add hi1 hi2]
    rfl
  rw [hsplit]
  unfold Lam
  rw [hwin, hlens (π / 2), ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1
    funext u
    split_ifs <;> ring
  · congr 1
    funext u
    split_ifs with h
    · have hb4 : β u ≤ π / 4 := h.trans aux_lam_x_lt.le
      rw [psiW, aux_lam_wK (hβ0 u) hb4, aux_lam_cos_x, hK]
      linear_combination aux_lam_K_c
    · ring

/-! ### The strict profile: `profLam` off the null set `{β₂ = π/2}` -/

/-- `profLam` with the strict cut `β < π/2`: it agrees with `profLam` off `{β = π/2}` and
vanishes from `π/2` on, as the lift and the slice require. -/
private def profLamS (b : ℝ) : ℝ :=
  (if b < π / 2 then 2 - K 5 else 0) + (if b ≤ xMinus 5 then psiW 5 b else 0)

private lemma aux_lam_meas_profS : Measurable profLamS :=
  (Measurable.ite measurableSet_Iio measurable_const measurable_const).add
    (Measurable.ite measurableSet_Iic (measurable_psiW 5) measurable_const)

private lemma aux_lam_bound_profS (x : ℝ) (h0 : 0 ≤ x) (hπ : x ≤ π) :
    |profLamS x| ≤ |2 - K 5| + (2 + K 5 * √2 ^ 5) := by
  unfold profLamS
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  · split_ifs
    · exact abs_psiW_le h0 hπ
    · rw [abs_zero]; exact psiW_bound_nonneg 5

private lemma aux_lam_profS_zero (x : ℝ) (hx : π / 2 ≤ x) : profLamS x = 0 := by
  have h1 : ¬ x < π / 2 := not_lt.2 hx
  have h2 : ¬ x ≤ xMinus 5 := not_le.2 (by linarith [aux_lam_x_lt, pi_pos])
  simp [profLamS, h1, h2]

/-- `∫ profLam(β₂) dω = ∫ profLamS(β₂) dω`: `β₂ = π/2` only on the two great subspheres
`{⟨u, e_i⟩ = 0}`, which are `ω`-null. -/
private lemma aux_lam_profS_ae (γ : ℝ) :
    ∫ u, profLam 5 (kthAngle (Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2]) 2
      (u : E 5)) ∂(omega 5) =
    ∫ u, profLamS (kthAngle (Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2]) 2
      (u : E 5)) ∂(omega 5) := by
  set T := Finset.univ.image ![(lensPair 5 γ).1, (lensPair 5 γ).2] with hT
  set N : Set (sphere (0 : E 5) 1) := {u | ⟪(u : E 5), (lensPair 5 γ).1⟫ = 0} ∪
    {u | ⟪(u : E 5), (lensPair 5 γ).2⟫ = 0} with hN
  have hN0 : omega 5 N = 0 := measure_union_null
    (omega_hyperplane_null (aux_lam_ne_zero (aux_lam_inner11 γ)))
    (omega_hyperplane_null (aux_lam_ne_zero (aux_lam_inner22 γ)))
  have hsub : ∀ u : sphere (0 : E 5) 1, kthAngle T 2 (u : E 5) = π / 2 → u ∈ N := by
    intro u hu
    unfold kthAngle at hu
    split_ifs at hu with hne
    · obtain ⟨η, hη, hηeq⟩ :=
        Finset.mem_image.1 (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1
      rw [hu] at hηeq
      have h0 : ⟪(u : E 5), η⟫ = 0 := (inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hηeq
      rw [hT, aux_lam_T] at hη
      rcases Finset.mem_insert.1 hη with rfl | h
      · exact Or.inl h0
      · rw [Finset.mem_singleton.1 h] at h0; exact Or.inr h0
    · linarith [pi_pos]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with u hu
  have hne : kthAngle T 2 (u : E 5) ≠ π / 2 := fun h => hu (hsub u h)
  unfold profLam profLamS
  congr 1
  by_cases h : kthAngle T 2 (u : E 5) < π / 2
  · simp [h, h.le]
  · have h' : ¬ kthAngle T 2 (u : E 5) ≤ π / 2 := fun h' => h (lt_of_le_of_ne h' hne)
    simp [h, h']

/-! ### The pair in `E 2` and the isometry `E 2 → E 5` -/

private def uv (a : Fin 2) : E 5 := EuclideanSpace.single (Fin.castLE (by norm_num) a) (1 : ℝ)

private lemma aux_lam_uv_on : Orthonormal ℝ uv :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 5)).comp _ (Fin.castLE_injective _)

private def jLin : E 2 →ₗ[ℝ] E 5 where
  toFun y := ∑ a, y a • uv a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul]

private lemma aux_lam_inner_jLin (x y : E 2) : ⟪jLin x, jLin y⟫ = ⟪x, y⟫ := by
  change ⟪∑ a, x a • uv a, ∑ a, y a • uv a⟫ = ⟪x, y⟫
  rw [aux_lam_uv_on.inner_sum, PiLp.inner_apply]
  simp [mul_comm]

/-- The isometry onto the first two coordinates. -/
private def jMap : E 2 →ₗᵢ[ℝ] E 5 := jLin.isometryOfInner aux_lam_inner_jLin

private lemma aux_lam_jMap_single (i : Fin 2) :
    jMap (EuclideanSpace.single i (1 : ℝ)) = uv i := by
  change ∑ b, (EuclideanSpace.single i (1 : ℝ) : E 2) b • uv b = uv i
  simp [PiLp.single_apply]

/-- The canonical pair at angle `γ` in `E 2`. -/
private def e2 (γ : ℝ) : Fin 2 → E 2 :=
  ![EuclideanSpace.single 0 1,
    cos γ • EuclideanSpace.single 0 1 + sin γ • EuclideanSpace.single 1 1]

private lemma aux_lam_comp (γ : ℝ) :
    jMap ∘ e2 γ = ![(lensPair 5 γ).1, (lensPair 5 γ).2] := by
  funext i
  fin_cases i
  · simp [e2, aux_lam_jMap_single, aux_lam_lp1, uv]
  · simp [e2, aux_lam_jMap_single, aux_lam_lp2, uv]

private lemma aux_lam_e2_zero (γ : ℝ) : e2 γ 0 = EuclideanSpace.single 0 1 := rfl

private lemma aux_lam_e2_one (γ : ℝ) :
    e2 γ 1 = cos γ • EuclideanSpace.single 0 1 + sin γ • EuclideanSpace.single 1 1 := rfl

private lemma aux_lam_e2_inner01 (γ : ℝ) : ⟪e2 γ 0, e2 γ 1⟫ = cos γ := by
  rw [aux_lam_e2_zero, aux_lam_e2_one]
  simp only [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
  simp

private lemma aux_lam_e2_norm (γ : ℝ) : ∀ i, ‖e2 γ i‖ = 1 := by
  intro i
  fin_cases i
  · simp [e2]
  · have h : ‖e2 γ 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, aux_lam_e2_one]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left]
      simp
      nlinarith [sin_sq_add_cos_sq γ]
    simp only [Fin.mk_one]
    nlinarith [norm_nonneg (e2 γ 1)]

private lemma aux_lam_e2_inj {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ π) : Function.Injective (e2 γ) := by
  have h01 : e2 γ 0 ≠ e2 γ 1 := by
    intro h
    have h1 := aux_lam_e2_inner01 γ
    rw [← h, real_inner_self_eq_norm_sq, aux_lam_e2_norm] at h1
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hγ hγ0
    rw [cos_zero] at this
    linarith
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h01
  · exact absurd hab.symm h01
  · rfl

/-! ### The lift of `profLamS` at `j = 2` in closed form -/

private lemma aux_lam_wK_sec {y : ℝ} (hy : √2 / 2 ≤ y) (hy1 : y ≤ 1) :
    wKernel 5 2 (arccos y) = (1 / y) ^ 5 := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hx : arccos y ≤ π / 4 := by
    have := arccos_le_arccos (Real.cos_pi_div_four ▸ hy)
    rwa [arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])] at this
  rw [wKernel, wRad_two_eq_sec (arccos_nonneg y) hx, cos_arccos (by linarith) hy1]

/-- The window profile at `arccos y`, continuous in `y`: `1[β ≤ x₋] ψ(β) = ψ(arccos(max y c))`
(`ψ(x₋) = 0`), on the `sec` branch. -/
private def lamW (y : ℝ) : ℝ := 2 - 16 / 15 * (1 / max y cM) ^ 5

private lemma aux_lam_lamW_cont : Continuous lamW :=
  continuous_const.sub (continuous_const.mul ((continuous_const.div
    (continuous_id.max continuous_const) fun _ => (lt_max_of_lt_right aux_lam_c0).ne').pow 5))

private lemma aux_lam_lamW_le {y : ℝ} (hy : y ≤ cM) : lamW y = 0 := by
  rw [lamW, max_eq_right hy, one_div, aux_lam_K_c, sub_self]

private lemma aux_lam_profS_arccos {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    profLamS (arccos y) = (2 - 16 / 15) + lamW y := by
  unfold profLamS
  rw [ite_eq_left (arccos_lt_pi_div_two.2 hy0), K_five, aux_lam_xMinus]
  congr 1
  rcases le_or_gt cM y with h | h
  · rw [ite_eq_left (arccos_le_arccos h), psiW, K_five,
      aux_lam_wK_sec (aux_lam_half_lt_c.le.trans h) hy1, lamW, max_eq_left h]
  · rw [ite_eq_right (not_le.2 (arccos_lt_arccos (by linarith [aux_lam_c0]) h aux_lam_c1.le)),
      aux_lam_lamW_le h.le]

/-- `B_{2,5} = ∫_0^{π/2} cos θ sin²θ dθ = 1/3`. -/
private lemma aux_lam_projConst : projConst 2 5 = 1 / 3 := by
  unfold projConst
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun x => sin x ^ 3 / 3)
      (cos x ^ (2 - 1) * sin x ^ (5 - 2 - 1)) x := by
    intro x _
    have h := ((hasDerivAt_sin x).pow 3).div_const (3 : ℝ)
    refine h.congr_deriv ?_
    simp only [show (2 : ℕ) - 1 = 1 from rfl, show (5 : ℕ) - 2 - 1 = 2 from rfl, pow_one]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_cos.pow _).mul (continuous_sin.pow _)).intervalIntegrable _ _)]
  simp only [sin_pi_div_two, sin_zero]
  norm_num

private lemma aux_lam_lift_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    liftProf 2 5 profLamS s =
      3 * ∫ θ in (0 : ℝ)..(π / 2), ((2 - 16 / 15) + lamW (cos θ * s)) * (cos θ * sin θ ^ 2) := by
  have hcongr : EqOn
      (fun θ => profLamS (arccos (cos θ * s)) * (cos θ ^ (2 - 1) * sin θ ^ (5 - 2 - 1)))
      (fun θ => ((2 - 16 / 15) + lamW (cos θ * s)) * (cos θ * sin θ ^ 2)) (uIcc 0 (π / 2)) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [pi_pos])] at hθ
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    simp only [show (2 : ℕ) - 1 = 1 from rfl, show (5 : ℕ) - 2 - 1 = 2 from rfl, pow_one]
    rcases hc.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [aux_lam_profS_arccos (mul_pos hpos hs0) (by nlinarith [cos_le_one θ])]
  unfold liftProf
  rw [intervalIntegral.integral_congr hcongr, aux_lam_projConst]
  ring

/-- **The window band.** `3∫_0^{π/2} lamW(s cos θ) cos θ sin²θ dθ = 2(1 − c²/s²)^{5/2}`: empty for
`s ≤ c`; for `s > c` the band is `θ ≤ θ₁ = arccos(c/s)`, with antiderivative
`(2/3) sin³θ − (K/3s⁵) tan³θ`. -/
private lemma aux_lam_win {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ θ in (0 : ℝ)..(π / 2), lamW (cos θ * s) * (cos θ * sin θ ^ 2) =
      2 / 3 * ((1 - cM ^ 2 / s ^ 2) ^ 2 * √(1 - cM ^ 2 / s ^ 2)) := by
  have hcont : Continuous fun θ => lamW (cos θ * s) * (cos θ * sin θ ^ 2) :=
    (aux_lam_lamW_cont.comp (continuous_cos.mul continuous_const)).mul (by fun_prop)
  rcases le_or_gt s cM with hsc | hsc
  · have hz : 1 - cM ^ 2 / s ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]; nlinarith [aux_lam_c0]
    rw [Real.sqrt_eq_zero'.2 hz, mul_zero, mul_zero,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun θ hθ => ?_),
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith [pi_pos])] at hθ
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    show lamW (cos θ * s) * (cos θ * sin θ ^ 2) = 0
    rw [aux_lam_lamW_le (by nlinarith [cos_le_one θ]), zero_mul]
  · set a := cM / s with ha
    have ha0 : 0 < a := div_pos aux_lam_c0 hs0
    have ha1 : a < 1 := (div_lt_one hs0).2 hsc
    have hcM : cM = a * s := by rw [ha]; field_simp
    set θ₁ := arccos a with hθ₁
    have hθ₁0 : 0 ≤ θ₁ := arccos_nonneg a
    have hθ₁1 : θ₁ < π / 2 := arccos_lt_pi_div_two.2 ha0
    have hcθ₁ : cos θ₁ = a := cos_arccos (by linarith) ha1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ₁)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have htail : ∫ θ in θ₁..(π / 2), lamW (cos θ * s) * (cos θ * sin θ ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun θ hθ => ?_),
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hθ₁1.le] at hθ
      have hcle : cos θ ≤ a := by
        rw [← hcθ₁]
        exact cos_le_cos_of_nonneg_of_le_pi hθ₁0 (by linarith [pi_pos, hθ.2]) hθ.1
      show lamW (cos θ * s) * (cos θ * sin θ ^ 2) = 0
      rw [aux_lam_lamW_le ?_, zero_mul]
      calc cos θ * s ≤ a * s := mul_le_mul_of_nonneg_right hcle hs0.le
        _ = cM := hcM.symm
    rw [htail, add_zero]
    set H : ℝ → ℝ := fun θ => 2 / 3 * sin θ ^ 3 - 16 / 15 / (3 * s ^ 5) * tan θ ^ 3 with hH
    have hderiv : ∀ θ ∈ uIcc 0 θ₁,
        HasDerivAt H (lamW (cos θ * s) * (cos θ * sin θ ^ 2)) θ := by
      intro θ hθ
      rw [uIcc_of_le hθ₁0] at hθ
      have hca : a ≤ cos θ := by
        rw [← hcθ₁]; exact cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos]) hθ.2
      have hc : 0 < cos θ := ha0.trans_le hca
      have hcs : cM ≤ cos θ * s := by
        rw [hcM]; exact mul_le_mul_of_nonneg_right hca hs0.le
      have h1 := ((hasDerivAt_sin θ).pow 3).const_mul (2 / 3 : ℝ)
      have h2 := ((Real.hasDerivAt_tan hc.ne').pow 3).const_mul (16 / 15 / (3 * s ^ 5))
      refine (h1.sub h2).congr_deriv ?_
      rw [lamW, max_eq_left hcs, tan_eq_sin_div_cos]
      have hs' : s ≠ 0 := hs0.ne'
      have hc' : cos θ ≠ 0 := hc.ne'
      field_simp
      have hci : cos θ ^ 2 * (cos θ)⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hc', one_pow]
      linear_combination (-48 * sin θ ^ 2) * hci
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hH0 : H 0 = 0 := by simp [hH]
    have hHθ₁ : H θ₁ =
        2 / 3 * √(1 - a ^ 2) ^ 3 - 16 / 15 / (3 * s ^ 5) * (√(1 - a ^ 2) / a) ^ 3 := by
      simp only [hH, tan_eq_sin_div_cos, hθ₁, sin_arccos, cos_arccos (by linarith : (-1 : ℝ) ≤ a)
        ha1.le]
    have hca2 : cM ^ 2 / s ^ 2 = a ^ 2 := by rw [ha, div_pow]
    rw [hH0, hHθ₁, sub_zero, hca2]
    set u := √(1 - a ^ 2) with hu
    have hu2 : u ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
    have key : 16 / 15 / (3 * s ^ 5) * (u / a) ^ 3 = 2 / 3 * a ^ 2 * u ^ 3 := by
      have hK : (16 / 15 : ℝ) = 2 * cM ^ 5 := by rw [aux_lam_c5]; norm_num
      have ha' : a ≠ 0 := ha0.ne'
      have hs' : s ≠ 0 := hs0.ne'
      rw [hK, hcM]
      field_simp
    rw [key]
    linear_combination (2 / 3 * u * (1 - a ^ 2)) * hu2

/-- **The lift of `profLamS`**: `(2 − K) + 2(1 − c²/s²)^{5/2}` on `(0, 1]` (`0` window below
`c`). -/
private lemma aux_lam_lift {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    liftProf 2 5 profLamS s =
      (2 - 16 / 15) + 2 * ((1 - cM ^ 2 / s ^ 2) ^ 2 * √(1 - cM ^ 2 / s ^ 2)) := by
  rw [aux_lam_lift_eq hs0 hs1]
  have hc1 : Continuous fun θ => (2 - 16 / 15 : ℝ) * (cos θ * sin θ ^ 2) := by fun_prop
  have hc2 : Continuous fun θ => lamW (cos θ * s) * (cos θ * sin θ ^ 2) :=
    (aux_lam_lamW_cont.comp (continuous_cos.mul continuous_const)).mul (by fun_prop)
  have hsplit : ∫ θ in (0 : ℝ)..(π / 2), ((2 - 16 / 15) + lamW (cos θ * s)) *
        (cos θ * sin θ ^ 2) =
      (2 - 16 / 15) * (∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ ^ 2) +
        ∫ θ in (0 : ℝ)..(π / 2), lamW (cos θ * s) * (cos θ * sin θ ^ 2) := by
    have hfun : (fun θ => ((2 - 16 / 15) + lamW (cos θ * s)) * (cos θ * sin θ ^ 2)) =
        fun θ => (2 - 16 / 15 : ℝ) * (cos θ * sin θ ^ 2) +
          lamW (cos θ * s) * (cos θ * sin θ ^ 2) := by
      funext θ; ring
    rw [hfun, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hB : ∫ θ in (0 : ℝ)..(π / 2), cos θ * sin θ ^ 2 = 1 / 3 := by
    have := aux_lam_projConst
    unfold projConst at this
    simpa using this
  rw [hsplit, hB, aux_lam_win hs0 hs1]
  ring

/-! ### The slice of the pair -/

private lemma aux_lam_den_ne {X t : ℝ} (hX : X < 1) (ht0 : 0 ≤ t) (ht : t ≤ X) :
    π * √(1 - t ^ 2) ≠ 0 :=
  mul_ne_zero pi_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne'

private lemma aux_lam_D_contOn {X : ℝ} (hX : X < 1) :
    ContinuousOn (fun t : ℝ => 1 / (π * √(1 - t ^ 2))) (Icc 0 X) :=
  continuousOn_const.div (by fun_prop) fun t ht => aux_lam_den_ne hX ht.1 ht.2

private lemma aux_lam_lamDens_contOn {X : ℝ} (hX : X < 1) : ContinuousOn lamDens (Icc cM X) := by
  have hq : ContinuousOn (fun t : ℝ => 1 - cM ^ 2 / t ^ 2) (Icc cM X) :=
    continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun t ht =>
      pow_ne_zero 2 (aux_lam_c0.trans_le ht.1).ne')
  exact (continuousOn_const.mul ((hq.pow 2).mul hq.sqrt)).div (by fun_prop) fun t ht =>
    aux_lam_den_ne hX (aux_lam_c0.le.trans ht.1) ht.2

private lemma aux_lam_lamDens_zero {t : ℝ} (ht0 : 0 < t) (ht : t ≤ cM) : lamDens t = 0 := by
  have hz : 1 - cM ^ 2 / t ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]; nlinarith
  rw [lamDens, Real.sqrt_eq_zero'.2 hz]
  simp

private lemma aux_lam_lamDens_nonneg (t : ℝ) : 0 ≤ lamDens t := by
  unfold lamDens; positivity

private lemma aux_lam_int_zero {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ cM) :
    ∫ t in (0 : ℝ)..Y, lamDens t = 0 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_,
    intervalIntegral.integral_zero]
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [uIoc_of_le hY0] at ht
  exact aux_lam_lamDens_zero ht.1 (ht.2.trans hY)

private lemma aux_lam_ii_zero : IntervalIntegrable lamDens volume 0 cM := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_congr_fun (f := fun _ => (0 : ℝ)) (fun t ht => ?_)
    measurableSet_uIoc).1 integrableOn_zero
  rw [uIoc_of_le aux_lam_c0.le] at ht
  exact (aux_lam_lamDens_zero ht.1 ht.2).symm

private lemma aux_lam_ii {X : ℝ} (hX0 : 0 ≤ X) (hX : X < 1) :
    IntervalIntegrable lamDens volume 0 X := by
  rcases le_or_gt X cM with h | h
  · exact aux_lam_ii_zero.mono_set (by
      rw [uIcc_of_le hX0, uIcc_of_le aux_lam_c0.le]; exact Icc_subset_Icc le_rfl h)
  · exact aux_lam_ii_zero.trans ((aux_lam_lamDens_contOn hX).intervalIntegrable_of_Icc h.le)

private lemma aux_lam_int_shift {X : ℝ} (hX0 : 0 ≤ X) (hX : X < 1) :
    ∫ t in (0 : ℝ)..X, lamDens t = ∫ t in cM..max cM X, lamDens t := by
  rcases le_or_gt X cM with h | h
  · rw [aux_lam_int_zero hX0 h, max_eq_left h, intervalIntegral.integral_same]
  · rw [max_eq_right h.le, ← intervalIntegral.integral_add_adjacent_intervals aux_lam_ii_zero
      ((aux_lam_lamDens_contOn hX).intervalIntegrable_of_Icc h.le),
      aux_lam_int_zero aux_lam_c0.le le_rfl, zero_add]

/-- `∫_0^X dt/(π√(1 − t²)) = arcsin X/π`. -/
private lemma aux_lam_int_D {X : ℝ} (hX0 : 0 ≤ X) (hX : X < 1) :
    ∫ t in (0 : ℝ)..X, 1 / (π * √(1 - t ^ 2)) = arcsin X / π := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => arcsin t / π)
    (fun t ht => ?_) ((aux_lam_D_contOn hX).intervalIntegrable_of_Icc hX0)]
  · simp
  · rw [uIcc_of_le hX0] at ht
    refine ((hasDerivAt_arcsin (ne_of_gt (by linarith [ht.1]))
      (ne_of_lt (by linarith [ht.2]))).div_const π).congr_deriv ?_
    rw [div_div, mul_comm]

/-- The indicator `[t < X]` cuts `∫_0^1` to `∫_0^X`. -/
private lemma aux_lam_cut {X : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (G : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, G t * (if t < X then 1 else 0) = ∫ t in (0 : ℝ)..X, G t := by
  have hind : (fun t => G t * (if t < X then (1 : ℝ) else 0)) = (Iio X).indicator G := by
    funext t
    by_cases h : t < X <;> simp [Set.indicator, h]
  have hset : Ioc (0 : ℝ) 1 ∩ Iio X = Ioo 0 X := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hX0, hind,
    setIntegral_indicator measurableSet_Iio, hset, integral_Ioc_eq_integral_Ioo]

/-- `√((1 + cos γ)/2) = cos(γ/2)` on `[0, π]`. -/
private lemma aux_lam_half {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ π) :
    √((1 + cos γ) / 2) = cos (γ / 2) := by
  have hc : 0 ≤ cos (γ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have h : (1 + cos γ) / 2 = cos (γ / 2) ^ 2 := by
    rw [cos_sq, show 2 * (γ / 2) = γ by ring]; ring
  rw [h, Real.sqrt_sq hc]

/-- **`λ` in closed form at `d = 5`.** -/
theorem Lam_five_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ π) : Lam 5 γ = lamC γ := by
  rcases hγ.lt_or_eq with hγπ | rfl
  · have hX0 : 0 ≤ cos (γ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
    have hX1 : cos (γ / 2) < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (by linarith :
        0 < γ / 2)
      rwa [cos_zero] at this
    have hg : ⟪e2 γ 0, e2 γ 1⟫ ∈ Ioo (-1 : ℝ) 1 := by
      rw [aux_lam_e2_inner01]
      constructor
      · have := cos_lt_cos_of_nonneg_of_le_pi hγ0.le le_rfl hγπ
        rwa [cos_pi] at this
      · have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hγ hγ0
        rwa [cos_zero] at this
    have hm := aux_lam_meas_profS
    rw [Lam_eq_kth hγ0 hγ, aux_lam_profS_ae, ← aux_lam_comp γ,
      integral_kthAngle_lift (by norm_num) (by norm_num) jMap (e2 γ) (aux_lam_e2_norm γ)
        (aux_lam_e2_inj hγ0 hγ) (by norm_num) le_rfl hm aux_lam_bound_profS,
      integral_kthCos_pair (aux_lam_e2_norm γ) hg (measurable_liftProf 2 5 hm)
        (abs_liftProf_le 2 5 hm aux_lam_bound_profS)
        (fun s hs => liftProf_of_nonpos 2 5 aux_lam_profS_zero hs),
      aux_lam_e2_inner01, aux_lam_half hγ0.le hγ, aux_lam_cut hX0 hX1.le]
    have hpt : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) (cos (γ / 2)) →
        liftProf 2 5 profLamS t * sliceDens 2 t =
          (2 - 16 / 15) * (1 / (π * √(1 - t ^ 2))) + lamDens t := by
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hX0] at ht
      have ht1 : t ≤ 1 := ht.2.trans hX1.le
      rw [aux_lam_lift ht.1 ht1, sliceDens_two ⟨by linarith [ht.1], ht1⟩, lamDens]
      ring
    rw [intervalIntegral.integral_congr_ae hpt, intervalIntegral.integral_add
      (((aux_lam_D_contOn hX1).intervalIntegrable_of_Icc hX0).const_mul _) (aux_lam_ii hX0 hX1),
      intervalIntegral.integral_const_mul, aux_lam_int_D hX0 hX1, aux_lam_int_shift hX0 hX1]
    have harc : arcsin (cos (γ / 2)) = π / 2 - γ / 2 := by
      rw [← sin_pi_div_two_sub, arcsin_sin (by linarith [pi_pos]) (by linarith)]
    unfold lamC
    rw [harc]
    congr 1
    field_simp
  · unfold Lam lamC
    have h0 : ∀ x, 0 ≤ x → x ≤ π / 2 → lens 5 x π = 0 := fun x hx0 hx =>
      lens_eq_zero_of_two_mul_le (by norm_num) hx0 hx (by linarith) le_rfl
    rw [h0 (π / 2) (by positivity) le_rfl, intervalIntegral.integral_congr
      (g := fun _ => (0 : ℝ)) (fun x hx => ?_), intervalIntegral.integral_zero, cos_pi_div_two,
      max_eq_left aux_lam_c0.le, intervalIntegral.integral_same,
      show π / (2 * π) = 1 / 2 by rw [div_eq_iff (by positivity)]; ring]
    · ring
    · rw [uIcc_of_le aux_lam_x_pos.le] at hx
      show deriv (wKernel 5 2) x * lens 5 x π = 0
      rw [h0 x hx.1 (hx.2.trans (by linarith [aux_lam_x_lt, pi_pos])), mul_zero]

/-- **`λ` is non-increasing** on `(0, π]`. -/
theorem Lam_antitone : AntitoneOn (Lam 5) (Ioc 0 π) := by
  intro a ha b hb hab
  rw [Lam_five_eq ha.1 ha.2, Lam_five_eq hb.1 hb.2]
  unfold lamC
  have hπ := pi_pos
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have : a / (2 * π) ≤ b / (2 * π) := div_le_div_of_nonneg_right hab (by positivity)
    linarith
  · have hcos : cos (b / 2) ≤ cos (a / 2) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [hb.2]) (by linarith)
    have hXab : max cM (cos (b / 2)) ≤ max cM (cos (a / 2)) := max_le_max le_rfl hcos
    have hcXb : cM ≤ max cM (cos (b / 2)) := le_max_left _ _
    have hXa1 : max cM (cos (a / 2)) < 1 := by
      refine max_lt aux_lam_c1 ?_
      have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ha.2])
        (by linarith [ha.1] : 0 < a / 2)
      rwa [cos_zero] at this
    have hcont := aux_lam_lamDens_contOn hXa1
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := max cM (cos (b / 2)))
      ((hcont.mono (Icc_subset_Icc le_rfl hXab)).intervalIntegrable_of_Icc hcXb)
      ((hcont.mono (Icc_subset_Icc hcXb le_rfl)).intervalIntegrable_of_Icc hXab)]
    have := intervalIntegral.integral_nonneg (μ := volume) hXab fun t _ => aux_lam_lamDens_nonneg t
    linarith

end Sausage.Small.P55
