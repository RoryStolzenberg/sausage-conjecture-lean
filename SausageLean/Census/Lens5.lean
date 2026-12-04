import SausageLean.Small.Layer

/-!
# The two-cap lens in `S⁴` in closed form (`lem:app-lens`, d = 5)

`lens_five_eq`: for `0 < x ≤ π/2` and `0 ≤ γ < 2x`, the `ω`-measure `ℓ₅(x, γ)` of two caps of
angular radius `x` whose centres are at angle `γ` is `lensClosed5 x γ`, the closed form printed
in the proof of `lem:app-lens`.

The route is the paper's. Project onto the plane `L` of the two centres
(`integral_starProjection_plane2`, weight `3 cos φ sin² φ` at d = 5) and parametrise the circle
of `L` by the symmetric frame `f₁ ∝ η + η′`, `f₂ ⊥ f₁`. Then `u` lies in both caps iff
`c ≤ cos φ · cos(|θ| + γ/2)`, with `c = cos x` and `θ ∈ [−π, π]`.
* The `φ`-integral at fixed `θ` is `(1 − c² sec² ψ)^{3/2}` with `ψ = |θ| + γ/2` when
  `c ≤ cos ψ`, and `0` otherwise (`integral_phi`: the integrand is the indicator of
  `[0, arccos(c / cos ψ)]`, and `sin³` is an antiderivative of the weight).
* Folding `θ ↦ |θ|` and shifting by `γ/2` leaves the paper's one-dimensional form
  `ℓ₅ = (1/π) ∫_{γ/2}^{x} (1 − c² sec² ψ)^{3/2} dψ`.
* That integral is closed by the fundamental theorem of calculus with the paper's antiderivative,
  rewritten in the angle `ψ` (`anti`). The term `arctan(t (s² − c²t²)^{−1/2})` becomes
  `arcsin(sin ψ / s)`, so the antiderivative is continuous up to the tangency `ψ = x`, and no
  limit is needed at the endpoint.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Census

/-- `lem:app-lens`, the closed form at d = 5. -/
noncomputable def lensClosed5 (x γ : ℝ) : ℝ :=
  let c := Real.cos x; let s := Real.sin x; let t := Real.tan (γ / 2)
  let R := Real.sqrt (s ^ 2 - c ^ 2 * t ^ 2)
  (1 - c) / 2 - c * s ^ 2 / 4 +
    (c ^ 2 * t * R / 2 + c * (1 + s ^ 2 / 2) * Real.arcsin (c * t / s) - Real.arctan (t / R)) / π

namespace Lens5

/-! ### The one-dimensional form and its antiderivative -/

/-- The integrand of the one-dimensional form, `(1 − c² sec² ψ)^{3/2}` with `c = cos x`. -/
def integrand (x ψ : ℝ) : ℝ := √(1 - (Real.cos x / Real.cos ψ) ^ 2) ^ 3

/-- An antiderivative of `integrand x` on `[0, x)`, in the angle `ψ` (the paper's antiderivative
in `t = tan ψ`, with `arctan(t (s² − c²t²)^{−1/2}) = arcsin(sin ψ / s)`). -/
def anti (x ψ : ℝ) : ℝ :=
  Real.arcsin (Real.sin ψ / Real.sin x) -
    Real.cos x * (1 + Real.sin x ^ 2 / 2) * Real.arcsin (Real.cos x * Real.tan ψ / Real.sin x) -
    Real.cos x ^ 2 / 2 * Real.tan ψ * √(Real.sin x ^ 2 - Real.cos x ^ 2 * Real.tan ψ ^ 2)

/-- `anti x` is an antiderivative of `integrand x` on `[0, x)`. -/
theorem hasDerivAt_anti {x ψ : ℝ} (hx : x ≤ π / 2) (hψ0 : 0 ≤ ψ) (hψx : ψ < x) :
    HasDerivAt (anti x) (integrand x ψ) ψ := by
  unfold anti integrand
  have hp := pi_pos
  set c := Real.cos x with hcdef
  set s := Real.sin x with hsdef
  set k := Real.cos ψ with hkdef
  set u := Real.sin ψ with hudef
  have hk : 0 < k := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hk0 : k ≠ 0 := hk.ne'
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 ≤ c := cos_nonneg_of_mem_Icc ⟨by linarith, hx⟩
  have hu : 0 ≤ u := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq x
  have hku : u ^ 2 + k ^ 2 = 1 := sin_sq_add_cos_sq ψ
  have hck : c < k := cos_lt_cos_of_nonneg_of_le_pi hψ0 (by linarith) hψx
  have hus : u < s := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx hψx
  -- `sin(x − ψ) > 0`, i.e. `c u < s k`
  have hcusk : c * u < s * k := by
    have h := sin_pos_of_pos_of_lt_pi (sub_pos.2 hψx) (by linarith)
    rw [sin_sub] at h
    linarith
  have htan : Real.tan ψ = u / k := tan_eq_sin_div_cos ψ
  set Q := √(1 - (c / k) ^ 2) with hQdef
  have hQ2 : Q ^ 2 = 1 - (c / k) ^ 2 := by
    rw [hQdef, sq_sqrt]
    rw [sub_nonneg, div_pow, div_le_one (by positivity)]
    nlinarith
  have hQ : 0 < Q := by
    rw [hQdef]
    apply sqrt_pos.2
    rw [sub_pos, div_pow, div_lt_one (by positivity)]
    nlinarith
  have hQk : Q ^ 2 * k ^ 2 = k ^ 2 - c ^ 2 := by
    rw [hQ2]; field_simp
  -- the three radicals, as multiples of `Q`
  have hr1 : √(1 - (u / s) ^ 2) = k * Q / s := by
    rw [← sqrt_sq (by positivity : 0 ≤ k * Q / s)]
    congr 1
    field_simp
    nlinarith
  have hr2 : √(1 - (c * (u / k) / s) ^ 2) = Q / s := by
    rw [← sqrt_sq (by positivity : 0 ≤ Q / s)]
    congr 1
    field_simp
    nlinarith
  have hr3 : √(s ^ 2 - c ^ 2 * (u / k) ^ 2) = Q := by
    rw [← sqrt_sq hQ.le]
    congr 1
    field_simp
    nlinarith
  -- derivatives of the pieces
  have harg1 : u / s ≠ -1 ∧ u / s ≠ 1 := by
    constructor
    · intro h; rw [div_eq_iff hs.ne'] at h; linarith
    · intro h; rw [div_eq_iff hs.ne'] at h; linarith
  have harg2 : c * Real.tan ψ / s ≠ -1 ∧ c * Real.tan ψ / s ≠ 1 := by
    rw [htan]
    have h0 : 0 ≤ c * (u / k) / s := by positivity
    constructor
    · intro h; linarith
    · intro h
      rw [div_eq_iff hs.ne', mul_div_assoc', div_eq_iff hk.ne'] at h
      linarith
  have hd1 : HasDerivAt (fun ψ => Real.arcsin (Real.sin ψ / s)) (1 / Q) ψ := by
    have h := (hasDerivAt_arcsin harg1.1 harg1.2).comp ψ ((hasDerivAt_sin ψ).div_const s)
    refine h.congr_deriv ?_
    rw [hr1, ← hkdef]
    field_simp
  have hdt : HasDerivAt Real.tan (1 / k ^ 2) ψ := hasDerivAt_tan hk.ne'
  have hd2 : HasDerivAt (fun ψ => Real.arcsin (c * Real.tan ψ / s)) (c / (k ^ 2 * Q)) ψ := by
    have h := (hasDerivAt_arcsin harg2.1 harg2.2).comp ψ ((hdt.const_mul c).div_const s)
    refine h.congr_deriv ?_
    rw [htan, hr2]
    field_simp
  have hd3 : HasDerivAt (fun ψ => Real.tan ψ * √(s ^ 2 - c ^ 2 * Real.tan ψ ^ 2))
      (Q / k ^ 2 - c ^ 2 * u ^ 2 / (k ^ 4 * Q)) ψ := by
    have hne : s ^ 2 - c ^ 2 * Real.tan ψ ^ 2 ≠ 0 := by
      rw [htan]
      intro h
      have h3 := hr3
      rw [h, sqrt_zero] at h3
      exact hQ.ne' h3.symm
    have h := hdt.mul (((hdt.pow 2).const_mul (c ^ 2)).const_sub (s ^ 2) |>.sqrt hne)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, htan, hr3]
    field_simp
    have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk0
    linear_combination (-(2 * u ^ 2 * c ^ 2)) * hkk
  have h := ((hd1.sub (hd2.const_mul (c * (1 + s ^ 2 / 2)))).sub
    (hd3.const_mul (c ^ 2 / 2)))
  convert h using 1
  · funext y; simp only [Pi.sub_apply]; ring
  · have hu2 : u ^ 2 = 1 - k ^ 2 := by linarith
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    have hN : 1 / Q - c * (1 + s ^ 2 / 2) * (c / (k ^ 2 * Q)) -
        c ^ 2 / 2 * (Q / k ^ 2 - c ^ 2 * u ^ 2 / (k ^ 4 * Q)) =
        (k ^ 4 - c ^ 2 * (1 + s ^ 2 / 2) * k ^ 2 - c ^ 2 / 2 * (Q ^ 2 * k ^ 2 - c ^ 2 * u ^ 2)) /
          (k ^ 4 * Q) := by
      field_simp
    have hP : k ^ 4 - c ^ 2 * (1 + s ^ 2 / 2) * k ^ 2 -
        c ^ 2 / 2 * (Q ^ 2 * k ^ 2 - c ^ 2 * u ^ 2) = Q ^ 4 * k ^ 4 := by
      linear_combination (-c ^ 2 * k ^ 2 / 2) * hs2 +
        (-c ^ 2 / 2 - (Q ^ 2 * k ^ 2 + k ^ 2 - c ^ 2)) * hQk + (c ^ 4 / 2) * hu2
    rw [hN, hP]
    field_simp

/-- `|integrand x ψ| ≤ 1`. -/
theorem abs_integrand_le (x ψ : ℝ) : |integrand x ψ| ≤ 1 := by
  unfold integrand
  rw [abs_of_nonneg (by positivity)]
  refine pow_le_one₀ (sqrt_nonneg _) ?_
  exact (sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq sqrt_one

/-- `integrand x` is measurable. -/
theorem measurable_integrand (x : ℝ) : Measurable (integrand x) := by
  unfold integrand
  fun_prop

/-- Bounded measurable functions are interval integrable. -/
theorem intervalIntegrable_of_abs_le_one {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)

/-- `anti x` is continuous on `[a, x]` for `a ≥ 0`, the tangency `ψ = x` included. -/
theorem continuousOn_anti {x a : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) (ha : 0 ≤ a) :
    ContinuousOn (anti x) (Icc a x) := by
  have hp := pi_pos
  rcases hx.lt_or_eq with hlt | heq
  · have htan : ContinuousOn Real.tan (Icc a x) := continuousOn_tan.mono fun y hy =>
      (cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩).ne'
    unfold anti
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) ?_
    · exact (continuous_arcsin.comp (continuous_sin.div_const _)).continuousOn
    · exact continuousOn_const.mul
        (continuous_arcsin.comp_continuousOn ((continuousOn_const.mul htan).div_const _))
    · exact (continuousOn_const.mul htan).mul (continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_const.mul (htan.pow 2))))
  · have he : anti x = fun ψ => Real.arcsin (Real.sin ψ / Real.sin x) := by
      funext ψ
      simp [anti, heq, cos_pi_div_two]
    rw [he]
    exact (continuous_arcsin.comp (continuous_sin.div_const _)).continuousOn

/-- The value at the tangency `ψ = x`: `π/2 − c (1 + s²/2) π/2`. -/
theorem anti_self {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) :
    anti x x = π / 2 - Real.cos x * (1 + Real.sin x ^ 2 / 2) * (π / 2) := by
  have hp := pi_pos
  have hs : 0 < Real.sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  rcases hx.lt_or_eq with hlt | heq
  · have hc : 0 < Real.cos x := cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    have ht : Real.tan x = Real.sin x / Real.cos x := tan_eq_sin_div_cos x
    have h1 : Real.cos x * Real.tan x / Real.sin x = 1 := by
      rw [ht]; field_simp
    have h2 : Real.sin x ^ 2 - Real.cos x ^ 2 * Real.tan x ^ 2 = 0 := by
      rw [ht, div_pow, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne'), sub_self]
    simp only [anti, div_self hs.ne', h1, h2, arcsin_one, sqrt_zero, mul_zero, sub_zero]
  · subst heq
    simp [anti, cos_pi_div_two, sin_pi_div_two, arcsin_one]

/-- The fundamental theorem of calculus on `[a, x]`. -/
theorem integral_integrand {x a : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) (ha : 0 ≤ a) (hax : a ≤ x) :
    ∫ ψ in a..x, integrand x ψ = anti x x - anti x a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax (continuousOn_anti hx0 hx ha)
    (fun _ hψ => hasDerivAt_anti hx (ha.trans hψ.1.le) hψ.2)
    (intervalIntegrable_of_abs_le_one (measurable_integrand x) (abs_integrand_le x) a x)

/-- `arcsin(sin ψ / s) = arctan(tan ψ (s² − c² tan² ψ)^{−1/2})` for `0 ≤ ψ < x ≤ π/2`. -/
theorem arcsin_eq_arctan_of_lt {x ψ : ℝ} (hx : x ≤ π / 2) (hψ0 : 0 ≤ ψ) (hψx : ψ < x) :
    Real.arcsin (Real.sin ψ / Real.sin x) =
      Real.arctan (Real.tan ψ / √(Real.sin x ^ 2 - Real.cos x ^ 2 * Real.tan ψ ^ 2)) := by
  have hp := pi_pos
  set c := Real.cos x with hcdef
  set s := Real.sin x with hsdef
  set k := Real.cos ψ with hkdef
  set u := Real.sin ψ with hudef
  have hk : 0 < k := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq x
  have hku : u ^ 2 + k ^ 2 = 1 := sin_sq_add_cos_sq ψ
  have hc : 0 ≤ c := cos_nonneg_of_mem_Icc ⟨by linarith, hx⟩
  have hu : 0 ≤ u := sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith)
  have hck : c < k := cos_lt_cos_of_nonneg_of_le_pi hψ0 (by linarith) hψx
  have hus : u < s := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hx hψx
  have htan : Real.tan ψ = u / k := tan_eq_sin_div_cos ψ
  set Q := √(1 - (c / k) ^ 2) with hQdef
  have hQ2 : Q ^ 2 = 1 - (c / k) ^ 2 := by
    rw [hQdef, sq_sqrt]
    rw [sub_nonneg, div_pow, div_le_one (by positivity)]
    nlinarith
  have hQ : 0 < Q := by
    rw [hQdef]
    apply sqrt_pos.2
    rw [sub_pos, div_pow, div_lt_one (by positivity)]
    nlinarith
  have hQk : Q ^ 2 * k ^ 2 = k ^ 2 - c ^ 2 := by
    rw [hQ2]; field_simp
  have hr1 : √(1 - (u / s) ^ 2) = k * Q / s := by
    rw [← sqrt_sq (by positivity : 0 ≤ k * Q / s)]
    congr 1
    field_simp
    nlinarith
  have hr3 : √(s ^ 2 - c ^ 2 * (u / k) ^ 2) = Q := by
    rw [← sqrt_sq hQ.le]
    congr 1
    field_simp
    nlinarith
  have hmem : u / s ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [lt_div_iff₀ hs]; linarith
    · rw [div_lt_one hs]; exact hus
  rw [arcsin_eq_arctan hmem, hr1, htan, hr3]
  congr 1
  field_simp

/-! ### The inner `φ`-integral of the polar formula -/

/-- The `φ`-integral at circle angle `ψ` from the bisector side: `(1 − c² sec² ψ)^{3/2}` where
`c ≤ cos ψ`, and `0` elsewhere. -/
def slice (x ψ : ℝ) : ℝ := if Real.cos x ≤ Real.cos ψ then integrand x ψ else 0

theorem measurable_slice (x : ℝ) : Measurable (slice x) :=
  Measurable.ite (measurableSet_le measurable_const continuous_cos.measurable)
    (measurable_integrand x) measurable_const

theorem abs_slice_le (x ψ : ℝ) : |slice x ψ| ≤ 1 := by
  unfold slice
  split_ifs
  · exact abs_integrand_le x ψ
  · simp

/-- `∫_0^b 3 cos φ sin² φ dφ = sin³ b`. -/
theorem integral_weight (b : ℝ) :
    ∫ φ in (0 : ℝ)..b, (((5 : ℕ) : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (5 - 3)) =
      Real.sin b ^ 3 := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) b, HasDerivAt (fun y => Real.sin y ^ 3)
      ((((5 : ℕ) : ℝ) - 2) * (Real.cos y * Real.sin y ^ (5 - 3))) y := by
    intro y _
    have h := (hasDerivAt_sin y).pow 3
    convert h using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_cos.mul (continuous_sin.pow _))).intervalIntegrable _ _)]
  simp

/-- The inner `φ`-integral of the polar formula: for `c ≥ 0`,
`∫_0^{π/2} 1[c ≤ m cos φ] 3 cos φ sin² φ dφ = (1 − (c/m)²)^{3/2}` if `c ≤ m`, else `0`. -/
theorem integral_phi {c m : ℝ} (hc : 0 ≤ c) :
    ∫ φ in (0 : ℝ)..(π / 2), (if c ≤ Real.cos φ * m then (1 : ℝ) else 0) *
        ((((5 : ℕ) : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (5 - 3))) =
      if c ≤ m then √(1 - (c / m) ^ 2) ^ 3 else 0 := by
  have hp := pi_pos
  set w : ℝ → ℝ := fun φ => (((5 : ℕ) : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (5 - 3)) with hw
  have hwc : Continuous w := continuous_const.mul (continuous_cos.mul (continuous_sin.pow _))
  split_ifs with hcm
  · have hm : 0 ≤ m := hc.trans hcm
    have hcm0 : 0 ≤ c / m := div_nonneg hc hm
    have hcm1 : c / m ≤ 1 := by
      rcases hm.lt_or_eq with hm' | hm'
      · rw [div_le_one hm']; exact hcm
      · rw [← hm', div_zero]; exact zero_le_one
    set b := Real.arccos (c / m) with hb
    have hb0 : 0 ≤ b := arccos_nonneg _
    have hbπ : b ≤ π / 2 := arccos_le_pi_div_two.2 hcm0
    have hiff : ∀ φ ∈ Icc (0 : ℝ) (π / 2), c ≤ Real.cos φ * m ↔ φ ≤ b := by
      intro φ hφ
      rcases hm.lt_or_eq with hm' | hm'
      · rw [← div_le_iff₀ hm']
        constructor
        · intro h
          have := arccos_le_arccos h
          rwa [arccos_cos hφ.1 (by linarith [hφ.2])] at this
        · intro h
          have := cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith) h
          rwa [hb, cos_arccos (by linarith) hcm1] at this
      · have hc0 : c = 0 := le_antisymm (hm' ▸ hcm) hc
        have hbv : b = π / 2 := by rw [hb, ← hm', hc0, div_zero, arccos_zero]
        rw [hbv, ← hm', hc0, mul_zero]
        exact ⟨fun _ => hφ.2, fun _ => le_refl 0⟩
    have hpt : ∀ φ ∈ uIcc (0 : ℝ) (π / 2),
        (if c ≤ Real.cos φ * m then (1 : ℝ) else 0) * w φ = if φ ≤ b then w φ else 0 := by
      intro φ hφ
      rw [uIcc_of_le (by linarith)] at hφ
      by_cases h : φ ≤ b
      · simp only [(hiff φ hφ).2 h, h, ↓reduceIte, one_mul]
      · have h' : ¬ c ≤ Real.cos φ * m := fun h' => h ((hiff φ hφ).1 h')
        simp only [h', h, ↓reduceIte, zero_mul]
    rw [intervalIntegral.integral_congr hpt]
    have hi1 : IntervalIntegrable (fun φ => if φ ≤ b then w φ else 0) volume 0 b := by
      refine (hwc.intervalIntegrable 0 b).congr fun φ hφ => ?_
      rw [uIoc_of_le hb0] at hφ
      simp only [hφ.2, ↓reduceIte]
    have hi2 : IntervalIntegrable (fun φ => if φ ≤ b then w φ else 0) volume b (π / 2) := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun φ hφ => ?_
      rw [uIoc_of_le hbπ] at hφ
      simp only [not_le.2 hφ.1, ↓reduceIte]
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft : ∫ φ in (0 : ℝ)..b, (if φ ≤ b then w φ else 0) = ∫ φ in (0 : ℝ)..b, w φ := by
      refine intervalIntegral.integral_congr fun φ hφ => ?_
      rw [uIcc_of_le hb0] at hφ
      simp only [hφ.2, ↓reduceIte]
    have hright : ∫ φ in b..(π / 2), (if φ ≤ b then w φ else 0) = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
        (Filter.Eventually.of_forall fun φ hφ => ?_)).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hbπ] at hφ
      simp only [not_le.2 hφ.1, ↓reduceIte]
    rw [hleft, hright, add_zero, hw, integral_weight, hb, sin_arccos]
  · push Not at hcm
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun φ hφ => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by linarith)] at hφ
    have hcos0 : 0 ≤ Real.cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
    have hcos1 : Real.cos φ ≤ 1 := cos_le_one φ
    simp only
    split_ifs with h
    · rcases hcos0.lt_or_eq with hpos | hzero
      · exfalso
        rcases le_total 0 m with hm | hm
        · nlinarith
        · nlinarith
      · rw [← hzero]; ring
    · ring

/-! ### The canonical pair and its symmetric frame -/

/-- The first standard basis vector of `E 5`. -/
def b0 : E 5 := EuclideanSpace.basisFun (Fin 5) ℝ ⟨0, by norm_num⟩
/-- The second standard basis vector of `E 5`. -/
def b1 : E 5 := EuclideanSpace.basisFun (Fin 5) ℝ ⟨1, by norm_num⟩

theorem lensPair_five (γ : ℝ) : lensPair 5 γ = (b0, Real.cos γ • b0 + Real.sin γ • b1) := by
  simp only [lensPair, show 2 ≤ 5 by norm_num, ↓reduceDIte, b0, b1, EuclideanSpace.basisFun_apply]

theorem b_inner : ⟪b0, b0⟫ = 1 ∧ ⟪b1, b1⟫ = 1 ∧ ⟪b0, b1⟫ = 0 ∧ ⟪b1, b0⟫ = 0 := by
  have h := orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [b0, b1, h] <;> simp

theorem b_norm : ‖b0‖ = 1 ∧ ‖b1‖ = 1 :=
  ⟨(EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 _,
    (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 _⟩

/-- The bisector `f₁` of the canonical pair. -/
def f1 (γ : ℝ) : E 5 := Real.cos (γ / 2) • b0 + Real.sin (γ / 2) • b1
/-- The unit vector `f₂ ⊥ f₁` in the plane of the canonical pair. -/
def f2 (γ : ℝ) : E 5 := Real.cos (γ / 2 + π / 2) • b0 + Real.sin (γ / 2 + π / 2) • b1

theorem f1_norm (γ : ℝ) : ‖f1 γ‖ = 1 :=
  norm_cos_smul_add_sin_smul b_norm.1 b_norm.2 b_inner.2.2.1 _

theorem f2_norm (γ : ℝ) : ‖f2 γ‖ = 1 :=
  norm_cos_smul_add_sin_smul b_norm.1 b_norm.2 b_inner.2.2.1 _

theorem f12_inner (γ : ℝ) : ⟪f1 γ, f2 γ⟫ = 0 := by
  obtain ⟨h00, h11, h01, h10⟩ := b_inner
  simp only [f1, f2, cos_add_pi_div_two, sin_add_pi_div_two, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h00, h11, h01, h10]
  ring

/-- `⟨v_θ, η⟩ = cos(θ + γ/2)` and `⟨v_θ, η′⟩ = cos(θ − γ/2)` on the circle of the frame. -/
theorem inner_circle (γ θ : ℝ) :
    ⟪Real.cos θ • f1 γ + Real.sin θ • f2 γ, b0⟫ = Real.cos (θ + γ / 2) ∧
      ⟪Real.cos θ • f1 γ + Real.sin θ • f2 γ, Real.cos γ • b0 + Real.sin γ • b1⟫ =
        Real.cos (θ - γ / 2) := by
  obtain ⟨h00, h11, h01, h10⟩ := b_inner
  have hc : Real.cos γ = Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2 := by
    have h := cos_two_mul (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at h
    nlinarith [sin_sq_add_cos_sq (γ / 2)]
  have hs : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    have h := sin_two_mul (γ / 2)
    rwa [show 2 * (γ / 2) = γ by ring] at h
  simp only [f1, f2, cos_add_pi_div_two, sin_add_pi_div_two]
  rw [cos_add, cos_sub, hc, hs]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h00,
    h11, h01, h10]
  constructor
  · ring
  · linear_combination (Real.cos θ * Real.cos (γ / 2) + Real.sin θ * Real.sin (γ / 2)) *
      sin_sq_add_cos_sq (γ / 2)

theorem mem_plane (γ : ℝ) : b0 ∈ plane2 (f1 γ) (f2 γ) ∧
    Real.cos γ • b0 + Real.sin γ • b1 ∈ plane2 (f1 γ) (f2 γ) := by
  have hsc := sin_sq_add_cos_sq (γ / 2)
  have hc : Real.cos γ = Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2 := by
    have h := cos_two_mul (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at h
    nlinarith
  have hs : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    have h := sin_two_mul (γ / 2)
    rwa [show 2 * (γ / 2) = γ by ring] at h
  constructor
  · refine (mem_plane2_iff _ _ _).2 ⟨Real.cos (γ / 2), -Real.sin (γ / 2), ?_⟩
    have h : Real.cos (γ / 2) • f1 γ + -Real.sin (γ / 2) • f2 γ =
        (Real.sin (γ / 2) ^ 2 + Real.cos (γ / 2) ^ 2) • b0 +
          (Real.cos (γ / 2) * Real.sin (γ / 2) - Real.sin (γ / 2) * Real.cos (γ / 2)) • b1 := by
      simp only [f1, f2, cos_add_pi_div_two, sin_add_pi_div_two]
      module
    rw [h, hsc, show Real.cos (γ / 2) * Real.sin (γ / 2) - Real.sin (γ / 2) * Real.cos (γ / 2) = 0
      by ring, one_smul, zero_smul, add_zero]
  · refine (mem_plane2_iff _ _ _).2 ⟨Real.cos (γ / 2), Real.sin (γ / 2), ?_⟩
    simp only [f1, f2, cos_add_pi_div_two, sin_add_pi_div_two, hc, hs]
    module

/-- `angle u e ≤ x ⟺ cos x ≤ ⟪u, e⟫` for unit `u, e` and `x ∈ [0, π]`. -/
theorem angle_le_iff_inner {u e : E 5} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ π) : angle u e ≤ x ↔ Real.cos x ≤ ⟪u, e⟫ := by
  have hc : ⟪u, e⟫ = Real.cos (angle u e) := by rw [cos_angle, hu, he, one_mul, div_one]
  constructor
  · intro h
    rw [hc]
    exact cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hx h
  · intro h
    have := arccos_le_arccos h
    rwa [arccos_cos hx0 hx, hc, arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at this

/-- `∫_{−π}^{π} g(|θ| + a) dθ = 2 ∫_a^{π + a} g` for bounded measurable `g`. -/
theorem integral_abs_add {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) (a : ℝ) :
    ∫ θ in (-π)..π, g (|θ| + a) = 2 * ∫ ψ in a..(π + a), g ψ := by
  have hp := pi_pos
  have hm : Measurable fun θ : ℝ => g (|θ| + a) :=
    hg.comp ((continuous_abs.add continuous_const).measurable)
  have hi := intervalIntegrable_of_abs_le_one hm (fun θ => hb _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π)]
  have h1 : ∫ θ in (-π)..0, g (|θ| + a) = ∫ θ in (0 : ℝ)..π, g (θ + a) := by
    rw [intervalIntegral.integral_congr (g := fun θ => (fun y => g (y + a)) (-θ)) fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      simp only [abs_of_nonpos hθ.2]]
    rw [intervalIntegral.integral_comp_neg (fun y => g (y + a)), neg_zero, neg_neg]
  have h2 : ∫ θ in (0 : ℝ)..π, g (|θ| + a) = ∫ θ in (0 : ℝ)..π, g (θ + a) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hp.le] at hθ
    simp only [abs_of_nonneg hθ.1]
  rw [h1, h2, intervalIntegral.integral_comp_add_right g a, zero_add]
  ring


end Lens5

open Lens5 in
/-- **`lem:app-lens` at d = 5**: `ℓ₅(x, γ)` equals the closed form printed in its proof, for
`0 < x ≤ π/2` and `0 ≤ γ < 2x`. -/
theorem lens_five_eq {x γ : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) (hγ0 : 0 ≤ γ) (hγ : γ < 2 * x) :
    lens 5 x γ = lensClosed5 x γ := by
  have hp := pi_pos
  have hc0 : 0 ≤ Real.cos x := cos_nonneg_of_mem_Icc ⟨by linarith, hx⟩
  obtain ⟨hη, hη'⟩ := mem_plane γ
  set η := b0 with hηdef
  set η' := Real.cos γ • b0 + Real.sin γ • b1 with hη'def
  have hηn : ‖η‖ = 1 := b_norm.1
  have hη'n : ‖η'‖ = 1 := norm_cos_smul_add_sin_smul b_norm.1 b_norm.2 b_inner.2.2.1 γ
  set L := plane2 (f1 γ) (f2 γ)
  -- the lens as the integral of a function of the projection to `L`
  set F : E 5 → ℝ := fun y => if Real.cos x ≤ ⟪y, η⟫ ∧ Real.cos x ≤ ⟪y, η'⟫ then 1 else 0 with hF
  have hFm : Measurable F := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have h1 : Continuous fun y : E 5 => ⟪y, η⟫ := continuous_id.inner continuous_const
    have h2 : Continuous fun y : E 5 => ⟪y, η'⟫ := continuous_id.inner continuous_const
    exact (measurableSet_le measurable_const h1.measurable).inter
      (measurableSet_le measurable_const h2.measurable)
  have hFb : ∀ y, |F y| ≤ 1 := fun y => by
    simp only [F]; split_ifs <;> simp
  have hS : MeasurableSet (cap η x ∩ cap η' x) :=
    (isClosed_cap η x).measurableSet.inter (isClosed_cap η' x).measurableSet
  have hpt : ∀ u : sphere (0 : E 5) 1,
      (cap η x ∩ cap η' x).indicator 1 u = F (L.starProjection (u : E 5)) := by
    intro u
    have hu : ‖(u : E 5)‖ = 1 := norm_eq_of_mem_sphere u
    have hmem : u ∈ cap η x ∩ cap η' x ↔
        Real.cos x ≤ ⟪(u : E 5), η⟫ ∧ Real.cos x ≤ ⟪(u : E 5), η'⟫ := by
      simp only [mem_inter_iff, cap, mem_ofPred_eq,
        angle_le_iff_inner hu hηn hx0.le (by linarith),
        angle_le_iff_inner hu hη'n hx0.le (by linarith)]
    simp only [F, inner_starProjection_left L hη, inner_starProjection_left L hη']
    by_cases h : u ∈ cap η x ∩ cap η' x
    · rw [indicator_of_mem h]; simp only [hmem.1 h, and_self, ↓reduceIte, Pi.one_apply]
    · have h' : ¬ (Real.cos x ≤ ⟪(u : E 5), η⟫ ∧ Real.cos x ≤ ⟪(u : E 5), η'⟫) :=
        fun h' => h (hmem.2 h')
      rw [indicator_of_notMem h]; simp only [h', ↓reduceIte]
  have hlens : lens 5 x γ = ∫ u, F (L.starProjection (u : E 5)) ∂(omega 5) := by
    rw [lens, lensPair_five, ← integral_indicator_one hS]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hlens, integral_starProjection_plane2 (by norm_num) (f1_norm γ) (f2_norm γ) (f12_inner γ)
    hFm hFb]
  -- the inner `φ`-integral at circle angle `θ`
  have hθ : ∀ θ ∈ uIcc (-π) π, (∫ φ in (0 : ℝ)..(π / 2),
      F (Real.cos φ • (Real.cos θ • f1 γ + Real.sin θ • f2 γ)) *
        ((((5 : ℕ) : ℝ) - 2) * (Real.cos φ * Real.sin φ ^ (5 - 3)))) = slice x (|θ| + γ / 2) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith)] at hθ
    have hsabs : Real.sin |θ| = |Real.sin θ| := by
      rcases le_total 0 θ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 hθ.2)]
      · rw [abs_of_nonpos h0, sin_neg, abs_of_nonpos]
        have := sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith) (by linarith [hθ.1])
        rw [sin_neg] at this
        linarith
    have hsγ : 0 ≤ Real.sin (γ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hmin : min (Real.cos (θ + γ / 2)) (Real.cos (θ - γ / 2)) = Real.cos (|θ| + γ / 2) := by
      rw [cos_add, cos_sub, cos_add, cos_abs, hsabs]
      rcases le_total 0 (Real.sin θ) with h | h
      · rw [abs_of_nonneg h, min_eq_left]
        nlinarith [mul_nonneg h hsγ]
      · rw [abs_of_nonpos h, min_eq_right]
        · ring
        · nlinarith [mul_nonneg (neg_nonneg.2 h) hsγ]
    unfold slice integrand
    rw [← integral_phi hc0]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by linarith)] at hφ
    have hcφ : 0 ≤ Real.cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩
    obtain ⟨h1, h2⟩ := inner_circle γ θ
    rw [← hηdef] at h1
    rw [← hη'def] at h2
    simp only [F, real_inner_smul_left, h1, h2]
    congr 1
    have : (Real.cos x ≤ Real.cos φ * Real.cos (θ + γ / 2) ∧
        Real.cos x ≤ Real.cos φ * Real.cos (θ - γ / 2)) ↔
        Real.cos x ≤ Real.cos φ * Real.cos (|θ| + γ / 2) := by
      rw [← hmin, mul_min_of_nonneg _ _ hcφ, le_min_iff]
    simp only [this]
  rw [intervalIntegral.integral_congr hθ,
    integral_abs_add (measurable_slice x) (abs_slice_le x) (γ / 2)]
  -- only `[γ/2, x]` contributes
  have hii := intervalIntegrable_of_abs_le_one (measurable_slice x) (abs_slice_le x)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii (γ / 2) x) (hii x (π + γ / 2))]
  have hleft : ∫ ψ in (γ / 2)..x, slice x ψ = ∫ ψ in (γ / 2)..x, integrand x ψ := by
    refine intervalIntegral.integral_congr fun ψ hψ => ?_
    rw [uIcc_of_le (by linarith)] at hψ
    simp only [slice, cos_le_cos_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith) hψ.2,
      ↓reduceIte]
  have hright : ∫ ψ in x..(π + γ / 2), slice x ψ = 0 := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun ψ hψ => ?_)).trans intervalIntegral.integral_zero
    rw [uIoc_of_le (by linarith)] at hψ
    have hlt : Real.cos ψ < Real.cos x := by
      rcases le_or_gt ψ π with h | h
      · exact cos_lt_cos_of_nonneg_of_le_pi hx0.le h hψ.1
      · have h1 : 0 < Real.cos (ψ - π) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hψ.2]⟩
        rw [cos_sub_pi] at h1
        linarith
    simp only [slice, not_le.2 hlt, ↓reduceIte]
  rw [hleft, hright, add_zero, integral_integrand hx0 hx (by linarith) (by linarith),
    anti_self hx0 hx]
  unfold anti
  rw [arcsin_eq_arctan_of_lt hx (by linarith) (by linarith)]
  simp only [lensClosed5]
  field_simp
  ring

end Sausage.Census
