import SausageLean.AllD.FWCertCore
import SausageLean.AllD.FWLarge

/-!
# Soundness of the `lem:fw-cert` table gate

`FwcG.fw_cert_of_check`: if a table's gate `tabCheck` and its `k` gate `kAll` hold, then
`1.1421 T_d ≤ B(d, k)` for every `k ∈ [3, d]` (`lem:fw-cert` at the table's `d`).

The route (`AllD/FWCertCore.lean` states it in full):

* `Z_d (w₂ − 1) φ_{d,k}` on `[0, π/4]` is `k sec²x tan^{d−2}x (1 − cos^d x) [1 − (k−1) C_{d−1}(β(x))]₊`
  (`Zint_mul_integrand_eq_low`), and on `[π/4, π/2)` `k csc²x (1 − sin^d x) [⋯]₊`
  (`Zint_mul_integrand_eq`, `lem:fw-large`'s);
* on `[arctan a, arctan b]` the first is at least its value-at-`arctan a` factors and its bracket
  at `arctan b` times `sec²`, and `∫ sec² = b − a` (`piece_s`); on `[arccot b, arccot a]` the
  second is at least its value-at-`arccot a` factors times `csc²`, and `∫ csc² = b − a`
  (`piece_t`, the one-interval estimate of `lem:fw-large`'s proof with the cap bound left free);
* a block walk adds its pieces over adjacent intervals (`walk_sound`), the blocks of a part chain
  (`allBlk_sound`), and the two parts together cover `[arctan s₁, arccot t₁] ⊆ [0, π/2]`, where the
  integrand is nonnegative.
-/

open Real MeasureTheory Set

noncomputable section

namespace Sausage.AllD.FWCert

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.DP Sausage.AllD.DPMid

variable {d k : ℕ}

/-- The integrand of `B(d, k) − 1`. -/
abbrev F (d k : ℕ) (x : ℝ) : ℝ := (wKernel d 2 x - 1) * wFW d k gamma0 x

/-! ### The integrand on `[0, π/4]`, and two primitives -/

/-- On `[0, π/4]`:
`Z_d (w₂(x) − 1) φ_{d,k}(x) = k sec²x tan^{d−2}x (1 − cos^d x) [1 − (k − 1) C_{d−1}(β(x))]₊`. -/
theorem Zint_mul_integrand_eq_low (hd : 3 ≤ d) (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 4) :
    Zint d * F d k x =
      k * (1 / Real.cos x ^ 2) * Real.tan x ^ (d - 2) * (1 - Real.cos x ^ d) *
        max 0 (1 - ((k : ℝ) - 1) *
          capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x))) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hZ := Zint_pos d
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [F, wKernel, wRad_two_eq_sec hx0 hx, wFW]
  have hcd : capDensity (m + 2) x = Real.sin x ^ m / Zint (m + 2) := rfl
  rw [hcd, show m + 2 - 2 = m by omega,
    show Real.tan x ^ m = Real.sin x ^ m / Real.cos x ^ m by rw [Real.tan_eq_sin_div_cos, div_pow]]
  have hc' : Real.cos x ≠ 0 := hc.ne'
  rw [one_div_pow]
  field_simp
  ring

/-- `∫_x^y sec² = tan y − tan x` for `−π/2 < x ≤ y < π/2`. -/
theorem integral_sec_sq {x y : ℝ} (hx : -(π / 2) < x) (hxy : x ≤ y) (hy : y < π / 2) :
    ∫ t in x..y, 1 / Real.cos t ^ 2 = Real.tan y - Real.tan x := by
  have hcos : ∀ t ∈ uIcc x y, Real.cos t ≠ 0 := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
  have hint : IntervalIntegrable (fun t => 1 / Real.cos t ^ 2) volume x y :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (Real.continuous_cos.continuousOn.pow 2) fun t ht => pow_ne_zero 2 (hcos t ht))
  have hderiv : ∀ t ∈ uIcc x y, HasDerivAt Real.tan (1 / Real.cos t ^ 2) t :=
    fun t ht => Real.hasDerivAt_tan (hcos t ht)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- `∫_x^y csc² = cot x − cot y` for `0 < x ≤ y < π`. -/
theorem integral_csc_sq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) :
    ∫ t in x..y, 1 / Real.sin t ^ 2 = Real.cos x / Real.sin x - Real.cos y / Real.sin y := by
  have hsin : ∀ t ∈ uIcc x y, 0 < Real.sin t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hint : IntervalIntegrable (fun t => 1 / Real.sin t ^ 2) volume x y :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (Real.continuous_sin.continuousOn.pow 2) fun t ht => pow_ne_zero 2 (hsin t ht).ne')
  have hderiv : ∀ t ∈ uIcc x y, HasDerivAt
      (fun t => -(Real.cos t / Real.sin t)) (1 / Real.sin t ^ 2) t := by
    intro t ht
    have hs := (hsin t ht).ne'
    have h := ((Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs).neg
    convert h using 1
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- `cot(arctan y) = 1/y` for `y > 0`. -/
theorem cot_arctan {y : ℝ} (hy : 0 < y) :
    Real.cos (Real.arctan y) / Real.sin (Real.arctan y) = 1 / y := by
  rw [Real.cos_arctan, Real.sin_arctan]
  have : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- `sin(arctan(1/a)) = 1/√(1 + a²)` for `a > 0`. -/
theorem sin_arctan_inv {a : ℝ} (ha : 0 < a) :
    Real.sin (Real.arctan (1 / a)) = 1 / Real.sqrt (1 + a ^ 2) := by
  rw [Real.sin_arctan]
  have h1 : 1 + (1 / a) ^ 2 = (1 + a ^ 2) / a ^ 2 := by field_simp; ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  field_simp

/-- The bracket `[1 − (k − 1) C_{d−1}(arccos(tan(γ₀/2)/tan x))]₊` only grows when its cap
argument `tan(γ₀/2)/tan x` grows. -/
theorem bracket_mono (hd : 3 ≤ d) (hk : 1 ≤ k) {y y' u : ℝ} (hy : y ≤ y')
    (hu : capMeasure (d - 1) (Real.arccos y) ≤ u) :
    max 0 (1 - ((k : ℝ) - 1) * u) ≤
      max 0 (1 - ((k : ℝ) - 1) * capMeasure (d - 1) (Real.arccos y')) := by
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hmono := capMeasure_mono (d := d - 1) (by omega)
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    (Real.arccos_le_arccos hy)
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left (hmono.trans hu) hk1) 1)

/-! ### One piece -/

/-- **A piece in `t = cot x`.** For `0 < a ≤ b ≤ 1`, `0 ≤ w ≤ (1 − (1 + a²)^{−d/2}) (b − a)` and
`u ≥ C_{d−1}(arccos(a/√7))`: `k w [1 − (k − 1) u]₊ ≤ Z_d ∫_{arccot b}^{arccot a} (w₂ − 1) φ_{d,k}`. -/
theorem piece_t (hd : 3 ≤ d) (hk : 1 ≤ k) {a b w u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hw0 : 0 ≤ w) (hw : w ≤ (1 - (1 / Real.sqrt (1 + a ^ 2)) ^ d) * (b - a))
    (hu : capMeasure (d - 1) (Real.arccos (a / Real.sqrt 7)) ≤ u) :
    k * w * max 0 (1 - ((k : ℝ) - 1) * u) ≤
      Zint d * ∫ x in Real.arctan (1 / b)..Real.arctan (1 / a), F d k x := by
  have hpi := Real.pi_pos
  have hb0 : 0 < b := ha.trans_le hab
  have hxab : Real.arctan (1 / b) ≤ Real.arctan (1 / a) :=
    Real.arctan_le_arctan_iff.2 (one_div_le_one_div_of_le ha hab)
  have hxb4 : π / 4 ≤ Real.arctan (1 / b) := by
    rw [← Real.arctan_one]
    exact Real.arctan_le_arctan_iff.2 (by rw [le_one_div one_pos hb0, one_div_one]; exact hb)
  have hxa2 : Real.arctan (1 / a) < π / 2 := Real.arctan_lt_pi_div_two _
  have hxb0 : 0 < Real.arctan (1 / b) := by linarith
  set M := max 0 (1 - ((k : ℝ) - 1) * u) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  set g := 1 - (1 / Real.sqrt (1 + a ^ 2)) ^ d with hg
  set c := (k : ℝ) * g * M with hc
  -- pointwise: `c csc² ≤ Z_d (w₂ − 1) φ_{d,k}` on `[arccot b, arccot a]`
  have hpt : ∀ x ∈ Icc (Real.arctan (1 / b)) (Real.arctan (1 / a)),
      c * (1 / Real.sin x ^ 2) ≤ Zint d * F d k x := by
    intro x hx
    have hx4 : π / 4 ≤ x := hxb4.trans hx.1
    have hx2 : x < π / 2 := lt_of_le_of_lt hx.2 hxa2
    rw [F, Zint_mul_integrand_eq hd k hx4 hx2]
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1 : g ≤ 1 - Real.sin x ^ d := by
      have hsle : Real.sin x ≤ Real.sin (Real.arctan (1 / a)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hxa2.le hx.2
      have := pow_le_pow_left₀ hs.le hsle d
      rw [sin_arctan_inv ha] at this
      rw [hg]; linarith
    have h3 : M ≤ max 0 (1 - ((k : ℝ) - 1) *
        capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x))) := by
      have htx : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) hx2
      have htxa : Real.tan x ≤ Real.tan (Real.arctan (1 / a)) :=
        Real.strictMonoOn_tan.monotoneOn ⟨by linarith, hx2⟩ ⟨by linarith, hxa2⟩ hx.2
      have htg : 0 ≤ Real.tan (gamma0 / 2) := by rw [tan_gamma0_half]; positivity
      have hdiv : Real.tan (gamma0 / 2) / Real.tan (Real.arctan (1 / a)) ≤
          Real.tan (gamma0 / 2) / Real.tan x := div_le_div_of_nonneg_left htg htx htxa
      have he : Real.tan (gamma0 / 2) / Real.tan (Real.arctan (1 / a)) = a / Real.sqrt 7 := by
        rw [Real.tan_arctan, tan_gamma0_half]; field_simp
      rw [he] at hdiv
      exact bracket_mono hd hk hdiv hu
    have hg0 : 0 ≤ g := by
      have : (1 / Real.sqrt (1 + a ^ 2)) ^ d ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
        exact Real.one_le_sqrt.2 (by nlinarith)
      rw [hg]; linarith
    calc c * (1 / Real.sin x ^ 2) = ((k : ℝ) * (1 / Real.sin x ^ 2)) * (g * M) := by
          rw [hc]; ring
      _ ≤ ((k : ℝ) * (1 / Real.sin x ^ 2)) * ((1 - Real.sin x ^ d) *
          max 0 (1 - ((k : ℝ) - 1) *
            capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 hM0 (by linarith)) (by positivity)
      _ = _ := by ring
  have hcsc : IntervalIntegrable (fun x => c * (1 / Real.sin x ^ 2)) volume
      (Real.arctan (1 / b)) (Real.arctan (1 / a)) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_const.div
      (Real.continuous_sin.continuousOn.pow 2) fun x hx => pow_ne_zero 2 ?_))
    rw [uIcc_of_le hxab] at hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hF : IntervalIntegrable (fun x => Zint d * F d k x) volume
      (Real.arctan (1 / b)) (Real.arctan (1 / a)) :=
    (intervalIntegrable_fwIntegrand hd hk hxb0.le hxab (by linarith)).const_mul _
  have hmono := intervalIntegral.integral_mono_on hxab hcsc hF hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_csc_sq hxb0 hxab (by linarith), cot_arctan (by positivity),
    cot_arctan (by positivity), one_div_one_div, one_div_one_div] at hmono
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) * w * M ≤ k * (g * (b - a)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hk0) hM0
    _ = c * (b - a) := by rw [hc]; ring
    _ ≤ _ := hmono

/-- **A piece in `s = tan x`.** For `0 < a ≤ b ≤ 1`, `0 ≤ w ≤ a^{d−2} (1 − (1 + a²)^{−d/2}) (b − a)`
and `u ≥ C_{d−1}(arccos(tan(γ₀/2)/b))`:
`k w [1 − (k − 1) u]₊ ≤ Z_d ∫_{arctan a}^{arctan b} (w₂ − 1) φ_{d,k}`. -/
theorem piece_s (hd : 3 ≤ d) (hk : 1 ≤ k) {a b w u : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hw0 : 0 ≤ w) (hw : w ≤ a ^ (d - 2) * (1 - (1 / Real.sqrt (1 + a ^ 2)) ^ d) * (b - a))
    (hu : capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / b)) ≤ u) :
    k * w * max 0 (1 - ((k : ℝ) - 1) * u) ≤
      Zint d * ∫ x in Real.arctan a..Real.arctan b, F d k x := by
  have hpi := Real.pi_pos
  have hb0 : 0 < b := ha.trans_le hab
  have hxab : Real.arctan a ≤ Real.arctan b := Real.arctan_le_arctan_iff.2 hab
  have hxb4 : Real.arctan b ≤ π / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_le_arctan_iff.2 hb
  have hxa0 : 0 < Real.arctan a := by
    have := Real.arctan_strictMono ha
    rwa [Real.arctan_zero] at this
  set M := max 0 (1 - ((k : ℝ) - 1) * u) with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  set g := a ^ (d - 2) * (1 - (1 / Real.sqrt (1 + a ^ 2)) ^ d) with hg
  set c := (k : ℝ) * g * M with hc
  have hpt : ∀ x ∈ Icc (Real.arctan a) (Real.arctan b),
      c * (1 / Real.cos x ^ 2) ≤ Zint d * F d k x := by
    intro x hx
    have hx0 : 0 < x := hxa0.trans_le hx.1
    have hx4 : x ≤ π / 4 := hx.2.trans hxb4
    rw [Zint_mul_integrand_eq_low hd k hx0.le hx4]
    have hc0 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have htx : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx0 (by linarith)
    -- `tan x ∈ [a, b]`
    have hta : a ≤ Real.tan x := by
      have := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan a], Real.arctan_lt_pi_div_two a⟩
        ⟨by linarith, by linarith⟩ hx.1
      rwa [Real.tan_arctan] at this
    have htb : Real.tan x ≤ b := by
      have := Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan b], Real.arctan_lt_pi_div_two b⟩ hx.2
      rwa [Real.tan_arctan] at this
    have h1 : a ^ (d - 2) ≤ Real.tan x ^ (d - 2) := pow_le_pow_left₀ ha.le hta _
    have h2 : 1 - (1 / Real.sqrt (1 + a ^ 2)) ^ d ≤ 1 - Real.cos x ^ d := by
      have hcle : Real.cos x ≤ Real.cos (Real.arctan a) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hxa0.le (by linarith) hx.1
      rw [Real.cos_arctan] at hcle
      have := pow_le_pow_left₀ hc0.le hcle d
      linarith
    have h3 : M ≤ max 0 (1 - ((k : ℝ) - 1) *
        capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x))) := by
      have htg : 0 ≤ Real.tan (gamma0 / 2) := by rw [tan_gamma0_half]; positivity
      exact bracket_mono hd hk (div_le_div_of_nonneg_left htg htx htb) hu
    have hg2 : 0 ≤ 1 - (1 / Real.sqrt (1 + a ^ 2)) ^ d := by
      have : (1 / Real.sqrt (1 + a ^ 2)) ^ d ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
        exact Real.one_le_sqrt.2 (by nlinarith)
      linarith
    calc c * (1 / Real.cos x ^ 2) = ((k : ℝ) * (1 / Real.cos x ^ 2)) *
          (a ^ (d - 2) * (1 - (1 / Real.sqrt (1 + a ^ 2)) ^ d) * M) := by rw [hc, hg]; ring
      _ ≤ ((k : ℝ) * (1 / Real.cos x ^ 2)) * (Real.tan x ^ (d - 2) * (1 - Real.cos x ^ d) *
          max 0 (1 - ((k : ℝ) - 1) *
            capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul h1 h2 hg2 (by positivity)) h3 hM0
            (mul_nonneg (by positivity) (by linarith))
      _ = _ := by ring
  have hsec : IntervalIntegrable (fun x => c * (1 / Real.cos x ^ 2)) volume
      (Real.arctan a) (Real.arctan b) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_const.div
      (Real.continuous_cos.continuousOn.pow 2) fun x hx => pow_ne_zero 2 ?_))
    rw [uIcc_of_le hxab] at hx
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
  have hF : IntervalIntegrable (fun x => Zint d * F d k x) volume
      (Real.arctan a) (Real.arctan b) :=
    (intervalIntegrable_fwIntegrand hd hk hxa0.le hxab (by linarith)).const_mul _
  have hmono := intervalIntegral.integral_mono_on hxab hsec hF hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sec_sq (by linarith) hxab (by linarith), Real.tan_arctan, Real.tan_arctan] at hmono
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) * w * M ≤ k * (g * (b - a)) * M := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left _ hk0) hM0
        rw [hg]; linarith
    _ = c * (b - a) := by rw [hc]; ring
    _ ≤ _ := hmono

/-! ### The integrand is integrable, and its integrals add -/

theorem F_intervalIntegrable (hd : 3 ≤ d) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π)
    (hb : 0 ≤ b) (hb' : b ≤ π) : IntervalIntegrable (F d k) volume a b := by
  rcases le_total a b with hab | hab
  · exact intervalIntegrable_fwIntegrand hd hk ha hab hb'
  · exact (intervalIntegrable_fwIntegrand hd hk hb hab ha').symm

theorem F_add (hd : 3 ≤ d) (hk : 1 ≤ k) {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π) (hb : 0 ≤ b)
    (hb' : b ≤ π) (hc : 0 ≤ c) (hc' : c ≤ π) :
    Zint d * (∫ x in a..b, F d k x) + Zint d * (∫ x in b..c, F d k x) =
      Zint d * ∫ x in a..c, F d k x := by
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (F_intervalIntegrable hd hk ha ha' hb hb') (F_intervalIntegrable hd hk hb hb' hc hc')]

/-! ### One integer term -/

/-- The term `w · max(0, 2^PM − (k − 1) u)` of `sumK`, at scale `2^{2PM}`, is
`(w/2^PM) · [1 − (k − 1)(u/2^PM)]₊`. -/
theorem term_eq (k : ℕ) (w u : Int) :
    (((w * max 0 (twoPow PM - ((k : Int) - 1) * u) : Int) : ℝ) / (2 ^ PM * 2 ^ PM)) =
      ((w : ℝ) / 2 ^ PM) * max 0 (1 - ((k : ℝ) - 1) * ((u : ℝ) / 2 ^ PM)) := by
  have h2p := twoPM_pos
  push_cast
  rw [twoPow_cast]
  have hmax : max (0 : ℝ) (2 ^ PM - ((k : ℝ) - 1) * u) =
      2 ^ PM * max 0 (1 - ((k : ℝ) - 1) * ((u : ℝ) / 2 ^ PM)) := by
    rw [mul_max_of_nonneg _ _ h2p.le, mul_zero]
    congr 1
    field_simp
  rw [hmax]
  field_simp

/-! ### The Boolean pieces, read as real inequalities -/

namespace FwcG

variable (W : FwcG)

/-- A point at scale `2^64`. -/
abbrev pt (a : Int) : ℝ := (a : ℝ) / 2 ^ 64

theorem mem_pt (a : Int) : Mem 64 (⟨a, a⟩ : DI) (pt a) := ⟨le_rfl, le_rfl⟩

theorem firstPos_iff {Ps : List (List Int)} (h : firstPos Ps = true) :
    ∃ b bs Ps', Ps = (b :: bs) :: Ps' ∧ 0 < b := by
  match Ps, h with
  | (b :: bs) :: Ps', h => exact ⟨b, bs, Ps', rfl, by simpa [firstPos] using h⟩

theorem head_facts (hh : W.head = true) :
    4 ≤ W.d ∧ Mem 64 W.IZl (1 / Jsin (W.d - 1 - 2) 0 π) ∧ Mem 64 W.TGI (Real.tan (gamma0 / 2)) ∧
      0 ≤ W.TGI.lo ∧ (W.zlo : ℝ) / 2 ^ 64 ≤ Zint W.d ∧ chain W.P1 = true ∧ chain W.P2 = true ∧
      firstPos W.P1 = true ∧ firstPos W.P2 = true := by
  unfold head at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨h4, hl⟩, htg⟩, hz⟩, hc1⟩, hc2⟩, hf1⟩, hf2⟩ := hh
  refine ⟨h4, mem_of_invCheck (mem_zEncl (W.d - 1)) hl, ?_, ?_, ?_, hc1, hc2, hf1, hf2⟩
  · rw [tan_half_gamma0]
    have h17 := mem_ofRat 64 1 (den := 7) (by norm_num)
    have := mem_of_sqrtCheck h17 htg
    push_cast at this
    exact this
  · unfold sqrtCheck at htg
    simp only [Bool.and_eq_true, ile_iff] at htg
    exact htg.1.1.1
  · rw [ile_iff] at hz
    have := (mem_zEncl W.d).lo_le
    rw [← integral_sin_pow_eq_Jsin] at this
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hz) (by positivity)).trans this

/-- `1/(1 + a²)` is enclosed (for `a ≥ 0`), and the enclosure's denominator is positive. -/
theorem mem_invOnePlusSq {a : Int} (ha : 0 ≤ a) : Mem 64 (invOnePlusSq a) (1 / (1 + pt a ^ 2)) := by
  have hX : Mem 64 (add (ofInt 64 1) (mulPos 64 ⟨a, a⟩ ⟨a, a⟩)) (1 + pt a ^ 2) := by
    have := mem_add (mem_ofInt 64 1) (mem_mulPos (mem_pt a) (mem_pt a) ha ha)
    rw [sq]; simpa using this
  have hpos : 0 < (add (ofInt 64 1) (mulPos 64 ⟨a, a⟩ ⟨a, a⟩)).lo := by
    simp only [add, ofInt, mulPos, fdiv, one_mul]
    have := twoPow_pos 64
    have : 0 ≤ a * a / twoPow 64 := Int.ediv_nonneg (mul_nonneg ha ha) this.le
    omega
  have := mem_divPos hpos (mem_ofInt 64 1) hX
  unfold invOnePlusSq
  simpa using this

/-- The weight factor `(1 + a²)^{−d/2}`'s complement, from the shipped `√(1/(1 + a²))`. -/
theorem weight_mem {a rl rh : Int} (ha : 0 ≤ a) (hs : sqrtCheck 64 (invOnePlusSq a) ⟨rl, rh⟩ = true)
    (n : ℕ) :
    Mem 64 (clamp0 (sub (ofInt 64 1) (powSqP 64 ⟨rl, rh⟩ 8 n)))
        (1 - (1 / Real.sqrt (1 + pt a ^ 2)) ^ n) ∧
      0 ≤ (clamp0 (sub (ofInt 64 1) (powSqP 64 ⟨rl, rh⟩ 8 n))).lo := by
  have hR := mem_of_sqrtCheck (mem_invOnePlusSq ha) hs
  rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 1 + pt a ^ 2), Real.sqrt_one] at hR
  have hrl : 0 ≤ (⟨rl, rh⟩ : DI).lo := by
    unfold sqrtCheck at hs
    simp only [Bool.and_eq_true, ile_iff] at hs
    exact hs.1.1.1
  obtain ⟨hP, -⟩ := mem_powSqP hR hrl 8 n
  have hle : (1 / Real.sqrt (1 + pt a ^ 2)) ^ n ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
    exact Real.one_le_sqrt.2 (by nlinarith)
  have := mem_sub (mem_ofInt 64 1) hP
  push_cast at this
  exact ⟨mem_clamp0 this (by linarith), clamp0_lo_nonneg _⟩

/-- **The cap enclosure**: under `capSide`, `capEnc z` encloses `C_{d−1}(arccos ζ)` for `ζ ∈ z`. -/
theorem mem_capEnc (hd : 4 ≤ W.d) (hIZl : Mem 64 W.IZl (1 / Jsin (W.d - 1 - 2) 0 π)) {z : DI}
    {ζ : ℝ} (hz : Mem 64 z ζ) {th sl sh : Int} (hs : W.capSide z th sl sh = true) :
    Mem 64 (W.capEnc z th sl sh) (capMeasure (W.d - 1) (Real.arccos ζ)) := by
  unfold capSide at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ile_iff] at hs
  obtain ⟨⟨hz0, hz1⟩, hodd⟩ := hs
  have hz0' : 0 ≤ ζ := (div_nonneg (by exact_mod_cast hz0) (by positivity)).trans hz.lo_le
  have hz1' : ζ ≤ 1 := by
    have h' : (z.hi : ℝ) / 2 ^ 64 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : ((z.hi : Int) : ℝ) ≤ ((twoPow 64 : Int) : ℝ) := by exact_mod_cast hz1
      rwa [twoPow_cast] at this
    exact hz.le_hi.trans h'
  set θ := Real.arccos ζ with hθ
  have hcosθ : Real.cos θ = ζ := Real.cos_arccos (by linarith) hz1'
  have hsinθ : Real.sin θ = Real.sqrt (1 - ζ ^ 2) := Real.sin_arccos ζ
  have hsin0 : 0 ≤ Real.sin θ := by rw [hsinθ]; exact Real.sqrt_nonneg _
  have hsin2 : Real.sin θ ^ 2 = 1 - ζ ^ 2 := by
    rw [hsinθ, Real.sq_sqrt]; nlinarith
  have hS2 : Mem 64 (sinSqOf z) (Real.sin θ ^ 2) := by
    rw [hsin2]
    have := mem_sub (mem_ofInt 64 1) (mem_mulPos hz hz hz0 hz0)
    push_cast at this
    exact mem_clamp0 (by rw [sq]; exact this) (by nlinarith)
  have hC : Mem 64 z (Real.cos θ) := by rw [hcosθ]; exact hz
  have hJ : Mem 64 (if (W.d - 3) % 2 = 1 then (jsOddP 64 (sinSqOf z) z ((W.d - 3) / 2)).1
      else (jsEvenP 64 ⟨0, th⟩ ⟨sl, sh⟩ (sinSqOf z) z ((W.d - 3) / 2)).1)
      (Jsin (W.d - 3) 0 θ) := by
    split_ifs with hpar
    · have := (mem_jsOddP hS2 hC hz0 ((W.d - 3) / 2)).1
      rwa [show 2 * ((W.d - 3) / 2) + 1 = W.d - 3 by omega] at this
    · rcases hodd with hodd | ⟨⟨⟨hth0, hthπ⟩, hcos⟩, hsq⟩
      · exact absurd hodd hpar
      have hth := Fast.mem_sinCosPt 64 th
      set t' : ℝ := (th : ℝ) / 2 ^ 64 with ht'
      have ht'0 : 0 ≤ t' := div_nonneg (by exact_mod_cast hth0) (by positivity)
      have ht'π : t' ≤ π :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hthπ) (by positivity)).trans
          (mem_piI 64).lo_le
      have hcz : Real.cos t' ≤ ζ :=
        hth.2.le_hi.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcos)
          (by positivity)).trans hz.lo_le)
      have hθt : θ ≤ t' := by
        rw [hθ, ← Real.arccos_cos ht'0 ht'π]
        exact Real.arccos_le_arccos hcz
      have hT : Mem 64 (⟨0, th⟩ : DI) θ :=
        ⟨by simpa using Real.arccos_nonneg ζ, hθt⟩
      have hS : Mem 64 (⟨sl, sh⟩ : DI) (Real.sin θ) := by
        rw [hsinθ]
        exact mem_of_sqrtCheck (by rw [hsin2] at hS2; exact hS2) hsq
      have := (mem_jsEvenP hT hS hsin0 hS2 hC hz0 ((W.d - 3) / 2)).1
      rwa [show 2 * ((W.d - 3) / 2) = W.d - 3 by omega] at this
  have hBenc := mem_mul hJ hIZl
  rw [show W.d - 1 - 2 = W.d - 3 by omega, ← show capMeasure (W.d - 1) θ =
    Jsin (W.d - 3) 0 θ * (1 / Jsin (W.d - 3) 0 π) by
      rw [capMeasure_eq_mul, show W.d - 1 - 2 = W.d - 3 by omega]] at hBenc
  exact hBenc

/-- From `Mem 64` at the cap's enclosure to the shipped `u` at `2^PM`. -/
theorem cap_le_u {I : DI} {c : ℝ} (hI : Mem 64 I c) {u : Int} (hu : (halve I 16).hi ≤ u) :
    c ≤ (u : ℝ) / 2 ^ PM :=
  (mem_halve_scale (p := PM) (k := 16) hI).le_hi.trans (div_le_div_intM hu)

/-- From the weight's enclosure to the shipped `w` at `2^PM`. -/
theorem w_le_weight {I : DI} {c : ℝ} (hI : Mem 64 I c) {w : Int} (hw : w ≤ (halve I 16).lo) :
    (w : ℝ) / 2 ^ PM ≤ c :=
  (div_le_div_intM hw).trans (mem_halve_scale (p := PM) (k := 16) hI).lo_le

theorem mem_gap {a a' : Int} (h : a < a') :
    Mem 64 (⟨a' - a, a' - a⟩ : DI) (pt a' - pt a) ∧ 0 ≤ (⟨a' - a, a' - a⟩ : DI).lo := by
  refine ⟨⟨?_, ?_⟩, by simp only; omega⟩ <;> · push_cast; rw [sub_div]

theorem pt_le_one {a : Int} (h : a ≤ twoPow 64) : pt a ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : ((a : Int) : ℝ) ≤ ((twoPow 64 : Int) : ℝ) := by exact_mod_cast h
  rwa [twoPow_cast] at this

theorem pt_pos {a : Int} (h : 0 < a) : 0 < pt a := div_pos (by exact_mod_cast h) (by positivity)

theorem pt_le {a b : Int} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- **A piece of the `t = cot x` part, as reals.** -/
theorem p2Ok_sound (hh : W.head = true) {a a' w u rl rh th sl sh : Int}
    (hp : W.p2Ok a a' w u rl rh th sl sh = true) :
    0 < a ∧ a < a' ∧ a' ≤ twoPow 64 ∧ 0 ≤ (w : ℝ) / 2 ^ PM ∧
      (w : ℝ) / 2 ^ PM ≤ (1 - (1 / Real.sqrt (1 + pt a ^ 2)) ^ W.d) * (pt a' - pt a) ∧
      capMeasure (W.d - 1) (Real.arccos (pt a / Real.sqrt 7)) ≤ (u : ℝ) / 2 ^ PM := by
  obtain ⟨hd4, hIZl, hTG, hTG0, -⟩ := head_facts W hh
  unfold p2Ok at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, ile_iff] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨ha0, haa⟩, ha1⟩, hsq⟩, hw0⟩, hw⟩, hside⟩, hu⟩ := hp
  obtain ⟨hG1, hG1lo⟩ := weight_mem ha0.le hsq W.d
  obtain ⟨hgap, hgap0⟩ := mem_gap haa
  have hG := mem_mulPos hG1 hgap hG1lo hgap0
  have hz := mem_mulPos hTG (mem_pt a) hTG0 ha0.le
  rw [tan_gamma0_half, show 1 / Real.sqrt 7 * pt a = pt a / Real.sqrt 7 by ring] at hz
  refine ⟨ha0, haa, ha1, div_nonneg (by exact_mod_cast hw0) twoPM_pos.le, w_le_weight hG hw,
    cap_le_u (W.mem_capEnc hd4 hIZl hz hside) hu⟩

/-- **A piece of the `s = tan x` part, as reals.** -/
theorem p1Ok_sound (hh : W.head = true) {b b' w u rl rh th sl sh : Int}
    (hp : W.p1Ok b b' w u rl rh th sl sh = true) :
    0 < b ∧ b < b' ∧ b' ≤ twoPow 64 ∧ 0 ≤ (w : ℝ) / 2 ^ PM ∧
      (w : ℝ) / 2 ^ PM ≤ pt b ^ (W.d - 2) * (1 - (1 / Real.sqrt (1 + pt b ^ 2)) ^ W.d) *
        (pt b' - pt b) ∧
      capMeasure (W.d - 1) (Real.arccos (Real.tan (gamma0 / 2) / pt b')) ≤ (u : ℝ) / 2 ^ PM := by
  obtain ⟨hd4, hIZl, hTG, hTG0, -⟩ := head_facts W hh
  unfold p1Ok at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ile_iff] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨hb0, hbb⟩, hb1⟩, hsq⟩, hw0⟩, hw⟩, hu0⟩, hcap⟩ := hp
  obtain ⟨hG1, hG1lo⟩ := weight_mem hb0.le hsq W.d
  obtain ⟨hgap, hgap0⟩ := mem_gap hbb
  obtain ⟨hB, hBlo⟩ := mem_powSqP (mem_pt b) hb0.le 8 (W.d - 2)
  have hG := mem_mulPos (mem_mulPos hB hG1 hBlo hG1lo) hgap (mulPos_lo_nonneg 64 hBlo hG1lo) hgap0
  have hb'0 : 0 < b' := hb0.trans hbb
  have hz := mem_divPos (I := W.TGI) (J := ⟨b', b'⟩) hb'0 hTG (mem_pt b')
  refine ⟨hb0, hbb, hb1, div_nonneg (by exact_mod_cast hw0) twoPM_pos.le, w_le_weight hG hw, ?_⟩
  rcases hcap with hz1 | ⟨hside, hu⟩
  · -- `z ≥ 1`: the cap is `C_{d−1}(0) = 0`
    have h1 : 1 ≤ Real.tan (gamma0 / 2) / pt b' := by
      refine le_trans ?_ hz.lo_le
      rw [le_div_iff₀ (by positivity), one_mul]
      have : ((twoPow 64 : Int) : ℝ) ≤ ((divPos 64 W.TGI ⟨b', b'⟩).lo : ℝ) := by exact_mod_cast hz1
      rwa [twoPow_cast] at this
    rw [Real.arccos_eq_zero.2 h1, capMeasure_zero]
    exact div_nonneg (by exact_mod_cast hu0) twoPM_pos.le
  · exact cap_le_u (W.mem_capEnc hd4 hIZl hz hside) hu

end FwcG


/-! ### Walks, blocks, and the theorem -/

/-- `sumK` of two concatenations. -/
theorem sumK_append {k : ℕ} {w u w' u' : List Int} {s s' : Int} (h : FwcG.sumK k w u = some s)
    (h' : FwcG.sumK k w' u' = some s') : FwcG.sumK k (w ++ w') (u ++ u') = some (s + s') := by
  induction w generalizing u s with
  | nil =>
    cases u with
    | nil => simp only [FwcG.sumK, Option.some.injEq] at h; subst h; simpa using h'
    | cons _ _ => simp [FwcG.sumK] at h
  | cons x w ih =>
    cases u with
    | nil => simp [FwcG.sumK] at h
    | cons y u =>
      simp only [FwcG.sumK, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      simp only [List.cons_append, FwcG.sumK, ih ht, Option.map_some, Option.some.injEq]
      ring

/-- `sumB` is `sumK` of the flattened lists. -/
theorem sumB_flatten {k : ℕ} {ws us : List (List Int)} {s : Int} (h : FwcG.sumB k ws us = some s) :
    FwcG.sumK k ws.flatten us.flatten = some s := by
  induction ws generalizing us s with
  | nil =>
    cases us with
    | nil => simp only [FwcG.sumB, Option.some.injEq] at h; subst h; rfl
    | cons _ _ => simp [FwcG.sumB] at h
  | cons w ws ih =>
    cases us with
    | nil => simp [FwcG.sumB] at h
    | cons u us =>
      simp only [FwcG.sumB] at h
      rcases h1 : FwcG.sumK k w u with _ | a
      · rw [h1] at h; simp at h
      rcases h2 : FwcG.sumB k ws us with _ | b
      · rw [h1, h2] at h; simp at h
      rw [h1, h2] at h
      simp only [Option.some.injEq] at h
      subst h
      simpa using sumK_append h1 (ih h2)

/-- **A walk is sound**: given a piece bound `I b b'` that is additive over positive points, the
walk's `sumK` is at most `I` from its first point to its last; the last point is positive and
not below the first. -/
theorem walk_sound {ok : Int → Int → Int → Int → Int → Int → Int → Int → Int → Bool} {k : ℕ}
    (I : Int → Int → ℝ) (hadd : ∀ b b' b'', 0 < b → 0 < b' → 0 < b'' → I b b' + I b' b'' = I b b'')
    (hzero : ∀ b, I b b = 0)
    (hpiece : ∀ b b' w u rl rh th sl sh, ok b b' w u rl rh th sl sh = true →
      0 < b ∧ b < b' ∧
        (k : ℝ) * (((w * max 0 (twoPow PM - ((k : Int) - 1) * u) : Int) : ℝ) / (2 ^ PM * 2 ^ PM)) ≤
          I b b') :
    ∀ (bs : List Int) (b : Int) (ws us rls rhs ths sls shs : List Int),
      FwcG.walk ok (b :: bs) ws us rls rhs ths sls shs = true → 0 < b →
      ∃ s, FwcG.sumK k ws us = some s ∧ 0 < (b :: bs).getLast (List.cons_ne_nil _ _) ∧
        b ≤ (b :: bs).getLast (List.cons_ne_nil _ _) ∧
        (k : ℝ) * ((s : ℝ) / (2 ^ PM * 2 ^ PM)) ≤ I b ((b :: bs).getLast (List.cons_ne_nil _ _)) := by
  intro bs
  induction bs with
  | nil =>
    intro b ws us rls rhs ths sls shs hw hb
    cases ws <;> cases us <;> cases rls <;> cases rhs <;> cases ths <;> cases sls <;> cases shs <;>
      simp only [FwcG.walk, Bool.false_eq_true] at hw
    refine ⟨0, rfl, hb, le_rfl, ?_⟩
    simp [hzero]
  | cons b' bs ih =>
    intro b ws us rls rhs ths sls shs hw hb
    cases ws <;> cases us <;> cases rls <;> cases rhs <;> cases ths <;> cases sls <;> cases shs <;>
      simp only [FwcG.walk, Bool.false_eq_true] at hw
    rename_i w ws u us rl rls rh rhs th ths sl sls sh shs
    rw [Bool.and_eq_true] at hw
    obtain ⟨hp, hw⟩ := hw
    obtain ⟨-, hbb, hterm⟩ := hpiece _ _ _ _ _ _ _ _ _ hp
    obtain ⟨s, hs, hlast0, hlast, hI⟩ := ih b' ws us rls rhs ths sls shs hw (hb.trans hbb)
    refine ⟨w * max 0 (twoPow PM - ((k : Int) - 1) * u) + s, by simp [FwcG.sumK, hs], ?_, ?_, ?_⟩
    · simpa using hlast0
    · simp only [List.getLast_cons_cons] at hlast ⊢; omega
    · simp only [List.getLast_cons_cons] at hI ⊢
      rw [← hadd b b' _ hb (hb.trans hbb) hlast0]
      push_cast
      rw [add_div, mul_add]
      push_cast at hterm
      linarith

/-- **The blocks of a part are sound**: chained blocks, each a sound walk, add up from the first
point to `1`. -/
theorem allBlk_sound {ok : Int → Int → Int → Int → Int → Int → Int → Int → Int → Bool} {k : ℕ}
    (I : Int → Int → ℝ) (hadd : ∀ b b' b'', 0 < b → 0 < b' → 0 < b'' → I b b' + I b' b'' = I b b'')
    (hzero : ∀ b, I b b = 0)
    (hpiece : ∀ b b' w u rl rh th sl sh, ok b b' w u rl rh th sl sh = true →
      0 < b ∧ b < b' ∧
        (k : ℝ) * (((w * max 0 (twoPow PM - ((k : Int) - 1) * u) : Int) : ℝ) / (2 ^ PM * 2 ^ PM)) ≤
          I b b') :
    ∀ (Ps ws us rls rhs ths sls shs : List (List Int)) (b₀ : Int) (bs : List Int),
      FwcG.allBlk (FwcG.walk ok) ((b₀ :: bs) :: Ps) ws us rls rhs ths sls shs = true →
      FwcG.chain ((b₀ :: bs) :: Ps) = true → 0 < b₀ →
      ∃ s, FwcG.sumK k ws.flatten us.flatten = some s ∧ b₀ ≤ twoPow 64 ∧
        (k : ℝ) * ((s : ℝ) / (2 ^ PM * 2 ^ PM)) ≤ I b₀ (twoPow 64) := by
  intro Ps
  induction Ps with
  | nil =>
    intro ws us rls rhs ths sls shs b₀ bs ha hc hb
    cases ws <;> cases us <;> cases rls <;> cases rhs <;> cases ths <;> cases sls <;> cases shs <;>
      simp only [FwcG.allBlk, Bool.false_eq_true] at ha
    rename_i w ws u us rl rls rh rhs th ths sl sls sh shs
    simp only [FwcG.allBlk, Bool.and_eq_true] at ha
    obtain ⟨hw, hrest⟩ := ha
    cases ws <;> cases us <;> cases rls <;> cases rhs <;> cases ths <;> cases sls <;> cases shs <;>
      simp only [FwcG.allBlk, Bool.false_eq_true] at hrest
    simp only [FwcG.chain, decide_eq_true_eq, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _),
      Option.some.injEq] at hc
    obtain ⟨s, hs, -, hle, hI⟩ := walk_sound I hadd hzero hpiece bs b₀ w u rl rh th sl sh hw hb
    rw [hc] at hle hI
    exact ⟨s, by simpa using hs, hle, hI⟩
  | cons Q Ps ih =>
    intro ws us rls rhs ths sls shs b₀ bs ha hc hb
    cases ws <;> cases us <;> cases rls <;> cases rhs <;> cases ths <;> cases sls <;> cases shs <;>
      simp only [FwcG.allBlk, Bool.false_eq_true] at ha
    rename_i w ws u us rl rls rh rhs th ths sl sls sh shs
    simp only [FwcG.allBlk, Bool.and_eq_true] at ha
    obtain ⟨hw, hrest⟩ := ha
    cases Q with
    | nil => simp [FwcG.chain] at hc
    | cons q₀ qs =>
      simp only [FwcG.chain, Bool.and_eq_true, decide_eq_true_eq,
        List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _), List.head?_cons,
        Option.some.injEq] at hc
      obtain ⟨hq, hc⟩ := hc
      obtain ⟨s, hs, hlast0, hle, hI⟩ := walk_sound I hadd hzero hpiece bs b₀ w u rl rh th sl sh hw hb
      rw [hq] at hlast0 hle hI
      obtain ⟨s', hs', hle', hI'⟩ := ih ws us rls rhs ths sls shs q₀ qs hrest hc hlast0
      refine ⟨s + s', ?_, hle.trans hle', ?_⟩
      · simpa using sumK_append hs hs'
      · rw [← hadd b₀ q₀ _ hb hlast0 (twoPow_pos 64)]
        push_cast
        rw [add_div, mul_add]
        linarith

namespace FwcG

variable (W : FwcG)

/-- **`lem:fw-cert` from a table** at its `d`, for every `k ∈ [3, d]`. -/
theorem fw_cert_of_check (hT : W.tabCheck = true)
    (hK : ∀ k, 3 ≤ k → k ≤ W.d → W.kOk k = true) {d : ℕ} (hdW : W.d = d)
    {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ d) : 1.1421 * T d ≤ Bfw d k := by
  subst hdW
  have hpi := Real.pi_pos
  unfold tabCheck at hT
  simp only [Bool.and_eq_true] at hT
  obtain ⟨⟨hh, h1⟩, h2⟩ := hT
  obtain ⟨hd4, -, -, -, hzlo, hc1, hc2, -, -⟩ := head_facts W hh
  have hd3 : 3 ≤ W.d := by omega
  have hk1 : 1 ≤ k := by omega
  -- part 1: `s = tan x`, `I b b' = Z_d ∫_{arctan s}^{arctan s'}`
  set I1 : Int → Int → ℝ := fun b b' =>
    Zint W.d * ∫ x in Real.arctan (pt b)..Real.arctan (pt b'), F W.d k x with hI1
  have hat : ∀ b : Int, 0 < b → 0 ≤ Real.arctan (pt b) ∧ Real.arctan (pt b) ≤ π := fun b hb =>
    ⟨(Real.arctan_nonneg.2 (pt_pos hb).le), (Real.arctan_lt_pi_div_two _).le.trans (by linarith)⟩
  have hat' : ∀ b : Int, 0 < b → 0 ≤ Real.arctan (1 / pt b) ∧ Real.arctan (1 / pt b) ≤ π :=
    fun b hb => ⟨(Real.arctan_nonneg.2 (one_div_nonneg.2 (pt_pos hb).le)),
      (Real.arctan_lt_pi_div_two _).le.trans (by linarith)⟩
  have hadd1 : ∀ b b' b'', 0 < b → 0 < b' → 0 < b'' → I1 b b' + I1 b' b'' = I1 b b'' :=
    fun b b' b'' hb hb' hb'' => F_add hd3 hk1 (hat b hb).1 (hat b hb).2 (hat b' hb').1
      (hat b' hb').2 (hat b'' hb'').1 (hat b'' hb'').2
  have hpiece1 : ∀ b b' w u rl rh th sl sh, W.p1Ok b b' w u rl rh th sl sh = true →
      0 < b ∧ b < b' ∧
        (k : ℝ) * (((w * max 0 (twoPow PM - ((k : Int) - 1) * u) : Int) : ℝ) / (2 ^ PM * 2 ^ PM)) ≤
          I1 b b' := by
    intro b b' w u rl rh th sl sh hp
    obtain ⟨hb0, hbb, hb1, hw0, hw, hu⟩ := p1Ok_sound W hh hp
    refine ⟨hb0, hbb, ?_⟩
    rw [term_eq, ← mul_assoc]
    exact piece_s hd3 hk1 (pt_pos hb0) (pt_le hbb.le) (pt_le_one hb1) hw0 hw hu
  -- part 2: `t = cot x`, `I a a' = Z_d ∫_{arccot t'}^{arccot t}`
  set I2 : Int → Int → ℝ := fun a a' =>
    Zint W.d * ∫ x in Real.arctan (1 / pt a')..Real.arctan (1 / pt a), F W.d k x with hI2
  have hadd2 : ∀ a a' a'', 0 < a → 0 < a' → 0 < a'' → I2 a a' + I2 a' a'' = I2 a a'' := by
    intro a a' a'' ha ha' ha''
    simp only [hI2]
    rw [add_comm]
    exact F_add hd3 hk1 (hat' a'' ha'').1 (hat' a'' ha'').2 (hat' a' ha').1 (hat' a' ha').2
      (hat' a ha).1 (hat' a ha).2
  have hpiece2 : ∀ a a' w u rl rh th sl sh, W.p2Ok a a' w u rl rh th sl sh = true →
      0 < a ∧ a < a' ∧
        (k : ℝ) * (((w * max 0 (twoPow PM - ((k : Int) - 1) * u) : Int) : ℝ) / (2 ^ PM * 2 ^ PM)) ≤
          I2 a a' := by
    intro a a' w u rl rh th sl sh hp
    obtain ⟨ha0, haa, ha1, hw0, hw, hu⟩ := p2Ok_sound W hh hp
    refine ⟨ha0, haa, ?_⟩
    rw [term_eq, ← mul_assoc]
    exact piece_t hd3 hk1 (pt_pos ha0) (pt_le haa.le) (pt_le_one ha1) hw0 hw hu
  -- the two parts' sums
  obtain ⟨-, -, -, -, -, -, -, hf1, hf2⟩ := head_facts W hh
  obtain ⟨b₀, bs1, Ps1, hP1, hb₀⟩ := firstPos_iff hf1
  obtain ⟨a₀, as2, Ps2, hP2, ha₀⟩ := firstPos_iff hf2
  unfold blk1 at h1
  unfold blk2 at h2
  rw [hP1] at h1 hc1
  rw [hP2] at h2 hc2
  obtain ⟨s1, hs1, hb1, hS1⟩ := allBlk_sound I1 hadd1 (fun b => by simp [hI1]) hpiece1 Ps1 _ _ _ _
    _ _ _ b₀ bs1 h1 hc1 hb₀
  obtain ⟨s2, hs2, ha1, hS2⟩ := allBlk_sound I2 hadd2 (fun b => by simp [hI2]) hpiece2 Ps2 _ _ _ _
    _ _ _ a₀ as2 h2 hc2 ha₀
  have hpt1 : pt (twoPow 64) = 1 := by rw [pt, twoPow_cast]; field_simp
  simp only [hI1, hI2, hpt1, div_one, Real.arctan_one] at hS1 hS2
  -- the `k` gate
  have hkk := hK k hk hk'
  unfold kOk at hkk
  rcases hb1' : sumB k W.W1 W.U1 with _ | t1
  · rw [hb1'] at hkk; simp at hkk
  rcases hb2' : sumB k W.W2 W.U2 with _ | t2
  · rw [hb1', hb2'] at hkk; simp at hkk
  rw [hb1', hb2'] at hkk
  have e1 := (sumB_flatten hb1').symm.trans hs1
  have e2 := (sumB_flatten hb2').symm.trans hs2
  simp only [Option.some.injEq] at e1 e2
  rw [e1, e2] at hkk
  simp only [decide_eq_true_eq] at hkk
  -- reals
  have hZ := Zint_pos W.d
  have hZlo := hzlo
  set c := Real.arctan (pt b₀) with hc
  set c' := Real.arctan (1 / pt a₀) with hc'
  have hc0 : 0 ≤ c := (hat b₀ hb₀).1
  have hc4 : c ≤ π / 4 := by
    rw [hc, ← Real.arctan_one]
    exact Real.arctan_le_arctan_iff.2 (pt_le_one hb1)
  have hc'4 : π / 4 ≤ c' := by
    rw [hc', ← Real.arctan_one]
    exact Real.arctan_le_arctan_iff.2 (by rw [le_one_div one_pos (pt_pos ha₀), one_div_one]; exact pt_le_one ha1)
  have hc'2 : c' ≤ π / 2 := (Real.arctan_lt_pi_div_two _).le
  have hsplit := F_add (d := W.d) (k := k) hd3 hk1 hc0 (by linarith) (by linarith : (0 : ℝ) ≤ π / 4)
    (by linarith) (by linarith : (0 : ℝ) ≤ c') (by linarith)
  have hsub : ∫ x in c..c', F W.d k x ≤ ∫ x in (0 : ℝ)..(π / 2), F W.d k x :=
    intervalIntegral.integral_mono_interval hc0 (by linarith) hc'2
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx =>
        (fwIntegrand_bounds hd3 hk1 hx.1.le (by linarith [hx.2])).1))
      (intervalIntegrable_fwIntegrand hd3 hk1 le_rfl (by linarith) (by linarith))
  have hB : Zint W.d * Bfw W.d k = Zint W.d + Zint W.d * ∫ x in (0 : ℝ)..(π / 2), F W.d k x := by
    rw [Bfw]; ring
  have hsum : (k : ℝ) * (((s1 + s2 : Int) : ℝ) / (2 ^ PM * 2 ^ PM)) ≤
      Zint W.d * ∫ x in (0 : ℝ)..(π / 2), F W.d k x := by
    push_cast
    rw [add_div, mul_add]
    have := mul_le_mul_of_nonneg_left hsub hZ.le
    linarith
  -- the gate, as reals
  have h2p := twoPM_pos
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have hd1 : (0 : ℝ) < (W.d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ W.d := by exact_mod_cast hd4
    linarith
  have hgate : (11421 : ℝ) * (2 * W.d) * (2 ^ PM * 2 ^ PM * 2 ^ 64) ≤
      10000 * ((W.d : ℝ) - 1) * ((W.zlo : ℝ) * (2 ^ PM * 2 ^ PM) +
        k * ((s1 + s2 : Int) : ℝ) * 2 ^ 64) := by
    have := (Int.cast_le (R := ℝ)).2 hkk
    push_cast at this
    simp only [twoPow_cast] at this
    push_cast
    linarith
  set A := (W.zlo : ℝ) / 2 ^ 64 with hA
  set S := ((s1 + s2 : Int) : ℝ) / (2 ^ PM * 2 ^ PM) with hS
  have hQ : (0 : ℝ) < 2 ^ PM * 2 ^ PM * 2 ^ 64 := by positivity
  have hgate' : (11421 * (2 * (W.d : ℝ))) * (2 ^ PM * 2 ^ PM * 2 ^ 64) ≤
      (10000 * ((W.d : ℝ) - 1) * (A + k * S)) * (2 ^ PM * 2 ^ PM * 2 ^ 64) := by
    have e : 10000 * ((W.d : ℝ) - 1) * ((W.zlo : ℝ) * (2 ^ PM * 2 ^ PM) +
        k * ((s1 + s2 : Int) : ℝ) * 2 ^ 64) =
        (10000 * ((W.d : ℝ) - 1) * (A + k * S)) * (2 ^ PM * 2 ^ PM * 2 ^ 64) := by
      rw [hA, hS]; field_simp
    linarith [hgate, e]
  have h1' := le_of_mul_le_mul_right hgate' hQ
  have hreal : 1.1421 * (2 * W.d / ((W.d : ℝ) - 1)) ≤ A + k * S := by
    rw [mul_div_assoc', div_le_iff₀ hd1]
    linarith
  have hT := Zint_mul_T hd3
  have h3 : Zint W.d * (1.1421 * T W.d) ≤ Zint W.d * Bfw W.d k := by
    rw [mul_left_comm, hT, hB]
    linarith
  exact le_of_mul_le_mul_left h3 hZ

end FwcG

end Sausage.AllD.FWCert
