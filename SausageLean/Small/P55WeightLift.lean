import SausageLean.Small.P55WeightDefs
import SausageLean.Small.K4WeightLift

/-!
# `ψ̃₊ = psipC` on `(0, 1)`: the lift of `ψ₊` at `d = 5`, `j = 4`, in closed form

The derivation is `Small/P55WeightDefs.lean`'s header: in `u = sin θ` the polar-angle average of
`ψ₊(arccos(s cos θ))` is the integral of `2 − K W(s√(1 − u²))` over the two bands where `ψ ≥ 0`
(`u ≤ u₁` from the `sec` branch when `s > c`, `u ≥ u₂` from the `csc` branch), against
`(3/2)(1 − u²) du`, each band integrated by its antiderivative.

The proof works in `θ` directly: `liftProf 4 5 φ s = (3/2) ∫_0^{π/2} φ(arccos(s cos θ)) cos³θ dθ`
(`projConst_four`), the integrand is `gI s θ = max(2 − K w₂(arccos(s cos θ)), 0) cos³θ`, and
`[0, π/2]` splits at `θ₁ = arccos(c/s)` (when `s > c`) and `θ₂ = arccos(s₋/s)` (when `s > s₋`):

* on `[θ₂, π/2]` (`s cos θ ≤ s₋`, the `csc` branch, `ψ ≥ 0`) the antiderivative is `Gc s θ =
  2 sin θ − (2/3) sin³θ − K sin θ (α + β sin²θ)(1 − s² cos²θ)^{−3/2}`, the `d = 5` case of the
  `csc`-branch antiderivative of `liftPsi_eq_gLow`;
* on `[θ₁, θ₂]` (`s₋ ≤ s cos θ ≤ c`) the integrand vanishes, `ψ ≤ 0` there;
* on `[0, θ₁]` (`s cos θ ≥ c`, the `sec` branch, `ψ ≥ 0`) the antiderivative is
  `Hs s θ = 2 sin θ − (2/3) sin³θ − K tan θ/s⁵`.
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Small.P55

/-! ### Helpers copied from `SausageLean.Small.K4WeightLift` (private there) -/

private lemma aux_pwl_den_pos (x : ℝ) :
    0 < max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases le_or_gt (Real.cos x) 0 with h | h
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_min one_pos (by linarith)))
  · exact lt_max_of_lt_left h

private lemma aux_pwl_one_sub_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    1 - Real.cos x ≤ Real.sin x := by
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x, Real.cos_le_one x,
    mul_nonneg hs (sub_nonneg.2 (Real.sin_le_one x)),
    mul_nonneg hc (sub_nonneg.2 (Real.cos_le_one x))]

private lemma aux_pwl_wRad_two_eq {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) :
    wRad 2 x = 1 / max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases lt_or_ge x (π / 2) with hx | hx
  · have hm : min 1 (1 - Real.cos x) ≤ Real.sin x :=
      (min_le_right _ _).trans (aux_pwl_one_sub_cos_le_sin h0 hx.le)
    rw [max_eq_left hm]
    rcases le_or_gt x (π / 4) with h4 | h4
    · have hsc : Real.sin x ≤ Real.cos x := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
      rw [wRad_two_eq_sec h0 h4, max_eq_left hsc]
    · have hcs : Real.cos x ≤ Real.sin x := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
      rw [wRad_two_eq_csc h4.le hx, max_eq_right hcs]
  · have hc : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hx (by linarith)
    rw [wRad_of_half_pi_le hx, min_eq_left (by linarith), max_eq_right (Real.sin_le_one x),
      max_eq_right (by linarith), div_one]

private lemma aux_pwl_wKernel_arccos (d : ℕ) (y : ℝ) :
    wKernel d 2 (Real.arccos y) = (1 / max (Real.cos (Real.arccos y))
      (max (Real.sin (Real.arccos y)) (min 1 (1 - Real.cos (Real.arccos y))))) ^ d := by
  rw [wKernel, aux_pwl_wRad_two_eq (Real.arccos_nonneg y) (Real.arccos_le_pi y)]

private lemma aux_pwl_continuous_wKernel_arccos (d : ℕ) :
    Continuous fun y : ℝ => wKernel d 2 (Real.arccos y) := by
  simp_rw [aux_pwl_wKernel_arccos]
  refine Continuous.pow (continuous_const.div ?_ fun y => (aux_pwl_den_pos _).ne') d
  fun_prop

/-- Where `√2/2 ≤ y ≤ 1`, the radius `wRad 2` is `sec` at `arccos y`, so
`wKernel d 2 (arccos y) = (1/y)^d`. -/
private lemma aux_pwl_wKernel_sec (d : ℕ) {y : ℝ} (hy : √2 / 2 ≤ y) (hy1 : y ≤ 1) :
    wKernel d 2 (Real.arccos y) = (1 / y) ^ d := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hx : Real.arccos y ≤ π / 4 := by
    have := Real.arccos_le_arccos (Real.cos_pi_div_four ▸ hy)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  rw [wKernel, wRad_two_eq_sec (Real.arccos_nonneg y) hx,
    Real.cos_arccos (by linarith) hy1]

/-- Where `0 ≤ y ≤ √2/2`, the radius `wRad 2` is `csc` at `arccos y`, so
`wKernel d 2 (arccos y) = (1 − y²)^{−d/2}` (both sides `1` at `y = 0`). -/
private lemma aux_pwl_wKernel_csc (d : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √2 / 2) :
    wKernel d 2 (Real.arccos y) = (1 - y ^ 2) ^ (-(d : ℝ) / 2) := by
  rcases hy0.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [wKernel, Real.arccos_zero, wRad_of_half_pi_le le_rfl]
  have hx1 : Real.arccos y < π / 2 := Real.arccos_lt_pi_div_two.2 hpos
  have hx0 : π / 4 ≤ Real.arccos y := by
    have := Real.arccos_le_arccos (Real.cos_pi_div_four ▸ hy)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  have hsx : 0 < Real.sin (Real.arccos y) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.sin_arccos] at hsx
  have ht : 0 < 1 - y ^ 2 := Real.sqrt_pos.1 hsx
  rw [wKernel, wRad_two_eq_csc hx0 hx1, Real.sin_arccos]
  calc (1 / √(1 - y ^ 2)) ^ d = (√(1 - y ^ 2) ^ d)⁻¹ := by rw [one_div, inv_pow]
    _ = ((1 - y ^ 2) ^ ((1 / 2 : ℝ) * d))⁻¹ := by
        rw [Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
    _ = (1 - y ^ 2) ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_neg ht.le]; congr 1; ring

/-! ### The constants `c = (8/15)^{1/5}`, `σ = 1 − c²` -/

private lemma aux_pwl_c5 : cM ^ 5 = 8 / 15 := by
  unfold cM
  rw [show (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private lemma aux_pwl_c0 : 0 < cM := by unfold cM; positivity

private lemma aux_pwl_c1 : cM < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 5
  rw [one_pow, aux_pwl_c5] at this
  norm_num at this

/-- `c² > 1/2`, i.e. `c > √2/2`: otherwise `c⁵ ≤ 1/4 < 8/15`. -/
private lemma aux_pwl_c_sq : 1 / 2 < cM ^ 2 := by
  have h0 := aux_pwl_c0
  by_contra h
  replace h := not_lt.1 h
  have h4 : cM ^ 4 ≤ 1 / 4 := by nlinarith
  have hc1 : cM ≤ 1 := aux_pwl_c1.le
  have : cM ^ 5 ≤ 1 / 4 := by
    calc cM ^ 5 = cM * cM ^ 4 := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hc1 h4 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [aux_pwl_c5]

private lemma aux_pwl_sig : sigM = 1 - cM ^ 2 := rfl

private lemma aux_pwl_sig0 : 0 < sigM := by
  rw [aux_pwl_sig]; nlinarith [aux_pwl_c0, aux_pwl_c1]

private lemma aux_pwl_sig_half : sigM < 1 / 2 := by
  rw [aux_pwl_sig]; linarith [aux_pwl_c_sq]

private lemma aux_pwl_le_half {y : ℝ} (h : y ^ 2 ≤ 1 / 2) : y ≤ √2 / 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma aux_pwl_half_le {y : ℝ} (h0 : 0 ≤ y) (h : 1 / 2 ≤ y ^ 2) : √2 / 2 ≤ y := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- `t^{−5/2} = (1/√t)⁵`. -/
private lemma aux_pwl_rpow_five {t : ℝ} (ht : 0 < t) : t ^ (-(5 : ℝ) / 2) = (1 / √t) ^ 5 := by
  rw [one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div,
    ← Real.rpow_neg ht.le]
  congr 1; push_cast; ring

/-- `t^{−3/2} = (1/√t)³`. -/
private lemma aux_pwl_rpow_three {t : ℝ} (ht : 0 < t) : t ^ (-(3 : ℝ) / 2) = (1 / √t) ^ 3 := by
  rw [one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div,
    ← Real.rpow_neg ht.le]
  congr 1; push_cast; ring

/-! ### The sign of `ψ = 2 − K w₂` -/

/-- `2 − K/r⁵ ≥ 0` for `r ≥ c` (`K = 16/15 = 2c⁵`). -/
private lemma aux_pwl_two_sub_nonneg {r : ℝ} (hc : cM ≤ r) : 0 ≤ 2 - 16 / 15 * (1 / r) ^ 5 := by
  have hr : 0 < r := aux_pwl_c0.trans_le hc
  have h5 : cM ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ aux_pwl_c0.le hc 5
  rw [one_div_pow, sub_nonneg, mul_one_div, div_le_iff₀ (by positivity)]
  linarith [aux_pwl_c5]

/-- `2 − K/r⁵ ≤ 0` for `0 < r ≤ c`. -/
private lemma aux_pwl_two_sub_nonpos {r : ℝ} (hr : 0 < r) (hc : r ≤ cM) :
    2 - 16 / 15 * (1 / r) ^ 5 ≤ 0 := by
  have h5 : r ^ 5 ≤ cM ^ 5 := pow_le_pow_left₀ hr.le hc 5
  rw [one_div_pow, sub_nonpos, mul_one_div, le_div_iff₀ (by positivity)]
  linarith [aux_pwl_c5]

/-- On the `csc` band `y ≤ s₋`, `ψ₊ = ψ = 2 − K(1 − y²)^{−5/2}`. -/
private lemma aux_pwl_max_csc {y : ℝ} (hy0 : 0 ≤ y) (hy : y ^ 2 ≤ sigM) :
    max (2 - 16 / 15 * wKernel 5 2 (arccos y)) 0 = 2 - 16 / 15 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2) := by
  have hyh : y ≤ √2 / 2 := aux_pwl_le_half (by linarith [aux_pwl_sig_half])
  rw [aux_pwl_wKernel_csc 5 hy0 hyh, show -((5 : ℕ) : ℝ) / 2 = -(5 : ℝ) / 2 by norm_num]
  apply max_eq_left
  have ht : 0 < 1 - y ^ 2 := by linarith [aux_pwl_sig_half]
  rw [aux_pwl_rpow_five ht]
  apply aux_pwl_two_sub_nonneg
  calc cM = √(cM ^ 2) := (Real.sqrt_sq aux_pwl_c0.le).symm
    _ ≤ √(1 - y ^ 2) := Real.sqrt_le_sqrt (by rw [aux_pwl_sig] at hy; linarith)

/-- On the `sec` band `y ≥ c`, `ψ₊ = ψ = 2 − K/y⁵`. -/
private lemma aux_pwl_max_sec {y : ℝ} (hy : cM ≤ y) (hy1 : y ≤ 1) :
    max (2 - 16 / 15 * wKernel 5 2 (arccos y)) 0 = 2 - 16 / 15 * (1 / y) ^ 5 := by
  have hy0 : 0 ≤ y := aux_pwl_c0.le.trans hy
  have hyh : √2 / 2 ≤ y := aux_pwl_half_le hy0
    (by nlinarith [aux_pwl_c_sq, mul_le_mul hy hy aux_pwl_c0.le hy0])
  rw [aux_pwl_wKernel_sec 5 hyh hy1]
  exact max_eq_left (aux_pwl_two_sub_nonneg hy)

/-- Between the bands, `s₋ ≤ y ≤ c`, `ψ ≤ 0`, so `ψ₊ = 0`. -/
private lemma aux_pwl_max_zero {y : ℝ} (hy0 : √sigM ≤ y) (hy1 : y ≤ cM) :
    max (2 - 16 / 15 * wKernel 5 2 (arccos y)) 0 = 0 := by
  have hs0 := aux_pwl_sig0
  have hy0' : 0 < y := (Real.sqrt_pos.2 hs0).trans_le hy0
  have hyy : sigM ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy0 2
    rwa [Real.sq_sqrt hs0.le] at this
  apply max_eq_right
  rcases le_total y (√2 / 2) with h | h
  · have ht : 0 < 1 - y ^ 2 := by nlinarith [aux_pwl_c1]
    rw [aux_pwl_wKernel_csc 5 hy0'.le h, show -((5 : ℕ) : ℝ) / 2 = -(5 : ℝ) / 2 by norm_num,
      aux_pwl_rpow_five ht]
    apply aux_pwl_two_sub_nonpos (Real.sqrt_pos.2 ht)
    calc √(1 - y ^ 2) ≤ √(cM ^ 2) :=
          Real.sqrt_le_sqrt (by rw [aux_pwl_sig] at hyy; linarith)
      _ = cM := Real.sqrt_sq aux_pwl_c0.le
  · rw [aux_pwl_wKernel_sec 5 h (hy1.trans aux_pwl_c1.le)]
    exact aux_pwl_two_sub_nonpos hy0' hy1

/-! ### The integrand -/

/-- The integrand of `ψ̃₊` in the polar angle: `ψ₊(arccos(s cos θ)) cos³θ`, with `ψ = 2 − K₅ w₂`
written through `wKernel 5 2 = w₂` (`K₅ = 16/15`). -/
private def gI (s θ : ℝ) : ℝ := max (2 - 16 / 15 * wKernel 5 2 (arccos (cos θ * s))) 0 * cos θ ^ 3

private lemma aux_pwl_continuous_gI (s : ℝ) : Continuous (gI s) := by
  unfold gI
  exact ((continuous_const.sub (continuous_const.mul
    ((aux_pwl_continuous_wKernel_arccos 5).comp (by fun_prop)))).max continuous_const).mul
    (by fun_prop)

/-- `ψ̃₊(s) = (3/2) ∫_0^{π/2} gI s θ dθ` (`B_{4,5} = 2/3`). -/
private lemma aux_pwl_lift_eq {s : ℝ} (hs : 0 < s) :
    liftProf 4 5 (profP 5) s = 3 / 2 * ∫ θ in (0 : ℝ)..(π / 2), gI s θ := by
  have hcongr : EqOn (fun θ => profP 5 (arccos (cos θ * s)) *
      (cos θ ^ (4 - 1) * sin θ ^ (5 - 4 - 1))) (gI s) (uIcc 0 (π / 2)) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [pi_pos])] at hθ
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    simp only [show (4 : ℕ) - 1 = 3 from rfl, show (5 : ℕ) - 4 - 1 = 0 from rfl, pow_zero,
      mul_one]
    unfold gI
    rcases hc.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hx : arccos (cos θ * s) < π / 2 := arccos_lt_pi_div_two.2 (mul_pos hpos hs)
      unfold profP psiW
      simp only [hx, ↓reduceIte, Sausage.Cert.K_five]
  unfold liftProf
  rw [intervalIntegral.integral_congr hcongr, Sausage.Small.K4.projConst_four (by norm_num)]
  push_cast
  ring

/-! ### The antiderivatives -/

/-- `α = 1/(1 − s²)`. -/
private def alF (s : ℝ) : ℝ := 1 / (1 - s ^ 2)

/-- `β = (2s² − (1 − s²))/(3(1 − s²)²)`. -/
private def beF (s : ℝ) : ℝ := (2 * s ^ 2 - (1 - s ^ 2)) / (3 * (1 - s ^ 2) ^ 2)

/-- The `csc`-band antiderivative
`2 sin θ − (2/3) sin³θ − K sin θ (α + β sin²θ)(1 − s² cos²θ)^{−3/2}`. -/
private def Gc (s θ : ℝ) : ℝ :=
  2 * sin θ - 2 / 3 * sin θ ^ 3 -
    16 / 15 * (sin θ * (alF s + beF s * sin θ ^ 2) * (1 - s ^ 2 * cos θ ^ 2) ^ (-(3 : ℝ) / 2))

/-- The `sec`-band antiderivative `2 sin θ − (2/3) sin³θ − K tan θ/s⁵`. -/
private def Hs (s θ : ℝ) : ℝ := 2 * sin θ - 2 / 3 * sin θ ^ 3 - 16 / 15 * (sin θ / cos θ) / s ^ 5

private lemma aux_pwl_hasDerivAt_Gc {s : ℝ} (hs1 : s ^ 2 < 1) (x : ℝ) :
    HasDerivAt (Gc s) ((2 - 16 / 15 * (1 - s ^ 2 * cos x ^ 2) ^ (-(5 : ℝ) / 2)) * cos x ^ 3) x := by
  have hB : ∀ φ : ℝ, 0 < 1 - s ^ 2 * cos φ ^ 2 := fun φ => by
    nlinarith [mul_le_mul_of_nonneg_left (cos_sq_le_one φ) (sq_nonneg s)]
  have ha : (1 : ℝ) - s ^ 2 ≠ 0 := by linarith
  have hBd : HasDerivAt (fun φ => 1 - s ^ 2 * cos φ ^ 2)
      (-(s ^ 2 * ((2 : ℕ) * cos x ^ (2 - 1) * -sin x))) x :=
    (((hasDerivAt_cos x).pow 2).const_mul (s ^ 2)).const_sub 1
  have hS : HasDerivAt (fun φ => alF s + beF s * sin φ ^ 2)
      (beF s * ((2 : ℕ) * sin x ^ (2 - 1) * cos x)) x :=
    (((hasDerivAt_sin x).pow 2).const_mul _).const_add _
  have hF := (((hasDerivAt_sin x).mul hS).mul
    (hBd.rpow_const (p := -(3 : ℝ) / 2) (Or.inl (hB x).ne'))).const_mul (16 / 15 : ℝ)
  have hP := ((hasDerivAt_sin x).const_mul (2 : ℝ)).sub
    (((hasDerivAt_sin x).pow 3).const_mul (2 / 3 : ℝ))
  refine (hP.sub hF).congr_deriv ?_
  have hX : (1 - s ^ 2 * cos x ^ 2) ^ (-(3 : ℝ) / 2 - 1) =
      (1 - s ^ 2 * cos x ^ 2) ^ (-(5 : ℝ) / 2) := by norm_num
  have hY : (1 - s ^ 2 * cos x ^ 2) ^ (-(3 : ℝ) / 2) =
      (1 - s ^ 2 * cos x ^ 2) ^ (-(5 : ℝ) / 2) * (1 - s ^ 2 * cos x ^ 2) := by
    rw [← Real.rpow_add_one (hB x).ne']; norm_num
  rw [hX, hY]
  set X := (1 - s ^ 2 * cos x ^ 2) ^ (-(5 : ℝ) / 2)
  simp only [alF, beF, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply]
  have hc2 : cos x ^ 2 = 1 - sin x ^ 2 := by linear_combination sin_sq_add_cos_sq x
  rw [show cos x ^ 3 = cos x * cos x ^ 2 by ring, hc2]
  field_simp
  ring

private lemma aux_pwl_hasDerivAt_Hs {s x : ℝ} (hs : 0 < s) (hcx : 0 < cos x) :
    HasDerivAt (Hs s) ((2 - 16 / 15 * (1 / (cos x * s)) ^ 5) * cos x ^ 3) x := by
  have hP := ((hasDerivAt_sin x).const_mul (2 : ℝ)).sub
    (((hasDerivAt_sin x).pow 3).const_mul (2 / 3 : ℝ))
  have hT := (((hasDerivAt_sin x).div (hasDerivAt_cos x) hcx.ne').const_mul
    (16 / 15 : ℝ)).div_const (s ^ 5)
  refine (hP.sub hT).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  rw [show cos x * cos x - sin x * -sin x = 1 by linear_combination sin_sq_add_cos_sq x,
    show sin x ^ 2 = 1 - cos x ^ 2 by linear_combination sin_sq_add_cos_sq x]
  have hc : cos x ≠ 0 := hcx.ne'
  field_simp
  ring

/-! ### The three bands -/

private lemma aux_pwl_int_csc {s p q : ℝ} (hs : 0 < s) (hs1 : s < 1) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ π / 2) (hband : ∀ θ ∈ Icc p q, cos θ * s ≤ √sigM) :
    ∫ θ in p..q, gI s θ = Gc s q - Gc s p := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_)
    ((aux_pwl_continuous_gI s).intervalIntegrable _ _)
  rw [uIcc_of_le hpq] at hx
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2.trans hq⟩
  have hy0 : 0 ≤ cos x * s := mul_nonneg hc hs.le
  have hy : (cos x * s) ^ 2 ≤ sigM := by
    have := pow_le_pow_left₀ hy0 (hband x hx) 2
    rwa [Real.sq_sqrt aux_pwl_sig0.le] at this
  have hg : gI s x = (2 - 16 / 15 * (1 - s ^ 2 * cos x ^ 2) ^ (-(5 : ℝ) / 2)) * cos x ^ 3 := by
    unfold gI
    rw [aux_pwl_max_csc hy0 hy, show (cos x * s) ^ 2 = s ^ 2 * cos x ^ 2 by ring]
  rw [hg]
  exact aux_pwl_hasDerivAt_Gc (by nlinarith) x

private lemma aux_pwl_int_sec {s p q : ℝ} (hs : 0 < s) (hs1 : s < 1) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < π / 2) (hband : ∀ θ ∈ Icc p q, cM ≤ cos θ * s) :
    ∫ θ in p..q, gI s θ = Hs s q - Hs s p := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_)
    ((aux_pwl_continuous_gI s).intervalIntegrable _ _)
  rw [uIcc_of_le hpq] at hx
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have hy1 : cos x * s ≤ 1 := by nlinarith [cos_le_one x]
  have hg : gI s x = (2 - 16 / 15 * (1 / (cos x * s)) ^ 5) * cos x ^ 3 := by
    unfold gI
    rw [aux_pwl_max_sec (hband x hx) hy1]
  rw [hg]
  exact aux_pwl_hasDerivAt_Hs hs hc

private lemma aux_pwl_int_zero {s p q : ℝ} (hpq : p ≤ q)
    (hband : ∀ θ ∈ Icc p q, √sigM ≤ cos θ * s ∧ cos θ * s ≤ cM) :
    ∫ θ in p..q, gI s θ = 0 := by
  have h : EqOn (gI s) (fun _ => (0 : ℝ)) (uIcc p q) := by
    intro θ hθ
    rw [uIcc_of_le hpq] at hθ
    unfold gI
    rw [aux_pwl_max_zero (hband θ hθ).1 (hband θ hθ).2, zero_mul]
  rw [intervalIntegral.integral_congr h]
  simp

/-! ### The switch angles -/

/-- `sin(arccos(z/s)) = √(s² − z²)/s`. -/
private lemma aux_pwl_sin_switch {z s : ℝ} (hs : 0 < s) :
    sin (arccos (z / s)) = √(s ^ 2 - z ^ 2) / s := by
  rw [sin_arccos, div_pow, show 1 - z ^ 2 / s ^ 2 = (s ^ 2 - z ^ 2) / s ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]

/-! ### Evaluation -/

/-- `Gc s (π/2) = 4/3 − K(α + β)`. -/
private lemma aux_pwl_Gc_top (s : ℝ) : Gc s (π / 2) = 4 / 3 - 16 / 15 * (alF s + beF s) := by
  unfold Gc
  simp only [sin_pi_div_two, cos_pi_div_two]
  norm_num

private lemma aux_pwl_Gc_zero (s : ℝ) : Gc s 0 = 0 := by
  unfold Gc; simp

private lemma aux_pwl_Hs_zero (s : ℝ) : Hs s 0 = 0 := by
  unfold Hs; simp

/-- The `csc` band from `θ₂ = arccos(s₋/s)` to `π/2` gives `psipMid`. -/
private lemma aux_pwl_tail {s : ℝ} (hσs : √sigM < s) (hs1 : s < 1) :
    3 / 2 * ∫ θ in (arccos (√sigM / s))..(π / 2), gI s θ = psipMid s := by
  have hσ0 := aux_pwl_sig0
  have hsq0 : 0 < √sigM := Real.sqrt_pos.2 hσ0
  have hs : 0 < s := hsq0.trans hσs
  have hv0 : 0 < √sigM / s := div_pos hsq0 hs
  have hv1 : √sigM / s < 1 := (div_lt_one hs).2 hσs
  have hcv : cos (arccos (√sigM / s)) = √sigM / s := cos_arccos (by linarith) hv1.le
  have hθ1 : arccos (√sigM / s) ≤ π / 2 := arccos_le_pi_div_two.2 hv0.le
  rw [aux_pwl_int_csc hs hs1 (arccos_nonneg _) hθ1 le_rfl (fun θ hθ => ?_)]
  swap
  · have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [hθ.2, pi_pos]) hθ.1
    rw [hcv] at this
    calc cos θ * s ≤ √sigM / s * s := mul_le_mul_of_nonneg_right this hs.le
      _ = √sigM := by field_simp
  rw [aux_pwl_Gc_top]
  unfold Gc
  rw [hcv, aux_pwl_sin_switch hs, Real.sq_sqrt hσ0.le,
    show 1 - s ^ 2 * (√sigM / s) ^ 2 = cM ^ 2 by
      rw [div_pow, Real.sq_sqrt hσ0.le, aux_pwl_sig]; field_simp; ring,
    aux_pwl_rpow_three (pow_pos aux_pwl_c0 2), Real.sqrt_sq aux_pwl_c0.le]
  unfold psipMid
  set u := √(s ^ 2 - sigM) / s with hu
  have hss : sigM < s ^ 2 := by
    have := pow_lt_pow_left₀ hσs hsq0.le (two_ne_zero)
    rwa [Real.sq_sqrt hσ0.le] at this
  have hu0 : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) hs.le
  have hu2 : u ^ 2 * s ^ 2 = s ^ 2 - (1 - cM ^ 2) := by
    rw [hu, div_pow, Real.sq_sqrt (by linarith), aux_pwl_sig]; field_simp
  have hB : 0 < 2 - 3 * sigM + sigM / s ^ 2 := by
    have : 0 ≤ sigM / s ^ 2 := by positivity
    linarith [aux_pwl_sig_half]
  have hD : 0 < 2 * cM ^ 3 + u * (2 - 3 * sigM + sigM / s ^ 2) := by
    have := aux_pwl_c0
    positivity
  have ha : 0 < 1 - s ^ 2 := by nlinarith
  have hc := aux_pwl_c0
  have hkey : sigM ^ 3 * (1 / s ^ 2 - (4 - 3 / sigM)) /
      (3 * s ^ 4 * cM ^ 3 * (2 * cM ^ 3 + u * (2 - 3 * sigM + sigM / s ^ 2))) =
      alF s + beF s - u * (alF s + beF s * u ^ 2) * (1 / cM) ^ 3 := by
    rw [div_eq_iff (by positivity)]
    have hσ1 : 1 - cM ^ 2 ≠ 0 := by rw [← aux_pwl_sig]; exact hσ0.ne'
    unfold alF beF
    rw [aux_pwl_sig]
    field_simp
    linear_combination (9 * cM ^ 4 * s ^ 4 - 6 * cM ^ 4 * s ^ 2 + cM ^ 4 + 6 * cM ^ 3 * s ^ 6 * u -
      2 * cM ^ 3 * s ^ 4 * u + 9 * cM ^ 2 * s ^ 6 * u ^ 2 - 6 * cM ^ 2 * s ^ 4 * u ^ 2 -
      6 * cM ^ 2 * s ^ 4 + cM ^ 2 * s ^ 2 * u ^ 2 + 8 * cM ^ 2 * s ^ 2 - 2 * cM ^ 2 -
      3 * s ^ 6 * u ^ 2 + 4 * s ^ 4 * u ^ 2 + s ^ 4 - s ^ 2 * u ^ 2 - 2 * s ^ 2 + 1) * hu2
  rw [hkey]
  ring

/-- **The lift of `ψ₊` in closed form**: `liftProf 4 5 (profP 5) s = psipC s` for `0 < s < 1`. -/
theorem liftProf_profP_five {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    liftProf 4 5 (profP 5) s = psipC s := by
  have hσ0 := aux_pwl_sig0
  have hsq0 : 0 < √sigM := Real.sqrt_pos.2 hσ0
  have hc0 := aux_pwl_c0
  have hpi := pi_pos
  have hcont := aux_pwl_continuous_gI s
  rw [aux_pwl_lift_eq hs0]
  unfold psipC
  rcases le_or_gt s √sigM with h1 | hσs
  · -- `s ≤ s₋`: the whole range is the `csc` band
    simp only [h1, ↓reduceIte]
    have hband : ∀ θ ∈ Icc 0 (π / 2), cos θ * s ≤ √sigM := fun θ _ =>
      calc cos θ * s ≤ 1 * s := mul_le_mul_of_nonneg_right (cos_le_one θ) hs0.le
        _ ≤ √sigM := by linarith
    rw [aux_pwl_int_csc hs0 hs1 le_rfl (by positivity) le_rfl hband, aux_pwl_Gc_top,
      aux_pwl_Gc_zero]
    unfold psipLow alF beF
    have ha : 1 - s ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  -- `s > s₋`: the switch angle `θ₂ = arccos(s₋/s)`
  simp only [not_le.2 hσs, ↓reduceIte]
  have hv0 : 0 < √sigM / s := div_pos hsq0 hs0
  have hv1 : √sigM / s < 1 := (div_lt_one hs0).2 hσs
  have hcv : cos (arccos (√sigM / s)) = √sigM / s := cos_arccos (by linarith) hv1.le
  have hθ2 : arccos (√sigM / s) ≤ π / 2 := arccos_le_pi_div_two.2 hv0.le
  have hlow : ∀ θ ∈ Icc 0 (arccos (√sigM / s)), √sigM ≤ cos θ * s := fun θ hθ => by
    have := cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2]) hθ.2
    rw [hcv] at this
    calc √sigM = √sigM / s * s := by field_simp
      _ ≤ cos θ * s := mul_le_mul_of_nonneg_right this hs0.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := arccos (√sigM / s))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rcases le_or_gt s cM with h2 | hcs
  · -- `s₋ < s ≤ c`: zero band, then the `csc` band
    simp only [h2, ↓reduceIte]
    have hband : ∀ θ ∈ Icc 0 (arccos (√sigM / s)), √sigM ≤ cos θ * s ∧ cos θ * s ≤ cM :=
      fun θ hθ => ⟨hlow θ hθ,
        calc cos θ * s ≤ 1 * s := mul_le_mul_of_nonneg_right (cos_le_one θ) hs0.le
          _ ≤ cM := by linarith⟩
    rw [aux_pwl_int_zero (arccos_nonneg _) hband, zero_add, aux_pwl_tail hσs hs1]
  · -- `s > c`: the `sec` band up to `θ₁ = arccos(c/s)`, the zero band, the `csc` band
    simp only [not_le.2 hcs, ↓reduceIte]
    have hw0 : 0 < cM / s := div_pos hc0 hs0
    have hw1 : cM / s < 1 := (div_lt_one hs0).2 hcs
    have hcw : cos (arccos (cM / s)) = cM / s := cos_arccos (by linarith) hw1.le
    have hθ1 : arccos (cM / s) < π / 2 := arccos_lt_pi_div_two.2 hw0
    have hσc : √sigM ≤ cM :=
      calc √sigM ≤ √(cM ^ 2) := Real.sqrt_le_sqrt (by linarith [aux_pwl_sig_half, aux_pwl_c_sq])
        _ = cM := Real.sqrt_sq hc0.le
    have hθ12 : arccos (cM / s) ≤ arccos (√sigM / s) :=
      arccos_le_arccos (div_le_div_of_nonneg_right hσc hs0.le)
    have hsec : ∀ θ ∈ Icc 0 (arccos (cM / s)), cM ≤ cos θ * s := fun θ hθ => by
      have := cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2]) hθ.2
      rw [hcw] at this
      calc cM = cM / s * s := by field_simp
        _ ≤ cos θ * s := mul_le_mul_of_nonneg_right this hs0.le
    have hzero : ∀ θ ∈ Icc (arccos (cM / s)) (arccos (√sigM / s)),
        √sigM ≤ cos θ * s ∧ cos θ * s ≤ cM := fun θ hθ => by
      refine ⟨hlow θ ⟨(arccos_nonneg _).trans hθ.1, hθ.2⟩, ?_⟩
      have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [hθ.2]) hθ.1
      rw [hcw] at this
      calc cos θ * s ≤ cM / s * s := mul_le_mul_of_nonneg_right this hs0.le
        _ = cM := by field_simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := arccos (cM / s))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      aux_pwl_int_sec hs0 hs1 le_rfl (arccos_nonneg _) hθ1 hsec, aux_pwl_int_zero hθ12 hzero,
      add_zero, mul_add, aux_pwl_tail hσs hs1, aux_pwl_Hs_zero]
    unfold psipHigh Hs
    rw [hcw, aux_pwl_sin_switch hs0, show (16 / 15 : ℝ) = 2 * cM ^ 5 by rw [aux_pwl_c5]; norm_num]
    field_simp
    ring

end Sausage.Small.P55
