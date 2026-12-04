import SausageLean.Small.K4WeightDefs
import SausageLean.EndCell

/-!
# The lifted kernel `liftPsi d` in closed form

`lem:R1-lift` with `k = 4` writes the point value through the lifted kernel `Φ̃_d = liftPsi d`, the
average of `ψ_d = psiTwo d` at `arccos(s cos φ)` against `cos³φ sin^{d−5}φ dφ / B_{4,d}`. This file
evaluates that average: `liftPsi_eq_gK4` gives `Φ̃_d(s) = K_d G_d(s) − 2` on `(0, 1)` for `d ∈ {5,
6, 7}`, with `G_d = gK4 d` of `SausageLean.Small.K4WeightDefs` (whose module docstring carries the
derivation).

* `projConst_four`: `B_{4,d} = 2/((d − 2)(d − 4))`, `d ≥ 5`.
* `psiTwo_arccos_of_le`, `psiTwo_arccos_of_ge`: `ψ_d(arccos y)` on the `csc` (`y ≤ √2/2`) and
  `sec` (`y ≥ √2/2`) branches of `w₂`. On `[0, π/2]` the indicator term of `ψ_d` never
  contributes: it vanishes for `φ < π/2`, and at `φ = π/2` the weight `cos³φ` does.
* `liftPsi_eq_gLow` (`0 < s ≤ √2/2`, every `d ≥ 5`): the `csc`-branch antiderivative
  `sin^{d−4}φ (α + β sin²φ) (1 − s² cos²φ)^{−(d−2)/2}` (`liftAlpha`, `liftBeta`) runs from `0` to
  `α + β = 2/((d − 2)(d − 4)(1 − s²)²)`, so `G_d = 1/(1 − s²)²`.
* `liftPsi_eq_gHighDirect` (`√2/2 < s < 1`, every `d ≥ 5`): split at `φ* = arccos(1/(√2 s))`,
  where `s cos φ* = √2/2`; the `sec` branch on `[0, φ*]` integrates through `tan^{d−4}φ/((d − 4)
  s^d)` with `tan φ* = q = √(2s² − 1)`, and the `csc` branch on `[φ*, π/2]` as above with `1 − s²
  cos²φ* = 1/2`. The result is the direct evaluation `gHighDirect d s`.
* `gHighDirect_eq_gHigh` (`d ∈ {5, 6, 7}`): the direct evaluation equals the cancellation-free
  `gHigh d s`, by clearing denominators modulo `q² = 2s² − 1`.

The antiderivative computations follow `Sausage.Cert1D.Ghat_eq_cf`, whose private helpers on
`wKernel d 2 ∘ arccos` are copied here under the `aux_kwl_` prefix.
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Small.K4

open Sausage

variable {d : ℕ}

/-! ### Helpers copied from `SausageLean.Cert1D.GhatClosed` (private there) -/

private lemma aux_kwl_den_pos (x : ℝ) :
    0 < max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases le_or_gt (Real.cos x) 0 with h | h
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_min one_pos (by linarith)))
  · exact lt_max_of_lt_left h

private lemma aux_kwl_one_sub_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    1 - Real.cos x ≤ Real.sin x := by
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x, Real.cos_le_one x,
    mul_nonneg hs (sub_nonneg.2 (Real.sin_le_one x)),
    mul_nonneg hc (sub_nonneg.2 (Real.cos_le_one x))]

private lemma aux_kwl_wRad_two_eq {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) :
    wRad 2 x = 1 / max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases lt_or_ge x (π / 2) with hx | hx
  · have hm : min 1 (1 - Real.cos x) ≤ Real.sin x :=
      (min_le_right _ _).trans (aux_kwl_one_sub_cos_le_sin h0 hx.le)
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

private lemma aux_kwl_wKernel_arccos (y : ℝ) :
    wKernel d 2 (Real.arccos y) = (1 / max (Real.cos (Real.arccos y))
      (max (Real.sin (Real.arccos y)) (min 1 (1 - Real.cos (Real.arccos y))))) ^ d := by
  rw [wKernel, aux_kwl_wRad_two_eq (Real.arccos_nonneg y) (Real.arccos_le_pi y)]

private lemma aux_kwl_continuous_wKernel_arccos :
    Continuous fun y : ℝ => wKernel d 2 (Real.arccos y) := by
  simp_rw [aux_kwl_wKernel_arccos]
  refine Continuous.pow (continuous_const.div ?_ fun y => (aux_kwl_den_pos _).ne') d
  fun_prop

/-- Where `√2/2 ≤ y ≤ 1`, `w₂ = sec` at `arccos y`, so `wKernel d 2 (arccos y) = (1/y)^d`. -/
private lemma aux_kwl_wKernel_sec {y : ℝ} (hy : √2 / 2 ≤ y) (hy1 : y ≤ 1) :
    wKernel d 2 (Real.arccos y) = (1 / y) ^ d := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hx : Real.arccos y ≤ π / 4 := by
    have := Real.arccos_le_arccos (Real.cos_pi_div_four ▸ hy)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  rw [wKernel, wRad_two_eq_sec (Real.arccos_nonneg y) hx,
    Real.cos_arccos (by linarith) hy1]

/-- Where `0 ≤ y ≤ √2/2`, `w₂ = csc` at `arccos y`, so `wKernel d 2 (arccos y) = (1 − y²)^{−d/2}`
(both sides `1` at `y = 0`). -/
private lemma aux_kwl_wKernel_csc {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √2 / 2) :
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

/-- `(1/2)^{−(n+3)/2} = √2^{n+3}`. -/
private lemma aux_kwl_half_rpow (n : ℕ) :
    (1 / 2 : ℝ) ^ (-(((n : ℝ) + 3) / 2)) = √2 ^ (n + 3) := by
  rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num)]
  congr 1
  push_cast
  ring

/-! ### The projection mass `B_{4,d}` -/

/-- `B_{4,d} = ∫_0^{π/2} cos³φ sin^{d−5}φ dφ = 2/((d − 2)(d − 4))`, `d ≥ 5`: the antiderivative
is `sin^{d−4}φ/(d − 4) − sin^{d−2}φ/(d − 2)`. -/
theorem projConst_four (hd : 5 ≤ d) : projConst 4 d = 2 / (((d : ℝ) - 2) * ((d : ℝ) - 4)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 5 := ⟨d - 5, by omega⟩
  unfold projConst
  rw [show n + 5 - 4 - 1 = n by omega, show (4 : ℕ) - 1 = 3 by rfl]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt
      (fun x => Real.sin x ^ (n + 1) / ((n : ℝ) + 1) - Real.sin x ^ (n + 3) / ((n : ℝ) + 3))
      (Real.cos x ^ 3 * Real.sin x ^ n) x := by
    intro x _
    have h := (((Real.hasDerivAt_sin x).pow (n + 1)).div_const ((n : ℝ) + 1)).sub
      (((Real.hasDerivAt_sin x).pow (n + 3)).div_const ((n : ℝ) + 3))
    convert h using 1
    push_cast
    field_simp
    linear_combination Real.sin x ^ n * Real.cos x * Real.sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_cos.pow 3).mul (Real.continuous_sin.pow n)).intervalIntegrable _ _)]
  simp only [Real.sin_pi_div_two, Real.sin_zero, one_pow, ne_eq, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div]
  push_cast
  rw [show ((n : ℝ) + 5 - 2) * ((n : ℝ) + 5 - 4) = ((n : ℝ) + 3) * ((n : ℝ) + 1) by ring]
  field_simp
  ring

/-! ### `ψ_d` at `arccos y` -/

/-- `ψ_d(arccos y) = K_d (1 − y²)^{−d/2} − 2` for `0 < y ≤ √2/2` (the `csc` branch of `w₂`; the
indicator of `arccos y ≥ π/2` is `0` since `y > 0`). -/
theorem psiTwo_arccos_of_le {y : ℝ} (hy0 : 0 < y) (hy : y ≤ √2 / 2) :
    psiTwo d (Real.arccos y) = K d * (1 - y ^ 2) ^ (-(d : ℝ) / 2) - 2 := by
  have hx : ¬ π / 2 ≤ Real.arccos y := not_le.2 (Real.arccos_lt_pi_div_two.2 hy0)
  rw [psiTwo, aux_kwl_wKernel_csc hy0.le hy, ]
  simp only [hx, ↓reduceIte]
  ring

/-- `ψ_d(arccos y) = K_d (1/y)^d − 2` for `√2/2 ≤ y ≤ 1` (the `sec` branch of `w₂`). -/
theorem psiTwo_arccos_of_ge {y : ℝ} (hy : √2 / 2 ≤ y) (hy1 : y ≤ 1) :
    psiTwo d (Real.arccos y) = K d * (1 / y) ^ d - 2 := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hx : ¬ π / 2 ≤ Real.arccos y := not_le.2 (Real.arccos_lt_pi_div_two.2 hy0)
  rw [psiTwo, aux_kwl_wKernel_sec hy hy1, ]
  simp only [hx, ↓reduceIte]
  ring

/-! ### Reduction to the `w₂^d`-average -/

/-- On `[0, π/2]` the indicator term of `ψ_d` does not contribute: for `φ < π/2` the angle
`arccos(s cos φ)` is below `π/2`, and at `φ = π/2` the weight `cos³ φ` vanishes. -/
private lemma aux_kwl_integrand_eq (m : ℕ) {s φ : ℝ} (hs : 0 < s) (hφ : φ ∈ uIcc 0 (π / 2)) :
    psiTwo d (Real.arccos (Real.cos φ * s)) * (Real.cos φ ^ 3 * Real.sin φ ^ m) =
      K d * (wKernel d 2 (Real.arccos (Real.cos φ * s)) * (Real.cos φ ^ 3 * Real.sin φ ^ m)) -
        2 * (Real.cos φ ^ 3 * Real.sin φ ^ m) := by
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  rcases hc.eq_or_lt with h0 | hpos
  · rw [← h0]; ring
  have hx : ¬ π / 2 ≤ Real.arccos (Real.cos φ * s) :=
    not_le.2 (Real.arccos_lt_pi_div_two.2 (mul_pos hpos hs))
  rw [psiTwo, ]
  simp only [hx, ↓reduceIte]
  ring

/-- The `w₂^d`-average part of `Φ̃_d`, continuous in `φ`. -/
private lemma aux_kwl_continuous_integrand (m : ℕ) (s : ℝ) :
    Continuous fun φ : ℝ => wKernel d 2 (Real.arccos (Real.cos φ * s)) *
      (Real.cos φ ^ 3 * Real.sin φ ^ m) :=
  (aux_kwl_continuous_wKernel_arccos.comp (by fun_prop)).mul (by fun_prop)

/-- `Φ̃_d(s) = K_d J/B_{4,d} − 2` with `J = ∫_0^{π/2} w₂(arccos(s cos φ))^d cos³φ sin^{d−5}φ dφ`. -/
private lemma aux_kwl_liftPsi_eq (n : ℕ) {s : ℝ} (hs : 0 < s) :
    liftPsi (n + 5) s = K (n + 5) * ((∫ φ in (0 : ℝ)..(π / 2),
      wKernel (n + 5) 2 (Real.arccos (Real.cos φ * s)) * (Real.cos φ ^ 3 * Real.sin φ ^ n)) /
        projConst 4 (n + 5)) - 2 := by
  have hB := projConst_pos 4 (n + 5)
  have hBi : projConst 4 (n + 5) =
      ∫ φ in (0 : ℝ)..(π / 2), Real.cos φ ^ 3 * Real.sin φ ^ n := by
    unfold projConst; rw [show n + 5 - 4 - 1 = n by omega, show (4 : ℕ) - 1 = 3 by rfl]
  unfold liftPsi
  rw [show n + 5 - 4 - 1 = n by omega, show (4 : ℕ) - 1 = 3 by rfl,
    intervalIntegral.integral_congr (fun φ hφ => aux_kwl_integrand_eq (d := n + 5) n hs hφ),
    intervalIntegral.integral_sub
      (((aux_kwl_continuous_integrand n s).intervalIntegrable _ _).const_mul _)
      (((by fun_prop : Continuous fun φ : ℝ => Real.cos φ ^ 3 * Real.sin φ ^ n).intervalIntegrable
        _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hBi, sub_div,
    mul_div_assoc, mul_div_assoc, div_self hB.ne', mul_one]

/-! ### The low branch `0 < s ≤ √2/2` -/

/-- `α = 1/((d − 4)(1 − s²))`, the constant coefficient of the `csc`-branch antiderivative. -/
def liftAlpha (d : ℕ) (s : ℝ) : ℝ := 1 / (((d : ℝ) - 4) * (1 - s ^ 2))

/-- `β = (2s² − (d − 4)(1 − s²))/((d − 2)(d − 4)(1 − s²)²)`, the `sin²φ` coefficient of the
antiderivative of the `csc` branch. -/
def liftBeta (d : ℕ) (s : ℝ) : ℝ :=
  (2 * s ^ 2 - ((d : ℝ) - 4) * (1 - s ^ 2)) / (((d : ℝ) - 2) * ((d : ℝ) - 4) * (1 - s ^ 2) ^ 2)

/-- The `csc`-branch antiderivative: with `D = 1 − s² cos² φ`,
`(sin^{d−4}φ (α + β sin²φ) D^{−(d−2)/2})′ = D^{−d/2} cos³φ sin^{d−5}φ` (`d = n + 5`, `s² < 1`). -/
private lemma aux_kwl_hasDerivAt_low (n : ℕ) {s : ℝ} (hs1 : s ^ 2 < 1) (x : ℝ) :
    HasDerivAt (fun φ => Real.sin φ ^ (n + 1) *
        (liftAlpha (n + 5) s + liftBeta (n + 5) s * Real.sin φ ^ 2) *
        (1 - s ^ 2 * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 3) / 2)))
      ((1 - s ^ 2 * Real.cos x ^ 2) ^ (-((n + 5 : ℕ) : ℝ) / 2) *
        (Real.cos x ^ 3 * Real.sin x ^ n)) x := by
  have hB : ∀ φ : ℝ, 0 < 1 - s ^ 2 * Real.cos φ ^ 2 := fun φ => by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_sq_le_one φ) (sq_nonneg s)]
  have ha : (1 : ℝ) - s ^ 2 ≠ 0 := by linarith
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hBd : HasDerivAt (fun φ => 1 - s ^ 2 * Real.cos φ ^ 2)
      (-(s ^ 2 * ((2 : ℕ) * Real.cos x ^ (2 - 1) * -Real.sin x))) x :=
    (((Real.hasDerivAt_cos x).pow 2).const_mul (s ^ 2)).const_sub 1
  have hS : HasDerivAt (fun φ => liftAlpha (n + 5) s + liftBeta (n + 5) s * Real.sin φ ^ 2)
      (liftBeta (n + 5) s * ((2 : ℕ) * Real.sin x ^ (2 - 1) * Real.cos x)) x :=
    (((Real.hasDerivAt_sin x).pow 2).const_mul _).const_add _
  have h := (((Real.hasDerivAt_sin x).pow (n + 1)).mul hS).mul
    (hBd.rpow_const (p := -(((n : ℝ) + 3) / 2)) (Or.inl (hB x).ne'))
  convert h using 1
  have hX : (1 - s ^ 2 * Real.cos x ^ 2) ^ (-(((n : ℝ) + 3) / 2)) =
      (1 - s ^ 2 * Real.cos x ^ 2) ^ (-(((n : ℝ) + 3) / 2) - 1) * (1 - s ^ 2 * Real.cos x ^ 2) := by
    rw [← Real.rpow_add_one (hB x).ne']; congr 1; ring
  have he : -((n + 5 : ℕ) : ℝ) / 2 = -(((n : ℝ) + 3) / 2) - 1 := by push_cast; ring
  rw [hX, he]
  set X := (1 - s ^ 2 * Real.cos x ^ 2) ^ (-(((n : ℝ) + 3) / 2) - 1)
  simp only [liftAlpha, liftBeta, Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply, Nat.reduceSub,
    pow_one]
  push_cast
  rw [show (n : ℝ) + 5 - 4 = n + 1 by ring, show (n : ℝ) + 5 - 2 = n + 3 by ring]
  have hc2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linear_combination Real.sin_sq_add_cos_sq x
  rw [show Real.cos x ^ 3 = Real.cos x * Real.cos x ^ 2 by ring, hc2]
  field_simp
  ring

/-- **Low branch.** `Φ̃_d(s) = K_d/(1 − s²)² − 2` for `0 < s ≤ √2/2`, every `d ≥ 5`: on `[0, π/2]`
every `s cos φ ≤ √2/2`, and the `csc`-branch antiderivative runs from `0` to `α + β = 2/((d − 2)(d −
4)(1 − s²)²)`. -/
theorem liftPsi_eq_gLow (hd : 5 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ √2 / 2) :
    liftPsi d s = K d * gLow s - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 5 := ⟨d - 5, by omega⟩
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : s ^ 2 < 1 := by nlinarith
  have ha : (1 : ℝ) - s ^ 2 ≠ 0 := by linarith
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  rw [aux_kwl_liftPsi_eq n hs0]
  congr 2
  have hd2 : ∀ x ∈ uIcc 0 (π / 2), HasDerivAt (fun φ => Real.sin φ ^ (n + 1) *
        (liftAlpha (n + 5) s + liftBeta (n + 5) s * Real.sin φ ^ 2) *
        (1 - s ^ 2 * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 3) / 2)))
      (wKernel (n + 5) 2 (Real.arccos (Real.cos x * s)) * (Real.cos x ^ 3 * Real.sin x ^ n)) x := by
    intro x hx
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hc0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hy : Real.cos x * s ≤ √2 / 2 := by nlinarith [Real.cos_le_one x]
    rw [aux_kwl_wKernel_csc (mul_nonneg hc0 hs0.le) hy,
      show (Real.cos x * s) ^ 2 = s ^ 2 * Real.cos x ^ 2 by ring]
    exact aux_kwl_hasDerivAt_low n hs1 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
    ((aux_kwl_continuous_integrand n s).intervalIntegrable _ _), projConst_four (by omega),
    show (1 : ℝ) - s ^ 2 * Real.cos (π / 2) ^ 2 = 1 by simp, Real.one_rpow]
  simp only [Real.sin_pi_div_two, Real.sin_zero, one_pow, ne_eq,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul,
    sub_zero, one_mul, mul_one]
  unfold gLow liftAlpha liftBeta
  push_cast
  rw [show (n : ℝ) + 5 - 4 = n + 1 by ring, show (n : ℝ) + 5 - 2 = n + 3 by ring]
  field_simp
  ring

/-! ### The high branch `√2/2 < s < 1` -/

/-- The `sec`-branch antiderivative: `(tan^{d−4}φ/((d − 4) s^d))′ = (s cos φ)^{−d} cos³φ sin^{d−5}φ`
(`d = n + 5`) where `cos φ ≠ 0`. -/
private lemma aux_kwl_hasDerivAt_tan (n : ℕ) {s x : ℝ} (hs : 0 < s) (hcx : 0 < Real.cos x) :
    HasDerivAt (fun φ => (Real.sin φ / Real.cos φ) ^ (n + 1) / (((n : ℝ) + 1) * s ^ (n + 5)))
      ((1 / (Real.cos x * s)) ^ (n + 5) * (Real.cos x ^ 3 * Real.sin x ^ n)) x := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h := (((Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcx.ne').pow
    (n + 1)).div_const (((n : ℝ) + 1) * s ^ (n + 5))
  convert h using 1
  simp only [Nat.add_sub_cancel, Pi.div_apply]
  push_cast
  rw [show Real.cos x * Real.cos x - Real.sin x * -Real.sin x = 1 by
    linear_combination Real.sin_sq_add_cos_sq x]
  have hc : Real.cos x ≠ 0 := hcx.ne'
  have hs' : s ≠ 0 := hs.ne'
  rw [one_div_pow, mul_pow, div_pow]
  field_simp
  ring

/-- `G_d(s)` above `√2/2` as the direct evaluation of the two antiderivatives, `q = √(2s² − 1)`:
`[q^{d−4}/((d − 4) s^d) + (α + β) − sin^{d−4}φ* (α + β sin²φ*) √2^{d−2}] / B_{4,d}` with `sin φ* =
q/(√2 s)`, the switch `s cos φ* = √2/2`. -/
def gHighDirect (d : ℕ) (s : ℝ) : ℝ :=
  (√(2 * s ^ 2 - 1) ^ (d - 4) / (((d : ℝ) - 4) * s ^ d) + (liftAlpha d s + liftBeta d s) -
      (√(2 * s ^ 2 - 1) / (√2 * s)) ^ (d - 4) *
        (liftAlpha d s + liftBeta d s * (√(2 * s ^ 2 - 1) / (√2 * s)) ^ 2) * √2 ^ (d - 2)) /
    (2 / (((d : ℝ) - 2) * ((d : ℝ) - 4)))

/-- `sin^{d−4}φ* · Y · √2^{d−2} = 2 q^{d−4}/s^{d−4} · Y` for `sin φ* = q/(√2 s)` (`d = n + 5`). -/
private lemma aux_kwl_sqrt_two_factor (n : ℕ) {q s : ℝ} (hs : 0 < s) (Y : ℝ) :
    (q / (√2 * s)) ^ (n + 1) * Y * √2 ^ (n + 3) = 2 * q ^ (n + 1) / s ^ (n + 1) * Y := by
  have hs2p : 0 < √2 := by positivity
  rw [div_pow, mul_pow, show n + 3 = (n + 1) + 2 by omega, pow_add (√2) (n + 1) 2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- `sin²φ* = q²/(2s²)` for `sin φ* = q/(√2 s)`. -/
private lemma aux_kwl_sin_switch_sq (q s : ℝ) : (q / (√2 * s)) ^ 2 = q ^ 2 / (2 * s ^ 2) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **High branch, every `d ≥ 5`.** `Φ̃_d(s) = K_d · gHighDirect d s − 2` for `√2/2 < s < 1`: split
the `φ`-integral at `φ* = arccos(1/(√2 s))`; on `[0, φ*]` the `sec` branch integrates through
`tan^{d−4}φ` (`tan φ* = q`), on `[φ*, π/2]` the `csc` branch as in `liftPsi_eq_gLow`, with
`1 − s² cos²φ* = 1/2`. -/
theorem liftPsi_eq_gHighDirect (hd : 5 ≤ d) {s : ℝ} (hs0 : √2 / 2 < s) (hs1 : s < 1) :
    liftPsi d s = K d * gHighDirect d s - 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 5 := ⟨d - 5, by omega⟩
  have hpi := Real.pi_pos
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < √2 := by positivity
  have hs : 0 < s := lt_trans (by positivity) hs0
  have hsq : 1 < √2 * s := by nlinarith
  have hss1 : s ^ 2 < 1 := by nlinarith
  have ha : (1 : ℝ) - s ^ 2 ≠ 0 := by linarith
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hcont := aux_kwl_continuous_integrand (d := n + 5) n s
  set q := √(2 * s ^ 2 - 1) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 2 * s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  -- the switch angle `φ*`
  set a := 1 / (√2 * s) with hadef
  have ha0 : 0 < a := by positivity
  have has : a * s = √2 / 2 := by
    rw [hadef]; field_simp; nlinarith [hs2]
  have ha1 : a ≤ 1 := by
    rw [hadef, div_le_one (by positivity)]; exact hsq.le
  set φs := Real.arccos a with hφsdef
  have hφs0 : 0 ≤ φs := Real.arccos_nonneg a
  have hφs1 : φs < π / 2 := Real.arccos_lt_pi_div_two.2 ha0
  have hcφs : Real.cos φs = a := Real.cos_arccos (by linarith) ha1
  have hsφs : Real.sin φs = q / (√2 * s) := by
    rw [hφsdef, Real.sin_arccos, ← Real.sqrt_sq (by positivity : 0 ≤ q / (√2 * s))]
    congr 1
    rw [hadef, div_pow, div_pow, mul_pow, hs2, hq2]
    field_simp
  have htφs : Real.sin φs / Real.cos φs = q := by
    rw [hsφs, hcφs, hadef]; field_simp
  rw [aux_kwl_liftPsi_eq n hs]
  congr 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := φs)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hd1 : ∀ x ∈ uIcc 0 φs, HasDerivAt
      (fun φ => (Real.sin φ / Real.cos φ) ^ (n + 1) / (((n : ℝ) + 1) * s ^ (n + 5)))
      (wKernel (n + 5) 2 (Real.arccos (Real.cos x * s)) * (Real.cos x ^ 3 * Real.sin x ^ n)) x := by
    intro x hx
    rw [uIcc_of_le hφs0] at hx
    have hcx : a ≤ Real.cos x :=
      hcφs ▸ Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith) hx.2
    have hcx0 : 0 < Real.cos x := ha0.trans_le hcx
    have hy : √2 / 2 ≤ Real.cos x * s := has ▸ mul_le_mul_of_nonneg_right hcx hs.le
    have hy1 : Real.cos x * s ≤ 1 := by nlinarith [Real.cos_le_one x]
    rw [aux_kwl_wKernel_sec hy hy1]
    exact aux_kwl_hasDerivAt_tan n hs hcx0
  have hd2 : ∀ x ∈ uIcc φs (π / 2), HasDerivAt (fun φ => Real.sin φ ^ (n + 1) *
        (liftAlpha (n + 5) s + liftBeta (n + 5) s * Real.sin φ ^ 2) *
        (1 - s ^ 2 * Real.cos φ ^ 2) ^ (-(((n : ℝ) + 3) / 2)))
      (wKernel (n + 5) 2 (Real.arccos (Real.cos x * s)) * (Real.cos x ^ 3 * Real.sin x ^ n)) x := by
    intro x hx
    rw [uIcc_of_le hφs1.le] at hx
    have hcx : Real.cos x ≤ a :=
      hcφs ▸ Real.cos_le_cos_of_nonneg_of_le_pi hφs0 (by linarith [hx.2]) hx.1
    have hcx0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
    have hy : Real.cos x * s ≤ √2 / 2 := has ▸ mul_le_mul_of_nonneg_right hcx hs.le
    rw [aux_kwl_wKernel_csc (mul_nonneg hcx0 hs.le) hy,
      show (Real.cos x * s) ^ 2 = s ^ 2 * Real.cos x ^ 2 by ring]
    exact aux_kwl_hasDerivAt_low n hss1 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hcont.intervalIntegrable _ _),
    projConst_four (by omega)]
  have hca : 1 - s ^ 2 * a ^ 2 = 1 / 2 := by
    rw [show s ^ 2 * a ^ 2 = (a * s) ^ 2 by ring, has, div_pow, hs2]; norm_num
  rw [htφs, hcφs, hca, aux_kwl_half_rpow, hsφs,
    show (1 : ℝ) - s ^ 2 * Real.cos (π / 2) ^ 2 = 1 by simp, Real.one_rpow]
  simp only [Real.sin_pi_div_two, Real.sin_zero, Real.cos_zero, one_pow,
    ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    sub_zero, one_mul, mul_one, zero_div]
  unfold gHighDirect
  rw [← hqdef, show n + 5 - 4 = n + 1 by omega, show n + 5 - 2 = n + 3 by omega]
  push_cast
  rw [show (n : ℝ) + 5 - 4 = n + 1 by ring, show (n : ℝ) + 5 - 2 = n + 3 by ring]
  simp only [aux_kwl_sqrt_two_factor n hs, aux_kwl_sin_switch_sq]
  ring

/-- `gHighDirect` with the `√2` factors cleared: `sin^{d−4}φ* √2^{d−2} = 2 q^{d−4}/s^{d−4}`,
`sin²φ* = q²/(2s²)` (`d = n + 5`). -/
private lemma aux_kwl_gHighDirect_eq (n : ℕ) {s : ℝ} (hs : 0 < s) :
    gHighDirect (n + 5) s = ((n : ℝ) + 3) * ((n : ℝ) + 1) / 2 *
      (√(2 * s ^ 2 - 1) ^ (n + 1) / (((n : ℝ) + 1) * s ^ (n + 5)) +
        (liftAlpha (n + 5) s + liftBeta (n + 5) s) -
        2 * √(2 * s ^ 2 - 1) ^ (n + 1) / s ^ (n + 1) *
          (liftAlpha (n + 5) s + liftBeta (n + 5) s * (√(2 * s ^ 2 - 1) ^ 2 / (2 * s ^ 2)))) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
  set q := √(2 * s ^ 2 - 1) with hqdef
  unfold gHighDirect
  rw [← hqdef, show n + 5 - 4 = n + 1 by omega, show n + 5 - 2 = n + 3 by omega]
  push_cast
  rw [show (n : ℝ) + 5 - 4 = n + 1 by ring, show (n : ℝ) + 5 - 2 = n + 3 by ring]
  simp only [aux_kwl_sqrt_two_factor n hs, aux_kwl_sin_switch_sq]
  field_simp

theorem gHighDirect_eq_gHigh_five {s : ℝ} (hs0 : √2 / 2 < s) (hs1 : s < 1) :
    gHighDirect 5 s = gHigh 5 s := by
  have hs : 0 < s := lt_trans (by positivity) hs0
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hss : 1 < 2 * s ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hs0) (by positivity : 0 < s + √2 / 2)]
  have ha : 0 < 1 - s ^ 2 := by nlinarith
  rw [aux_kwl_gHighDirect_eq 0 hs]
  unfold gHigh liftAlpha liftBeta
  norm_num
  set q := √(2 * s ^ 2 - 1) with hqdef
  have hq2 : q ^ 2 = 2 * s ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hden : 0 < 2 * s ^ 5 + q ^ 3 * (3 - s ^ 2) := by
    have : 0 ≤ q ^ 3 * (3 - s ^ 2) := mul_nonneg (pow_nonneg hq0 3) (by nlinarith)
    positivity
  rw [hq2]
  field_simp
  linear_combination -(s ^ 2 - 3) * (2 * q ^ 2 * s ^ 4 - 7 * q ^ 2 * s ^ 2 + 3 * q ^ 2 +
    2 * q * s ^ 5 + 4 * s ^ 6 - 16 * s ^ 4 + 13 * s ^ 2 - 3) * hq2

theorem gHighDirect_eq_gHigh_six {s : ℝ} (hs0 : √2 / 2 < s) (hs1 : s < 1) :
    gHighDirect 6 s = gHigh 6 s := by
  have hs : 0 < s := lt_trans (by positivity) hs0
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hss : 1 < 2 * s ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hs0) (by positivity : 0 < s + √2 / 2)]
  have ha : 0 < 1 - s ^ 2 := by nlinarith
  rw [aux_kwl_gHighDirect_eq 1 hs]
  unfold gHigh liftAlpha liftBeta
  norm_num
  set q := √(2 * s ^ 2 - 1) with hqdef
  have hq2 : q ^ 2 = 2 * s ^ 2 - 1 := Real.sq_sqrt (by linarith)
  field_simp
  linear_combination -16 * (2 * s ^ 2 - 1) * (q ^ 2 * s ^ 2 - s ^ 2 + 2) * hq2

theorem gHighDirect_eq_gHigh_seven {s : ℝ} (hs0 : √2 / 2 < s) (hs1 : s < 1) :
    gHighDirect 7 s = gHigh 7 s := by
  have hs : 0 < s := lt_trans (by positivity) hs0
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hss : 1 < 2 * s ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 hs0) (by positivity : 0 < s + √2 / 2)]
  have ha : 0 < 1 - s ^ 2 := by nlinarith
  rw [aux_kwl_gHighDirect_eq 2 hs]
  unfold gHigh liftAlpha liftBeta
  norm_num
  set q := √(2 * s ^ 2 - 1) with hqdef
  have hq2 : q ^ 2 = 2 * s ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hden : 0 < 2 * s ^ 7 + q * (5 - s ^ 2 * 23 + s ^ 4 * 32 - s ^ 6 * 12) := by
    have hp : 5 - s ^ 2 * 23 + s ^ 4 * 32 - s ^ 6 * 12 = (2 * s ^ 2 - 1) ^ 2 * (5 - 3 * s ^ 2) := by
      ring
    have : 0 ≤ q * (5 - s ^ 2 * 23 + s ^ 4 * 32 - s ^ 6 * 12) :=
      mul_nonneg hq0 (hp ▸ mul_nonneg (sq_nonneg _) (by nlinarith))
    positivity
  field_simp
  linear_combination 3 * (60 * q ^ 4 * s ^ 10 - 196 * q ^ 4 * s ^ 8 + 211 * q ^ 4 * s ^ 6 -
    94 * q ^ 4 * s ^ 4 + 15 * q ^ 4 * s ^ 2 - 10 * q ^ 3 * s ^ 11 + 6 * q ^ 3 * s ^ 9 -
    72 * q ^ 2 * s ^ 10 + 348 * q ^ 2 * s ^ 8 - 614 * q ^ 2 * s ^ 6 + 489 * q ^ 2 * s ^ 4 -
    180 * q ^ 2 * s ^ 2 + 25 * q ^ 2 + 12 * q * s ^ 11 - 26 * q * s ^ 9 + 10 * q * s ^ 7 -
    144 * s ^ 12 + 768 * s ^ 10 - 1576 * s ^ 8 + 1592 * s ^ 6 - 849 * s ^ 4 + 230 * s ^ 2 -
    25) * hq2

/-- `gHighDirect d = gHigh d` on `(√2/2, 1)` for `d ∈ {5, 6, 7}`. -/
theorem gHighDirect_eq_gHigh (hd : d = 5 ∨ d = 6 ∨ d = 7) {s : ℝ} (hs0 : √2 / 2 < s)
    (hs1 : s < 1) : gHighDirect d s = gHigh d s := by
  rcases hd with rfl | rfl | rfl
  · exact gHighDirect_eq_gHigh_five hs0 hs1
  · exact gHighDirect_eq_gHigh_six hs0 hs1
  · exact gHighDirect_eq_gHigh_seven hs0 hs1

/-- **The lifted kernel in closed form** (`lem:R1-lift`, `k = 4`): `Φ̃_d(s) = K_d G_d(s) − 2` on
`(0, 1)` for `d ∈ {5, 6, 7}`, with `G_d = gK4 d`. -/
theorem liftPsi_eq_gK4 (hd : d = 5 ∨ d = 6 ∨ d = 7) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    liftPsi d s = K d * gK4 d s - 2 := by
  have hd5 : 5 ≤ d := by omega
  unfold gK4
  split_ifs with h
  · exact liftPsi_eq_gLow hd5 hs0 h
  · rw [liftPsi_eq_gHighDirect hd5 (not_le.1 h) hs1, gHighDirect_eq_gHigh hd (not_le.1 h) hs1]

end Sausage.Small.K4

#print axioms Sausage.Small.K4.projConst_four
#print axioms Sausage.Small.K4.psiTwo_arccos_of_le
#print axioms Sausage.Small.K4.psiTwo_arccos_of_ge
#print axioms Sausage.Small.K4.liftPsi_eq_gLow
#print axioms Sausage.Small.K4.liftPsi_eq_gHighDirect
#print axioms Sausage.Small.K4.gHighDirect_eq_gHigh
#print axioms Sausage.Small.K4.liftPsi_eq_gK4
