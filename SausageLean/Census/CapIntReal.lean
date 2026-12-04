import Mathlib

/-!
# The exact cap integral of the integrated census leaf, in closed form

Over a panel `P = [t_a, t_b] × [u_a, u_b]` of the census slicing, with weights `dλ₅ = (3/4) sin³ t dt` and
`dλ₄ = (2/π) sin² u du`, the threshold `τ(t, u) = ((α − B1 cos t)/sin t − B2 cos u)/(N2 sin u)` integrates
in closed form: `τ · sin³ t · sin² u = ((α − B1 cos t) sin² t − B2 cos u sin³ t) sin u / N2`, an identity
that holds for EVERY `t, u` (where `sin t = 0` or `sin u = 0`, both sides are `0` under `x / 0 = 0`), and
each factor has an elementary antiderivative: `∫ (α − B1 cos t) sin² t dt = α (t − sin t cos t)/2 −
B1 sin³ t/3`, `∫ sin³ t dt = −cos t + cos³ t/3`, `∫ sin u du = −cos u`, `∫ cos u sin u du = sin² u/2`.
With `C₄(t) = (t − sin t cos t)/π` and `C₅(t) = (2 − 3 cos t + cos³ t)/4`:

`∫∫_P τ dλ₄ dλ₅ = [ (cos u_a − cos u_b)·((3/4) α ΔC₄ − B1 Δsin³/(2π)) − B2 ΔC₅ (sin² u_b − sin² u_a)/π ] / N2`.

No hypothesis is needed: for `N2 = 0` both sides vanish.
-/

namespace Sausage.Census.BonfLeaf.CapIntReal

open Real

/-- The slice threshold `τ(t, u)`. -/
noncomputable def tauFun (α B1 B2 N2 t u : ℝ) : ℝ :=
  ((α - B1 * cos t) / sin t - B2 * cos u) / (N2 * sin u)

/-- `C₄(t) = (t − sin t cos t)/π`, the `S³` cap measure at the grid angles. -/
noncomputable def C4 (t : ℝ) : ℝ := (t - sin t * cos t) / π

/-- `C₅(t) = (2 − 3 cos t + cos³ t)/4`, the `S⁴` cap measure at the grid angles. -/
noncomputable def C5 (t : ℝ) : ℝ := (2 - 3 * cos t + cos t ^ 3) / 4

/-- The closed form of the panel integral of `τ`. -/
noncomputable def capIntClosed (α B1 B2 N2 ta tb ua ub : ℝ) : ℝ :=
  ((cos ua - cos ub) * ((3 / 4) * α * (C4 tb - C4 ta) - B1 * (sin tb ^ 3 - sin ta ^ 3) / (2 * π))
    - B2 * (C5 tb - C5 ta) * (sin ub ^ 2 - sin ua ^ 2) / π) / N2

/-- The pointwise identity behind the closed form, valid for all `t, u` (both sides are `0` at a pole). -/
theorem tauFun_mul_weights (α B1 B2 N2 t u : ℝ) :
    tauFun α B1 B2 N2 t u * sin t ^ 3 * sin u ^ 2 =
      ((α - B1 * cos t) * sin t ^ 2 - B2 * cos u * sin t ^ 3) * sin u / N2 := by
  unfold tauFun
  by_cases ht : sin t = 0
  · simp [ht]
  by_cases hu : sin u = 0
  · simp [hu]
  by_cases hN : N2 = 0
  · simp [hN]
  field_simp

/-- `∫_{u_a}^{u_b} cos u sin u du = (sin² u_b − sin² u_a)/2`. -/
private lemma integral_cos_mul_sin (a b : ℝ) :
    ∫ u in a..b, cos u * sin u = (sin b ^ 2 - sin a ^ 2) / 2 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => sin y ^ 2 / 2) (cos x * sin x) x := by
    intro x _
    have h := ((hasDerivAt_sin x).pow 2).div_const 2
    convert h using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_cos.mul continuous_sin).intervalIntegrable _ _)]
  ring

/-- `∫ (α − B1 cos t) sin² t dt = α (t − sin t cos t)/2 − B1 sin³ t / 3`. -/
private lemma integral_A (α B1 a b : ℝ) :
    ∫ t in a..b, (α - B1 * cos t) * sin t ^ 2 =
      (α * ((b - sin b * cos b) - (a - sin a * cos a)) / 2 - B1 * (sin b ^ 3 - sin a ^ 3) / 3) := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun y => α * (y - sin y * cos y) / 2 - B1 * sin y ^ 3 / 3)
      ((α - B1 * cos x) * sin x ^ 2) x := by
    intro x _
    have h := ((((hasDerivAt_id x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).const_mul
      α).div_const 2).sub ((((hasDerivAt_sin x).pow 3).const_mul B1).div_const 3)
    convert h using 1
    · rfl
    · norm_num
      linear_combination (α / 2) * sin_sq_add_cos_sq x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub (continuous_const.mul continuous_cos)).mul
      (continuous_sin.pow 2)).intervalIntegrable _ _)]
  ring

/-- The inner (`u`) integral of the census panel, in closed form, for each fixed `t`. -/
private lemma inner_eq (α B1 B2 N2 t ua ub : ℝ) :
    (∫ u in ua..ub, tauFun α B1 B2 N2 t u * ((2 / π) * sin u ^ 2)) * ((3 / 4) * sin t ^ 3) =
      3 / (2 * π) / N2 * ((cos ua - cos ub) * ((α - B1 * cos t) * sin t ^ 2) -
        (B2 * (sin ub ^ 2 - sin ua ^ 2) / 2) * sin t ^ 3) := by
  rw [← intervalIntegral.integral_mul_const]
  have hpt : ∀ u, tauFun α B1 B2 N2 t u * ((2 / π) * sin u ^ 2) * ((3 / 4) * sin t ^ 3) =
      3 / (2 * π) / N2 * (((α - B1 * cos t) * sin t ^ 2) * sin u -
        (B2 * sin t ^ 3) * (cos u * sin u)) := by
    intro u
    calc _ = 3 / (2 * π) * (tauFun α B1 B2 N2 t u * sin t ^ 3 * sin u ^ 2) := by ring
      _ = _ := by rw [tauFun_mul_weights]; ring
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
    integral_cos_mul_sin]
  ring

/-- `∫_{t_a}^{t_b} ∫_{u_a}^{u_b} τ(t, u) (2/π) sin² u du · (3/4) sin³ t dt = capIntClosed`. -/
theorem capInt_closed_form (α B1 B2 N2 ta tb ua ub : ℝ) :
    ∫ t in ta..tb, (∫ u in ua..ub, tauFun α B1 B2 N2 t u * ((2 / π) * sin u ^ 2)) *
      ((3 / 4) * sin t ^ 3) = capIntClosed α B1 B2 N2 ta tb ua ub := by
  simp only [inner_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_A,
    integral_sin_pow_three]
  unfold capIntClosed C4 C5
  ring

/-- The weights are the derivatives of `C₅` and `C₄`: `∫_{t_a}^{t_b} (3/4) sin³ = ΔC₅`. -/
theorem integral_weight5 (ta tb : ℝ) : ∫ t in ta..tb, (3 / 4) * sin t ^ 3 = C5 tb - C5 ta := by
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_three]
  unfold C5
  ring

theorem integral_weight4 (ua ub : ℝ) : ∫ u in ua..ub, (2 / π) * sin u ^ 2 = C4 ub - C4 ua := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  unfold C4
  ring

end Sausage.Census.BonfLeaf.CapIntReal
