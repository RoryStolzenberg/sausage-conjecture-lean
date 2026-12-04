import SausageLean.PlanePolar

/-!
# The projection constant in codimension two

`projConst d (d + 2) = ∫_0^{π/2} cos^{d−1}φ sin φ dφ = 1/d`: the normalising constant of the
law of the orthogonal projection of a uniform point of `S^{d+1}` onto a `d`-dimensional subspace.
With it the projection is uniform on the unit ball of the subspace (Archimedes in codimension
two), the step of `thm:csikos-union` that moves the comparison of `lem:Cprime` up two dimensions.
The cases `d = 2, 3, 4` were known as `projConst_two`, `projConst_three_five`, `projConst_four`;
`projConst_five_seven` is the case `d = 5`.
-/

open Set

noncomputable section

namespace Sausage.Csikos

/-- **`projConst d (d + 2) = 1/d`** for `d ≥ 1`: the antiderivative of `cos^{d−1}φ sin φ` is
`−cos^d φ / d`. -/
theorem projConst_add_two {d : ℕ} (hd : 1 ≤ d) : projConst d (d + 2) = 1 / d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  unfold projConst
  rw [show n + 1 + 2 - (n + 1) - 1 = 1 by omega, show n + 1 - 1 = n by omega]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt
      (fun x => -(Real.cos x ^ (n + 1)) / ((n : ℝ) + 1)) (Real.cos x ^ n * Real.sin x ^ 1) x := by
    intro x _
    have h := (((Real.hasDerivAt_cos x).pow (n + 1)).neg).div_const ((n : ℝ) + 1)
    convert h using 1
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)]
  simp [Real.cos_pi_div_two]
  field_simp

/-- `projConst 5 7 = 1/5`, the census case (`d = 5`). -/
theorem projConst_five_seven : projConst 5 7 = 1 / 5 := by
  have := projConst_add_two (d := 5) (by norm_num)
  norm_num at this ⊢
  exact this

end Sausage.Csikos
