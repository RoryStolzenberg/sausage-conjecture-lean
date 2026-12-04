import Mathlib

/-!
# The two-cap lens formula: its derivative in one cap's threshold

For unit vectors `w_a, w_b ∈ S²` with `g = ⟨w_a, w_b⟩ = cos d` and caps `{⟨u, w_a⟩ ≥ c}`, `{⟨u, w_b⟩ ≥ c_b}`
whose boundary circles cross, the normalised area of their intersection (the lens) is
`Φ(c) = 1/2 − (c·arccos κ_ab + c_b·arccos κ_ba + arccos e)/(2π)` with
`κ_ab = (c_b − c g)/(√(1−c²) √(1−g²))`, `κ_ba = (c − c_b g)/(√(1−c_b²) √(1−g²))`,
`e = (g − c c_b)/(√(1−c²) √(1−c_b²))` (`Cert/Union3.lean` computes it).

The lens identity is proved in `Census/S2Caps.lean` by differentiating in `c`: the lens, as the measure
of `{⟨u, w_a⟩ ≥ c} ∩ cap_b`, has derivative `−arccos(κ_ab)/(2π)` by the slice formula, and so does `Φ`,
by the identity proved here: `c·(arccos κ_ab)' + c_b·(arccos κ_ba)' + (arccos e)' = 0` wherever all three
arguments lie in `(−1, 1)`. The two functions agree where the circles touch, hence everywhere on the
crossing range.
-/

namespace Sausage.Census.BonfLeaf.LensDeriv

open Real Set

/-- `κ_ab(c) = (c_b − c g)/(√(1−c²) √(1−g²))`. -/
noncomputable def kab (g cb c : ℝ) : ℝ := (cb - c * g) / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - g ^ 2))

/-- `κ_ba(c) = (c − c_b g)/(√(1−c_b²) √(1−g²))`. -/
noncomputable def kba (g cb c : ℝ) : ℝ := (c - cb * g) / (Real.sqrt (1 - cb ^ 2) * Real.sqrt (1 - g ^ 2))

/-- `e(c) = (g − c c_b)/(√(1−c²) √(1−c_b²))`. -/
noncomputable def efun (g cb c : ℝ) : ℝ := (g - c * cb) / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - cb ^ 2))

/-- The lens formula as a function of the first cap's threshold `c`. -/
noncomputable def Phi (g cb c : ℝ) : ℝ :=
  1 / 2 - (c * arccos (kab g cb c) + cb * arccos (kba g cb c) + arccos (efun g cb c)) / (2 * π)

/-- Chain rule for `arccos` at a point where the argument lies strictly inside `(−1, 1)`. -/
private lemma hasDerivAt_arccos_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : f x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => arccos (f y)) (-(1 / √(1 - f x ^ 2)) * f') x :=
  (Real.hasDerivAt_arccos h.1.ne' h.2.ne).comp x hf

/-- `d/dc √(1 − c²) = −c/√(1 − c²)` on `(−1, 1)`. -/
private lemma hasDerivAt_sqrt_one_sub_sq {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y => √(1 - y ^ 2)) (-c / √(1 - c ^ 2)) c := by
  have hpos : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr hpos
  have h := ((hasDerivAt_pow 2 c).const_sub 1).sqrt hpos.ne'
  refine h.congr_deriv ?_
  field_simp
  ring

/-- For `t ∈ (−1, 1)`, `√(1 − t²)` is positive. -/
private lemma sqrt_one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - t ^ 2) :=
  Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])

/-- If `k = n/d` with `d > 0` and `k ∈ (−1, 1)`, then `√(1 − k²)·d = √(d² − n²)`. -/
private lemma sqrt_one_sub_sq_mul {n d k : ℝ} (hd : 0 < d) (hk : k = n / d)
    (hk1 : k ∈ Ioo (-1 : ℝ) 1) : √(1 - k ^ 2) * d = √(d ^ 2 - n ^ 2) := by
  have hs := sqrt_one_sub_sq_pos hk1
  have hsq : (√(1 - k ^ 2) * d) ^ 2 = d ^ 2 - n ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith [hk1.1, hk1.2]), hk]
    field_simp
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- **The derivative identity**: on the crossing range (all three `arccos` arguments strictly inside
`(−1, 1)`), `Φ'(c) = −arccos(κ_ab(c))/(2π)`; equivalently
`c·(arccos κ_ab)'(c) + c_b·(arccos κ_ba)'(c) + (arccos e)'(c) = 0`. -/
theorem hasDerivAt_Phi {g cb c : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hc : c ∈ Ioo (-1 : ℝ) 1) (h1 : kab g cb c ∈ Ioo (-1 : ℝ) 1) (h2 : kba g cb c ∈ Ioo (-1 : ℝ) 1)
    (h3 : efun g cb c ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (Phi g cb) (-(arccos (kab g cb c)) / (2 * π)) c := by
  have hsa := sqrt_one_sub_sq_pos hc
  have hr := sqrt_one_sub_sq_pos hg
  have hsb := sqrt_one_sub_sq_pos hcb
  have hsa2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hr2 : √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := Real.sq_sqrt (by nlinarith [hg.1, hg.2])
  have hsb2 : √(1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := Real.sq_sqrt (by nlinarith [hcb.1, hcb.2])
  have hd := hasDerivAt_sqrt_one_sub_sq hc
  -- the derivatives of the three `arccos` arguments
  have hkab : HasDerivAt (kab g cb)
      ((c * cb - g) / (√(1 - c ^ 2) ^ 3 * √(1 - g ^ 2))) c := by
    have h := ((hasDerivAt_const c cb).sub ((hasDerivAt_id' c).mul_const g)).div
      (hd.mul_const (√(1 - g ^ 2))) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    simp only [Pi.sub_apply]
    rw [hsa2]
    ring
  have hkba : HasDerivAt (kba g cb) (1 / (√(1 - cb ^ 2) * √(1 - g ^ 2))) c :=
    ((hasDerivAt_id' c).sub_const (cb * g)).div_const _
  have he : HasDerivAt (efun g cb)
      ((c * g - cb) / (√(1 - c ^ 2) ^ 3 * √(1 - cb ^ 2))) c := by
    have h := ((hasDerivAt_const c g).sub ((hasDerivAt_id' c).mul_const cb)).div
      (hd.mul_const (√(1 - cb ^ 2))) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    simp only [Pi.sub_apply]
    rw [hsa2]
    ring
  have hA := hasDerivAt_arccos_comp hkab h1
  have hB := hasDerivAt_arccos_comp hkba h2
  have hE := hasDerivAt_arccos_comp he h3
  have hP := ((((hasDerivAt_id' c).mul hA).add (hB.const_mul cb)).add hE).div_const (2 * π)
    |>.const_sub (1 / 2)
  refine hP.congr_deriv ?_
  -- all three `√(1 − κ²)` are `√Q` over positive factors, `Q = 1 − g² − c² − c_b² + 2 g c c_b`
  have e1 : √(1 - kab g cb c ^ 2) * (√(1 - c ^ 2) * √(1 - g ^ 2))
      = √((√(1 - c ^ 2) * √(1 - g ^ 2)) ^ 2 - (cb - c * g) ^ 2) :=
    sqrt_one_sub_sq_mul (by positivity) rfl h1
  have e2 : √(1 - kba g cb c ^ 2) * (√(1 - cb ^ 2) * √(1 - g ^ 2))
      = √((√(1 - cb ^ 2) * √(1 - g ^ 2)) ^ 2 - (c - cb * g) ^ 2) :=
    sqrt_one_sub_sq_mul (by positivity) rfl h2
  have e3 : √(1 - efun g cb c ^ 2) * (√(1 - c ^ 2) * √(1 - cb ^ 2))
      = √((√(1 - c ^ 2) * √(1 - cb ^ 2)) ^ 2 - (g - c * cb) ^ 2) :=
    sqrt_one_sub_sq_mul (by positivity) rfl h3
  have q1 : (√(1 - c ^ 2) * √(1 - g ^ 2)) ^ 2 - (cb - c * g) ^ 2
      = 1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb := by
    rw [mul_pow, hsa2, hr2]; ring
  have q2 : (√(1 - cb ^ 2) * √(1 - g ^ 2)) ^ 2 - (c - cb * g) ^ 2
      = 1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb := by
    rw [mul_pow, hsb2, hr2]; ring
  have q3 : (√(1 - c ^ 2) * √(1 - cb ^ 2)) ^ 2 - (g - c * cb) ^ 2
      = 1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb := by
    rw [mul_pow, hsa2, hsb2]; ring
  rw [q1] at e1
  rw [q2] at e2
  rw [q3] at e3
  have hq : 0 < √(1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb) := by
    rw [← e1]; have := sqrt_one_sub_sq_pos h1; positivity
  have hs1 : √(1 - kab g cb c ^ 2) = √(1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb)
      / (√(1 - c ^ 2) * √(1 - g ^ 2)) := by
    rw [← e1]; field_simp
  have hs2 : √(1 - kba g cb c ^ 2) = √(1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb)
      / (√(1 - cb ^ 2) * √(1 - g ^ 2)) := by
    rw [← e2]; field_simp
  have hs3 : √(1 - efun g cb c ^ 2) = √(1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb)
      / (√(1 - c ^ 2) * √(1 - cb ^ 2)) := by
    rw [← e3]; field_simp
  rw [hs1, hs2, hs3]
  generalize √(1 - g ^ 2 - c ^ 2 - cb ^ 2 + 2 * g * c * cb) = q at hq ⊢
  field_simp
  linear_combination cb * hsa2

/-- `Φ` is continuous in `c` on `(−1, 1)` (the arguments of `arccos` are continuous there, and `arccos`
is continuous everywhere). -/
theorem continuousOn_Phi {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (Phi g cb) (Ioo (-1 : ℝ) 1) := by
  have hr := (sqrt_one_sub_sq_pos hg).ne'
  have hsb := (sqrt_one_sub_sq_pos hcb).ne'
  have hsq : Continuous (fun y : ℝ => √(1 - y ^ 2)) := by fun_prop
  have hkab : ContinuousOn (kab g cb) (Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).div
      (hsq.continuousOn.mul continuousOn_const)
      (fun x hx => mul_ne_zero (sqrt_one_sub_sq_pos hx).ne' hr)
  have hkba : ContinuousOn (kba g cb) (Ioo (-1 : ℝ) 1) :=
    ((continuous_id.sub continuous_const).div_const _).continuousOn
  have hef : ContinuousOn (efun g cb) (Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).div
      (hsq.continuousOn.mul continuousOn_const)
      (fun x hx => mul_ne_zero (sqrt_one_sub_sq_pos hx).ne' hsb)
  exact continuousOn_const.sub ((((continuousOn_id.mul
    (Real.continuous_arccos.comp_continuousOn hkab)).add
    (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn hkba))).add
    (Real.continuous_arccos.comp_continuousOn hef)).div_const (2 * π))

end Sausage.Census.BonfLeaf.LensDeriv
