import SausageLean.Small.P55XiWeightDefs
import SausageLean.Small.K4WeightLift

/-!
# The 3-code lifts in closed form: `liftProf 3 5 φ = psi3C, psip3C, win3C` on `(0, 1]`

The derivation is `Small/P55XiWeightDefs.lean`'s header: `liftProf 3 5 φ s =
3 s^{−3} ∫_0^s φ(arccos y) y² dy` (the substitution `y = s cos θ` in the polar weight
`cos²θ sin θ`, `projConst 3 5 = 1/3`), then each profile integrated piece by piece in `y`.

The proof stays in `θ`: on a band `θ ∈ [arccos(b/s), arccos(a/s)]` (so `y = s cos θ ∈ [a, b]`)
where the profile is `g(y)` and `G′(y) = g(y) y²`, the integrand `g(s cos θ) cos²θ sin θ` is the
`θ`-derivative of `−G(s cos θ)/s³`, so the band contributes `(G(b) − G(a))/s³` (`aux_xwl_band`).
The three `y`-antiderivatives are `A y³/3 − (B/3) y³(1 − y²)^{−3/2}` (`csc` branch, profile
`A − B(1 − y²)^{−5/2}`), `A y³/3 + (B/2) y^{−2}` (`sec` branch, profile `A − B y^{−5}`) and
`A y³/3` (constant profile `A`).
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Small.P55

/-! ### Helpers on `w₂ ∘ arccos` and the constants (the same proofs as for the `j = 4` lift) -/

private lemma aux_xwl_den_pos (x : ℝ) :
    0 < max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases le_or_gt (Real.cos x) 0 with h | h
  · exact lt_max_of_lt_right (lt_max_of_lt_right (lt_min one_pos (by linarith)))
  · exact lt_max_of_lt_left h

private lemma aux_xwl_one_sub_cos_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    1 - Real.cos x ≤ Real.sin x := by
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x, Real.cos_le_one x,
    mul_nonneg hs (sub_nonneg.2 (Real.sin_le_one x)),
    mul_nonneg hc (sub_nonneg.2 (Real.cos_le_one x))]

private lemma aux_xwl_wRad_two_eq {x : ℝ} (h0 : 0 ≤ x) (hπ : x ≤ π) :
    wRad 2 x = 1 / max (Real.cos x) (max (Real.sin x) (min 1 (1 - Real.cos x))) := by
  rcases lt_or_ge x (π / 2) with hx | hx
  · have hm : min 1 (1 - Real.cos x) ≤ Real.sin x :=
      (min_le_right _ _).trans (aux_xwl_one_sub_cos_le_sin h0 hx.le)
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

private lemma aux_xwl_wKernel_arccos (d : ℕ) (y : ℝ) :
    wKernel d 2 (Real.arccos y) = (1 / max (Real.cos (Real.arccos y))
      (max (Real.sin (Real.arccos y)) (min 1 (1 - Real.cos (Real.arccos y))))) ^ d := by
  rw [wKernel, aux_xwl_wRad_two_eq (Real.arccos_nonneg y) (Real.arccos_le_pi y)]

private lemma aux_xwl_continuous_wKernel_arccos (d : ℕ) :
    Continuous fun y : ℝ => wKernel d 2 (Real.arccos y) := by
  simp_rw [aux_xwl_wKernel_arccos]
  refine Continuous.pow (continuous_const.div ?_ fun y => (aux_xwl_den_pos _).ne') d
  fun_prop

/-- Where `√2/2 ≤ y ≤ 1`, `w₂ = sec` at `arccos y`, so `wKernel d 2 (arccos y) = (1/y)^d`. -/
private lemma aux_xwl_wKernel_sec (d : ℕ) {y : ℝ} (hy : √2 / 2 ≤ y) (hy1 : y ≤ 1) :
    wKernel d 2 (Real.arccos y) = (1 / y) ^ d := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hx : Real.arccos y ≤ π / 4 := by
    have := Real.arccos_le_arccos (Real.cos_pi_div_four ▸ hy)
    rwa [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at this
  rw [wKernel, wRad_two_eq_sec (Real.arccos_nonneg y) hx,
    Real.cos_arccos (by linarith) hy1]

/-- Where `0 ≤ y ≤ √2/2`, `w₂ = csc` at `arccos y`, so `wKernel d 2 (arccos y) = (1 − y²)^{−d/2}`
(both sides `1` at `y = 0`). -/
private lemma aux_xwl_wKernel_csc (d : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √2 / 2) :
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

private lemma aux_xwl_c5 : cM ^ 5 = 8 / 15 := by
  unfold cM
  rw [show (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private lemma aux_xwl_c0 : 0 < cM := by unfold cM; positivity

private lemma aux_xwl_c1 : cM < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 5
  rw [one_pow, aux_xwl_c5] at this
  norm_num at this

/-- `c² > 1/2`, i.e. `c > √2/2`: otherwise `c⁵ ≤ 1/4 < 8/15`. -/
private lemma aux_xwl_c_sq : 1 / 2 < cM ^ 2 := by
  have h0 := aux_xwl_c0
  by_contra h
  replace h := not_lt.1 h
  have h4 : cM ^ 4 ≤ 1 / 4 := by nlinarith
  have hc1 : cM ≤ 1 := aux_xwl_c1.le
  have : cM ^ 5 ≤ 1 / 4 := by
    calc cM ^ 5 = cM * cM ^ 4 := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hc1 h4 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [aux_xwl_c5]

private lemma aux_xwl_sig : sigM = 1 - cM ^ 2 := rfl

private lemma aux_xwl_sig0 : 0 < sigM := by
  rw [aux_xwl_sig]; nlinarith [aux_xwl_c0, aux_xwl_c1]

private lemma aux_xwl_sig_half : sigM < 1 / 2 := by
  rw [aux_xwl_sig]; linarith [aux_xwl_c_sq]

private lemma aux_xwl_le_half {y : ℝ} (h : y ^ 2 ≤ 1 / 2) : y ≤ √2 / 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma aux_xwl_half_le {y : ℝ} (h0 : 0 ≤ y) (h : 1 / 2 ≤ y ^ 2) : √2 / 2 ≤ y := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- `t^{−5/2} = (1/√t)⁵`. -/
private lemma aux_xwl_rpow_five {t : ℝ} (ht : 0 < t) : t ^ (-(5 : ℝ) / 2) = (1 / √t) ^ 5 := by
  rw [one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div,
    ← Real.rpow_neg ht.le]
  congr 1; push_cast; ring

/-- `t^{−3/2} = (1/√t)³`. -/
private lemma aux_xwl_rpow_three {t : ℝ} (ht : 0 < t) : t ^ (-(3 : ℝ) / 2) = (1 / √t) ^ 3 := by
  rw [one_div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div,
    ← Real.rpow_neg ht.le]
  congr 1; push_cast; ring

/-- `2 − K/r⁵ ≥ 0` for `r ≥ c` (`K = 16/15 = 2c⁵`). -/
private lemma aux_xwl_two_sub_nonneg {r : ℝ} (hc : cM ≤ r) : 0 ≤ 2 - 16 / 15 * (1 / r) ^ 5 := by
  have hr : 0 < r := aux_xwl_c0.trans_le hc
  have h5 : cM ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ aux_xwl_c0.le hc 5
  rw [one_div_pow, sub_nonneg, mul_one_div, div_le_iff₀ (by positivity)]
  linarith [aux_xwl_c5]

/-- `2 − K/r⁵ ≤ 0` for `0 < r ≤ c`. -/
private lemma aux_xwl_two_sub_nonpos {r : ℝ} (hr : 0 < r) (hc : r ≤ cM) :
    2 - 16 / 15 * (1 / r) ^ 5 ≤ 0 := by
  have h5 : r ^ 5 ≤ cM ^ 5 := pow_le_pow_left₀ hr.le hc 5
  rw [one_div_pow, sub_nonpos, mul_one_div, le_div_iff₀ (by positivity)]
  linarith [aux_xwl_c5]

/-- `√σ ≤ c` (`σ < 1/2 < c²`). -/
private lemma aux_xwl_sq_le_c : √sigM ≤ cM :=
  calc √sigM ≤ √(cM ^ 2) := Real.sqrt_le_sqrt (by linarith [aux_xwl_sig_half, aux_xwl_c_sq])
    _ = cM := Real.sqrt_sq aux_xwl_c0.le

/-- `√σ ≤ √2/2`. -/
private lemma aux_xwl_sq_le_half : √sigM ≤ √2 / 2 :=
  aux_xwl_le_half (by rw [Real.sq_sqrt aux_xwl_sig0.le]; linarith [aux_xwl_sig_half])

/-- `√2/2 ≤ c`. -/
private lemma aux_xwl_half_le_c : √2 / 2 ≤ cM := aux_xwl_half_le aux_xwl_c0.le aux_xwl_c_sq.le

/-! ### The profiles at `arccos y` -/

/-- `ψ(arccos y)`, continuous in `y`. -/
private def pM (y : ℝ) : ℝ := 2 - 16 / 15 * wKernel 5 2 (arccos y)

/-- `ψ₊(arccos y)`. -/
private def pP (y : ℝ) : ℝ := max (pM y) 0

/-- The window profile at `arccos y`, written continuously in `y`: `1[β ≤ x₋] ψ(β) = ψ(arccos
(max y c))` (`ψ(x₋) = 0`) and `max(β, π/2 − x₋) = arccos(min y s₋)`. -/
private def pW (y : ℝ) : ℝ :=
  3 / 2 * ((2 - 16 / 15) + pM (max y cM)) -
    3 / 4 * (16 / 15 * wKernel 5 2 (arccos (min y √sigM)) - 16 / 15)

private lemma aux_xwl_continuous_pM : Continuous pM :=
  continuous_const.sub (continuous_const.mul (aux_xwl_continuous_wKernel_arccos 5))

private lemma aux_xwl_continuous_pP : Continuous pP :=
  aux_xwl_continuous_pM.max continuous_const

private lemma aux_xwl_continuous_pW : Continuous pW := by
  unfold pW
  have h1 : Continuous fun y : ℝ => pM (max y cM) :=
    aux_xwl_continuous_pM.comp (continuous_id.max continuous_const)
  have h2 : Continuous fun y : ℝ => wKernel 5 2 (arccos (min y √sigM)) :=
    (aux_xwl_continuous_wKernel_arccos 5).comp (continuous_id.min continuous_const)
  exact (continuous_const.mul (continuous_const.add h1)).sub
    (continuous_const.mul ((continuous_const.mul h2).sub continuous_const))

/-- `x₋ = arccos c` at `d = 5`. -/
private lemma aux_xwl_xMinus : xMinus 5 = arccos cM := by
  unfold xMinus cM
  rw [Sausage.Cert.K_five]
  norm_num

/-- `π/2 − x₋ = arccos s₋`: `cos(π/2 − x₋) = sin x₋ = √(1 − c²)`. -/
private lemma aux_xwl_half_pi_sub_xMinus : π / 2 - xMinus 5 = arccos √sigM := by
  have hx0 := arccos_nonneg cM
  have hx1 : arccos cM ≤ π / 2 := arccos_le_pi_div_two.2 aux_xwl_c0.le
  rw [aux_xwl_xMinus, ← arccos_cos (x := π / 2 - arccos cM) (by linarith) (by linarith),
    cos_pi_div_two_sub, sin_arccos]
  rfl

private lemma aux_xwl_profM_eq {y : ℝ} (hy : 0 < y) :
    profM 5 (arccos y) = pM y := by
  unfold profM psiW pM
  simp only [arccos_lt_pi_div_two.2 hy, ↓reduceIte]
  rw [Sausage.Cert.K_five]

private lemma aux_xwl_profP_eq {y : ℝ} (hy : 0 < y) :
    profP 5 (arccos y) = pP y := by
  unfold profP psiW pP pM
  simp only [arccos_lt_pi_div_two.2 hy, ↓reduceIte]
  rw [Sausage.Cert.K_five]

/-- `ψ(x₋) = 0`: `K w₂(x₋) = K/c⁵ = 2`. -/
private lemma aux_xwl_pM_c : pM cM = 0 := by
  unfold pM
  rw [aux_xwl_wKernel_sec 5 aux_xwl_half_le_c aux_xwl_c1.le, one_div_pow, aux_xwl_c5]
  norm_num

/-- `K w₂(π/2 − x₋) = K/c⁵ = 2`. -/
private lemma aux_xwl_wK_sq : 16 / 15 * wKernel 5 2 (arccos √sigM) = 2 := by
  have hc0 := aux_xwl_c0
  rw [aux_xwl_wKernel_csc 5 (Real.sqrt_nonneg _) aux_xwl_sq_le_half,
    Real.sq_sqrt aux_xwl_sig0.le, show -((5 : ℕ) : ℝ) / 2 = -(5 : ℝ) / 2 by norm_num,
    show 1 - sigM = cM ^ 2 by rw [aux_xwl_sig]; ring, aux_xwl_rpow_five (by positivity),
    Real.sqrt_sq hc0.le, one_div_pow, aux_xwl_c5]
  norm_num

private lemma aux_xwl_profXiWin_eq {y : ℝ} (hy : 0 < y) :
    profXiWin 5 (arccos y) = pW y := by
  unfold profXiWin pW
  simp only [arccos_lt_pi_div_two.2 hy, ↓reduceIte]
  rw [Sausage.Cert.K_five, aux_xwl_half_pi_sub_xMinus]
  have hind : (if arccos y ≤ xMinus 5 then psiW 5 (arccos y) else 0) = pM (max y cM) := by
    rw [aux_xwl_xMinus]
    rcases le_or_gt cM y with h | h
    · simp only [arccos_le_arccos h, ↓reduceIte]
      rw [max_eq_left h]
      unfold psiW pM
      rw [Sausage.Cert.K_five]
    · simp only [not_le.2 (arccos_lt_arccos (by linarith) h aux_xwl_c1.le), ↓reduceIte]
      rw [max_eq_right h.le, aux_xwl_pM_c]
  have hmax : max (arccos y) (arccos √sigM) = arccos (min y √sigM) := by
    rcases le_total y √sigM with h | h
    · rw [min_eq_left h, max_eq_left (arccos_le_arccos h)]
    · rw [min_eq_right h, max_eq_right (arccos_le_arccos h)]
  rw [hind, hmax]

/-! ### The band values of the profiles -/

private lemma aux_xwl_pM_csc {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √2 / 2) :
    pM y = 2 - 16 / 15 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2) := by
  unfold pM
  rw [aux_xwl_wKernel_csc 5 hy0 hy, show -((5 : ℕ) : ℝ) / 2 = -(5 : ℝ) / 2 by norm_num]

private lemma aux_xwl_pM_sec {y : ℝ} (hy : √2 / 2 ≤ y) (hy1 : y ≤ 1) :
    pM y = 2 - 16 / 15 * (1 / y) ^ 5 := by
  unfold pM
  rw [aux_xwl_wKernel_sec 5 hy hy1]

private lemma aux_xwl_pP_csc {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √sigM) :
    pP y = 2 - 16 / 15 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2) := by
  have hyh : y ≤ √2 / 2 := hy.trans aux_xwl_sq_le_half
  have hy2 : y ^ 2 ≤ sigM := by
    have := pow_le_pow_left₀ hy0 hy 2
    rwa [Real.sq_sqrt aux_xwl_sig0.le] at this
  unfold pP
  rw [aux_xwl_pM_csc hy0 hyh]
  apply max_eq_left
  have ht : 0 < 1 - y ^ 2 := by linarith [aux_xwl_sig_half]
  rw [aux_xwl_rpow_five ht]
  apply aux_xwl_two_sub_nonneg
  calc cM = √(cM ^ 2) := (Real.sqrt_sq aux_xwl_c0.le).symm
    _ ≤ √(1 - y ^ 2) := Real.sqrt_le_sqrt (by rw [aux_xwl_sig] at hy2; linarith)

private lemma aux_xwl_pP_sec {y : ℝ} (hy : cM ≤ y) (hy1 : y ≤ 1) :
    pP y = 2 - 16 / 15 * (1 / y) ^ 5 := by
  unfold pP
  rw [aux_xwl_pM_sec (aux_xwl_half_le_c.trans hy) hy1]
  exact max_eq_left (aux_xwl_two_sub_nonneg hy)

private lemma aux_xwl_pP_zero {y : ℝ} (hy0 : √sigM ≤ y) (hy1 : y ≤ cM) : pP y = 0 := by
  have hs0 := aux_xwl_sig0
  have hy0' : 0 < y := (Real.sqrt_pos.2 hs0).trans_le hy0
  have hyy : sigM ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy0 2
    rwa [Real.sq_sqrt hs0.le] at this
  unfold pP
  apply max_eq_right
  rcases le_total y (√2 / 2) with h | h
  · have ht : 0 < 1 - y ^ 2 := by nlinarith [aux_xwl_c1]
    rw [aux_xwl_pM_csc hy0'.le h, aux_xwl_rpow_five ht]
    apply aux_xwl_two_sub_nonpos (Real.sqrt_pos.2 ht)
    calc √(1 - y ^ 2) ≤ √(cM ^ 2) :=
          Real.sqrt_le_sqrt (by rw [aux_xwl_sig] at hyy; linarith)
      _ = cM := Real.sqrt_sq aux_xwl_c0.le
  · rw [aux_xwl_pM_sec h (hy1.trans aux_xwl_c1.le)]
    exact aux_xwl_two_sub_nonpos hy0' hy1

private lemma aux_xwl_pW_csc {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √sigM) :
    pW y = (3 - 3 * (16 / 15) / 4) - 3 * (16 / 15) / 4 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2) := by
  unfold pW
  rw [max_eq_right (hy.trans aux_xwl_sq_le_c), aux_xwl_pM_c, min_eq_left hy,
    aux_xwl_wKernel_csc 5 hy0 (hy.trans aux_xwl_sq_le_half),
    show -((5 : ℕ) : ℝ) / 2 = -(5 : ℝ) / 2 by norm_num]
  ring

private lemma aux_xwl_pW_mid {y : ℝ} (hy0 : √sigM ≤ y) (hy : y ≤ cM) :
    pW y = 3 / 4 * (2 - 16 / 15) := by
  unfold pW
  rw [max_eq_right hy, aux_xwl_pM_c, min_eq_right hy0, aux_xwl_wK_sq]
  ring

private lemma aux_xwl_pW_sec {y : ℝ} (hy : cM ≤ y) (hy1 : y ≤ 1) :
    pW y = (3 / 4 * (2 - 16 / 15) + 3) - 3 / 2 * (16 / 15) * (1 / y) ^ 5 := by
  unfold pW
  rw [max_eq_left hy, aux_xwl_pM_sec (aux_xwl_half_le_c.trans hy) hy1,
    min_eq_right (aux_xwl_sq_le_c.trans hy), aux_xwl_wK_sq]
  ring

/-! ### The reduction to `θ ∈ [0, π/2]` -/

/-- `B_{3,5} = ∫_0^{π/2} cos²θ sin θ dθ = 1/3`. -/
private lemma aux_xwl_projConst : projConst 3 5 = 1 / 3 := by
  unfold projConst
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun x => -(cos x ^ 3 / 3))
      (cos x ^ (3 - 1) * sin x ^ (5 - 3 - 1)) x := by
    intro x _
    have h := (((hasDerivAt_cos x).pow 3).div_const (3 : ℝ)).neg
    refine h.congr_deriv ?_
    simp only [show (3 : ℕ) - 1 = 2 from rfl, show (5 : ℕ) - 3 - 1 = 1 from rfl, pow_one]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_cos.pow _).mul (continuous_sin.pow _)).intervalIntegrable _ _)]
  simp only [cos_pi_div_two, cos_zero]
  norm_num

/-- `liftProf 3 5 φ s = 3 ∫_0^{π/2} Φ(s cos θ) cos²θ sin θ dθ` when `φ(arccos y) = Φ(y)` on
`(0, 1]` (the endpoint `θ = π/2` has weight `0`). -/
private lemma aux_xwl_lift_eq {φ Φ : ℝ → ℝ} (h : ∀ y, 0 < y → y ≤ 1 → φ (arccos y) = Φ y)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    liftProf 3 5 φ s = 3 * ∫ θ in (0 : ℝ)..(π / 2), Φ (cos θ * s) * (cos θ ^ 2 * sin θ) := by
  have hcongr : EqOn (fun θ => φ (arccos (cos θ * s)) * (cos θ ^ (3 - 1) * sin θ ^ (5 - 3 - 1)))
      (fun θ => Φ (cos θ * s) * (cos θ ^ 2 * sin θ)) (uIcc 0 (π / 2)) := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [pi_pos])] at hθ
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    simp only [show (3 : ℕ) - 1 = 2 from rfl, show (5 : ℕ) - 3 - 1 = 1 from rfl, pow_one]
    rcases hc.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [h _ (mul_pos hpos hs0) (by nlinarith [cos_le_one θ])]
  unfold liftProf
  rw [intervalIntegral.integral_congr hcongr, aux_xwl_projConst]
  ring

/-- `[0, π/2] = [arccos(s/s), arccos(0/s)]`. -/
private lemma aux_xwl_full (F : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ θ in (0 : ℝ)..(π / 2), F θ = ∫ θ in (arccos (s / s))..(arccos (0 / s)), F θ := by
  rw [div_self hs.ne', zero_div, arccos_one, arccos_zero]

/-- **One band.** On `θ ∈ [arccos(b/s), arccos(a/s)]`, i.e. `y = s cos θ ∈ [a, b]`, a profile
`Φ = g` with `G′ = g y²` integrates to `(G(b) − G(a))/s³`. -/
private lemma aux_xwl_band {Φ g G : ℝ → ℝ} {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ s) (hcont : Continuous fun θ => Φ (cos θ * s) * (cos θ ^ 2 * sin θ))
    (heq : ∀ y ∈ Icc a b, Φ y = g y) (hG : ∀ y ∈ Icc a b, HasDerivAt G (g y * y ^ 2) y) :
    ∫ θ in (arccos (b / s))..(arccos (a / s)), Φ (cos θ * s) * (cos θ ^ 2 * sin θ) =
      (G b - G a) / s ^ 3 := by
  have hb1 : b / s ≤ 1 := (div_le_one hs).2 hb
  have ha0 : 0 ≤ a / s := div_nonneg ha hs.le
  have hab' : a / s ≤ b / s := div_le_div_of_nonneg_right hab hs.le
  have hle : arccos (b / s) ≤ arccos (a / s) := arccos_le_arccos hab'
  have hcb : cos (arccos (b / s)) = b / s := cos_arccos (by linarith) hb1
  have hca : cos (arccos (a / s)) = a / s := cos_arccos (by linarith) (hab'.trans hb1)
  have hband : ∀ θ ∈ Icc (arccos (b / s)) (arccos (a / s)), cos θ * s ∈ Icc a b := by
    intro θ hθ
    have h1 := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _)
      (hθ.2.trans (arccos_le_pi _)) hθ.1
    have h2 := cos_le_cos_of_nonneg_of_le_pi ((arccos_nonneg _).trans hθ.1)
      (arccos_le_pi _) hθ.2
    rw [hcb] at h1
    rw [hca] at h2
    constructor
    · calc a = a / s * s := by field_simp
        _ ≤ cos θ * s := mul_le_mul_of_nonneg_right h2 hs.le
    · calc cos θ * s ≤ b / s * s := mul_le_mul_of_nonneg_right h1 hs.le
        _ = b := by field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => -G (cos θ * s) / s ^ 3)
    (fun x hx => ?_) (hcont.intervalIntegrable _ _)]
  · simp only [hcb, hca]
    rw [div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
    ring
  · rw [uIcc_of_le hle] at hx
    have hy := hband x hx
    have hd := (((hG _ hy).comp x ((hasDerivAt_cos x).mul_const s)).neg).div_const (s ^ 3)
    refine hd.congr_deriv ?_
    rw [heq _ hy]
    field_simp

/-! ### The antiderivatives in `y` -/

/-- `(y³(1 − y²)^{−3/2})′ = 3y²(1 − y²)^{−5/2}`. -/
private lemma aux_xwl_hasDerivAt_csc {y : ℝ} (hy : y ^ 2 < 1) :
    HasDerivAt (fun y => y ^ 3 * (1 - y ^ 2) ^ (-(3 : ℝ) / 2))
      (3 * ((1 - y ^ 2) ^ (-(5 : ℝ) / 2) * y ^ 2)) y := by
  have hB : 0 < 1 - y ^ 2 := by linarith
  have hBd : HasDerivAt (fun y => 1 - y ^ 2) (-((2 : ℕ) * y ^ (2 - 1))) y :=
    (hasDerivAt_pow 2 y).const_sub 1
  have h := (hasDerivAt_pow 3 y).mul (hBd.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hB.ne'))
  refine h.congr_deriv ?_
  have hX : (1 - y ^ 2) ^ (-(3 : ℝ) / 2 - 1) = (1 - y ^ 2) ^ (-(5 : ℝ) / 2) := by norm_num
  have hY : (1 - y ^ 2) ^ (-(3 : ℝ) / 2) = (1 - y ^ 2) ^ (-(5 : ℝ) / 2) * (1 - y ^ 2) := by
    rw [← Real.rpow_add_one hB.ne']; norm_num
  rw [hX, hY]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The `csc`-branch antiderivative `A y³/3 − (B/3) y³(1 − y²)^{−3/2}`. -/
private def Gcsc (A B y : ℝ) : ℝ := A * y ^ 3 / 3 - B / 3 * (y ^ 3 * (1 - y ^ 2) ^ (-(3 : ℝ) / 2))

/-- The `sec`-branch antiderivative `A y³/3 + (B/2) y^{−2}`. -/
private def Gsec (A B y : ℝ) : ℝ := A * y ^ 3 / 3 + B / 2 * (y ^ 2)⁻¹

/-- The constant-profile antiderivative `A y³/3`. -/
private def Gcon (A y : ℝ) : ℝ := A * y ^ 3 / 3

private lemma aux_xwl_Gcsc (A B : ℝ) {y : ℝ} (hy : y ^ 2 < 1) :
    HasDerivAt (Gcsc A B) ((A - B * (1 - y ^ 2) ^ (-(5 : ℝ) / 2)) * y ^ 2) y := by
  have h := (((hasDerivAt_pow 3 y).const_mul A).div_const 3).sub
    ((aux_xwl_hasDerivAt_csc hy).const_mul (B / 3))
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

private lemma aux_xwl_Gsec (A B : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (Gsec A B) ((A - B * (1 / y) ^ 5) * y ^ 2) y := by
  have h := (((hasDerivAt_pow 3 y).const_mul A).div_const 3).add
    (((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy)).const_mul (B / 2))
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private lemma aux_xwl_Gcon (A y : ℝ) : HasDerivAt (Gcon A) (A * y ^ 2) y := by
  have h := ((hasDerivAt_pow 3 y).const_mul A).div_const 3
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

/-- `y ≤ √2/2 → y² < 1`. -/
private lemma aux_xwl_sq_lt_one {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ √2 / 2) : y ^ 2 < 1 := by
  have h := pow_le_pow_left₀ hy0 hy 2
  have : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

/-! ### Values of the antiderivatives at the switch points -/

private lemma aux_xwl_Gcsc_zero (A B : ℝ) : Gcsc A B 0 = 0 := by unfold Gcsc; simp

/-- For `y² < 1`, `y³(1 − y²)^{−3/2} = y³/√(1 − y²)³`. -/
private lemma aux_xwl_Gcsc_eq (A B : ℝ) {y : ℝ} (hy : y ^ 2 < 1) :
    Gcsc A B y = A * y ^ 3 / 3 - B / 3 * (y ^ 3 / √(1 - y ^ 2) ^ 3) := by
  unfold Gcsc
  rw [aux_xwl_rpow_three (by linarith), one_div_pow, mul_one_div]

/-- At `y = √2/2`: `1 − y² = y²`, so `y³(1 − y²)^{−3/2} = 1`. -/
private lemma aux_xwl_Gcsc_half (A B : ℝ) :
    Gcsc A B (√2 / 2) = A * (√2 / 2) ^ 3 / 3 - B / 3 := by
  have hh : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpos : 0 < √2 / 2 := by positivity
  unfold Gcsc
  rw [show 1 - (√2 / 2) ^ 2 = (√2 / 2) ^ 2 by rw [hh]; norm_num,
    aux_xwl_rpow_three (by positivity), Real.sqrt_sq hpos.le, one_div_pow, mul_one_div,
    div_self (by positivity), mul_one]

/-- `s₋³ = σ s₋`. -/
private lemma aux_xwl_sq3 : √sigM ^ 3 = sigM * √sigM := by
  rw [pow_succ, Real.sq_sqrt aux_xwl_sig0.le]

/-- At `y = s₋`: `1 − y² = c²`, so `y³(1 − y²)^{−3/2} = σ s₋/c³`. -/
private lemma aux_xwl_Gcsc_sq (A B : ℝ) :
    Gcsc A B √sigM = A * (sigM * √sigM) / 3 - B / 3 * (sigM * √sigM / cM ^ 3) := by
  have hc0 := aux_xwl_c0
  unfold Gcsc
  rw [Real.sq_sqrt aux_xwl_sig0.le, show 1 - sigM = cM ^ 2 by rw [aux_xwl_sig]; ring,
    aux_xwl_rpow_three (by positivity), Real.sqrt_sq hc0.le, aux_xwl_sq3, one_div_pow,
    mul_one_div]

/-! ### The three lifts -/

/-- The lift of `ψ` at `j = 3`, `d = 5`, in closed form. -/
theorem liftProf_profM_three {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    liftProf 3 5 (profM 5) s = psi3C s := by
  have hc : Continuous fun θ => pM (cos θ * s) * (cos θ ^ 2 * sin θ) :=
    (aux_xwl_continuous_pM.comp (by fun_prop)).mul (by fun_prop)
  rw [aux_xwl_lift_eq (fun y hy _ => aux_xwl_profM_eq hy) hs0 hs1,
    aux_xwl_full _ hs0]
  unfold psi3C
  have hpos : (0 : ℝ) < √2 / 2 := by positivity
  rcases le_or_gt s (√2 / 2) with hh | hh
  · simp only [hh, ↓reduceIte]
    rw [aux_xwl_band (g := fun y => 2 - 16 / 15 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2))
      (G := Gcsc 2 (16 / 15)) hs0 le_rfl hs0.le le_rfl hc
      (fun y hy => aux_xwl_pM_csc hy.1 (hy.2.trans hh))
      (fun y hy => aux_xwl_Gcsc 2 (16 / 15) (aux_xwl_sq_lt_one hy.1 (hy.2.trans hh))),
      aux_xwl_Gcsc_zero, aux_xwl_Gcsc_eq _ _ (aux_xwl_sq_lt_one hs0.le hh)]
    have ht : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by linarith [aux_xwl_sq_lt_one hs0.le hh])
    field_simp
    ring
  · simp only [not_le.2 hh, ↓reduceIte]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := arccos ((√2 / 2) / s))
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      aux_xwl_band (g := fun y => 2 - 16 / 15 * (1 / y) ^ 5) (G := Gsec 2 (16 / 15)) hs0
      hpos.le hh.le le_rfl hc (fun y hy => aux_xwl_pM_sec hy.1 (hy.2.trans hs1))
      (fun y hy => aux_xwl_Gsec 2 (16 / 15) (hpos.trans_le hy.1).ne'),
      aux_xwl_band (g := fun y => 2 - 16 / 15 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2))
      (G := Gcsc 2 (16 / 15)) hs0 le_rfl hpos.le hh.le hc
      (fun y hy => aux_xwl_pM_csc hy.1 hy.2)
      (fun y hy => aux_xwl_Gcsc 2 (16 / 15) (aux_xwl_sq_lt_one hy.1 hy.2)),
      aux_xwl_Gcsc_zero, aux_xwl_Gcsc_half]
    have hh2 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    unfold Gsec
    rw [hh2]
    field_simp
    ring

/-- The lift of `ψ₊` at `j = 3`, `d = 5`, in closed form. -/
theorem liftProf_profP_three {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    liftProf 3 5 (profP 5) s = psip3C s := by
  have hc : Continuous fun θ => pP (cos θ * s) * (cos θ ^ 2 * sin θ) :=
    (aux_xwl_continuous_pP.comp (by fun_prop)).mul (by fun_prop)
  have hc0 := aux_xwl_c0
  have hσ0 := aux_xwl_sig0
  have hq0 : 0 < √sigM := Real.sqrt_pos.2 hσ0
  have hK : (16 / 15 : ℝ) = 2 * cM ^ 5 := by rw [aux_xwl_c5]; norm_num
  have hs0' := hs0.ne'
  have hc0' := hc0.ne'
  rw [aux_xwl_lift_eq (fun y hy _ => aux_xwl_profP_eq hy) hs0 hs1,
    aux_xwl_full _ hs0]
  unfold psip3C
  -- the `csc` band `[0, min(s, s₋)]`
  have hlow : ∀ {b : ℝ}, 0 ≤ b → b ≤ √sigM → b ≤ s →
      ∫ θ in (arccos (b / s))..(arccos (0 / s)), pP (cos θ * s) * (cos θ ^ 2 * sin θ) =
        (Gcsc 2 (16 / 15) b - Gcsc 2 (16 / 15) 0) / s ^ 3 := fun {b} hb0 hb hbs => by
    exact aux_xwl_band (g := fun y => 2 - 16 / 15 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2)) hs0 le_rfl
        hb0 hbs hc (fun y hy => aux_xwl_pP_csc hy.1 (hy.2.trans hb))
        (fun y hy => aux_xwl_Gcsc 2 (16 / 15)
          (aux_xwl_sq_lt_one hy.1 ((hy.2.trans hb).trans aux_xwl_sq_le_half)))
  rcases le_or_gt s √sigM with h1 | h1
  · simp only [h1, ↓reduceIte]
    rw [hlow hs0.le h1 le_rfl, aux_xwl_Gcsc_zero,
      aux_xwl_Gcsc_eq _ _ (aux_xwl_sq_lt_one hs0.le (h1.trans aux_xwl_sq_le_half))]
    have ht : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2
      (by linarith [aux_xwl_sq_lt_one hs0.le (h1.trans aux_xwl_sq_le_half)])
    field_simp
    ring
  simp only [not_le.2 h1, ↓reduceIte]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := arccos (√sigM / s))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hlow hq0.le le_rfl h1.le, aux_xwl_Gcsc_zero, aux_xwl_Gcsc_sq]
  have hzero : ∀ {b : ℝ}, √sigM ≤ b → b ≤ cM → b ≤ s →
      ∫ θ in (arccos (b / s))..(arccos (√sigM / s)), pP (cos θ * s) * (cos θ ^ 2 * sin θ) =
        (Gcon 0 b - Gcon 0 √sigM) / s ^ 3 := fun {b} hb hbc hbs =>
    aux_xwl_band (g := fun _ => 0) hs0 hq0.le hb hbs hc
      (fun y hy => aux_xwl_pP_zero hy.1 (hy.2.trans hbc)) (fun y _ => aux_xwl_Gcon 0 y)
  rcases le_or_gt s cM with h2 | h2
  · simp only [h2, ↓reduceIte]
    rw [hzero h1.le h2 le_rfl]
    set r := √sigM with hr
    unfold Gcon
    rw [hK, aux_xwl_sig]
    field_simp
    ring
  simp only [not_le.2 h2, ↓reduceIte]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := arccos (cM / s))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hzero aux_xwl_sq_le_c le_rfl h2.le,
    aux_xwl_band (g := fun y => 2 - 16 / 15 * (1 / y) ^ 5) (G := Gsec 2 (16 / 15)) hs0
    hc0.le h2.le le_rfl hc (fun y hy => aux_xwl_pP_sec hy.1 (hy.2.trans hs1))
    (fun y hy => aux_xwl_Gsec 2 (16 / 15) (hc0.trans_le hy.1).ne')]
  set r := √sigM with hr
  unfold Gcon Gsec
  rw [hK, aux_xwl_sig]
  field_simp
  ring

/-- The lift of the window profile at `j = 3`, `d = 5`, in closed form. -/
theorem liftProf_profXiWin_three {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    liftProf 3 5 (profXiWin 5) s = win3C s := by
  have hc : Continuous fun θ => pW (cos θ * s) * (cos θ ^ 2 * sin θ) :=
    (aux_xwl_continuous_pW.comp (by fun_prop)).mul (by fun_prop)
  have hc0 := aux_xwl_c0
  have hσ0 := aux_xwl_sig0
  have hq0 : 0 < √sigM := Real.sqrt_pos.2 hσ0
  have hK : (16 / 15 : ℝ) = 2 * cM ^ 5 := by rw [aux_xwl_c5]; norm_num
  have hs0' := hs0.ne'
  have hc0' := hc0.ne'
  rw [aux_xwl_lift_eq (fun y hy _ => aux_xwl_profXiWin_eq hy) hs0 hs1,
    aux_xwl_full _ hs0]
  unfold win3C
  have hlow : ∀ {b : ℝ}, 0 ≤ b → b ≤ √sigM → b ≤ s →
      ∫ θ in (arccos (b / s))..(arccos (0 / s)), pW (cos θ * s) * (cos θ ^ 2 * sin θ) =
        (Gcsc (3 - 3 * (16 / 15) / 4) (3 * (16 / 15) / 4) b -
          Gcsc (3 - 3 * (16 / 15) / 4) (3 * (16 / 15) / 4) 0) / s ^ 3 := fun {b} hb0 hb hbs => by
    exact aux_xwl_band
        (g := fun y =>
          (3 - 3 * (16 / 15) / 4) - 3 * (16 / 15) / 4 * (1 - y ^ 2) ^ (-(5 : ℝ) / 2))
        hs0 le_rfl hb0 hbs hc (fun y hy => aux_xwl_pW_csc hy.1 (hy.2.trans hb))
        (fun y hy => aux_xwl_Gcsc _ _
          (aux_xwl_sq_lt_one hy.1 ((hy.2.trans hb).trans aux_xwl_sq_le_half)))
  rcases le_or_gt s √sigM with h1 | h1
  · simp only [h1, ↓reduceIte]
    rw [hlow hs0.le h1 le_rfl, aux_xwl_Gcsc_zero,
      aux_xwl_Gcsc_eq _ _ (aux_xwl_sq_lt_one hs0.le (h1.trans aux_xwl_sq_le_half))]
    have ht : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2
      (by linarith [aux_xwl_sq_lt_one hs0.le (h1.trans aux_xwl_sq_le_half)])
    field_simp
    ring
  simp only [not_le.2 h1, ↓reduceIte]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := arccos (√sigM / s))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hlow hq0.le le_rfl h1.le, aux_xwl_Gcsc_zero, aux_xwl_Gcsc_sq]
  have hmid : ∀ {b : ℝ}, √sigM ≤ b → b ≤ cM → b ≤ s →
      ∫ θ in (arccos (b / s))..(arccos (√sigM / s)), pW (cos θ * s) * (cos θ ^ 2 * sin θ) =
        (Gcon (3 / 4 * (2 - 16 / 15)) b - Gcon (3 / 4 * (2 - 16 / 15)) √sigM) / s ^ 3 :=
    fun {b} hb hbc hbs =>
    aux_xwl_band (g := fun _ => 3 / 4 * (2 - 16 / 15)) hs0 hq0.le hb hbs hc
      (fun y hy => aux_xwl_pW_mid hy.1 (hy.2.trans hbc)) (fun y _ => aux_xwl_Gcon _ y)
  rcases le_or_gt s cM with h2 | h2
  · simp only [h2, ↓reduceIte]
    rw [hmid h1.le h2 le_rfl]
    unfold Gcon
    rw [aux_xwl_sq3]
    set r := √sigM with hr
    rw [hK, aux_xwl_sig]
    field_simp
    ring
  simp only [not_le.2 h2, ↓reduceIte]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := arccos (cM / s))
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hmid aux_xwl_sq_le_c le_rfl h2.le,
    aux_xwl_band (g := fun y => (3 / 4 * (2 - 16 / 15) + 3) - 3 / 2 * (16 / 15) * (1 / y) ^ 5)
    (G := Gsec (3 / 4 * (2 - 16 / 15) + 3) (3 / 2 * (16 / 15))) hs0
    hc0.le h2.le le_rfl hc (fun y hy => aux_xwl_pW_sec hy.1 (hy.2.trans hs1))
    (fun y hy => aux_xwl_Gsec _ _ (hc0.trans_le hy.1).ne')]
  unfold Gcon Gsec
  rw [aux_xwl_sq3]
  set r := √sigM with hr
  rw [hK, aux_xwl_sig]
  field_simp
  ring

end Sausage.Small.P55
