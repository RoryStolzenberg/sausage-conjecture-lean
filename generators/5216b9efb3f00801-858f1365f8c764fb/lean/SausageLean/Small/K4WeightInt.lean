import SausageLean.Small.K4WeightLift

/-!
# The cell integral of the k = 4 slice weight in closed form

For `d ∈ {5, 6, 7}` the slice weight `w_d = wK4 d` has the elementary antiderivative `wPrim d =
(2/π)(K_d H_d − Q)` on `[0, 1]` (`SausageLean.Small.K4WeightDefs`, whose module docstring carries
the derivation), so its integral over a cell `[u, v]` of a `t`-grid is a point evaluation.

* `hasDerivAt_hLow`, `hasDerivAt_hHigh`, `hasDerivAt_qK4`: `H_d′ = G_d(t) √(1 − t²)` on each side
  of `√2/2`, and `Q′ = 2 √(1 − t²)`. With `q = √(2t² − 1)` and `r = √(1 − t²)` one has `q′ = 2t/q`,
  `r′ = −t/r` and `(arcsin(q/t))′ = 1/(q t r)`; the identities `H_d′ = G_d r` for `d = 5, 6, 7`
  hold modulo `q² = 2t² − 1`, `r² = 1 − t²` after clearing denominators.
* `continuousOn_hLow`, `continuousOn_gLow` (on `(−1, 1)`), `continuousOn_hHigh`,
  `continuousOn_gHigh` (on `[√2/2, 1]`), `continuous_qK4`.
* `hLow_half`, `hHigh_half`, `gLow_half`, `gHigh_half`: both branches take the value `1` (for
  `H_d`) and `4` (for `G_d`) at `√2/2`, so `hK4 d` and `gK4 d` equal the upper branch on all of
  `[√2/2, 1]` (`hK4_eq_hHigh`, `gK4_eq_gHigh`) and the lower one on `[0, √2/2]`.
* `integral_closed_eq`: `∫_u^v (K_d G_d − 2)(2/π)√(1 − t²) = wPrim d v − wPrim d u`, `0 ≤ u ≤ v ≤
  1`, by the fundamental theorem of calculus on each side of `√2/2`.
* `integral_wK4_eq`: the same for `∫_u^v w_d`, through `liftPsi_eq_gK4` (`lem:R1-lift`, `k = 4`).
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Small.K4

variable {d : ℕ}

/-! ### Derivatives -/

private lemma aux_kwi_hasDerivAt_r {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun t => √(1 - t ^ 2)) (-x / √(1 - x ^ 2)) x := by
  have h := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hx.ne'
  convert h using 1
  have hr : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hx
  field_simp
  ring

private lemma aux_kwi_hasDerivAt_q {x : ℝ} (hx : 0 < 2 * x ^ 2 - 1) :
    HasDerivAt (fun t => √(2 * t ^ 2 - 1)) (2 * x / √(2 * x ^ 2 - 1)) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul 2).sub_const 1).sqrt hx.ne'
  convert h using 1
  have hq : 0 < √(2 * x ^ 2 - 1) := Real.sqrt_pos.2 hx
  field_simp
  ring

/-- Facts about `q = √(2x² − 1)` and `r = √(1 − x²)` on `(√2/2, 1)`. -/
private lemma aux_kwi_facts {x : ℝ} (hx0 : √2 / 2 < x) (hx1 : x < 1) :
    0 < x ∧ 0 < 2 * x ^ 2 - 1 ∧ 0 < 1 - x ^ 2 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hxpos : 0 < x := lt_trans (by positivity) hx0
  refine ⟨hxpos, ?_, by nlinarith⟩
  nlinarith [mul_pos (sub_pos.2 hx0) (by positivity : 0 < x + √2 / 2)]

private lemma aux_kwi_hasDerivAt_asin {x : ℝ} (hx0 : √2 / 2 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => arcsin (√(2 * t ^ 2 - 1) / t))
      (1 / (√(2 * x ^ 2 - 1) * x * √(1 - x ^ 2))) x := by
  obtain ⟨hxpos, hqq, hrr⟩ := aux_kwi_facts hx0 hx1
  have hq := Real.sqrt_pos.2 hqq
  have hr := Real.sqrt_pos.2 hrr
  have hq2 : √(2 * x ^ 2 - 1) ^ 2 = 2 * x ^ 2 - 1 := Real.sq_sqrt hqq.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hlt : √(2 * x ^ 2 - 1) / x < 1 := by
    rw [div_lt_one hxpos]
    nlinarith
  have hgt : -1 < √(2 * x ^ 2 - 1) / x :=
    lt_of_lt_of_le (by norm_num) (div_nonneg hq.le hxpos.le)
  have hdiv : HasDerivAt (fun t => √(2 * t ^ 2 - 1) / t) _ x :=
    (aux_kwi_hasDerivAt_q hqq).div (hasDerivAt_id' x) hxpos.ne'
  have h := (Real.hasDerivAt_arcsin hgt.ne' hlt.ne).comp (h := fun t => √(2 * t ^ 2 - 1) / t) x hdiv
  convert h using 1
  · rfl
  have hs : √(1 - (√(2 * x ^ 2 - 1) / x) ^ 2) = √(1 - x ^ 2) / x := by
    rw [show 1 - (√(2 * x ^ 2 - 1) / x) ^ 2 = (√(1 - x ^ 2) / x) ^ 2 by
      rw [div_pow, div_pow, hq2, hr2]; field_simp; ring]
    exact Real.sqrt_sq (div_nonneg hr.le hxpos.le)
  rw [hs]
  generalize √(2 * x ^ 2 - 1) = q at *
  generalize √(1 - x ^ 2) = r at *
  have := hq.ne'
  have := hr.ne'
  have := hxpos.ne'
  field_simp
  linear_combination hq2

/-- `(hLow)′ = (1 − t²)^{−3/2} = gLow t · √(1 − t²)` on `(−1, 1)`. -/
theorem hasDerivAt_hLow {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt hLow (gLow x * √(1 - x ^ 2)) x := by
  have hrr : 0 < 1 - x ^ 2 := by nlinarith
  have hr := Real.sqrt_pos.2 hrr
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have h := (hasDerivAt_id' x).div (aux_kwi_hasDerivAt_r hrr) hr.ne'
  convert h using 1
  · funext t; rfl
  unfold gLow
  generalize √(1 - x ^ 2) = r at *
  have := hr.ne'
  have := hrr.ne'
  field_simp
  linear_combination (r^2 - x^4 + x^2) * hr2

/-- `(qK4)′ = 2 √(1 − t²)` on `(−1, 1)`. -/
theorem hasDerivAt_qK4 {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt qK4 (2 * √(1 - x ^ 2)) x := by
  have hrr : 0 < 1 - x ^ 2 := by nlinarith
  have hr := Real.sqrt_pos.2 hrr
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have h := ((hasDerivAt_id' x).mul (aux_kwi_hasDerivAt_r hrr)).add
    (Real.hasDerivAt_arcsin h1.ne' h2.ne)
  convert h using 1
  · funext t; rfl
  generalize √(1 - x ^ 2) = r at *
  have := hr.ne'
  field_simp
  linear_combination hr2

private lemma aux_kwi_hasDerivAt_hHigh_six {x : ℝ} (hx0 : √2 / 2 < x) (hx1 : x < 1) :
    HasDerivAt (hHigh 6) (gHigh 6 x * √(1 - x ^ 2)) x := by
  obtain ⟨hxpos, hqq, hrr⟩ := aux_kwi_facts hx0 hx1
  have hr := Real.sqrt_pos.2 hrr
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have h := ((((aux_kwi_hasDerivAt_r hrr).pow 3).mul
    (((hasDerivAt_pow 2 x).const_mul 7).sub_const 2)).div
    ((hasDerivAt_pow 5 x).const_mul 5) (by positivity)).const_sub (8 / 5)
  convert h using 1
  · funext t; rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [gHigh]
  generalize √(1 - x ^ 2) = r at *
  have := hr.ne'
  have := hxpos.ne'
  field_simp
  linear_combination (10 - 21*x^2) * hr2

private lemma aux_kwi_hasDerivAt_hHigh_five {x : ℝ} (hx0 : √2 / 2 < x) (hx1 : x < 1) :
    HasDerivAt (hHigh 5) (gHigh 5 x * √(1 - x ^ 2)) x := by
  obtain ⟨hxpos, hqq, hrr⟩ := aux_kwi_facts hx0 hx1
  have hq := Real.sqrt_pos.2 hqq
  have hr := Real.sqrt_pos.2 hrr
  have hq2 : √(2 * x ^ 2 - 1) ^ 2 = 2 * x ^ 2 - 1 := Real.sq_sqrt hqq.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hQ := aux_kwi_hasDerivAt_q hqq
  have hR := aux_kwi_hasDerivAt_r hrr
  have hxq : x + √(2 * x ^ 2 - 1) ≠ 0 := by positivity
  have h := ((hR.div ((hasDerivAt_id' x).add hQ) hxq).add
    (((hQ.mul hR).mul (((hasDerivAt_pow 2 x).const_mul 13).sub_const 6)).div
      ((hasDerivAt_pow 4 x).const_mul 16) (by positivity))).add
    ((aux_kwi_hasDerivAt_asin hx0 hx1).const_mul (15 / 16))
  convert h using 1
  · funext t; rfl
  simp only [Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [gHigh]
  generalize √(2 * x ^ 2 - 1) = q at *
  generalize √(1 - x ^ 2) = r at *
  have hden : 0 < 2 * x ^ 5 + (3 - x ^ 2) * q ^ 3 := by
    have : 0 ≤ (3 - x ^ 2) * q ^ 3 := mul_nonneg (by nlinarith) (pow_nonneg hq.le 3)
    positivity
  have := hq.ne'
  have := hr.ne'
  have := hxpos.ne'
  rw [div_mul_eq_mul_div, div_eq_iff (mul_pos (by positivity) hden).ne']
  have : x + q ≠ 0 := by positivity
  field_simp
  linear_combination (-52*q^5*r^2*x^4 + 204*q^5*r^2*x^2 - 144*q^5*r^2 - 26*q^5*x^6 + 90*q^5*x^4 -
    36*q^5*x^2 - 104*q^4*r^2*x^5 + 408*q^4*r^2*x^3 - 288*q^4*r^2*x - 52*q^4*x^7 + 180*q^4*x^5 -
    72*q^4*x^3 - 104*q^3*r^2*x^6 + 484*q^3*r^2*x^4 - 564*q^3*r^2*x^2 + 144*q^3*r^2 - 110*q^3*x^8 +
    422*q^3*x^6 - 288*q^3*x^4 + 36*q^3*x^2 - 32*q^2*r^2*x^7 + 560*q^2*r^2*x^5 - 840*q^2*r^2*x^3 +
    288*q^2*r^2*x - 84*q^2*x^9 + 544*q^2*x^7 - 504*q^2*x^5 + 72*q^2*x^3 - 12*q*r^2*x^8 +
    828*q*r^2*x^6 - 708*q*r^2*x^4 + 180*q*r^2*x^2 - 116*q*x^10 + 936*q*x^8 - 1088*q*x^6 +
    360*q*x^4 - 36*q*x^2 - 64*r^2*x^9 + 976*r^2*x^7 - 576*r^2*x^5 + 72*r^2*x^3 - 52*x^11 +
    1088*x^9 - 1552*x^7 + 648*x^5 - 72*x^3) * hq2 + (-168*q*x^10 + 1700*q*x^8 - 1412*q*x^6 +
    396*q*x^4 - 36*q*x^2 - 104*x^11 + 2064*x^9 - 2128*x^7 + 720*x^5 - 72*x^3) * hr2

private lemma aux_kwi_hasDerivAt_hHigh_seven {x : ℝ} (hx0 : √2 / 2 < x) (hx1 : x < 1) :
    HasDerivAt (hHigh 7) (gHigh 7 x * √(1 - x ^ 2)) x := by
  obtain ⟨hxpos, hqq, hrr⟩ := aux_kwi_facts hx0 hx1
  have hq := Real.sqrt_pos.2 hqq
  have hr := Real.sqrt_pos.2 hrr
  have hq2 : √(2 * x ^ 2 - 1) ^ 2 = 2 * x ^ 2 - 1 := Real.sq_sqrt hqq.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hQ := aux_kwi_hasDerivAt_q hqq
  have hR := aux_kwi_hasDerivAt_r hrr
  have hP : HasDerivAt (fun t => 203 * t ^ 4 - 186 * t ^ 2 + 40)
      (203 * (4 * x ^ 3) - 186 * (2 * x)) x := by
    have := (((hasDerivAt_pow 4 x).const_mul 203).sub
      ((hasDerivAt_pow 2 x).const_mul 186)).add_const 40
    convert this using 1
    norm_num
  have hxq : x + √(2 * x ^ 2 - 1) ≠ 0 := by positivity
  have h := ((hR.div ((hasDerivAt_id' x).add hQ) hxq).add
    (((hQ.mul hR).mul hP).div
      ((hasDerivAt_pow 6 x).const_mul 96) (by positivity))).add
    ((aux_kwi_hasDerivAt_asin hx0 hx1).const_mul (35 / 32))
  convert h using 1
  · funext t; rfl
  simp only [Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub]
  simp only [gHigh]
  generalize √(2 * x ^ 2 - 1) = q at *
  generalize √(1 - x ^ 2) = r at *
  have hden : 0 < 2 * x ^ 7 + (5 - 23 * x ^ 2 + 32 * x ^ 4 - 12 * x ^ 6) * q := by
    have hp : 5 - 23 * x ^ 2 + 32 * x ^ 4 - 12 * x ^ 6 = (2 * x ^ 2 - 1) ^ 2 * (5 - 3 * x ^ 2) := by
      ring
    have : 0 ≤ (5 - 23 * x ^ 2 + 32 * x ^ 4 - 12 * x ^ 6) * q :=
      mul_nonneg (hp ▸ mul_nonneg (sq_nonneg _) (by nlinarith)) hq.le
    positivity
  have := hq.ne'
  have := hr.ne'
  have := hxpos.ne'
  rw [div_mul_eq_mul_div, div_eq_iff (mul_pos (by positivity) hden).ne']
  have : x + q ≠ 0 := by positivity
  field_simp
  linear_combination (-311808*q^3*r^2*x^10 + 1402880*q^3*r^2*x^8 - 2305664*q^3*r^2*x^6 +
    1716608*q^3*r^2*x^4 - 591360*q^3*r^2*x^2 + 76800*q^3*r^2 - 155904*q^3*x^12 + 558592*q^3*x^10 -
    710464*q^3*x^8 + 420672*q^3*x^6 - 118400*q^3*x^4 + 12800*q^3*x^2 - 571648*q^2*r^2*x^11 +
    2710528*q^2*r^2*x^9 - 4580608*q^2*r^2*x^7 + 3433216*q^2*r^2*x^5 - 1182720*q^2*r^2*x^3 +
    153600*q^2*r^2*x - 285824*q^2*x^13 + 1093376*q^2*x^11 - 1415808*q^2*x^9 + 841344*q^2*x^7 -
    236800*q^2*x^5 + 25600*q^2*x^3 - 519680*q*r^2*x^12 + 2340352*q*r^2*x^10 - 3421440*q*r^2*x^8 +
    2276480*q*r^2*x^6 - 722560*q*r^2*x^4 + 89600*q*r^2*x^2 - 489472*q*x^14 + 2061312*q*x^12 -
    3036096*q*x^10 + 2157760*q*x^8 - 809472*q*x^6 + 156800*q*x^4 - 12800*q*x^2 - 593408*r^2*x^13 +
    2162432*r^2*x^11 - 2318592*r^2*x^9 + 1119744*r^2*x^7 - 262400*r^2*x^5 + 25600*r^2*x^3 -
    607104*x^15 + 2793216*x^13 - 4491264*x^11 + 3438336*x^9 - 1382144*x^7 + 288000*x^5 -
    25600*x^3) * hq2 + (-966656*q*x^14 + 3699200*q*x^12 - 4649344*q*x^10 + 2856832*q*x^8 -
    953472*q*x^6 + 169600*q*x^4 - 12800*q*x^2 - 1214208*x^15 + 4965888*x^13 - 6809856*x^11 +
    4558080*x^9 - 1644544*x^7 + 313600*x^5 - 25600*x^3) * hr2

/-- `(hHigh d)′ = gHigh d t · √(1 − t²)` on `(√2/2, 1)` for `d ∈ {5, 6, 7}`. -/
theorem hasDerivAt_hHigh (hd : d = 5 ∨ d = 6 ∨ d = 7) {x : ℝ} (hx0 : √2 / 2 < x) (hx1 : x < 1) :
    HasDerivAt (hHigh d) (gHigh d x * √(1 - x ^ 2)) x := by
  rcases hd with rfl | rfl | rfl
  · exact aux_kwi_hasDerivAt_hHigh_five hx0 hx1
  · exact aux_kwi_hasDerivAt_hHigh_six hx0 hx1
  · exact aux_kwi_hasDerivAt_hHigh_seven hx0 hx1

/-! ### Continuity -/

private lemma aux_kwi_half_lt_one : √2 / 2 < 1 := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private lemma aux_kwi_pos_of_mem {t : ℝ} (ht : t ∈ Icc (√2 / 2) 1) : 0 < t :=
  lt_of_lt_of_le (by positivity) ht.1

/-- `t ↦ t √(1 − t²) + arcsin t` is continuous. -/
theorem continuous_qK4 : Continuous qK4 := by
  unfold qK4
  fun_prop

/-- `hLow` is continuous on `(−1, 1)`. -/
theorem continuousOn_hLow : ContinuousOn hLow (Ioo (-1) 1) := by
  unfold hLow
  refine continuousOn_id.div (by fun_prop) (fun t ht => ?_)
  have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact (Real.sqrt_pos.2 this).ne'

/-- `gLow` is continuous on `(−1, 1)`. -/
theorem continuousOn_gLow : ContinuousOn gLow (Ioo (-1) 1) := by
  unfold gLow
  refine continuousOn_const.div (by fun_prop) (fun t ht => ?_)
  have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  positivity

/-- `hHigh d` is continuous on `[√2/2, 1]` for `d ∈ {5, 6, 7}`. -/
theorem continuousOn_hHigh (hd : d = 5 ∨ d = 6 ∨ d = 7) :
    ContinuousOn (hHigh d) (Icc (√2 / 2) 1) := by
  change ContinuousOn (fun t => hHigh d t) _
  rcases hd with rfl | rfl | rfl <;> simp only [hHigh] <;>
    fun_prop (disch := intro t ht; have := aux_kwi_pos_of_mem ht; positivity)

private lemma aux_kwi_den5_pos {t : ℝ} (ht : t ∈ Icc (√2 / 2) 1) :
    0 < 2 * t ^ 5 * (2 * t ^ 5 + (3 - t ^ 2) * √(2 * t ^ 2 - 1) ^ 3) := by
  have h0 := aux_kwi_pos_of_mem ht
  have : 0 ≤ (3 - t ^ 2) * √(2 * t ^ 2 - 1) ^ 3 :=
    mul_nonneg (by nlinarith [ht.2]) (pow_nonneg (Real.sqrt_nonneg _) 3)
  positivity

private lemma aux_kwi_den7_pos {t : ℝ} (ht : t ∈ Icc (√2 / 2) 1) :
    0 < 2 * t ^ 7 *
      (2 * t ^ 7 + (5 - 23 * t ^ 2 + 32 * t ^ 4 - 12 * t ^ 6) * √(2 * t ^ 2 - 1)) := by
  have h0 := aux_kwi_pos_of_mem ht
  have hp : 5 - 23 * t ^ 2 + 32 * t ^ 4 - 12 * t ^ 6 = (2 * t ^ 2 - 1) ^ 2 * (5 - 3 * t ^ 2) := by
    ring
  have : 0 ≤ (5 - 23 * t ^ 2 + 32 * t ^ 4 - 12 * t ^ 6) * √(2 * t ^ 2 - 1) :=
    mul_nonneg (hp ▸ mul_nonneg (sq_nonneg _) (by nlinarith [ht.2])) (Real.sqrt_nonneg _)
  positivity

/-- `gHigh d` is continuous on `[√2/2, 1]` for `d ∈ {5, 6, 7}`. -/
theorem continuousOn_gHigh (hd : d = 5 ∨ d = 6 ∨ d = 7) :
    ContinuousOn (gHigh d) (Icc (√2 / 2) 1) := by
  change ContinuousOn (fun t => gHigh d t) _
  rcases hd with rfl | rfl | rfl <;> simp only [gHigh]
  · exact (by fun_prop : Continuous _).continuousOn.div (by fun_prop)
      (fun t ht => (aux_kwi_den5_pos ht).ne')
  · exact (by fun_prop : Continuous _).continuousOn.div (by fun_prop)
      (fun t ht => by have := aux_kwi_pos_of_mem ht; positivity)
  · exact (by fun_prop : Continuous _).continuousOn.div (by fun_prop)
      (fun t ht => (aux_kwi_den7_pos ht).ne')

/-! ### Agreement at `√2/2` -/

private lemma aux_kwi_sq_half : (√2 / 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma aux_kwi_q_half : √(2 * (√2 / 2) ^ 2 - 1) = 0 := by
  rw [aux_kwi_sq_half]; norm_num

private lemma aux_kwi_r_half : √(1 - (√2 / 2) ^ 2) = √2 / 2 := by
  rw [show 1 - (√2 / 2) ^ 2 = (√2 / 2) ^ 2 by rw [aux_kwi_sq_half]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- `hLow (√2/2) = 1`. -/
theorem hLow_half : hLow (√2 / 2) = 1 := by
  rw [hLow, aux_kwi_r_half, div_self (by positivity)]

/-- `hHigh d (√2/2) = 1` for `d ∈ {5, 6, 7}`. -/
theorem hHigh_half (hd : d = 5 ∨ d = 6 ∨ d = 7) : hHigh d (√2 / 2) = 1 := by
  have h2 := aux_kwi_sq_half
  have hs : 0 < √2 / 2 := by positivity
  rcases hd with rfl | rfl | rfl <;>
    simp only [hHigh, aux_kwi_q_half, aux_kwi_r_half, zero_div, Real.arcsin_zero, mul_zero,
      zero_mul, add_zero]
  · exact div_self hs.ne'
  · generalize √2 / 2 = s at *
    field_simp
    linear_combination -4 * h2
  · exact div_self hs.ne'

/-- `gLow (√2/2) = 4`. -/
theorem gLow_half : gLow (√2 / 2) = 4 := by
  rw [gLow, aux_kwi_sq_half]; norm_num

/-- `gHigh d (√2/2) = 4` for `d ∈ {5, 6, 7}`. -/
theorem gHigh_half (hd : d = 5 ∨ d = 6 ∨ d = 7) : gHigh d (√2 / 2) = 4 := by
  have h2 := aux_kwi_sq_half
  have hs : 0 < √2 / 2 := by positivity
  rcases hd with rfl | rfl | rfl <;>
    simp only [gHigh, aux_kwi_q_half, zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero] <;>
    generalize √2 / 2 = s at * <;>
    field_simp
  · linear_combination (-16 * s ^ 8 - 8 * s ^ 6 - 8 * s ^ 4 + 48 * s ^ 2 - 18) * h2
  · linear_combination (-4 * s ^ 4 - 2 * s ^ 2 + 4) * h2
  · linear_combination (-16 * s ^ 12 - 8 * s ^ 10 - 288 * s ^ 8 + 968 * s ^ 6 - 928 * s ^ 4 +
      360 * s ^ 2 - 50) * h2

/-- `hK4 d = hLow` on `(−∞, √2/2]`. -/
theorem hK4_eq_hLow {t : ℝ} (ht : t ≤ √2 / 2) : hK4 d t = hLow t := ite_eq_left ht

/-- `hK4 d = hHigh d` on `[√2/2, ∞)` for `d ∈ {5, 6, 7}`. -/
theorem hK4_eq_hHigh (hd : d = 5 ∨ d = 6 ∨ d = 7) {t : ℝ} (ht : √2 / 2 ≤ t) :
    hK4 d t = hHigh d t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact ite_eq_right (not_le.2 ht)
  · rw [hK4, ite_eq_left le_rfl, hLow_half, hHigh_half hd]

/-- `gK4 d = gLow` on `(−∞, √2/2]`. -/
theorem gK4_eq_gLow {t : ℝ} (ht : t ≤ √2 / 2) : gK4 d t = gLow t := ite_eq_left ht

/-- `gK4 d = gHigh d` on `[√2/2, ∞)` for `d ∈ {5, 6, 7}`. -/
theorem gK4_eq_gHigh (hd : d = 5 ∨ d = 6 ∨ d = 7) {t : ℝ} (ht : √2 / 2 ≤ t) :
    gK4 d t = gHigh d t := by
  rcases ht.lt_or_eq with ht | rfl
  · exact ite_eq_right (not_le.2 ht)
  · rw [gK4, ite_eq_left le_rfl, gLow_half, gHigh_half hd]

/-! ### The fundamental theorem per piece -/

private lemma aux_kwi_low_eq {t : ℝ} (ht : t ≤ √2 / 2) :
    (K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2)) =
      2 / π * (K d * (gLow t * √(1 - t ^ 2)) - 2 * √(1 - t ^ 2)) := by
  rw [gK4_eq_gLow ht]; ring

private lemma aux_kwi_high_eq (hd : d = 5 ∨ d = 6 ∨ d = 7) {t : ℝ} (ht : √2 / 2 ≤ t) :
    (K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2)) =
      2 / π * (K d * (gHigh d t * √(1 - t ^ 2)) - 2 * √(1 - t ^ 2)) := by
  rw [gK4_eq_gHigh hd ht]; ring

private lemma aux_kwi_intble_low {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ √2 / 2) :
    IntervalIntegrable (fun t => (K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2))) volume u v := by
  have hv1 := hv.trans_lt aux_kwi_half_lt_one
  have hsub : Icc u v ⊆ Ioo (-1) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  have hc : ContinuousOn (fun t => 2 / π * (K d * (gLow t * √(1 - t ^ 2)) - 2 * √(1 - t ^ 2)))
      (Icc u v) :=
    continuousOn_const.mul ((continuousOn_const.mul ((continuousOn_gLow.mono hsub).mul
      (by fun_prop))).sub (by fun_prop))
  exact hc.congr (fun t ht => aux_kwi_low_eq (ht.2.trans hv))

private lemma aux_kwi_intble_high (hd : d = 5 ∨ d = 6 ∨ d = 7) {u v : ℝ} (hu : √2 / 2 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable (fun t => (K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2))) volume u v := by
  have hsub : Icc u v ⊆ Icc (√2 / 2) 1 := Icc_subset_Icc hu hv
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  have hc : ContinuousOn (fun t => 2 / π * (K d * (gHigh d t * √(1 - t ^ 2)) - 2 * √(1 - t ^ 2)))
      (Icc u v) :=
    continuousOn_const.mul ((continuousOn_const.mul (((continuousOn_gHigh hd).mono hsub).mul
      (by fun_prop))).sub (by fun_prop))
  exact hc.congr (fun t ht => aux_kwi_high_eq hd (hu.trans ht.1))

private lemma aux_kwi_integral_low {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ √2 / 2) :
    ∫ t in u..v, (K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2)) = wPrim d v - wPrim d u := by
  have hv1 := hv.trans_lt aux_kwi_half_lt_one
  have hderiv : ∀ t, -1 < t → t < 1 → HasDerivAt (fun t => 2 / π * (K d * hLow t - qK4 t))
      (2 / π * (K d * (gLow t * √(1 - t ^ 2)) - 2 * √(1 - t ^ 2))) t := fun t h1 h2 =>
    (((hasDerivAt_hLow h1 h2).const_mul (K d)).sub (hasDerivAt_qK4 h1 h2)).const_mul (2 / π)
  rw [wPrim, wPrim, hK4_eq_hLow hv, hK4_eq_hLow (huv.trans hv)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => 2 / π * (K d * hLow t - qK4 t)) huv ?_ ?_ (aux_kwi_intble_low hu huv hv)
  · intro t ht
    exact (hderiv t (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
  · intro t ht
    rw [aux_kwi_low_eq (ht.2.le.trans hv)]
    exact hderiv t (by linarith [ht.1]) (by linarith [ht.2])

private lemma aux_kwi_integral_high (hd : d = 5 ∨ d = 6 ∨ d = 7) {u v : ℝ} (hu : √2 / 2 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, (K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2)) = wPrim d v - wPrim d u := by
  rw [wPrim, wPrim, hK4_eq_hHigh hd (hu.trans huv), hK4_eq_hHigh hd hu]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => 2 / π * (K d * hHigh d t - qK4 t)) huv ?_ ?_ (aux_kwi_intble_high hd hu huv hv)
  · exact continuousOn_const.mul ((continuousOn_const.mul
      ((continuousOn_hHigh hd).mono (Icc_subset_Icc hu hv))).sub continuous_qK4.continuousOn)
  · intro t ht
    have h0 : √2 / 2 < t := lt_of_le_of_lt hu ht.1
    have h1 : t < 1 := lt_of_lt_of_le ht.2 hv
    have hm1 : -1 < t := by linarith [aux_kwi_pos_of_mem ⟨h0.le, h1.le⟩]
    rw [aux_kwi_high_eq hd h0.le]
    exact (((hasDerivAt_hHigh hd h0 h1).const_mul (K d)).sub
      (hasDerivAt_qK4 hm1 h1)).const_mul (2 / π)

/-! ### The cell integrals -/

/-- **The cell integral of the closed-form integrand**: `∫_u^v (K_d G_d(t) − 2)(2/π)√(1 − t²) dt
= wPrim d v − wPrim d u` for `0 ≤ u ≤ v ≤ 1`, `d ∈ {5, 6, 7}`, by the fundamental theorem of
calculus on each side of `√2/2`. -/
theorem integral_closed_eq (hd : d = 5 ∨ d = 6 ∨ d = 7) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) :
    ∫ t in u..v, (K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2)) = wPrim d v - wPrim d u := by
  rcases le_total v (√2 / 2) with hv' | hv'
  · exact aux_kwi_integral_low hu huv hv'
  rcases le_total (√2 / 2) u with hu' | hu'
  · exact aux_kwi_integral_high hd hu' huv hv
  rw [← intervalIntegral.integral_add_adjacent_intervals (aux_kwi_intble_low hu hu' le_rfl)
    (aux_kwi_intble_high hd le_rfl hv' hv), aux_kwi_integral_low hu hu' le_rfl,
    aux_kwi_integral_high hd le_rfl hv' hv]
  ring

/-- **The cell integral of the slice weight**: `∫_u^v w_d = wPrim d v − wPrim d u` for `0 ≤ u ≤ v
≤ 1`, `d ∈ {5, 6, 7}`. On `(u, v]` the weight `wK4 d` equals the closed-form integrand: by
`liftPsi_eq_gK4` below `1`, and at `t = 1` both vanish with `√(1 − t²)`. -/
theorem integral_wK4_eq (hd : d = 5 ∨ d = 6 ∨ d = 7) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) :
    ∫ t in u..v, wK4 d t = wPrim d v - wPrim d u := by
  rw [← integral_closed_eq hd hu huv hv]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le huv] at ht
  unfold wK4
  rcases (ht.2.trans hv).lt_or_eq with h1 | rfl
  · rw [liftPsi_eq_gK4 hd (lt_of_le_of_lt hu ht.1) h1]
  · simp

end Sausage.Small.K4

#print axioms Sausage.Small.K4.integral_closed_eq
#print axioms Sausage.Small.K4.integral_wK4_eq
