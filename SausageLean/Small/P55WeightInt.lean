import SausageLean.Small.P55WeightLift
import SausageLean.Small.K4WeightInt

/-!
# The cell integral of `uPsi = ψ̃₊ · dens₄` in closed form

On `(0, 1)`, `uPsi t = ψ̃₊(t) (2/π) √(1 − t²)` with `ψ̃₊ = psipC` algebraic
(`liftProf_profP_five`, `sliceDens_four`), so `uPsi` has an elementary antiderivative `uPrim` on
`[0, 1]` with `uPrim 0 = 0`, and its integral over a cell `[a, b]` is a point evaluation. Write
`K = 16/15 = 2c⁵`, `c = (8/15)^{1/5}`, `σ = 1 − c²`, `s₋ = √σ`, `r = √(1 − t²)`,
`q₂ = √(t² − σ)`, `q₁ = √(t² − c²)`; then `0 < s₋ < √2/2 < c < 1`.

* `[0, s₋]`: `uPrimLow t = (2/π)(t r + arcsin t − K t/r)` (`= −wPrim 5 t`).
* `[s₋, c]`: `uPrimMid t = (2/π) G(t)`,
  `G = t r + arcsin t − q₂ r (2t² − σ)/(2t²) + D − (A₁ + π/2)/2 + a₂ (A₂ + π/2)`,
  `A₁ = arcsin((2t² − 1 − σ)/(1 − σ))`, `A₂ = arcsin(((1 + σ)t² − 2σ)/((1 − σ)t²))`,
  `a₂ = σ^{3/2}(5 − 3σ)/4`. The term `D = K(P − t)/r`, `P = q₂((4 − 3σ)t² − σ)/(4c³t²)`, is the
  sum of three terms of the term-by-term antiderivative that each diverge like `(1 − t)^{−1/2}`;
  `uDterm` writes it free of the cancellation at `t = 1`,
  `D = −σc² r L(t²)/(2t²(q₂((4 − 3σ)t² − σ) + 4c³t³))`,
  `L(v) = (24 − 39σ + 16σ²)v² − σ(9 − 7σ)v + σ²`, from `P² − t² = −σ r² L(t²)/(16c⁶t⁴)`.
* `[c, 1]`: `uPrimHigh t = (2/π)(G(t) + G₁(t))`,
  `G₁ = q₁ r (8t⁴ − (7c² + 3c⁴)t² + 6c⁴)/(8t⁴) + (B₁ + π/2)/2 − b₂ (B₂ + π/2)`,
  `B₁ = arcsin((2t² − 1 − c²)/(1 − c²))`, `B₂ = arcsin(((1 + c²)t² − 2c²)/(σt²))`,
  `b₂ = c(8 + 4σ + 3σ²)/16`.

In `v = t²` the arcsin arguments are increasing, `−1` at `v = σ` (resp. `c²`) and `1` at `v = 1`,
and `A₁′ = 2t/(q₂ r)`, `A₂′ = 2√σ/(t q₂ r)`, `B₁′ = 2t/(q₁ r)`, `B₂′ = 2c/(t q₁ r)`.

* `hasDerivAt_uPrimLow`, `hasDerivAt_uPrimMid`, `hasDerivAt_uPrimHigh`: on each open piece the
  derivative is the matching branch of `psipC` times `(2/π) r`. The identities `G′ = psipMid · r`
  on `(s₋, 1)` and `G₁′ = (psipHigh − psipMid) r` on `(c, 1)` hold modulo `q₂² = t² − σ`,
  `q₁² = t² − c²`, `r² = 1 − t²`, `(√σ)² = σ`, `σ = 1 − c²` and `c⁵ = 8/15` after clearing
  denominators; on `(s₋, 1)` `psipMid` is first written in its uncancelled form
  `2 − 3u + u³ − (3K/2)(α + β − u(α + βu²)/c³)`, `u = q₂/t`, `α = 1/(1 − t²)`,
  `β = (3t² − 1)/(3(1 − t²)²)`.
* `uPrimLow_eq_uPrimMid`, `uGone_c`: the pieces agree at `s₋` (`D(s₋) = −K s₋/c`,
  `A₁(s₋) = A₂(s₋) = −π/2`) and at `c` (`G₁(c) = 0`); `uPrim` is continuous at `1` because `D`
  and the `q r` terms are.
* `integral_psipC_eq`: `∫_a^b psipC(t)(2/π)√(1 − t²) dt = uPrim b − uPrim a` for
  `0 ≤ a ≤ b ≤ 1`, by the fundamental theorem of calculus on each piece.
* `integral_uPsi_eq`: the same for `∫_a^b uPsi` (`lem:R1-lift`, `k = 4`).
-/

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Sausage.Small.P55

/-! ### The antiderivative -/

/-- `U` on `[0, s₋]`: `(2/π)(t r + arcsin t − K t/r)`, `r = √(1 − t²)`. -/
def uPrimLow (t : ℝ) : ℝ :=
  2 / π * (t * √(1 - t ^ 2) + arcsin t - 16 / 15 * (t / √(1 - t ^ 2)))

/-- `D(t) = K(P − t)/r` in the form free of cancellation at `t = 1`:
`−σc² r L(t²)/(2t²(q₂((4 − 3σ)t² − σ) + 4c³t³))`. -/
def uDterm (t : ℝ) : ℝ :=
  -(sigM * cM ^ 2 * √(1 - t ^ 2) *
      ((24 - 39 * sigM + 16 * sigM ^ 2) * t ^ 4 - sigM * (9 - 7 * sigM) * t ^ 2 + sigM ^ 2)) /
    (2 * t ^ 2 * (√(t ^ 2 - sigM) * ((4 - 3 * sigM) * t ^ 2 - sigM) + 4 * cM ^ 3 * t ^ 3))

/-- `G(t)`, an antiderivative of `psipMid(t) √(1 − t²)` on `(s₋, 1)`, continuous on `[s₋, 1]`. -/
def uGmid (t : ℝ) : ℝ :=
  t * √(1 - t ^ 2) + arcsin t -
      √(t ^ 2 - sigM) * √(1 - t ^ 2) * (2 * t ^ 2 - sigM) / (2 * t ^ 2) + uDterm t -
    (arcsin ((2 * t ^ 2 - 1 - sigM) / (1 - sigM)) + π / 2) / 2 +
    sigM * √sigM * (5 - 3 * sigM) / 4 *
      (arcsin (((1 + sigM) * t ^ 2 - 2 * sigM) / ((1 - sigM) * t ^ 2)) + π / 2)

/-- `G₁(t)`, an antiderivative of `(psipHigh − psipMid)(t) √(1 − t²)` on `(c, 1)`, continuous on
`[c, 1]`, with `G₁(c) = 0`. -/
def uGone (t : ℝ) : ℝ :=
  √(t ^ 2 - cM ^ 2) * √(1 - t ^ 2) *
        (8 * t ^ 4 - (7 * cM ^ 2 + 3 * cM ^ 4) * t ^ 2 + 6 * cM ^ 4) / (8 * t ^ 4) +
      (arcsin ((2 * t ^ 2 - 1 - cM ^ 2) / (1 - cM ^ 2)) + π / 2) / 2 -
    cM * (8 + 4 * sigM + 3 * sigM ^ 2) / 16 *
      (arcsin (((1 + cM ^ 2) * t ^ 2 - 2 * cM ^ 2) / (sigM * t ^ 2)) + π / 2)

/-- `U` on `[s₋, c]`: `(2/π) G(t)`. -/
def uPrimMid (t : ℝ) : ℝ := 2 / π * uGmid t

/-- `U` on `[c, 1]`: `(2/π)(G(t) + G₁(t))`. -/
def uPrimHigh (t : ℝ) : ℝ := 2 / π * (uGmid t + uGone t)

/-- **The antiderivative `U` of `uPsi`** on `[0, 1]`, `U(0) = 0`. -/
def uPrim (t : ℝ) : ℝ :=
  if t ≤ √sigM then uPrimLow t else if t ≤ cM then uPrimMid t else uPrimHigh t

/-! ### The constants `c = (8/15)^{1/5}`, `σ = 1 − c²`, `s₋ = √σ` -/

private lemma aux_pwi_c5 : cM ^ 5 = 8 / 15 := by
  unfold cM
  rw [show (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private lemma aux_pwi_c0 : 0 < cM := by unfold cM; positivity

private lemma aux_pwi_c1 : cM < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 5
  rw [one_pow, aux_pwi_c5] at this
  norm_num at this

/-- `c² > 1/2`: otherwise `c⁵ ≤ 1/4 < 8/15`. -/
private lemma aux_pwi_c_sq : 1 / 2 < cM ^ 2 := by
  have h0 := aux_pwi_c0
  by_contra h
  replace h := not_lt.1 h
  have h4 : cM ^ 4 ≤ 1 / 4 := by nlinarith
  have hc1 : cM ≤ 1 := aux_pwi_c1.le
  have : cM ^ 5 ≤ 1 / 4 := by
    calc cM ^ 5 = cM * cM ^ 4 := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hc1 h4 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [aux_pwi_c5]

private lemma aux_pwi_sig : sigM = 1 - cM ^ 2 := rfl

private lemma aux_pwi_sig0 : 0 < sigM := by
  rw [aux_pwi_sig]; nlinarith [aux_pwi_c0, aux_pwi_c1]

private lemma aux_pwi_sig_half : sigM < 1 / 2 := by
  rw [aux_pwi_sig]; linarith [aux_pwi_c_sq]

private lemma aux_pwi_s0 : 0 < √sigM := Real.sqrt_pos.2 aux_pwi_sig0

private lemma aux_pwi_s2 : √sigM ^ 2 = sigM := Real.sq_sqrt aux_pwi_sig0.le

/-- `s₋ < c`, from `σ < 1/2 < c²`. -/
private lemma aux_pwi_s_lt_c : √sigM < cM :=
  calc √sigM < √(cM ^ 2) :=
        Real.sqrt_lt_sqrt aux_pwi_sig0.le (by linarith [aux_pwi_sig_half, aux_pwi_c_sq])
    _ = cM := Real.sqrt_sq aux_pwi_c0.le

private lemma aux_pwi_s_lt_one : √sigM < 1 := aux_pwi_s_lt_c.trans aux_pwi_c1

private lemma aux_pwi_pos_of_ge {t : ℝ} (ht : √sigM ≤ t) : 0 < t := aux_pwi_s0.trans_le ht

private lemma aux_pwi_sig_le_sq {t : ℝ} (ht : √sigM ≤ t) : sigM ≤ t ^ 2 := by
  have := pow_le_pow_left₀ aux_pwi_s0.le ht 2
  rwa [aux_pwi_s2] at this

/-- On `(s₋, 1)`: `0 < t`, `σ < t² < 1`. -/
private lemma aux_pwi_mid_facts {x : ℝ} (h1 : √sigM < x) (h2 : x < 1) :
    0 < x ∧ sigM < x ^ 2 ∧ x ^ 2 < 1 := by
  have hx0 : 0 < x := aux_pwi_s0.trans h1
  refine ⟨hx0, ?_, by nlinarith⟩
  have := pow_lt_pow_left₀ h1 aux_pwi_s0.le two_ne_zero
  rwa [aux_pwi_s2] at this

/-! ### Derivatives of the building blocks -/

private lemma aux_pwi_hasDerivAt_r {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt (fun t => √(1 - t ^ 2)) (-x / √(1 - x ^ 2)) x := by
  have h := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hx.ne'
  convert h using 1
  have hr : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hx
  field_simp
  ring

private lemma aux_pwi_hasDerivAt_q {κ x : ℝ} (hx : 0 < x ^ 2 - κ) :
    HasDerivAt (fun t => √(t ^ 2 - κ)) (x / √(x ^ 2 - κ)) x := by
  have h := ((hasDerivAt_pow 2 x).sub_const κ).sqrt hx.ne'
  convert h using 1
  have hq : 0 < √(x ^ 2 - κ) := Real.sqrt_pos.2 hx
  field_simp
  ring

/-- `(arcsin((2t² − 1 − κ)/(1 − κ)))′ = 2t/(√(t² − κ) √(1 − t²))` for `κ < t² < 1`. -/
private lemma aux_pwi_hasDerivAt_asin1 {κ x : ℝ} (hx0 : κ < x ^ 2) (hx1 : x ^ 2 < 1) :
    HasDerivAt (fun t => arcsin ((2 * t ^ 2 - 1 - κ) / (1 - κ)))
      (2 * x / (√(x ^ 2 - κ) * √(1 - x ^ 2))) x := by
  have hk : 0 < 1 - κ := by linarith
  have hqq : 0 < x ^ 2 - κ := by linarith
  have hrr : 0 < 1 - x ^ 2 := by linarith
  have hq := Real.sqrt_pos.2 hqq
  have hr := Real.sqrt_pos.2 hrr
  have hq2 : √(x ^ 2 - κ) ^ 2 = x ^ 2 - κ := Real.sq_sqrt hqq.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hlt : (2 * x ^ 2 - 1 - κ) / (1 - κ) < 1 := by rw [div_lt_one hk]; linarith
  have hgt : -1 < (2 * x ^ 2 - 1 - κ) / (1 - κ) := by rw [lt_div_iff₀ hk]; linarith
  have hz := ((((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).sub_const (1 : ℝ)).sub_const κ).div_const
    (1 - κ)
  have h := (Real.hasDerivAt_arcsin hgt.ne' hlt.ne).comp
    (h := fun t => (2 * t ^ 2 - 1 - κ) / (1 - κ)) x hz
  refine h.congr_deriv ?_
  have hs : √(1 - ((2 * x ^ 2 - 1 - κ) / (1 - κ)) ^ 2) =
      2 * √(x ^ 2 - κ) * √(1 - x ^ 2) / (1 - κ) := by
    rw [show 1 - ((2 * x ^ 2 - 1 - κ) / (1 - κ)) ^ 2 =
        (2 * √(x ^ 2 - κ) * √(1 - x ^ 2) / (1 - κ)) ^ 2 by
      simp only [div_pow, mul_pow, hq2, hr2]; field_simp; ring]
    exact Real.sqrt_sq (div_nonneg (by positivity) hk.le)
  rw [hs]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have := hq.ne'
  have := hr.ne'
  have := hk.ne'
  field_simp

/-- `(arcsin(((1 + κ)t² − 2κ)/((1 − κ)t²)))′ = 2√κ/(t √(t² − κ) √(1 − t²))` for `0 < κ < t² < 1`,
`t > 0`. -/
private lemma aux_pwi_hasDerivAt_asin2 {κ x : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1) (hx : 0 < x)
    (hx0 : κ < x ^ 2) (hx1 : x ^ 2 < 1) :
    HasDerivAt (fun t => arcsin (((1 + κ) * t ^ 2 - 2 * κ) / ((1 - κ) * t ^ 2)))
      (2 * √κ / (x * √(x ^ 2 - κ) * √(1 - x ^ 2))) x := by
  obtain ⟨k, hk0, rfl⟩ : ∃ k, 0 < k ∧ κ = k ^ 2 :=
    ⟨√κ, Real.sqrt_pos.2 hκ0, (Real.sq_sqrt hκ0.le).symm⟩
  rw [Real.sqrt_sq hk0.le]
  have hk : 0 < 1 - k ^ 2 := by linarith
  have hqq : 0 < x ^ 2 - k ^ 2 := by linarith
  have hrr : 0 < 1 - x ^ 2 := by linarith
  have hq := Real.sqrt_pos.2 hqq
  have hr := Real.sqrt_pos.2 hrr
  have hq2 : √(x ^ 2 - k ^ 2) ^ 2 = x ^ 2 - k ^ 2 := Real.sq_sqrt hqq.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hd : 0 < (1 - k ^ 2) * x ^ 2 := mul_pos hk (pow_pos hx 2)
  have hlt : ((1 + k ^ 2) * x ^ 2 - 2 * k ^ 2) / ((1 - k ^ 2) * x ^ 2) < 1 := by
    rw [div_lt_one hd]; nlinarith [mul_pos (pow_pos hk0 2) hrr]
  have hgt : -1 < ((1 + k ^ 2) * x ^ 2 - 2 * k ^ 2) / ((1 - k ^ 2) * x ^ 2) := by
    rw [lt_div_iff₀ hd]; nlinarith
  have hz := (((hasDerivAt_pow 2 x).const_mul (1 + k ^ 2)).sub_const (2 * k ^ 2)).div
    ((hasDerivAt_pow 2 x).const_mul (1 - k ^ 2)) hd.ne'
  have h := (Real.hasDerivAt_arcsin hgt.ne' hlt.ne).comp
    (h := fun t => ((1 + k ^ 2) * t ^ 2 - 2 * k ^ 2) / ((1 - k ^ 2) * t ^ 2)) x hz
  refine h.congr_deriv ?_
  have hs : √(1 - (((1 + k ^ 2) * x ^ 2 - 2 * k ^ 2) / ((1 - k ^ 2) * x ^ 2)) ^ 2) =
      2 * k * √(x ^ 2 - k ^ 2) * √(1 - x ^ 2) / ((1 - k ^ 2) * x ^ 2) := by
    rw [show 1 - (((1 + k ^ 2) * x ^ 2 - 2 * k ^ 2) / ((1 - k ^ 2) * x ^ 2)) ^ 2 =
        (2 * k * √(x ^ 2 - k ^ 2) * √(1 - x ^ 2) / ((1 - k ^ 2) * x ^ 2)) ^ 2 by
      simp only [div_pow, mul_pow, hq2, hr2]; field_simp; ring]
    exact Real.sqrt_sq (div_nonneg (by positivity) hd.le)
  rw [hs]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have := hq.ne'
  have := hr.ne'
  have := hk.ne'
  have := hx.ne'
  have := hk0.ne'
  field_simp
  ring

/-! ### The uncancelled forms on `(s₋, 1)` -/

/-- On `(s₋, 1)`, `D = K(P − t)/r`. -/
private lemma aux_pwi_uDterm_eq {x : ℝ} (h1 : √sigM < x) (h2 : x < 1) :
    uDterm x = 16 / 15 * ((√(x ^ 2 - sigM) * ((4 - 3 * sigM) * x ^ 2 - sigM) /
      (4 * cM ^ 3 * x ^ 2) - x) / √(1 - x ^ 2)) := by
  obtain ⟨hx0, hσx, hx1⟩ := aux_pwi_mid_facts h1 h2
  have hσ0 := aux_pwi_sig0
  have hσh := aux_pwi_sig_half
  have hc0 := aux_pwi_c0
  have hc5 := aux_pwi_c5
  have hsig := aux_pwi_sig
  have hqq : 0 < x ^ 2 - sigM := by linarith
  have hrr : 0 < 1 - x ^ 2 := by linarith
  have hq := Real.sqrt_pos.2 hqq
  have hr := Real.sqrt_pos.2 hrr
  have hq2 : √(x ^ 2 - sigM) ^ 2 = x ^ 2 - sigM := Real.sq_sqrt hqq.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hM : 0 < (4 - 3 * sigM) * x ^ 2 - sigM := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 4 - 3 * sigM) hqq,
      mul_pos hσ0 (by linarith : (0 : ℝ) < 1 - sigM)]
  have hden : 0 < √(x ^ 2 - sigM) * ((4 - 3 * sigM) * x ^ 2 - sigM) + 4 * cM ^ 3 * x ^ 3 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hq.le hM.le) (by positivity)
  unfold uDterm
  rw [div_eq_iff (mul_pos (by positivity) hden).ne']
  generalize √(x ^ 2 - sigM) = q at *
  generalize √(1 - x ^ 2) = r at *
  have := hq.ne'
  have := hr.ne'
  have := hx0.ne'
  have := hc0.ne'
  linear_combination (norm := skip) ((-960*cM^5*sigM^3*x^6 - 420*cM^5*sigM^3*x^4 -
    60*cM^5*sigM^3*x^2 + 2340*cM^5*sigM^2*x^6 + 540*cM^5*sigM^2*x^4 -
    1440*cM^5*sigM*x^6) * hr2 + (-288*sigM^2*x^6 - 192*sigM^2*x^4 - 32*sigM^2*x^2 +
    768*sigM*x^6 + 256*sigM*x^4 - 512*x^6) * hq2 + (960*cM^9*x^8 - 540*cM^9*x^6 - 360*cM^9*x^4 -
    60*cM^9*x^2 - 960*cM^7*sigM*x^8 + 540*cM^7*sigM*x^6 + 360*cM^7*sigM*x^4 + 60*cM^7*sigM*x^2 +
    420*cM^7*x^8 - 720*cM^7*x^6 + 180*cM^7*x^4 + 120*cM^7*x^2 + 960*cM^5*sigM^2*x^8 -
    540*cM^5*sigM^2*x^6 - 360*cM^5*sigM^2*x^4 - 60*cM^5*sigM^2*x^2 - 1380*cM^5*sigM*x^8 +
    1260*cM^5*sigM*x^6 + 180*cM^5*sigM*x^4 - 60*cM^5*sigM*x^2 + 60*cM^5*x^8 - 180*cM^5*x^6 +
    180*cM^5*x^4 - 60*cM^5*x^2 + 288*cM^4*x^6 + 192*cM^4*x^4 + 32*cM^4*x^2 - 288*cM^2*sigM*x^6 -
    192*cM^2*sigM*x^4 - 32*cM^2*sigM*x^2 + 288*cM^2*x^8 + 384*cM^2*x^6 - 96*cM^2*x^4 -
    64*cM^2*x^2 + 288*sigM^2*x^6 + 192*sigM^2*x^4 + 32*sigM^2*x^2 - 288*sigM*x^8 -
    672*sigM*x^6 - 96*sigM*x^4 + 32*sigM*x^2 + 480*x^8 + 96*x^6 - 96*x^4 + 32*x^2) * hsig +
    (-960*cM^6*x^8 + 540*cM^6*x^6 + 360*cM^6*x^4 + 60*cM^6*x^2 + 540*cM^4*x^8 + 180*cM^4*x^6 -
    540*cM^4*x^4 - 180*cM^4*x^2 + 360*cM^2*x^8 - 540*cM^2*x^6 + 180*cM^2*x^2 + 60*x^8 -
    180*x^6 + 180*x^4 - 60*x^2) * hc5) / (60*cM^3*r*x^2)
  field_simp
  ring

/-- On `(s₋, 1)`, `psipMid` in the uncancelled form `2 − 3u + u³ − (3K/2)(α + β − u(α + βu²)/c³)`
(`u = q₂/s`, `α = 1/(1 − s²)`, `β = (3s² − 1)/(3(1 − s²)²)`). -/
private lemma aux_pwi_psipMid_eq {s : ℝ} (hσs : √sigM < s) (hs1 : s < 1) :
    psipMid s = 2 - 3 * (√(s ^ 2 - sigM) / s) + (√(s ^ 2 - sigM) / s) ^ 3 -
      8 / 5 * (1 / (1 - s ^ 2) + (2 * s ^ 2 - (1 - s ^ 2)) / (3 * (1 - s ^ 2) ^ 2) -
        √(s ^ 2 - sigM) / s * (1 / (1 - s ^ 2) + (2 * s ^ 2 - (1 - s ^ 2)) /
          (3 * (1 - s ^ 2) ^ 2) * (√(s ^ 2 - sigM) / s) ^ 2) * (1 / cM) ^ 3) := by
  have hσ0 := aux_pwi_sig0
  have hsq0 : 0 < √sigM := Real.sqrt_pos.2 hσ0
  have hs : 0 < s := hsq0.trans hσs
  unfold psipMid
  set u := √(s ^ 2 - sigM) / s with hu
  have hss : sigM < s ^ 2 := by
    have := pow_lt_pow_left₀ hσs hsq0.le (two_ne_zero)
    rwa [Real.sq_sqrt hσ0.le] at this
  have hu0 : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) hs.le
  have hu2 : u ^ 2 * s ^ 2 = s ^ 2 - (1 - cM ^ 2) := by
    rw [hu, div_pow, Real.sq_sqrt (by linarith), aux_pwi_sig]; field_simp
  have hB : 0 < 2 - 3 * sigM + sigM / s ^ 2 := by
    have : 0 ≤ sigM / s ^ 2 := by positivity
    linarith [aux_pwi_sig_half]
  have hD : 0 < 2 * cM ^ 3 + u * (2 - 3 * sigM + sigM / s ^ 2) := by
    have := aux_pwi_c0
    positivity
  have ha : 0 < 1 - s ^ 2 := by nlinarith
  have hc := aux_pwi_c0
  have hkey : sigM ^ 3 * (1 / s ^ 2 - (4 - 3 / sigM)) /
      (3 * s ^ 4 * cM ^ 3 * (2 * cM ^ 3 + u * (2 - 3 * sigM + sigM / s ^ 2))) =
      1 / (1 - s ^ 2) + (2 * s ^ 2 - (1 - s ^ 2)) / (3 * (1 - s ^ 2) ^ 2) -
        u * (1 / (1 - s ^ 2) + (2 * s ^ 2 - (1 - s ^ 2)) / (3 * (1 - s ^ 2) ^ 2) * u ^ 2) *
          (1 / cM) ^ 3 := by
    rw [div_eq_iff (by positivity)]
    have hσ1 : 1 - cM ^ 2 ≠ 0 := by rw [← aux_pwi_sig]; exact hσ0.ne'
    rw [aux_pwi_sig]
    field_simp
    linear_combination (9 * cM ^ 4 * s ^ 4 - 6 * cM ^ 4 * s ^ 2 + cM ^ 4 + 6 * cM ^ 3 * s ^ 6 * u -
      2 * cM ^ 3 * s ^ 4 * u + 9 * cM ^ 2 * s ^ 6 * u ^ 2 - 6 * cM ^ 2 * s ^ 4 * u ^ 2 -
      6 * cM ^ 2 * s ^ 4 + cM ^ 2 * s ^ 2 * u ^ 2 + 8 * cM ^ 2 * s ^ 2 - 2 * cM ^ 2 -
      3 * s ^ 6 * u ^ 2 + 4 * s ^ 4 * u ^ 2 + s ^ 4 - s ^ 2 * u ^ 2 - 2 * s ^ 2 + 1) * hu2
  rw [hkey]

/-! ### The derivative of each piece -/

/-- `uPrimLow′ = psipLow · (2/π)√(1 − t²)` on `(−1, 1)`. -/
theorem hasDerivAt_uPrimLow {x : ℝ} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt uPrimLow (psipLow x * (2 / π * √(1 - x ^ 2))) x := by
  have h : HasDerivAt uPrimLow
      (2 / π * (2 * √(1 - x ^ 2) - 16 / 15 * (K4.gLow x * √(1 - x ^ 2)))) x :=
    ((K4.hasDerivAt_qK4 h1 h2).sub ((K4.hasDerivAt_hLow h1 h2).const_mul (16 / 15 : ℝ))).const_mul
      (2 / π)
  refine h.congr_deriv ?_
  unfold psipLow K4.gLow
  ring

/-- `G′ = psipMid · √(1 − t²)` on `(s₋, 1)`. -/
theorem hasDerivAt_uGmid {x : ℝ} (h1 : √sigM < x) (h2 : x < 1) :
    HasDerivAt uGmid (psipMid x * √(1 - x ^ 2)) x := by
  obtain ⟨hx0, hσx, hx1⟩ := aux_pwi_mid_facts h1 h2
  have hσ0 := aux_pwi_sig0
  have hσ1 : sigM < 1 := by linarith [aux_pwi_sig_half]
  have hc0 := aux_pwi_c0
  have hc5 := aux_pwi_c5
  have hsig := aux_pwi_sig
  have hqq : 0 < x ^ 2 - sigM := by linarith
  have hrr : 0 < 1 - x ^ 2 := by linarith
  have hq := Real.sqrt_pos.2 hqq
  have hr := Real.sqrt_pos.2 hrr
  have hs := Real.sqrt_pos.2 hσ0
  have hq2 : √(x ^ 2 - sigM) ^ 2 = x ^ 2 - sigM := Real.sq_sqrt hqq.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hs2 : √sigM ^ 2 = sigM := Real.sq_sqrt hσ0.le
  have hQ := aux_pwi_hasDerivAt_q hqq
  have hR := aux_pwi_hasDerivAt_r hrr
  have hE := ((hQ.mul hR).mul (((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).sub_const sigM)).div
    ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)) (by positivity)
  have hP := ((hQ.mul (((hasDerivAt_pow 2 x).const_mul (4 - 3 * sigM)).sub_const sigM)).div
    ((hasDerivAt_pow 2 x).const_mul (4 * cM ^ 3)) (by positivity)).sub (hasDerivAt_id' x)
  have hW := (hP.div hR hr.ne').const_mul (16 / 15 : ℝ)
  have hA1 := ((aux_pwi_hasDerivAt_asin1 hσx hx1).add_const (π / 2)).div_const 2
  have hA2 := ((aux_pwi_hasDerivAt_asin2 hσ0 hσ1 hx0 hσx hx1).add_const (π / 2)).const_mul
    (sigM * √sigM * (5 - 3 * sigM) / 4)
  have h := ((((K4.hasDerivAt_qK4 (by linarith) h2).sub hE).add hW).sub hA1).add hA2
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds h1 h2] with t ht
    simp only [uGmid, K4.qK4, aux_pwi_uDterm_eq ht.1 ht.2, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, Pi.div_apply]
  · clear h hE hP hW hA1 hA2 hQ hR
    rw [aux_pwi_psipMid_eq h1 h2]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    generalize √(x ^ 2 - sigM) = q at *
    generalize √(1 - x ^ 2) = r at *
    generalize √sigM = s at *
    have := hq.ne'
    have := hr.ne'
    have := hx0.ne'
    have := hc0.ne'
    have := hrr.ne'
    linear_combination (norm := skip) ((-30*cM^3*q^4*r^2*x^4 + 60*cM^3*q^4*r^2*x^2 -
      30*cM^3*q^4*r^2 + 30*cM^3*q^4*x^6 - 90*cM^3*q^4*x^4 + 90*cM^3*q^4*x^2 - 30*cM^3*q^4 -
      30*cM^3*q^2*r^2*sigM*x^4 + 60*cM^3*q^2*r^2*sigM*x^2 - 30*cM^3*q^2*r^2*sigM +
      90*cM^3*q^2*r^2*x^6 - 180*cM^3*q^2*r^2*x^4 + 90*cM^3*q^2*r^2*x^2 + 15*cM^3*q^2*sigM*x^6 -
      60*cM^3*q^2*sigM*x^4 + 75*cM^3*q^2*sigM*x^2 - 30*cM^3*q^2*sigM - 60*cM^3*q^2*x^8 +
      210*cM^3*q^2*x^6 - 240*cM^3*q^2*x^4 + 90*cM^3*q^2*x^2 + 32*cM^3*q*r^2*x^3 - 32*cM^3*q*x^7 +
      32*cM^3*q*x^5 + 15*cM^3*r^2*sigM*x^6 - 30*cM^3*r^2*sigM*x^4 + 15*cM^3*r^2*sigM*x^2 -
      30*cM^3*r^2*x^8 + 60*cM^3*r^2*x^6 - 30*cM^3*r^2*x^4 - 45*cM^3*s^2*sigM^2*x^6 +
      90*cM^3*s^2*sigM^2*x^4 - 45*cM^3*s^2*sigM^2*x^2 + 75*cM^3*s^2*sigM*x^6 -
      150*cM^3*s^2*sigM*x^4 + 75*cM^3*s^2*sigM*x^2 - 15*cM^3*sigM*x^8 + 45*cM^3*sigM*x^6 -
      45*cM^3*sigM*x^4 + 15*cM^3*sigM*x^2 + 30*cM^3*x^10 - 120*cM^3*x^8 + 150*cM^3*x^6 -
      60*cM^3*x^4 - 48*q^4*r^2*x^2 + 16*q^4*r^2 + 48*q^4*x^4 - 64*q^4*x^2 + 16*q^4 +
      48*q^2*r^2*x^4 - 48*q^2*r^2*x^2 + 16*q^2*sigM*x^4 - 32*q^2*sigM*x^2 + 16*q^2*sigM -
      48*q^2*x^6 + 96*q^2*x^4 - 48*q^2*x^2 - 24*sigM*x^8 + 40*sigM*x^6 - 8*sigM*x^4 - 8*sigM*x^2 +
      32*x^8 - 64*x^6 + 32*x^4) * hr2 + (-30*cM^3*q^2*x^8 + 120*cM^3*q^2*x^6 - 180*cM^3*q^2*x^4 +
      120*cM^3*q^2*x^2 - 30*cM^3*q^2 + 15*cM^3*sigM*x^8 - 45*cM^3*sigM*x^6 + 45*cM^3*sigM*x^4 -
      15*cM^3*sigM*x^2 + 30*cM^3*x^10 - 150*cM^3*x^8 + 270*cM^3*x^6 - 210*cM^3*x^4 + 60*cM^3*x^2 -
      48*q^2*x^6 + 112*q^2*x^4 - 80*q^2*x^2 + 16*q^2 - 24*sigM*x^8 + 72*sigM*x^6 - 72*sigM*x^4 +
      24*sigM*x^2 + 32*x^8 - 96*x^6 + 96*x^4 - 32*x^2) * hq2 + (45*cM^3*sigM^2*x^8 -
      135*cM^3*sigM^2*x^6 + 135*cM^3*sigM^2*x^4 - 45*cM^3*sigM^2*x^2 - 75*cM^3*sigM*x^8 +
      225*cM^3*sigM*x^6 - 225*cM^3*sigM*x^4 + 75*cM^3*sigM*x^2) * hs2 + (45*cM^7*x^8 -
      135*cM^7*x^6 + 135*cM^7*x^4 - 45*cM^7*x^2 - 45*cM^5*sigM*x^8 + 135*cM^5*sigM*x^6 -
      135*cM^5*sigM*x^4 + 45*cM^5*sigM*x^2 + 45*cM^3*sigM^2*x^8 - 135*cM^3*sigM^2*x^6 +
      135*cM^3*sigM^2*x^4 - 45*cM^3*sigM^2*x^2 - 45*cM^3*sigM*x^8 + 135*cM^3*sigM*x^6 -
      135*cM^3*sigM*x^4 + 45*cM^3*sigM*x^2 - 24*cM^2*x^8 + 72*cM^2*x^6 - 72*cM^2*x^4 +
      24*cM^2*x^2 + 24*sigM*x^8 - 72*sigM*x^6 + 72*sigM*x^4 - 24*sigM*x^2) * hsig +
      (-45*cM^4*x^8 + 135*cM^4*x^6 - 135*cM^4*x^4 + 45*cM^4*x^2 + 45*cM^2*x^8 - 135*cM^2*x^6 +
      135*cM^2*x^4 - 45*cM^2*x^2) * hc5) / (30*cM^3*q*r^3*x^3*(1 - x^2)^2)
    field_simp
    ring

/-- `G₁′ = (3u₁ − u₁³ − 3c⁴u₁/t⁴) √(1 − t²)`, `u₁ = √(t² − c²)/t`, on `(c, 1)`. -/
theorem hasDerivAt_uGone {x : ℝ} (h1 : cM < x) (h2 : x < 1) :
    HasDerivAt uGone ((3 * (√(x ^ 2 - cM ^ 2) / x) - (√(x ^ 2 - cM ^ 2) / x) ^ 3 -
      3 * cM ^ 4 * (√(x ^ 2 - cM ^ 2) / x) / x ^ 4) * √(1 - x ^ 2)) x := by
  have hc0 := aux_pwi_c0
  have hx0 : 0 < x := hc0.trans h1
  have hcx : cM ^ 2 < x ^ 2 := pow_lt_pow_left₀ h1 hc0.le two_ne_zero
  have hx1 : x ^ 2 < 1 := by nlinarith
  have hc1 : cM ^ 2 < 1 := by nlinarith [aux_pwi_c1]
  have hsig := aux_pwi_sig
  have hpp : 0 < x ^ 2 - cM ^ 2 := by linarith
  have hrr : 0 < 1 - x ^ 2 := by linarith
  have hp := Real.sqrt_pos.2 hpp
  have hr := Real.sqrt_pos.2 hrr
  have hp2 : √(x ^ 2 - cM ^ 2) ^ 2 = x ^ 2 - cM ^ 2 := Real.sq_sqrt hpp.le
  have hr2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hrr.le
  have hP := aux_pwi_hasDerivAt_q hpp
  have hR := aux_pwi_hasDerivAt_r hrr
  have hP4 := (((hasDerivAt_pow 4 x).const_mul (8 : ℝ)).sub
    ((hasDerivAt_pow 2 x).const_mul (7 * cM ^ 2 + 3 * cM ^ 4))).add_const (6 * cM ^ 4)
  have hal := ((hP.mul hR).mul hP4).div ((hasDerivAt_pow 4 x).const_mul (8 : ℝ)) (by positivity)
  have hB1 := ((aux_pwi_hasDerivAt_asin1 hcx hx1).add_const (π / 2)).div_const 2
  have hB2 := ((aux_pwi_hasDerivAt_asin2 (pow_pos hc0 2) hc1 hx0 hcx hx1).add_const
    (π / 2)).const_mul (cM * (8 + 4 * sigM + 3 * sigM ^ 2) / 16)
  refine HasDerivAt.congr_deriv (f := uGone) ((hal.add hB1).sub hB2) ?_
  clear hal hB1 hB2 hP hR hP4
  rw [Real.sqrt_sq hc0.le]
  simp only [Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize √(x ^ 2 - cM ^ 2) = p at *
  generalize √(1 - x ^ 2) = r at *
  have := hp.ne'
  have := hr.ne'
  have := hx0.ne'
  have := hc0.ne'
  linear_combination (norm := skip) ((6*cM^4*p^2*x^2 - 3*cM^4*x^4 + 6*cM^4*x^2 +
    14*cM^2*p^2*x^2 - 7*cM^2*x^4 + 8*p^4*x^2 - 24*p^2*x^4 + 8*x^6) * hr2 + (-3*cM^4*x^4 +
    cM^2*x^4 + 6*cM^2*x^2 - 8*p^2*x^4 + 8*p^2*x^2 + 8*x^6 - 16*x^4) * hp2 + (3*cM^4*x^4 -
    3*cM^2*sigM*x^4 - 7*cM^2*x^4) * hsig) / (8*p*r*x^5)
  field_simp
  ring

/-- `uPrimMid′ = psipMid · (2/π)√(1 − t²)` on `(s₋, 1)`. -/
theorem hasDerivAt_uPrimMid {x : ℝ} (h1 : √sigM < x) (h2 : x < 1) :
    HasDerivAt uPrimMid (psipMid x * (2 / π * √(1 - x ^ 2))) x := by
  refine HasDerivAt.congr_deriv (f := uPrimMid) ((hasDerivAt_uGmid h1 h2).const_mul (2 / π)) ?_
  ring

/-- `uPrimHigh′ = psipHigh · (2/π)√(1 − t²)` on `(c, 1)`. -/
theorem hasDerivAt_uPrimHigh {x : ℝ} (h1 : cM < x) (h2 : x < 1) :
    HasDerivAt uPrimHigh (psipHigh x * (2 / π * √(1 - x ^ 2))) x := by
  refine HasDerivAt.congr_deriv (f := uPrimHigh)
    (((hasDerivAt_uGmid (aux_pwi_s_lt_c.trans h1) h2).add (hasDerivAt_uGone h1 h2)).const_mul
      (2 / π)) ?_
  unfold psipHigh
  ring

/-! ### Continuity -/

private lemma aux_pwi_uDterm_den_pos {t : ℝ} (ht : √sigM ≤ t) :
    0 < 2 * t ^ 2 * (√(t ^ 2 - sigM) * ((4 - 3 * sigM) * t ^ 2 - sigM) + 4 * cM ^ 3 * t ^ 3) := by
  have h0 := aux_pwi_pos_of_ge ht
  have hσt := aux_pwi_sig_le_sq ht
  have hσ0 := aux_pwi_sig0
  have hσh := aux_pwi_sig_half
  have hc0 := aux_pwi_c0
  have hM : 0 ≤ (4 - 3 * sigM) * t ^ 2 - sigM := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 3 * sigM) (sub_nonneg.2 hσt),
      mul_pos hσ0 (by linarith : (0 : ℝ) < 1 - sigM)]
  have : 0 ≤ √(t ^ 2 - sigM) * ((4 - 3 * sigM) * t ^ 2 - sigM) :=
    mul_nonneg (Real.sqrt_nonneg _) hM
  positivity

private lemma aux_pwi_continuousOn_uDterm : ContinuousOn uDterm (Ici √sigM) := by
  unfold uDterm
  exact (by fun_prop : Continuous _).continuousOn.div (by fun_prop : Continuous _).continuousOn
    (fun t ht => (aux_pwi_uDterm_den_pos ht).ne')

/-- `G` is continuous on `[s₋, ∞)`. -/
theorem continuousOn_uGmid : ContinuousOn uGmid (Ici √sigM) := by
  have hσ1 : 0 < 1 - sigM := by linarith [aux_pwi_sig_half]
  have hE : ContinuousOn
      (fun t => √(t ^ 2 - sigM) * √(1 - t ^ 2) * (2 * t ^ 2 - sigM) / (2 * t ^ 2)) (Ici √sigM) :=
    (by fun_prop : Continuous _).continuousOn.div (by fun_prop : Continuous _).continuousOn
      (fun t ht => by have := aux_pwi_pos_of_ge ht; positivity)
  have hA2 : ContinuousOn
      (fun t => arcsin (((1 + sigM) * t ^ 2 - 2 * sigM) / ((1 - sigM) * t ^ 2))) (Ici √sigM) :=
    continuous_arcsin.comp_continuousOn ((by fun_prop : Continuous _).continuousOn.div
      (by fun_prop : Continuous _).continuousOn
      (fun t ht => (mul_pos hσ1 (pow_pos (aux_pwi_pos_of_ge ht) 2)).ne'))
  have hQ : ContinuousOn (fun t : ℝ => t * √(1 - t ^ 2) + arcsin t) (Ici √sigM) :=
    (by fun_prop : Continuous _).continuousOn
  have hA1 : ContinuousOn
      (fun t : ℝ => (arcsin ((2 * t ^ 2 - 1 - sigM) / (1 - sigM)) + π / 2) / 2) (Ici √sigM) :=
    (by fun_prop : Continuous _).continuousOn
  unfold uGmid
  exact (((hQ.sub hE).add aux_pwi_continuousOn_uDterm).sub hA1).add
    (continuousOn_const.mul (hA2.add continuousOn_const))

/-- `G₁` is continuous on `[c, ∞)`. -/
theorem continuousOn_uGone : ContinuousOn uGone (Ici cM) := by
  have hσ0 := aux_pwi_sig0
  have hc0 := aux_pwi_c0
  have hal : ContinuousOn (fun t => √(t ^ 2 - cM ^ 2) * √(1 - t ^ 2) *
      (8 * t ^ 4 - (7 * cM ^ 2 + 3 * cM ^ 4) * t ^ 2 + 6 * cM ^ 4) / (8 * t ^ 4)) (Ici cM) :=
    (by fun_prop : Continuous _).continuousOn.div (by fun_prop : Continuous _).continuousOn
      (fun t ht => by have : 0 < t := hc0.trans_le ht; positivity)
  have hB2 : ContinuousOn
      (fun t => arcsin (((1 + cM ^ 2) * t ^ 2 - 2 * cM ^ 2) / (sigM * t ^ 2))) (Ici cM) :=
    continuous_arcsin.comp_continuousOn ((by fun_prop : Continuous _).continuousOn.div
      (by fun_prop : Continuous _).continuousOn
      (fun t ht => by have : 0 < t := hc0.trans_le ht; positivity))
  have hB1 : ContinuousOn
      (fun t : ℝ => (arcsin ((2 * t ^ 2 - 1 - cM ^ 2) / (1 - cM ^ 2)) + π / 2) / 2) (Ici cM) :=
    (by fun_prop : Continuous _).continuousOn
  unfold uGone
  exact (hal.add hB1).sub (continuousOn_const.mul (hB2.add continuousOn_const))

private lemma aux_pwi_continuousOn_psipLow : ContinuousOn psipLow (Icc 0 √sigM) := by
  unfold psipLow
  refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) (fun t ht => ?_))
  have : t < 1 := ht.2.trans_lt aux_pwi_s_lt_one
  have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
  positivity

private lemma aux_pwi_psipMid_den_pos {t : ℝ} (ht : √sigM ≤ t) :
    0 < 3 * t ^ 4 * cM ^ 3 *
      (2 * cM ^ 3 + √(t ^ 2 - sigM) / t * (2 - 3 * sigM + sigM / t ^ 2)) := by
  have h0 := aux_pwi_pos_of_ge ht
  have hc0 := aux_pwi_c0
  have hσ0 := aux_pwi_sig0
  have hB : 0 < 2 - 3 * sigM + sigM / t ^ 2 := by
    have : 0 ≤ sigM / t ^ 2 := by positivity
    linarith [aux_pwi_sig_half]
  have : 0 ≤ √(t ^ 2 - sigM) / t * (2 - 3 * sigM + sigM / t ^ 2) :=
    mul_nonneg (by positivity) hB.le
  positivity

private lemma aux_pwi_continuousOn_psipMid : ContinuousOn psipMid (Ici √sigM) := by
  have hu : ContinuousOn (fun s => √(s ^ 2 - sigM) / s) (Ici √sigM) :=
    (by fun_prop : Continuous _).continuousOn.div continuous_id'.continuousOn
      (fun t ht => (aux_pwi_pos_of_ge ht).ne')
  have hi : ContinuousOn (fun s : ℝ => 1 / s ^ 2) (Ici √sigM) :=
    continuousOn_const.div (by fun_prop) (fun t ht => by have := aux_pwi_pos_of_ge ht; positivity)
  have hσi : ContinuousOn (fun s : ℝ => sigM / s ^ 2) (Ici √sigM) :=
    continuousOn_const.div (by fun_prop) (fun t ht => by have := aux_pwi_pos_of_ge ht; positivity)
  have hden : ContinuousOn (fun s => 3 * s ^ 4 * cM ^ 3 *
      (2 * cM ^ 3 + √(s ^ 2 - sigM) / s * (2 - 3 * sigM + sigM / s ^ 2))) (Ici √sigM) :=
    (by fun_prop : Continuous fun s : ℝ => 3 * s ^ 4 * cM ^ 3).continuousOn.mul
      (continuousOn_const.add (hu.mul (continuousOn_const.add hσi)))
  have hnum : ContinuousOn (fun s => sigM ^ 3 * (1 / s ^ 2 - (4 - 3 / sigM))) (Ici √sigM) :=
    continuousOn_const.mul (hi.sub continuousOn_const)
  unfold psipMid
  exact ((continuousOn_const.sub (continuousOn_const.mul hu)).add (hu.pow 3)).sub
    (continuousOn_const.mul (hnum.div hden (fun t ht => (aux_pwi_psipMid_den_pos ht).ne')))

private lemma aux_pwi_continuousOn_psipHigh : ContinuousOn psipHigh (Ici cM) := by
  have hc0 := aux_pwi_c0
  have hm := aux_pwi_continuousOn_psipMid.mono
    (fun t (ht : cM ≤ t) => (aux_pwi_s_lt_c.le.trans ht : √sigM ≤ t))
  unfold psipHigh
  refine ((hm.add ?_).sub ?_).sub ?_ <;>
    fun_prop (disch := intro t ht; have : 0 < t := hc0.trans_le ht; positivity)

/-! ### Agreement at `s₋` and at `c` -/

private lemma aux_pwi_r_at_s : √(1 - sigM) = cM := by
  rw [show 1 - sigM = cM ^ 2 by rw [aux_pwi_sig]; ring]
  exact Real.sqrt_sq aux_pwi_c0.le

/-- `psipLow = psipMid` at `s₋` (both `2 − K/c⁴`). -/
private lemma aux_pwi_psip_at_s : psipLow √sigM = psipMid √sigM := by
  have hσ0 := aux_pwi_sig0
  have hσ1 : 0 < 1 - sigM := by linarith [aux_pwi_sig_half]
  have hc0 := aux_pwi_c0
  have hs0 := aux_pwi_s0
  have hs2 := aux_pwi_s2
  have hsig := aux_pwi_sig
  unfold psipLow psipMid
  rw [hs2, sub_self, Real.sqrt_zero]
  generalize √sigM = s at *
  have := hσ0.ne'
  have := hσ1.ne'
  have := hc0.ne'
  have := hs0.ne'
  linear_combination (norm := skip) ((-16*cM^6*s^2 - 16*cM^6*sigM) * hs2 + (-16*cM^4*sigM^2 +
    16*cM^2*sigM^3 - 16*cM^2*sigM^2 - 16*sigM^4 + 32*sigM^3 -
    16*sigM^2) * hsig) / (15*cM^6*s^4*(1 - sigM)^2)
  field_simp
  ring

/-- `D(s₋) = −K s₋/c`. -/
private lemma aux_pwi_uDterm_at_s : uDterm √sigM = -(16 / 15 * (√sigM / cM)) := by
  have hσ0 := aux_pwi_sig0
  have hc0 := aux_pwi_c0
  have hs0 := aux_pwi_s0
  have hs2 := aux_pwi_s2
  have hsig := aux_pwi_sig
  have hc5 := aux_pwi_c5
  unfold uDterm
  rw [hs2, sub_self, Real.sqrt_zero, aux_pwi_r_at_s]
  generalize √sigM = s at *
  have := hσ0.ne'
  have := hc0.ne'
  have := hs0.ne'
  linear_combination (norm := skip) ((-240*cM^4*s^2*sigM^3 + 585*cM^4*s^2*sigM^2 -
    360*cM^4*s^2*sigM - 240*cM^4*sigM^4 + 585*cM^4*sigM^3 - 360*cM^4*sigM^2 +
    128*cM^3*s^2*sigM + 128*cM^3*sigM^2) * hs2 + (-240*cM^12 + 240*cM^10*sigM + 480*cM^10 -
    240*cM^8*sigM^2 - 240*cM^8*sigM - 240*cM^8 + 128*cM^7 + 240*cM^6*sigM^3 - 128*cM^5*sigM -
    256*cM^5 - 240*cM^4*sigM^4 + 240*cM^4*sigM^3 + 128*cM^3*sigM^2 + 128*cM^3*sigM +
    128*cM^3) * hsig + (240*cM^9 - 720*cM^7 + 720*cM^5 -
    240*cM^3) * hc5) / (120*cM^4*s^3*sigM)
  field_simp
  ring

/-- **The pieces agree at `s₋`**: `uPrimLow s₋ = uPrimMid s₋`. -/
theorem uPrimLow_eq_uPrimMid : uPrimLow √sigM = uPrimMid √sigM := by
  have hσ0 := aux_pwi_sig0
  have hσ1 : (1 : ℝ) - sigM ≠ 0 := (by linarith [aux_pwi_sig_half] : (0 : ℝ) < 1 - sigM).ne'
  have hA1 : (2 * sigM - 1 - sigM) / (1 - sigM) = -1 := by rw [div_eq_iff hσ1]; ring
  have hA2 : ((1 + sigM) * sigM - 2 * sigM) / ((1 - sigM) * sigM) = -1 := by
    rw [div_eq_iff (mul_ne_zero hσ1 hσ0.ne')]; ring
  unfold uPrimLow uPrimMid uGmid
  rw [aux_pwi_uDterm_at_s, aux_pwi_s2, sub_self, Real.sqrt_zero, aux_pwi_r_at_s, hA1, hA2,
    arcsin_neg_one]
  ring

/-- **`G₁(c) = 0`**, so the pieces agree at `c`. -/
theorem uGone_c : uGone cM = 0 := by
  have hc0 := aux_pwi_c0
  have hσ0 := aux_pwi_sig0
  have hsig := aux_pwi_sig
  have hB1 : (2 * cM ^ 2 - 1 - cM ^ 2) / (1 - cM ^ 2) = -1 := by
    rw [div_eq_iff (by rw [← hsig]; exact hσ0.ne')]; ring
  have hB2 : ((1 + cM ^ 2) * cM ^ 2 - 2 * cM ^ 2) / (sigM * cM ^ 2) = -1 := by
    rw [div_eq_iff (by positivity), hsig]; ring
  unfold uGone
  rw [sub_self, Real.sqrt_zero, hB1, hB2, arcsin_neg_one]
  ring

private lemma aux_pwi_psip_at_c : psipMid cM = psipHigh cM := by
  unfold psipHigh
  rw [sub_self, Real.sqrt_zero]
  ring

/-! ### `psipC` and `uPrim` on each closed piece -/

private lemma aux_pwi_psipC_low {t : ℝ} (ht : t ≤ √sigM) : psipC t = psipLow t := ite_eq_left ht

private lemma aux_pwi_psipC_mid {t : ℝ} (h1 : √sigM ≤ t) (h2 : t ≤ cM) :
    psipC t = psipMid t := by
  rcases h1.lt_or_eq with h1 | rfl
  · rw [psipC, ite_eq_right (not_le.2 h1), ite_eq_left h2]
  · rw [psipC, ite_eq_left le_rfl, aux_pwi_psip_at_s]

private lemma aux_pwi_psipC_high {t : ℝ} (h : cM ≤ t) : psipC t = psipHigh t := by
  rcases h.lt_or_eq with h | rfl
  · rw [psipC, ite_eq_right (not_le.2 (aux_pwi_s_lt_c.trans h)), ite_eq_right (not_le.2 h)]
  · rw [psipC, ite_eq_right (not_le.2 aux_pwi_s_lt_c), ite_eq_left le_rfl, aux_pwi_psip_at_c]

private lemma aux_pwi_uPrim_low {t : ℝ} (ht : t ≤ √sigM) : uPrim t = uPrimLow t := ite_eq_left ht

private lemma aux_pwi_uPrim_mid {t : ℝ} (h1 : √sigM ≤ t) (h2 : t ≤ cM) :
    uPrim t = uPrimMid t := by
  rcases h1.lt_or_eq with h1 | rfl
  · rw [uPrim, ite_eq_right (not_le.2 h1), ite_eq_left h2]
  · rw [uPrim, ite_eq_left le_rfl, uPrimLow_eq_uPrimMid]

private lemma aux_pwi_uPrim_high {t : ℝ} (h : cM ≤ t) : uPrim t = uPrimHigh t := by
  rcases h.lt_or_eq with h | rfl
  · rw [uPrim, ite_eq_right (not_le.2 (aux_pwi_s_lt_c.trans h)), ite_eq_right (not_le.2 h)]
  · rw [uPrim, ite_eq_right (not_le.2 aux_pwi_s_lt_c), ite_eq_left le_rfl, uPrimHigh, uGone_c,
      add_zero, uPrimMid]

/-! ### The fundamental theorem per piece -/

private lemma aux_pwi_intble_low {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ √sigM) :
    IntervalIntegrable (fun t => psipC t * (2 / π * √(1 - t ^ 2))) volume p q := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hpq]
  exact ((aux_pwi_continuousOn_psipLow.mono (Icc_subset_Icc hp hq)).mul
    (by fun_prop : Continuous fun t : ℝ => 2 / π * √(1 - t ^ 2)).continuousOn).congr
    (fun t ht => by simp only [aux_pwi_psipC_low (ht.2.trans hq), Pi.mul_apply])

private lemma aux_pwi_intble_mid {p q : ℝ} (hp : √sigM ≤ p) (hpq : p ≤ q) (hq : q ≤ cM) :
    IntervalIntegrable (fun t => psipC t * (2 / π * √(1 - t ^ 2))) volume p q := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hpq]
  exact ((aux_pwi_continuousOn_psipMid.mono (fun t (ht : t ∈ Icc p q) => hp.trans ht.1)).mul
    (by fun_prop : Continuous fun t : ℝ => 2 / π * √(1 - t ^ 2)).continuousOn).congr
    (fun t ht => by simp only [aux_pwi_psipC_mid (hp.trans ht.1) (ht.2.trans hq), Pi.mul_apply])

private lemma aux_pwi_intble_high {p q : ℝ} (hp : cM ≤ p) (hpq : p ≤ q) :
    IntervalIntegrable (fun t => psipC t * (2 / π * √(1 - t ^ 2))) volume p q := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hpq]
  exact ((aux_pwi_continuousOn_psipHigh.mono (fun t (ht : t ∈ Icc p q) => hp.trans ht.1)).mul
    (by fun_prop : Continuous fun t : ℝ => 2 / π * √(1 - t ^ 2)).continuousOn).congr
    (fun t ht => by simp only [aux_pwi_psipC_high (hp.trans ht.1), Pi.mul_apply])

private lemma aux_pwi_int_low {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ √sigM) :
    ∫ t in p..q, psipC t * (2 / π * √(1 - t ^ 2)) = uPrim q - uPrim p := by
  have hq1 : q < 1 := hq.trans_lt aux_pwi_s_lt_one
  rw [aux_pwi_uPrim_low hq, aux_pwi_uPrim_low (hpq.trans hq)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq ?_ ?_
    (aux_pwi_intble_low hp hpq hq)
  · intro t ht
    exact (hasDerivAt_uPrimLow (by linarith [ht.1]) (by linarith [ht.2])).continuousAt
      |>.continuousWithinAt
  · intro t ht
    rw [aux_pwi_psipC_low (ht.2.le.trans hq)]
    exact hasDerivAt_uPrimLow (by linarith [ht.1]) (by linarith [ht.2])

private lemma aux_pwi_int_mid {p q : ℝ} (hp : √sigM ≤ p) (hpq : p ≤ q) (hq : q ≤ cM) :
    ∫ t in p..q, psipC t * (2 / π * √(1 - t ^ 2)) = uPrim q - uPrim p := by
  rw [aux_pwi_uPrim_mid (hp.trans hpq) hq, aux_pwi_uPrim_mid hp (hpq.trans hq)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq ?_ ?_
    (aux_pwi_intble_mid hp hpq hq)
  · exact (continuousOn_const.mul continuousOn_uGmid).mono
      (fun t (ht : t ∈ Icc p q) => hp.trans ht.1)
  · intro t ht
    rw [aux_pwi_psipC_mid (hp.trans ht.1.le) (ht.2.le.trans hq)]
    exact hasDerivAt_uPrimMid (hp.trans_lt ht.1) ((ht.2.trans_le hq).trans aux_pwi_c1)

private lemma aux_pwi_int_high {p q : ℝ} (hp : cM ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    ∫ t in p..q, psipC t * (2 / π * √(1 - t ^ 2)) = uPrim q - uPrim p := by
  rw [aux_pwi_uPrim_high (hp.trans hpq), aux_pwi_uPrim_high hp]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq ?_ ?_
    (aux_pwi_intble_high hp hpq)
  · exact (continuousOn_const.mul ((continuousOn_uGmid.mono
      (fun t (ht : cM ≤ t) => (aux_pwi_s_lt_c.le.trans ht : √sigM ≤ t))).add
      continuousOn_uGone)).mono (fun t (ht : t ∈ Icc p q) => hp.trans ht.1)
  · intro t ht
    rw [aux_pwi_psipC_high (hp.trans ht.1.le)]
    exact hasDerivAt_uPrimHigh (hp.trans_lt ht.1) (ht.2.trans_le hq)

private lemma aux_pwi_intble {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (fun t => psipC t * (2 / π * √(1 - t ^ 2))) volume a b := by
  have h01 : IntervalIntegrable (fun t => psipC t * (2 / π * √(1 - t ^ 2))) volume 0 1 :=
    ((aux_pwi_intble_low le_rfl aux_pwi_s0.le le_rfl).trans
      (aux_pwi_intble_mid le_rfl aux_pwi_s_lt_c.le le_rfl)).trans
      (aux_pwi_intble_high le_rfl aux_pwi_c1.le)
  refine h01.mono_set ?_
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

private lemma aux_pwi_int_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..x, psipC t * (2 / π * √(1 - t ^ 2)) = uPrim x - uPrim 0 := by
  have hs := aux_pwi_s0.le
  have hsc := aux_pwi_s_lt_c.le
  rcases le_total x √sigM with h1 | h1
  · exact aux_pwi_int_low le_rfl hx0 h1
  rcases le_total x cM with h2 | h2
  · rw [← intervalIntegral.integral_add_adjacent_intervals (aux_pwi_intble_low le_rfl hs le_rfl)
      (aux_pwi_intble_mid le_rfl h1 h2), aux_pwi_int_low le_rfl hs le_rfl,
      aux_pwi_int_mid le_rfl h1 h2]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((aux_pwi_intble_low le_rfl hs le_rfl).trans (aux_pwi_intble_mid le_rfl hsc le_rfl))
      (aux_pwi_intble_high le_rfl h2),
    ← intervalIntegral.integral_add_adjacent_intervals (aux_pwi_intble_low le_rfl hs le_rfl)
      (aux_pwi_intble_mid le_rfl hsc le_rfl), aux_pwi_int_low le_rfl hs le_rfl,
    aux_pwi_int_mid le_rfl hsc le_rfl, aux_pwi_int_high le_rfl h2 hx1]
  ring

/-! ### The cell integrals -/

/-- **The cell integral of the closed-form integrand**: `∫_a^b psipC(t)(2/π)√(1 − t²) dt =
uPrim b − uPrim a` for `0 ≤ a ≤ b ≤ 1`, by the fundamental theorem of calculus on `[0, s₋]`,
`[s₋, c]` and `[c, 1]`. -/
theorem integral_psipC_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, psipC t * (2 / π * √(1 - t ^ 2)) = uPrim b - uPrim a := by
  rw [← intervalIntegral.integral_interval_sub_left (aux_pwi_intble le_rfl hb (ha.trans hab))
    (aux_pwi_intble le_rfl (hab.trans hb) ha), aux_pwi_int_zero (ha.trans hab) hb,
    aux_pwi_int_zero ha (hab.trans hb)]
  ring

/-- **The cell integral of `uPsi`**: `∫_a^b uPsi = uPrim b − uPrim a` for `0 ≤ a ≤ b ≤ 1`. On
`(a, b]` the weight equals the closed-form integrand: by `liftProf_profP_five` and
`sliceDens_four` below `1`, and at `t = 1` both vanish with `√(1 − t²)`. -/
theorem integral_uPsi_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, uPsi t = uPrim b - uPrim a := by
  rw [← integral_psipC_eq ha hab hb]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hab] at ht
  unfold uPsi
  rw [sliceDens_four]
  rcases (ht.2.trans hb).lt_or_eq with h1 | rfl
  · rw [liftProf_profP_five (lt_of_le_of_lt ha ht.1) h1]
  · simp

end Sausage.Small.P55
