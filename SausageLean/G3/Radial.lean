import SausageLean.Cert1D.TripleBridge
import SausageLean.PlanePolar
import SausageLean.Cert.Psi1Pieces

/-!
# The radial average `Ψ_d` of the rank-3 reduction and its closed-form cell minorant
(lane `leang3`; helper `leang3-radial`)

STATUS: LIVE — lane `leang3`, 2026-10-07. Statements are FROZEN;
the helper proves them.

`φ(a) = phiK d a = w_2(arccos a)^d` (`Cert1D/TripleBridge.lean`) is, for `0 < a ≤ 1`,
`min(1/a, 1/√(1 − a²))^d`: `hRad = wRad 2` is `1/cos` on `[0, π/4]` and `1/sin` on `[π/4, π/2]`
(`Cert/Psi1Pieces.lean`: `hRad_eq_inv_cos`, `hRad_eq_inv_sin`), and `cos (arccos a) = a`,
`sin (arccos a) = √(1 − a²)`. The excess `g(m) = (φ(m) − 1)·1[m > 0]` is what `R − θ₃` integrates
(`G3/Bridge.lean`), and the rank-3 projection law gives it the radial weight
`t² √(1 − t²)^{d−5}` on `t ∈ [0, 1]` (`t = cos φ` in `PlanePolar.lean`'s angle `φ`).

* `phiK_eq_csc` / `phiK_eq_sec`: the two branches of `φ` on `(0, 1/√2]` and `[1/√2, 1]`.
* `continuous_gEx`: `g` is continuous (`φ → 1` at `0⁺`; `φ = 1` from `1` on, where `arccos = 0`).
* `integral_cos_weight`: the substitution `t = cos φ` turning `cos²φ sin^{d−4}φ dφ` on `[0, π/2]`
  into `t² √(1 − t²)^{d−5} dt` on `[0, 1]`, for continuous `h` and `d ≥ 5`.
* `phiK_ge_csc` / `phiK_ge_sec`: the pointwise minorant on a `μ`-interval `[a, b]`: for
  `0 < a ≤ μ ≤ b ≤ 1` and `t ∈ (0, 1]`, `φ(tμ) ≥ (1/√(1 − t²a²))^d` when `t²(a² + b²) ≤ 1`, and
  `φ(tμ) ≥ (1/(tb))^d` when `t²(a² + b²) ≥ 1` (each branch of `φ` is monotone in the direction
  that makes the named one the smaller; the switch is at `t²(a² + b²) = 1`).
* `integral_A5`, `integral_S5`, `integral_A6`, `integral_S6`: the four antiderivatives (FTC).
* `PsiT_ge_full`, `PsiT_ge_split`: the cell minorant integrated — the lower bound the kernel
  evaluates (`G3/Cell.lean`'s `psiLo`).
-/

open Real MeasureTheory
open scoped Real

noncomputable section

namespace Sausage.G3

open Sausage Sausage.Cert1D

/-- The excess `g(m) = (φ(m) − 1)·1[m > 0]`. -/
def gEx (d : ℕ) (m : ℝ) : ℝ := if 0 < m then phiK d m - 1 else 0

/-- The radial average of the excess: `Ψ̃_d(μ) = ∫_0^1 g(tμ) t² √(1 − t²)^{d−5} dt / B_{3,d}`,
`B_{3,d} = projConst 3 d` (`PlanePolar.lean`). -/
def PsiT (d : ℕ) (μ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, gEx d (t * μ) * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5))) / projConst 3 d

/-- `3 A₅(a, T) = T³ (1 − a²T²)^{−3/2}`. -/
def A5 (a T : ℝ) : ℝ := T ^ 3 / ((1 - a ^ 2 * T ^ 2) * √(1 - a ^ 2 * T ^ 2))

/-- `3 S₅(b, T) = (3/2) b^{−5} (T^{−2} − 1)`. -/
def S5 (b T : ℝ) : ℝ := 3 / 2 * (1 / b ^ 5) * (1 / T ^ 2 - 1)

/-- `(16/π) A₆(a, T)` for `T < 1`: `(16/π) [U/(8(1 + U²)) − U/(4(1 + U²)²) + arctan U / 8] / κ³`,
`κ = √(1 − a²)`, `U = κ T/√(1 − T²)`. -/
def A6 (a T : ℝ) : ℝ :=
  let κ := √(1 - a ^ 2)
  let U := κ * T / √(1 - T ^ 2)
  16 / π * (U / (8 * (1 + U ^ 2)) - U / (4 * (1 + U ^ 2) ^ 2) + arctan U / 8) / (κ ^ 3)

/-- `(16/π) S₆(b, T) = (16/(3π)) b^{−6} (1 − T²)^{3/2} / T³`. -/
def S6 (b T : ℝ) : ℝ := 16 / (3 * π) * (1 / b ^ 6) * ((1 - T ^ 2) * √(1 - T ^ 2)) / T ^ 3

/-- `(1 − a²)^{−3/2}`, the value of `3 A₅(a, 1)` and of `(16/π) A₆(a, 1)` alike. -/
def PsiFull (a : ℝ) : ℝ := 1 / ((1 - a ^ 2) * √(1 - a ^ 2))

/-! ### The two branches of `φ` -/

private lemma aux_rad_sqrt_two_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- `φ(a) = (1/√(1 − a²))^d` for `0 < a ≤ 1/√2` (i.e. `a² ≤ 1/2`). -/
theorem phiK_eq_csc {d : ℕ} {a : ℝ} (h0 : 0 < a) (h1 : a ^ 2 ≤ 1 / 2) :
    phiK d a = (1 / √(1 - a ^ 2)) ^ d := by
  have hs := aux_rad_sqrt_two_sq
  have ha2 : a ≤ √2 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlo : π / 4 ≤ arccos a := by
    have : arccos (√2 / 2) = π / 4 := by
      rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [← this]; exact Real.arccos_le_arccos ha2
  have hhi : arccos a ≤ π / 2 := Real.arccos_le_pi_div_two.2 h0.le
  unfold phiK wKernel
  rw [if_pos h0]
  change hRad (arccos a) ^ d = _
  rw [Cert.hRad_eq_inv_sin hlo hhi, Real.sin_arccos]

/-- `φ(a) = (1/a)^d` for `1/√2 ≤ a ≤ 1` (i.e. `1/2 ≤ a² `, `a ≤ 1`). -/
theorem phiK_eq_sec {d : ℕ} {a : ℝ} (h1 : 1 / 2 ≤ a ^ 2) (h2 : a ≤ 1) (h0 : 0 < a) :
    phiK d a = (1 / a) ^ d := by
  have hs := aux_rad_sqrt_two_sq
  have ha2 : √2 / 2 ≤ a := by nlinarith [Real.sqrt_nonneg 2]
  unfold phiK wKernel
  rw [if_pos h0]
  change hRad (arccos a) ^ d = _
  rw [Cert.hRad_eq_inv_cos (Real.arccos_nonneg a) (Real.arccos_le_pi_div_four.2 ha2),
    Real.cos_arccos (by linarith) h2]

/-- The clamp `c(m) = max(m', √(1 − m'²))`, `m' = max 0 (min m 1)`. -/
private def aux_rad_c (m : ℝ) : ℝ :=
  max (max 0 (min m 1)) √(1 - (max 0 (min m 1)) ^ 2)

private lemma aux_rad_c_pos (m : ℝ) : 0 < aux_rad_c m := by
  unfold aux_rad_c
  set m' := max 0 (min m 1)
  have h0 : 0 ≤ m' := le_max_left _ _
  rcases h0.lt_or_eq with h | h
  · exact lt_of_lt_of_le h (le_max_left _ _)
  · rw [← h]; simp

private lemma aux_rad_c_cont : Continuous aux_rad_c := by
  unfold aux_rad_c; fun_prop

private lemma aux_rad_gEx_eq (d : ℕ) (m : ℝ) : gEx d m = (1 / aux_rad_c m) ^ d - 1 := by
  unfold gEx aux_rad_c
  by_cases hm : 0 < m
  · rw [if_pos hm]
    rcases le_total m 1 with h1 | h1
    · have hm' : max 0 (min m 1) = m := by
        rw [min_eq_left h1, max_eq_right hm.le]
      rw [hm']
      rcases le_total (m ^ 2) (1 / 2) with h2 | h2
      · rw [phiK_eq_csc hm h2, max_eq_right]
        rw [Real.le_sqrt hm.le (by nlinarith)]; nlinarith
      · rw [phiK_eq_sec h2 h1 hm, max_eq_left]
        rw [Real.sqrt_le_left hm.le]; nlinarith
    · have hm' : max 0 (min m 1) = 1 := by
        rw [min_eq_right h1, max_eq_right zero_le_one]
      rw [hm']
      unfold phiK wKernel
      rw [if_pos hm, Real.arccos_eq_zero.2 h1]
      change hRad 0 ^ d - 1 = _
      rw [Cert.hRad_eq_inv_cos le_rfl (by positivity)]
      simp
  · rw [if_neg hm]
    have hm' : max 0 (min m 1) = 0 := max_eq_left (min_le_of_left_le (not_lt.1 hm))
    rw [hm']
    simp

/-- `g` is continuous. -/
theorem continuous_gEx (d : ℕ) : Continuous (gEx d) := by
  have h : gEx d = fun m => (1 / aux_rad_c m) ^ d - 1 := funext (aux_rad_gEx_eq d)
  rw [h]
  exact ((continuous_const.div aux_rad_c_cont fun m => (aux_rad_c_pos m).ne').pow d).sub
    continuous_const

/-- `0 ≤ g ≤ √2^d`. -/
theorem gEx_nonneg (d : ℕ) (m : ℝ) : 0 ≤ gEx d m := by
  unfold gEx phiK wKernel
  split_ifs with h
  · have := one_le_pow₀ (n := d)
      (one_le_wRad (L := 2) le_rfl (Real.arccos_nonneg m) (Real.arccos_le_pi m))
    linarith
  · exact le_rfl

theorem gEx_le (d : ℕ) (m : ℝ) : gEx d m ≤ √2 ^ d := by
  unfold gEx phiK wKernel
  split_ifs with h
  · have h1 := one_le_wRad (L := 2) le_rfl (Real.arccos_nonneg m) (Real.arccos_le_pi m)
    have h2 := wRad_le_sqrt_two (L := 2) (Real.arccos_nonneg m)
    have := pow_le_pow_left₀ (by linarith) h2 d
    linarith
  · positivity

/-! ### The substitution `t = cos φ` -/

/-- For continuous `h` and `d ≥ 5`:
`∫_0^{π/2} h(cos φ) cos²φ sin^{d−4}φ dφ = ∫_0^1 h(t) t² √(1 − t²)^{d−5} dt`. -/
theorem integral_cos_weight {d : ℕ} (hd : 5 ≤ d) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ φ in (0 : ℝ)..(π / 2), h (cos φ) * (cos φ ^ 2 * sin φ ^ (d - 4)) =
      ∫ t in (0 : ℝ)..1, h t * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5)) := by
  set g : ℝ → ℝ := fun t => h t * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5)) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2) (f := cos)
    (f' := fun x => -sin x) (g := g) (fun x _ => Real.hasDerivAt_cos x)
    (Real.continuous_sin.neg.continuousOn) hgc
  rw [Real.cos_zero, Real.cos_pi_div_two, intervalIntegral.integral_symm 0 1] at hsub
  rw [show (∫ t in (0 : ℝ)..1, h t * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5))) =
      -∫ x in (0 : ℝ)..(π / 2), (g ∘ cos) x * -sin x by rw [hsub]; simp [hg],
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by positivity)] at hx
  have hs0 : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hx.2])
  have hsq : √(1 - cos x ^ 2) = sin x := by
    rw [← Real.sin_sq, Real.sqrt_sq hs0]
  have hd' : d - 4 = (d - 5) + 1 := by omega
  simp only [hg, Function.comp]
  rw [hsq, hd', pow_succ]; ring

/-! ### The pointwise minorant -/

/-- `projConst 3 d = ∫_0^1 t² √(1 − t²)^{d−5}` for `d ≥ 5`. -/
private lemma aux_rad_projConst_eq {d : ℕ} (hd : 5 ≤ d) :
    projConst 3 d = ∫ t in (0 : ℝ)..1, t ^ 2 * √(1 - t ^ 2) ^ (d - 5) := by
  have h := integral_cos_weight hd (h := fun _ => 1) continuous_const
  simp only [one_mul] at h
  rw [← h, projConst]
  congr 1

/-- On `[0, t₁]`, `t₁ = 1/√(a² + b²)`: `φ(tμ) ≥ (1/√(1 − t²a²))^d`. -/
theorem phiK_ge_csc {d : ℕ} {a b μ t : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hμb : μ ≤ b) (hb : b ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hT : t ^ 2 * (a ^ 2 + b ^ 2) ≤ 1) :
    (1 / √(1 - t ^ 2 * a ^ 2)) ^ d ≤ phiK d (t * μ) := by
  have hμ : 0 < μ := lt_of_lt_of_le ha haμ
  have hx0 : 0 < t * μ := mul_pos ht0 hμ
  have hx1 : t * μ ≤ 1 := by nlinarith
  have hxa : t ^ 2 * a ^ 2 ≤ (t * μ) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haμ 2) (sq_nonneg t)
  have hxb : (t * μ) ^ 2 ≤ t ^ 2 * b ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ.le hμb 2) (sq_nonneg t)
  have htb : 0 < t ^ 2 * b ^ 2 := by have := lt_of_lt_of_le hμ hμb; positivity
  have hta : t ^ 2 * a ^ 2 < 1 := by nlinarith
  have hpos : 0 < √(1 - t ^ 2 * a ^ 2) := Real.sqrt_pos.2 (by linarith)
  rcases le_total ((t * μ) ^ 2) (1 / 2) with h2 | h2
  · rw [phiK_eq_csc hx0 h2]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_sqrt (by linarith))
  · rw [phiK_eq_sec h2 hx1 hx0]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    refine one_div_le_one_div_of_le hx0 ?_
    rw [Real.le_sqrt hx0.le (by linarith)]
    nlinarith

/-- On `[t₁, 1]`: `φ(tμ) ≥ (1/(tb))^d`. -/
theorem phiK_ge_sec {d : ℕ} {a b μ t : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hμb : μ ≤ b) (hb : b ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hT : 1 ≤ t ^ 2 * (a ^ 2 + b ^ 2)) :
    (1 / (t * b)) ^ d ≤ phiK d (t * μ) := by
  have hμ : 0 < μ := lt_of_lt_of_le ha haμ
  have hx0 : 0 < t * μ := mul_pos ht0 hμ
  have hx1 : t * μ ≤ 1 := by nlinarith
  have hxb : t * μ ≤ t * b := mul_le_mul_of_nonneg_left hμb ht0.le
  have hb0 : 0 < b := lt_of_lt_of_le hμ hμb
  have hxa : t ^ 2 * a ^ 2 ≤ (t * μ) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haμ 2) (sq_nonneg t)
  rcases le_total ((t * μ) ^ 2) (1 / 2) with h2 | h2
  · rw [phiK_eq_csc hx0 h2]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  · rw [phiK_eq_sec h2 hx1 hx0]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hx0 hxb) d

/-! ### The four antiderivatives -/

private lemma aux_rad_A5_deriv {a t : ℝ} (hq : 0 < 1 - a ^ 2 * t ^ 2) :
    HasDerivAt (fun t => t ^ 3 / √(1 - a ^ 2 * t ^ 2) ^ 3 / 3)
      ((1 / √(1 - t ^ 2 * a ^ 2)) ^ 5 * (t ^ 2 * √(1 - t ^ 2) ^ (5 - 5))) t := by
  have hq' : HasDerivAt (fun t => 1 - a ^ 2 * t ^ 2) (-(a ^ 2 * (2 * t))) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (a ^ 2)).const_sub 1
  have hs := hq'.sqrt hq.ne'
  have hspos : 0 < √(1 - a ^ 2 * t ^ 2) := Real.sqrt_pos.2 hq
  have h := ((hasDerivAt_pow 3 t).div (hs.pow 3) (pow_ne_zero 3 hspos.ne')).div_const 3
  convert h using 1
  simp only [Pi.pow_apply]
  rw [show t ^ 2 * a ^ 2 = a ^ 2 * t ^ 2 by ring]
  set s := √(1 - a ^ 2 * t ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 - a ^ 2 * t ^ 2 := Real.sq_sqrt hq.le
  simp only [Nat.sub_self, pow_zero, mul_one]
  field_simp
  norm_num
  linear_combination (-3 * s ^ 2 * t ^ 2) * hs2

/-- `A5` on any `[0, T]` with `a²T² < 1` (no `a < 1` needed). -/
private lemma aux_rad_A5 {a T : ℝ} (hT0 : 0 ≤ T) (haT : a ^ 2 * T ^ 2 < 1) :
    3 * ∫ t in (0 : ℝ)..T, (1 / √(1 - t ^ 2 * a ^ 2)) ^ 5 * (t ^ 2 * √(1 - t ^ 2) ^ (5 - 5)) =
      A5 a T := by
  have hq : ∀ t ∈ Set.uIcc 0 T, 0 < 1 - a ^ 2 * t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hT0] at ht
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (sq_nonneg a)
    linarith
  have hint : IntervalIntegrable
      (fun t => (1 / √(1 - t ^ 2 * a ^ 2)) ^ 5 * (t ^ 2 * √(1 - t ^ 2) ^ (5 - 5))) volume 0 T := by
    refine (ContinuousOn.mul ?_ (by fun_prop)).intervalIntegrable
    refine ContinuousOn.pow (continuousOn_const.div (by fun_prop) fun t ht => ?_) 5
    exact (Real.sqrt_pos.2 (by rw [mul_comm]; exact hq t ht)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => aux_rad_A5_deriv (hq t ht)) hint]
  have hT := hq T Set.right_mem_uIcc
  have h3 : √(1 - a ^ 2 * T ^ 2) ^ 3 = (1 - a ^ 2 * T ^ 2) * √(1 - a ^ 2 * T ^ 2) := by
    rw [pow_succ, Real.sq_sqrt hT.le]
  unfold A5
  rw [h3]
  simp
  ring

/-- `3 ∫_0^T t² (1/√(1 − a²t²))^5 dt = A5 a T` for `0 ≤ a < 1`, `0 ≤ T ≤ 1`. -/
theorem integral_A5 {a T : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    3 * ∫ t in (0 : ℝ)..T, (1 / √(1 - t ^ 2 * a ^ 2)) ^ 5 * (t ^ 2 * √(1 - t ^ 2) ^ (5 - 5)) =
      A5 a T := by
  have h1 : T ^ 2 ≤ 1 := pow_le_one₀ hT0 hT1
  have h2 : a ^ 2 < 1 := by nlinarith
  exact aux_rad_A5 hT0 (by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a)])

private lemma aux_rad_S5_deriv {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (fun t => -(1 / (2 * b ^ 5)) * (t ^ 2)⁻¹)
      ((1 / (t * b)) ^ 5 * (t ^ 2 * √(1 - t ^ 2) ^ (5 - 5))) t := by
  have h := ((hasDerivAt_pow 2 t).inv (by positivity)).const_mul (-(1 / (2 * b ^ 5)))
  convert h using 1
  simp only [Nat.sub_self, pow_zero, mul_one]
  field_simp
  ring

/-- `3 ∫_T^1 (1/(tb))^5 t² dt = S5 b T` for `0 < b`, `0 < T ≤ 1`. -/
theorem integral_S5 {b T : ℝ} (hb : 0 < b) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    3 * ∫ t in T..(1 : ℝ), (1 / (t * b)) ^ 5 * (t ^ 2 * √(1 - t ^ 2) ^ (5 - 5)) = S5 b T := by
  have hpos : ∀ t ∈ Set.uIcc T 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hT1] at ht; linarith [ht.1]
  have hint : IntervalIntegrable
      (fun t => (1 / (t * b)) ^ 5 * (t ^ 2 * √(1 - t ^ 2) ^ (5 - 5))) volume T 1 := by
    refine (ContinuousOn.mul ?_ (by fun_prop)).intervalIntegrable
    exact ContinuousOn.pow (continuousOn_const.div (by fun_prop) fun t ht =>
      (mul_pos (hpos t ht) hb).ne') 5
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => aux_rad_S5_deriv hb (hpos t ht)) hint]
  unfold S5
  field_simp
  ring

/-- `G(U) = U/(8(1 + U²)) − U/(4(1 + U²)²) + arctan U / 8`, a primitive of `U²/(1 + U²)³`. -/
private def aux_rad_G (u : ℝ) : ℝ :=
  u / (8 * (1 + u ^ 2)) - u / (4 * (1 + u ^ 2) ^ 2) + arctan u / 8

private lemma aux_rad_G_deriv (u : ℝ) : HasDerivAt aux_rad_G (u ^ 2 / (1 + u ^ 2) ^ 3) u := by
  have h1 : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hp : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  have h := (((hasDerivAt_id u).div (hp.const_mul 8) (mul_ne_zero (by norm_num) h1)).sub
    ((hasDerivAt_id u).div ((hp.pow 2).const_mul 4)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)))).add
    ((Real.hasDerivAt_arctan u).div_const 8)
  refine h.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

private lemma aux_rad_U_deriv (κ : ℝ) {t : ℝ} (ht : t ^ 2 < 1) :
    HasDerivAt (fun t => κ * t / √(1 - t ^ 2)) (κ / √(1 - t ^ 2) ^ 3) t := by
  have hq : 0 < 1 - t ^ 2 := by linarith
  have hq' : HasDerivAt (fun t => 1 - t ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  have hs := hq'.sqrt hq.ne'
  have hspos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 hq
  have h := ((hasDerivAt_id t).const_mul κ).div hs hspos.ne'
  refine h.congr_deriv ?_
  set s := √(1 - t ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hq.le
  simp only [id, mul_one]
  field_simp
  linear_combination κ * hs2

/-- `H(t) = G(κ t/√(1 − t²))/κ³`, `κ = √(1 − a²)`. -/
private def aux_rad_H (a t : ℝ) : ℝ :=
  aux_rad_G (√(1 - a ^ 2) * t / √(1 - t ^ 2)) / √(1 - a ^ 2) ^ 3

private lemma aux_rad_H_deriv {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ht : t ^ 2 < 1) :
    HasDerivAt (aux_rad_H a)
      ((1 / √(1 - t ^ 2 * a ^ 2)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5))) t := by
  have hk : 0 < 1 - a ^ 2 := by nlinarith
  have hq : 0 < 1 - t ^ 2 := by linarith
  have hr : 0 < 1 - t ^ 2 * a ^ 2 := by nlinarith
  have hkpos : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 hk
  have hspos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 hq
  have h := ((aux_rad_G_deriv _).comp t (aux_rad_U_deriv (√(1 - a ^ 2)) ht)).div_const
    (√(1 - a ^ 2) ^ 3)
  refine h.congr_deriv ?_
  symm
  rw [div_pow, one_pow, show √(1 - t ^ 2 * a ^ 2) ^ 6 = (√(1 - t ^ 2 * a ^ 2) ^ 2) ^ 3 by ring,
    Real.sq_sqrt hr.le]
  set s := √(1 - t ^ 2) with hsdef
  set κ := √(1 - a ^ 2) with hκdef
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hq.le
  have hk2 : κ ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hk.le
  norm_num
  field_simp
  rw [show s ^ 2 + t ^ 2 * κ ^ 2 = 1 - t ^ 2 * a ^ 2 by rw [hs2, hk2]; ring]

/-- The form of `H` that stays continuous up to `t = 1`: `arctan U = arcsin(κ t/√(1 − a²t²))`,
`U/(1 + U²) = κ t s/(1 − a²t²)`, `s = √(1 − t²)`. -/
private def aux_rad_H2 (a t : ℝ) : ℝ :=
  (√(1 - a ^ 2) * t * √(1 - t ^ 2) / (8 * (1 - a ^ 2 * t ^ 2)) -
      √(1 - a ^ 2) * t * √(1 - t ^ 2) ^ 3 / (4 * (1 - a ^ 2 * t ^ 2) ^ 2) +
      arcsin (√(1 - a ^ 2) * t / √(1 - a ^ 2 * t ^ 2)) / 8) / √(1 - a ^ 2) ^ 3

private lemma aux_rad_H_eq_H2 {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ht : t ^ 2 < 1) :
    aux_rad_H a t = aux_rad_H2 a t := by
  have hk : 0 < 1 - a ^ 2 := by nlinarith
  have hq : 0 < 1 - t ^ 2 := by linarith
  have hr : 0 < 1 - a ^ 2 * t ^ 2 := by nlinarith
  unfold aux_rad_H aux_rad_H2 aux_rad_G
  congr 1
  have hspos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 hq
  have hrpos : 0 < √(1 - a ^ 2 * t ^ 2) := Real.sqrt_pos.2 hr
  set s := √(1 - t ^ 2) with hsdef
  set κ := √(1 - a ^ 2) with hκdef
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hq.le
  have hk2 : κ ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hk.le
  have hU : 1 + (κ * t / s) ^ 2 = (1 - a ^ 2 * t ^ 2) / s ^ 2 := by
    field_simp
    rw [hs2, hk2]; ring
  rw [Real.arctan_eq_arcsin, hU, Real.sqrt_div hr.le, Real.sqrt_sq hspos.le]
  rw [show κ * t / s / (√(1 - a ^ 2 * t ^ 2) / s) = κ * t / √(1 - a ^ 2 * t ^ 2) by
    field_simp]
  field_simp

private lemma aux_rad_H2_cont {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ContinuousOn (aux_rad_H2 a) (Set.Icc 0 1) := by
  have hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - a ^ 2 * t ^ 2 := by
    intro t ht
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1 ht.2 (n := 2)) (sq_nonneg a)
    nlinarith
  have hk : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  unfold aux_rad_H2
  fun_prop (disch := (intro x hx; have h := hr x hx; first
    | exact (mul_pos (by norm_num) h).ne'
    | exact (mul_pos (by norm_num) (pow_pos h 2)).ne'
    | exact (Real.sqrt_pos.2 h).ne'
    | exact (pow_pos hk 3).ne'
    | norm_num))

private lemma aux_rad_pos_r {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - t ^ 2 * a ^ 2 := by
  have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
  have h2 : a ^ 2 < 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg a)]

/-- `∫_0^T` of the `d = 6` csc integrand is `H(T) − H(0)` for `T < 1`. -/
private lemma aux_rad_int_cont6 {a T : ℝ} (hT0 : 0 ≤ T)
    (haT : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < 1 - t ^ 2 * a ^ 2) :
    IntervalIntegrable
      (fun t => (1 / √(1 - t ^ 2 * a ^ 2)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5))) volume 0 T := by
  refine (ContinuousOn.mul ?_ (by fun_prop)).intervalIntegrable
  refine ContinuousOn.pow (continuousOn_const.div (by fun_prop) fun t ht => ?_) 6
  rw [Set.uIcc_of_le hT0] at ht
  exact (Real.sqrt_pos.2 (haT t ht)).ne'

/-- `(16/π) ∫_0^T t² √(1 − t²) (1/√(1 − a²t²))^6 dt = A6 a T` for `0 ≤ a < 1`, `0 ≤ T < 1`. -/
theorem integral_A6 {a T : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    16 / π * ∫ t in (0 : ℝ)..T, (1 / √(1 - t ^ 2 * a ^ 2)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5)) =
      A6 a T := by
  have hsq : ∀ t ∈ Set.uIcc 0 T, t ^ 2 < 1 := by
    intro t ht; rw [Set.uIcc_of_le hT0] at ht; nlinarith [ht.1, ht.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => aux_rad_H_deriv ha0 ha1 (hsq t ht))
    (aux_rad_int_cont6 hT0 fun t ht => aux_rad_pos_r ha0 ha1 ht.1 (by linarith [ht.2]))]
  simp only [aux_rad_H, aux_rad_G, A6, mul_zero, zero_div, Real.arctan_zero]
  ring

/-- `(16/π) ∫_0^1 t² √(1 − t²) (1/√(1 − a²t²))^6 dt = (1 − a²)^{−3/2}` for `0 ≤ a < 1`. -/
theorem integral_A6_full {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    16 / π * ∫ t in (0 : ℝ)..1, (1 / √(1 - t ^ 2 * a ^ 2)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5)) =
      PsiFull a := by
  have hk : 0 < 1 - a ^ 2 := by nlinarith
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (aux_rad_H2 a)
      ((1 / √(1 - t ^ 2 * a ^ 2)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5))) t := by
    intro t ht
    refine (aux_rad_H_deriv ha0 ha1 (by nlinarith [ht.1, ht.2])).congr_of_eventuallyEq ?_
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
      (show t ∈ Set.Ioo (-1 : ℝ) 1 from ⟨by linarith [ht.1], ht.2⟩)) fun y hy => ?_
    exact (aux_rad_H_eq_H2 ha0 ha1 (by nlinarith [hy.1, hy.2])).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (aux_rad_H2_cont ha0 ha1)
    hderiv (aux_rad_int_cont6 zero_le_one fun t ht => aux_rad_pos_r ha0 ha1 ht.1 ht.2)]
  have hkpos : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 hk
  have hk2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hk.le
  simp only [aux_rad_H2, PsiFull, one_pow, mul_one, sub_self, Real.sqrt_zero, mul_zero, zero_div,
    zero_pow (n := 3) (by norm_num), Real.arcsin_zero, zero_mul, sub_zero, zero_add]
  rw [div_self hkpos.ne', Real.arcsin_one,
    show √(1 - a ^ 2) ^ 3 = (1 - a ^ 2) * √(1 - a ^ 2) by rw [pow_succ, hk2]]
  field_simp
  ring

private lemma aux_rad_S6_deriv {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun t => -(1 / (3 * b ^ 6)) * (√(1 - t ^ 2) ^ 3 / t ^ 3))
      ((1 / (t * b)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5))) t := by
  have hq : 0 < 1 - t ^ 2 := by nlinarith
  have hq' : HasDerivAt (fun t => 1 - t ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub 1
  have hs := hq'.sqrt hq.ne'
  have hspos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 hq
  have h := ((hs.pow 3).div (hasDerivAt_pow 3 t) (by positivity)).const_mul (-(1 / (3 * b ^ 6)))
  convert h using 1
  simp only [Pi.pow_apply]
  set s := √(1 - t ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hq.le
  norm_num
  field_simp
  linear_combination -hs2

/-- `(16/π) ∫_T^1 (1/(tb))^6 t² √(1 − t²) dt = S6 b T` for `0 < b`, `0 < T ≤ 1`. -/
theorem integral_S6 {b T : ℝ} (hb : 0 < b) (hT0 : 0 < T) (hT1 : T ≤ 1) :
    16 / π * ∫ t in T..(1 : ℝ), (1 / (t * b)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5)) = S6 b T := by
  have hint : IntervalIntegrable
      (fun t => (1 / (t * b)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5))) volume T 1 := by
    refine (ContinuousOn.mul ?_ (by fun_prop)).intervalIntegrable
    refine ContinuousOn.pow (continuousOn_const.div (by fun_prop) fun t ht => ?_) 6
    rw [Set.uIcc_of_le hT1] at ht
    exact (mul_pos (by linarith [ht.1]) hb).ne'
  have hcont : ContinuousOn (fun t => -(1 / (3 * b ^ 6)) * (√(1 - t ^ 2) ^ 3 / t ^ 3))
      (Set.Icc T 1) := by
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
    exact (pow_pos (by linarith [ht.1]) 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT1 hcont
    (fun t ht => aux_rad_S6_deriv hb (by linarith [ht.1]) ht.2) hint]
  have hq : 0 ≤ 1 - T ^ 2 := by nlinarith
  have h3 : √(1 - T ^ 2) ^ 3 = (1 - T ^ 2) * √(1 - T ^ 2) := by
    rw [pow_succ, Real.sq_sqrt hq]
  unfold S6
  rw [h3]
  norm_num
  field_simp

/-- `projConst 3 5 = 1/3`, `projConst 3 6 = π/16`. -/
theorem projConst_three_five : projConst 3 5 = 1 / 3 := by
  rw [aux_rad_projConst_eq le_rfl]
  norm_num

theorem projConst_three_six : projConst 3 6 = π / 16 := by
  rw [projConst]
  show ∫ φ in (0 : ℝ)..(π / 2), cos φ ^ 2 * sin φ ^ 2 = π / 16
  have := integral_sin_sq_mul_cos_sq (a := 0) (b := π / 2)
  rw [show (4 : ℝ) * (π / 2) = 2 * π by ring, Real.sin_two_pi] at this
  simp_rw [mul_comm (cos _ ^ 2)]
  rw [this]; simp; ring

/-! ### The cell minorant, integrated -/

private lemma aux_rad_w_cont (d : ℕ) : Continuous fun t : ℝ => t ^ 2 * √(1 - t ^ 2) ^ (d - 5) := by
  fun_prop

private lemma aux_rad_w_nonneg (d : ℕ) (t : ℝ) : 0 ≤ t ^ 2 * √(1 - t ^ 2) ^ (d - 5) := by
  positivity

private lemma aux_rad_F_cont (d : ℕ) (μ : ℝ) :
    Continuous fun t : ℝ => gEx d (t * μ) * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5)) :=
  ((continuous_gEx d).comp (continuous_id.mul continuous_const)).mul (aux_rad_w_cont d)

/-- `∫_0^1 t² √(1 − t²)^{d−5} ≤ projConst 3 d` (equality for `d ≥ 5`; `1/3 ≤ π/4` below). -/
private lemma aux_rad_w_int_le (d : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ 2 * √(1 - t ^ 2) ^ (d - 5) ≤ projConst 3 d := by
  rcases le_or_gt 5 d with hd | hd
  · rw [aux_rad_projConst_eq hd]
  · have h5 : d - 5 = 0 := by omega
    have h4 : d - 3 - 1 = 0 := by omega
    rw [h5, projConst, h4]
    simp only [pow_zero, mul_one, integral_pow, integral_cos_sq, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    norm_num
    linarith [Real.pi_gt_three]

/-- The integrated split minorant, any `d ≥ 5`: with `w(t) = t² √(1 − t²)^{d−5}`,
`∫_0^{T₁} (1/√(1 − t²a²))^d w + ∫_{T₂}^1 (1/(tb))^d w − B ≤ ∫_0^1 g(tμ) w`. -/
private lemma aux_rad_split {d : ℕ} (hd : 5 ≤ d) {a b μ T₁ T₂ : ℝ} (ha : 0 < a) (haμ : a ≤ μ)
    (hμb : μ ≤ b) (hb : b ≤ 1) (hT0 : 0 ≤ T₁) (hT12 : T₁ ≤ T₂) (hT2 : T₂ ≤ 1)
    (h1 : T₁ ^ 2 * (a ^ 2 + b ^ 2) ≤ 1) (h2 : T₂ = 1 ∨ 1 ≤ T₂ ^ 2 * (a ^ 2 + b ^ 2)) :
    (∫ t in (0 : ℝ)..T₁, (1 / √(1 - t ^ 2 * a ^ 2)) ^ d * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5))) +
        (∫ t in T₂..(1 : ℝ), (1 / (t * b)) ^ d * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5))) -
        projConst 3 d ≤
      ∫ t in (0 : ℝ)..1, gEx d (t * μ) * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5)) := by
  set w : ℝ → ℝ := fun t => t ^ 2 * √(1 - t ^ 2) ^ (d - 5) with hw
  set F : ℝ → ℝ := fun t => gEx d (t * μ) * w t with hF
  have hwc : Continuous w := aux_rad_w_cont d
  have hFc : Continuous F := aux_rad_F_cont d μ
  have hb0 : 0 < b := lt_of_lt_of_le ha (haμ.trans hμb)
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le (haμ.trans hμb) 2
  -- splitting `[0, 1]` at `T₁ ≤ T₂`
  have hFsplit : ∫ t in (0 : ℝ)..1, F t =
      (∫ t in (0 : ℝ)..T₁, F t) + (∫ t in T₁..T₂, F t) + ∫ t in T₂..(1 : ℝ), F t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _)]
  have hWsplit : projConst 3 d =
      (∫ t in (0 : ℝ)..T₁, w t) + (∫ t in T₁..T₂, w t) + ∫ t in T₂..(1 : ℝ), w t := by
    rw [aux_rad_projConst_eq hd,
      intervalIntegral.integral_add_adjacent_intervals (hwc.intervalIntegrable _ _)
        (hwc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hwc.intervalIntegrable _ _)
        (hwc.intervalIntegrable _ _)]
  -- the middle piece
  have hmidF : 0 ≤ ∫ t in T₁..T₂, F t :=
    intervalIntegral.integral_nonneg hT12 fun t _ =>
      mul_nonneg (gEx_nonneg d _) (aux_rad_w_nonneg d t)
  have hmidW : 0 ≤ ∫ t in T₁..T₂, w t :=
    intervalIntegral.integral_nonneg hT12 fun t _ => aux_rad_w_nonneg d t
  -- the csc piece on `[0, T₁]`
  have hr : ∀ t ∈ Set.Icc (0 : ℝ) T₁, 0 < 1 - t ^ 2 * a ^ 2 := by
    intro t ht
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (sq_nonneg a)
    nlinarith
  have hcI : IntervalIntegrable (fun t => (1 / √(1 - t ^ 2 * a ^ 2)) ^ d * w t) volume 0 T₁ := by
    refine (ContinuousOn.mul ?_ hwc.continuousOn).intervalIntegrable
    refine ContinuousOn.pow (continuousOn_const.div (by fun_prop) fun t ht => ?_) d
    rw [Set.uIcc_of_le hT0] at ht
    exact (Real.sqrt_pos.2 (hr t ht)).ne'
  have hpiece1 : (∫ t in (0 : ℝ)..T₁, (1 / √(1 - t ^ 2 * a ^ 2)) ^ d * w t) -
      (∫ t in (0 : ℝ)..T₁, w t) ≤ ∫ t in (0 : ℝ)..T₁, F t := by
    rw [← intervalIntegral.integral_sub hcI (hwc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hT0 (hcI.sub (hwc.intervalIntegrable _ _))
      (hFc.intervalIntegrable _ _) fun t ht => ?_
    simp only [hF]
    rw [← sub_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (aux_rad_w_nonneg d t)
    rcases ht.1.lt_or_eq with ht0 | ht0
    · have hμ : 0 < μ := lt_of_lt_of_le ha haμ
      unfold gEx
      rw [if_pos (mul_pos ht0 hμ)]
      have hT : t ^ 2 * (a ^ 2 + b ^ 2) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (by positivity)) h1
      linarith [phiK_ge_csc (d := d) ha haμ hμb hb ht0 (by linarith [ht.2]) hT]
    · rw [← ht0]
      simp [gEx_nonneg]
  -- the sec piece on `[T₂, 1]`
  have hpiece3 : (∫ t in T₂..(1 : ℝ), (1 / (t * b)) ^ d * w t) -
      (∫ t in T₂..(1 : ℝ), w t) ≤ ∫ t in T₂..(1 : ℝ), F t := by
    rcases h2 with h2 | h2
    · subst h2; simp
    have hT2pos : 0 < T₂ := by
      rcases hT0.trans hT12 |>.lt_or_eq with h | h
      · exact h
      · rw [← h] at h2; norm_num at h2
    have hsI : IntervalIntegrable (fun t => (1 / (t * b)) ^ d * w t) volume T₂ 1 := by
      refine (ContinuousOn.mul ?_ hwc.continuousOn).intervalIntegrable
      refine ContinuousOn.pow (continuousOn_const.div (by fun_prop) fun t ht => ?_) d
      rw [Set.uIcc_of_le hT2] at ht
      exact (mul_pos (by linarith [ht.1]) hb0).ne'
    rw [← intervalIntegral.integral_sub hsI (hwc.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hT2 (hsI.sub (hwc.intervalIntegrable _ _))
      (hFc.intervalIntegrable _ _) fun t ht => ?_
    simp only [hF]
    rw [← sub_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (aux_rad_w_nonneg d t)
    have ht0 : 0 < t := lt_of_lt_of_le hT2pos ht.1
    have hμ : 0 < μ := lt_of_lt_of_le ha haμ
    unfold gEx
    rw [if_pos (mul_pos ht0 hμ)]
    have hT : 1 ≤ t ^ 2 * (a ^ 2 + b ^ 2) :=
      le_trans h2 (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hT2pos.le ht.1 2) (by positivity))
    linarith [phiK_ge_sec (d := d) ha haμ hμb hb ht0 ht.2 hT]
  change _ ≤ ∫ t in (0 : ℝ)..1, F t
  linarith

/-- The split minorant divided by `B = projConst 3 d`. -/
private lemma aux_rad_PsiT_ge {d : ℕ} (hd : 5 ≤ d) {a b μ T₁ T₂ : ℝ} (ha : 0 < a) (haμ : a ≤ μ)
    (hμb : μ ≤ b) (hb : b ≤ 1) (hT0 : 0 ≤ T₁) (hT12 : T₁ ≤ T₂) (hT2 : T₂ ≤ 1)
    (h1 : T₁ ^ 2 * (a ^ 2 + b ^ 2) ≤ 1) (h2 : T₂ = 1 ∨ 1 ≤ T₂ ^ 2 * (a ^ 2 + b ^ 2)) :
    ((∫ t in (0 : ℝ)..T₁, (1 / √(1 - t ^ 2 * a ^ 2)) ^ d * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5))) +
        (∫ t in T₂..(1 : ℝ), (1 / (t * b)) ^ d * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5)))) /
        projConst 3 d - 1 ≤ PsiT d μ := by
  have hB := projConst_pos 3 d
  unfold PsiT
  have e : ∀ x : ℝ, x / projConst 3 d - 1 = (x - projConst 3 d) / projConst 3 d :=
    fun x => by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (aux_rad_split hd ha haμ hμb hb hT0 hT12 hT2 h1 h2) hB.le

/-- When `a² + b² ≤ 1` the csc branch minorises `φ(tμ)` on all of `[0, 1]`:
`Ψ̃_d(μ) ≥ (1 − a²)^{−3/2} − 1` for `μ ∈ [a, b]`, `d ∈ {5, 6}`. -/
theorem PsiT_ge_full {d : ℕ} (hd : d = 5 ∨ d = 6) {a b μ : ℝ} (ha : 0 < a) (haμ : a ≤ μ)
    (hμb : μ ≤ b) (hb : b ≤ 1) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    PsiFull a - 1 ≤ PsiT d μ := by
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le (haμ.trans hμb) 2
  have ha1 : a < 1 := by nlinarith
  rcases hd with rfl | rfl
  · have key := aux_rad_PsiT_ge le_rfl ha haμ hμb hb zero_le_one le_rfl le_rfl
      (by linarith) (Or.inl rfl)
    rw [intervalIntegral.integral_same, add_zero, projConst_three_five] at key
    have hA := integral_A5 ha.le ha1 zero_le_one le_rfl
    have hA1 : A5 a 1 = PsiFull a := by simp [A5, PsiFull]
    have e : ∀ x : ℝ, x / (1 / 3) = 3 * x := fun x => by ring
    rw [e] at key
    linarith
  · have key := aux_rad_PsiT_ge (d := 6) (by norm_num) ha haμ hμb hb zero_le_one le_rfl le_rfl
      (by linarith) (Or.inl rfl)
    rw [intervalIntegral.integral_same, add_zero, projConst_three_six] at key
    have hA := integral_A6_full ha.le ha1
    have e : ∀ x : ℝ, x / (π / 16) = 16 / π * x := fun x => by
      field_simp [Real.pi_pos.ne']
    rw [e] at key
    linarith

/-- The split minorant: for `0 ≤ T₁ ≤ T₂ ≤ 1` with `T₁²(a² + b²) ≤ 1` and `1 ≤ T₂²(a² + b²)`,
`T₁ < 1`: `Ψ̃_5(μ) ≥ A5 a T₁ + S5 b T₂ − 1` for `μ ∈ [a, b]` (the piece on `[T₁, T₂]` is dropped,
its integrand being `≥ 0`). -/
theorem PsiT_ge_split5 {a b μ T₁ T₂ : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hμb : μ ≤ b) (hb : b ≤ 1)
    (hT0 : 0 ≤ T₁) (hT12 : T₁ ≤ T₂) (hT2 : T₂ ≤ 1) (hT1' : T₁ < 1) (h1 : T₁ ^ 2 * (a ^ 2 + b ^ 2) ≤ 1)
    (h2 : 1 ≤ T₂ ^ 2 * (a ^ 2 + b ^ 2)) :
    A5 a T₁ + S5 b T₂ - 1 ≤ PsiT 5 μ := by
  have hb0 : 0 < b := lt_of_lt_of_le ha (haμ.trans hμb)
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le (haμ.trans hμb) 2
  have hT2pos : 0 < T₂ := by
    rcases (hT0.trans hT12).lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; norm_num at h2
  have key := aux_rad_PsiT_ge le_rfl ha haμ hμb hb hT0 hT12 hT2 h1 (Or.inr h2)
  rw [projConst_three_five] at key
  have hA := aux_rad_A5 hT0 (a := a)
    (by nlinarith [mul_le_mul_of_nonneg_left hab2 (sq_nonneg T₁)])
  have hS := integral_S5 hb0 hT2pos hT2
  have e : ∀ x : ℝ, x / (1 / 3) = 3 * x := fun x => by ring
  rw [e] at key
  linarith

/-- The same at `d = 6`: `Ψ̃_6(μ) ≥ A6 a T₁ + S6 b T₂ − 1`. -/
theorem PsiT_ge_split6 {a b μ T₁ T₂ : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hμb : μ ≤ b) (hb : b ≤ 1)
    (hT0 : 0 ≤ T₁) (hT12 : T₁ ≤ T₂) (hT2 : T₂ ≤ 1) (hT1' : T₁ < 1) (h1 : T₁ ^ 2 * (a ^ 2 + b ^ 2) ≤ 1)
    (h2 : 1 ≤ T₂ ^ 2 * (a ^ 2 + b ^ 2)) :
    A6 a T₁ + S6 b T₂ - 1 ≤ PsiT 6 μ := by
  have hb0 : 0 < b := lt_of_lt_of_le ha (haμ.trans hμb)
  have hT2pos : 0 < T₂ := by
    rcases (hT0.trans hT12).lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; norm_num at h2
  have key := aux_rad_PsiT_ge (d := 6) (by norm_num) ha haμ hμb hb hT0 hT12 hT2 h1 (Or.inr h2)
  rw [projConst_three_six] at key
  have hA : A6 a T₁ ≤ 16 / π * ∫ t in (0 : ℝ)..T₁,
      (1 / √(1 - t ^ 2 * a ^ 2)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5)) := by
    rcases lt_or_ge a 1 with ha1 | ha1
    · exact (integral_A6 ha.le ha1 hT0 hT1').ge
    · have ha1' : a = 1 := le_antisymm (haμ.trans (hμb.trans hb)) ha1
      have h0 : A6 a T₁ = 0 := by simp [A6, ha1']
      rw [h0]
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT0 fun t _ =>
        mul_nonneg (by positivity) (by positivity))
  have hS := integral_S6 hb0 hT2pos hT2
  have e : ∀ x : ℝ, x / (π / 16) = 16 / π * x := fun x => by
    field_simp [Real.pi_pos.ne']
  rw [e, mul_add] at key
  linarith

/-- `0 ≤ Ψ̃_d`, and `Ψ̃_d ≤ √2^d` (for the chart lemma's boundedness). -/
theorem PsiT_nonneg (d : ℕ) (μ : ℝ) : 0 ≤ PsiT d μ := by
  unfold PsiT
  exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun t _ =>
    mul_nonneg (gEx_nonneg d _) (aux_rad_w_nonneg d t)) (projConst_pos 3 d).le

theorem PsiT_le (d : ℕ) (μ : ℝ) : PsiT d μ ≤ √2 ^ d := by
  unfold PsiT
  have hB := projConst_pos 3 d
  rw [div_le_iff₀ hB]
  calc ∫ t in (0 : ℝ)..1, gEx d (t * μ) * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5))
      ≤ ∫ t in (0 : ℝ)..1, √2 ^ d * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5)) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((aux_rad_F_cont d μ).intervalIntegrable _ _)
          ((continuous_const.mul (aux_rad_w_cont d)).intervalIntegrable _ _)
          fun t _ => mul_le_mul_of_nonneg_right (gEx_le d _) (aux_rad_w_nonneg d t)
    _ = √2 ^ d * ∫ t in (0 : ℝ)..1, t ^ 2 * √(1 - t ^ 2) ^ (d - 5) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ √2 ^ d * projConst 3 d :=
        mul_le_mul_of_nonneg_left (aux_rad_w_int_le d) (by positivity)

/-- `Ψ̃_d` is continuous (a parametric integral of a continuous integrand). -/
theorem continuous_PsiT (d : ℕ) : Continuous (PsiT d) := by
  unfold PsiT
  refine Continuous.div_const ?_ _
  have hf : Continuous fun p : ℝ × ℝ =>
      gEx d (p.2 * p.1) * (p.2 ^ 2 * √(1 - p.2 ^ 2) ^ (d - 5)) :=
    ((continuous_gEx d).comp (continuous_snd.mul continuous_fst)).mul
      ((aux_rad_w_cont d).comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun μ t => gEx d (t * μ) * (t ^ 2 * √(1 - t ^ 2) ^ (d - 5))) hf 0 1

#print axioms PsiT_ge_split5
#print axioms PsiT_ge_split6
#print axioms PsiT_ge_full
#print axioms continuous_PsiT

/-! ### Dropping everything beyond `T₁` (used by the kernel when its enclosure of
`1/√(a² + b²)` reaches `1`): two corollaries of the split lemmas' proofs, statements FROZEN
(lane `leang3`, helper `leang3-radial2`). -/

/-- `Ψ̃_5(μ) ≥ A5 a T₁ − 1` for `μ ∈ [a, b]`, `0 ≤ T₁ ≤ 1`, `T₁²(a² + b²) ≤ 1` (the csc branch
minorises `φ(tμ)` on `[0, T₁]`, and the integrand is `≥ 0` on `[T₁, 1]`). -/
theorem PsiT_ge_A5 {a b μ T₁ : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hμb : μ ≤ b) (hb : b ≤ 1)
    (hT0 : 0 ≤ T₁) (hT1 : T₁ ≤ 1) (h1 : T₁ ^ 2 * (a ^ 2 + b ^ 2) ≤ 1) :
    A5 a T₁ - 1 ≤ PsiT 5 μ := by
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le (haμ.trans hμb) 2
  have key := aux_rad_PsiT_ge le_rfl ha haμ hμb hb hT0 hT1 le_rfl h1 (Or.inl rfl)
  rw [intervalIntegral.integral_same, add_zero, projConst_three_five] at key
  have hA := aux_rad_A5 hT0 (a := a)
    (by nlinarith [mul_le_mul_of_nonneg_left hab2 (sq_nonneg T₁)])
  have e : ∀ x : ℝ, x / (1 / 3) = 3 * x := fun x => by ring
  rw [e] at key
  linarith

/-- The same at `d = 6`, with `T₁ < 1` (where `A6` is the integral). -/
theorem PsiT_ge_A6 {a b μ T₁ : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hμb : μ ≤ b) (hb : b ≤ 1)
    (hT0 : 0 ≤ T₁) (hT1 : T₁ < 1) (h1 : T₁ ^ 2 * (a ^ 2 + b ^ 2) ≤ 1) :
    A6 a T₁ - 1 ≤ PsiT 6 μ := by
  have key := aux_rad_PsiT_ge (d := 6) (by norm_num) ha haμ hμb hb hT0 hT1.le le_rfl h1
    (Or.inl rfl)
  rw [intervalIntegral.integral_same, add_zero, projConst_three_six] at key
  have hA : A6 a T₁ ≤ 16 / π * ∫ t in (0 : ℝ)..T₁,
      (1 / √(1 - t ^ 2 * a ^ 2)) ^ 6 * (t ^ 2 * √(1 - t ^ 2) ^ (6 - 5)) := by
    rcases lt_or_ge a 1 with ha1 | ha1
    · exact (integral_A6 ha.le ha1 hT0 hT1).ge
    · have ha1' : a = 1 := le_antisymm (haμ.trans (hμb.trans hb)) ha1
      have h0 : A6 a T₁ = 0 := by simp [A6, ha1']
      rw [h0]
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT0 fun t _ =>
        mul_nonneg (by positivity) (by positivity))
  have e : ∀ x : ℝ, x / (π / 16) = 16 / π * x := fun x => by
    field_simp [Real.pi_pos.ne']
  rw [e] at key
  linarith

#print axioms PsiT_ge_A5
#print axioms PsiT_ge_A6

end Sausage.G3
