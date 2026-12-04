import SausageLean.Small.P55PartsVol
import SausageLean.Small.P55WeightDefs
import SausageLean.EndCell

/-!
# The `x`-integral of the rate of `Ξ`: cells, weights and the bracket

`eq:layer-rate` at `d = 5` for `Ξ` on a pair of a 3-code is
`R = [(2 − K) J(π/2) + K ∫_0^{π/2} w₂′(x) J(x) dx]/(5κ₅)` (`rateParXi`), with
`J(x) = −⅔ vol + κ(x) cap` on the wall `B_ρ ∩ {⟨w, n⟩ ≥ τ cos x}`, `ρ = √(1 − 2cos²x/(1 + g))`.
This file proves that `rateLo` (`Small/P55PartsDefs.lean`) is a lower end of `R` for every pair
cosine `g` and wall parameter `τ` in the enclosures it is given (`rateLo_le`), by the bound
displayed after `lem:parts-mono`:

* `w₂ = sec⁵` on `[0, π/4]` and `csc⁵` on `[π/4, π/2]` (`wKernel_sec`, `wKernel_csc`), with
  derivatives `5 sin/cos⁶ ≥ 0` and `−5 cos/sin⁶ ≤ 0` inside (`deriv_wKernel_sec`,
  `deriv_wKernel_csc`); so on a piece of one sign, `∫ w₂′ J` is at least the weight
  `w₂(x_b) − w₂(x_a)` times the lower end of `J` (sign `+`) or its upper end (sign `−`)
  (`piece_lower`);
* the kernel's coefficient `κ(x) = coefX x` is non-decreasing, and the checker's integer tests
  place a cell's ends against `x₋` and `π/2 − x₋` exactly (`coefR_le`, `le_coefL`);
* on a cell, `ρ` and the clamp of `t` lie between the corner values (`lem:parts-mono`
  `it:pm-cell`: `rhoLo_le`, `le_rhoHi`, `tLo_le`, `le_tHi`), and the kernel between `lamLo` and
  `lamHi` (`Small/P55PartsVol.lean`).
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI

/-! ## The meaning of a `τ` enclosure -/

/-- `τ` lies in the enclosure `e` at scale `2^p` (an absent end is infinite). -/
def TauE.Mem (p : Nat) (e : TauE) (τ : ℝ) : Prop :=
  (∀ v, e.lo = some v → (v : ℝ) / 2 ^ p ≤ τ) ∧ (∀ v, e.hi = some v → τ ≤ (v : ℝ) / 2 ^ p)

/-! ## The kernel's coefficient -/

/-- `κ(x)`: `½` on `[0, x₋]`, `1` on `(x₋, π/2 − x₋)`, `5/4` from `π/2 − x₋` on. -/
def coefX (x : ℝ) : ℝ :=
  if x ≤ xMinus 5 then 1 / 2 else if x < π / 2 - xMinus 5 then 1 else 5 / 4

theorem kernXi_eq (x v c : ℝ) : kernXi x v c = -(2 / 3) * v + coefX x * c := by
  unfold kernXi coefX; split_ifs <;> ring

/-- The integrand of `R^Ξ`: the kernel at `x` on the wall of the pair `(g, τ)`. -/
def lamXi (g τ x : ℝ) : ℝ := kernXi x (vol3 (wallRho g x)) (cap3 (wallRho g x) (τ * cos x))

theorem rateParXi_eq (g τ : ℝ) :
    rateParXi g τ = rateOf (kernXiEnd (vol3 1) (cap3 1 0)) (lamXi g τ) := rfl

theorem lamXi_eq (g τ x : ℝ) : lamXi g τ x = kernJ (coefX x) (wallRho g x) (τ * cos x) := by
  have h0 : 0 ≤ wallRho g x := sqrt_nonneg _
  unfold lamXi kernJ
  rw [kernXi_eq, vol3_eq h0, cap3_eq h0]

/-! ## The constants `x₋`, `π/4`, `π/2 − x₋` -/

private lemma aux_px_c5 : cM ^ 5 = 8 / 15 := by
  unfold cM
  rw [show (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private lemma aux_px_c0 : 0 < cM := by unfold cM; positivity

private lemma aux_px_c1 : cM < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 5
  rw [one_pow, aux_px_c5] at this
  norm_num at this

private lemma aux_px_c_sq : 1 / 2 < cM ^ 2 := by
  have h0 := aux_px_c0
  by_contra h
  replace h := not_lt.1 h
  have h4 : cM ^ 4 ≤ 1 / 4 := by nlinarith
  have : cM ^ 5 ≤ 1 / 4 := by
    calc cM ^ 5 = cM * cM ^ 4 := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul aux_px_c1.le h4 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [aux_px_c5]

private lemma aux_px_xMinus : xMinus 5 = arccos cM := by
  unfold xMinus cM
  rw [K_five]
  norm_num

/-- `s₋ = sin x₋ = √(1 − c²)`, the cosine of `π/2 − x₋`. -/
private def aux_px_s : ℝ := √(1 - cM ^ 2)

private lemma aux_px_s_cos : cos (π / 2 - xMinus 5) = aux_px_s := by
  rw [cos_pi_div_two_sub, aux_px_xMinus, sin_arccos]; rfl

private lemma aux_px_x_nonneg : 0 ≤ xMinus 5 := by rw [aux_px_xMinus]; exact arccos_nonneg _

private lemma aux_px_x_lt : xMinus 5 < π / 4 := by
  rw [aux_px_xMinus]
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hlt : √2 / 2 < cM := by nlinarith [Real.sqrt_nonneg 2, aux_px_c0, aux_px_c_sq]
  have h := arccos_lt_arccos (by linarith [Real.sqrt_nonneg 2] : (-1 : ℝ) ≤ √2 / 2) hlt
    aux_px_c1.le
  rwa [← Real.cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])] at h

/-- `arccos y` against `x₋` and `π/2 − x₋`, for `y ∈ [0, 1]`. -/
private lemma aux_px_arccos_ge_xm {y : ℝ} (hy : y ≤ cM) : xMinus 5 ≤ arccos y := by
  rw [aux_px_xMinus]; exact arccos_le_arccos hy

private lemma aux_px_arccos_le_xm {y : ℝ} (hy : cM ≤ y) : arccos y ≤ xMinus 5 := by
  rw [aux_px_xMinus]; exact arccos_le_arccos hy

private lemma aux_px_arccos_ge_xp {y : ℝ} (hy : y ≤ aux_px_s) : π / 2 - xMinus 5 ≤ arccos y := by
  have h0 := aux_px_x_nonneg
  have h1 := aux_px_x_lt
  rw [← arccos_cos (x := π / 2 - xMinus 5) (by linarith) (by linarith [pi_pos]), aux_px_s_cos]
  exact arccos_le_arccos hy

private lemma aux_px_arccos_le_xp {y : ℝ} (hy : aux_px_s ≤ y) : arccos y ≤ π / 2 - xMinus 5 := by
  have h0 := aux_px_x_nonneg
  have h1 := aux_px_x_lt
  rw [← arccos_cos (x := π / 2 - xMinus 5) (by linarith) (by linarith [pi_pos]), aux_px_s_cos]
  exact arccos_le_arccos hy

/-! ## The checker's exact tests -/

private lemma aux_px_cast_pow (p k : Nat) : ((twoPow (k * p) : Int) : ℝ) = ((2 : ℝ) ^ p) ^ k := by
  rw [twoPow_cast, ← pow_mul, mul_comm]

/-- `¬ ltXm` puts `x = arccos(c/2^p)` at or beyond `x₋`. -/
theorem xm_le_of_not_ltXm {p : Nat} {c : Int} (hc : 0 ≤ c) (h : ltXm p c = false) :
    xMinus 5 ≤ arccos ((c : ℝ) / 2 ^ p) := by
  apply aux_px_arccos_ge_xm
  have h2p := twoPow_cast_pos p
  have hi : 15 * (c * c * c * c * c) ≤ 8 * twoPow (5 * p) := by
    simpa [ltXm, ile_iff] using h
  have hr : (15 : ℝ) * (c : ℝ) ^ 5 ≤ 8 * ((2 : ℝ) ^ p) ^ 5 := by
    rw [← aux_px_cast_pow]; exact_mod_cast (by ring_nf; ring_nf at hi; linarith)
  have hy : ((c : ℝ) / 2 ^ p) ^ 5 ≤ cM ^ 5 := by
    rw [aux_px_c5, div_pow, div_le_iff₀ (by positivity)]; linarith
  exact (pow_le_pow_iff_left₀ (div_nonneg (by exact_mod_cast hc) h2p.le) aux_px_c0.le
    (by norm_num)).1 hy

/-- `leXm` puts `x = arccos(c/2^p)` at or before `x₋`. -/
theorem le_xm_of_leXm {p : Nat} {c : Int} (hc : 0 ≤ c) (h : leXm p c = true) :
    arccos ((c : ℝ) / 2 ^ p) ≤ xMinus 5 := by
  apply aux_px_arccos_le_xm
  have h2p := twoPow_cast_pos p
  have hi : 8 * twoPow (5 * p) ≤ 15 * (c * c * c * c * c) := by
    simpa [leXm, ile_iff] using h
  have hr : 8 * ((2 : ℝ) ^ p) ^ 5 ≤ (15 : ℝ) * (c : ℝ) ^ 5 := by
    rw [← aux_px_cast_pow]; exact_mod_cast (by ring_nf; ring_nf at hi; linarith)
  have hy : cM ^ 5 ≤ ((c : ℝ) / 2 ^ p) ^ 5 := by
    rw [aux_px_c5, div_pow, le_div_iff₀ (by positivity)]; linarith
  exact (pow_le_pow_iff_left₀ aux_px_c0.le (div_nonneg (by exact_mod_cast hc) h2p.le)
    (by norm_num)).1 hy

/-- `(1 − y²)⁵` against `c¹⁰ = 64/225`, `y = c/2^p`, from the integer `m = 4^p − c²`. -/
private lemma aux_px_m (p : Nat) (c : Int) :
    ((isub (twoPow (2 * p)) (c * c) : Int) : ℝ) =
      ((2 : ℝ) ^ p) ^ 2 * (1 - ((c : ℝ) / 2 ^ p) ^ 2) := by
  have h2p := twoPow_cast_pos p
  rw [isub_eq]; push_cast
  rw [twoPow_cast]; field_simp; ring

/-- `¬ ltXp` puts `x = arccos(c/2^p)` at or beyond `π/2 − x₋`. -/
theorem xp_le_of_not_ltXp {p : Nat} {c : Int} (hc : 0 ≤ c) (h : ltXp p c = false) :
    π / 2 - xMinus 5 ≤ arccos ((c : ℝ) / 2 ^ p) := by
  apply aux_px_arccos_ge_xp
  have h2p := twoPow_cast_pos p
  set y := (c : ℝ) / 2 ^ p
  have hy0 : 0 ≤ y := div_nonneg (by exact_mod_cast hc) h2p.le
  set m := isub (twoPow (2 * p)) (c * c)
  have hi : 64 * twoPow (10 * p) ≤ 225 * (m * m * m * m * m) := by
    simpa [ltXp, ile_iff] using h
  have hr : 64 * (((2 : ℝ) ^ p) ^ 2) ^ 5 ≤ 225 * ((m : Int) : ℝ) ^ 5 := by
    have : ((twoPow (10 * p) : Int) : ℝ) = (((2 : ℝ) ^ p) ^ 2) ^ 5 := by
      rw [twoPow_cast]; ring
    rw [← this]; exact_mod_cast (by ring_nf; ring_nf at hi; linarith)
  rw [aux_px_m, mul_pow] at hr
  have hA : (0 : ℝ) < (((2 : ℝ) ^ p) ^ 2) ^ 5 := by positivity
  have h1 : 64 / 225 ≤ (1 - y ^ 2) ^ 5 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hc10 : (cM ^ 2) ^ 5 = 64 / 225 := by
    rw [← pow_mul, mul_comm, pow_mul, aux_px_c5]; norm_num
  have hpos : 0 ≤ 1 - y ^ 2 := by
    by_contra hn
    push Not at hn
    have : (1 - y ^ 2) ^ 5 < 0 := Odd.pow_neg (by decide) hn
    linarith
  have h2 : cM ^ 2 ≤ 1 - y ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) hpos (by norm_num : (5 : ℕ) ≠ 0)).1
      (by rw [hc10]; exact h1)
  unfold aux_px_s
  rw [show y = √(y ^ 2) from (Real.sqrt_sq hy0).symm]
  exact Real.sqrt_le_sqrt (by linarith)

/-- `leXp` puts `x = arccos(c/2^p)` at or before `π/2 − x₋`. -/
theorem le_xp_of_leXp {p : Nat} {c : Int} (hc : 0 ≤ c) (h : leXp p c = true) :
    arccos ((c : ℝ) / 2 ^ p) ≤ π / 2 - xMinus 5 := by
  apply aux_px_arccos_le_xp
  have h2p := twoPow_cast_pos p
  set y := (c : ℝ) / 2 ^ p
  have hy0 : 0 ≤ y := div_nonneg (by exact_mod_cast hc) h2p.le
  set m := isub (twoPow (2 * p)) (c * c)
  have hi : 225 * (m * m * m * m * m) ≤ 64 * twoPow (10 * p) := by
    simpa [leXp, ile_iff] using h
  have hr : 225 * ((m : Int) : ℝ) ^ 5 ≤ 64 * (((2 : ℝ) ^ p) ^ 2) ^ 5 := by
    have : ((twoPow (10 * p) : Int) : ℝ) = (((2 : ℝ) ^ p) ^ 2) ^ 5 := by
      rw [twoPow_cast]; ring
    rw [← this]; exact_mod_cast (by ring_nf; ring_nf at hi; linarith)
  rw [aux_px_m, mul_pow] at hr
  have hA : (0 : ℝ) < (((2 : ℝ) ^ p) ^ 2) ^ 5 := by positivity
  have h1 : (1 - y ^ 2) ^ 5 ≤ 64 / 225 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hc10 : (cM ^ 2) ^ 5 = 64 / 225 := by
    rw [← pow_mul, mul_comm, pow_mul, aux_px_c5]; norm_num
  unfold aux_px_s
  rcases le_or_gt 0 (1 - y ^ 2) with hpos | hneg
  · have h2 : 1 - y ^ 2 ≤ cM ^ 2 :=
      (pow_le_pow_iff_left₀ hpos (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).1
        (by rw [hc10]; exact h1)
    rw [show y = √(y ^ 2) from (Real.sqrt_sq hy0).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [show y = √(y ^ 2) from (Real.sqrt_sq hy0).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [aux_px_c0])

/-- `coefX` is non-decreasing. -/
theorem coefX_mono {x y : ℝ} (h : x ≤ y) : coefX x ≤ coefX y := by
  have := aux_px_x_lt
  unfold coefX
  split_ifs <;> (try push Not at *) <;> (try norm_num) <;> linarith

/-- **`coefR` is a lower end of `4κ` right of the cell's start** `x_a = arccos(c/2^p)`. -/
theorem coefR_le {p : Nat} {c : Int} (hc : 0 ≤ c) {x : ℝ} (hx : arccos ((c : ℝ) / 2 ^ p) < x) :
    ((coefR p c : Int) : ℝ) / 4 ≤ coefX x := by
  have := aux_px_x_lt
  unfold coefR
  cases h1 : ltXm p c
  · have hx1 := (xm_le_of_not_ltXm hc h1).trans_lt hx
    cases h2 : ltXp p c
    · have hx2 := (xp_le_of_not_ltXp hc h2).trans_lt hx
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold coefX
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      norm_num
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold coefX
      rw [ite_eq_right (by linarith)]
      split_ifs <;> norm_num
  · simp only [↓reduceIte]
    unfold coefX
    split_ifs <;> norm_num

/-- **`coefL` is an upper end of `4κ` left of the cell's end** `x_b = arccos(c/2^p)`. -/
theorem le_coefL {p : Nat} {c : Int} (hc : 0 ≤ c) {x : ℝ} (hx : x < arccos ((c : ℝ) / 2 ^ p)) :
    coefX x ≤ ((coefL p c : Int) : ℝ) / 4 := by
  have := aux_px_x_lt
  unfold coefL
  cases h1 : leXm p c
  · cases h2 : leXp p c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold coefX
      split_ifs <;> norm_num
    · have hx2 := hx.trans_le (le_xp_of_leXp hc h2)
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold coefX
      rw [ite_eq_left hx2]
      split_ifs <;> norm_num
  · have hx1 := hx.trans_le (le_xm_of_leXm hc h1)
    simp only [↓reduceIte]
    unfold coefX
    rw [ite_eq_left hx1.le]
    norm_num

/-! ## `w₂` on the two sides of `π/4`, its derivative, and the fundamental theorem -/

/-- `w₂ = sec⁵` on `[0, π/4]`. -/
theorem wKernel_sec {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : wKernel 5 2 x = (cos x)⁻¹ ^ 5 := by
  rw [wKernel, wRad_two_eq_sec h0 h1, one_div]

/-- `w₂ = csc⁵` on `[π/4, π/2]`. -/
theorem wKernel_csc {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) : wKernel 5 2 x = (sin x)⁻¹ ^ 5 := by
  rcases h1.lt_or_eq with h | h
  · rw [wKernel, wRad_two_eq_csc h0 h, one_div]
  · subst h
    rw [wKernel, wRad, ite_eq_right (lt_irrefl _), sin_pi_div_two]
    norm_num

/-- `w₂′ = 5 sin/cos⁶` on the `sec` side. -/
def dSec (x : ℝ) : ℝ := 5 * sin x / cos x ^ 6

/-- `w₂′ = −5 cos/sin⁶` on the `csc` side. -/
def dCsc (x : ℝ) : ℝ := -(5 * cos x / sin x ^ 6)

private lemma aux_px_hasDerivAt_sec {x : ℝ} (hc : cos x ≠ 0) :
    HasDerivAt (fun y => (cos y)⁻¹ ^ 5) (dSec x) x := by
  refine (((hasDerivAt_cos x).inv hc).pow 5).congr_deriv ?_
  simp only [Pi.inv_apply, inv_pow, dSec]
  field_simp
  push_cast
  ring

private lemma aux_px_hasDerivAt_csc {x : ℝ} (hs : sin x ≠ 0) :
    HasDerivAt (fun y => (sin y)⁻¹ ^ 5) (dCsc x) x := by
  refine (((hasDerivAt_sin x).inv hs).pow 5).congr_deriv ?_
  simp only [Pi.inv_apply, inv_pow, dCsc]
  field_simp
  push_cast
  ring

private lemma aux_px_cos_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

private lemma aux_px_sin_pos {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

theorem deriv_wKernel_sec {x : ℝ} (hx0 : 0 < x) (hx : x < π / 4) :
    deriv (wKernel 5 2) x = dSec x := by
  have heq : wKernel 5 2 =ᶠ[nhds x] fun y => (cos y)⁻¹ ^ 5 := by
    filter_upwards [Ioo_mem_nhds hx0 hx] with y hy
    exact wKernel_sec hy.1.le hy.2.le
  exact ((aux_px_hasDerivAt_sec (aux_px_cos_pos hx0.le hx.le).ne').congr_of_eventuallyEq heq).deriv

theorem deriv_wKernel_csc {x : ℝ} (hx0 : π / 4 < x) (hx : x < π / 2) :
    deriv (wKernel 5 2) x = dCsc x := by
  have heq : wKernel 5 2 =ᶠ[nhds x] fun y => (sin y)⁻¹ ^ 5 := by
    filter_upwards [Ioo_mem_nhds hx0 hx] with y hy
    exact wKernel_csc hy.1.le hy.2.le
  exact ((aux_px_hasDerivAt_csc (aux_px_sin_pos hx0.le hx.le).ne').congr_of_eventuallyEq heq).deriv

theorem continuousOn_dSec {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ π / 4) : ContinuousOn dSec (Icc a b) :=
  ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x hx => pow_ne_zero _ (aux_px_cos_pos (ha.trans hx.1) (hx.2.trans hb)).ne'

theorem continuousOn_dCsc {a b : ℝ} (ha : π / 4 ≤ a) (hb : b ≤ π / 2) :
    ContinuousOn dCsc (Icc a b) :=
  (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x hx => pow_ne_zero _ (aux_px_sin_pos (ha.trans hx.1) (hx.2.trans hb)).ne').neg

/-- **The fundamental theorem on the `sec` side**: `∫_a^b w₂′ = w₂(b) − w₂(a)`. -/
theorem integral_dSec {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 4) :
    ∫ x in a..b, dSec x = wKernel 5 2 b - wKernel 5 2 a := by
  rw [wKernel_sec (ha.trans hab) hb, wKernel_sec ha (hab.trans hb)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (cos y)⁻¹ ^ 5)
    (fun x hx => ?_)
    ((continuousOn_dSec ha hb).intervalIntegrable_of_Icc hab)
  rw [uIcc_of_le hab] at hx
  exact aux_px_hasDerivAt_sec (aux_px_cos_pos (ha.trans hx.1) (hx.2.trans hb)).ne'

/-- **The fundamental theorem on the `csc` side**. -/
theorem integral_dCsc {a b : ℝ} (ha : π / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    ∫ x in a..b, dCsc x = wKernel 5 2 b - wKernel 5 2 a := by
  rw [wKernel_csc (ha.trans hab) hb, wKernel_csc ha (hab.trans hb)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (sin y)⁻¹ ^ 5)
    (fun x hx => ?_)
    ((continuousOn_dCsc ha hb).intervalIntegrable_of_Icc hab)
  rw [uIcc_of_le hab] at hx
  exact aux_px_hasDerivAt_csc (aux_px_sin_pos (ha.trans hx.1) (hx.2.trans hb)).ne'

/-- **One piece of one sign**: where `w₂′ = h ≥ 0` and `J ≥ L`, or `w₂′ = h ≤ 0` and `J ≤ L`,
`∫_a^b w₂′ J ≥ L·W`, `W = ∫_a^b h` (and the integrand is integrable). -/
theorem piece_lower {h lam : ℝ → ℝ} {a b L W M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, deriv (wKernel 5 2) x = h x) (hcont : ContinuousOn h (Icc a b))
    (hW : ∫ x in a..b, h x = W) (hmeas : AEStronglyMeasurable lam volume)
    (hbd : ∀ x, ‖lam x‖ ≤ M)
    (hsign : (∀ x ∈ Ioo a b, 0 ≤ h x ∧ L ≤ lam x) ∨ (∀ x ∈ Ioo a b, h x ≤ 0 ∧ lam x ≤ L)) :
    IntervalIntegrable (fun x => deriv (wKernel 5 2) x * lam x) volume a b ∧
      L * W ≤ ∫ x in a..b, deriv (wKernel 5 2) x * lam x := by
  have hhi : IntervalIntegrable h volume a b := hcont.intervalIntegrable_of_Icc hab
  have hp : IntervalIntegrable (fun x => h x * lam x) volume a b := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hhi
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (h1.mul_bdd hmeas.restrict (Filter.Eventually.of_forall hbd))
  have heq : EqOn (fun x => h x * lam x) (fun x => deriv (wKernel 5 2) x * lam x) (Ioo a b) :=
    fun x hx => by simp only [hd x hx]
  refine ⟨hp.congr_uIoo (by rwa [uIoo_of_le hab]), ?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le hab heq, ← hW,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab (hhi.const_mul L) hp fun x hx => ?_
  rcases hsign with hs | hs
  · obtain ⟨h1, h2⟩ := hs x hx; nlinarith
  · obtain ⟨h1, h2⟩ := hs x hx; nlinarith

/-! ## The cell ends -/

private lemma aux_px_quarter : arccos (√2 / 2) = π / 4 := by
  rw [← cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])]

private lemma aux_px_y {p : Nat} {c : Int} (hc : 0 ≤ c) (hc1 : c ≤ twoPow p) :
    0 ≤ (c : ℝ) / 2 ^ p ∧ (c : ℝ) / 2 ^ p ≤ 1 := by
  have h2p := twoPow_cast_pos p
  refine ⟨div_nonneg (by exact_mod_cast hc) h2p.le, (div_le_one h2p).2 ?_⟩
  rw [← twoPow_cast]; exact_mod_cast hc1

/-- `secSide` puts `x = arccos(c/2^p)` at or before `π/4`. -/
theorem le_quarter_of_secSide {p : Nat} {c : Int} (hc : 0 ≤ c) (h : secSide p c = true) :
    arccos ((c : ℝ) / 2 ^ p) ≤ π / 4 := by
  have h2p := twoPow_cast_pos p
  have hi : twoPow p * twoPow p ≤ 2 * (c * c) := by simpa [secSide, ile_iff] using h
  have hr : ((2 : ℝ) ^ p) ^ 2 ≤ 2 * (c : ℝ) ^ 2 := by
    have : ((twoPow p * twoPow p : Int) : ℝ) ≤ ((2 * (c * c) : Int) : ℝ) := by exact_mod_cast hi
    push_cast at this; rw [twoPow_cast] at this; nlinarith
  have hy : (√2 / 2) ^ 2 ≤ ((c : ℝ) / 2 ^ p) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), le_div_iff₀ (by positivity)]
    nlinarith
  rw [← aux_px_quarter]
  exact arccos_le_arccos ((pow_le_pow_iff_left₀ (by positivity)
    (div_nonneg (by exact_mod_cast hc) h2p.le) (by norm_num : (2 : ℕ) ≠ 0)).1 hy)

/-- `¬ secSide` puts `x = arccos(c/2^p)` beyond `π/4`. -/
theorem quarter_lt_of_not_secSide {p : Nat} {c : Int} (hc : 0 ≤ c) (h : secSide p c = false) :
    π / 4 < arccos ((c : ℝ) / 2 ^ p) := by
  have h2p := twoPow_cast_pos p
  have hi : 2 * (c * c) < twoPow p * twoPow p := by
    have := (ile_iff _ _).not.1 (by simpa [secSide] using h); omega
  have hr : 2 * (c : ℝ) ^ 2 < ((2 : ℝ) ^ p) ^ 2 := by
    have : ((2 * (c * c) : Int) : ℝ) < ((twoPow p * twoPow p : Int) : ℝ) := by exact_mod_cast hi
    push_cast at this; rw [twoPow_cast] at this; nlinarith
  have hy : ((c : ℝ) / 2 ^ p) ^ 2 < (√2 / 2) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_lt_iff₀ (by positivity)]
    nlinarith
  rw [← aux_px_quarter]
  exact arccos_lt_arccos (by linarith [div_nonneg (by exact_mod_cast hc : (0 : ℝ) ≤ c) h2p.le])
    ((pow_lt_pow_iff_left₀ (div_nonneg (by exact_mod_cast hc) h2p.le) (by positivity)
      (by norm_num : (2 : ℕ) ≠ 0)).1 hy) (by
        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 4 by norm_num)
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; linarith)

private lemma aux_px_pt (p : Nat) (x : Int) : Mem p (ptD x) ((x : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

/-- **`wAt` encloses `w₂(arccos(c/2^p))`** for `0 ≤ c ≤ 2^p`. -/
theorem mem_wAt {p : Nat} {c : Int} {W : DI} (hc : 0 ≤ c) (hc1 : c ≤ twoPow p)
    (h : wAt p c = some W) : Mem p W (wKernel 5 2 (arccos ((c : ℝ) / 2 ^ p))) := by
  obtain ⟨hy0, hy1⟩ := aux_px_y hc hc1
  set y := (c : ℝ) / 2 ^ p
  unfold wAt at h
  by_cases hs : secSide p c = true
  · rw [ite_eq_left hs] at h
    by_cases h1 : ile 1 c = true
    · rw [ite_eq_left h1, Option.some.injEq] at h
      subst h
      have hc1' : 0 < (ptD c).lo := by have := (ile_iff _ _).1 h1; simp [ptD]; omega
      rw [wKernel_sec (arccos_nonneg _) (le_quarter_of_secSide hc hs),
        cos_arccos (by linarith) hy1, inv_pow, ← one_div, ← one_div_pow]
      have hd := mem_divPos hc1' (mem_ofInt p 1) (aux_px_pt p c)
      rw [Int.cast_one] at hd
      exact mem_pow hd 5
    · rw [ite_eq_right h1] at h; exact absurd h (by simp)
  · rw [ite_eq_right hs] at h
    have hs' : secSide p c = false := by simpa using hs
    set s := sqrtNN p (sub (ofInt p 1) (mul p (ptD c) (ptD c)))
    by_cases h1 : ile 1 s.lo = true
    · rw [ite_eq_left h1, Option.some.injEq] at h
      subst h
      have hs1 : 0 < s.lo := by have := (ile_iff _ _).1 h1; omega
      have hx := quarter_lt_of_not_secSide hc hs'
      rw [wKernel_csc hx.le (arccos_le_pi_div_two.2 hy0), sin_arccos, inv_pow, ← one_div,
        ← one_div_pow]
      have hm : Mem p s (√(1 - y * y)) :=
        mem_sqrtNN (mem_sub (by simpa using mem_ofInt p 1)
          (mem_mul (aux_px_pt p c) (aux_px_pt p c)))
      have hd := mem_divPos hs1 (mem_ofInt p 1) hm
      rw [Int.cast_one, show y * y = y ^ 2 by ring] at hd
      exact mem_pow hd 5
    · rw [ite_eq_right h1] at h; exact absurd h (by simp)

/-- `wQ` encloses `w₂(π/4) = √2⁵`. -/
theorem mem_wQ (p : Nat) : Mem p (wQ p) (wKernel 5 2 (π / 4)) := by
  rw [wKernel_sec (by positivity) le_rfl, cos_pi_div_four]
  have h2 : (√2 / 2)⁻¹ = √2 := by
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h2]
  exact mem_pow (by simpa using mem_sqrtNN (mem_ofInt p 2)) 5

/-! ## `ρ` and `t` on a cell (`lem:parts-mono` `it:pm-cell`) -/

/-- **The lower end of `ρ`** on a cell: `cos x ≤ c_a`, `og ≤ 1 + g`. -/
theorem rhoLo_le {p : Nat} {og ca : Int} {g x : ℝ} (hog : (og : ℝ) / 2 ^ p ≤ 1 + g)
    (hx0 : 0 ≤ cos x) (hx : cos x ≤ (ca : ℝ) / 2 ^ p) :
    ((rhoLo p og ca : Int) : ℝ) / 2 ^ p ≤ wallRho g x := by
  have h2p := twoPow_cast_pos p
  unfold rhoLo
  split_ifs with h1
  · have hog0 : 0 < og := by have := (ile_iff _ _).1 h1; omega
    have hog0' : (0 : ℝ) < (og : ℝ) / 2 ^ p := div_pos (by exact_mod_cast hog0) h2p
    have hm := mem_sqrtNN (mem_sub (mem_ofInt p 1) (mem_divPos hog0
      (mem_mul (mem_ofInt p 2) (mem_mul (aux_px_pt p ca) (aux_px_pt p ca))) (aux_px_pt p og)))
    refine hm.1.trans (Real.sqrt_le_sqrt ?_)
    have hc2 : cos x ^ 2 ≤ ((ca : ℝ) / 2 ^ p) * ((ca : ℝ) / 2 ^ p) := by nlinarith
    have : 2 * cos x ^ 2 / (1 + g) ≤ ((2 : Int) : ℝ) * ((ca : ℝ) / 2 ^ p * ((ca : ℝ) / 2 ^ p)) /
        ((og : ℝ) / 2 ^ p) := by
      push_cast
      calc 2 * cos x ^ 2 / (1 + g) ≤ 2 * cos x ^ 2 / ((og : ℝ) / 2 ^ p) :=
            div_le_div_of_nonneg_left (by positivity) hog0' hog
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hog0'.le
    push_cast at this ⊢
    linarith
  · rw [Int.cast_zero, zero_div]; exact Real.sqrt_nonneg _

/-- **The upper end of `ρ`** on a cell: `c_b ≤ cos x`, `1 + g ≤ og`. -/
theorem le_rhoHi {p : Nat} {og cb : Int} {g x : ℝ} (hg : 0 < 1 + g)
    (hog : 1 + g ≤ (og : ℝ) / 2 ^ p) (hcb : 0 ≤ cb) (hx : (cb : ℝ) / 2 ^ p ≤ cos x) :
    wallRho g x ≤ ((rhoHi p og cb : Int) : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hle1 : wallRho g x ≤ 1 :=
    Real.sqrt_le_one.2 (by have : 0 ≤ 2 * cos x ^ 2 / (1 + g) := by positivity
                           linarith)
  unfold rhoHi
  split_ifs with h1
  · have hog0 : 0 < og := by have := (ile_iff _ _).1 h1; omega
    have hog0' : (0 : ℝ) < (og : ℝ) / 2 ^ p := div_pos (by exact_mod_cast hog0) h2p
    have hm := mem_sqrtNN (mem_sub (mem_ofInt p 1) (mem_divPos hog0
      (mem_mul (mem_ofInt p 2) (mem_mul (aux_px_pt p cb) (aux_px_pt p cb))) (aux_px_pt p og)))
    rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le, twoPow_cast, div_self h2p.ne']
    refine le_min (le_trans (Real.sqrt_le_sqrt ?_) hm.2) hle1
    have hcb0 : (0 : ℝ) ≤ (cb : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hcb) h2p.le
    have hc2 : ((cb : ℝ) / 2 ^ p) * ((cb : ℝ) / 2 ^ p) ≤ cos x ^ 2 := by nlinarith
    have : ((2 : Int) : ℝ) * ((cb : ℝ) / 2 ^ p * ((cb : ℝ) / 2 ^ p)) / ((og : ℝ) / 2 ^ p) ≤
        2 * cos x ^ 2 / (1 + g) := by
      push_cast
      calc 2 * ((cb : ℝ) / 2 ^ p * ((cb : ℝ) / 2 ^ p)) / ((og : ℝ) / 2 ^ p)
          ≤ 2 * ((cb : ℝ) / 2 ^ p * ((cb : ℝ) / 2 ^ p)) / (1 + g) :=
            div_le_div_of_nonneg_left (by positivity) hg hog
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hg.le
    push_cast at this ⊢
    linarith
  · rw [twoPow_cast, div_self h2p.ne']; exact hle1

private lemma aux_px_clamp (p : Nat) (v : Int) :
    ((clampOne p v : Int) : ℝ) / 2 ^ p = max (-1) (min ((v : ℝ) / 2 ^ p) 1) := by
  have h2p := twoPow_cast_pos p
  unfold clampOne
  rw [imax_eq, imin_eq, Int.cast_max, Int.cast_min, isub_eq, ← max_div_div_right h2p.le,
    ← min_div_div_right h2p.le]
  push_cast
  rw [twoPow_cast, div_self h2p.ne', zero_sub, neg_div, div_self h2p.ne']

private lemma aux_px_clamp_mono {a b : ℝ} (h : a ≤ b) :
    max (-1) (min a 1) ≤ max (-1) (min b 1) := max_le_max le_rfl (min_le_min_right _ h)

/-- **The lower end of the clamped `t = τ cos x`** on a cell. -/
theorem tLo_le {p : Nat} {te : TauE} {τ : ℝ} (hτ : te.Mem p τ) {ca cb : Int} {x : ℝ}
    (h1 : (cb : ℝ) / 2 ^ p ≤ cos x) (h2 : cos x ≤ (ca : ℝ) / 2 ^ p) (h0 : 0 ≤ cos x) :
    ((tLo p te ca cb : Int) : ℝ) / 2 ^ p ≤ max (-1) (min (τ * cos x) 1) := by
  have h2p := twoPow_cast_pos p
  unfold tLo
  rcases hte : te.lo with _ | v
  · simp only
    rw [isub_eq]; push_cast; rw [twoPow_cast, zero_sub, neg_div, div_self h2p.ne']
    exact le_max_left _ _
  · simp only
    rw [aux_px_clamp]
    apply aux_px_clamp_mono
    have hv := hτ.1 v hte
    have ma := mem_mul (aux_px_pt p v) (aux_px_pt p ca)
    have mb := mem_mul (aux_px_pt p v) (aux_px_pt p cb)
    rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le]
    have hvc : (v : ℝ) / 2 ^ p * cos x ≤ τ * cos x := mul_le_mul_of_nonneg_right hv h0
    rcases le_total 0 ((v : ℝ) / 2 ^ p) with hv0 | hv0
    · exact (min_le_right _ _).trans (mb.1.trans ((mul_le_mul_of_nonneg_left h1 hv0).trans hvc))
    · exact (min_le_left _ _).trans (ma.1.trans ((mul_le_mul_of_nonpos_left h2 hv0).trans hvc))

/-- **The upper end of the clamped `t`** on a cell. -/
theorem le_tHi {p : Nat} {te : TauE} {τ : ℝ} (hτ : te.Mem p τ) {ca cb : Int} {x : ℝ}
    (h1 : (cb : ℝ) / 2 ^ p ≤ cos x) (h2 : cos x ≤ (ca : ℝ) / 2 ^ p) (h0 : 0 ≤ cos x) :
    max (-1) (min (τ * cos x) 1) ≤ ((tHi p te ca cb : Int) : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  unfold tHi
  rcases hte : te.hi with _ | v
  · simp only
    rw [twoPow_cast, div_self h2p.ne']
    exact max_le (by norm_num) (min_le_right _ _)
  · simp only
    rw [aux_px_clamp]
    apply aux_px_clamp_mono
    have hv := hτ.2 v hte
    have ma := mem_mul (aux_px_pt p v) (aux_px_pt p ca)
    have mb := mem_mul (aux_px_pt p v) (aux_px_pt p cb)
    rw [imax_eq, Int.cast_max, ← max_div_div_right h2p.le]
    have hvc : τ * cos x ≤ (v : ℝ) / 2 ^ p * cos x := mul_le_mul_of_nonneg_right hv h0
    rcases le_total 0 ((v : ℝ) / 2 ^ p) with hv0 | hv0
    · exact hvc.trans (((mul_le_mul_of_nonneg_left h2 hv0)).trans (ma.2.trans (le_max_left _ _)))
    · exact hvc.trans (((mul_le_mul_of_nonpos_left h1 hv0)).trans (mb.2.trans (le_max_right _ _)))

/-! ## The integrand -/

theorem continuous_capF : Continuous fun q : ℝ × ℝ => capF q.1 q.2 := by
  unfold capF tClamp; fun_prop

theorem measurable_coefX : Measurable coefX := by
  unfold coefX
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

theorem measurable_lamXi (g τ : ℝ) : Measurable (lamXi g τ) := by
  have hρ : Continuous fun x => wallRho g x := by unfold wallRho; fun_prop
  have h1 : Continuous fun x => capF (wallRho g x) (-wallRho g x) :=
    continuous_capF.comp (hρ.prodMk hρ.neg)
  have h2 : Continuous fun x => capF (wallRho g x) (τ * cos x) :=
    continuous_capF.comp (hρ.prodMk (by fun_prop))
  have : lamXi g τ = fun x => -(2 / 3) * capF (wallRho g x) (-wallRho g x) +
      coefX x * capF (wallRho g x) (τ * cos x) := by
    funext x; rw [lamXi_eq]; rfl
  rw [this]
  exact (measurable_const.mul h1.measurable).add (measurable_coefX.mul h2.measurable)

theorem coefX_mem (x : ℝ) : 1 / 2 ≤ coefX x ∧ coefX x ≤ 5 / 4 := by
  unfold coefX; split_ifs <;> norm_num

theorem norm_lamXi_le {g : ℝ} (hg : 0 < 1 + g) (τ x : ℝ) : ‖lamXi g τ x‖ ≤ 10 := by
  rw [lamXi_eq]
  set ρ := wallRho g x
  have hρ0 : 0 ≤ ρ := sqrt_nonneg _
  have hρ1 : ρ ≤ 1 :=
    Real.sqrt_le_one.2 (by have : 0 ≤ 2 * cos x ^ 2 / (1 + g) := by positivity
                           linarith)
  have hv := capF_neg_self hρ0
  have hc0 := capF_nonneg hρ0 (τ * cos x)
  have hc1 := capF_nonneg hρ0 (-(τ * cos x))
  have hadd := capF_add_neg hρ0 (τ * cos x)
  have hρ3 : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hπ := pi_lt_d2
  have hvol : capF ρ (-ρ) ≤ 4.2 := by rw [hv]; nlinarith [pi_pos]
  obtain ⟨hk0, hk1⟩ := coefX_mem x
  unfold kernJ
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- **The integrand on a cell**: between the checker's corner values `lamLo` (at `coefR` of the
start) and `lamHi` (at `coefL` of the end), strictly inside the cell. -/
theorem lamXi_cell {p : Nat} {G : DI} {te : TauE} {g τ : ℝ} (hg : Mem p G g) (hg1 : 0 < 1 + g)
    (hτ : te.Mem p τ) {ca cb : Int} (hcb : 0 ≤ cb) (hcab : cb ≤ ca) (hca : ca ≤ twoPow p) {x : ℝ}
    (hx : x ∈ Ioo (arccos ((ca : ℝ) / 2 ^ p)) (arccos ((cb : ℝ) / 2 ^ p))) :
    ((lamLo p (coefR p ca) (rhoLo p (add (ofInt p 1) G).lo ca) (rhoHi p (add (ofInt p 1) G).hi cb)
        (tLo p te ca cb) (tHi p te ca cb) : Int) : ℝ) / 2 ^ p ≤ lamXi g τ x ∧
      lamXi g τ x ≤ ((lamHi p (coefL p cb) (rhoLo p (add (ofInt p 1) G).lo ca)
        (rhoHi p (add (ofInt p 1) G).hi cb) (tLo p te ca cb) (tHi p te ca cb) : Int) : ℝ) /
          2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hca0 : 0 ≤ ca := hcb.trans hcab
  obtain ⟨hya0, hya1⟩ := aux_px_y hca0 hca
  obtain ⟨hyb0, hyb1⟩ := aux_px_y hcb (hcab.trans hca)
  have hxa : 0 ≤ x := (arccos_nonneg _).trans hx.1.le
  have hxb : x ≤ π / 2 := hx.2.le.trans (arccos_le_pi_div_two.2 hyb0)
  have hc0 : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hxb
  have hc1 : cos x ≤ (ca : ℝ) / 2 ^ p := by
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) hx.1.le
    rwa [cos_arccos (by linarith) hya1] at this
  have hc2 : (cb : ℝ) / 2 ^ p ≤ cos x := by
    have := cos_le_cos_of_nonneg_of_le_pi hxa (arccos_le_pi _) hx.2.le
    rwa [cos_arccos (by linarith) hyb1] at this
  have hog : Mem p (add (ofInt p 1) G) (1 + g) := by
    have := mem_add (mem_ofInt p 1) hg; rwa [Int.cast_one] at this
  set ρ := wallRho g x
  have hρ0 : 0 ≤ ρ := sqrt_nonneg _
  have hρ1 : ρ ≤ 1 :=
    Real.sqrt_le_one.2 (by have : 0 ≤ 2 * cos x ^ 2 / (1 + g) := by positivity
                           linarith)
  have hr1 := rhoLo_le (p := p) (ca := ca) hog.1 hc0 hc1
  have hr2 := le_rhoHi (p := p) hg1 hog.2 hcb hc2
  have ht1 := tLo_le hτ hc2 hc1 hc0
  have ht2 := le_tHi hτ hc2 hc1 hc0
  have hrl0 : 0 ≤ rhoLo p (add (ofInt p 1) G).lo ca := by
    unfold rhoLo sqrtNN; split_ifs <;> simp
  have hkR : 0 ≤ coefR p ca := by unfold coefR; split_ifs <;> norm_num
  have hkL : 0 ≤ coefL p cb := by unfold coefL; split_ifs <;> norm_num
  have hJ : lamXi g τ x = kernJ (coefX x) ρ (max (-1) (min (τ * cos x) 1)) := by
    rw [lamXi_eq]; unfold kernJ; rw [capF_clampOne hρ0 hρ1]
  have hcap := capF_nonneg hρ0 (max (-1) (min (τ * cos x) 1))
  rw [hJ]
  constructor
  · refine (lamLo_le hkR hrl0 hr1 hr2 ht1 ht2).trans ?_
    unfold kernJ
    have := coefR_le hca0 hx.1
    nlinarith
  · refine le_trans ?_ (le_lamHi hkL hrl0 hr1 hr2 ht1 ht2)
    unfold kernJ
    have := le_coefL hcb hx.2
    nlinarith

/-! ## A cell, the cells, the rate -/

private lemma aux_px_dSec_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : 0 ≤ dSec x :=
  div_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])))
    (by positivity)

private lemma aux_px_dCsc_nonpos {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) : dCsc x ≤ 0 :=
  neg_nonpos.2 (div_nonneg (mul_nonneg (by norm_num)
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1)) (by positivity))

/-- **One cell** `[arccos c_a, arccos c_b]`: `cellLo` is a lower end of `∫ w₂′ J` over it, split
at `π/4` when the cell straddles it. -/
theorem cellLo_le {p : Nat} {G : DI} {te : TauE} {g τ : ℝ} (hg : Mem p G g) (hg1 : 0 < 1 + g)
    (hτ : te.Mem p τ) {ca cb : Int} (hcb : 0 ≤ cb) (hcab : cb ≤ ca) (hca : ca ≤ twoPow p)
    {wa wb : DI} (hwa : Mem p wa (wKernel 5 2 (arccos ((ca : ℝ) / 2 ^ p))))
    (hwb : Mem p wb (wKernel 5 2 (arccos ((cb : ℝ) / 2 ^ p)))) :
    IntervalIntegrable (fun x => deriv (wKernel 5 2) x * lamXi g τ x) volume
        (arccos ((ca : ℝ) / 2 ^ p)) (arccos ((cb : ℝ) / 2 ^ p)) ∧
      ((cellLo p G te ca cb wa wb : Int) : ℝ) / 2 ^ p ≤
        ∫ x in arccos ((ca : ℝ) / 2 ^ p)..arccos ((cb : ℝ) / 2 ^ p),
          deriv (wKernel 5 2) x * lamXi g τ x := by
  have h2p := twoPow_cast_pos p
  have hca0 : 0 ≤ ca := hcb.trans hcab
  obtain ⟨hyb0, -⟩ := aux_px_y hcb (hcab.trans hca)
  set xa := arccos ((ca : ℝ) / 2 ^ p)
  set xb := arccos ((cb : ℝ) / 2 ^ p)
  have hxab : xa ≤ xb :=
    arccos_le_arccos (div_le_div_of_nonneg_right (by exact_mod_cast hcab) h2p.le)
  have hxa0 : 0 ≤ xa := arccos_nonneg _
  have hxb2 : xb ≤ π / 2 := arccos_le_pi_div_two.2 hyb0
  have hLU := fun x (hx : x ∈ Ioo xa xb) => lamXi_cell hg hg1 hτ hcb hcab hca hx
  have hmeas : AEStronglyMeasurable (lamXi g τ) volume :=
    (measurable_lamXi g τ).aestronglyMeasurable
  have hbd := norm_lamXi_le hg1 τ
  set L := lamLo p (coefR p ca) (rhoLo p (add (ofInt p 1) G).lo ca)
    (rhoHi p (add (ofInt p 1) G).hi cb) (tLo p te ca cb) (tHi p te ca cb)
  set U := lamHi p (coefL p cb) (rhoLo p (add (ofInt p 1) G).lo ca)
    (rhoHi p (add (ofInt p 1) G).hi cb) (tLo p te ca cb) (tHi p te ca cb)
  have hcell : cellLo p G te ca cb wa wb =
      if secSide p cb then (mul p (sub wb wa) (ptD L)).lo
      else if secSide p ca then
        (mul p (sub (wQ p) wa) (ptD L)).lo + (mul p (sub wb (wQ p)) (ptD U)).lo
      else (mul p (sub wb wa) (ptD U)).lo := rfl
  rw [hcell]
  split_ifs with hb ha
  · -- the whole cell on the `sec` side
    have hxb4 := le_quarter_of_secSide hcb hb
    obtain ⟨i1, i2⟩ := piece_lower (L := (L : ℝ) / 2 ^ p) hxab
      (fun x hx => deriv_wKernel_sec (hxa0.trans_lt hx.1) (hx.2.trans_le hxb4))
      (continuousOn_dSec hxa0 hxb4) (integral_dSec hxa0 hxab hxb4) hmeas hbd
      (Or.inl fun x hx => ⟨aux_px_dSec_nonneg (hxa0.trans hx.1.le) (hx.2.le.trans hxb4),
        (hLU x hx).1⟩)
    refine ⟨i1, le_trans ?_ i2⟩
    have := (mem_mul (mem_sub hwb hwa) (aux_px_pt p L)).1
    linarith
  · -- the cell straddles `π/4`
    have hxa4 := le_quarter_of_secSide hca0 ha
    have hxb4 := quarter_lt_of_not_secSide hcb (by simpa using hb)
    obtain ⟨i1, i2⟩ := piece_lower (L := (L : ℝ) / 2 ^ p) hxa4
      (fun x hx => deriv_wKernel_sec (hxa0.trans_lt hx.1) hx.2)
      (continuousOn_dSec hxa0 le_rfl) (integral_dSec hxa0 hxa4 le_rfl) hmeas hbd
      (Or.inl fun x hx => ⟨aux_px_dSec_nonneg (hxa0.trans hx.1.le) hx.2.le,
        (hLU x ⟨hx.1, hx.2.trans hxb4⟩).1⟩)
    obtain ⟨j1, j2⟩ := piece_lower (L := (U : ℝ) / 2 ^ p) hxb4.le
      (fun x hx => deriv_wKernel_csc hx.1 (hx.2.trans_le hxb2))
      (continuousOn_dCsc le_rfl hxb2) (integral_dCsc le_rfl hxb4.le hxb2) hmeas hbd
      (Or.inr fun x hx => ⟨aux_px_dCsc_nonpos hx.1.le (hx.2.le.trans hxb2),
        (hLU x ⟨hxa4.trans_lt hx.1, hx.2⟩).2⟩)
    refine ⟨i1.trans j1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 j1]
    have m1 := (mem_mul (mem_sub (mem_wQ p) hwa) (aux_px_pt p L)).1
    have m2 := (mem_mul (mem_sub hwb (mem_wQ p)) (aux_px_pt p U)).1
    push_cast
    rw [add_div]
    linarith
  · -- the whole cell on the `csc` side
    have hxa4 := quarter_lt_of_not_secSide hca0 (by simpa using ha)
    obtain ⟨i1, i2⟩ := piece_lower (L := (U : ℝ) / 2 ^ p) hxab
      (fun x hx => deriv_wKernel_csc (hxa4.trans hx.1) (hx.2.trans_le hxb2))
      (continuousOn_dCsc hxa4.le hxb2) (integral_dCsc hxa4.le hxab hxb2) hmeas hbd
      (Or.inr fun x hx => ⟨aux_px_dCsc_nonpos (hxa4.le.trans hx.1.le) (hx.2.le.trans hxb2),
        (hLU x hx).2⟩)
    refine ⟨i1, le_trans ?_ i2⟩
    have := (mem_mul (mem_sub hwb hwa) (aux_px_pt p U)).1
    linarith

/-- **The cells from `x = arccos(c/2^p)` to `π/2`**: `cellsLo` is a lower end of the integral. -/
theorem cellsLo_le {p : Nat} {G : DI} {te : TauE} {g τ : ℝ} (hg : Mem p G g) (hg1 : 0 < 1 + g)
    (hτ : te.Mem p τ) : ∀ (grid : List Int) (c : Int) (wc : DI) (S : Int), 0 ≤ c →
      c ≤ twoPow p → Mem p wc (wKernel 5 2 (arccos ((c : ℝ) / 2 ^ p))) →
      cellsLo p G te c wc grid = some S →
      IntervalIntegrable (fun x => deriv (wKernel 5 2) x * lamXi g τ x) volume
          (arccos ((c : ℝ) / 2 ^ p)) (π / 2) ∧
        (S : ℝ) / 2 ^ p ≤ ∫ x in arccos ((c : ℝ) / 2 ^ p)..π / 2,
          deriv (wKernel 5 2) x * lamXi g τ x
  | [], c, wc, S, _, _, _, h => by
    simp only [cellsLo] at h
    split_ifs at h with hc
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    rw [Option.some.injEq] at h
    subst h
    simp [arccos_zero]
  | c' :: rest, c, wc, S, hc0, hc1, hwc, h => by
    simp only [cellsLo] at h
    split_ifs at h with hcc
    obtain ⟨h0', h1'⟩ : 0 ≤ c' ∧ c' ≤ c := by
      simp only [Bool.and_eq_true, ile_iff] at hcc; exact hcc
    rcases hw : wAt p c' with _ | wc'
    · simp [hw] at h
    · rcases hs : cellsLo p G te c' wc' rest with _ | s'
      · simp [hw, hs] at h
      · simp only [hw, hs, Option.some.injEq] at h
        subst h
        have hwc' := mem_wAt h0' (h1'.trans hc1) hw
        obtain ⟨ih1, ih2⟩ := cellsLo_le hg hg1 hτ rest c' wc' s' h0' (h1'.trans hc1) hwc' hs
        obtain ⟨c1, c2⟩ := cellLo_le hg hg1 hτ h0' h1' hc1 hwc hwc'
        refine ⟨c1.trans ih1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals c1 ih1]
        push_cast
        rw [add_div]
        linarith

theorem kappa_five_eq : kappa 5 = 8 * π ^ 2 / 15 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, kappa_add_two, kappa_three]; push_cast; ring

/-- `Ξ`'s end term `J(π/2) = −⅔·(4π/3) + ½·(2π/3) = −5π/9`. -/
theorem kernXiEnd_val : kernXiEnd (vol3 1) (cap3 1 0) = -(5 * π / 9) := by
  rw [vol3_eq zero_le_one, cap3_eq zero_le_one, capF_neg_self zero_le_one, kernXiEnd, capF]
  have : tClamp 1 0 = 0 := by unfold tClamp; norm_num
  rw [this]; ring

/-- **`rateLo` is a lower end of `R^Ξ`** (`eq:layer-rate`) at every pair cosine
`g ∈ G` with `1 + g > 0` and every wall parameter `τ` in the enclosure `te`. -/
theorem rateLo_le {p : Nat} {G : DI} {te : TauE} {g τ : ℝ} (hg : Mem p G g) (hg1 : 0 < 1 + g)
    (hτ : te.Mem p τ) {grid : List Int} {R : Int} (h : rateLo p G te grid = some R) :
    (R : ℝ) / 2 ^ p ≤ rateParXi g τ := by
  have h2p := twoPow_cast_pos p
  rcases grid with _ | ⟨c, rest⟩
  · simp [rateLo] at h
  simp only [rateLo] at h
  split_ifs at h with hc
  have hc' : c = twoPow p := by simpa using hc
  subst hc'
  rcases hw : wAt p (twoPow p) with _ | wc
  · simp [hw] at h
  rcases hs : cellsLo p G te (twoPow p) wc rest with _ | I
  · simp [hw, hs] at h
  simp only [hw, hs] at h
  have hwc := mem_wAt (twoPow_pos p).le le_rfl hw
  obtain ⟨-, hI⟩ := cellsLo_le hg hg1 hτ rest _ wc I (twoPow_pos p).le le_rfl hwc hs
  rw [twoPow_cast, div_self h2p.ne', arccos_one] at hI
  simp only [rateFromI] at h
  split_ifs at h with hden
  rw [Option.some.injEq] at h
  subst h
  have hden0 : 0 < (divNat (mul p (ofInt p 8) (mul p (piI p) (piI p))) 3).lo := by
    have := (ile_iff _ _).1 hden; omega
  have mnum := mem_add (mem_mul (mem_ofRat p (-14) (by norm_num : 0 < 27)) (mem_piI p))
    (mem_mul (mem_ofRat p 16 (by norm_num : 0 < 15)) (aux_px_pt p I))
  have mden := mem_divNat (n := 3) (by norm_num)
    (mem_mul (mem_ofInt p 8) (mem_mul (mem_piI p) (mem_piI p)))
  have hq := (mem_divPos hden0 mnum mden).1
  refine hq.trans ?_
  rw [rateParXi_eq, rateOf, kernXiEnd_val, K_five, kappa_five_eq]
  have hpi := pi_pos
  have hd : ((8 : Int) : ℝ) * (π * π) / ((3 : ℕ) : ℝ) = 5 * (8 * π ^ 2 / 15) := by push_cast; ring
  rw [hd]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  linarith

end Sausage.Small.P55
