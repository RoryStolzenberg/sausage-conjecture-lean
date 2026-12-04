import SausageLean.NearPart
import SausageLean.Deep.Consts

/-!
# The `d = 5` radial kernel: `N₅`, `h_ℓ`, (K1)–(K3) (the `d = 5` case of `thm:ball`)

The closed form of `N₅(ρ; ℓ) = ∫_0^ρ (1 − T₅(ℓ² + t²)^{−5/2}) t³ dt`, the scale-free kernel
`h_ℓ(q) = N₅(√(min q 1))/q²` of trkcert §2.1, and the three facts the quadrature spends
(trkcert §2.2, tcread §1.1): (K1) `h_ℓ` is nondecreasing in `ℓ`; (K2) on `(0, 1]` it is
nondecreasing and concave in `q`; (K3) on `[1, ∞)` it is `N₅(1)/q²` with `N₅(1; ℓ) > 0`,
nonincreasing and convex. The three constants of the certificate: `τ₅² ≤ 1.2859`
(`1.2859⁵ ≥ (15/8)²`, exact), `τ₅ ≤ 1.134`, `τ₅² < 4/3`.

Route for (K2): `h_ℓ(q) = ∫_0^1 (1 − T₅(ℓ² + q s²)^{−5/2}) s³ ds` on `(0, 1]` (substitute
`t = √q·s` in `Nprofile`), and for each `s` the integrand is nondecreasing and concave in `q`
(`x ↦ −(a + bx)^{−5/2}`, `a > 0`, `b ≥ 0`); monotonicity and concavity are pointwise
inequalities, integrated (`intervalIntegral.integral_mono_on`). (K3): `N₅(1; ℓ)` is nondecreasing
in `ℓ` (same integrand) and `N₅(1; 1) = 1/4 − (15/8)(2/3 − 2^{−1/2} + 2^{−3/2}/3) > 0`
(`√2 ∈ (1.414, 1.4143)`). Lane `leantrk`, 2026-10-07. Helper: `leantrk-kernel`.
-/

open Set MeasureTheory

open scoped Real

noncomputable section

namespace Sausage.Trk

open Sausage.Deep

/-- `f₅(ℓ, r) = 1 − T₅ (ℓ² + r²)^{−5/2}`, the near integrand at `d = 5`. -/
def f5 (ℓ r : ℝ) : ℝ := 1 - T 5 * (ℓ ^ 2 + r ^ 2) ^ (-(5 : ℝ) / 2)

/-- `h_ℓ(q) = N₅(√(min q 1); ℓ) / q²` (trkcert §2.1): the scale-free kernel. -/
def hK (ℓ q : ℝ) : ℝ := Nprofile 5 ℓ (Real.sqrt (min q 1)) / q ^ 2

/-- `ρ₀(ℓ)² = τ₅² − ℓ²`, the square of the radius where `f₅(ℓ, ·)` changes sign. For `ℓ < τ₅`,
`ρ₀` is the paper's `δ_ℓ` (`ssec:facets`), the clearance of `lem:cap` and `lem:boxcap`. -/
def rho0sq (ℓ : ℝ) : ℝ := tau 5 ^ 2 - ℓ ^ 2

theorem f5_eq (ℓ r : ℝ) : f5 ℓ r = 1 - T 5 * (ℓ ^ 2 + r ^ 2) ^ (-(5 : ℕ) / 2 : ℝ) := by
  simp [f5]

/-- `Nprofile 5 ℓ R = ∫_0^R f₅(ℓ, t) t³ dt`. -/
theorem Nprofile_five_eq_integral (ℓ R : ℝ) :
    Nprofile 5 ℓ R = ∫ t in (0 : ℝ)..R, f5 ℓ t * t ^ 3 := by
  unfold Nprofile f5
  norm_num

/-! ### Private helpers -/

private lemma aux_kn_w_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) : 0 < ℓ ^ 2 + t ^ 2 := by positivity

private lemma aux_kn_continuous_f5 {ℓ : ℝ} (hℓ : 0 < ℓ) : Continuous (f5 ℓ) := by
  change Continuous fun r : ℝ => 1 - T 5 * (ℓ ^ 2 + r ^ 2) ^ (-(5 : ℝ) / 2)
  exact continuous_const.sub (continuous_const.mul
    ((continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (aux_kn_w_pos hℓ t).ne'))

/-- `s ↦ f₅(ℓ, c s) s³` is continuous (`ℓ > 0`). -/
private lemma aux_kn_continuous_int {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    Continuous fun s : ℝ => f5 ℓ (c * s) * s ^ 3 :=
  ((aux_kn_continuous_f5 hℓ).comp (continuous_const.mul continuous_id)).mul (continuous_pow 3)

/-- `f₅(ℓ, √q s) = 1 − T₅ (ℓ² + q s²)^{−5/2}` for `q ≥ 0`. -/
private lemma aux_kn_f5_sqrt {ℓ q s : ℝ} (hq : 0 ≤ q) :
    f5 ℓ (Real.sqrt q * s) = 1 - T 5 * (ℓ ^ 2 + q * s ^ 2) ^ (-(5 : ℝ) / 2) := by
  rw [f5, mul_pow, Real.sq_sqrt hq]

/-- `f₅` is nondecreasing in `ℓ > 0`. -/
private lemma aux_kn_f5_mono_ell {ℓ ℓ' r : ℝ} (hℓ : 0 < ℓ) (h : ℓ ≤ ℓ') : f5 ℓ r ≤ f5 ℓ' r := by
  unfold f5
  have hle := Real.rpow_le_rpow_of_nonpos (aux_kn_w_pos hℓ r)
    (by nlinarith : ℓ ^ 2 + r ^ 2 ≤ ℓ' ^ 2 + r ^ 2) (by norm_num : -(5 : ℝ) / 2 ≤ 0)
  have hT := T_pos 5
  nlinarith

/-- The `(K2)` integrand is nondecreasing in `q ≥ 0`. -/
private lemma aux_kn_integrand_mono {ℓ x y s : ℝ} (hℓ : 0 < ℓ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hs : 0 ≤ s) : f5 ℓ (Real.sqrt x * s) * s ^ 3 ≤ f5 ℓ (Real.sqrt y * s) * s ^ 3 := by
  rw [aux_kn_f5_sqrt hx, aux_kn_f5_sqrt (hx.trans hxy)]
  have hw : 0 < ℓ ^ 2 + x * s ^ 2 := by positivity
  have h := Real.rpow_le_rpow_of_nonpos hw
    (by nlinarith [sq_nonneg s] : ℓ ^ 2 + x * s ^ 2 ≤ ℓ ^ 2 + y * s ^ 2)
    (by norm_num : -(5 : ℝ) / 2 ≤ 0)
  have hT := T_pos 5
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs 3)
  nlinarith

/-- Convexity of `z ↦ z^{−5/2}` on `(0, ∞)`, pointwise: `z^{−5/2} = (z⁻¹)^{5/2}`, the composition
of the convex `z ↦ z⁻¹` with the convex nondecreasing `w ↦ w^{5/2}` on `[0, ∞)`. -/
private lemma aux_kn_rpow_convex {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ (-(5 : ℝ) / 2) ≤ a * x ^ (-(5 : ℝ) / 2) + b * y ^ (-(5 : ℝ) / 2) := by
  have hz : 0 < a * x + b * y := by
    simpa [smul_eq_mul] using convex_Ioi (0 : ℝ) hx hy ha hb hab
  have hinv : (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹ := by
    have := (convexOn_zpow (𝕜 := ℝ) (-1)).2 hx hy ha hb hab
    simpa only [smul_eq_mul, zpow_neg_one] using this
  have key : ∀ z : ℝ, 0 < z → z ^ (-(5 : ℝ) / 2) = z⁻¹ ^ ((5 : ℝ) / 2) := by
    intro z hz
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le]
    congr 1; ring
  rw [key _ hz, key _ hx, key _ hy]
  calc (a * x + b * y)⁻¹ ^ ((5 : ℝ) / 2) ≤ (a * x⁻¹ + b * y⁻¹) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow (inv_nonneg.2 hz.le) hinv (by norm_num)
    _ ≤ a * x⁻¹ ^ ((5 : ℝ) / 2) + b * y⁻¹ ^ ((5 : ℝ) / 2) := by
        have := (convexOn_rpow (p := (5 : ℝ) / 2) (by norm_num)).2
          (show x⁻¹ ∈ Ici (0 : ℝ) from inv_nonneg.2 hx.le)
          (show y⁻¹ ∈ Ici (0 : ℝ) from inv_nonneg.2 hy.le) ha hb hab
        simpa only [smul_eq_mul] using this

/-- The `(K2)` integrand is concave in `q ≥ 0`, pointwise. -/
private lemma aux_kn_concave_pt {ℓ x y a b s : ℝ} (hℓ : 0 < ℓ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 ≤ s) :
    a * (f5 ℓ (Real.sqrt x * s) * s ^ 3) + b * (f5 ℓ (Real.sqrt y * s) * s ^ 3) ≤
      f5 ℓ (Real.sqrt (a * x + b * y) * s) * s ^ 3 := by
  have hxy : 0 ≤ a * x + b * y := by positivity
  rw [aux_kn_f5_sqrt hx, aux_kn_f5_sqrt hy, aux_kn_f5_sqrt hxy]
  have hX : 0 < ℓ ^ 2 + x * s ^ 2 := by positivity
  have hY : 0 < ℓ ^ 2 + y * s ^ 2 := by positivity
  have hZ : ℓ ^ 2 + (a * x + b * y) * s ^ 2 =
      a * (ℓ ^ 2 + x * s ^ 2) + b * (ℓ ^ 2 + y * s ^ 2) := by
    linear_combination (-ℓ ^ 2) * hab
  rw [hZ]
  have hc := aux_kn_rpow_convex hX hY ha hb hab
  have hT := T_pos 5
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
  have h1 := mul_le_mul_of_nonneg_left hc (mul_nonneg hT.le hs3)
  have e2 : a * s ^ 3 + b * s ^ 3 = s ^ 3 := by rw [← add_mul, hab, one_mul]
  linarith

/-- The antiderivative of `f₅(ℓ, t) t³`. -/
private lemma aux_kn_hasDerivAt_F {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 4 / 4 - T 5 * (2 / (3 * ℓ) - (ℓ ^ 2 + t ^ 2) ^ (-(1 : ℝ) / 2) +
      ℓ ^ 2 / 3 * (ℓ ^ 2 + t ^ 2) ^ (-(3 : ℝ) / 2))) (f5 ℓ t * t ^ 3) t := by
  have hw := aux_kn_w_pos hℓ t
  have h2 : HasDerivAt (fun t : ℝ => ℓ ^ 2 + t ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
    (hasDerivAt_pow 2 t).const_add _
  have hA := h2.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hw.ne')
  have hB := h2.rpow_const (p := -(3 : ℝ) / 2) (Or.inl hw.ne')
  have h4 := (hasDerivAt_pow 4 t).div_const 4
  have := h4.sub ((((hasDerivAt_const t (2 / (3 * ℓ))).sub hA).add
    (hB.const_mul (ℓ ^ 2 / 3))).const_mul (T 5))
  convert this using 1
  have e1 : (ℓ ^ 2 + t ^ 2) ^ (-(1 : ℝ) / 2 - 1) =
      (ℓ ^ 2 + t ^ 2) ^ (-(5 : ℝ) / 2) * (ℓ ^ 2 + t ^ 2) := by
    rw [show -(1 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hw, Real.rpow_one]
  have e2 : (ℓ ^ 2 + t ^ 2) ^ (-(3 : ℝ) / 2 - 1) = (ℓ ^ 2 + t ^ 2) ^ (-(5 : ℝ) / 2) := by
    congr 1; norm_num
  rw [e1, e2, f5]
  norm_num
  ring

/-! ### The constants -/

private lemma aux_kn_tau_pow : tau 5 ^ 5 = 15 / 8 := by rw [tau_pow (by norm_num), T_five]

/-- `τ₅² ≤ 1.2859` — the certificate's `T25_HI` (`1.2859⁵ ≥ (15/8)²` in exact rationals). -/
theorem tau_five_sq_le : tau 5 ^ 2 ≤ 12859 / 10000 := by
  refine (pow_le_pow_iff_left₀ (sq_nonneg (tau 5)) (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
  rw [show (tau 5 ^ 2) ^ 5 = (tau 5 ^ 5) ^ 2 by ring, aux_kn_tau_pow]
  norm_num

/-- `τ₅ ≤ 1.134` (`1.134⁵ ≥ 15/8`). -/
theorem tau_five_le : tau 5 ≤ 1134 / 1000 := by
  have h := tau_sub_one_le (d := 5) le_rfl
  norm_num at h ⊢
  linarith

/-- `τ₅² < 4/3`. -/
theorem tau_five_sq_lt_four_thirds : tau 5 ^ 2 < 4 / 3 := by
  have := tau_five_sq_le
  linarith

theorem one_lt_tau_five : 1 < tau 5 := one_lt_tau (by norm_num)

/-- `ρ₀² < 1` on `ℓ ≥ 1`. -/
theorem rho0sq_lt_one {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : rho0sq ℓ < 1 := by
  unfold rho0sq
  have := tau_five_sq_le
  nlinarith

/-! ### The closed form -/

/-- **The closed form of `N₅`** (trkcert §2, tcread `[S1]`): for `ℓ > 0`, `ρ ≥ 0`,
`N₅(ρ; ℓ) = ρ⁴/4 − T₅ (2/(3ℓ) − w^{−1/2} + (ℓ²/3) w^{−3/2})`, `w = ℓ² + ρ²`. -/
theorem Nprofile_five_eq {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ : 0 ≤ ρ) :
    Nprofile 5 ℓ ρ = ρ ^ 4 / 4 - T 5 * (2 / (3 * ℓ) - (ℓ ^ 2 + ρ ^ 2) ^ (-(1 : ℝ) / 2) +
      ℓ ^ 2 / 3 * (ℓ ^ 2 + ρ ^ 2) ^ (-(3 : ℝ) / 2)) := by
  have _ := hρ
  rw [Nprofile_five_eq_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => aux_kn_hasDerivAt_F hℓ t)
    (((aux_kn_continuous_f5 hℓ).mul (continuous_pow 3)).intervalIntegrable _ _)]
  have hsq : ∀ x : ℝ, (ℓ ^ 2 + (0 : ℝ) ^ 2) ^ x = ℓ ^ (2 * x) := by
    intro x
    rw [show ℓ ^ 2 + (0 : ℝ) ^ 2 = ℓ ^ 2 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]
    norm_num
  have h1 : (ℓ ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 : ℝ) / 2) = ℓ⁻¹ := by
    rw [hsq, show 2 * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have h3 : (ℓ ^ 2 + (0 : ℝ) ^ 2) ^ (-(3 : ℝ) / 2) = (ℓ ^ 3)⁻¹ := by
    rw [hsq, show 2 * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hℓ.le,
      Real.rpow_natCast]
  have hz : 2 / (3 * ℓ) - ℓ⁻¹ + ℓ ^ 2 / 3 * (ℓ ^ 3)⁻¹ = 0 := by
    field_simp; ring
  rw [h1, h3, hz]
  ring

/-- `h_ℓ(q) = ∫_0^1 f₅(ℓ, √q s) s³ ds` for `0 < q ≤ 1`. -/
theorem hK_eq_integral {ℓ q : ℝ} (hℓ : 0 < ℓ) (hq : 0 < q) (hq1 : q ≤ 1) :
    hK ℓ q = ∫ s in (0 : ℝ)..1, f5 ℓ (Real.sqrt q * s) * s ^ 3 := by
  have _ := hℓ
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => f5 ℓ t * t ^ 3) hs.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [← Nprofile_five_eq_integral] at hsub
  have hg : (∫ s in (0 : ℝ)..1, f5 ℓ (Real.sqrt q * s) * (Real.sqrt q * s) ^ 3) =
      Real.sqrt q ^ 3 * ∫ s in (0 : ℝ)..1, f5 ℓ (Real.sqrt q * s) * s ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  have hq2 : Real.sqrt q ^ 4 = q ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hq.le]
  have hN : Nprofile 5 ℓ (Real.sqrt q) =
      q ^ 2 * ∫ s in (0 : ℝ)..1, f5 ℓ (Real.sqrt q * s) * s ^ 3 := by
    calc Nprofile 5 ℓ (Real.sqrt q)
        = Real.sqrt q * ((Real.sqrt q)⁻¹ * Nprofile 5 ℓ (Real.sqrt q)) := by field_simp
      _ = Real.sqrt q * (Real.sqrt q ^ 3 * ∫ s in (0 : ℝ)..1, f5 ℓ (Real.sqrt q * s) * s ^ 3) := by
        rw [← hsub, hg]
      _ = q ^ 2 * ∫ s in (0 : ℝ)..1, f5 ℓ (Real.sqrt q * s) * s ^ 3 := by rw [← hq2]; ring
  unfold hK
  rw [min_eq_left hq1, hN]
  field_simp

/-- `h_ℓ(q) = N₅(1; ℓ)/q²` for `q ≥ 1`. -/
theorem hK_eq_of_one_le {ℓ q : ℝ} (hq : 1 ≤ q) : hK ℓ q = Nprofile 5 ℓ 1 / q ^ 2 := by
  unfold hK
  rw [min_eq_right hq, Real.sqrt_one]

/-! ### (K1)–(K3) -/

/-- **(K2), monotone**: `h_ℓ` is nondecreasing on `(0, 1]`. -/
theorem hK_monotoneOn {ℓ : ℝ} (hℓ : 0 < ℓ) : MonotoneOn (hK ℓ) (Ioc 0 1) := by
  intro x hx y hy hxy
  rw [hK_eq_integral hℓ hx.1 hx.2, hK_eq_integral hℓ hy.1 hy.2]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((aux_kn_continuous_int hℓ _).intervalIntegrable _ _)
    ((aux_kn_continuous_int hℓ _).intervalIntegrable _ _)
    fun s hs => aux_kn_integrand_mono hℓ hx.1.le hxy hs.1

/-- **(K2), concave**: `h_ℓ` is concave on `(0, 1]`. -/
theorem hK_concaveOn {ℓ : ℝ} (hℓ : 0 < ℓ) : ConcaveOn ℝ (Ioc 0 1) (hK ℓ) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  have hI : ∀ c : ℝ, IntervalIntegrable (fun s : ℝ => f5 ℓ (c * s) * s ^ 3) volume 0 1 :=
    fun c => (aux_kn_continuous_int hℓ c).intervalIntegrable 0 1
  rw [hK_eq_integral hℓ hx.1 hx.2, hK_eq_integral hℓ hy.1 hy.2, hK_eq_integral hℓ hz.1 hz.2,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hI _).const_mul _) ((hI _).const_mul _)]
  exact intervalIntegral.integral_mono_on zero_le_one
    (((hI _).const_mul _).add ((hI _).const_mul _)) (hI _)
    fun s hs => aux_kn_concave_pt hℓ hx.1.le hy.1.le ha hb hab hs.1

/-- `N₅(1; ℓ) > 0` for `ℓ ≥ 1` (`N₅(1; 1) = 0.1049`, trkcert stage 1 [1]). -/
theorem Nprofile_five_one_pos {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : 0 < Nprofile 5 ℓ 1 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hb := hand_bound (d := 5) (by norm_num) hℓ0 zero_le_one
  have hc : Continuous fun t : ℝ => t ^ (5 - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((5 : ℕ) : ℝ) / 2) :=
    (continuous_pow _).mul ((continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (aux_kn_w_pos hℓ0 t).ne')
  have hsplit : Nprofile 5 ℓ 1 = (∫ t in (0 : ℝ)..1, t ^ (5 - 2)) -
      T 5 * ∫ t in (0 : ℝ)..1, t ^ (5 - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((5 : ℕ) : ℝ) / 2) := by
    unfold Nprofile
    have i1 : IntervalIntegrable (fun t : ℝ => t ^ (5 - 2)) volume 0 1 :=
      (continuous_pow _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ =>
        T 5 * (t ^ (5 - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((5 : ℕ) : ℝ) / 2))) volume 0 1 :=
      (continuous_const.mul hc).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
    congr 1; ext t; ring
  have h4 : (∫ t in (0 : ℝ)..1, t ^ (5 - 2)) = 1 / 4 := by norm_num [integral_pow]
  have hW : (2 : ℝ) ≤ (ℓ ^ 2 + 1 ^ 2) ^ ((((5 : ℕ) : ℝ) - 2) / 2) := by
    have h1 : (1 : ℝ) ≤ ℓ ^ 2 + 1 ^ 2 := by nlinarith
    calc (2 : ℝ) ≤ (ℓ ^ 2 + 1 ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hD : (8 : ℝ) ≤
      (((5 : ℕ) : ℝ) - 1) * ℓ ^ 2 * (ℓ ^ 2 + 1 ^ 2) ^ ((((5 : ℕ) : ℝ) - 2) / 2) := by
    have hl2 : (1 : ℝ) ≤ ℓ ^ 2 := by nlinarith
    have : (((5 : ℕ) : ℝ) - 1) = 4 := by norm_num
    rw [this]
    nlinarith
  have hI : (∫ t in (0 : ℝ)..1, t ^ (5 - 2) * (ℓ ^ 2 + t ^ 2) ^ (-((5 : ℕ) : ℝ) / 2)) ≤ 1 / 8 := by
    refine hb.trans ?_
    rw [one_pow]
    exact one_div_le_one_div_of_le (by norm_num) hD
  rw [hsplit, h4, T_five]
  linarith

/-- **(K3), antitone**: `h_ℓ` is nonincreasing on `[1, ∞)` for `ℓ ≥ 1`. -/
theorem hK_antitoneOn {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : AntitoneOn (hK ℓ) (Ici 1) := by
  intro x hx y hy hxy
  have hx' : (1 : ℝ) ≤ x := hx
  rw [hK_eq_of_one_le hx, hK_eq_of_one_le hy]
  exact div_le_div_of_nonneg_left (Nprofile_five_one_pos hℓ).le (by positivity)
    (pow_le_pow_left₀ (by linarith) hxy 2)

/-- **(K3), convex**: `h_ℓ` is convex on `[1, ∞)` for `ℓ ≥ 1`. -/
theorem hK_convexOn {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : ConvexOn ℝ (Ici 1) (hK ℓ) := by
  have hN := (Nprofile_five_one_pos hℓ).le
  have h := ((convexOn_zpow (𝕜 := ℝ) (-2)).subset
    (fun x (hx : x ∈ Ici (1 : ℝ)) => (show (0 : ℝ) < x from lt_of_lt_of_le one_pos hx))
    (convex_Ici 1)).smul hN
  refine h.congr fun q hq => ?_
  simp only [smul_eq_mul, zpow_neg, zpow_ofNat]
  rw [hK_eq_of_one_le hq, div_eq_mul_inv]

/-- **(K1)**: `h_ℓ(q) ≤ h_{ℓ'}(q)` for `1 ≤ ℓ ≤ ℓ'`, `q > 0`. -/
theorem hK_mono_ell {ℓ ℓ' q : ℝ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ ℓ') (hq : 0 < q) :
    hK ℓ q ≤ hK ℓ' q := by
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ0' : 0 < ℓ' := by linarith
  by_cases h1 : q ≤ 1
  · rw [hK_eq_integral hℓ0 hq h1, hK_eq_integral hℓ0' hq h1]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((aux_kn_continuous_int hℓ0 _).intervalIntegrable _ _)
      ((aux_kn_continuous_int hℓ0' _).intervalIntegrable _ _)
      fun s hs => mul_le_mul_of_nonneg_right (aux_kn_f5_mono_ell hℓ0 hℓ') (pow_nonneg hs.1 3)
  · push Not at h1
    rw [hK_eq_of_one_le h1.le, hK_eq_of_one_le h1.le, Nprofile_five_eq_integral,
      Nprofile_five_eq_integral]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg q)
    exact intervalIntegral.integral_mono_on zero_le_one
      (((aux_kn_continuous_f5 hℓ0).mul (continuous_pow 3)).intervalIntegrable _ _)
      (((aux_kn_continuous_f5 hℓ0').mul (continuous_pow 3)).intervalIntegrable _ _)
      fun t ht => mul_le_mul_of_nonneg_right (aux_kn_f5_mono_ell hℓ0 hℓ') (pow_nonneg ht.1 3)

/-- `h_ℓ` is continuous on `(0, ∞)`. -/
theorem continuousOn_hK {ℓ : ℝ} (hℓ : 0 < ℓ) : ContinuousOn (hK ℓ) (Ioi 0) := by
  change ContinuousOn (fun q => Nprofile 5 ℓ (Real.sqrt (min q 1)) / q ^ 2) (Ioi 0)
  refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn
    fun q hq => pow_ne_zero 2 (ne_of_gt hq)
  exact ((continuous_Nprofile 5 hℓ).comp
    (Real.continuous_sqrt.comp (continuous_id.min continuous_const))).continuousOn

/-- Unimodality: on `[qa, qb]` with `qa > 0`, `h_ℓ ≥ min(h_ℓ(qa), h_ℓ(qb))` (`ℓ ≥ 1`). -/
theorem min_hK_le {ℓ qa q qb : ℝ} (hℓ : 1 ≤ ℓ) (ha : 0 < qa) (hq : qa ≤ q) (hq' : q ≤ qb) :
    min (hK ℓ qa) (hK ℓ qb) ≤ hK ℓ q := by
  by_cases h1 : q ≤ 1
  · exact min_le_of_left_le
      (hK_monotoneOn (by linarith) ⟨ha, hq.trans h1⟩ ⟨ha.trans_le hq, h1⟩ hq)
  · push Not at h1
    exact min_le_of_right_le (hK_antitoneOn hℓ (show (1 : ℝ) ≤ q from h1.le)
      (show (1 : ℝ) ≤ qb by linarith) hq')

/-- `N₅(·; ℓ)` is nondecreasing on `[√ρ₀², ∞)` (the sign change of `f₅`), `0 < ℓ`. -/
theorem Nprofile_five_mono {ℓ a b : ℝ} (hℓ : 0 < ℓ) (ha : 0 ≤ a) (hab : a ≤ b)
    (h0 : rho0sq ℓ ≤ a ^ 2) : Nprofile 5 ℓ a ≤ Nprofile 5 ℓ b :=
  Nprofile_mono_of_tau_sq_le (by norm_num) hℓ ha hab (by unfold rho0sq at h0; linarith)

/-! ### Axiom audit -/

/-- info: 'Sausage.Trk.hK_concaveOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hK_concaveOn

/-- info: 'Sausage.Trk.hK_convexOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hK_convexOn

/-- info: 'Sausage.Trk.Nprofile_five_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nprofile_five_eq

/-- info: 'Sausage.Trk.tau_five_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tau_five_sq_le

end Sausage.Trk
