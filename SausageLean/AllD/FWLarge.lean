import SausageLean.AllD.FWCheck
import SausageLean.AllD.Constants
import SausageLean.AllD.PhiLeft

/-!
# `lem:fw-large`: `B(d, k) > T_d` for every `d ≥ 100` and `k ∈ [3, d]`

The paper's proof, transcribed, with one change of variable kept implicit. By `lem:constants`
(ii), `B(d, k) > T_d` iff `Z_d B(d, k) > 2d/(d − 1)`. On `[π/4, π/2)`, `w₂ = csc^d` and
`C_d' = sin^{d−2}/Z_d`, so

`Z_d (w₂(x) − 1) φ_{d,k}(x) = k csc²x (1 − sin^d x) [1 − (k − 1) C_{d−1}(β(x))]₊`,

`β(x) = arccos(tan(γ₀/2)/tan x)`, `tan(γ₀/2) = 1/√7`. The paper substitutes `t = cot x`; here
the partition is written in `x` directly: on `[arccot b, arccot a]` (`0 < a ≤ b ≤ 1`) the factor
`1 − sin^d x` is at least `1 − (1 + a²)^{−d/2}` (its value at `arccot a`), `C_{d−1}(β(x))` is at
most `C_{d−1}(β(arccot a)) = C_{d−1}(arccos(a/√7)) ≤ ŝ_d(a)` (`∫_0^β sin^{d−3} ≤ sin^{d−2}β/
((d − 2) cos β)`, `integral_sin_pow_le_div_cos`), and `∫ csc² = cot(arccot b) − cot(arccot a)
= b − a`. Summing over `a_i = i/M` gives `Z_d B(d, k) ≥ S_k(d)`; the single interval `[3/4, 1]`
with `k ≥ 11` and `k − 1 ≤ d − 1` gives `Z_d B(d, k) ≥ Λ(d)`. Both are non-decreasing in `d`
(`ŝ_{d+1}/ŝ_d ≤ (1 − t²/7)^{1/2} < 1` from `(d − 2) Z_{d−1} ≤ (d − 1) Z_d`, which is
`lem:constants` (b), proved here from (iii)'s `2π ≤ (n + 2) K_{n+1}²`; and
`d ŝ_{d+1}(3/4) ≤ (d − 1) ŝ_d(3/4)` from `√(103/112) ≤ 99/100 ≤ (d − 1)/d`), while `2d/(d − 1) ≤ 200/99`; `lem:fw-check` (`fw_check_aux`) supplies the values at
`d = 100`.
-/

open Real MeasureTheory Set Finset

noncomputable section

namespace Sausage.AllD

variable {d k : ℕ}

/-! ### `Z_d` and `lem:constants` (b), (c) -/

/-- `Z_d = K_{d−2}` (`K_n = ∫_0^π sin^n`). -/
theorem Zint_eq_K (hd : 3 ≤ d) : Zint d = K (d - 2) :=
  (K_eq_integral_sin_pow (by omega)).symm

/-- `Z_d > 0`. -/
theorem Zint_pos (d : ℕ) : 0 < Zint d := integral_sin_pow_pos d

/-- `Z_d T_d = 2d/(d − 1)`: `T_d = 2/K_d` and `K_{d−2}/K_d = d/(d − 1)` (`K_mul_succ` twice).
Paper: `lem:constants`. -/
theorem Zint_mul_T (hd : 3 ≤ d) : Zint d * T d = 2 * d / ((d : ℝ) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 3 := ⟨d - 3, by omega⟩
  rw [Zint_eq_K hd, show j + 3 - 2 = j + 1 by omega, T]
  have hK1 := K_pos (j + 1)
  have hK2 := K_pos (j + 2)
  have hK3 := K_pos (j + 3)
  have h1 : K (j + 3) * K (j + 2) * ((j : ℝ) + 3) = 2 * π := by
    have := K_mul_succ (j + 1)
    push_cast at this
    rw [show (j : ℝ) + 1 + 2 = j + 3 by ring] at this
    rw [this]; field_simp
  have h2 : K (j + 2) * K (j + 1) * ((j : ℝ) + 2) = 2 * π := by
    have := K_mul_succ j
    rw [this]; field_simp
  have h3 : K (j + 2) * (K (j + 1) * ((j : ℝ) + 2)) = K (j + 2) * (K (j + 3) * ((j : ℝ) + 3)) := by
    linear_combination h2 - h1
  have h4 := mul_left_cancel₀ hK2.ne' h3
  push_cast
  rw [show (j : ℝ) + 3 - 1 = j + 2 by ring, mul_div_assoc', div_eq_div_iff hK3.ne' (by linarith)]
  linear_combination 2 * h4

/-- `(d − 2) Z_{d−1} ≤ (d − 1) Z_d` for `d ≥ 4`: with `Z_n = K_{n−2}` and `n = d − 3`, this is
`(n + 1) K_n ≤ (n + 2) K_{n+1}`, i.e. `(n + 1) K_n K_{n+1} = 2π ≤ (n + 2) K_{n+1}²`
(`K_mul_succ`, `two_pi_le_mul_K_sq`). -/
theorem sub_two_mul_Zint_pred_le (hd : 4 ≤ d) :
    ((d : ℝ) - 2) * Zint (d - 1) ≤ ((d : ℝ) - 1) * Zint d := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 4 := ⟨d - 4, by omega⟩
  rw [show j + 4 - 1 = j + 3 by omega, Zint_eq_K (by omega), Zint_eq_K (by omega),
    show j + 3 - 2 = j + 1 by omega, show j + 4 - 2 = j + 2 by omega]
  have hK2 := K_pos (j + 2)
  have h1 : ((j : ℝ) + 2) * K (j + 1) * K (j + 2) = 2 * π := by
    have h := K_mul_succ j
    rw [eq_div_iff (by positivity)] at h
    linear_combination h
  have h2 : 2 * π ≤ ((j : ℝ) + 3) * K (j + 2) * K (j + 2) := by
    have := two_pi_le_mul_K_sq (d := j + 2) (by omega)
    push_cast at this
    rw [show (j : ℝ) + 2 + 1 = j + 3 by ring] at this
    linarith [this]
  push_cast
  rw [show (j : ℝ) + 4 - 2 = j + 2 by ring, show (j : ℝ) + 4 - 1 = j + 3 by ring]
  exact le_of_mul_le_mul_right (h1.le.trans h2) hK2

/-! ### `ŝ_d` -/

/-- `ŝ_d(t) ≥ 0` for `0 < t ≤ 1`. -/
theorem shat_nonneg (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ shat d t := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : 0 ≤ 1 - t ^ 2 / 7 := by nlinarith
  unfold shat
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu _))
    (mul_nonneg (mul_nonneg (by linarith) ht.le) (Zint_pos _).le)

/-- `ŝ_{d+1}(t) ≤ ŝ_d(t)` for `0 < t ≤ 1`, `d ≥ 4`: the ratio is
`(1 − t²/7)^{1/2} (d − 2) Z_{d−1}/((d − 1) Z_d) ≤ 1`. -/
theorem shat_succ_le (hd : 4 ≤ d) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    shat (d + 1) t ≤ shat d t := by
  have hZ := sub_two_mul_Zint_pred_le hd
  have hZd := Zint_pos d
  have hZd1 := Zint_pos (d - 1)
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 < 1 - t ^ 2 / 7 := by nlinarith
  have hu1 : 1 - t ^ 2 / 7 ≤ 1 := by nlinarith
  unfold shat
  rw [Nat.add_sub_cancel]
  push_cast
  refine div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu0.le _))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith))
      (Real.sqrt_nonneg _))
    (mul_pos (mul_pos (by linarith) ht) hZd1) ?_
  have := mul_le_mul_of_nonneg_right hZ ht.le
  convert this using 1 <;> ring

/-- `ŝ_{d'}(t) ≤ ŝ_d(t)` for `4 ≤ d ≤ d'`, `0 < t ≤ 1`. -/
theorem shat_antitone_of_le (hd : 4 ≤ d) {d' : ℕ} (hdd : d ≤ d') {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) : shat d' t ≤ shat d t := by
  induction d', hdd using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (shat_succ_le (by omega) ht ht1).trans ih

/-- `d ŝ_{d+1}(3/4) ≤ (d − 1) ŝ_d(3/4)` for `d ≥ 100`: `d (1 − 9/112)^{1/2}/(d − 1) ≤
(100/99) √(103/112) < 1`. -/
private lemma aux_fwl_succ_mul_shat_le (hd : 100 ≤ d) :
    (d : ℝ) * shat (d + 1) (3 / 4) ≤ ((d : ℝ) - 1) * shat d (3 / 4) := by
  have hZ := sub_two_mul_Zint_pred_le (d := d) (by omega)
  have hZd := Zint_pos d
  have hZd1 := Zint_pos (d - 1)
  have hd100 : (100 : ℝ) ≤ d := by exact_mod_cast hd
  unfold shat
  rw [Nat.add_sub_cancel]
  push_cast
  set u : ℝ := 1 - (3 / 4) ^ 2 / 7 with hu
  have hu0 : 0 < u := by rw [hu]; norm_num
  have hroot : u ^ ((1 : ℝ) / 2) ≤ 99 / 100 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num), hu]; norm_num
  have hsplit : u ^ (((d : ℝ) + 1 - 2) / 2) = u ^ (((d : ℝ) - 2) / 2) * u ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  rw [hsplit]
  have hP : 0 ≤ Real.sqrt 7 * u ^ (((d : ℝ) - 2) / 2) * (3 / 4) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu0.le _)) (by norm_num)
  have h2 : (d : ℝ) * u ^ ((1 : ℝ) / 2) ≤ (d : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hroot (by linarith : (0 : ℝ) ≤ d)
    linarith
  have key := mul_le_mul h2 hZ (mul_nonneg (by linarith) hZd1.le) (by linarith)
  have key' := mul_le_mul_of_nonneg_left key hP
  have hD1 : (0 : ℝ) < ((d : ℝ) + 1 - 2) * (3 / 4) * Zint d :=
    mul_pos (mul_pos (by linarith) (by norm_num)) hZd
  have hD2 : (0 : ℝ) < ((d : ℝ) - 2) * (3 / 4) * Zint (d - 1) :=
    mul_pos (mul_pos (by linarith) (by norm_num)) hZd1
  calc (d : ℝ) * (Real.sqrt 7 * (u ^ (((d : ℝ) - 2) / 2) * u ^ ((1 : ℝ) / 2)) /
          (((d : ℝ) + 1 - 2) * (3 / 4) * Zint d))
      = ((d : ℝ) * (Real.sqrt 7 * (u ^ (((d : ℝ) - 2) / 2) * u ^ ((1 : ℝ) / 2)))) /
          (((d : ℝ) + 1 - 2) * (3 / 4) * Zint d) := by ring
    _ ≤ (((d : ℝ) - 1) * (Real.sqrt 7 * u ^ (((d : ℝ) - 2) / 2))) /
          (((d : ℝ) - 2) * (3 / 4) * Zint (d - 1)) :=
        (div_le_div_iff₀ hD1 hD2).2 (by convert key' using 1 <;> ring)
    _ = ((d : ℝ) - 1) * (Real.sqrt 7 * u ^ (((d : ℝ) - 2) / 2) /
          (((d : ℝ) - 2) * (3 / 4) * Zint (d - 1))) := by ring

/-- `(d − 1) ŝ_d(3/4) ≤ 99 ŝ₁₀₀(3/4)` for `d ≥ 100`. -/
private lemma aux_fwl_mul_shat_antitone (hd : 100 ≤ d) :
    ((d : ℝ) - 1) * shat d (3 / 4) ≤ 99 * shat 100 (3 / 4) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := aux_fwl_succ_mul_shat_le hn
    push_cast
    rw [show (n : ℝ) + 1 - 1 = n by ring]
    exact this.trans ih

/-! ### Monotonicity of `S_k(d)` and `Λ(d)` in `d` -/

/-- Each summand of `S_k(d)` is non-decreasing in `d` (for `d ≥ 100`): `(1 + a²)^{−d/2}`
decreases and `ŝ_d(a)` decreases. -/
private lemma aux_fwl_term_mono (hd : 100 ≤ d) (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (1 - (1 + a ^ 2) ^ (-((100 : ℕ) : ℝ) / 2)) * max 0 (1 - ((k : ℝ) - 1) * shat 100 a) ≤
      (1 - (1 + a ^ 2) ^ (-(d : ℝ) / 2)) * max 0 (1 - ((k : ℝ) - 1) * shat d a) := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 + a ^ 2) ^ (-(d : ℝ) / 2) ≤ (1 + a ^ 2) ^ (-((100 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by push_cast; linarith)
  have h2 : (1 + a ^ 2) ^ (-((100 : ℕ) : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by push_cast; norm_num)
  have h3 : shat d a ≤ shat 100 a := shat_antitone_of_le (by norm_num) hd ha ha1
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact mul_le_mul (by linarith)
    (max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left h3 hk1) 1))
    (le_max_left _ _) (by linarith)

/-- `S_k(100) ≤ S_k(d)` for `d ≥ 100`. -/
private lemma aux_fwl_Ssum_mono (hd : 100 ≤ d) (hk : 1 ≤ k) {M : ℕ} :
    Ssum 100 k M ≤ Ssum d k M := by
  unfold Ssum
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  have hi' := Finset.mem_Ico.1 hi
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  exact aux_fwl_term_mono hd hk (div_pos (by exact_mod_cast hi'.1) hM0)
    ((div_le_one hM0).2 (by exact_mod_cast hi'.2.le))

/-- `Λ(100) ≤ Λ(d)` for `d ≥ 100`, given `1 − 99 ŝ₁₀₀(3/4) ≥ 0`. -/
private lemma aux_fwl_Lam_mono (hd : 100 ≤ d) (hpos : 0 ≤ 1 - 99 * shat 100 (3 / 4)) :
    Lam 100 (3 / 4) 11 ≤ Lam d (3 / 4) 11 := by
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : (1 + (3 / 4 : ℝ) ^ 2) ^ (-(d : ℝ) / 2) ≤ (1 + (3 / 4 : ℝ) ^ 2) ^ (-(100 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hA1 : (1 + (3 / 4 : ℝ) ^ 2) ^ (-(100 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hB := aux_fwl_mul_shat_antitone hd
  unfold Lam
  push_cast
  rw [show (100 : ℝ) - 1 = 99 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith) hpos
    (mul_nonneg (by norm_num) (by linarith))

/-! ### The integrand on `[π/4, π/2)` -/

/-- `tan(γ₀/2) = 1/√7` (`cos γ₀ = 3/4`, so `cos²(γ₀/2) = 7/8`, `sin²(γ₀/2) = 1/8`). -/
theorem tan_gamma0_half : Real.tan (gamma0 / 2) = 1 / Real.sqrt 7 := by
  have hpi := Real.pi_pos
  have hg0 := gamma0_pos
  have hg1 := gamma0_le_half_pi
  have hcos : Real.cos gamma0 = 3 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hc : 0 < Real.cos (gamma0 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (gamma0 / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2 : Real.cos (gamma0 / 2) ^ 2 = 7 / 8 := by
    have := Real.cos_two_mul (gamma0 / 2)
    rw [show 2 * (gamma0 / 2) = gamma0 by ring, hcos] at this
    linarith
  have hs2 : Real.sin (gamma0 / 2) ^ 2 = 1 / 8 := by
    have := Real.sin_sq_add_cos_sq (gamma0 / 2)
    linarith
  have htan : 0 ≤ Real.tan (gamma0 / 2) := by
    rw [Real.tan_eq_sin_div_cos]; positivity
  have h7 : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.tan (gamma0 / 2) ^ 2 = (1 / Real.sqrt 7) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, hs2, hc2, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (pow_left_inj₀ htan (by positivity) two_ne_zero).1 hsq

/-- `C_{d−1}(arccos(a/√7)) ≤ ŝ_d(a)` for `0 < a ≤ 1`: `∫_0^β sin^{d−3} ≤ sin^{d−2}β/((d − 2) cos β)`
with `cos β = a/√7`, `sin β = √(1 − a²/7)`. -/
theorem capMeasure_arccos_le_shat (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    capMeasure (d - 1) (Real.arccos (a / Real.sqrt 7)) ≤ shat d a := by
  have h7 : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
  have h7' : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h71 : (1 : ℝ) ≤ Real.sqrt 7 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hx0 : 0 < a / Real.sqrt 7 := div_pos ha h7
  have hx1 : a / Real.sqrt 7 ≤ 1 := by rw [div_le_one h7]; linarith
  have hβ0 : 0 ≤ Real.arccos (a / Real.sqrt 7) := Real.arccos_nonneg _
  have hβ2 : Real.arccos (a / Real.sqrt 7) < π / 2 := Real.arccos_lt_pi_div_two.2 hx0
  have hcosβ : Real.cos (Real.arccos (a / Real.sqrt 7)) = a / Real.sqrt 7 :=
    Real.cos_arccos (by linarith) hx1
  have hsinβ : Real.sin (Real.arccos (a / Real.sqrt 7)) = Real.sqrt (1 - a ^ 2 / 7) := by
    rw [Real.sin_arccos, div_pow, h7']
  have hu0 : 0 ≤ 1 - a ^ 2 / 7 := by nlinarith
  have hZ := Zint_pos (d - 1)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hI := integral_sin_pow_le_div_cos (d - 3) hβ0 hβ2
  have hcap : capMeasure (d - 1) (Real.arccos (a / Real.sqrt 7)) =
      (∫ t in (0 : ℝ)..Real.arccos (a / Real.sqrt 7), Real.sin t ^ (d - 3)) / Zint (d - 1) := by
    rw [capMeasure, Zint, show d - 1 - 2 = d - 3 by omega]
  have hcast : ((d - 3 : ℕ) : ℝ) + 1 = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : Real.sin (Real.arccos (a / Real.sqrt 7)) ^ (d - 3 + 1) =
      (1 - a ^ 2 / 7) ^ (((d : ℝ) - 2) / 2) := by
    rw [hsinβ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu0,
      show d - 3 + 1 = d - 2 by omega]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcap, shat]
  refine (div_le_div_of_nonneg_right hI hZ.le).trans (le_of_eq ?_)
  rw [hexp, hcast, hcosβ]
  field_simp

/-- On `[π/4, π/2)`:
`Z_d (w₂(x) − 1) φ_{d,k}(x) = k csc²x (1 − sin^d x) [1 − (k − 1) C_{d−1}(β(x))]₊`. -/
theorem Zint_mul_integrand_eq (hd : 3 ≤ d) (k : ℕ) {x : ℝ} (hx : π / 4 ≤ x)
    (hx' : x < π / 2) :
    Zint d * ((wKernel d 2 x - 1) * wFW d k gamma0 x) =
      k * (1 / Real.sin x ^ 2) * (1 - Real.sin x ^ d) *
        max 0 (1 - ((k : ℝ) - 1) *
          capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x))) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hZ := Zint_pos d
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [wKernel, wRad_two_eq_csc hx hx', wFW]
  have hcd : capDensity (m + 2) x = Real.sin x ^ m / Zint (m + 2) := rfl
  have hs' : Real.sin x ≠ 0 := hs.ne'
  have hsp : Real.sin x ^ (m + 2) ≠ 0 := pow_ne_zero _ hs'
  rw [hcd, one_div_pow]
  field_simp
  ring

/-! ### Integrability of `(w₂ − 1) φ_{d,k}` on `[0, π]` -/

private lemma aux_fwl_measurable_wFW (hd : 3 ≤ d) (m : ℕ) (γ : ℝ) : Measurable (wFW d m γ) := by
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hcapm : Measurable (capMeasure (d - 1)) := (capMeasure_continuous (by omega)).measurable
  unfold wFW
  exact (measurable_const.mul ((Real.continuous_sin.pow _).measurable.div_const _)).mul
    (measurable_const.max (measurable_const.sub (measurable_const.mul (hcapm.comp
      (Real.measurable_arccos.comp (measurable_const.div htan))))))

private lemma aux_fwl_capMeasure_arccos_nonneg (hd : 3 ≤ d) (t : ℝ) :
    0 ≤ capMeasure (d - 1) (Real.arccos t) := by
  rw [← capMeasure_zero (d - 1)]
  exact capMeasure_mono (by omega) ⟨le_rfl, Real.pi_pos.le⟩
    ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩ (Real.arccos_nonneg t)

private lemma aux_fwl_capDensity_nonneg {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    0 ≤ capDensity d t :=
  div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ) _)
    (integral_sin_pow_pos d).le

/-- `0 ≤ (w₂ − 1) φ_{d,k} ≤ √2^d · k/Z_d` on `[0, π]`. -/
theorem fwIntegrand_bounds (hd : 3 ≤ d) (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hxπ : x ≤ π) :
    0 ≤ (wKernel d 2 x - 1) * wFW d k gamma0 x ∧
      (wKernel d 2 x - 1) * wFW d k gamma0 x ≤ Real.sqrt 2 ^ d * (k / Zint d) := by
  have hZ := Zint_pos d
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw0 : 0 ≤ wKernel d 2 x - 1 := by
    rw [sub_nonneg, wKernel]; exact one_le_pow₀ (one_le_wRad le_rfl hx0 hxπ)
  have hw1 : wKernel d 2 x - 1 ≤ Real.sqrt 2 ^ d := by
    have := pow_le_pow_left₀ (by linarith [one_le_wRad (L := 2) le_rfl hx0 hxπ])
      (wRad_le_sqrt_two (L := 2) hx0) d
    rw [wKernel]; linarith
  set C := capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x)) with hC
  have hC0 : 0 ≤ C := aux_fwl_capMeasure_arccos_nonneg hd _
  have hmax0 : 0 ≤ max 0 (1 - ((k : ℝ) - 1) * C) := le_max_left _ _
  have hmax1 : max 0 (1 - ((k : ℝ) - 1) * C) ≤ 1 := max_le zero_le_one (by nlinarith)
  have hcd0 : 0 ≤ capDensity d x := aux_fwl_capDensity_nonneg hx0 hxπ
  have hcd1 : capDensity d x ≤ 1 / Zint d := by
    change Real.sin x ^ (d - 2) / Zint d ≤ 1 / Zint d
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ) (Real.sin_le_one x)) hZ.le
  have hw : 0 ≤ wFW d k gamma0 x :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hcd0) hmax0
  have hw' : wFW d k gamma0 x ≤ k / Zint d := by
    unfold wFW
    rw [← hC]
    calc (k : ℝ) * capDensity d x * max 0 (1 - ((k : ℝ) - 1) * C) ≤ k * (1 / Zint d) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcd1 (Nat.cast_nonneg _)) hmax1 hmax0
            (by positivity)
      _ = k / Zint d := by ring
  exact ⟨mul_nonneg hw0 hw, mul_le_mul hw1 hw' hw (by positivity)⟩

/-- `(w₂ − 1) φ_{d,k}` is interval integrable on every `[a, b] ⊆ [0, π]`. -/
theorem intervalIntegrable_fwIntegrand (hd : 3 ≤ d) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ π) :
    IntervalIntegrable (fun x => (wKernel d 2 x - 1) * wFW d k gamma0 x) volume a b := by
  have hmeas : Measurable fun x => (wKernel d 2 x - 1) * wFW d k gamma0 x :=
    (((measurable_wRad 2).pow_const d).sub measurable_const).mul
      (aux_fwl_measurable_wFW hd k gamma0)
  refine (intervalIntegrable_const (c := Real.sqrt 2 ^ d * (k / Zint d))).mono_fun
    hmeas.aestronglyMeasurable ?_
  rw [uIoc_of_le hab]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨h0, h1⟩ := fwIntegrand_bounds hd hk (ha.trans hx.1.le) (hx.2.trans hb)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg h0]
  exact h1.trans (le_abs_self _)

/-! ### `∫ csc²` and the arctan bookkeeping -/

/-- `∫_x^y csc² = cot x − cot y` for `0 < x ≤ y < π`. -/
private lemma aux_fwl_integral_csc_sq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) :
    ∫ t in x..y, 1 / Real.sin t ^ 2 = Real.cos x / Real.sin x - Real.cos y / Real.sin y := by
  have hsin : ∀ t ∈ uIcc x y, 0 < Real.sin t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hint : IntervalIntegrable (fun t => 1 / Real.sin t ^ 2) volume x y :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (Real.continuous_sin.continuousOn.pow 2) fun t ht => pow_ne_zero 2 (hsin t ht).ne')
  have hderiv : ∀ t ∈ uIcc x y, HasDerivAt
      (fun t => -(Real.cos t / Real.sin t)) (1 / Real.sin t ^ 2) t := by
    intro t ht
    have hs := (hsin t ht).ne'
    have h := ((Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs).neg
    convert h using 1
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- `cot(arctan y) = 1/y` for `y > 0`. -/
private lemma aux_fwl_cot_arctan {y : ℝ} (hy : 0 < y) :
    Real.cos (Real.arctan y) / Real.sin (Real.arctan y) = 1 / y := by
  rw [Real.cos_arctan, Real.sin_arctan]
  have : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- `sin(arctan(1/a)) = 1/√(1 + a²)` for `a > 0`. -/
private lemma aux_fwl_sin_arctan_inv {a : ℝ} (ha : 0 < a) :
    Real.sin (Real.arctan (1 / a)) = 1 / Real.sqrt (1 + a ^ 2) := by
  rw [Real.sin_arctan]
  have h1 : 1 + (1 / a) ^ 2 = (1 + a ^ 2) / a ^ 2 := by field_simp; ring
  rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  field_simp

/-- `(1/√(1 + a²))^d = (1 + a²)^{−d/2}`. -/
private lemma aux_fwl_pow_sqrt_inv (a : ℝ) (d : ℕ) :
    (1 / Real.sqrt (1 + a ^ 2)) ^ d = (1 + a ^ 2) ^ (-(d : ℝ) / 2) := by
  have h0 : (0 : ℝ) ≤ 1 + a ^ 2 := by positivity
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h0, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 1
  ring

/-! ### The one-interval estimate -/

/-- The one-interval estimate of `lem:fw-large`'s proof in the variable `x = arccot t`: for
`0 < a ≤ b ≤ 1`, `Z_d ∫_{arccot b}^{arccot a} (w₂ − 1) φ_{d,k}` is at least
`k (1 − (1 + a²)^{−d/2}) [1 − (k − 1) ŝ_d(a)]₊ (b − a)` (the integrand is bounded below by its
value-at-`a` factors times `csc²`, and `∫ csc² = b − a`). -/
theorem interval_le_Zint_mul_integral (hd : 3 ≤ d) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    (k : ℝ) * (1 - (1 + a ^ 2) ^ (-(d : ℝ) / 2)) * max 0 (1 - ((k : ℝ) - 1) * shat d a) *
        (b - a) ≤
      Zint d * ∫ x in Real.arctan (1 / b)..Real.arctan (1 / a),
        (wKernel d 2 x - 1) * wFW d k gamma0 x := by
  have hpi := Real.pi_pos
  have hb0 : 0 < b := ha.trans_le hab
  have hxab : Real.arctan (1 / b) ≤ Real.arctan (1 / a) :=
    Real.arctan_le_arctan_iff.2 (one_div_le_one_div_of_le ha hab)
  have hxb4 : π / 4 ≤ Real.arctan (1 / b) := by
    rw [← Real.arctan_one]
    exact Real.arctan_le_arctan_iff.2 (by rw [le_one_div one_pos hb0, one_div_one]; exact hb)
  have hxa2 : Real.arctan (1 / a) < π / 2 := Real.arctan_lt_pi_div_two _
  have hxb0 : 0 < Real.arctan (1 / b) := by linarith
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hA0 : 0 ≤ 1 - (1 + a ^ 2) ^ (-(d : ℝ) / 2) := by
    have := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith : (1 : ℝ) ≤ 1 + a ^ 2)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith : -(d : ℝ) / 2 ≤ 0)
    linarith
  set c := (k : ℝ) * (1 - (1 + a ^ 2) ^ (-(d : ℝ) / 2)) * max 0 (1 - ((k : ℝ) - 1) * shat d a)
    with hc
  -- pointwise: `c csc² ≤ Z_d (w₂ − 1) φ_{d,k}` on `[arccot b, arccot a]`
  have hpt : ∀ x ∈ Icc (Real.arctan (1 / b)) (Real.arctan (1 / a)),
      c * (1 / Real.sin x ^ 2) ≤ Zint d * ((wKernel d 2 x - 1) * wFW d k gamma0 x) := by
    intro x hx
    have hx4 : π / 4 ≤ x := hxb4.trans hx.1
    have hx2 : x < π / 2 := lt_of_le_of_lt hx.2 hxa2
    rw [Zint_mul_integrand_eq hd k hx4 hx2]
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1 : 1 - (1 + a ^ 2) ^ (-(d : ℝ) / 2) ≤ 1 - Real.sin x ^ d := by
      have hsle : Real.sin x ≤ Real.sin (Real.arctan (1 / a)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hxa2.le hx.2
      have := pow_le_pow_left₀ hs.le hsle d
      rw [aux_fwl_sin_arctan_inv ha, aux_fwl_pow_sqrt_inv] at this
      linarith
    have h2 : capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x)) ≤
        shat d a := by
      have htx : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) hx2
      have htxa : Real.tan x ≤ Real.tan (Real.arctan (1 / a)) :=
        Real.strictMonoOn_tan.monotoneOn ⟨by linarith, hx2⟩ ⟨by linarith, hxa2⟩ hx.2
      have htg : 0 ≤ Real.tan (gamma0 / 2) := by rw [tan_gamma0_half]; positivity
      have hdiv : Real.tan (gamma0 / 2) / Real.tan (Real.arctan (1 / a)) ≤
          Real.tan (gamma0 / 2) / Real.tan x := div_le_div_of_nonneg_left htg htx htxa
      have hmono := capMeasure_mono (d := d - 1) (by omega)
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        (Real.arccos_le_arccos hdiv)
      refine hmono.trans ?_
      rw [Real.tan_arctan, tan_gamma0_half,
        show 1 / Real.sqrt 7 / (1 / a) = a / Real.sqrt 7 by field_simp]
      exact capMeasure_arccos_le_shat hd ha (hab.trans hb)
    have h3 : max 0 (1 - ((k : ℝ) - 1) * shat d a) ≤
        max 0 (1 - ((k : ℝ) - 1) *
          capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x))) :=
      max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left h2 hk1) 1)
    have hsd : Real.sin x ^ d ≤ 1 := pow_le_one₀ hs.le (Real.sin_le_one x)
    calc c * (1 / Real.sin x ^ 2) = ((k : ℝ) * (1 / Real.sin x ^ 2)) *
          ((1 - (1 + a ^ 2) ^ (-(d : ℝ) / 2)) * max 0 (1 - ((k : ℝ) - 1) * shat d a)) := by
            rw [hc]; ring
      _ ≤ ((k : ℝ) * (1 / Real.sin x ^ 2)) * ((1 - Real.sin x ^ d) *
          max 0 (1 - ((k : ℝ) - 1) *
            capMeasure (d - 1) (Real.arccos (Real.tan (gamma0 / 2) / Real.tan x)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 (le_max_left _ _) (by linarith))
              (by positivity)
      _ = _ := by ring
  -- integrate over the interval
  have hcsc : IntervalIntegrable (fun x => c * (1 / Real.sin x ^ 2)) volume
      (Real.arctan (1 / b)) (Real.arctan (1 / a)) := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (continuousOn_const.div
      (Real.continuous_sin.continuousOn.pow 2) fun x hx => pow_ne_zero 2 ?_))
    rw [uIcc_of_le hxab] at hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hF : IntervalIntegrable (fun x => Zint d * ((wKernel d 2 x - 1) * wFW d k gamma0 x))
      volume (Real.arctan (1 / b)) (Real.arctan (1 / a)) :=
    (intervalIntegrable_fwIntegrand hd hk hxb0.le hxab (by linarith)).const_mul _
  have hmono := intervalIntegral.integral_mono_on hxab hcsc hF hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    aux_fwl_integral_csc_sq hxb0 hxab (by linarith), aux_fwl_cot_arctan (by positivity),
    aux_fwl_cot_arctan (by positivity), one_div_one_div, one_div_one_div] at hmono
  exact hmono

/-! ### The Riemann sum: `Z_d ∫_{π/4}^{arctan M} ≥ S_k(d)` -/

/-- `S_k(d) ≤ Z_d ∫_{π/4}^{arctan M} (w₂ − 1) φ_{d,k}` for `M ≥ 1`: the partition
`x_i = arccot(i/M)`, `i = 1, …, M`, and the one-interval estimate on each piece. -/
theorem Ssum_le_Zint_mul_integral (hd : 3 ≤ d) (hk : 1 ≤ k) {M : ℕ} (hM : 1 ≤ M) :
    Ssum d k M ≤
      Zint d * ∫ x in (π / 4)..Real.arctan M, (wKernel d 2 x - 1) * wFW d k gamma0 x := by
  have hpi := Real.pi_pos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set F : ℝ → ℝ := fun x => (wKernel d 2 x - 1) * wFW d k gamma0 x with hF
  -- the partition points `p j = arccot((1 + j)/M)`; `p 0 = arctan M`, `p (M − 1) = π/4`
  set p : ℕ → ℝ := fun j => Real.arctan (1 / (((1 + j : ℕ) : ℝ) / M)) with hp
  have hp0 : p 0 = Real.arctan M := by
    simp only [hp, Nat.add_zero, Nat.cast_one, one_div_one_div]
  have hpM : p (M - 1) = π / 4 := by
    simp only [hp]
    rw [show 1 + (M - 1) = M by omega, div_self hM0.ne', div_one, Real.arctan_one]
  have hpos : ∀ j : ℕ, 0 < ((1 + j : ℕ) : ℝ) / M := fun j =>
    div_pos (Nat.cast_pos.2 (by omega)) hM0
  have hpp : ∀ j : ℕ, p (j + 1) ≤ p j := fun j =>
    Real.arctan_le_arctan_iff.2 (one_div_le_one_div_of_le (hpos j)
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 + j ≤ 1 + (j + 1))) hM0.le))
  have hp_nonneg : ∀ j : ℕ, 0 ≤ p j := fun j =>
    Real.arctan_nonneg.2 (one_div_nonneg.2 (hpos j).le)
  have hp_le : ∀ j : ℕ, p j ≤ π := fun j => (Real.arctan_lt_pi_div_two _).le.trans (by linarith)
  have hint : ∀ j < M - 1, IntervalIntegrable F volume (p j) (p (j + 1)) := fun j _ =>
    (intervalIntegrable_fwIntegrand hd hk (hp_nonneg (j + 1)) (hpp j) (hp_le j)).symm
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hp0, hpM] at hsum
  -- each piece
  have hpiece : ∀ j : ℕ, j < M - 1 →
      (k : ℝ) * (1 - (1 + (((1 + j : ℕ) : ℝ) / M) ^ 2) ^ (-(d : ℝ) / 2)) *
          max 0 (1 - ((k : ℝ) - 1) * shat d (((1 + j : ℕ) : ℝ) / M)) * (1 / M) ≤
        Zint d * ∫ x in p (j + 1)..p j, F x := by
    intro j hj
    have hb1 : ((1 + (j + 1) : ℕ) : ℝ) / M ≤ 1 := by
      rw [div_le_one hM0]; exact_mod_cast (by omega : 1 + (j + 1) ≤ M)
    have h := interval_le_Zint_mul_integral hd hk (a := ((1 + j : ℕ) : ℝ) / M)
      (b := ((1 + (j + 1) : ℕ) : ℝ) / M) (hpos j)
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 + j ≤ 1 + (j + 1))) hM0.le) hb1
    rw [show ((1 + (j + 1) : ℕ) : ℝ) / M - ((1 + j : ℕ) : ℝ) / M = 1 / M by push_cast; ring] at h
    exact h
  have hterms := Finset.sum_le_sum fun j hj => hpiece j (Finset.mem_range.1 hj)
  have hL : ∑ j ∈ Finset.range (M - 1),
      (k : ℝ) * (1 - (1 + (((1 + j : ℕ) : ℝ) / M) ^ 2) ^ (-(d : ℝ) / 2)) *
        max 0 (1 - ((k : ℝ) - 1) * shat d (((1 + j : ℕ) : ℝ) / M)) * (1 / M) = Ssum d k M := by
    rw [Ssum, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR : ∑ j ∈ Finset.range (M - 1), Zint d * ∫ x in p (j + 1)..p j, F x =
      Zint d * ∫ x in (π / 4)..Real.arctan M, F x := by
    rw [← Finset.mul_sum]
    congr 1
    rw [intervalIntegral.integral_symm (Real.arctan (M : ℝ)) (π / 4), ← hsum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_symm (p j) (p (j + 1))
  rw [← hL, ← hR]
  exact hterms

/-! ### `Z_d B(d, k)` from below -/

/-- `Z_d ∫_c^{c'} (w₂ − 1) φ_{d,k} ≤ Z_d B(d, k)` for `0 ≤ c ≤ c' ≤ π/2` (the integrand is
non-negative and `B(d, k) = 1 + ∫_0^{π/2}`). -/
theorem Zint_mul_integral_le_Zint_mul_Bfw (hd : 3 ≤ d) (hk : 1 ≤ k) {c c' : ℝ} (hc : 0 ≤ c)
    (hcc' : c ≤ c') (hc' : c' ≤ π / 2) :
    Zint d * ∫ x in c..c', (wKernel d 2 x - 1) * wFW d k gamma0 x ≤ Zint d * Bfw d k := by
  have hpi := Real.pi_pos
  have h1 : ∫ x in c..c', (wKernel d 2 x - 1) * wFW d k gamma0 x ≤
      ∫ x in (0 : ℝ)..(π / 2), (wKernel d 2 x - 1) * wFW d k gamma0 x :=
    intervalIntegral.integral_mono_interval hc hcc' hc'
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx =>
        (fwIntegrand_bounds hd hk hx.1.le (by linarith [hx.2])).1))
      (intervalIntegrable_fwIntegrand hd hk le_rfl (by linarith) (by linarith))
  have h2 : ∫ x in (0 : ℝ)..(π / 2), (wKernel d 2 x - 1) * wFW d k gamma0 x ≤ Bfw d k := by
    rw [Bfw]; linarith
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Zint_pos d).le

/-- **`Z_d B(d, k) ≥ S_k(d)`** (the Riemann lower sum of `lem:fw-large`'s proof), for every
`d ≥ 3`, `k ≥ 1` and `M ≥ 1` subintervals. -/
theorem Ssum_le_Zint_mul_Bfw (hd : 3 ≤ d) (hk : 1 ≤ k) {M : ℕ} (hM : 1 ≤ M) :
    Ssum d k M ≤ Zint d * Bfw d k :=
  (Ssum_le_Zint_mul_integral hd hk hM).trans (Zint_mul_integral_le_Zint_mul_Bfw hd hk
    (by positivity)
    (by rw [← Real.arctan_one]; exact Real.arctan_le_arctan_iff.2 (by exact_mod_cast hM))
    (Real.arctan_lt_pi_div_two _).le)

/-- **`Z_d B(d, k) ≥ Λ(d)`** for `11 ≤ k ≤ d`, provided `1 − (d − 1) ŝ_d(3/4) ≥ 0` (the single
interval `[3/4, 1]` of `lem:fw-large`'s proof, with `k ≥ K₀ = 11` and `k − 1 ≤ d − 1`). -/
theorem Lam_le_Zint_mul_Bfw (hd : 3 ≤ d) (hk : 11 ≤ k) (hk' : k ≤ d)
    (hpos : 0 ≤ 1 - ((d : ℝ) - 1) * shat d (3 / 4)) : Lam d (3 / 4) 11 ≤ Zint d * Bfw d k := by
  have hpi := Real.pi_pos
  have hk1 : 1 ≤ k := by omega
  have h1 := interval_le_Zint_mul_integral hd hk1 (a := 3 / 4) (b := 1) (by norm_num) (by norm_num)
    le_rfl
  rw [show (1 : ℝ) / 1 = 1 by norm_num, Real.arctan_one] at h1
  have hsh0 : 0 ≤ shat d (3 / 4) := shat_nonneg hd (by norm_num) (by norm_num)
  have hk11 : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd : (k : ℝ) - 1 ≤ (d : ℝ) - 1 := by
    have : (k : ℝ) ≤ d := by exact_mod_cast hk'
    linarith
  have hmax : 1 - ((d : ℝ) - 1) * shat d (3 / 4) ≤ max 0 (1 - ((k : ℝ) - 1) * shat d (3 / 4)) :=
    le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_right hkd hsh0])
  have hA0 : 0 ≤ 1 - (1 + (3 / 4 : ℝ) ^ 2) ^ (-(d : ℝ) / 2) := by
    have := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 1 + (3 / 4) ^ 2)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith : -(d : ℝ) / 2 ≤ 0)
    linarith
  have hLam : Lam d (3 / 4) 11 ≤
      (k : ℝ) * (1 - (1 + (3 / 4 : ℝ) ^ 2) ^ (-(d : ℝ) / 2)) *
        max 0 (1 - ((k : ℝ) - 1) * shat d (3 / 4)) * (1 - 3 / 4) := by
    have hmul := mul_le_mul
      (mul_le_mul hk11 (le_refl (1 - (1 + (3 / 4 : ℝ) ^ 2) ^ (-(d : ℝ) / 2))) hA0 (by linarith))
      hmax hpos (mul_nonneg (by linarith) hA0)
    calc Lam d (3 / 4) 11 = (1 - 3 / 4) * (11 * (1 - (1 + (3 / 4 : ℝ) ^ 2) ^ (-(d : ℝ) / 2)) *
          (1 - ((d : ℝ) - 1) * shat d (3 / 4))) := by rw [Lam]; push_cast; ring
      _ ≤ (1 - 3 / 4) * ((k : ℝ) * (1 - (1 + (3 / 4 : ℝ) ^ 2) ^ (-(d : ℝ) / 2)) *
          max 0 (1 - ((k : ℝ) - 1) * shat d (3 / 4))) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = _ := by ring
  refine hLam.trans (h1.trans (Zint_mul_integral_le_Zint_mul_Bfw hd hk1 (by positivity) ?_
    (Real.arctan_lt_pi_div_two _).le))
  rw [← Real.arctan_one]; exact Real.arctan_le_arctan_iff.2 (by norm_num)

/-! ### `lem:fw-large` -/

/-- **`lem:fw-large`**: "For every `d ≥ 100` and every integer `k ∈ [3, d]`, `B(d, k) > T_d`";
binder-identical to `Sausage.AllD.fw_large`. -/
theorem fw_large_aux {d k : ℕ} (hd : 100 ≤ d) (hk : 3 ≤ k) (hk' : k ≤ d) : T d < Bfw d k := by
  have hd3 : 3 ≤ d := by omega
  have hk1 : 1 ≤ k := by omega
  have hZ := Zint_pos d
  have hZT := Zint_mul_T hd3
  have hd' : (100 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hS, hL, hs⟩ := fw_check_aux
  have hratio : 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ 200 / 99 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  suffices h : Zint d * T d < Zint d * Bfw d k from lt_of_mul_lt_mul_left h hZ.le
  rw [hZT]
  rcases le_or_gt k 10 with hk10 | hk10
  · -- `3 ≤ k ≤ 10`: through `S_k`
    calc 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ 200 / 99 := hratio
      _ < 1.0364 * (200 / 99) := by norm_num
      _ < Ssum 100 k 400 := hS k hk hk10
      _ ≤ Ssum d k 400 := aux_fwl_Ssum_mono hd hk1
      _ ≤ Zint d * Bfw d k := Ssum_le_Zint_mul_Bfw hd3 hk1 (by norm_num)
  · -- `11 ≤ k ≤ d`: through `Λ`
    have hshat := aux_fwl_mul_shat_antitone hd
    calc 2 * (d : ℝ) / ((d : ℝ) - 1) ≤ 200 / 99 := hratio
      _ < 1.0460 * (200 / 99) := by norm_num
      _ < Lam 100 (3 / 4) 11 := hL
      _ ≤ Lam d (3 / 4) 11 := aux_fwl_Lam_mono hd (by linarith)
      _ ≤ Zint d * Bfw d k := Lam_le_Zint_mul_Bfw hd3 (by omega) hk' (by linarith)

end Sausage.AllD
