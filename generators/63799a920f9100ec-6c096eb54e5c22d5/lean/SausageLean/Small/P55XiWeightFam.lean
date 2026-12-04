import SausageLean.Small.P55XiWeightLift
import SausageLean.Small.P55WeightSound
import SausageLean.Small.P55WeightEval
import SausageLean.Small.P55Xi

/-!
# The weight families `wXi 5 1` and `wXi 5 2`: antiderivatives, evaluators, certified cell weights

`Ξ`'s layer weights `wXi 5 1 = ⅓ψ̃` and `wXi 5 2 = ½(−ψ̃/3 − ψ̃₊ + W̃)` (`j = 3` lifts,
`dens₃ = 1/2`), in closed form from `Small/P55XiWeightLift.lean`. On each piece of `(0, 1]` both
are `α + β(1 − t²)^{−3/2} + γ t^{−3} + δ t^{−5}`, with the elementary antiderivative
`αt + βt/√(1 − t²) − γ/(2t²) − δ/(4t⁴)` (`xiPrim1`, `xiPrim2`, continuous on `[0, 1]`, `0` at `0`).
`wXi 5 1` changes sign once, at `t₁ = √(1 − c^{10/3})`; `wXi 5 2 > 0` on `(0, 1]`.

* `integral_wXi_one`, `integral_wXi_two`: `∫_a^b wXi 5 m = xiPrim_m b − xiPrim_m a` on `[0, 1]`;
* `xi1Fam`, `xi2Fam`: the `WFamDI` evaluators (sign function, weight, antiderivative);
* `xi1_hW`, `xi2_hW`: a passing `famWeightChk` gives exactly the `hW1p`/`hW1m` (`hW2p`/`hW2m`)
  hypotheses of `pointLowerXi_of_nodeRuns` on the grid `tauGrid p mus`.

**The pieces.** With `K = 16/15`, `c`, `σ = 1 − c²`, `s₋ = √σ` (`Small/P55WeightDefs.lean`) and
`h = √2/2` (`0 < s₋ < h < c < 1`), the coefficients `(α, β, γ, δ)` and the constants `C` of the
antiderivative (fixed by continuity, `C = 0` on the first piece) are:

* `wXi 5 1`: on `[0, h]` `(2/3, −K/3, 0, 0)`, `C = 0`; on `[h, 1]` `(2/3, 0, −4K/3, K/2)`,
  `C = −7K/6` (so `xiPrim1 1 = 0`);
* `wXi 5 2`: on `[0, s₋]` `(1/6 − 3K/8, 7K/24, 0, 0)`, `C = 0`; on `[s₋, h]`
  `(5/12 − 3K/8, K/6, γ₁, 0)`, `γ₁ = −σ^{5/2}/4`, `C₁ = s₋σ(2σ − 5)/8`; on `[h, c]`
  `(5/12 − 3K/8, 0, γ₁ + 2K/3, −K/4)`, `C₂ = C₁ + 7K/12`; on `[c, 1]`
  `(11/12 − 3K/8, 0, γ₁ + 2K/3 − 5c³/4, −K/4 + 3c⁵/4)`, `C₃ = C₂ − 15c/16`.

The value `C₁` uses `c⁵ = 8/15` and `√(1 − s₋²) = c`; `C₂` uses `√(1 − h²) = h`; `C₃` is an
identity in `c`.

**The evaluators.** Each piece is evaluated by one formula (`xiPhiDDI` for the weight,
`xiPhiDI` for the antiderivative), valid at every real point of its interval once its divisor
guards pass; only the terms with a nonzero coefficient are evaluated and guarded, so the first
piece needs no `t > 0` and the last no `t < 1`. The pieces are selected by `xiSel` against
enclosures of the breakpoints, taking the hull of the two adjacent formulas on an interval that
straddles one. All of it is algebraic: `c` from `cMI`, `σ = 1 − c²`, `√σ` and `h = √(1/2)` by
`sqrtNN`, `σ^{5/2} = σ²√σ`; no inverse trigonometric function occurs.
-/

open MeasureTheory Set Real Filter
open scoped Interval Topology

noncomputable section

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## The piece formulas -/

/-- The antiderivative piece `A t + B t/√(1 − t²) − (G/(2t²) + D/(4t⁴)) + C`. -/
def xiPhi (A B G D C t : ℝ) : ℝ :=
  A * t + B * (t / √(1 - t ^ 2)) - (G / (2 * t ^ 2) + D / (4 * t ^ 4)) + C

/-- The weight piece `A + B(1 − t²)^{−3/2} + (G t^{−3} + D t^{−5})`, the derivative of `xiPhi`. -/
def xiPhiD (A B G D t : ℝ) : ℝ := A + B / √(1 - t ^ 2) ^ 3 + (G / t ^ 3 + D / t ^ 5)

/-- `γ₁ = −σ^{5/2}/4`. -/
def xiG1 : ℝ := -(sigM ^ 2 * √sigM) / 4

/-- `γ₂ = γ₁ + 2K/3`. -/
def xiG2 : ℝ := xiG1 + 32 / 45

/-- `γ₃ = γ₂ − 5c³/4`. -/
def xiG3 : ℝ := xiG2 - 5 * cM ^ 3 / 4

/-- `δ₃ = −K/4 + 3c⁵/4`. -/
def xiD3 : ℝ := -4 / 15 + 3 * cM ^ 5 / 4

/-- `C₁ = s₋σ(2σ − 5)/8`. -/
def xiC1 : ℝ := √sigM * sigM * (2 * sigM - 5) / 8

/-- `C₂ = C₁ + 7K/12`. -/
def xiC2 : ℝ := xiC1 + 28 / 45

/-- `C₃ = C₂ − 15c/16`. -/
def xiC3 : ℝ := xiC2 - 15 * cM / 16

/-- The closed form of `wXi 5 1` on `(0, 1]` (`ψ̃/3`), defined on all of `ℝ`. -/
def xi1C (t : ℝ) : ℝ :=
  if t ≤ √2 / 2 then xiPhiD (2 / 3) (-16 / 45) 0 0 t else xiPhiD (2 / 3) 0 (-64 / 45) (8 / 15) t

/-- The closed form of `wXi 5 2` on `(0, 1]` (`½(−ψ̃/3 − ψ̃₊ + W̃)`), defined on all of `ℝ`. -/
def xi2C (t : ℝ) : ℝ :=
  if t ≤ √sigM then xiPhiD (-7 / 30) (14 / 45) 0 0 t
  else if t ≤ √2 / 2 then xiPhiD (1 / 60) (8 / 45) xiG1 0 t
  else if t ≤ cM then xiPhiD (1 / 60) 0 xiG2 (-4 / 15) t
  else xiPhiD (31 / 60) 0 xiG3 xiD3 t

/-- An antiderivative of `wXi 5 1` on `[0, 1]`, `0` at `0`. -/
def xiPrim1 (t : ℝ) : ℝ :=
  if t ≤ √2 / 2 then xiPhi (2 / 3) (-16 / 45) 0 0 0 t
  else xiPhi (2 / 3) 0 (-64 / 45) (8 / 15) (-56 / 45) t

/-- An antiderivative of `wXi 5 2` on `[0, 1]`, `0` at `0`. -/
def xiPrim2 (t : ℝ) : ℝ :=
  if t ≤ √sigM then xiPhi (-7 / 30) (14 / 45) 0 0 0 t
  else if t ≤ √2 / 2 then xiPhi (1 / 60) (8 / 45) xiG1 0 xiC1 t
  else if t ≤ cM then xiPhi (1 / 60) 0 xiG2 (-4 / 15) xiC2 t
  else xiPhi (31 / 60) 0 xiG3 xiD3 xiC3 t

/-! ## The constants -/

private lemma aux_xwf_c5 : cM ^ 5 = 8 / 15 := by
  unfold cM
  rw [show (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private lemma aux_xwf_c0 : 0 < cM := by unfold cM; positivity

private lemma aux_xwf_c1 : cM < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 5
  rw [one_pow, aux_xwf_c5] at this
  norm_num at this

/-- `c² > 1/2`: otherwise `c⁵ ≤ 1/4 < 8/15`. -/
private lemma aux_xwf_c_sq : 1 / 2 < cM ^ 2 := by
  have h0 := aux_xwf_c0
  by_contra h
  replace h := not_lt.1 h
  have h4 : cM ^ 4 ≤ 1 / 4 := by nlinarith
  have hc1 : cM ≤ 1 := aux_xwf_c1.le
  have : cM ^ 5 ≤ 1 / 4 := by
    calc cM ^ 5 = cM * cM ^ 4 := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hc1 h4 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [aux_xwf_c5]

private lemma aux_xwf_sig : sigM = 1 - cM ^ 2 := rfl

private lemma aux_xwf_sig0 : 0 < sigM := by
  rw [aux_xwf_sig]; nlinarith [aux_xwf_c0, aux_xwf_c1]

private lemma aux_xwf_h0 : 0 < √2 / 2 := by positivity

private lemma aux_xwf_hsq : (√2 / 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma aux_xwf_h_eq : √2 / 2 = √(1 / 2) := by
  rw [← aux_xwf_hsq, Real.sqrt_sq aux_xwf_h0.le]

private lemma aux_xwf_s0 : 0 < √sigM := Real.sqrt_pos.2 aux_xwf_sig0

private lemma aux_xwf_ssq : √sigM ^ 2 = sigM := Real.sq_sqrt aux_xwf_sig0.le

/-- `s₋ < h`, from `σ < 1/2`. -/
private lemma aux_xwf_s_lt_h : √sigM < √2 / 2 := by
  rw [aux_xwf_h_eq]
  exact Real.sqrt_lt_sqrt aux_xwf_sig0.le (by rw [aux_xwf_sig]; linarith [aux_xwf_c_sq])

/-- `h < c`, from `c² > 1/2`. -/
private lemma aux_xwf_h_lt_c : √2 / 2 < cM := by
  rw [aux_xwf_h_eq]
  calc √(1 / 2) < √(cM ^ 2) := Real.sqrt_lt_sqrt (by norm_num) aux_xwf_c_sq
    _ = cM := Real.sqrt_sq aux_xwf_c0.le

/-- `√(1 − s₋²) = c`. -/
private lemma aux_xwf_rs : √(1 - √sigM ^ 2) = cM := by
  rw [aux_xwf_ssq, aux_xwf_sig, sub_sub_cancel, Real.sqrt_sq aux_xwf_c0.le]

/-- `√(1 − h²) = h`. -/
private lemma aux_xwf_rh : √(1 - (√2 / 2) ^ 2) = √2 / 2 := by
  rw [aux_xwf_hsq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← aux_xwf_h_eq]

/-! ## The pieces of the closed forms and antiderivatives -/

private lemma aux_xwf_xi1C_lo {t : ℝ} (h : t ≤ √2 / 2) :
    xi1C t = xiPhiD (2 / 3) (-16 / 45) 0 0 t := ite_eq_left h

private lemma aux_xwf_xi1C_hi {t : ℝ} (h : √2 / 2 < t) :
    xi1C t = xiPhiD (2 / 3) 0 (-64 / 45) (8 / 15) t := ite_eq_right (not_le.2 h)

private lemma aux_xwf_P1_lo {t : ℝ} (h : t ≤ √2 / 2) :
    xiPrim1 t = xiPhi (2 / 3) (-16 / 45) 0 0 0 t := ite_eq_left h

private lemma aux_xwf_P1_hi {t : ℝ} (h : √2 / 2 < t) :
    xiPrim1 t = xiPhi (2 / 3) 0 (-64 / 45) (8 / 15) (-56 / 45) t := ite_eq_right (not_le.2 h)

private lemma aux_xwf_xi2C_0 {t : ℝ} (h : t ≤ √sigM) :
    xi2C t = xiPhiD (-7 / 30) (14 / 45) 0 0 t := ite_eq_left h

private lemma aux_xwf_xi2C_1 {t : ℝ} (h1 : √sigM < t) (h2 : t ≤ √2 / 2) :
    xi2C t = xiPhiD (1 / 60) (8 / 45) xiG1 0 t :=
  (ite_eq_right (not_le.2 h1)).trans (ite_eq_left h2)

private lemma aux_xwf_xi2C_2 {t : ℝ} (h1 : √2 / 2 < t) (h2 : t ≤ cM) :
    xi2C t = xiPhiD (1 / 60) 0 xiG2 (-4 / 15) t :=
  (ite_eq_right (not_le.2 (aux_xwf_s_lt_h.trans h1))).trans
    ((ite_eq_right (not_le.2 h1)).trans (ite_eq_left h2))

private lemma aux_xwf_xi2C_3 {t : ℝ} (h : cM < t) :
    xi2C t = xiPhiD (31 / 60) 0 xiG3 xiD3 t := by
  have h1 : √2 / 2 < t := aux_xwf_h_lt_c.trans h
  unfold xi2C
  rw [ite_eq_right (not_le.2 (aux_xwf_s_lt_h.trans h1)), ite_eq_right (not_le.2 h1),
    ite_eq_right (not_le.2 h)]

private lemma aux_xwf_P2_0 {t : ℝ} (h : t ≤ √sigM) :
    xiPrim2 t = xiPhi (-7 / 30) (14 / 45) 0 0 0 t := ite_eq_left h

private lemma aux_xwf_P2_1 {t : ℝ} (h1 : √sigM < t) (h2 : t ≤ √2 / 2) :
    xiPrim2 t = xiPhi (1 / 60) (8 / 45) xiG1 0 xiC1 t :=
  (ite_eq_right (not_le.2 h1)).trans (ite_eq_left h2)

private lemma aux_xwf_P2_2 {t : ℝ} (h1 : √2 / 2 < t) (h2 : t ≤ cM) :
    xiPrim2 t = xiPhi (1 / 60) 0 xiG2 (-4 / 15) xiC2 t :=
  (ite_eq_right (not_le.2 (aux_xwf_s_lt_h.trans h1))).trans
    ((ite_eq_right (not_le.2 h1)).trans (ite_eq_left h2))

private lemma aux_xwf_P2_3 {t : ℝ} (h : cM < t) :
    xiPrim2 t = xiPhi (31 / 60) 0 xiG3 xiD3 xiC3 t := by
  have h1 : √2 / 2 < t := aux_xwf_h_lt_c.trans h
  unfold xiPrim2
  rw [ite_eq_right (not_le.2 (aux_xwf_s_lt_h.trans h1)), ite_eq_right (not_le.2 h1),
    ite_eq_right (not_le.2 h)]

/-! ## Continuity at the breakpoints -/

/-- `xiPrim1` is continuous at `h`: `−K/3 = −4K/3 + K/2 − 7K/6`, read at `h² = 1/2`. -/
private lemma aux_xwf_P1_at_h :
    xiPhi (2 / 3) (-16 / 45) 0 0 0 (√2 / 2) =
      xiPhi (2 / 3) 0 (-64 / 45) (8 / 15) (-56 / 45) (√2 / 2) := by
  unfold xiPhi
  rw [aux_xwf_rh, div_self aux_xwf_h0.ne', show (√2 / 2) ^ 4 = ((√2 / 2) ^ 2) ^ 2 by ring,
    aux_xwf_hsq]
  ring

/-- `xiPrim2` is continuous at `s₋` (uses `√(1 − s₋²) = c` and `c⁵ = 8/15`). -/
private lemma aux_xwf_P2_at_s :
    xiPhi (-7 / 30) (14 / 45) 0 0 0 (√sigM) = xiPhi (1 / 60) (8 / 45) xiG1 0 xiC1 (√sigM) := by
  have hinv : cM⁻¹ = 15 / 8 * cM ^ 4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (15 / 8 : ℝ) * aux_xwf_c5)
  have hG : xiG1 / (2 * √sigM ^ 2) = -(√sigM * sigM) / 8 := by
    unfold xiG1
    rw [aux_xwf_ssq]
    field_simp [aux_xwf_sig0.ne']
    ring
  unfold xiPhi
  rw [aux_xwf_rs, hG, div_eq_mul_inv (√sigM) cM, hinv]
  unfold xiC1
  rw [aux_xwf_sig]
  ring

/-- `xiPrim2` is continuous at `h` (uses `√(1 − h²) = h`). -/
private lemma aux_xwf_P2_at_h :
    xiPhi (1 / 60) (8 / 45) xiG1 0 xiC1 (√2 / 2) =
      xiPhi (1 / 60) 0 xiG2 (-4 / 15) xiC2 (√2 / 2) := by
  unfold xiPhi xiG2 xiC2
  rw [aux_xwf_rh, div_self aux_xwf_h0.ne', show (√2 / 2) ^ 4 = ((√2 / 2) ^ 2) ^ 2 by ring,
    aux_xwf_hsq]
  ring

/-- `xiPrim2` is continuous at `c` (an identity in `c`). -/
private lemma aux_xwf_P2_at_c :
    xiPhi (1 / 60) 0 xiG2 (-4 / 15) xiC2 cM = xiPhi (31 / 60) 0 xiG3 xiD3 xiC3 cM := by
  have hc := aux_xwf_c0.ne'
  unfold xiPhi xiG3 xiD3 xiC3
  field_simp
  ring

/-! ## Derivatives -/

private theorem aux_xwf_hd_tr {t : ℝ} (ht : t ^ 2 < 1) :
    HasDerivAt (fun y => y / √(1 - y ^ 2)) (1 / √(1 - t ^ 2) ^ 3) t := by
  have hr : 0 < 1 - t ^ 2 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_sub 1
  have h2 := h1.sqrt hr.ne'
  have h3 := (hasDerivAt_id' t).fun_div h2 (Real.sqrt_pos.2 hr).ne'
  convert h3 using 1
  have hs : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hr.le
  have hr0 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 hr
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  field_simp
  nlinarith [hs]

private theorem aux_xwf_hd_inv {G D t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y => G / (2 * y ^ 2) + D / (4 * y ^ 4)) (-(G / t ^ 3 + D / t ^ 5)) t := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 2
  have h4 : HasDerivAt (fun y : ℝ => 4 * y ^ 4) (4 * ((4 : ℕ) * t ^ (4 - 1))) t :=
    (hasDerivAt_pow 4 t).const_mul 4
  have hG := (hasDerivAt_const t G).fun_div h2 (by positivity)
  have hD := (hasDerivAt_const t D).fun_div h4 (by positivity)
  convert hG.fun_add hD using 1
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, pow_one]
  field_simp
  ring

/-- `xiPhi` has derivative `xiPhiD` wherever its nonzero terms are smooth. -/
theorem hasDerivAt_xiPhi (A B G D C : ℝ) {t : ℝ} (hB : t ^ 2 < 1 ∨ B = 0)
    (hT : t ≠ 0 ∨ (G = 0 ∧ D = 0)) : HasDerivAt (xiPhi A B G D C) (xiPhiD A B G D t) t := by
  have h0 : HasDerivAt (fun y => A * y) A t := by
    simpa using (hasDerivAt_id t).const_mul A
  have h1 : HasDerivAt (fun y => B * (y / √(1 - y ^ 2))) (B / √(1 - t ^ 2) ^ 3) t := by
    rcases hB with hB | rfl
    · exact ((aux_xwf_hd_tr hB).const_mul B).congr_deriv (by ring)
    · simpa using hasDerivAt_const t (0 : ℝ)
  have h2 : HasDerivAt (fun y => G / (2 * y ^ 2) + D / (4 * y ^ 4))
      (-(G / t ^ 3 + D / t ^ 5)) t := by
    rcases hT with hT | ⟨rfl, rfl⟩
    · exact aux_xwf_hd_inv hT
    · simpa using hasDerivAt_const t (0 : ℝ)
  exact (((h0.fun_add h1).fun_sub h2).add_const C).congr_deriv (by unfold xiPhiD; ring)

private theorem aux_xwf_cont_phi (A B G D C : ℝ) {S : Set ℝ}
    (h : ∀ t ∈ S, (t ^ 2 < 1 ∨ B = 0) ∧ (t ≠ 0 ∨ (G = 0 ∧ D = 0))) :
    ContinuousOn (xiPhi A B G D C) S := fun t ht =>
  (hasDerivAt_xiPhi A B G D C (h t ht).1 (h t ht).2).continuousAt.continuousWithinAt

private lemma aux_xwf_sq_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : t ^ 2 < 1 := by nlinarith

/-! ## Continuity of the antiderivatives on `[0, 1]` -/

private theorem aux_xwf_cont_P1 : ContinuousOn xiPrim1 (Icc 0 1) := by
  have hh := aux_xwf_h0
  have hc := aux_xwf_h_lt_c.trans aux_xwf_c1
  rw [← Icc_union_Icc_eq_Icc hh.le hc.le]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (aux_xwf_cont_phi (2 / 3) (-16 / 45) 0 0 0 fun t ht =>
      ⟨Or.inl (aux_xwf_sq_lt ht.1 (ht.2.trans_lt hc)),
      Or.inr ⟨rfl, rfl⟩⟩).congr fun t ht => aux_xwf_P1_lo ht.2
  · refine (aux_xwf_cont_phi (2 / 3) 0 (-64 / 45) (8 / 15) (-56 / 45) fun t ht =>
      ⟨Or.inr rfl, Or.inl (hh.trans_le ht.1).ne'⟩).congr fun t ht => ?_
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [aux_xwf_P1_lo le_rfl, aux_xwf_P1_at_h]
    · exact aux_xwf_P1_hi hlt

private theorem aux_xwf_cont_P2 : ContinuousOn xiPrim2 (Icc 0 1) := by
  have hs := aux_xwf_s0
  have hsh := aux_xwf_s_lt_h
  have hhc := aux_xwf_h_lt_c
  have hc1 := aux_xwf_c1
  rw [← Icc_union_Icc_eq_Icc hs.le (hsh.trans (hhc.trans hc1)).le,
    ← Icc_union_Icc_eq_Icc hsh.le (hhc.trans hc1).le, ← Icc_union_Icc_eq_Icc hhc.le hc1.le]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_
    (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc) isClosed_Icc
    (isClosed_Icc.union isClosed_Icc)) isClosed_Icc
    (isClosed_Icc.union (isClosed_Icc.union isClosed_Icc))
  · refine (aux_xwf_cont_phi (-7 / 30) (14 / 45) 0 0 0 fun t ht => ⟨Or.inl (aux_xwf_sq_lt ht.1
      (ht.2.trans_lt (hsh.trans (hhc.trans hc1)))), Or.inr ⟨rfl, rfl⟩⟩).congr
      fun t ht => aux_xwf_P2_0 ht.2
  · refine (aux_xwf_cont_phi (1 / 60) (8 / 45) xiG1 0 xiC1 fun t ht =>
      ⟨Or.inl (aux_xwf_sq_lt (hs.le.trans ht.1)
      (ht.2.trans_lt (hhc.trans hc1))), Or.inl (hs.trans_le ht.1).ne'⟩).congr fun t ht => ?_
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [aux_xwf_P2_0 le_rfl, aux_xwf_P2_at_s]
    · exact aux_xwf_P2_1 hlt ht.2
  · refine (aux_xwf_cont_phi (1 / 60) 0 xiG2 (-4 / 15) xiC2 fun t ht => ⟨Or.inr rfl,
      Or.inl ((hs.trans hsh).trans_le ht.1).ne'⟩).congr fun t ht => ?_
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [aux_xwf_P2_1 hsh le_rfl, aux_xwf_P2_at_h]
    · exact aux_xwf_P2_2 hlt ht.2
  · refine (aux_xwf_cont_phi (31 / 60) 0 xiG3 xiD3 xiC3 fun t ht => ⟨Or.inr rfl,
      Or.inl (aux_xwf_c0.trans_le ht.1).ne'⟩).congr fun t ht => ?_
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [aux_xwf_P2_2 hhc le_rfl, aux_xwf_P2_at_c]
    · exact aux_xwf_P2_3 hlt

/-! ## The weights in closed form on `(0, 1]` -/

/-- `ψ̃`'s upper piece, collected: `K(8t² − 3)/(2t⁵) = 4K t^{−3} − (3K/2) t^{−5}`. -/
private lemma aux_xwf_psi3_hi {t : ℝ} (ht : t ≠ 0) :
    16 / 15 * (8 * t ^ 2 - 3) / (2 * t ^ 5) = 64 / 15 / t ^ 3 - 8 / 5 / t ^ 5 := by
  field_simp
  ring

private lemma aux_xwf_wXi_one_eq (t : ℝ) :
    wXi 5 1 t = 1 / 2 * (2 / 3 * liftProf 3 5 (profM 5) t) := by
  simp only [wXi, sliceDens_three]

private lemma aux_xwf_wXi_two_eq (t : ℝ) :
    wXi 5 2 t = 1 / 2 * (-liftProf 3 5 (profM 5) t / 3 - liftProf 3 5 (profP 5) t +
      liftProf 3 5 (profXiWin 5) t) := by
  simp only [wXi, sliceDens_three]

private theorem aux_xwf_wXi_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : wXi 5 1 t = xi1C t := by
  rw [aux_xwf_wXi_one_eq, liftProf_profM_three h0 h1]
  unfold psi3C
  rcases le_or_gt t (√2 / 2) with ht | ht
  · rw [ite_eq_left ht, aux_xwf_xi1C_lo ht]
    unfold xiPhiD
    ring
  · rw [ite_eq_right (not_le.2 ht), aux_xwf_xi1C_hi ht,
      sub_div' (by positivity : (2 : ℝ) * t ^ 5 ≠ 0)]
    unfold xiPhiD
    field_simp
    ring

private theorem aux_xwf_wXi_two {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : wXi 5 2 t = xi2C t := by
  have hsh := aux_xwf_s_lt_h
  have hhc := aux_xwf_h_lt_c
  rw [aux_xwf_wXi_two_eq, liftProf_profM_three h0 h1, liftProf_profP_three h0 h1,
    liftProf_profXiWin_three h0 h1]
  unfold psi3C psip3C win3C
  rcases le_or_gt t (√sigM) with t1 | t1
  · rw [ite_eq_left (t1.trans hsh.le), ite_eq_left t1, ite_eq_left t1, aux_xwf_xi2C_0 t1]
    unfold xiPhiD
    ring
  rcases le_or_gt t (√2 / 2) with t2 | t2
  · rw [ite_eq_left t2, ite_eq_right (not_le.2 t1), ite_eq_left (t2.trans hhc.le),
      ite_eq_right (not_le.2 t1),
      ite_eq_left (t2.trans hhc.le), aux_xwf_xi2C_1 t1 t2]
    unfold xiPhiD xiG1
    ring
  rw [ite_eq_right (not_le.2 t2), aux_xwf_psi3_hi h0.ne']
  rcases le_or_gt t cM with t3 | t3
  · rw [ite_eq_right (not_le.2 t1), ite_eq_left t3, ite_eq_right (not_le.2 t1), ite_eq_left t3,
      aux_xwf_xi2C_2 t2 t3]
    unfold xiPhiD xiG2 xiG1
    ring
  · rw [ite_eq_right (not_le.2 t1), ite_eq_right (not_le.2 t3), ite_eq_right (not_le.2 t1),
      ite_eq_right (not_le.2 t3),
      aux_xwf_xi2C_3 t3]
    unfold xiPhiD xiG3 xiG2 xiG1 xiD3
    ring

/-! ## Integrability -/

private theorem aux_xwf_ii_lift {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, 0 ≤ x → x ≤ π → |φ x| ≤ C) (hφ0 : ∀ x, π / 2 ≤ x → φ x = 0) :
    IntervalIntegrable (liftProf 3 5 φ) volume 0 1 := by
  obtain ⟨hm, hb, -⟩ := liftProf_slice_hyps 3 5 hφ hC hφ0
  refine (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs]
  exact (hb t).trans (le_abs_self _)

private theorem aux_xwf_ii_LM : IntervalIntegrable (liftProf 3 5 (profM 5)) volume 0 1 :=
  aux_xwf_ii_lift (measurable_profM 5) (fun _ h0 hπ => abs_profM_le h0 hπ)
    (fun _ hx => profM_of_le 5 hx)

private theorem aux_xwf_ii_LP : IntervalIntegrable (liftProf 3 5 (profP 5)) volume 0 1 :=
  aux_xwf_ii_lift (measurable_profP 5) (fun _ h0 hπ => abs_profP_le h0 hπ)
    (fun _ hx => profP_of_le 5 hx)

private theorem aux_xwf_ii_LW : IntervalIntegrable (liftProf 3 5 (profXiWin 5)) volume 0 1 :=
  aux_xwf_ii_lift (measurable_profXiWin 5) (fun _ h0 hπ => abs_profXiWin_le h0 hπ)
    (fun _ hx => profXiWin_of_le 5 hx)

private theorem aux_xwf_ii_one : IntervalIntegrable (wXi 5 1) volume 0 1 := by
  rw [show wXi 5 1 = fun t => 1 / 2 * (2 / 3 * liftProf 3 5 (profM 5) t) from
    funext aux_xwf_wXi_one_eq]
  exact (aux_xwf_ii_LM.const_mul _).const_mul _

private theorem aux_xwf_ii_two : IntervalIntegrable (wXi 5 2) volume 0 1 := by
  rw [show wXi 5 2 = fun t => 1 / 2 * (-liftProf 3 5 (profM 5) t / 3 -
      liftProf 3 5 (profP 5) t + liftProf 3 5 (profXiWin 5) t) from funext aux_xwf_wXi_two_eq]
  exact (((aux_xwf_ii_LM.neg.div_const _).sub aux_xwf_ii_LP).add aux_xwf_ii_LW).const_mul _

private theorem aux_xwf_ii_sub {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume a b :=
  hf.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb)

/-! ## The integrals -/

private lemma aux_xwf_notmem {x a b c : ℝ} (h : x ∉ ({a, b, c} : Set ℝ)) :
    x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using h

theorem integral_wXi_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, wXi 5 1 t = xiPrim1 b - xiPrim1 a := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le xiPrim1 (wXi 5 1) hab
    (s := {√2 / 2}) (Set.countable_singleton _)
    (aux_xwf_cont_P1.mono (Icc_subset_Icc ha hb)) ?_ (aux_xwf_ii_sub aux_xwf_ii_one ha hab hb)
  intro x hx
  obtain ⟨⟨hax, hxb⟩, hxs⟩ := hx
  have n1 : x ≠ √2 / 2 := hxs
  have x0 : 0 < x := ha.trans_lt hax
  have x1 : x < 1 := hxb.trans_le hb
  rw [aux_xwf_wXi_one x0 x1.le]
  rcases lt_or_gt_of_ne n1 with h1 | h1
  · rw [aux_xwf_xi1C_lo h1.le]
    refine (hasDerivAt_xiPhi (2 / 3) (-16 / 45) 0 0 0 (Or.inl (aux_xwf_sq_lt x0.le x1))
      (Or.inr ⟨rfl, rfl⟩)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with y hy
    exact aux_xwf_P1_lo (le_of_lt hy)
  · rw [aux_xwf_xi1C_hi h1]
    refine (hasDerivAt_xiPhi (2 / 3) 0 (-64 / 45) (8 / 15) (-56 / 45) (Or.inr rfl)
      (Or.inl x0.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy
    exact aux_xwf_P1_hi hy

theorem integral_wXi_two {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in a..b, wXi 5 2 t = xiPrim2 b - xiPrim2 a := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le xiPrim2 (wXi 5 2) hab
    (s := {√sigM, √2 / 2, cM}) (((Set.countable_singleton _).insert _).insert _)
    (aux_xwf_cont_P2.mono (Icc_subset_Icc ha hb)) ?_ (aux_xwf_ii_sub aux_xwf_ii_two ha hab hb)
  intro x hx
  obtain ⟨⟨hax, hxb⟩, hxs⟩ := hx
  obtain ⟨n1, n2, n3⟩ := aux_xwf_notmem hxs
  have x0 : 0 < x := ha.trans_lt hax
  have x1 : x < 1 := hxb.trans_le hb
  have hx2 := aux_xwf_sq_lt x0.le x1
  rw [aux_xwf_wXi_two x0 x1.le]
  rcases lt_or_gt_of_ne n1 with h1 | h1
  · rw [aux_xwf_xi2C_0 h1.le]
    refine (hasDerivAt_xiPhi (-7 / 30) (14 / 45) 0 0 0 (Or.inl hx2)
      (Or.inr ⟨rfl, rfl⟩)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with y hy
    exact aux_xwf_P2_0 (le_of_lt hy)
  rcases lt_or_gt_of_ne n2 with h2 | h2
  · rw [aux_xwf_xi2C_1 h1 h2.le]
    refine (hasDerivAt_xiPhi (1 / 60) (8 / 45) xiG1 0 xiC1 (Or.inl hx2)
      (Or.inl x0.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    exact aux_xwf_P2_1 hy.1 hy.2.le
  rcases lt_or_gt_of_ne n3 with h3 | h3
  · rw [aux_xwf_xi2C_2 h2 h3.le]
    refine (hasDerivAt_xiPhi (1 / 60) 0 xiG2 (-4 / 15) xiC2 (Or.inr rfl)
      (Or.inl x0.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h2 h3] with y hy
    exact aux_xwf_P2_2 hy.1 hy.2.le
  · rw [aux_xwf_xi2C_3 h3]
    refine (hasDerivAt_xiPhi (31 / 60) 0 xiG3 xiD3 xiC3 (Or.inr rfl)
      (Or.inl x0.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h3] with y hy
    exact aux_xwf_P2_3 hy

/-! ## Interval evaluators -/

/-- Branch selection at a breakpoint enclosed by `B`: `ea` below, `eb` above, and the hull of
`ea` on `[T.lo, B.hi]` and `eb` on `[B.lo, T.hi]` on an interval that meets `B`. -/
def xiSel (B : DI) (ea eb : DI → DI × Bool) (T : DI) : DI × Bool :=
  if ile T.hi B.lo then ea T
  else if ile (B.hi + 1) T.lo then eb T
  else
    let a := ea ⟨T.lo, B.hi⟩
    let b := eb ⟨B.lo, T.hi⟩
    (hull a.1 b.1, a.2 && b.2)

/-- `xiPhiD` on `T`: the `B`-term is evaluated (and `√(1 − t²) > 0` guarded) only when `onB`,
the `G`, `D` terms (and `t > 0`) only when `onT`. -/
def xiPhiDDI (p : Nat) (onB onT : Bool) (A B G D T : DI) : DI × Bool :=
  let R3 := DI.pow p (rootR p T) 3
  let T3 := DI.pow p T 3
  let T5 := DI.pow p T 5
  (add (add A (bif onB then divPos p B R3 else ⟨0, 0⟩))
      (bif onT then add (divPos p G T3) (divPos p D T5) else ⟨0, 0⟩),
    (!onB || ile 1 R3.lo) && (!onT || (ile 1 T3.lo && ile 1 T5.lo)))

/-- `xiPhi` on `T`, with the same conventions as `xiPhiDDI`. -/
def xiPhiDI (p : Nat) (onB onT : Bool) (A B G D C T : DI) : DI × Bool :=
  let R := rootR p T
  let T2 := mul p (ofInt p 2) (sqI p T)
  let T4 := mul p (ofInt p 4) (DI.pow p T 4)
  (add (sub (add (mul p A T) (bif onB then mul p B (divPos p T R) else ⟨0, 0⟩))
      (bif onT then add (divPos p G T2) (divPos p D T4) else ⟨0, 0⟩)) C,
    (!onB || ile 1 R.lo) && (!onT || (ile 1 T2.lo && ile 1 T4.lo)))

/-- `γ₁` from an enclosure `C` of `c`. -/
def xiG1I (p : Nat) (C : DI) : DI :=
  neg (divNat (mul p (DI.pow p (sigDI p C) 2) (sqrtNN p (sigDI p C))) 4)

/-- `γ₂`. -/
def xiG2I (p : Nat) (C : DI) : DI := add (xiG1I p C) (ofRat p 32 45)

/-- `γ₃`. -/
def xiG3I (p : Nat) (C : DI) : DI := sub (xiG2I p C) (divNat (mul p (ofInt p 5) (DI.pow p C 3)) 4)

/-- `δ₃`. -/
def xiD3I (p : Nat) (C : DI) : DI :=
  add (ofRat p (-4) 15) (divNat (mul p (ofInt p 3) (DI.pow p C 5)) 4)

/-- `C₁`. -/
def xiC1I (p : Nat) (C : DI) : DI :=
  divNat (mul p (mul p (sqrtNN p (sigDI p C)) (sigDI p C))
    (sub (mul p (ofInt p 2) (sigDI p C)) (ofInt p 5))) 8

/-- `C₂`. -/
def xiC2I (p : Nat) (C : DI) : DI := add (xiC1I p C) (ofRat p 28 45)

/-- `C₃`. -/
def xiC3I (p : Nat) (C : DI) : DI := sub (xiC2I p C) (divNat (mul p (ofInt p 15) C) 16)

/-- `wXi 5 1 = xi1C` on `T`. -/
def xi1ValDI (p : Nat) (T : DI) : DI × Bool :=
  xiSel (halfRt2 p) (xiPhiDDI p true false (ofRat p 2 3) (ofRat p (-16) 45) ⟨0, 0⟩ ⟨0, 0⟩)
    (xiPhiDDI p false true (ofRat p 2 3) ⟨0, 0⟩ (ofRat p (-64) 45) (ofRat p 8 15)) T

/-- `xiPrim1` on `U`. -/
def xi1PrimDI (p : Nat) (U : DI) : DI × Bool :=
  xiSel (halfRt2 p)
    (xiPhiDI p true false (ofRat p 2 3) (ofRat p (-16) 45) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩)
    (xiPhiDI p false true (ofRat p 2 3) ⟨0, 0⟩ (ofRat p (-64) 45) (ofRat p 8 15)
      (ofRat p (-56) 45)) U

/-- The branch selection of `xi2ValDI`, from enclosures `C ∋ c`, `S ∋ s₋`, `H ∋ h`. -/
def xi2ValSel (p : Nat) (C S H T : DI) : DI × Bool :=
  xiSel S (xiPhiDDI p true false (ofRat p (-7) 30) (ofRat p 14 45) ⟨0, 0⟩ ⟨0, 0⟩)
    (xiSel H (xiPhiDDI p true true (ofRat p 1 60) (ofRat p 8 45) (xiG1I p C) ⟨0, 0⟩)
      (xiSel C (xiPhiDDI p false true (ofRat p 1 60) ⟨0, 0⟩ (xiG2I p C) (ofRat p (-4) 15))
        (xiPhiDDI p false true (ofRat p 31 60) ⟨0, 0⟩ (xiG3I p C) (xiD3I p C)))) T

/-- `wXi 5 2 = xi2C` on `T`. -/
def xi2ValDI (p : Nat) (T : DI) : DI × Bool :=
  let c := cMI p
  let r := xi2ValSel p c.1 (sqrtNN p (sigDI p c.1)) (halfRt2 p) T
  (r.1, c.2 && r.2)

/-- The branch selection of `xi2PrimDI`. -/
def xi2PrimSel (p : Nat) (C S H U : DI) : DI × Bool :=
  xiSel S (xiPhiDI p true false (ofRat p (-7) 30) (ofRat p 14 45) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩)
    (xiSel H (xiPhiDI p true true (ofRat p 1 60) (ofRat p 8 45) (xiG1I p C) ⟨0, 0⟩ (xiC1I p C))
      (xiSel C (xiPhiDI p false true (ofRat p 1 60) ⟨0, 0⟩ (xiG2I p C) (ofRat p (-4) 15)
          (xiC2I p C))
        (xiPhiDI p false true (ofRat p 31 60) ⟨0, 0⟩ (xiG3I p C) (xiD3I p C) (xiC3I p C)))) U

/-- `xiPrim2` on `U`. -/
def xi2PrimDI (p : Nat) (U : DI) : DI × Bool :=
  let c := cMI p
  let r := xi2PrimSel p c.1 (sqrtNN p (sigDI p c.1)) (halfRt2 p) U
  (r.1, c.2 && r.2)

/-- The evaluators of `wXi 5 1` at scale `2^p`. -/
def xi1Fam (p : Nat) : WFamDI where
  sg := xi1ValDI p
  val := xi1ValDI p
  prim := xi1PrimDI p

/-- The evaluators of `wXi 5 2` at scale `2^p`. -/
def xi2Fam (p : Nat) : WFamDI where
  sg := xi2ValDI p
  val := xi2ValDI p
  prim := xi2PrimDI p

/-! ## Soundness of the evaluators -/

section Sound

variable {p : ℕ}

private theorem aux_xwf_eq {I : DI} {x y : ℝ} (h : Mem p I x) (e : x = y) : Mem p I y :=
  e ▸ h

private theorem aux_xwf_pos {I : DI} (h : ile 1 I.lo = true) : 0 < I.lo := by
  have := (ile_iff _ _).1 h; omega

private theorem aux_xwf_zero (p : ℕ) : Mem p ⟨0, 0⟩ 0 := ⟨by simp, by simp⟩

private theorem aux_xwf_rat (p : ℕ) (n : Int) (d : ℕ) {q : ℝ} (hd : 0 < d)
    (h : (n : ℝ) / d = q) : Mem p (ofRat p n d) q :=
  h ▸ mem_ofRat p n hd

/-- `xiSel` encloses `F t` at every `t ∈ T` with `P t`, from the two branches' soundness. -/
theorem mem_xiSel {B : DI} {b : ℝ} (hB : Mem p B b) {F : ℝ → ℝ} {P : ℝ → Prop}
    {ea eb : DI → DI × Bool}
    (ha : ∀ (T : DI) (t : ℝ), Mem p T t → P t → t ≤ b → (ea T).2 = true →
      Mem p (ea T).1 (F t))
    (hb : ∀ (T : DI) (t : ℝ), Mem p T t → P t → b < t → (eb T).2 = true →
      Mem p (eb T).1 (F t))
    {T : DI} {t : ℝ} (hT : Mem p T t) (hP : P t) (h : (xiSel B ea eb T).2 = true) :
    Mem p (xiSel B ea eb T).1 (F t) := by
  unfold xiSel at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ha T t hT hP (hT.le_of_hi_le hB ((ile_iff _ _).1 h1)) h
  · exact hb T t hT hP (hB.lt_of_hi_lt hT (by have := (ile_iff _ _).1 h2; omega)) h
  · dsimp only at h ⊢
    rw [Bool.and_eq_true] at h
    rcases le_or_gt t b with ht | ht
    · exact mem_hull_left (ha _ t ⟨hT.1, ht.trans hB.2⟩ hP ht h.1)
    · exact mem_hull_right (hb _ t ⟨hB.1.trans ht.le, hT.2⟩ hP ht h.2)

/-- `xiPhiDDI` encloses `xiPhiD` at every real `t ∈ T`. -/
theorem mem_xiPhiDDI {onB onT : Bool} {A B G D T : DI} {a b g d t : ℝ} (hA : Mem p A a)
    (hB : Mem p B b) (hG : Mem p G g) (hD : Mem p D d) (hb : onB = false → b = 0)
    (hgd : onT = false → g = 0 ∧ d = 0) (hT : Mem p T t)
    (h : (xiPhiDDI p onB onT A B G D T).2 = true) :
    Mem p (xiPhiDDI p onB onT A B G D T).1 (xiPhiD a b g d t) := by
  simp only [xiPhiDDI, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have vB : Mem p (bif onB then divPos p B (DI.pow p (rootR p T) 3) else ⟨0, 0⟩)
      (b / √(1 - t ^ 2) ^ 3) := by
    cases onB
    · rw [hb rfl, zero_div]
      exact aux_xwf_zero p
    · simp only [Bool.not_true, Bool.false_or] at h1
      exact mem_divPos (aux_xwf_pos h1) hB (mem_pow (mem_rootR hT) 3)
  have vT : Mem p (bif onT then add (divPos p G (DI.pow p T 3)) (divPos p D (DI.pow p T 5))
      else ⟨0, 0⟩) (g / t ^ 3 + d / t ^ 5) := by
    cases onT
    · obtain ⟨rfl, rfl⟩ := hgd rfl
      rw [zero_div, zero_div, add_zero]
      exact aux_xwf_zero p
    · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
      exact mem_add (mem_divPos (aux_xwf_pos h2.1) hG (mem_pow hT 3))
        (mem_divPos (aux_xwf_pos h2.2) hD (mem_pow hT 5))
  exact mem_add (mem_add hA vB) vT

/-- `xiPhiDI` encloses `xiPhi` at every real `t ∈ T`. -/
theorem mem_xiPhiDI {onB onT : Bool} {A B G D C T : DI} {a b g d c t : ℝ} (hA : Mem p A a)
    (hB : Mem p B b) (hG : Mem p G g) (hD : Mem p D d) (hC : Mem p C c)
    (hb : onB = false → b = 0) (hgd : onT = false → g = 0 ∧ d = 0) (hT : Mem p T t)
    (h : (xiPhiDI p onB onT A B G D C T).2 = true) :
    Mem p (xiPhiDI p onB onT A B G D C T).1 (xiPhi a b g d c t) := by
  simp only [xiPhiDI, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have vB : Mem p (bif onB then mul p B (divPos p T (rootR p T)) else ⟨0, 0⟩)
      (b * (t / √(1 - t ^ 2))) := by
    cases onB
    · rw [hb rfl, zero_mul]
      exact aux_xwf_zero p
    · simp only [Bool.not_true, Bool.false_or] at h1
      exact mem_mul hB (mem_divPos (aux_xwf_pos h1) hT (mem_rootR hT))
  have vT : Mem p (bif onT then add (divPos p G (mul p (ofInt p 2) (sqI p T)))
      (divPos p D (mul p (ofInt p 4) (DI.pow p T 4))) else ⟨0, 0⟩)
      (g / (2 * t ^ 2) + d / (4 * t ^ 4)) := by
    cases onT
    · obtain ⟨rfl, rfl⟩ := hgd rfl
      rw [zero_div, zero_div, add_zero]
      exact aux_xwf_zero p
    · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
      have hT2 : Mem p (mul p (ofInt p 2) (sqI p T)) (2 * t ^ 2) :=
        aux_xwf_eq (mem_mul (mem_ofInt p 2) (mem_sqI hT)) (by push_cast; ring)
      have hT4 : Mem p (mul p (ofInt p 4) (DI.pow p T 4)) (4 * t ^ 4) :=
        aux_xwf_eq (mem_mul (mem_ofInt p 4) (mem_pow hT 4)) (by push_cast; ring)
      exact mem_add (mem_divPos (aux_xwf_pos h2.1) hG hT2) (mem_divPos (aux_xwf_pos h2.2) hD hT4)
  exact mem_add (mem_sub (mem_add (mem_mul hA hT) vB) vT) hC

theorem mem_xiG1I {C : DI} (hC : Mem p C cM) : Mem p (xiG1I p C) xiG1 :=
  aux_xwf_eq (mem_neg (mem_divNat (n := 4) (by norm_num)
    (mem_mul (mem_pow (mem_sigDI hC) 2) (mem_sqrtNN (mem_sigDI hC)))))
    (by unfold xiG1; push_cast; ring)

theorem mem_xiG2I {C : DI} (hC : Mem p C cM) : Mem p (xiG2I p C) xiG2 :=
  mem_add (mem_xiG1I hC) (aux_xwf_rat p 32 45 (by norm_num) (by norm_num))

theorem mem_xiG3I {C : DI} (hC : Mem p C cM) : Mem p (xiG3I p C) xiG3 :=
  aux_xwf_eq (mem_sub (mem_xiG2I hC) (mem_divNat (n := 4) (by norm_num)
    (mem_mul (mem_ofInt p 5) (mem_pow hC 3)))) (by unfold xiG3; push_cast; ring)

theorem mem_xiD3I {C : DI} (hC : Mem p C cM) : Mem p (xiD3I p C) xiD3 :=
  aux_xwf_eq (mem_add (aux_xwf_rat p (-4) 15 (by norm_num) rfl) (mem_divNat (n := 4)
    (by norm_num) (mem_mul (mem_ofInt p 3) (mem_pow hC 5)))) (by unfold xiD3; push_cast; ring)

theorem mem_xiC1I {C : DI} (hC : Mem p C cM) : Mem p (xiC1I p C) xiC1 :=
  aux_xwf_eq (mem_divNat (n := 8) (by norm_num) (mem_mul (mem_mul (mem_sqrtNN (mem_sigDI hC))
    (mem_sigDI hC)) (mem_sub (mem_mul (mem_ofInt p 2) (mem_sigDI hC)) (mem_ofInt p 5))))
    (by unfold xiC1; push_cast; ring)

theorem mem_xiC2I {C : DI} (hC : Mem p C cM) : Mem p (xiC2I p C) xiC2 :=
  mem_add (mem_xiC1I hC) (aux_xwf_rat p 28 45 (by norm_num) (by norm_num))

theorem mem_xiC3I {C : DI} (hC : Mem p C cM) : Mem p (xiC3I p C) xiC3 :=
  aux_xwf_eq (mem_sub (mem_xiC2I hC) (mem_divNat (n := 16) (by norm_num)
    (mem_mul (mem_ofInt p 15) hC))) (by unfold xiC3; push_cast; ring)


theorem mem_xi1ValDI {T : DI} {t : ℝ} (hT : Mem p T t) (h : (xi1ValDI p T).2 = true) :
    Mem p (xi1ValDI p T).1 (xi1C t) := by
  have z := aux_xwf_zero p
  have h23 := aux_xwf_rat p 2 3 (by norm_num) (q := 2 / 3) (by norm_num)
  unfold xi1ValDI at h ⊢
  refine mem_xiSel (P := fun _ => True) (mem_halfRt2 p) ?_ ?_ hT trivial h
  · intro T t hT _ ht hg
    rw [aux_xwf_xi1C_lo ht]
    exact mem_xiPhiDDI h23 (aux_xwf_rat p (-16) 45 (by norm_num) (by norm_num)) z z
      (fun e => by cases e) (fun _ => ⟨rfl, rfl⟩) hT hg
  · intro T t hT _ ht hg
    rw [aux_xwf_xi1C_hi ht]
    exact mem_xiPhiDDI h23 z (aux_xwf_rat p (-64) 45 (by norm_num) (by norm_num))
      (aux_xwf_rat p 8 15 (by norm_num) (by norm_num)) (fun _ => rfl) (fun e => by cases e) hT hg

theorem mem_xi1PrimDI {U : DI} {x : ℝ} (hU : Mem p U x) (h : (xi1PrimDI p U).2 = true) :
    Mem p (xi1PrimDI p U).1 (xiPrim1 x) := by
  have z := aux_xwf_zero p
  have h23 := aux_xwf_rat p 2 3 (by norm_num) (q := 2 / 3) (by norm_num)
  unfold xi1PrimDI at h ⊢
  refine mem_xiSel (P := fun _ => True) (mem_halfRt2 p) ?_ ?_ hU trivial h
  · intro T t hT _ ht hg
    rw [aux_xwf_P1_lo ht]
    exact mem_xiPhiDI h23 (aux_xwf_rat p (-16) 45 (by norm_num) (by norm_num)) z z z
      (fun e => by cases e) (fun _ => ⟨rfl, rfl⟩) hT hg
  · intro T t hT _ ht hg
    rw [aux_xwf_P1_hi ht]
    exact mem_xiPhiDI h23 z (aux_xwf_rat p (-64) 45 (by norm_num) (by norm_num))
      (aux_xwf_rat p 8 15 (by norm_num) (by norm_num))
      (aux_xwf_rat p (-56) 45 (by norm_num) (by norm_num)) (fun _ => rfl) (fun e => by cases e)
      hT hg

theorem mem_xi2ValSel {C S H T : DI} {t : ℝ} (hC : Mem p C cM) (hS : Mem p S (√sigM))
    (hH : Mem p H (√2 / 2)) (hT : Mem p T t) (h : (xi2ValSel p C S H T).2 = true) :
    Mem p (xi2ValSel p C S H T).1 (xi2C t) := by
  have z := aux_xwf_zero p
  have h160 := aux_xwf_rat p 1 60 (by norm_num) (q := 1 / 60) (by norm_num)
  unfold xi2ValSel at h ⊢
  refine mem_xiSel (P := fun _ => True) hS ?_ ?_ hT trivial h
  · intro T t hT _ ht hg
    rw [aux_xwf_xi2C_0 ht]
    exact mem_xiPhiDDI (aux_xwf_rat p (-7) 30 (by norm_num) (by norm_num))
      (aux_xwf_rat p 14 45 (by norm_num) (by norm_num)) z z (fun e => by cases e)
      (fun _ => ⟨rfl, rfl⟩) hT hg
  intro T t hT _ hs hg
  refine mem_xiSel (P := fun t => √sigM < t) hH ?_ ?_ hT hs hg
  · intro T t hT hs ht hg
    rw [aux_xwf_xi2C_1 hs ht]
    exact mem_xiPhiDDI h160 (aux_xwf_rat p 8 45 (by norm_num) (by norm_num)) (mem_xiG1I hC) z
      (fun e => by cases e) (fun e => by cases e) hT hg
  intro T t hT _ hh hg
  refine mem_xiSel (P := fun t => √2 / 2 < t) hC ?_ ?_ hT hh hg
  · intro T t hT hh ht hg
    rw [aux_xwf_xi2C_2 hh ht]
    exact mem_xiPhiDDI h160 z (mem_xiG2I hC) (aux_xwf_rat p (-4) 15 (by norm_num) (by norm_num))
      (fun _ => rfl) (fun e => by cases e) hT hg
  · intro T t hT _ ht hg
    rw [aux_xwf_xi2C_3 ht]
    exact mem_xiPhiDDI (aux_xwf_rat p 31 60 (by norm_num) (by norm_num)) z (mem_xiG3I hC)
      (mem_xiD3I hC) (fun _ => rfl) (fun e => by cases e) hT hg

theorem mem_xi2ValDI {T : DI} {t : ℝ} (hT : Mem p T t) (h : (xi2ValDI p T).2 = true) :
    Mem p (xi2ValDI p T).1 (xi2C t) := by
  simp only [xi2ValDI, Bool.and_eq_true] at h ⊢
  have hC := mem_cMI h.1
  exact mem_xi2ValSel hC (mem_sqrtNN (mem_sigDI hC)) (mem_halfRt2 p) hT h.2

theorem mem_xi2PrimSel {C S H U : DI} {x : ℝ} (hC : Mem p C cM) (hS : Mem p S (√sigM))
    (hH : Mem p H (√2 / 2)) (hU : Mem p U x) (h : (xi2PrimSel p C S H U).2 = true) :
    Mem p (xi2PrimSel p C S H U).1 (xiPrim2 x) := by
  have z := aux_xwf_zero p
  have h160 := aux_xwf_rat p 1 60 (by norm_num) (q := 1 / 60) (by norm_num)
  unfold xi2PrimSel at h ⊢
  refine mem_xiSel (P := fun _ => True) hS ?_ ?_ hU trivial h
  · intro T t hT _ ht hg
    rw [aux_xwf_P2_0 ht]
    exact mem_xiPhiDI (aux_xwf_rat p (-7) 30 (by norm_num) (by norm_num))
      (aux_xwf_rat p 14 45 (by norm_num) (by norm_num)) z z z (fun e => by cases e)
      (fun _ => ⟨rfl, rfl⟩) hT hg
  intro T t hT _ hs hg
  refine mem_xiSel (P := fun t => √sigM < t) hH ?_ ?_ hT hs hg
  · intro T t hT hs ht hg
    rw [aux_xwf_P2_1 hs ht]
    exact mem_xiPhiDI h160 (aux_xwf_rat p 8 45 (by norm_num) (by norm_num)) (mem_xiG1I hC) z
      (mem_xiC1I hC) (fun e => by cases e) (fun e => by cases e) hT hg
  intro T t hT _ hh hg
  refine mem_xiSel (P := fun t => √2 / 2 < t) hC ?_ ?_ hT hh hg
  · intro T t hT hh ht hg
    rw [aux_xwf_P2_2 hh ht]
    exact mem_xiPhiDI h160 z (mem_xiG2I hC) (aux_xwf_rat p (-4) 15 (by norm_num) (by norm_num))
      (mem_xiC2I hC) (fun _ => rfl) (fun e => by cases e) hT hg
  · intro T t hT _ ht hg
    rw [aux_xwf_P2_3 ht]
    exact mem_xiPhiDI (aux_xwf_rat p 31 60 (by norm_num) (by norm_num)) z (mem_xiG3I hC)
      (mem_xiD3I hC) (mem_xiC3I hC) (fun _ => rfl) (fun e => by cases e) hT hg

theorem mem_xi2PrimDI {U : DI} {x : ℝ} (hU : Mem p U x) (h : (xi2PrimDI p U).2 = true) :
    Mem p (xi2PrimDI p U).1 (xiPrim2 x) := by
  simp only [xi2PrimDI, Bool.and_eq_true] at h ⊢
  have hC := mem_cMI h.1
  exact mem_xi2PrimSel hC (mem_sqrtNN (mem_sigDI hC)) (mem_halfRt2 p) hU h.2

end Sound

/-! ## The closed forms: integrals and integrability -/

private theorem aux_xwf_int_xi1C {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, xi1C t = xiPrim1 v - xiPrim1 u := by
  rw [← integral_wXi_one hu huv hv]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le huv] at ht
  exact (aux_xwf_wXi_one (hu.trans_lt ht.1) (ht.2.trans hv)).symm

private theorem aux_xwf_int_xi2C {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, xi2C t = xiPrim2 v - xiPrim2 u := by
  rw [← integral_wXi_two hu huv hv]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le huv] at ht
  exact (aux_xwf_wXi_two (hu.trans_lt ht.1) (ht.2.trans hv)).symm

private theorem aux_xwf_ii_xi1C : IntervalIntegrable xi1C volume 0 1 :=
  IntervalIntegrable.congr (fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact aux_xwf_wXi_one ht.1 ht.2) aux_xwf_ii_one

private theorem aux_xwf_ii_xi2C : IntervalIntegrable xi2C volume 0 1 :=
  IntervalIntegrable.congr (fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact aux_xwf_wXi_two ht.1 ht.2) aux_xwf_ii_two

/-- Two functions equal on `(0, 1]` have the same `∫ max(·, 0)` and `∫ min(·, 0)` between any two
points of `[0, 1]` (the cell's lower end is null). -/
private theorem aux_xwf_int_congr {f g : ℝ → ℝ} (hfg : ∀ t, 0 < t → t ≤ 1 → f t = g t) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (∫ t in x..y, max (f t) 0) = (∫ t in x..y, max (g t) 0) ∧
      (∫ t in x..y, min (f t) 0) = (∫ t in x..y, min (g t) 0) := by
  have key : ∀ t ∈ Ι x y, f t = g t := by
    intro t ht
    rcases mem_uIoc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hfg t (hx.1.trans_lt h1) (h2.trans hy.2)
    · exact hfg t (hy.1.trans_lt h1) (h2.trans hx.2)
  exact ⟨intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
      rw [key t ht]),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
      rw [key t ht])⟩

/-! ## The grid lies in `[0, 1]` -/

private theorem aux_xwf_gridGo_cons (p : ℕ) (F : WFamDI) (μ : Int) (rest : List Int)
    (c : List WPiece × List Int) (cs : List (List WPiece × List Int)) (wp wm : Int × Int)
    (wps wms : List (Int × Int)) :
    famGridGo p F (μ :: rest) (c :: cs) (wp :: wps) (wm :: wms) =
      ((tauDI p μ).2 && (nextNode p rest).2 &&
        famCellChk p F (tauDI p μ).1 (nextNode p rest).1 c wp wm &&
        famGridGo p F rest cs wps wms) := by
  cases rest <;> rfl

/-- A passing `famGridGo` has passed `tauDI`'s guard (`μ ≥ 0`) at every node. -/
private theorem aux_xwf_gridGo_nodes {p : ℕ} {F : WFamDI} :
    ∀ {mus : List Int} {cells : List (List WPiece × List Int)} {Wp Wm : List (Int × Int)},
      famGridGo p F mus cells Wp Wm = true → ∀ μ ∈ mus, (tauDI p μ).2 = true
  | [], _, _, _, _ => fun _ hμ => by simp at hμ
  | μ :: rest, [], _, _, h => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, _ :: _, [], _, h => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, _ :: _, _ :: _, [], h => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, c :: cs, wp :: wps, wm :: wms, h => by
    rw [aux_xwf_gridGo_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hA, -⟩, -⟩, hg⟩ := h
    intro ν hν
    rcases List.mem_cons.1 hν with rfl | hν
    · exact hA
    · exact aux_xwf_gridGo_nodes hg ν hν

/-- A passing family check puts every grid point `tauGrid p mus a` in `[0, 1]`. -/
private theorem aux_xwf_tauGrid_mem {p : ℕ} {F : WFamDI} {mus plans : List Int}
    {Wp Wm : List (Int × Int)} (h : famWeightChk p F mus plans Wp Wm = true) (a : ℕ) :
    tauGrid p mus a ∈ Icc (0 : ℝ) 1 := by
  have hn : ∀ μ ∈ mus, (tauDI p μ).2 = true := by
    unfold famWeightChk at h
    split at h
    next => simp at h
    next cells _ => exact aux_xwf_gridGo_nodes h
  unfold tauGrid
  split
  next m hm => exact tauVal_mem (hn m (List.mem_of_getElem? hm))
  next => exact ⟨zero_le_one, le_rfl⟩

/-! ## The certified cell weights -/

/-- **The cell weights of `wXi 5 1`** from a passing family check. -/
theorem xi1_hW {p : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : famWeightChk p (xi1Fam p) mus plans Wp Wm = true) :
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wXi 5 1 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wXi 5 1 t) 0) := by
  obtain ⟨-, -, hP, hM⟩ := famWeightChk_sound (F := xi1Fam p) (w := xi1C) (g := xi1C) (P := xiPrim1)
    (fun T _ _ hT hg => mem_xi1ValDI (p := p) (T := T) hT hg) (fun _ _ => ⟨id, id⟩)
    (fun T _ _ hT hg => mem_xi1ValDI (p := p) (T := T) hT hg)
    (fun U _ _ hU hg => mem_xi1PrimDI (p := p) (U := U) hU hg)
    (fun _ _ hu huv hv => aux_xwf_int_xi1C hu huv hv) aux_xwf_ii_xi1C h
  have hg := aux_xwf_tauGrid_mem h
  refine ⟨fun a c hc => ?_, fun a c hc => ?_⟩
  · rw [(aux_xwf_int_congr (fun t h0 h1 => aux_xwf_wXi_one h0 h1) (hg a) (hg (a + 1))).1]
    exact (hP a c hc).1
  · rw [(aux_xwf_int_congr (fun t h0 h1 => aux_xwf_wXi_one h0 h1) (hg a) (hg (a + 1))).2]
    exact (hM a c hc).1

/-- **The cell weights of `wXi 5 2`** from a passing family check. -/
theorem xi2_hW {p : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : famWeightChk p (xi2Fam p) mus plans Wp Wm = true) :
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wXi 5 2 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wXi 5 2 t) 0) := by
  obtain ⟨-, -, hP, hM⟩ := famWeightChk_sound (F := xi2Fam p) (w := xi2C) (g := xi2C) (P := xiPrim2)
    (fun T _ _ hT hg => mem_xi2ValDI (p := p) (T := T) hT hg) (fun _ _ => ⟨id, id⟩)
    (fun T _ _ hT hg => mem_xi2ValDI (p := p) (T := T) hT hg)
    (fun U _ _ hU hg => mem_xi2PrimDI (p := p) (U := U) hU hg)
    (fun _ _ hu huv hv => aux_xwf_int_xi2C hu huv hv) aux_xwf_ii_xi2C h
  have hg := aux_xwf_tauGrid_mem h
  refine ⟨fun a c hc => ?_, fun a c hc => ?_⟩
  · rw [(aux_xwf_int_congr (fun t h0 h1 => aux_xwf_wXi_two h0 h1) (hg a) (hg (a + 1))).1]
    exact (hP a c hc).1
  · rw [(aux_xwf_int_congr (fun t h0 h1 => aux_xwf_wXi_two h0 h1) (hg a) (hg (a + 1))).2]
    exact (hM a c hc).1

end Sausage.Small.P55
