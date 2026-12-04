import SausageLean.Small.P55Lam
import SausageLean.AllD.Constants

/-!
# The 3-subcode rule of the cell `(5,5)`: `lem:region3`

For a 4-code `E′` of pairwise distinct unit vectors in `ℝ^d`, `d ≥ 2`,
`𝔑(E′) ≥ Σ_T Ξ(T) − ½ Σ_{i<j} λ(γ_ij)`, the first sum over the four 3-subcodes `T`
(`PsiB_ge_rule3`).

The proof is pointwise in `u`, in order-statistic form, as for `thm:subcode-B`.
With `b_j = β_j(u)` the order statistics of `E′`, every functional is the `ω`-integral of a
profile evaluated at the `b_j`:

* `𝔑(E′) = ∫ −a(b₁) + a(b₂)/3 − p(b₃)/3`, `a = ψ·1[· < π/2]`, `p = ψ₊·1[· < π/2]`; adding
  `0 = Σ_i M₁({e_i}) = ∫ Σ_j a(b_j)` (`lem:layer-id` `it:li-cont`, `it:li-parts`, and
  `M₁({e}) = −𝔐({e}, 2) = 0`) turns `−a(b₁)` into `a(b₂) + a(b₃) + a(b₄)`;
* `Σ_T Ξ(T) = ∫ ⅔(2a(b₂) + 2a(b₃)) + h(b₃) + 3h(b₄)`, `h = a/3 − p + W`, by the removal identity
  (`lem:layer-id` `it:li-remove`) at `j = 2, 3`, where `W` is the window profile of `Ξ`;
* `Σ_{i<j} λ(γ_ij) = ∫ L(b₂) + 2L(b₃) + 3L(b₄)`, `L(β) = (2 − K)·1[β ≤ π/2] + ψ(β)·1[β ≤ x₋]`
  (`Lam_eq_integral`, by Fubini; the pair count goes through the triples).

The difference of the two sides is then, at every `u`,
`⅔(p − a)(b₃) + 3p(b₄) − W(b₃) − 3W(b₄) + ½L(b₂) + L(b₃) + (3/2)L(b₄)`. With
`W = (3/2)P̂ − (3/4)Ĉ`, `L ≥ P̂` and `p ≥ P̂ − Ĉ` (the by-parts forms of `lem:layer-id`
`it:li-parts` at one point), it is at least `½(P̂(b₂) − P̂(b₃)) + ¾(Ĉ(b₃) − Ĉ(b₄)) ≥ 0`, as `P̂`
and `Ĉ` are non-increasing. These are the paper's two bounds on the top layer
`(3S₃ − S₂)/6 ≤ G₄ ≤ S₃/4`, applied at one point `u` instead of under the `x`-integral.

The facts about `x₋` hold for every `d ≥ 2`: `(d + 2)K_d > 4` (`lem:constants`) and
`d + 2 ≤ 2·√2^d` give `K_d √2^d > 2`, so `cos x₋ = (K_d/2)^{1/d} > √2/2` and `x₋ < π/4`; there
`w₂ = sec^d`, so `K_d w₂(x₋) = 2`, and by symmetry `K_d w₂(π/2 − x₋) = 2`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Small.K4

variable {d : ℕ}

/-! ### The constants: `K_d √2^d > 2`, `x₋ < π/4`, `K_d w₂(x₋) = K_d w₂(π/2 − x₋) = 2` -/

/-- `d + 2 ≤ 2·√2^d` for `d ≥ 2`. -/
theorem add_two_le_two_mul_sqrt_two_pow (hd : 2 ≤ d) : (d : ℝ) + 2 ≤ 2 * √2 ^ d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hs : (1.4 : ℝ) ≤ √2 := by
    rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  induction n with
  | zero =>
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  | succ n ih =>
    have ih := ih (by omega)
    rw [pow_succ]
    push_cast at ih ⊢
    nlinarith

/-- **`K_d √2^d > 2`** for `d ≥ 2` (`lem:constants`). -/
theorem two_lt_K_mul_sqrt_two_pow (hd : 2 ≤ d) : 2 < K d * √2 ^ d := by
  have h1 := AllD.four_lt_add_two_mul_K (d := d) (by omega)
  have h2 := add_two_le_two_mul_sqrt_two_pow hd
  have hK := K_pos d
  nlinarith

/-- `cos x₋ = (K_d/2)^{1/d}`. -/
private def cX (d : ℕ) : ℝ := (K d / 2) ^ ((1 : ℝ) / d)

private lemma aux_r3_cX_pow (hd : 2 ≤ d) : cX d ^ d = K d / 2 := by
  rw [cX, one_div]
  exact Real.rpow_inv_natCast_pow (by linarith [K_pos d]) (by omega)

private lemma aux_r3_cX_pos (d : ℕ) : 0 < cX d :=
  Real.rpow_pos_of_pos (by linarith [K_pos d]) _

private lemma aux_r3_cX_lt_one (hd : 2 ≤ d) : cX d < 1 :=
  Real.rpow_lt_one (by linarith [K_pos d]) (by linarith [K_lt_two hd])
    (by have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        positivity)

private lemma aux_r3_half_sqrt_two_lt_cX (hd : 2 ≤ d) : √2 / 2 < cX d := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : (√2 / 2) ^ d * √2 ^ d = 1 := by
    rw [← mul_pow, show √2 / 2 * √2 = 1 by rw [div_mul_eq_mul_div, hss]; norm_num, one_pow]
  have h2 : (√2 / 2) ^ d < cX d ^ d := by
    rw [aux_r3_cX_pow hd]
    have h3 := two_lt_K_mul_sqrt_two_pow hd
    have h4 : 0 < √2 ^ d := pow_pos hs d
    nlinarith
  exact lt_of_pow_lt_pow_left₀ d (aux_r3_cX_pos d).le h2

private lemma aux_r3_xMinus_eq (d : ℕ) : xMinus d = Real.arccos (cX d) := rfl

private lemma aux_r3_cos_xMinus (hd : 2 ≤ d) : Real.cos (xMinus d) = cX d := by
  rw [aux_r3_xMinus_eq, Real.cos_arccos (by linarith [aux_r3_cX_pos d])
    (aux_r3_cX_lt_one hd).le]

/-- `0 < x₋`. -/
theorem xMinus_pos (hd : 2 ≤ d) : 0 < xMinus d :=
  Real.arccos_pos.2 (aux_r3_cX_lt_one hd)

/-- `x₋ < π/4`. -/
theorem xMinus_lt_quarter (hd : 2 ≤ d) : xMinus d < π / 4 := by
  by_contra h
  have hx : xMinus d ≤ π := Real.arccos_le_pi _
  have h1 : Real.cos (xMinus d) ≤ Real.cos (π / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hx (not_lt.1 h)
  rw [aux_r3_cos_xMinus hd, Real.cos_pi_div_four] at h1
  linarith [aux_r3_half_sqrt_two_lt_cX hd]

/-- `w₂ = sec^d` on `[0, π/4]`. -/
theorem wKernel_two_eq_sec {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    wKernel d 2 x = (Real.cos x)⁻¹ ^ d := by
  rw [wKernel, wRad_two_eq_sec h0 h1, one_div]

/-- `w₂ = csc^d` on `[π/4, π/2)`. -/
theorem wKernel_two_eq_csc {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x < π / 2) :
    wKernel d 2 x = (Real.sin x)⁻¹ ^ d := by
  rw [wKernel, wRad_two_eq_csc h0 h1, one_div]

/-- `K_d (cos x₋)⁻ᵈ = 2`. -/
private lemma aux_r3_K_sec (hd : 2 ≤ d) : K d * (Real.cos (xMinus d))⁻¹ ^ d = 2 := by
  rw [aux_r3_cos_xMinus hd, inv_pow, aux_r3_cX_pow hd]
  have := K_pos d
  field_simp

/-- **`K_d w₂(x₋) = 2`**: `x₋` is the first zero of `ψ`. -/
theorem K_mul_wKernel_xMinus (hd : 2 ≤ d) : K d * wKernel d 2 (xMinus d) = 2 := by
  rw [wKernel_two_eq_sec (xMinus_pos hd).le (xMinus_lt_quarter hd).le, aux_r3_K_sec hd]

/-- **`K_d w₂(π/2 − x₋) = 2`**: the last zero of `ψ` on `[0, π/2)`. -/
theorem K_mul_wKernel_upper (hd : 2 ≤ d) : K d * wKernel d 2 (π / 2 - xMinus d) = 2 := by
  have h0 := xMinus_pos hd
  have h1 := xMinus_lt_quarter hd
  rw [wKernel_two_eq_csc (by linarith) (by linarith), Real.sin_pi_div_two_sub,
    aux_r3_K_sec hd]

/-- `w₂ ≥ 1` on `[0, π]`. -/
theorem one_le_wKernel_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 1 ≤ wKernel d 2 x :=
  one_le_pow₀ (one_le_wRad le_rfl h0 h1)

/-- `w₂` is non-decreasing on `[0, x₋]`. -/
theorem wKernel_mono_low (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ xMinus d) : wKernel d 2 a ≤ wKernel d 2 b := by
  have h1 := xMinus_lt_quarter hd
  have hb4 : b ≤ π / 4 := hb.trans h1.le
  rw [wKernel_two_eq_sec ha (hab.trans hb4), wKernel_two_eq_sec (ha.trans hab) hb4]
  have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcab : Real.cos b ≤ Real.cos a :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hab
  exact pow_le_pow_left₀ (inv_nonneg.2 (hcb.le.trans hcab)) (inv_anti₀ hcb hcab) d

/-- `w₂` is non-increasing on `[π/2 − x₋, π/2)`. -/
theorem wKernel_anti_high (hd : 2 ≤ d) {a b : ℝ} (ha : π / 2 - xMinus d ≤ a) (hab : a ≤ b)
    (hb : b < π / 2) : wKernel d 2 b ≤ wKernel d 2 a := by
  have h1 := xMinus_lt_quarter hd
  have ha4 : π / 4 ≤ a := by linarith
  rw [wKernel_two_eq_csc ha4 (lt_of_le_of_lt hab hb), wKernel_two_eq_csc (ha4.trans hab) hb]
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  have hsab : Real.sin a ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb.le hab
  exact pow_le_pow_left₀ (inv_nonneg.2 (hsa.le.trans hsab)) (inv_anti₀ hsa hsab) d

/-- `ψ ≥ 0` on `[0, x₋]`. -/
theorem psiW_nonneg_low (hd : 2 ≤ d) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ xMinus d) :
    0 ≤ psiW d b := by
  have h := wKernel_mono_low hd hb0 hb le_rfl
  have hK := K_pos d
  have := K_mul_wKernel_xMinus hd
  unfold psiW
  nlinarith

/-! ### The window profiles `P̂`, `Ĉ` of `Ξ` at one point -/

/-- The profile of `P̂` at the top-layer angle `β`: `(2 − K) + ψ(β)·1[β ≤ x₋]` for `β < π/2`
(`K∫₀^{x₋} w₂′·1[β ≤ x] dx = ψ(β)·1[β ≤ x₋]`), `0` from `π/2` on. -/
def profPhat (d : ℕ) (β : ℝ) : ℝ :=
  if β < π / 2 then (2 - K d) + (if β ≤ xMinus d then psiW d β else 0) else 0

/-- The profile of `Ĉ` at the top-layer angle `β`: `K w₂(max(β, π/2 − x₋)) − K` for `β < π/2`
(`K∫_{π/2−x₋}^{π/2} |w₂′|·1[β ≤ x] dx`), `0` from `π/2` on. -/
def profChat (d : ℕ) (β : ℝ) : ℝ :=
  if β < π / 2 then K d * wKernel d 2 (max β (π / 2 - xMinus d)) - K d else 0

theorem profXiWin_eq (d : ℕ) (β : ℝ) :
    profXiWin d β = 3 / 2 * profPhat d β - 3 / 4 * profChat d β := by
  unfold profXiWin profPhat profChat
  split_ifs <;> ring

/-- `0 ≤ P̂`. -/
theorem profPhat_nonneg (hd : 2 ≤ d) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ profPhat d β := by
  have hK := K_lt_two hd
  unfold profPhat
  split_ifs with h1 h2
  · linarith [psiW_nonneg_low hd hβ h2]
  · linarith
  · exact le_rfl

/-- `P̂ ≤ L`, the pair profile of `λ` (equal except at `β = π/2`). -/
theorem profPhat_le_profLam (hd : 2 ≤ d) (β : ℝ) : profPhat d β ≤ profLam d β := by
  have hK := K_lt_two hd
  have h4 := xMinus_lt_quarter hd
  unfold profPhat profLam
  by_cases h1 : β < π / 2
  · rw [ite_eq_left h1, ite_eq_left h1.le]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ β ≤ xMinus d by
      intro h; apply h1; linarith [Real.pi_pos])]
    split_ifs <;> linarith

/-- `P̂ − Ĉ ≤ p = ψ₊·1[· < π/2]`: the by-parts form of `P_j` (`lem:layer-id` `it:li-parts`) at
one point, with equality on `[0, π/2)`. -/
theorem profPhat_sub_profChat_le (hd : 2 ≤ d) (β : ℝ) :
    profPhat d β - profChat d β ≤ profP d β := by
  have h0 := xMinus_pos hd
  have h4 := xMinus_lt_quarter hd
  have hU := K_mul_wKernel_upper hd
  unfold profPhat profChat profP
  by_cases h1 : β < π / 2
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : β ≤ xMinus d
    · rw [ite_eq_left h2, max_eq_right (by linarith)]
      linarith [le_max_left (psiW d β) 0]
    · rw [ite_eq_right h2]
      by_cases h3 : β ≤ π / 2 - xMinus d
      · rw [max_eq_right h3]
        linarith [le_max_right (psiW d β) 0]
      · rw [max_eq_left (by linarith)]
        unfold psiW
        linarith [le_max_left (2 - K d * wKernel d 2 β) 0]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
    norm_num

/-- `P̂` is non-increasing on `[0, ∞)`. -/
theorem profPhat_anti (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    profPhat d b ≤ profPhat d a := by
  by_cases hb : b < π / 2
  · have ha' : a < π / 2 := lt_of_le_of_lt hab hb
    unfold profPhat
    rw [ite_eq_left hb, ite_eq_left ha']
    by_cases hbx : b ≤ xMinus d
    · rw [ite_eq_left hbx, ite_eq_left (hab.trans hbx)]
      have := wKernel_mono_low hd ha hab hbx
      have hK := K_pos d
      unfold psiW
      nlinarith
    · rw [ite_eq_right hbx]
      split_ifs with hax
      · linarith [psiW_nonneg_low hd ha hax]
      · exact le_rfl
  · unfold profPhat at *
    rw [ite_eq_right hb]
    exact profPhat_nonneg hd ha

/-- `0 ≤ Ĉ` on `[0, π]`. -/
theorem profChat_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ profChat d β := by
  unfold profChat
  split_ifs with h1
  · have hx : 0 ≤ xMinus d := Real.arccos_nonneg _
    have h := one_le_wKernel_two (d := d) (x := max β (π / 2 - xMinus d))
      (le_max_of_le_left hβ) (max_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    have hK := K_pos d
    nlinarith
  · exact le_rfl

/-- `Ĉ` is non-increasing on `[0, ∞)`. -/
theorem profChat_anti (hd : 2 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    profChat d b ≤ profChat d a := by
  by_cases hb : b < π / 2
  · have ha' : a < π / 2 := lt_of_le_of_lt hab hb
    unfold profChat
    rw [ite_eq_left hb, ite_eq_left ha']
    have h := wKernel_anti_high (d := d) hd (le_max_right a _) (max_le_max_right _ hab)
      (max_lt hb (by linarith [xMinus_pos hd]))
    have hK := K_pos d
    nlinarith
  · have h := profChat_nonneg (d := d) ha
    unfold profChat at *
    rw [ite_eq_right hb]
    exact h

/-! ### The sum of all layers (`lem:layer-id` `it:li-cont`, `it:li-parts`) -/

/-- `β_j ≤ β_{j+1}` for `1 ≤ j < |E|`. -/
theorem kthAngle_le_succ {S : Finset (E d)} {j : ℕ} (u : E d) (hj1 : 1 ≤ j)
    (hj : j + 1 ≤ S.card) : kthAngle S j u ≤ kthAngle S (j + 1) u := by
  have hA := kthAngle_le_iff (S := S) u hj1 (by omega)
  have hB := kthAngle_le_iff (S := S) u (by omega : 1 ≤ j + 1) hj
  exact (hA _).2 (by have := (hB _).1 le_rfl; omega)

/-- `Σ_{j<n} ((n − j)a_{j+1} + (j + 1)a_{j+2}) = n Σ_{j≤n} a_{j+1}`. -/
private lemma aux_r3_tele (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n,
        (((n + 1 - (j + 1) : ℕ) : ℝ) * a (j + 1) + ((j + 1 : ℕ) : ℝ) * a (j + 2)) =
      (n : ℝ) * ∑ j ∈ Finset.range (n + 1), a (j + 1) := by
  have h1 : ∑ j ∈ Finset.range n, ((n + 1 - (j + 1) : ℕ) : ℝ) * a (j + 1) =
      ∑ j ∈ Finset.range (n + 1), ((n : ℝ) - j) * a (j + 1) := by
    rw [Finset.sum_range_succ, sub_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show n + 1 - (j + 1) = n - j by omega, Nat.cast_sub hj.le]
  have h2 : ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * a (j + 2) =
      ∑ j ∈ Finset.range (n + 1), (j : ℝ) * a (j + 1) := by
    rw [Finset.sum_range_succ']
    simp
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The sum of all layers at one point**: `Σ_{j=1}^{k} φ(β_j(u)) = Σ_{η ∈ E} φ(∠(u, η))` for a
code of `k` points and every profile `φ` (`lem:layer-id` `it:li-cont`, `Σ_j G_{E,j} = k C_d`, in
order-statistic form). -/
theorem sum_kthAngle_eq_sum (u : E d) (φ : ℝ → ℝ) (n : ℕ) :
    ∀ S : Finset (E d), S.card = n →
      ∑ j ∈ Finset.range n, φ (kthAngle S (j + 1) u) = ∑ η ∈ S, φ (angle u η) := by
  induction n with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero] at hS
    subst hS
    simp
  | succ n ih =>
    intro S hS
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨η, rfl⟩ := Finset.card_eq_one.1 hS
      simp [kthAngle_one, alphaE_singleton]
    · have key : ∀ η ∈ S, ∑ j ∈ Finset.range n, φ (kthAngle (S.erase η) (j + 1) u) =
          ∑ η' ∈ S.erase η, φ (angle u η') :=
        fun η hη => ih _ (by rw [Finset.card_erase_of_mem hη, hS]; rfl)
      have hL : ∑ η ∈ S, ∑ j ∈ Finset.range n, φ (kthAngle (S.erase η) (j + 1) u) =
          ∑ j ∈ Finset.range n, (((n + 1 - (j + 1) : ℕ) : ℝ) * φ (kthAngle S (j + 1) u) +
            ((j + 1 : ℕ) : ℝ) * φ (kthAngle S (j + 1 + 1) u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [sum_erase_kthAngle S u φ (by omega) (by omega), hS]
      have hR : ∑ η ∈ S, ∑ η' ∈ S.erase η, φ (angle u η') =
          (n : ℝ) * ∑ η ∈ S, φ (angle u η) := by
        rw [Finset.sum_congr rfl fun η hη => Finset.sum_erase_eq_sub hη, Finset.sum_sub_distrib,
          Finset.sum_const, hS, nsmul_eq_mul]
        push_cast
        ring
      have hsum := hL.symm.trans ((Finset.sum_congr rfl key).trans hR)
      rw [aux_r3_tele (fun j => φ (kthAngle S j u)) n] at hsum
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      exact mul_left_cancel₀ hn' hsum

/-- **`M₁({e}) = 0`**: `∫ a(∠(u, e)) dω = 0` for a unit vector `e`, `a = ψ·1[· < π/2]`
(`M₁ = −𝔐(·, 2)`, `lem:layer-id` `it:li-parts`, and `𝔐({e}, 2) = 0`). -/
theorem integral_profM_angle (hd : 2 ≤ d) {η : E d} (hη : ‖η‖ = 1) :
    ∫ u, profM d (angle (u : E d) η) ∂(omega d) = 0 := by
  have h := Mnear_two_eq_neg_Mlay (by omega) ({η} : Finset (E d))
  rw [Mnear_singleton_two hd hη, Mlay] at h
  simp_rw [kthAngle_one, alphaE_singleton] at h
  linarith

/-! ### `λ` as an `ω`-integral, for every `d ≥ 2` and every pair -/

/-- `w₂′ = d·sec^{d−1}x·sin x/cos²x` on `[0, x₋]`, written bounded and continuous on `ℝ`. -/
private def gW (d : ℕ) (x : ℝ) : ℝ :=
  (d : ℝ) * (max (Real.cos x) (cX d))⁻¹ ^ (d - 1) * (Real.sin x / max (Real.cos x) (cX d) ^ 2)

private lemma aux_r3_max_pos (d : ℕ) (x : ℝ) : 0 < max (Real.cos x) (cX d) :=
  lt_max_of_lt_right (aux_r3_cX_pos d)

private lemma aux_r3_gW_cont (d : ℕ) : Continuous (gW d) := by
  have hm : Continuous fun x => max (Real.cos x) (cX d) := by fun_prop
  exact Continuous.mul (continuous_const.mul
    ((hm.inv₀ fun x => (aux_r3_max_pos d x).ne').pow _))
    (Real.continuous_sin.div (hm.pow 2) fun x => pow_ne_zero 2 (aux_r3_max_pos d x).ne')

private lemma aux_r3_cos_ge (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ xMinus d) :
    cX d ≤ Real.cos x := by
  rw [← aux_r3_cos_xMinus hd]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hx0
    (by linarith [xMinus_lt_quarter hd, Real.pi_pos]) hx

private lemma aux_r3_gW_eq (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ xMinus d) :
    gW d x = (d : ℝ) * (Real.cos x)⁻¹ ^ (d - 1) * (Real.sin x / Real.cos x ^ 2) := by
  rw [gW, max_eq_left (aux_r3_cos_ge hd hx0 hx)]

private lemma aux_r3_gW_bound (d : ℕ) (x : ℝ) :
    |gW d x| ≤ (d : ℝ) * (cX d)⁻¹ ^ (d - 1) * (1 / cX d ^ 2) := by
  have hm := aux_r3_max_pos d x
  have hc := aux_r3_cX_pos d
  have h1 : (max (Real.cos x) (cX d))⁻¹ ≤ (cX d)⁻¹ := inv_anti₀ hc (le_max_right _ _)
  have h2 : |Real.sin x / max (Real.cos x) (cX d) ^ 2| ≤ 1 / cX d ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos hm 2)]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one x) (pow_pos hc 2)
      (pow_le_pow_left₀ hc.le (le_max_right _ _) 2)
  rw [gW, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_pos (pow_pos (inv_pos.2 hm) _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hm.le) h1 _)
    (Nat.cast_nonneg d)) h2 (abs_nonneg _) (by positivity)

private lemma aux_r3_hasDerivAt_sec {x : ℝ} (hc : Real.cos x ≠ 0) :
    HasDerivAt (fun y => (Real.cos y)⁻¹ ^ d)
      ((d : ℝ) * (Real.cos x)⁻¹ ^ (d - 1) * (Real.sin x / Real.cos x ^ 2)) x := by
  have h := ((Real.hasDerivAt_cos x).inv hc).pow d
  refine h.congr_deriv ?_
  rw [neg_neg, Pi.inv_apply]

private lemma aux_r3_deriv (hd : 2 ≤ d) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ xMinus d) :
    deriv (wKernel d 2) x = gW d x := by
  have hx4 : x < π / 4 := lt_of_le_of_lt hx (xMinus_lt_quarter hd)
  have heq : wKernel d 2 =ᶠ[nhds x] fun y => (Real.cos y)⁻¹ ^ d := by
    filter_upwards [Ioo_mem_nhds hx0 hx4] with y hy
    exact wKernel_two_eq_sec hy.1.le hy.2.le
  have hc : Real.cos x ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  rw [((aux_r3_hasDerivAt_sec hc).congr_of_eventuallyEq heq).deriv, aux_r3_gW_eq hd hx0.le hx]

/-- FTC for `w₂′` on `[b, x₋]`. -/
private lemma aux_r3_ftc (hd : 2 ≤ d) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ xMinus d) :
    ∫ x in b..xMinus d, gW d x = (Real.cos (xMinus d))⁻¹ ^ d - (Real.cos b)⁻¹ ^ d := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => (Real.cos y)⁻¹ ^ d)
    (fun x hx => ?_) ((aux_r3_gW_cont d).intervalIntegrable _ _)
  rw [uIcc_of_le hb] at hx
  have hc : 0 < Real.cos x :=
    lt_of_lt_of_le (aux_r3_cX_pos d) (aux_r3_cos_ge hd (hb0.trans hx.1) hx.2)
  exact (aux_r3_hasDerivAt_sec hc.ne').congr_deriv (aux_r3_gW_eq hd (hb0.trans hx.1) hx.2).symm

/-- The inner `x`-integral: `∫_0^{x₋} w₂′(x) 1[b ≤ x] dx = (w₂(x₋) − w₂(b)) 1[b ≤ x₋]`. -/
private lemma aux_r3_inner (hd : 2 ≤ d) {b : ℝ} (hb0 : 0 ≤ b) :
    ∫ x in Ioc 0 (xMinus d), gW d x * (if b ≤ x then 1 else 0) =
      if b ≤ xMinus d then (Real.cos (xMinus d))⁻¹ ^ d - (Real.cos b)⁻¹ ^ d else 0 := by
  have hind : (fun x => gW d x * (if b ≤ x then (1 : ℝ) else 0)) = (Ici b).indicator (gW d) := by
    funext x
    by_cases h : b ≤ x <;> simp [Set.indicator, h]
  rw [hind, setIntegral_indicator measurableSet_Ici]
  split_ifs with hbx
  · rw [← aux_r3_ftc hd hb0 hbx, intervalIntegral.integral_of_le hbx]
    rcases hb0.eq_or_lt with h0 | hpos
    · subst h0
      have : Ioc 0 (xMinus d) ∩ Ici 0 = Ioc 0 (xMinus d) := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ici]
        constructor
        · rintro ⟨h, -⟩; exact h
        · intro h; exact ⟨h, h.1.le⟩
      rw [this]
    · have : Ioc 0 (xMinus d) ∩ Ici b = Icc b (xMinus d) := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩
      rw [this, integral_Icc_eq_integral_Ioc]
  · have : Ioc 0 (xMinus d) ∩ Ici b = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h2⟩, h3⟩
      exact hbx (h3.trans h2)
    rw [this, Measure.restrict_empty, integral_zero_measure]

/-- The lens of a unit pair is the measure of `{β₂ ≤ x}`. -/
private lemma aux_r3_lens_eq (hd : 2 ≤ d) {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) (x : ℝ) :
    lens d x (angle a b) =
      (omega d).real {u : sphere (0 : E d) 1 | kthAngle {a, b} 2 (u : E d) ≤ x} := by
  rw [← lens_eq_of_angle hd ha hb x]
  congr 1
  ext u
  simp only [mem_inter_iff, cap, mem_ofPred_eq]
  rw [kthAngle_le_iff _ one_le_two (Finset.card_pair hab).ge x, countWithin,
    Finset.filter_insert, Finset.filter_singleton]
  by_cases h1 : angle (u : E d) a ≤ x <;> by_cases h2 : angle (u : E d) b ≤ x <;>
    simp [h1, h2, Finset.card_pair hab]

/-- **`λ` as an order-statistic integral** (`λ` of `lem:region3`): for a pair of distinct unit
vectors at angle `γ`, `λ(γ) = ∫ L(β₂) dω`, `L(β) = (2 − K)·1[β ≤ π/2] + ψ(β)·1[β ≤ x₋]`, by
Fubini, `w₂′ ≥ 0` on `[0, x₋]` and `K w₂(x₋) = 2`. -/
theorem Lam_eq_integral (hd : 2 ≤ d) {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    Lam d (angle a b) = ∫ u, profLam d (kthAngle {a, b} 2 (u : E d)) ∂(omega d) := by
  set T : Finset (E d) := {a, b} with hT
  set β : sphere (0 : E d) 1 → ℝ := fun u => kthAngle T 2 (u : E d) with hβ
  have hβm : Measurable β := measurable_kthAngle T 2
  have hβ0 : ∀ u, 0 ≤ β u := fun u => kthAngle_nonneg _ _ _
  have hlens : ∀ x, lens d x (angle a b) = ∫ u, (if β u ≤ x then (1 : ℝ) else 0) ∂(omega d) := by
    intro x
    rw [aux_r3_lens_eq hd ha hb hab x]
    have hs : MeasurableSet {u : sphere (0 : E d) 1 | β u ≤ x} :=
      measurableSet_le hβm measurable_const
    have h := integral_indicator_const (μ := omega d) (1 : ℝ) hs
    rw [smul_eq_mul, mul_one] at h
    rw [← h]
    congr 1
  have hwin : ∫ x in (0 : ℝ)..xMinus d, deriv (wKernel d 2) x * lens d x (angle a b) =
      ∫ u, (if β u ≤ xMinus d then (Real.cos (xMinus d))⁻¹ ^ d - (Real.cos (β u))⁻¹ ^ d
        else 0) ∂(omega d) := by
    rw [intervalIntegral.integral_of_le (xMinus_pos hd).le]
    have h1 : ∫ x in Ioc 0 (xMinus d), deriv (wKernel d 2) x * lens d x (angle a b) =
        ∫ x in Ioc 0 (xMinus d), ∫ u, gW d x * (if β u ≤ x then (1 : ℝ) else 0) ∂(omega d) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [aux_r3_deriv hd hx.1 hx.2, hlens x, integral_const_mul]
    rw [h1, integral_integral_swap]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun u => aux_r3_inner hd (hβ0 u))
    · refine Integrable.of_bound ?_ ((d : ℝ) * (cX d)⁻¹ ^ (d - 1) * (1 / cX d ^ 2))
        (Filter.Eventually.of_forall fun q => ?_)
      · exact (((aux_r3_gW_cont d).measurable.comp measurable_fst).mul
          (Measurable.ite (measurableSet_le (hβm.comp measurable_snd) measurable_fst)
            measurable_const measurable_const)).aestronglyMeasurable
      · change ‖gW d q.1 * (if β q.2 ≤ q.1 then (1 : ℝ) else 0)‖ ≤ _
        split_ifs
        · rw [mul_one, Real.norm_eq_abs]; exact aux_r3_gW_bound d _
        · rw [mul_zero, norm_zero]
          have := aux_r3_cX_pos d
          positivity
  have hm1 : Measurable fun b : ℝ => if b ≤ π / 2 then 2 - K d else 0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hm2 : Measurable fun b : ℝ => if b ≤ xMinus d then psiW d b else 0 :=
    Measurable.ite measurableSet_Iic (measurable_psiW d) measurable_const
  have hi1 := integrable_prof hm1 (C := |2 - K d|) (fun b _ _ => by
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _) T 2
  have hi2 := integrable_prof hm2 (C := 2 + K d * √2 ^ d) (fun b h0 hπ => by
    split_ifs
    · exact abs_psiW_le h0 hπ
    · rw [abs_zero]; exact psiW_bound_nonneg d) T 2
  have hsplit : ∫ u, profLam d (β u) ∂(omega d) =
      ∫ u, (if β u ≤ π / 2 then 2 - K d else 0) ∂(omega d) +
        ∫ u, (if β u ≤ xMinus d then psiW d (β u) else 0) ∂(omega d) := by
    rw [← integral_add hi1 hi2]
    rfl
  rw [hsplit]
  unfold Lam
  rw [hwin, hlens (π / 2), ← integral_const_mul, ← integral_const_mul]
  congr 1
  · congr 1
    funext u
    split_ifs <;> ring
  · congr 1
    funext u
    split_ifs with h
    · have hb4 : β u ≤ π / 4 := h.trans (xMinus_lt_quarter hd).le
      rw [psiW, wKernel_two_eq_sec (hβ0 u) hb4]
      linear_combination aux_r3_K_sec hd
    · ring

/-! ### The pair count through the triples -/

private lemma aux_r3_image_two {α : Type*} [DecidableEq α] (g : Fin 2 → α) :
    Finset.univ.image g = {g 0, g 1} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

private lemma aux_r3_card_image {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) : (Finset.univ.image f).card = n := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- Summing over the points of an injective tuple's image and its erasures is summing over the
subtuples. -/
private lemma aux_r3_sum_erase_image {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin (n + 1) → α)
    (hf : Function.Injective f) (G : Finset α → ℝ) :
    ∑ η ∈ Finset.univ.image f, G ((Finset.univ.image f).erase η) =
      ∑ a : Fin (n + 1), G (Finset.univ.image (f ∘ a.succAbove)) := by
  rw [Finset.sum_image fun x _ y _ h => hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [image_succAbove f hf a]

/-- Each of the six pairs of a 4-tuple lies in exactly two of its four triples. -/
private lemma aux_r3_pairs_twice {α : Type*} [DecidableEq α] (G : Finset α → ℝ) (e : Fin 4 → α) :
    ∑ m : Fin 4, ∑ a : Fin 3,
        G {e (m.succAbove (a.succAbove 0)), e (m.succAbove (a.succAbove 1))} =
      2 * ∑ q : Fin 6, G {e (pairI q), e (pairJ q)} := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_six]
  change (G {e 2, e 3} + G {e 1, e 3} + G {e 1, e 2}) +
      (G {e 2, e 3} + G {e 0, e 3} + G {e 0, e 2}) +
      (G {e 1, e 3} + G {e 0, e 3} + G {e 0, e 1}) +
      (G {e 1, e 2} + G {e 0, e 2} + G {e 0, e 1}) =
    2 * (G {e 0, e 1} + G {e 0, e 2} + G {e 0, e 3} + G {e 1, e 2} + G {e 1, e 3} + G {e 2, e 3})
  ring

/-- **The pair count at one point**: for a 4-code with order statistics `b_j`,
`Σ_{i<j} L(max(∠(u, e_i), ∠(u, e_j))) = L(b₂) + 2L(b₃) + 3L(b₄)` for every profile `L`, by the
removal identity (`lem:layer-id` `it:li-remove`) on each triple and then on the code. -/
theorem sum_pairs_kthAngle (e : Fin 4 → E d) (hinj : Function.Injective e) (u : E d)
    (φ : ℝ → ℝ) :
    ∑ q : Fin 6, φ (kthAngle {e (pairI q), e (pairJ q)} 2 u) =
      φ (kthAngle (Finset.univ.image e) 2 u) + 2 * φ (kthAngle (Finset.univ.image e) 3 u) +
        3 * φ (kthAngle (Finset.univ.image e) 4 u) := by
  classical
  set S := Finset.univ.image e with hSdef
  have hS : S.card = 4 := aux_r3_card_image e hinj
  set G : Finset (E d) → ℝ := fun P => φ (kthAngle P 2 u) with hG
  have hT : ∀ m : Fin 4, ∑ a : Fin 3, G (Finset.univ.image ((e ∘ m.succAbove) ∘ a.succAbove)) =
      φ (kthAngle (S.erase (e m)) 2 u) + 2 * φ (kthAngle (S.erase (e m)) 3 u) := by
    intro m
    have hf : Function.Injective (e ∘ m.succAbove) := hinj.comp (Fin.succAbove_right_injective)
    rw [← aux_r3_sum_erase_image _ hf G, image_succAbove e hinj m]
    have hc : (S.erase (e m)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ m)), hS]
    have h := sum_erase_kthAngle (S.erase (e m)) u φ (j := 2) (by norm_num) (by omega)
    rw [hc] at h
    norm_num at h
    rw [← image_succAbove e hinj m] at h ⊢
    exact h
  have h1 : ∑ m : Fin 4, ∑ a : Fin 3, G (Finset.univ.image ((e ∘ m.succAbove) ∘ a.succAbove)) =
      2 * ∑ q : Fin 6, G {e (pairI q), e (pairJ q)} := by
    simp only [aux_r3_image_two, Function.comp_apply]
    exact aux_r3_pairs_twice G e
  have h2 : ∑ m : Fin 4, (φ (kthAngle (S.erase (e m)) 2 u) +
      2 * φ (kthAngle (S.erase (e m)) 3 u)) =
      ∑ η ∈ S, (φ (kthAngle (S.erase η) 2 u) + 2 * φ (kthAngle (S.erase η) 3 u)) := by
    rw [hSdef, Finset.sum_image fun x _ y _ h => hinj h]
  rw [Finset.sum_congr rfl fun m _ => hT m, h2, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hA := sum_erase_kthAngle S u φ (j := 2) (by norm_num) (by omega)
  have hB := sum_erase_kthAngle S u φ (j := 3) (by norm_num) (by omega)
  rw [hS] at hA hB
  norm_num at hA hB
  rw [hA, hB] at h1
  simp only [hG] at h1
  linarith

/-! ### `Ξ` as one integral -/

/-- The integrand of `Ξ` at the order statistics of a 3-code. -/
def xiInt (d : ℕ) (T : Finset (E d)) (u : E d) : ℝ :=
  2 / 3 * profM d (kthAngle T 2 u) + profM d (kthAngle T 3 u) / 3 - profP d (kthAngle T 3 u) +
    profXiWin d (kthAngle T 3 u)

theorem integrable_xiInt (T : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => xiInt d T (u : E d)) (omega d) :=
  ((((integrable_profM T 2).const_mul (2 / 3)).add ((integrable_profM T 3).div_const 3)).sub
    (integrable_profP T 3)).add
    (integrable_prof (measurable_profXiWin d) (fun _ h0 hπ => abs_profXiWin_le h0 hπ) T 3)

theorem Xi2_eq_integral (T : Finset (E d)) :
    Xi2 d T = ∫ u, xiInt d T (u : E d) ∂(omega d) := by
  unfold xiInt
  have hA : Integrable (fun u : sphere (0 : E d) 1 => 2 / 3 * profM d (kthAngle T 2 (u : E d)))
      (omega d) := (integrable_profM T 2).const_mul (2 / 3)
  have hB : Integrable (fun u : sphere (0 : E d) 1 => profM d (kthAngle T 3 (u : E d)) / 3)
      (omega d) := (integrable_profM T 3).div_const 3
  have hC := integrable_profP T 3
  have hD := integrable_prof (measurable_profXiWin d)
    (fun _ h0 hπ => abs_profXiWin_le h0 hπ) T 3
  have hAB : Integrable (fun u : sphere (0 : E d) 1 => 2 / 3 * profM d (kthAngle T 2 (u : E d)) +
      profM d (kthAngle T 3 (u : E d)) / 3) (omega d) := hA.add hB
  have hABC : Integrable (fun u : sphere (0 : E d) 1 =>
      2 / 3 * profM d (kthAngle T 2 (u : E d)) + profM d (kthAngle T 3 (u : E d)) / 3 -
        profP d (kthAngle T 3 (u : E d))) (omega d) := hAB.sub hC
  rw [integral_add hABC hD, integral_sub hAB hC, integral_add hA hB,
    integral_const_mul, integral_div, Xi2, Mlay, Mlay, Play]

/-! ### `lem:region3` -/

theorem measurable_profLam (d : ℕ) : Measurable (profLam d) :=
  (Measurable.ite measurableSet_Iic measurable_const measurable_const).add
    (Measurable.ite measurableSet_Iic (measurable_psiW d) measurable_const)

theorem integrable_profLam (hd : 2 ≤ d) (T : Finset (E d)) (j : ℕ) :
    Integrable (fun u : sphere (0 : E d) 1 => profLam d (kthAngle T j (u : E d))) (omega d) :=
  integrable_prof (measurable_profLam d) (C := 2 + (2 + K d * √2 ^ d)) (fun β h0 hπ => by
    have hK := K_pos d
    have hK2 := K_lt_two hd
    have hB := abs_psiW_le (d := d) h0 hπ
    have hs := psiW_bound_nonneg d
    rw [abs_le] at hB ⊢
    unfold profLam
    split_ifs <;> constructor <;> linarith) T j

/-- **`lem:region3`**: for a 4-code `E′ = {e₀, …, e₃}` of distinct unit vectors in `ℝ^d`, `d ≥ 2`,
`𝔑(E′) ≥ Σ_T Ξ(T) − ½ Σ_{i<j} λ(γ_ij)`, the first sum over the four 3-subcodes. -/
theorem PsiB_ge_rule3 {d : ℕ} (hd : 2 ≤ d) (e : Fin 4 → E d) (he : ∀ i, ‖e i‖ = 1)
    (hinj : Function.Injective e) :
    ∑ m : Fin 4, Xi2 d (Finset.univ.image (e ∘ m.succAbove)) -
        1 / 2 * ∑ q : Fin 6, Lam d (angle (e (pairI q)) (e (pairJ q))) ≤
      PsiB d (Finset.univ.image e) := by
  classical
  set S := Finset.univ.image e with hSdef
  have hS : S.card = 4 := aux_r3_card_image e hinj
  -- `Σ_T Ξ(T)` as one integral over the erasures of `S`
  have hXi : ∑ m : Fin 4, Xi2 d (Finset.univ.image (e ∘ m.succAbove)) =
      ∫ u, ∑ η ∈ S, xiInt d (S.erase η) (u : E d) ∂(omega d) := by
    have hsum : ∑ m : Fin 4, Xi2 d (Finset.univ.image (e ∘ m.succAbove)) =
        ∑ η ∈ S, Xi2 d (S.erase η) := by
      rw [hSdef, Finset.sum_image fun x _ y _ h => hinj h]
      exact Finset.sum_congr rfl fun m _ => by rw [image_succAbove e hinj m]
    rw [hsum, Finset.sum_congr rfl fun η _ => Xi2_eq_integral (S.erase η),
      ← integral_finsetSum S fun η _ => integrable_xiInt (S.erase η)]
  -- `Σ_{i<j} λ(γ_ij)` as one integral
  have hpair : ∀ q : Fin 6, e (pairI q) ≠ e (pairJ q) := fun q h =>
    (pair_complement q).2.1.ne (hinj h)
  have hLam : ∑ q : Fin 6, Lam d (angle (e (pairI q)) (e (pairJ q))) =
      ∫ u, ∑ q : Fin 6, profLam d (kthAngle {e (pairI q), e (pairJ q)} 2 (u : E d)) ∂(omega d) := by
    rw [Finset.sum_congr rfl fun q _ => Lam_eq_integral hd (he _) (he _) (hpair q),
      ← integral_finsetSum _ fun q _ => integrable_profLam hd _ 2]
  -- `0 = Σ_i M₁({e_i})`
  have hsing : ∀ (i : Fin 4) (u : E d), kthAngle {e i} 1 u = angle u (e i) := fun i u => by
    rw [kthAngle_one, alphaE_singleton]
  have hZ : ∫ u, ∑ i : Fin 4, profM d (kthAngle {e i} 1 (u : E d)) ∂(omega d) = 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_profM _ 1]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [hsing]
    exact integral_profM_angle hd (he i)
  have hiZ : Integrable (fun u : sphere (0 : E d) 1 =>
      ∑ i : Fin 4, profM d (kthAngle {e i} 1 (u : E d))) (omega d) :=
    integrable_finsetSum _ fun i _ => integrable_profM _ 1
  have hP : PsiB d S = ∫ u, (psiBInt d S (u : E d) +
      ∑ i : Fin 4, profM d (kthAngle {e i} 1 (u : E d))) ∂(omega d) := by
    rw [integral_add (integrable_psiBInt S) hiZ, hZ, add_zero, PsiB_eq_integral (by omega)]
  have hiXi : Integrable (fun u : sphere (0 : E d) 1 =>
      ∑ η ∈ S, xiInt d (S.erase η) (u : E d)) (omega d) :=
    integrable_finsetSum S fun η _ => integrable_xiInt (S.erase η)
  have hiLam : Integrable (fun u : sphere (0 : E d) 1 =>
      ∑ q : Fin 6, profLam d (kthAngle {e (pairI q), e (pairJ q)} 2 (u : E d))) (omega d) :=
    integrable_finsetSum _ fun q _ => integrable_profLam hd _ 2
  rw [hXi, hLam, hP, ← integral_const_mul, ← integral_sub hiXi (hiLam.const_mul _)]
  refine integral_mono (hiXi.sub (hiLam.const_mul _)) ((integrable_psiBInt S).add hiZ)
    fun u => ?_
  -- the pointwise inequality
  set v : E d := (u : E d)
  have hall : ∑ i : Fin 4, profM d (kthAngle {e i} 1 v) =
      profM d (kthAngle S 1 v) + profM d (kthAngle S 2 v) + profM d (kthAngle S 3 v) +
        profM d (kthAngle S 4 v) := by
    have h := sum_kthAngle_eq_sum v (profM d) 4 S hS
    rw [hSdef, Finset.sum_image fun x _ y _ h => hinj h] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [Finset.sum_congr rfl fun i _ => by rw [hsing i v], h]
  have hpairs := sum_pairs_kthAngle e hinj v (profLam d)
  have h2 := sum_erase_kthAngle S v (profM d) (j := 2) (by norm_num) (by omega)
  have h3a := sum_erase_kthAngle S v (profM d) (j := 3) (by norm_num) (by omega)
  have h3b := sum_erase_kthAngle S v (profP d) (j := 3) (by norm_num) (by omega)
  have h3c := sum_erase_kthAngle S v (profXiWin d) (j := 3) (by norm_num) (by omega)
  rw [hS] at h2 h3a h3b h3c
  norm_num at h2 h3a h3b h3c
  simp only [xiInt, psiBInt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div]
  rw [hall, hpairs, h2, h3a, h3b, h3c]
  set b2 := kthAngle S 2 v
  set b3 := kthAngle S 3 v
  set b4 := kthAngle S 4 v
  have h0 : 0 ≤ b2 := kthAngle_nonneg _ _ _
  have h23 : b2 ≤ b3 := kthAngle_le_succ v (by norm_num) (by omega)
  have h34 : b3 ≤ b4 := kthAngle_le_succ v (by norm_num) (by omega)
  have hW3 := profXiWin_eq d b3
  have hW4 := profXiWin_eq d b4
  have hL2 := profPhat_le_profLam hd b2
  have hL3 := profPhat_le_profLam hd b3
  have hL4 := profPhat_le_profLam hd b4
  have hp4 := profPhat_sub_profChat_le hd b4
  have hp3 := profM_le_profP d b3
  have hPa := profPhat_anti hd h0 h23
  have hCa := profChat_anti hd (h0.trans h23) h34
  linarith

end Sausage.Small.P55
