import SausageLean.AllD.FWDefs
import SausageLean.AllD.FWCheckCore

/-!
# `lem:fw-check`: soundness of the integer checker

`AllD/FWCheckCore.lean` evaluates, in natural numbers scaled by `2^64`, a lower bound `lA i` for
`1 − (1 + (i/400)²)^{−50}` and an upper bound `uS i` for `ŝ₁₀₀(i/400)`, and checks the three
inequalities of `lem:fw-check` on those bounds (`fwCheckAll_eq_true`, by `decide +kernel`). This
module proves the bounds (`aux_fwc_lA_le`, `aux_fwc_shat_le`) and derives the lemma:

* `Z₉₉ = K₉₇ = 2 ∏_{j<48} (2j + 2)/(2j + 3)` (`K_eq_integral_sin_pow`, Mathlib's
  `integral_sin_pow_odd`), so `ŝ₁₀₀(i/400)` is `√7` times an explicit rational, and
  `√7 ≤ 26457513111/10^10`;
* `(1 + (i/400)²)^{−50} = 160000^{50}/(160000 + i²)^{50}`;
* each term of `S_k(100)` is at least `lA i · [2^64 − (k − 1) uS i]₊ / 2^128`, so `S_k(100)` is at
  least `k · fwSum k/(400 · 2^128)`, and `Λ(100)` at least
  `11 · (1/4) · lA 300 · (2^64 − 99 uS 300)/2^128` (`a = 3/4 = 300/400`).
-/

open Real Finset

noncomputable section

namespace Sausage.AllD

/-! ### `K₉₇` as a rational -/

private lemma aux_fwc_prodEven (n : ℕ) :
    (prodEven n : ℝ) = ∏ j ∈ range n, (2 * (j : ℝ) + 2) := by
  induction n with
  | zero => simp [prodEven]
  | succ n ih => rw [prodEven, Nat.cast_mul, ih, prod_range_succ]; push_cast; ring

private lemma aux_fwc_prodOdd (n : ℕ) :
    (prodOdd n : ℝ) = ∏ j ∈ range n, (2 * (j : ℝ) + 3) := by
  induction n with
  | zero => simp [prodOdd]
  | succ n ih => rw [prodOdd, Nat.cast_mul, ih, prod_range_succ]; push_cast; ring

/-- `Z₉₉ = ∫_0^π sin^{97} = K₉₇ = 2 ∏_{j<48} (2j + 2)/(2j + 3)`. -/
private lemma aux_fwc_Zint_99 : Zint 99 = (k97Num : ℝ) / k97Den := by
  rw [Zint, show (99 : ℕ) - 2 = 2 * 48 + 1 from rfl, integral_sin_pow_odd, k97Num, k97Den,
    Nat.cast_mul, aux_fwc_prodEven, aux_fwc_prodOdd, prod_div_distrib]
  push_cast
  ring

private lemma aux_fwc_fwScale_pos : (0 : ℝ) < fwScale := Nat.cast_pos.2 fwScale_pos

/-! ### The two bounds -/

/-- The two literal powers as real numbers (by `Nat.cast_pow`, never by evaluation: the
literals have 260 and 300 digits). -/
private lemma aux_fwc_pow50 : (pow50 : ℝ) = (160000 : ℝ) ^ 50 := by
  rw [pow50, Nat.cast_pow, Nat.cast_ofNat]

private lemma aux_fwc_pow49 : (pow49 : ℝ) = (1120000 : ℝ) ^ 49 := by
  rw [pow49, Nat.cast_pow, Nat.cast_ofNat]

/-- `lA i / 2^64 ≤ 1 − (1 + (i/400)²)^{−50}`. -/
private lemma aux_fwc_lA_le (i : ℕ) :
    (lA i : ℝ) / fwScale ≤ 1 - (1 + ((i : ℝ) / 400) ^ 2) ^ (-(100 : ℝ) / 2) := by
  have hS := aux_fwc_fwScale_pos
  have hA : (0 : ℝ) < lADen i := Nat.cast_pos.2 (lADen_pos i)
  have hb : 1 + ((i : ℝ) / 400) ^ 2 = ((160000 + i * i : ℕ) : ℝ) / 160000 := by
    push_cast; field_simp; ring
  have hrp : (1 + ((i : ℝ) / 400) ^ 2) ^ (-(100 : ℝ) / 2) = (pow50 : ℝ) / lADen i := by
    rw [hb, show (-(100 : ℝ) / 2) = -((50 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, div_pow, inv_div, aux_fwc_pow50, lADen, Nat.cast_pow]
  have h1 : (lA i : ℝ) ≤ (fwScale : ℝ) * lANum i / lADen i := by
    rw [lA]; exact_mod_cast Nat.cast_div_le
  have h2 : (lANum i : ℝ) = lADen i - pow50 := by
    rw [lANum, Nat.cast_sub (pow50_le_lADen i)]
  rw [hrp, div_le_iff₀ hS]
  calc (lA i : ℝ) ≤ (fwScale : ℝ) * lANum i / lADen i := h1
    _ = (1 - (pow50 : ℝ) / lADen i) * fwScale := by rw [h2]; field_simp

/-- `ŝ₁₀₀(i/400) ≤ uS i / 2^64` for `1 ≤ i ≤ 400`. -/
private lemma aux_fwc_shat_le {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 400) :
    shat 100 ((i : ℝ) / 400) ≤ (uS i : ℝ) / fwScale := by
  have hS := aux_fwc_fwScale_pos
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hN : (0 : ℝ) < k97Num := Nat.cast_pos.2 k97Num_pos
  have hD : (0 : ℝ) < k97Den := Nat.cast_pos.2 k97Den_pos
  have hii := mul_self_le_of_le_400 hi'
  have hC : (0 : ℝ) ≤ ((1120000 - i * i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hden : 0 < uSDen i := uSDen_pos hi
  have hdenR : (0 : ℝ) < uSDen i := by exact_mod_cast hden
  have hsqrt : Real.sqrt 7 ≤ 26457513111 / 10 ^ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  -- `ŝ₁₀₀(i/400)` as `√7` times an explicit rational `Y`
  have hp49 : (0 : ℝ) < pow49 := by rw [aux_fwc_pow49]; positivity
  set Y : ℝ := ((1120000 - i * i : ℕ) : ℝ) ^ 49 * 400 * k97Den /
    (pow49 * 98 * i * k97Num) with hY
  have hY0 : 0 ≤ Y :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC _) (by norm_num)) hD.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hp49.le (by norm_num)) hi0.le) hN.le)
  have hshat : shat 100 ((i : ℝ) / 400) = Real.sqrt 7 * Y := by
    have hexp : (((100 : ℕ) : ℝ) - 2) / 2 = ((49 : ℕ) : ℝ) := by norm_num
    have hbase : 1 - ((i : ℝ) / 400) ^ 2 / 7 = ((1120000 - i * i : ℕ) : ℝ) / 1120000 := by
      rw [Nat.cast_sub hii]; push_cast; ring
    rw [shat, hexp, Real.rpow_natCast, hbase, div_pow, ← aux_fwc_pow49,
      show (100 : ℕ) - 1 = 99 from rfl, aux_fwc_Zint_99, hY]
    push_cast
    field_simp
    norm_num
  have hX : shat 100 ((i : ℝ) / 400) ≤ (uSNum i : ℝ) / uSDen i := by
    rw [hshat]
    calc Real.sqrt 7 * Y ≤ 26457513111 / 10 ^ 10 * Y := mul_le_mul_of_nonneg_right hsqrt hY0
      _ = (uSNum i : ℝ) / uSDen i := by
        rw [uSNum, uSDen, hY]
        push_cast
        field_simp
        ring
  have hu : (uSNum i : ℝ) / uSDen i ≤ (uS i : ℝ) / fwScale := by
    rw [div_le_div_iff₀ hdenR hS]
    have h' := fwScale_mul_uSNum_lt hi
    rw [mul_comm (uSNum i : ℝ)]
    exact_mod_cast h'.le
  exact hX.trans hu

/-! ### The terms of `S_k(100)` and the sum -/

/-- `((a − b : ℕ) : ℝ) = [a − b]₊`. -/
private lemma aux_fwc_cast_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  rcases le_or_gt b a with h | h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,
      max_eq_left (sub_nonpos.2 (by exact_mod_cast h.le))]

/-- The `i`-th summand of `S_k(100)` (without the factor `k/400`) is at least
`fwTerm k i / 2^128`. -/
private lemma aux_fwc_term_le {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) (hi' : i ≤ 400) :
    (fwTerm k i : ℝ) / (fwScale * fwScale) ≤
      (1 - (1 + ((i : ℝ) / 400) ^ 2) ^ (-(100 : ℝ) / 2)) *
        max 0 (1 - ((k : ℝ) - 1) * shat 100 ((i : ℝ) / 400)) := by
  have hS := aux_fwc_fwScale_pos
  have hlA := aux_fwc_lA_le i
  have huS := aux_fwc_shat_le hi hi'
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk' : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hmax : max 0 ((fwScale : ℝ) - ((k : ℝ) - 1) * uS i) / fwScale =
      max 0 (1 - ((k : ℝ) - 1) * ((uS i : ℝ) / fwScale)) := by
    rw [← max_div_div_right hS.le, zero_div, sub_div, div_self hS.ne', mul_div_assoc]
  have hsplit : (fwTerm k i : ℝ) / (fwScale * fwScale) =
      (lA i : ℝ) / fwScale * max 0 (1 - ((k : ℝ) - 1) * ((uS i : ℝ) / fwScale)) := by
    rw [fwTerm, Nat.cast_mul, aux_fwc_cast_sub, Nat.cast_mul, hk', ← hmax, div_mul_div_comm]
  rw [hsplit]
  refine mul_le_mul hlA ?_ (le_max_left _ _) ((div_nonneg (Nat.cast_nonneg _) hS.le).trans hlA)
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left huS hk1) 1)

private lemma aux_fwc_sumAux (k n : ℕ) :
    (fwSumAux k n : ℝ) = ∑ i ∈ Ico 1 (n + 1), (fwTerm k i : ℝ) := by
  induction n with
  | zero => simp [fwSumAux]
  | succ n ih => rw [fwSumAux, Nat.cast_add, ih, sum_Ico_succ_top (Nat.le_add_left 1 n)]

/-- `S_k(100) ≥ k · fwSum k/(400 · 2^128)`. -/
private lemma aux_fwc_Ssum_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * fwSum k / (400 * (fwScale * fwScale)) ≤ Ssum 100 k 400 := by
  have hS := aux_fwc_fwScale_pos
  have hterms : ∀ i ∈ Ico 1 400, (fwTerm k i : ℝ) / (fwScale * fwScale) ≤
      (1 - (1 + ((i : ℝ) / 400) ^ 2) ^ (-(100 : ℝ) / 2)) *
        max 0 (1 - ((k : ℝ) - 1) * shat 100 ((i : ℝ) / 400)) := fun i hi =>
    aux_fwc_term_le hk (mem_Ico.1 hi).1 (by have := (mem_Ico.1 hi).2; omega)
  have hsum := sum_le_sum hterms
  rw [← sum_div] at hsum
  simp only [Ssum, Nat.cast_ofNat]
  rw [fwSum, aux_fwc_sumAux]
  calc (k : ℝ) * (∑ i ∈ Ico 1 (399 + 1), (fwTerm k i : ℝ)) / (400 * (fwScale * fwScale)) =
        (k : ℝ) / 400 * ((∑ i ∈ Ico 1 400, (fwTerm k i : ℝ)) / (fwScale * fwScale)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ### The three checks imply the three facts -/

private lemma aux_fwc_ssum {k : ℕ} (hk : 1 ≤ k) (h : ssumCheck k = true) :
    1.0364 * (200 / 99) < Ssum 100 k 400 := by
  have hS := aux_fwc_fwScale_pos
  have h' : 10364 * 200 * 400 * fwScale * fwScale < 10000 * 99 * k * fwSum k :=
    of_decide_eq_true h
  have h'' : ((10364 * 200 * 400 * fwScale * fwScale : ℕ) : ℝ) <
      ((10000 * 99 * k * fwSum k : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at h''
  refine lt_of_lt_of_le ?_ (aux_fwc_Ssum_ge hk)
  rw [show (1.0364 : ℝ) = 10364 / 10000 by norm_num,
    lt_div_iff₀ (mul_pos (by norm_num) (mul_pos hS hS))]
  nlinarith

private lemma aux_fwc_lam (h : lamCheck = true) : 1.0460 * (200 / 99) < Lam 100 (3 / 4) 11 := by
  have hS := aux_fwc_fwScale_pos
  simp only [lamCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (99 * uS 300 : ℝ) ≤ fwScale := by exact_mod_cast h1
  have h2' : ((10460 * 200 * 4 * fwScale * fwScale : ℕ) : ℝ) <
      ((10000 * 99 * 11 * (lA 300 * (fwScale - 99 * uS 300)) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast [Nat.cast_sub h1] at h2'
  have hlA := aux_fwc_lA_le 300
  have huS := aux_fwc_shat_le (i := 300) (by norm_num) (by norm_num)
  rw [show ((300 : ℕ) : ℝ) / 400 = 3 / 4 by norm_num] at hlA huS
  have ha0 : (0 : ℝ) ≤ (lA 300 : ℝ) / fwScale := div_nonneg (Nat.cast_nonneg _) hS.le
  have hb : 1 - 99 * ((uS 300 : ℝ) / fwScale) ≤ 1 - 99 * shat 100 (3 / 4) := by
    linarith [mul_le_mul_of_nonneg_left huS (by norm_num : (0 : ℝ) ≤ 99)]
  have hb0 : 0 ≤ 1 - 99 * ((uS 300 : ℝ) / fwScale) := by
    rw [sub_nonneg, ← mul_div_assoc, div_le_one hS]; exact h1'
  have hLam : (11 : ℝ) * (1 - 3 / 4) * ((lA 300 : ℝ) / fwScale) *
      (1 - 99 * ((uS 300 : ℝ) / fwScale)) ≤ Lam 100 (3 / 4) 11 := by
    simp only [Lam, Nat.cast_ofNat]
    rw [show (100 : ℝ) - 1 = 99 by norm_num]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hlA (by norm_num)) hb hb0 ?_
    exact mul_nonneg (by norm_num) (ha0.trans hlA)
  refine lt_of_lt_of_le ?_ hLam
  rw [show (1.0460 : ℝ) = 10460 / 10000 by norm_num]
  have hexp : (11 : ℝ) * (1 - 3 / 4) * ((lA 300 : ℝ) / fwScale) *
      (1 - 99 * ((uS 300 : ℝ) / fwScale)) =
      11 / 4 * ((lA 300 : ℝ) * (fwScale - 99 * uS 300)) / (fwScale * fwScale) := by
    field_simp
    ring
  rw [hexp, lt_div_iff₀ (mul_pos hS hS)]
  nlinarith

private lemma aux_fwc_shat (h : shatCheck = true) : 0.768 < 1 - 99 * shat 100 (3 / 4) := by
  have hS := aux_fwc_fwScale_pos
  simp only [shatCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (99 * uS 300 : ℝ) ≤ fwScale := by exact_mod_cast h1
  have h2' : ((768 * fwScale : ℕ) : ℝ) < ((1000 * (fwScale - 99 * uS 300) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast [Nat.cast_sub h1] at h2'
  have huS := aux_fwc_shat_le (i := 300) (by norm_num) (by norm_num)
  rw [show ((300 : ℕ) : ℝ) / 400 = 3 / 4 by norm_num] at huS
  have hb : 1 - 99 * ((uS 300 : ℝ) / fwScale) ≤ 1 - 99 * shat 100 (3 / 4) := by
    linarith [mul_le_mul_of_nonneg_left huS (by norm_num : (0 : ℝ) ≤ 99)]
  refine lt_of_lt_of_le ?_ hb
  have hkey : 99 * ((uS 300 : ℝ) / fwScale) < 1 - 768 / 1000 := by
    rw [← mul_div_assoc, div_lt_iff₀ hS]; linarith
  rw [show (0.768 : ℝ) = 768 / 1000 by norm_num]
  linarith

/-- **`lem:fw-check`** (Supplement S.5): "With `a = 3/4` and `K₀ = 11`: `S_k(100) > 1.0364·200/99`
for `3 ≤ k ≤ 10`, `Λ(100) > 1.0460·200/99`, and `1 − 99 ŝ₁₀₀(3/4) > 0.768`"; binder-identical
to `Sausage.AllD.fw_check`. The computation is `fwCheckAll_eq_true` (kernel-evaluated integer
arithmetic); this theorem is its soundness. -/
theorem fw_check_aux :
    (∀ k : ℕ, 3 ≤ k → k ≤ 10 → 1.0364 * (200 / 99) < Ssum 100 k 400) ∧
      1.0460 * (200 / 99) < Lam 100 (3 / 4) 11 ∧ 0.768 < 1 - 99 * shat 100 (3 / 4) := by
  have h := fwCheckAll_eq_true
  simp only [fwCheckAll, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hl⟩, hs⟩ := h
  refine ⟨fun k hk hk' => ?_, aux_fwc_lam hl, aux_fwc_shat hs⟩
  interval_cases k
  · exact aux_fwc_ssum (by norm_num) h3
  · exact aux_fwc_ssum (by norm_num) h4
  · exact aux_fwc_ssum (by norm_num) h5
  · exact aux_fwc_ssum (by norm_num) h6
  · exact aux_fwc_ssum (by norm_num) h7
  · exact aux_fwc_ssum (by norm_num) h8
  · exact aux_fwc_ssum (by norm_num) h9
  · exact aux_fwc_ssum (by norm_num) h10

end Sausage.AllD
