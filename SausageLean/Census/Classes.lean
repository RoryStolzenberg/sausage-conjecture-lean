import SausageLean.Census.ClassDefs
import SausageLean.Small.Frozen

/-!
# From an admissible list to its census class (`lem:norm-classes`, `lem:ds` (c))

`census_class_of_list`: an admissible list `Q` about `c` in `ℝ⁵` with `|Q| = k ∈ [6, 11]` and
`L_Q < L₀(k)` lies in one of the three blocks of `rem:class-count`, and its direction code `E_Q`
lies in the census class `censusClass B cnt` of that block and of its norm-class counts `cnt`.

The census therefore covers exactly the `402` classes of `rem:class-count`: one for each block
`B`, each `k` the block admits (`6 ≤ k ≤ 11` for `(2, 2.04, 2.20)`, `6 ≤ k ≤ 9` for
`(2.04, 2.10, 2.20)`, `k = 6` for `(2.10, 2.20, 2.40)`), and each triple of counts with
`cnt 0 ≥ 1` summing to `k`. `classTriples_length` counts them.

The ingredients are those of the proof of `lem:norm-classes`:
* the block choice (`blocks_cover`): `L_Q ∈ [L₁, L₂)` for one block, by the value of `L₀(k)`;
* the pair bound of `lem:ds` (c) (`inner_dir_le_sepCos`): the law of cosines gives
  `⟨ŷ, ŷ′⟩ ≤ (a² + a′² − 4)/(2aa′)` with `a = ‖y‖`, `a′ = ‖y′‖`, and the right side is
  non-decreasing in `a` while `a² + 4 ≥ a′²`, which holds on `[2, 2√2]`;
* the labelling of `E_Q` by the norm class of the point of `Q` in each direction (`dir` is
  injective on an admissible list);
* the hole: `ζ(E_Q) ≤ t(L_Q) ≤ t(L₁)`, `t` being decreasing.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Census

open Sausage

/-! ### The pair bound of `lem:ds` (c) -/

/-- The polynomial core of `lem:ds` (c): if `2 ≤ a ≤ ρ`, `2 ≤ a′ ≤ ρ′`, `ρ², ρ′² ≤ 8` and
`a² + a′² − 2p ≥ 4`, then `p/(aa′) ≤ (ρ² + ρ′² − 4)/(2ρρ′)`. Raising `a` to `ρ` and then `a′` to
`ρ′` does not decrease `(a² + a′² − 4)/(aa′)`: the two steps are
`(ρ − a)(aρ − a′² + 4) ≥ 0` and `(ρ′ − a′)(a′ρ′ − ρ² + 4) ≥ 0`. -/
theorem sepCos_pair_bound {a a' ρ ρ' p : ℝ} (ha : 2 ≤ a) (ha' : 2 ≤ a') (haρ : a ≤ ρ)
    (ha'ρ' : a' ≤ ρ') (hρ : ρ ^ 2 ≤ 8) (hρ' : ρ' ^ 2 ≤ 8)
    (hsep : 4 ≤ a ^ 2 + a' ^ 2 - 2 * p) : p / (a * a') ≤ sepCos ρ ρ' := by
  unfold sepCos
  have hρ0 : 0 < ρ := by linarith
  have hρ'0 : 0 < ρ' := by linarith
  have haa : 0 < a * a' := by positivity
  rw [div_le_div_iff₀ haa (by positivity)]
  have ha'8 : a' ^ 2 ≤ 8 := (pow_le_pow_left₀ (by linarith) ha'ρ' 2).trans hρ'
  have h1 : ρ * (a ^ 2 + a' ^ 2 - 4) ≤ a * (ρ ^ 2 + a' ^ 2 - 4) := by
    have haρ4 : 4 ≤ a * ρ := by nlinarith
    have : 0 ≤ (ρ - a) * (a * ρ - a' ^ 2 + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h2 : ρ' * (ρ ^ 2 + a' ^ 2 - 4) ≤ a' * (ρ ^ 2 + ρ' ^ 2 - 4) := by
    have ha'ρ'4 : 4 ≤ a' * ρ' := by nlinarith
    have : 0 ≤ (ρ' - a') * (a' * ρ' - ρ ^ 2 + 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have e1 : ρ * ρ' * (2 * p) ≤ ρ * ρ' * (a ^ 2 + a' ^ 2 - 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : ρ' * (ρ * (a ^ 2 + a' ^ 2 - 4)) ≤ ρ' * (a * (ρ ^ 2 + a' ^ 2 - 4)) :=
    mul_le_mul_of_nonneg_left h1 hρ'0.le
  have e3 : a * (ρ' * (ρ ^ 2 + a' ^ 2 - 4)) ≤ a * (a' * (ρ ^ 2 + ρ' ^ 2 - 4)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

/-- **`lem:ds` (c)**: two centres `b, b′` with `2 ≤ ‖b − c‖ ≤ ρ`, `2 ≤ ‖b′ − c‖ ≤ ρ′`,
`ρ, ρ′ ≤ 2√2` (as `ρ², ρ′² ≤ 8`) and `‖b − b′‖ ≥ 2` have
`⟨ŷ, ŷ′⟩ ≤ (ρ² + ρ′² − 4)/(2ρρ′)`. The paper writes `r̄_i`, `r̄_j` for `ρ`, `ρ′`. -/
theorem inner_dir_le_sepCos {d : ℕ} {c b b' : E d} {ρ ρ' : ℝ} (hb : 2 ≤ dist b c)
    (hb' : 2 ≤ dist b' c) (hbρ : dist b c ≤ ρ) (hb'ρ' : dist b' c ≤ ρ') (hρ : ρ ^ 2 ≤ 8)
    (hρ' : ρ' ^ 2 ≤ 8) (hsep : 2 ≤ dist b b') : ⟪dir c b, dir c b'⟫ ≤ sepCos ρ ρ' := by
  rw [dist_eq_norm] at hb hb' hbρ hb'ρ' hsep
  have hinner : ⟪dir c b, dir c b'⟫ = ⟪b - c, b' - c⟫ / (‖b - c‖ * ‖b' - c‖) := by
    rw [dir, dir, real_inner_smul_left, real_inner_smul_right]
    field_simp
  rw [hinner]
  refine sepCos_pair_bound hb hb' hbρ hb'ρ' hρ hρ' ?_
  have hexp := norm_sub_sq_real (b - c) (b' - c)
  rw [sub_sub_sub_cancel_right] at hexp
  nlinarith

/-! ### Norm classes -/

/-- The norm class of `lem:norm-classes`: `0` below `L₂`, `1` on `[L₂, L₃)`, `2` from `L₃`. -/
def normClass (B : Block) (r : ℝ) : Fin 3 :=
  if r < (B.L2 : ℝ) then 0 else if r < (B.L3 : ℝ) then 1 else 2

theorem normClass_eq_zero_iff (B : Block) (r : ℝ) : normClass B r = 0 ↔ r < (B.L2 : ℝ) := by
  unfold normClass
  split_ifs with h1 h2 <;> simp_all

theorem normClass_lt_two_iff (B : Block) (hL23 : (B.L2 : ℝ) ≤ B.L3) (r : ℝ) :
    (normClass B r = 0 ∨ normClass B r = 1) ↔ r < (B.L3 : ℝ) := by
  unfold normClass
  split_ifs with h1 h2
  · exact ⟨fun _ => lt_of_lt_of_le h1 hL23, fun _ => Or.inl rfl⟩
  · exact ⟨fun _ => h2, fun _ => Or.inr rfl⟩
  · exact ⟨fun h => by rcases h with h | h <;> exact absurd h (by decide), fun h => absurd h h2⟩

/-- A point of norm `r < 2√2` has norm at most the radius `ρ` of its class. -/
theorem le_rho_normClass (B : Block) {r : ℝ} (hr : r < 2 * Real.sqrt 2) :
    r ≤ B.rho (normClass B r) := by
  unfold normClass Block.rho
  split_ifs with h1 h2 <;> simp <;> linarith

/-- Every class radius is at most `2√2`, so its square is at most `8`. -/
theorem rho_sq_le_eight (B : Block) (hL2 : 0 ≤ (B.L2 : ℝ)) (hL23 : (B.L2 : ℝ) ≤ B.L3)
    (hL3 : (B.L3 : ℝ) ≤ 2 * Real.sqrt 2) (i : Fin 3) : B.rho i ^ 2 ≤ 8 := by
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← h8]
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  fin_cases i
  · change (B.L2 : ℝ) ^ 2 ≤ _
    exact pow_le_pow_left₀ hL2 (hL23.trans hL3) 2
  · change (B.L3 : ℝ) ^ 2 ≤ _
    exact pow_le_pow_left₀ (hL2.trans hL23) hL3 2
  · exact le_rfl

/-! ### The census class of an admissible list -/

/-- **`lem:norm-classes`** for one block: if the block's thresholds satisfy
`0 < L₁`, `0 ≤ L₂ ≤ L₃ ≤ 2√2`, and the admissible list `Q` has `L_Q ≥ L₁`, then `E_Q` lies in the
census class of the block and of the counts of `Q` per norm class. -/
theorem dirs_mem_censusClass (B : Block) (hL1 : 0 < (B.L1 : ℝ)) (hL2 : 0 ≤ (B.L2 : ℝ))
    (hL23 : (B.L2 : ℝ) ≤ B.L3) (hL3 : (B.L3 : ℝ) ≤ 2 * Real.sqrt 2) {c : E 5}
    {Q : Finset (E 5)} (hQ : IsAdmissibleList c Q) (hne : Q.Nonempty)
    (hlo : (B.L1 : ℝ) ≤ listL c Q) :
    dirs c Q ∈ censusClass B (fun a => (Q.filter fun b => normClass B (dist b c) = a).card) := by
  classical
  have hinj := dir_injOn_of_admissible hQ
  set τ : E 5 → Fin 3 :=
    fun η => normClass B (dist (Function.invFunOn (dir c) (Q : Set (E 5)) η) c) with hτ
  have key : ∀ b ∈ Q, τ (dir c b) = normClass B (dist b c) := by
    intro b hb
    simp only [hτ]
    rw [hinj.leftInvOn_invFunOn (Finset.mem_coe.2 hb)]
  refine ⟨norm_dir_of_admissible hQ, τ, ?_, ?_, ?_⟩
  · intro a
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    congr 1
    exact Finset.filter_congr fun b hb => by rw [key b hb]
  · intro η hη η' hη' hne'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hη'
    have hbb' : b ≠ b' := fun h => hne' (h ▸ rfl)
    rw [key b hb, key b' hb']
    exact inner_dir_le_sepCos (hQ.norm_ge b hb) (hQ.norm_ge b' hb')
      (le_rho_normClass B (hQ.norm_lt b hb)) (le_rho_normClass B (hQ.norm_lt b' hb'))
      (rho_sq_le_eight B hL2 hL23 hL3 _) (rho_sq_le_eight B hL2 hL23 hL3 _)
      (hQ.sep b hb b' hb' hbb')
  · exact (hQ.hole_of_nonempty hne).trans (tHole_anti hL1 hlo)

/-! ### The block choice -/

private lemma aux_twelve_fifths_le : (12 / 5 : ℝ) ≤ 2 * Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- **The three blocks of `rem:class-count` cover `[2, L₀(k))`** for `6 ≤ k ≤ 11`: `L < 2.04`
falls in `(2, 2.04, 2.20)`; `L ∈ [2.04, 2.10)` forces `k ≤ 9` (else `L₀(k) = 2.04`) and falls in
`(2.04, 2.10, 2.20)`; `L ∈ [2.10, 2.20)` forces `k = 6` (else `L₀(k) ≤ 2.1`) and falls in
`(2.10, 2.20, 2.40)`. Each block has `0 < L₁` and `L₂ ≤ L₃ ≤ 2√2`. -/
theorem blocks_cover {k : ℕ} (hk : 6 ≤ k) {L : ℝ} (h2 : 2 ≤ L) (hL : L < L0five k) :
    ∃ B : Block, (B = blockW ∨ (B = blockB3a ∧ k ≤ 9) ∨ (B = blockB3b ∧ k = 6)) ∧
      (B.L1 : ℝ) ≤ L ∧ L < (B.L2 : ℝ) ∧ 0 < (B.L1 : ℝ) ∧ 0 ≤ (B.L2 : ℝ) ∧
      (B.L2 : ℝ) ≤ B.L3 ∧ (B.L3 : ℝ) ≤ 2 * Real.sqrt 2 := by
  have h125 := aux_twelve_fifths_le
  by_cases hW : L < 51 / 25
  · refine ⟨blockW, Or.inl rfl, ?_⟩
    simp only [blockW]; push_cast
    exact ⟨h2, hW, by norm_num, by norm_num, by norm_num, by linarith⟩
  by_cases ha : L < 21 / 10
  · have hk9 : k ≤ 9 := by
      by_contra h
      simp only [L0five, show ¬ k ≤ 6 by omega, show ¬ k ≤ 9 by omega, ↓reduceIte] at hL
      norm_num at hL
      linarith
    refine ⟨blockB3a, Or.inr (Or.inl ⟨rfl, hk9⟩), ?_⟩
    simp only [blockB3a]; push_cast
    exact ⟨by linarith, ha, by norm_num, by norm_num, by norm_num, by linarith⟩
  · have hk6 : k = 6 := by
      by_contra h
      simp only [L0five, show ¬ k ≤ 6 by omega, ↓reduceIte] at hL
      split_ifs at hL
      · norm_num at hL; linarith
      · norm_num at hL; linarith
    refine ⟨blockB3b, Or.inr (Or.inr ⟨rfl, hk6⟩), ?_⟩
    simp only [blockB3b]; push_cast
    subst hk6
    simp only [L0five, show (6 : ℕ) ≤ 6 by norm_num, ↓reduceIte] at hL
    exact ⟨by linarith, by norm_num at hL ⊢; linarith, by norm_num, by norm_num, by norm_num,
      h125⟩

/-! ### The census class of a list -/

/-- **From an admissible list to its census class** (`lem:norm-classes`, `lem:ds` (c),
`rem:class-count`). An admissible list `Q` about `c ∈ ℝ⁵` with `|Q| = k`, `6 ≤ k ≤ 11` and
`L_Q < L₀(k)` lies in a block `B` of `rem:class-count` admitting `k`, with `L_Q ∈ [L₁, L₂)`;
`cnt 0`, `cnt 1`, `cnt 2` count the points of `Q` with norm in `[L₁, L₂)`, `[L₂, L₃)`,
`[L₃, 2√2)`, with `cnt 0 ≥ 1` and sum `k`; and `E_Q ∈ censusClass B cnt`.

The triples `(B, k, cnt)` the conclusion can produce are exactly the `402` classes of
`rem:class-count` (`classTriples_length`). -/
theorem census_class_of_list {k : ℕ} (hk : 6 ≤ k) (hk' : k ≤ 11) (c : E 5) (Q : Finset (E 5))
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = k) (hL : listL c Q < L0five k) :
    ∃ B : Block, ∃ cnt : Fin 3 → ℕ,
      (B = blockW ∨ (B = blockB3a ∧ k ≤ 9) ∨ (B = blockB3b ∧ k = 6)) ∧
      1 ≤ cnt 0 ∧ cnt 0 + cnt 1 + cnt 2 = k ∧
      (B.L1 : ℝ) ≤ listL c Q ∧ listL c Q < B.L2 ∧
      (∀ b ∈ Q, (B.L1 : ℝ) ≤ dist b c) ∧
      (Q.filter fun b => dist b c < B.L2).card = cnt 0 ∧
      (Q.filter fun b => dist b c < B.L3).card = cnt 0 + cnt 1 ∧
      dirs c Q ∈ censusClass B cnt := by
  classical
  have _ := hk'
  have hne : Q.Nonempty := by rw [← Finset.card_pos, hcard]; omega
  obtain ⟨B, hB, hlo, hhi, hL1, hL2, hL23, hL3⟩ :=
    blocks_cover hk (hQ.two_le_listL hne) hL
  have hmem := dirs_mem_censusClass B hL1 hL2 hL23 hL3 hQ hne hlo
  set cnt : Fin 3 → ℕ := fun a => (Q.filter fun b => normClass B (dist b c) = a).card with hcnt
  refine ⟨B, cnt, hB, ?_, ?_, hlo, hhi, fun b hb => hlo.trans (listL_le hb), ?_, ?_, hmem⟩
  · obtain ⟨b, hb, hbeq⟩ := exists_listL_eq (c := c) hne
    refine Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, ?_⟩⟩
    rw [normClass_eq_zero_iff, hbeq]; exact hhi
  · rw [← card_of_mem_censusClass hmem, card_dirs_of_admissible hQ, hcard]
  · simp only [hcnt]
    congr 1
    exact Finset.filter_congr fun b _ => (normClass_eq_zero_iff B _).symm
  · simp only [hcnt]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun b _ h0 h1 => by
      rw [h0] at h1; exact absurd h1 (by decide)), ← Finset.filter_or]
    congr 1
    exact Finset.filter_congr fun b _ => (normClass_lt_two_iff B hL23 _).symm

/-! ### The class count of `rem:class-count` -/

/-- The `(block, k)` pairs of `rem:class-count`, with block index `0` for `(2, 2.04, 2.20)`,
`1` for `(2.04, 2.10, 2.20)` and `2` for `(2.10, 2.20, 2.40)`: the disjunction of
`census_class_of_list` with `6 ≤ k ≤ 11`. -/
def blockAdmits (i k : ℕ) : Bool :=
  6 ≤ k && k ≤ 11 && (i == 0 || (i == 1 && k ≤ 9) || (i == 2 && k == 6))

/-- The census classes `(block, k, cnt 0, cnt 1, cnt 2)`: the block admits `k`, `cnt 0 ≥ 1`, and
the counts sum to `k`. -/
def classTriples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun i => (List.range 12).flatMap fun k =>
    (List.range 12).flatMap fun c0 => (List.range 12).filterMap fun c1 =>
      if blockAdmits i k && 1 ≤ c0 && c0 + c1 ≤ k then some (i, k, c0, c1, k - c0 - c1) else none

/-- **`rem:class-count`**: `251 + 130 + 21 = 402` census classes. -/
theorem classTriples_length : classTriples.length = 402 := by decide +kernel

/-- info: 402 -/
#guard_msgs in
#eval classTriples.length

end Sausage.Census
