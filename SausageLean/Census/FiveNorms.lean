import SausageLean.Census.RowSem
import SausageLean.Census.Classes
import SausageLean.Small.Layer

/-!
# `lem:five-norms` from the census rows

`lem:five-norms` (d = 5, `6 ≤ k ≤ 11`, `L_Q < L₀(k)`, `𝔐(Q) ≥ 1.0·10⁻⁴`) is assembled from one row
bound per census class (`rem:class-count`, 402 classes):

* `census_class_of_list` (`lem:norm-classes`, `lem:ds` (c)) puts `E_Q` in the census class of its
  block and norm-class counts, with the norms and the near-list counts the row bound needs;
* a row delivers `RowBoundFor B cnt`: `(1 + 5·10⁻⁵) T₅ ≤ ∫ w_Q dω` for every admissible list of its
  class (`prop:norm-kernel` (c), `lem:dp-sound`, the floors of `lem:contraction-bound`);
  `CRow.rowBoundFor` derives it from the row's semantic bundle and floors;
* `Mcap_eq_integral_wList` with `K₅ = 16/15`, `T₅ = 15/8` and `θ ≥ 0` turns the integral bound into
  `𝔐(Q) ≥ 2·5·10⁻⁵`.

`five_norms_of_rows` takes the 402 row bounds as one hypothesis over `classTriples`; the generated
dispatch supplies it.
-/

open MeasureTheory Real

noncomputable section

namespace Sausage.Census

/-- The block of index `i`: `0 ↦ W`, `1 ↦ B3a`, `2 ↦ B3b` (the order of `classTriples`). -/
def blockOf : ℕ → Block
  | 0 => blockW
  | 1 => blockB3a
  | _ => blockB3b

/-- What a census row delivers for its class `(B, cnt)`: the integral bound for every admissible
list in the class, given the norm facts of `lem:norm-classes`. -/
def RowBoundFor (B : Block) (cnt : Fin 3 → ℕ) : Prop :=
  ∀ (c : E 5) (Q : Finset (E 5)), IsAdmissibleList c Q → dirs c Q ∈ censusClass B cnt →
    (∀ b ∈ Q, ((B.L1 : ℚ) : ℝ) ≤ dist b c) →
    (Q.filter fun b => dist b c < ((B.L2 : ℚ) : ℝ)).card = cnt 0 →
    (Q.filter fun b => dist b c < ((B.L3 : ℚ) : ℝ)).card = cnt 0 + cnt 1 →
    (1 + 5 / 100000) * T 5 ≤ ∫ u, wList c Q (u : E 5) ∂(omega 5)

namespace RowChk.CRow

/-- **A row's bound for its class.** The row literal names the block and counts (`hB`, `hcnt`),
its `L₁` is the block's, and its near-list bound `k^<` covers the points of norm below its `L₀`:
`L₀ = L₂` with `k^< ≥ cnt 0`, `L₀ = L₃` with `k^< ≥ cnt 0 + cnt 1`, or `L₀ ≤ L₁` (the plain kernel,
where no point lies below `L₀`). -/
theorem rowBoundFor {R : CRow} {C : Small.DP.DPCertBar} (hb : R.Bundle C) (hfl : R.FloorsOk)
    {B : Block} {cnt : Fin 3 → ℕ} (hB : R.blk.toBlock = B) (hcnt : R.cntF = cnt)
    (hL1 : R.L1 = ((B.L1 : ℚ) : ℝ))
    (hk : (2 * R.cR = ((B.L2 : ℚ) : ℝ) ∧ cnt 0 ≤ R.kless) ∨
      (2 * R.cR = ((B.L3 : ℚ) : ℝ) ∧ cnt 0 + cnt 1 ≤ R.kless) ∨ 2 * R.cR ≤ ((B.L1 : ℚ) : ℝ)) :
    RowBoundFor B cnt := by
  intro c Q hQ hcls hnorm h0 h01
  have hQc : ∀ b ∈ Q, b ≠ c := by
    intro b hb' hbc
    have := hQ.norm_ge b hb'
    rw [hbc, dist_self] at this
    norm_num at this
  have hcls' : dirs c Q ∈ R.cls := by
    unfold CRow.cls
    rw [hB, hcnt]
    exact hcls
  refine census_list_bound_of_bundle hb hfl c Q hQc hcls' (fun b hb' => hL1 ▸ hnorm b hb') ?_
  rcases hk with ⟨he, hle⟩ | ⟨he, hle⟩ | hle
  · rw [he, h0]; exact hle
  · rw [he, h01]; exact hle
  · have : (Q.filter fun b => dist b c < 2 * R.cR) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro b hb'
      have := hnorm b hb'
      linarith
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

/-- The grid table of a row from its bundle. -/
theorem cbarOk_of_bundle {R : CRow} {C : Small.DP.DPCertBar} (hb : R.Bundle C) : R.CbarOk :=
  cbarOk_of_chk (shape_of (parts hb.1).1) hb.2.1

/-- A row's `2 c = L₀` from its rational literal. -/
theorem two_cR_eq {R : CRow} {q : ℚ} (hd : 0 < R.L0d) (h : ((R.L0n : ℚ) / R.L0d) = q) :
    2 * R.cR = ((q : ℚ) : ℝ) := by
  unfold CRow.cR
  rw [← h]
  push_cast
  have : (R.L0d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- A row's `L₁` from its rational literal. -/
theorem L1_eq {R : CRow} {q : ℚ} (h : ((R.blk.n1 : ℚ) / R.blk.d1) = q) : R.L1 = ((q : ℚ) : ℝ) := by
  unfold CRow.L1
  rw [← h]
  push_cast
  rfl

end RowChk.CRow

/-- A block literal names a block when its three rationals are the block's. -/
theorem BlockLit.toBlock_eq {B : Chk.BlockLit} {X : Block} (h1 : ((B.n1 : ℚ) / B.d1) = X.L1)
    (h2 : ((B.n2 : ℚ) / B.d2) = X.L2) (h3 : ((B.n3 : ℚ) / B.d3) = X.L3) : B.toBlock = X := by
  cases X
  simp only [Chk.BlockLit.toBlock] at *
  rw [h1, h2, h3]

theorem K_five' : K 5 = 16 / 15 := by
  have hT := T_five
  unfold T at hT
  have hK : K 5 ≠ 0 := by
    intro h; rw [h, div_zero] at hT; norm_num at hT
  field_simp at hT
  linarith

/-- **The last step of `lem:five-norms`**: `𝔐(Q) = K₅ ∫ w_Q + (2 − K₅)θ − 2`, `K₅ T₅ = 2`,
`2 − K₅ > 0` and `θ ≥ 0`, so `(1 + ε)T₅ ≤ ∫ w_Q` gives `𝔐(Q) ≥ 2ε` with `ε = 5·10⁻⁵`. -/
theorem mcap_of_bound {c : E 5} {Q : Finset (E 5)}
    (h : (1 + 5 / 100000) * T 5 ≤ ∫ u, wList c Q (u : E 5) ∂(omega 5)) :
    (0.0001 : ℝ) ≤ Mcap 5 c Q := by
  rw [Mcap_eq_integral_wList (by norm_num), K_five']
  rw [T_five] at h
  have hθ : 0 ≤ thetaCode (dirs c Q) := measureReal_nonneg
  nlinarith

/-- Every class `lem:norm-classes` can produce is in `classTriples`. -/
theorem mem_classTriples {i k a b c : ℕ} (hi : i < 3) (hk : 6 ≤ k) (hk' : k ≤ 11)
    (hadm : blockAdmits i k = true) (ha : 1 ≤ a) (hs : a + b + c = k) :
    (i, k, a, b, c) ∈ classTriples := by
  unfold classTriples
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨i, hi, k, by omega, a, by omega, b, by omega, ?_⟩
  split_ifs with hc
  · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  · exact absurd (by simp [hadm, ha]; omega) hc

/-- **`lem:five-norms` from the 402 row bounds.** -/
theorem five_norms_of_rows
    (hrows : ∀ e ∈ classTriples, RowBoundFor (blockOf e.1) ![e.2.2.1, e.2.2.2.1, e.2.2.2.2])
    {k : ℕ} (hk : 6 ≤ k) (hk' : k ≤ 11) (c : E 5) (Q : Finset (E 5))
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = k) (hL : listL c Q < L0five k) :
    (0.0001 : ℝ) ≤ Mcap 5 c Q := by
  obtain ⟨B, cnt, hB, h1, hsum, -, -, hnorm, hc0, hc01, hcls⟩ :=
    census_class_of_list hk hk' c Q hQ hcard hL
  apply mcap_of_bound
  have hcnt : ![cnt 0, cnt 1, cnt 2] = cnt := by
    funext j; fin_cases j <;> rfl
  have key : ∀ i, i < 3 → blockOf i = B → blockAdmits i k = true →
      (1 + 5 / 100000) * T 5 ≤ ∫ u, wList c Q (u : E 5) ∂(omega 5) := by
    intro i hi hBi hadm
    have hm := mem_classTriples hi hk hk' hadm h1 hsum
    have := hrows _ hm
    simp only at this
    rw [hcnt, hBi] at this
    exact this c Q hQ hcls hnorm hc0 hc01
  rcases hB with rfl | ⟨rfl, hk9⟩ | ⟨rfl, hk6⟩
  · exact key 0 (by norm_num) rfl (by simp [blockAdmits]; omega)
  · exact key 1 (by norm_num) rfl (by simp [blockAdmits]; omega)
  · exact key 2 (by norm_num) rfl (by simp [blockAdmits]; omega)

end Sausage.Census
