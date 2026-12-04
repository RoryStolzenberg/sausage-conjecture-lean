import SausageLean.Small.DPRowBar

/-!
# Two row gates as one pass over the lists

`RowLit.deltaCheck` and `RowLit.bandsMatchBar` read the row's lists by INDEX (`getD`, `l[i]?`). A
kernel-evaluated index lookup walks the list from its head, so checking all `n` bands costs `≈ n²/2`
reduction steps, and the kernel keeps every intermediate term of one declaration in its caches.
At `n ≈ 950` bands one declaration of either gate takes 8–15 GB; at `n ≈ 3 700` it grows
sixteen-fold and does not fit in memory. This file restates both gates as ONE pass over the lists,
`n` steps, and proves that a pass implies the indexed gate. Nothing about the gates changes: the
indexed gates are still what `row_bound_bar` consumes.

* `tvAcc`: the sum `Σ_{i < m} |b_i − b_{i+1}| g_{i+1}` of `tvSumIdx`, accumulated along the lists;
  `deltaCheck_of_acc` gives `deltaCheck`.
* `bmbWalk`: `bandsMatchBarAt` at every band, walking the five lists together;
  `bandsMatchBar_of_walk` gives `bandsMatchBar`.
-/

namespace Sausage.Small.DP

open Sausage Sausage.Cert Sausage.Cert.DI

/-! ### `deltaCheck` -/

/-- One term of `tvSumIdx`: `|b_j − b_{j+1}| g_{j+1}`. -/
def tvTerm (bL gL : List Int) (j : ℕ) : Int :=
  |bL.getD j 0 - bL.getD (j + 1) 0| * gL.getD (j + 1) 0

theorem tvSumIdx_eq_sum (bL gL : List Int) (m : ℕ) :
    RowLit.tvSumIdx bL gL m = ∑ j ∈ Finset.range m, tvTerm bL gL j := by
  induction m with
  | zero => simp [RowLit.tvSumIdx]
  | succ m ih => rw [RowLit.tvSumIdx, ih, Finset.sum_range_succ, tvTerm]

/-- `acc + Σ_{i < m} |b_i − b_{i+1}| g_{i+1}`, one step per band along the two lists. -/
def tvAcc : List Int → List Int → ℕ → Int → Int
  | b0 :: b1 :: bs, _ :: g1 :: gs, m + 1, acc =>
      tvAcc (b1 :: bs) (g1 :: gs) m (acc + |b0 - b1| * g1)
  | _, _, _, acc => acc

theorem tvAcc_eq : ∀ (m : ℕ) (bL gL : List Int) (acc : Int), m + 1 ≤ bL.length →
    m + 1 ≤ gL.length → tvAcc bL gL m acc = acc + ∑ j ∈ Finset.range m, tvTerm bL gL j := by
  intro m
  induction m with
  | zero =>
    intro bL gL acc _ _
    cases bL <;> cases gL <;> simp [tvAcc]
  | succ m ih =>
    intro bL gL acc hb hg
    match bL, gL, hb, hg with
    | b0 :: b1 :: bs, g0 :: g1 :: gs, hb, hg =>
      simp only [List.length_cons] at hb hg
      rw [tvAcc, ih (b1 :: bs) (g1 :: gs) _ (by simp; omega) (by simp; omega),
        Finset.sum_range_succ']
      have hshift : ∀ j, tvTerm (b0 :: b1 :: bs) (g0 :: g1 :: gs) (j + 1) =
          tvTerm (b1 :: bs) (g1 :: gs) j := by
        intro j; simp [tvTerm]
      simp only [hshift]
      simp [tvTerm]
      ring

/-- `deltaCheck` from the lengths and ONE pass of `tvAcc` (instead of `n` indexed lookups). -/
theorem deltaCheck_of_acc {F : FamLit} {R : RowLit} (h1 : decide (F.bL.length = F.n) = true)
    (h2 : decide (R.gL.length = F.n + 1) = true) (h3 : decide (1 ≤ F.n) = true)
    (h4 : ile (2 * |F.bL.getD 0 0| * R.gL.getD 0 0 + tvAcc F.bL R.gL (F.n - 1) 0)
      (R.deltaHi * twoPow PP) = true) :
    R.deltaCheck F = true := by
  simp only [decide_eq_true_eq] at h1 h2 h3
  rw [tvAcc_eq _ _ _ _ (by omega) (by omega), zero_add, ← tvSumIdx_eq_sum] at h4
  unfold RowLit.deltaCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h1, h2⟩, h4⟩

/-! ### `bandsMatchBar` -/

/-- The test of `bandsMatchBarAt` on band `i`, given its entries. -/
def bmbAt (itheta : ℕ) (B : BandBar) (m : ℕ) (b : Int) (a M i : ℕ) : Bool :=
  decide (B.b = b) && decide (B.m = m) && decide (B.a = a) && decide (M - m ≤ B.c) &&
    decide (B.inD = decide (itheta ≤ i))

/-- `bmbAt` on every band, from band `i` on, walking the bands and the four data lists together.
A data list that runs out before the bands FAILS (as `opt` does). -/
def bmbWalk (itheta : ℕ) : ℕ → List BandBar → List ℕ → List Int → List ℕ → List ℕ → Bool
  | _, [], _, _, _, _ => true
  | i, B :: Bs, m :: ms, b :: bs, a :: as, M :: Ms =>
      bmbAt itheta B m b a M i && bmbWalk itheta (i + 1) Bs ms bs as Ms
  | _, _ :: _, _, _, _, _ => false

theorem bmbWalk_sound (itheta : ℕ) : ∀ (Bs : List BandBar) (i : ℕ) (ms : List ℕ) (bs : List Int)
    (as Ms : List ℕ), bmbWalk itheta i Bs ms bs as Ms = true → ∀ j < Bs.length,
    (opt Bs[j]? fun B => opt ms[j]? fun m => opt bs[j]? fun b => opt as[j]? fun a =>
      opt Ms[j]? fun M => bmbAt itheta B m b a M (i + j)) = true := by
  intro Bs
  induction Bs with
  | nil => intro i ms bs as Ms _ j hj; simp at hj
  | cons B Bs ih =>
    intro i ms bs as Ms h j hj
    match ms, bs, as, Ms, h with
    | m :: ms, b :: bs, a :: as, M :: Ms, h =>
      simp only [bmbWalk, Bool.and_eq_true] at h
      cases j with
      | zero => simpa [opt] using h.1
      | succ j =>
        have := ih (i + 1) ms bs as Ms h.2 j (by simpa using hj)
        simpa [show i + (j + 1) = i + 1 + j by omega] using this
    | [], _, _, _, h => simp [bmbWalk] at h
    | _ :: _, [], _, _, h => simp [bmbWalk] at h
    | _ :: _, _ :: _, [], _, h => simp [bmbWalk] at h
    | _ :: _, _ :: _, _ :: _, [], h => simp [bmbWalk] at h

/-- `bandsMatchBar` from its scalar tests and ONE pass of `bmbWalk` (instead of `n` indexed
lookups in each of five lists). -/
theorem bandsMatchBar_of_walk {F : FamLit} {R : RowLit} {C : DPCertBar}
    (h1 : decide (C.p = PP) = true) (h2 : decide (C.J = F.J) = true)
    (h3 : decide (C.js = R.js) = true) (h4 : decide (C.s = R.k * F.sInt) = true)
    (h5 : decide (C.deltaHi = R.deltaHi) = true) (h6 : decide (C.target = R.target) = true)
    (h7 : decide (C.lastInD = decide (F.itheta ≤ F.n)) = true)
    (h8 : decide (C.bands.length = F.n) = true)
    (h9 : bmbWalk F.itheta 0 C.bands F.nodes F.bL R.aL R.ML = true) :
    R.bandsMatchBar F C = true := by
  have hall : allIdx (RowLit.bandsMatchBarAt F R C) F.n = true := by
    unfold allIdx
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    have hlen : C.bands.length = F.n := of_decide_eq_true h8
    have := bmbWalk_sound F.itheta C.bands 0 F.nodes F.bL R.aL R.ML h9 i (by omega)
    simpa [RowLit.bandsMatchBarAt, bmbAt] using this
  unfold RowLit.bandsMatchBar
  rw [h1, h2, h3, h4, h5, h6, h7, h8, hall]
  rfl

/-! ### Smoke tests (rule 19): the walks agree with the indexed forms, and can fail -/

example : tvAcc [3, 1, 4, 1] [0, 2, 5, 7] 3 0 = RowLit.tvSumIdx [3, 1, 4, 1] [0, 2, 5, 7] 3 := by
  decide
example : tvAcc [3, 1, 4, 1] [0, 2, 5, 7] 3 0 = 40 := by decide
example : bmbWalk 1 0 [⟨2, 0, [], [], 0, 5, false⟩, ⟨7, 3, [], [], 1, 2, true⟩] [0, 3, 9] [2, 7]
    [0, 1] [4, 5] = true := by decide
example : bmbWalk 1 0 [⟨2, 0, [], [], 0, 5, false⟩, ⟨7, 3, [], [], 1, 2, false⟩] [0, 3, 9] [2, 7]
    [0, 1] [4, 5] = false := by decide
example : bmbWalk 1 0 [⟨2, 0, [], [], 0, 5, false⟩, ⟨7, 3, [], [], 1, 2, true⟩] [0, 3, 9] [2, 7]
    [0] [4, 5] = false := by decide

end Sausage.Small.DP
