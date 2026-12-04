import SausageLean.Census.RowChk

/-!
# Assembling `rowSemChk` from chunk theorems

A certificate module proves the three parts of `rowSemChk` separately: `headOk`, the bands in
chunks (`bandChunkOk`), and the segment in chunks (`segChunk`) from shipped accumulators. These lemmas
put the parts together; they are statements about the Boolean checks only.
-/

namespace Sausage.Census.RowChk

/-- `bget` is `l[i]?`. -/
theorem bget_blocks {α : Type} :
    ∀ (fuel : ℕ) (l : List α) (i : ℕ), l.length ≤ 64 * fuel →
      ((blocks fuel l)[i / 64]?).bind (fun bl => bl[i % 64]?) = l[i]? := by
  intro fuel
  induction fuel with
  | zero =>
    intro l i hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [blocks]
  | succ fuel ih =>
    intro l i hl
    cases l with
    | nil => simp [blocks]
    | cons x xs =>
      simp only [blocks]
      by_cases hi : i < 64
      · rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
        simp only [List.getElem?_cons_zero, Option.bind_some]
        rw [List.getElem?_take]
        simp [hi]
      · push_neg at hi
        have e1 : i / 64 = (i - 64) / 64 + 1 := by omega
        have e2 : i % 64 = (i - 64) % 64 := by omega
        rw [e1, e2, List.getElem?_cons_succ, ih _ _ (by simp [List.length_drop] at hl ⊢; omega),
          List.getElem?_drop]
        congr 1
        omega

theorem bget_eq {α : Type} (l : List α) (i : ℕ) : bget l i = l[i]? :=
  bget_blocks l.length l i (by omega)

namespace CRow

open Sausage.Small.DP

theorem tvSum_cons (b0 : Int) (bs : List Int) (g0 : Int) (gs : List Int) :
    ∀ k : ℕ, tvSum (b0 :: bs) (g0 :: gs) (k + 1) =
      |b0 - bs.getD 0 0| * gs.getD 0 0 + tvSum bs gs k := by
  intro k
  induction k with
  | zero => simp [tvSum]
  | succ k ih =>
    rw [tvSum, ih, tvSum]
    simp only [List.getD_cons_succ]
    ring

/-- `tvGo` is `tvSum` over all consecutive pairs. -/
theorem tvGo_eq : ∀ (bL gL : List Int), bL.length ≤ gL.length →
    tvGo bL gL = tvSum bL gL (bL.length - 1) := by
  intro bL
  induction bL with
  | nil => intro gL _; cases gL <;> simp [tvGo, tvSum]
  | cons b0 bs ih =>
    intro gL hl
    cases bs with
    | nil => cases gL <;> simp [tvGo, tvSum]
    | cons b1 bs' =>
      cases gL with
      | nil => simp at hl
      | cons g0 gs =>
        cases gs with
        | nil => simp at hl
        | cons g1 gs' =>
          simp only [tvGo]
          rw [ih (g1 :: gs') (by simp at hl ⊢; omega)]
          simp only [List.length_cons, Nat.add_sub_cancel]
          rw [tvSum_cons]
          simp

/-- `matchGo` gives the positional facts. -/
theorem matchGo_facts : ∀ (Bs : List BandBar) (ms : List Nat) (bs : List Int) (as cs : List Nat)
    (ds : List Bool), matchGo Bs ms bs as cs ds = true →
    ∀ i < Bs.length, ∃ B, Bs[i]? = some B ∧ ms[i]? = some B.m ∧ bs[i]? = some B.b ∧
      as[i]? = some B.a ∧ cs[i]? = some B.c ∧ ds[i]? = some B.inD := by
  intro Bs
  induction Bs with
  | nil => intro _ _ _ _ _ _ i hi; simp at hi
  | cons B Bs ih =>
    intro ms bs as cs ds h i hi
    match ms, bs, as, cs, ds, h with
    | m :: ms, b :: bs, a :: as, c :: cs, d :: ds, h =>
      simp only [matchGo, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, hr⟩ := h
      cases i with
      | zero => exact ⟨B, rfl, by simp [e2], by simp [e1], by simp [e3], by simp [e4], by simp [e5]⟩
      | succ i =>
        obtain ⟨B', h1, h2, h3, h4, h5, h6⟩ := ih ms bs as cs ds hr i (by simp at hi; omega)
        exact ⟨B', by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
          by simpa using h5, by simpa using h6⟩
    | [], _, _, _, _, h => simp [matchGo] at h
    | _ :: _, [], _, _, _, h => simp [matchGo] at h
    | _ :: _, _ :: _, [], _, _, h => simp [matchGo] at h
    | _ :: _, _ :: _, _ :: _, [], _, h => simp [matchGo] at h
    | _ :: _, _ :: _, _ :: _, _ :: _, [], h => simp [matchGo] at h

end CRow

end Sausage.Census.RowChk

namespace Sausage.Census.RowChk.CRow

open Sausage.Cert Sausage.Cert.DI Sausage.Census.Chk

variable {R : CRow}

theorem optB_some {α : Type} (x : α) (f : α → Bool) : optB (some x) f = f x := rfl

theorem rowSemChk_of (hh : R.headOk = true) (hb : allIdxB R.bandCheckAt R.n = true)
    (hs : R.sOk = true) : R.rowSemChk = true := by
  unfold rowSemChk; rw [hh, hb, hs]; rfl

/-- The bands from chunks `[w B, w B + min B (n − w B))`, `w < W`, `n ≤ W B`. -/
theorem bands_of_chunks {B W : ℕ} (hB : 1 ≤ B) (hcov : R.n ≤ W * B)
    (hch : ∀ w < W, R.bandChunkOk (w * B) (min B (R.n - w * B)) = true) :
    allIdxB R.bandCheckAt R.n = true := by
  unfold allIdxB
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hw : i / B < W := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have h := hch (i / B) hw
  unfold bandChunkOk at h
  rw [List.all_eq_true] at h
  apply h
  rw [List.mem_range'_1]
  have h1 := Nat.div_mul_le_self i B
  have h2 : i < i / B * B + B := by
    have := Nat.lt_div_mul_add (a := i) (b := B) (by omega); omega
  constructor
  · exact h1
  · have : i - i / B * B < R.n - i / B * B := by omega
    omega

theorem segGo_succ {m0 B cnt w : ℕ} {acc : DI} :
    R.segGo m0 B (cnt + 1) w acc = (R.segChunk m0 B w acc).bind fun a => R.segGo m0 B cnt (w + 1) a :=
  rfl

/-- `segGo` from chunk facts with shipped accumulators `accs[w] ↦ accs[w + 1]`. -/
theorem segGo_of_chunks {m0 B : ℕ} (accs : List DI) :
    ∀ (cnt w : ℕ) (a : DI), accs[w]? = some a →
      (∀ v, w ≤ v → v < w + cnt → ∃ b b', accs[v]? = some b ∧ accs[v + 1]? = some b' ∧
        R.segChunk m0 B v b = some b') →
      ∃ t, accs[w + cnt]? = some t ∧ R.segGo m0 B cnt w a = some t := by
  intro cnt
  induction cnt with
  | zero => intro w a ha _; exact ⟨a, by simpa using ha, rfl⟩
  | succ cnt ih =>
    intro w a ha hch
    obtain ⟨b, b', hb, hb', hc⟩ := hch w le_rfl (by omega)
    rw [ha] at hb
    obtain rfl := Option.some.inj hb
    obtain ⟨t, ht, hg⟩ := ih (w + 1) b' hb' fun v h1 h2 => hch v (by omega) (by omega)
    refine ⟨t, by rw [show w + (cnt + 1) = w + 1 + cnt by omega]; exact ht, ?_⟩
    rw [segGo_succ, hc]
    simpa using hg

/-- `sOk` from the 8 chunk theorems of 512 panels with shipped accumulators. -/
theorem sOk_of_chunks {m0 : ℕ} (hm : R.nodes[0]? = some m0) (accs : List DI)
    (h0 : accs[0]? = some ⟨0, 0⟩)
    (hch : ∀ w < 8, ∃ a a', accs[w]? = some a ∧ accs[w + 1]? = some a' ∧
      R.segChunk m0 512 w a = some a')
    (hfin : ∃ t, accs[8]? = some t ∧ ile (R.sL * twoPow 8) (mul PK (ofInt PK R.k) t).lo = true) :
    R.sOk = true := by
  obtain ⟨t, ht, hg⟩ := segGo_of_chunks accs 8 0 ⟨0, 0⟩ h0 fun v _ h2 => hch v (by omega)
  obtain ⟨t', ht', hle⟩ := hfin
  rw [ht] at ht'
  obtain rfl := Option.some.inj ht'
  unfold sOk
  rw [hm, optB_some, hg, optB_some]
  exact hle

end Sausage.Census.RowChk.CRow

namespace Sausage.Census.RowChk

theorem famGridChkFrom_append (J : ℕ) :
    ∀ (m : ℕ) (a b : List (Int × Int)),
      famGridChkFrom J m (a ++ b) = (famGridChkFrom J m a && famGridChkFrom J (m + a.length) b) := by
  intro m a
  induction a generalizing m with
  | nil => intro b; simp [famGridChkFrom]
  | cons g gs ih =>
    intro b
    simp only [List.cons_append, famGridChkFrom, ih, List.length_cons, Bool.and_assoc]
    rw [show m + 1 + gs.length = m + (gs.length + 1) by omega]

/-- The grid-table check of a whole table from chunks of `W` entries. -/
theorem famGridChkFrom_of_chunks {J W : ℕ} (hW : 1 ≤ W) :
    ∀ (K m : ℕ) (l : List (Int × Int)), l.length ≤ K * W →
      (∀ k < K, famGridChkFrom J (m + k * W) ((l.drop (k * W)).take W) = true) →
      famGridChkFrom J m l = true := by
  intro K
  induction K with
  | zero =>
    intro m l hl _
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this; rfl
  | succ K ih =>
    intro m l hl h
    by_cases hs : l.length ≤ W
    · have := h 0 (by omega)
      simpa [List.take_of_length_le hs] using this
    · push_neg at hs
      rw [← List.take_append_drop W l, famGridChkFrom_append, Bool.and_eq_true]
      have hlen : (l.take W).length = W := by rw [List.length_take]; omega
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      rw [hlen]
      refine ih (m + W) (l.drop W) (by rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega) ?_
      intro k hk
      have := h (k + 1) (by omega)
      rw [show (k + 1) * W = W + k * W by ring, show m + (W + k * W) = m + W + k * W by ring] at this
      simpa [List.drop_drop, Nat.add_comm] using this

end Sausage.Census.RowChk

