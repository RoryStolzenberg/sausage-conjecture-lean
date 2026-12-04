import SausageLean.Census.FloorAsmChk
import SausageLean.Census.FloorSem
import SausageLean.Census.FWSem
import SausageLean.Census.RowSem

/-!
# Soundness of the floor assembly of a census row

A floor source of a census row is a list of `(m, v)` with `v / 2⁴⁰ ≤ G_E(mπ/J)` for every code `E` of
the row's census class (`FloorFact`). This file proves:

* `walk_floorsOk`: a successful `walkChk` against sources that are all floor facts gives the
  hypothesis `FloorsOk` of the row bound (`Census/RowSem.lean`): every threshold `C̄[m_i + a_i].hi`
  is covered by a source floor at a node `≤ x_i`, and `G_E` is non-decreasing;
* `aux_fact`: a successful `auxChk` makes the auxiliary entries a floor fact. Its Dawson–Sankoff
  and sequential Bonferroni entries use `lem:ds` (b) and `lem:contraction-bound` (a)
  (`Census/FloorSem.lean`) with the lens bounds of `lem:app-lens` read from the lens tables; the
  general-node entries use a hypothesis of the form of the general floor
  (`lem:contraction-bound` (b) with `thm:csikos-union`), which the root supplies;
* `fw_fact`: the Theorem FW floors of a checked family (`fw_floor_census`) are a floor fact;
* `reg_fact`: a list of regular-simplex floors (`lem:Cprime`) is a floor fact.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Census.FloorAsm

open Sausage.Cert Sausage.Census.FloorChk Sausage.Census.Chk

namespace FRow

variable (F : FRow)

/-- The census class of the row. -/
def cls : Set (Finset (E 5)) := censusClass F.blk.toBlock F.cnt

/-- **A floor source**: every `(m, v)` bounds `G_E(mπ/J)` from below on the class. -/
def FloorFact (L : List (Nat × Int)) : Prop :=
  ∀ e ∈ L, ∀ Ecode ∈ F.cls, (e.2 : ℝ) / 2 ^ 40 ≤ G Ecode ((e.1 : ℝ) * π / F.J)

end FRow

variable {F : FRow}

theorem node_mono (J : ℕ) {m m' : ℕ} (h : m ≤ m') : (m : ℝ) * π / J ≤ (m' : ℝ) * π / J :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) pi_pos.le)
    (Nat.cast_nonneg J)

theorem G_nonneg (Ecode : Finset (E 5)) (x : ℝ) : 0 ≤ G Ecode x := measureReal_nonneg

/-- `b` bounds `G_E` at every node from `m₀` on. -/
def Valid (F : FRow) (b : Int) (m0 : Nat) : Prop :=
  ∀ Ecode ∈ F.cls, ∀ m', m0 ≤ m' → (b : ℝ) / 2 ^ 40 ≤ G Ecode ((m' : ℝ) * π / F.J)

theorem valid_zero (m0 : Nat) : Valid F 0 m0 := fun Ecode _ m' _ => by
  simpa using G_nonneg Ecode _

theorem valid_mono {b : Int} {m0 m1 : Nat} (h : Valid F b m0) (h01 : m0 ≤ m1) : Valid F b m1 :=
  fun Ecode hE m' hm' => h Ecode hE m' (h01.trans hm')

theorem floorFact_cons {e : Nat × Int} {L : List (Nat × Int)} (h : F.FloorFact (e :: L)) :
    F.FloorFact L := fun e' he' => h e' (List.mem_cons_of_mem _ he')

theorem absorb_spec (m : Nat) :
    ∀ (L : List (Nat × Int)) (b : Int), Valid F b m → F.FloorFact L →
      Valid F (absorb m L b).1 m ∧ F.FloorFact (absorb m L b).2
  | [], b, hb, hL => ⟨hb, hL⟩
  | e :: r, b, hb, hL => by
    unfold absorb
    split_ifs with he
    · refine absorb_spec m r (max b e.2) ?_ (floorFact_cons hL)
      intro Ecode hE m' hm'
      rcases le_total b e.2 with hbe | hbe
      · rw [max_eq_right hbe]
        exact (hL e (List.mem_cons_self) Ecode hE).trans (G_mono _ (node_mono F.J (he.trans hm')))
      · rw [max_eq_left hbe]
        exact hb Ecode hE m' hm'
    · exact ⟨hb, hL⟩

theorem absorbAll_spec (m : Nat) :
    ∀ (Ls : List (List (Nat × Int))) (b : Int), Valid F b m → (∀ L ∈ Ls, F.FloorFact L) →
      Valid F (absorbAll m Ls b).1 m ∧ ∀ L ∈ (absorbAll m Ls b).2, F.FloorFact L
  | [], b, hb, _ => ⟨hb, by simp [absorbAll]⟩
  | L :: Ls, b, hb, hLs => by
    obtain ⟨h1, h2⟩ := absorb_spec m L b hb (hLs L List.mem_cons_self)
    obtain ⟨h3, h4⟩ := absorbAll_spec m Ls _ h1 (fun L' hL' => hLs L' (List.mem_cons_of_mem _ hL'))
    refine ⟨h3, ?_⟩
    intro L' hL'
    simp only [absorbAll, List.mem_cons] at hL'
    rcases hL' with rfl | hL'
    · exact h2
    · exact h4 L' hL'

theorem seekC_spec (q : Nat) :
    ∀ (i : Nat) (l : List (Int × Int)) {g : Int × Int} {i' : Nat} {l' : List (Int × Int)},
      seekC q i l = some (g, i', l') → i ≤ q ∧ l[q - i]? = some g ∧ i' = q ∧ l' = l.drop (q - i)
  | _, [], _, _, _, h => by simp [seekC] at h
  | i, g0 :: r, g, i', l', h => by
    unfold seekC at h
    split_ifs at h with h1 h2
    · obtain ⟨hiq, hg, hi', hl'⟩ := seekC_spec q (i + 1) r h
      refine ⟨by omega, ?_, hi', ?_⟩
      · rw [show q - i = (q - (i + 1)) + 1 by omega]
        simpa using hg
      · rw [show q - i = (q - (i + 1)) + 1 by omega, hl']
        rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst h2
      simp

theorem seekC_drop {full : List (Int × Int)} {q i : Nat} {g : Int × Int} {i' : Nat}
    {l' : List (Int × Int)} (h : seekC q i (full.drop i) = some (g, i', l')) :
    full[q]? = some g ∧ i' = q ∧ l' = full.drop q := by
  obtain ⟨hiq, hg, hi', hl'⟩ := seekC_spec q i _ h
  rw [List.getElem?_drop, show i + (q - i) = q by omega] at hg
  refine ⟨hg, hi', ?_⟩
  rw [hl', List.drop_drop, show i + (q - i) = q by omega]

theorem cbAt_spec {full : List (Int × Int)} {q i : Nat} {g : Int × Int} {i' : Nat}
    {l' : List (Int × Int)} (h : cbAt full q i (full.drop i) = some (g, i', l')) :
    full[q]? = some g ∧ i' = q ∧ l' = full.drop q := by
  unfold cbAt at h
  split_ifs at h
  · exact seekC_drop (i := 0) (by simpa using h)
  · exact seekC_drop h

/-- The node walk, from position `idx` of the node lists. -/
theorem walkGo_spec :
    ∀ (ms as : List Nat) (idx lo : Nat) (srcs : List (List (Nat × Int))) (b : Int) (i : Nat),
      walkGo F idx lo srcs b i (F.Cbar.drop i) ms as = true → Valid F b lo →
      (∀ L ∈ srcs, F.FloorFact L) →
      ∀ j (hj : j < ms.length) (hja : j < as.length), idx + j ≠ 0 → as[j] ≠ 0 →
        ∀ Ecode ∈ F.cls,
          ((F.Cbar.getD (as[j] + ms[j]) (0, 0)).2 : ℝ) / 2 ^ 40 ≤ G Ecode ((ms[j] : ℝ) * π / F.J)
  | [], _, _, _, _, _, _, _, _, _, _, hj, _, _, _ => absurd hj (by simp)
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hja, _, _ => absurd hja (by simp)
  | m :: ms, a :: as, idx, lo, srcs, b, i, h, hb, hsrc, j, hj, hja, hidx, haj => by
    unfold walkGo at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, h⟩ := h
    obtain ⟨hv, hs⟩ := absorbAll_spec m srcs b (valid_mono hb hlo) hsrc
    by_cases hz : idx = 0 ∨ a = 0
    · rw [if_pos hz] at h
      rcases j with _ | j
      · simp only [List.getElem_cons_zero] at haj
        rcases hz with hz | hz
        · simp [hz] at hidx
        · exact absurd hz haj
      · simp only [List.getElem_cons_succ]
        exact walkGo_spec ms as (idx + 1) (m + 1) _ _ i h
          (valid_mono hv (Nat.le_succ m)) hs j (by simpa using hj) (by simpa using hja)
          (by omega) (by simpa using haj)
    · rw [if_neg hz] at h
      split at h
      · next g i' l' hc =>
        rw [Bool.and_eq_true] at h
        obtain ⟨hg, h⟩ := h
        obtain ⟨hq, rfl, rfl⟩ := cbAt_spec hc
        rcases j with _ | j
        · simp only [List.getElem_cons_zero]
          intro Ecode hE
          rw [List.getD_eq_getElem?_getD, Nat.add_comm a m, hq, Option.getD_some]
          have hgr : (g.2 : ℝ) ≤ ((absorbAll m srcs b).1 : ℝ) := by
            exact_mod_cast (ile_iff _ _).1 hg
          calc (g.2 : ℝ) / 2 ^ 40 ≤ ((absorbAll m srcs b).1 : ℝ) / 2 ^ 40 :=
                div_le_div_of_nonneg_right hgr (by positivity)
            _ ≤ _ := hv Ecode hE m le_rfl
        · simp only [List.getElem_cons_succ]
          exact walkGo_spec ms as (idx + 1) (m + 1) _ _ (m + a) h
            (valid_mono hv (Nat.le_succ m)) hs j (by simpa using hj) (by simpa using hja)
            (by omega) (by simpa using haj)
      · simp at h

/-- **The floor walk gives every threshold**, at the list positions `1 ≤ j < |aL|`. -/
theorem walk_thresholds {srcs : List (List (Nat × Int))} (h : walkChk F srcs = true)
    (hsrc : ∀ L ∈ srcs, F.FloorFact L) :
    ∀ j (hja : j < F.aL.length), 1 ≤ j → F.aL[j] ≠ 0 → ∀ Ecode ∈ F.cls,
      ((F.Cbar.getD (F.aL[j] + F.nodes.getD j F.J) (0, 0)).2 : ℝ) / 2 ^ 40 ≤
        G Ecode ((F.nodes.getD j F.J : ℝ) * π / F.J) := by
  unfold walkChk at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, h⟩ := h
  intro j hja hj1 haj Ecode hE
  have hjm : j < F.nodes.length := by omega
  have hgd : F.nodes.getD j F.J = F.nodes[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some]
  rw [hgd]
  exact walkGo_spec F.nodes F.aL 0 0 srcs 0 0 (by simpa using h) (valid_zero 0) hsrc j hjm hja
    (by omega) haj Ecode hE

/-! ### The row bound's floor hypothesis -/

theorem cls_eq (R : RowChk.CRow) : R.cls = R.toFRow.cls := by
  unfold RowChk.CRow.cls FRow.cls RowChk.CRow.toFRow
  congr 1
  funext a
  fin_cases a <;> simp [RowChk.CRow.cntF, FRow.cnt]

/-- **The floors of a census row**, from a successful floor walk against floor sources. -/
theorem walk_floorsOk {R : RowChk.CRow} {srcs : List (List (Nat × Int))}
    (h : walkChk R.toFRow srcs = true) (hsrc : ∀ L ∈ srcs, R.toFRow.FloorFact L) :
    R.FloorsOk := by
  intro i hi1 hin hai Ecode hE
  have hlen : R.aL.length + 1 = R.nodes.length := by
    unfold walkChk at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hia : i < R.aL.length := by unfold RowChk.CRow.n at hin; omega
  have hai' : R.aL[i] ≠ 0 := by
    unfold RowChk.CRow.ai at hai
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some] at hai
  have := walk_thresholds h hsrc i hia hi1 hai' Ecode (by rw [← cls_eq]; exact hE)
  have hx : R.x i = (R.nodes.getD i R.J : ℝ) * π / R.J := by
    unfold RowChk.CRow.x RowChk.CRow.h; ring
  rw [hx]
  have hai2 : R.ai i = R.aL[i] := by
    unfold RowChk.CRow.ai
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some]
  unfold RowChk.CRow.cb RowChk.CRow.m
  rw [hai2]
  exact this

/-! ### Sources -/

/-- **Theorem FW floors** (`fw_floor_census`) of a checked family at the row's class separation. -/
theorem fw_fact {Fw : FwFam} (hFw : fwFamCheck Fw = true) (hk : 1 ≤ F.k) {fL : List Int}
    (hrow : fwRowCheck Fw F.k fL = true) (hJ : Fw.J = F.J)
    (hsep : ∀ Ecode ∈ F.cls, Separated Ecode (Real.arccos (sepCos Fw.ra.val Fw.rb.val))) :
    F.FloorFact (Fw.nodes.zip fL) := by
  intro e he Ecode hE
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hjn : j < Fw.nodes.length := by simp at hj; omega
  have hjf : j < fL.length := by simp at hj; omega
  have hcard : Ecode.card = F.k := by
    rw [card_of_mem_censusClass hE]; simp [FRow.k, FRow.cnt]
  have := fw_floor_census hFw hk hrow Ecode hcard hE.1 (hsep Ecode hE) j hjn
  simp only [List.getElem_zip]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn, Option.getD_some, hJ] at this
  exact this

/-- **Regular-simplex floors** as a floor fact. -/
theorem reg_fact {ms : List ℕ} {fs : List Int}
    (hreg : ∀ i < ms.length, ∀ Ecode ∈ F.cls,
      (fs.getD i 0 : ℝ) / 2 ^ 40 ≤ G Ecode ((ms.getD i 0 : ℝ) * π / F.J)) :
    F.FloorFact (ms.zip fs) := by
  intro e he Ecode hE
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hjn : j < ms.length := by simp at hj; omega
  have hjf : j < fs.length := by simp at hj; omega
  have := hreg j hjn Ecode hE
  simp only [List.getElem_zip]
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn, Option.getD_some] at this

/-! ### Auxiliary entries -/

theorem seekT_spec (m : Nat) :
    ∀ (T : List (Nat × Int × LensWit)) {v : Int} {T' : List (Nat × Int × LensWit)},
      seekT m T = some (v, T') → (∃ e ∈ T, e.1 = m ∧ e.2.1 = v) ∧ T'.IsSuffix T
  | [], _, _, h => by simp [seekT] at h
  | e :: rest, v, T', h => by
    unfold seekT at h
    split_ifs at h with h1 h2
    · obtain ⟨⟨e', he', h3⟩, hs⟩ := seekT_spec m rest h
      exact ⟨⟨e', List.mem_cons_of_mem _ he', h3⟩, hs.trans (List.suffix_cons _ _)⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨e, List.mem_cons_self, h2, rfl⟩, List.suffix_refl _⟩

theorem lens_le_one (x γ : ℝ) : lens 5 x γ ≤ 1 := by
  unfold lens
  rw [omega_eq_omegaOf]
  exact measureReal_le_one

/-- What one table step of `lhGo` gives. -/
def PairOk (F : FRow) (m : Nat) (ab : Fin 3 × Fin 3) (T : List (Nat × Int × LensWit)) (v : Int)
    (T' : List (Nat × Int × LensWit)) : Prop :=
  (F.presentP ab.1 ab.2 = true → ∃ e ∈ T, e.1 = m ∧ e.2.1 = v) ∧
    (F.presentP ab.1 ab.2 = false → v = two40) ∧ T'.IsSuffix T

theorem lhGo_spec (m : Nat) :
    ∀ (ps : List (Fin 3 × Fin 3)) (Ts : List (List (Nat × Int × LensWit))) {vs}
      {Ts' : List (List (Nat × Int × LensWit))},
      lhGo F m ps Ts = some (vs, Ts') →
      vs.length = ps.length ∧ Ts'.length = Ts.length ∧
        ∀ k (hk : k < ps.length) (hv : k < vs.length) (hT : k < Ts.length) (hT' : k < Ts'.length),
          PairOk F m ps[k] Ts[k] vs[k] Ts'[k]
  | [], [], vs, Ts', h => by
    simp only [lhGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | [], _ :: _, _, _, h => by simp [lhGo] at h
  | _ :: _, [], _, _, h => by simp [lhGo] at h
  | (a, b) :: ps, T :: Ts, vs, Ts', h => by
    unfold lhGo at h
    split_ifs at h with hp
    · split at h
      · next v T' vs1 Ts1 h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl1, hl2, hk⟩ := lhGo_spec m ps Ts h2
        obtain ⟨hex, hsuf⟩ := seekT_spec m T h1
        refine ⟨by simp [hl1], by simp [hl2], ?_⟩
        intro k hk1 hv hT hT'
        rcases k with _ | k
        · exact ⟨fun _ => hex, fun h' => by simp [hp] at h', hsuf⟩
        · exact hk k (by simpa using hk1) (by simpa using hv) (by simpa using hT)
            (by simpa using hT')
      · simp at h
    · split at h
      · next vs1 Ts1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl1, hl2, hk⟩ := lhGo_spec m ps Ts h2
        refine ⟨by simp [hl1], by simp [hl2], ?_⟩
        intro k hk1 hv hT hT'
        rcases k with _ | k
        · exact ⟨fun h' => by simp [hp] at h', fun _ => rfl, List.suffix_refl _⟩
        · exact hk k (by simpa using hk1) (by simpa using hv) (by simpa using hT)
            (by simpa using hT')
      · simp at h

theorem pidx_lt (a b : Fin 3) : pidx a b < 6 := by
  unfold pidx; fin_cases a <;> fin_cases b <;> simp

theorem pairs6_pidx (a b : Fin 3) (hab : a ≤ b) : pairs6[pidx a b]'(by simp [pairs6]; exact pidx_lt a b) = (a, b) := by
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert hab; decide)

/-- The lens tables hypothesis: every entry of the table of a present pair bounds the lens. -/
def LensFacts (F : FRow) (lt : List (List (Nat × Int × LensWit))) : Prop :=
  ∀ a b : Fin 3, F.presentP a b = true → ∀ e ∈ lt.getD (pidx a b) [],
    lens 5 ((e.1 : ℝ) * Real.pi / F.J) (Real.arccos (sepCos (F.blk.rad a.val).val (F.blk.rad b.val).val)) ≤
      (e.2.1 : ℝ) / 2 ^ 40

/-- The grid-table hypothesis (`CbarOk` of the row). -/
def CbOk (F : FRow) : Prop :=
  ∀ (q : ℕ) (g : Int × Int), F.Cbar[q]? = some g →
    Sausage.Cert.DI.Mem 40 ⟨g.1, g.2⟩ (capMeasure 5 ((q : ℝ) * (π / F.J)))

/-- The general-node hypothesis: the form of the general floor, for each general entry. -/
def GenFacts (F : FRow) (aux : List AuxE) : Prop :=
  ∀ e ∈ aux, e.kind = 2 → (∀ a, (e.ty ++ e.bty).count a = F.cnt a) → e.ty.length ≤ 7 →
    ∀ (clo : Int) (lh : Fin 3 → Fin 3 → Int),
      (clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 ((e.m : ℝ) * Real.pi / F.J) →
      (∀ a b, a ≤ b → 0 < F.cnt a → 0 < F.cnt b →
        lens 5 ((e.m : ℝ) * Real.pi / F.J)
          (Real.arccos (sepCos (F.blk.toBlock.rho a) (F.blk.toBlock.rho b))) ≤ (lh a b : ℝ) / 2 ^ 40) →
      ∀ Ecode ∈ F.cls,
        ((min two40 (e.Glo + lamInt e.ty e.bty clo lh) : Int) : ℝ) / 2 ^ 40 ≤
          G Ecode ((e.m : ℝ) * Real.pi / F.J)

theorem typed_of_cls {Ecode : Finset (E 5)} (hE : Ecode ∈ F.cls) :
    ∃ τ, TypedCode Ecode τ F.cnt (fun a b => sepCos (F.blk.toBlock.rho a) (F.blk.toBlock.rho b)) := by
  obtain ⟨hu, τ, hc, hp, -⟩ := hE
  exact ⟨τ, hu, hc, hp⟩

theorem presentP_iff {a b : Fin 3} :
    F.presentP a b = true ↔ a ≤ b ∧ 1 ≤ F.cnt a ∧ 1 ≤ F.cnt b ∧ (a ≠ b ∨ 2 ≤ F.cnt a) := by
  unfold FRow.presentP
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

theorem canon_eq : canon F = canonTypes F.cnt := by
  simp [canon, canonTypes, FRow.cnt]

theorem k_eq : F.k = F.cnt 0 + F.cnt 1 + F.cnt 2 := by
  simp [FRow.k, FRow.cnt]

/-- One auxiliary entry, from its formula check, the grid table value and the lens bounds. -/
theorem aux_entry {e : AuxE} {clo : Int} {vs : List Int} (hval : auxVal F e clo vs = true)
    (h2m : 2 * e.m ≤ F.J) (hJ : 0 < F.J)
    (hclo : (clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 ((e.m : ℝ) * Real.pi / F.J))
    (hlh : ∀ a b, a ≤ b → 0 < F.cnt a → 0 < F.cnt b →
      lens 5 ((e.m : ℝ) * Real.pi / F.J)
        (Real.arccos (sepCos (F.blk.toBlock.rho a) (F.blk.toBlock.rho b))) ≤ (lhOf vs a b : ℝ) / 2 ^ 40)
    (hgen : e.kind = 2 → (∀ a, (e.ty ++ e.bty).count a = F.cnt a) → e.ty.length ≤ 7 →
      ∀ Ecode ∈ F.cls,
        ((min two40 (e.Glo + lamInt e.ty e.bty clo (lhOf vs)) : Int) : ℝ) / 2 ^ 40 ≤
          G Ecode ((e.m : ℝ) * Real.pi / F.J)) :
    ∀ Ecode ∈ F.cls, (e.v : ℝ) / 2 ^ 40 ≤ G Ecode ((e.m : ℝ) * π / F.J) := by
  intro Ecode hE
  have hx0 : 0 ≤ (e.m : ℝ) * π / F.J := by positivity
  have hx : (e.m : ℝ) * π / F.J ≤ π / 2 := by
    rw [div_le_div_iff₀ (by exact_mod_cast hJ) (by norm_num)]
    have : (2 * e.m : ℝ) ≤ F.J := by exact_mod_cast h2m
    nlinarith [pi_pos]
  have hq : ∀ a b : Fin 3, sepCos (F.blk.toBlock.rho a) (F.blk.toBlock.rho b) =
      sepCos (F.blk.toBlock.rho b) (F.blk.toBlock.rho a) := fun a b => by unfold sepCos; ring
  have hle : ∀ {v w : Int}, ile v w = true → (v : ℝ) / 2 ^ 40 ≤ (w : ℝ) / 2 ^ 40 := fun h =>
    div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 h) (by positivity)
  obtain ⟨τ, hT⟩ := typed_of_cls hE
  unfold auxVal at hval
  split_ifs at hval with h0 h1 h2
  · refine (hle hval).trans ?_
    rw [k_eq]
    exact ds_floor_sound_present hT hq hx0 hx hclo hlh
  · refine (hle hval).trans ?_
    rw [canon_eq]
    exact bf_floor_sound_present hT hq hx0 hx hclo hlh
      (by simp [orderOk, count_canonTypes])
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    obtain ⟨⟨hv, hl⟩, ⟨hc0, hc1⟩, hc2⟩ := hval
    refine (hle hv).trans (hgen h2 ?_ hl Ecode hE)
    intro a
    fin_cases a
    · simpa [FRow.cnt] using hc0
    · simpa [FRow.cnt] using hc1
    · simpa [FRow.cnt] using hc2

theorem lt_suffix_mem {lt Ts : List (List (Nat × Int × LensWit))} (hlen : Ts.length = lt.length)
    (hsuf : ∀ k (h1 : k < Ts.length) (h2 : k < lt.length), Ts[k].IsSuffix lt[k]) {k : Nat}
    (hk : k < Ts.length) {e : Nat × Int × LensWit} (he : e ∈ Ts[k]) :
    e ∈ lt.getD k [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact (hsuf k hk (by omega)).mem he

/-- The auxiliary walk. -/
theorem auxGo_spec (hJ : 0 < F.J) {lt : List (List (Nat × Int × LensWit))} (hC : CbOk F)
    (hL : LensFacts F lt) :
    ∀ (es : List AuxE) (lo i : Nat) (Ts : List (List (Nat × Int × LensWit))),
      Ts.length = 6 → lt.length = 6 →
      (∀ k (h1 : k < Ts.length) (h2 : k < lt.length), Ts[k].IsSuffix lt[k]) →
      auxGo F lo i (F.Cbar.drop i) Ts es = true → GenFacts F es →
      ∀ e ∈ es, ∀ Ecode ∈ F.cls, (e.v : ℝ) / 2 ^ 40 ≤ G Ecode ((e.m : ℝ) * π / F.J)
  | [], _, _, _, _, _, _, _, _ => by simp
  | e :: es, lo, i, Ts, hTl, hltl, hsuf, h, hgen => by
    unfold auxGo at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlo, h2m⟩, h⟩ := h
    split at h
    · next g i' l' vs Ts' hc hlh =>
      rw [Bool.and_eq_true] at h
      obtain ⟨hval, hrest⟩ := h
      obtain ⟨hg, rfl, rfl⟩ := seekC_drop hc
      obtain ⟨hvl, hTl', hpair⟩ := lhGo_spec e.m pairs6 Ts hlh
      have hpl : pairs6.length = 6 := rfl
      -- the grid value
      have hclo : (g.1 : ℝ) / 2 ^ 40 ≤ capMeasure 5 ((e.m : ℝ) * Real.pi / F.J) := by
        have := (hC e.m g hg).1
        rw [show (e.m : ℝ) * Real.pi / F.J = (e.m : ℝ) * (π / F.J) by ring]
        exact this
      -- the lens bounds
      have hlhb : ∀ a b, a ≤ b → 0 < F.cnt a → 0 < F.cnt b →
          lens 5 ((e.m : ℝ) * Real.pi / F.J)
            (Real.arccos (sepCos (F.blk.toBlock.rho a) (F.blk.toBlock.rho b))) ≤
              (lhOf vs a b : ℝ) / 2 ^ 40 := by
        intro a b hab ha hb
        have hk := pidx_lt a b
        have hP := hpair (pidx a b) (by rw [hpl]; exact hk) (by rw [hvl, hpl]; exact hk)
          (by rw [hTl]; exact hk) (by rw [hTl', hTl]; exact hk)
        rw [pairs6_pidx a b hab] at hP
        have hlhv : lhOf vs a b = vs[pidx a b]'(by rw [hvl, hpl]; exact hk) := by
          unfold lhOf
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvl, hpl]; exact hk),
            Option.getD_some]
        rw [hlhv]
        cases hpres : F.presentP a b
        · rw [hP.2.1 hpres]
          have := lens_le_one ((e.m : ℝ) * Real.pi / F.J)
            (Real.arccos (sepCos (F.blk.toBlock.rho a) (F.blk.toBlock.rho b)))
          rw [show ((two40 : Int) : ℝ) / 2 ^ 40 = 1 by norm_num [two40]]
          exact this
        · obtain ⟨e', he', hm', hv'⟩ := hP.1 hpres
          have hmem := lt_suffix_mem (by rw [hTl, hltl]) hsuf (by rw [hTl]; exact hk) he'
          have := hL a b hpres e' hmem
          rw [hm', hv', BlockLit.rad_val, BlockLit.rad_val] at this
          exact this
      intro e0 he0 Ecode hE
      rcases List.mem_cons.1 he0 with rfl | he0
      · refine aux_entry hval h2m hJ hclo hlhb ?_ Ecode hE
        intro hk hcnt hlen
        exact hgen _ List.mem_cons_self hk hcnt hlen g.1 (lhOf vs) hclo hlhb
      · refine auxGo_spec hJ hC hL es (e.m + 1) e.m Ts' (by rw [hTl', hTl]) hltl ?_ hrest
          (fun e1 he1 => hgen e1 (List.mem_cons_of_mem _ he1)) e0 he0 Ecode hE
        intro k h1 h2
        exact (hpair k (by rw [hpl]; omega) (by rw [hvl, hpl]; omega) (by rw [hTl]; omega)
          h1).2.2.trans (hsuf k (by rw [hTl]; omega) h2)
    · simp at h

/-- **The auxiliary entries are a floor source.** -/
theorem aux_fact (hJ : 0 < F.J) {lt : List (List (Nat × Int × LensWit))} {aux : List AuxE}
    (h : auxChk F lt aux = true) (hC : CbOk F) (hL : LensFacts F lt) (hgen : GenFacts F aux) :
    F.FloorFact (auxSrc aux) := by
  unfold auxChk at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlt, h⟩ := h
  intro p hp Ecode hE
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  exact auxGo_spec hJ hC hL aux 0 0 lt hlt hlt (fun k _ _ => List.suffix_refl _)
    (by simpa using h) hgen e he Ecode hE

/-! ### The row's hypotheses -/

theorem cbOk_of (R : RowChk.CRow) (hC : R.CbarOk) : CbOk R.toFRow := hC

/-- The row's class is separated at the separation of its least-separation pair. -/
theorem sep_of_row {R : RowChk.CRow} (h : R.rowSemChk = true) :
    ∀ Ecode ∈ R.toFRow.cls,
      Separated Ecode (Real.arccos (sepCos (R.blk.rad R.ga).val (R.blk.rad R.gb).val)) := by
  intro Ecode hE
  obtain ⟨-, hkp, hgm, -⟩ := RowChk.CRow.parts h
  have hK := RowChk.CRow.kp_of hkp
  have hGF := RowChk.CRow.gamma_of hK hgm
  exact RowChk.CRow.separated_of_class hK hGF (by rw [cls_eq]; exact hE)

/-- Two descriptions of the row's class agree. -/
theorem cls_congr {B : Block} {cnt : Fin 3 → ℕ} (hB : B = F.blk.toBlock) (hc : ∀ a, cnt a = F.cnt a) :
    censusClass B cnt = F.cls := by
  unfold FRow.cls
  rw [hB, show cnt = F.cnt from funext hc]

/-- **The floors of a census row from its floor module**: the FW row check of its family at the
class separation, the auxiliary entries against the lens tables (with the general-node facts), a
further floor source (the regular floors, or none), and the node walk over the three sources. -/
theorem floorsOk_of {R : RowChk.CRow} {fr : FRow} (hfr : R.toFRow = fr) (h : R.rowSemChk = true)
    (hC : R.CbarOk) (hJ : 0 < fr.J) {Fw : FwFam} (hFw : fwFamCheck Fw = true) {fL : List Int}
    (hrow : fwRowCheck Fw fr.k fL = true) (hFJ : Fw.J = fr.J) (hra : Fw.ra = R.blk.rad R.ga)
    (hrb : Fw.rb = R.blk.rad R.gb) {lt : List (List (Nat × Int × LensWit))} {aux : List AuxE}
    (haux : auxChk fr lt aux = true) (hL : LensFacts fr lt) (hgen : GenFacts fr aux)
    {reg : List (Nat × Int)} (hreg : fr.FloorFact reg)
    (hwalk : walkChk fr [Fw.nodes.zip fL, auxSrc aux, reg] = true) : R.FloorsOk := by
  have hk : 1 ≤ fr.k := by
    obtain ⟨hsh, -⟩ := RowChk.CRow.parts h
    have hS := RowChk.CRow.shape_of hsh
    have := hS.k_pos
    rw [← hfr]
    exact this
  have hsep := sep_of_row h
  rw [hfr] at hsep
  refine walk_floorsOk (srcs := [Fw.nodes.zip fL, auxSrc aux, reg]) (by rw [hfr]; exact hwalk) ?_
  rw [hfr]
  intro L hLm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hLm
  rcases hLm with rfl | rfl | rfl
  · refine fw_fact hFw hk hrow hFJ ?_
    rw [hra, hrb]
    exact hsep
  · exact aux_fact hJ haux (by rw [← hfr]; exact cbOk_of R hC) hL hgen
  · exact hreg

end Sausage.Census.FloorAsm
