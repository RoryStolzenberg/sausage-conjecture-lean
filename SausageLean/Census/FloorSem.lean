import SausageLean.Small.Discharge
import SausageLean.Census.FloorChk

/-!
# Soundness of the census integer floors: `lem:ds` (b) and `lem:contraction-bound` (a), (b)

For a typed code (unit points, `cnt a` of norm class `a`, every pair cosine at most the bound
`q` of its two classes), a node `0 ≤ x ≤ π/2`, a lower bound `C̄lo/2^40 ≤ C₅(x)` and upper bounds
`ℓ₅(x, arccos q_ab) ≤ lh_ab/2^40`, the integer floors of `Census/FloorChk.lean` are lower bounds
on `G_E(x)`:

* `ds_floor_sound`: `dsInt`, `lem:ds` (b) (Dawson and Sankoff 1967);
* `seq_contraction`: `lem:contraction-bound` (a) for any subset `A` and any enumeration of
  the leftover `B`, with the `A`-part left as the measure of the union of its caps;
* `bf_floor_sound`: `bfInt`, the case `A = ∅` of `seq_contraction`;
* `lam_floor_sound`: `lamInt`, `lem:contraction-bound` (b), with the `A`-part left as the
  measure of the union of its caps.

Each has a `_present` form that needs the lens bound only at the class pairs occurring in the
code.

The measure-theoretic content is in two statements over any finite measure: `seqR_le`, the
sequential bound `μ(V ∪ C_s) = μ(V) + μ(C_s ∖ V)` iterated along a list, and `ds_measure`,
`lem:ds` (a) (`ds_ineq_pairs`) applied to the sets `C_i ∖ U`. The lens bounds enter through
`lens_eq_of_angle` and `lens_antitone` (`lem:app-lens`).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Census

open FloorChk

/-- A typed code: unit points, `cnt a` points of type `a`, every pair cosine at most `q` of its
types. -/
def TypedCode (Ecode : Finset (E 5)) (τ : E 5 → Fin 3) (cnt : Fin 3 → ℕ)
    (q : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ η ∈ Ecode, ‖η‖ = 1) ∧ (∀ a, (Ecode.filter fun η => τ η = a).card = cnt a) ∧
    ∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → ⟪η, η'⟫ ≤ q (τ η) (τ η')

/-! ### Lists: pair sums, enumerations -/

section Lists

theorem pairSum_nil {α β : Type} [Add β] [Zero β] (f : α → α → β) : pairSum f [] = 0 := rfl

theorem pairSum_cons {α β : Type} [Add β] [Zero β] (f : α → α → β) (a : α) (l : List α) :
    pairSum f (a :: l) = (l.map (f a)).sum + pairSum f l := rfl

theorem pairSum_map {α β γ : Type} [Add γ] [Zero γ] (f : β → β → γ) (g : α → β) (l : List α) :
    pairSum f (l.map g) = pairSum (fun x y => f (g x) (g y)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pairSum_cons, ih, List.map_map, Function.comp_def]

theorem pairSum_append {α β : Type} [AddCommMonoid β] (f : α → α → β) (l₁ l₂ : List α) :
    pairSum f (l₁ ++ l₂) =
      pairSum f l₁ + pairSum f l₂ + (l₁.map fun x => (l₂.map (f x)).sum).sum := by
  induction l₁ with
  | nil => simp [pairSum_nil]
  | cons a l ih =>
    simp only [List.cons_append, pairSum_cons, ih, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    abel

/-- A pair sum of a symmetric function depends only on the multiset of the list. -/
theorem pairSum_perm {α β : Type} [AddCommMonoid β] {f : α → α → β}
    (hf : ∀ a b, f a b = f b a) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    pairSum f l₁ = pairSum f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [pairSum_cons, pairSum_cons, ih, (‹List.Perm _ _›.map _).sum_eq]
  | swap x y l =>
    simp only [pairSum_cons, List.map_cons, List.sum_cons, hf x y]
    abel
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem pairSum_le {α : Type} {F G : α → α → ℝ} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → F x y ≤ G x y) →
      pairSum F l ≤ pairSum G l
  | [], _, _ => le_rfl
  | a :: l, hl, h => by
    rw [List.nodup_cons] at hl
    rw [pairSum_cons, pairSum_cons]
    refine add_le_add (List.sum_le_sum fun y hy => ?_) (pairSum_le hl.2 fun x hx y hy hxy =>
      h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
    exact h a List.mem_cons_self y (List.mem_cons_of_mem _ hy) fun e => hl.1 (e ▸ hy)

theorem cast_pairSum {α : Type} (f : α → α → ℤ) (l : List α) :
    ((pairSum f l : ℤ) : ℝ) = pairSum (fun x y => (f x y : ℝ)) l := by
  induction l with
  | nil => simp [pairSum_nil]
  | cons a l ih => simp [pairSum_cons, ih, Int.cast_list_sum, List.map_map, Function.comp_def]

theorem sum_map_div {α : Type} (l : List α) (g : α → ℝ) (c : ℝ) :
    (l.map fun i => g i / c).sum = (l.map g).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

theorem pairSum_div {α : Type} (l : List α) (g : α → α → ℝ) (c : ℝ) :
    pairSum (fun x y => g x y / c) l = pairSum g l / c := by
  induction l with
  | nil => simp [pairSum_nil]
  | cons a l ih => rw [pairSum_cons, pairSum_cons, ih, sum_map_div, add_div]

theorem sum_pairs_ite {n : ℕ} (G : Fin n → Fin n → ℝ) :
    ∑ p ∈ pairs n, G p.1 p.2 = ∑ i, ∑ j, if i < j then G i j else 0 := by
  unfold pairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]

/-- The pairs `p.1 < p.2` of positions of a list, summed with `pairs` (`lem:ds` (a)'s `S₂`), give
`pairSum`. -/
theorem sum_pairs_getElem {α : Type} (F : α → α → ℝ) :
    ∀ l : List α, ∑ p ∈ pairs l.length, F l[p.1] l[p.2] = pairSum F l
  | [] => by simp [pairs, pairSum_nil]
  | a :: l => by
    calc ∑ p ∈ pairs (a :: l).length, F (a :: l)[p.1] (a :: l)[p.2]
        = ∑ i : Fin (l.length + 1), ∑ j : Fin (l.length + 1),
            (if i < j then F (a :: l)[i.1] (a :: l)[j.1] else 0) :=
          sum_pairs_ite (fun i j => F (a :: l)[i.1] (a :: l)[j.1])
      _ = (l.map (F a)).sum + ∑ i : Fin l.length, ∑ j : Fin l.length,
            (if i < j then F l[i.1] l[j.1] else 0) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.sum_univ_succ, lt_self_iff_false, ite_false, Fin.succ_pos, ite_true,
            Fin.succ_lt_succ_iff, Fin.not_lt_zero, zero_add, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ]
          rw [Fin.sum_univ_fun_getElem]
      _ = pairSum F (a :: l) := by
          rw [pairSum_cons, ← sum_pairs_getElem F l]
          congr 1
          exact (sum_pairs_ite (fun i j => F l[i.1] l[j.1])).symm

/-- A list realising any list of images of a multiset. -/
theorem exists_list_of_map_eq {α β : Type} {f : α → β} :
    ∀ (l : List β) (s : Multiset α), s.map f = (l : Multiset β) →
      ∃ l' : List α, (l' : Multiset α) = s ∧ l'.map f = l
  | [], s, h => ⟨[], by simpa [eq_comm] using h, rfl⟩
  | b :: l, s, h => by
    classical
    have hb : b ∈ s.map f := by rw [h]; simp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
    have hs := Multiset.cons_erase hx
    have h' : (s.erase x).map f = (l : Multiset β) := by
      rw [← hs, Multiset.map_cons, ← Multiset.cons_coe] at h
      exact (Multiset.cons_inj_right _).1 h
    obtain ⟨l', h1, h2⟩ := exists_list_of_map_eq l _ h'
    exact ⟨x :: l', by rw [← Multiset.cons_coe, h1, hs], by simp [h2]⟩

end Lists

/-! ### The measure statements -/

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem measureReal_biUnion_list_le {ι : Type*} (S : ι → Set Ω) :
    ∀ l : List ι, μ.real (⋃ i ∈ l, S i) ≤ (l.map fun i => μ.real (S i)).sum
  | [] => by simp
  | a :: l => by
    have e : (⋃ i ∈ a :: l, S i) = S a ∪ ⋃ i ∈ l, S i := by ext; simp
    rw [e, List.map_cons, List.sum_cons]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_list_le S l))

theorem measurableSet_biUnion_list {ι : Type*} (C : ι → Set Ω) (hC : ∀ i, MeasurableSet (C i)) :
    ∀ l : List ι, MeasurableSet (⋃ i ∈ l, C i)
  | [] => by simp
  | a :: l => by
    have e : (⋃ i ∈ a :: l, C i) = C a ∪ ⋃ i ∈ l, C i := by ext; simp
    rw [e]
    exact (hC a).union (measurableSet_biUnion_list C hC l)

/-- The real sequential sum of `lem:contraction-bound` (a): along `rest`, the term of `b` is
`max(0, a_b − w_b − Σ_{r ∈ prior} L_br)`, with the elements already placed collected in `prior`. -/
def seqR {ι : Type*} (a w : ι → ℝ) (L : ι → ι → ℝ) : List ι → List ι → ℝ
  | _, [] => 0
  | prior, b :: rest => max 0 (a b - w b - (prior.map (L b)).sum) + seqR a w L (b :: prior) rest

/-- **The sequential bound** (the proof of `lem:contraction-bound` (a)): with `a_i ≤ μ(C_i)`,
`μ(C_i ∩ U) ≤ w_i` and `μ(C_i ∩ C_j) ≤ L_ij` for distinct `i, j`, adding the sets of `l` in order
to any `V ⊆ U ∪ ⋃_{r ∈ prior} C_r` adds at least `seqR a w L prior l`. -/
theorem seqR_le {ι : Type*} (C : ι → Set Ω) (hC : ∀ i, MeasurableSet (C i)) (U : Set Ω)
    (a w : ι → ℝ) (L : ι → ι → ℝ) (P : ι → Prop) (ha : ∀ i, P i → a i ≤ μ.real (C i))
    (hw : ∀ i, P i → μ.real (C i ∩ U) ≤ w i)
    (hL : ∀ i j, P i → P j → i ≠ j → μ.real (C i ∩ C j) ≤ L i j) :
    ∀ (l prior : List ι) (V : Set Ω), MeasurableSet V → V ⊆ U ∪ ⋃ r ∈ prior, C r →
      (∀ i ∈ l, P i) → (∀ r ∈ prior, P r) → (l ++ prior).Nodup →
      μ.real V + seqR a w L prior l ≤ μ.real (V ∪ ⋃ i ∈ l, C i)
  | [], prior, V, _, _, _, _, _ => by simp [seqR]
  | b :: rest, prior, V, hV, hVU, hl, hp, hnd => by
    have hb : P b := hl b List.mem_cons_self
    have hnd' : (b :: (rest ++ prior)).Nodup := hnd
    rw [List.nodup_cons, List.mem_append, not_or] at hnd'
    -- the step `V ↦ V ∪ C_b`
    have hstep : μ.real V + max 0 (a b - w b - (prior.map (L b)).sum) ≤ μ.real (V ∪ C b) := by
      have hunion : V ∪ C b = V ∪ (C b \ V) := (union_sdiff_self).symm
      have hdisj : Disjoint V (C b \ V) := disjoint_sdiff_right
      rw [hunion, measureReal_union hdisj ((hC b).diff hV)]
      refine add_le_add le_rfl (max_le measureReal_nonneg ?_)
      have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := C b) hV
      have hsub : C b ∩ V ⊆ (C b ∩ U) ∪ ⋃ r ∈ prior, C b ∩ C r := by
        intro u ⟨hu1, hu2⟩
        rcases hVU hu2 with h | h
        · exact Or.inl ⟨hu1, h⟩
        · simp only [mem_iUnion, mem_union, mem_inter_iff, exists_prop] at h ⊢
          obtain ⟨r, hr, hu⟩ := h
          exact Or.inr ⟨r, hr, hu1, hu⟩
      have h1 : μ.real (C b ∩ V) ≤ w b + (prior.map (L b)).sum := by
        refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add (hw b hb) ?_))
        refine (measureReal_biUnion_list_le μ _ prior).trans (List.sum_le_sum fun r hr => ?_)
        exact hL b r hb (hp r hr) fun e => hnd'.1.2 (e ▸ hr)
      linarith [ha b hb]
    have hV' : V ∪ C b ⊆ U ∪ ⋃ r ∈ b :: prior, C r := by
      intro u hu
      rcases hu with hu | hu
      · rcases hVU hu with h | h
        · exact Or.inl h
        · simp only [mem_iUnion, mem_union, exists_prop] at h ⊢
          obtain ⟨r, hr, hu⟩ := h
          exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hu⟩
      · simp only [mem_union, mem_iUnion, exists_prop]
        exact Or.inr ⟨b, List.mem_cons_self, hu⟩
    have hnd2 : (rest ++ b :: prior).Nodup :=
      (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨by simpa [not_or] using hnd'.1,
        hnd'.2⟩)
    have ih := seqR_le C hC U a w L P ha hw hL rest (b :: prior) (V ∪ C b) (hV.union (hC b)) hV'
      (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact hb
        · exact hp r hr) hnd2
    have e : V ∪ C b ∪ ⋃ i ∈ rest, C i = V ∪ ⋃ i ∈ b :: rest, C i := by
      ext u; simp [or_assoc]
    rw [e] at ih
    rw [seqR]
    linarith

/-- **`lem:ds` (a) on the sets `C_i ∖ U`** (the proof of `lem:contraction-bound` (b)): for every
`κ ≥ 1`, `μ(U ∪ ⋃ C_i) ≥ μ(U) + 2S₁/(κ+1) − 2S₂/(κ(κ+1))` whenever `S₁ ≤ Σ μ(C_i ∖ U)` and
`S₂ ≥ Σ_{i<j} μ((C_i ∖ U) ∩ (C_j ∖ U))`. -/
theorem ds_measure {ι : Type} (C : ι → Set Ω) (hC : ∀ i, MeasurableSet (C i)) (U : Set Ω)
    (hU : MeasurableSet U) (l : List ι) {κ : ℕ} (hκ : 1 ≤ κ) {S1 S2 : ℝ}
    (h1 : S1 ≤ (l.map fun i => μ.real (C i \ U)).sum)
    (h2 : pairSum (fun i j => μ.real ((C i \ U) ∩ (C j \ U))) l ≤ S2) :
    μ.real U + (2 / ((κ : ℝ) + 1) * S1 - 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * S2) ≤
      μ.real (U ∪ ⋃ i ∈ l, C i) := by
  set A : Fin l.length → Set Ω := fun j => C l[j.1] \ U with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => (hC _).diff hU
  have hds := ds_ineq_pairs A μ hAm hκ
  have hsum : ∑ j, μ.real (A j) = (l.map fun i => μ.real (C i \ U)).sum :=
    Fin.sum_univ_fun_getElem l fun i => μ.real (C i \ U)
  have hpairs : ∑ p ∈ pairs l.length, μ.real (A p.1 ∩ A p.2) =
      pairSum (fun i j => μ.real ((C i \ U) ∩ (C j \ U))) l :=
    sum_pairs_getElem (fun i j => μ.real ((C i \ U) ∩ (C j \ U))) l
  have hunion : (⋃ j, A j) = (⋃ i ∈ l, C i) \ U := by
    ext u
    simp only [hA, mem_iUnion, mem_sdiff, exists_prop]
    constructor
    · rintro ⟨j, hu, hnu⟩
      exact ⟨⟨l[j.1], List.getElem_mem _, hu⟩, hnu⟩
    · rintro ⟨⟨i, hi, hu⟩, hnu⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
      exact ⟨⟨j, hj⟩, hu, hnu⟩
  have hsplit : μ.real (U ∪ ⋃ i ∈ l, C i) = μ.real U + μ.real ((⋃ i ∈ l, C i) \ U) := by
    rw [← measureReal_union (μ := μ) disjoint_sdiff_right
      ((measurableSet_biUnion_list C hC l).diff hU), union_sdiff_self]
  rw [hsum, hpairs, hunion] at hds
  rw [hsplit]
  have hk1 : (0 : ℝ) ≤ 2 / ((κ : ℝ) + 1) := by positivity
  have hk2 : (0 : ℝ) ≤ 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hk1, mul_le_mul_of_nonneg_left h2 hk2]

end Measure

/-! ### Integer arithmetic of the floors -/

section Ints

theorem cast_ediv_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

/-- `dsGo` is bounded by any `Y ≥ 0` that bounds every Dawson–Sankoff term. -/
theorem dsGo_le {S1 S2 : ℤ} {Y : ℝ} (h0 : 0 ≤ Y)
    (h : ∀ κ : ℕ, 1 ≤ κ → 2 / ((κ : ℝ) + 1) * ((S1 : ℝ) / 2 ^ 40) -
      2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * ((S2 : ℝ) / 2 ^ 40) ≤ Y) :
    ∀ n, (dsGo S1 S2 n : ℝ) / 2 ^ 40 ≤ Y
  | 0 => by simp [dsGo, h0]
  | n + 1 => by
    rw [dsGo, Int.cast_max, ← max_div_div_right (by positivity)]
    refine max_le (dsGo_le h0 h n) ?_
    have hP : (0 : ℤ) < (((n + 1) * (n + 2) : ℕ) : ℤ) := by positivity
    refine (div_le_div_of_nonneg_right (cast_ediv_le _ _ hP) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (h (n + 1) (by omega))
    push_cast
    field_simp
    ring

theorem dsGo_mono {S1 S1' S2 : ℤ} (h : S1 ≤ S1') : ∀ n, dsGo S1 S2 n ≤ dsGo S1' S2 n
  | 0 => le_rfl
  | n + 1 => by
    refine max_le_max (dsGo_mono h n) (Int.ediv_le_ediv (by positivity) ?_)
    have : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by positivity
    nlinarith

theorem dsGo_nonneg (S1 S2 : ℤ) : ∀ n, 0 ≤ dsGo S1 S2 n
  | 0 => le_rfl
  | n + 1 => le_max_of_le_left (dsGo_nonneg S1 S2 n)

theorem lhs_comm (lh : Fin 3 → Fin 3 → ℤ) (a b : Fin 3) : lhs lh a b = lhs lh b a := by
  unfold lhs
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a
  · rw [le_antisymm h1 h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_total a b) (by simp [h1, h2])

theorem pairSum_replicate {β : Type} [AddCommMonoid β] (f : Fin 3 → Fin 3 → β) (a : Fin 3) :
    ∀ n : ℕ, pairSum f (List.replicate n a) = (n * (n - 1) / 2) • f a a
  | 0 => by simp [pairSum_nil]
  | n + 1 => by
    rw [List.replicate_succ, pairSum_cons, pairSum_replicate f a n, List.map_replicate,
      List.sum_replicate, ← add_nsmul]
    congr 1
    rcases n with _ | n
    · rfl
    · have : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + 2 * (n + 1) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
      ring

theorem cross_replicate {β : Type} [AddCommMonoid β] (f : Fin 3 → Fin 3 → β) (a b : Fin 3)
    (m n : ℕ) : ((List.replicate m a).map fun x => ((List.replicate n b).map (f x)).sum).sum =
      (m * n) • f a b := by
  simp only [List.map_replicate, List.sum_replicate]
  rw [smul_smul]

/-- The canonical class list `0^{c₀} 1^{c₁} 2^{c₂}`. -/
def canonTypes (cnt : Fin 3 → ℕ) : List (Fin 3) :=
  List.replicate (cnt 0) 0 ++ List.replicate (cnt 1) 1 ++ List.replicate (cnt 2) 2

theorem count_canonTypes (cnt : Fin 3 → ℕ) (a : Fin 3) : (canonTypes cnt).count a = cnt a := by
  fin_cases a <;> simp [canonTypes, List.count_replicate]

/-- `s2Int` is the pair sum of `lh` over the canonical class list. -/
theorem pairSum_canonTypes (cnt : Fin 3 → ℕ) (lh : Fin 3 → Fin 3 → ℤ) :
    pairSum (lhs lh) (canonTypes cnt) = s2Int cnt lh := by
  simp only [canonTypes, pairSum_append, pairSum_replicate, List.map_append, List.sum_append,
    cross_replicate, s2Int, nsmul_eq_mul]
  simp [lhs]
  ring

end Ints

/-! ### The census floors -/

section Floors

variable {Ecode : Finset (E 5)} {τ : E 5 → Fin 3} {cnt : Fin 3 → ℕ} {q : Fin 3 → Fin 3 → ℝ}
  {x : ℝ} {Clo : ℤ} {lh : Fin 3 → Fin 3 → ℤ}

theorem measurableSet_cap5 (η : E 5) (x : ℝ) : MeasurableSet (cap η x) :=
  (isClosed_cap η x).measurableSet

/-- `G_E(x)` is the measure of the union of the caps, for `x < π`. -/
theorem G_eq_measure_biUnion (Ecode : Finset (E 5)) (hx : x < π) :
    G Ecode x = (omega 5).real (⋃ η ∈ Ecode, cap η x) := by
  rcases Ecode.eq_empty_or_nonempty with rfl | hne
  · have : {u : sphere (0 : E 5) 1 | alphaE (∅ : Finset (E 5)) (u : E 5) ≤ x} = ∅ := by
      ext u; simp [alphaE, hx]
    rw [G, this]; simp
  · rw [G, sublevel_alphaE_eq_biUnion_cap Ecode hne]

/-- The pair bound: `ω(cap(η, x) ∩ cap(η′, x)) ≤ lh(τη, τη′)/2^40` (`lem:app-lens`). -/
theorem lens_pair_le (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a) (hx0 : 0 ≤ x)
    (hx : x ≤ π / 2)
    (hlh : ∀ a b, a ≤ b → 0 < cnt a → 0 < cnt b →
      lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {η η' : E 5} (hη : η ∈ Ecode) (hη' : η' ∈ Ecode) (hne : η ≠ η') :
    (omega 5).real (cap η x ∩ cap η' x) ≤ (lhs lh (τ η) (τ η') : ℝ) / 2 ^ 40 := by
  have h1 := hE.1 η hη
  have h2 := hE.1 η' hη'
  rw [lens_eq_of_angle (by norm_num) h1 h2]
  have hang : angle η η' = Real.arccos ⟪η, η'⟫ := by
    simp [InnerProductGeometry.angle, h1, h2]
  have hlb : Real.arccos (q (τ η) (τ η')) ≤ angle η η' := by
    rw [hang]; exact Real.arccos_le_arccos (hE.2.2 η hη η' hη' hne)
  have hmono : lens 5 x (angle η η') ≤ lens 5 x (Real.arccos (q (τ η) (τ η'))) :=
    lens_antitone (by norm_num) hx0 hx ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩ hlb
  have hc : ∀ ζ ∈ Ecode, 0 < cnt (τ ζ) := fun ζ hζ => by
    rw [← hE.2.1 (τ ζ)]
    exact Finset.card_pos.2 ⟨ζ, Finset.mem_filter.2 ⟨hζ, rfl⟩⟩
  refine hmono.trans ?_
  unfold lhs
  split_ifs with hab
  · exact hlh _ _ hab (hc η hη) (hc η' hη')
  · rw [hq]; exact hlh _ _ (not_le.1 hab).le (hc η' hη') (hc η hη)

/-- `ω(cap(η, x) ∩ ⋃_{η′ ∈ A} cap(η′, x)) ≤ Σ_{a ∈ A} lh(τη, a)/2^40`. -/
theorem capA_le (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a) (hx0 : 0 ≤ x)
    (hx : x ≤ π / 2)
    (hlh : ∀ a b, a ≤ b → 0 < cnt a → 0 < cnt b →
      lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {A : Finset (E 5)} (hA : A ⊆ Ecode) {Atypes : List (Fin 3)}
    (hAt : A.val.map τ = (Atypes : Multiset (Fin 3))) {η : E 5} (hη : η ∈ Ecode) (hηA : η ∉ A) :
    (omega 5).real (cap η x ∩ ⋃ η' ∈ A, cap η' x) ≤ (aSum lh Atypes (τ η) : ℝ) / 2 ^ 40 := by
  rw [inter_iUnion₂]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun η' hη' =>
    lens_pair_le hE hq hx0 hx hlh hη (hA hη') fun e => hηA (e ▸ hη')).trans (le_of_eq ?_)
  rw [← Finset.sum_div]
  congr 1
  rw [aSum, Int.cast_list_sum, List.map_map, Finset.sum_eq_multiset_sum, ← Multiset.sum_coe,
    ← Multiset.map_coe, ← hAt, Multiset.map_map]
  rfl

/-- The A-part, the B-enumeration and the union: `G_E(x) = ω(U_A ∪ ⋃_{η ∈ lp} cap(η, x))`. -/
theorem G_eq_union_split (hx : x ≤ π / 2) {A : Finset (E 5)} (hA : A ⊆ Ecode) {lp : List (E 5)}
    (hlp : (lp : Multiset (E 5)) = (Ecode \ A).val) :
    G Ecode x = (omega 5).real ((⋃ η ∈ A, cap η x) ∪ ⋃ η ∈ lp, cap η x) := by
  rw [G_eq_measure_biUnion Ecode (by linarith [Real.pi_pos])]
  congr 1
  ext u
  have hmem : ∀ η, η ∈ lp ↔ η ∈ Ecode \ A := fun η => by
    rw [← Multiset.mem_coe, hlp, Finset.mem_val]
  simp only [mem_union, mem_iUnion, exists_prop, hmem, Finset.mem_sdiff]
  constructor
  · rintro ⟨η, hη, hu⟩
    by_cases hηA : η ∈ A
    · exact Or.inl ⟨η, hηA, hu⟩
    · exact Or.inr ⟨η, ⟨hη, hηA⟩, hu⟩
  · rintro (⟨η, hη, hu⟩ | ⟨η, ⟨hη, _⟩, hu⟩)
    · exact ⟨η, hA hη, hu⟩
    · exact ⟨η, hη, hu⟩

/-- `seqR` at the census constants is the integer `seqGo` over the classes, divided by `2^40`. -/
theorem seqR_eq_seqGo (Atypes : List (Fin 3)) :
    ∀ (lp prior : List (E 5)),
      seqR (fun _ => (Clo : ℝ) / 2 ^ 40) (fun η => (aSum lh Atypes (τ η) : ℝ) / 2 ^ 40)
        (fun η η' => (lhs lh (τ η) (τ η') : ℝ) / 2 ^ 40) prior lp =
      (seqGo lh Clo Atypes (prior.map τ) (lp.map τ) : ℝ) / 2 ^ 40
  | [], prior => by simp [seqR, seqGo]
  | b :: rest, prior => by
    rw [seqR, List.map_cons, seqGo, seqR_eq_seqGo Atypes rest (b :: prior), List.map_cons]
    have e1 : (prior.map fun η' => (lhs lh (τ b) (τ η') : ℝ) / 2 ^ 40).sum =
        (aSum lh (prior.map τ) (τ b) : ℝ) / 2 ^ 40 := by
      rw [sum_map_div, aSum, Int.cast_list_sum, List.map_map, List.map_map]
      rfl
    rw [e1, Int.cast_add, Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_sub, add_div,
      ← max_div_div_right (by positivity), zero_div, sub_div, sub_div]

/-- **`lem:contraction-bound` (a)** for a typed code, with the `A`-part left as the measure of
the union of its caps: for every enumeration of `B = E ∖ A` whose class sequence is `Bord`,
`G_E(x) ≥ ω(⋃_{η ∈ A} cap(η, x)) + Σ_s (C − Σ_{j ∈ A} ℓ_{i_s j} − Σ_{r < s} ℓ_{i_s i_r})₊`, with
`C̄lo/2^40` for `C` and `lh/2^40` for the lenses. -/
theorem seq_contraction_present (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a)
    (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → 0 < cnt a → 0 < cnt b →
      lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {A : Finset (E 5)} (hA : A ⊆ Ecode) {Atypes Bord : List (Fin 3)}
    (hAt : A.val.map τ = (Atypes : Multiset (Fin 3)))
    (hBt : (Ecode \ A).val.map τ = (Bord : Multiset (Fin 3))) :
    (omega 5).real (⋃ η ∈ A, cap η x) + (seqInt lh Clo Atypes Bord : ℝ) / 2 ^ 40 ≤ G Ecode x := by
  obtain ⟨lp, hlp, hmap⟩ := exists_list_of_map_eq Bord _ hBt
  have hmem : ∀ η, η ∈ lp ↔ η ∈ Ecode \ A := fun η => by
    rw [← Multiset.mem_coe, hlp, Finset.mem_val]
  have hnd : lp.Nodup := by rw [← Multiset.coe_nodup, hlp]; exact (Ecode \ A).nodup
  have hUm : MeasurableSet (⋃ η ∈ A, cap η x) :=
    Finset.measurableSet_biUnion A fun η _ => measurableSet_cap5 η x
  have key := seqR_le (omega 5) (fun η => cap η x) (fun η => measurableSet_cap5 η x)
    (⋃ η ∈ A, cap η x) (fun _ => (Clo : ℝ) / 2 ^ 40)
    (fun η => (aSum lh Atypes (τ η) : ℝ) / 2 ^ 40)
    (fun η η' => (lhs lh (τ η) (τ η') : ℝ) / 2 ^ 40) (fun η => η ∈ Ecode \ A)
    (fun η hη => hClo.trans (omega_cap (by norm_num) (hE.1 η (Finset.mem_sdiff.1 hη).1) hx0
      (by linarith [Real.pi_pos])).ge)
    (fun η hη => capA_le hE hq hx0 hx hlh hA hAt (Finset.mem_sdiff.1 hη).1
      (Finset.mem_sdiff.1 hη).2)
    (fun η η' hη hη' hne => lens_pair_le hE hq hx0 hx hlh (Finset.mem_sdiff.1 hη).1
      (Finset.mem_sdiff.1 hη').1 hne)
    lp [] _ hUm (by simp) (fun η hη => (hmem η).1 hη) (by simp) (by simpa using hnd)
  rw [seqR_eq_seqGo Atypes lp [], List.map_nil, hmap] at key
  rw [G_eq_union_split hx hA hlp]
  exact key

/-- **`bfInt` is a floor** (`lem:contraction-bound` (a) with `A = ∅`, the sequential Bonferroni
bound): for an `order` listing each class `a` exactly `cnt a` times,
`bfInt order C̄lo lh / 2^40 ≤ G_E(x)`. -/
theorem bf_floor_sound_present (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a)
    (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → 0 < cnt a → 0 < cnt b →
      lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {order : List (Fin 3)} (hord : orderOk cnt order = true) :
    (bfInt order Clo lh : ℝ) / 2 ^ 40 ≤ G Ecode x := by
  have hcount : ∀ a, order.count a = cnt a := by
    simp only [orderOk, Bool.and_eq_true, beq_iff_eq] at hord
    intro a; fin_cases a
    · exact hord.1.1
    · exact hord.1.2
    · exact hord.2
  have hBt : (Ecode \ ∅).val.map τ = (order : Multiset (Fin 3)) := by
    rw [Finset.sdiff_empty]
    ext a
    rw [Multiset.coe_count, hcount, Multiset.count_map, ← hE.2.1 a, Finset.card_def,
      Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun η _ => eq_comm
  have h := seq_contraction_present hE hq hx0 hx hClo hlh (Finset.empty_subset Ecode) (Atypes := [])
    (by simp) hBt
  simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measureReal_empty,
    zero_add] at h
  refine le_trans ?_ h
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) (by positivity)

/-- **`lamInt` is the leftover floor** (`lem:contraction-bound` (b)), with the `A`-part left as
the measure of the union of its caps: `G_E(x) ≥ ω(⋃_{η ∈ A} cap(η, x)) + DS(S₁′, S₂′)` with
`S₁′ = Σ_{b ∈ B} (C − Σ_{a ∈ A} ℓ_ba)₊` and `S₂′ = Σ_{b < b′ ∈ B} ℓ_bb′`, at `C̄lo/2^40` and
`lh/2^40`. -/
theorem lam_floor_sound_present (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a)
    (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → 0 < cnt a → 0 < cnt b →
      lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {A : Finset (E 5)} (hA : A ⊆ Ecode) {Atypes Btypes : List (Fin 3)}
    (hAt : A.val.map τ = (Atypes : Multiset (Fin 3)))
    (hBt : (Ecode \ A).val.map τ = (Btypes : Multiset (Fin 3))) :
    (omega 5).real (⋃ η ∈ A, cap η x) + (lamInt Atypes Btypes Clo lh : ℝ) / 2 ^ 40 ≤
      G Ecode x := by
  obtain ⟨lp, hlp, hmap⟩ := exists_list_of_map_eq Btypes _ hBt
  have hmem : ∀ η, η ∈ lp ↔ η ∈ Ecode \ A := fun η => by
    rw [← Multiset.mem_coe, hlp, Finset.mem_val]
  have hnd : lp.Nodup := by rw [← Multiset.coe_nodup, hlp]; exact (Ecode \ A).nodup
  set U := ⋃ η ∈ A, cap η x with hU
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion A fun η _ => measurableSet_cap5 η x
  have hsplit := G_eq_union_split hx hA hlp
  rw [← hU] at hsplit
  rw [hsplit]
  have hperm : (lp.map τ).Perm Btypes := by
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, hlp, hBt]
  -- `S₁′` and `S₂′` against the measures
  have h1 : (s1Int lh Clo Atypes Btypes : ℝ) / 2 ^ 40 ≤
      (lp.map fun η => (omega 5).real (cap η x \ U)).sum := by
    rw [s1Int, ← (hperm.map _).sum_eq, List.map_map, Int.cast_list_sum, List.map_map,
      ← sum_map_div]
    refine List.sum_le_sum fun η hη => ?_
    have hηE := (Finset.mem_sdiff.1 ((hmem η).1 hη))
    have hcap := omega_cap (by norm_num) (hE.1 η hηE.1) hx0 (by linarith [Real.pi_pos])
    have hA' := capA_le hE hq hx0 hx hlh hA hAt hηE.1 hηE.2
    have hsd := measureReal_inter_add_sdiff (μ := omega 5) (s := cap η x) hUm
    simp only [Function.comp_apply, Int.cast_max, Int.cast_zero, Int.cast_sub]
    rw [← max_div_div_right (by positivity), zero_div, sub_div]
    exact max_le measureReal_nonneg (by linarith)
  have h2 : pairSum (fun η η' => (omega 5).real ((cap η x \ U) ∩ (cap η' x \ U))) lp ≤
      ((pairSum (lhs lh) Btypes : ℤ) : ℝ) / 2 ^ 40 := by
    rw [← pairSum_perm (lhs_comm lh) hperm, pairSum_map, cast_pairSum, ← pairSum_div]
    refine pairSum_le hnd fun η hη η' hη' hne => ?_
    refine (measureReal_mono (inter_subset_inter sdiff_subset sdiff_subset)).trans ?_
    exact lens_pair_le hE hq hx0 hx hlh (Finset.mem_sdiff.1 ((hmem η).1 hη)).1
      (Finset.mem_sdiff.1 ((hmem η').1 hη')).1 hne
  have hU0 : (omega 5).real U ≤ (omega 5).real (U ∪ ⋃ η ∈ lp, cap η x) :=
    measureReal_mono subset_union_left
  have hY : ∀ κ : ℕ, 1 ≤ κ →
      2 / ((κ : ℝ) + 1) * ((s1Int lh Clo Atypes Btypes : ℝ) / 2 ^ 40) -
        2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * (((pairSum (lhs lh) Btypes : ℤ) : ℝ) / 2 ^ 40) ≤
      (omega 5).real (U ∪ ⋃ η ∈ lp, cap η x) - (omega 5).real U := by
    intro κ hκ
    have := ds_measure (omega 5) (fun η => cap η x) (fun η => measurableSet_cap5 η x) U hUm lp
      hκ h1 h2
    linarith
  have := dsGo_le (sub_nonneg.2 hU0) hY Btypes.length
  rw [lamInt]
  linarith

/-- **`dsInt` is a floor** (`lem:ds` (b)): with `k = c₀ + c₁ + c₂` points,
`dsInt k C̄lo (s2Int cnt lh) / 2^40 ≤ G_E(x)`. -/
theorem ds_floor_sound_present (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a)
    (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → 0 < cnt a → 0 < cnt b →
      lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40) :
    (dsInt (cnt 0 + cnt 1 + cnt 2) Clo (s2Int cnt lh) : ℝ) / 2 ^ 40 ≤ G Ecode x := by
  have hBt : (Ecode \ ∅).val.map τ = (canonTypes cnt : Multiset (Fin 3)) := by
    rw [Finset.sdiff_empty]
    ext a
    rw [Multiset.coe_count, count_canonTypes, Multiset.count_map, ← hE.2.1 a, Finset.card_def,
      Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun η _ => eq_comm
  have h := lam_floor_sound_present hE hq hx0 hx hClo hlh (Finset.empty_subset Ecode) (Atypes := [])
    (by simp) hBt
  simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measureReal_empty,
    zero_add] at h
  refine le_trans ?_ h
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hlen : (canonTypes cnt).length = cnt 0 + cnt 1 + cnt 2 := by
    simp [canonTypes, add_assoc]
  have hs1 : ((cnt 0 + cnt 1 + cnt 2 : ℕ) : ℤ) * Clo ≤ s1Int lh Clo [] (canonTypes cnt) := by
    rw [s1Int, ← hlen]
    simp only [aSum, List.map_nil, List.sum_nil, sub_zero, List.map_const', List.sum_replicate,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  rw [dsInt, lamInt, pairSum_canonTypes, hlen]
  exact_mod_cast (min_le_right _ _).trans (dsGo_mono hs1 _)

/-! ### The statements with a lens bound at every class pair

The `_present` forms above need the lens bound `lh` only at the pairs of classes that occur in the
code. The forms below take it at every pair `a ≤ b`. -/

/-- **`lem:contraction-bound` (a)**: `seq_contraction_present` with the lens bound at every pair. -/
theorem seq_contraction (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a) (hx0 : 0 ≤ x)
    (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {A : Finset (E 5)} (hA : A ⊆ Ecode) {Atypes Bord : List (Fin 3)}
    (hAt : A.val.map τ = (Atypes : Multiset (Fin 3)))
    (hBt : (Ecode \ A).val.map τ = (Bord : Multiset (Fin 3))) :
    (omega 5).real (⋃ η ∈ A, cap η x) + (seqInt lh Clo Atypes Bord : ℝ) / 2 ^ 40 ≤ G Ecode x :=
  seq_contraction_present hE hq hx0 hx hClo (fun a b hab _ _ => hlh a b hab) hA hAt hBt

/-- **`bfInt` is a floor**: `bf_floor_sound_present` with the lens bound at every pair. -/
theorem bf_floor_sound (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a) (hx0 : 0 ≤ x)
    (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {order : List (Fin 3)} (hord : orderOk cnt order = true) :
    (bfInt order Clo lh : ℝ) / 2 ^ 40 ≤ G Ecode x :=
  bf_floor_sound_present hE hq hx0 hx hClo (fun a b hab _ _ => hlh a b hab) hord

/-- **`lamInt` is the leftover floor** (`lem:contraction-bound` (b)): `lam_floor_sound_present`
with the lens bound at every pair. -/
theorem lam_floor_sound (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a) (hx0 : 0 ≤ x)
    (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40)
    {A : Finset (E 5)} (hA : A ⊆ Ecode) {Atypes Btypes : List (Fin 3)}
    (hAt : A.val.map τ = (Atypes : Multiset (Fin 3)))
    (hBt : (Ecode \ A).val.map τ = (Btypes : Multiset (Fin 3))) :
    (omega 5).real (⋃ η ∈ A, cap η x) + (lamInt Atypes Btypes Clo lh : ℝ) / 2 ^ 40 ≤
      G Ecode x :=
  lam_floor_sound_present hE hq hx0 hx hClo (fun a b hab _ _ => hlh a b hab) hA hAt hBt

/-- **`dsInt` is a floor** (`lem:ds` (b)): `ds_floor_sound_present` with the lens bound at every
pair. -/
theorem ds_floor_sound (hE : TypedCode Ecode τ cnt q) (hq : ∀ a b, q a b = q b a) (hx0 : 0 ≤ x)
    (hx : x ≤ π / 2) (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 x)
    (hlh : ∀ a b, a ≤ b → lens 5 x (Real.arccos (q a b)) ≤ (lh a b : ℝ) / 2 ^ 40) :
    (dsInt (cnt 0 + cnt 1 + cnt 2) Clo (s2Int cnt lh) : ℝ) / 2 ^ 40 ≤ G Ecode x :=
  ds_floor_sound_present hE hq hx0 hx hClo (fun a b hab _ _ => hlh a b hab)

end Floors

end Sausage.Census
