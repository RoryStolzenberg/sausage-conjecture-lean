import Mathlib

/-!
# The sequential Bonferroni lower bound for a finite union

For sets `C_s` in a finite measure space, listed in an order, `μ(⋃_s C_s) = Σ_s μ(C_s ∖ ⋃_{r<s} C_r)` and
each term is `μ(C_s) − μ(C_s ∩ ⋃_{r<s} C_r) ≥ 0`. With a lower bound `a_s ≤ μ(C_s)` and an upper bound
`U_s ≥ μ(C_s ∩ ⋃_{r<s} C_r)` the term is at least `(a_s − U_s)₊`. The upper bound used by the census
checker is inclusion–exclusion over the OVERLAPPING priors (`ov s r = false` certifies `μ(C_s ∩ C_r) = 0`):
with at most three of them, exactly `Σ lens − Σ triple + quad`, where `lens ≥ μ(C_s ∩ C_r)`,
`tri ≤ μ(C_s ∩ C_r ∩ C_r')` and `quad ≥ μ(C_s ∩ C_r ∩ C_r' ∩ C_r'')`; with more, Boole's `Σ lens`.
The triple-corrected form is used only when the flag `useTri` is on.

`seqR` mirrors the checker's `seqGo`/`overlapTerm` (`Census/BonfLeaf.lean`) with real inputs; the
checker's integer values are cast into it in `Census/BonfLeafSound.lean`.
-/

namespace Sausage.Census.BonfLeaf.BonfReal

open MeasureTheory Set

/-- `U_s` for the (overlapping) priors `prior` of cap `s`: `Σ L s r`, and when `useTri` with at most three
priors, `− Σ tri + quad`. -/
noncomputable def overlapR (L : ℕ → ℕ → ℝ) (tri : ℕ → ℕ → ℕ → ℝ) (quad : ℕ → ℕ → ℕ → ℕ → ℝ)
    (useTri : Bool) (s : ℕ) (prior : List ℕ) : ℝ :=
  let pairSum := (prior.map (L s)).sum
  if useTri then
    match prior with
    | [] => pairSum
    | [_] => pairSum
    | [r, r'] => pairSum - tri s r r'
    | [r, r', r''] => pairSum - tri s r r' - tri s r r'' - tri s r' r'' + quad s r r' r''
    | _ => pairSum
  else pairSum

/-- `Σ_s (a_s − U_s)₊` along the order; `prev` holds the processed indices (latest first). -/
noncomputable def seqR (a : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (tri : ℕ → ℕ → ℕ → ℝ)
    (quad : ℕ → ℕ → ℕ → ℕ → ℝ) (ov : ℕ → ℕ → Bool) (useTri : Bool) :
    List ℕ → List ℕ → ℝ → ℝ
  | [], _, acc => acc
  | s :: rest, prev, acc =>
    seqR a L tri quad ov useTri rest (s :: prev)
      (acc + max (a s - overlapR L tri quad useTri s (prev.filter (ov s))) 0)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- Boole's inequality along a list, with per-set upper bounds. -/
private lemma measureReal_biUnion_list_le (D : ℕ → Set X) (f : ℕ → ℝ)
    (hf : ∀ r, μ.real (D r) ≤ f r) (l : List ℕ) :
    μ.real (⋃ r ∈ l, D r) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have e : (⋃ x ∈ r :: l, D x) = D r ∪ ⋃ x ∈ l, D x := by
      ext x; simp
    rw [e, List.map_cons, List.sum_cons]
    exact (measureReal_union_le _ _).trans (add_le_add (hf r) ih)

/-- Dropping the priors `r` with `ov s r = false` (null overlaps) does not lower the measure of the
overlap of `C s` with the union of the priors. -/
private lemma measureReal_inter_biUnion_le_filter {C : ℕ → Set X} {ov : ℕ → ℕ → Bool}
    (hov : ∀ s r, ov s r = false → μ (C s ∩ C r) = 0) (s : ℕ) (prev : List ℕ) :
    μ.real (C s ∩ ⋃ r ∈ prev, C r) ≤ μ.real (⋃ r ∈ prev.filter (ov s), C s ∩ C r) := by
  set N : Set X := ⋃ r ∈ prev, ⋃ (_ : ov s r = false), C s ∩ C r with hN
  have hN0 : μ N = 0 :=
    measure_iUnion_null fun r => measure_iUnion_null fun _ => measure_iUnion_null fun h => hov s r h
  have hsub : C s ∩ ⋃ r ∈ prev, C r ⊆ (⋃ r ∈ prev.filter (ov s), C s ∩ C r) ∪ N := by
    intro x hx
    simp only [mem_inter_iff, mem_iUnion, exists_prop] at hx
    obtain ⟨hxs, r, hr, hxr⟩ := hx
    cases h : ov s r
    · right
      simp only [hN, mem_iUnion, exists_prop]
      exact ⟨r, hr, h, hxs, hxr⟩
    · left
      simp only [mem_iUnion, exists_prop, List.mem_filter]
      exact ⟨r, ⟨hr, h⟩, hxs, hxr⟩
  calc μ.real (C s ∩ ⋃ r ∈ prev, C r)
      ≤ μ.real ((⋃ r ∈ prev.filter (ov s), C s ∩ C r) ∪ N) := measureReal_mono hsub
    _ ≤ μ.real (⋃ r ∈ prev.filter (ov s), C s ∩ C r) + μ.real N := measureReal_union_le _ _
    _ = μ.real (⋃ r ∈ prev.filter (ov s), C s ∩ C r) := by
      rw [measureReal_def μ N, hN0, ENNReal.toReal_zero, add_zero]

/-- `overlapR` bounds the measure of the overlap of `C s` with the union of the listed priors. -/
private lemma measureReal_biUnion_le_overlapR {C : ℕ → Set X} (hC : ∀ i, MeasurableSet (C i))
    {L : ℕ → ℕ → ℝ} (hL : ∀ s r, μ.real (C s ∩ C r) ≤ L s r)
    {tri : ℕ → ℕ → ℕ → ℝ} (htri : ∀ s r r', tri s r r' ≤ μ.real (C s ∩ C r ∩ C r'))
    {quad : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hquad : ∀ s r r' r'', μ.real (C s ∩ C r ∩ C r' ∩ C r'') ≤ quad s r r' r'')
    (useTri : Bool) (s : ℕ) (prior : List ℕ) :
    μ.real (⋃ r ∈ prior, C s ∩ C r) ≤ overlapR L tri quad useTri s prior := by
  have boole := measureReal_biUnion_list_le (μ := μ) (fun r => C s ∩ C r) (L s) (hL s) prior
  cases useTri
  · simpa [overlapR] using boole
  rcases prior with _ | ⟨r, _ | ⟨r', _ | ⟨r'', _ | ⟨r''', l⟩⟩⟩⟩
  · simp [overlapR]
  · simpa [overlapR] using boole
  · -- two priors: exact inclusion–exclusion
    have e : (⋃ x ∈ [r, r'], C s ∩ C x) = (C s ∩ C r) ∪ (C s ∩ C r') := by ext x; simp
    have ei : (C s ∩ C r) ∩ (C s ∩ C r') = C s ∩ C r ∩ C r' := by ext x; simp; tauto
    have hu := measureReal_union_add_inter' (μ := μ) (t := C s ∩ C r') ((hC s).inter (hC r))
    rw [ei] at hu
    rw [e]
    simp only [overlapR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte]
    have := hL s r; have := hL s r'; have := htri s r r'
    linarith
  · -- three priors: exact inclusion–exclusion
    set A := C s ∩ C r
    set B := C s ∩ C r'
    set D := C s ∩ C r''
    have e : (⋃ x ∈ [r, r', r''], C s ∩ C x) = A ∪ (B ∪ D) := by ext x; simp [A, B, D]
    have eAB : A ∩ B = C s ∩ C r ∩ C r' := by ext x; simp [A, B]; tauto
    have eAD : A ∩ D = C s ∩ C r ∩ C r'' := by ext x; simp [A, D]; tauto
    have eBD : B ∩ D = C s ∩ C r' ∩ C r'' := by ext x; simp [B, D]; tauto
    have eABD : (A ∩ B) ∩ (A ∩ D) = C s ∩ C r ∩ C r' ∩ C r'' := by ext x; simp [A, B, D]; tauto
    have eAu : A ∩ (B ∪ D) = (A ∩ B) ∪ (A ∩ D) := inter_union_distrib_left _ _ _
    have h1 := measureReal_union_add_inter' (μ := μ) (t := B ∪ D) ((hC s).inter (hC r))
    have h2 := measureReal_union_add_inter' (μ := μ) (t := D) ((hC s).inter (hC r'))
    have h3 := measureReal_union_add_inter' (μ := μ) (t := A ∩ D)
      (((hC s).inter (hC r)).inter ((hC s).inter (hC r')))
    rw [eAu] at h1
    rw [eBD] at h2
    rw [eABD, eAB, eAD] at h3
    rw [eAB, eAD] at h1
    rw [e]
    simp only [overlapR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte]
    have := hL s r; have := hL s r'; have := hL s r''
    have := htri s r r'; have := htri s r r''; have := htri s r' r''
    have := hquad s r r' r''
    linarith
  · simpa [overlapR] using boole

/-- The invariant of `seqR`: started from a lower bound on the measure of the union over `prev`, it
ends at a lower bound on the measure of the union over `rest` and `prev` together. -/
private lemma seqR_le_aux {C : ℕ → Set X} (hC : ∀ i, MeasurableSet (C i))
    {a : ℕ → ℝ} (ha : ∀ s, a s ≤ μ.real (C s))
    {L : ℕ → ℕ → ℝ} (hL : ∀ s r, μ.real (C s ∩ C r) ≤ L s r)
    {ov : ℕ → ℕ → Bool} (hov : ∀ s r, ov s r = false → μ (C s ∩ C r) = 0)
    {tri : ℕ → ℕ → ℕ → ℝ} (htri : ∀ s r r', tri s r r' ≤ μ.real (C s ∩ C r ∩ C r'))
    {quad : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hquad : ∀ s r r' r'', μ.real (C s ∩ C r ∩ C r' ∩ C r'') ≤ quad s r r' r'')
    (useTri : Bool) (rest : List ℕ) :
    ∀ (prev : List ℕ) (acc : ℝ), acc ≤ μ.real (⋃ r ∈ prev, C r) →
      seqR a L tri quad ov useTri rest prev acc ≤
        μ.real ((⋃ r ∈ rest, C r) ∪ ⋃ r ∈ prev, C r) := by
  induction rest with
  | nil => intro prev acc h; simpa [seqR] using h
  | cons s rest ih =>
    intro prev acc hacc
    set V : Set X := ⋃ r ∈ prev, C r with hV
    have eV : (⋃ r ∈ s :: prev, C r) = C s ∪ V := by ext x; simp [hV]
    have eC : (⋃ r ∈ s :: rest, C r) = C s ∪ ⋃ r ∈ rest, C r := by ext x; simp
    have eR : (⋃ r ∈ rest, C r) ∪ (⋃ r ∈ s :: prev, C r) = (⋃ r ∈ s :: rest, C r) ∪ V := by
      rw [eV, eC, union_left_comm, union_assoc]
    have hU : μ.real (C s ∩ V) ≤ overlapR L tri quad useTri s (prev.filter (ov s)) :=
      (measureReal_inter_biUnion_le_filter hov s prev).trans
        (measureReal_biUnion_le_overlapR hC hL htri hquad useTri s _)
    have hsub : μ.real (C s ∩ V) ≤ μ.real (C s) := measureReal_mono inter_subset_left (measure_ne_top _ _)
    have hu := measureReal_union_add_inter' (μ := μ) (t := V) (hC s) (measure_ne_top _ _)
      (measure_ne_top _ _)
    have step : acc + max (a s - overlapR L tri quad useTri s (prev.filter (ov s))) 0 ≤
        μ.real (⋃ r ∈ s :: prev, C r) := by
      rw [eV]
      have := ha s
      rcases le_total (a s - overlapR L tri quad useTri s (prev.filter (ov s))) 0 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have := ih (s :: prev) _ step
    simp only [seqR]
    rwa [eR] at this

/-- **The sequential Bonferroni bound**: under the stated bounds on the measures of the sets, their
pairwise, triple and four-fold intersections, `seqR` is a lower bound on the measure of the union of the
listed sets (any order, repetitions allowed). -/
theorem seqR_le_measure_biUnion {C : ℕ → Set X} (hC : ∀ i, MeasurableSet (C i))
    {a : ℕ → ℝ} (ha : ∀ s, a s ≤ μ.real (C s))
    {L : ℕ → ℕ → ℝ} (hL : ∀ s r, μ.real (C s ∩ C r) ≤ L s r)
    {ov : ℕ → ℕ → Bool} (hov : ∀ s r, ov s r = false → μ (C s ∩ C r) = 0)
    {tri : ℕ → ℕ → ℕ → ℝ} (htri : ∀ s r r', tri s r r' ≤ μ.real (C s ∩ C r ∩ C r'))
    {quad : ℕ → ℕ → ℕ → ℕ → ℝ} (hquad : ∀ s r r' r'', μ.real (C s ∩ C r ∩ C r' ∩ C r'') ≤ quad s r r' r'')
    (useTri : Bool) (ord : List ℕ) :
    seqR a L tri quad ov useTri ord [] 0 ≤ μ.real (⋃ s ∈ ord, C s) := by
  have h := seqR_le_aux hC ha hL hov htri hquad useTri ord [] 0 (by simp)
  simpa using h

end Sausage.Census.BonfLeaf.BonfReal
