import SausageLean.Trk.Poly

/-!
# The dissection covers: every point of a bounded `rows` lies in some flag's simplex
(`ssec:rogers`)

Backward induction on the level `k = n, n−1, …, 0` of the statement

> for every flag `L` whose first `k` faces `face (pref L j)`, `j ≤ k`, are nonempty, every
> `z ∈ face (pref L k)` with `adim (face (pref L k)) ≤ n − k`, and every
> `p ∈ convexHull {vert L 0, …, vert L k, z}`, there is a flag `L' ∈ flags n s` agreeing with
> `L` below `k` with `p ∈ simplex L'`.

* `k = n`: `adim ≤ 0` makes the face a singleton (`subsingleton_of_adim_eq_zero`), so
  `z = vert L n` and `p ∈ convexHull (range (vertF L))`; `L' = L` (all faces nonempty, so `L` is
  `Live`; `L ∈ flags` needs its entries in `s` — pad any entry outside `s` by an element of `s`,
  which changes no prefix below `n`… or keep the invariant `L ∈ flags n s` throughout).
* `k < n`, `z = vert L k`: `p ∈ convexHull {vert L 0..k}`; pad the flag by repeating `L (k−1)`
  (or any element of `s` when `k = 0`; `s ≠ ∅` since `rows` is bounded and `W` nontrivial when
  `n ≥ 1`) from position `k` on: the faces from level `k` on are all `face (pref L k)` (the
  inserted rows are already in the prefix, or — for `k = 0` — hmm: for `k = 0` and a row `i ∈ s`,
  `face {i}` may differ from `rows`; use instead the padding by the exit construction below with
  `z = vert L 0 = p`… simplest: when `z = vert L k`, descend with the SAME `z` and the next row
  chosen by `exists_exit` from `vert L k` through any other point of the face if one exists, or
  the face is a singleton and every continuation is live with repeated vertices). Choose the
  cleanest formulation; the lemma statement below is what must come out.
* `k < n`, `z ≠ vert L k`: `exists_exit` from `c = vert L k` through `z` in the bounded face
  gives `z' = c + t(z − c) ∈ face (pref L k)`, `t ≥ 1`, tight for a row `i ∈ s` with
  `⟪z − c, m i⟫ > 0`, so `⟪c, m i⟫ < h i` (`inner_lt_of_tight_of_pos`). Set `L' = update L k i`
  (`pref L' (k+1) = insert i (pref L k)`, `face = face (pref L k) ∩ {tight i}` by `face_insert`,
  nonempty as it contains `z'`, and of `adim ≤ n − k − 1` by `adim_inter_lt`), and
  `p ∈ convexHull {c_0..c_k, z} ⊆ convexHull {c_0..c_k, z'}` because `z ∈ segment c z'`
  (`t ≥ 1`). Apply the induction hypothesis at level `k + 1` with `z'`.

Lane `leantrk`, 2026-10-07. Helper: `leantrk-cover`.
-/

open Set MeasureTheory

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

open Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι → W} {h : ι → ℝ}

omit [FiniteDimensional ℝ W] in
/-- The vertices of a flag, as the image of `Iic n` under `vert`. -/
private lemma aux_dc_range_vertF {n : ℕ} (L : Fin n → ι) :
    range (vertF s m h L) = vert s m h L '' Iic n := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.1 k.2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, Nat.lt_succ_iff.2 hk⟩, rfl⟩

/-- In dimension `n ≥ 1`, a bounded nonempty `rows` has a row `i ∈ s` whose face `{i}` is
nonempty: either some row is tight at the given point `c`, or `c` has a neighbourhood segment
inside `rows`, and the ray exit from `c` through another point of `rows` is tight for a row. -/
private lemma aux_dc_row {n : ℕ} (hfr : Module.finrank ℝ W = n)
    (hn : 0 < n) (hb : Bornology.IsBounded (rows s m h)) {c : W} (hc : c ∈ rows s m h) :
    ∃ i ∈ s, (face s m h (insert i ∅)).Nonempty := by
  by_cases ht : ∃ i ∈ s, tight m h i c
  · obtain ⟨i, hi, hti⟩ := ht
    exact ⟨i, hi, c, by rw [face_insert, face_empty]; exact ⟨hc, hti⟩⟩
  · push Not at ht
    have hstrict : ∀ i ∈ s, ⟪c, m i⟫ < h i := fun i hi => lt_of_le_of_ne (hc i hi) (ht i hi)
    have : Nontrivial W := Module.finrank_pos_iff.1 (hfr ▸ hn)
    obtain ⟨d, hd⟩ := exists_ne (0 : W)
    have hev : ∀ i ∈ s, ∀ᶠ ε in nhds (0 : ℝ), ⟪c + ε • d, m i⟫ < h i := by
      intro i hi
      have hcont : Continuous fun ε : ℝ => ⟪c + ε • d, m i⟫ :=
        (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
      have ht0 := hcont.tendsto 0
      simp only [zero_smul, add_zero] at ht0
      exact ht0.eventually (gt_mem_nhds (hstrict i hi))
    have hall := (Filter.eventually_all_finset s).2 hev
    obtain ⟨ε, hε, hεpos⟩ :=
      ((hall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    have hy : c + ε • d ∈ face s m h ∅ := by
      rw [face_empty]; exact fun i hi => (hε i hi).le
    have hyc : c + ε • d ≠ c := by
      intro heq
      simp [hd, hεpos.ne'] at heq
    have hcF : c ∈ face s m h ∅ := by rw [face_empty]; exact hc
    have hbF : Bornology.IsBounded (face s m h ∅) := by rw [face_empty]; exact hb
    obtain ⟨t, -, hzF, i, hi, htight, -⟩ := exists_exit hbF hcF hy hyc
    exact ⟨i, hi, _, by rw [face_insert]; exact ⟨hzF, htight⟩⟩

omit [FiniteDimensional ℝ W] in
/-- Padding: a flag whose faces up to level `k` are nonempty, and a row `i₀ ∈ s` with
`face (insert i₀ (pref L k))` nonempty, extend (by repeating `i₀` from position `k` on) to a
LIVE flag of `s^n` with the same vertices up to level `k`. -/
private lemma aux_dc_pad {n : ℕ} (L : Fin n → ι) (hLs : ∀ j, L j ∈ s) {k : ℕ}
    (hface : ∀ k' ≤ k, (face s m h (pref L k')).Nonempty) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hne : (face s m h (insert i₀ (pref L k))).Nonempty) :
    ∃ L' ∈ flags n s, Live s m h L' ∧ ∀ k' ≤ k, vert s m h L' k' = vert s m h L k' := by
  set L' : Fin n → ι := fun j => if (j : ℕ) < k then L j else i₀ with hL'
  have hpre : ∀ k' ≤ k, pref L' k' = pref L k' := by
    intro k' hk'
    symm
    apply pref_eq_of_eqOn
    intro j hj
    simp [hL', show (j : ℕ) < k by omega]
  have hpost : ∀ k', k < k' → k' ≤ n → pref L' k' = insert i₀ (pref L k) := by
    intro k' hkk' hk'n
    ext i
    rw [mem_pref_iff, Finset.mem_insert, mem_pref_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjk : (j : ℕ) < k
      · exact Or.inr ⟨j, hjk, by simp [hL', hjk]⟩
      · exact Or.inl (by simp [hL', hjk])
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨⟨k, by omega⟩, hkk', by simp [hL']⟩
      · exact ⟨j, by omega, by simp [hL', hj]⟩
  refine ⟨L', mem_flags_iff.2 fun j => ?_, fun k' hk' => ?_, fun k' hk' => ?_⟩
  · simp only [hL']; split_ifs
    exacts [hLs j, hi₀]
  · by_cases hkk : k' ≤ k
    · rw [hpre k' hkk]; exact hface k' hkk
    · rw [hpost k' (by omega) hk']; exact hne
  · unfold vert; rw [hpre k' hk']

/-- The backward induction (on `j = n − k`): a flag with nonempty faces up to level `k`, the
`k`-th face of affine dimension `≤ n − k`, a point `z` of it, and a point `p` of the convex hull
of `z` and the first `k + 1` vertices: then `p` lies in the simplex of some flag of `s^n`. -/
private lemma aux_dc_step {n : ℕ} (hfr : Module.finrank ℝ W = n)
    (hb : Bornology.IsBounded (rows s m h)) (j : ℕ) :
    ∀ k : ℕ, k + j = n → ∀ L : Fin n → ι, (∀ i, L i ∈ s) →
      (∀ k' ≤ k, (face s m h (pref L k')).Nonempty) →
      adim (face s m h (pref L k)) ≤ n - k →
      ∀ z ∈ face s m h (pref L k), ∀ p ∈ convexHull ℝ (insert z (vert s m h L '' Iic k)),
        ∃ L' ∈ flags n s, p ∈ simplex s m h L' := by
  induction j with
  | zero =>
    intro k hk L hLs hface hadim z hz p hp
    simp only [add_zero] at hk
    have hsub : (face s m h (pref L k)).Subsingleton :=
      subsingleton_of_adim_eq_zero (by omega)
    have hv : vert s m h L k ∈ face s m h (pref L k) :=
      np_mem (hface k le_rfl) (isClosed_face _ _ _ _)
    have hzv : z = vert s m h L k := hsub hz hv
    have hlive : Live s m h L := fun k' hk' => hface k' (by omega)
    refine ⟨L, mem_flags_iff.2 hLs, ?_⟩
    have hI : Iic n = Iic k := by rw [hk]
    rw [simplex_eq_of_live hlive, aux_dc_range_vertF, hI]
    rwa [hzv, Set.insert_eq_of_mem (Set.mem_image_of_mem _ (Set.mem_Iic.2 le_rfl))] at hp
  | succ j ih =>
    intro k hk L hLs hface hadim z hz p hp
    have hkn : k < n := by omega
    have hc : vert s m h L k ∈ face s m h (pref L k) :=
      np_mem (hface k le_rfl) (isClosed_face _ _ _ _)
    by_cases hzc : z = vert s m h L k
    · -- `z` is the vertex: pad the flag.
      rw [hzc, Set.insert_eq_of_mem (Set.mem_image_of_mem _ (Set.mem_Iic.2 le_rfl))] at hp
      obtain ⟨i₀, hi₀, hne⟩ : ∃ i₀ ∈ s, (face s m h (insert i₀ (pref L k))).Nonempty := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          rw [pref_zero]
          exact aux_dc_row hfr (by omega) hb (face_subset_rows _ _ _ _ hc)
        · refine ⟨L ⟨k - 1, by omega⟩, hLs _, ?_⟩
          rw [Finset.insert_eq_of_mem ((mem_pref_iff L).2 ⟨⟨k - 1, by omega⟩, by simp; omega, rfl⟩)]
          exact ⟨_, hc⟩
      obtain ⟨L', hL'f, hlive, hvert⟩ := aux_dc_pad L hLs hface hi₀ hne
      refine ⟨L', hL'f, ?_⟩
      rw [simplex_eq_of_live hlive, aux_dc_range_vertF]
      refine convexHull_mono ?_ hp
      rintro _ ⟨k', hk', rfl⟩
      exact ⟨k', le_trans hk' hkn.le, hvert k' hk'⟩
    · -- `z` is not the vertex: exit from the vertex through `z`.
      have hbF : Bornology.IsBounded (face s m h (pref L k)) :=
        hb.subset (face_subset_rows _ _ _ _)
      obtain ⟨t, ht1, hz'F, i, hi, htight, hpos⟩ := exists_exit hbF hc hz hzc
      have hci : ⟪vert s m h L k, m i⟫ < h i :=
        inner_lt_of_tight_of_pos (by linarith) htight hpos
      set c := vert s m h L k with hc_def
      set z' := c + t • (z - c) with hz'_def
      set L' := Function.update L ⟨k, hkn⟩ i with hL'
      have hpre : ∀ k' ≤ k, pref L' k' = pref L k' := by
        intro k' hk'
        symm; apply pref_eq_of_eqOn
        intro j hj
        rw [hL', Function.update_of_ne]
        intro hjk
        subst hjk
        simp at hj
        omega
      have hsucc : pref L' (k + 1) = insert i (pref L k) := by
        rw [pref_succ L' hkn, hpre k le_rfl, hL', Function.update_self]
      have hface' : face s m h (pref L' (k + 1)) =
          face s m h (pref L k) ∩ {p | tight m h i p} := by
        rw [hsucc, face_insert]
      have hz'1 : z' ∈ face s m h (pref L' (k + 1)) := by rw [hface']; exact ⟨hz'F, htight⟩
      have hvert : ∀ k' ≤ k, vert s m h L' k' = vert s m h L k' := by
        intro k' hk'; unfold vert; rw [hpre k' hk']
      refine ih (k + 1) (by omega) L' ?_ ?_ ?_ z' hz'1 p ?_
      · intro j'
        rw [hL']
        by_cases hj : j' = ⟨k, hkn⟩
        · rw [hj, Function.update_self]; exact hi
        · rw [Function.update_of_ne hj]; exact hLs j'
      · intro k' hk'
        rcases Nat.lt_or_ge k' (k + 1) with hlt | hge
        · rw [hpre k' (by omega)]; exact hface k' (by omega)
        · rw [show k' = k + 1 by omega]; exact ⟨z', hz'1⟩
      · have h2 : adim (face s m h (pref L k) ∩ {p | tight m h i p}) <
            adim (face s m h (pref L k)) :=
          adim_inter_lt (K := face s m h (pref L k)) (v := m i) (a := h i) hc hci.ne
            ⟨z', hz'F, htight⟩
        rw [hface']
        omega
      · have hcB : c ∈ insert z' (vert s m h L' '' Iic (k + 1)) :=
          Or.inr ⟨k, Nat.le_succ k, by rw [hvert k le_rfl]⟩
        have hz'B : z' ∈ insert z' (vert s m h L' '' Iic (k + 1)) := Set.mem_insert _ _
        refine convexHull_min ?_ (convex_convexHull ℝ _) hp
        rintro x (rfl | ⟨k', hk', rfl⟩)
        · -- `z` lies on the segment from the vertex to the exit point `z'` (`t ≥ 1`).
          apply segment_subset_convexHull hcB hz'B
          rw [segment_eq_image_lineMap]
          refine ⟨t⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ ht1⟩, ?_⟩
          rw [AffineMap.lineMap_apply, hz'_def]
          simp [smul_smul, inv_mul_cancel₀ (by linarith : t ≠ 0)]
        · apply subset_convexHull
          exact Or.inr ⟨k', le_trans hk' (Nat.le_succ k), hvert k' hk'⟩

/-- **Cover**: every point of a bounded `rows` lies in the simplex of some flag of `s^n`,
`n = dim W`. -/
theorem rows_subset_iUnion_simplex {n : ℕ} (hfr : Module.finrank ℝ W = n)
    (hb : Bornology.IsBounded (rows s m h)) :
    rows s m h ⊆ ⋃ L ∈ flags n s, simplex s m h L := by
  intro p hp
  obtain ⟨L, hLs⟩ : ∃ L : Fin n → ι, ∀ j, L j ∈ s := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨fun j => absurd j.2 (by omega), fun j => absurd j.2 (by omega)⟩
    · obtain ⟨i, hi, -⟩ := aux_dc_row hfr hn hb hp
      exact ⟨fun _ => i, fun _ => hi⟩
  have h0 : face s m h (pref L 0) = rows s m h := by rw [pref_zero, face_empty]
  obtain ⟨L', hL', hpL'⟩ := aux_dc_step hfr hb n 0 (by omega) L hLs
    (fun k' hk' => by rw [Nat.le_zero.1 hk', h0]; exact ⟨p, hp⟩)
    (by rw [h0]; have := adim_le_finrank (rows s m h); omega)
    p (by rw [h0]; exact hp) p (subset_convexHull ℝ _ (Set.mem_insert _ _))
  exact Set.mem_iUnion₂.2 ⟨L', hL', hpL'⟩

end Sausage.Trk

/-- info: 'Sausage.Trk.rows_subset_iUnion_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Trk.rows_subset_iUnion_simplex
