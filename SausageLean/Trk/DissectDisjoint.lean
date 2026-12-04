import SausageLean.Trk.Poly

/-!
# Distinct simplices of the dissection meet in a null set (`ssec:rogers`)

For flags `L, L' ∈ flags n s` (`n = dim W`) with `simplex L ≠ simplex L'`,
`volume (simplex L ∩ simplex L') = 0`. Route:

1. A flag whose vertices `vertF L` are affinely DEPENDENT has a null simplex
   (`volume_simplex_eq_zero_of_not_affineIndependent`), so both flags may be taken live and
   affinely independent.
2. For such a flag the rows `L 0, …, L (n−1)` are distinct (`injective_of_affineIndependent`),
   each vertex `vert L (k+1)` is NOT tight for `L k` (else `vert L (k+1) ∈ face (pref L (k+1))`
   would make `vert L (k+2) = vert L (k+1)` by `np_eq_of_subset`, a repeated vertex), so by
   `adim_inter_lt` the faces have `adim (face (pref L k)) ≤ n − k`, and since
   `face (pref L (k+1))` contains the `n − k` affinely independent points `vert L (k+1..n)`
   (`le_adim_of_affineIndependent`), `affineSpan (face (pref L (k+1))) = affineSpan {vert L (k+1..n)}`
   (`affineSpan_eq_of_subset_of_adim_le`).
3. **Relative interior.** `relint L := {Σ_k λ_k vert L k : λ_k > 0, Σλ = 1}`. The tail points
   `q_k := Σ_{j ≥ k} λ_j vert L j / Σ_{j ≥ k} λ_j` (`k ≤ n`) lie in `face (pref L k)`, `q_n = vert L n`,
   and `q_{k+1} = vert L k + t (q_k − vert L k)` with `t = 1/(1 − λ_k/Σ_{j≥k}λ_j) > 1`.
   **Key lemma**: for `k < n` and a row `i ∈ s` tight at `q_{k+1}` with `⟪q_k − vert L k, m i⟫ > 0`,
   `face (pref L k) ∩ {tight i} = face (pref L (k+1))`. (⊇: `q_{k+1}` is a strict convex
   combination of `vert L (k+1..n)`, all of which satisfy `⟪·, m i⟫ ≤ h i`, and the combination
   is tight, so every `vert L (k+1..n)` is tight for `i`; hence the affine span of
   `face (pref L (k+1))` — that of these points — lies in `{⟪·, m i⟫ = h i}`. ⊆: `vert L k` is not
   tight for `i` (`inner_lt_of_tight_of_pos`), so `adim (face (pref L k) ∩ {tight i}) ≤ n − k − 1`;
   it contains `face (pref L (k+1))` of the same `adim`, so the affine spans agree and lie in
   `{⟪·, m (L k)⟫ = h (L k)}`.)
4. If `p ∈ relint L ∩ relint L'` then by induction on `k` the faces `face (pref L k)` and
   `face (pref L' k)` coincide (so the vertices, the tail points `q_k` and the weights agree): at
   step `k`, `q_{k+1}` is tight for `L' k` and `⟪q_k − vert L k, m (L' k)⟫ > 0` (from `L'`'s
   own structure), so the key lemma for `L` gives `face (pref L (k+1)) = face (pref L k) ∩ {tight (L' k)}
   = face (pref L' (k+1))`. Hence `simplex L = simplex L'`. (As formalised, the induction
   carries `face (pref L k) = face (pref L' k)` and `q_k = q'_k` jointly; `q_{k+1} = q'_{k+1}`
   because both are `c_k + t (q_k − c_k)` with `t > 0`, and each exit parameter is maximal for
   the other flag's row, so the two parameters agree — no uniqueness of weights is needed.)
5. `simplex L \ relint L ⊆ ⋃_j convexHull (vertF L '' {i ≠ j})`, null by
   `volume_convexHull_erase_eq_zero`; so for `simplex L ≠ simplex L'` the intersection lies in
   the union of the two boundaries, null.

Lane `leantrk`, 2026-10-07. Helper: `leantrk-disjoint`.
-/

open Set MeasureTheory

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

open Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι → W} {h : ι → ℝ}

/-! ### Tail points of a positively weighted family

For weights `w : Fin (n+1) → ℝ` and points `c : Fin (n+1) → W`, the tail point
`aux_dd_q c w k = (Σ_{j ≥ k} w j)⁻¹ • Σ_{j ≥ k} w j • c j`. -/

/-- The indices `j ≥ k` of `Fin (n + 1)`. -/
private def aux_dd_T (n k : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j : Fin (n + 1) => k ≤ (j : ℕ)

private lemma aux_dd_mem_T {n k : ℕ} {j : Fin (n + 1)} : j ∈ aux_dd_T n k ↔ k ≤ (j : ℕ) := by
  simp [aux_dd_T]

private lemma aux_dd_T_zero (n : ℕ) : aux_dd_T n 0 = Finset.univ := by
  ext j; simp [aux_dd_T]

private lemma aux_dd_T_succ {n k : ℕ} (hk : k ≤ n) :
    aux_dd_T n k = insert ⟨k, by omega⟩ (aux_dd_T n (k + 1)) := by
  ext j; simp only [aux_dd_mem_T, Finset.mem_insert, Fin.ext_iff]; omega

private lemma aux_dd_notMem_T {n k : ℕ} (hk : k ≤ n) :
    (⟨k, by omega⟩ : Fin (n + 1)) ∉ aux_dd_T n (k + 1) := by
  simp [aux_dd_mem_T]

private lemma aux_dd_card_T {n k : ℕ} (hk : k ≤ n) : (aux_dd_T n k).card = n - k + 1 := by
  have : aux_dd_T n k = Finset.Ici (⟨k, by omega⟩ : Fin (n + 1)) := by
    ext j; simp [aux_dd_mem_T, Fin.le_def]
  rw [this, Fin.card_Ici]
  simp only
  omega

/-- The tail weight `Σ_{j ≥ k} w j`. -/
private def aux_dd_sig {n : ℕ} (w : Fin (n + 1) → ℝ) (k : ℕ) : ℝ := ∑ j ∈ aux_dd_T n k, w j

/-- The tail sum `Σ_{j ≥ k} w j • c j`. -/
private def aux_dd_S {n : ℕ} (c : Fin (n + 1) → W) (w : Fin (n + 1) → ℝ) (k : ℕ) : W :=
  ∑ j ∈ aux_dd_T n k, w j • c j

/-- The tail point `q_k`. -/
private def aux_dd_q {n : ℕ} (c : Fin (n + 1) → W) (w : Fin (n + 1) → ℝ) (k : ℕ) : W :=
  (aux_dd_sig w k)⁻¹ • aux_dd_S c w k

private lemma aux_dd_sig_pos {n k : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (hk : k ≤ n) :
    0 < aux_dd_sig w k :=
  Finset.sum_pos (fun j _ => hw j) ⟨⟨k, by omega⟩, by simp [aux_dd_mem_T]⟩

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private lemma aux_dd_q_zero {n : ℕ} (c : Fin (n + 1) → W) {w : Fin (n + 1) → ℝ}
    (h1 : ∑ j, w j = 1) : aux_dd_q c w 0 = ∑ j, w j • c j := by
  simp [aux_dd_q, aux_dd_sig, aux_dd_S, aux_dd_T_zero, h1]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- `q_{k+1} = c_k + t (q_k − c_k)` with `t > 0`. -/
private lemma aux_dd_q_succ {n k : ℕ} (c : Fin (n + 1) → W) {w : Fin (n + 1) → ℝ}
    (hw : ∀ j, 0 < w j) (hk : k < n) :
    ∃ t : ℝ, 0 < t ∧ aux_dd_q c w (k + 1) =
      c ⟨k, by omega⟩ + t • (aux_dd_q c w k - c ⟨k, by omega⟩) := by
  have hT := aux_dd_T_succ (n := n) (k := k) hk.le
  have hσ : aux_dd_sig w k = w ⟨k, by omega⟩ + aux_dd_sig w (k + 1) := by
    unfold aux_dd_sig; rw [hT, Finset.sum_insert (aux_dd_notMem_T hk.le)]
  have hS : aux_dd_S c w k = w ⟨k, by omega⟩ • c ⟨k, by omega⟩ + aux_dd_S c w (k + 1) := by
    unfold aux_dd_S; rw [hT, Finset.sum_insert (aux_dd_notMem_T hk.le)]
  have ha : 0 < aux_dd_sig w (k + 1) := aux_dd_sig_pos hw (by omega)
  have hb : 0 < w ⟨k, by omega⟩ := hw _
  set a := aux_dd_sig w (k + 1)
  set b := w ⟨k, by omega⟩
  refine ⟨(b + a) / a, by positivity, ?_⟩
  unfold aux_dd_q
  rw [hσ, hS, smul_sub, smul_smul,
    show (b + a) / a * (b + a)⁻¹ = a⁻¹ by field_simp, add_div, div_self ha.ne']
  module

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- A tail point lies in any convex set containing the tail vertices. -/
private lemma aux_dd_q_mem {n k : ℕ} {c : Fin (n + 1) → W} {w : Fin (n + 1) → ℝ} {K : Set W}
    (hK : Convex ℝ K) (hc : ∀ j ∈ aux_dd_T n k, c j ∈ K) (hw : ∀ j, 0 < w j) (hk : k ≤ n) :
    aux_dd_q c w k ∈ K := by
  have hσ := aux_dd_sig_pos hw hk
  unfold aux_dd_q aux_dd_S
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  refine hK.sum_mem (fun j _ => (mul_pos (inv_pos.2 hσ) (hw j)).le) ?_ hc
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ hσ.ne'

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- If a tail point is on the hyperplane `{⟪·, v⟫ = a}` and every tail vertex is on its
lower side, every tail vertex is on the hyperplane. -/
private lemma aux_dd_tight_of_q {n k : ℕ} {c : Fin (n + 1) → W} {w : Fin (n + 1) → ℝ} {v : W}
    {a : ℝ} (hle : ∀ j ∈ aux_dd_T n k, ⟪c j, v⟫ ≤ a) (hw : ∀ j, 0 < w j) (hk : k ≤ n)
    (hq : ⟪aux_dd_q c w k, v⟫ = a) : ∀ j ∈ aux_dd_T n k, ⟪c j, v⟫ = a := by
  have hσ := aux_dd_sig_pos hw hk
  unfold aux_dd_q at hq
  rw [real_inner_smul_left] at hq
  have hS : ⟪aux_dd_S c w k, v⟫ = aux_dd_sig w k * a := by
    field_simp at hq; linarith
  unfold aux_dd_S aux_dd_sig at hS
  rw [sum_inner, Finset.sum_mul] at hS
  simp_rw [real_inner_smul_left] at hS
  have hall := (Finset.sum_eq_sum_iff_of_le
    (fun j hj => mul_le_mul_of_nonneg_left (hle j hj) (hw j).le)).1 hS
  intro j hj
  exact mul_left_cancel₀ (hw j).ne' (hall j hj)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- The affine span of a set on the hyperplane `{⟪·, v⟫ = a}` stays on it. -/
private lemma aux_dd_hyp {S : Set W} {v : W} {a : ℝ} (hS : ∀ x ∈ S, ⟪x, v⟫ = a) {y : W}
    (hy : y ∈ affineSpan ℝ S) : ⟪y, v⟫ = a := by
  refine affineSpan_induction hy hS ?_
  intro r u u' u'' hu hu' hu''
  rw [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left, inner_sub_left, hu, hu',
    hu'']
  ring

/-! ### The face chain of a live affinely independent flag -/

omit [MeasurableSpace W] [BorelSpace W] in
/-- In a live affinely independent flag, `vert L k` is strictly inside row `L k` (`k < n`):
otherwise it would lie in `face (pref L (k+1))` and be its nearest point, repeating a vertex. -/
private lemma aux_dd_not_tight {n : ℕ} {L : Fin n → ι} (hL : Live s m h L)
    (hind : AffineIndependent ℝ (vertF s m h L)) (hLs : ∀ i, L i ∈ s) {k : ℕ} (hk : k < n) :
    ⟪vert s m h L k, m (L ⟨k, hk⟩)⟫ < h (L ⟨k, hk⟩) := by
  refine lt_of_le_of_ne ((vert_mem hL hk.le).1 _ (hLs _)) (fun heq => ?_)
  have hmem : vert s m h L k ∈ face s m h (pref L (k + 1)) := by
    rw [pref_succ L hk, face_insert]
    exact ⟨vert_mem hL hk.le, heq⟩
  have hnp : vert s m h L (k + 1) = vert s m h L k :=
    np_eq_of_subset (hL k hk.le) (isClosed_face _ _ _ _)
      (face_anti s m h (pref_mono L (Nat.le_succ k))) (isClosed_face _ _ _ _)
      (convex_face _ _ _ _) hmem
  have := hind.injective (a₁ := ⟨k + 1, by omega⟩) (a₂ := ⟨k, by omega⟩) hnp
  simp [Fin.ext_iff] at this

omit [MeasurableSpace W] [BorelSpace W] in
/-- The faces of a live affinely independent flag drop in dimension at every step:
`adim (face (pref L k)) + k ≤ n`. -/
private lemma aux_dd_adim_le {n : ℕ} (hfr : Module.finrank ℝ W = n) {L : Fin n → ι}
    (hL : Live s m h L) (hind : AffineIndependent ℝ (vertF s m h L)) (hLs : ∀ i, L i ∈ s) :
    ∀ k ≤ n, adim (face s m h (pref L k)) + k ≤ n := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pref_zero, face_empty, add_zero, ← hfr]
    exact adim_le_finrank _
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    have h1 := ih hk'.le
    have hne := hL (k + 1) hk
    rw [pref_succ L hk', face_insert] at hne ⊢
    have h2 : adim (face s m h (pref L k) ∩ {p | ⟪p, m (L ⟨k, hk'⟩)⟫ = h (L ⟨k, hk'⟩)}) <
        adim (face s m h (pref L k)) :=
      adim_inter_lt (vert_mem hL hk'.le) (aux_dd_not_tight hL hind hLs hk').ne hne
    have h3 : face s m h (pref L k) ∩ {p | tight m h (L ⟨k, hk'⟩) p} =
        face s m h (pref L k) ∩ {p | ⟪p, m (L ⟨k, hk'⟩)⟫ = h (L ⟨k, hk'⟩)} := rfl
    rw [h3]
    omega

/-- The tail vertices `{vert L j : j ≥ k}`. -/
private def aux_dd_C {n : ℕ} (L : Fin n → ι) (k : ℕ) : Set W :=
  vertF s m h L '' (aux_dd_T n k : Set (Fin (n + 1)))

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private lemma aux_dd_adim_C {n : ℕ} {L : Fin n → ι} (hind : AffineIndependent ℝ (vertF s m h L))
    {k : ℕ} (hk : k ≤ n) : adim (aux_dd_C (s := s) (m := m) (h := h) L k) = n - k := by
  classical
  unfold adim aux_dd_C
  rw [direction_affineSpan, ← Finset.coe_image]
  exact hind.finrank_vectorSpan_image_finset (aux_dd_card_T hk)

omit [MeasurableSpace W] [BorelSpace W] in
private lemma aux_dd_C_sub {n : ℕ} {L : Fin n → ι} (hL : Live s m h L) {k : ℕ} :
    aux_dd_C (s := s) (m := m) (h := h) L k ⊆ face s m h (pref L k) := by
  rintro _ ⟨j, hj, rfl⟩
  exact vert_mem_face_of_le hL (aux_dd_mem_T.1 hj) (Nat.lt_succ_iff.1 j.2)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private lemma aux_dd_C_nonempty {n : ℕ} (L : Fin n → ι) {k : ℕ} (hk : k ≤ n) :
    (aux_dd_C (s := s) (m := m) (h := h) L k).Nonempty :=
  ⟨_, ⟨k, by omega⟩, aux_dd_mem_T.2 le_rfl, rfl⟩

omit [MeasurableSpace W] [BorelSpace W] in
/-- The affine span of a face of the chain is that of its tail vertices. -/
private lemma aux_dd_span {n : ℕ} (hfr : Module.finrank ℝ W = n) {L : Fin n → ι}
    (hL : Live s m h L) (hind : AffineIndependent ℝ (vertF s m h L)) (hLs : ∀ i, L i ∈ s)
    {k : ℕ} (hk : k ≤ n) :
    affineSpan ℝ (aux_dd_C (s := s) (m := m) (h := h) L k) =
      affineSpan ℝ (face s m h (pref L k)) := by
  refine affineSpan_eq_of_subset_of_adim_le (aux_dd_C_sub hL) ?_ (aux_dd_C_nonempty L hk)
  have h1 := aux_dd_adim_le hfr hL hind hLs k hk
  rw [aux_dd_adim_C hind hk]
  omega

omit [MeasurableSpace W] [BorelSpace W] in
/-- **Key lemma.** If every tail vertex `vert L j`, `j ≥ k+1`, is tight for a row `i` and
`vert L k` is not, the row cuts `face (pref L k)` exactly in `face (pref L (k+1))`. -/
private lemma aux_dd_key {n : ℕ} (hfr : Module.finrank ℝ W = n) {L : Fin n → ι}
    (hL : Live s m h L) (hind : AffineIndependent ℝ (vertF s m h L)) (hLs : ∀ i, L i ∈ s)
    {k : ℕ} (hk : k < n) {i : ι}
    (hti : ∀ j ∈ aux_dd_T n (k + 1), tight m h i (vertF s m h L j))
    (hnt : ⟪vert s m h L k, m i⟫ ≠ h i) :
    face s m h (pref L k) ∩ {p | tight m h i p} = face s m h (pref L (k + 1)) := by
  have hsub : face s m h (pref L (k + 1)) ⊆ face s m h (pref L k) ∩ {p | tight m h i p} := by
    intro x hx
    refine ⟨face_anti s m h (pref_mono L (Nat.le_succ k)) hx, ?_⟩
    have hx' : x ∈ affineSpan ℝ (aux_dd_C (s := s) (m := m) (h := h) L (k + 1)) := by
      rw [aux_dd_span hfr hL hind hLs hk]; exact subset_affineSpan ℝ _ hx
    exact aux_dd_hyp (by rintro _ ⟨j, hj, rfl⟩; exact hti j hj) hx'
  refine Subset.antisymm ?_ hsub
  intro x hx
  have hG : adim (face s m h (pref L k) ∩ {p | ⟪p, m i⟫ = h i}) <
      adim (face s m h (pref L k)) :=
    adim_inter_lt (vert_mem hL hk.le) hnt ⟨_, hsub (vert_mem hL hk)⟩
  have h1 := aux_dd_adim_le hfr hL hind hLs k hk.le
  have h2 := aux_dd_adim_C (s := s) (m := m) (h := h) hind (k := k + 1) hk
  have hspan : affineSpan ℝ (aux_dd_C (s := s) (m := m) (h := h) L (k + 1)) =
      affineSpan ℝ (face s m h (pref L k) ∩ {p | tight m h i p}) :=
    affineSpan_eq_of_subset_of_adim_le ((aux_dd_C_sub hL).trans hsub)
      (by change adim (face s m h (pref L k) ∩ {p | ⟪p, m i⟫ = h i}) ≤ _; omega)
      (aux_dd_C_nonempty L hk)
  have hxs : x ∈ affineSpan ℝ (aux_dd_C (s := s) (m := m) (h := h) L (k + 1)) := by
    rw [hspan]; exact subset_affineSpan ℝ _ hx
  have htk : tight m h (L ⟨k, hk⟩) x := by
    refine aux_dd_hyp ?_ hxs
    rintro _ ⟨j, hj, rfl⟩
    exact tight_vert hL (Nat.lt_succ_iff.1 j.2)
      ((mem_pref_iff L).2 ⟨⟨k, hk⟩, aux_dd_mem_T.1 hj, rfl⟩)
  rw [pref_succ L hk, face_insert]
  exact ⟨hx.1, htk⟩

/-! ### A relative-interior point determines the face chain -/

omit [MeasurableSpace W] [BorelSpace W] in
/-- One step of the chain induction, from the point of view of `L`: the tail point
`q_{k+1}` lies in `face (pref L (k+1))`, and along the ray `c_k + t (q_k − c_k)` the row `L k`
has positive slope. -/
private lemma aux_dd_step {n : ℕ} {L : Fin n → ι} (hL : Live s m h L)
    (hind : AffineIndependent ℝ (vertF s m h L)) (hLs : ∀ i, L i ∈ s) {w : Fin (n + 1) → ℝ}
    (hw : ∀ j, 0 < w j) {k : ℕ} (hk : k < n) :
    aux_dd_q (vertF s m h L) w (k + 1) ∈ face s m h (pref L (k + 1)) ∧
    ∃ t : ℝ, 0 < t ∧ aux_dd_q (vertF s m h L) w (k + 1) =
      vert s m h L k + t • (aux_dd_q (vertF s m h L) w k - vert s m h L k) ∧
      0 < ⟪aux_dd_q (vertF s m h L) w k - vert s m h L k, m (L ⟨k, hk⟩)⟫ := by
  have hmem : aux_dd_q (vertF s m h L) w (k + 1) ∈ face s m h (pref L (k + 1)) :=
    aux_dd_q_mem (convex_face _ _ _ _)
      (fun j hj => vert_mem_face_of_le hL (aux_dd_mem_T.1 hj) (Nat.lt_succ_iff.1 j.2)) hw hk
  obtain ⟨t, ht, hq⟩ := aux_dd_q_succ (vertF s m h L) hw hk
  refine ⟨hmem, t, ht, hq, ?_⟩
  have htight : tight m h (L ⟨k, hk⟩) (aux_dd_q (vertF s m h L) w (k + 1)) :=
    hmem.2 _ ((mem_pref_iff L).2 ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩)
  have hlt := aux_dd_not_tight hL hind hLs hk
  unfold tight at htight
  rw [hq, inner_add_left, real_inner_smul_left] at htight
  change ⟪vert s m h L k, _⟫ + t * ⟪_ - vert s m h L k, _⟫ = _ at htight
  by_contra hcon
  push Not at hcon
  nlinarith

omit [MeasurableSpace W] [BorelSpace W] in
/-- **The face chain is determined by a relative-interior point.** Two live affinely
independent flags whose simplices share a point with all barycentric weights positive (in
both) have the same faces and the same tail points at every level `k ≤ n`. -/
private lemma aux_dd_chain {n : ℕ} (hfr : Module.finrank ℝ W = n) {L L' : Fin n → ι}
    (hL : Live s m h L) (hind : AffineIndependent ℝ (vertF s m h L)) (hLs : ∀ i, L i ∈ s)
    (hL' : Live s m h L') (hind' : AffineIndependent ℝ (vertF s m h L')) (hLs' : ∀ i, L' i ∈ s)
    {w w' : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j)
    (hw1 : ∑ j, w j = 1) (hw1' : ∑ j, w' j = 1)
    (hp : ∑ j, w j • vertF s m h L j = ∑ j, w' j • vertF s m h L' j) :
    ∀ k ≤ n, face s m h (pref L k) = face s m h (pref L' k) ∧
      aux_dd_q (vertF s m h L) w k = aux_dd_q (vertF s m h L') w' k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pref_zero, pref_zero, aux_dd_q_zero _ hw1, aux_dd_q_zero _ hw1', hp]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    obtain ⟨hF, hQ⟩ := ih hk'.le
    have hc : vert s m h L' k = vert s m h L k := by unfold vert; rw [hF]
    obtain ⟨hmem, t, ht, hq, hsl⟩ := aux_dd_step hL hind hLs hw hk'
    obtain ⟨hmem', t', ht', hq', hsl'⟩ := aux_dd_step hL' hind' hLs' hw' hk'
    rw [hc, ← hQ] at hq' hsl'
    set c := vert s m h L k
    set Q := aux_dd_q (vertF s m h L) w k
    -- the two exit parameters agree
    have htight : ⟪c + t • (Q - c), m (L ⟨k, hk'⟩)⟫ = h (L ⟨k, hk'⟩) := by
      rw [← hq]; exact hmem.2 _ ((mem_pref_iff L).2 ⟨⟨k, hk'⟩, Nat.lt_succ_self k, rfl⟩)
    have htight' : ⟪c + t' • (Q - c), m (L' ⟨k, hk'⟩)⟫ = h (L' ⟨k, hk'⟩) := by
      rw [← hq']; exact hmem'.2 _ ((mem_pref_iff L').2 ⟨⟨k, hk'⟩, Nat.lt_succ_self k, rfl⟩)
    have hrow : ⟪c + t' • (Q - c), m (L ⟨k, hk'⟩)⟫ ≤ h (L ⟨k, hk'⟩) := by
      rw [← hq']; exact hmem'.1 _ (hLs _)
    have hrow' : ⟪c + t • (Q - c), m (L' ⟨k, hk'⟩)⟫ ≤ h (L' ⟨k, hk'⟩) := by
      rw [← hq]; exact hmem.1 _ (hLs' _)
    rw [inner_add_left, real_inner_smul_left] at htight htight' hrow hrow'
    have htt : t = t' := by
      apply le_antisymm
      · by_contra hcon; push Not at hcon; nlinarith
      · by_contra hcon; push Not at hcon; nlinarith
    have hqq : aux_dd_q (vertF s m h L) w (k + 1) = aux_dd_q (vertF s m h L') w' (k + 1) := by
      rw [hq, hq', htt]
    refine ⟨?_, hqq⟩
    -- the row `L' k` cuts `face (pref L k)` in `face (pref L (k+1))`
    have hti : ∀ j ∈ aux_dd_T n (k + 1), tight m h (L' ⟨k, hk'⟩) (vertF s m h L j) := by
      refine aux_dd_tight_of_q (fun j _ => (vert_mem hL (Nat.lt_succ_iff.1 j.2)).1 _ (hLs' _))
        hw hk ?_
      rw [hqq]
      exact hmem'.2 _ ((mem_pref_iff L').2 ⟨⟨k, hk'⟩, Nat.lt_succ_self k, rfl⟩)
    have hnt : ⟪c, m (L' ⟨k, hk'⟩)⟫ ≠ h (L' ⟨k, hk'⟩) := by
      intro heq; nlinarith
    rw [← aux_dd_key hfr hL hind hLs hk' hti hnt, pref_succ L' hk', face_insert, hF]

/-! ### The boundary of a simplex -/

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- A point of the convex hull of `c : Fin (n+1) → W` has all barycentric weights positive, or
lies in the hull of all but one of the points. -/
private lemma aux_dd_bdry {n : ℕ} (c : Fin (n + 1) → W) :
    convexHull ℝ (range c) ⊆
      {p | ∃ w : Fin (n + 1) → ℝ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ p = ∑ j, w j • c j} ∪
        ⋃ j, convexHull ℝ (c '' {i | i ≠ j}) := by
  classical
  intro p hp
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨u, w, hw0, hw1, rfl⟩ := hp
  set w' : Fin (n + 1) → ℝ := (u : Set (Fin (n + 1))).indicator w with hw'
  have hw1' : ∑ j, w' j = 1 := by
    rw [hw', Finset.sum_indicator_subset _ u.subset_univ]; exact hw1
  have hw0' : ∀ j, 0 ≤ w' j := by
    intro j
    by_cases hj : j ∈ u
    · rw [hw', Set.indicator_of_mem (Finset.mem_coe.2 hj)]; exact hw0 j hj
    · rw [hw', Set.indicator_of_notMem (by simpa using hj)]
  have hp : u.affineCombination ℝ c w = ∑ j, w' j • c j := by
    rw [Finset.affineCombination_indicator_subset w c u.subset_univ,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1']
  rw [hp]
  by_cases hpos : ∀ j, 0 < w' j
  · exact Or.inl ⟨w', hpos, hw1', rfl⟩
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hj0 : w' j = 0 := le_antisymm hj (hw0' j)
    refine Or.inr (mem_iUnion.2 ⟨j, ?_⟩)
    have hsum : ∑ i ∈ Finset.univ.erase j, w' i • c i = ∑ i, w' i • c i :=
      Finset.sum_erase _ (by rw [hj0, zero_smul])
    have hsum1 : ∑ i ∈ Finset.univ.erase j, w' i = 1 := by
      rw [Finset.sum_erase _ hj0]; exact hw1'
    rw [← hsum]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw0' i) hsum1 (fun i hi => ?_)
    exact subset_convexHull ℝ _ ⟨i, Finset.ne_of_mem_erase hi, rfl⟩

/-- **Disjointness**: two flags with different simplices have a null intersection. -/
theorem volume_simplex_inter_eq_zero {n : ℕ} (hfr : Module.finrank ℝ W = n) {L L' : Fin n → ι}
    (hL : L ∈ flags n s) (hL' : L' ∈ flags n s) (hne : simplex s m h L ≠ simplex s m h L') :
    volume (simplex s m h L ∩ simplex s m h L') = 0 := by
  classical
  have hLs := mem_flags_iff.1 hL
  have hLs' := mem_flags_iff.1 hL'
  by_cases hlive : Live s m h L
  swap
  · rw [simplex_eq_empty_of_not_live hlive, empty_inter]; exact measure_empty
  by_cases hlive' : Live s m h L'
  swap
  · rw [simplex_eq_empty_of_not_live hlive', inter_empty]; exact measure_empty
  by_cases hind : AffineIndependent ℝ (vertF s m h L)
  swap
  · exact measure_mono_null inter_subset_left
      (volume_simplex_eq_zero_of_not_affineIndependent hfr hind)
  by_cases hind' : AffineIndependent ℝ (vertF s m h L')
  swap
  · exact measure_mono_null inter_subset_right
      (volume_simplex_eq_zero_of_not_affineIndependent hfr hind')
  have hB : volume (⋃ j, convexHull ℝ (vertF s m h L '' {i | i ≠ j})) = 0 :=
    measure_iUnion_null fun j => volume_convexHull_erase_eq_zero hfr j
  have hB' : volume (⋃ j, convexHull ℝ (vertF s m h L' '' {i | i ≠ j})) = 0 :=
    measure_iUnion_null fun j => volume_convexHull_erase_eq_zero hfr j
  refine measure_mono_null ?_ (measure_union_null hB hB')
  rintro p ⟨hp, hp'⟩
  rw [simplex_eq_of_live hlive] at hp
  rw [simplex_eq_of_live hlive'] at hp'
  rcases aux_dd_bdry _ hp with ⟨w, hw, hw1, hpw⟩ | hb
  · rcases aux_dd_bdry _ hp' with ⟨w', hw', hw1', hpw'⟩ | hb'
    · exfalso
      apply hne
      have hch := aux_dd_chain hfr hlive hind hLs hlive' hind' hLs' hw hw' hw1 hw1'
        (hpw.symm.trans hpw')
      have hv : vertF s m h L = vertF s m h L' := by
        funext j
        change np _ = np _
        rw [(hch j (Nat.lt_succ_iff.1 j.2)).1]
      rw [simplex_eq_of_live hlive, simplex_eq_of_live hlive', hv]
    · exact Or.inr hb'
  · exact Or.inl hb

end Sausage.Trk

/-- info: 'Sausage.Trk.volume_simplex_inter_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Trk.volume_simplex_inter_eq_zero
