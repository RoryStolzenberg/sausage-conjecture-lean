import SausageLean.Trk.Family
import SausageLean.Cert.TrkGrid

/-!
# The Freudenthal (Kuhn) cells of the parameter simplex (`lem:d5-cert`)

`kuhnCells n` is trkcert's `build_grid n` in its exact
enumeration order: Kuhn's triangulation of the cube `{0..n}³` restricted to
`{n ≥ z₀ ≥ z₁ ≥ z₂ ≥ 0}` — for every base point `a ∈ {0..n−1}³` (lexicographic, `a₀` outermost)
and every permutation `π` of `{0,1,2}` (`perms3`, lexicographic), the four vertices
`a, a + e_{π 0}, a + e_{π 0} + e_{π 1}, a + e_{π 0} + e_{π 1} + e_{π 2}`, kept iff all four satisfy
`n ≥ v₀ ≥ v₁ ≥ v₂`, and emitted as integer barycentric vectors `b = (n − z₀, z₀ − z₁, z₁ − z₂, z₂)`
(`Σ b = n`, `β = b/n`). `cellsN.map (deref vertsN) = kuhnCells n` for `n = 4, 8, 16` is a `decide`
(`Trk/Grid.lean`).

The real cell of a list of four `b`-vectors is the convex hull of their Kuhn points
`xOf n b = ((b₁ + b₂ + b₃)/n, (b₂ + b₃)/n, b₃/n)` (so `bary (xOf n b) = b/n`). The cells tile `T3`
up to null sets: every `x ∈ T3` lies in the cell of `a = ⌊n x⌋` (clamped to `n − 1`) and the
permutation sorting the fractional parts in decreasing order with ties broken by index; two
distinct cells meet inside a hyperplane (`x_i = const` between cubes, `y_i = y_j` inside one);
each cell is the image of the identity cell `T3` under `x ↦ (a + P_π x)/n`, of volume `1/(6n³)`.
Lane `leantrk`, 2026-10-07. Helper: `leantrk-freudenthal`.
-/

open Set MeasureTheory

noncomputable section

namespace Sausage.Trk

/-! ### The enumeration (computable, mirrors `build_grid`) -/

/-- The six permutations of `{0, 1, 2}` in `itertools.permutations` order. -/
def perms3 : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- `v + e_i`. -/
def bump (v : List ℕ) (i : ℕ) : List ℕ := v.set i (v.getD i 0 + 1)

/-- The four vertices `a, a + e_{π 0}, a + e_{π 0} + e_{π 1}, …` of the Kuhn simplex `(a, π)`. -/
def zVerts (a : List ℕ) (π : List ℕ) : List (List ℕ) :=
  let v1 := bump a (π.getD 0 0)
  let v2 := bump v1 (π.getD 1 0)
  let v3 := bump v2 (π.getD 2 0)
  [a, v1, v2, v3]

/-- `n ≥ v₀ ≥ v₁ ≥ v₂` (the simplex condition; `v ≥ 0` is automatic). -/
def zOK (n : ℕ) (v : List ℕ) : Bool :=
  decide (v.getD 0 0 ≤ n ∧ v.getD 1 0 ≤ v.getD 0 0 ∧ v.getD 2 0 ≤ v.getD 1 0)

/-- `b = (n − z₀, z₀ − z₁, z₁ − z₂, z₂)`. -/
def bOf (n : ℕ) (z : List ℕ) : List ℕ :=
  [n - z.getD 0 0, z.getD 0 0 - z.getD 1 0, z.getD 1 0 - z.getD 2 0, z.getD 2 0]

/-- trkcert's Freudenthal cells, each a list of four `b`-vectors, in `build_grid` order. -/
def kuhnCells (n : ℕ) : List (List (List ℕ)) :=
  (List.range n).flatMap fun a0 => (List.range n).flatMap fun a1 => (List.range n).flatMap fun a2 =>
    perms3.filterMap fun π =>
      let vs := zVerts [a0, a1, a2] π
      if vs.all (zOK n) then some (vs.map (bOf n)) else none

/-! ### The real cells -/

/-- The Kuhn point of a `b`-vector: `((b₁ + b₂ + b₃)/n, (b₂ + b₃)/n, b₃/n)`. -/
def xOf (n : ℕ) (b : List ℕ) : Fin 3 → ℝ :=
  ![((b.getD 1 0 + b.getD 2 0 + b.getD 3 0 : ℕ) : ℝ) / n,
    ((b.getD 2 0 + b.getD 3 0 : ℕ) : ℝ) / n, ((b.getD 3 0 : ℕ) : ℝ) / n]

/-- The real cell: the convex hull of the Kuhn points of its four vertices. -/
def cellSet (n : ℕ) (cell : List (List ℕ)) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (xOf n '' {b | b ∈ cell})

/-- The affine map of the cell `(a, π)`: `x ↦ (a + P_π x) / n`, `(P_π x)_{π i} = x_i`. -/
def cellMap (n : ℕ) (a : List ℕ) (π : List ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ((a.getD i 0 : ℕ) + ∑ j : Fin 3, (if π.getD j 0 = (i : ℕ) then x j else 0)) / n

/-- Membership in `kuhnCells n`, unfolded. -/
theorem mem_kuhnCells_iff {n : ℕ} {cell : List (List ℕ)} :
    cell ∈ kuhnCells n ↔ ∃ a0 a1 a2, a0 < n ∧ a1 < n ∧ a2 < n ∧ ∃ π ∈ perms3,
      (zVerts [a0, a1, a2] π).all (zOK n) = true ∧ cell = (zVerts [a0, a1, a2] π).map (bOf n) := by
  unfold kuhnCells
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a0, h0, a1, h1, a2, h2, π, hπ, hc⟩
    by_cases hall : (zVerts [a0, a1, a2] π).all (zOK n) = true
    · simp only [hall, ↓reduceIte] at hc
      exact ⟨a0, a1, a2, h0, h1, h2, π, hπ, hall, (Option.some.inj hc).symm⟩
    · simp [hall] at hc
  · rintro ⟨a0, a1, a2, h0, h1, h2, π, hπ, hall, rfl⟩
    exact ⟨a0, h0, a1, h1, a2, h2, π, hπ, by simp [hall]⟩

private theorem aux_fr_perms3_cases {π : List ℕ} (h : π ∈ perms3) :
    π = [0, 1, 2] ∨ π = [0, 2, 1] ∨ π = [1, 0, 2] ∨ π = [1, 2, 0] ∨ π = [2, 0, 1] ∨
      π = [2, 1, 0] := by
  simpa [perms3] using h

private theorem aux_fr_bOf_inj {n : ℕ} {v v' : List ℕ} (hv : zOK n v = true)
    (hv' : zOK n v' = true) (h : bOf n v = bOf n v') :
    v.getD 0 0 = v'.getD 0 0 ∧ v.getD 1 0 = v'.getD 1 0 ∧ v.getD 2 0 = v'.getD 2 0 := by
  simp only [zOK, decide_eq_true_eq] at hv hv'
  simp only [bOf, List.cons.injEq] at h
  omega

/-- The vertex list of a kept cell determines `(a, π)`. -/
private theorem aux_fr_cell_inj {n a0 a1 a2 a0' a1' a2' : ℕ} {π π' : List ℕ} (hπ : π ∈ perms3)
    (hπ' : π' ∈ perms3) (hok : (zVerts [a0, a1, a2] π).all (zOK n) = true)
    (hok' : (zVerts [a0', a1', a2'] π').all (zOK n) = true)
    (h : (zVerts [a0, a1, a2] π).map (bOf n) = (zVerts [a0', a1', a2'] π').map (bOf n)) :
    a0 = a0' ∧ a1 = a1' ∧ a2 = a2' ∧ π = π' := by
  simp only [zVerts, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  simp only [zVerts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok hok'
  obtain ⟨e0, e1, e2, -⟩ := h
  have i0 := aux_fr_bOf_inj hok.1 hok'.1 e0
  have i1 := aux_fr_bOf_inj hok.2.1 hok'.2.1 e1
  have i2 := aux_fr_bOf_inj hok.2.2.1 hok'.2.2.1 e2
  rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases aux_fr_perms3_cases hπ' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [bump] at i0 i1 i2 ⊢ <;> omega

/-- The enumeration has no repeated cell (the vertex list determines `a` and `π`). -/
private theorem aux_fr_mem_blk {n a0 a1 a2 : ℕ} {c : List (List ℕ)} :
    c ∈ perms3.filterMap (fun π =>
      let vs := zVerts [a0, a1, a2] π
      if vs.all (zOK n) then some (vs.map (bOf n)) else none) ↔
    ∃ π ∈ perms3, (zVerts [a0, a1, a2] π).all (zOK n) = true ∧
      c = (zVerts [a0, a1, a2] π).map (bOf n) := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨π, hπ, hc⟩
    by_cases hall : (zVerts [a0, a1, a2] π).all (zOK n) = true
    · simp only [hall, ↓reduceIte] at hc
      exact ⟨π, hπ, hall, (Option.some.inj hc).symm⟩
    · simp [hall] at hc
  · rintro ⟨π, hπ, hall, rfl⟩
    exact ⟨π, hπ, by simp [hall]⟩

private theorem aux_fr_blk_disj {n a0 a1 a2 a0' a1' a2' : ℕ} {c : List (List ℕ)}
    (h : c ∈ perms3.filterMap (fun π =>
      let vs := zVerts [a0, a1, a2] π
      if vs.all (zOK n) then some (vs.map (bOf n)) else none))
    (h' : c ∈ perms3.filterMap (fun π =>
      let vs := zVerts [a0', a1', a2'] π
      if vs.all (zOK n) then some (vs.map (bOf n)) else none)) :
    a0 = a0' ∧ a1 = a1' ∧ a2 = a2' := by
  obtain ⟨π, hπ, hok, rfl⟩ := aux_fr_mem_blk.1 h
  obtain ⟨π', hπ', hok', he⟩ := aux_fr_mem_blk.1 h'
  obtain ⟨h0, h1, h2, -⟩ := aux_fr_cell_inj hπ hπ' hok hok' he
  exact ⟨h0, h1, h2⟩

theorem kuhnCells_nodup (n : ℕ) : (kuhnCells n).Nodup := by
  unfold kuhnCells
  rw [List.nodup_flatMap]
  refine ⟨fun a0 _ => ?_, List.nodup_range.pairwise_of_forall_ne fun a0 _ a0' _ hne c hc hc' => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun a1 _ => ?_,
      List.nodup_range.pairwise_of_forall_ne fun a1 _ a1' _ hne c hc hc' => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun a2 _ => ?_,
        List.nodup_range.pairwise_of_forall_ne fun a2 _ a2' _ hne c hc hc' => ?_⟩
      · unfold List.Nodup
        rw [List.pairwise_filterMap]
        refine (show perms3.Nodup by decide).pairwise_of_forall_ne fun π hπ π' hπ' hne => ?_
        intro c hc c' hc' hcc
        subst hcc
        by_cases hall : (zVerts [a0, a1, a2] π).all (zOK n) = true
        · by_cases hall' : (zVerts [a0, a1, a2] π').all (zOK n) = true
          · simp only [hall, hall', ↓reduceIte, Option.some.injEq] at hc hc'
            exact hne (aux_fr_cell_inj hπ hπ' hall hall' (hc.trans hc'.symm)).2.2.2
          · simp [hall'] at hc'
        · simp [hall] at hc
      · exact hne (aux_fr_blk_disj hc hc').2.2
    · simp only [List.mem_flatMap] at hc hc'
      obtain ⟨a2, -, hc⟩ := hc
      obtain ⟨a2', -, hc'⟩ := hc'
      exact hne (aux_fr_blk_disj hc hc').2.1
  · simp only [List.mem_flatMap] at hc hc'
    obtain ⟨a1, -, a2, -, hc⟩ := hc
    obtain ⟨a1', -, a2', -, hc'⟩ := hc'
    exact hne (aux_fr_blk_disj hc hc').1

/-- Every cell has four vertices, each a `4`-vector of sum `n`. -/
theorem mem_kuhnCells_shape {n : ℕ} {cell : List (List ℕ)} (h : cell ∈ kuhnCells n) :
    cell.length = 4 ∧ ∀ b ∈ cell, b.length = 4 ∧ b.sum = n := by
  obtain ⟨a0, a1, a2, -, -, -, π, -, hok, rfl⟩ := mem_kuhnCells_iff.1 h
  refine ⟨by simp [zVerts], fun b hb => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
  have := List.all_eq_true.1 hok v hv
  simp only [zOK, decide_eq_true_eq] at this
  refine ⟨by simp [bOf], ?_⟩
  simp only [bOf, List.sum_cons, List.sum_nil]
  omega

/-- `bary (xOf n b) = b / n` for a `4`-vector of sum `n`. -/
theorem bary_xOf {n : ℕ} (hn : 0 < n) {b : List ℕ} (hb : b.length = 4) (hsum : b.sum = n) :
    bary (xOf n b) = fun i : Fin 4 => ((b.getD i 0 : ℕ) : ℝ) / n := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := List.length_eq_four.1 hb
  simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs : (b0 : ℝ) + b1 + b2 + b3 = n := by
    rw [← hsum]; push_cast; ring
  funext i
  fin_cases i <;> simp [bary, xOf] <;> field_simp <;> linarith

/-! ### Geometry helpers -/

/-- The vertices `0, e₀, e₀ + e₁, e₀ + e₁ + e₂` of the identity cell `T3`. -/
private def aux_fr_wv : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]

private theorem aux_fr_xOf_bOf {n : ℕ} {v : List ℕ} (h1 : v.getD 1 0 ≤ v.getD 0 0)
    (h2 : v.getD 2 0 ≤ v.getD 1 0) :
    xOf n (bOf n v) = ![(v.getD 0 0 : ℝ) / n, (v.getD 1 0 : ℝ) / n, (v.getD 2 0 : ℝ) / n] := by
  have e1 : v.getD 0 0 - v.getD 1 0 + (v.getD 1 0 - v.getD 2 0) + v.getD 2 0 = v.getD 0 0 := by
    omega
  have e2 : v.getD 1 0 - v.getD 2 0 + v.getD 2 0 = v.getD 1 0 := by omega
  show ![((v.getD 0 0 - v.getD 1 0 + (v.getD 1 0 - v.getD 2 0) + v.getD 2 0 : ℕ) : ℝ) / n,
    ((v.getD 1 0 - v.getD 2 0 + v.getD 2 0 : ℕ) : ℝ) / n, ((v.getD 2 0 : ℕ) : ℝ) / n] = _
  rw [e1, e2]

private theorem aux_fr_vert {n a0 a1 a2 : ℕ} {π : List ℕ} (hπ : π ∈ perms3)
    (hok : (zVerts [a0, a1, a2] π).all (zOK n) = true) (k : Fin 4) :
    xOf n (((zVerts [a0, a1, a2] π).map (bOf n)).getD k []) =
      cellMap n [a0, a1, a2] π (aux_fr_wv k) := by
  simp only [zVerts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
  rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [bump, zOK] at hok <;>
  fin_cases k <;> simp [zVerts, bump] <;>
  rw [aux_fr_xOf_bOf (by simp; omega) (by simp; omega)] <;>
  funext i <;> fin_cases i <;> simp [cellMap, aux_fr_wv, Fin.sum_univ_three]

private theorem aux_fr_cellMap_sum {n : ℕ} (a π : List ℕ) (lam : Fin 4 → ℝ)
    (hsum : ∑ i, lam i = 1) (w : Fin 4 → Fin 3 → ℝ) :
    ∑ k, lam k • cellMap n a π (w k) = cellMap n a π (∑ k, lam k • w k) := by
  funext i
  simp only [cellMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Fin.sum_univ_three]
  rw [Fin.sum_univ_four] at hsum
  split_ifs <;> linear_combination ((a.getD (↑i) 0 : ℕ) : ℝ) / (n : ℝ) * hsum

private theorem aux_fr_sum_wv (lam : Fin 4 → ℝ) :
    ∑ k, lam k • aux_fr_wv k = ![lam 1 + lam 2 + lam 3, lam 2 + lam 3, lam 3] := by
  funext i
  fin_cases i <;> simp [aux_fr_wv, Fin.sum_univ_four]

private theorem aux_fr_mem_convexHull_fin4 {V : Fin 4 → Fin 3 → ℝ} {x : Fin 3 → ℝ} :
    x ∈ convexHull ℝ (range V) ↔ ∃ lam : Fin 4 → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      x = ∑ i, lam i • V i := by
  constructor
  · intro hx
    refine (convexHull_min ?_ ?_ : convexHull ℝ (range V) ⊆ {x | ∃ lam : Fin 4 → ℝ,
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ x = ∑ i, lam i • V i}) hx
    · rintro _ ⟨j, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, fun i => ?_, by simp, by simp⟩
      dsimp only
      split_ifs <;> norm_num
    · rintro _ ⟨l1, h10, h11, rfl⟩ _ ⟨l2, h20, h21, rfl⟩ s t hs ht hst
      refine ⟨fun i => s * l1 i + t * l2 i, fun i => ?_, ?_, ?_⟩
      · have := h10 i; have := h20 i; positivity
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h11, h21, hst]
      · simp [Finset.smul_sum, add_smul, smul_smul, Finset.sum_add_distrib]
  · rintro ⟨lam, h0, h1, rfl⟩
    exact mem_convexHull_of_exists_fintype lam V h0 h1 (fun i => mem_range_self i) rfl

private theorem aux_fr_cellSet_eq_hull {n : ℕ} {cell : List (List ℕ)} (hlen : cell.length = 4) :
    cellSet n cell = convexHull ℝ (range fun k : Fin 4 => xOf n (cell.getD k [])) := by
  obtain ⟨c0, c1, c2, c3, rfl⟩ := List.length_eq_four.1 hlen
  unfold cellSet
  congr 1
  ext y
  simp only [mem_image, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases hb with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨k, rfl⟩
    fin_cases k
    exacts [⟨c0, by simp⟩, ⟨c1, by simp⟩, ⟨c2, by simp⟩, ⟨c3, by simp⟩]

/-- `cellSet_eq_image` under the simplex condition on the four vertices (without it the
statement fails: `aux_fr_counterexample_cellSet_eq_image`). -/
private theorem aux_fr_cellSet_eq_image {n : ℕ} {a0 a1 a2 : ℕ} {π : List ℕ}
    (hπ : π ∈ perms3) (hok : (zVerts [a0, a1, a2] π).all (zOK n) = true) :
    cellSet n ((zVerts [a0, a1, a2] π).map (bOf n)) = cellMap n [a0, a1, a2] π '' T3 := by
  have hlen : ((zVerts [a0, a1, a2] π).map (bOf n)).length = 4 := by simp [zVerts]
  ext x
  rw [aux_fr_cellSet_eq_hull hlen, aux_fr_mem_convexHull_fin4]
  simp only [aux_fr_vert hπ hok]
  constructor
  · rintro ⟨lam, h0, h1, rfl⟩
    refine ⟨![lam 1 + lam 2 + lam 3, lam 2 + lam 3, lam 3], ?_, ?_⟩
    · have h1' := h1
      rw [Fin.sum_univ_four] at h1'
      have := h0 0; have := h0 1; have := h0 2; have := h0 3
      simp only [T3, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [aux_fr_cellMap_sum _ _ lam h1, aux_fr_sum_wv]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨bary t, (bary_mem_Δ4 ht).1, sum_bary t, ?_⟩
    rw [aux_fr_cellMap_sum _ _ _ (sum_bary t), aux_fr_sum_wv]
    congr 1
    funext i
    fin_cases i <;> simp [bary]

/-- A cell is the image of the identity cell `T3` under its affine map. -/
theorem cellSet_eq_image {n : ℕ} {a0 a1 a2 : ℕ} {π : List ℕ} (hπ : π ∈ perms3)
    (hok : (zVerts [a0, a1, a2] π).all (zOK n) = true) :
    cellSet n ((zVerts [a0, a1, a2] π).map (bOf n)) = cellMap n [a0, a1, a2] π '' T3 :=
  aux_fr_cellSet_eq_image hπ hok

/-- `n x_k − a_k` (the local coordinate in the cube of base `a`), at a natural index. -/
private def aux_fr_Y (n : ℕ) (a : List ℕ) (x : Fin 3 → ℝ) (k : ℕ) : ℝ :=
  if h : k < 3 then n * x ⟨k, h⟩ - a.getD k 0 else 0

/-- The Kuhn-simplex condition `0 ≤ y_{π 2} ≤ y_{π 1} ≤ y_{π 0} ≤ 1` in local coordinates. -/
private def aux_fr_Ord (n : ℕ) (a π : List ℕ) (x : Fin 3 → ℝ) : Prop :=
  0 ≤ aux_fr_Y n a x (π.getD 2 0) ∧ aux_fr_Y n a x (π.getD 2 0) ≤ aux_fr_Y n a x (π.getD 1 0) ∧
    aux_fr_Y n a x (π.getD 1 0) ≤ aux_fr_Y n a x (π.getD 0 0) ∧ aux_fr_Y n a x (π.getD 0 0) ≤ 1

private theorem aux_fr_Y_cellMap {n : ℕ} (hn : 0 < n) (a π : List ℕ) (t : Fin 3 → ℝ) {k : ℕ}
    (hk : k < 3) :
    aux_fr_Y n a (cellMap n a π t) k = ∑ j : Fin 3, (if π.getD j 0 = k then t j else 0) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [aux_fr_Y, hk, ↓reduceDIte, cellMap]
  field_simp
  ring

private theorem aux_fr_mem_image_iff {n : ℕ} (hn : 0 < n) {a0 a1 a2 : ℕ} {π : List ℕ}
    (hπ : π ∈ perms3) {x : Fin 3 → ℝ} :
    x ∈ cellMap n [a0, a1, a2] π '' T3 ↔ aux_fr_Ord n [a0, a1, a2] π x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨t, ⟨h0, h1, h2, h3⟩, rfl⟩
    rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [aux_fr_Ord, aux_fr_Y_cellMap hn, Fin.sum_univ_three] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h
    refine ⟨![aux_fr_Y n [a0, a1, a2] x (π.getD 0 0), aux_fr_Y n [a0, a1, a2] x (π.getD 1 0),
      aux_fr_Y n [a0, a1, a2] x (π.getD 2 0)], ?_, ?_⟩
    · obtain ⟨h0, h1, h2, h3⟩ := h
      simp only [T3, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact ⟨h0, h1, h2, h3⟩
    · funext i
      rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases i <;> simp [cellMap, aux_fr_Y, Fin.sum_univ_three] <;> field_simp

/-- Every point of the cell `(a, π)` has all local coordinates in `[0, 1]`. -/
private theorem aux_fr_Ord_bounds {n : ℕ} {a π : List ℕ} (hπ : π ∈ perms3) {x : Fin 3 → ℝ}
    (h : aux_fr_Ord n a π x) {k : ℕ} (hk : k < 3) :
    0 ≤ aux_fr_Y n a x k ∧ aux_fr_Y n a x k ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases this with rfl | rfl | rfl <;> simp at h0 h1 h2 h3 ⊢ <;> constructor <;> linarith

/-- Two distinct Kuhn orders in one cube force two local coordinates to agree. -/
private theorem aux_fr_Ord_ne {n : ℕ} {a π π' : List ℕ} (hπ : π ∈ perms3) (hπ' : π' ∈ perms3)
    (hne : π ≠ π') {x : Fin 3 → ℝ} (h : aux_fr_Ord n a π x) (h' : aux_fr_Ord n a π' x) :
    aux_fr_Y n a x 0 = aux_fr_Y n a x 1 ∨ aux_fr_Y n a x 1 = aux_fr_Y n a x 2 ∨
      aux_fr_Y n a x 0 = aux_fr_Y n a x 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨h0', h1', h2', h3'⟩ := h'
  rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases aux_fr_perms3_cases hπ' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp at hne h0 h1 h2 h3 h0' h1' h2' h3' ⊢ <;>
  first
  | (left; linarith) | (right; left; linarith) | (right; right; linarith)

private theorem aux_fr_convex_T3 : Convex ℝ T3 := by
  intro x hx y hy s t hs ht hst
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  simp only [T3, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx1 hs, mul_le_mul_of_nonneg_left hy1 ht]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 hs, mul_le_mul_of_nonneg_left hy2 ht]
  · nlinarith [mul_le_mul_of_nonneg_left hx3 hs, mul_le_mul_of_nonneg_left hy3 ht]

theorem cellSet_subset_T3 {n : ℕ} (hn : 0 < n) {cell : List (List ℕ)} (h : cell ∈ kuhnCells n) :
    cellSet n cell ⊆ T3 := by
  obtain ⟨a0, a1, a2, -, -, -, π, -, hok, rfl⟩ := mem_kuhnCells_iff.1 h
  refine convexHull_min ?_ aux_fr_convex_T3
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
  have := List.all_eq_true.1 hok v hv
  simp only [zOK, decide_eq_true_eq] at this
  obtain ⟨h0, h1, h2⟩ := this
  rw [aux_fr_xOf_bOf h1 h2]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [T3, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hn'.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hn'.le
  · rw [div_le_one hn']; exact_mod_cast h0

private theorem aux_fr_cover_of {n : ℕ} (hn : 0 < n) {x : Fin 3 → ℝ} {a0 a1 a2 : ℕ}
    (h0 : a0 < n) (h1 : a1 < n) (h2 : a2 < n) {π : List ℕ} (hπ : π ∈ perms3)
    (hok : (zVerts [a0, a1, a2] π).all (zOK n) = true) (hx : aux_fr_Ord n [a0, a1, a2] π x) :
    ∃ cell ∈ kuhnCells n, x ∈ cellSet n cell :=
  ⟨_, mem_kuhnCells_iff.2 ⟨a0, a1, a2, h0, h1, h2, π, hπ, hok, rfl⟩,
    by rw [aux_fr_cellSet_eq_image hπ hok]; exact (aux_fr_mem_image_iff hn hπ).2 hx⟩

/-- **Cover**: every point of `T3` lies in some cell. -/
theorem T3_subset_cells {n : ℕ} (hn : 0 < n) {x : Fin 3 → ℝ} (hx : x ∈ T3) :
    ∃ cell ∈ kuhnCells n, x ∈ cellSet n cell := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxlo : ∀ i, 0 ≤ x i := fun i => by fin_cases i <;> simp <;> linarith
  have hxhi : ∀ i, x i ≤ 1 := fun i => by fin_cases i <;> simp <;> linarith
  -- the base point: `a_i = min ⌊n x_i⌋₊ (n − 1)`
  obtain ⟨A, hAle, hAge, hAlt, hmono⟩ : ∃ A : Fin 3 → ℕ, (∀ i, (A i : ℝ) ≤ n * x i) ∧
      (∀ i, (n : ℝ) * x i - A i ≤ 1) ∧ (∀ i, A i < n) ∧ (∀ i j, x j ≤ x i → A j ≤ A i) := by
    refine ⟨fun i => min ⌊(n : ℝ) * x i⌋₊ (n - 1), fun i => ?_, fun i => ?_, fun i => ?_,
      fun i j hij => ?_⟩
    · exact (Nat.cast_le.2 (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg hnR.le (hxlo i)))
    · dsimp only
      rcases le_total ⌊(n : ℝ) * x i⌋₊ (n - 1) with h | h
      · rw [min_eq_left h]
        linarith [Nat.lt_floor_add_one ((n : ℝ) * x i)]
      · rw [min_eq_right h, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        nlinarith [hxhi i]
    · exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    · exact min_le_min_right _ (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hij hnR.le))
  have h10 := hmono 0 1 (by simpa using hx2)
  have h21 := hmono 1 2 (by simpa using hx1)
  -- strictness: a later coordinate with a larger local coordinate has a smaller base
  have hstrict : ∀ i j, x j ≤ x i → (n : ℝ) * x i - A i < n * x j - A j → A j < A i := by
    intro i j hij hy
    have : (n : ℝ) * x j ≤ n * x i := mul_le_mul_of_nonneg_left hij hnR.le
    exact_mod_cast (show (A j : ℝ) < A i by linarith)
  have s01 := hstrict 0 1 (by simpa using hx2)
  have s12 := hstrict 1 2 (by simpa using hx1)
  have s02 := hstrict 0 2 (hx1.trans hx2)
  have hA0 := hAlt 0; have hA1 := hAlt 1; have hA2 := hAlt 2
  have l0 := hAle 0; have l1 := hAle 1; have l2 := hAle 2
  have g0 := hAge 0; have g1 := hAge 1; have g2 := hAge 2
  rcases le_or_gt ((n : ℝ) * x 1 - A 1) (n * x 0 - A 0) with c01 | c01 <;>
  rcases le_or_gt ((n : ℝ) * x 2 - A 2) (n * x 1 - A 1) with c12 | c12 <;>
  rcases le_or_gt ((n : ℝ) * x 2 - A 2) (n * x 0 - A 0) with c02 | c02
  · exact aux_fr_cover_of hn hA0 hA1 hA2 (π := [0, 1, 2]) (by simp [perms3])
      (by simp [zVerts, bump, zOK]; omega)
      (by simp [aux_fr_Ord, aux_fr_Y]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · exact absurd c02 (by linarith)
  · have := s12 c12
    exact aux_fr_cover_of hn hA0 hA1 hA2 (π := [0, 2, 1]) (by simp [perms3])
      (by simp [zVerts, bump, zOK]; omega)
      (by simp [aux_fr_Ord, aux_fr_Y]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · have := s12 c12; have := s02 c02
    exact aux_fr_cover_of hn hA0 hA1 hA2 (π := [2, 0, 1]) (by simp [perms3])
      (by simp [zVerts, bump, zOK]; omega)
      (by simp [aux_fr_Ord, aux_fr_Y]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · have := s01 c01
    exact aux_fr_cover_of hn hA0 hA1 hA2 (π := [1, 0, 2]) (by simp [perms3])
      (by simp [zVerts, bump, zOK]; omega)
      (by simp [aux_fr_Ord, aux_fr_Y]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · have := s01 c01; have := s02 c02
    exact aux_fr_cover_of hn hA0 hA1 hA2 (π := [1, 2, 0]) (by simp [perms3])
      (by simp [zVerts, bump, zOK]; omega)
      (by simp [aux_fr_Ord, aux_fr_Y]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · exact absurd c02 (by linarith)
  · have := s01 c01; have := s12 c12
    exact aux_fr_cover_of hn hA0 hA1 hA2 (π := [2, 1, 0]) (by simp [perms3])
      (by simp [zVerts, bump, zOK]; omega)
      (by simp [aux_fr_Ord, aux_fr_Y]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

/-- A coordinate hyperplane is null. -/
private theorem aux_fr_null_coord (i : Fin 3) (c : ℝ) : volume {x : Fin 3 → ℝ | x i = c} = 0 :=
  by rw [volume_pi]; exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c

/-- A hyperplane `x_p − x_q = c` is null. -/
private theorem aux_fr_null_diff {p q : Fin 3} (hpq : p ≠ q) (c : ℝ) :
    volume {x : Fin 3 → ℝ | x p - x q = c} = 0 := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj p : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj q : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
  have hK : LinearMap.ker f ≠ ⊤ := by
    intro h
    have : Pi.single p (1 : ℝ) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    simp [f, LinearMap.mem_ker, hpq.symm] at this
  have h0 : volume (LinearMap.ker f : Set (Fin 3 → ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hK
  have : {x : Fin 3 → ℝ | x p - x q = c} =
      (fun x => Pi.single q c + x) ⁻¹' (LinearMap.ker f : Set (Fin 3 → ℝ)) := by
    ext x
    simp [f, hpq]
    constructor <;> intro h <;> linarith
  rw [this, measure_preimage_add]
  exact h0

/-- Two different bases: the shared coordinate is pinned to a cube face. -/
private theorem aux_fr_coord_eq {n : ℕ} (hn : 0 < n) {c c' : ℕ} {z : ℝ}
    (hb : 0 ≤ n * z - c ∧ n * z - c ≤ 1) (hb' : 0 ≤ n * z - c' ∧ n * z - c' ≤ 1) (hne : c ≠ c') :
    z = (c + 1) / n ∨ z = (c' + 1) / n := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (c : ℝ) + 1 ≤ c' := by exact_mod_cast h
    left; field_simp; linarith
  · have : (c' : ℝ) + 1 ≤ c := by exact_mod_cast h
    right; field_simp; linarith

/-- **Disjointness**: distinct cells meet in a null set. -/
theorem volume_cellSet_inter {n : ℕ} (hn : 0 < n) {cell cell' : List (List ℕ)}
    (h : cell ∈ kuhnCells n) (h' : cell' ∈ kuhnCells n) (hne : cell ≠ cell') :
    volume (cellSet n cell ∩ cellSet n cell') = 0 := by
  obtain ⟨a0, a1, a2, -, -, -, π, hπ, hok, rfl⟩ := mem_kuhnCells_iff.1 h
  obtain ⟨a0', a1', a2', -, -, -, π', hπ', hok', rfl⟩ := mem_kuhnCells_iff.1 h'
  rw [aux_fr_cellSet_eq_image hπ hok, aux_fr_cellSet_eq_image hπ' hok']
  have hnR : (n : ℝ) ≠ 0 := by positivity
  by_cases ha : a0 = a0' ∧ a1 = a1' ∧ a2 = a2'
  · obtain ⟨rfl, rfl, rfl⟩ := ha
    have hne' : π ≠ π' := by rintro rfl; exact hne rfl
    refine measure_mono_null (t := {x | x 0 - x 1 = ((a0 : ℝ) - a1) / n} ∪
      {x | x 1 - x 2 = ((a1 : ℝ) - a2) / n} ∪ {x | x 0 - x 2 = ((a0 : ℝ) - a2) / n}) ?_ ?_
    · rintro x ⟨hx, hx'⟩
      rw [aux_fr_mem_image_iff hn hπ] at hx
      rw [aux_fr_mem_image_iff hn hπ'] at hx'
      rcases aux_fr_Ord_ne hπ hπ' hne' hx hx' with e | e | e <;>
        simp [aux_fr_Y] at e
      · left; left; simp only [mem_ofPred_eq]; field_simp; linarith
      · left; right; simp only [mem_ofPred_eq]; field_simp; linarith
      · right; simp only [mem_ofPred_eq]; field_simp; linarith
    · exact measure_union_null (measure_union_null (aux_fr_null_diff (by decide) _)
        (aux_fr_null_diff (by decide) _)) (aux_fr_null_diff (by decide) _)
  · refine measure_mono_null (t := ⋃ k : Fin 3,
      ({x | x k = (([a0, a1, a2].getD k 0 : ℕ) + 1 : ℝ) / n} ∪
        {x | x k = (([a0', a1', a2'].getD k 0 : ℕ) + 1 : ℝ) / n})) ?_ ?_
    · rintro x ⟨hx, hx'⟩
      rw [aux_fr_mem_image_iff hn hπ] at hx
      rw [aux_fr_mem_image_iff hn hπ'] at hx'
      have b0 := aux_fr_Ord_bounds hπ hx (k := 0) (by norm_num)
      have b1 := aux_fr_Ord_bounds hπ hx (k := 1) (by norm_num)
      have b2 := aux_fr_Ord_bounds hπ hx (k := 2) (by norm_num)
      have b0' := aux_fr_Ord_bounds hπ' hx' (k := 0) (by norm_num)
      have b1' := aux_fr_Ord_bounds hπ' hx' (k := 1) (by norm_num)
      have b2' := aux_fr_Ord_bounds hπ' hx' (k := 2) (by norm_num)
      simp only [aux_fr_Y, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one, ↓reduceDIte,
        List.getD_cons_zero, List.getD_cons_succ] at b0 b1 b2 b0' b1' b2'
      simp only [mem_iUnion, mem_union, mem_ofPred_eq]
      by_cases e0 : a0 = a0'
      · by_cases e1 : a1 = a1'
        · have e2 : a2 ≠ a2' := fun e2 => ha ⟨e0, e1, e2⟩
          exact ⟨2, by simpa using aux_fr_coord_eq hn b2 b2' e2⟩
        · exact ⟨1, by simpa using aux_fr_coord_eq hn b1 b1' e1⟩
      · exact ⟨0, by simpa using aux_fr_coord_eq hn b0 b0' e0⟩
    · exact measure_iUnion_null fun k =>
        measure_union_null (aux_fr_null_coord k _) (aux_fr_null_coord k _)

private theorem aux_fr_lintegral_pow {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    ∫⁻ s in Icc 0 t, ENNReal.ofReal (c * s ^ k) = ENNReal.ofReal (c * t ^ (k + 1) / (k + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  · exact (continuous_const.mul (continuous_pow k)).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact mul_nonneg hc (pow_nonneg hs.1 k)

private theorem aux_fr_vol_seg {s : ℝ} (_hs : 0 ≤ s) :
    volume {z : Fin 1 → ℝ | 0 ≤ z 0 ∧ z 0 ≤ s} = ENNReal.ofReal s := by
  have : {z : Fin 1 → ℝ | 0 ≤ z 0 ∧ z 0 ≤ s} = Set.pi univ (fun _ => Icc 0 s) := by
    ext z
    simp only [mem_univ_pi, Fin.forall_fin_one, mem_Icc, mem_ofPred_eq]
  rw [this, volume_pi_pi]
  simp

private theorem aux_fr_vol_T2 {t : ℝ} (ht : 0 ≤ t) :
    volume {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ t} = ENNReal.ofReal (t ^ 2 / 2) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  set S : Set (ℝ × (Fin 1 → ℝ)) := {p | 0 ≤ p.2 0 ∧ p.2 0 ≤ p.1 ∧ p.1 ≤ t} with hS
  have hSm : MeasurableSet S := by
    rw [hS]; simp only [ofPred_and]
    repeat' apply MeasurableSet.inter
    all_goals exact measurableSet_le (by fun_prop) (by fun_prop)
  have hpre : {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ t} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0 ⁻¹' S := by
    ext y
    simp [hS, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hSm]
  have hsl : ∀ s : ℝ, volume (Prod.mk s ⁻¹' S) =
      (Icc 0 t).indicator (fun s => ENNReal.ofReal (1 * s ^ 1)) s := by
    intro s
    by_cases h : s ∈ Icc 0 t
    · rw [indicator_of_mem h]
      have : Prod.mk s ⁻¹' S = {z : Fin 1 → ℝ | 0 ≤ z 0 ∧ z 0 ≤ s} := by
        ext z; simp [hS, h.2]
      rw [this, aux_fr_vol_seg h.1]; simp
    · rw [indicator_of_notMem h]
      have : Prod.mk s ⁻¹' S = ∅ := by
        ext z; simp only [hS, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, h2⟩; exact h ⟨h0.trans h1, h2⟩
      rw [this, measure_empty]
  simp_rw [hsl]
  rw [lintegral_indicator measurableSet_Icc, aux_fr_lintegral_pow ht 1 zero_le_one 1]
  congr 1; push_cast; ring

private theorem aux_fr_volume_T3 : volume T3 = ENNReal.ofReal (1 / 6) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  set S : Set (ℝ × (Fin 2 → ℝ)) := {p | 0 ≤ p.2 1 ∧ p.2 1 ≤ p.2 0 ∧ p.2 0 ≤ p.1 ∧ p.1 ≤ 1}
    with hS
  have hSm : MeasurableSet S := by
    rw [hS]; simp only [ofPred_and]
    repeat' apply MeasurableSet.inter
    all_goals exact measurableSet_le (by fun_prop) (by fun_prop)
  have hpre : T3 = MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 ⁻¹' S := by
    ext y
    simp [hS, T3, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hSm]
  have hsl : ∀ s : ℝ, volume (Prod.mk s ⁻¹' S) =
      (Icc 0 1).indicator (fun s => ENNReal.ofReal ((1 / 2) * s ^ 2)) s := by
    intro s
    by_cases h : s ∈ Icc 0 1
    · rw [indicator_of_mem h]
      have : Prod.mk s ⁻¹' S = {y : Fin 2 → ℝ | 0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ s} := by
        ext z; simp [hS, h.2]
      rw [this, aux_fr_vol_T2 h.1]; congr 1; ring
    · rw [indicator_of_notMem h]
      have : Prod.mk s ⁻¹' S = ∅ := by
        ext z; simp only [hS, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, h2, h3⟩; exact h ⟨(h0.trans h1).trans h2, h3⟩
      rw [this, measure_empty]
  simp_rw [hsl]
  rw [lintegral_indicator measurableSet_Icc, aux_fr_lintegral_pow zero_le_one _ (by norm_num) 2]
  congr 1; norm_num


/-- The linear part of `cellMap`: `(1/n) P_π`. -/
private def aux_fr_M (n : ℕ) (π : List ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if π.getD j 0 = (i : ℕ) then 1 / (n : ℝ) else 0

private theorem aux_fr_cellMap_eq (n : ℕ) (a π : List ℕ) :
    cellMap n a π = fun x => (fun i : Fin 3 => ((a.getD i 0 : ℕ) : ℝ) / n) +
      Matrix.toLin' (aux_fr_M n π) x := by
  funext x i
  simp only [cellMap, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, aux_fr_M]
  rw [add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem aux_fr_det {n : ℕ} (hn : 0 < n) {π : List ℕ} (hπ : π ∈ perms3) :
    |(aux_fr_M n π).det| = 1 / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Matrix.det_fin_three, aux_fr_M] <;> ring

private theorem aux_fr_volume_image {n : ℕ} (hn : 0 < n) (a : List ℕ) {π : List ℕ}
    (hπ : π ∈ perms3) (S : Set (Fin 3 → ℝ)) :
    volume (cellMap n a π '' S) = ENNReal.ofReal (1 / (n : ℝ) ^ 3) * volume S := by
  rw [aux_fr_cellMap_eq,
    ← Set.image_image (fun y => (fun i : Fin 3 => ((a.getD i 0 : ℕ) : ℝ) / n) + y)
      (Matrix.toLin' (aux_fr_M n π)), Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin', aux_fr_det hn hπ]

/-- Every cell has volume `1/(6n³)` (`T3` has volume `1/6`; the affine map scales by `n⁻³`). -/
theorem volume_cellSet {n : ℕ} (hn : 0 < n) {cell : List (List ℕ)} (h : cell ∈ kuhnCells n) :
    volume (cellSet n cell) = ENNReal.ofReal (1 / (6 * (n : ℝ) ^ 3)) := by
  obtain ⟨a0, a1, a2, -, -, -, π, hπ, hok, rfl⟩ := mem_kuhnCells_iff.1 h
  rw [aux_fr_cellSet_eq_image hπ hok, aux_fr_volume_image hn _ hπ, aux_fr_volume_T3,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem measurableSet_cellSet (n : ℕ) (cell : List (List ℕ)) : MeasurableSet (cellSet n cell) :=
  ((cell.finite_toSet.image (xOf n)).isCompact_convexHull ℝ).isClosed.measurableSet

/-- **The tiling identity**: `∫_{T3} φ = Σ_{cells} ∫_{cell} φ` for `φ` integrable on `T3`. -/
theorem integral_T3_eq_sum_cells {n : ℕ} (hn : 0 < n) {φ : (Fin 3 → ℝ) → ℝ}
    (hφ : IntegrableOn φ T3) :
    ∫ x in T3, φ x = ((kuhnCells n).map fun cell => ∫ x in cellSet n cell, φ x).sum := by
  classical
  let s : {c // c ∈ (kuhnCells n).toFinset} → Set (Fin 3 → ℝ) := fun c => cellSet n c.1
  have hU : T3 = ⋃ c, s c := by
    ext x
    simp only [s, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨cell, hc, hx⟩ := T3_subset_cells hn hx
      exact ⟨⟨cell, List.mem_toFinset.2 hc⟩, hx⟩
    · rintro ⟨⟨c, hc⟩, hx⟩
      exact cellSet_subset_T3 hn (List.mem_toFinset.1 hc) hx
  have hm : ∀ c, NullMeasurableSet (s c) volume := fun c =>
    (measurableSet_cellSet n c.1).nullMeasurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint volume) s) := by
    rintro ⟨c, hc⟩ ⟨c', hc'⟩ hne
    exact volume_cellSet_inter hn (List.mem_toFinset.1 hc) (List.mem_toFinset.1 hc')
      (fun h => hne (Subtype.ext h))
  have hfi : IntegrableOn φ (⋃ c, s c) volume := by rw [← hU]; exact hφ
  have hint := integral_iUnion_ae hm hd hfi
  rw [hU, hint, tsum_fintype]
  rw [Finset.sum_coe_sort (kuhnCells n).toFinset (fun c => ∫ x in cellSet n c, φ x),
    List.sum_toFinset _ (kuhnCells_nodup n)]

/-- A point of a cell is a convex combination of its four vertices (in list order). -/
theorem mem_cellSet_iff {n : ℕ} {cell : List (List ℕ)} (h : cell ∈ kuhnCells n) {x : Fin 3 → ℝ} :
    x ∈ cellSet n cell ↔ ∃ lam : Fin 4 → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      x = ∑ i, lam i • xOf n (cell.getD i []) := by
  rw [aux_fr_cellSet_eq_hull (mem_kuhnCells_shape h).1, aux_fr_mem_convexHull_fin4]

/-- A sign-consistent nonzero `{0, ±1}` step `d` of the `z`-vertices is `±` an edge type:
`b − b' = (−d₀, d₀ − d₁, d₁ − d₂, d₂)`. -/
private theorem aux_fr_edge_of {d0 d1 d2 : ℤ}
    (hd : (0 ≤ d0 ∧ d0 ≤ 1 ∧ 0 ≤ d1 ∧ d1 ≤ 1 ∧ 0 ≤ d2 ∧ d2 ≤ 1) ∨
      (-1 ≤ d0 ∧ d0 ≤ 0 ∧ -1 ≤ d1 ∧ d1 ≤ 0 ∧ -1 ≤ d2 ∧ d2 ≤ 0))
    (hne : ¬ (d0 = 0 ∧ d1 = 0 ∧ d2 = 0)) :
    ∃ e ∈ Sausage.Cert.Trk.edgeTypes,
      (∀ i : Fin 4, (![-d0, d0 - d1, d1 - d2, d2] : Fin 4 → ℤ) i = e.getD i 0) ∨
      (∀ i : Fin 4, (![-d0, d0 - d1, d1 - d2, d2] : Fin 4 → ℤ) i = -e.getD i 0) := by
  have h0 : d0 = -1 ∨ d0 = 0 ∨ d0 = 1 := by omega
  have h1 : d1 = -1 ∨ d1 = 0 ∨ d1 = 1 := by omega
  have h2 : d2 = -1 ∨ d2 = 0 ∨ d2 = 1 := by omega
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl <;> first | (exfalso; omega) | decide

/-- Every edge of a cell is `±` one of the seven `edgeTypes` (in `b`-units). -/
theorem edge_mem_edgeTypes {n : ℕ} {cell : List (List ℕ)} (h : cell ∈ kuhnCells n) {b b' : List ℕ}
    (hb : b ∈ cell) (hb' : b' ∈ cell) (hne : b ≠ b') :
    ∃ e ∈ Sausage.Cert.Trk.edgeTypes,
      (∀ i : Fin 4, ((b.getD i 0 : ℕ) : ℤ) - ((b'.getD i 0 : ℕ) : ℤ) = e.getD i 0) ∨
      (∀ i : Fin 4, ((b.getD i 0 : ℕ) : ℤ) - ((b'.getD i 0 : ℕ) : ℤ) = -e.getD i 0) := by
  obtain ⟨a0, a1, a2, -, -, -, π, hπ, hok, rfl⟩ := mem_kuhnCells_iff.1 h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
  obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hb'
  have hz := List.all_eq_true.1 hok v hv
  have hz' := List.all_eq_true.1 hok v' hv'
  simp only [zOK, decide_eq_true_eq] at hz hz'
  have key : ∀ i : Fin 4, (((bOf n v).getD i 0 : ℕ) : ℤ) - (((bOf n v').getD i 0 : ℕ) : ℤ) =
      (![-((v.getD 0 0 : ℤ) - v'.getD 0 0),
        ((v.getD 0 0 : ℤ) - v'.getD 0 0) - ((v.getD 1 0 : ℤ) - v'.getD 1 0),
        ((v.getD 1 0 : ℤ) - v'.getD 1 0) - ((v.getD 2 0 : ℤ) - v'.getD 2 0),
        ((v.getD 2 0 : ℤ) - v'.getD 2 0)] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i <;> simp [bOf] at hz hz' ⊢ <;> omega
  simp only [key]
  simp only [zVerts, List.mem_cons, List.not_mem_nil, or_false] at hv hv'
  rcases aux_fr_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [bump, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero,
    List.set_cons_succ] at hv hv' <;>
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hne
  | exact aux_fr_edge_of (by simp) (by simp)

/-- `cellSet_eq_image` is false as stated: without the simplex condition on the four vertices
the truncated subtractions in `bOf` collapse the cell (`n = 1`, `a = (0, 1, 0)`, `π = id`: every
vertex Kuhn point has `x₀ ≥ 1`, while `cellMap` sends `0 ∈ T3` to `(0, 1, 0)`). The statement
holds under `(zVerts [a0, a1, a2] π).all (zOK n) = true` (`aux_fr_cellSet_eq_image`). -/
theorem aux_fr_counterexample_cellSet_eq_image :
    ¬ (∀ {n : ℕ} (_ : 0 < n) {a0 a1 a2 : ℕ} {π : List ℕ} (_ : π ∈ perms3),
      cellSet n ((zVerts [a0, a1, a2] π).map (bOf n)) = cellMap n [a0, a1, a2] π '' T3) := by
  intro H
  have h := H (n := 1) one_pos (a0 := 0) (a1 := 1) (a2 := 0) (π := [0, 1, 2])
    (by simp [perms3])
  have hmem : cellMap 1 [0, 1, 0] [0, 1, 2] 0 ∈ cellMap 1 [0, 1, 0] [0, 1, 2] '' T3 :=
    ⟨0, by simp [T3], rfl⟩
  rw [← h] at hmem
  have hsub : cellSet 1 ((zVerts [0, 1, 0] [0, 1, 2]).map (bOf 1)) ⊆
      {y : Fin 3 → ℝ | 1 ≤ y 0} := by
    refine convexHull_min ?_ (convex_halfSpace_ge
      (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).isLinear 1)
    rintro _ ⟨b, hb, rfl⟩
    simp [zVerts, bump, bOf] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> norm_num [xOf]
  have := hsub hmem
  simp [cellMap] at this
  exact absurd this (by norm_num)

/-- info: 'Sausage.Trk.integral_T3_eq_sum_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_T3_eq_sum_cells

/-- info: 'Sausage.Trk.volume_cellSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms volume_cellSet

end Sausage.Trk
