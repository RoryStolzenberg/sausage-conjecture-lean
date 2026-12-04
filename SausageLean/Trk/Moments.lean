import SausageLean.Trk.Freudenthal

/-!
# Quadratic forms on the cells: the exact cell mean, the interpolation identity, monotonicity
(`lem:d5-cert`; trkcert §2.5, tcread `[S5]–[S7]`)

* `integral_qR_cellSet`: for ANY bilinear `A` and any Freudenthal cell with vertices `w_i` (as
  barycentric vectors `b_i/n`), `∫_cell q_A(bary x) dx = vol · (Σ_i q_A(w_i) + q_A(Σ_i w_i))/20`,
  `vol = 1/(6n³)`. Route: `cellSet_eq_image` (the cell is `cellMap '' T3` with the affine
  `cellMap`), `bary (cellMap x) = Σ_k bary x k • bary (vertex_k)` (both sides are affine in `x`
  and agree on the four vertices of `T3`: `0, e₀, e₀+e₁, e₀+e₁+e₂`, whose `bary` are the standard
  basis vectors), the change of variables `∫_{cellMap '' T3} φ = n⁻³ ∫_{T3} φ ∘ cellMap`
  (as in `volume_cellSet`'s proof), and the Dirichlet moments
  `∫_{T3} bary x i * bary x j dx = (1 + δ_ij)/120` (iterated integrals of polynomials on
  `{1 ≥ x₀ ≥ x₁ ≥ x₂ ≥ 0}`: `piFinSuccAbove` slicing, `intervalIntegral`).
* `qR_combo`: `q_A(Σλ_i w_i) = Σλ_i q_A(w_i) − ½ Σ_{i,j} λ_iλ_j q_A(w_i − w_j)` for symmetric `A`
  and `Σλ = 1` (pure algebra; expand both sides).
* `sum_offdiag_le`: `Σ_{i≠j} λ_iλ_j = 1 − Σλ_i² ≤ 3/4` on the simplex (`Σλ_i² ≥ (Σλ_i)²/4`).
* `qR_mono_M`, `qR_mono_β`: entrywise monotonicity in `M` for `β ≥ 0`; coordinatewise
  monotonicity in `β` for `M ≥ 0`.
* `bary_mem_cellSet`: a point of a cell has barycentric vector a convex combination of the four
  vertex vectors `b_k/n` (`mem_cellSet_iff`, `bary_xOf`, `bary` affine).

Lane `leantrk`, 2026-10-07. Helper: `leantrk-moments`.
-/

open Set MeasureTheory

noncomputable section

namespace Sausage.Trk

/-! ### Algebra of the quadratic form -/

/-- The bilinear form `uᵀ A w`. -/
private def aux_mo_qB (A : Fin 4 → Fin 4 → ℝ) (u w : Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ b, u a * w b * A a b

private theorem aux_mo_qR_eq (A : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℝ) :
    qR A u = aux_mo_qB A u u := rfl

private theorem aux_mo_qR_sum (A : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ) :
    qR A (∑ k, c k • v k) = ∑ k, ∑ l, c k * c l * aux_mo_qB A (v k) (v l) := by
  simp only [qR, aux_mo_qB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  ring

private theorem aux_mo_qR_sub (A : Fin 4 → Fin 4 → ℝ) (u w : Fin 4 → ℝ) :
    qR A (u - w) = aux_mo_qB A u u + aux_mo_qB A w w - aux_mo_qB A u w - aux_mo_qB A w u := by
  simp only [qR, aux_mo_qB, Pi.sub_apply, Fin.sum_univ_four]
  ring

/-- **The vertex-interpolation identity** for a symmetric form and weights summing to `1`. -/
theorem qR_combo {A : Fin 4 → Fin 4 → ℝ} (hA : ∀ i j, A i j = A j i) {lam : Fin 4 → ℝ}
    (hlam : ∑ i, lam i = 1) (w : Fin 4 → Fin 4 → ℝ) :
    qR A (∑ i, lam i • w i) =
      ∑ i, lam i * qR A (w i) - (1 / 2) * ∑ i, ∑ j, lam i * lam j * qR A (w i - w j) := by
  rw [aux_mo_qR_sum]
  simp only [aux_mo_qR_sub]
  simp only [aux_mo_qR_eq]
  rw [Fin.sum_univ_four] at hlam
  simp only [Fin.sum_univ_four]
  linear_combination (lam 0 * aux_mo_qB A (w 0) (w 0) + lam 1 * aux_mo_qB A (w 1) (w 1) +
    lam 2 * aux_mo_qB A (w 2) (w 2) + lam 3 * aux_mo_qB A (w 3) (w 3)) * hlam

/-- `Σ_{i ≠ j} λ_i λ_j ≤ 3/4` on the simplex. -/
theorem sum_offdiag_le {lam : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) :
    ∑ i, ∑ j, (if i = j then 0 else lam i * lam j) ≤ 3 / 4 := by
  simp only [Fin.sum_univ_four] at h1 ⊢
  simp
  nlinarith [sq_nonneg (lam 0 - 1/4), sq_nonneg (lam 1 - 1/4), sq_nonneg (lam 2 - 1/4),
    sq_nonneg (lam 3 - 1/4)]

/-- Entrywise monotonicity in `M` on nonnegative `β`. -/
theorem qR_mono_M {M M' : Fin 4 → Fin 4 → ℝ} (h : ∀ i j, M i j ≤ M' i j) {β : Fin 4 → ℝ}
    (hβ : ∀ i, 0 ≤ β i) : qR M β ≤ qR M' β :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hβ i) (hβ j))

/-- Coordinatewise monotonicity in `β` for `M ≥ 0`. -/
theorem qR_mono_β {M : Fin 4 → Fin 4 → ℝ} (hM : ∀ i j, 0 ≤ M i j) {β β' : Fin 4 → ℝ}
    (h0 : ∀ i, 0 ≤ β i) (h : ∀ i, β i ≤ β' i) : qR M β ≤ qR M β' :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul (h i) (h j) (h0 j) ((h0 i).trans (h i))) (hM i j)

theorem qR_nonneg {M : Fin 4 → Fin 4 → ℝ} (hM : ∀ i j, 0 ≤ M i j) {β : Fin 4 → ℝ}
    (hβ : ∀ i, 0 ≤ β i) : 0 ≤ qR M β :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hβ i) (hβ j)) (hM i j)

private theorem aux_mo_bary_comb (lam : Fin 4 → ℝ) (h : ∑ i, lam i = 1) (y : Fin 4 → Fin 3 → ℝ) :
    bary (∑ k, lam k • y k) = ∑ k, lam k • bary (y k) := by
  rw [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [bary, Finset.sum_apply, Fin.sum_univ_four] <;> first | ring1 | linear_combination -h

/-- A point of a cell: its barycentric vector is a convex combination of the vertices' `b/n`. -/
theorem bary_mem_cellSet {n : ℕ} (hn : 0 < n) {cell : List (List ℕ)} (h : cell ∈ kuhnCells n)
    {x : Fin 3 → ℝ} (hx : x ∈ cellSet n cell) :
    ∃ lam : Fin 4 → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      bary x = ∑ k, lam k • fun i : Fin 4 => (((cell.getD k []).getD i 0 : ℕ) : ℝ) / n := by
  obtain ⟨lam, h0, h1, rfl⟩ := (mem_cellSet_iff h).1 hx
  refine ⟨lam, h0, h1, ?_⟩
  rw [aux_mo_bary_comb lam h1]
  obtain ⟨hlen, hsh⟩ := mem_kuhnCells_shape h
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : cell.getD k [] ∈ cell := by
    obtain ⟨c0, c1, c2, c3, rfl⟩ := List.length_eq_four.1 hlen
    fin_cases k <;> simp
  rw [bary_xOf hn (hsh _ hk).1 (hsh _ hk).2]


/-! ### Slicing `T3` (Tonelli) and the monomial moments -/

private theorem aux_mo_isClosed_T3 : IsClosed T3 := by
  unfold T3
  simp only [ofPred_and]
  refine ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter
    (isClosed_le ?_ ?_)))) <;> fun_prop

private theorem aux_mo_isCompact_T3 : IsCompact T3 := by
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset aux_mo_isClosed_T3 ?_
  rintro x ⟨h0, h1, h2, h3⟩
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

private theorem aux_mo_measurableSet_T3 : MeasurableSet T3 := aux_mo_isClosed_T3.measurableSet

/-- Slicing off the first coordinate (Tonelli). -/
private theorem aux_mo_slice {k : ℕ} {G : (Fin (k + 1) → ℝ) → ENNReal} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ t, ∫⁻ y, G (Fin.cons t y) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0 with he
  have h1 : ∫⁻ x, G x = ∫⁻ p, G (e.symm p) ∂(volume : Measure (ℝ × (Fin k → ℝ))) := by
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]; simp
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun p => G (e.symm p)) (hG.comp e.symm.measurable).aemeasurable]
  congr 1; funext t; congr 1; funext y
  congr 1
  simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.consEquiv]

private theorem aux_mo_slice1 {G : (Fin 1 → ℝ) → ENNReal} :
    ∫⁻ z, G z = ∫⁻ r, G (fun _ => r) := by
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
  exact (hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding G).symm

private def aux_mo_T2 (t : ℝ) : Set (Fin 2 → ℝ) := {y | 0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ t}

private theorem aux_mo_measurableSet_T2 (t : ℝ) : MeasurableSet (aux_mo_T2 t) := by
  unfold aux_mo_T2
  simp only [ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals exact measurableSet_le (by fun_prop) (by fun_prop)

private theorem aux_mo_T2_slice {H : (Fin 2 → ℝ) → ENNReal} (hH : Measurable H) (t : ℝ) :
    ∫⁻ y in aux_mo_T2 t, H y = ∫⁻ s in Icc 0 t, ∫⁻ r in Icc 0 s, H ![s, r] := by
  rw [← lintegral_indicator (aux_mo_measurableSet_T2 t),
    aux_mo_slice (hH.indicator (aux_mo_measurableSet_T2 t)),
    ← lintegral_indicator measurableSet_Icc]
  congr 1; funext s
  by_cases hs : s ∈ Icc 0 t
  · rw [indicator_of_mem hs, aux_mo_slice1, ← lintegral_indicator measurableSet_Icc]
    congr 1; funext r
    have hiff : (Fin.cons s (fun _ : Fin 1 => r) : Fin 2 → ℝ) ∈ aux_mo_T2 t ↔ r ∈ Icc 0 s := by
      show (0 ≤ r ∧ r ≤ s ∧ s ≤ t) ↔ (0 ≤ r ∧ r ≤ s)
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hs.2⟩⟩
    by_cases hr : r ∈ Icc 0 s
    · rw [indicator_of_mem (hiff.2 hr), indicator_of_mem hr]
      congr 1; funext i; fin_cases i <;> rfl
    · rw [indicator_of_notMem (mt hiff.1 hr), indicator_of_notMem hr]
  · rw [indicator_of_notMem hs]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    refine indicator_of_notMem (fun hz => hs ⟨?_, ?_⟩) _
    · obtain ⟨h0, h1, h2⟩ := hz; exact h0.trans h1
    · obtain ⟨h0, h1, h2⟩ := hz; exact h2

/-- `∫⁻` over `T3` as an iterated integral `t ∈ [0,1], s ∈ [0,t], r ∈ [0,s]`. -/
private theorem aux_mo_T3_slice {F : (Fin 3 → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ x in T3, F x = ∫⁻ t in Icc 0 1, ∫⁻ s in Icc 0 t, ∫⁻ r in Icc 0 s, F ![t, s, r] := by
  rw [← lintegral_indicator aux_mo_measurableSet_T3,
    aux_mo_slice (hF.indicator aux_mo_measurableSet_T3), ← lintegral_indicator measurableSet_Icc]
  congr 1; funext t
  by_cases ht : t ∈ Icc 0 1
  · rw [indicator_of_mem ht]
    have : ∀ y : Fin 2 → ℝ, T3.indicator F (Fin.cons t y) =
        (aux_mo_T2 t).indicator (fun y => F (Fin.cons t y)) y := by
      intro y
      have hiff : (Fin.cons t y : Fin 3 → ℝ) ∈ T3 ↔ y ∈ aux_mo_T2 t := by
        show (0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ t ∧ t ≤ 1) ↔ (0 ≤ y 1 ∧ y 1 ≤ y 0 ∧ y 0 ≤ t)
        exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, ht.2⟩⟩
      by_cases hy : y ∈ aux_mo_T2 t
      · rw [indicator_of_mem (hiff.2 hy), indicator_of_mem hy]
      · rw [indicator_of_notMem (mt hiff.1 hy), indicator_of_notMem hy]
    simp_rw [this]
    rw [lintegral_indicator (aux_mo_measurableSet_T2 t),
      aux_mo_T2_slice (H := fun y => F (Fin.cons t y))
        (hF.comp (continuous_const.finCons continuous_id).measurable) t]
    rfl
  · rw [indicator_of_notMem ht]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    refine indicator_of_notMem (fun hz => ht ⟨?_, ?_⟩) _
    · obtain ⟨h0, h1, h2, h3⟩ := hz; exact (h0.trans h1).trans h2
    · obtain ⟨h0, h1, h2, h3⟩ := hz; exact h3

private theorem aux_mo_lintegral_pow {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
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

/-- The monomial moments of `T3`, as lower integrals. -/
private theorem aux_mo_lintegral_mono (a b c : ℕ) :
    ∫⁻ x in T3, ENNReal.ofReal (x 0 ^ a * x 1 ^ b * x 2 ^ c) =
      ENNReal.ofReal (1 / (((c : ℝ) + 1) * ((b : ℝ) + c + 2) * ((a : ℝ) + b + c + 3))) := by
  rw [aux_mo_T3_slice (by fun_prop)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hc1 : (0 : ℝ) < c + 1 := by positivity
  have hc2 : (0 : ℝ) < b + c + 2 := by positivity
  have hc3 : (0 : ℝ) < a + b + c + 3 := by positivity
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun t =>
    ENNReal.ofReal (1 / ((c + 1) * (b + c + 2)) * t ^ (a + b + c + 2))) ?_]
  · rw [aux_mo_lintegral_pow zero_le_one _ (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  intro t ht
  dsimp only
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun s =>
    ENNReal.ofReal (t ^ a / (c + 1) * s ^ (b + c + 1))) ?_]
  · rw [aux_mo_lintegral_pow ht.1 _ (by have := ht.1; positivity)]
    congr 1
    push_cast
    field_simp
    ring
  intro s hs
  dsimp only
  rw [aux_mo_lintegral_pow hs.1 _ (by have := ht.1; have := hs.1; positivity)]
  congr 1
  field_simp
  ring

private theorem aux_mo_integral_mono (a b c : ℕ) :
    ∫ x in T3, x 0 ^ a * x 1 ^ b * x 2 ^ c =
      1 / (((c : ℝ) + 1) * ((b : ℝ) + c + 2) * ((a : ℝ) + b + c + 3)) := by
  rw [integral_eq_lintegral_of_nonneg_ae, aux_mo_lintegral_mono, ENNReal.toReal_ofReal
    (by positivity)]
  · filter_upwards [ae_restrict_mem aux_mo_measurableSet_T3] with x hx
    obtain ⟨h0, h1, h2, h3⟩ := hx
    have : 0 ≤ x 1 := h0.trans h1
    have : 0 ≤ x 0 := this.trans h2
    simp only [Pi.zero_apply]
    positivity
  · exact (by fun_prop : Continuous fun x : Fin 3 → ℝ => x 0 ^ a * x 1 ^ b * x 2 ^ c)
      |>.aestronglyMeasurable


/-! ### The Dirichlet moments of `T3` -/

private theorem aux_mo_integrable_T3 {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (volume.restrict T3) :=
  hf.continuousOn.integrableOn_compact aux_mo_isCompact_T3

/-- `∫_{T3} (p + u·x)(q + v·x)` in closed form. -/
private theorem aux_mo_integral_affine_mul (p u0 u1 u2 q v0 v1 v2 : ℝ) :
    ∫ x in T3, (p + u0 * x 0 + u1 * x 1 + u2 * x 2) * (q + v0 * x 0 + v1 * x 1 + v2 * x 2) =
      p * q / 6 + (p * v0 + q * u0) / 8 + (p * v1 + q * u1) / 12 + (p * v2 + q * u2) / 24 +
        u0 * v0 / 10 + u1 * v1 / 20 + u2 * v2 / 60 + (u0 * v1 + u1 * v0) / 15 +
        (u0 * v2 + u2 * v0) / 30 + (u1 * v2 + u2 * v1) / 40 := by
  have e : ∀ x : Fin 3 → ℝ,
      (p + u0 * x 0 + u1 * x 1 + u2 * x 2) * (q + v0 * x 0 + v1 * x 1 + v2 * x 2) =
        ∑ k : Fin 10,
          (![p * q, p * v0 + q * u0, p * v1 + q * u1, p * v2 + q * u2, u0 * v0, u1 * v1, u2 * v2,
              u0 * v1 + u1 * v0, u0 * v2 + u2 * v0, u1 * v2 + u2 * v1] : Fin 10 → ℝ) k *
            (x 0 ^ (![0, 1, 0, 0, 2, 0, 0, 1, 1, 0] : Fin 10 → ℕ) k *
              x 1 ^ (![0, 0, 1, 0, 0, 2, 0, 1, 0, 1] : Fin 10 → ℕ) k *
              x 2 ^ (![0, 0, 0, 1, 0, 0, 2, 0, 1, 1] : Fin 10 → ℕ) k) := by
    intro x
    simp [Fin.sum_univ_succ]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ => (aux_mo_integrable_T3 (by fun_prop)).const_mul _]
  simp_rw [integral_const_mul, aux_mo_integral_mono]
  simp [Fin.sum_univ_succ]
  norm_num
  ring

private def aux_mo_al : Fin 4 → ℝ := ![1, 0, 0, 0]

private def aux_mo_U : Fin 4 → Fin 3 → ℝ := ![![-1, 0, 0], ![1, -1, 0], ![0, 1, -1], ![0, 0, 1]]

private theorem aux_mo_bary_aff (x : Fin 3 → ℝ) (i : Fin 4) :
    bary x i = aux_mo_al i + aux_mo_U i 0 * x 0 + aux_mo_U i 1 * x 1 + aux_mo_U i 2 * x 2 := by
  fin_cases i <;> simp [bary, aux_mo_al, aux_mo_U] <;> ring

/-- The Dirichlet moments on the identity cell: `∫_{T3} bary_i bary_j = (1 + δ_ij)/120`. -/
theorem integral_bary_mul_bary (i j : Fin 4) :
    ∫ x in T3, bary x i * bary x j = (if i = j then 2 else 1) / 120 := by
  simp_rw [aux_mo_bary_aff, aux_mo_integral_affine_mul]
  fin_cases i <;> fin_cases j <;> simp [aux_mo_al, aux_mo_U] <;> norm_num

private theorem aux_mo_continuous_bary (i : Fin 4) : Continuous fun x : Fin 3 → ℝ => bary x i := by
  fin_cases i <;> simp [bary] <;> fun_prop

/-- `∫_{T3} Σ_{k,l} bary_k bary_l C_kl = Σ_{k,l} (1 + δ_kl)/120 · C_kl`. -/
private theorem aux_mo_integral_quad (C : Fin 4 → Fin 4 → ℝ) :
    ∫ x in T3, ∑ k, ∑ l, bary x k * bary x l * C k l =
      ∑ k, ∑ l, (if k = l then 2 else 1) / 120 * C k l := by
  have hi : ∀ k l, Integrable (fun x : Fin 3 → ℝ => bary x k * bary x l * C k l)
      (volume.restrict T3) := fun k l => aux_mo_integrable_T3
        (((aux_mo_continuous_bary k).mul (aux_mo_continuous_bary l)).mul continuous_const)
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_bary_mul_bary]

/-! ### The cell map: vertices, affinity, change of variables -/

private theorem aux_mo_perms3_cases {π : List ℕ} (h : π ∈ perms3) :
    π = [0, 1, 2] ∨ π = [0, 2, 1] ∨ π = [1, 0, 2] ∨ π = [1, 2, 0] ∨ π = [2, 0, 1] ∨
      π = [2, 1, 0] := by
  simpa [perms3] using h

/-- The vertices `0, e₀, e₀ + e₁, e₀ + e₁ + e₂` of the identity cell `T3`. -/
private def aux_mo_wv : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]

private theorem aux_mo_xOf_bOf {n : ℕ} {v : List ℕ} (h1 : v.getD 1 0 ≤ v.getD 0 0)
    (h2 : v.getD 2 0 ≤ v.getD 1 0) :
    xOf n (bOf n v) = ![(v.getD 0 0 : ℝ) / n, (v.getD 1 0 : ℝ) / n, (v.getD 2 0 : ℝ) / n] := by
  have e1 : v.getD 0 0 - v.getD 1 0 + (v.getD 1 0 - v.getD 2 0) + v.getD 2 0 = v.getD 0 0 := by
    omega
  have e2 : v.getD 1 0 - v.getD 2 0 + v.getD 2 0 = v.getD 1 0 := by omega
  show ![((v.getD 0 0 - v.getD 1 0 + (v.getD 1 0 - v.getD 2 0) + v.getD 2 0 : ℕ) : ℝ) / n,
    ((v.getD 1 0 - v.getD 2 0 + v.getD 2 0 : ℕ) : ℝ) / n, ((v.getD 2 0 : ℕ) : ℝ) / n] = _
  rw [e1, e2]

/-- The `k`-th vertex of the cell `(a, π)` is the image of the `k`-th vertex of `T3`. -/
private theorem aux_mo_vert {n a0 a1 a2 : ℕ} {π : List ℕ} (hπ : π ∈ perms3)
    (hok : (zVerts [a0, a1, a2] π).all (zOK n) = true) (k : Fin 4) :
    xOf n (((zVerts [a0, a1, a2] π).map (bOf n)).getD k []) =
      cellMap n [a0, a1, a2] π (aux_mo_wv k) := by
  simp only [zVerts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
  rcases aux_mo_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [bump, zOK] at hok <;>
  fin_cases k <;> simp [zVerts, bump] <;>
  rw [aux_mo_xOf_bOf (by simp; omega) (by simp; omega)] <;>
  funext i <;> fin_cases i <;> simp [cellMap, aux_mo_wv, Fin.sum_univ_three]

private theorem aux_mo_cellMap_sum {n : ℕ} (a π : List ℕ) (lam : Fin 4 → ℝ)
    (hsum : ∑ i, lam i = 1) (w : Fin 4 → Fin 3 → ℝ) :
    ∑ k, lam k • cellMap n a π (w k) = cellMap n a π (∑ k, lam k • w k) := by
  funext i
  simp only [cellMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Fin.sum_univ_three]
  rw [Fin.sum_univ_four] at hsum
  split_ifs <;> linear_combination ((a.getD (↑i) 0 : ℕ) : ℝ) / (n : ℝ) * hsum

private theorem aux_mo_sum_bary_wv (x : Fin 3 → ℝ) : ∑ k, bary x k • aux_mo_wv k = x := by
  funext i
  fin_cases i <;> simp [aux_mo_wv, bary, Fin.sum_univ_four]

/-- The linear part of `cellMap`: `(1/n) P_π`. -/
private def aux_mo_M (n : ℕ) (π : List ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if π.getD j 0 = (i : ℕ) then 1 / (n : ℝ) else 0

private theorem aux_mo_cellMap_eq (n : ℕ) (a π : List ℕ) :
    cellMap n a π = fun x => (fun i : Fin 3 => ((a.getD i 0 : ℕ) : ℝ) / n) +
      Matrix.toLin' (aux_mo_M n π) x := by
  funext x i
  simp only [cellMap, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, aux_mo_M]
  rw [add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem aux_mo_det {n : ℕ} (hn : 0 < n) {π : List ℕ} (hπ : π ∈ perms3) :
    |(aux_mo_M n π).det| = 1 / (n : ℝ) ^ 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases aux_mo_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Matrix.det_fin_three, aux_mo_M] <;> ring

private theorem aux_mo_cellMap_injective {n : ℕ} (hn : 0 < n) (a : List ℕ) {π : List ℕ}
    (hπ : π ∈ perms3) : Function.Injective (cellMap n a π) := by
  intro x y hxy
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h0 := congrFun hxy 0
  have h1 := congrFun hxy 1
  have h2 := congrFun hxy 2
  rcases aux_mo_perms3_cases hπ with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [cellMap, Fin.sum_univ_three, hn'] at h0 h1 h2 <;>
  funext i <;> fin_cases i <;> simp <;> linarith

/-- Change of variables under the affine cell map (Jacobian `n⁻³`). -/
private theorem aux_mo_integral_image {n : ℕ} (hn : 0 < n) (a : List ℕ) {π : List ℕ}
    (hπ : π ∈ perms3) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ x in cellMap n a π '' T3, g x = 1 / (n : ℝ) ^ 3 * ∫ x in T3, g (cellMap n a π x) := by
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (aux_mo_M n π)) with hL
  have hd : ∀ x ∈ T3, HasFDerivWithinAt (cellMap n a π) L T3 x := by
    intro x _
    rw [aux_mo_cellMap_eq]
    exact (L.hasFDerivAt.const_add _).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume aux_mo_measurableSet_T3 hd
    (aux_mo_cellMap_injective hn a hπ).injOn g]
  simp_rw [smul_eq_mul]
  rw [integral_const_mul, hL, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    aux_mo_det hn hπ]

/-- `bary` of a point of a cell, in terms of `bary` of its preimage in `T3`. -/
private theorem aux_mo_bary_cellMap {n a0 a1 a2 : ℕ} {π : List ℕ} (hπ : π ∈ perms3)
    (hok : (zVerts [a0, a1, a2] π).all (zOK n) = true) (x : Fin 3 → ℝ) :
    bary (cellMap n [a0, a1, a2] π x) =
      ∑ k, bary x k • bary (xOf n (((zVerts [a0, a1, a2] π).map (bOf n)).getD k [])) := by
  simp_rw [aux_mo_vert hπ hok]
  rw [← aux_mo_bary_comb _ (sum_bary x), aux_mo_cellMap_sum _ _ _ (sum_bary x),
    aux_mo_sum_bary_wv]

private theorem aux_mo_qR_add4 (A : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → Fin 4 → ℝ) :
    qR A (u 0 + (u 1 + (u 2 + (u 3 + 0)))) = ∑ k, ∑ l, aux_mo_qB A (u k) (u l) := by
  have : u 0 + (u 1 + (u 2 + (u 3 + 0))) = ∑ k, (fun _ => (1 : ℝ)) k • u k := by
    simp [Fin.sum_univ_four, add_assoc]
  rw [this, aux_mo_qR_sum]
  simp

/-- **The exact cell mean of a quadratic form** (Dirichlet second moments). -/
theorem integral_qR_cellSet {n : ℕ} (hn : 0 < n) {cell : List (List ℕ)} (h : cell ∈ kuhnCells n)
    (A : Fin 4 → Fin 4 → ℝ) :
    ∫ x in cellSet n cell, qR A (bary x) =
      (1 / (6 * (n : ℝ) ^ 3)) *
        (((cell.map fun b => qR A (bary (xOf n b))).sum +
          qR A (cell.map fun b => bary (xOf n b)).sum) / 20) := by
  obtain ⟨hlen, -⟩ := mem_kuhnCells_shape h
  obtain ⟨a0, a1, a2, -, -, -, π, hπ, hok, hcell⟩ := mem_kuhnCells_iff.1 h
  have hV : ∀ x, bary (cellMap n [a0, a1, a2] π x) = ∑ k, bary x k • bary (xOf n (cell.getD k [])) :=
    fun x => by rw [hcell]; exact aux_mo_bary_cellMap hπ hok x
  rw [show cellSet n cell = cellMap n [a0, a1, a2] π '' T3 by rw [hcell]; exact cellSet_eq_image hπ hok,
    aux_mo_integral_image hn _ hπ]
  simp_rw [hV, aux_mo_qR_sum, aux_mo_integral_quad]
  obtain ⟨c0, c1, c2, c3, rfl⟩ := List.length_eq_four.1 hlen
  have hsum := aux_mo_qR_add4 A ![bary (xOf n c0), bary (xOf n c1), bary (xOf n c2), bary (xOf n c3)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum, aux_mo_qR_eq]
  simp [Fin.sum_univ_four]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The mean of `qR A (bary ·)` over a cell lies between its min and max over the cell. -/
theorem integral_qR_cellSet_bounds {n : ℕ} (hn : 0 < n) {cell : List (List ℕ)}
    (h : cell ∈ kuhnCells n) (A : Fin 4 → Fin 4 → ℝ) {lo hi : ℝ}
    (hlo : ∀ x ∈ cellSet n cell, lo ≤ qR A (bary x)) (hhi : ∀ x ∈ cellSet n cell, qR A (bary x) ≤ hi) :
    lo * (1 / (6 * (n : ℝ) ^ 3)) ≤ ∫ x in cellSet n cell, qR A (bary x) ∧
      ∫ x in cellSet n cell, qR A (bary x) ≤ hi * (1 / (6 * (n : ℝ) ^ 3)) := by
  have hK : IsCompact (cellSet n cell) :=
    (cell.finite_toSet.image (xOf n)).isCompact_convexHull ℝ
  have hm := measurableSet_cellSet n cell
  have hq : Continuous fun x : Fin 3 → ℝ => qR A (bary x) := by
    unfold qR
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((aux_mo_continuous_bary i).mul (aux_mo_continuous_bary j)).mul continuous_const
  have hI : IntegrableOn (fun x => qR A (bary x)) (cellSet n cell) :=
    hq.continuousOn.integrableOn_compact hK
  have hc : ∀ c : ℝ, ∫ _ in cellSet n cell, c = c * (1 / (6 * (n : ℝ) ^ 3)) := by
    intro c
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_cellSet hn h,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hC : ∀ c : ℝ, IntegrableOn (fun _ : Fin 3 → ℝ => c) (cellSet n cell) :=
    fun c => continuous_const.continuousOn.integrableOn_compact hK
  refine ⟨?_, ?_⟩
  · rw [← hc lo]
    exact setIntegral_mono_on (hC lo) hI hm hlo
  · rw [← hc hi]
    exact setIntegral_mono_on hI (hC hi) hm hhi

/-- info: 'Sausage.Trk.integral_qR_cellSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_qR_cellSet

end Sausage.Trk
