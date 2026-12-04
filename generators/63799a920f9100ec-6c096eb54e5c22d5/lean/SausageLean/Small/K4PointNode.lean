import SausageLean.Small.K4PointDefs

/-!
# The node value of a k = 4 Voronoi slice as an S² region

At height `t = ⟨v, e_i⟩` (`t = cos r`) a point `cos r · e_i + sin r · w` (`w` a unit vector orthogonal to
`e_i`) lies in the Voronoi cell of `e_i` iff `⟨w, n_ij⟩ ≤ μ b_ij` for every `j ≠ i`, with
`μ = t/√(1 − t²)`, `b_ij = (1 − g_ij)/√(1 − g_ij²) = tan(γ_ij/2)` and `n_ij` the unit vector of
`e_j − g_ij e_i` (`g_ij = ⟨e_i, e_j⟩`). So the slice value `S_i(t)` is the normalised measure of an
intersection of three half-space caps of the 2-sphere of `e_i^⊥` (`sliceS_eq_region`): the object a
node evaluator encloses.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4

/-- The unit normal `n_ij` of the wall between the Voronoi cells of `e_i` and `e_j`, in `e_i^⊥`. -/
def wallNormal (e : Fin 4 → E 4) (i j : Fin 4) : E 4 :=
  ‖e j - ⟪e j, e i⟫ • e i‖⁻¹ • (e j - ⟪e j, e i⟫ • e i)

/-- `b_ij = (1 − g_ij)/√(1 − g_ij²) = tan(γ_ij/2)`. -/
def wallB (e : Fin 4 → E 4) (i j : Fin 4) : ℝ :=
  (1 - ⟪e i, e j⟫) / √(1 - ⟪e i, e j⟫ ^ 2)

/-- `‖e_j − g e_i‖ = √(1 − g²)` for unit `e_i, e_j`, `g = ⟨e_j, e_i⟩`. -/
private theorem norm_sub_proj {x y : E 4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - ⟪y, x⟫ • x‖ = √(1 - ⟪x, y⟫ ^ 2) := by
  have h : ‖y - ⟪y, x⟫ • x‖ ^ 2 = 1 - ⟪x, y⟫ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx, hy, real_inner_smul_right,
      real_inner_comm x y, mul_one, sq_abs]
    ring
  rw [← h, sqrt_sq (norm_nonneg _)]

/-- **The slice value as an S² region**: for `0 ≤ t < 1` and pairwise inner products in `(−1, 1)`,
`S_i(t)` is the normalised measure of `{w ∈ S(e_i^⊥) : ⟨w, n_ij⟩ ≤ (t/√(1 − t²)) b_ij, j ≠ i}`. -/
theorem sliceS_eq_region (e : Fin 4 → E 4) (he : ∀ i, ‖e i‖ = 1) (i : Fin 4)
    (hg : ∀ j, j ≠ i → ⟪e i, e j⟫ ∈ Ioo (-1 : ℝ) 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sliceS e i t = (omegaOf (ℝ ∙ e i)ᗮ).real
      {w | ∀ j, j ≠ i → ⟪((w : (ℝ ∙ e i)ᗮ) : E 4), wallNormal e i j⟫ ≤
        t / √(1 - t ^ 2) * wallB e i j} := by
  have hE : ∀ η ∈ Finset.univ.image e, ‖η‖ = 1 := by
    intro η hη
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
    exact he j
  set r := arccos t with hr
  have hcr : cos r = t := cos_arccos (by linarith) ht1.le
  have hsr : sin r = √(1 - t ^ 2) := by rw [hr, sin_arccos]
  have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 (by nlinarith)
  unfold sliceS Omega
  congr 1
  ext w
  have hw1 : ‖((w : (ℝ ∙ e i)ᗮ) : E 4)‖ = 1 := by
    rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere w
  have hwi : ⟪e i, ((w : (ℝ ∙ e i)ᗮ) : E 4)⟫ = 0 := inner_orthogonal_singleton _
  simp only [mem_ofPred_eq]
  rw [mem_sphVoronoi_iff hE (he i) (norm_geod_of_mem_sphere (he i) w r)]
  have hgi : ⟪geod (e i) ((w : (ℝ ∙ e i)ᗮ) : E 4) r, e i⟫ = t := by
    rw [inner_geod_left (he i) hwi, hcr]
  -- the condition for one neighbour `j ≠ i`
  have key : ∀ j, j ≠ i → (⟪geod (e i) ((w : (ℝ ∙ e i)ᗮ) : E 4) r, e j⟫ ≤ t ↔
      ⟪((w : (ℝ ∙ e i)ᗮ) : E 4), wallNormal e i j⟫ ≤ t / √(1 - t ^ 2) * wallB e i j) := by
    intro j hj
    obtain ⟨hg0, hg1⟩ := hg j hj
    set g := ⟪e i, e j⟫ with hgdef
    have hq : 0 < √(1 - g ^ 2) := sqrt_pos.2 (by nlinarith)
    have hN := norm_sub_proj (he i) (he j)
    rw [← hgdef] at hN
    have hwj : ⟪((w : (ℝ ∙ e i)ᗮ) : E 4), e j⟫ =
        √(1 - g ^ 2) * ⟪((w : (ℝ ∙ e i)ᗮ) : E 4), wallNormal e i j⟫ := by
      unfold wallNormal
      have hwi' : ⟪((w : (ℝ ∙ e i)ᗮ) : E 4), e i⟫ = 0 := by rw [real_inner_comm]; exact hwi
      rw [real_inner_smul_right, hN, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul, inner_sub_right,
        real_inner_smul_right, hwi', mul_zero, sub_zero]
    have hgeo : ⟪geod (e i) ((w : (ℝ ∙ e i)ᗮ) : E 4) r, e j⟫ =
        t * g + √(1 - t ^ 2) * ⟪((w : (ℝ ∙ e i)ᗮ) : E 4), e j⟫ := by
      unfold geod
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hcr, hsr, hgdef]
    rw [hgeo, hwj, wallB, ← hgdef]
    constructor
    · intro h
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hs hq)]
      nlinarith
    · intro h
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hs hq)] at h
      nlinarith
  constructor
  · intro h j hj
    have := h (e j) (Finset.mem_image_of_mem e (Finset.mem_univ j))
    rw [hgi] at this
    exact (key j hj).1 this
  · intro h η hη
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
    rw [hgi]
    by_cases hj : j = i
    · subst hj; rw [hgi]
    · exact (key j hj).2 (h j hj)

end Sausage.Small.K4
