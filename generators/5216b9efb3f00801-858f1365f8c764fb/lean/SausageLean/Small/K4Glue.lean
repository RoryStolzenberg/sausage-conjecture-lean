import SausageLean.Small.K4GlueDefs
import SausageLean.Small.K4Point

/-!
# The k = 4 node checks: soundness, and `PointLower` from the node theorems

What `Small/K4GlueDefs.lean`'s node checks mean, and how they discharge the `PointLower` hypothesis
of `boxChkL_sound` through `pointLower_of_slices`.

* `RegionSound p ev`: the interface a three-cap S² evaluator `ev` meets — its enclosure contains the
  normalised measure of `{w ∈ S² : ⟨w, n_k⟩ ≤ c_k}` for unit `n_k` and `c_k ≥ 0` whenever its bit is
  `true`. It is a hypothesis here; the evaluator's own soundness theorem supplies it.
* `frameMap`, `cornerOf_eq_comp`: the corner built in an orthonormal 4-frame `u` of `E d` is the
  image of the corner built in the standard frame of `E 4` under the linear isometry
  `y ↦ Σ_a y_a u_a`.
* `mem_cellData`: `cellData` encloses the wall normals' Gram and the `b_ij` of cell `i`, and its
  guard gives `⟨f_i, f_j⟩ ∈ (−1, 1)` for the three neighbours `j`.
* `sliceS_eq_region3`: the slice value `S_i(τ(μ))` is the normalised measure of a three-cap region
  of `S²` (`E 3`), transported from `sliceS_eq_region` along a linear isometry `(ℝ ∙ f_i)ᗮ ≃ E 3`.
* `tauGrid`, `tauGrid_monotone`: the grid `τ_a = μ_a/√(1 + μ_a²)`, `τ_n = 1`.
* `pointLower_of_nodeRuns`: node runs over every node of the four cells, and lower ends of the cell
  weights, give `PointLower` in the form `boxChkL_sound` takes.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI

/-- **The interface of a three-cap node evaluator**: for unit `n_0, n_1, n_2 ∈ E 3` whose Gram lies
in `G01, G02, G12` and cosine radii `c_k ≥ 0` in `C0, C1, C2`, a `true` bit means the enclosure
contains the normalised measure of `{w ∈ S² : ⟨w, n_k⟩ ≤ c_k, k = 0, 1, 2}` (a cap with `c_k ≥ 1` is
empty). -/
def RegionSound (p : ℕ) (ev : DI → DI → DI → DI → DI → DI → DI × Bool) : Prop :=
  ∀ (n : Fin 3 → E 3), (∀ k, ‖n k‖ = 1) → ∀ (G01 G02 G12 C0 C1 C2 : DI) (c : Fin 3 → ℝ),
    (Mem p G01 ⟪n 0, n 1⟫ ∧ Mem p G02 ⟪n 0, n 2⟫ ∧ Mem p G12 ⟪n 1, n 2⟫) →
    (Mem p C0 (c 0) ∧ Mem p C1 (c 1) ∧ Mem p C2 (c 2)) → (∀ k, 0 ≤ c k) →
    (ev G01 G02 G12 C0 C1 C2).2 = true →
    Mem p (ev G01 G02 G12 C0 C1 C2).1
      ((omega 3).real {w : sphere (0 : E 3) 1 | ∀ k, ⟪(w : E 3), n k⟫ ≤ c k})

/-! ## The corner in an orthonormal frame is an isometric image of the corner in `E 4` -/

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The linear map `y ↦ Σ_a y_a u_a`. -/
def frameLin (u : Fin 4 → V) : E 4 →ₗ[ℝ] V where
  toFun y := ∑ a, y a • u a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem inner_frameLin {u : Fin 4 → V} (hu : Orthonormal ℝ u) (x y : E 4) :
    ⟪frameLin u x, frameLin u y⟫ = ⟪x, y⟫ := by
  change ⟪∑ a, x a • u a, ∑ a, y a • u a⟫ = ⟪x, y⟫
  rw [hu.inner_sum, PiLp.inner_apply]
  simp [mul_comm]

/-- **The linear isometry `y ↦ Σ_a y_a u_a`** of an orthonormal 4-frame `u`. -/
def frameMap (u : Fin 4 → V) (hu : Orthonormal ℝ u) : E 4 →ₗᵢ[ℝ] V :=
  (frameLin u).isometryOfInner (inner_frameLin hu)

theorem frameMap_vecOf {u : Fin 4 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x : Four Int) :
    frameMap u hu (vecOf p (frame4 (le_refl 4)) x) = vecOf p u x := by
  change frameLin u (vecOf p (frame4 (le_refl 4)) x) = vecOf p u x
  unfold vecOf
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  congr 1
  change ∑ b, (frame4 (le_refl 4) a) b • u b = u a
  simp [frame4, Fin.castLE_refl, PiLp.single_apply]

/-- **The corner in the frame `u`** is the image of the corner in the standard frame of `E 4`. -/
theorem cornerOf_eq_comp {u : Fin 4 → V} (hu : Orthonormal ℝ u) (p : ℕ) (X : Four (Four Int)) :
    cornerOf p u X = frameMap u hu ∘ cornerOf p (frame4 (le_refl 4)) X := by
  funext i
  have hn : ‖vecOf p u (X.get i)‖ = ‖vecOf p (frame4 (le_refl 4)) (X.get i)‖ := by
    rw [← frameMap_vecOf hu, LinearIsometry.norm_map]
  simp only [Function.comp_apply, cornerOf, map_smul, frameMap_vecOf, hn]

end Frame

/-! ## The cell data -/

section Cell

variable {p : ℕ} {e : Fin 4 → E 4}

/-- The pair enclosures `GF` of the six pairs, read as the enclosures of cell `i`. -/
theorem mem_cellGram {G : Six DI} (hG : ∀ q, Mem p (G.get q) ⟪e (pairI q), e (pairJ q)⟫)
    (i : Fin 4) :
    Mem p (cellGram G i).h0 ⟪e i, e (i.succAbove 0)⟫ ∧
      Mem p (cellGram G i).h1 ⟪e i, e (i.succAbove 1)⟫ ∧
      Mem p (cellGram G i).h2 ⟪e i, e (i.succAbove 2)⟫ ∧
      Mem p (cellGram G i).g01 ⟪e (i.succAbove 0), e (i.succAbove 1)⟫ ∧
      Mem p (cellGram G i).g02 ⟪e (i.succAbove 0), e (i.succAbove 2)⟫ ∧
      Mem p (cellGram G i).g12 ⟪e (i.succAbove 1), e (i.succAbove 2)⟫ := by
  have c : ∀ {I : DI} {x y : E 4}, Mem p I ⟪x, y⟫ → Mem p I ⟪y, x⟫ := fun h => by
    rwa [real_inner_comm]
  fin_cases i
  · exact ⟨hG 0, hG 1, hG 2, hG 3, hG 4, hG 5⟩
  · exact ⟨c (hG 0), hG 3, hG 4, hG 1, hG 2, hG 5⟩
  · exact ⟨c (hG 1), c (hG 3), hG 5, hG 0, hG 2, hG 4⟩
  · exact ⟨c (hG 2), c (hG 4), c (hG 5), hG 0, hG 1, hG 3⟩

/-- `‖f_j − g f_i‖ = √(1 − g²)` for unit `f_i, f_j`, `g = ⟨f_j, f_i⟩`. -/
theorem norm_sub_proj' {x y : E 4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - ⟪y, x⟫ • x‖ = √(1 - ⟪x, y⟫ ^ 2) := by
  have h : ‖y - ⟪y, x⟫ • x‖ ^ 2 = 1 - ⟪x, y⟫ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx, hy, real_inner_smul_right,
      real_inner_comm x y, mul_one, sq_abs]
    ring
  rw [← h, sqrt_sq (norm_nonneg _)]

/-- The wall normals' Gram: `⟨n_ij, n_il⟩ = (g_jl − g_ij g_il)/(√(1 − g_ij²) √(1 − g_il²))`. -/
theorem inner_wallNormal (he : ∀ i, ‖e i‖ = 1) (i j l : Fin 4)
    (hj : 0 < √(1 - ⟪e i, e j⟫ ^ 2)) (hl : 0 < √(1 - ⟪e i, e l⟫ ^ 2)) :
    ⟪wallNormal e i j, wallNormal e i l⟫ = (⟪e j, e l⟫ - ⟪e i, e j⟫ * ⟪e i, e l⟫) /
      (√(1 - ⟪e i, e j⟫ ^ 2) * √(1 - ⟪e i, e l⟫ ^ 2)) := by
  unfold wallNormal
  rw [norm_sub_proj' (he i) (he j), norm_sub_proj' (he i) (he l), real_inner_smul_left,
    real_inner_smul_right]
  have hi : ⟪e i, e i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he i]; norm_num
  have hin : ⟪e j - ⟪e j, e i⟫ • e i, e l - ⟪e l, e i⟫ • e i⟫ =
      ⟪e j, e l⟫ - ⟪e i, e j⟫ * ⟪e i, e l⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hi,
      real_inner_comm (e i) (e j), real_inner_comm (e i) (e l)]
    ring
  rw [hin]
  field_simp

theorem wallNormal_mem (he : ∀ i, ‖e i‖ = 1) (i j : Fin 4) : wallNormal e i j ∈ (ℝ ∙ e i)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hi : ⟪e i, e i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he i]; norm_num
  unfold wallNormal
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hi,
    real_inner_comm (e i) (e j)]
  ring

theorem norm_wallNormal (he : ∀ i, ‖e i‖ = 1) (i j : Fin 4) (hj : 0 < √(1 - ⟪e i, e j⟫ ^ 2)) :
    ‖wallNormal e i j‖ = 1 := by
  unfold wallNormal
  rw [norm_smul, norm_inv, norm_norm, norm_sub_proj' (he i) (he j)]
  exact inv_mul_cancel₀ hj.ne'

/-- `√(1 − g²)` from the enclosure of `g`, and a positive lower end of it puts `g` in `(−1, 1)`. -/
theorem mem_one : Mem p (ofInt p 1) 1 := by simpa using mem_ofInt p 1

theorem mem_sqrt_one_sub {I : DI} {g : ℝ} (hI : Mem p I g) :
    Mem p (sqrtNN p (sub (ofInt p 1) (mul p I I))) (√(1 - g ^ 2)) := by
  have := mem_sqrtNN (mem_sub mem_one (mem_mul hI hI))
  simpa [sq] using this

theorem pos_of_lo {I : DI} {x : ℝ} (hI : Mem p I x) (h : ile 1 I.lo = true) : 0 < x :=
  hI.pos_of_lo_pos (by rw [ile_iff] at h; omega)

theorem mem_Ioo_of_sqrt_pos {g : ℝ} (h : 0 < √(1 - g ^ 2)) : g ∈ Ioo (-1 : ℝ) 1 := by
  have := sqrt_pos.1 h
  constructor <;> nlinarith [sq_nonneg (g + 1), sq_nonneg (g - 1)]

/-- **`cellData` encloses the wall data of cell `i`**: when the guard holds, the pair cosines of the
three walls lie in `(−1, 1)`, `n01, n02, n12` enclose the wall normals' Gram and `b0, b1, b2` the
`b_ij` (`j = i.succAbove k`). -/
theorem mem_cellData (he : ∀ i, ‖e i‖ = 1) {G : Six DI}
    (hG : ∀ q, Mem p (G.get q) ⟪e (pairI q), e (pairJ q)⟫) (i : Fin 4)
    (hok : (cellData p G i).ok = true) :
    (∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) ∧
      Mem p (cellData p G i).n01 ⟪wallNormal e i (i.succAbove 0), wallNormal e i (i.succAbove 1)⟫ ∧
      Mem p (cellData p G i).n02 ⟪wallNormal e i (i.succAbove 0), wallNormal e i (i.succAbove 2)⟫ ∧
      Mem p (cellData p G i).n12 ⟪wallNormal e i (i.succAbove 1), wallNormal e i (i.succAbove 2)⟫ ∧
      Mem p (cellData p G i).b0 (wallB e i (i.succAbove 0)) ∧
      Mem p (cellData p G i).b1 (wallB e i (i.succAbove 1)) ∧
      Mem p (cellData p G i).b2 (wallB e i (i.succAbove 2)) := by
  obtain ⟨m0, m1, m2, m01, m02, m12⟩ := mem_cellGram hG i
  have s0 := mem_sqrt_one_sub m0
  have s1 := mem_sqrt_one_sub m1
  have s2 := mem_sqrt_one_sub m2
  have s01 := mem_mul s0 s1
  have s02 := mem_mul s0 s2
  have s12 := mem_mul s1 s2
  simp only [cellData, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k01⟩, k02⟩, k12⟩ := hok
  have p0 := pos_of_lo s0 k0
  have p1 := pos_of_lo s1 k1
  have p2 := pos_of_lo s2 k2
  have lo : ∀ {I : DI}, ile 1 I.lo = true → 0 < I.lo := fun h => by rw [ile_iff] at h; omega
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases k
    exacts [mem_Ioo_of_sqrt_pos p0, mem_Ioo_of_sqrt_pos p1, mem_Ioo_of_sqrt_pos p2]
  · rw [inner_wallNormal he _ _ _ p0 p1]
    exact mem_divPos (lo k01) (mem_sub m01 (mem_mul m0 m1)) s01
  · rw [inner_wallNormal he _ _ _ p0 p2]
    exact mem_divPos (lo k02) (mem_sub m02 (mem_mul m0 m2)) s02
  · rw [inner_wallNormal he _ _ _ p1 p2]
    exact mem_divPos (lo k12) (mem_sub m12 (mem_mul m1 m2)) s12
  · exact mem_divPos (lo k0) (mem_sub mem_one m0) s0
  · exact mem_divPos (lo k1) (mem_sub mem_one m1) s1
  · exact mem_divPos (lo k2) (mem_sub mem_one m2) s2

end Cell

/-! ## The slice value as a three-cap region of `S²` -/

section Region

variable {e : Fin 4 → E 4}

theorem finrank_perp {x : E 4} (hx : ‖x‖ = 1) : Module.finrank ℝ (ℝ ∙ x)ᗮ = 3 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have : Fact (Module.finrank ℝ (E 4) = 3 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact Submodule.finrank_orthogonal_span_singleton hx0

/-- A linear isometry `(ℝ ∙ x)ᗮ ≃ E 3` for a unit `x ∈ E 4`. -/
def perpIso {x : E 4} (hx : ‖x‖ = 1) : (ℝ ∙ x)ᗮ ≃ₗᵢ[ℝ] E 3 :=
  ((stdOrthonormalBasis ℝ (ℝ ∙ x)ᗮ).reindex (finCongr (finrank_perp hx))).repr

/-- The three wall normals of cell `i`, carried to `E 3` (`k ↦ n_{i, i.succAbove k}`). -/
def cellNormals (he : ∀ i, ‖e i‖ = 1) (i : Fin 4) (k : Fin 3) : E 3 :=
  perpIso (he i) ⟨wallNormal e i (i.succAbove k), wallNormal_mem he i _⟩

theorem inner_cellNormals (he : ∀ i, ‖e i‖ = 1) (i : Fin 4) (k l : Fin 3) :
    ⟪cellNormals he i k, cellNormals he i l⟫ =
      ⟪wallNormal e i (i.succAbove k), wallNormal e i (i.succAbove l)⟫ := by
  unfold cellNormals
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

theorem norm_cellNormals (he : ∀ i, ‖e i‖ = 1) (i : Fin 4) (k : Fin 3)
    (hk : 0 < √(1 - ⟪e i, e (i.succAbove k)⟫ ^ 2)) : ‖cellNormals he i k‖ = 1 := by
  unfold cellNormals
  rw [LinearIsometryEquiv.norm_map]
  exact norm_wallNormal he i _ hk

theorem measurableSet_region3 (n : Fin 3 → E 3) (c : Fin 3 → ℝ) :
    MeasurableSet {w : sphere (0 : E 3) 1 | ∀ k, ⟪(w : E 3), n k⟫ ≤ c k} := by
  have : IsClosed {w : sphere (0 : E 3) 1 | ∀ k, ⟪(w : E 3), n k⟫ ≤ c k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const
  exact this.measurableSet

/-- `t = μ/√(1 + μ²)` lies in `[0, 1)` and `t/√(1 − t²) = μ`, for `μ ≥ 0`. -/
theorem tau_props {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ μ / √(1 + μ ^ 2) ∧ μ / √(1 + μ ^ 2) < 1 ∧
      μ / √(1 + μ ^ 2) / √(1 - (μ / √(1 + μ ^ 2)) ^ 2) = μ := by
  have h1 : 0 < 1 + μ ^ 2 := by positivity
  have hs : 0 < √(1 + μ ^ 2) := sqrt_pos.2 h1
  have hss : √(1 + μ ^ 2) ^ 2 = 1 + μ ^ 2 := sq_sqrt h1.le
  have hlt : μ < √(1 + μ ^ 2) := (lt_sqrt hμ).2 (by linarith)
  refine ⟨div_nonneg hμ hs.le, (div_lt_one hs).2 hlt, ?_⟩
  have h2 : 1 - (μ / √(1 + μ ^ 2)) ^ 2 = (1 / √(1 + μ ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, hss]; field_simp; ring
  rw [h2, sqrt_sq (by positivity)]
  field_simp

/-- **The slice value as a three-cap region of `S²`**: for `μ ≥ 0` and the pair cosines of cell `i`
in `(−1, 1)`, `S_i(μ/√(1 + μ²))` is the normalised measure of `{w ∈ S² : ⟨w, n_k⟩ ≤ μ b_{i, j_k}}`
with the cell's normals `n_k` (`cellNormals`). -/
theorem sliceS_eq_region3 (he : ∀ i, ‖e i‖ = 1) (i : Fin 4)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    sliceS e i (μ / √(1 + μ ^ 2)) = (omega 3).real
      {w : sphere (0 : E 3) 1 | ∀ k, ⟪(w : E 3), cellNormals he i k⟫ ≤
        μ * wallB e i (i.succAbove k)} := by
  obtain ⟨ht0, ht1, hrat⟩ := tau_props hμ
  have hg' : ∀ j, j ≠ i → ⟪e i, e j⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hg k
  rw [sliceS_eq_region e he i hg' ht0 ht1, hrat, omega_eq_omegaOf, measureReal_def,
    measureReal_def, ← omegaOf_preimage_linearIsometryEquiv (perpIso (he i))
      (measurableSet_region3 _ _)]
  congr 2
  ext w
  simp only [mem_ofPred_eq, mem_preimage, cellNormals, LinearIsometryEquiv.inner_map_map]
  constructor
  · intro h k
    exact h _ (Fin.succAbove_ne i k)
  · intro h j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact h k

end Region

/-! ## The grid -/

/-- `τ(μ) = μ/√(1 + μ²)` at the dyadic `μ = m / 2^p`. -/
def tauOf (p : ℕ) (m : Int) : ℝ := ((m : ℝ) / 2 ^ p) / √(1 + ((m : ℝ) / 2 ^ p) ^ 2)

/-- **The grid of a node list**: `τ_a = τ(μ_a)` at the nodes, and `1` from index `mus.length` on
(the upper end of the last cell, where `S ≤ 1`). -/
def tauGrid (p : ℕ) (mus : List Int) (a : ℕ) : ℝ :=
  match mus[a]? with
  | some m => tauOf p m
  | none => 1

theorem tau_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / √(1 + x ^ 2) ≤ y / √(1 + y ^ 2) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hsx : 0 < √(1 + x ^ 2) := sqrt_pos.2 (by positivity)
  have hsy : 0 < √(1 + y ^ 2) := sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ hsx hsy]
  have hx2 : x * √(1 + y ^ 2) = √(x ^ 2 * (1 + y ^ 2)) := by
    rw [sqrt_mul (sq_nonneg x), sqrt_sq hx]
  have hy2 : y * √(1 + x ^ 2) = √(y ^ 2 * (1 + x ^ 2)) := by
    rw [sqrt_mul (sq_nonneg y), sqrt_sq hy]
  rw [hx2, hy2]
  exact sqrt_le_sqrt (by nlinarith [mul_le_mul hxy hxy hx hy])

theorem tauOf_lt_one {p : ℕ} {m : Int} (hm : 0 ≤ m) : tauOf p m < 1 :=
  (tau_props (div_nonneg (by exact_mod_cast hm) (by positivity))).2.1

/-- **The grid is monotone** when its entries are non-negative and non-decreasing. -/
theorem tauGrid_monotone {p : ℕ} {mus : List Int}
    (h0 : ∀ (a : ℕ) (m : Int), mus[a]? = some m → 0 ≤ m)
    (hstep : ∀ (a : ℕ) (m m' : Int), mus[a]? = some m → mus[a + 1]? = some m' → m ≤ m') :
    Monotone (tauGrid p mus) := by
  refine monotone_nat_of_le_succ fun a => ?_
  unfold tauGrid
  rcases ha : mus[a]? with _ | m <;> rcases ha' : mus[a + 1]? with _ | m'
  · exact le_rfl
  · rw [List.getElem?_eq_none_iff] at ha
    have := (List.getElem?_eq_some_iff.1 ha').1
    omega
  · exact (tauOf_lt_one (h0 a m ha)).le
  · have hm := h0 a m ha
    have hmm := hstep a m m' ha ha'
    exact tau_mono (div_nonneg (by exact_mod_cast hm) (by positivity))
      (div_le_div_of_nonneg_right (by exact_mod_cast hmm) (by positivity))

/-! ## The node checks -/

section Nodes

variable {p : ℕ} {ev : DI → DI → DI → DI → DI → DI → DI × Bool} {G : Six DI} {i : Fin 4}
  {mus : List Int} {claims : List (Int × Int)}

theorem nodeRun_iff (a k : ℕ) :
    nodeRun ev p G i mus claims a k = true ↔
      mus.length = claims.length ∧ ∀ j < k, nodeAt ev p G i mus claims (a + j) = true := by
  induction k generalizing a with
  | zero => simp [nodeRun]
  | succ k ih =>
    simp only [nodeRun, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hl, h⟩
      refine ⟨hl, fun j hj => ?_⟩
      rcases j with _ | j
      · simpa using h0
      · have := h j (by omega)
        rwa [show a + 1 + j = a + (j + 1) by omega] at this
    · rintro ⟨hl, h⟩
      refine ⟨by simpa using h 0 (by omega), hl, fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rw [show a + 1 + j = a + (j + 1) by omega]
      exact this

/-- Two runs of consecutive nodes make one (for the generated glue). -/
theorem nodeRun_append {a k k' : ℕ} (h : nodeRun ev p G i mus claims a k = true)
    (h' : nodeRun ev p G i mus claims (a + k) k' = true) :
    nodeRun ev p G i mus claims a (k + k') = true := by
  rw [nodeRun_iff] at h h' ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  by_cases hjk : j < k
  · exact h.2 j hjk
  · have := h'.2 (j - k) (by omega)
    rwa [show a + k + (j - k) = a + j by omega] at this

/-- `nodeRun_append` on the flat corner data, for the generated glue. The indices are separate
variables with their sums as hypotheses (`rfl` on numerals), so that elaborating a chain of appends
unifies numerals only and never unfolds a node check. -/
theorem nodeRunL_append {geo : List Int} {a k b k' c : ℕ}
    (h : nodeRunL ev p geo i mus claims a k = true)
    (h' : nodeRunL ev p geo i mus claims b k' = true) (hb : a + k = b) (hc : k + k' = c) :
    nodeRunL ev p geo i mus claims a c = true := by
  subst hb hc
  unfold nodeRunL at h h' ⊢
  split at h
  · rename_i C parts hC
    rw [hC] at h'
    exact nodeRun_append h h'
  · cases h

theorem nodeAt_sound {a : ℕ} (h : nodeAt ev p G i mus claims a = true) :
    ∃ m c, mus[a]? = some m ∧ claims[a]? = some c ∧ (a = 0 → m = 0) ∧
      (∀ m', mus[a + 1]? = some m' → m ≤ m') ∧ nodeChk ev p G i m c = true := by
  unfold nodeAt at h
  rcases hm : mus[a]? with _ | m <;> rcases hc : claims[a]? with _ | c <;> rw [hm, hc] at h <;>
    try cases h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, hs⟩, hn⟩ := h
  refine ⟨m, c, rfl, rfl, fun ha => ?_, fun m' hm' => ?_, hn⟩
  · subst ha
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, ile_iff] at h0
    omega
  · rw [hm'] at hs
    exact (ile_iff _ _).1 hs

theorem wallB_nonneg {e : Fin 4 → E 4} {i j : Fin 4} (hg : ⟪e i, e j⟫ ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ wallB e i j :=
  div_nonneg (by linarith [hg.2]) (sqrt_nonneg _)

/-- **One node check**: the pair cosines of cell `i` lie in `(−1, 1)`, `μ ≥ 0`, and the claim
encloses `S_i(τ(μ))`. -/
theorem nodeChk_sound (hev : RegionSound p ev) {e : Fin 4 → E 4} (he : ∀ i, ‖e i‖ = 1)
    (hG : ∀ q, Mem p (G.get q) ⟪e (pairI q), e (pairJ q)⟫) {m : Int} {c : Int × Int}
    (h : nodeChk ev p G i m c = true) :
    (∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) ∧ 0 ≤ m ∧
      (c.1 : ℝ) / 2 ^ p ≤ sliceS e i (tauOf p m) ∧ sliceS e i (tauOf p m) ≤ (c.2 : ℝ) / 2 ^ p := by
  unfold nodeChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hm0, hok⟩, hbit⟩, hlo⟩, hhi⟩ := h
  rw [ile_iff] at hm0 hlo hhi
  obtain ⟨hg, mn01, mn02, mn12, mb0, mb1, mb2⟩ := mem_cellData he hG i hok
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  set μ : ℝ := (m : ℝ) / 2 ^ p with hμdef
  have hμ : 0 ≤ μ := div_nonneg (by exact_mod_cast hm0) h2p.le
  have hpos : ∀ k, 0 < √(1 - ⟪e i, e (i.succAbove k)⟫ ^ 2) := fun k =>
    sqrt_pos.2 (by nlinarith [(hg k).1, (hg k).2])
  have hr := hev (cellNormals he i) (fun k => norm_cellNormals he i k (hpos k)) _ _ _ _ _ _
    (fun k => μ * wallB e i (i.succAbove k))
    ⟨by rw [inner_cellNormals]; exact mn01, by rw [inner_cellNormals]; exact mn02,
      by rw [inner_cellNormals]; exact mn12⟩
    ⟨mem_mul (mem_pt p m) mb0, mem_mul (mem_pt p m) mb1, mem_mul (mem_pt p m) mb2⟩
    (fun k => mul_nonneg hμ (wallB_nonneg (hg k))) hbit
  rw [← sliceS_eq_region3 he i hg hμ] at hr
  have hτ : tauOf p m = μ / √(1 + μ ^ 2) := rfl
  rw [hτ]
  refine ⟨hg, hm0, le_trans ?_ hr.1, hr.2.trans ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) h2p.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) h2p.le

end Nodes

/-! ## `PointLower` from the node runs -/

theorem cellSum_ne_nil {p : ℕ} {l wp wm : List (Int × Int)} {x : Int}
    (h : cellSum p l wp wm = some x) : l ≠ [] := by
  rintro rfl
  simp [cellSum] at h

theorem lowerOf_ne_nil {p : ℕ} {claims : Four (List (Int × Int))} {Wp Wm : List (Int × Int)}
    {L : Int} (h : lowerOf p claims Wp Wm = some L) (i : Fin 4) : claims.get i ≠ [] := by
  unfold lowerOf at h
  split at h
  · rename_i a b c d ha hb hc hd
    fin_cases i
    exacts [cellSum_ne_nil ha, cellSum_ne_nil hb, cellSum_ne_nil hc, cellSum_ne_nil hd]
  · cases h

/-- The corner in the standard frame of `E 4` is a unit 4-tuple whose pair cosines lie in `GF`. -/
theorem corner_std {p : ℕ} {C : Corner} (hg : gramInside p C.X C.GF = true) :
    (∀ i, ‖cornerOf p (frame4 (le_refl 4)) C.X i‖ = 1) ∧
      ∀ q, Mem p (C.GF.get q) ⟪cornerOf p (frame4 (le_refl 4)) C.X (pairI q),
        cornerOf p (frame4 (le_refl 4)) C.X (pairJ q)⟫ := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  unfold gramInside at hg
  rcases hG : gramOfVecs p C.X with _ | G
  · rw [hG] at hg; cases hg
  rw [hG, Six.all2_iff] at hg
  obtain ⟨hFu, hFG⟩ := mem_gramOfVecs (u := frame4 (le_refl 4)) (orthonormal_frame4 _) hG
  refine ⟨hFu, fun q => ?_⟩
  have hq := hg q
  simp only [Bool.and_eq_true, ile_iff] at hq
  exact ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hq.1) h2p.le) (hFG q).1,
    (hFG q).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hq.2) h2p.le)⟩

theorem pairJ_ne_pairI : ∀ q : Fin 6, pairJ q ≠ pairI q := by decide

/-- **`PointLower` from the node runs** (the `hpt` of `boxChkL_sound`): if the evaluator is sound,
the corner data pass `gramInside`, every node of each of the four cells passes its node check on the
grid `mus`, and the cell weights are lower ends of `∫ max(w_d, 0)`, `∫ min(w_d, 0)` over the cells
of the grid `tauGrid p mus`, then `lowerOf` is a lower end of `𝔐(F, 2)` for the corner `F` built in
any orthonormal 4-frame of `E d`. -/
theorem pointLower_of_nodeRuns {p d : ℕ} (hd : 5 ≤ d) {ev : DI → DI → DI → DI → DI → DI → DI × Bool}
    (hev : RegionSound p ev) (u : Fin 4 → E d) (hu : Orthonormal ℝ u) {geo mus : List Int}
    {c0 c1 c2 c3 Wp Wm : List (Int × Int)} (hg : gramInsideL p geo = true)
    (h0 : nodeRunL ev p geo 0 mus c0 0 c0.length = true)
    (h1 : nodeRunL ev p geo 1 mus c1 0 c1.length = true)
    (h2 : nodeRunL ev p geo 2 mus c2 0 c2.length = true)
    (h3 : nodeRunL ev p geo 3 mus c3 0 c3.length = true)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wK4 d t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wK4 d t) 0) :
    ∀ C parts, decodeGeo geo = some (C, parts) →
      PointLower p d (cornerOf p u C.X) ⟨c0, c1, c2, c3⟩ Wp Wm := by
  intro C parts hdg L hL
  set claims : Four (List (Int × Int)) := ⟨c0, c1, c2, c3⟩ with hclaims
  have hgi : gramInside p C.X C.GF = true := by
    unfold gramInsideL at hg; rw [hdg] at hg; exact hg
  set e := cornerOf p (frame4 (le_refl 4)) C.X with he_def
  obtain ⟨he, hG⟩ := corner_std hgi
  -- the four runs, read as facts about every node
  have hrun : ∀ i : Fin 4, mus.length = (claims.get i).length ∧
      ∀ a < (claims.get i).length, nodeAt ev p C.GF i mus (claims.get i) a = true := by
    intro i
    have hr : nodeRun ev p C.GF i mus (claims.get i) 0 (claims.get i).length = true := by
      fin_cases i
      · unfold nodeRunL at h0; rw [hdg] at h0; exact h0
      · unfold nodeRunL at h1; rw [hdg] at h1; exact h1
      · unfold nodeRunL at h2; rw [hdg] at h2; exact h2
      · unfold nodeRunL at h3; rw [hdg] at h3; exact h3
    obtain ⟨hl, h⟩ := (nodeRun_iff 0 _).1 hr
    exact ⟨hl, fun a ha => by simpa using h a ha⟩
  have hnode : ∀ (i : Fin 4) (a : ℕ), a < mus.length → ∃ m c, mus[a]? = some m ∧
      (claims.get i)[a]? = some c ∧ (a = 0 → m = 0) ∧ (∀ m', mus[a + 1]? = some m' → m ≤ m') ∧
      nodeChk ev p C.GF i m c = true := fun i a ha =>
    nodeAt_sound ((hrun i).2 a (by rw [← (hrun i).1]; exact ha))
  have hlen : 0 < mus.length := by
    rw [(hrun 0).1]; exact List.length_pos_iff.2 (lowerOf_ne_nil hL 0)
  -- the pair cosines: every cell's node 0
  have hIoo : ∀ i : Fin 4, ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro i
    obtain ⟨m, c, -, -, -, -, hn⟩ := hnode i 0 hlen
    exact (nodeChk_sound hev he hG hn).1
  have hinj : Function.Injective e := by
    refine injective_of_inner_lt he fun q => ?_
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (pairJ_ne_pairI q)
    rw [← hk]
    exact (hIoo (pairI q) k).2
  -- the grid
  have hm0 : ∀ (a : ℕ) (m : Int), mus[a]? = some m → 0 ≤ m := by
    intro a m hm
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨m', c, hm', -, -, -, hn⟩ := hnode 0 a ha
    rw [hm] at hm'
    cases hm'
    exact (nodeChk_sound hev he hG hn).2.1
  have hstep : ∀ (a : ℕ) (m m' : Int), mus[a]? = some m → mus[a + 1]? = some m' → m ≤ m' := by
    intro a m m' hm hm'
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨m'', c, hm'', -, -, hs, -⟩ := hnode 0 a ha
    rw [hm] at hm''
    cases hm''
    exact hs m' hm'
  have hτ0 : tauGrid p mus 0 = 0 := by
    obtain ⟨m, c, hm, -, hz, -, -⟩ := hnode 0 0 hlen
    rw [tauGrid, hm, hz rfl]
    simp [tauOf]
  have hτn : tauGrid p mus mus.length = 1 := by
    rw [tauGrid, List.getElem?_eq_none_iff.2 le_rfl]
  -- the node claims
  have hclaim : ∀ (i : Fin 4) (a : ℕ) (c : Int × Int), (claims.get i)[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ sliceS e i (tauGrid p mus a) ∧
        sliceS e i (tauGrid p mus a) ≤ (c.2 : ℝ) / 2 ^ p := by
    intro i a c hc
    have ha : a < mus.length := by
      rw [(hrun i).1]; exact (List.getElem?_eq_some_iff.1 hc).1
    obtain ⟨m, c', hm, hc', -, -, hn⟩ := hnode i a ha
    rw [hc] at hc'
    cases hc'
    have := nodeChk_sound hev he hG hn
    rw [tauGrid, hm]
    exact this.2.2
  rw [cornerOf_eq_comp hu p C.X]
  exact pointLower_of_slices hd (frameMap u hu) e he hinj (tauGrid p mus)
    (tauGrid_monotone hm0 hstep) mus.length hτ0 hτn (fun i => ((hrun i).1).symm) hclaim hWp hWm L hL

/-- **A discharged box, with its node values certified**: `boxChkL_sound` with the `PointLower`
hypothesis discharged by the node runs, the evaluator's soundness and the cell weights. -/
theorem boxChkL_sound_of_nodeRuns {p d : ℕ} (hd : 5 ≤ d) (hA : BoxTuple d)
    {ev : DI → DI → DI → DI → DI → DI → DI × Bool} (hev : RegionSound p ev) {η floor : Int}
    {box geo mus : List Int} {c0 c1 c2 c3 Wp Wm : List (Int × Int)}
    (hg : gramInsideL p geo = true) (hb : boxChkL p d η box geo c0 c1 c2 c3 Wp Wm floor = true)
    (h0 : nodeRunL ev p geo 0 mus c0 0 c0.length = true)
    (h1 : nodeRunL ev p geo 1 mus c1 0 c1.length = true)
    (h2 : nodeRunL ev p geo 2 mus c2 0 c2.length = true)
    (h3 : nodeRunL ev p geo 3 mus c3 0 c3.length = true)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wK4 d t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wK4 d t) 0) :
    ∀ B, Box.ofList box = some B → ∀ e : Fin 4 → E d, (∀ i, ‖e i‖ = 1) →
      InBox p B (angles e) → (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image e) 2 :=
  boxChkL_sound hA (frame4 (by omega)) (orthonormal_frame4 _) hg hb
    (pointLower_of_nodeRuns hd hev _ (orthonormal_frame4 _) hg h0 h1 h2 h3 hWp hWm)

end Sausage.Small.K4
