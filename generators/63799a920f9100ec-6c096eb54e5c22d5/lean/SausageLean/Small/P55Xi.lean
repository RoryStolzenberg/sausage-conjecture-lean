import SausageLean.Small.P55XiDefs
import SausageLean.Small.P55Bracket
import SausageLean.Small.P55Slice

/-!
# The `Ξ` point value of a 3-code: soundness of the arc evaluator, the node checks and the bracket

What `Small/P55XiDefs.lean` certifies.

* `vecOf3`, `cornerOf3`, `frame3`, `frameMap3`, `cornerOf3_eq_comp`: the 3-code corner built in an
  orthonormal 3-frame `u` of `E d` is the image of the corner built in the standard frame of `E 3`
  under the linear isometry `y ↦ Σ_a y_a u_a` (the `k = 4` `cornerOf_eq_comp` with three points);
  `mem_gramOfVecs3`: `gramOfVecs3` encloses the corner's Gram cosines.
* `ArcLayersSound`, `arcLayers_sound`: the arc evaluator encloses `A₁ = (2a₀ + 2a₁ − ov)/2π` and
  `A₂ = ov/2π`, `a_k = arccos c_k`, `ov = ovR(a₀, a₁, arccos g)` (the right sides of
  `layerA_three_one`, `layerA_three_two`).
* `nodeChkXi_sound`: a passing node check encloses `A₁^{(i)}`, `A₂^{(i)}` at `t = τ(μ)`.
* `PointLowerXi`, `pointLowerXi_of_nodeRuns`: the node runs of the three cells and the lower ends
  of the cell weights of `wXi 5 1`, `wXi 5 2` give a lower end of `Ξ(F)` (`Xi2_eq_layers`).
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## The corner of a 3-code in a frame -/

section Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `Σ_a (x_a / 2^p) u_a`. -/
def vecOf3 (p : ℕ) (u : Fin 3 → V) (x : Tri Int) : V :=
  ∑ a : Fin 3, (((x.get a : Int) : ℝ) / 2 ^ p) • u a

/-- **The corner** `f_i = x_i / ‖x_i‖` of the shipped vectors, in the frame `u`. -/
def cornerOf3 (p : ℕ) (u : Fin 3 → V) (X : Tri (Tri Int)) : Fin 3 → V :=
  fun i => ‖vecOf3 p u (X.get i)‖⁻¹ • vecOf3 p u (X.get i)

/-- The linear map `y ↦ Σ_a y_a u_a`. -/
def frameLin3 (u : Fin 3 → V) : E 3 →ₗ[ℝ] V where
  toFun y := ∑ a, y a • u a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem inner_frameLin3 {u : Fin 3 → V} (hu : Orthonormal ℝ u) (x y : E 3) :
    ⟪frameLin3 u x, frameLin3 u y⟫ = ⟪x, y⟫ := by
  change ⟪∑ a, x a • u a, ∑ a, y a • u a⟫ = ⟪x, y⟫
  rw [hu.inner_sum, PiLp.inner_apply]
  simp [mul_comm]

/-- The linear isometry `y ↦ Σ_a y_a u_a` of an orthonormal 3-frame `u`. -/
def frameMap3 (u : Fin 3 → V) (hu : Orthonormal ℝ u) : E 3 →ₗᵢ[ℝ] V :=
  (frameLin3 u).isometryOfInner (inner_frameLin3 hu)

/-- The first three standard basis vectors of `E d`. -/
def frame3 {d : ℕ} (hd : 3 ≤ d) : Fin 3 → E d :=
  fun a => EuclideanSpace.single (Fin.castLE hd a) 1

theorem orthonormal_frame3 {d : ℕ} (hd : 3 ≤ d) : Orthonormal ℝ (frame3 hd) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).comp _ (Fin.castLE_injective hd)

theorem frameMap3_vecOf3 {u : Fin 3 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x : Tri Int) :
    frameMap3 u hu (vecOf3 p (frame3 (le_refl 3)) x) = vecOf3 p u x := by
  change frameLin3 u (vecOf3 p (frame3 (le_refl 3)) x) = vecOf3 p u x
  unfold vecOf3
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  congr 1
  change ∑ b, (frame3 (le_refl 3) a) b • u b = u a
  simp [frame3, Fin.castLE_refl, PiLp.single_apply]

/-- **The corner in the frame `u`** is the image of the corner in the standard frame of `E 3`. -/
theorem cornerOf3_eq_comp {u : Fin 3 → V} (hu : Orthonormal ℝ u) (p : ℕ) (X : Tri (Tri Int)) :
    cornerOf3 p u X = frameMap3 u hu ∘ cornerOf3 p (frame3 (le_refl 3)) X := by
  funext i
  have hn : ‖vecOf3 p u (X.get i)‖ = ‖vecOf3 p (frame3 (le_refl 3)) (X.get i)‖ := by
    rw [← frameMap3_vecOf3 hu, LinearIsometry.norm_map]
  simp only [Function.comp_apply, cornerOf3, map_smul, frameMap3_vecOf3, hn]

theorem inner_vecOf3 {u : Fin 3 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x y : Tri Int) :
    ⟪vecOf3 p u x, vecOf3 p u y⟫ = ∑ a : Fin 3, (((x.get a : Int) : ℝ) / 2 ^ p) *
      (((y.get a : Int) : ℝ) / 2 ^ p) := by
  unfold vecOf3
  rw [hu.inner_sum]
  simp

theorem mem_dot3 (p : ℕ) (x y : Tri Int) :
    Mem p (dot3 p x y) (∑ a : Fin 3, (((x.get a : Int) : ℝ) / 2 ^ p) *
      (((y.get a : Int) : ℝ) / 2 ^ p)) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hT := twoPow_pos p
  set S : Int := x.v0 * y.v0 + x.v1 * y.v1 + x.v2 * y.v2
  have hsum : ∑ a : Fin 3, (((x.get a : Int) : ℝ) / 2 ^ p) * (((y.get a : Int) : ℝ) / 2 ^ p) =
      ((S : Int) : ℝ) / 2 ^ p / 2 ^ p := by
    simp only [Fin.sum_univ_three, S]
    change ((x.v0 : ℝ) / 2 ^ p) * ((y.v0 : ℝ) / 2 ^ p) +
      ((x.v1 : ℝ) / 2 ^ p) * ((y.v1 : ℝ) / 2 ^ p) +
      ((x.v2 : ℝ) / 2 ^ p) * ((y.v2 : ℝ) / 2 ^ p) = _
    push_cast; field_simp
  rw [hsum]
  have h1 := fdiv_le (n := S) hT
  have h2 := le_cdiv (n := S) hT
  rw [twoPow_cast] at h1 h2
  exact ⟨div_le_div_of_nonneg_right h1 h2p.le, div_le_div_of_nonneg_right h2 h2p.le⟩

theorem mem_norm_vecOf3 {u : Fin 3 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x : Tri Int) :
    Mem p (sqrtNN p (dot3 p x x)) ‖vecOf3 p u x‖ := by
  rw [norm_eq_sqrt_real_inner, inner_vecOf3 hu]
  exact mem_sqrtNN (mem_dot3 p x x)

theorem mem_cosOf3 {u : Fin 3 → V} (hu : Orthonormal ℝ u) {p : ℕ} {x y : Tri Int} {c : DI}
    (h : cosOf3 p x y (sqrtNN p (dot3 p x x)) (sqrtNN p (dot3 p y y)) = some c) :
    0 < ‖vecOf3 p u x‖ * ‖vecOf3 p u y‖ ∧
      Mem p c (⟪vecOf3 p u x, vecOf3 p u y⟫ / (‖vecOf3 p u x‖ * ‖vecOf3 p u y‖)) := by
  unfold cosOf3 at h
  dsimp only at h
  split_ifs at h with hd
  cases h
  have hm := mem_mul (mem_norm_vecOf3 hu p x) (mem_norm_vecOf3 hu p y)
  have hd' := (ile_iff _ _).1 hd
  have hpos : 0 < ‖vecOf3 p u x‖ * ‖vecOf3 p u y‖ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast (show (0 : Int) < _ by omega)) (by positivity))
      hm.1
  refine ⟨hpos, mem_divPos (by omega) ?_ hm⟩
  rw [inner_vecOf3 hu]
  exact mem_dot3 p x y

theorem inner_cornerOf3 {p : ℕ} (u : Fin 3 → V) (X : Tri (Tri Int)) (i j : Fin 3) :
    ⟪cornerOf3 p u X i, cornerOf3 p u X j⟫ = ⟪vecOf3 p u (X.get i), vecOf3 p u (X.get j)⟫ /
      (‖vecOf3 p u (X.get i)‖ * ‖vecOf3 p u (X.get j)‖) := by
  unfold cornerOf3
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- `gramOfVecs3` encloses the corner's Gram cosines (pairs `tri1 q < tri2 q`), and the corner is
unit. -/
theorem mem_gramOfVecs3 {u : Fin 3 → V} (hu : Orthonormal ℝ u) {p : ℕ} {X : Tri (Tri Int)}
    {G : Tri DI} (h : gramOfVecs3 p X = some G) :
    (∀ i, ‖cornerOf3 p u X i‖ = 1) ∧
      ∀ q, Mem p (G.get q) ⟪cornerOf3 p u X (tri1 q), cornerOf3 p u X (tri2 q)⟫ := by
  unfold gramOfVecs3 at h
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i c01 c02 c12 h01 h02 h12
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨p01, m01⟩ := mem_cosOf3 (u := u) hu h01
  obtain ⟨p02, m02⟩ := mem_cosOf3 (u := u) hu h02
  obtain ⟨-, m12⟩ := mem_cosOf3 (u := u) hu h12
  have hne : ∀ i, vecOf3 p u (X.get i) ≠ 0 := by
    intro i hz
    fin_cases i
    · change vecOf3 p u X.v0 = 0 at hz
      rw [hz, norm_zero, zero_mul] at p01; exact lt_irrefl _ p01
    · change vecOf3 p u X.v1 = 0 at hz
      rw [hz, norm_zero, mul_zero] at p01; exact lt_irrefl _ p01
    · change vecOf3 p u X.v2 = 0 at hz
      rw [hz, norm_zero, mul_zero] at p02; exact lt_irrefl _ p02
  refine ⟨fun i => norm_smul_inv_norm (hne i), fun q => ?_⟩
  rw [inner_cornerOf3]
  fin_cases q
  exacts [m01, m02, m12]

end Frame

/-! ## The arc evaluator -/

/-- **The interface of an arc layer evaluator**: for enclosures of `g` and of radii `c_k ≥ 0`, a
`true` bit means the two enclosures contain `A₁ = (2 arccos c₀ + 2 arccos c₁ − ov)/2π` and
`A₂ = ov/2π`, `ov = ovR(arccos c₀, arccos c₁, arccos g)`. -/
def ArcLayersSound (p : ℕ) (ev : DI → DI → DI → (DI × DI) × Bool) : Prop :=
  ∀ (G C0 C1 : DI) (g c0 c1 : ℝ), Mem p G g → Mem p C0 c0 → Mem p C1 c1 → 0 ≤ c0 → 0 ≤ c1 →
    (ev G C0 C1).2 = true →
    Mem p (ev G C0 C1).1.1 ((2 * arccos c0 + 2 * arccos c1 -
        K4Lat.ovR (arccos c0) (arccos c1) (arccos g)) / (2 * π)) ∧
      Mem p (ev G C0 C1).1.2 (K4Lat.ovR (arccos c0) (arccos c1) (arccos g) / (2 * π))

/-- `zI` encloses `0`. -/
private theorem mem_zI' (p : ℕ) : Mem p Sausage.Cert.Union3.zI 0 := by
  simp [Mem, Sausage.Cert.Union3.zI]

/-- Integer order read at scale `p`. -/
private theorem cast_div_le {p : ℕ} {a b : Int} (h : a ≤ b) :
    (a : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (twoPow_cast_pos p).le

/-- The dyadic `2^p` is `1`. -/
private theorem one_div' {p : ℕ} {T : Int} (hT : T = twoPow p) : ((T : Int) : ℝ) / 2 ^ p = 1 := by
  subst hT; rw [twoPow_cast, div_self (twoPow_cast_pos p).ne']

/-- The divisor guard `ile 1 I.lo` gives `0 < I.lo`. -/
private theorem lo_pos_of_ile {I : DI} (h : ile 1 I.lo = true) : 0 < I.lo := by
  have := (ile_iff _ _).1 h; omega

/-- `minI` is a monotone enclosure of `min`. -/
theorem mem_minI3 {p : ℕ} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (Sausage.Small.P55.minI I J) (min x y) := by
  unfold Mem Sausage.Small.P55.minI at *
  dsimp only
  rw [imin_eq, imin_eq, min_cast_div, min_cast_div]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

/-- `maxI` is a monotone enclosure of `max`. -/
theorem mem_maxI3 {p : ℕ} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y) :
    Mem p (Sausage.Small.P55.maxI I J) (max x y) := by
  unfold Mem Sausage.Small.P55.maxI at *
  dsimp only
  rw [imax_eq, imax_eq, max_cast_div, max_cast_div]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

/-- **One arc half-width**: a passing `arcHalf` encloses `arccos c` (`0` when `c ≥ 1`). -/
theorem mem_arcHalf {p sl : ℕ} {C : DI} {c : ℝ} (hC : Mem p C c) (h : (arcHalf p sl C).2 = true) :
    Mem p (arcHalf p sl C).1 (arccos c) := by
  unfold arcHalf at h ⊢
  split_ifs at h ⊢ with hge
  · have h1 : 1 ≤ c :=
      (one_div' rfl).symm.le.trans ((cast_div_le ((ile_iff _ _).1 hge)).trans hC.1)
    rw [Real.arccos_of_one_le h1]
    exact mem_zI' p
  · simp only [Bool.and_eq_true] at h
    exact Fast.mem_acosFastPt hC h.1

/-- **The arc evaluator is sound.** -/
theorem arcLayers_sound (p sl : ℕ) : ArcLayersSound p (arcLayers p sl) := by
  intro G C0 C1 g c0 c1 hG hC0 hC1 _ _ h
  unfold arcLayers at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, hd⟩, -⟩, -⟩, hpi⟩ := h
  have hA0 := mem_arcHalf (sl := sl) hC0 h0
  have hA1 := mem_arcHalf (sl := sl) hC1 h1
  have hD := Fast.mem_acosFastPt (sl := sl) hG hd
  have h2π : Mem p (add (piI p) (piI p)) (2 * π) := by
    rw [two_mul]; exact mem_add (mem_piI p) (mem_piI p)
  have hpos : 0 < (add (piI p) (piI p)).lo := lo_pos_of_ile hpi
  have ho1 := mem_maxI3 (mem_zI' p) (mem_sub (mem_minI3 hA0 (mem_add hD hA1))
    (mem_maxI3 (mem_neg hA0) (mem_sub hD hA1)))
  have ho2 := mem_maxI3 (mem_zI' p) (mem_sub (mem_add (mem_add hA0 hA1) hD) h2π)
  have hov := mem_add ho1 ho2
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  exact ⟨mem_divPos hpos (mem_sub (mem_add (mem_mul h2 hA0) (mem_mul h2 hA1)) hov) h2π,
    mem_divPos hpos hov h2π⟩

/-! ## The node checks -/

section Cell

variable {p : ℕ} {e : Fin 3 → E 3}

/-- The three pair enclosures, read as the enclosures of cell `i`. -/
theorem mem_cellGram3 {G : Tri DI} (hG : ∀ q, Mem p (G.get q) ⟪e (tri1 q), e (tri2 q)⟫)
    (i : Fin 3) :
    Mem p (cellGram3 G i).1 ⟪e i, e (i.succAbove 0)⟫ ∧
      Mem p (cellGram3 G i).2.1 ⟪e i, e (i.succAbove 1)⟫ ∧
      Mem p (cellGram3 G i).2.2 ⟪e (i.succAbove 0), e (i.succAbove 1)⟫ := by
  have c : ∀ {I : DI} {x y : E 3}, Mem p I ⟪x, y⟫ → Mem p I ⟪y, x⟫ := fun h => by
    rwa [real_inner_comm]
  fin_cases i
  · exact ⟨hG 0, hG 1, hG 2⟩
  · exact ⟨c (hG 0), hG 2, hG 1⟩
  · exact ⟨c (hG 1), c (hG 2), hG 0⟩

/-- **`cellData3` encloses the arc data of cell `i`**: when the guard holds, the two pair cosines
of cell `i` lie in `(−1, 1)`, `u01` encloses the cosine of the angle between the arc normals and
`b0`, `b1` the `b_k` of the two walls. -/
theorem mem_cellData3 (he : ∀ i, ‖e i‖ = 1) {G : Tri DI}
    (hG : ∀ q, Mem p (G.get q) ⟪e (tri1 q), e (tri2 q)⟫) (i : Fin 3)
    (hok : (cellData3 p G i).ok = true) :
    (∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) ∧
      Mem p (cellData3 p G i).u01 ⟪arcNormal he i 0, arcNormal he i 1⟫ ∧
      Mem p (cellData3 p G i).b0 (wallBj e i (i.succAbove 0)) ∧
      Mem p (cellData3 p G i).b1 (wallBj e i (i.succAbove 1)) := by
  obtain ⟨m0, m1, m01⟩ := mem_cellGram3 hG i
  have s0 := mem_sqrt_one_sub m0
  have s1 := mem_sqrt_one_sub m1
  have s01 := mem_mul s0 s1
  simp only [cellData3, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨k0, k1⟩, k01⟩ := hok
  have p0 := pos_of_lo s0 k0
  have p1 := pos_of_lo s1 k1
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · fin_cases k
    exacts [mem_Ioo_of_sqrt_pos p0, mem_Ioo_of_sqrt_pos p1]
  · have hin : ⟪arcNormal he i 0, arcNormal he i 1⟫ =
        ⟪wallN e i (i.succAbove 0), wallN e i (i.succAbove 1)⟫ := rfl
    rw [hin, inner_wallN he _ _ _ p0 p1]
    exact mem_divPos (lo_pos_of_ile k01) (mem_sub m01 (mem_mul m0 m1)) s01
  · exact mem_divPos (lo_pos_of_ile k0) (mem_sub mem_one m0) s0
  · exact mem_divPos (lo_pos_of_ile k1) (mem_sub mem_one m1) s1

end Cell

section Nodes

variable {ev : DI → DI → DI → (DI × DI) × Bool} {p : ℕ} {G : Tri DI} {i : Fin 3}
  {mus : List Int} {c1 c2 : List (Int × Int)}

/-- **One node check**: the pair cosines of cell `i` lie in `(−1, 1)`, `μ ≥ 0`, and the claims
enclose `A₁^{(i)}(τ(μ))` and `A₂^{(i)}(τ(μ))`. -/
theorem nodeChkXi_sound (hev : ArcLayersSound p ev) {e : Fin 3 → E 3} (he : ∀ i, ‖e i‖ = 1)
    (hG : ∀ q, Mem p (G.get q) ⟪e (tri1 q), e (tri2 q)⟫) {m : Int} {x1 x2 : Int × Int}
    (h : nodeChkXi ev p G i m x1 x2 = true) :
    (∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) ∧ 0 ≤ m ∧
      ((x1.1 : ℝ) / 2 ^ p ≤ layerA e i 1 (tauOf p m) ∧
        layerA e i 1 (tauOf p m) ≤ (x1.2 : ℝ) / 2 ^ p) ∧
      ((x2.1 : ℝ) / 2 ^ p ≤ layerA e i 2 (tauOf p m) ∧
        layerA e i 2 (tauOf p m) ≤ (x2.2 : ℝ) / 2 ^ p) := by
  unfold nodeChkXi at h
  simp only [inClaim, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hm0, hok⟩, hbit⟩, h11, h12⟩, h21, h22⟩ := h
  rw [ile_iff] at hm0 h11 h12 h21 h22
  obtain ⟨hg, mu01, mb0, mb1⟩ := mem_cellData3 he hG i hok
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  set μ : ℝ := (m : ℝ) / 2 ^ p with hμdef
  have hμ : 0 ≤ μ := div_nonneg (by exact_mod_cast hm0) h2p.le
  obtain ⟨hr1, hr2⟩ := hev _ _ _ _ (μ * wallBj e i (i.succAbove 0))
    (μ * wallBj e i (i.succAbove 1)) mu01 (mem_mul (mem_pt p m) mb0) (mem_mul (mem_pt p m) mb1)
    (mul_nonneg hμ (wallBj_nonneg (hg 0))) (mul_nonneg hμ (wallBj_nonneg (hg 1))) hbit
  rw [← layerA_three_one he i hg hμ] at hr1
  rw [← layerA_three_two he i hg hμ] at hr2
  have hτ : tauOf p m = μ / √(1 + μ ^ 2) := rfl
  rw [hτ]
  exact ⟨hg, hm0, ⟨(cast_div_le h11).trans hr1.1, hr1.2.trans (cast_div_le h12)⟩,
    ⟨(cast_div_le h21).trans hr2.1, hr2.2.trans (cast_div_le h22)⟩⟩

/-- What a node at index `a` certifies. -/
theorem nodeAtXi_sound {a : ℕ} (h : nodeAtXi ev p G i mus c1 c2 a = true) :
    ∃ m x1 x2, mus[a]? = some m ∧ c1[a]? = some x1 ∧ c2[a]? = some x2 ∧
      (a = 0 → m = 0) ∧ (∀ m', mus[a + 1]? = some m' → m ≤ m') ∧
      nodeChkXi ev p G i m x1 x2 = true := by
  unfold nodeAtXi at h
  rcases hm : mus[a]? with _ | m <;> rcases hx : c1[a]? with _ | x1 <;>
    rcases hy : c2[a]? with _ | x2 <;>
    rw [hm, hx, hy] at h <;> try cases h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, hs⟩, hn⟩ := h
  refine ⟨m, x1, x2, rfl, rfl, rfl, fun ha => ?_, fun m' hm' => ?_, hn⟩
  · subst ha
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, ile_iff] at h0
    omega
  · rw [hm'] at hs
    exact (ile_iff _ _).1 hs

/-- A run of `k` nodes from `a` is the conjunction of its nodes and the length conditions. -/
theorem nodeRunXi_iff (a k : ℕ) :
    nodeRunXi ev p G i mus c1 c2 a k = true ↔
      (mus.length = c1.length ∧ mus.length = c2.length) ∧
        ∀ b < k, nodeAtXi ev p G i mus c1 c2 (a + b) = true := by
  induction k generalizing a with
  | zero => simp [nodeRunXi]
  | succ k ih =>
    simp only [nodeRunXi, Bool.and_eq_true, ih]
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

end Nodes

/-! ## `PointLowerXi` -/

theorem tri2_ne_tri1 : ∀ q : Fin 3, tri2 q ≠ tri1 q := by decide

theorem tri_pair_exists : ∀ i j : Fin 3, i < j → ∃ q, tri1 q = i ∧ tri2 q = j := by decide

/-- A unit 3-tuple whose pair cosines are `< 1` is injective. -/
theorem injective_of_inner_lt3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x : Fin 3 → V} (hx : ∀ i, ‖x i‖ = 1) (h : ∀ q, ⟪x (tri1 q), x (tri2 q)⟫ < 1) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have hsame : ∀ a b : Fin 3, a < b → x a = x b → False := by
    intro a b hab hxe
    obtain ⟨q, rfl, rfl⟩ := tri_pair_exists a b hab
    have := h q
    rw [hxe, real_inner_self_eq_norm_sq, hx] at this
    norm_num at this
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact hsame i j hl hij
  · exact hsame j i hl hij.symm

/-- The corner in the standard frame of `E 3` is a unit 3-tuple whose pair cosines lie in `GF`. -/
theorem corner_std3 {p : ℕ} {C : Corner3} (hg : gramInside3 p C.X C.GF = true) :
    (∀ i, ‖cornerOf3 p (frame3 (le_refl 3)) C.X i‖ = 1) ∧
      ∀ q, Mem p (C.GF.get q) ⟪cornerOf3 p (frame3 (le_refl 3)) C.X (tri1 q),
        cornerOf3 p (frame3 (le_refl 3)) C.X (tri2 q)⟫ := by
  unfold gramInside3 at hg
  rcases hG : gramOfVecs3 p C.X with _ | G
  · rw [hG] at hg; cases hg
  rw [hG] at hg
  obtain ⟨hFu, hFG⟩ := mem_gramOfVecs3 (u := frame3 (le_refl 3)) (orthonormal_frame3 _) hG
  simp only [Bool.and_eq_true, ile_iff] at hg
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2⟩ := hg
  have widen : ∀ {I J : DI} {x : ℝ}, J.lo ≤ I.lo → I.hi ≤ J.hi → Mem p I x → Mem p J x :=
    fun hlo hhi hI => ⟨(cast_div_le hlo).trans hI.1, hI.2.trans (cast_div_le hhi)⟩
  refine ⟨hFu, fun q => ?_⟩
  fin_cases q
  · exact widen a1 a2 (hFG 0)
  · exact widen b1 b2 (hFG 1)
  · exact widen c1 c2 (hFG 2)

theorem cellSumA_ne_nil {p : ℕ} {l wp wm : List (Int × Int)} {x : Int}
    (h : cellSumA p l wp wm = some x) : l ≠ [] := by
  rintro rfl
  simp [cellSumA] at h

/-- `dens₃ · g` is interval-integrable for a measurable bounded `g` (`dens₃ = 1/2`). -/
private theorem dens3_mul_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, |g s| ≤ C) {a b : ℝ} :
    IntervalIntegrable (fun t => sliceDens 3 t * g t) volume a b := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine (intervalIntegrable_const (c := C)).mono_fun
    ((measurable_sliceDens 3).mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg hC0, sliceDens_three, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [hC t, abs_nonneg (g t)]

/-- The layer weights `wXi 5 1`, `wXi 5 2` are interval-integrable on every interval. -/
theorem intervalIntegrable_wXi {m : ℕ} (hm : m = 1 ∨ m = 2) (a b : ℝ) :
    IntervalIntegrable (wXi 5 m) volume a b := by
  obtain ⟨hMm, hMb, -⟩ := liftProf_slice_hyps 3 5 (measurable_profM 5)
    (fun _ h0 hπ => abs_profM_le h0 hπ) (fun _ hx => profM_of_le 5 hx)
  obtain ⟨hPm, hPb, -⟩ := liftProf_slice_hyps 3 5 (measurable_profP 5)
    (fun _ h0 hπ => abs_profP_le h0 hπ) (fun _ hx => profP_of_le 5 hx)
  obtain ⟨hWm, hWb, -⟩ := liftProf_slice_hyps 3 5 (measurable_profXiWin 5)
    (fun _ h0 hπ => abs_profXiWin_le h0 hπ) (fun _ hx => profXiWin_of_le 5 hx)
  set LM := liftProf 3 5 (profM 5)
  set LP := liftProf 3 5 (profP 5)
  set LW := liftProf 3 5 (profXiWin 5)
  rcases hm with rfl | rfl
  · exact dens3_mul_intervalIntegrable (g := fun t => 2 / 3 * LM t) (hMm.const_mul _)
      (fun s => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        exact mul_le_mul_of_nonneg_left (hMb s) (by norm_num))
  · exact dens3_mul_intervalIntegrable (g := fun t => -LM t / 3 - LP t + LW t)
      (((hMm.neg.div_const _).sub hPm).add hWm)
      (C := 2 + K 5 * √2 ^ 5 + (2 + K 5 * √2 ^ 5) + _) (fun s => by
        rw [neg_div]
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ (hPb s)))
          (hWb s))
        rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact (div_le_self (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 3)).trans (hMb s))

/-- **`lowerOfXi` is a lower end of `Ξ(F)`.** -/
def PointLowerXi (p : ℕ) (F : Fin 3 → E 5) (c1 c2 : Tri (List (Int × Int)))
    (W1p W1m W2p W2m : List (Int × Int)) : Prop :=
  ∀ L, lowerOfXi p c1 c2 W1p W1m W2p W2m = some L →
    (L : ℝ) / 2 ^ p ≤ Xi2 5 (Finset.univ.image F)

/-- **`PointLowerXi` from the node runs**: the arc evaluator is sound, the corner data pass
`gramInside3`, every node of each of the three cells passes its node check on the grid `mus`, and
the weight lists are lower ends of `∫ max(w, 0)`, `∫ min(w, 0)` over the cells of `tauGrid p mus`
for `w = wXi 5 1` (`W1p`, `W1m`) and `wXi 5 2` (`W2p`, `W2m`); then `lowerOfXi` is a lower end of
`Ξ(F)` for the corner `F` built in any orthonormal 3-frame of `E 5`. -/
theorem pointLowerXi_of_nodeRuns {p : ℕ} {ev : DI → DI → DI → (DI × DI) × Bool}
    (hev : ArcLayersSound p ev) (u : Fin 3 → E 5) (hu : Orthonormal ℝ u) {geo mus : List Int}
    {c1 c2 : Tri (List (Int × Int))} {W1p W1m W2p W2m : List (Int × Int)}
    (hg : gramInside3L p geo = true)
    (h0 : nodeRunXiL ev p geo 0 mus c1.v0 c2.v0 0 c1.v0.length = true)
    (h1 : nodeRunXiL ev p geo 1 mus c1.v1 c2.v1 0 c1.v1.length = true)
    (h2 : nodeRunXiL ev p geo 2 mus c1.v2 c2.v2 0 c1.v2.length = true)
    (hW1p : ∀ (a : ℕ) (c : Int × Int), W1p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wXi 5 1 t) 0)
    (hW1m : ∀ (a : ℕ) (c : Int × Int), W1m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wXi 5 1 t) 0)
    (hW2p : ∀ (a : ℕ) (c : Int × Int), W2p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wXi 5 2 t) 0)
    (hW2m : ∀ (a : ℕ) (c : Int × Int), W2m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wXi 5 2 t) 0) :
    ∀ C, decodeGeo3 geo = some C → PointLowerXi p (cornerOf3 p u C.X) c1 c2 W1p W1m W2p W2m := by
  intro C hdg L hL
  unfold lowerOfXi at hL
  rcases ha : sumA3 p c1 W1p W1m with _ | a <;> rcases hb : sumA3 p c2 W2p W2m with _ | b <;>
    rw [ha, hb] at hL <;> simp only [reduceCtorEq, Option.some.injEq] at hL
  subst hL
  unfold sumA3 at ha hb
  rcases ha0 : cellSumA p c1.v0 W1p W1m with _ | a0 <;>
    rcases ha1 : cellSumA p c1.v1 W1p W1m with _ | a1 <;>
    rcases ha2 : cellSumA p c1.v2 W1p W1m with _ | a2 <;>
    rw [ha0, ha1, ha2] at ha <;> simp only [reduceCtorEq, Option.some.injEq] at ha
  rcases hb0 : cellSumA p c2.v0 W2p W2m with _ | b0 <;>
    rcases hb1 : cellSumA p c2.v1 W2p W2m with _ | b1 <;>
    rcases hb2 : cellSumA p c2.v2 W2p W2m with _ | b2 <;>
    rw [hb0, hb1, hb2] at hb <;> simp only [reduceCtorEq, Option.some.injEq] at hb
  subst ha hb
  have hgi : gramInside3 p C.X C.GF = true := by
    unfold gramInside3L at hg; rw [hdg] at hg; exact hg
  set e := cornerOf3 p (frame3 (le_refl 3)) C.X with he_def
  obtain ⟨he, hG⟩ := corner_std3 hgi
  -- the three runs, read as facts about every node
  have hrun : ∀ i : Fin 3, (mus.length = (c1.get i).length ∧ mus.length = (c2.get i).length) ∧
      ∀ a < (c1.get i).length, nodeAtXi ev p C.GF i mus (c1.get i) (c2.get i) a = true := by
    intro i
    have hr : nodeRunXi ev p C.GF i mus (c1.get i) (c2.get i) 0 (c1.get i).length = true := by
      fin_cases i
      · unfold nodeRunXiL at h0; rw [hdg] at h0; exact h0
      · unfold nodeRunXiL at h1; rw [hdg] at h1; exact h1
      · unfold nodeRunXiL at h2; rw [hdg] at h2; exact h2
    obtain ⟨hl, h⟩ := (nodeRunXi_iff 0 _).1 hr
    exact ⟨hl, fun a ha => by simpa using h a ha⟩
  have hnode : ∀ (i : Fin 3) (a : ℕ), a < mus.length → ∃ m x1 x2, mus[a]? = some m ∧
      (c1.get i)[a]? = some x1 ∧ (c2.get i)[a]? = some x2 ∧
      (a = 0 → m = 0) ∧ (∀ m', mus[a + 1]? = some m' → m ≤ m') ∧
      nodeChkXi ev p C.GF i m x1 x2 = true := fun i a ha =>
    nodeAtXi_sound ((hrun i).2 a (by rw [← (hrun i).1.1]; exact ha))
  have hlen : 0 < mus.length := by
    rw [(hrun 0).1.1]; exact List.length_pos_iff.2 (cellSumA_ne_nil ha0)
  -- the pair cosines: every cell's node 0
  have hIoo : ∀ i : Fin 3, ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro i
    obtain ⟨m, x1, x2, -, -, -, -, -, hn⟩ := hnode i 0 hlen
    exact (nodeChkXi_sound hev he hG hn).1
  have hinj : Function.Injective e := by
    refine injective_of_inner_lt3 he fun q => ?_
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (tri2_ne_tri1 q)
    rw [← hk]
    exact (hIoo (tri1 q) k).2
  -- the grid
  have hm0 : ∀ (a : ℕ) (m : Int), mus[a]? = some m → 0 ≤ m := by
    intro a m hm
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨m', x1, x2, hm', -, -, -, -, hn⟩ := hnode 0 a ha
    rw [hm] at hm'
    cases hm'
    exact (nodeChkXi_sound hev he hG hn).2.1
  have hstep : ∀ (a : ℕ) (m m' : Int), mus[a]? = some m → mus[a + 1]? = some m' → m ≤ m' := by
    intro a m m' hm hm'
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨m'', x1, x2, hm'', -, -, -, hs, -⟩ := hnode 0 a ha
    rw [hm] at hm''
    cases hm''
    exact hs m' hm'
  have hτ0 : tauGrid p mus 0 = 0 := by
    obtain ⟨m, x1, x2, hm, -, -, hz, -, -⟩ := hnode 0 0 hlen
    rw [tauGrid, hm, hz rfl]
    simp [tauOf]
  have hτn : tauGrid p mus mus.length = 1 := by
    rw [tauGrid, List.getElem?_eq_none_iff.2 le_rfl]
  have hτ := tauGrid_monotone (p := p) hm0 hstep
  -- the node claims
  have hc1 : ∀ (i : Fin 3) (a : ℕ) (x : Int × Int), (c1.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ layerA e i 1 (tauGrid p mus a) ∧
        layerA e i 1 (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, x1, x2, hm, hx1, -, -, -, hn⟩ :=
      hnode i a (by rw [(hrun i).1.1]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hx1; cases hx1
    rw [tauGrid, hm]
    exact (nodeChkXi_sound hev he hG hn).2.2.1
  have hc2 : ∀ (i : Fin 3) (a : ℕ) (x : Int × Int), (c2.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ layerA e i 2 (tauGrid p mus a) ∧
        layerA e i 2 (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, x1, x2, hm, -, hx2, -, -, hn⟩ :=
      hnode i a (by rw [(hrun i).1.2]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hx2; cases hx2
    rw [tauGrid, hm]
    exact (nodeChkXi_sound hev he hG hn).2.2.2
  -- one cell, one layer: `cellSumA_le` on `[0, 1]`
  have one : ∀ (m : ℕ), (m = 1 ∨ m = 2) → ∀ (i : Fin 3) (l Wp Wm : List (Int × Int)) (x : Int),
      l.length = mus.length →
      (∀ (a : ℕ) (c : Int × Int), l[a]? = some c →
        (c.1 : ℝ) / 2 ^ p ≤ layerA e i m (tauGrid p mus a) ∧
          layerA e i m (tauGrid p mus a) ≤ (c.2 : ℝ) / 2 ^ p) →
      (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
        (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wXi 5 m t) 0) →
      (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
        (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wXi 5 m t) 0) →
      cellSumA p l Wp Wm = some x →
      (x : ℝ) / 2 ^ p ≤ ∫ t in (0 : ℝ)..1, wXi 5 m t * layerA e i m t := by
    intro m hm i l Wp Wm x hl hcl hWp hWm hx
    have := cellSumA_le hx (tauGrid p mus) hτ (wXi 5 m) (layerA e i m)
      (intervalIntegrable_wXi hm _ _) ((layerA_antitone he i m).antitoneOn _)
      (fun t _ => layerA_nonneg e i m t) (fun t _ => layerA_le_one e i m t) hcl hWp hWm
    rwa [hl, hτ0, hτn] at this
  have e10 := one 1 (Or.inl rfl) 0 _ _ _ _ (hrun 0).1.1.symm (hc1 0) hW1p hW1m ha0
  have e11 := one 1 (Or.inl rfl) 1 _ _ _ _ (hrun 1).1.1.symm (hc1 1) hW1p hW1m ha1
  have e12 := one 1 (Or.inl rfl) 2 _ _ _ _ (hrun 2).1.1.symm (hc1 2) hW1p hW1m ha2
  have e20 := one 2 (Or.inr rfl) 0 _ _ _ _ (hrun 0).1.2.symm (hc2 0) hW2p hW2m hb0
  have e21 := one 2 (Or.inr rfl) 1 _ _ _ _ (hrun 1).1.2.symm (hc2 1) hW2p hW2m hb1
  have e22 := one 2 (Or.inr rfl) 2 _ _ _ _ (hrun 2).1.2.symm (hc2 2) hW2p hW2m hb2
  rw [cornerOf3_eq_comp hu p C.X, Xi2_eq_layers (by norm_num) (frameMap3 u hu) e he hinj,
    Fin.sum_univ_three]
  push_cast
  simp only [add_div]
  linarith

end Sausage.Small.P55
