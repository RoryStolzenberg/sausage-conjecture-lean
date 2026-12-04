import SausageLean.Circle
import SausageLean.PlanePolar

/-!
# The 2-sphere of a 3-dimensional subspace in geodesic polar coordinates (lane `leang3`;
helper `leang3-chart`)

STATUS: LIVE — lane `leang3`, 2026-10-07. Statements are FROZEN;
all proved sorry-free by the helper (2026-10-07). `hd : 3 ≤ d` in `integral_space3` is unused
(it is implied by the orthonormal triple, `finrank_space3`).

For an orthonormal triple `b₁, b₂, b₃` of `E d` and `K = span{b₁, b₂, b₃}` (`space3`), the
normalised measure `s_K = omegaOf K` on the 2-sphere `S(K)` is the image of
`sin x dx dθ / 4π` on `(0, π) × [0, 2π]` under

`v(x, θ) = cos x · b₁ + sin x (cos θ · b₂ + sin θ · b₃)` (`chart3`).

Proof route (as `Circle.lean`'s, one dimension up): the orthonormal basis `(b₁, b₂, b₃)` of `K`
gives `f : K ≃ₗᵢ E 3` (`OrthonormalBasis.repr`); `omegaOf_preimage_linearIsometryEquiv`
(`FW.lean`) transports `s_K` to `omega 3`; `integral_geodPolar (d := 3)` about the pole
`e₀ = f b₁` writes `omega 3` as `s_{e₀^⊥} ⊗ angleLaw 3` with `angleLaw 3` of density `sin x / 2`
on `(0, π)` (`∫_0^π sin = 2`); the equatorial circle `sphere (0 : (ℝ ∙ e₀)ᗮ) 1 ⊂ E 3` is the circle
of the plane `plane2 (f b₂) (f b₃)` — the two submodules are equal — so `integral_circle` gives
`dθ/2π` on `(−π, π]`, and the `2π`-periodic shift (`Function.Periodic.intervalIntegral_add_eq`)
moves it to `[0, 2π]`.

* `finrank_space3`: `dim K = 3`.
* `mem_space3`: `b₁, b₂, b₃ ∈ K`, hence every linear combination.
* `integral_space3`: the chart formula for bounded measurable `G : E d → ℝ`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.G3

open Sausage

variable {d : ℕ}

/-- The span of three vectors. -/
abbrev space3 (b₁ b₂ b₃ : E d) : Submodule ℝ (E d) := Submodule.span ℝ {b₁, b₂, b₃}

/-- The chart `v(x, θ) = cos x · b₁ + sin x (cos θ · b₂ + sin θ · b₃)`. -/
def chart3 (b₁ b₂ b₃ : E d) (x θ : ℝ) : E d :=
  Real.cos x • b₁ + Real.sin x • (Real.cos θ • b₂ + Real.sin θ • b₃)

theorem mem_space3_left (b₁ b₂ b₃ : E d) : b₁ ∈ space3 b₁ b₂ b₃ := by
  exact Submodule.subset_span (by simp)

theorem mem_space3_mid (b₁ b₂ b₃ : E d) : b₂ ∈ space3 b₁ b₂ b₃ := by
  exact Submodule.subset_span (by simp)

theorem mem_space3_right (b₁ b₂ b₃ : E d) : b₃ ∈ space3 b₁ b₂ b₃ := by
  exact Submodule.subset_span (by simp)

theorem chart3_mem_space3 (b₁ b₂ b₃ : E d) (x θ : ℝ) : chart3 b₁ b₂ b₃ x θ ∈ space3 b₁ b₂ b₃ := by
  unfold chart3
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_space3_left b₁ b₂ b₃))
    (Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (mem_space3_mid b₁ b₂ b₃))
      (Submodule.smul_mem _ _ (mem_space3_right b₁ b₂ b₃))))

private lemma aux_ch_orthonormal {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1)
    (h₃ : ‖b₃‖ = 1) (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) :
    Orthonormal ℝ ![b₁, b₂, b₃] := by
  rw [orthonormal_iff_ite]
  have h₂₁ : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
  have h₃₁ : ⟪b₃, b₁⟫ = 0 := by rw [real_inner_comm, h₁₃]
  have h₃₂ : ⟪b₃, b₂⟫ = 0 := by rw [real_inner_comm, h₂₃]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, h₂₁, h₃₁, h₃₂]

/-- `dim span{b₁, b₂, b₃} = 3` for an orthonormal triple. -/
theorem finrank_space3 {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1) (h₃ : ‖b₃‖ = 1)
    (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) :
    Module.finrank ℝ (space3 b₁ b₂ b₃) = 3 := by
  have h := finrank_span_eq_card
    (aux_ch_orthonormal h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).linearIndependent
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Fintype.card_fin, Set.singleton_union]
    at h
  exact h

/-- `‖chart3 b₁ b₂ b₃ x θ‖ = 1` for an orthonormal triple. -/
theorem norm_chart3 {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1) (h₃ : ‖b₃‖ = 1)
    (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) (x θ : ℝ) :
    ‖chart3 b₁ b₂ b₃ x θ‖ = 1 := by
  have hc := norm_cos_smul_add_sin_smul h₂ h₃ h₂₃ θ
  have h1c : ⟪b₁, Real.cos θ • b₂ + Real.sin θ • b₃⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₁₂, h₁₃]; ring
  exact norm_cos_smul_add_sin_smul h₁ hc h1c x

/-! ### The orthonormal basis `(b₁, b₂, b₃)` of `K` and the isometry `K ≃ E 3` -/

/-- The triple as a family in `K`. -/
private def aux_ch_v (b₁ b₂ b₃ : E d) : Fin 3 → space3 b₁ b₂ b₃ :=
  ![⟨b₁, mem_space3_left b₁ b₂ b₃⟩, ⟨b₂, mem_space3_mid b₁ b₂ b₃⟩,
    ⟨b₃, mem_space3_right b₁ b₂ b₃⟩]

private lemma aux_ch_v_orthonormal {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1)
    (h₃ : ‖b₃‖ = 1) (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) :
    Orthonormal ℝ (aux_ch_v b₁ b₂ b₃) := by
  rw [← (space3 b₁ b₂ b₃).subtypeₗᵢ.orthonormal_comp_iff]
  convert aux_ch_orthonormal h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ using 1
  funext i
  fin_cases i <;> rfl

private lemma aux_ch_v_span {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1)
    (h₃ : ‖b₃‖ = 1) (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) :
    ⊤ ≤ Submodule.span ℝ (Set.range (aux_ch_v b₁ b₂ b₃)) :=
  ((aux_ch_v_orthonormal h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, finrank_space3 h₁ h₂ h₃ h₁₂ h₁₃ h₂₃])).ge

/-- The linear isometry `K ≃ ℝ³` sending `b_i ↦ e_i`. -/
private def aux_ch_f {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1)
    (h₃ : ‖b₃‖ = 1) (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) :
    space3 b₁ b₂ b₃ ≃ₗᵢ[ℝ] E 3 :=
  (OrthonormalBasis.mk (aux_ch_v_orthonormal h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
    (aux_ch_v_span h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)).repr

private lemma aux_ch_f_symm {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1)
    (h₃ : ‖b₃‖ = 1) (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) (x θ : ℝ) :
    (((aux_ch_f h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).symm (Real.cos x • EuclideanSpace.single 0 1 +
      Real.sin x • (Real.cos θ • EuclideanSpace.single 1 1 +
        Real.sin θ • EuclideanSpace.single 2 1)) : space3 b₁ b₂ b₃) : E d) =
      chart3 b₁ b₂ b₃ x θ := by
  simp [aux_ch_f, aux_ch_v, chart3]

/-! ### Transport along a linear isometry (the proof of `Circle.lean`'s private lemma) -/

private lemma aux_ch_transport {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (f : V ≃ₗᵢ[ℝ] W) {g : sphere (0 : V) 1 → ℝ} (hg : Measurable g) :
    ∫ v, g v ∂(omegaOf V) = ∫ w, g ⟨f.symm w, by simp⟩ ∂(omegaOf W) := by
  set F : sphere (0 : V) 1 → sphere (0 : W) 1 := fun u => ⟨f u, by simp⟩ with hFdef
  have hF : Measurable F := ((f.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hG : Measurable fun w : sphere (0 : W) 1 => g ⟨f.symm w, by simp⟩ :=
    hg.comp ((f.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hmap : (omegaOf V).map F = omegaOf W := by
    ext s hs
    rw [Measure.map_apply hF hs]
    exact omegaOf_preimage_linearIsometryEquiv f hs
  rw [← hmap, integral_map hF.aemeasurable hG.aestronglyMeasurable]
  congr 1
  funext v
  congr 1
  exact (Subtype.ext (f.symm_apply_apply _)).symm

/-! ### The equator of `ℝ³` about `e₀` is the circle of the `(e₁, e₂)`-plane -/

private lemma aux_ch_norm_single (i : Fin 3) : ‖(EuclideanSpace.single i 1 : E 3)‖ = 1 := by
  simp

private lemma aux_ch_inner_single (i j : Fin 3) (hij : i ≠ j) :
    ⟪(EuclideanSpace.single i 1 : E 3), EuclideanSpace.single j 1⟫ = 0 := by
  simp [EuclideanSpace.inner_single_left, hij.symm]

private lemma aux_ch_equator :
    plane2 (EuclideanSpace.single 1 1 : E 3) (EuclideanSpace.single 2 1) =
      (ℝ ∙ (EuclideanSpace.single 0 1 : E 3))ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rcases hv with rfl | rfl
    · exact aux_ch_inner_single 0 1 (by decide)
    · exact aux_ch_inner_single 0 2 (by decide)
  · rw [finrank_plane2 (aux_ch_norm_single 1) (aux_ch_norm_single 2)
      (aux_ch_inner_single 1 2 (by decide)), finrank_orthogonal_eq,
      finrank_span_singleton (by simp)]

/-- The circle integral on the equator `S(e₀^⊥) ⊂ ℝ³`, from `integral_circle` on the plane
`span{e₁, e₂}` transported along the identity `e₀^⊥ = span{e₁, e₂}`. -/
private lemma aux_ch_integral_equator
    {g : sphere (0 : (ℝ ∙ (EuclideanSpace.single 0 1 : E 3))ᗮ) 1 → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ v, |g v| ≤ M) :
    ∫ w, g w ∂(omegaOf (ℝ ∙ (EuclideanSpace.single 0 1 : E 3))ᗮ) =
      (∫ θ in (-π)..π, g ⟨⟨Real.cos θ • EuclideanSpace.single 1 1 +
        Real.sin θ • EuclideanSpace.single 2 1, by
          rw [← aux_ch_equator, mem_plane2_iff]; exact ⟨_, _, rfl⟩⟩, by
          rw [mem_sphere_zero_iff_norm, ← Submodule.norm_coe]
          exact norm_cos_smul_add_sin_smul (aux_ch_norm_single 1) (aux_ch_norm_single 2)
            (aux_ch_inner_single 1 2 (by decide)) θ⟩) / (2 * π) := by
  set ι := LinearIsometryEquiv.ofEq _ _ aux_ch_equator.symm with hι
  have hm : Measurable fun w : sphere (0 : plane2 (EuclideanSpace.single 1 1 : E 3)
      (EuclideanSpace.single 2 1)) 1 => g ⟨ι.symm w, by simp⟩ :=
    hg.comp ((ι.symm.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  rw [aux_ch_transport ι hg]
  refine (integral_circle (aux_ch_norm_single 1) (aux_ch_norm_single 2)
    (aux_ch_inner_single 1 2 (by decide)) hm (fun v => hM _)).trans ?_
  rfl

/-- **The chart formula**: for bounded measurable `G : E d → ℝ` and an orthonormal triple,
`∫_{S(K)} G v ds_K = (∫_0^π (∫_0^{2π} G(v(x, θ)) dθ) sin x dx) / 4π`. -/
theorem integral_space3 (hd : 3 ≤ d) {b₁ b₂ b₃ : E d} (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1)
    (h₃ : ‖b₃‖ = 1) (h₁₂ : ⟪b₁, b₂⟫ = 0) (h₁₃ : ⟪b₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0)
    {G : E d → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ x, |G x| ≤ M) :
    ∫ v, G ((v : space3 b₁ b₂ b₃) : E d) ∂(omegaOf (space3 b₁ b₂ b₃)) =
      (∫ x in (0 : ℝ)..π, (∫ θ in (0 : ℝ)..(2 * π), G (chart3 b₁ b₂ b₃ x θ)) * Real.sin x) /
        (4 * π) := by
  set f := aux_ch_f h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ with hf
  have he₀ : ‖(EuclideanSpace.single 0 1 : E 3)‖ = 1 := aux_ch_norm_single 0
  have hg : Measurable fun v : sphere (0 : space3 b₁ b₂ b₃) 1 =>
      G ((v : space3 b₁ b₂ b₃) : E d) :=
    hG.comp (continuous_subtype_val.comp continuous_subtype_val).measurable
  set Gs : sphere (0 : E 3) 1 → ℝ := fun u => G ((f.symm u : space3 b₁ b₂ b₃) : E d) with hGs
  have hGsm : Measurable Gs := hG.comp
    ((continuous_subtype_val.comp f.symm.continuous).comp continuous_subtype_val).measurable
  have hGsM : ∀ u, |Gs u| ≤ M := fun u => hM _
  have hper : ∀ x, Function.Periodic (fun θ => G (chart3 b₁ b₂ b₃ x θ)) (2 * π) := by
    intro x θ
    simp only [chart3, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hinner : ∀ x, ∫ w, Gs (geodPolar _ he₀ (w, x))
      ∂(omegaOf (ℝ ∙ (EuclideanSpace.single 0 1 : E 3))ᗮ) =
        (∫ θ in (0 : ℝ)..(2 * π), G (chart3 b₁ b₂ b₃ x θ)) / (2 * π) := by
    intro x
    rw [aux_ch_integral_equator (g := fun w => Gs (geodPolar _ he₀ (w, x)))
      (hGsm.comp ((measurable_geodPolar he₀).comp
      (measurable_id.prodMk measurable_const))) (fun v => hGsM _)]
    congr 1
    have h := (hper x).intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hGs]
    congr 1
    rw [← aux_ch_f_symm h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ x θ]
    rfl
  rw [aux_ch_transport f hg, ← omega_eq_omegaOf]
  erw [integral_geodPolar' (by norm_num) he₀ hGsm hGsM]
  simp_rw [hinner]
  have hsin : ∫ t in (0 : ℝ)..π, Real.sin t ^ (3 - 2) = 2 := by
    norm_num [integral_sin]
  rw [hsin]
  have hdiv : ∫ x in (0 : ℝ)..π, (∫ θ in (0 : ℝ)..(2 * π), G (chart3 b₁ b₂ b₃ x θ)) / (2 * π) *
      Real.sin x ^ (3 - 2) = (∫ x in (0 : ℝ)..π,
        (∫ θ in (0 : ℝ)..(2 * π), G (chart3 b₁ b₂ b₃ x θ)) * Real.sin x) / (2 * π) := by
    rw [← intervalIntegral.integral_div]
    congr 1
    funext x
    norm_num
    ring
  rw [hdiv]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/--
info: 'Sausage.G3.integral_space3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Sausage.G3.integral_space3

end Sausage.G3
