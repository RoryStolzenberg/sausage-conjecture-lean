import SausageLean.Small.K4PointDefs

/-!
# The k = 4 point value: the projection (lift) step

For a 4-code `J ∘ e` in the image of a linear isometry `J : E 4 → E d`, the integral of `ψ_d(α)` over
`S^{d−1}` equals `∫_{S³} Φ̃_d(max_i ⟨x, e_i⟩) dω₄` (`lem:R1-lift` with `k = 4`): the nearest angle depends
on `u` only through its projection onto the 4-space `K = range J`, the projection formula
(`integral_starProjection`) writes the integral over `S(K)` with the polar weight in `φ`, the inner
integral is `liftPsi d` of `max_i ⟨v, J e_i⟩` (the max scales by `cos φ ≥ 0`), and `J` carries `ω₄` to
the normalised measure of `S(K)`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4

/-- `max_η ⟨c • x, η⟩ = c · max_η ⟨x, η⟩` for `c ≥ 0` on a nonempty code. -/
private lemma aux_lift_maxCos_smul {d : ℕ} {D : Finset (E d)} (hne : D.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (x : E d) : maxCos D (c • x) = c * maxCos D x := by
  unfold maxCos
  simp only [hne, dite_true, real_inner_smul_left]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun η hη =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun η => ⟪x, η⟫) hη) hc
  · obtain ⟨η₀, hη₀, heq⟩ := Finset.exists_mem_eq_sup' hne (fun η => ⟪x, η⟫)
    rw [heq]
    exact Finset.le_sup' (fun η => c * ⟪x, η⟫) hη₀

/-- `maxCos D` is continuous on the whole space for a nonempty code. -/
private lemma aux_lift_continuous_maxCos {d : ℕ} {D : Finset (E d)} (hne : D.Nonempty) :
    Continuous fun x : E d => maxCos D x := by
  unfold maxCos
  simp only [hne, dite_true]
  exact Continuous.finset_sup'_apply hne (fun η _ => continuous_id.inner continuous_const)

/-- `⟨P_K x, η⟩ = ⟨x, η⟩` for `η ∈ K`. -/
private lemma aux_lift_inner_starProjection {d : ℕ} (K : Submodule ℝ (E d)) {η : E d} (hη : η ∈ K)
    (x : E d) : ⟪K.starProjection x, η⟫ = ⟪x, η⟫ := by
  have h := K.starProjection_inner_eq_zero x η hη
  rw [inner_sub_left] at h
  linarith

/-- `α_E(u) = arccos(max_{η ∈ E} ⟨u, η⟩)` for a nonempty code of unit vectors and unit `u`. -/
private lemma aux_lift_alphaE_eq {d : ℕ} {D : Finset (E d)} (hD : ∀ η ∈ D, ‖η‖ = 1)
    (hne : D.Nonempty) {u : E d} (hu : ‖u‖ = 1) : alphaE D u = arccos (maxCos D u) := by
  unfold alphaE maxCos
  simp only [hne, dite_true]
  have hang : ∀ η ∈ D, angle u η = arccos ⟪u, η⟫ := by
    intro η hη
    rw [InnerProductGeometry.angle, hu, hD η hη, mul_one, div_one]
  obtain ⟨η₀, hη₀, heq⟩ := Finset.exists_mem_eq_sup' hne (fun η => ⟪u, η⟫)
  apply le_antisymm
  · calc D.inf' hne (fun η => angle u η) ≤ angle u η₀ := Finset.inf'_le _ hη₀
      _ = arccos (D.sup' hne (fun η => ⟪u, η⟫)) := by rw [hang η₀ hη₀, heq]
  · exact Finset.le_inf' _ _ fun η hη => by
      rw [hang η hη]
      exact arccos_le_arccos (Finset.le_sup' (fun η => ⟪u, η⟫) hη)

/-- `max_i ⟨J y, J e_i⟩ = max_i ⟨y, e_i⟩` for a linear isometry `J`. -/
private lemma aux_lift_maxCos_map {d : ℕ} (J : E 4 →ₗᵢ[ℝ] E d) (e : Fin 4 → E 4) (y : E 4) :
    maxCos (Finset.univ.image (J ∘ e)) (J y) = maxCos (Finset.univ.image e) y := by
  have h1 : (Finset.univ.image (J ∘ e)).Nonempty := Finset.univ_nonempty.image _
  have h2 : (Finset.univ.image e).Nonempty := Finset.univ_nonempty.image _
  unfold maxCos
  simp only [h1, h2, dite_true]
  rw [Finset.sup'_image, Finset.sup'_image]
  exact Finset.sup'_congr _ rfl fun i _ => by
    simp only [Function.comp_apply, LinearIsometry.inner_map_map]

/-- **The lift step** (`lem:R1-lift` with `k = 4`): for unit `e_i ∈ E 4` and a linear isometry
`J : E 4 → E d` with `d ≥ 5`, `∫_{S^{d−1}} ψ_d(α_{J e}(u)) dω = ∫_{S³} Φ̃_d(max_i ⟨x, e_i⟩) dω₄`. -/
theorem integral_psiTwo_lift {d : ℕ} (hd : 5 ≤ d) (J : E 4 →ₗᵢ[ℝ] E d) (e : Fin 4 → E 4)
    (he : ∀ i, ‖e i‖ = 1) :
    ∫ u, psiTwo d (alphaE (Finset.univ.image (J ∘ e)) (u : E d)) ∂(omega d) =
      ∫ x, liftPsi d (maxCos (Finset.univ.image e) (x : E 4)) ∂(omega 4) := by
  set D : Finset (E d) := Finset.univ.image (J ∘ e) with hDdef
  set K : Submodule ℝ (E d) := LinearMap.range J.toLinearMap with hKdef
  have hK : Module.finrank ℝ K = 4 := by
    rw [hKdef, LinearMap.finrank_range_of_inj J.injective, finrank_euclideanSpace_fin]
  have hDne : D.Nonempty := Finset.univ_nonempty.image _
  have hD : ∀ η ∈ D, ‖η‖ = 1 := by
    intro η hη
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
    simp [he i]
  have hDK : ∀ η ∈ D, η ∈ K := by
    intro η hη
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
    exact LinearMap.mem_range_self J.toLinearMap (e i)
  have hP : ∀ x : E d, maxCos D (K.starProjection x) = maxCos D x := by
    intro x
    unfold maxCos
    simp only [hDne, dite_true]
    exact Finset.sup'_congr hDne rfl fun η hη => aux_lift_inner_starProjection K (hDK η hη) x
  set F : E d → ℝ := fun x => psiTwo d (arccos (maxCos D x)) with hFdef
  have hFm : Measurable F :=
    (measurable_psiTwo d).comp
      (continuous_arccos.comp (aux_lift_continuous_maxCos hDne)).measurable
  have hFM : ∀ x, |F x| ≤ 2 * √2 ^ d + 4 := fun x => abs_psiTwo_le (by omega) (arccos_nonneg _)
  have hL : ∫ u, psiTwo d (alphaE D (u : E d)) ∂(omega d) =
      ∫ u, F (K.starProjection (u : E d)) ∂(omega d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [F, hP]
    rw [aux_lift_alphaE_eq hD hDne (mem_sphere_zero_iff_norm.1 u.2)]
  have hS := integral_starProjection K (by rw [hK]; norm_num) (by rw [hK]; omega) hFm hFM
  rw [hK] at hS
  rw [hL, hS]
  -- the inner integral is the lifted kernel of `max_η ⟨v, η⟩`
  have hin : ∀ v : sphere (0 : K) 1,
      (∫ φ in (0 : ℝ)..(π / 2), F (cos φ • ((v : K) : E d)) *
        (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1))) / projConst 4 d =
        liftPsi d (maxCos D ((v : K) : E d)) := by
    intro v
    unfold liftPsi
    congr 1
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at hφ
    have hc : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hφ.1], hφ.2⟩
    simp only [F, aux_lift_maxCos_smul hDne hc]
  simp_rw [hin]
  -- transport `ω₄` to the normalised measure of `S(K)` along `J`
  set f : E 4 ≃ₗᵢ[ℝ] K := J.equivRange with hfdef
  let σ : sphere (0 : E 4) 1 ≃ᵐ sphere (0 : K) 1 :=
    { toFun := fun y => ⟨f y, by simp⟩
      invFun := fun v => ⟨f.symm v, by simp⟩
      left_inv := fun y => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (f.apply_symm_apply _)
      measurable_toFun :=
        ((f.continuous.comp continuous_subtype_val).subtype_mk fun y => by simp).measurable
      measurable_invFun :=
        ((f.symm.continuous.comp continuous_subtype_val).subtype_mk fun v => by simp).measurable }
  have hσ : MeasurePreserving σ (omegaOf (E 4)) (omegaOf K) := by
    refine ⟨σ.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply σ.measurable hs]
    exact omegaOf_preimage_linearIsometryEquiv f hs
  rw [omega_eq_omegaOf 4, ← hσ.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show liftPsi d (maxCos D ((f (y : E 4) : K) : E d)) = _
  rw [hfdef, LinearIsometry.equivRange_apply_coe, hDdef, aux_lift_maxCos_map J e]

end Sausage.Small.K4
