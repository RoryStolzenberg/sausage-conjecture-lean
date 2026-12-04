import SausageLean.Small.K4PointDefs

/-!
# The k = 4 point value: the Voronoi-slice decomposition on `S³`

`integral_maxCos_eq_sum_slices`: for four distinct unit vectors `e_i` of `E 4` and a bounded measurable
`f` vanishing on `(−∞, 0]`,
`∫_{S³} f(max_i ⟨x, e_i⟩) dω₄ = Σ_i ∫_0^1 f(t) (2/π) √(1 − t²) S_i(t) dt`.

Route: the Voronoi regions `V_i` of the `e_i` cover `S³` and meet pairwise in `ω`-null great
subspheres, and `max_i ⟨x, e_i⟩ = ⟨x, e_i⟩` on `V_i` (the decomposition behind `lem:constraints`
item `it:c-fw`). On `V_i`, geodesic polar coordinates about `e_i` (`lem:slice`) turn the integral into
`(2/π) ∫_0^π f(cos r) Ω_i(r) sin² r dr`; `f(cos r) = 0` for `r ≥ π/2`, and `t = cos r` on `[0, π/2]`
gives the slice form.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4

/-- A bounded measurable `f` gives a bound `0 ≤ M`. -/
private lemma aux_slice_M_nonneg {f : ℝ → ℝ} {M : ℝ} (hM : ∀ s, |f s| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hM 0)

/-- `∫_0^π sin² = π/2`. -/
private lemma aux_slice_integral_sin_sq : ∫ t in (0 : ℝ)..π, sin t ^ (4 - 2) = π / 2 := by
  norm_num [integral_sin_sq]

/-- `cos` maps `(0, π/2]` onto `[0, 1)`. -/
private lemma aux_slice_image_cos : cos '' Ioc 0 (π / 2) = Ico 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩, ?_⟩
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hx.2, pi_pos]) hx.1
    rwa [cos_zero] at this
  · rintro ⟨h0, h1⟩
    exact ⟨arccos t, ⟨arccos_pos.2 h1, arccos_le_pi_div_two.2 h0⟩,
      cos_arccos (by linarith) h1.le⟩

/-- **One Voronoi region in geodesic polar coordinates about its centre**: for a unit `η` and a bounded
measurable `f` vanishing on `(−∞, 0]`,
`∫_{V_η} f(⟨x, η⟩) dω₄ = ∫_0^1 f(t) (2/π) √(1 − t²) Ω_η(arccos t) dt` (`lem:slice` at `n = 4`, then
`t = cos r`). -/
private lemma aux_slice_integral_voronoi {D : Finset (E 4)} (hE : ∀ η ∈ D, ‖η‖ = 1) {η : E 4}
    (hη : ‖η‖ = 1) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (hf0 : ∀ s ≤ 0, f s = 0) :
    ∫ u, (sphVoronoiS D η).indicator (fun u : sphere (0 : E 4) 1 => f ⟪(u : E 4), η⟫) u
        ∂(omega 4) =
      ∫ t in (0 : ℝ)..1, f t * (2 / π * √(1 - t ^ 2)) * Omega D η (arccos t) := by
  have hM0 := aux_slice_M_nonneg hM
  have hV := measurableSet_sphVoronoiS hE hη
  have hFm : Measurable ((sphVoronoiS D η).indicator
      (fun u : sphere (0 : E 4) 1 => f ⟪(u : E 4), η⟫)) :=
    (hf.comp (continuous_subtype_val.inner continuous_const).measurable).indicator hV
  have hFM : ∀ u, |(sphVoronoiS D η).indicator
      (fun u : sphere (0 : E 4) 1 => f ⟪(u : E 4), η⟫) u| ≤ M := by
    intro u
    by_cases hu : u ∈ sphVoronoiS D η
    · rw [indicator_of_mem hu]; exact hM _
    · rw [indicator_of_notMem hu, abs_zero]; exact hM0
  rw [integral_geodPolar' (by norm_num) hη hFm hFM, aux_slice_integral_sin_sq]
  -- the inner integral over the latitude sphere at angle `x` is `f(cos x) Ω_η(x)`
  have hin : ∀ x : ℝ, ∫ w, (sphVoronoiS D η).indicator
      (fun u : sphere (0 : E 4) 1 => f ⟪(u : E 4), η⟫) (geodPolar η hη (w, x))
        ∂(omegaOf (ℝ ∙ η)ᗮ) = f (cos x) * Omega D η x := by
    intro x
    have hS : MeasurableSet {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | geodPolar η hη (w, x) ∈ sphVoronoiS D η} :=
      hV.preimage ((measurable_geodPolar hη).comp measurable_prodMk_right)
    have he : (fun w : sphere (0 : (ℝ ∙ η)ᗮ) 1 => (sphVoronoiS D η).indicator
        (fun u : sphere (0 : E 4) 1 => f ⟪(u : E 4), η⟫) (geodPolar η hη (w, x))) =
        {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 | geodPolar η hη (w, x) ∈ sphVoronoiS D η}.indicator
          (fun _ => f (cos x)) := by
      funext w
      by_cases hw : geodPolar η hη (w, x) ∈ sphVoronoiS D η
      · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
          geodPolar η hη (w, x) ∈ sphVoronoiS D η} from hw), coe_geodPolar,
          inner_geod_left hη (inner_orthogonal_singleton (w : (ℝ ∙ η)ᗮ))]
      · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ {w : sphere (0 : (ℝ ∙ η)ᗮ) 1 |
          geodPolar η hη (w, x) ∈ sphVoronoiS D η} from hw)]
    rw [he, integral_indicator_const _ hS, smul_eq_mul, Omega_eq_section D hη x, mul_comm]
  simp only [hin]
  set k : ℝ → ℝ := fun x => f (cos x) * Omega D η x * sin x ^ (4 - 2) with hk
  -- the half `[π/2, π]` contributes nothing: `cos ≤ 0` there
  have hhalf : ∫ x in (0 : ℝ)..π, k x = ∫ x in Ioc 0 (π / 2), k x := by
    rw [intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right (by linarith [pi_pos])) fun x hx => ?_
    have hx2 : π / 2 < x := by
      by_contra h
      exact hx.2 ⟨hx.1.1, not_lt.1 h⟩
    have hc : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hx2.le (by linarith [hx.1.2, pi_pos])
    simp only [hk, hf0 _ hc, zero_mul]
  -- `t = cos r` on `(0, π/2]`
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioc 0 (π / 2)) (f := cos)
    (f' := fun x => -sin x) measurableSet_Ioc (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt)
    (injOn_cos.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [pi_pos]))))
    (fun t => f t * (2 / π * √(1 - t ^ 2)) * Omega D η (arccos t))
  rw [aux_slice_image_cos] at hcv
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, hcv, hhalf]
  rw [← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have h0 : 0 ≤ x := hx.1.le
  have hπ : x ≤ π := by linarith [hx.2, pi_pos]
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  rw [abs_neg, abs_of_nonneg hs, ← sin_eq_sqrt_one_sub_cos_sq h0 hπ, arccos_cos h0 hπ, smul_eq_mul]
  simp only [hk]
  field_simp

/-- **The Voronoi-slice decomposition on `S³`.** For four distinct unit vectors `e_i` of `E 4` and a
bounded measurable `f` with `f = 0` on `(−∞, 0]`,
`∫_{S³} f(max_i ⟨x, e_i⟩) dω₄ = Σ_i ∫_0^1 f(t) (2/π) √(1 − t²) S_i(t) dt`, with
`S_i(t) = Ω_{e_i}(arccos t)` (`sliceS`). The Voronoi regions of the `e_i` split `S³` up to null sets,
and each region is integrated in geodesic polar coordinates about its centre (`lem:slice`, then
`t = cos r`). -/
theorem integral_maxCos_eq_sum_slices (e : Fin 4 → E 4) (he : ∀ i, ‖e i‖ = 1)
    (hinj : Function.Injective e) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (hf0 : ∀ s ≤ 0, f s = 0) :
    ∫ x, f (maxCos (Finset.univ.image e) (x : E 4)) ∂(omega 4) =
      ∑ i, ∫ t in (0 : ℝ)..1, f t * (2 / π * √(1 - t ^ 2)) * sliceS e i t := by
  set D := Finset.univ.image e with hD
  have hE : ∀ η ∈ D, ‖η‖ = 1 := by
    intro η hη
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
    exact he j
  have hmem : ∀ i, e i ∈ D := fun i => Finset.mem_image_of_mem e (Finset.mem_univ i)
  have hM0 := aux_slice_M_nonneg hM
  set F : Fin 4 → sphere (0 : E 4) 1 → ℝ := fun i =>
    (sphVoronoiS D (e i)).indicator (fun u : sphere (0 : E 4) 1 => f ⟪(u : E 4), e i⟫) with hF
  -- the pairwise overlaps of the Voronoi regions are null
  set N : Set (sphere (0 : E 4) 1) :=
    ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), sphVoronoiS D (e i) ∩ sphVoronoiS D (e j) with hN
  have hN0 : omega 4 N = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij =>
      omega_sphVoronoiS_inter_null hE (hmem i) (hmem j) (hinj.ne hij)
  -- off the overlaps, `f(max_i ⟨x, e_i⟩)` is the sum of the four region pieces
  have hae : (fun u : sphere (0 : E 4) 1 => f (maxCos D (u : E 4))) =ᵐ[omega 4]
      fun u => ∑ i, F i u := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with u hu
    have hu1 := norm_eq_of_mem_sphere u
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
      (fun j => ⟪(u : E 4), e j⟫) Finset.univ_nonempty
    have hV₀ : u ∈ sphVoronoiS D (e i₀) := by
      refine (mem_sphVoronoi_iff hE (he i₀) hu1).2 fun η hη => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
      exact hi₀ j (Finset.mem_univ j)
    have hmax : maxCos D (u : E 4) = ⟪(u : E 4), e i₀⟫ := by
      have hne : D.Nonempty := ⟨e i₀, hmem i₀⟩
      simp only [maxCos, hne, dite_true]
      refine le_antisymm (Finset.sup'_le _ _ fun η hη => ?_) (Finset.le_sup' _ (hmem i₀))
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
      exact hi₀ j (Finset.mem_univ j)
    rw [Finset.sum_eq_single i₀ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
    · simp only [hF]
      rw [indicator_of_mem hV₀, hmax]
    simp only [hF]
    refine indicator_of_notMem (fun hVj => hu ?_) _
    exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i₀, mem_iUnion.2 ⟨hj, hVj, hV₀⟩⟩⟩
  have hint : ∀ i ∈ Finset.univ, Integrable (F i) (omega 4) := by
    intro i _
    refine Integrable.of_bound ((hf.comp (continuous_subtype_val.inner
      continuous_const).measurable).indicator (measurableSet_sphVoronoiS hE (he i))).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ sphVoronoiS D (e i)
    · simp only [hF]; rw [indicator_of_mem hu]; exact hM _
    · simp only [hF]; rw [indicator_of_notMem hu, abs_zero]; exact hM0
  rw [integral_congr_ae hae, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact aux_slice_integral_voronoi hE (he i) hf hM hf0

end Sausage.Small.K4
