import SausageLean.Small.P55Rate4Geom
import SausageLean.ConeVolume

/-!
# The two-cut parts of a wall in `ℝ³`: the closed form of `v₂`, its proof

`lem:parts-mono` `it:pm-div` (pass-7c label) for non-negative thresholds, `V2Closed`: for the
convex body `K = B_ρ ∩ H ∩ H′`, `H = {⟨w, e₀⟩ ≥ t}`, `H′ = {⟨w, n_θ⟩ ≥ t′}`,
`v₂ = vol(K) = ⅓(ρ A₀ − t A − t′ A′)`.

The paper proves it by the divergence theorem for the field `w ↦ w`. Here it is proved by
polar coordinates about the origin (Mathlib's `Measure.toSphere`, through
`lintegral_eq_lintegral_toSphere`), which is the same computation ray by ray: a ray in the
direction `u` of the spherical face `Σ₁ = capT e₀ (t/ρ) ∩ capT n_θ (t′/ρ)` meets `K` in the
segment `[m(u), ρ]`, `m(u) = max(t/⟨u, e₀⟩, t′/⟨u, n_θ⟩)`, and every other ray misses `K`. So
`vol(K) = ⅓ ∫_{Σ₁} (ρ³ − m³) dσ`. The term `⅓ ∫_{Σ₁} ρ³ dσ = ⅓ ρ³ σ(Σ₁)` is `⅓ ρ A₀`, and
`⅓ ∫ m³ dσ` splits over the directions where the ray enters `K` through the face on `{w₀ = t}`
(`m = t/⟨u, e₀⟩`) and those where it enters through the face on `{⟨w, n_θ⟩ = t′}`
(`m = t′/⟨u, n_θ⟩`); each part is, by the same polar formula read backwards, the volume of the
cone from the origin over that flat face, which `volume_coneSet` evaluates as `⅓ · height · area`.
The area of a flat face is that of a circular segment of the plane of the face, computed by
slicing (`segArea`).

Ties — directions whose ray enters `K` through the edge `{w₀ = t} ∩ {⟨w, n_θ⟩ = t′}` — are
assigned to the first face, so the two cones are disjoint and the identity holds at every
direction, not only almost everywhere. This also covers `t = 0`, where the first cone is flat:
the second face is taken as `{w₀ ≥ 0}` there and as `{w₀ > t}` for `t > 0`, which the single
condition `t ≤ w₀ ∧ t/w₀ < 1` expresses.
-/

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Census.BonfLeaf.S2

/-! ### Coordinates: `e₀`, `e₁`, `e₂` and `n_θ` -/

theorem inner_e3 (w : E 3) (i : Fin 3) : ⟪w, e3 i⟫ = w i := by
  simp [e3, EuclideanSpace.inner_single_right]

theorem norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by simp [e3]

theorem inner_e3_e3 (i j : Fin 3) : ⟪e3 i, e3 j⟫ = if i = j then 1 else 0 := by
  rw [inner_e3]; simp [e3, eq_comm]

theorem inner_nTheta (w : E 3) (θ : ℝ) :
    ⟪w, nTheta θ⟫ = Real.cos θ * w 0 + Real.sin θ * w 1 := by
  simp [nTheta, inner_add_right, real_inner_smul_right, inner_e3]

theorem nTheta_apply_zero (θ : ℝ) : nTheta θ 0 = Real.cos θ := by
  simp [nTheta, e3]

theorem nTheta_apply_one (θ : ℝ) : nTheta θ 1 = Real.sin θ := by
  simp [nTheta, e3]

theorem nTheta_apply_two (θ : ℝ) : nTheta θ 2 = 0 := by
  simp [nTheta, e3]

theorem norm_nTheta (θ : ℝ) : ‖nTheta θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_nTheta, nTheta_apply_zero, nTheta_apply_one]
  rw [show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 by
    nlinarith [Real.cos_sq_add_sin_sq θ], Real.sqrt_one]

/-! ### The orthogonal splitting along a coordinate vector, in any dimension -/

private lemma aux_div_coord {d : ℕ} (i : Fin d) (s : ℝ)
    (y : (ℝ ∙ (EuclideanSpace.single i (1 : ℝ) : E d))ᗮ) :
    (s • (EuclideanSpace.single i (1 : ℝ) : E d) + (y : E d)) i = s := by
  have hy : ⟪(EuclideanSpace.single i (1 : ℝ) : E d), (y : E d)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  rw [EuclideanSpace.inner_single_left] at hy
  simp only [conj_trivial, one_mul] at hy
  simp [hy]

private lemma aux_div_norm_sq {d : ℕ} (i : Fin d) (s : ℝ)
    (y : (ℝ ∙ (EuclideanSpace.single i (1 : ℝ) : E d))ᗮ) :
    ‖s • (EuclideanSpace.single i (1 : ℝ) : E d) + (y : E d)‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  have hy : ⟪(EuclideanSpace.single i (1 : ℝ) : E d), (y : E d)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have hn : ‖(EuclideanSpace.single i (1 : ℝ) : E d)‖ = 1 := by simp
  rw [norm_add_sq_real, norm_smul, real_inner_smul_left, hy, hn, Real.norm_eq_abs,
    Submodule.norm_coe]
  rw [mul_one, mul_zero, mul_zero, add_zero, sq_abs]

/-! ### Rays: the inner integral of the polar formula -/

/-- A ray meeting `A` in `{r > 0 : a ≤ r ≤ b}`, `0 ≤ a ≤ b`:
`∫_0^∞ 1_A(r v) r² dr = (b³ − a³)/3`. -/
private lemma aux_div_ray_Icc {A : Set (E 3)} {v : E 3} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ r : ℝ, 0 < r → (r • v ∈ A ↔ a ≤ r ∧ r ≤ b)) :
    ∫⁻ r in Ioi (0 : ℝ), A.indicator (1 : E 3 → ℝ≥0∞) (r • v) * ENNReal.ofReal (r ^ 2) =
      ENNReal.ofReal ((b ^ 3 - a ^ 3) / 3) := by
  have h1 : ∀ r ∈ Ioi (0 : ℝ), A.indicator (1 : E 3 → ℝ≥0∞) (r • v) * ENNReal.ofReal (r ^ 2) =
      (Icc a b).indicator (fun r => ENNReal.ofReal (r ^ 2)) r := by
    intro r hr
    by_cases hm : r ∈ Icc a b
    · rw [indicator_of_mem ((h r hr).2 hm), indicator_of_mem hm, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (fun h' => hm ((h r hr).1 h')), indicator_of_notMem hm, zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  have hIoc : ∫⁻ r in Ioc a b, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal ((b ^ 3 - a ^ 3) / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r _ => sq_nonneg r)),
      ← intervalIntegral.integral_of_le hab, integral_pow]
    norm_num
  refine le_antisymm ?_ ?_
  · calc ∫⁻ r in Icc a b ∩ Ioi 0, ENNReal.ofReal (r ^ 2)
        ≤ ∫⁻ r in Icc a b, ENNReal.ofReal (r ^ 2) := lintegral_mono_set inter_subset_left
      _ = ∫⁻ r in Ioc a b, ENNReal.ofReal (r ^ 2) := by
          rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      _ = _ := hIoc
  · rw [← hIoc]
    exact lintegral_mono_set fun r hr => ⟨Ioc_subset_Icc_self hr, lt_of_le_of_lt ha hr.1⟩

/-- A ray missing `A`: the inner integral is `0`. -/
private lemma aux_div_ray_empty {A : Set (E 3)} {v : E 3} (h : ∀ r : ℝ, 0 < r → r • v ∉ A) :
    ∫⁻ r in Ioi (0 : ℝ), A.indicator (1 : E 3 → ℝ≥0∞) (r • v) * ENNReal.ofReal (r ^ 2) = 0 := by
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
    (fun r hr => by rw [indicator_of_notMem (h r hr), zero_mul])]
  simp

/-- **Polar coordinates about the origin in `ℝ³`** for the volume of a measurable set. -/
private lemma aux_div_polar {A : Set (E 3)} (hA : MeasurableSet A) :
    volume A = ∫⁻ u, (∫⁻ r in Ioi (0 : ℝ),
      A.indicator (1 : E 3 → ℝ≥0∞) (r • (u : E 3)) * ENNReal.ofReal (r ^ 2))
        ∂((volume : Measure (E 3)).toSphere) := by
  have : Nontrivial (E 3) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [← lintegral_indicator_one hA,
    lintegral_eq_lintegral_toSphere (measurable_one.indicator hA), finrank_euclideanSpace_fin]

/-- `σ(S²) = 4π`: the cone measure of the whole sphere is `3 · vol(B₁) = 3 κ₃`. -/
private lemma aux_div_toSphere_univ :
    (volume : Measure (E 3)).toSphere univ = ENNReal.ofReal (4 * π) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    ← Measure.addHaar_closedBall_eq_addHaar_ball, volume_closedBall_eq_kappa (by norm_num),
    kappa_three, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- `σ(S) = 4π ω(S)` for the normalised measure `ω = σ/σ(S²)`. -/
private lemma aux_div_toSphere_eq (S : Set Sph) :
    ((volume : Measure (E 3)).toSphere S).toReal = 4 * π * (omega 3).real S := by
  have h : omega 3 S = ((volume : Measure (E 3)).toSphere univ)⁻¹ *
      (volume : Measure (E 3)).toSphere S := by
    rw [omega, Measure.smul_apply, smul_eq_mul]
  rw [measureReal_def, h, aux_div_toSphere_univ, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]
  have := pi_pos
  field_simp

/-! ### The area of a circular segment, by slicing `ℝ²` -/

/-- `e₀` of `ℝ²`, the slicing direction. -/
private def aux_div_f0 : E 2 := EuclideanSpace.single 0 1

private lemma aux_div_f0_norm : ‖aux_div_f0‖ = 1 := by simp [aux_div_f0]

private lemma aux_div_f0_coord (s : ℝ) (y : (ℝ ∙ aux_div_f0)ᗮ) :
    (s • aux_div_f0 + (y : E 2)) 0 = s :=
  aux_div_coord 0 s y

private lemma aux_div_f0_norm_sq (s : ℝ) (y : (ℝ ∙ aux_div_f0)ᗮ) :
    ‖s • aux_div_f0 + (y : E 2)‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 :=
  aux_div_norm_sq 0 s y

/-- The line `e₀^⊥` of `ℝ²`: its interval of radius `r ≥ 0` has length `2r`. -/
private lemma aux_div_ball1 {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (0 : (ℝ ∙ aux_div_f0)ᗮ) r) = ENNReal.ofReal (2 * r) := by
  have hfr : Module.finrank ℝ (ℝ ∙ aux_div_f0)ᗮ = 1 := by
    have := finrank_orthogonal_singleton (d := 2) (by norm_num)
      (ne_zero_of_norm_eq_one aux_div_f0_norm)
    simpa using this
  have : Nontrivial (ℝ ∙ aux_div_f0)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [InnerProductSpace.volume_closedBall, hfr]
  have hg : Real.Gamma ((1 : ℕ) / 2 + 1) = √π / 2 := by
    rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [hg, pow_one, pow_one, ← ENNReal.ofReal_mul hr]
  congr 1
  have := Real.sqrt_pos.2 pi_pos
  have h2 : √π / (√π / 2) = 2 := by field_simp
  rw [h2]
  ring

/-- `∫_c^R 2√(R² − s²) ds = segArea R c` for `−R ≤ c ≤ R`, `R > 0`, by the antiderivative
`s√(R² − s²) + R² arcsin(s/R)`. -/
private lemma aux_div_seg_integral {R c : ℝ} (hR : 0 < R) (hc1 : -R ≤ c) (hc2 : c ≤ R) :
    ∫ s in c..R, 2 * √(R ^ 2 - s ^ 2) = segArea R c := by
  have hderiv : ∀ s ∈ Ioo c R, HasDerivAt
      (fun s => s * √(R ^ 2 - s ^ 2) + R ^ 2 * arcsin (s / R)) (2 * √(R ^ 2 - s ^ 2)) s := by
    intro s hs
    have hpos : 0 < R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hq := Real.sqrt_pos.2 hpos
    have hq2 : √(R ^ 2 - s ^ 2) ^ 2 = R ^ 2 - s ^ 2 := Real.sq_sqrt hpos.le
    have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp s
      ((hasDerivAt_const s (R ^ 2)).sub (hasDerivAt_pow 2 s))
    have hsR : √(1 - (s / R) ^ 2) = √(R ^ 2 - s ^ 2) / R := by
      rw [show 1 - (s / R) ^ 2 = (R ^ 2 - s ^ 2) / R ^ 2 by field_simp, Real.sqrt_div hpos.le,
        Real.sqrt_sq hR.le]
    have hne1 : s / R ≠ -1 := by
      intro h; rw [div_eq_iff hR.ne'] at h; nlinarith [hs.1]
    have hne2 : s / R ≠ 1 := by
      intro h; rw [div_eq_iff hR.ne'] at h; nlinarith [hs.2]
    have h2 := (Real.hasDerivAt_arcsin hne1 hne2).comp s ((hasDerivAt_id s).div_const R)
    have := ((hasDerivAt_id s).mul h1).add (h2.const_mul (R ^ 2))
    convert this using 1
    · funext x; rfl
    rw [hsR]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, Function.comp_apply, Pi.sub_apply]
    generalize √(R ^ 2 - s ^ 2) = q at *
    have hR0 := hR.ne'
    have hq0 := hq.ne'
    have key : s * (1 / (2 * q) * (0 - 2 * s)) + R ^ 2 * (1 / (q / R) * (1 / R)) =
        (R ^ 2 - s ^ 2) / q := by
      field_simp
      ring
    rw [add_assoc, key, ← hq2, pow_two, mul_div_assoc, div_self hq0, mul_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc2
    (Continuous.continuousOn (by fun_prop)) hderiv
    ((by fun_prop : Continuous fun s => 2 * √(R ^ 2 - s ^ 2)).intervalIntegrable _ _)]
  rw [div_self hR.ne', arcsin_one, segArea, arccos_eq_pi_div_two_sub_arcsin, sub_self,
    Real.sqrt_zero]
  ring

/-- `segArea R h = 0` for `h ≥ R`: the clamps of `arccos` and `√`. -/
private lemma aux_div_segArea_of_ge {R h : ℝ} (hR : 0 ≤ R) (hh : R ≤ h) : segArea R h = 0 := by
  unfold segArea
  have h2 : √(R ^ 2 - h ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by nlinarith)
  rcases hR.lt_or_eq with hR' | rfl
  · rw [h2, Real.arccos_eq_zero.2 ((one_le_div hR').2 hh)]; ring
  · rw [h2]; ring

/-- `segArea R h = πR²` for `h ≤ −R`: the full disc. -/
private lemma aux_div_segArea_of_le {R h : ℝ} (hR : 0 ≤ R) (hh : h ≤ -R) :
    segArea R h = segArea R (-R) := by
  unfold segArea
  have h2 : √(R ^ 2 - h ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by nlinarith)
  have h3 : √(R ^ 2 - (-R) ^ 2) = 0 := by simp
  rcases hR.lt_or_eq with hR' | rfl
  · rw [h2, h3, Real.arccos_eq_pi.2 ((div_le_iff₀ hR').2 (by linarith)),
      neg_div, div_self hR'.ne', Real.arccos_neg_one]
    ring
  · rw [h2, h3]; ring

/-- The slice of `{y ∈ ℝ² : |y|² ≤ R², y₀ ∈ I}` at height `s`: the interval of half-length
`√(R² − s²)` when `|s| ≤ R` and `s ∈ I`, else empty. -/
private lemma aux_div_slice2 {R : ℝ} (hR : 0 ≤ R) (I : Set ℝ) (s : ℝ) :
    volume (Prod.mk s ⁻¹' ((splitEquiv aux_div_f0 (ne_zero_of_norm_eq_one aux_div_f0_norm)) ⁻¹'
      {y : E 2 | ‖y‖ ^ 2 ≤ R ^ 2 ∧ y 0 ∈ I})) =
    (Icc (-R) R ∩ I).indicator (fun s => ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2))) s := by
  have hmem : ∀ z : (ℝ ∙ aux_div_f0)ᗮ,
      z ∈ Prod.mk s ⁻¹' ((splitEquiv aux_div_f0 (ne_zero_of_norm_eq_one aux_div_f0_norm)) ⁻¹'
        {y : E 2 | ‖y‖ ^ 2 ≤ R ^ 2 ∧ y 0 ∈ I}) ↔ s ^ 2 + ‖z‖ ^ 2 ≤ R ^ 2 ∧ s ∈ I := by
    intro z
    simp only [mem_preimage, splitEquiv_apply, mem_ofPred_eq]
    rw [aux_div_f0_norm_sq, aux_div_f0_coord]
  by_cases hs : s ∈ Icc (-R) R ∩ I
  · rw [indicator_of_mem hs]
    have hR2 : 0 ≤ R ^ 2 - s ^ 2 := by nlinarith [hs.1.1, hs.1.2]
    have : Prod.mk s ⁻¹' ((splitEquiv aux_div_f0 (ne_zero_of_norm_eq_one aux_div_f0_norm)) ⁻¹'
        {y : E 2 | ‖y‖ ^ 2 ≤ R ^ 2 ∧ y 0 ∈ I}) =
        closedBall (0 : (ℝ ∙ aux_div_f0)ᗮ) (√(R ^ 2 - s ^ 2)) := by
      ext z
      rw [hmem, mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hR2]
      constructor
      · rintro ⟨h1, -⟩; linarith
      · intro h; exact ⟨by linarith, hs.2⟩
    rw [this, aux_div_ball1 (Real.sqrt_nonneg _)]
  · rw [indicator_of_notMem hs]
    have : Prod.mk s ⁻¹' ((splitEquiv aux_div_f0 (ne_zero_of_norm_eq_one aux_div_f0_norm)) ⁻¹'
        {y : E 2 | ‖y‖ ^ 2 ≤ R ^ 2 ∧ y 0 ∈ I}) = ∅ := by
      ext z
      rw [hmem]
      simp only [mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      apply hs
      have hz := sq_nonneg ‖z‖
      refine ⟨⟨?_, ?_⟩, h2⟩ <;> nlinarith
    rw [this, measure_empty]

/-- **The area of a circular segment of `ℝ²`**: `{y : |y|² ≤ R2, y₀ ≥ h}` (or `y₀ > h`) has
area `segArea √R2 h`; for `R2 < 0` both sides vanish. -/
private lemma aux_div_seg2 (R2 : ℝ) {h : ℝ} {I : Set ℝ} (hI : I = Ici h ∨ I = Ioi h) :
    (volume {y : E 2 | ‖y‖ ^ 2 ≤ R2 ∧ y 0 ∈ I}).toReal = segArea (√R2) h := by
  have hImeas : MeasurableSet I := by rcases hI with rfl | rfl <;> measurability
  rcases lt_or_ge R2 0 with hneg | hR2
  · have h0 : {y : E 2 | ‖y‖ ^ 2 ≤ R2 ∧ y 0 ∈ I} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h; nlinarith [sq_nonneg ‖y‖]
    rw [h0, measure_empty, ENNReal.toReal_zero, Real.sqrt_eq_zero'.2 hneg.le]
    unfold segArea
    rw [Real.sqrt_eq_zero'.2 (by nlinarith)]
    ring
  set R := √R2 with hRdef
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hRR : R ^ 2 = R2 := Real.sq_sqrt hR2
  set η := aux_div_f0
  have hη0 := ne_zero_of_norm_eq_one aux_div_f0_norm
  set T : Set (E 2) := {y : E 2 | ‖y‖ ^ 2 ≤ R2 ∧ y 0 ∈ I} with hTdef
  have hT : MeasurableSet T :=
    (measurableSet_le (measurable_norm.pow_const 2) measurable_const).inter
      (hImeas.preimage (by fun_prop))
  have hP : MeasurableSet ((splitEquiv η hη0) ⁻¹' T) :=
    hT.preimage (splitEquiv η hη0).continuous.measurable
  have h1 : volume T = ∫⁻ s in Icc (-R) R ∩ I, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) := by
    rw [← (measurePreserving_splitEquiv aux_div_f0_norm).measure_preimage hT.nullMeasurableSet,
      Measure.prod_apply hP, ← lintegral_indicator (measurableSet_Icc.inter hImeas)]
    refine lintegral_congr fun s => ?_
    rw [← aux_div_slice2 hR I s, hTdef, hRR]
  -- the half-line `I` may be open or closed: the integral is over `Icc (max h (−R)) R` either way
  have h2 : ∫⁻ s in Icc (-R) R ∩ I, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) =
      ∫⁻ s in Icc (max h (-R)) R, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) := by
    have hcl : Icc (-R) R ∩ Ici h = Icc (max h (-R)) R := by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]; tauto
    rcases hI with rfl | rfl
    · rw [hcl]
    · rw [Measure.restrict_congr_set (ae_eq_set_inter (ae_eq_refl _) Ioi_ae_eq_Ici), hcl]
  rw [h1, h2]
  set c := max h (-R)
  have hc1 : -R ≤ c := le_max_right _ _
  by_cases hcR : c ≤ R
  · have hnn : ∀ s ∈ Icc c R, 0 ≤ 2 * √(R ^ 2 - s ^ 2) := fun s _ => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun s : ℝ => 2 * √(R ^ 2 - s ^ 2)).integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcR]
    rcases hR.lt_or_eq with hRpos | hR0
    · rw [aux_div_seg_integral hRpos hc1 hcR, ENNReal.toReal_ofReal]
      · rcases le_total (-R) h with hh | hh
        · rw [show c = h from max_eq_left hh]
        · rw [show c = -R from max_eq_right hh, aux_div_segArea_of_le hR hh]
      · rw [← aux_div_seg_integral hRpos hc1 hcR]
        exact intervalIntegral.integral_nonneg hcR fun s hs => hnn s hs
    · -- `R = 0`: the segment is a point
      rw [← hR0] at hcR hc1 ⊢
      have hc0 : c = 0 := le_antisymm hcR (by linarith)
      rw [hc0, intervalIntegral.integral_same, ENNReal.toReal_ofReal le_rfl]
      unfold segArea
      rw [Real.sqrt_eq_zero'.2 (by nlinarith)]
      ring
  · rw [Icc_eq_empty hcR, Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero]
    have hh : R < h := by
      by_contra hh; push Not at hh
      exact hcR (max_le hh (by linarith))
    rw [aux_div_segArea_of_ge hR hh.le]

/-! ### The area of a flat face, in its plane `η^⊥` -/

/-- **The area of a circular segment of the plane `η^⊥`**, for unit vectors `η ⊥ m`, both
orthogonal to `e₂`: `{p ∈ η^⊥ : |p|² ≤ R2, ⟨p, m⟩ ∈ I}` has area `segArea √R2 h` for
`I = [h, ∞)` or `(h, ∞)`. The orthonormal pair `(m, e₂)` of `η^⊥` carries it isometrically to
`ℝ²`, where `aux_div_seg2` slices it. -/
private lemma aux_div_segW {η m : E 3} (hη : ‖η‖ = 1) (hm : ‖m‖ = 1) (hηm : ⟪η, m⟫ = 0)
    (hη2 : ⟪η, e3 2⟫ = 0) (hm2 : ⟪m, e3 2⟫ = 0) (R2 : ℝ) {h : ℝ} {I : Set ℝ}
    (hI : I = Ici h ∨ I = Ioi h) :
    (volume {p : (ℝ ∙ η)ᗮ | ‖p‖ ^ 2 ≤ R2 ∧ ⟪(p : E 3), m⟫ ∈ I}).toReal = segArea (√R2) h := by
  have hImeas : MeasurableSet I := by rcases hI with rfl | rfl <;> measurability
  have hmW : m ∈ (ℝ ∙ η)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hηm
  have he2W : e3 2 ∈ (ℝ ∙ η)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hη2
  set v : Fin 2 → (ℝ ∙ η)ᗮ := ![⟨m, hmW⟩, ⟨e3 2, he2W⟩] with hvdef
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hvdef, Submodule.coe_inner, hm, norm_e3, hm2, real_inner_comm]
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = 2 := by
    have := finrank_orthogonal_singleton (d := 3) (by norm_num) (ne_zero_of_norm_eq_one hη)
    simpa using this
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (ℝ ∙ η)ᗮ := by rw [Fintype.card_fin, hfr]
  set b : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ η)ᗮ := OrthonormalBasis.mk hv (by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank hv hcard, Module.Basis.span_eq]) with hbdef
  have hb0 : b 0 = ⟨m, hmW⟩ := by simp [hbdef, hvdef]
  have hcoord : ∀ p : (ℝ ∙ η)ᗮ, ⟪(p : E 3), m⟫ = b.repr p 0 := by
    intro p
    have := b.repr.inner_map_map p (b 0)
    rw [b.repr_self, EuclideanSpace.inner_single_right, conj_trivial, one_mul, hb0,
      Submodule.coe_inner] at this
    exact this.symm
  have hset : {p : (ℝ ∙ η)ᗮ | ‖p‖ ^ 2 ≤ R2 ∧ ⟪(p : E 3), m⟫ ∈ I} =
      b.repr ⁻¹' {y : E 2 | ‖y‖ ^ 2 ≤ R2 ∧ y 0 ∈ I} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, LinearIsometryEquiv.norm_map, hcoord]
  have hT : MeasurableSet {y : E 2 | ‖y‖ ^ 2 ≤ R2 ∧ y 0 ∈ I} :=
    (measurableSet_le (measurable_norm.pow_const 2) measurable_const).inter
      (hImeas.preimage (by fun_prop))
  rw [hset, b.repr.measurePreserving.measure_preimage hT.nullMeasurableSet, aux_div_seg2 R2 hI]

/-! ### The cone from the origin over a flat face -/

/-- The cone from the origin over the part `G ∩ {⟨w, η⟩ = ℓ}` of a plane (`ℓ > 0`, `η` a unit
vector), as `{x : 0 < ⟨x, η⟩ ≤ ℓ, (ℓ/⟨x, η⟩) x ∈ G}`: it is `coneSet 0 η ℓ S 1` for
`S = {p ∈ η^⊥ : ℓ η + p ∈ G}`. -/
private lemma aux_div_cone_eq {η : E 3} (hη : ‖η‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (G : Set (E 3)) :
    {x : E 3 | 0 < ⟪x, η⟫ ∧ ⟪x, η⟫ ≤ ℓ ∧ (ℓ / ⟪x, η⟫) • x ∈ G} =
      coneSet 0 η ℓ {p : (ℝ ∙ η)ᗮ | ℓ • η + (p : E 3) ∈ G} (fun _ => 1) := by
  have hηη : ⟪η, η⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hη]; norm_num
  ext x
  simp only [mem_ofPred_eq, coneSet, zero_add]
  constructor
  · rintro ⟨h0, hℓ', hG⟩
    have hp : (ℓ / ⟪x, η⟫) • x - ℓ • η ∈ (ℝ ∙ η)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right, hηη, real_inner_comm x η,
        div_mul_cancel₀ _ h0.ne']
      ring
    refine ⟨⟨_, hp⟩, ?_, ⟪x, η⟫ / ℓ, div_pos h0 hℓ, (div_le_one hℓ).2 hℓ', ?_⟩
    · change ℓ • η + ((ℓ / ⟪x, η⟫) • x - ℓ • η) ∈ G
      rwa [add_sub_cancel]
    · change x = (⟪x, η⟫ / ℓ) • (ℓ • η + ((ℓ / ⟪x, η⟫) • x - ℓ • η))
      rw [add_sub_cancel, smul_smul, show ⟪x, η⟫ / ℓ * (ℓ / ⟪x, η⟫) = 1 by field_simp, one_smul]
  · rintro ⟨p, hp, s, hs0, hs1, rfl⟩
    have hpη : ⟪(p : E 3), η⟫ = 0 := by
      rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 p.2
    have hin : ⟪s • (ℓ • η + (p : E 3)), η⟫ = s * ℓ := by
      rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hηη, hpη]; ring
    refine ⟨by rw [hin]; positivity, by rw [hin]; nlinarith, ?_⟩
    rw [hin, smul_smul, show ℓ / (s * ℓ) * s = 1 by field_simp, one_smul]
    exact hp

/-- **The volume of the cone over a flat face**: `⅓ · ℓ · area` (`volume_coneSet` with `r ≡ 1`). -/
private lemma aux_div_cone_vol {η : E 3} (hη : ‖η‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) {G : Set (E 3)}
    (hG : MeasurableSet G) :
    (volume {x : E 3 | 0 < ⟪x, η⟫ ∧ ⟪x, η⟫ ≤ ℓ ∧ (ℓ / ⟪x, η⟫) • x ∈ G}).toReal =
      ℓ / 3 * (volume {p : (ℝ ∙ η)ᗮ | ℓ • η + (p : E 3) ∈ G}).toReal := by
  have hS : MeasurableSet {p : (ℝ ∙ η)ᗮ | ℓ • η + (p : E 3) ∈ G} :=
    hG.preimage (continuous_const.add continuous_subtype_val).measurable
  rw [aux_div_cone_eq hη hℓ G, ← measureReal_def, volume_coneSet (by norm_num) 0 hη hℓ hS
    measurable_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl)]
  simp [measureReal_def]

/-! ### The two flat faces and their segments -/

/-- The first face, seen from its plane `{⟨w, e₀⟩ = t}`: `{w : ‖w‖ ≤ ρ, ⟨w, n_θ⟩ ≥ t′}`. -/
private def aux_div_F (ρ t' θ : ℝ) : Set (E 3) := {w | ‖w‖ ≤ ρ ∧ t' ≤ ⟪w, nTheta θ⟫}

/-- The second face, seen from its plane `{⟨w, n_θ⟩ = t′}`, with the edge shared with the first
face removed: `{w : ‖w‖ ≤ ρ, t ≤ w₀, t/w₀ < 1}`, which is `{w₀ > t}` for `t > 0` and `{w₀ ≥ 0}`
for `t = 0`. -/
private def aux_div_F' (ρ t : ℝ) : Set (E 3) := {w | ‖w‖ ≤ ρ ∧ t ≤ w 0 ∧ t / w 0 < 1}

private lemma aux_div_measurable_inner (η : E 3) : Measurable fun w : E 3 => ⟪w, η⟫ :=
  (continuous_id.inner continuous_const).measurable

private lemma aux_div_measurable_coord (i : Fin 3) : Measurable fun w : E 3 => w i :=
  (by fun_prop : Continuous fun w : E 3 => w i).measurable

private lemma aux_div_F_meas (ρ t' θ : ℝ) : MeasurableSet (aux_div_F ρ t' θ) := by
  unfold aux_div_F
  rw [ofPred_and]
  exact (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le measurable_const (aux_div_measurable_inner _))

private lemma aux_div_F'_meas (ρ t : ℝ) : MeasurableSet (aux_div_F' ρ t) := by
  unfold aux_div_F'
  rw [ofPred_and, ofPred_and]
  exact (measurableSet_le measurable_norm measurable_const).inter
    ((measurableSet_le measurable_const (aux_div_measurable_coord 0)).inter
      (measurableSet_lt (measurable_const.div (aux_div_measurable_coord 0)) measurable_const))

/-- The half-line `{s : t ≤ s, t/s < 1}`: `(t, ∞)` for `t > 0`, `[0, ∞)` for `t = 0`. -/
private lemma aux_div_J_eq {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    (t ≤ s ∧ t / s < 1) ↔ s ∈ (if t = 0 then Ici (0 : ℝ) else Ioi t) := by
  split_ifs with h0
  · subst h0
    simp
  · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    simp only [mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1.lt_or_eq with h1 | rfl
      · exact h1
      · rw [div_self ht'.ne'] at h2; exact absurd h2 (lt_irrefl _)
    · intro h
      exact ⟨h.le, (div_lt_one (ht'.trans h)).2 h⟩

private lemma aux_div_norm_sq' {η : E 3} (hη : ‖η‖ = 1) (s : ℝ) (y : (ℝ ∙ η)ᗮ) :
    ‖s • η + (y : E 3)‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  have hy : ⟪η, (y : E 3)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  rw [norm_add_sq_real, norm_smul, real_inner_smul_left, hy, hη, Real.norm_eq_abs,
    Submodule.norm_coe]
  rw [mul_one, mul_zero, mul_zero, add_zero, sq_abs]

private lemma aux_div_e30_coord (s : ℝ) (y : (ℝ ∙ e3 0)ᗮ) : (s • e3 0 + (y : E 3)) 0 = s :=
  aux_div_coord 0 s y

/-- The first face in its plane: the segment `{p ∈ e₀^⊥ : |p|² ≤ ρ² − t²,
⟨p, e₁⟩ ≥ (t′ − t cos θ)/sin θ}`. -/
private lemma aux_div_SF_eq {ρ t t' θ : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 < Real.sin θ) :
    {p : (ℝ ∙ e3 0)ᗮ | t • e3 0 + (p : E 3) ∈ aux_div_F ρ t' θ} =
      {p : (ℝ ∙ e3 0)ᗮ | ‖p‖ ^ 2 ≤ ρ ^ 2 - t ^ 2 ∧
        ⟪(p : E 3), e3 1⟫ ∈ Ici ((t' - t * Real.cos θ) / Real.sin θ)} := by
  ext p
  have h0 := aux_div_e30_coord t p
  have h1 : (t • e3 0 + (p : E 3)) 1 = (p : E 3) 1 := by simp [e3]
  have hn := aux_div_norm_sq' (norm_e3 0) t p
  simp only [aux_div_F, mem_ofPred_eq, mem_Ici, inner_nTheta, h0, h1, inner_e3]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hρ two_ne_zero, hn, div_le_iff₀ hθ]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩

/-- `m′ = sin θ e₀ − cos θ e₁`, the unit vector of the plane `n_θ^⊥` orthogonal to `e₂`. -/
private def aux_div_m' (θ : ℝ) : E 3 := Real.sin θ • e3 0 - Real.cos θ • e3 1

private lemma aux_div_inner_m' (w : E 3) (θ : ℝ) :
    ⟪w, aux_div_m' θ⟫ = Real.sin θ * w 0 - Real.cos θ * w 1 := by
  simp [aux_div_m', inner_sub_right, real_inner_smul_right, inner_e3]

private lemma aux_div_m'_apply_zero (θ : ℝ) : aux_div_m' θ 0 = Real.sin θ := by
  simp [aux_div_m', e3]

private lemma aux_div_m'_apply_one (θ : ℝ) : aux_div_m' θ 1 = -Real.cos θ := by
  simp [aux_div_m', e3]

private lemma aux_div_m'_norm (θ : ℝ) : ‖aux_div_m' θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, aux_div_inner_m', aux_div_m'_apply_zero, aux_div_m'_apply_one]
  rw [show Real.sin θ * Real.sin θ - Real.cos θ * -Real.cos θ = 1 by
    nlinarith [Real.cos_sq_add_sin_sq θ], Real.sqrt_one]

/-- The second face in its plane: the segment `{p ∈ n_θ^⊥ : |p|² ≤ ρ² − t′²,
⟨p, m′⟩ ∈ I}`, `I = ((t − t′ cos θ)/sin θ, ∞)` for `t > 0` and `[(t − t′ cos θ)/sin θ, ∞)` for
`t = 0`. -/
private lemma aux_div_SF'_eq {ρ t t' θ : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hθ : 0 < Real.sin θ) :
    {p : (ℝ ∙ nTheta θ)ᗮ | t' • nTheta θ + (p : E 3) ∈ aux_div_F' ρ t} =
      {p : (ℝ ∙ nTheta θ)ᗮ | ‖p‖ ^ 2 ≤ ρ ^ 2 - t' ^ 2 ∧ ⟪(p : E 3), aux_div_m' θ⟫ ∈
        (if t = 0 then Ici ((t - t' * Real.cos θ) / Real.sin θ)
          else Ioi ((t - t' * Real.cos θ) / Real.sin θ))} := by
  ext p
  have horth : Real.cos θ * (p : E 3) 0 + Real.sin θ * (p : E 3) 1 = 0 := by
    rw [← inner_nTheta, real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 p.2
  have hcs := Real.cos_sq_add_sin_sq θ
  have hp0 : (p : E 3) 0 = Real.sin θ * ⟪(p : E 3), aux_div_m' θ⟫ := by
    rw [aux_div_inner_m']
    linear_combination (Real.cos θ) * horth - ((p : E 3) 0) * hcs
  have h0 : (t' • nTheta θ + (p : E 3)) 0 = t' * Real.cos θ + (p : E 3) 0 := by
    simp [nTheta_apply_zero]
  have hn := aux_div_norm_sq' (norm_nTheta θ) t' p
  simp only [aux_div_F', mem_ofPred_eq, h0]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hρ two_ne_zero, hn, aux_div_J_eq ht, hp0]
  refine and_congr (by constructor <;> intro h <;> linarith) ?_
  split_ifs with h00
  · subst h00
    simp only [mem_Ici, zero_sub, div_le_iff₀ hθ]
    constructor <;> intro h <;> linarith
  · simp only [mem_Ioi, div_lt_iff₀ hθ]
    constructor <;> intro h <;> linarith

/-! ### Rays through the body and through the two cones -/

/-- `K = B_ρ ∩ H ∩ H′`, the set whose volume is `v2part`. -/
private def aux_div_K (ρ t t' θ : ℝ) : Set (E 3) :=
  closedBall (0 : E 3) ρ ∩ {w | t ≤ w 0} ∩ {w | t' ≤ Real.cos θ * w 0 + Real.sin θ * w 1}

/-- The cone from the origin over the first face. -/
private def aux_div_C (ρ t t' θ : ℝ) : Set (E 3) :=
  {x | 0 < ⟪x, e3 0⟫ ∧ ⟪x, e3 0⟫ ≤ t ∧ (t / ⟪x, e3 0⟫) • x ∈ aux_div_F ρ t' θ}

/-- The cone from the origin over the second face. -/
private def aux_div_C' (ρ t t' θ : ℝ) : Set (E 3) :=
  {x | 0 < ⟪x, nTheta θ⟫ ∧ ⟪x, nTheta θ⟫ ≤ t' ∧ (t' / ⟪x, nTheta θ⟫) • x ∈ aux_div_F' ρ t}

/-- The directions of `Σ₁` whose ray enters `K` through the first face (ties included):
`t′/⟨u, n_θ⟩ ≤ t/⟨u, e₀⟩`. -/
private def aux_div_A (ρ t t' θ : ℝ) : Set Sph :=
  {u | t / ρ ≤ (u : E 3) 0 ∧ t' / ρ ≤ ⟪(u : E 3), nTheta θ⟫ ∧
    t' / ⟪(u : E 3), nTheta θ⟫ ≤ t / (u : E 3) 0}

/-- The directions of `Σ₁` whose ray enters `K` through the second face:
`t/⟨u, e₀⟩ < t′/⟨u, n_θ⟩`. -/
private def aux_div_B (ρ t t' θ : ℝ) : Set Sph :=
  {u | t / ρ ≤ (u : E 3) 0 ∧ t' / ρ ≤ ⟪(u : E 3), nTheta θ⟫ ∧
    t / (u : E 3) 0 < t' / ⟪(u : E 3), nTheta θ⟫}

private lemma aux_div_mem_Sigma {ρ t t' θ : ℝ} (u : Sph) :
    u ∈ capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ) ↔
      t / ρ ≤ (u : E 3) 0 ∧ t' / ρ ≤ ⟪(u : E 3), nTheta θ⟫ := by
  simp only [capT, mem_inter_iff, mem_ofPred_eq, inner_e3]

private lemma aux_div_Sigma_meas (ρ t t' θ : ℝ) :
    MeasurableSet (capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)) :=
  (measurableSet_capT _ _).inter (measurableSet_capT _ _)

private lemma aux_div_sph_coord (i : Fin 3) : Measurable fun u : Sph => (u : E 3) i :=
  (aux_div_measurable_coord i).comp measurable_subtype_coe

private lemma aux_div_sph_inner (η : E 3) : Measurable fun u : Sph => ⟪(u : E 3), η⟫ :=
  (aux_div_measurable_inner η).comp measurable_subtype_coe

private lemma aux_div_A_meas (ρ t t' θ : ℝ) : MeasurableSet (aux_div_A ρ t t' θ) := by
  unfold aux_div_A
  rw [ofPred_and, ofPred_and]
  exact (measurableSet_le measurable_const (aux_div_sph_coord 0)).inter
    ((measurableSet_le measurable_const (aux_div_sph_inner _)).inter
      (measurableSet_le (measurable_const.div (aux_div_sph_inner _))
        (measurable_const.div (aux_div_sph_coord 0))))

private lemma aux_div_B_meas (ρ t t' θ : ℝ) : MeasurableSet (aux_div_B ρ t t' θ) := by
  unfold aux_div_B
  rw [ofPred_and, ofPred_and]
  exact (measurableSet_le measurable_const (aux_div_sph_coord 0)).inter
    ((measurableSet_le measurable_const (aux_div_sph_inner _)).inter
      (measurableSet_lt (measurable_const.div (aux_div_sph_coord 0))
        (measurable_const.div (aux_div_sph_inner _))))

private lemma aux_div_K_meas (ρ t t' θ : ℝ) : MeasurableSet (aux_div_K ρ t t' θ) :=
  (measurableSet_closedBall.inter
    (measurableSet_le measurable_const (aux_div_measurable_coord 0))).inter
    (measurableSet_le measurable_const
      ((measurable_const.mul (aux_div_measurable_coord 0)).add
        (measurable_const.mul (aux_div_measurable_coord 1))))

private lemma aux_div_C_meas (ρ t t' θ : ℝ) : MeasurableSet (aux_div_C ρ t t' θ) := by
  unfold aux_div_C
  rw [ofPred_and, ofPred_and]
  exact (measurableSet_lt measurable_const (aux_div_measurable_inner _)).inter
    ((measurableSet_le (aux_div_measurable_inner _) measurable_const).inter
      ((aux_div_F_meas ρ t' θ).preimage
        ((measurable_const.div (aux_div_measurable_inner _)).smul measurable_id)))

private lemma aux_div_C'_meas (ρ t t' θ : ℝ) : MeasurableSet (aux_div_C' ρ t t' θ) := by
  unfold aux_div_C'
  rw [ofPred_and, ofPred_and]
  exact (measurableSet_lt measurable_const (aux_div_measurable_inner _)).inter
    ((measurableSet_le (aux_div_measurable_inner _) measurable_const).inter
      ((aux_div_F'_meas ρ t).preimage
        ((measurable_const.div (aux_div_measurable_inner _)).smul measurable_id)))

/-- The threshold on a ray: `t ≤ r a ⟺ t/a ≤ r` for `a ≥ t/ρ` (if `a = 0` then `t = 0` and both
sides hold, `t/a` being `0`). -/
private lemma aux_div_ratio {t a r ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 < ρ) (ha : t / ρ ≤ a)
    (hr : 0 < r) : t ≤ r * a ↔ t / a ≤ r := by
  have ha0 : 0 ≤ a := le_trans (div_nonneg ht hρ.le) ha
  rcases ha0.lt_or_eq with ha' | ha'
  · rw [div_le_iff₀ ha']
  · have ht0 : t = 0 := by
      have := (div_le_iff₀ hρ).1 ha; rw [← ha', zero_mul] at this; linarith
    rw [← ha', ht0]; simp [hr.le]

private lemma aux_div_ratio_le {t a ρ : ℝ} (ht : 0 ≤ t) (hρ : 0 < ρ) (ha : t / ρ ≤ a) :
    t / a ≤ ρ := by
  have ha0 : 0 ≤ a := le_trans (div_nonneg ht hρ.le) ha
  rcases ha0.lt_or_eq with ha' | ha'
  · rw [div_le_iff₀ ha', mul_comm]; exact (div_le_iff₀ hρ).1 ha
  · rw [← ha', div_zero]; exact hρ.le

private lemma aux_div_norm_smul_sphere (u : Sph) {r : ℝ} (hr : 0 < r) : ‖r • (u : E 3)‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]

/-- **The ray through a direction of `Σ₁`** meets `K` in `[max(t/⟨u, e₀⟩, t′/⟨u, n_θ⟩), ρ]`. -/
private lemma aux_div_ray_K {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t') (u : Sph)
    (hu : t / ρ ≤ (u : E 3) 0 ∧ t' / ρ ≤ ⟪(u : E 3), nTheta θ⟫) {r : ℝ} (hr : 0 < r) :
    r • (u : E 3) ∈ aux_div_K ρ t t' θ ↔
      max (t / (u : E 3) 0) (t' / ⟪(u : E 3), nTheta θ⟫) ≤ r ∧ r ≤ ρ := by
  have hb : Real.cos θ * (r * (u : E 3) 0) + Real.sin θ * (r * (u : E 3) 1) =
      r * ⟪(u : E 3), nTheta θ⟫ := by rw [inner_nTheta]; ring
  simp only [aux_div_K, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq,
    aux_div_norm_smul_sphere u hr, PiLp.smul_apply, smul_eq_mul, hb, max_le_iff,
    aux_div_ratio ht hρ hu.1 hr, aux_div_ratio ht' hρ hu.2 hr]
  tauto

/-- A ray outside `Σ₁` misses `K`. -/
private lemma aux_div_ray_K_empty {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (u : Sph) (hu : ¬ (t / ρ ≤ (u : E 3) 0 ∧ t' / ρ ≤ ⟪(u : E 3), nTheta θ⟫)) {r : ℝ}
    (hr : 0 < r) : r • (u : E 3) ∉ aux_div_K ρ t t' θ := by
  intro hmem
  have hb : Real.cos θ * (r * (u : E 3) 0) + Real.sin θ * (r * (u : E 3) 1) =
      r * ⟪(u : E 3), nTheta θ⟫ := by rw [inner_nTheta]; ring
  simp only [aux_div_K, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq,
    aux_div_norm_smul_sphere u hr, PiLp.smul_apply, smul_eq_mul, hb] at hmem
  obtain ⟨⟨h1, h2⟩, h3⟩ := hmem
  apply hu
  constructor
  · rw [div_le_iff₀ hρ]
    rcases le_or_gt 0 ((u : E 3) 0) with h | h <;> nlinarith
  · rw [div_le_iff₀ hρ]
    rcases le_or_gt 0 ⟪(u : E 3), nTheta θ⟫ with h | h <;> nlinarith

/-- **The ray through a direction of `A`** meets the first cone in `(0, t/⟨u, e₀⟩]`. -/
private lemma aux_div_ray_C {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t') (u : Sph)
    (hu : u ∈ aux_div_A ρ t t' θ) {r : ℝ} (hr : 0 < r) :
    r • (u : E 3) ∈ aux_div_C ρ t t' θ ↔ 0 ≤ r ∧ r ≤ t / (u : E 3) 0 := by
  obtain ⟨h1, h2, h3⟩ := hu
  have hin : ⟪r • (u : E 3), e3 0⟫ = r * (u : E 3) 0 := by
    rw [real_inner_smul_left, inner_e3]
  simp only [aux_div_C, mem_ofPred_eq, hin]
  rcases ht.lt_or_eq with ht0 | rfl
  · have ha : 0 < (u : E 3) 0 := lt_of_lt_of_le (div_pos ht0 hρ) h1
    have hta : (t / (r * (u : E 3) 0)) • (r • (u : E 3)) = (t / (u : E 3) 0) • (u : E 3) := by
      rw [smul_smul]; congr 1; field_simp
    rw [hta]
    have hF : (t / (u : E 3) 0) • (u : E 3) ∈ aux_div_F ρ t' θ := by
      simp only [aux_div_F, mem_ofPred_eq, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_eq_abs, abs_of_pos (div_pos ht0 ha), real_inner_smul_left]
      refine ⟨aux_div_ratio_le ht hρ h1, ?_⟩
      rcases (le_trans (div_nonneg ht' hρ.le) h2).lt_or_eq with hb | hb
      · exact (div_le_iff₀ hb).1 h3
      · rw [← hb, mul_zero]
        have := (div_le_iff₀ hρ).1 h2; rw [← hb, zero_mul] at this; exact this
    constructor
    · rintro ⟨-, h, -⟩; exact ⟨hr.le, (le_div_iff₀ ha).2 h⟩
    · rintro ⟨-, h⟩; exact ⟨mul_pos hr ha, (le_div_iff₀ ha).1 h, hF⟩
  · simp only [zero_div]
    constructor
    · rintro ⟨h, h', -⟩; exact absurd (lt_of_lt_of_le h h') (lt_irrefl _)
    · rintro ⟨-, h⟩; exact absurd (lt_of_lt_of_le hr h) (lt_irrefl _)

/-- A ray outside `A` misses the first cone. -/
private lemma aux_div_ray_C_empty {ρ t t' θ : ℝ} (hρ : 0 < ρ) (_ht : 0 ≤ t) (ht' : 0 ≤ t')
    (u : Sph) (hu : u ∉ aux_div_A ρ t t' θ) {r : ℝ} (hr : 0 < r) :
    r • (u : E 3) ∉ aux_div_C ρ t t' θ := by
  rintro ⟨h0, hle, hF⟩
  have hin : ⟪r • (u : E 3), e3 0⟫ = r * (u : E 3) 0 := by
    rw [real_inner_smul_left, inner_e3]
  rw [hin] at h0 hle hF
  have ha : 0 < (u : E 3) 0 := by
    by_contra h; push Not at h; nlinarith
  have ht0 : 0 < t := lt_of_lt_of_le h0 hle
  have hta : (t / (r * (u : E 3) 0)) • (r • (u : E 3)) = (t / (u : E 3) 0) • (u : E 3) := by
    rw [smul_smul]; congr 1; field_simp
  rw [hta] at hF
  simp only [aux_div_F, mem_ofPred_eq, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, abs_of_pos (div_pos ht0 ha), real_inner_smul_left] at hF
  obtain ⟨hF1, hF2⟩ := hF
  have hb : 0 ≤ ⟪(u : E 3), nTheta θ⟫ := by
    by_contra hb; push Not at hb
    have := mul_neg_of_pos_of_neg (div_pos ht0 ha) hb; linarith
  apply hu
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hρ, mul_comm]; exact (div_le_iff₀ ha).1 hF1
  · rw [div_le_iff₀ hρ]; nlinarith [mul_le_mul_of_nonneg_right hF1 hb]
  · rcases hb.lt_or_eq with hb' | hb'
    · exact (div_le_iff₀ hb').2 hF2
    · rw [← hb', div_zero]; exact div_nonneg ht0.le ha.le

/-- **The ray through a direction of `B`** meets the second cone in `(0, t′/⟨u, n_θ⟩]`. -/
private lemma aux_div_ray_C' {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t') (u : Sph)
    (hu : u ∈ aux_div_B ρ t t' θ) {r : ℝ} (hr : 0 < r) :
    r • (u : E 3) ∈ aux_div_C' ρ t t' θ ↔ 0 ≤ r ∧ r ≤ t' / ⟪(u : E 3), nTheta θ⟫ := by
  obtain ⟨h1, h2, h3⟩ := hu
  have ha0 : 0 ≤ (u : E 3) 0 := le_trans (div_nonneg ht hρ.le) h1
  have htb : 0 < t' / ⟪(u : E 3), nTheta θ⟫ := lt_of_le_of_lt (div_nonneg ht ha0) h3
  have hb : 0 < ⟪(u : E 3), nTheta θ⟫ := by
    by_contra hb; push Not at hb
    have := div_nonpos_of_nonneg_of_nonpos ht' hb; linarith
  have ht'0 : 0 < t' := by
    by_contra h; push Not at h
    have := div_nonpos_of_nonpos_of_nonneg h hb.le; linarith
  have hin : ⟪r • (u : E 3), nTheta θ⟫ = r * ⟪(u : E 3), nTheta θ⟫ := real_inner_smul_left _ _ _
  simp only [aux_div_C', mem_ofPred_eq, hin]
  have hta : (t' / (r * ⟪(u : E 3), nTheta θ⟫)) • (r • (u : E 3)) =
      (t' / ⟪(u : E 3), nTheta θ⟫) • (u : E 3) := by
    rw [smul_smul]; congr 1; field_simp
  rw [hta]
  have hF : (t' / ⟪(u : E 3), nTheta θ⟫) • (u : E 3) ∈ aux_div_F' ρ t := by
    simp only [aux_div_F', mem_ofPred_eq, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos htb, PiLp.smul_apply, smul_eq_mul]
    refine ⟨aux_div_ratio_le ht' hρ h2, ?_, ?_⟩
    · rcases ha0.lt_or_eq with ha | ha
      · rw [← div_le_iff₀ ha]; exact h3.le
      · rw [← ha, mul_zero]
        have := (div_le_iff₀ hρ).1 h1; rw [← ha, zero_mul] at this; exact this
    · rw [div_mul_eq_div_div, div_right_comm]
      exact (div_lt_one htb).2 h3
  constructor
  · rintro ⟨-, h, -⟩; exact ⟨hr.le, (le_div_iff₀ hb).2 h⟩
  · rintro ⟨-, h⟩; exact ⟨mul_pos hr hb, (le_div_iff₀ hb).1 h, hF⟩

/-- A ray outside `B` misses the second cone. -/
private lemma aux_div_ray_C'_empty {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (_ht' : 0 ≤ t')
    (u : Sph) (hu : u ∉ aux_div_B ρ t t' θ) {r : ℝ} (hr : 0 < r) :
    r • (u : E 3) ∉ aux_div_C' ρ t t' θ := by
  rintro ⟨h0, hle, hF⟩
  have hin : ⟪r • (u : E 3), nTheta θ⟫ = r * ⟪(u : E 3), nTheta θ⟫ := real_inner_smul_left _ _ _
  rw [hin] at h0 hle hF
  have hb : 0 < ⟪(u : E 3), nTheta θ⟫ := by
    by_contra h; push Not at h; nlinarith
  have ht'0 : 0 < t' := lt_of_lt_of_le h0 hle
  have hta : (t' / (r * ⟪(u : E 3), nTheta θ⟫)) • (r • (u : E 3)) =
      (t' / ⟪(u : E 3), nTheta θ⟫) • (u : E 3) := by
    rw [smul_smul]; congr 1; field_simp
  rw [hta] at hF
  simp only [aux_div_F', mem_ofPred_eq, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, abs_of_pos (div_pos ht'0 hb), PiLp.smul_apply, smul_eq_mul] at hF
  obtain ⟨hF1, hF2, hF3⟩ := hF
  rw [div_mul_eq_div_div, div_right_comm, div_lt_one (div_pos ht'0 hb)] at hF3
  have ha : 0 ≤ (u : E 3) 0 := by
    by_contra ha; push Not at ha
    have := mul_neg_of_pos_of_neg (div_pos ht'0 hb) ha; linarith
  apply hu
  refine ⟨?_, ?_, hF3⟩
  · rw [div_le_iff₀ hρ]; nlinarith [mul_le_mul_of_nonneg_right hF1 ha]
  · rw [div_le_iff₀ hρ, mul_comm]; exact (div_le_iff₀ hb).1 hF1

/-! ### The polar identity `vol K + vol C + vol C′ = ⅓ ρ³ σ(Σ₁)` -/

/-- The inner integral for `K`: `⅓(ρ³ − m(u)³)` on `Σ₁`. -/
private def aux_div_gK (ρ t t' θ : ℝ) : Sph → ℝ≥0∞ :=
  (capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)).indicator fun u =>
    ENNReal.ofReal ((ρ ^ 3 - max (t / (u : E 3) 0) (t' / ⟪(u : E 3), nTheta θ⟫) ^ 3) / 3)

/-- The inner integral for the first cone: `⅓(t/⟨u, e₀⟩)³` on `A`. -/
private def aux_div_gC (ρ t t' θ : ℝ) : Sph → ℝ≥0∞ :=
  (aux_div_A ρ t t' θ).indicator fun u => ENNReal.ofReal (((t / (u : E 3) 0) ^ 3 - 0 ^ 3) / 3)

/-- The inner integral for the second cone: `⅓(t′/⟨u, n_θ⟩)³` on `B`. -/
private def aux_div_gC' (ρ t t' θ : ℝ) : Sph → ℝ≥0∞ :=
  (aux_div_B ρ t t' θ).indicator fun u =>
    ENNReal.ofReal (((t' / ⟪(u : E 3), nTheta θ⟫) ^ 3 - 0 ^ 3) / 3)

private lemma aux_div_gK_meas (ρ t t' θ : ℝ) : Measurable (aux_div_gK ρ t t' θ) :=
  Measurable.indicator
    ((((measurable_const.sub (((measurable_const.div (aux_div_sph_coord 0)).max
      (measurable_const.div (aux_div_sph_inner _))).pow_const 3)).div_const 3)).ennreal_ofReal)
    (aux_div_Sigma_meas ρ t t' θ)

private lemma aux_div_gC_meas (ρ t t' θ : ℝ) : Measurable (aux_div_gC ρ t t' θ) :=
  Measurable.indicator
    (((((measurable_const.div (aux_div_sph_coord 0)).pow_const 3).sub measurable_const).div_const
      3).ennreal_ofReal) (aux_div_A_meas ρ t t' θ)

private lemma aux_div_gC'_meas (ρ t t' θ : ℝ) : Measurable (aux_div_gC' ρ t t' θ) :=
  Measurable.indicator
    (((((measurable_const.div (aux_div_sph_inner _)).pow_const 3).sub measurable_const).div_const
      3).ennreal_ofReal) (aux_div_B_meas ρ t t' θ)

private lemma aux_div_vol_K {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    volume (aux_div_K ρ t t' θ) =
      ∫⁻ u, aux_div_gK ρ t t' θ u ∂((volume : Measure (E 3)).toSphere) := by
  rw [aux_div_polar (aux_div_K_meas ρ t t' θ)]
  refine lintegral_congr fun u => ?_
  unfold aux_div_gK
  by_cases hu : u ∈ capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)
  · rw [indicator_of_mem hu]
    have hu' := (aux_div_mem_Sigma u).1 hu
    have ha0 : 0 ≤ (u : E 3) 0 := le_trans (div_nonneg ht hρ.le) hu'.1
    have hb0 : 0 ≤ ⟪(u : E 3), nTheta θ⟫ := le_trans (div_nonneg ht' hρ.le) hu'.2
    exact aux_div_ray_Icc (le_max_of_le_left (div_nonneg ht ha0))
      (max_le (aux_div_ratio_le ht hρ hu'.1) (aux_div_ratio_le ht' hρ hu'.2))
      (fun r hr => aux_div_ray_K hρ ht ht' u hu' hr)
  · rw [indicator_of_notMem hu]
    exact aux_div_ray_empty fun r hr =>
      aux_div_ray_K_empty hρ ht ht' u (fun h => hu ((aux_div_mem_Sigma u).2 h)) hr

private lemma aux_div_vol_C {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    volume (aux_div_C ρ t t' θ) =
      ∫⁻ u, aux_div_gC ρ t t' θ u ∂((volume : Measure (E 3)).toSphere) := by
  rw [aux_div_polar (aux_div_C_meas ρ t t' θ)]
  refine lintegral_congr fun u => ?_
  unfold aux_div_gC
  by_cases hu : u ∈ aux_div_A ρ t t' θ
  · rw [indicator_of_mem hu]
    have ha0 : 0 ≤ (u : E 3) 0 := le_trans (div_nonneg ht hρ.le) hu.1
    exact aux_div_ray_Icc le_rfl (div_nonneg ht ha0) (fun r hr => aux_div_ray_C hρ ht ht' u hu hr)
  · rw [indicator_of_notMem hu]
    exact aux_div_ray_empty fun r hr => aux_div_ray_C_empty hρ ht ht' u hu hr

private lemma aux_div_vol_C' {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    volume (aux_div_C' ρ t t' θ) =
      ∫⁻ u, aux_div_gC' ρ t t' θ u ∂((volume : Measure (E 3)).toSphere) := by
  rw [aux_div_polar (aux_div_C'_meas ρ t t' θ)]
  refine lintegral_congr fun u => ?_
  unfold aux_div_gC'
  by_cases hu : u ∈ aux_div_B ρ t t' θ
  · rw [indicator_of_mem hu]
    have hb0 : 0 ≤ ⟪(u : E 3), nTheta θ⟫ := le_trans (div_nonneg ht' hρ.le) hu.2.1
    exact aux_div_ray_Icc le_rfl (div_nonneg ht' hb0)
      (fun r hr => aux_div_ray_C' hρ ht ht' u hu hr)
  · rw [indicator_of_notMem hu]
    exact aux_div_ray_empty fun r hr => aux_div_ray_C'_empty hρ ht ht' u hu hr

/-- **The polar identity**: `vol K + vol C + vol C′ = ⅓ ρ³ σ(Σ₁)`, from the pointwise identity
of the inner integrals on `Σ₁ = A ⊔ B`. -/
private lemma aux_div_sum {ρ t t' θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    volume (aux_div_K ρ t t' θ) + volume (aux_div_C ρ t t' θ) + volume (aux_div_C' ρ t t' θ) =
      ENNReal.ofReal (ρ ^ 3 / 3) *
        (volume : Measure (E 3)).toSphere (capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)) := by
  have h2 : Measurable fun u => aux_div_gK ρ t t' θ u + aux_div_gC ρ t t' θ u :=
    (aux_div_gK_meas ρ t t' θ).add (aux_div_gC_meas ρ t t' θ)
  rw [aux_div_vol_K hρ ht ht', aux_div_vol_C hρ ht ht', aux_div_vol_C' hρ ht ht',
    ← lintegral_add_left (aux_div_gK_meas ρ t t' θ), ← lintegral_add_left h2,
    ← lintegral_indicator_const (aux_div_Sigma_meas ρ t t' θ)]
  refine lintegral_congr fun u => ?_
  simp only [aux_div_gK, aux_div_gC, aux_div_gC']
  by_cases hu : u ∈ capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)
  · have hu' := (aux_div_mem_Sigma u).1 hu
    have ha0 : 0 ≤ (u : E 3) 0 := le_trans (div_nonneg ht hρ.le) hu'.1
    have hb0 : 0 ≤ ⟪(u : E 3), nTheta θ⟫ := le_trans (div_nonneg ht' hρ.le) hu'.2
    have hta : 0 ≤ t / (u : E 3) 0 := div_nonneg ht ha0
    have htb : 0 ≤ t' / ⟪(u : E 3), nTheta θ⟫ := div_nonneg ht' hb0
    have hta' := aux_div_ratio_le ht hρ hu'.1
    have htb' := aux_div_ratio_le ht' hρ hu'.2
    rw [indicator_of_mem hu, indicator_of_mem hu]
    by_cases hA : u ∈ aux_div_A ρ t t' θ
    · have hB : u ∉ aux_div_B ρ t t' θ := fun hB => absurd hB.2.2 (not_lt.2 hA.2.2)
      rw [indicator_of_mem hA, indicator_of_notMem hB, add_zero, max_eq_left hA.2.2,
        ← ENNReal.ofReal_add (by nlinarith [pow_le_pow_left₀ hta hta' 3])
          (by rw [zero_pow (by norm_num), sub_zero]; positivity)]
      congr 1; ring
    · have hB : u ∈ aux_div_B ρ t t' θ := ⟨hu'.1, hu'.2, lt_of_not_ge fun h => hA ⟨hu'.1, hu'.2, h⟩⟩
      rw [indicator_of_notMem hA, indicator_of_mem hB, add_zero, max_eq_right hB.2.2.le,
        ← ENNReal.ofReal_add (by nlinarith [pow_le_pow_left₀ htb htb' 3])
          (by rw [zero_pow (by norm_num), sub_zero]; positivity)]
      congr 1; ring
  · have hA : u ∉ aux_div_A ρ t t' θ := fun h => hu ((aux_div_mem_Sigma u).2 ⟨h.1, h.2.1⟩)
    have hB : u ∉ aux_div_B ρ t t' θ := fun h => hu ((aux_div_mem_Sigma u).2 ⟨h.1, h.2.1⟩)
    rw [indicator_of_notMem hu, indicator_of_notMem hu, indicator_of_notMem hA,
      indicator_of_notMem hB, add_zero, add_zero]

/-! ### The theorem -/

/-- **`lem:parts-mono` `it:pm-div` (pass-7c label) for non-negative thresholds**:
`v₂ = ⅓(ρ A₀ − t A − t′ A′)`. The paper's proof is the divergence theorem for `w ↦ w` on the
convex body `K`; this one integrates in polar coordinates about the origin, ray by ray. -/
theorem v2Closed : V2Closed := by
  intro ρ t t' θ hρ ht ht' hθ0 hθπ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsum := aux_div_sum (θ := θ) hρ ht ht'
  have hS : (volume : Measure (E 3)).toSphere (capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)) ≠
      ⊤ := measure_ne_top _ _
  have hfin : ENNReal.ofReal (ρ ^ 3 / 3) *
      (volume : Measure (E 3)).toSphere (capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
  have hK : volume (aux_div_K ρ t t' θ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_add_right (le_add_right le_rfl))
  have hC : volume (aux_div_C ρ t t' θ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_add_right (le_add_left le_rfl))
  have hC' : volume (aux_div_C' ρ t t' θ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hsum ▸ le_add_left le_rfl)
  have hreal : (volume (aux_div_K ρ t t' θ)).toReal + (volume (aux_div_C ρ t t' θ)).toReal +
      (volume (aux_div_C' ρ t t' θ)).toReal = ρ ^ 3 / 3 *
        (4 * π * (omega 3).real (capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ))) := by
    rw [← ENNReal.toReal_add hK hC, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hK, hC⟩) hC',
      hsum, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), aux_div_toSphere_eq]
  -- the first cone: `⅓ t · segArea`
  have hvC : (volume (aux_div_C ρ t t' θ)).toReal =
      t / 3 * segArea √(ρ ^ 2 - t ^ 2) ((t' - t * Real.cos θ) / Real.sin θ) := by
    rcases ht.lt_or_eq with ht0 | rfl
    · unfold aux_div_C
      rw [aux_div_cone_vol (norm_e3 0) ht0 (aux_div_F_meas ρ t' θ), aux_div_SF_eq hρ.le hsin,
        aux_div_segW (norm_e3 0) (norm_e3 1) (by simp [inner_e3_e3]) (by simp [inner_e3_e3])
          (by simp [inner_e3_e3]) _ (Or.inl rfl)]
    · have h0 : aux_div_C ρ 0 t' θ = ∅ := by
        ext x
        simp only [aux_div_C, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      rw [h0, measure_empty, ENNReal.toReal_zero]; ring
  -- the second cone: `⅓ t′ · segArea`
  have hvC' : (volume (aux_div_C' ρ t t' θ)).toReal =
      t' / 3 * segArea √(ρ ^ 2 - t' ^ 2) ((t - t' * Real.cos θ) / Real.sin θ) := by
    have hnm : ⟪nTheta θ, aux_div_m' θ⟫ = 0 := by
      rw [aux_div_inner_m', nTheta_apply_zero, nTheta_apply_one]; ring
    have hn2 : ⟪nTheta θ, e3 2⟫ = 0 := by rw [inner_e3, nTheta_apply_two]
    have hm2 : ⟪aux_div_m' θ, e3 2⟫ = 0 := by rw [inner_e3]; simp [aux_div_m', e3]
    rcases ht'.lt_or_eq with ht0 | rfl
    · unfold aux_div_C'
      rw [aux_div_cone_vol (norm_nTheta θ) ht0 (aux_div_F'_meas ρ t), aux_div_SF'_eq hρ.le ht hsin]
      split_ifs with h00
      · rw [aux_div_segW (norm_nTheta θ) (aux_div_m'_norm θ) hnm hn2 hm2 _ (Or.inl rfl)]
      · rw [aux_div_segW (norm_nTheta θ) (aux_div_m'_norm θ) hnm hn2 hm2 _ (Or.inr rfl)]
    · have h0 : aux_div_C' ρ t 0 θ = ∅ := by
        ext x
        simp only [aux_div_C', mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      rw [h0, measure_empty, ENNReal.toReal_zero]; ring
  have hv : v2part ρ t t' θ = (volume (aux_div_K ρ t t' θ)).toReal := rfl
  rw [hv]
  linear_combination hreal - hvC - hvC'

end Sausage.Small.P55
