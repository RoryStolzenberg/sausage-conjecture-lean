import SausageLean.Csikos.Cprime
import SausageLean.Csikos.ProjConst

/-!
# The lift of a union of caps to two more dimensions (`thm:csikos-union`, `eq:cu-lift`)

`thm:csikos-union` extends the union inequality of `lem:Cprime` from `p ≤ d` to `p ≤ d + 2`
points by moving the points in a sphere of two more dimensions (the passage from `ℝ^n` to
`ℝ^{n+2}` of Bezdek–Connelly 2002, Lemmas 2, 6 and 7; the theorem itself is Csikós 2006,
Theorem 6, in the form of Bezdek–Connelly 2004, Theorem 4). This file is the first half of the
paper's proof: the identity `eq:cu-lift`, which expresses the `ω_{d+2}`-measure of a union of
caps of `S^{d+1}` centred in a `d`-dimensional subspace through the `ω_d`-measures of the unions
of caps of `S^{d−1}` with the same centres.

## The fixed statements

1. `unionHS Y t = {v ∈ S : ∃ i, ⟨v, y_i⟩ ≥ t}` and `Gcos Y t = ω_d(unionHS Y t)`, the paper's
   `G_Y` written in the cap cosine: `Gcos Y (cos x) = ω_d(⋃ cap(y_i, x))` for `x ∈ [0, π]`
   (`Gcos_cos_eq`); `Gcos` is antitone, vanishes for `t > 1` and is continuous on `[−1, 1]`
   (`continuousOn_Gcos`, from the paper's `eq:fv-lip`).
2. `liftPt e y`: a point `y ∈ ℝ^d` carried to a `d`-dimensional subspace `K ⊆ ℝ^{d+2}` by a
   linear isometry `e : ℝ^d ≃ K`; inner products, norms and distinctness are preserved.
3. `measureReal_iUnion_cap_lift`: **`eq:cu-lift`**. For unit `y_1, …, y_p ∈ ℝ^d` and
   `0 < λ < 1`,
   `ω_{d+2}(⋃ cap(e y_i, arccos λ)) = d λ^d ∫_λ^1 G_Y(u) u^{−d−1} du`.
   The proof is the one in the paper, with the orthogonal projection law of a uniform point of
   `S^{d+1}` onto `K` in place of the Gaussian split: `z ↦ P_K z` has the law
   `d ρ^{d−1} dρ ⊗ ω_d` on the unit ball of `K` (`integral_starProjection` with the constant
   `projConst d (d+2) = 1/d`), the point `z` lies in `cap(e y_i, arccos λ)` iff
   `⟨P_K z, e y_i⟩ ≥ λ`, i.e. iff `⟨v, y_i⟩ ≥ λ/ρ` for `P_K z = ρ v`, and the substitution
   `u = λ/ρ` gives the stated integral.
-/

open MeasureTheory Metric Set Filter Topology InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Csikos

/-! ### `G_Y` in the cap cosine -/

section UnionHS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*}

/-- The union of the closed half-space caps `{v ∈ S : ⟨v, y_i⟩ ≥ t}` of the unit sphere; for
unit `y_i` and `t = cos x` with `x ∈ [0, π]` it is `⋃ cap(y_i, x)`. -/
def unionHS (Y : ι → V) (t : ℝ) : Set (sphere (0 : V) 1) :=
  {v | ∃ i, t ≤ ⟪(v : V), Y i⟫}

theorem mem_unionHS_iff (Y : ι → V) (t : ℝ) (v : sphere (0 : V) 1) :
    v ∈ unionHS Y t ↔ ∃ i, t ≤ ⟪(v : V), Y i⟫ := Iff.rfl

theorem isClosed_unionHS [Finite ι] (Y : ι → V) (t : ℝ) : IsClosed (unionHS Y t) := by
  have : unionHS Y t = ⋃ i, {v : sphere (0 : V) 1 | t ≤ ⟪(v : V), Y i⟫} := by
    ext v; simp [unionHS]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)

theorem measurableSet_unionHS [MeasurableSpace V] [BorelSpace V] [Finite ι] (Y : ι → V)
    (t : ℝ) : MeasurableSet (unionHS Y t) :=
  (isClosed_unionHS Y t).measurableSet

theorem unionHS_subset_unionHS (Y : ι → V) {t t' : ℝ} (h : t ≤ t') :
    unionHS Y t' ⊆ unionHS Y t := fun _ ⟨i, hi⟩ => ⟨i, h.trans hi⟩

/-- For unit centres the half-space caps are empty beyond cosine `1`. -/
theorem unionHS_eq_empty (Y : ι → V) (hY : ∀ i, ‖Y i‖ = 1) {t : ℝ} (ht : 1 < t) :
    unionHS Y t = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun v ⟨i, hi⟩ => ?_
  have h1 : ⟪(v : V), Y i⟫ ≤ 1 := by
    have := real_inner_le_norm (v : V) (Y i)
    rwa [norm_eq_of_mem_sphere v, hY i, one_mul] at this
  linarith

/-- The half-space union is carried along a linear isometry equivalence. -/
theorem preimage_unionHS {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : V ≃ₗᵢ[ℝ] W) (Y : ι → V) (t : ℝ) :
    (fun u : sphere (0 : V) 1 => (⟨e u, by simp⟩ : sphere (0 : W) 1)) ⁻¹'
      unionHS (fun i => e (Y i)) t = unionHS Y t := by
  ext u
  simp [unionHS, LinearIsometryEquiv.inner_map_map]

end UnionHS

variable {d p : ℕ}

/-- `cap(y, x) = {v : ⟨v, y⟩ ≥ cos x}` for a unit centre and `x ∈ [0, π]`, in union form. -/
theorem unionHS_cos_eq_iUnion_cap {Y : Fin p → E d} (hY : ∀ i, ‖Y i‖ = 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hxπ : x ≤ π) : unionHS Y (Real.cos x) = ⋃ i, cap (Y i) x := by
  ext v
  simp only [mem_unionHS_iff, mem_iUnion]
  exact exists_congr fun i => (mem_cap_iff_cos_le_inner (hY i) hx0 hxπ v).symm

/-- **`G_Y` in the cap cosine**: `Gcos Y t = ω_d({v : ∃ i, ⟨v, y_i⟩ ≥ t})`, so that
`Gcos Y (cos x)` is the paper's `G_Y(x)`. -/
def Gcos (Y : Fin p → E d) (t : ℝ) : ℝ := (omega d).real (unionHS Y t)

theorem Gcos_antitone (Y : Fin p → E d) : Antitone (Gcos Y) :=
  fun _ _ h => measureReal_mono (unionHS_subset_unionHS Y h)

theorem measurable_Gcos (Y : Fin p → E d) : Measurable (Gcos Y) :=
  (Gcos_antitone Y).measurable

theorem Gcos_nonneg (Y : Fin p → E d) (t : ℝ) : 0 ≤ Gcos Y t := measureReal_nonneg

theorem Gcos_le (Y : Fin p → E d) (t : ℝ) : Gcos Y t ≤ (omega d).real univ :=
  measureReal_mono (subset_univ _)

theorem Gcos_eq_zero {Y : Fin p → E d} (hY : ∀ i, ‖Y i‖ = 1) {t : ℝ} (ht : 1 < t) :
    Gcos Y t = 0 := by
  rw [Gcos, unionHS_eq_empty Y hY ht, measureReal_empty]

/-- `Gcos Y (cos x) = ω(⋃ cap(y_i, x))` for `x ∈ [0, π]`. -/
theorem Gcos_cos_eq {Y : Fin p → E d} (hY : ∀ i, ‖Y i‖ = 1) {x : ℝ} (hx0 : 0 ≤ x)
    (hxπ : x ≤ π) : Gcos Y (Real.cos x) = (omega d).real (⋃ i, cap (Y i) x) := by
  rw [Gcos, unionHS_cos_eq_iUnion_cap hY hx0 hxπ]

/-- **Continuity of `G_Y`** on `[−1, 1]` (the paper's `eq:fv-lip`, through the continuity of
`x ↦ ω(⋃ cap(y_i, x))` and `arccos`). -/
theorem continuousOn_Gcos (hd : 2 ≤ d) {Y : Fin p → E d} (hY : ∀ i, ‖Y i‖ = 1) :
    ContinuousOn (Gcos Y) (Icc (-1) 1) := by
  have h1 : ContinuousOn (fun t => (omega d).real
      (capCombo Y (fun _ => Real.arccos t) (fun v => decide (∃ m, v m = true)))) (Icc (-1) 1) :=
    (continuousOn_measureReal_capCombo_radius hd _ hY).comp
      Real.continuous_arccos.continuousOn
      (fun t _ => ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩)
  refine h1.congr fun t ht => ?_
  change Gcos Y t =
    (omega d).real (capCombo Y (fun _ => Real.arccos t) fun v => decide (∃ m, v m = true))
  rw [capCombo_any_eq_iUnion, ← Gcos_cos_eq hY (Real.arccos_nonneg t) (Real.arccos_le_pi t),
    Real.cos_arccos ht.1 ht.2]

/-- `t ↦ G_Y(t) / t^{d+1}` is continuous on `[a, b]` for `0 < a`, `b ≤ 1`. -/
theorem continuousOn_Gcos_div (hd : 2 ≤ d) {Y : Fin p → E d} (hY : ∀ i, ‖Y i‖ = 1) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) :
    ContinuousOn (fun t => Gcos Y t / t ^ (d + 1)) (Icc a b) := by
  refine ((continuousOn_Gcos hd hY).mono (Icc_subset_Icc (by linarith) hb)).div
    (continuousOn_id.pow _) fun t ht => pow_ne_zero _ (by linarith [ht.1])

/-! ### The lift to two more dimensions -/

variable {K : Submodule ℝ (E (d + 2))}

/-- A point of `ℝ^d` carried into the `d`-dimensional subspace `K ⊆ ℝ^{d+2}` by the linear
isometry `e` (the paper's `ℝ^d = ℝ^d ⊕ 0 ⊂ ℝ^{d+2}`). -/
def liftPt (e : E d ≃ₗᵢ[ℝ] K) (y : E d) : E (d + 2) := ((e y : K) : E (d + 2))

theorem liftPt_mem (e : E d ≃ₗᵢ[ℝ] K) (y : E d) : liftPt e y ∈ K := (e y).2

theorem inner_liftPt (e : E d ≃ₗᵢ[ℝ] K) (y y' : E d) : ⟪liftPt e y, liftPt e y'⟫ = ⟪y, y'⟫ := by
  rw [liftPt, liftPt, ← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]

theorem norm_liftPt (e : E d ≃ₗᵢ[ℝ] K) (y : E d) : ‖liftPt e y‖ = ‖y‖ := by
  rw [liftPt, Submodule.norm_coe, LinearIsometryEquiv.norm_map]

theorem liftPt_injective (e : E d ≃ₗᵢ[ℝ] K) : Function.Injective (liftPt e) :=
  fun _ _ h => e.injective (Subtype.ext h)

/-- The projection onto `K` does not change inner products with points of `K`. -/
theorem inner_starProjection_liftPt (e : E d ≃ₗᵢ[ℝ] K) (z : E (d + 2)) (y : E d) :
    ⟪K.starProjection z, liftPt e y⟫ = ⟪z, liftPt e y⟫ := by
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (liftPt_mem e y)]

/-- For `v ∈ S(K)` and `ρ > 0`: `⟨ρ v, e y_i⟩ ≥ λ` for some `i` iff `v`, read in `ℝ^d`
through `e`, lies in `unionHS Y (λ/ρ)`. -/
theorem smul_mem_unionHS_iff (e : E d ≃ₗᵢ[ℝ] K) (Y : Fin p → E d) {ρ lam : ℝ} (hρ : 0 < ρ)
    (v : sphere (0 : K) 1) :
    (∃ i, lam ≤ ⟪ρ • ((v : K) : E (d + 2)), liftPt e (Y i)⟫) ↔
      v ∈ unionHS (fun i => e (Y i)) (lam / ρ) := by
  simp only [mem_unionHS_iff, liftPt, real_inner_smul_left, ← Submodule.coe_inner]
  exact exists_congr fun i => by rw [div_le_iff₀ hρ, mul_comm]

/-- `ω_K(unionHS (e ∘ Y) t) = ω_d(unionHS Y t)`: the transport of `G_Y` along `e`. -/
theorem measureReal_unionHS_lift (e : E d ≃ₗᵢ[ℝ] K) (Y : Fin p → E d) (t : ℝ) :
    (omegaOf K).real (unionHS (fun i => e (Y i)) t) = Gcos Y t := by
  rw [Gcos, measureReal_def, measureReal_def, omega_eq_omegaOf,
    ← omegaOf_preimage_linearIsometryEquiv e (measurableSet_unionHS _ t), preimage_unionHS]

/-- The derivative of `φ ↦ λ / cos φ` where `cos φ > 0`. -/
theorem hasDerivAt_div_cos (lam : ℝ) {φ : ℝ} (hc : 0 < Real.cos φ) :
    HasDerivAt (fun φ => lam / Real.cos φ) (lam * Real.sin φ / Real.cos φ ^ 2) φ := by
  have h := ((Real.hasDerivAt_cos φ).inv hc.ne').const_mul lam
  simp only [div_eq_mul_inv]
  convert h using 1
  ring

/-- **`eq:cu-lift`.** For unit `y_1, …, y_p ∈ ℝ^d`, a `d`-dimensional subspace `K ⊆ ℝ^{d+2}`
with `e : ℝ^d ≃ K`, and `0 < λ < 1`,
`ω_{d+2}(⋃ cap(e y_i, arccos λ)) = d λ^d ∫_λ^1 G_Y(u) u^{−d−1} du`. -/
theorem measureReal_iUnion_cap_lift (hd : 2 ≤ d) (hK : Module.finrank ℝ K = d)
    (e : E d ≃ₗᵢ[ℝ] K) {Y : Fin p → E d} (hY : ∀ i, ‖Y i‖ = 1) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) :
    (omega (d + 2)).real (⋃ i, cap (liftPt e (Y i)) (Real.arccos lam)) =
      d * lam ^ d * ∫ u in lam..1, Gcos Y u / u ^ (d + 1) := by
  have hlam1 : -1 ≤ lam := by linarith
  -- the set `A ⊆ ℝ^{d+2}` whose indicator, composed with `P_K`, is the indicator of the union
  set A : Set (E (d + 2)) := {w | ∃ i, lam ≤ ⟪w, liftPt e (Y i)⟫} with hAdef
  have hA : MeasurableSet A := by
    have : A = ⋃ i, {w : E (d + 2) | lam ≤ ⟪w, liftPt e (Y i)⟫} := by ext w; simp [hAdef]
    rw [this]
    exact (isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (continuous_id.inner continuous_const)).measurableSet
  set F : E (d + 2) → ℝ := A.indicator 1 with hFdef
  have hF : Measurable F := measurable_const.indicator hA
  have hM : ∀ w, |F w| ≤ 1 := fun w => by
    by_cases hw : w ∈ A <;> simp [hFdef, hw]
  have hP : Measurable fun u : sphere (0 : E (d + 2)) 1 => K.starProjection (u : E (d + 2)) :=
    K.starProjection.continuous.measurable.comp measurable_subtype_coe
  -- the union is the preimage of `A` under `P_K`
  have hset : (⋃ i, cap (liftPt e (Y i)) (Real.arccos lam)) =
      (fun u : sphere (0 : E (d + 2)) 1 => K.starProjection (u : E (d + 2))) ⁻¹' A := by
    ext u
    simp only [mem_iUnion, mem_preimage, hAdef, Set.mem_ofPred_eq]
    refine exists_congr fun i => ?_
    rw [mem_cap_iff_cos_le_inner (by rw [norm_liftPt, hY]) (Real.arccos_nonneg _)
      (Real.arccos_le_pi _), Real.cos_arccos hlam1 h1.le, inner_starProjection_liftPt]
  rw [hset, ← integral_indicator_one (hA.preimage hP)]
  have hind : ∀ u : sphere (0 : E (d + 2)) 1,
      ((fun u : sphere (0 : E (d + 2)) 1 => K.starProjection (u : E (d + 2))) ⁻¹' A).indicator
        (1 : sphere (0 : E (d + 2)) 1 → ℝ) u = F (K.starProjection (u : E (d + 2))) := by
    intro u
    by_cases h : K.starProjection (u : E (d + 2)) ∈ A
    · simp [h, hFdef]
    · simp [h, hFdef]
  simp_rw [hind]
  -- the projection law
  have hk1 : 1 ≤ Module.finrank ℝ K := by omega
  have hkd : Module.finrank ℝ K + 1 ≤ d + 2 := by omega
  rw [integral_starProjection K hk1 hkd hF hM, hK, show d + 2 - d - 1 = 1 by omega,
    projConst_add_two (by omega)]
  simp only [pow_one]
  set W : ℝ → ℝ := fun φ => Real.cos φ ^ (d - 1) * Real.sin φ with hWdef
  have hW : Measurable W := by rw [hWdef]; fun_prop
  have hmul : ∀ a b : ℝ, a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b ha hb0 hb =>
    (mul_le_mul_of_nonneg_right ha hb0).trans (by rw [one_mul]; exact hb)
  have hWle : ∀ φ, |W φ| ≤ 1 := fun φ => by
    rw [hWdef, abs_mul, abs_pow]
    exact hmul _ _ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)) (abs_nonneg _)
      (Real.abs_sin_le_one φ)
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  rw [integral_div]
  -- Fubini: the angle outside, the sphere of `K` inside
  have hswap : ∫ v, (∫ φ in (0 : ℝ)..(π / 2), F (Real.cos φ • ((v : K) : E (d + 2))) * W φ)
      ∂(omegaOf K) = ∫ φ in (0 : ℝ)..(π / 2),
        ∫ v, F (Real.cos φ • ((v : K) : E (d + 2))) * W φ ∂(omegaOf K) := by
    simp_rw [intervalIntegral.integral_of_le hπ]
    refine integral_integral_swap ?_
    have hmeas : Measurable (Function.uncurry fun (v : sphere (0 : K) 1) (φ : ℝ) =>
        F (Real.cos φ • ((v : K) : E (d + 2))) * W φ) :=
      (hF.comp (measurable_projChart K)).mul (hW.comp measurable_snd)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    exact hmul _ _ (hM _) (abs_nonneg _) (hWle _)
  rw [hswap]
  -- the inner integral is `G_Y(λ / cos φ)`
  have hinner : ∀ φ ∈ Ioo (0 : ℝ) (π / 2),
      ∫ v, F (Real.cos φ • ((v : K) : E (d + 2))) * W φ ∂(omegaOf K) =
        Gcos Y (lam / Real.cos φ) * W φ := by
    intro φ hφ
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    rw [integral_mul_const]
    congr 1
    have hpt : ∀ v : sphere (0 : K) 1, F (Real.cos φ • ((v : K) : E (d + 2))) =
        (unionHS (fun i => e (Y i)) (lam / Real.cos φ)).indicator 1 v := by
      intro v
      have hmem : Real.cos φ • ((v : K) : E (d + 2)) ∈ A ↔
          v ∈ unionHS (fun i => e (Y i)) (lam / Real.cos φ) :=
        smul_mem_unionHS_iff e Y hc v
      by_cases h : v ∈ unionHS (fun i => e (Y i)) (lam / Real.cos φ)
      · rw [indicator_of_mem h, hFdef, indicator_of_mem (hmem.2 h)]; rfl
      · rw [indicator_of_notMem h, hFdef, indicator_of_notMem (fun h' => h (hmem.1 h'))]
    simp_rw [hpt]
    rw [integral_indicator_one (measurableSet_unionHS _ _), measureReal_unionHS_lift]
  have hφint : ∫ φ in (0 : ℝ)..(π / 2),
      ∫ v, F (Real.cos φ • ((v : K) : E (d + 2))) * W φ ∂(omegaOf K) =
        ∫ φ in (0 : ℝ)..(π / 2), Gcos Y (lam / Real.cos φ) * W φ := by
    rw [intervalIntegral.integral_of_le hπ, intervalIntegral.integral_of_le hπ,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hinner
  rw [hφint]
  -- the integrand is measurable and bounded, hence interval integrable everywhere
  have hGb : ∀ t, |Gcos Y t| ≤ (omega d).real univ := fun t => by
    rw [abs_of_nonneg (Gcos_nonneg Y t)]; exact Gcos_le Y t
  have hmeasI : Measurable fun φ => Gcos Y (lam / Real.cos φ) * W φ :=
    ((measurable_Gcos Y).comp (measurable_const.div Real.measurable_cos)).mul hW
  have hII : ∀ a b : ℝ, IntervalIntegrable (fun φ => Gcos Y (lam / Real.cos φ) * W φ)
      volume a b := by
    intro a b
    have hb : ∀ s : Set ℝ, volume s ≠ ∞ →
        IntegrableOn (fun φ => Gcos Y (lam / Real.cos φ) * W φ) s volume := fun s hs =>
      Measure.integrableOn_of_bounded hs hmeasI.aestronglyMeasurable
        (ae_of_all _ fun φ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (hWle φ) (abs_nonneg _)).trans
            (by rw [mul_one]; exact hGb _))
    exact ⟨hb _ measure_Ioc_lt_top.ne, hb _ measure_Ioc_lt_top.ne⟩
  -- split at `φ₀ = arccos λ`: beyond it `λ / cos φ > 1` and `G_Y` vanishes
  have hφ₀ : 0 < Real.arccos lam := Real.arccos_pos.2 h1
  have hφ₀' : Real.arccos lam < π / 2 := Real.arccos_lt_pi_div_two.2 h0
  have hcosφ₀ : Real.cos (Real.arccos lam) = lam := Real.cos_arccos hlam1 h1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 (Real.arccos lam))
    (hII (Real.arccos lam) (π / 2))]
  have hzero : ∫ φ in Real.arccos lam..(π / 2), Gcos Y (lam / Real.cos φ) * W φ = 0 := by
    have hz : ∀ φ ∈ Ioo (Real.arccos lam) (π / 2), Gcos Y (lam / Real.cos φ) * W φ = 0 := by
      intro φ hφ
      have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
      have hlt : Real.cos φ < lam := by
        rw [← hcosφ₀]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ₀.le (by linarith [hφ.2, Real.pi_pos]) hφ.1
      rw [Gcos_eq_zero hY ((one_lt_div hc).2 hlt), zero_mul]
    rw [intervalIntegral.integral_of_le hφ₀'.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hz, integral_zero]
  rw [hzero, add_zero]
  -- the substitution `u = λ / cos φ` on `[0, arccos λ]`
  have hcpos : ∀ φ ∈ uIcc (0 : ℝ) (Real.arccos lam), 0 < Real.cos φ := by
    intro φ hφ
    rw [uIcc_of_le hφ₀.le] at hφ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], lt_of_le_of_lt hφ.2 hφ₀'⟩
  have himg : ∀ φ ∈ uIcc (0 : ℝ) (Real.arccos lam), lam / Real.cos φ ∈ Icc lam 1 := by
    intro φ hφ
    have hc := hcpos φ hφ
    rw [uIcc_of_le hφ₀.le] at hφ
    have hge : lam ≤ Real.cos φ := by
      rw [← hcosφ₀]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith [hφ₀', Real.pi_pos]) hφ.2
    exact ⟨(le_div_iff₀ hc).2 (by nlinarith [Real.cos_le_one φ]), (div_le_one hc).2 hge⟩
  have hsub : ∫ φ in (0 : ℝ)..Real.arccos lam, Gcos Y (lam / Real.cos φ) * W φ =
      ∫ u in lam..1, Gcos Y u * (lam ^ d / u ^ (d + 1)) := by
    have key := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := Real.arccos lam)
      (f := fun φ => lam / Real.cos φ) (f' := fun φ => lam * Real.sin φ / Real.cos φ ^ 2)
      (g := fun u => Gcos Y u * (lam ^ d / u ^ (d + 1)))
      (continuousOn_const.div Real.continuous_cos.continuousOn fun φ hφ => (hcpos φ hφ).ne')
      (fun φ hφ => (hasDerivAt_div_cos lam (hcpos φ (Ioo_subset_Icc_self hφ))).hasDerivWithinAt)
      ((continuousOn_const.mul Real.continuous_sin.continuousOn).div
        (Real.continuous_cos.continuousOn.pow 2) fun φ hφ => pow_ne_zero _ (hcpos φ hφ).ne')
      (((continuousOn_Gcos hd hY).mono (Icc_subset_Icc (by linarith) le_rfl)).mul
        (continuousOn_const.div (continuousOn_id.pow _) fun u hu =>
          pow_ne_zero _ (by linarith [hu.1] : u ≠ 0)) |>.mono (image_subset_iff.2 himg))
    simp only [Real.cos_zero, div_one, hcosφ₀, div_self h0.ne'] at key
    rw [← key]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    have hc := hcpos φ hφ
    simp only [Function.comp, hWdef]
    have hpow : Real.cos φ ^ (d + 1) = Real.cos φ ^ (d - 1) * Real.cos φ ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [div_pow, hpow]
    field_simp
    ring
  rw [hsub, div_div_eq_mul_div, div_one, mul_comm, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => by ring

end Sausage.Csikos
