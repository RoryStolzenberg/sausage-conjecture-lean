import SausageLean.G3.Chart
import SausageLean.G3.Frame
import SausageLean.G3.CellSound

/-!
# The stage-2 bridge: `𝔐(E, 2) = Σ F(γ_ij) + K (R − θ₃)` with `R − θ₃` as the chart integral
(lane `leang3`)

STATUS: LIVE — lane `leang3`, 2026-10-07.

For three distinct unit vectors with `γ₁₂ = ∠(η₁, η₂)`, `γ₁₃ = ∠(η₁, η₃)` in `(0, π)` and `d ≥ 5`:

* `Mnear_eq_sum_add` — `𝔐({η₁, η₂, η₃}, 2) = Σ F(γ_ij) + K_d (R − θ₃)` (the identity inside
  `Cert1D/TripleBridge.lean`'s `Mnear_triple_ge`);
* `Rtriple_sub_theta` — `R − θ₃ = ∫ g(min_j ⟨u, η_j⟩) dω`, `g = gEx d` (`θ₃ = ω{min_j ⟨u, η_j⟩ > 0}`
  by antipodes and the null boundary);
* `integral_gEx_eq_chart` — the rank-3 law (`integral_starProjection` on `K = span{η₁, b₂, b₃}`,
  the Gram–Schmidt frame of `G3/Frame.lean`), the radial integral `PsiT` (`G3/Radial.lean`) and
  the chart of `S(K)` (`G3/Chart.lean`):
  `∫ g(min_j ⟨u, η_j⟩) dω = (∫_0^π (∫_0^{2π} Ψ̃_d(μ(x, θ)) dθ) sin x dx) / 4π`, where
  `μ(x, θ) = muF (cos γ₁₂) (sin γ₁₂) (cos γ₁₃) (sin γ₁₃ cos δ) (sin γ₁₃ sin δ) x θ`
  (`G3/CellSound.lean`);
* `Mnear_eq_chart` — the two combined.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.G3

open Sausage Sausage.Cert1D

variable {d : ℕ}

/-! ### `θ₃` as the measure of the open dual cone (`TripleBridge.lean`'s private argument) -/

private lemma aux_br_measurable_inner (η : E d) :
    Measurable fun u : sphere (0 : E d) 1 => ⟪(u : E d), η⟫ :=
  (continuous_subtype_val.inner continuous_const).measurable

/-- `θ(D) = ω{∀ η ∈ D, ⟨u, η⟩ ≤ 0}`. -/
private lemma aux_br_theta_eq_forall {D : Finset (E d)} (hD : D.Nonempty) :
    thetaCode D = (omega d).real {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ ≤ 0} := by
  unfold thetaCode
  congr 1
  ext u
  exact half_pi_le_alphaE_iff_forall hD _

/-- `ω{∀ η ∈ D, ⟨u, η⟩ > 0} = θ(D)` (`d ≥ 2`). -/
private lemma aux_br_real_pos_eq_theta (hd : 2 ≤ d) {D : Finset (E d)} (hD : D.Nonempty)
    (hE : ∀ η ∈ D, ‖η‖ = 1) :
    (omega d).real {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} = thetaCode D := by
  rw [aux_br_theta_eq_forall hD]
  have hSm : MeasurableSet {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} := by
    have : {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} =
        ⋂ η ∈ D, {u : sphere (0 : E d) 1 | 0 < ⟪(u : E d), η⟫} := by
      ext u
      simp
    rw [this]
    exact Finset.measurableSet_biInter D fun η _ =>
      measurableSet_lt measurable_const (aux_br_measurable_inner η)
  have hanti := omega_antipode (by omega) hSm
  have hpre : antipode d ⁻¹' {u : sphere (0 : E d) 1 | ∀ η ∈ D, 0 < ⟪(u : E d), η⟫} =
      {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ < 0} := by
    ext u
    simp [antipode, inner_neg_left]
  rw [hpre] at hanti
  have hae : ∀ᵐ u : sphere (0 : E d) 1 ∂(omega d), ∀ η ∈ D, ⟪(u : E d), η⟫ ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro η hη
    have h0 := omega_inner_eq_zero hd (hE η hη)
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with u hu
    exact hu
  have hcongr : omega d {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ < 0} =
      omega d {u : sphere (0 : E d) 1 | ∀ η ∈ D, ⟪(u : E d), η⟫ ≤ 0} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hae] with u hu
    exact forall₂_congr fun η hη => ⟨le_of_lt, fun h => lt_of_le_of_ne h (hu η hη)⟩
  rw [measureReal_def, measureReal_def, ← hanti, hcongr]

/-- `θ({η₁, η₂, η₃}) = ω{min_j ⟨u, η_j⟩ > 0}` (`d ≥ 2`). -/
theorem thetaCode_eq_real_min_pos (hd : 2 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) :
    thetaCode {η₁, η₂, η₃} = (omega d).real {u : sphere (0 : E d) 1 |
      0 < min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫)} := by
  have hE : ∀ x ∈ ({η₁, η₂, η₃} : Finset (E d)), ‖x‖ = 1 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rw [← aux_br_real_pos_eq_theta hd (Finset.insert_nonempty _ _) hE]
  congr 1
  ext u
  simp [lt_min_iff]

/-! ### `R − θ₃` as the integral of the excess `g` -/

/-- `gEx d m = phiK d m − 1[0 < m]`. -/
private lemma aux_br_gEx_eq (d : ℕ) (m : ℝ) :
    gEx d m = phiK d m - (if 0 < m then (1 : ℝ) else 0) := by
  unfold gEx
  by_cases h : 0 < m
  · simp [h]
  · simp only [h, if_false, sub_zero]
    unfold phiK
    simp [h]

theorem measurable_gEx (d : ℕ) : Measurable (gEx d) := (continuous_gEx d).measurable

/-- `0 ≤ phiK d a ≤ √2^d`. -/
private lemma aux_br_phiK_bounds (d : ℕ) (a : ℝ) : 0 ≤ phiK d a ∧ phiK d a ≤ Real.sqrt 2 ^ d := by
  unfold phiK wKernel
  split_ifs
  · have h1 := one_le_wRad (L := 2) le_rfl (Real.arccos_nonneg a) (Real.arccos_le_pi a)
    have h2 := wRad_le_sqrt_two (L := 2) (Real.arccos_nonneg a)
    exact ⟨pow_nonneg (by linarith) _, pow_le_pow_left₀ (by linarith) h2 d⟩
  · exact ⟨le_rfl, pow_nonneg (Real.sqrt_nonneg 2) d⟩

/-- The three-way `min` of inner products is measurable on the sphere. -/
private lemma aux_br_measurable_min (η₁ η₂ η₃ : E d) :
    Measurable fun u : sphere (0 : E d) 1 =>
      min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫) :=
  (aux_br_measurable_inner η₁).min ((aux_br_measurable_inner η₂).min (aux_br_measurable_inner η₃))

/-- `R − θ₃ = ∫ g(min_j ⟨u, η_j⟩) dω` (`d ≥ 2`). -/
theorem Rtriple_sub_theta (hd : 2 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) :
    Rtriple d η₁ η₂ η₃ - thetaCode {η₁, η₂, η₃} =
      ∫ u, gEx d (min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫)) ∂(omega d) := by
  rw [thetaCode_eq_real_min_pos hd h₁ h₂ h₃]
  set m : sphere (0 : E d) 1 → ℝ := fun u =>
    min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫) with hm
  have hmm : Measurable m := aux_br_measurable_min η₁ η₂ η₃
  have hS : MeasurableSet {u : sphere (0 : E d) 1 | 0 < m u} :=
    measurableSet_lt measurable_const hmm
  have hind : (omega d).real {u : sphere (0 : E d) 1 | 0 < m u} =
      ∫ u, {u : sphere (0 : E d) 1 | 0 < m u}.indicator (1 : sphere (0 : E d) 1 → ℝ) u
        ∂(omega d) := by
    rw [integral_indicator_one hS]
  have hphi : Integrable (fun u => phiK d (m u)) (omega d) := by
    refine Integrable.of_bound ?_ (Real.sqrt 2 ^ d) (ae_of_all _ fun u => ?_)
    · have : Measurable (phiK d) := by
        unfold phiK wKernel
        exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (((measurable_wRad 2).comp Real.continuous_arccos.measurable).pow_const d)
          measurable_const
      exact (this.comp hmm).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      obtain ⟨h0, h1⟩ := aux_br_phiK_bounds d (m u)
      rw [abs_of_nonneg h0]
      exact h1
  have hI : Integrable (fun u => {u : sphere (0 : E d) 1 | 0 < m u}.indicator
      (1 : sphere (0 : E d) 1 → ℝ) u) (omega d) := (integrable_const (1 : ℝ)).indicator hS
  show (∫ u, phiK d (m u) ∂(omega d)) - _ = ∫ u, gEx d (m u) ∂(omega d)
  rw [hind, ← integral_sub hphi hI]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  rw [aux_br_gEx_eq]

/-! ### The rank-3 law and the chart -/

/-- `⟨v(x, θ), η_j⟩` in the frame: the three coordinates of `muF`. -/
private lemma aux_br_inner_chart {η₁ b₂ b₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖b₂‖ = 1) (h₃ : ‖b₃‖ = 1)
    (h₁₂ : ⟪η₁, b₂⟫ = 0) (h₁₃ : ⟪η₁, b₃⟫ = 0) (h₂₃ : ⟪b₂, b₃⟫ = 0) (α β γ x θ : ℝ) :
    ⟪chart3 η₁ b₂ b₃ x θ, α • η₁ + β • b₂ + γ • b₃⟫ =
      cos x * α + sin x * (cos θ * β + sin θ * γ) := by
  have i11 : ⟪η₁, η₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have i22 : ⟪b₂, b₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have i33 : ⟪b₃, b₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₃, one_pow]
  have i21 : ⟪b₂, η₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
  have i31 : ⟪b₃, η₁⟫ = 0 := by rw [real_inner_comm, h₁₃]
  have i32 : ⟪b₃, b₂⟫ = 0 := by rw [real_inner_comm, h₂₃]
  unfold chart3
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, i11,
    i22, i33, i21, i31, i32, h₁₂, h₁₃, h₂₃]
  ring

/-- The min of three scaled reals, `c ≥ 0`. -/
private lemma aux_br_min_smul {c a b e : ℝ} (hc : 0 ≤ c) :
    min (c * a) (min (c * b) (c * e)) = c * min a (min b e) := by
  rw [← mul_min_of_nonneg _ _ hc, ← mul_min_of_nonneg _ _ hc]

/-- **The rank-3 law composed with the radial average and the chart**: for `d ≥ 4` and the
frame `(η₁, b₂, b₃)` of the triple (`G3/Frame.lean`), `d ≥ 5`,
`∫ g(min_j ⟨u, η_j⟩) dω = (∫_0^π (∫_0^{2π} Ψ̃_d(μ(x, θ)) dθ) sin x dx) / 4π`. -/
theorem integral_gEx_eq_chart (hd : 5 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h12 : 0 < angle η₁ η₂) (h12' : angle η₁ η₂ < π) (h13 : 0 < angle η₁ η₃)
    (h13' : angle η₁ η₃ < π) :
    ∫ u, gEx d (min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫)) ∂(omega d) =
      (∫ x in (0 : ℝ)..π, (∫ θ in (0 : ℝ)..(2 * π),
        PsiT d (muF (cos (angle η₁ η₂)) (sin (angle η₁ η₂)) (cos (angle η₁ η₃))
          (sin (angle η₁ η₃) * cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃))
          (sin (angle η₁ η₃) * sinDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃)) x θ)) *
        sin x) / (4 * π) := by
  obtain ⟨b₂, b₃, hb₂, hb₃, h1b₂, h1b₃, h2b₃, hη₂, hη₃⟩ :=
    exists_frame (by omega) h₁ h₂ h₃ h12 h12' h13 h13'
  set c12 := cos (angle η₁ η₂) with hc12
  set s12 := sin (angle η₁ η₂) with hs12
  set c13 := cos (angle η₁ η₃) with hc13
  set u3 := sin (angle η₁ η₃) * cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃) with hu3
  set w3 := sin (angle η₁ η₃) * sinDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃) with hw3
  set K := space3 η₁ b₂ b₃ with hK
  have hfin : Module.finrank ℝ K = 3 := finrank_space3 h₁ hb₂ hb₃ h1b₂ h1b₃ h2b₃
  have hη₁K : η₁ ∈ K := mem_space3_left η₁ b₂ b₃
  have hη₂K : η₂ ∈ K := by
    rw [hη₂]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_space3_left η₁ b₂ b₃))
      (Submodule.smul_mem _ _ (mem_space3_mid η₁ b₂ b₃))
  have hη₃K : η₃ ∈ K := by
    rw [hη₃]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (mem_space3_left η₁ b₂ b₃))
      (Submodule.smul_mem _ _ (mem_space3_mid η₁ b₂ b₃)))
      (Submodule.smul_mem _ _ (mem_space3_right η₁ b₂ b₃))
  -- the three inner products with a chart point
  have i1 : ∀ x θ, ⟪chart3 η₁ b₂ b₃ x θ, η₁⟫ = cos x := by
    intro x θ
    have := aux_br_inner_chart h₁ hb₂ hb₃ h1b₂ h1b₃ h2b₃ 1 0 0 x θ
    simp only [one_smul, zero_smul, add_zero] at this
    rw [this]; ring
  have i2 : ∀ x θ, ⟪chart3 η₁ b₂ b₃ x θ, η₂⟫ = cos x * c12 + sin x * (cos θ * s12) := by
    intro x θ
    have := aux_br_inner_chart h₁ hb₂ hb₃ h1b₂ h1b₃ h2b₃ c12 s12 0 x θ
    simp only [zero_smul, add_zero] at this
    rw [← hη₂] at this
    rw [this]; ring
  have i3 : ∀ x θ, ⟪chart3 η₁ b₂ b₃ x θ, η₃⟫ = cos x * c13 + sin x * (cos θ * u3 + sin θ * w3) := by
    intro x θ
    have := aux_br_inner_chart h₁ hb₂ hb₃ h1b₂ h1b₃ h2b₃ c13 u3 w3 x θ
    rw [← hη₃] at this
    exact this
  -- the integrand as a function of the projection
  set F : E d → ℝ := fun p => gEx d (min ⟪p, η₁⟫ (min ⟪p, η₂⟫ ⟪p, η₃⟫)) with hF
  have hmin : Continuous fun p : E d => min ⟪p, η₁⟫ (min ⟪p, η₂⟫ ⟪p, η₃⟫) :=
    (continuous_id.inner continuous_const).min
      ((continuous_id.inner continuous_const).min (continuous_id.inner continuous_const))
  have hFm : Measurable F := ((continuous_gEx d).comp hmin).measurable
  have hFb : ∀ p, |F p| ≤ Real.sqrt 2 ^ d := fun p => by
    rw [abs_of_nonneg (gEx_nonneg _ _)]; exact gEx_le _ _
  have hL : (∫ u, gEx d (min ⟪(u : E d), η₁⟫ (min ⟪(u : E d), η₂⟫ ⟪(u : E d), η₃⟫)) ∂(omega d))
      = ∫ u, F (K.starProjection (u : E d)) ∂(omega d) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [hF, inner_starProjection_left K hη₁K, inner_starProjection_left K hη₂K,
      inner_starProjection_left K hη₃K]
  rw [hL, integral_starProjection K (by rw [hfin]; norm_num) (by rw [hfin]; omega) hFm hFb]
  -- the radial integral is `PsiT`
  have hrad : ∀ v : sphere (0 : K) 1,
      (∫ φ in (0 : ℝ)..(π / 2), F (cos φ • ((v : K) : E d)) *
        (cos φ ^ (Module.finrank ℝ K - 1) * sin φ ^ (d - Module.finrank ℝ K - 1))) /
          projConst (Module.finrank ℝ K) d =
      PsiT d (min ⟪((v : K) : E d), η₁⟫ (min ⟪((v : K) : E d), η₂⟫ ⟪((v : K) : E d), η₃⟫)) := by
    intro v
    rw [hfin]
    set μ := min ⟪((v : K) : E d), η₁⟫ (min ⟪((v : K) : E d), η₂⟫ ⟪((v : K) : E d), η₃⟫) with hμ
    unfold PsiT
    congr 1
    have e1 : d - 3 - 1 = d - 4 := by omega
    have e2 : (3 : ℕ) - 1 = 2 := rfl
    rw [e1, e2, ← integral_cos_weight (h := fun t => gEx d (t * μ)) (by omega)
      ((continuous_gEx d).comp (continuous_id.mul continuous_const))]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le (by positivity)] at hφ
    have hc : 0 ≤ cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    simp only [hF, real_inner_smul_left]
    rw [aux_br_min_smul hc]
  rw [integral_congr_ae (ae_of_all _ hrad)]
  -- the chart
  have hG : Measurable fun p : E d => PsiT d (min ⟪p, η₁⟫ (min ⟪p, η₂⟫ ⟪p, η₃⟫)) :=
    ((continuous_PsiT d).comp hmin).measurable
  have hGb : ∀ p : E d, |PsiT d (min ⟪p, η₁⟫ (min ⟪p, η₂⟫ ⟪p, η₃⟫))| ≤ Real.sqrt 2 ^ d :=
    fun p => by rw [abs_of_nonneg (PsiT_nonneg _ _)]; exact PsiT_le _ _
  rw [integral_space3 (by omega) h₁ hb₂ hb₃ h1b₂ h1b₃ h2b₃ hG hGb]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [i1, i2, i3]
  rfl

/-! ### The identity for `𝔐` -/

/-- `𝔐({η₁, η₂, η₃}, 2) = Σ F(γ_ij) + K_d (R − θ₃)` for distinct unit vectors, `d ≥ 3`. -/
theorem Mnear_eq_sum_add (hd : 3 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h₁₂ : η₁ ≠ η₂) (h₁₃ : η₁ ≠ η₃) (h₂₃ : η₂ ≠ η₃) :
    Mnear d {η₁, η₂, η₃} 2 = Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃) +
      Sausage.K d * (Rtriple d η₁ η₂ η₃ - thetaCode {η₁, η₂, η₃}) := by
  have hp := Real.pi_pos
  have hK := K_pos d
  have hθ := theta_triple_eq hd h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  unfold Mnear
  rw [integral_wKernel_triple (by omega) h₁ h₂ h₃, Jpair_eq_Jcl hd h₁ h₂ h₁₂,
    Jpair_eq_Jcl hd h₁ h₃ h₁₃, Jpair_eq_Jcl hd h₂ h₃ h₂₃]
  unfold Fgam
  rw [hθ]
  field_simp
  ring

/-- **The stage-2 identity**: for `d ≥ 5`, distinct unit vectors with `γ₁₂, γ₁₃ ∈ (0, π)`,
`𝔐({η₁, η₂, η₃}, 2) = Σ F(γ_ij) + K_d · (∫_0^π (∫_0^{2π} Ψ̃_d(μ(x, θ)) dθ) sin x dx) / 4π`. -/
theorem Mnear_eq_chart (hd : 5 ≤ d) {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1)
    (h₃ : ‖η₃‖ = 1) (h₁₂ : η₁ ≠ η₂) (h₁₃ : η₁ ≠ η₃) (h₂₃ : η₂ ≠ η₃) (h12' : angle η₁ η₂ < π)
    (h13' : angle η₁ η₃ < π) :
    Mnear d {η₁, η₂, η₃} 2 = Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃) +
      Sausage.K d * ((∫ x in (0 : ℝ)..π, (∫ θ in (0 : ℝ)..(2 * π),
        PsiT d (muF (cos (angle η₁ η₂)) (sin (angle η₁ η₂)) (cos (angle η₁ η₃))
          (sin (angle η₁ η₃) * cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃))
          (sin (angle η₁ η₃) * sinDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃)) x θ)) *
        sin x) / (4 * π)) := by
  rw [Mnear_eq_sum_add (by omega) h₁ h₂ h₃ h₁₂ h₁₃ h₂₃, Rtriple_sub_theta (by omega) h₁ h₂ h₃,
    integral_gEx_eq_chart hd h₁ h₂ h₃ (angle_pos_of_unit_ne h₁ h₂ h₁₂) h12'
      (angle_pos_of_unit_ne h₁ h₃ h₁₃) h13']

end Sausage.G3

#print axioms Sausage.G3.Mnear_eq_chart
