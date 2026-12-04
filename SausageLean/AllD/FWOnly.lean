import SausageLean.AllD.FWDefs
import SausageLean.Small.Layer

/-!
# `lem:fw-only`: `∫ w₂(α_E) dω ≥ B(d, k)` for a `k`-code at separation `γ₀`, every `d ≥ 3`

The paper's proof: `w₂ = 1` on `[π/2, π]` and `G_E(π) = 1`, so
`∫ w₂(α_E) dω = 1 + ∫_{[0, π/2)} (w₂ − 1) dG_E`; by `lem:constraints` (v), (vi) `G_E` is
absolutely continuous with `G_E' ≥ φ_{d,k}` almost everywhere on `[0, π/2)`, and `w₂ − 1 ≥ 0`
there.

Here the law of `α_E` under `ω` (`(omega d).map α_E`) is identified with the measure of Lebesgue
density `ρ = 1_{[0, π]} · σ′_cap · Σ_η Ω_η` — Theorem FW (i), `fw_density`, gives
`G_E(b) − G_E(a) = ∫_a^b ρ` on `[0, π]`, and two finite measures agreeing on every `(−∞, a]`
are equal (`Measure.ext_of_Iic`). Then `∫ f(α_E) dω = ∫ ρ f dx` for every measurable `f`
(`integral_map`, `integral_withDensity_eq_integral_smul`), and the pointwise floor
`φ_{d,k} ≤ ρ` on `(0, π/2)` — Theorem FW (ii), `fw_cap_bound`, with the class step
`capMeasure_arccos_tan_anti` and at most `k − 1` walls per point — gives the claim with
`f = w₂ − 1 ≥ 0`. The point `x = 0`, where the formula for `φ_{d,k}` reads `k σ′_cap(0) · …`
with `σ′_cap(0) = 0`, needs no separate treatment.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.AllD

variable {d : ℕ}

/-! ### The density of the law of `α_E` -/

/-- `ρ_E(x) = σ′_cap(x) Σ_η Ω_η(x)` on `[0, π]`, `0` elsewhere: the Lebesgue density of the
law of `α_E` (Theorem FW (i)). -/
private def fwDensity (Ecode : Finset (E d)) (x : ℝ) : ℝ :=
  indicator (Icc 0 π) (fun x => capDensity d x * ∑ η ∈ Ecode, Omega Ecode η x) x

/-- `σ′_cap ≥ 0` on `[0, π]`. -/
private lemma aux_fwo_capDensity_nonneg {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    0 ≤ capDensity d t :=
  div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ) _)
    (integral_sin_pow_pos d).le

private lemma aux_fwo_fwDensity_nonneg (Ecode : Finset (E d)) (x : ℝ) :
    0 ≤ fwDensity Ecode x := by
  unfold fwDensity
  refine indicator_nonneg (fun x hx => ?_) x
  exact mul_nonneg (aux_fwo_capDensity_nonneg hx.1 hx.2)
    (Finset.sum_nonneg fun η _ => Omega_nonneg _ _ _)

private lemma aux_fwo_measurable_fwDensity {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) :
    Measurable (fwDensity Ecode) :=
  Measurable.indicator (((Real.continuous_sin.pow _).measurable.div_const _).mul
    (Finset.measurable_sum _ fun η hη => measurable_Omega hE (hE η hη))) measurableSet_Icc

/-- `|ρ_E| ≤ k/Z_d`, so `ρ_E · f` is integrable for every measurable `f` bounded on `[0, π]`. -/
private lemma aux_fwo_integrable_mul {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) π, |f x| ≤ M) :
    Integrable (fun x => fwDensity Ecode x * f x) := by
  have hI := integral_sin_pow_pos d
  have hfun : (fun x => fwDensity Ecode x * f x) =
      indicator (Icc 0 π) (fun x => capDensity d x * (∑ η ∈ Ecode, Omega Ecode η x) * f x) := by
    funext x
    simp only [fwDensity]
    by_cases hx : x ∈ Icc (0 : ℝ) π
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [hfun, integrable_indicator_iff measurableSet_Icc]
  refine Measure.integrableOn_of_bounded (M := 1 / (∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2)) *
    Ecode.card * M) measure_Icc_lt_top.ne
    ((((Real.continuous_sin.pow _).measurable.div_const _).mul
      (Finset.measurable_sum _ fun η hη =>
        measurable_Omega hE (hE η hη))).mul hf).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |capDensity d x| ≤ 1 / ∫ t in (0 : ℝ)..π, Real.sin t ^ (d - 2) := by
    rw [capDensity, abs_div, abs_pow, abs_of_pos hI]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)) hI.le
  have h2 : |∑ η ∈ Ecode, Omega Ecode η x| ≤ Ecode.card := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun η _ => Omega_nonneg _ _ _)]
    calc _ ≤ ∑ _η ∈ Ecode, (1 : ℝ) :=
          Finset.sum_le_sum fun η hη => Omega_le_one Ecode (hE η hη) x
      _ = Ecode.card := by simp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, Real.pi_pos.le⟩)
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (hM x hx) (abs_nonneg _)
    (by positivity)

/-! ### `G_E` at the ends -/

private lemma aux_fwo_G_of_neg (Ecode : Finset (E d)) {x : ℝ} (hx : x < 0) : G Ecode x = 0 := by
  have h : {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ x} = ∅ :=
    eq_empty_of_forall_notMem fun u hu => absurd (alphaE_nonneg Ecode u) (not_le.2 (hu.trans_lt hx))
  rw [G, h, measureReal_empty]

private lemma aux_fwo_G_of_pi_le (hd : 1 ≤ d) (Ecode : Finset (E d)) {x : ℝ} (hx : π ≤ x) :
    G Ecode x = 1 := by
  refine le_antisymm ?_ (G_pi hd Ecode ▸ G_mono Ecode hx)
  unfold G
  calc (omega d).real _ ≤ (omega d).real univ := measureReal_mono (subset_univ _)
    _ = 1 := by rw [measureReal_def, omega_univ hd, ENNReal.toReal_one]

/-- `G_E(0) = 0`: `{α_E ≤ 0}` lies in the finite union of the null sets `{∠(u, η) = 0}`. -/
private lemma aux_fwo_G_zero (hd : 2 ≤ d) {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1) :
    G Ecode 0 = 0 := by
  have hsub : {u : sphere (0 : E d) 1 | alphaE Ecode (u : E d) ≤ 0} ⊆
      ⋃ η ∈ Ecode, {u : sphere (0 : E d) 1 | angle (u : E d) η = 0} := by
    intro u hu
    simp only [mem_ofPred_eq, alphaE] at hu
    split_ifs at hu with hne
    · obtain ⟨η, hη, hinf⟩ := Finset.exists_mem_eq_inf' hne fun η => angle (u : E d) η
      rw [hinf] at hu
      exact mem_iUnion₂.2 ⟨η, hη, le_antisymm hu (angle_nonneg _ _)⟩
    · exact absurd hu (not_le.2 Real.pi_pos)
  have hnull : omega d (⋃ η ∈ Ecode, {u : sphere (0 : E d) 1 | angle (u : E d) η = 0}) = 0 := by
    refine le_antisymm ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_)) bot_le
    exact Finset.sum_eq_zero fun η hη => omega_angle_eq_null hd (hE η hη) le_rfl Real.pi_pos.le
  rw [G, measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]

/-! ### The law of `α_E` is `ρ_E · dx` -/

private lemma aux_fwo_map_Iic (Ecode : Finset (E d)) (a : ℝ) :
    (omega d).map (fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d)) (Iic a) =
      ENNReal.ofReal (G Ecode a) := by
  rw [Measure.map_apply (measurable_alphaE Ecode) measurableSet_Iic, G, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

private lemma aux_fwo_withDensity_Iic (hd : 3 ≤ d) {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hsep : Separated Ecode γ) (a : ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal (fwDensity Ecode x)) (Iic a) =
      ENNReal.ofReal (G Ecode a) := by
  have hpi := Real.pi_pos
  obtain ⟨hdens, -⟩ := fw_density hd Ecode hne hE hγ hsep
  have hint : Integrable (fwDensity Ecode) := by
    have := aux_fwo_integrable_mul hE (f := fun _ => (1 : ℝ)) measurable_const (M := 1)
      (fun x _ => by simp)
    simpa using this
  rw [withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall fun x => aux_fwo_fwDensity_nonneg Ecode x)]
  congr 1
  simp only [fwDensity]
  rw [setIntegral_indicator measurableSet_Icc]
  rcases lt_or_ge a 0 with ha | ha
  · have h : Iic a ∩ Icc (0 : ℝ) π = ∅ :=
      eq_empty_of_forall_notMem fun x hx => absurd (hx.1.trans_lt ha) (not_lt.2 hx.2.1)
    rw [h, Measure.restrict_empty, integral_zero_measure, aux_fwo_G_of_neg Ecode ha]
  · have h : Iic a ∩ Icc (0 : ℝ) π = Icc 0 (min a π) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
      tauto
    have hm0 : 0 ≤ min a π := le_min ha hpi.le
    rw [h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm0,
      ← hdens 0 (min a π) le_rfl hm0 (min_le_right _ _), aux_fwo_G_zero (by omega) hE, sub_zero]
    rcases le_or_gt a π with haπ | haπ
    · rw [min_eq_left haπ]
    · rw [min_eq_right haπ.le, G_pi (by omega), aux_fwo_G_of_pi_le (by omega) Ecode haπ.le]

/-- **The law of `α_E`** is the measure of density `ρ_E` (Theorem FW (i) read as an identity of
measures on `ℝ`). -/
private lemma aux_fwo_map_eq (hd : 3 ≤ d) {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hsep : Separated Ecode γ) :
    (omega d).map (fun u : sphere (0 : E d) 1 => alphaE Ecode (u : E d)) =
      volume.withDensity (fun x => ENNReal.ofReal (fwDensity Ecode x)) :=
  Measure.ext_of_Iic _ _ fun a => by
    rw [aux_fwo_map_Iic, aux_fwo_withDensity_Iic hd hne hE hγ hsep]

/-- `∫ f(α_E) dω = ∫ ρ_E f dx` for every measurable `f` (the pushforward-density identity). -/
private lemma aux_fwo_integral_comp (hd : 3 ≤ d) {Ecode : Finset (E d)} (hne : Ecode.Nonempty)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) {γ : ℝ} (hγ : 0 < γ) (hsep : Separated Ecode γ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ u, f (alphaE Ecode (u : E d)) ∂(omega d) = ∫ x, fwDensity Ecode x * f x := by
  rw [← integral_map (measurable_alphaE Ecode).aemeasurable hf.aestronglyMeasurable,
    aux_fwo_map_eq hd hne hE hγ hsep]
  have hmeas : Measurable fun x => (fwDensity Ecode x).toNNReal :=
    (aux_fwo_measurable_fwDensity hE).real_toNNReal
  rw [show (fun x => ENNReal.ofReal (fwDensity Ecode x)) =
      fun x => ((fwDensity Ecode x).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (aux_fwo_fwDensity_nonneg Ecode x)]

/-! ### The pointwise floor `φ_{d,k} ≤ ρ_E` on `(0, π/2)` -/

/-- Theorem FW (ii) summed over the code: on `(0, π/2)`, `w_FW ≤ σ′_cap · Σ_η Ω_η`, from
`fw_cap_bound`, the class step `capMeasure_arccos_tan_anti` (every wall of `η` is at angle
`≥ γ`) and the count `≤ k − 1` of walls per point. -/
private lemma aux_fwo_wFW_le (hd : 3 ≤ d) {Ecode : Finset (E d)} (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    {γ : ℝ} (hγ : 0 < γ) (hsep : Separated Ecode γ) (hne : Ecode.Nonempty) {t : ℝ} (ht0 : 0 < t)
    (htπ : t < π / 2) :
    wFW d Ecode.card γ t ≤ capDensity d t * ∑ η ∈ Ecode, Omega Ecode η t := by
  have hm1 : 1 ≤ Ecode.card := Finset.card_pos.2 hne
  set C := capMeasure (d - 1) (Real.arccos (Real.tan (γ / 2) / Real.tan t)) with hC
  have hC0 : 0 ≤ C := by
    rw [hC, ← capMeasure_zero (d - 1)]
    exact capMeasure_mono (by omega) ⟨le_rfl, Real.pi_pos.le⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ (Real.arccos_nonneg _)
  have hΩ : ∀ η ∈ Ecode, max 0 (1 - ((Ecode.card : ℝ) - 1) * C) ≤ Omega Ecode η t := by
    intro η hη
    refine max_le (Omega_nonneg _ _ _) ?_
    have hb := fw_cap_bound hd Ecode hE hγ hsep hη ht0 htπ
    have hcard : (((Ecode.erase η).filter (fun η' => angle η η' < 2 * t)).card : ℝ) ≤
        (Ecode.card : ℝ) - 1 := by
      have h1 := Finset.card_filter_le (Ecode.erase η) (fun η' => angle η η' < 2 * t)
      rw [Finset.card_erase_of_mem hη] at h1
      have h2 : (((Ecode.erase η).filter (fun η' => angle η η' < 2 * t)).card : ℝ) ≤
          ((Ecode.card - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hm1, Nat.cast_one] at h2
    have hsum : ∑ η' ∈ (Ecode.erase η).filter (fun η' => angle η η' < 2 * t),
        capMeasure (d - 1) (Real.arccos (Real.tan (angle η η' / 2) / Real.tan t)) ≤
          ((Ecode.card : ℝ) - 1) * C := by
      calc _ ≤ ∑ _η' ∈ (Ecode.erase η).filter (fun η' => angle η η' < 2 * t), C :=
            Finset.sum_le_sum fun η' hη' => by
              obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 hη'
              obtain ⟨hne', hmem'⟩ := Finset.mem_erase.1 hmem
              exact capMeasure_arccos_tan_anti hd hγ (hsep η hη η' hmem' (Ne.symm hne')) hlt htπ
        _ = (((Ecode.erase η).filter (fun η' => angle η η' < 2 * t)).card : ℝ) * C := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Ecode.card : ℝ) - 1) * C := mul_le_mul_of_nonneg_right hcard hC0
    linarith
  have hsumΩ : (Ecode.card : ℝ) * max 0 (1 - ((Ecode.card : ℝ) - 1) * C) ≤
      ∑ η ∈ Ecode, Omega Ecode η t := by
    calc _ = ∑ _η ∈ Ecode, max 0 (1 - ((Ecode.card : ℝ) - 1) * C) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hΩ
  have hcd : 0 ≤ capDensity d t := aux_fwo_capDensity_nonneg ht0.le (by linarith [Real.pi_pos])
  unfold wFW
  rw [← hC]
  calc (Ecode.card : ℝ) * capDensity d t * max 0 (1 - ((Ecode.card : ℝ) - 1) * C) =
        capDensity d t * ((Ecode.card : ℝ) * max 0 (1 - ((Ecode.card : ℝ) - 1) * C)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumΩ hcd

/-- `w_FW ≥ 0` on `[0, π]`. -/
private lemma aux_fwo_wFW_nonneg (m : ℕ) (γ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    0 ≤ wFW d m γ t :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (aux_fwo_capDensity_nonneg ht0 htπ)) (le_max_left _ _)

/-- `φ_{d,k}(0) = 0` (`σ′_cap(0) = 0` once `d ≥ 3`). -/
private lemma aux_fwo_wFW_zero (hd : 3 ≤ d) (m : ℕ) (γ : ℝ) : wFW d m γ 0 = 0 := by
  have : capDensity d 0 = 0 := by
    rw [capDensity, Real.sin_zero, zero_pow (by omega), zero_div]
  rw [wFW, this, mul_zero, zero_mul]

/-- `w₂ − 1 ≥ 0` on `[0, π]`. -/
private lemma aux_fwo_wKernel_sub_one_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ wKernel d 2 x - 1 := by
  rw [sub_nonneg, wKernel]
  exact one_le_pow₀ (one_le_wRad le_rfl hx0 hxπ)

/-! ### `lem:fw-only` -/

/-- **`lem:fw-only`**, first claim: "Let `d ≥ 3` and `k ≥ 1`, and let `E` be a `k`-code at
separation `γ₀`. Then `∫ w₂(α_E) dω ≥ B(d, k)`"; binder-identical to `Sausage.AllD.fw_only`. -/
theorem fw_only_aux {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (Ecode : Finset (E d))
    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0) :
    Bfw d k ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by
  subst hcard
  have hpi := Real.pi_pos
  have hne : Ecode.Nonempty := Finset.card_pos.1 hk
  have hγ := gamma0_pos
  set g : ℝ → ℝ := fun x => wKernel d 2 x - 1 with hg
  have hgmeas : Measurable g := ((measurable_wRad 2).pow_const d).sub measurable_const
  -- `∫ w₂(α_E) = 1 + ∫ (w₂ − 1)(α_E)`
  have h1 : ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) =
      1 + ∫ u, g (alphaE Ecode (u : E d)) ∂(omega d) := by
    have hint := integrable_wKernel Ecode (d := d) (L := 2) (by norm_num)
    have h1' : (omega d).real univ = 1 := by
      rw [measureReal_def, omega_univ (by omega), ENNReal.toReal_one]
    simp only [hg]
    rw [integral_sub hint (integrable_const 1), integral_const, h1', one_smul]
    ring
  -- the pushforward-density identity
  have h2 : ∫ u, g (alphaE Ecode (u : E d)) ∂(omega d) = ∫ x, fwDensity Ecode x * g x :=
    aux_fwo_integral_comp hd hne hE hγ hsep hgmeas
  -- `g ≥ 0` and `|g| ≤ √2^d` on `[0, π]`
  have hg0 : ∀ x ∈ Icc (0 : ℝ) π, 0 ≤ g x := fun x hx =>
    aux_fwo_wKernel_sub_one_nonneg hx.1 hx.2
  have hgM : ∀ x ∈ Icc (0 : ℝ) π, |g x| ≤ Real.sqrt 2 ^ d := by
    intro x hx
    rw [abs_of_nonneg (hg0 x hx)]
    have h0 := one_le_wRad (L := 2) le_rfl hx.1 hx.2
    have hw := wRad_le_sqrt_two (L := 2) hx.1
    have := pow_le_pow_left₀ (by linarith) hw d
    simp only [hg, wKernel]
    linarith
  -- the comparison of integrands: `1_{[0,π/2)} g φ_{d,k} ≤ ρ_E g` pointwise
  have h3 : ∫ x, indicator (Ico 0 (π / 2)) (fun x => g x * wFW d Ecode.card gamma0 x) x ≤
      ∫ x, fwDensity Ecode x * g x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
      (aux_fwo_integrable_mul hE hgmeas hgM) (Filter.Eventually.of_forall fun x => ?_)
    · refine indicator_nonneg (fun x hx => ?_) x
      exact mul_nonneg (hg0 x ⟨hx.1, by linarith [hx.2]⟩)
        (aux_fwo_wFW_nonneg _ _ hx.1 (by linarith [hx.2]))
    · by_cases hx : x ∈ Ico (0 : ℝ) (π / 2)
      · rw [indicator_of_mem hx]
        have hxI : x ∈ Icc (0 : ℝ) π := ⟨hx.1, by linarith [hx.2]⟩
        have hρ : fwDensity Ecode x = capDensity d x * ∑ η ∈ Ecode, Omega Ecode η x :=
          indicator_of_mem hxI _
        change g x * wFW d Ecode.card gamma0 x ≤ fwDensity Ecode x * g x
        rw [hρ, mul_comm (g x)]
        refine mul_le_mul_of_nonneg_right ?_ (hg0 x hxI)
        rcases hx.1.lt_or_eq with h0 | h0
        · exact aux_fwo_wFW_le hd hE hγ hsep hne h0 hx.2
        · rw [← h0, aux_fwo_wFW_zero hd]
          exact mul_nonneg (aux_fwo_capDensity_nonneg le_rfl hpi.le)
            (Finset.sum_nonneg fun η _ => Omega_nonneg _ _ _)
      · rw [indicator_of_notMem hx]
        by_cases hxI : x ∈ Icc (0 : ℝ) π
        · exact mul_nonneg (aux_fwo_fwDensity_nonneg Ecode x) (hg0 x hxI)
        · have : fwDensity Ecode x = 0 := indicator_of_notMem hxI _
          change 0 ≤ fwDensity Ecode x * g x
          rw [this, zero_mul]
  -- the indicator integral is `B(d, k) − 1`
  have h4 : ∫ x, indicator (Ico 0 (π / 2)) (fun x => g x * wFW d Ecode.card gamma0 x) x =
      ∫ x in (0 : ℝ)..(π / 2), (wKernel d 2 x - 1) * wFW d Ecode.card gamma0 x := by
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity)]
  rw [h1, h2, Bfw, ← h4]
  linarith

end Sausage.AllD
