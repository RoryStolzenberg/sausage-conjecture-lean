import SausageLean.Small.DischargeCore
import SausageLean.Small.K4Rate
import SausageLean.Csikos.ProfileRate

/-!
# `lem:box-ineq` `it:box-tuple` from the rate inequality `lem:profile-rate`

* `vd` — the wall rate `v_d(x, γ)` of `lem:profile-rate`;
* `profile_rate` — **`lem:profile-rate`** (PROVED, `Csikos.profile_rate_gram`): the union of the
  caps of a `p`-tuple, `p ≤ d`, grows by at most `Σ_{i<j} ∫_{γ^F_ij}^{γ^E_ij} v_d(x, γ) dγ` when the
  tuple is spread from `F` to `E`;
* `box_tuple` — **`lem:box-ineq` `it:box-tuple`** (PROVED from `profile_rate` and `lem:Cprime`):
  `𝔐(E, 2) ≥ 𝔐(F, 2) − Σ_{i<j} ∫_{γ^F_ij}^{γ^E_ij} q̂_d`.

The proof is the paper's. The layer-cake formula with the substitution `t = r^d` writes
`∫ w_2(α_E) dω = 1 + ∫_1^{√2} d r^{d−1} (G_E(π/2 − a(r)) − G_E(a(r))) dr`, `a(r) = arccos(1/r)`
(`integral_wKernel_two`), and `θ(E) = 1 − G_E(π/2)` (`thetaCode_eq`). With `D = G_E − G_F`,
`D ≥ 0` (`lem:Cprime`) removes the terms at `π/2 − a(r)`, `lem:profile-rate` bounds `D(a(r))` and
`D(π/2)`, Tonelli exchanges the order of integration (`fubini_pair`), and the `r`-integral of
`d r^{d−1} v_d(a(r), γ)` is `(2 − sec²(γ/2))₊^{d/2}/(2π)` by the fundamental theorem of calculus
(`integral_rate_r`); with `v_d(π/2, γ) = 1/(2π)` the combined rate is `q̂_d` (`rate_le_qhat`).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.OneSided

open Sausage Sausage.Small.K4

/-! ### The wall rate and the cited inequality -/

/-- **`v_d(x, γ)` of `lem:profile-rate`**:
`v_d(x, γ) = (1/2π) (1 − cos²x / cos²(γ/2))₊^{(d−2)/2}` for `γ < π`, and `v_d(x, π) = 0`. The
paper defines it for `0 ≤ x ≤ π/2` and `0 ≤ γ ≤ π`; it is continued by `0` beyond `π`. -/
def vd (d : ℕ) (x γ : ℝ) : ℝ :=
  if γ < π then (max 0 (1 - Real.cos x ^ 2 / Real.cos (γ / 2) ^ 2)) ^ (((d : ℝ) - 2) / 2) / (2 * π)
  else 0

/-- **`lem:profile-rate`**: "Let `1 ≤ p ≤ d`, and let `E = (η_1, …, η_p)` and `F = (f_1, …, f_p)`
be `p`-tuples of pairwise distinct points of `S^{d−1}` with `⟨f_i, f_j⟩ ≥ ⟨η_i, η_j⟩` for all
`i < j`. Write `γ^E_ij = ∠(η_i, η_j)` and `γ^F_ij = ∠(f_i, f_j)` [...]. Then for every
`x ∈ [0, π/2]`,
`ω(⋃_i cap(η_i, x)) − ω(⋃_i cap(f_i, x)) ≤ Σ_{i<j} ∫_{γ^F_ij}^{γ^E_ij} v_d(x, γ) dγ`."
PROVED — `Csikos.profile_rate_gram`, the paper's proof: the first-variation formula
`cor:first-variation` along the path of `lem:gram-path`, each wall bounded by the `(d − 2)`-ball
`Ĥ_i ∩ Ĥ_j ∩ B^d`. Its rate `Csikos.vdRate` is `vd` by definition. The double sum over `i < j` is
the paper's `Σ_{i<j}`; the hypotheses are those of `lem:Cprime`. -/
theorem profile_rate {d p : ℕ} (hd : 3 ≤ d) (hp : 1 ≤ p) (hpd : p ≤ d) (η f : Fin p → E d)
    (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    (omega d).real (⋃ i, cap (η i) x) - (omega d).real (⋃ i, cap (f i) x) ≤
      ∑ i, ∑ j, if i < j then ∫ γ in angle (f i) (f j)..angle (η i) (η j), vd d x γ else 0 :=
  Csikos.profile_rate_gram hd hp hpd η f hη hf hηi hfi hle hx0 hx

/-! ### `G_E`, `θ(E)` and null level sets -/

/-- `G_E(x)` of the code of a tuple is the measure of the union of the caps of its points. -/
theorem G_image {d p : ℕ} (hp : 1 ≤ p) (e : Fin p → E d) (x : ℝ) :
    G (Finset.univ.image e) x = (omega d).real (⋃ i, cap (e i) x) := by
  have hne : (Finset.univ.image e).Nonempty :=
    ⟨e ⟨0, hp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  unfold G
  congr 1
  ext u
  simp only [mem_ofPred_eq, mem_iUnion]
  rw [alphaE, dite_eq_left hne, Finset.inf'_le_iff]
  constructor
  · rintro ⟨η, hη, h⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i), h⟩

/-- The level sets `{α_E = x}` are `ω`-null: they lie in finitely many cap boundaries. -/
theorem alphaE_eq_null {d : ℕ} (hd : 2 ≤ d) {D : Finset (E d)} (hne : D.Nonempty)
    (hD : ∀ η ∈ D, ‖η‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π) :
    omega d {u : sphere (0 : E d) 1 | alphaE D (u : E d) = x} = 0 := by
  refine measure_mono_null (t := ⋃ η ∈ D, {u : sphere (0 : E d) 1 | angle (u : E d) η = x})
    ?_ ((measure_biUnion_null_iff D.countable_toSet).2 fun η hη =>
      omega_angle_eq_null hd (hD η hη) hx0 hx)
  intro u hu
  have hu' : D.inf' hne (fun η => angle (u : E d) η) = x := by
    simpa only [mem_ofPred_eq, alphaE, dite_eq_left hne] using hu
  obtain ⟨η, hη, heq⟩ := Finset.exists_mem_eq_inf' hne (fun η => angle (u : E d) η)
  exact mem_iUnion₂.2 ⟨η, hη, show angle (u : E d) η = x by rw [← hu', heq]⟩

/-- `ω{α_E < x} = G_E(x)` for `x ∈ [0, π]`. -/
theorem measureReal_alphaE_lt {d : ℕ} (hd : 2 ≤ d) {D : Finset (E d)} (hne : D.Nonempty)
    (hD : ∀ η ∈ D, ‖η‖ = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π) :
    (omega d).real {u : sphere (0 : E d) 1 | alphaE D (u : E d) < x} = G D x := by
  unfold G
  rw [measureReal_def, measureReal_def]
  congr 1
  apply measure_congr
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun u hu => ?_) measure_empty
    simp only [mem_sdiff, mem_ofPred_eq] at hu
    exact absurd hu.1.le hu.2
  · refine measure_mono_null (fun u hu => ?_) (alphaE_eq_null hd hne hD hx0 hx)
    simp only [mem_sdiff, mem_ofPred_eq, not_lt] at hu ⊢
    exact le_antisymm hu.1 hu.2

/-- **`θ(E) = 1 − G_E(π/2)`** (the level set `{α_E = π/2}` is null). -/
theorem thetaCode_eq {d : ℕ} (hd : 2 ≤ d) {D : Finset (E d)} (hne : D.Nonempty)
    (hD : ∀ η ∈ D, ‖η‖ = 1) : thetaCode D = 1 - G D (π / 2) := by
  have hmeas : MeasurableSet {u : sphere (0 : E d) 1 | alphaE D (u : E d) ≤ π / 2} :=
    measurableSet_le (measurable_alphaE D) measurable_const
  have hcongr : omega d {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE D (u : E d)} =
      omega d {u : sphere (0 : E d) 1 | alphaE D (u : E d) ≤ π / 2}ᶜ := by
    apply measure_congr
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun u hu => ?_)
        (alphaE_eq_null hd hne hD (x := π / 2) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]))
      simp only [mem_sdiff, mem_ofPred_eq, mem_compl_iff, not_not] at hu ⊢
      exact le_antisymm hu.2 hu.1
    · refine measure_mono_null (fun u hu => ?_) measure_empty
      simp only [mem_sdiff, mem_ofPred_eq, mem_compl_iff, not_le] at hu
      exact absurd hu.1.le (not_le.2 hu.2)
  unfold thetaCode G
  rw [measureReal_def, hcongr, ← measureReal_def, measureReal_compl hmeas,
    show (omega d).real univ = 1 by rw [measureReal_def, omega_univ (by omega), ENNReal.toReal_one]]

/-! ### The layer-cake formula for `∫ w_2(α_E) dω` -/

/-- `a(r) = arccos(1/r) ≤ π/4` for `0 < r ≤ √2`. -/
theorem arccos_inv_le_pi_div_four {r : ℝ} (hr : 0 < r) (hr2 : r ≤ Real.sqrt 2) :
    Real.arccos (1 / r) ≤ π / 4 := by
  have h : Real.cos (π / 4) ≤ 1 / r := by
    rw [Real.cos_pi_div_four, le_div_iff₀ hr]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  calc Real.arccos (1 / r) ≤ Real.arccos (Real.cos (π / 4)) := Real.arccos_le_arccos h
    _ = π / 4 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- `r ↦ arccos(1/r)` is monotone on `(0, ∞)`. -/
theorem arccos_inv_mono {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') :
    Real.arccos (1 / r) ≤ Real.arccos (1 / r') :=
  Real.arccos_le_arccos (one_div_le_one_div_of_le hr hrr)

/-- **The superlevel sets of the kernel radius at `L = 2`**: for `1 < r ≤ √2` and `x ∈ [0, π]`,
`r ≤ w_2(x)^{1/d}` (that is, `r ≤ min(sec x, csc x, √2)` below `π/2`, `r ≤ 1` beyond) iff
`a(r) ≤ x ≤ π/2 − a(r)`, `a(r) = arccos(1/r)`. -/
theorem le_wRad_two_iff {r x : ℝ} (hr1 : 1 < r) (hr2 : r ≤ Real.sqrt 2) (hx0 : 0 ≤ x)
    (hxπ : x ≤ π) :
    r ≤ wRad 2 x ↔ Real.arccos (1 / r) ≤ x ∧ x ≤ π / 2 - Real.arccos (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hinv0 : 0 < 1 / r := by positivity
  have hinv1 : 1 / r < 1 := (div_lt_one hr0).2 hr1
  have ha0 : 0 < Real.arccos (1 / r) := Real.arccos_pos.2 hinv1
  have hcosa : Real.cos (Real.arccos (1 / r)) = 1 / r := Real.cos_arccos (by linarith) hinv1.le
  have hasin := Real.arccos_eq_pi_div_two_sub_arcsin (1 / r)
  constructor
  · intro h
    have hx2 : x < π / 2 := by
      by_contra hc
      rw [wRad_of_half_pi_le (not_lt.1 hc)] at h
      linarith
    rw [wRad, ite_eq_left hx2, le_min_iff, le_min_iff] at h
    obtain ⟨⟨hsec, -⟩, hcsc⟩ := h
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
    have hcx : Real.cos x ≤ 1 / r := by
      rw [le_div_iff₀ hcos] at hsec
      rw [le_div_iff₀ hr0]
      linarith [mul_comm r (Real.cos x)]
    refine ⟨?_, ?_⟩
    · calc Real.arccos (1 / r) ≤ Real.arccos (Real.cos x) := Real.arccos_le_arccos hcx
        _ = x := Real.arccos_cos hx0 hxπ
    · have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ
      unfold cscCap at hcsc
      split_ifs at hcsc with hs
      · exfalso
        have hx00 : x = 0 :=
          (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)).1 hs
        rw [hx00, Real.cos_zero] at hcx
        linarith
      · have hsin : 0 < Real.sin x := lt_of_le_of_ne hsin0 (Ne.symm hs)
        have h1 : Real.sin x ≤ 1 / r := (le_one_div hr0 hsin).1 (le_min_iff.1 hcsc).1
        have h2 : x ≤ Real.arcsin (1 / r) :=
          (Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], hx2.le⟩
            ⟨by linarith, hinv1.le⟩).2 h1
        linarith
  · rintro ⟨ha, hb⟩
    have hx2 : x < π / 2 := by linarith
    have hxpos : 0 < x := by linarith
    rw [wRad, ite_eq_left hx2]
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith)
    refine le_min (le_min ?_ hr2) ?_
    · have hcx : Real.cos x ≤ 1 / r := by
        rw [← hcosa]; exact Real.cos_le_cos_of_nonneg_of_le_pi ha0.le hxπ ha
      rw [le_div_iff₀ hcos]
      rw [le_div_iff₀ hr0] at hcx
      linarith [mul_comm r (Real.cos x)]
    · unfold cscCap
      rw [ite_eq_right hsin.ne']
      refine le_min ?_ hr2
      rw [le_one_div hr0 hsin]
      calc Real.sin x ≤ Real.sin (π / 2 - Real.arccos (1 / r)) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hb
        _ = 1 / r := by rw [Real.sin_pi_div_two_sub, hcosa]

/-- **The measure of a superlevel set of `w_2(α_E)`**: for `1 < r ≤ √2`,
`ω{r^d ≤ w_2(α_E)} = G_E(π/2 − a(r)) − G_E(a(r))`. -/
theorem superlevel_measure {d : ℕ} (hd : 2 ≤ d) {D : Finset (E d)} (hne : D.Nonempty)
    (hD : ∀ η ∈ D, ‖η‖ = 1) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ Real.sqrt 2) :
    (omega d).real {u : sphere (0 : E d) 1 | r ^ d ≤ wKernel d 2 (alphaE D (u : E d))} =
      G D (π / 2 - Real.arccos (1 / r)) - G D (Real.arccos (1 / r)) := by
  have hr0 : 0 < r := by linarith
  have ha4 := arccos_inv_le_pi_div_four hr0 hr2
  have ha0 := Real.arccos_nonneg (1 / r)
  have hset : {u : sphere (0 : E d) 1 | r ^ d ≤ wKernel d 2 (alphaE D (u : E d))} =
      {u : sphere (0 : E d) 1 | alphaE D (u : E d) ≤ π / 2 - Real.arccos (1 / r)} \
        {u : sphere (0 : E d) 1 | alphaE D (u : E d) < Real.arccos (1 / r)} := by
    ext u
    have h0 := alphaE_nonneg D (u : E d)
    have hπ := alphaE_le_pi D (u : E d)
    have hw0 : 0 ≤ wRad 2 (alphaE D (u : E d)) := zero_le_one.trans (one_le_wRad le_rfl h0 hπ)
    simp only [mem_ofPred_eq, mem_sdiff, not_lt, wKernel]
    rw [pow_le_pow_iff_left₀ hr0.le hw0 (by omega), le_wRad_two_iff hr1 hr2 h0 hπ]
    tauto
  have hsub : {u : sphere (0 : E d) 1 | alphaE D (u : E d) < Real.arccos (1 / r)} ⊆
      {u : sphere (0 : E d) 1 | alphaE D (u : E d) ≤ π / 2 - Real.arccos (1 / r)} := by
    intro u hu
    simp only [mem_ofPred_eq] at hu ⊢
    linarith
  rw [hset, measureReal_sdiff hsub (measurableSet_lt (measurable_alphaE D) measurable_const),
    measureReal_alphaE_lt hd hne hD ha0 (by linarith [Real.pi_pos])]
  rfl

/-- **The layer-cake formula at `L = 2`** (the substitution `t = r^d` of `lem:box-ineq`'s proof):
`∫ w_2(α_E) dω = 1 + ∫_1^{√2} d r^{d−1} (G_E(π/2 − a(r)) − G_E(a(r))) dr`, `a(r) = arccos(1/r)`,
for a nonempty code of unit vectors. -/
theorem integral_wKernel_two {d : ℕ} (hd : 3 ≤ d) {D : Finset (E d)} (hne : D.Nonempty)
    (hD : ∀ η ∈ D, ‖η‖ = 1) :
    ∫ u, wKernel d 2 (alphaE D (u : E d)) ∂(omega d) =
      1 + ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) *
        (G D (π / 2 - Real.arccos (1 / r)) - G D (Real.arccos (1 / r))) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  set M : ℝ := Real.sqrt 2 ^ d with hM
  have hM1 : 1 ≤ M := one_le_pow₀ hs2
  have hw1 : ∀ u : sphere (0 : E d) 1, 1 ≤ wRad 2 (alphaE D (u : E d)) := fun u =>
    one_le_wRad le_rfl (alphaE_nonneg _ _) (alphaE_le_pi _ _)
  have hf1 : ∀ u : sphere (0 : E d) 1, 1 ≤ wKernel d 2 (alphaE D (u : E d)) := fun u =>
    one_le_pow₀ (hw1 u)
  have hfM : ∀ u : sphere (0 : E d) 1, wKernel d 2 (alphaE D (u : E d)) ≤ M := fun u =>
    pow_le_pow_left₀ (zero_le_one.trans (hw1 u)) (wRad_le_sqrt_two (alphaE_nonneg _ _)) d
  have hlc := (integrable_wKernel D (show (0 : ℝ) ≤ 2 by norm_num)).integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall fun u => zero_le_one.trans (hf1 u))
    (Filter.Eventually.of_forall fun u => hfM u)
  set g : ℝ → ℝ := fun t =>
    (omega d).real {u : sphere (0 : E d) 1 | t ≤ wKernel d 2 (alphaE D (u : E d))} with hg
  have hganti : Antitone g := fun t t' htt' => measureReal_mono fun u hu => htt'.trans hu
  have hgint : ∀ a b : ℝ, IntegrableOn g (Icc a b) := fun a b =>
    (hganti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h01 : ∫ t in Ioc (0 : ℝ) 1, g t = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ)) fun t ht => ?_]
    · rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc]
      norm_num
    · simp only [hg]
      have : {u : sphere (0 : E d) 1 | t ≤ wKernel d 2 (alphaE D (u : E d))} = univ :=
        eq_univ_of_forall fun u => ht.2.trans (hf1 u)
      rw [this, measureReal_def, omega_univ hd1, ENNReal.toReal_one]
  have h1M : ∫ t in Ioc (1 : ℝ) M, g t = ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) *
      (G D (π / 2 - Real.arccos (1 / r)) - G D (Real.arccos (1 / r))) := by
    have himg : (fun v : ℝ => v ^ d) '' Icc 1 (Real.sqrt 2) = Icc 1 M := by
      apply Set.Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨one_le_pow₀ hv.1, pow_le_pow_left₀ (by linarith [hv.1]) hv.2 d⟩
      · have := intermediate_value_Icc hs2 (continuous_pow d).continuousOn
        simpa [one_pow] using this
    have hinj : Set.InjOn (fun v : ℝ => v ^ d) (Icc 1 (Real.sqrt 2)) := by
      intro v hv w hw hvw
      exact (pow_left_inj₀ (by linarith [hv.1]) (by linarith [hw.1]) (by omega)).1 hvw
    have hcv := integral_image_eq_integral_abs_deriv_smul (s := Icc 1 (Real.sqrt 2))
      (f := fun v : ℝ => v ^ d) (f' := fun v => (d : ℝ) * v ^ (d - 1)) measurableSet_Icc
      (fun v _ => (hasDerivAt_pow d v).hasDerivWithinAt) hinj g
    rw [himg] at hcv
    rw [← integral_Icc_eq_integral_Ioc, hcv, integral_Icc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hs2, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    simp only [smul_eq_mul, hg]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hv.1]) _)),
      superlevel_measure hd2 hne hD hv.1 hv.2.le]
  rw [hlc, ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hM1,
    setIntegral_union (Set.Ioc_disjoint_Ioc.2 (by rw [min_eq_left hM1, max_eq_right zero_le_one]))
      measurableSet_Ioc ((hgint 0 1).mono_set Ioc_subset_Icc_self)
      ((hgint 1 M).mono_set Ioc_subset_Icc_self)]
  exact congrArg₂ (· + ·) h01 h1M

/-- **`𝔐(E, 2)` in layer form**:
`𝔐(E, 2) = K_d (1 + ∫_1^{√2} d r^{d−1} (G_E(π/2 − a(r)) − G_E(a(r))) dr)
  + (2 − K_d)(1 − G_E(π/2)) − 2`. -/
theorem Mnear_two_eq {d : ℕ} (hd : 3 ≤ d) {D : Finset (E d)} (hne : D.Nonempty)
    (hD : ∀ η ∈ D, ‖η‖ = 1) :
    Mnear d D 2 = K d * (1 + ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) *
        (G D (π / 2 - Real.arccos (1 / r)) - G D (Real.arccos (1 / r)))) +
      (2 - K d) * (1 - G D (π / 2)) - 2 := by
  rw [Mnear, integral_wKernel_two hd hne hD, thetaCode_eq (by omega) hne hD]


/-- The two layer integrands are interval integrable on `[1, √2]` (`G_E` is monotone, `a(r)` is
monotone, the weight `d r^{d−1}` is continuous). -/
theorem intervalIntegrable_layer {d : ℕ} (D : Finset (E d)) :
    IntervalIntegrable (fun r => (d : ℝ) * r ^ (d - 1) * G D (π / 2 - Real.arccos (1 / r)))
        volume 1 (Real.sqrt 2) ∧
      IntervalIntegrable (fun r => (d : ℝ) * r ^ (d - 1) * G D (Real.arccos (1 / r)))
        volume 1 (Real.sqrt 2) := by
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hGmono : Monotone (G D) := fun x y h => measureReal_mono fun u hu => le_trans hu h
  have hwt : ContinuousOn (fun r : ℝ => (d : ℝ) * r ^ (d - 1)) (uIcc 1 (Real.sqrt 2)) :=
    (continuous_const.mul (continuous_pow _)).continuousOn
  have hmono : MonotoneOn (fun r => G D (Real.arccos (1 / r))) (uIcc 1 (Real.sqrt 2)) := by
    intro r hr r' hr' hrr
    rw [uIcc_of_le hs2] at hr hr'
    exact hGmono (arccos_inv_mono (by linarith [hr.1]) hrr)
  have hanti : AntitoneOn (fun r => G D (π / 2 - Real.arccos (1 / r))) (uIcc 1 (Real.sqrt 2)) := by
    intro r hr r' hr' hrr
    rw [uIcc_of_le hs2] at hr hr'
    exact hGmono (by linarith [arccos_inv_mono (by linarith [hr.1] : (0 : ℝ) < r) hrr])
  exact ⟨hanti.intervalIntegrable.continuousOn_mul hwt,
    hmono.intervalIntegrable.continuousOn_mul hwt⟩

/-! ### The wall rate: bounds, measurability, its `r`-integral -/

theorem vd_nonneg (d : ℕ) (x γ : ℝ) : 0 ≤ vd d x γ := by
  unfold vd
  split_ifs
  · exact div_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (by positivity)
  · exact le_rfl

/-- `v_d ≤ 1/(2π)`. -/
theorem vd_le {d : ℕ} (hd : 2 ≤ d) (x γ : ℝ) : vd d x γ ≤ 1 / (2 * π) := by
  unfold vd
  split_ifs
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have hb : max 0 (1 - Real.cos x ^ 2 / Real.cos (γ / 2) ^ 2) ≤ 1 :=
      max_le zero_le_one
        (by have := div_nonneg (sq_nonneg (Real.cos x)) (sq_nonneg (Real.cos (γ / 2))); linarith)
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact Real.rpow_le_one (le_max_left _ _) hb (by linarith)
  · positivity

theorem measurable_vd (d : ℕ) : Measurable (Function.uncurry (vd d)) := by
  have h : Function.uncurry (vd d) = fun z : ℝ × ℝ => if z.2 < π then
      (max 0 (1 - Real.cos z.1 ^ 2 / Real.cos (z.2 / 2) ^ 2)) ^ (((d : ℝ) - 2) / 2) / (2 * π)
      else 0 := by
    funext z; rfl
  rw [h]
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) ?_ measurable_const
  fun_prop

theorem intervalIntegrable_vd {d : ℕ} (hd : 2 ≤ d) (x a b : ℝ) :
    IntervalIntegrable (vd d x) volume a b := by
  have hm : Measurable (vd d x) := (measurable_vd d).comp (measurable_const.prodMk measurable_id)
  refine (intervalIntegrable_const (c := 1 / (2 * π))).mono_fun hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (vd_nonneg d x γ),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  exact vd_le hd x γ

/-- The fundamental theorem of calculus for `r ↦ (r² − σ)₊^{d/2}`, whose derivative is
`d r (r² − σ)₊^{(d−2)/2}` away from `r = √σ`: for `σ ≥ 1`,
`∫_1^{√2} d r (r² − σ)₊^{(d−2)/2} dr / (2π) = (2 − σ)₊^{d/2} / (2π)`. -/
theorem integral_ftc_aux {d : ℕ} (hd : 3 ≤ d) {σ : ℝ} (hσ1 : 1 ≤ σ) :
    ∫ r in (1 : ℝ)..Real.sqrt 2,
        (d : ℝ) * r * (max 0 (r ^ 2 - σ)) ^ (((d : ℝ) - 2) / 2) / (2 * π) =
      (max 0 (2 - σ)) ^ ((d : ℝ) / 2) / (2 * π) := by
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 < ((d : ℝ) - 2) / 2 := by linarith
  have hp0 : 0 < (d : ℝ) / 2 := by positivity
  have hcont : Continuous fun r : ℝ => (max 0 (r ^ 2 - σ)) ^ ((d : ℝ) / 2) / (2 * π) :=
    ((continuous_const.max ((continuous_pow 2).sub continuous_const)).rpow_const
      fun _ => Or.inr hp0.le).div_const _
  have hcont' : Continuous fun r : ℝ =>
      (d : ℝ) * r * (max 0 (r ^ 2 - σ)) ^ (((d : ℝ) - 2) / 2) / (2 * π) :=
    ((continuous_const.mul continuous_id).mul
      ((continuous_const.max ((continuous_pow 2).sub continuous_const)).rpow_const
        fun _ => Or.inr hq0.le)).div_const _
  rw [integral_eq_of_hasDerivAt_off_countable_of_le
    (fun r : ℝ => (max 0 (r ^ 2 - σ)) ^ ((d : ℝ) / 2) / (2 * π)) _ hs2
    (Set.countable_singleton (Real.sqrt σ)) hcont.continuousOn ?_ (hcont'.intervalIntegrable _ _)]
  · have h1 : max 0 ((1 : ℝ) ^ 2 - σ) = 0 := max_eq_left (by linarith)
    simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), h1, Real.zero_rpow hp0.ne', zero_div,
      sub_zero]
  · intro r hr
    obtain ⟨⟨hr1, -⟩, hrs⟩ := hr
    have hr0 : 0 < r := by linarith
    have hne : r ^ 2 ≠ σ := by
      intro h
      exact hrs (by rw [Set.mem_singleton_iff, ← h, Real.sqrt_sq hr0.le])
    have hcs : Continuous fun y : ℝ => y ^ 2 - σ := (continuous_pow 2).sub continuous_const
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : (fun y : ℝ => (max 0 (y ^ 2 - σ)) ^ ((d : ℝ) / 2) / (2 * π)) =ᶠ[nhds r]
          fun _ => (0 : ℝ) := by
        have : ∀ᶠ y in nhds r, y ^ 2 - σ < 0 :=
          hcs.continuousAt.eventually (gt_mem_nhds (by linarith))
        filter_upwards [this] with y hy
        rw [max_eq_left hy.le, Real.zero_rpow hp0.ne', zero_div]
      have hval : (d : ℝ) * r * (max 0 (r ^ 2 - σ)) ^ (((d : ℝ) - 2) / 2) / (2 * π) = 0 := by
        rw [max_eq_left (by linarith), Real.zero_rpow hq0.ne']; simp
      rw [hval]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    · have hpos : 0 < r ^ 2 - σ := by linarith
      have hev : (fun y : ℝ => (max 0 (y ^ 2 - σ)) ^ ((d : ℝ) / 2) / (2 * π)) =ᶠ[nhds r]
          fun y => (y ^ 2 - σ) ^ ((d : ℝ) / 2) / (2 * π) := by
        have : ∀ᶠ y in nhds r, 0 < y ^ 2 - σ := hcs.continuousAt.eventually (lt_mem_nhds hpos)
        filter_upwards [this] with y hy
        rw [max_eq_right hy.le]
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - σ) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).sub_const σ
      have hder := (h1.rpow_const (p := (d : ℝ) / 2) (Or.inl hpos.ne')).div_const (2 * π)
      have hval : 2 * r * ((d : ℝ) / 2) * (r ^ 2 - σ) ^ ((d : ℝ) / 2 - 1) / (2 * π) =
          (d : ℝ) * r * (max 0 (r ^ 2 - σ)) ^ (((d : ℝ) - 2) / 2) / (2 * π) := by
        rw [max_eq_right hpos.le, show (d : ℝ) / 2 - 1 = ((d : ℝ) - 2) / 2 by ring]
        ring
      rw [← hval]
      exact hder.congr_of_eventuallyEq hev

/-- **The `r`-integral of the wall rate** (`lem:box-ineq`'s proof): for `0 ≤ γ < π`,
`∫_1^{√2} d r^{d−1} v_d(a(r), γ) dr = (2 − sec²(γ/2))₊^{d/2} / (2π)`, `a(r) = arccos(1/r)`. -/
theorem integral_rate_r {d : ℕ} (hd : 3 ≤ d) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < π) :
    ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ =
      (max 0 (2 - 1 / Real.cos (γ / 2) ^ 2)) ^ ((d : ℝ) / 2) / (2 * π) := by
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc : 0 < Real.cos (γ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc1 : Real.cos (γ / 2) ≤ 1 := Real.cos_le_one _
  have hσ1 : 1 ≤ 1 / Real.cos (γ / 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith
  rw [← integral_ftc_aux hd hσ1]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs2] at hr
  have hr0 : 0 < r := by linarith [hr.1]
  have hcos : Real.cos (Real.arccos (1 / r)) = 1 / r :=
    Real.cos_arccos (by linarith [show (0 : ℝ) < 1 / r by positivity]) ((div_le_one hr0).2 hr.1)
  have hbase : 1 - (1 / r) ^ 2 / Real.cos (γ / 2) ^ 2 =
      (r ^ 2 - 1 / Real.cos (γ / 2) ^ 2) / r ^ 2 := by
    field_simp
  have hmax : max 0 ((r ^ 2 - 1 / Real.cos (γ / 2) ^ 2) / r ^ 2) =
      max 0 (r ^ 2 - 1 / Real.cos (γ / 2) ^ 2) / r ^ 2 := by
    rw [← max_div_div_right (by positivity : (0 : ℝ) ≤ r ^ 2), zero_div]
  have hpow : (r ^ 2) ^ (((d : ℝ) - 2) / 2) = r ^ (d - 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast r (d - 2)]
    congr 1
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  have hd1 : r ^ (d - 1) = r ^ (d - 2) * r := by
    rw [← pow_succ]; congr 1; omega
  have hrd : 0 < r ^ (d - 2) := by positivity
  rw [vd, ite_eq_left hγ, hcos, hbase, hmax, Real.div_rpow (le_max_left _ _) (by positivity), hpow,
    hd1]
  field_simp

/-- **The combined rate is `q̂_d`** (`lem:box-ineq`'s proof: `χ(γ) = q̂_d(γ)`): for
`0 ≤ γ ≤ π`, `K_d ∫_1^{√2} d r^{d−1} v_d(a(r), γ) dr + (2 − K_d) v_d(π/2, γ) ≤ q̂_d(γ)`, with
equality for `γ < π`. -/
theorem rate_le_qhat {d : ℕ} (hd : 3 ≤ d) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ π) :
    K d * (∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ) +
      (2 - K d) * vd d (π / 2) γ ≤ qhat d γ := by
  have hK := K_mem_Icc (show 2 ≤ d by omega)
  have hp0 : 0 < (d : ℝ) / 2 := by positivity
  rcases hγ.lt_or_eq with hlt | rfl
  · rw [integral_rate_r hd hγ0 hlt]
    have hv : vd d (π / 2) γ = 1 / (2 * π) := by
      rw [vd, ite_eq_left hlt, Real.cos_pi_div_two]; simp
    have hc : 0 < Real.cos (γ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcg : 1 + Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 := by
      rw [Real.cos_sq (γ / 2), show 2 * (γ / 2) = γ by ring]; ring
    have h1 : 0 < 1 + Real.cos γ := by rw [hcg]; positivity
    have h2 : 2 - 1 / Real.cos (γ / 2) ^ 2 = 2 * Real.cos γ / (1 + Real.cos γ) := by
      rw [hcg]; field_simp; linarith
    rw [hv, h2]
    unfold qhat
    split_ifs with h
    · have hcos0 : 0 ≤ Real.cos γ :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h
      rw [max_eq_right (two_mul_div_one_add_nonneg hcos0)]
      apply le_of_eq
      field_simp
      ring
    · have hcos : Real.cos γ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h) (by linarith)
      rw [max_eq_left (div_neg_of_neg_of_pos (by linarith) h1).le, Real.zero_rpow hp0.ne']
      apply le_of_eq
      field_simp
      ring
  · have hv0 : ∀ x, vd d x π = 0 := fun x => by rw [vd, ite_eq_right (lt_irrefl π)]
    simp only [hv0, mul_zero, intervalIntegral.integral_zero, add_zero]
    exact qhat_nonneg hK.1 hK.2 Real.pi_pos.le

/-- **Tonelli on one pair** (`lem:box-ineq`'s proof): the bounded measurable integrand
`d r^{d−1} v_d(a(r), γ)` on `[1, √2] × [g₀, g₁]` may be integrated in either order, and both
partial integrals are integrable. -/
theorem fubini_pair {d : ℕ} (hd : 3 ≤ d) {g0 g1 : ℝ} (h01 : g0 ≤ g1) :
    IntervalIntegrable
        (fun r => (d : ℝ) * r ^ (d - 1) * ∫ γ in g0..g1, vd d (Real.arccos (1 / r)) γ)
        volume 1 (Real.sqrt 2) ∧
      IntervalIntegrable (fun γ => ∫ r in (1 : ℝ)..Real.sqrt 2,
        (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ) volume g0 g1 ∧
      ∫ r in (1 : ℝ)..Real.sqrt 2,
          (d : ℝ) * r ^ (d - 1) * ∫ γ in g0..g1, vd d (Real.arccos (1 / r)) γ =
        ∫ γ in g0..g1, ∫ r in (1 : ℝ)..Real.sqrt 2,
          (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ := by
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  let F : ℝ → ℝ → ℝ := fun r γ => (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ
  let μ := volume.restrict (Ioc (1 : ℝ) (Real.sqrt 2))
  let ν := volume.restrict (Ioc g0 g1)
  have hmeas : Measurable (Function.uncurry F) := by
    have : Measurable fun z : ℝ × ℝ => vd d (Real.arccos (1 / z.1)) z.2 :=
      (measurable_vd d).comp ((Real.continuous_arccos.measurable.comp
        (measurable_const.div measurable_fst)).prodMk measurable_snd)
    exact (measurable_const.mul (measurable_fst.pow_const _)).mul this
  have hae : ∀ᵐ z ∂(μ.prod ν), z ∈ Ioc (1 : ℝ) (Real.sqrt 2) ×ˢ Ioc g0 g1 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hint : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((d : ℝ) * Real.sqrt 2 ^ (d - 1) * (1 / (2 * π))) (hae.mono fun z hz => ?_)
    obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
    have hz0 : 0 ≤ z.1 := by linarith
    change ‖F z.1 z.2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _))
      (vd_nonneg _ _ _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz2 _) (Nat.cast_nonneg _))
      (vd_le (by omega) _ _) (vd_nonneg _ _ _) (by positivity)
  have hin : ∀ r, ∫ γ in g0..g1, F r γ =
      (d : ℝ) * r ^ (d - 1) * ∫ γ in g0..g1, vd d (Real.arccos (1 / r)) γ := fun r =>
    intervalIntegral.integral_const_mul _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs2]
    refine hint.integral_prod_left.congr (Filter.Eventually.of_forall fun r => ?_)
    change ∫ γ, F r γ ∂ν = _
    rw [← intervalIntegral.integral_of_le h01, hin]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01]
    refine hint.integral_prod_right.congr (Filter.Eventually.of_forall fun γ => ?_)
    change ∫ r, F r γ ∂μ = _
    rw [← intervalIntegral.integral_of_le hs2]
  · have hsw := integral_integral_swap hint
    simp_rw [← hin]
    rw [intervalIntegral.integral_of_le hs2, intervalIntegral.integral_of_le h01]
    simp_rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le hs2]
    exact hsw

/-! ### The paper's double sum over pairs -/

/-- The paper's double sum `Σ_{i<j}` over the pairs of a `p`-tuple. -/
def pairSum {p : ℕ} (h : Fin p → Fin p → ℝ) : ℝ := ∑ i, ∑ j, if i < j then h i j else 0

theorem pairSum_mono {p : ℕ} {h h' : Fin p → Fin p → ℝ} (hh : ∀ i j, i < j → h i j ≤ h' i j) :
    pairSum h ≤ pairSum h' :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    split_ifs with hij
    · exact hh i j hij
    · exact le_rfl

theorem pairSum_congr {p : ℕ} {h h' : Fin p → Fin p → ℝ} (hh : ∀ i j, i < j → h i j = h' i j) :
    pairSum h = pairSum h' :=
  le_antisymm (pairSum_mono fun i j hij => (hh i j hij).le)
    (pairSum_mono fun i j hij => (hh i j hij).ge)

theorem pairSum_lin {p : ℕ} (a b : ℝ) (h h' : Fin p → Fin p → ℝ) :
    a * pairSum h + b * pairSum h' = pairSum fun i j => a * h i j + b * h' i j := by
  simp only [pairSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem intervalIntegrable_ite {p : ℕ} {a b : ℝ} (H : Fin p → Fin p → ℝ → ℝ)
    (hH : ∀ i j, i < j → IntervalIntegrable (H i j) volume a b) (i j : Fin p) :
    IntervalIntegrable (fun r => if i < j then H i j r else 0) volume a b := by
  by_cases hij : i < j
  · simpa only [hij, ite_true] using hH i j hij
  · simpa only [hij, ite_false] using (intervalIntegrable_const (c := (0 : ℝ)))

theorem intervalIntegrable_pairSum {p : ℕ} {a b : ℝ} (H : Fin p → Fin p → ℝ → ℝ)
    (hH : ∀ i j, i < j → IntervalIntegrable (H i j) volume a b) :
    IntervalIntegrable (fun r => pairSum fun i j => H i j r) volume a b := by
  have hrow : ∀ i : Fin p, IntervalIntegrable (fun r => ∑ j, if i < j then H i j r else 0)
      volume a b := fun i => by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => intervalIntegrable_ite H hH i j) using 1
    funext r
    simp [Finset.sum_apply]
  convert IntervalIntegrable.sum Finset.univ (fun i _ => hrow i) using 1
  funext r
  simp [pairSum, Finset.sum_apply]

theorem integral_pairSum {p : ℕ} {a b : ℝ} (H : Fin p → Fin p → ℝ → ℝ)
    (hH : ∀ i j, i < j → IntervalIntegrable (H i j) volume a b) :
    ∫ r in a..b, (pairSum fun i j => H i j r) = pairSum fun i j => ∫ r in a..b, H i j r := by
  have hrow : ∀ i : Fin p, IntervalIntegrable (fun r => ∑ j, if i < j then H i j r else 0)
      volume a b := fun i => by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => intervalIntegrable_ite H hH i j) using 1
    funext r
    simp [Finset.sum_apply]
  unfold pairSum
  rw [intervalIntegral.integral_finsetSum fun i _ => hrow i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => intervalIntegrable_ite H hH i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]


/-! ### `lem:box-ineq` `it:box-tuple` -/

/-- **`lem:box-ineq` `it:box-tuple`**: "Let `E`, `F`, `γ^E_ij` and `γ^F_ij` be as in
`lem:profile-rate`. Then `𝔐(E, 2) ≥ 𝔐(F, 2) − Σ_{i<j} ∫_{γ^F_ij}^{γ^E_ij} q̂_d(γ) dγ`", for
`1 ≤ p ≤ d`; codes are the images of the tuples. PROVED from `profile_rate` and
`Csikos.cprime_union_gram` (`lem:Cprime`), by the paper's proof. -/
theorem box_tuple {d p : ℕ} (hd : 3 ≤ d) (hp : 1 ≤ p) (hpd : p ≤ d) (e f : Fin p → E d)
    (he : ∀ i, ‖e i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hei : Function.Injective e)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪e i, e j⟫ ≤ ⟪f i, f j⟫) :
    Mnear d (Finset.univ.image f) 2 -
        ∑ i, ∑ j, (if i < j then ∫ γ in angle (f i) (f j)..angle (e i) (e j), qhat d γ else 0) ≤
      Mnear d (Finset.univ.image e) 2 := by
  have hd2 : 2 ≤ d := by omega
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hK := K_mem_Icc hd2
  have hK2 : 0 ≤ 2 - K d := by linarith [hK.2]
  have hneE : (Finset.univ.image e).Nonempty :=
    ⟨e ⟨0, hp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hneF : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hDE : ∀ η ∈ Finset.univ.image e, ‖η‖ = 1 := by
    intro η hη; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη; exact he i
  have hDF : ∀ η ∈ Finset.univ.image f, ‖η‖ = 1 := by
    intro η hη; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη; exact hf i
  -- the angles: `γ^F_ij ≤ γ^E_ij` in `[0, π]`
  have hγ : ∀ i j, i < j → angle (f i) (f j) ≤ angle (e i) (e j) := by
    intro i j hij
    unfold angle
    rw [he, he, hf, hf, mul_one, div_one, div_one]
    exact Real.arccos_le_arccos (hle i j hij)
  -- `D = G_E − G_F ≥ 0` (`lem:Cprime`) and its rate bound (`lem:profile-rate`)
  have hD0 : ∀ x, 0 ≤ x → x ≤ π → G (Finset.univ.image f) x ≤ G (Finset.univ.image e) x := by
    intro x hx0 hx
    rw [G_image hp, G_image hp]
    exact Csikos.cprime_union_gram hd hp hpd e f he hf hei hfi hle hx0 hx
  have hDB : ∀ x, 0 ≤ x → x ≤ π / 2 →
      G (Finset.univ.image e) x - G (Finset.univ.image f) x ≤
        pairSum fun i j => ∫ γ in angle (f i) (f j)..angle (e i) (e j), vd d x γ := by
    intro x hx0 hx
    rw [G_image hp, G_image hp]
    exact profile_rate hd hp hpd e f he hf hei hfi hle hx0 hx
  -- the three pair quantities
  have hfub := fun i j (hij : i < j) => fubini_pair hd (hγ i j hij)
  -- (1) the layer integrals: `I_E − I_F ≥ −Σ_{i<j} ∫ ∫ d r^{d−1} v_d(a(r), γ) dr dγ`
  obtain ⟨hE1, hE2⟩ := intervalIntegrable_layer (Finset.univ.image e)
  obtain ⟨hF1, hF2⟩ := intervalIntegrable_layer (Finset.univ.image f)
  have hEi : IntervalIntegrable (fun r => (d : ℝ) * r ^ (d - 1) *
      (G (Finset.univ.image e) (π / 2 - Real.arccos (1 / r)) -
        G (Finset.univ.image e) (Real.arccos (1 / r)))) volume 1 (Real.sqrt 2) := by
    simpa only [mul_sub] using hE1.sub hE2
  have hFi : IntervalIntegrable (fun r => (d : ℝ) * r ^ (d - 1) *
      (G (Finset.univ.image f) (π / 2 - Real.arccos (1 / r)) -
        G (Finset.univ.image f) (Real.arccos (1 / r)))) volume 1 (Real.sqrt 2) := by
    simpa only [mul_sub] using hF1.sub hF2
  have hBi : IntervalIntegrable (fun r => pairSum fun i j => (d : ℝ) * r ^ (d - 1) *
      ∫ γ in angle (f i) (f j)..angle (e i) (e j), vd d (Real.arccos (1 / r)) γ)
      volume 1 (Real.sqrt 2) :=
    intervalIntegrable_pairSum _ fun i j hij => (hfub i j hij).1
  have hlayer : -(pairSum fun i j => ∫ γ in angle (f i) (f j)..angle (e i) (e j),
        ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ) ≤
      (∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) *
        (G (Finset.univ.image e) (π / 2 - Real.arccos (1 / r)) -
          G (Finset.univ.image e) (Real.arccos (1 / r)))) -
      ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) *
        (G (Finset.univ.image f) (π / 2 - Real.arccos (1 / r)) -
          G (Finset.univ.image f) (Real.arccos (1 / r))) := by
    rw [← intervalIntegral.integral_sub hEi hFi]
    have hswap : (pairSum fun i j => ∫ γ in angle (f i) (f j)..angle (e i) (e j),
        ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ) =
        ∫ r in (1 : ℝ)..Real.sqrt 2, pairSum fun i j => (d : ℝ) * r ^ (d - 1) *
          ∫ γ in angle (f i) (f j)..angle (e i) (e j), vd d (Real.arccos (1 / r)) γ := by
      rw [integral_pairSum _ fun i j hij => (hfub i j hij).1]
      exact pairSum_congr fun i j hij => ((hfub i j hij).2.2).symm
    rw [hswap, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hs2 hBi.neg (hEi.sub hFi) fun r hr => ?_
    have hr0 : 0 < r := by linarith [hr.1]
    have ha0 := Real.arccos_nonneg (1 / r)
    have ha4 := arccos_inv_le_pi_div_four hr0 hr.2
    have hwt : 0 ≤ (d : ℝ) * r ^ (d - 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _)
    have hb := hD0 (π / 2 - Real.arccos (1 / r)) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    have ha := hDB (Real.arccos (1 / r)) ha0 (by linarith [Real.pi_pos])
    have hmul : (pairSum fun i j => (d : ℝ) * r ^ (d - 1) *
        ∫ γ in angle (f i) (f j)..angle (e i) (e j), vd d (Real.arccos (1 / r)) γ) =
        (d : ℝ) * r ^ (d - 1) * pairSum fun i j =>
          ∫ γ in angle (f i) (f j)..angle (e i) (e j), vd d (Real.arccos (1 / r)) γ := by
      have := pairSum_lin ((d : ℝ) * r ^ (d - 1)) 0 (fun i j =>
        ∫ γ in angle (f i) (f j)..angle (e i) (e j), vd d (Real.arccos (1 / r)) γ) (fun _ _ => 0)
      simp only [zero_mul, add_zero] at this
      exact this.symm
    simp only [hmul]
    nlinarith
  -- (2) the term at `π/2`
  have hhalf := hDB (π / 2) (by linarith [Real.pi_pos]) le_rfl
  -- (3) the combined rate is at most `q̂_d`
  have hcomb : K d * (pairSum fun i j => ∫ γ in angle (f i) (f j)..angle (e i) (e j),
        ∫ r in (1 : ℝ)..Real.sqrt 2, (d : ℝ) * r ^ (d - 1) * vd d (Real.arccos (1 / r)) γ) +
      (2 - K d) * (pairSum fun i j => ∫ γ in angle (f i) (f j)..angle (e i) (e j), vd d (π / 2) γ) ≤
      pairSum fun i j => ∫ γ in angle (f i) (f j)..angle (e i) (e j), qhat d γ := by
    rw [pairSum_lin]
    refine pairSum_mono fun i j hij => ?_
    have hχ := (hfub i j hij).2.1
    have hv := intervalIntegrable_vd hd2 (π / 2) (angle (f i) (f j)) (angle (e i) (e j))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hχ.const_mul _) (hv.const_mul _)]
    refine intervalIntegral.integral_mono_on (hγ i j hij) ((hχ.const_mul _).add (hv.const_mul _))
      (qhat_intervalIntegrable hK.1 (angle_nonneg _ _) (angle_nonneg _ _)) fun γ hγ' => ?_
    exact rate_le_qhat hd ((angle_nonneg _ _).trans hγ'.1) (hγ'.2.trans (angle_le_pi _ _))
  -- assembly
  have hgoal : (∑ i, ∑ j, (if i < j then ∫ γ in angle (f i) (f j)..angle (e i) (e j), qhat d γ
      else 0)) = pairSum fun i j => ∫ γ in angle (f i) (f j)..angle (e i) (e j), qhat d γ := rfl
  rw [hgoal, Mnear_two_eq hd hneF hDF, Mnear_two_eq hd hneE hDE]
  have h1 := mul_le_mul_of_nonneg_left hlayer hK.1
  have h2 := mul_le_mul_of_nonneg_left hhalf hK2
  nlinarith


end Sausage.Small.OneSided
