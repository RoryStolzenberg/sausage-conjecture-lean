import SausageLean.Small.K4LatReal

/-!
# The band identity `∫ β_j dz = 2π (L_j(a) − L_j(b))` and the lens's Lipschitz bound

STATUS: LIVE — lane `k4fin`, 2026-10-12 (helper `k4f-band`). `latLens n₀ nj cj z`, the normalised lens of
the latitude cap `{⟨w, n₀⟩ ≥ z}` with `C_j`, is non-increasing and `½`-Lipschitz in `z` for every `z`
(the difference is the measure of a latitude band, `omega_capT_eq_capArea`), hence continuous; on
`(−1, 1)` its derivative is `−β_j(z)/(2π)` — `hasDerivAt_lensF` of `Census/S2Caps.lean` (private there:
re-derive it, the chain `omegaOf_arc` → `psi_eq` → `lens_eq_integral` → `hasDerivAt_lensF` is ≈ 200 lines
and transcribes verbatim with `wa = n₀`, `wb = nj`, `cb = cj`, `c = z`). The fundamental theorem of calculus
then gives the band identity on any `[a, b] ⊆ [−1, 1]`, endpoints included.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace
open Sausage.Census.BonfLeaf.S2

noncomputable section

namespace Sausage.Small.K4Lat

/-! ### The lens derivative

The slice formula about `n₀` (`measureReal_geodPolar`) writes the lens as
`½ ∫_0^{arccos z} ψ(x) sin x dx`, `ψ(x) = arccos(κ(x))/π` the normalised length of the arc of the
latitude circle at angle `x` inside `C_j`; differentiating in the upper limit gives
`L_j'(z) = −arccos(κ_j(z))/(2π)`. The derivation is the one for the lens of two caps in
`Census/S2Caps.lean`, transcribed. -/

section LensDeriv

/-- The lens as a function of the first cap's threshold. -/
private def lensF (wa wb : E 3) (cb c : ℝ) : ℝ := (omega 3).real (capT wa c ∩ capT wb cb)

/-- The section at angle `x`: the `s`-measure of the directions `v ⊥ wa` with
`geod wa v x ∈ cap b`. -/
private def psiF (wa : E 3) (hwa : ‖wa‖ = 1) (wb : E 3) (cb x : ℝ) : ℝ :=
  (omegaOf (ℝ ∙ wa)ᗮ).real {v | geodPolar wa hwa (v, x) ∈ capT wb cb}

private theorem sqrt_one_sub_sq_pos' {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - t ^ 2) :=
  sqrt_pos.2 (by nlinarith [ht.1, ht.2])

/-- `S_wa ≅ S¹` lives in a plane. -/
private theorem nontrivial_orth {wa : E 3} (hwa : ‖wa‖ = 1) : Nontrivial (ℝ ∙ wa)ᗮ := by
  have hwa0 : wa ≠ 0 := by rintro rfl; simp at hwa
  have hfr : Module.finrank ℝ (ℝ ∙ wa)ᗮ = 2 := by
    have : Fact (Module.finrank ℝ (E 3) = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
    exact Submodule.finrank_orthogonal_span_singleton hwa0
  exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

/-- The `s`-measure of the arc `{v ∈ S_wa : ⟨v, w'⟩ ≥ κ}` is `arccos κ / π` (unit `w' ⊥ wa`). -/
private theorem omegaOf_arc {wa : E 3} (hwa : ‖wa‖ = 1) {w' : (ℝ ∙ wa)ᗮ} (hw' : ‖w'‖ = 1) (κ : ℝ) :
    (omegaOf (ℝ ∙ wa)ᗮ).real {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ wa)ᗮ), w'⟫} =
      arccos κ / π := by
  have := nontrivial_orth hwa
  rcases lt_or_ge 1 κ with h1 | h1
  · have he : {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ wa)ᗮ), w'⟫} = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => ?_
      have := abs_real_inner_le_norm (v : (ℝ ∙ wa)ᗮ) w'
      rw [norm_eq_of_mem_sphere v, hw', one_mul] at this
      have := (abs_le.1 this).2
      exact absurd (h1.trans_le hv) (not_lt.2 this)
    rw [he, measureReal_empty, arccos_of_one_le h1.le, zero_div]
  rcases lt_or_ge κ (-1) with h2 | h2
  · have he : {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ wa)ᗮ), w'⟫} = univ := by
      refine eq_univ_of_forall fun v => ?_
      have := abs_real_inner_le_norm (v : (ℝ ∙ wa)ᗮ) w'
      rw [norm_eq_of_mem_sphere v, hw', one_mul] at this
      exact h2.le.trans (abs_le.1 this).1
    rw [he, measureReal_def, omegaOf_univ, ENNReal.toReal_one, arccos_of_le_neg_one h2.le,
      div_self pi_pos.ne']
  have hset : {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ wa)ᗮ), w'⟫} =
      {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 | angle (v : (ℝ ∙ wa)ᗮ) w' ≤ arccos κ} := by
    ext v
    have hv : ‖(v : (ℝ ∙ wa)ᗮ)‖ = 1 := norm_eq_of_mem_sphere v
    simp only [mem_ofPred_eq, angle, hv, hw', one_mul, div_one]
    have hi := abs_le.1 (by simpa [hv, hw'] using abs_real_inner_le_norm (v : (ℝ ∙ wa)ᗮ) w')
    constructor
    · exact fun h => arccos_le_arccos h
    · intro h
      by_contra hlt
      push Not at hlt
      exact absurd h (not_le.2 (strictAntiOn_arccos hi ⟨h2, h1⟩ hlt))
  rw [hset, omegaOf_cap_orthogonal (by norm_num) hwa hw' (arccos_nonneg κ) (arccos_le_pi κ)]
  unfold capMeasure
  simp only [show (3 : ℕ) - 1 - 2 = 0 by norm_num, pow_zero, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_zero]

/-- The section formula: for `x ∈ (0, π)`, `ψ(x) = arccos((cb − g cos x)/(r sin x))/π`. -/
private theorem psi_eq {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1) (cb : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    psiF wa hwa wb cb x =
      arccos ((cb - ⟪wa, wb⟫ * cos x) / (√(1 - ⟪wa, wb⟫ ^ 2) * sin x)) / π := by
  have hr := sqrt_one_sub_sq_pos' hg
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hwaa : ⟪wa, wa⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hwa]; norm_num
  have hwbb : ⟪wb, wb⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hwb]; norm_num
  have hu_orth : ⟪wa, wb - ⟪wa, wb⟫ • wa⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hwaa]; ring
  have hu_norm : ‖wb - ⟪wa, wb⟫ • wa‖ = √(1 - ⟪wa, wb⟫ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    congr 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hwaa, hwbb, real_inner_comm wa wb]
    simp only [conj_trivial]
    ring
  let w' : (ℝ ∙ wa)ᗮ := ⟨(√(1 - ⟪wa, wb⟫ ^ 2))⁻¹ • (wb - ⟪wa, wb⟫ • wa), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, hu_orth, mul_zero]⟩
  have hw' : ‖w'‖ = 1 := by
    show ‖(√(1 - ⟪wa, wb⟫ ^ 2))⁻¹ • (wb - ⟪wa, wb⟫ • wa)‖ = 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, hu_norm, inv_mul_cancel₀ hr.ne']
  have hset : {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 | geodPolar wa hwa (v, x) ∈ capT wb cb} =
      {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 |
        (cb - ⟪wa, wb⟫ * cos x) / (√(1 - ⟪wa, wb⟫ ^ 2) * sin x) ≤ ⟪(v : (ℝ ∙ wa)ᗮ), w'⟫} := by
    ext v
    have hvwa : ⟪((v : (ℝ ∙ wa)ᗮ) : E 3), wa⟫ = 0 := by
      rw [real_inner_comm]; exact inner_orthogonal_singleton _
    have hvwb : ⟪((v : (ℝ ∙ wa)ᗮ) : E 3), wb⟫ =
        √(1 - ⟪wa, wb⟫ ^ 2) * ⟪(v : (ℝ ∙ wa)ᗮ), w'⟫ := by
      rw [Submodule.coe_inner]
      show _ = √(1 - ⟪wa, wb⟫ ^ 2) *
        ⟪((v : (ℝ ∙ wa)ᗮ) : E 3), (√(1 - ⟪wa, wb⟫ ^ 2))⁻¹ • (wb - ⟪wa, wb⟫ • wa)⟫
      rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, inner_sub_right,
        inner_smul_right, hvwa, mul_zero, sub_zero]
    simp only [mem_ofPred_eq, capT, coe_geodPolar, geod, inner_add_left, inner_smul_left,
      conj_trivial, hvwb]
    rw [div_le_iff₀ (mul_pos hr hs)]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [psiF, hset, omegaOf_arc hwa hw']

/-- The integrand of the slice is interval integrable (bounded and measurable). -/
private theorem intervalIntegrable_psi {wa wb : E 3} (hwa : ‖wa‖ = 1) (cb c a b : ℝ) :
    IntervalIntegrable (fun x => (if c ≤ cos x then psiF wa hwa wb cb x else 0) * sin x)
      volume a b := by
  have hψ : Measurable (psiF wa hwa wb cb) :=
    measurable_section_geodPolar hwa (measurableSet_capT wb cb)
  have hm : Measurable fun x => (if c ≤ cos x then psiF wa hwa wb cb x else 0) * sin x :=
    (Measurable.ite (measurableSet_le measurable_const continuous_cos.measurable) hψ
      measurable_const).mul continuous_sin.measurable
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |if c ≤ cos x then psiF wa hwa wb cb x else 0| ≤ 1 := by
    split_ifs
    · simp only [psiF]
      rw [abs_of_nonneg measureReal_nonneg]
      have := nontrivial_orth hwa
      exact measureReal_le_one
    · simp
  calc _ ≤ 1 * 1 := mul_le_mul h1 (abs_sin_le_one x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The slice formula: `L(c) = ½ ∫_0^{arccos c} ψ(x) sin x dx` for `c ∈ (−1, 1)`. -/
private theorem lens_eq_integral {wa wb : E 3} (hwa : ‖wa‖ = 1) (cb : ℝ) {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1) :
    lensF wa wb cb c = (∫ x in (0 : ℝ)..arccos c, psiF wa hwa wb cb x * sin x) / 2 := by
  have hA : MeasurableSet (capT wa c ∩ capT wb cb) :=
    (measurableSet_capT _ _).inter (measurableSet_capT _ _)
  rw [lensF, measureReal_geodPolar (by norm_num : 2 ≤ 3) hwa hA]
  have h2 : ∫ t in (0 : ℝ)..π, sin t ^ (3 - 2) = 2 := by
    simp only [show (3 : ℕ) - 2 = 1 by norm_num, pow_one, integral_sin, cos_zero, cos_pi]; norm_num
  rw [h2]
  congr 1
  have hsec : ∀ x, (omegaOf (ℝ ∙ wa)ᗮ).real
      {v | geodPolar wa hwa (v, x) ∈ capT wa c ∩ capT wb cb} * sin x ^ (3 - 2) =
      (if c ≤ cos x then psiF wa hwa wb cb x else 0) * sin x := by
    intro x
    have hcos : ∀ v : sphere (0 : (ℝ ∙ wa)ᗮ) 1,
        ⟪((geodPolar wa hwa (v, x) : sphere (0 : E 3) 1) : E 3), wa⟫ = cos x := fun v => by
      rw [coe_geodPolar]; exact inner_geod_left hwa (inner_orthogonal_singleton _) x
    simp only [show (3 : ℕ) - 2 = 1 by norm_num, pow_one]
    split_ifs with h
    · unfold psiF
      congr 2
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, capT, hcos]
      exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    · have he : {v : sphere (0 : (ℝ ∙ wa)ᗮ) 1 |
          geodPolar wa hwa (v, x) ∈ capT wa c ∩ capT wb cb} = ∅ := by
        refine eq_empty_of_forall_notMem fun v hv => h ?_
        have := hv.1
        simp only [capT, mem_ofPred_eq, hcos] at this
        exact this
      rw [he, measureReal_empty]
  simp_rw [hsec]
  have hac0 : 0 ≤ arccos c := arccos_nonneg c
  have hacπ : arccos c ≤ π := arccos_le_pi c
  have hcc : cos (arccos c) = c := cos_arccos hc.1.le hc.2.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_psi hwa cb c 0 _)
    (intervalIntegrable_psi hwa cb c _ π)]
  have hleft : ∫ x in (0 : ℝ)..arccos c, (if c ≤ cos x then psiF wa hwa wb cb x else 0) * sin x =
      ∫ x in (0 : ℝ)..arccos c, psiF wa hwa wb cb x * sin x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hac0] at hx
    have hcx : c ≤ cos x := by
      rw [← hcc]
      exact cos_le_cos_of_nonneg_of_le_pi hx.1 hacπ hx.2
    simp only [hcx, ↓reduceIte]
  have hright : ∫ x in arccos c..π, (if c ≤ cos x then psiF wa hwa wb cb x else 0) * sin x = 0 := by
    refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun x hx => ?_)).trans intervalIntegral.integral_zero
    rw [uIoc_of_le hacπ] at hx
    have hcx : ¬ c ≤ cos x := by
      intro hcx
      have := cos_lt_cos_of_nonneg_of_le_pi hac0 hx.2 hx.1
      rw [hcc] at this
      linarith
    simp only [hcx, ↓reduceIte, zero_mul]
  rw [hleft, hright, add_zero]

/-- `L'(c) = −arccos(κ_ab(c))/(2π)` on `(−1, 1)`. -/
private theorem hasDerivAt_lensF {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1) (cb : ℝ) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (lensF wa wb cb)
      (-(arccos (Sausage.Census.BonfLeaf.LensDeriv.kab ⟪wa, wb⟫ cb c)) / (2 * π)) c := by
  have hr := sqrt_one_sub_sq_pos' hg
  have hsa := sqrt_one_sub_sq_pos' hc
  have hy : arccos c ∈ Ioo 0 π := ⟨arccos_pos.2 hc.2, arccos_lt_pi.2 hc.1⟩
  have hint : IntervalIntegrable (fun x => psiF wa hwa wb cb x * sin x) volume 0 (arccos c) := by
    have := intervalIntegrable_psi (wb := wb) hwa cb (-2) 0 (arccos c)
    refine this.congr fun x _ => ?_
    have h2 : (-2 : ℝ) ≤ cos x := by linarith [neg_one_le_cos x]
    simp only [h2, ↓reduceIte]
  have hψm : Measurable (psiF wa hwa wb cb) :=
    measurable_section_geodPolar hwa (measurableSet_capT wb cb)
  have hcont : ContinuousAt (fun x => psiF wa hwa wb cb x * sin x) (arccos c) := by
    have hev : (fun x => arccos ((cb - ⟪wa, wb⟫ * cos x) / (√(1 - ⟪wa, wb⟫ ^ 2) * sin x)) / π *
        sin x) =ᶠ[nhds (arccos c)] fun x => psiF wa hwa wb cb x * sin x := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
      rw [psi_eq hwa hwb hg cb hx]
    refine ContinuousAt.congr ?_ hev
    have hs : sin (arccos c) ≠ 0 := (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
    refine ContinuousAt.mul (ContinuousAt.div_const ?_ _) continuous_sin.continuousAt
    refine Real.continuous_arccos.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hr.ne' hs)
  have hΨ : HasDerivAt (fun y => ∫ x in (0 : ℝ)..y, psiF wa hwa wb cb x * sin x)
      (psiF wa hwa wb cb (arccos c) * sin (arccos c)) (arccos c) :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((hψm.mul continuous_sin.measurable).stronglyMeasurable.stronglyMeasurableAtFilter) hcont
  have harc : HasDerivAt arccos (-(1 / √(1 - c ^ 2))) c := Real.hasDerivAt_arccos hc.1.ne' hc.2.ne
  have hcomp := (hΨ.comp c harc).div_const 2
  have hL : lensF wa wb cb =ᶠ[nhds c]
      fun c' => (∫ x in (0 : ℝ)..arccos c', psiF wa hwa wb cb x * sin x) / 2 := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with c' hc'
    exact lens_eq_integral hwa cb hc'
  refine (hcomp.congr_of_eventuallyEq hL).congr_deriv ?_
  rw [psi_eq hwa hwb hg cb hy, cos_arccos hc.1.le hc.2.le, sin_arccos]
  have harg : (cb - ⟪wa, wb⟫ * c) / (√(1 - ⟪wa, wb⟫ ^ 2) * √(1 - c ^ 2)) =
      Sausage.Census.BonfLeaf.LensDeriv.kab ⟪wa, wb⟫ cb c := by
    unfold Sausage.Census.BonfLeaf.LensDeriv.kab
    rw [mul_comm c ⟪wa, wb⟫, mul_comm (√(1 - c ^ 2))]
  rw [harg]
  have hsa' : √(1 - c ^ 2) ≠ 0 := hsa.ne'
  have hπ : π ≠ 0 := pi_pos.ne'
  field_simp

end LensDeriv

/-- `L_j` is non-increasing and `½`-Lipschitz: for `z ≤ z'`, `0 ≤ L_j(z) − L_j(z') ≤ (z' − z)/2`. -/
theorem latLens_sub_le {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (cj : ℝ) {z z' : ℝ} (hzz : z ≤ z') :
    0 ≤ latLens n₀ nj cj z - latLens n₀ nj cj z' ∧
      latLens n₀ nj cj z - latLens n₀ nj cj z' ≤ (z' - z) / 2 := by
  have hA : MeasurableSet (capT n₀ z) := measurableSet_capT _ _
  have hA' : MeasurableSet (capT n₀ z') := measurableSet_capT _ _
  have hC : MeasurableSet (capT nj cj) := measurableSet_capT _ _
  have hsub : capT n₀ z' ⊆ capT n₀ z := capT_anti hzz
  have hsubC : capT n₀ z' ∩ capT nj cj ⊆ capT n₀ z ∩ capT nj cj :=
    inter_subset_inter_left _ hsub
  have hdiff : latLens n₀ nj cj z - latLens n₀ nj cj z' =
      (omega 3).real ((capT n₀ z ∩ capT nj cj) \ (capT n₀ z' ∩ capT nj cj)) := by
    unfold latLens
    rw [measureReal_sdiff hsubC (hA'.inter hC)]
  have hband : (omega 3).real ((capT n₀ z ∩ capT nj cj) \ (capT n₀ z' ∩ capT nj cj)) ≤
      (omega 3).real (capT n₀ z \ capT n₀ z') := by
    refine measureReal_mono fun u hu => ⟨hu.1.1, fun h => hu.2 ⟨h, hu.1.2⟩⟩
  have hcap : (omega 3).real (capT n₀ z \ capT n₀ z') = capArea z - capArea z' := by
    rw [measureReal_sdiff hsub hA', omega_capT_eq_capArea h0, omega_capT_eq_capArea h0]
  have hlip : capArea z - capArea z' ≤ (z' - z) / 2 := by
    unfold capArea
    simp only [min_def, max_def]
    split_ifs <;> linarith
  refine ⟨hdiff ▸ measureReal_nonneg, ?_⟩
  rw [hdiff]
  exact hband.trans (hcap ▸ hlip)

theorem latLens_nonneg (n₀ nj : E 3) (cj z : ℝ) : 0 ≤ latLens n₀ nj cj z :=
  measureReal_nonneg

/-- The lens is at most each cap. -/
theorem latLens_le_capT (n₀ nj : E 3) (cj z : ℝ) :
    latLens n₀ nj cj z ≤ (omega 3).real (capT nj cj) ∧
      latLens n₀ nj cj z ≤ (omega 3).real (capT n₀ z) :=
  ⟨measureReal_mono inter_subset_right, measureReal_mono inter_subset_left⟩

theorem continuous_latLens {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (cj : ℝ) :
    Continuous (latLens n₀ nj cj) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := latLens_sub_le (nj := nj) h0 cj h
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := latLens_sub_le (nj := nj) h0 cj h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith

/-- `L_j'(z) = −β_j(z)/(2π)` on `(−1, 1)` (`hasDerivAt_lensF`, `Census/S2Caps.lean`). -/
theorem hasDerivAt_latLens {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1)
    (hh : ⟪n₀, nj⟫ ∈ Ioo (-1 : ℝ) 1) (cj : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (latLens n₀ nj cj) (-(beta ⟪n₀, nj⟫ cj z) / (2 * π)) z := by
  exact hasDerivAt_lensF h0 hj hh cj hz

/-- **The band identity**: `∫_a^b β_j(z) dz = 2π (L_j(a) − L_j(b))` for `−1 ≤ a ≤ b ≤ 1`. -/
theorem integral_beta_eq {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1)
    (hh : ⟪n₀, nj⟫ ∈ Ioo (-1 : ℝ) 1) (cj : ℝ) {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ z in a..b, beta ⟪n₀, nj⟫ cj z = 2 * π * (latLens n₀ nj cj a - latLens n₀ nj cj b) := by
  have hcont : ContinuousOn (latLens n₀ nj cj) (Icc a b) := (continuous_latLens h0 cj).continuousOn
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (latLens n₀ nj cj) (-(beta ⟪n₀, nj⟫ cj x) / (2 * π)) x :=
    fun x hx => hasDerivAt_latLens h0 hj hh cj ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  have hm : Measurable fun x => -(beta ⟪n₀, nj⟫ cj x) / (2 * π) := by
    have hk : Measurable fun x => kap ⟪n₀, nj⟫ cj x := by
      simp only [kap_def]
      fun_prop
    exact ((Real.continuous_arccos.measurable.comp hk).neg).div_const _
  have hint : IntervalIntegrable (fun x => -(beta ⟪n₀, nj⟫ cj x) / (2 * π)) volume a b := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    have hb0 : 0 ≤ beta ⟪n₀, nj⟫ cj x := arccos_nonneg _
    have hbπ : beta ⟪n₀, nj⟫ cj x ≤ π := arccos_le_pi _
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hb0, abs_of_pos (by positivity),
      div_le_one (by positivity)]
    linarith [pi_pos]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  have hfun : (fun z => beta ⟪n₀, nj⟫ cj z) =
      fun z => (-(2 * π)) * (-(beta ⟪n₀, nj⟫ cj z) / (2 * π)) := by
    funext z
    field_simp
  rw [hfun, intervalIntegral.integral_const_mul, hftc]
  ring

end Sausage.Small.K4Lat
