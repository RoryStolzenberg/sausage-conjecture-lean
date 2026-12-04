import SausageLean.FW
import SausageLean.Census.LensDeriv

/-!
# Caps of `S²` by cosine threshold: measure, the κ-decisions, inscribed caps, the two-cap lens

The structure-free census leaf (`rem:union-general`'s `A(τ)`) is a lower bound on the normalised area of
a union of caps `{w ∈ S² : ⟨w, ŵ_i⟩ ≥ τ_i}`. Its ingredients are facts about one, two and three such caps:
* one cap: area `(1 − τ)/2` for `τ ∈ [−1, 1]` (`omega_capT`), empty for `τ > 1`, all of `S²` for `τ < −1`;
  a circle `{⟨w, ŵ⟩ = c}` is null;
* two caps, by the κ-decisions of `Cert/Union3.lean` (`κ_ab = (τ_b − τ_a g)/(s_a r)`, `g = cos d`,
  `r = sin d`, `s = sin θ`): `κ_ab ≥ 1 ∧ κ_ba ≥ 1` — disjoint up to a null set; `κ_ab ≥ 1 ∧ κ_ba ≤ −1` —
  cap `b` inside cap `a`; `κ_ab ≤ −1 ∧ κ_ba ≤ −1` — the two caps cover `S²`; all three of `κ_ab, κ_ba,
  e = (g − τ_a τ_b)/(s_a s_b)` in `(−1, 1)` — the circles cross and the lens is
  `1/2 − (τ_a arccos κ_ab + τ_b arccos κ_ba + arccos e)/(2π)` (`lens_eq_Phi`, the one identity of the
  leaf; proved by differentiating in `τ_a`, with `Census/LensDeriv.lean` for the formula's derivative and
  the slice formula `measureReal_geodPolar` for the lens's);
* three caps: an inscribed cap `{⟨w, ĉ⟩ ≥ cos ρ}` with `d(ĉ, ŵ_m) + ρ ≤ θ_m` lies in each
  (`capT_cos_subset`, the spherical triangle inequality `angle_le_angle_add_angle` in cosine form).
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Census.BonfLeaf.S2

/-- The unit sphere of `ℝ³`. -/
abbrev Sph := sphere (0 : E 3) 1

/-- The closed cap `{w : ⟨w, ŵ⟩ ≥ τ}` of `S²` about `ŵ` with cosine threshold `τ`. -/
def capT (w : E 3) (τ : ℝ) : Set Sph := {u | τ ≤ ⟪(u : E 3), w⟫}

theorem capT_anti {w : E 3} {τ τ' : ℝ} (h : τ ≤ τ') : capT w τ' ⊆ capT w τ :=
  fun _ hu => h.trans hu

theorem measurableSet_capT (w : E 3) (τ : ℝ) : MeasurableSet (capT w τ) := by
  have : Continuous fun u : Sph => ⟪(u : E 3), w⟫ :=
    (continuous_subtype_val.inner continuous_const)
  exact (isClosed_le continuous_const this).measurableSet

theorem inner_mem_Icc_of_unit {u w : E 3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : ⟪u, w⟫ ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm u w
  rw [hu, hw, one_mul] at h
  exact abs_le.1 h

/-- For a unit `w` the angle to `w` is `arccos ⟨u, w⟫`. -/
theorem angle_eq_arccos_inner {u w : E 3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    angle u w = arccos ⟪u, w⟫ := by
  rw [angle, hu, hw, one_mul, div_one]

/-- A threshold cap is the angular cap of radius `arccos τ` (`τ ∈ [−1, 1]`). -/
theorem capT_eq_cap {w : E 3} (hw : ‖w‖ = 1) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    capT w τ = cap w (arccos τ) := by
  ext u
  have hu : ‖(u : E 3)‖ = 1 := norm_eq_of_mem_sphere u
  simp only [capT, cap, mem_ofPred_eq, angle_eq_arccos_inner hu hw]
  have hi := inner_mem_Icc_of_unit hu hw
  constructor
  · intro h; exact arccos_le_arccos h
  · intro h
    by_contra hlt
    push Not at hlt
    exact absurd h (not_le.2 (strictAntiOn_arccos hi hτ hlt))

/-- `C₃(x) = (1 − cos x)/2`. -/
theorem capMeasure_three (x : ℝ) : capMeasure 3 x = (1 - cos x) / 2 := by
  unfold capMeasure
  simp only [show (3 : ℕ) - 2 = 1 by norm_num, pow_one, integral_sin, cos_zero, cos_pi]
  ring

/-- The normalised area of a threshold cap: `(1 − τ)/2` for `τ ∈ [−1, 1]`. -/
theorem omega_capT {w : E 3} (hw : ‖w‖ = 1) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    (omega 3).real (capT w τ) = (1 - τ) / 2 := by
  rw [capT_eq_cap hw hτ, omega_cap (by norm_num) hw (arccos_nonneg τ) (arccos_le_pi τ),
    capMeasure_three, cos_arccos hτ.1 hτ.2]

theorem omega_capT_le {w : E 3} (hw : ‖w‖ = 1) {τ : ℝ} (hτ : -1 ≤ τ) :
    (1 - τ) / 2 ≤ (omega 3).real (capT w τ) := by
  rcases le_or_gt τ 1 with h | h
  · exact (omega_capT hw ⟨hτ, h⟩).ge
  · exact (by linarith : (1 - τ) / 2 ≤ 0).trans measureReal_nonneg

/-- A cap with threshold `≥ 1` lies in the singleton `{ŵ}`; one with threshold `≤ −1` is all of `S²`. -/
theorem capT_eq_univ {w : E 3} (hw : ‖w‖ = 1) {τ : ℝ} (hτ : τ ≤ -1) : capT w τ = univ :=
  eq_univ_of_forall fun u => hτ.trans (inner_mem_Icc_of_unit (norm_eq_of_mem_sphere u) hw).1

/-- A cap with threshold `> 1` is empty. -/
theorem capT_eq_empty {w : E 3} (hw : ‖w‖ = 1) {τ : ℝ} (hτ : 1 < τ) : capT w τ = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => ?_
  have := (inner_mem_Icc_of_unit (norm_eq_of_mem_sphere u) hw).2
  exact absurd (hτ.trans_le hu) (not_lt.2 this)

/-- `capArea τ = min 1 (max 0 ((1 − τ)/2))`: the normalised area of a threshold cap, for every `τ`. -/
def capArea (τ : ℝ) : ℝ := min 1 (max 0 ((1 - τ) / 2))

/-- The normalised area of a threshold cap for every `τ`: `1` for `τ ≤ −1`, `(1 − τ)/2` on `[−1, 1]`,
`0` for `τ > 1`. -/
theorem omega_capT_eq_capArea {w : E 3} (hw : ‖w‖ = 1) (τ : ℝ) :
    (omega 3).real (capT w τ) = capArea τ := by
  unfold capArea
  rcases le_or_gt τ (-1) with h1 | h1
  · rw [capT_eq_univ hw h1, omega_eq_omegaOf, probReal_univ]
    rw [eq_comm, min_eq_left]
    exact (le_max_right _ _).trans' (by linarith)
  rcases le_or_gt τ 1 with h2 | h2
  · rw [omega_capT hw ⟨h1.le, h2⟩, eq_comm, max_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [capT_eq_empty hw h2, measureReal_empty, eq_comm, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem capArea_nonneg (τ : ℝ) : 0 ≤ capArea τ := le_min zero_le_one (le_max_left _ _)

theorem capArea_le_one (τ : ℝ) : capArea τ ≤ 1 := min_le_left _ _

/-- The circle `{⟨u, w⟩ = c}` is `ω`-null (unit `w`). -/
theorem omega_circle_null {w : E 3} (hw : ‖w‖ = 1) (c : ℝ) :
    omega 3 {u : Sph | ⟪(u : E 3), w⟫ = c} = 0 := by
  have hA : MeasurableSet {u : Sph | ⟪(u : E 3), w⟫ = c} :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  -- slice about `w`: the section at angle `x` is empty unless `cos x = c`, i.e. off `x = arccos c`
  have hslice := measureReal_geodPolar (d := 3) (by norm_num) hw hA
  have hzero : ∫ x in (0 : ℝ)..π, (omegaOf (ℝ ∙ w)ᗮ).real
      {v | geodPolar w hw (v, x) ∈ {u : Sph | ⟪(u : E 3), w⟫ = c}} * sin x ^ (3 - 2) = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ arccos c := by
      rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton _
    filter_upwards [hne] with x hx hxI
    rw [uIoc_of_le pi_pos.le] at hxI
    have hempty : {v : sphere (0 : (ℝ ∙ w)ᗮ) 1 |
        ⟪((geodPolar w hw (v, x) : Sph) : E 3), w⟫ = c} = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => hx ?_
      have h : cos x = c := by
        have := inner_geod_left hw (inner_orthogonal_singleton (v : (ℝ ∙ w)ᗮ)) x
        simp only [mem_ofPred_eq, coe_geodPolar] at hv
        rw [← this, hv]
      rw [← h, arccos_cos hxI.1.le hxI.2]
    rw [hempty, measureReal_empty, zero_mul]
  rw [hzero, zero_div] at hslice
  exact (measureReal_eq_zero_iff).1 hslice

/-! ### Two caps: the κ-decisions

Throughout: unit `wa, wb` with `g = ⟨wa, wb⟩ ∈ (−1, 1)`, thresholds `ca, cb ∈ (−1, 1)`, and the
abbreviations `sa = √(1 − ca²)`, `sb = √(1 − cb²)`, `r = √(1 − g²)`,
`κ_ab = (cb − ca g)/(sa r)`, `κ_ba = (ca − cb g)/(sb r)`. -/

/-- For unit vectors the inner product is the cosine of the angle. -/
private theorem inner_eq_cos_angle {u w : E 3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ⟪u, w⟫ = cos (angle u w) := by
  rw [cos_angle, hu, hw, one_mul, div_one]

/-- `cos` is antitone on `[0, π]`, read backwards. -/
private theorem le_of_cos_le_cos {x y : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) (hy0 : 0 ≤ y)
    (hyπ : y ≤ π) (h : cos x ≤ cos y) : y ≤ x :=
  (strictAntiOn_cos.le_iff_ge ⟨hx0, hxπ⟩ ⟨hy0, hyπ⟩).1 h

/-- The angular form of `κ_ab ≥ 1 ∧ κ_ba ≤ −1`: with `θa, θb, d ∈ (0, π)`,
`cos θb ≥ cos(θa − d)` and `cos θa ≤ cos(θb + d)` give `θb + d ≤ θa`. -/
private theorem miss_inside_angles {ta tb d : ℝ} (hta : ta ∈ Ioo 0 π) (htb : tb ∈ Ioo 0 π)
    (hd : d ∈ Ioo 0 π) (h1 : cos (ta - d) ≤ cos tb) (h2 : cos ta ≤ cos (tb + d)) :
    tb + d ≤ ta := by
  obtain ⟨hta0, htaπ⟩ := hta
  obtain ⟨htb0, htbπ⟩ := htb
  obtain ⟨hd0, hdπ⟩ := hd
  rcases le_or_gt (tb + d) π with h | h
  · exact le_of_cos_le_cos hta0.le htaπ.le (by linarith) h h2
  · rw [← cos_two_pi_sub (tb + d)] at h2
    have h3 : 2 * π - (tb + d) ≤ ta :=
      le_of_cos_le_cos hta0.le htaπ.le (by linarith) (by linarith) h2
    rcases le_or_gt d ta with h4 | h4
    · have := le_of_cos_le_cos (sub_nonneg.2 h4) (by linarith) htb0.le htbπ.le h1
      linarith
    · rw [← cos_neg, neg_sub] at h1
      have := le_of_cos_le_cos (by linarith) (by linarith) htb0.le htbπ.le h1
      linarith

/-- The miss/inside decision, proved before its three uses (`capT_subset_of_miss_inside` restates
it; the miss/miss and inside/inside decisions reduce to it by `ŵ ↦ −ŵ`, `τ ↦ −τ`). -/
private theorem subset_of_miss_inside_aux {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    {ca cb : ℝ} (hca : ca ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hab : 1 ≤ (cb - ca * ⟪wa, wb⟫) / (√(1 - ca ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)))
    (hba : (ca - cb * ⟪wa, wb⟫) / (√(1 - cb ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)) ≤ -1) :
    capT wb cb ⊆ capT wa ca := by
  set g := ⟪wa, wb⟫ with hgdef
  have hsa : 0 < √(1 - ca ^ 2) := sqrt_pos.2 (by nlinarith [hca.1, hca.2])
  have hsb : 0 < √(1 - cb ^ 2) := sqrt_pos.2 (by nlinarith [hcb.1, hcb.2])
  have hr : 0 < √(1 - g ^ 2) := sqrt_pos.2 (by nlinarith [hg.1, hg.2])
  rw [le_div_iff₀ (mul_pos hsa hr), one_mul] at hab
  rw [div_le_iff₀ (mul_pos hsb hr), neg_one_mul] at hba
  have hta : arccos ca ∈ Ioo 0 π := ⟨arccos_pos.2 hca.2, arccos_lt_pi.2 hca.1⟩
  have htb : arccos cb ∈ Ioo 0 π := ⟨arccos_pos.2 hcb.2, arccos_lt_pi.2 hcb.1⟩
  have hd : arccos g ∈ Ioo 0 π := ⟨arccos_pos.2 hg.2, arccos_lt_pi.2 hg.1⟩
  have h1 : cos (arccos ca - arccos g) ≤ cos (arccos cb) := by
    rw [cos_sub, cos_arccos hca.1.le hca.2.le, cos_arccos hg.1.le hg.2.le,
      cos_arccos hcb.1.le hcb.2.le, sin_arccos, sin_arccos]
    linarith
  have h2 : cos (arccos ca) ≤ cos (arccos cb + arccos g) := by
    rw [cos_add, cos_arccos hca.1.le hca.2.le, cos_arccos hg.1.le hg.2.le,
      cos_arccos hcb.1.le hcb.2.le, sin_arccos, sin_arccos]
    linarith
  have key := miss_inside_angles hta htb hd h1 h2
  intro u hu
  have hu1 : ‖(u : E 3)‖ = 1 := norm_eq_of_mem_sphere u
  have hub : angle (u : E 3) wb ≤ arccos cb := by
    rw [angle_eq_arccos_inner hu1 hwb]; exact arccos_le_arccos hu
  have hdab : angle wb wa = arccos g := by rw [angle_comm, angle_eq_arccos_inner hwa hwb]
  have htri := angle_le_angle_add_angle (u : E 3) wb wa
  show ca ≤ ⟪(u : E 3), wa⟫
  calc ca = cos (arccos ca) := (cos_arccos hca.1.le hca.2.le).symm
    _ ≤ cos (angle (u : E 3) wa) :=
      cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith [hta.2]) (by linarith)
    _ = ⟪(u : E 3), wa⟫ := (inner_eq_cos_angle hu1 hwa).symm

/-- `κ_ab ≥ 1 ∧ κ_ba ≥ 1`: the two caps meet in a null set (they are disjoint or touch at a point). -/
theorem omega_inter_eq_zero_of_miss_miss {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    {ca cb : ℝ} (hca : ca ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hab : 1 ≤ (cb - ca * ⟪wa, wb⟫) / (√(1 - ca ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)))
    (hba : 1 ≤ (ca - cb * ⟪wa, wb⟫) / (√(1 - cb ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2))) :
    omega 3 (capT wa ca ∩ capT wb cb) = 0 := by
  -- cap `a` lies in the complement-cap `{⟨u, −wb⟩ ≥ −cb}` (the miss/inside decision for `(−wb, wa)`).
  have e : ⟪-wb, wa⟫ = -⟪wa, wb⟫ := by rw [inner_neg_left, real_inner_comm]
  have hsub : capT wa ca ⊆ capT (-wb) (-cb) := by
    refine subset_of_miss_inside_aux (by rw [norm_neg, hwb]) hwa
      ⟨by linarith [hcb.2], by linarith [hcb.1]⟩ hca
      (by rw [e]; exact ⟨by linarith [hg.2], by linarith [hg.1]⟩) ?_ ?_
    · rw [e, neg_sq, neg_sq]
      have : (ca - -cb * -⟪wa, wb⟫) = (ca - cb * ⟪wa, wb⟫) := by ring
      rw [this]; exact hba
    · rw [e, neg_sq]
      have : (-cb - ca * -⟪wa, wb⟫) / (√(1 - ca ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)) =
          -((cb - ca * ⟪wa, wb⟫) / (√(1 - ca ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2))) := by ring
      rw [this]; linarith
  refine measure_mono_null (fun u hu => ?_) (omega_circle_null hwb cb)
  have h1 : cb ≤ ⟪(u : E 3), wb⟫ := hu.2
  have h2 : -cb ≤ ⟪(u : E 3), -wb⟫ := hsub hu.1
  rw [inner_neg_right] at h2
  exact le_antisymm (by linarith) h1

/-- `κ_ab ≥ 1 ∧ κ_ba ≤ −1`: cap `b` lies inside cap `a`. -/
theorem capT_subset_of_miss_inside {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    {ca cb : ℝ} (hca : ca ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hab : 1 ≤ (cb - ca * ⟪wa, wb⟫) / (√(1 - ca ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)))
    (hba : (ca - cb * ⟪wa, wb⟫) / (√(1 - cb ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)) ≤ -1) :
    capT wb cb ⊆ capT wa ca :=
  subset_of_miss_inside_aux hwa hwb hca hcb hg hab hba

/-- `κ_ab ≤ −1 ∧ κ_ba ≤ −1`: the two caps cover `S²`. -/
theorem capT_union_eq_univ_of_inside_inside {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    {ca cb : ℝ} (hca : ca ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hab : (cb - ca * ⟪wa, wb⟫) / (√(1 - ca ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)) ≤ -1)
    (hba : (ca - cb * ⟪wa, wb⟫) / (√(1 - cb ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)) ≤ -1) :
    capT wa ca ∪ capT wb cb = univ := by
  -- the complement-cap `{⟨u, −wa⟩ ≥ −ca}` lies in cap `b` (the miss/inside decision for `(wb, −wa)`).
  have e : ⟪wb, -wa⟫ = -⟪wa, wb⟫ := by rw [inner_neg_right, real_inner_comm]
  have hsub : capT (-wa) (-ca) ⊆ capT wb cb := by
    refine subset_of_miss_inside_aux hwb (by rw [norm_neg, hwa]) hcb
      ⟨by linarith [hca.2], by linarith [hca.1]⟩
      (by rw [e]; exact ⟨by linarith [hg.2], by linarith [hg.1]⟩) ?_ ?_
    · rw [e, neg_sq]
      have : (-ca - cb * -⟪wa, wb⟫) / (√(1 - cb ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2)) =
          -((ca - cb * ⟪wa, wb⟫) / (√(1 - cb ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2))) := by ring
      rw [this]; linarith
    · rw [e, neg_sq, neg_sq]
      have : (cb - -ca * -⟪wa, wb⟫) = (cb - ca * ⟪wa, wb⟫) := by ring
      rw [this]; exact hab
  refine eq_univ_of_forall fun u => ?_
  by_cases h : ca ≤ ⟪(u : E 3), wa⟫
  · exact Or.inl h
  · refine Or.inr (hsub ?_)
    show -ca ≤ ⟪(u : E 3), -wa⟫
    rw [inner_neg_right]; linarith

/-! #### The lens, by differentiation in the first threshold

With `L(c) := ω₃(capT wa c ∩ capT wb cb)`: the slice formula about `wa` gives
`L(c) = ½ ∫_0^{arccos c} ψ(x) sin x dx` with `ψ(x) = arccos(κ(x))/π`, `κ(x) = (cb − g cos x)/(r sin x)`,
the `s`-measure of the arc `{v ∈ S_wa : ⟨v, w̃⟩ ≥ κ(x)}` (`omegaOf_cap_orthogonal` at `d = 3`); hence
`L'(c) = −arccos(κ_ab(c))/(2π) = Φ'(c)` on `(−1, 1)` resp. the crossing range, which is the interval
`(s₋, s₊)`, `s_± = g cb ± r sb`, where `κ_ba(c) = ±1`. `L − Φ` is constant there, and vanishes at the
tangency `s₊` (or `s₋` when `s₊ = 1`) by the κ-decisions; the doubly degenerate `g = cb = 0`
(`s_± = ±1`) is computed directly. -/

section Lens

/-- The lens as a function of the first cap's threshold. -/
private def lensF (wa wb : E 3) (cb c : ℝ) : ℝ := (omega 3).real (capT wa c ∩ capT wb cb)

/-- The section at angle `x`: the `s`-measure of the directions `v ⊥ wa` with `geod wa v x ∈ cap b`. -/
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
  haveI := nontrivial_orth hwa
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
      conj_trivial, hvwb, real_inner_comm wa wb]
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
      haveI := nontrivial_orth hwa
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
    HasDerivAt (lensF wa wb cb) (-(arccos (LensDeriv.kab ⟪wa, wb⟫ cb c)) / (2 * π)) c := by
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
      LensDeriv.kab ⟪wa, wb⟫ cb c := by
    unfold LensDeriv.kab
    rw [mul_comm c ⟪wa, wb⟫, mul_comm (√(1 - c ^ 2))]
  rw [harg]
  have hsa' : √(1 - c ^ 2) ≠ 0 := hsa.ne'
  have hπ : π ≠ 0 := pi_pos.ne'
  field_simp

/-- The tangency thresholds `s_± = g cb ± r sb`. -/
private def sPlus (g cb : ℝ) : ℝ := g * cb + √(1 - g ^ 2) * √(1 - cb ^ 2)
private def sMinus (g cb : ℝ) : ℝ := g * cb - √(1 - g ^ 2) * √(1 - cb ^ 2)

/-- `κ_ba(c) ∈ (−1, 1)` iff `s₋ < c < s₊`. -/
private theorem kba_mem_iff {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1) (c : ℝ) :
    LensDeriv.kba g cb c ∈ Ioo (-1 : ℝ) 1 ↔ sMinus g cb < c ∧ c < sPlus g cb := by
  have hr := sqrt_one_sub_sq_pos' hg
  have hsb := sqrt_one_sub_sq_pos' hcb
  have hd : 0 < √(1 - cb ^ 2) * √(1 - g ^ 2) := mul_pos hsb hr
  unfold LensDeriv.kba sPlus sMinus
  rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- On `(s₋, s₊)` all three `arccos` arguments lie in `(−1, 1)` (and so does `c`). -/
private theorem crossing_of_mem {g cb c : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (h : sMinus g cb < c ∧ c < sPlus g cb) :
    c ∈ Ioo (-1 : ℝ) 1 ∧ LensDeriv.kab g cb c ∈ Ioo (-1 : ℝ) 1 ∧
      LensDeriv.kba g cb c ∈ Ioo (-1 : ℝ) 1 ∧ LensDeriv.efun g cb c ∈ Ioo (-1 : ℝ) 1 := by
  have hr := sqrt_one_sub_sq_pos' hg
  have hsb := sqrt_one_sub_sq_pos' hcb
  have hr2 : √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := sq_sqrt (by nlinarith [hg.1, hg.2])
  have hsb2 : √(1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := sq_sqrt (by nlinarith [hcb.1, hcb.2])
  have hkba := (kba_mem_iff hg hcb c).2 h
  -- `Q(c) = (sb r)² − (c − g cb)² > 0`
  have hQ : 0 < 1 - g ^ 2 - cb ^ 2 - c ^ 2 + 2 * g * cb * c := by
    unfold sMinus sPlus at h
    nlinarith [h.1, h.2]
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [sq_nonneg (cb - c * g), hg.1, hg.2]
  have hc : c ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hsa := sqrt_one_sub_sq_pos' hc
  have hsa2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt hc2.le
  refine ⟨hc, ?_, hkba, ?_⟩
  · unfold LensDeriv.kab
    have hd : 0 < √(1 - c ^ 2) * √(1 - g ^ 2) := mul_pos hsa hr
    rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    have hsq : (cb - c * g) ^ 2 < (√(1 - c ^ 2) * √(1 - g ^ 2)) ^ 2 := by
      rw [mul_pow, hsa2, hr2]; nlinarith
    obtain ⟨hl, hu⟩ := abs_lt_of_sq_lt_sq' hsq hd.le
    constructor <;> linarith
  · unfold LensDeriv.efun
    have hd : 0 < √(1 - c ^ 2) * √(1 - cb ^ 2) := mul_pos hsa hsb
    rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    have hsq : (g - c * cb) ^ 2 < (√(1 - c ^ 2) * √(1 - cb ^ 2)) ^ 2 := by
      rw [mul_pow, hsa2, hsb2]; nlinarith
    obtain ⟨hl, hu⟩ := abs_lt_of_sq_lt_sq' hsq hd.le
    constructor <;> linarith

/-- `s₊ ≤ 1`: `1 − s₊² = (cb r − g sb)²`. -/
private theorem one_sub_sPlus_sq {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1) :
    1 - sPlus g cb ^ 2 = (cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2)) ^ 2 := by
  have hr2 : √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := sq_sqrt (by nlinarith [hg.1, hg.2])
  have hsb2 : √(1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := sq_sqrt (by nlinarith [hcb.1, hcb.2])
  unfold sPlus
  nlinarith [hr2, hsb2]

private theorem one_sub_sMinus_sq {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1) :
    1 - sMinus g cb ^ 2 = (cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2)) ^ 2 := by
  have hr2 : √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := sq_sqrt (by nlinarith [hg.1, hg.2])
  have hsb2 : √(1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := sq_sqrt (by nlinarith [hcb.1, hcb.2])
  unfold sMinus
  nlinarith [hr2, hsb2]

private theorem sPlus_le_one {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1) :
    sPlus g cb ≤ 1 := by
  have h := one_sub_sPlus_sq hg hcb
  nlinarith [sq_nonneg (cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2)), sq_nonneg (sPlus g cb + 1)]

private theorem neg_one_le_sMinus {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1) :
    -1 ≤ sMinus g cb := by
  have h := one_sub_sMinus_sq hg hcb
  nlinarith [sq_nonneg (cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2)), sq_nonneg (sMinus g cb - 1)]

/-- The three `arccos` arguments at the tangency `s₊`: `κ_ba = 1`, `κ_ab = sign D`, `e = −sign D`,
`D = cb r − g sb` (nonzero when `s₊ ∈ (−1, 1)`). -/
private theorem args_at_sPlus {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hs : sPlus g cb ∈ Ioo (-1 : ℝ) 1) :
    LensDeriv.kba g cb (sPlus g cb) = 1 ∧
      ((0 < cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2) ∧ LensDeriv.kab g cb (sPlus g cb) = 1 ∧
          LensDeriv.efun g cb (sPlus g cb) = -1) ∨
        (cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2) < 0 ∧ LensDeriv.kab g cb (sPlus g cb) = -1 ∧
          LensDeriv.efun g cb (sPlus g cb) = 1)) := by
  have hr := sqrt_one_sub_sq_pos' hg
  have hsb := sqrt_one_sub_sq_pos' hcb
  have hr2 : √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := sq_sqrt (by nlinarith [hg.1, hg.2])
  have hsb2 : √(1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := sq_sqrt (by nlinarith [hcb.1, hcb.2])
  set D := cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2) with hD
  have hsa : √(1 - sPlus g cb ^ 2) = |D| := by rw [one_sub_sPlus_sq hg hcb, sqrt_sq_eq_abs]
  have hD0 : D ≠ 0 := by
    intro h0
    have := one_sub_sPlus_sq hg hcb
    rw [← hD, h0] at this
    nlinarith [hs.1, hs.2]
  have hnum_ab : cb - sPlus g cb * g = √(1 - g ^ 2) * D := by
    unfold sPlus; rw [hD]; linear_combination (-cb) * hr2
  have hnum_e : g - sPlus g cb * cb = -(√(1 - cb ^ 2) * D) := by
    unfold sPlus; rw [hD]; linear_combination (-g) * hsb2
  refine ⟨?_, ?_⟩
  · unfold LensDeriv.kba sPlus
    field_simp
    ring
  · unfold LensDeriv.kab LensDeriv.efun
    rw [hsa, hnum_ab, hnum_e]
    rcases lt_or_gt_of_ne hD0 with hneg | hpos
    · right
      refine ⟨hneg, ?_, ?_⟩
      · rw [abs_of_neg hneg]; field_simp
      · rw [abs_of_neg hneg]; field_simp
    · left
      refine ⟨hpos, ?_, ?_⟩
      · rw [abs_of_pos hpos]; field_simp
      · rw [abs_of_pos hpos]; field_simp

/-- At the tangency `s₋`: `κ_ba = −1`, `κ_ab = e = sign D'`, `D' = cb r + g sb`. -/
private theorem args_at_sMinus {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hs : sMinus g cb ∈ Ioo (-1 : ℝ) 1) :
    LensDeriv.kba g cb (sMinus g cb) = -1 ∧
      ((0 < cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2) ∧ LensDeriv.kab g cb (sMinus g cb) = 1 ∧
          LensDeriv.efun g cb (sMinus g cb) = 1) ∨
        (cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2) < 0 ∧ LensDeriv.kab g cb (sMinus g cb) = -1 ∧
          LensDeriv.efun g cb (sMinus g cb) = -1)) := by
  have hr := sqrt_one_sub_sq_pos' hg
  have hsb := sqrt_one_sub_sq_pos' hcb
  have hr2 : √(1 - g ^ 2) ^ 2 = 1 - g ^ 2 := sq_sqrt (by nlinarith [hg.1, hg.2])
  have hsb2 : √(1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := sq_sqrt (by nlinarith [hcb.1, hcb.2])
  set D := cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2) with hD
  have hsa : √(1 - sMinus g cb ^ 2) = |D| := by rw [one_sub_sMinus_sq hg hcb, sqrt_sq_eq_abs]
  have hD0 : D ≠ 0 := by
    intro h0
    have := one_sub_sMinus_sq hg hcb
    rw [← hD, h0] at this
    nlinarith [hs.1, hs.2]
  have hnum_ab : cb - sMinus g cb * g = √(1 - g ^ 2) * D := by
    unfold sMinus; rw [hD]; linear_combination (-cb) * hr2
  have hnum_e : g - sMinus g cb * cb = √(1 - cb ^ 2) * D := by
    unfold sMinus; rw [hD]; linear_combination (-g) * hsb2
  refine ⟨?_, ?_⟩
  · unfold LensDeriv.kba sMinus
    field_simp
    ring
  · unfold LensDeriv.kab LensDeriv.efun
    rw [hsa, hnum_ab, hnum_e]
    rcases lt_or_gt_of_ne hD0 with hneg | hpos
    · right
      refine ⟨hneg, ?_, ?_⟩
      · rw [abs_of_neg hneg]; field_simp
      · rw [abs_of_neg hneg]; field_simp
    · left
      refine ⟨hpos, ?_, ?_⟩
      · rw [abs_of_pos hpos]; field_simp
      · rw [abs_of_pos hpos]; field_simp

/-- A hypothesis of the κ-lemmas, read from `kab`/`kba`. -/
private theorem kab_unfold (g cb c : ℝ) :
    LensDeriv.kab g cb c = (cb - c * g) / (√(1 - c ^ 2) * √(1 - g ^ 2)) := rfl
private theorem kba_unfold (g cb c : ℝ) :
    LensDeriv.kba g cb c = (c - cb * g) / (√(1 - cb ^ 2) * √(1 - g ^ 2)) := rfl

/-- The anchor at `s₊`: `L(s₊) = Φ(s₊)`. -/
private theorem anchor_plus {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1) {cb : ℝ}
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hs : sPlus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1) :
    lensF wa wb cb (sPlus ⟪wa, wb⟫ cb) = LensDeriv.Phi ⟪wa, wb⟫ cb (sPlus ⟪wa, wb⟫ cb) := by
  obtain ⟨hkba, hcase⟩ := args_at_sPlus hg hcb hs
  have hπ : π ≠ 0 := pi_pos.ne'
  rcases hcase with ⟨-, hkab, hef⟩ | ⟨-, hkab, hef⟩
  · -- miss/miss: the lens is null
    have h0 := omega_inter_eq_zero_of_miss_miss hwa hwb hs hcb hg
      (by rw [← kab_unfold, hkab]) (by rw [← kba_unfold, hkba])
    unfold lensF LensDeriv.Phi
    rw [measureReal_def, h0, ENNReal.toReal_zero, hkab, hkba, hef, arccos_one, arccos_neg_one]
    field_simp
    ring
  · -- cap `a` inside cap `b`: the lens is cap `a`
    have hsub : capT wa (sPlus ⟪wa, wb⟫ cb) ⊆ capT wb cb := by
      refine capT_subset_of_miss_inside hwb hwa hcb hs ?_ ?_ ?_
      · rw [real_inner_comm wa wb]; exact hg
      · rw [real_inner_comm wa wb, ← kba_unfold, hkba]
      · rw [real_inner_comm wa wb, ← kab_unfold, hkab]
    unfold lensF LensDeriv.Phi
    rw [inter_eq_left.2 hsub, omega_capT hwa ⟨hs.1.le, hs.2.le⟩, hkab, hkba, hef, arccos_one,
      arccos_neg_one]
    field_simp
    ring

/-- The anchor at `s₋`: `L(s₋) = Φ(s₋)`. -/
private theorem anchor_minus {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1) {cb : ℝ}
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hs : sMinus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1) :
    lensF wa wb cb (sMinus ⟪wa, wb⟫ cb) = LensDeriv.Phi ⟪wa, wb⟫ cb (sMinus ⟪wa, wb⟫ cb) := by
  obtain ⟨hkba, hcase⟩ := args_at_sMinus hg hcb hs
  have hπ : π ≠ 0 := pi_pos.ne'
  rcases hcase with ⟨-, hkab, hef⟩ | ⟨-, hkab, hef⟩
  · -- cap `b` inside cap `a`: the lens is cap `b`
    have hsub : capT wb cb ⊆ capT wa (sMinus ⟪wa, wb⟫ cb) :=
      capT_subset_of_miss_inside hwa hwb hs hcb hg (by rw [← kab_unfold, hkab])
        (by rw [← kba_unfold, hkba])
    unfold lensF LensDeriv.Phi
    rw [inter_eq_right.2 hsub, omega_capT hwb ⟨hcb.1.le, hcb.2.le⟩, hkab, hkba, hef, arccos_one,
      arccos_neg_one]
    field_simp
    ring
  · -- the two caps cover `S²`: inclusion–exclusion
    have hU := capT_union_eq_univ_of_inside_inside hwa hwb hs hcb hg (by rw [← kab_unfold, hkab])
      (by rw [← kba_unfold, hkba])
    have hie := measureReal_union_add_inter₀ (μ := omega 3) (s := capT wa (sMinus ⟪wa, wb⟫ cb))
      (measurableSet_capT wb cb).nullMeasurableSet
    rw [hU, omega_eq_omegaOf, probReal_univ, ← omega_eq_omegaOf,
      omega_capT hwa ⟨hs.1.le, hs.2.le⟩, omega_capT hwb ⟨hcb.1.le, hcb.2.le⟩] at hie
    unfold lensF LensDeriv.Phi
    rw [hkab, hkba, hef, arccos_neg_one]
    field_simp
    linarith

end Lens

/-- **The two-cap lens**: when the three `arccos` arguments lie in `(−1, 1)`, the normalised area of the
intersection is `Φ(ca) = 1/2 − (ca arccos κ_ab + cb arccos κ_ba + arccos e)/(2π)`
(`LensDeriv.Phi g cb ca`). -/
theorem lens_eq_Phi {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    {ca cb : ℝ} (hca : ca ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (h1 : LensDeriv.kab ⟪wa, wb⟫ cb ca ∈ Ioo (-1 : ℝ) 1)
    (h2 : LensDeriv.kba ⟪wa, wb⟫ cb ca ∈ Ioo (-1 : ℝ) 1)
    (h3 : LensDeriv.efun ⟪wa, wb⟫ cb ca ∈ Ioo (-1 : ℝ) 1) :
    (omega 3).real (capT wa ca ∩ capT wb cb) = LensDeriv.Phi ⟪wa, wb⟫ cb ca := by
  have hr := sqrt_one_sub_sq_pos' hg
  have hsb := sqrt_one_sub_sq_pos' hcb
  obtain ⟨hlo, hhi⟩ := (kba_mem_iff hg hcb ca).1 h2
  -- `L − Φ` has derivative `0` on the crossing range and is continuous on `(−1, 1)`
  have hF : ∀ c, sMinus ⟪wa, wb⟫ cb < c → c < sPlus ⟪wa, wb⟫ cb →
      HasDerivAt (fun c => lensF wa wb cb c - LensDeriv.Phi ⟪wa, wb⟫ cb c) 0 c := by
    intro c h1' h2'
    obtain ⟨hc, hk1, hk2, hk3⟩ := crossing_of_mem hg hcb ⟨h1', h2'⟩
    have := (hasDerivAt_lensF hwa hwb hg cb hc).sub (LensDeriv.hasDerivAt_Phi hg hcb hc hk1 hk2 hk3)
    rw [sub_self] at this
    exact this
  have hcontF : ContinuousOn (fun c => lensF wa wb cb c - LensDeriv.Phi ⟪wa, wb⟫ cb c)
      (Ioo (-1 : ℝ) 1) := fun c hc =>
    ((hasDerivAt_lensF hwa hwb hg cb hc).continuousAt.continuousWithinAt).sub
      (LensDeriv.continuousOn_Phi hg hcb c hc)
  have hs1 := sPlus_le_one hg hcb
  have hs2 := neg_one_le_sMinus hg hcb
  show lensF wa wb cb ca = LensDeriv.Phi ⟪wa, wb⟫ cb ca
  rcases hs1.lt_or_eq with hsp | hsp
  · -- anchor at `s₊ ∈ (−1, 1)`
    have hsP : sPlus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hca.1], hsp⟩
    have hconst := constant_of_has_deriv_right_zero
      (f := fun c => lensF wa wb cb c - LensDeriv.Phi ⟪wa, wb⟫ cb c) (a := ca) (b := sPlus ⟪wa, wb⟫ cb)
      (hcontF.mono (Icc_subset_Ioo hca.1 hsp))
      (fun c hc => (hF c (by linarith [hc.1]) hc.2).hasDerivWithinAt)
    have := hconst (sPlus ⟪wa, wb⟫ cb) (right_mem_Icc.2 hhi.le)
    rw [anchor_plus hwa hwb hcb hg hsP, sub_self] at this
    linarith
  rcases hs2.lt_or_eq with hsm | hsm
  · -- anchor at `s₋ ∈ (−1, 1)`, through `c ↦ −c`
    have hsM : sMinus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1 := ⟨hsm, by linarith [hca.2]⟩
    have hG : ∀ y ∈ Ico (-ca) (-(sMinus ⟪wa, wb⟫ cb)),
        HasDerivWithinAt (fun y => lensF wa wb cb (-y) - LensDeriv.Phi ⟪wa, wb⟫ cb (-y)) 0
          (Ici y) y := by
      intro y hy
      have h := (hF (-y) (by linarith [hy.2]) (by linarith [hy.1])).comp y (hasDerivAt_neg y)
      rw [zero_mul] at h
      exact h.hasDerivWithinAt
    have hGc : ContinuousOn (fun y => lensF wa wb cb (-y) - LensDeriv.Phi ⟪wa, wb⟫ cb (-y))
        (Icc (-ca) (-(sMinus ⟪wa, wb⟫ cb))) := by
      refine hcontF.comp continuousOn_neg fun y hy => ?_
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have := constant_of_has_deriv_right_zero hGc hG (-(sMinus ⟪wa, wb⟫ cb))
      (right_mem_Icc.2 (by linarith))
    simp only [neg_neg] at this
    rw [anchor_minus hwa hwb hcb hg hsM, sub_self] at this
    linarith
  · -- doubly degenerate: `s₊ = 1`, `s₋ = −1`, so `g = cb = 0`, and the lens is a quarter of cap `a`
    have hr2 : √(1 - ⟪wa, wb⟫ ^ 2) ^ 2 = 1 - ⟪wa, wb⟫ ^ 2 := sq_sqrt (by nlinarith [hg.1, hg.2])
    have hsb2 : √(1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := sq_sqrt (by nlinarith [hcb.1, hcb.2])
    have hD : cb * √(1 - ⟪wa, wb⟫ ^ 2) - ⟪wa, wb⟫ * √(1 - cb ^ 2) = 0 := by
      have := one_sub_sPlus_sq hg hcb
      rw [hsp] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have hD' : cb * √(1 - ⟪wa, wb⟫ ^ 2) + ⟪wa, wb⟫ * √(1 - cb ^ 2) = 0 := by
      have := one_sub_sMinus_sq hg hcb
      rw [← hsm] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have hcb0 : cb = 0 := by
      have : cb * √(1 - ⟪wa, wb⟫ ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hr.ne'
    have hg0 : ⟪wa, wb⟫ = 0 := by
      have : ⟪wa, wb⟫ * √(1 - cb ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hsb.ne'
    rw [lens_eq_integral hwa cb hca]
    have hint : ∫ x in (0 : ℝ)..arccos ca, psiF wa hwa wb cb x * sin x =
        ∫ x in (0 : ℝ)..arccos ca, (1 / 2) * sin x := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le (arccos_nonneg ca)] at hx
      have hxπ : x < π := hx.2.trans_lt (arccos_lt_pi.2 hca.1)
      rw [psi_eq hwa hwb hg cb ⟨hx.1, hxπ⟩, hg0, hcb0]
      have hπ : π ≠ 0 := pi_pos.ne'
      simp only [zero_mul, sub_zero, zero_div, arccos_zero]
      field_simp
    rw [hint, intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_arccos hca.1.le hca.2.le]
    unfold LensDeriv.Phi LensDeriv.kab LensDeriv.kba LensDeriv.efun
    rw [hg0, hcb0]
    have hπ : π ≠ 0 := pi_pos.ne'
    simp only [zero_mul, mul_zero, sub_zero, zero_sub, zero_div, arccos_zero]
    field_simp
    ring

/-! ### Three caps: an inscribed cap -/

/-- **Inscribed cap**: for unit `c, wm` with `cos d = ⟨c, wm⟩`, `ρ ∈ [0, π]`, `cos d + cos ρ ≥ 0` (so
`d + ρ ≤ π`) and `cos d cos ρ − sin d sin ρ ≥ τ`, the cap `{⟨u, c⟩ ≥ cos ρ}` lies in `{⟨u, wm⟩ ≥ τ}`
(the spherical triangle inequality `∠(u, wm) ≤ ∠(u, c) + ∠(c, wm) ≤ ρ + d ≤ π` in cosine form). -/
theorem capT_cos_subset {c wm : E 3} (hc : ‖c‖ = 1) (hwm : ‖wm‖ = 1) {ρ τ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρπ : ρ ≤ π) (hsum : 0 ≤ ⟪c, wm⟫ + cos ρ)
    (hcont : τ ≤ ⟪c, wm⟫ * cos ρ - √(1 - ⟪c, wm⟫ ^ 2) * sin ρ) :
    capT c (cos ρ) ⊆ capT wm τ := by
  have hg := inner_mem_Icc_of_unit hc hwm
  have hdc : angle c wm = arccos ⟪c, wm⟫ := angle_eq_arccos_inner hc hwm
  have hcd : cos (arccos ⟪c, wm⟫) = ⟪c, wm⟫ := cos_arccos hg.1 hg.2
  -- `d + ρ ≤ π`: otherwise `cos ρ < cos (π − d) = −cos d`.
  have hdρ : arccos ⟪c, wm⟫ + ρ ≤ π := by
    by_contra hlt
    push Not at hlt
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [arccos_le_pi ⟪c, wm⟫]) hρπ
      (by linarith : π - arccos ⟪c, wm⟫ < ρ)
    rw [cos_pi_sub, hcd] at this
    linarith
  intro u hu
  have hu1 : ‖(u : E 3)‖ = 1 := norm_eq_of_mem_sphere u
  have huc : angle (u : E 3) c ≤ ρ := by
    rw [angle_eq_arccos_inner hu1 hc, ← arccos_cos hρ0 hρπ]; exact arccos_le_arccos hu
  have htri := angle_le_angle_add_angle (u : E 3) c wm
  show τ ≤ ⟪(u : E 3), wm⟫
  calc τ ≤ ⟪c, wm⟫ * cos ρ - √(1 - ⟪c, wm⟫ ^ 2) * sin ρ := hcont
    _ = cos (ρ + arccos ⟪c, wm⟫) := by rw [cos_add, sin_arccos, hcd]; ring
    _ ≤ cos (angle (u : E 3) wm) :=
      cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith) (by linarith)
    _ = ⟪(u : E 3), wm⟫ := (inner_eq_cos_angle hu1 hwm).symm

end Sausage.Census.BonfLeaf.S2
