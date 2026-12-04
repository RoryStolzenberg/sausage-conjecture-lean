import SausageLean.Small.K4LatReal
import SausageLean.Cert.Union3

/-!
# The two-cap lens in interval arithmetic, the κ-clamp lemma, the tangency closed forms

STATUS: LIVE — lane `k4fin`, 2026-10-12 (helper `k4f-lens`). What the (L′) evaluator reads about ONE pair
of caps, proved against `Census/S2Caps.lean`: `pairOf_lens2_sound` (`Union3.pairOf` + `Union3.lens2` enclose
`4π` times the normalised lens; the κ-decisions are `omega_inter_eq_zero_of_miss_miss`,
`capT_subset_of_miss_inside`, `capT_union_eq_univ_of_inside_inside`, the crossing case is `lens_eq_Phi`, the
fallback `[0, min cap]` is monotonicity); `kap_mem_Ioo_iff` (the arc is proper exactly between the two
tangency heights); `kap_const_of_no_tangency` (its status is constant on a band free of tangencies);
`latLens_sPlus`/`latLens_sMinus` (the lens at a tangency height in closed form, by the decided configuration,
as `knownLens` reads it).
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace
open Sausage.Census.BonfLeaf.S2
open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3

noncomputable section

namespace Sausage.Small.K4Lat

open Sausage.Census.BonfLeaf

/-! ### Two-cap algebra at a tangency

Copies of the private tangency computations of `Census/S2Caps.lean` (the threshold pair `(g, c_b)` there
is `(h, c)` here, and `s_±` are `sPlus`, `sMinus` of `Small/K4LatReal.lean`). -/

private theorem sqrt_one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - t ^ 2) :=
  sqrt_pos.2 (by nlinarith [ht.1, ht.2])

private theorem sqrt_one_sub_sq_sq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
  sq_sqrt (by nlinarith [ht.1, ht.2])

/-- `κ_ba(c) ∈ (−1, 1)` iff `s₋ < c < s₊`. -/
private theorem kba_mem_iff' {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (c : ℝ) : LensDeriv.kba g cb c ∈ Ioo (-1 : ℝ) 1 ↔ sMinus g cb < c ∧ c < sPlus g cb := by
  have hr := sqrt_one_sub_sq_pos hg
  have hsb := sqrt_one_sub_sq_pos hcb
  have hd : 0 < √(1 - cb ^ 2) * √(1 - g ^ 2) := mul_pos hsb hr
  unfold LensDeriv.kba sPlus sMinus
  rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- On `(s₋, s₊)` all three `arccos` arguments of the lens formula lie in `(−1, 1)`. -/
private theorem crossing_of_mem' {g cb c : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1)
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (h : sMinus g cb < c ∧ c < sPlus g cb) :
    c ∈ Ioo (-1 : ℝ) 1 ∧ LensDeriv.kab g cb c ∈ Ioo (-1 : ℝ) 1 ∧
      LensDeriv.kba g cb c ∈ Ioo (-1 : ℝ) 1 ∧ LensDeriv.efun g cb c ∈ Ioo (-1 : ℝ) 1 := by
  have hr := sqrt_one_sub_sq_pos hg
  have hsb := sqrt_one_sub_sq_pos hcb
  have hr2 := sqrt_one_sub_sq_sq hg
  have hsb2 := sqrt_one_sub_sq_sq hcb
  have hkba := (kba_mem_iff' hg hcb c).2 h
  have hQ : 0 < 1 - g ^ 2 - cb ^ 2 - c ^ 2 + 2 * g * cb * c := by
    unfold sMinus sPlus at h
    nlinarith [h.1, h.2]
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [sq_nonneg (cb - c * g), hg.1, hg.2]
  have hc : c ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hsa := sqrt_one_sub_sq_pos hc
  have hsa2 := sqrt_one_sub_sq_sq hc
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

/-- `1 − s₊² = (c_b r − g s_b)²`. -/
private theorem one_sub_sPlus_sq' {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1)
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) :
    1 - sPlus g cb ^ 2 = (cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2)) ^ 2 := by
  have hr2 := sqrt_one_sub_sq_sq hg
  have hsb2 := sqrt_one_sub_sq_sq hcb
  unfold sPlus
  nlinarith [hr2, hsb2]

/-- `1 − s₋² = (c_b r + g s_b)²`. -/
private theorem one_sub_sMinus_sq' {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1)
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) :
    1 - sMinus g cb ^ 2 = (cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2)) ^ 2 := by
  have hr2 := sqrt_one_sub_sq_sq hg
  have hsb2 := sqrt_one_sub_sq_sq hcb
  unfold sMinus
  nlinarith [hr2, hsb2]

/-- The three `arccos` arguments at the tangency `s₊`: `κ_ba = 1`, `κ_ab = sign D`, `e = −sign D`,
`D = c_b r − g s_b`. -/
private theorem args_at_sPlus' {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hs : sPlus g cb ∈ Ioo (-1 : ℝ) 1) :
    LensDeriv.kba g cb (sPlus g cb) = 1 ∧
      ((0 < cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2) ∧ LensDeriv.kab g cb (sPlus g cb) = 1 ∧
          LensDeriv.efun g cb (sPlus g cb) = -1) ∨
        (cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2) < 0 ∧ LensDeriv.kab g cb (sPlus g cb) = -1 ∧
          LensDeriv.efun g cb (sPlus g cb) = 1)) := by
  have hr := sqrt_one_sub_sq_pos hg
  have hsb := sqrt_one_sub_sq_pos hcb
  have hr2 := sqrt_one_sub_sq_sq hg
  have hsb2 := sqrt_one_sub_sq_sq hcb
  set D := cb * √(1 - g ^ 2) - g * √(1 - cb ^ 2) with hD
  have hsa : √(1 - sPlus g cb ^ 2) = |D| := by rw [one_sub_sPlus_sq' hg hcb, sqrt_sq_eq_abs]
  have hD0 : D ≠ 0 := by
    intro h0
    have := one_sub_sPlus_sq' hg hcb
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

/-- At the tangency `s₋`: `κ_ba = −1`, `κ_ab = e = sign D'`, `D' = c_b r + g s_b`. -/
private theorem args_at_sMinus' {g cb : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1)
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (hs : sMinus g cb ∈ Ioo (-1 : ℝ) 1) :
    LensDeriv.kba g cb (sMinus g cb) = -1 ∧
      ((0 < cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2) ∧ LensDeriv.kab g cb (sMinus g cb) = 1 ∧
          LensDeriv.efun g cb (sMinus g cb) = 1) ∨
        (cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2) < 0 ∧ LensDeriv.kab g cb (sMinus g cb) = -1 ∧
          LensDeriv.efun g cb (sMinus g cb) = -1)) := by
  have hr := sqrt_one_sub_sq_pos hg
  have hsb := sqrt_one_sub_sq_pos hcb
  have hr2 := sqrt_one_sub_sq_sq hg
  have hsb2 := sqrt_one_sub_sq_sq hcb
  set D := cb * √(1 - g ^ 2) + g * √(1 - cb ^ 2) with hD
  have hsa : √(1 - sMinus g cb ^ 2) = |D| := by rw [one_sub_sMinus_sq' hg hcb, sqrt_sq_eq_abs]
  have hD0 : D ≠ 0 := by
    intro h0
    have := one_sub_sMinus_sq' hg hcb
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

private theorem kab_unfold' (g cb c : ℝ) :
    LensDeriv.kab g cb c = (cb - c * g) / (√(1 - c ^ 2) * √(1 - g ^ 2)) := rfl
private theorem kba_unfold' (g cb c : ℝ) :
    LensDeriv.kba g cb c = (c - cb * g) / (√(1 - cb ^ 2) * √(1 - g ^ 2)) := rfl

/-- The lens at the first threshold `s₊`, by the decided configuration: null when the circles touch
externally (`D > 0`), the first cap when it lies inside the second (`D < 0`). -/
private theorem lens_at_sPlus {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1) {cb : ℝ}
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hs : sPlus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1) :
    (0 < cb * √(1 - ⟪wa, wb⟫ ^ 2) - ⟪wa, wb⟫ * √(1 - cb ^ 2) →
      (omega 3).real (capT wa (sPlus ⟪wa, wb⟫ cb) ∩ capT wb cb) = 0) ∧
    (cb * √(1 - ⟪wa, wb⟫ ^ 2) - ⟪wa, wb⟫ * √(1 - cb ^ 2) < 0 →
      (omega 3).real (capT wa (sPlus ⟪wa, wb⟫ cb) ∩ capT wb cb) =
        (1 - sPlus ⟪wa, wb⟫ cb) / 2) := by
  obtain ⟨hkba, hcase⟩ := args_at_sPlus' hg hcb hs
  refine ⟨fun hD => ?_, fun hD => ?_⟩
  · rcases hcase with ⟨-, hkab, -⟩ | ⟨hD', -, -⟩
    · have h0 := omega_inter_eq_zero_of_miss_miss hwa hwb hs hcb hg
        (by rw [← kab_unfold', hkab]) (by rw [← kba_unfold', hkba])
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    · linarith
  · rcases hcase with ⟨hD', -, -⟩ | ⟨-, hkab, -⟩
    · linarith
    · have hsub : capT wa (sPlus ⟪wa, wb⟫ cb) ⊆ capT wb cb := by
        refine capT_subset_of_miss_inside hwb hwa hcb hs ?_ ?_ ?_
        · rw [real_inner_comm wa wb]; exact hg
        · rw [real_inner_comm wa wb, ← kba_unfold', hkba]
        · rw [real_inner_comm wa wb, ← kab_unfold', hkab]
      rw [inter_eq_left.2 hsub, omega_capT hwa ⟨hs.1.le, hs.2.le⟩]

/-- The lens at the first threshold `s₋`: the second cap when it lies inside the first (`D' > 0`);
`(1 − s₋)/2 + (1 − c_b)/2 − 1` by inclusion–exclusion when the two caps cover `S²` (`D' < 0`). -/
private theorem lens_at_sMinus {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1) {cb : ℝ}
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hs : sMinus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1) :
    (0 < cb * √(1 - ⟪wa, wb⟫ ^ 2) + ⟪wa, wb⟫ * √(1 - cb ^ 2) →
      (omega 3).real (capT wa (sMinus ⟪wa, wb⟫ cb) ∩ capT wb cb) = (1 - cb) / 2) ∧
    (cb * √(1 - ⟪wa, wb⟫ ^ 2) + ⟪wa, wb⟫ * √(1 - cb ^ 2) < 0 →
      (omega 3).real (capT wa (sMinus ⟪wa, wb⟫ cb) ∩ capT wb cb) =
        (1 - sMinus ⟪wa, wb⟫ cb) / 2 + (1 - cb) / 2 - 1) := by
  obtain ⟨hkba, hcase⟩ := args_at_sMinus' hg hcb hs
  refine ⟨fun hD => ?_, fun hD => ?_⟩
  · rcases hcase with ⟨-, hkab, -⟩ | ⟨hD', -, -⟩
    · have hsub : capT wb cb ⊆ capT wa (sMinus ⟪wa, wb⟫ cb) :=
        capT_subset_of_miss_inside hwa hwb hs hcb hg (by rw [← kab_unfold', hkab])
          (by rw [← kba_unfold', hkba])
      rw [inter_eq_right.2 hsub, omega_capT hwb ⟨hcb.1.le, hcb.2.le⟩]
    · linarith
  · rcases hcase with ⟨hD', -, -⟩ | ⟨-, hkab, -⟩
    · linarith
    · have hU := capT_union_eq_univ_of_inside_inside hwa hwb hs hcb hg
        (by rw [← kab_unfold', hkab]) (by rw [← kba_unfold', hkba])
      have hie := measureReal_union_add_inter₀ (μ := omega 3)
        (s := capT wa (sMinus ⟪wa, wb⟫ cb)) (measurableSet_capT wb cb).nullMeasurableSet
      rw [hU, omega_eq_omegaOf, probReal_univ, ← omega_eq_omegaOf,
        omega_capT hwa ⟨hs.1.le, hs.2.le⟩, omega_capT hwb ⟨hcb.1.le, hcb.2.le⟩] at hie
      linarith

/-- The anchor at `s₊`: the lens equals the closed form `Φ` there. -/
private theorem anchor_plus' {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1) {cb : ℝ}
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hs : sPlus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1) :
    (omega 3).real (capT wa (sPlus ⟪wa, wb⟫ cb) ∩ capT wb cb) =
      LensDeriv.Phi ⟪wa, wb⟫ cb (sPlus ⟪wa, wb⟫ cb) := by
  obtain ⟨hkba, hcase⟩ := args_at_sPlus' hg hcb hs
  have hL := lens_at_sPlus hwa hwb hcb hg hs
  have hπ : π ≠ 0 := pi_pos.ne'
  unfold LensDeriv.Phi
  rcases hcase with ⟨hD, hkab, hef⟩ | ⟨hD, hkab, hef⟩
  · rw [hL.1 hD, hkab, hkba, hef, arccos_one, arccos_neg_one]
    field_simp
    ring
  · rw [hL.2 hD, hkab, hkba, hef, arccos_one, arccos_neg_one]
    field_simp
    ring

/-- The anchor at `s₋`: the lens equals the closed form `Φ` there. -/
private theorem anchor_minus' {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1) {cb : ℝ}
    (hcb : cb ∈ Ioo (-1 : ℝ) 1) (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1)
    (hs : sMinus ⟪wa, wb⟫ cb ∈ Ioo (-1 : ℝ) 1) :
    (omega 3).real (capT wa (sMinus ⟪wa, wb⟫ cb) ∩ capT wb cb) =
      LensDeriv.Phi ⟪wa, wb⟫ cb (sMinus ⟪wa, wb⟫ cb) := by
  obtain ⟨hkba, hcase⟩ := args_at_sMinus' hg hcb hs
  have hL := lens_at_sMinus hwa hwb hcb hg hs
  have hπ : π ≠ 0 := pi_pos.ne'
  unfold LensDeriv.Phi
  rcases hcase with ⟨hD, hkab, hef⟩ | ⟨hD, hkab, hef⟩
  · rw [hL.1 hD, hkab, hkba, hef, arccos_one, arccos_neg_one]
    field_simp
    ring
  · rw [hL.2 hD, hkab, hkba, hef, arccos_neg_one]
    field_simp
    ring

/-- **The lens formula on the closed crossing range**: `lens_eq_Phi` with `κ_ba ∈ [−1, 1]` (the
endpoints are the two tangencies, where the anchors give the value). -/
private theorem lens_eq_Phi_closed {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1)
    {ca cb : ℝ} (hca : ca ∈ Ioo (-1 : ℝ) 1) (hcb : cb ∈ Ioo (-1 : ℝ) 1)
    (hg : ⟪wa, wb⟫ ∈ Ioo (-1 : ℝ) 1) (h2 : LensDeriv.kba ⟪wa, wb⟫ cb ca ∈ Icc (-1 : ℝ) 1) :
    (omega 3).real (capT wa ca ∩ capT wb cb) = LensDeriv.Phi ⟪wa, wb⟫ cb ca := by
  have hd : 0 < √(1 - cb ^ 2) * √(1 - ⟪wa, wb⟫ ^ 2) :=
    mul_pos (sqrt_one_sub_sq_pos hcb) (sqrt_one_sub_sq_pos hg)
  rcases h2.1.lt_or_eq with h1 | h1
  · rcases h2.2.lt_or_eq with h3 | h3
    · obtain ⟨-, k1, k2, k3⟩ := crossing_of_mem' hg hcb ((kba_mem_iff' hg hcb ca).1 ⟨h1, h3⟩)
      exact lens_eq_Phi hwa hwb hca hcb hg k1 k2 k3
    · rw [kba_unfold', div_eq_iff hd.ne'] at h3
      have he : ca = sPlus ⟪wa, wb⟫ cb := by unfold sPlus; linear_combination h3
      subst he
      exact anchor_plus' hwa hwb hcb hg hca
  · rw [eq_comm, kba_unfold', div_eq_iff hd.ne'] at h1
    have he : ca = sMinus ⟪wa, wb⟫ cb := by unfold sMinus; linear_combination h1
    subst he
    exact anchor_minus' hwa hwb hcb hg hca

/-! ### The interval side of `pairOf` -/

/-- Both factors of a certainly positive product of square roots are positive. -/
private theorem sqrt_pos_of_mul' {p : ℕ} {I : DI} {x y : ℝ} (hI : Mem p I (√x * √y))
    (h : ile 1 I.lo = true) : 0 < x ∧ 0 < y := by
  rw [ile_iff] at h
  have hpos := hI.pos_of_lo_pos (by omega)
  have hx : 0 < √x := by
    rcases (Real.sqrt_nonneg x).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
  have hy : 0 < √y := by
    rcases (Real.sqrt_nonneg y).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hpos; exact absurd hpos (lt_irrefl _)
  exact ⟨Real.sqrt_pos.1 hx, Real.sqrt_pos.1 hy⟩

private theorem mem_Ioo_of_sq' {x : ℝ} (h : 0 < 1 - x ^ 2) : x ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by nlinarith, by nlinarith⟩

private theorem one_le_of_lo {p : ℕ} {K : DI} {x : ℝ} (hK : Mem p K x) (h : twoPow p ≤ K.lo) :
    1 ≤ x := by
  have h' : ((twoPow p : Int) : ℝ) ≤ (K.lo : ℝ) := by exact_mod_cast h
  rw [twoPow_cast] at h'
  have hp := twoPow_cast_pos p
  exact le_trans (by rw [le_div_iff₀ hp]; linarith) hK.1

private theorem neg_one_le_of_lo {p : ℕ} {K : DI} {x : ℝ} (hK : Mem p K x)
    (h : -twoPow p ≤ K.lo) : -1 ≤ x := by
  have h' : -((twoPow p : Int) : ℝ) ≤ (K.lo : ℝ) := by exact_mod_cast h
  rw [twoPow_cast] at h'
  have hp := twoPow_cast_pos p
  exact le_trans (by rw [le_div_iff₀ hp]; linarith) hK.1

private theorem le_one_of_hi {p : ℕ} {K : DI} {x : ℝ} (hK : Mem p K x) (h : K.hi ≤ twoPow p) :
    x ≤ 1 := by
  have h' : (K.hi : ℝ) ≤ ((twoPow p : Int) : ℝ) := by exact_mod_cast h
  rw [twoPow_cast] at h'
  have hp := twoPow_cast_pos p
  exact hK.2.trans (by rw [div_le_iff₀ hp]; linarith)

private theorem le_neg_one_of_hi {p : ℕ} {K : DI} {x : ℝ} (hK : Mem p K x)
    (h : K.hi ≤ -twoPow p) : x ≤ -1 := by
  have h' : (K.hi : ℝ) ≤ -((twoPow p : Int) : ℝ) := by exact_mod_cast h
  rw [twoPow_cast] at h'
  have hp := twoPow_cast_pos p
  exact hK.2.trans (by rw [div_le_iff₀ hp]; linarith)

/-- What `dirOf`'s decision certifies about the enclosed `κ` (for a margin `η ≥ 0`): `miss` gives
`κ ≥ 1`, `inside` gives `κ ≤ −1`, `arc` gives `κ ∈ [−1, 1]`. -/
private theorem dirOf_spec {p sl : ℕ} {η : Int} (hη : 0 ≤ η) {K : DI} {κ : ℝ} (hK : Mem p K κ) :
    ((dirOf p sl η K).st = St.miss → 1 ≤ κ) ∧ ((dirOf p sl η K).st = St.inside → κ ≤ -1) ∧
    ((dirOf p sl η K).st = St.arc → κ ∈ Icc (-1 : ℝ) 1) ∧
    (dirOf p sl η K).B = Fast.acosFastPt p sl K := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, rfl⟩ <;> unfold dirOf at h <;>
    simp only at h <;> split_ifs at h with h1 h2 h3
  · rw [ile_iff] at h1; exact one_le_of_lo hK (by omega)
  · rw [ile_iff] at h2; exact le_neg_one_of_hi hK (by omega)
  · unfold Union3.inner at h3
    rw [Bool.and_eq_true, ile_iff, ile_iff, isub_eq] at h3
    exact ⟨neg_one_le_of_lo hK (by omega), le_one_of_hi hK (by omega)⟩


/-- **`lens2` is sound.** For unit `wa, wb` and thresholds `ca, cb ∈ [−1, 1]`, with the inputs enclosing
`g = ⟨wa, wb⟩`, `ca`, `cb`, `sa = √(1 − ca²)`, `sb`, `r = √(1 − g²)`, the cap areas `2π(1 − c)` and `2π`,
a margin `η ≥ 0`, the pair's divisor guard and the lens bit: the lens value encloses
`4π · s(capT wa ca ∩ capT wb cb)`. (The guard gives `sa r > 0`, `sb r > 0`, `sa sb > 0`, hence
`ca, cb, g ∈ (−1, 1)`.) -/
theorem pairOf_lens2_sound {p sl : ℕ} {η : Int} (hη : 0 ≤ η) {wa wb : E 3} (hwa : ‖wa‖ = 1)
    (hwb : ‖wb‖ = 1) {ca cb : ℝ} (hca : ca ∈ Icc (-1 : ℝ) 1) (hcb : cb ∈ Icc (-1 : ℝ) 1)
    {G CA CB SA SB R CapA CapB twoPi : DI}
    (hG : Mem p G ⟪wa, wb⟫) (hCA : Mem p CA ca) (hCB : Mem p CB cb)
    (hSA : Mem p SA (√(1 - ca ^ 2))) (hSB : Mem p SB (√(1 - cb ^ 2)))
    (hR : Mem p R (√(1 - ⟪wa, wb⟫ ^ 2)))
    (hCapA : Mem p CapA (2 * π * (1 - ca))) (hCapB : Mem p CapB (2 * π * (1 - cb)))
    (h2π : Mem p twoPi (2 * π))
    (hguard : (pairOf p sl η G CA CB SA SB R).guard = true)
    (hbit : (lens2 p twoPi CA CB CapA CapB (pairOf p sl η G CA CB SA SB R)).2 = true) :
    Mem p (lens2 p twoPi CA CB CapA CapB (pairOf p sl η G CA CB SA SB R)).1
      (4 * π * (omega 3).real (capT wa ca ∩ capT wb cb)) := by
  -- the guard: all three divisors are certainly positive, hence `ca, cb, g ∈ (−1, 1)`
  have hdA := mem_mul hSA hR
  have hdB := mem_mul hSB hR
  have hdE := mem_mul hSA hSB
  have hgu : (ile 1 (mul p SA R).lo && ile 1 (mul p SB R).lo && ile 1 (mul p SA SB).lo) = true :=
    hguard
  simp only [Bool.and_eq_true] at hgu
  obtain ⟨⟨g1, g2⟩, g3⟩ := hgu
  obtain ⟨hca2, hg2⟩ := sqrt_pos_of_mul' hdA g1
  obtain ⟨hcb2, -⟩ := sqrt_pos_of_mul' hdB g2
  have hca' := mem_Ioo_of_sq' hca2
  have hcb' := mem_Ioo_of_sq' hcb2
  have hg' := mem_Ioo_of_sq' hg2
  rw [ile_iff] at g1 g2 g3
  -- the enclosures of `κ_ab`, `κ_ba`, `e`
  have hkA := mem_divPos (by omega) (mem_sub hCB (mem_mul hCA hG)) hdA
  have hkB := mem_divPos (by omega) (mem_sub hCA (mem_mul hCB hG)) hdB
  have hkE := mem_divPos (by omega) (mem_sub hG (mem_mul hCA hCB)) hdE
  -- the fallback `[0, min(cap_a, cap_b)]`: the lens lies in each cap
  have hLa : 4 * π * (omega 3).real (capT wa ca ∩ capT wb cb) ≤ 2 * π * (1 - ca) := by
    have := measureReal_mono (μ := omega 3) (inter_subset_left (s := capT wa ca) (t := capT wb cb))
    rw [omega_capT hwa hca] at this
    nlinarith [pi_pos]
  have hLb : 4 * π * (omega 3).real (capT wa ca ∩ capT wb cb) ≤ 2 * π * (1 - cb) := by
    have := measureReal_mono (μ := omega 3) (inter_subset_right (s := capT wa ca) (t := capT wb cb))
    rw [omega_capT hwb hcb] at this
    nlinarith [pi_pos]
  have hfb :
      Mem p ⟨0, imin CapA.hi CapB.hi⟩ (4 * π * (omega 3).real (capT wa ca ∩ capT wb cb)) := by
    refine ⟨?_, ?_⟩
    · simp only [Int.cast_zero, zero_div]
      exact mul_nonneg (by positivity) measureReal_nonneg
    · rw [imin_eq, min_cast_div]
      exact le_min (hLa.trans hCapA.2) (hLb.trans hCapB.2)
  have hA := dirOf_spec (sl := sl) hη hkA
  have hB := dirOf_spec (sl := sl) hη hkB
  have hP : pairOf p sl η G CA CB SA SB R =
      ⟨dirOf p sl η (divPos p (sub CB (mul p CA G)) (mul p SA R)),
       dirOf p sl η (divPos p (sub CA (mul p CB G)) (mul p SB R)),
       Union3.inner p η (divPos p (sub G (mul p CA CB)) (mul p SA SB)),
       Fast.acosFastPt p sl (divPos p (sub G (mul p CA CB)) (mul p SA SB)),
       ile 1 (mul p SA R).lo && ile 1 (mul p SB R).lo && ile 1 (mul p SA SB).lo⟩ := rfl
  rw [hP] at hbit ⊢
  generalize dirOf p sl η (divPos p (sub CB (mul p CA G)) (mul p SA R)) = DA at hA hbit ⊢
  generalize dirOf p sl η (divPos p (sub CA (mul p CB G)) (mul p SB R)) = DB at hB hbit ⊢
  obtain ⟨sta, BA⟩ := DA
  obtain ⟨stb, BB⟩ := DB
  obtain ⟨hAm, hAi, hAa, hAB⟩ := hA
  obtain ⟨hBm, hBi, hBa, hBB⟩ := hB
  simp only at hAm hAi hAa hAB hBm hBi hBa hBB
  subst hAB hBB
  cases sta <;> cases stb <;> simp only [lens2] at hbit ⊢
  all_goals first | exact hfb | skip
  case miss.miss =>
    -- both boundary circles miss the other cap: the lens is null
    have h0 := omega_inter_eq_zero_of_miss_miss hwa hwb hca' hcb' hg' (hAm rfl) (hBm rfl)
    rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero]
    exact ⟨by simp, by simp⟩
  case miss.inside =>
    -- cap `b` lies inside cap `a`: the lens is cap `b`
    have hsub := capT_subset_of_miss_inside hwa hwb hca' hcb' hg' (hAm rfl) (hBi rfl)
    rw [inter_eq_right.2 hsub, omega_capT hwb hcb]
    convert hCapB using 1
    ring
  case inside.miss =>
    -- cap `a` lies inside cap `b`: the lens is cap `a`
    have hsub : capT wa ca ⊆ capT wb cb := by
      refine capT_subset_of_miss_inside hwb hwa hcb' hca' ?_ ?_ ?_
      · rw [real_inner_comm wa wb]; exact hg'
      · rw [real_inner_comm wa wb]; exact hBm rfl
      · rw [real_inner_comm wa wb]; exact hAi rfl
    rw [inter_eq_left.2 hsub, omega_capT hwa hca]
    convert hCapA using 1
    ring
  case arc.arc =>
    -- crossing circles: the lens formula `lens_eq_Phi` with the three `arccos` enclosures
    split_ifs at hbit ⊢ with heok
    · simp only [Bool.and_eq_true] at hbit
      obtain ⟨⟨b1, b2⟩, b3⟩ := hbit
      have mA := Fast.mem_acosFastPt hkA b1
      have mB := Fast.mem_acosFastPt hkB b2
      have mE := Fast.mem_acosFastPt hkE b3
      have mt := mem_add (mem_add (mem_mul hCA mA) (mem_mul hCB mB)) mE
      have hv := mem_sub h2π (mem_add mt mt)
      have hlens := lens_eq_Phi_closed hwa hwb hca' hcb' hg' (hBa rfl)
      convert hv using 1
      rw [hlens]
      unfold LensDeriv.Phi LensDeriv.kab LensDeriv.kba LensDeriv.efun
      have hπ : π ≠ 0 := pi_pos.ne'
      field_simp
      ring
    · exact hfb

/-- `κ(z) ∈ (−1, 1)` iff `s₋ < z < s₊` (for `h, c, z ∈ (−1, 1)`): the latitude circle at height `z`
crosses `∂C_j` exactly strictly between the two tangency heights. -/
theorem kap_mem_Ioo_iff {h c : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (hc : c ∈ Ioo (-1 : ℝ) 1) {z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    kap h c z ∈ Ioo (-1 : ℝ) 1 ↔ sMinus h c < z ∧ z < sPlus h c := by
  have hr := sqrt_one_sub_sq_pos hh
  have hs := sqrt_one_sub_sq_pos hc
  have hq := sqrt_one_sub_sq_pos hz
  have hr2 := sqrt_one_sub_sq_sq hh
  have hs2 := sqrt_one_sub_sq_sq hc
  have hq2 := sqrt_one_sub_sq_sq hz
  have hd : 0 < √(1 - z ^ 2) * √(1 - h ^ 2) := mul_pos hq hr
  have hd' : 0 < √(1 - h ^ 2) * √(1 - c ^ 2) := mul_pos hr hs
  -- both sides say `c² + z² + h² − 2czh < 1`, which is symmetric in `c` and `z`
  have key1 : kap h c z ∈ Ioo (-1 : ℝ) 1 ↔ (c - z * h) ^ 2 < (1 - z ^ 2) * (1 - h ^ 2) := by
    rw [kap_def, mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    have e : (1 - z ^ 2) * (1 - h ^ 2) = (√(1 - z ^ 2) * √(1 - h ^ 2)) ^ 2 := by
      rw [mul_pow, hq2, hr2]
    rw [e]
    constructor
    · rintro ⟨h1, h2⟩; exact sq_lt_sq' (by linarith) (by linarith)
    · intro h'
      obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' h' hd.le
      exact ⟨by linarith, by linarith⟩
  have key2 : (sMinus h c < z ∧ z < sPlus h c) ↔
      (z - c * h) ^ 2 < (1 - h ^ 2) * (1 - c ^ 2) := by
    unfold sMinus sPlus
    have e : (1 - h ^ 2) * (1 - c ^ 2) = (√(1 - h ^ 2) * √(1 - c ^ 2)) ^ 2 := by
      rw [mul_pow, hr2, hs2]
    rw [e]
    constructor
    · rintro ⟨h1, h2⟩; exact sq_lt_sq' (by linarith) (by linarith)
    · intro h'
      obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' h' hd'.le
      exact ⟨by linarith, by linarith⟩
  rw [key1, key2]
  constructor <;> intro h' <;> nlinarith

/-- `κ` is continuous in the height on `(−1, 1)` (identically `0` when `|h| = 1`). -/
theorem continuousOn_kap (h c : ℝ) : ContinuousOn (kap h c) (Ioo (-1 : ℝ) 1) := by
  rcases eq_or_ne (√(1 - h ^ 2)) 0 with h0 | h0
  · -- degenerate axis (`|h| = 1`): the quotient is identically `0`
    have : kap h c = fun _ => 0 := by
      funext z; rw [kap_def, h0, mul_zero, div_zero]
    rw [this]; exact continuousOn_const
  · have hk : kap h c = fun z => (c - z * h) / (√(1 - z ^ 2) * √(1 - h ^ 2)) := by
      funext z; exact kap_def h c z
    rw [hk]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact mul_ne_zero (sqrt_one_sub_sq_pos hz).ne' h0

/-- **The arc status is constant on a band free of tangencies.** On `(a, b) ⊆ [−1, 1]` containing neither
`s₊` nor `s₋`, the status read at one point `m` holds at every point: a proper arc stays a proper arc,
`κ ≥ 1` (empty arc) stays `κ ≥ 1`, `κ ≤ −1` (full circle) stays `κ ≤ −1`. -/
theorem kap_const_of_no_tangency {h c : ℝ} (hh : h ∈ Ioo (-1 : ℝ) 1) (hc : c ∈ Ioo (-1 : ℝ) 1)
    {a b : ℝ} (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 1) (hsp : sPlus h c ∉ Ioo a b)
    (hsm : sMinus h c ∉ Ioo a b) {m : ℝ} (hm : m ∈ Ioo a b) :
    (kap h c m ∈ Ioo (-1 : ℝ) 1 → ∀ z ∈ Ioo a b, kap h c z ∈ Ioo (-1 : ℝ) 1) ∧
    (1 ≤ kap h c m → ∀ z ∈ Ioo a b, 1 ≤ kap h c z) ∧
    (kap h c m ≤ -1 → ∀ z ∈ Ioo a b, kap h c z ≤ -1) := by
  have _ := hab  -- `a < b` is not needed: an empty band is vacuous
  have hsub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha hb
  -- the crossing condition `s₋ < z < s₊` is constant on `(a, b)`
  have hP : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      (sMinus h c < x ∧ x < sPlus h c) → (sMinus h c < y ∧ y < sPlus h c) := by
    intro x hx y hy ⟨h1, h2⟩
    constructor
    · by_contra hc'
      push Not at hc'
      exact hsm ⟨hy.1.trans_le hc', h1.trans hx.2⟩
    · by_contra hc'
      push Not at hc'
      exact hsp ⟨hx.1.trans h2, hc'.trans_lt hy.2⟩
  have hI : ∀ z ∈ Ioo a b, (kap h c z ∈ Ioo (-1 : ℝ) 1 ↔ sMinus h c < z ∧ z < sPlus h c) :=
    fun z hz => kap_mem_Ioo_iff hh hc (hsub hz)
  -- no point of `(a, b)` has a proper arc once `m` has none
  have hnone : kap h c m ∉ Ioo (-1 : ℝ) 1 → ∀ z ∈ Ioo a b, kap h c z ∉ Ioo (-1 : ℝ) 1 :=
    fun hm' z hz hz' => hm' ((hI m hm).2 (hP z hz m hm ((hI z hz).1 hz')))
  -- the intermediate value theorem between `z` and `m`
  have hivt : ∀ z ∈ Ioo a b, kap h c z ∉ Ioo (-1 : ℝ) 1 → kap h c m ∉ Ioo (-1 : ℝ) 1 →
      (kap h c z ≤ 0 ∧ 0 ≤ kap h c m ∨ kap h c m ≤ 0 ∧ 0 ≤ kap h c z) → False := by
    intro z hz hzn hmn h0
    have hseg : uIcc z m ⊆ Ioo a b := (ordConnected_Ioo).uIcc_subset hz hm
    have hcont : ContinuousOn (kap h c) (uIcc z m) := (continuousOn_kap h c).mono (hseg.trans hsub)
    have h0' : (0 : ℝ) ∈ uIcc (kap h c z) (kap h c m) := by
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inl ⟨h1, h2⟩)
      · exact mem_uIcc.2 (Or.inr ⟨h1, h2⟩)
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hcont h0'
    exact hnone hmn w (hseg hw) (by rw [hw0]; norm_num)
  refine ⟨fun hm' z hz => (hI z hz).2 (hP m hm z hz ((hI m hm).1 hm')), fun hm' z hz => ?_,
    fun hm' z hz => ?_⟩
  · have hmn : kap h c m ∉ Ioo (-1 : ℝ) 1 := fun h' => by linarith [h'.2]
    have hzn := hnone hmn z hz
    by_contra hlt
    push Not at hlt
    have hle : kap h c z ≤ -1 := by
      by_contra h''
      push Not at h''
      exact hzn ⟨h'', hlt⟩
    exact hivt z hz hzn hmn (Or.inl ⟨by linarith, by linarith⟩)
  · have hmn : kap h c m ∉ Ioo (-1 : ℝ) 1 := fun h' => by linarith [h'.1]
    have hzn := hnone hmn z hz
    by_contra hlt
    push Not at hlt
    have hle : 1 ≤ kap h c z := by
      by_contra h''
      push Not at h''
      exact hzn ⟨hlt, h''⟩
    exact hivt z hz hzn hmn (Or.inr ⟨by linarith, by linarith⟩)

/-- Below `z = −1` the latitude cap is the whole sphere: the lens is the cap `C_j`. -/
theorem latLens_of_le_neg_one {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1) (cj : ℝ) {z : ℝ}
    (hz : z ≤ -1) : latLens n₀ nj cj z = (omega 3).real (capT nj cj) := by
  have _ := hj  -- the unit `n_j` is not needed: the cap side is untouched
  rw [latLens, capT_eq_univ h0 hz, univ_inter]

/-- **The lens at the upper tangency height** `s₊ = cos(θ − d)`: the two circles touch externally when
`d ≥ θ` (`h ≤ c`), lens `0`; the latitude cap lies inside `C_j` when `θ > d` (`c < h`), lens the
latitude cap `(1 − s₊)/2`. -/
theorem latLens_sPlus {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1) {cj : ℝ}
    (hcj : cj ∈ Ioo (-1 : ℝ) 1) (hh : ⟪n₀, nj⟫ ∈ Ioo (-1 : ℝ) 1) :
    (⟪n₀, nj⟫ ≤ cj → latLens n₀ nj cj (sPlus ⟪n₀, nj⟫ cj) = 0) ∧
    (cj < ⟪n₀, nj⟫ → latLens n₀ nj cj (sPlus ⟪n₀, nj⟫ cj) = (1 - sPlus ⟪n₀, nj⟫ cj) / 2) := by
  have hr := sqrt_one_sub_sq_pos hh
  have hs := sqrt_one_sub_sq_pos hcj
  have hsq := one_sub_sPlus_sq' hh hcj
  -- `D = c ρ − h s = sin(d − θ)`, `cos d = h`, `cos θ = c`
  have hD : cj * √(1 - ⟪n₀, nj⟫ ^ 2) - ⟪n₀, nj⟫ * √(1 - cj ^ 2) =
      sin (arccos ⟪n₀, nj⟫ - arccos cj) := by
    rw [sin_sub, sin_arccos, cos_arccos hh.1.le hh.2.le, sin_arccos, cos_arccos hcj.1.le hcj.2.le]
    ring
  have hgt : -1 < sPlus ⟪n₀, nj⟫ cj := by
    unfold sPlus
    nlinarith [mul_pos hr hs, mul_pos (by linarith [hcj.1] : (0 : ℝ) < 1 + cj)
      (by linarith [hh.1] : (0 : ℝ) < 1 + ⟪n₀, nj⟫),
      mul_pos (by linarith [hcj.2] : (0 : ℝ) < 1 - cj)
        (by linarith [hh.2] : (0 : ℝ) < 1 - ⟪n₀, nj⟫)]
  have hin : ∀ D : ℝ, D = cj * √(1 - ⟪n₀, nj⟫ ^ 2) - ⟪n₀, nj⟫ * √(1 - cj ^ 2) → D ≠ 0 →
      sPlus ⟪n₀, nj⟫ cj ∈ Ioo (-1 : ℝ) 1 := by
    intro D hDd hD0
    rw [← hDd] at hsq
    have : 0 < D ^ 2 := by positivity
    exact ⟨hgt, by nlinarith⟩
  have hL := fun hs' => lens_at_sPlus h0 hj hcj hh hs'
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · -- `θ ≤ d`: `D = sin(d − θ) ≥ 0`
    have hθd : arccos cj ≤ arccos ⟪n₀, nj⟫ := arccos_le_arccos hle
    have hD0 : 0 ≤ cj * √(1 - ⟪n₀, nj⟫ ^ 2) - ⟪n₀, nj⟫ * √(1 - cj ^ 2) := by
      rw [hD]
      exact sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [arccos_le_pi ⟪n₀, nj⟫, arccos_nonneg cj])
    rcases hD0.lt_or_eq with hpos | hzero
    · exact (hL (hin _ rfl hpos.ne')).1 hpos
    · -- `D = 0` (`h = c`) means `s₊ = 1`: the latitude cap is the pole `n₀`, a null set
      rw [← hzero] at hsq
      have h1 : sPlus ⟪n₀, nj⟫ cj = 1 := by nlinarith
      unfold latLens
      rw [h1, measureReal_def]
      have hnull : omega 3 (capT n₀ 1 ∩ capT nj cj) = 0 := by
        refine measure_mono_null (fun u hu => ?_) (omega_circle_null h0 1)
        exact le_antisymm (inner_mem_Icc_of_unit (norm_eq_of_mem_sphere u) h0).2 hu.1
      rw [hnull, ENNReal.toReal_zero]
  · -- `d < θ`: `D = sin(d − θ) < 0`
    have hθd : arccos ⟪n₀, nj⟫ < arccos cj := arccos_lt_arccos hcj.1.le hlt hh.2.le
    have hneg : cj * √(1 - ⟪n₀, nj⟫ ^ 2) - ⟪n₀, nj⟫ * √(1 - cj ^ 2) < 0 := by
      rw [hD]
      exact sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith [arccos_lt_pi.2 hcj.1, arccos_nonneg ⟪n₀, nj⟫])
    exact (hL (hin _ rfl hneg.ne)).2 hneg

/-- **The lens at the lower tangency height** `s₋ = cos(θ + d)`: `C_j` lies inside the latitude cap when
`θ + d ≤ π` (`−c ≤ h`), lens the cap `(1 − c)/2`; the two caps cover the sphere when `θ + d > π`
(`h < −c`), lens `(1 − s₋)/2 + (1 − c)/2 − 1`. -/
theorem latLens_sMinus {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1) {cj : ℝ}
    (hcj : cj ∈ Ioo (-1 : ℝ) 1) (hh : ⟪n₀, nj⟫ ∈ Ioo (-1 : ℝ) 1) :
    (-cj ≤ ⟪n₀, nj⟫ → latLens n₀ nj cj (sMinus ⟪n₀, nj⟫ cj) = (1 - cj) / 2) ∧
    (⟪n₀, nj⟫ < -cj →
      latLens n₀ nj cj (sMinus ⟪n₀, nj⟫ cj) = (1 - sMinus ⟪n₀, nj⟫ cj) / 2 + (1 - cj) / 2 - 1) := by
  have hr := sqrt_one_sub_sq_pos hh
  have hs := sqrt_one_sub_sq_pos hcj
  have hsq := one_sub_sMinus_sq' hh hcj
  -- `D' = c ρ + h s = sin(d + θ)`
  have hD : cj * √(1 - ⟪n₀, nj⟫ ^ 2) + ⟪n₀, nj⟫ * √(1 - cj ^ 2) =
      sin (arccos ⟪n₀, nj⟫ + arccos cj) := by
    rw [sin_add, sin_arccos, cos_arccos hh.1.le hh.2.le, sin_arccos, cos_arccos hcj.1.le hcj.2.le]
    ring
  have hlt1 : sMinus ⟪n₀, nj⟫ cj < 1 := by
    unfold sMinus
    nlinarith [mul_pos hr hs, mul_pos (by linarith [hcj.1] : (0 : ℝ) < 1 + cj)
      (by linarith [hh.2] : (0 : ℝ) < 1 - ⟪n₀, nj⟫),
      mul_pos (by linarith [hcj.2] : (0 : ℝ) < 1 - cj)
        (by linarith [hh.1] : (0 : ℝ) < 1 + ⟪n₀, nj⟫)]
  have hin : ∀ D : ℝ, D = cj * √(1 - ⟪n₀, nj⟫ ^ 2) + ⟪n₀, nj⟫ * √(1 - cj ^ 2) → D ≠ 0 →
      sMinus ⟪n₀, nj⟫ cj ∈ Ioo (-1 : ℝ) 1 := by
    intro D hDd hD0
    rw [← hDd] at hsq
    have : 0 < D ^ 2 := by positivity
    exact ⟨by nlinarith, hlt1⟩
  have hL := fun hs' => lens_at_sMinus h0 hj hcj hh hs'
  have hθ := arccos_neg cj
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · -- `d + θ ≤ π`: `D' = sin(d + θ) ≥ 0`
    have hdθ : arccos ⟪n₀, nj⟫ ≤ arccos (-cj) := arccos_le_arccos hle
    have hD0 : 0 ≤ cj * √(1 - ⟪n₀, nj⟫ ^ 2) + ⟪n₀, nj⟫ * √(1 - cj ^ 2) := by
      rw [hD]
      exact sin_nonneg_of_nonneg_of_le_pi
        (by linarith [arccos_nonneg ⟪n₀, nj⟫, arccos_nonneg cj]) (by linarith)
    rcases hD0.lt_or_eq with hpos | hzero
    · exact (hL (hin _ rfl hpos.ne')).1 hpos
    · -- `D' = 0` means `s₋ = −1`: the latitude cap is the whole sphere
      rw [← hzero] at hsq
      have h1 : sMinus ⟪n₀, nj⟫ cj = -1 := by nlinarith
      rw [h1, latLens_of_le_neg_one h0 hj cj le_rfl, omega_capT hj ⟨hcj.1.le, hcj.2.le⟩]
  · -- `d + θ > π`: `D' = sin(d + θ) < 0`
    have hdθ : arccos (-cj) < arccos ⟪n₀, nj⟫ :=
      arccos_lt_arccos hh.1.le hlt (by linarith [hcj.1])
    have hneg : cj * √(1 - ⟪n₀, nj⟫ ^ 2) + ⟪n₀, nj⟫ * √(1 - cj ^ 2) < 0 := by
      rw [hD]
      have hpos : 0 < sin (arccos ⟪n₀, nj⟫ + arccos cj - π) :=
        sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [arccos_lt_pi.2 hcj.1, arccos_lt_pi.2 hh.1])
      rw [sin_sub_pi] at hpos
      linarith
    exact (hL (hin _ rfl hneg.ne)).2 hneg

end Sausage.Small.K4Lat
