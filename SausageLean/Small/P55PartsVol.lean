import SausageLean.Small.P55Defs
import SausageLean.Small.P55PartsDefs
import SausageLean.ConeVolume
import SausageLean.Analytic

/-!
# The one-cut parts of a wall in `ℝ³`: closed forms, monotonicity, and the checker's corner values

`lem:parts-mono` for one cut, the case of a 3-code pair:
* `it:pm-cap`: `cap3 ρ t = vol(B_ρ ∩ {w₀ ≥ t}) = (π/3)(ρ − t′)²(2ρ + t′)`, `t′` the clamp of `t`
  to `[−ρ, ρ]` (`cap3_eq`, by slicing along `w₀`); `vol3 ρ = cap3 ρ (−ρ) = (4π/3)ρ³` (`vol3_eq`).
  The part outside the cut is `vol − cap = cap(ρ, −t)` (`capF_add_neg`).
* `it:pm-mono`: `cap` is non-decreasing in `ρ` and non-increasing in `t`, by inclusion of the sets
  (`capF_mono`); so `vol` and `vol − cap` are non-decreasing in `ρ` and `t`.
* every volume is unchanged when `t` is clamped to `[−1, 1]`, as `ρ ≤ 1` (`capF_clampOne`).

The checker's corner values `capD` enclose `capF` at dyadic points (`mem_capD`), and `lamLo`,
`lamHi` bound `Ξ`'s kernel `−⅔ vol + κ cap` on a box of `(ρ, t)` (`lamLo_le`, `le_lamHi`).
-/

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI

/-! ## The closed form -/

/-- The clamp of `t` to `[−ρ, ρ]`. -/
def tClamp (ρ t : ℝ) : ℝ := max (-ρ) (min t ρ)

/-- **The cap volume in closed form** (`lem:parts-mono` `it:pm-cap`):
`(π/3)(ρ − t′)²(2ρ + t′)`, `t′ = tClamp ρ t`. -/
def capF (ρ t : ℝ) : ℝ := π / 3 * (ρ - tClamp ρ t) ^ 2 * (2 * ρ + tClamp ρ t)

theorem tClamp_neg {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : tClamp ρ (-t) = -tClamp ρ t := by
  unfold tClamp
  rcases le_total t ρ with h1 | h1 <;> rcases le_total (-ρ) t with h2 | h2 <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem capF_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : 0 ≤ capF ρ t := by
  unfold capF
  have h : -ρ ≤ tClamp ρ t := le_max_left _ _
  have := pi_pos
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith)

/-- `vol = cap(ρ, −ρ) = (4π/3)ρ³`. -/
theorem capF_neg_self {ρ : ℝ} (hρ : 0 ≤ ρ) : capF ρ (-ρ) = 4 * π / 3 * ρ ^ 3 := by
  have : tClamp ρ (-ρ) = -ρ := by
    unfold tClamp; rw [min_eq_left (by linarith), max_eq_left le_rfl]
  rw [capF, this]; ring

/-- **The part outside the cut**: `cap(ρ, t) + cap(ρ, −t) = vol`. -/
theorem capF_add_neg {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : capF ρ t + capF ρ (-t) = capF ρ (-ρ) := by
  rw [capF_neg_self hρ, capF, capF, tClamp_neg hρ]; ring

/-- Clamping `t` to `[−1, 1]` changes nothing when `ρ ≤ 1`. -/
theorem capF_clampOne {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (t : ℝ) :
    capF ρ (max (-1) (min t 1)) = capF ρ t := by
  have : tClamp ρ (max (-1) (min t 1)) = tClamp ρ t := by
    unfold tClamp
    rcases le_total t 1 with h1 | h1 <;> rcases le_total (-1) t with h2 | h2 <;>
      rcases le_total t ρ with h3 | h3 <;> rcases le_total (-ρ) t with h4 | h4 <;>
      simp only [min_def, max_def] <;> split_ifs <;> linarith
  rw [capF, capF, this]

/-! ## `vol3` and `cap3` by slicing -/

/-- The first basis vector of `ℝ³`, the cut's normal. -/
private def aux_pv_e0 : E 3 := EuclideanSpace.single 0 1

private lemma aux_pv_e0_norm : ‖aux_pv_e0‖ = 1 := by simp [aux_pv_e0]

private lemma aux_pv_coord (s : ℝ) (y : (ℝ ∙ aux_pv_e0)ᗮ) :
    (s • aux_pv_e0 + (y : E 3)) 0 = s := by
  have hy : ⟪aux_pv_e0, (y : E 3)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have h0 : ((y : E 3)) 0 = 0 := by
    have := hy
    simp only [aux_pv_e0, EuclideanSpace.inner_single_left, map_one, one_mul] at this
    exact this
  simp [aux_pv_e0, h0]

private lemma aux_pv_norm_sq (s : ℝ) (y : (ℝ ∙ aux_pv_e0)ᗮ) :
    ‖s • aux_pv_e0 + (y : E 3)‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  have hy : ⟪aux_pv_e0, (y : E 3)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  rw [norm_add_sq_real, norm_smul, real_inner_smul_left, hy, aux_pv_e0_norm, Real.norm_eq_abs,
    Submodule.norm_coe]
  rw [mul_one, mul_zero, mul_zero, add_zero, sq_abs]

/-- The disc of `e₀^⊥` of radius `√R` has area `πR` (`R ≥ 0`). -/
private lemma aux_pv_disc {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : (ℝ ∙ aux_pv_e0)ᗮ) (√R)) = ENNReal.ofReal (π * R) := by
  have hfr : Module.finrank ℝ (ℝ ∙ aux_pv_e0)ᗮ = 2 :=
    finrank_orthogonal_singleton (by norm_num) (ne_zero_of_norm_eq_one aux_pv_e0_norm)
  have : Nontrivial (ℝ ∙ aux_pv_e0)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [InnerProductSpace.volume_closedBall, hfr]
  have hg : Real.Gamma ((2 : ℕ) / 2 + 1) = 1 := by norm_num
  rw [hg, Real.sq_sqrt pi_pos.le, div_one, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hR, ← ENNReal.ofReal_mul hR, mul_comm]

/-- The slice of `B_ρ ∩ {w₀ ≥ t}` at height `s`. -/
private lemma aux_pv_slice {ρ t : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) :
    volume (Prod.mk s ⁻¹' ((splitEquiv aux_pv_e0 (ne_zero_of_norm_eq_one aux_pv_e0_norm)) ⁻¹'
      (closedBall (0 : E 3) ρ ∩ {w | t ≤ w 0}))) =
    (Icc (max t (-ρ)) ρ).indicator (fun s => ENNReal.ofReal (π * (ρ ^ 2 - s ^ 2))) s := by
  have hmem : ∀ y : (ℝ ∙ aux_pv_e0)ᗮ,
      y ∈ Prod.mk s ⁻¹' ((splitEquiv aux_pv_e0 (ne_zero_of_norm_eq_one aux_pv_e0_norm)) ⁻¹'
        (closedBall (0 : E 3) ρ ∩ {w | t ≤ w 0})) ↔ s ^ 2 + ‖y‖ ^ 2 ≤ ρ ^ 2 ∧ t ≤ s := by
    intro y
    simp only [mem_preimage, splitEquiv_apply, mem_inter_iff, mem_closedBall_zero_iff,
      mem_ofPred_eq, aux_pv_coord]
    rw [← aux_pv_norm_sq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨pow_le_pow_left₀ (norm_nonneg _) h1 2, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) hρ two_ne_zero).1 h1, h2⟩
  by_cases hs : s ∈ Icc (max t (-ρ)) ρ
  · rw [indicator_of_mem hs]
    have hR : 0 ≤ ρ ^ 2 - s ^ 2 := by
      obtain ⟨h1, h2⟩ := hs
      have : -ρ ≤ s := le_trans (le_max_right _ _) h1
      nlinarith
    have hts : t ≤ s := le_trans (le_max_left _ _) hs.1
    have : Prod.mk s ⁻¹' ((splitEquiv aux_pv_e0 (ne_zero_of_norm_eq_one aux_pv_e0_norm)) ⁻¹'
        (closedBall (0 : E 3) ρ ∩ {w | t ≤ w 0})) =
        closedBall (0 : (ℝ ∙ aux_pv_e0)ᗮ) (√(ρ ^ 2 - s ^ 2)) := by
      ext y
      rw [hmem, mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hR]
      constructor
      · rintro ⟨h1, -⟩; linarith
      · intro h; exact ⟨by linarith, hts⟩
    rw [this, aux_pv_disc hR]
  · rw [indicator_of_notMem hs]
    have : Prod.mk s ⁻¹' ((splitEquiv aux_pv_e0 (ne_zero_of_norm_eq_one aux_pv_e0_norm)) ⁻¹'
        (closedBall (0 : E 3) ρ ∩ {w | t ≤ w 0})) = ∅ := by
      ext y
      rw [hmem]
      simp only [mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      apply hs
      have hy := sq_nonneg ‖y‖
      refine ⟨max_le h2 ?_, ?_⟩ <;> nlinarith
    rw [this, measure_empty]

/-- `∫_a^ρ π(ρ² − s²) ds`. -/
private lemma aux_pv_poly (a ρ : ℝ) :
    ∫ s in a..ρ, π * (ρ ^ 2 - s ^ 2) = π * (ρ ^ 2 * (ρ - a) - (ρ ^ 3 - a ^ 3) / 3) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  ring

/-- **`cap3` in closed form** (`lem:parts-mono` `it:pm-cap`). -/
theorem cap3_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : cap3 ρ t = capF ρ t := by
  set η := aux_pv_e0
  have hη0 := ne_zero_of_norm_eq_one aux_pv_e0_norm
  set S : Set (E 3) := closedBall (0 : E 3) ρ ∩ {w | t ≤ w 0}
  have hS : MeasurableSet S :=
    measurableSet_closedBall.inter (measurableSet_le measurable_const (by fun_prop))
  have hP : MeasurableSet ((splitEquiv η hη0) ⁻¹' S) :=
    hS.preimage (splitEquiv η hη0).continuous.measurable
  have h1 : volume S = ∫⁻ s, (Icc (max t (-ρ)) ρ).indicator
      (fun s => ENNReal.ofReal (π * (ρ ^ 2 - s ^ 2))) s := by
    rw [← (measurePreserving_splitEquiv aux_pv_e0_norm).measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply hP]
    exact lintegral_congr fun s => aux_pv_slice hρ s
  rw [lintegral_indicator measurableSet_Icc] at h1
  unfold cap3
  change (volume S).toReal = _
  rw [h1]
  set a := max t (-ρ)
  by_cases ha : a ≤ ρ
  · have hnn : ∀ s ∈ Icc a ρ, 0 ≤ π * (ρ ^ 2 - s ^ 2) := by
      intro s hs
      have : -ρ ≤ s := le_trans (le_max_right _ _) hs.1
      have := pi_pos
      have : s ^ 2 ≤ ρ ^ 2 := by nlinarith [hs.2]
      nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun s : ℝ => π * (ρ ^ 2 - s ^ 2)).integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha, aux_pv_poly]
    have hcl : tClamp ρ t = a := by
      unfold tClamp
      have : t ≤ ρ := le_trans (le_max_left _ _) ha
      rw [min_eq_left this, max_comm]
    rw [ENNReal.toReal_ofReal (by
      have := intervalIntegral.integral_nonneg (μ := volume) ha (fun s hs => hnn s hs)
      rwa [aux_pv_poly] at this), capF, hcl]
    ring
  · rw [Icc_eq_empty ha, Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero]
    have hcl : tClamp ρ t = ρ := by
      unfold tClamp
      have : ρ < t := by
        by_contra h; push Not at h
        exact ha (max_le h (by linarith))
      rw [min_eq_right this.le, max_eq_right (by linarith)]
    rw [capF, hcl]; ring

/-- **`vol3` in closed form**: `vol3 ρ = cap(ρ, −ρ) = (4π/3)ρ³`. -/
theorem vol3_eq {ρ : ℝ} (hρ : 0 ≤ ρ) : vol3 ρ = capF ρ (-ρ) := by
  rw [capF_neg_self hρ, vol3, EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hk : √π ^ (3 : ℕ) / Real.Gamma ((3 : ℕ) / 2 + 1) = 4 * π / 3 := by
    have := kappa_three; unfold kappa at this; push_cast at this ⊢; exact this
  rw [hk, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (by have := pi_pos; positivity)]
  ring

/-! ## Monotonicity (`lem:parts-mono` `it:pm-mono`) -/

/-- `cap3` grows with `ρ` and shrinks with `t`: the sets do. -/
theorem cap3_mono {ρ ρ' t t' : ℝ} (hρ : ρ ≤ ρ') (ht : t' ≤ t) : cap3 ρ t ≤ cap3 ρ' t' := by
  unfold cap3
  refine ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left
    (measure_closedBall_lt_top (x := (0 : E 3)) (r := ρ')).ne) (measure_mono ?_)
  intro w ⟨h1, h2⟩
  exact ⟨closedBall_subset_closedBall hρ h1, le_trans ht h2⟩

/-- **`cap` is non-decreasing in `ρ ≥ 0` and non-increasing in `t`.** -/
theorem capF_mono {ρ ρ' t t' : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ ρ') (ht : t' ≤ t) :
    capF ρ t ≤ capF ρ' t' := by
  rw [← cap3_eq h0, ← cap3_eq (h0.trans hρ)]
  exact cap3_mono hρ ht

/-! ## The checker's corner values -/

/-- `capD` encloses `capF` at a dyadic point `(ρ, t) = (r, t)/2^p`. -/
theorem mem_capD (p : Nat) {r : Int} (hr : 0 ≤ r) (t : Int) :
    Mem p (capD p r t) (capF ((r : ℝ) / 2 ^ p) ((t : ℝ) / 2 ^ p)) := by
  have h2p := twoPow_cast_pos p
  set tc : Int := imax (isub 0 r) (imin t r)
  have htc : ((tc : Int) : ℝ) / 2 ^ p = tClamp ((r : ℝ) / 2 ^ p) ((t : ℝ) / 2 ^ p) := by
    simp only [tc, imax_eq, imin_eq, isub_eq, Int.cast_max, Int.cast_min, Int.cast_sub,
      Int.cast_zero, tClamp]
    rw [← max_div_div_right h2p.le, ← min_div_div_right h2p.le]
    ring_nf
  set v : Int := isub r tc * isub r tc * (r + r + tc)
  have hv0 : 0 ≤ v := by
    have h1 : 0 ≤ r + r + tc := by
      have : isub 0 r ≤ tc := by simp only [tc, imax_eq]; exact le_max_left _ _
      rw [isub_eq] at this; omega
    exact mul_nonneg (mul_self_nonneg _) h1
  have hden : (0 : Int) < 3 * twoPow (3 * p) := by have := twoPow_pos (3 * p); omega
  have hval : capF ((r : ℝ) / 2 ^ p) ((t : ℝ) / 2 ^ p) =
      Real.pi * (v : ℝ) / ((3 * twoPow (3 * p) : Int) : ℝ) := by
    rw [capF, ← htc]
    simp only [v, isub_eq]
    push_cast
    rw [twoPow_cast]
    field_simp
    ring
  have hpi := mem_piI p
  have hvR : (0 : ℝ) ≤ v := by exact_mod_cast hv0
  have hdR : (0 : ℝ) < ((3 * twoPow (3 * p) : Int) : ℝ) := by exact_mod_cast hden
  have e3 : ((3 * twoPow (3 * p) : Int) : ℝ) = 3 * ((2 : ℝ) ^ p) ^ 3 := by
    push_cast; rw [twoPow_cast]; ring
  rw [hval]
  constructor
  · have hf := fdiv_le (n := (piI p).lo * v) hden
    have : ((piI p).lo : ℝ) * v ≤ Real.pi * 2 ^ p * v := by
      have := hpi.1; rw [div_le_iff₀ h2p] at this; exact mul_le_mul_of_nonneg_right this hvR
    calc ((fdiv ((piI p).lo * v) (3 * twoPow (3 * p)) : Int) : ℝ) / 2 ^ p
        ≤ (((piI p).lo * v : Int) : ℝ) / ((3 * twoPow (3 * p) : Int) : ℝ) / 2 ^ p :=
          div_le_div_of_nonneg_right hf h2p.le
      _ ≤ Real.pi * v / ((3 * twoPow (3 * p) : Int) : ℝ) := by
          rw [div_div, div_le_div_iff₀ (by positivity) hdR]
          have h := mul_le_mul_of_nonneg_right this hdR.le
          push_cast at h ⊢
          nlinarith [h]
  · have hc := le_cdiv (n := (piI p).hi * v) hden
    have : Real.pi * 2 ^ p * v ≤ ((piI p).hi : ℝ) * v := by
      have := hpi.2; rw [le_div_iff₀ h2p] at this; exact mul_le_mul_of_nonneg_right this hvR
    calc Real.pi * v / ((3 * twoPow (3 * p) : Int) : ℝ)
        ≤ (((piI p).hi * v : Int) : ℝ) / ((3 * twoPow (3 * p) : Int) : ℝ) / 2 ^ p := by
          rw [div_div, div_le_div_iff₀ hdR (by positivity)]
          have h := mul_le_mul_of_nonneg_right this hdR.le
          push_cast at h ⊢
          nlinarith [h]
      _ ≤ ((cdiv ((piI p).hi * v) (3 * twoPow (3 * p)) : Int) : ℝ) / 2 ^ p :=
          div_le_div_of_nonneg_right hc h2p.le

theorem mem_smulD {p : Nat} (c : Int) {X : DI} {x : ℝ} (hx : Mem p X x) :
    Mem p (smulD c X) ((c : ℝ) * x) := by
  have h2p := twoPow_cast_pos p
  unfold smulD
  split_ifs with h
  · have hc : (0 : ℝ) ≤ c := by exact_mod_cast (ile_iff _ _).1 h
    constructor
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.1 hc
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.2 hc
  · have hc : (c : ℝ) ≤ 0 := by
      have : ¬ (0 ≤ c) := fun h' => h ((ile_iff _ _).2 h'); exact_mod_cast (by omega : c ≤ 0)
    constructor
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.2 hc
    · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hx.1 hc

/-- **`Ξ`'s kernel** `−⅔ vol + κ cap` on the wall `B_ρ` cut at `t`, in closed form. -/
def kernJ (κ ρ t : ℝ) : ℝ := -(2 / 3) * capF ρ (-ρ) + κ * capF ρ t

/-- The kernel in the `(V⁰, cap)` form, `V⁰ = cap(ρ, −t)`. -/
private lemma aux_pv_kernJ_B {κ ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    12 * kernJ κ ρ t = -8 * capF ρ (-t) + (12 * κ - 8) * capF ρ t := by
  have := capF_add_neg hρ t
  unfold kernJ; linarith

/-- **The lower end of the kernel on a box of `(ρ, t)`** (`lem:parts-mono` `it:pm-cell` and the
representations after it): for `ρ ∈ [r1, r2]/2^p`, `0 ≤ r1`, `t ∈ [t1, t2]/2^p` and
`κ = k4/4 ≥ 0`, `lamLo ≤ −⅔ vol + κ cap`. -/
theorem lamLo_le {p : Nat} {k4 r1 r2 t1 t2 : Int} (hk : 0 ≤ k4) (hr1 : 0 ≤ r1) {ρ t : ℝ}
    (hρ1 : (r1 : ℝ) / 2 ^ p ≤ ρ) (hρ2 : ρ ≤ (r2 : ℝ) / 2 ^ p) (ht1 : (t1 : ℝ) / 2 ^ p ≤ t)
    (ht2 : t ≤ (t2 : ℝ) / 2 ^ p) :
    ((lamLo p k4 r1 r2 t1 t2 : Int) : ℝ) / 2 ^ p ≤ kernJ ((k4 : ℝ) / 4) ρ t := by
  have h2p := twoPow_cast_pos p
  have hR1 : (0 : ℝ) ≤ (r1 : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hr1) h2p.le
  have hρ0 : 0 ≤ ρ := hR1.trans hρ1
  have hr2 : (0 : Int) ≤ r2 := by
    have h0 : (0 : ℝ) ≤ (r2 : ℝ) / 2 ^ p := hρ0.trans hρ2
    have : (0 : ℝ) ≤ r2 := by
      have := mul_nonneg h0 h2p.le; rwa [div_mul_cancel₀ _ h2p.ne'] at this
    exact_mod_cast this
  have hk' : (0 : ℝ) ≤ k4 := by exact_mod_cast hk
  -- the volumes at the corners
  have hvol : capF ρ (-ρ) ≤ capF ((r2 : ℝ) / 2 ^ p) (-((r2 : ℝ) / 2 ^ p)) :=
    capF_mono hρ0 hρ2 (by linarith)
  have hcap1 : capF ((r1 : ℝ) / 2 ^ p) ((t2 : ℝ) / 2 ^ p) ≤ capF ρ t := capF_mono hR1 hρ1 ht2
  have hcap2 : capF ρ t ≤ capF ((r2 : ℝ) / 2 ^ p) ((t1 : ℝ) / 2 ^ p) := capF_mono hρ0 hρ2 ht1
  have hv0 : capF ρ (-t) ≤ capF ((r2 : ℝ) / 2 ^ p) (-((t2 : ℝ) / 2 ^ p)) :=
    capF_mono hρ0 hρ2 (by linarith)
  -- the two representations
  set A := add (smulD (-8) (capD p r2 (isub 0 r2))) (smulD (3 * k4) (capD p r1 t2))
  have hA : Mem p A (((-8 : Int) : ℝ) * capF ((r2 : ℝ) / 2 ^ p) (-((r2 : ℝ) / 2 ^ p)) +
      ((3 * k4 : Int) : ℝ) * capF ((r1 : ℝ) / 2 ^ p) ((t2 : ℝ) / 2 ^ p)) := by
    have h1 := mem_smulD (-8) (mem_capD p hr2 (isub 0 r2))
    have h2 := mem_smulD (3 * k4) (mem_capD p hr1 t2)
    have e : ((isub 0 r2 : Int) : ℝ) / 2 ^ p = -((r2 : ℝ) / 2 ^ p) := by
      rw [isub_eq]; push_cast; ring
    have := mem_add h1 h2
    rw [e] at this
    exact this
  set capB := if ile 8 (3 * k4) then capD p r1 t2 else capD p r2 t1
  set B := add (smulD (-8) (capD p r2 (isub 0 t2))) (smulD (3 * k4 - 8) capB)
  have hB : ∃ cB : ℝ, Mem p B (((-8 : Int) : ℝ) * capF ((r2 : ℝ) / 2 ^ p) (-((t2 : ℝ) / 2 ^ p)) +
      ((3 * k4 - 8 : Int) : ℝ) * cB) ∧ ((3 * k4 - 8 : Int) : ℝ) * cB ≤
      ((3 * k4 - 8 : Int) : ℝ) * capF ρ t := by
    by_cases h8 : ile 8 (3 * k4) = true
    · refine ⟨capF ((r1 : ℝ) / 2 ^ p) ((t2 : ℝ) / 2 ^ p), ?_, ?_⟩
      · have h1 := mem_smulD (-8) (mem_capD p hr2 (isub 0 t2))
        have h2 := mem_smulD (3 * k4 - 8) (mem_capD p hr1 t2)
        have e : ((isub 0 t2 : Int) : ℝ) / 2 ^ p = -((t2 : ℝ) / 2 ^ p) := by
          rw [isub_eq]; push_cast; ring
        have := mem_add h1 h2
        rw [e] at this
        simp only [B, capB, h8, ↓reduceIte]
        exact this
      · have : (0 : ℝ) ≤ ((3 * k4 - 8 : Int) : ℝ) := by
          have := (ile_iff _ _).1 h8; exact_mod_cast (by omega : (0 : Int) ≤ 3 * k4 - 8)
        exact mul_le_mul_of_nonneg_left hcap1 this
    · refine ⟨capF ((r2 : ℝ) / 2 ^ p) ((t1 : ℝ) / 2 ^ p), ?_, ?_⟩
      · have h1 := mem_smulD (-8) (mem_capD p hr2 (isub 0 t2))
        have h2 := mem_smulD (3 * k4 - 8) (mem_capD p hr2 t1)
        have e : ((isub 0 t2 : Int) : ℝ) / 2 ^ p = -((t2 : ℝ) / 2 ^ p) := by
          rw [isub_eq]; push_cast; ring
        have := mem_add h1 h2
        rw [e] at this
        simp only [B, capB, Bool.not_eq_true] at h8 ⊢
        simp only [h8]
        exact this
      · have : ((3 * k4 - 8 : Int) : ℝ) ≤ 0 := by
          have : ¬ (8 ≤ 3 * k4) := fun h => h8 ((ile_iff _ _).2 h)
          exact_mod_cast (by omega : 3 * k4 - 8 ≤ (0 : Int))
        exact mul_le_mul_of_nonpos_left hcap2 this
  obtain ⟨cB, hBm, hBle⟩ := hB
  have hJ := aux_pv_kernJ_B (κ := (k4 : ℝ) / 4) hρ0 t
  have hA' : (A.lo : ℝ) / 2 ^ p ≤ 12 * kernJ ((k4 : ℝ) / 4) ρ t := by
    refine hA.1.trans ?_
    unfold kernJ
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hcap1 (by positivity : (0 : ℝ) ≤ 3 * (k4 : ℝ))]
  have hB' : (B.lo : ℝ) / 2 ^ p ≤ 12 * kernJ ((k4 : ℝ) / 4) ρ t := by
    refine hBm.1.trans ?_
    rw [hJ]
    have : ((3 * k4 - 8 : Int) : ℝ) = 12 * ((k4 : ℝ) / 4) - 8 := by push_cast; ring
    rw [this] at hBle ⊢
    linarith
  have hmax : ((imax A.lo B.lo : Int) : ℝ) / 2 ^ p ≤ 12 * kernJ ((k4 : ℝ) / 4) ρ t := by
    rw [imax_eq, Int.cast_max, ← max_div_div_right h2p.le]
    exact max_le hA' hB'
  have hf := fdiv_le (n := imax A.lo B.lo) (d := 12) (by norm_num)
  unfold lamLo
  calc ((fdiv (imax A.lo B.lo) 12 : Int) : ℝ) / 2 ^ p
      ≤ ((imax A.lo B.lo : Int) : ℝ) / 12 / 2 ^ p := by
        apply div_le_div_of_nonneg_right _ h2p.le; exact_mod_cast hf
    _ ≤ kernJ ((k4 : ℝ) / 4) ρ t := by
        rw [div_div, mul_comm, ← div_div]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
        linarith

/-- **The upper end of the kernel on a box of `(ρ, t)`** (the mirror of `lamLo_le`). -/
theorem le_lamHi {p : Nat} {k4 r1 r2 t1 t2 : Int} (hk : 0 ≤ k4) (hr1 : 0 ≤ r1) {ρ t : ℝ}
    (hρ1 : (r1 : ℝ) / 2 ^ p ≤ ρ) (hρ2 : ρ ≤ (r2 : ℝ) / 2 ^ p) (ht1 : (t1 : ℝ) / 2 ^ p ≤ t)
    (ht2 : t ≤ (t2 : ℝ) / 2 ^ p) :
    kernJ ((k4 : ℝ) / 4) ρ t ≤ ((lamHi p k4 r1 r2 t1 t2 : Int) : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hR1 : (0 : ℝ) ≤ (r1 : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hr1) h2p.le
  have hρ0 : 0 ≤ ρ := hR1.trans hρ1
  have hr2 : (0 : Int) ≤ r2 := by
    have h0 : (0 : ℝ) ≤ (r2 : ℝ) / 2 ^ p := hρ0.trans hρ2
    have : (0 : ℝ) ≤ r2 := by
      have := mul_nonneg h0 h2p.le; rwa [div_mul_cancel₀ _ h2p.ne'] at this
    exact_mod_cast this
  have hk' : (0 : ℝ) ≤ k4 := by exact_mod_cast hk
  have hvol : capF ((r1 : ℝ) / 2 ^ p) (-((r1 : ℝ) / 2 ^ p)) ≤ capF ρ (-ρ) :=
    capF_mono hR1 hρ1 (by linarith)
  have hcap1 : capF ((r1 : ℝ) / 2 ^ p) ((t2 : ℝ) / 2 ^ p) ≤ capF ρ t := capF_mono hR1 hρ1 ht2
  have hcap2 : capF ρ t ≤ capF ((r2 : ℝ) / 2 ^ p) ((t1 : ℝ) / 2 ^ p) := capF_mono hρ0 hρ2 ht1
  have hv0 : capF ((r1 : ℝ) / 2 ^ p) (-((t1 : ℝ) / 2 ^ p)) ≤ capF ρ (-t) :=
    capF_mono hR1 hρ1 (by linarith)
  set A := add (smulD (-8) (capD p r1 (isub 0 r1))) (smulD (3 * k4) (capD p r2 t1))
  have hA : Mem p A (((-8 : Int) : ℝ) * capF ((r1 : ℝ) / 2 ^ p) (-((r1 : ℝ) / 2 ^ p)) +
      ((3 * k4 : Int) : ℝ) * capF ((r2 : ℝ) / 2 ^ p) ((t1 : ℝ) / 2 ^ p)) := by
    have h1 := mem_smulD (-8) (mem_capD p hr1 (isub 0 r1))
    have h2 := mem_smulD (3 * k4) (mem_capD p hr2 t1)
    have e : ((isub 0 r1 : Int) : ℝ) / 2 ^ p = -((r1 : ℝ) / 2 ^ p) := by
      rw [isub_eq]; push_cast; ring
    have := mem_add h1 h2
    rw [e] at this
    exact this
  set capB := if ile 8 (3 * k4) then capD p r2 t1 else capD p r1 t2
  set B := add (smulD (-8) (capD p r1 (isub 0 t1))) (smulD (3 * k4 - 8) capB)
  have hB : ∃ cB : ℝ, Mem p B (((-8 : Int) : ℝ) * capF ((r1 : ℝ) / 2 ^ p) (-((t1 : ℝ) / 2 ^ p)) +
      ((3 * k4 - 8 : Int) : ℝ) * cB) ∧ ((3 * k4 - 8 : Int) : ℝ) * capF ρ t ≤
      ((3 * k4 - 8 : Int) : ℝ) * cB := by
    have e : ((isub 0 t1 : Int) : ℝ) / 2 ^ p = -((t1 : ℝ) / 2 ^ p) := by
      rw [isub_eq]; push_cast; ring
    by_cases h8 : ile 8 (3 * k4) = true
    · refine ⟨capF ((r2 : ℝ) / 2 ^ p) ((t1 : ℝ) / 2 ^ p), ?_, ?_⟩
      · have h1 := mem_smulD (-8) (mem_capD p hr1 (isub 0 t1))
        have h2 := mem_smulD (3 * k4 - 8) (mem_capD p hr2 t1)
        have := mem_add h1 h2
        rw [e] at this
        simp only [B, capB, h8, ↓reduceIte]
        exact this
      · have : (0 : ℝ) ≤ ((3 * k4 - 8 : Int) : ℝ) := by
          have := (ile_iff _ _).1 h8; exact_mod_cast (by omega : (0 : Int) ≤ 3 * k4 - 8)
        exact mul_le_mul_of_nonneg_left hcap2 this
    · refine ⟨capF ((r1 : ℝ) / 2 ^ p) ((t2 : ℝ) / 2 ^ p), ?_, ?_⟩
      · have h1 := mem_smulD (-8) (mem_capD p hr1 (isub 0 t1))
        have h2 := mem_smulD (3 * k4 - 8) (mem_capD p hr1 t2)
        have := mem_add h1 h2
        rw [e] at this
        simp only [B, capB, Bool.not_eq_true] at h8 ⊢
        simp only [h8]
        exact this
      · have : ((3 * k4 - 8 : Int) : ℝ) ≤ 0 := by
          have : ¬ (8 ≤ 3 * k4) := fun h => h8 ((ile_iff _ _).2 h)
          exact_mod_cast (by omega : 3 * k4 - 8 ≤ (0 : Int))
        exact mul_le_mul_of_nonpos_left hcap1 this
  obtain ⟨cB, hBm, hBle⟩ := hB
  have hJ := aux_pv_kernJ_B (κ := (k4 : ℝ) / 4) hρ0 t
  have hA' : 12 * kernJ ((k4 : ℝ) / 4) ρ t ≤ (A.hi : ℝ) / 2 ^ p := by
    refine le_trans ?_ hA.2
    unfold kernJ
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hcap2 (by positivity : (0 : ℝ) ≤ 3 * (k4 : ℝ))]
  have hB' : 12 * kernJ ((k4 : ℝ) / 4) ρ t ≤ (B.hi : ℝ) / 2 ^ p := by
    refine le_trans ?_ hBm.2
    rw [hJ]
    have : ((3 * k4 - 8 : Int) : ℝ) = 12 * ((k4 : ℝ) / 4) - 8 := by push_cast; ring
    rw [this] at hBle ⊢
    linarith
  have hmin : 12 * kernJ ((k4 : ℝ) / 4) ρ t ≤ ((imin A.hi B.hi : Int) : ℝ) / 2 ^ p := by
    rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le]
    exact le_min hA' hB'
  have hc := le_cdiv (n := imin A.hi B.hi) (d := 12) (by norm_num)
  unfold lamHi
  calc kernJ ((k4 : ℝ) / 4) ρ t
      ≤ ((imin A.hi B.hi : Int) : ℝ) / 12 / 2 ^ p := by
        rw [div_div, mul_comm, ← div_div]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
        linarith
    _ ≤ ((cdiv (imin A.hi B.hi) 12 : Int) : ℝ) / 2 ^ p := by
        apply div_le_div_of_nonneg_right _ h2p.le; exact_mod_cast hc

end Sausage.Small.P55
