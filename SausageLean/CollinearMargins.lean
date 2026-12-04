import SausageLean.Capsule
import SausageLean.Claimants
import SausageLean.EndCell

/-!
# The margins of collinear centres (`lem:collinear`, margin half)

`lem:collinear`: for centres `c_j = c_1 + s_j e` on a line, `0 = s_1 < s_2 < ⋯ < s_n`, the
margins are `μ_1 = s_2/2 − 1`, `μ_n = (s_n − s_{n−1})/2 − 1`, and
`μ_j = (s_{j+1} − s_{j−1})/2 − 2` for `1 < j < n`; when consecutive gaps are at least `2`, every
`μ_j ≥ 0`, and every `μ_j = 0` iff the centres form a sausage. The volume half of the lemma is
`sausage_of_collinear`.

* `mu_eq_of_collinear_interior`, `mu_eq_of_collinear_end`: the margin of one cell from its
  neighbours on the line. The Voronoi cell is a slab (an inner centre) or a half-space (an end
  centre); the cell is a cylinder of length `(s_{j+1} − s_{j−1})/2`, or a half-ball together with
  a cylinder of length `s_2/2`; and `θ` is `0`, or `½`. Neither uses the packing condition: only
  the order of the centres on the line enters.
* `collinear_margins`: the three formulas in the indexing of `lem:collinear` (shifted to start
  at `0`).
* `mu_nonneg_of_collinear`, `forall_mu_eq_zero_iff_isSausage_of_collinear`: the closing
  sentence of `lem:collinear`, for every collinear packing in every dimension `d ≥ 1`.

The volumes are computed by Cavalieri's principle along `e`, as the volume half computes the
volume of the whole capsule.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped Pointwise RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### Slicing along a unit direction -/

/-- `E d = ℝ e ⊕ e^⊥` as a measure-preserving map. -/
private lemma aux_cm_split {d : ℕ} {e : E d} (he : ‖e‖ = 1) :
    MeasurePreserving (fun q : ℝ × (ℝ ∙ e)ᗮ => q.1 • e + (q.2 : E d))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) volume := by
  set S := (ℝ ∙ e)
  have h1 : MeasurePreserving (Prod.map (LinearIsometryEquiv.toSpanUnitSingleton e he)
      (id : S ᗮ → Sᗮ)) ((volume : Measure ℝ).prod (volume : Measure Sᗮ))
      ((volume : Measure S).prod (volume : Measure Sᗮ)) :=
    (LinearIsometryEquiv.measurePreserving _).prod (MeasurePreserving.id _)
  have h2 := (WithLp.volume_preserving_toLp S Sᗮ)
  have h3 := (S.orthogonalDecomposition.symm).measurePreserving
  convert h3.comp (h2.comp h1) using 1
  funext q
  simp

/-- Cavalieri's principle along `e`: the volume of a measurable set is the integral over
`w ∈ e^⊥` of the length of the slice `{s : c + (s e + w) ∈ S}`. -/
private lemma aux_cm_volume_slice {d : ℕ} {e : E d} (he : ‖e‖ = 1) (c : E d) {S : Set (E d)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ w : (ℝ ∙ e)ᗮ, volume {s : ℝ | c + (s • e + (w : E d)) ∈ S} := by
  have hφ : MeasurePreserving (fun q : ℝ × (ℝ ∙ e)ᗮ => c + (q.1 • e + (q.2 : E d)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ e)ᗮ)) volume :=
    (measurePreserving_add_left volume c).comp (aux_cm_split he)
  rw [← hφ.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (hφ.measurable hS)]
  rfl

/-- The unit ball of the hyperplane `e^⊥` has volume `κ_{d−1}` (`d ≥ 1`; at `d = 1` the
hyperplane is `{0}` and both sides are `1`). -/
private lemma aux_cm_volume_closedBall_orthogonal {d : ℕ} (hd : 1 ≤ d) {e : E d} (he : ‖e‖ = 1) :
    volume (closedBall (0 : (ℝ ∙ e)ᗮ) 1) = ENNReal.ofReal (kappa (d - 1)) := by
  have hfr : Module.finrank ℝ (ℝ ∙ e)ᗮ = d - 1 := by
    have : Fact (Module.finrank ℝ (E d) = (d - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    exact Submodule.finrank_orthogonal_span_singleton (by rintro rfl; simp at he)
  rcases Nat.lt_or_ge 1 d with h2 | h1
  · have : Nontrivial (ℝ ∙ e)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    rw [InnerProductSpace.volume_closedBall, hfr, ENNReal.ofReal_one, one_pow, one_mul, kappa]
  · have hd1 : d = 1 := by omega
    have hfr0 : Module.finrank ℝ (ℝ ∙ e)ᗮ = 0 := by rw [hfr]; omega
    have : Subsingleton (ℝ ∙ e)ᗮ := Module.finrank_zero_iff.1 hfr0
    have hP := (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).volume_parallelepiped
    have h0 : (0 : (ℝ ∙ e)ᗮ) ∈ parallelepiped (stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ) :=
      (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    rw [Subsingleton.eq_univ_of_nonempty ⟨0, h0⟩] at hP
    rw [Subsingleton.eq_univ_of_nonempty ⟨0, mem_closedBall_self zero_le_one⟩, hP, hd1,
      Nat.sub_self, kappa_zero, ENNReal.ofReal_one]

/-- `|s e + w|² = s² + |w|²` for `w ∈ e^⊥`. -/
private lemma aux_cm_norm_sq {d : ℕ} {e : E d} (he : ‖e‖ = 1) (s : ℝ) (w : (ℝ ∙ e)ᗮ) :
    ‖s • e + (w : E d)‖ ^ 2 = s ^ 2 + ‖w‖ ^ 2 := by
  have hw0 : ⟪e, (w : E d)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  rw [norm_add_sq_real, real_inner_smul_left, hw0, mul_zero, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs, Submodule.norm_coe]
  ring

/-- `⟨s e + w, t e⟩ = s t` for `w ∈ e^⊥`. -/
private lemma aux_cm_inner {d : ℕ} {e : E d} (he : ‖e‖ = 1) (s t : ℝ) (w : (ℝ ∙ e)ᗮ) :
    ⟪s • e + (w : E d), t • e⟫ = s * t := by
  have hw0 : ⟪(w : E d), e⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, hw0]
  ring

/-- The half-ball integral: `∫_{|w| ≤ 1} √(1 − |w|²) dw = κ_d / 2` over `e^⊥`. -/
private lemma aux_cm_half_ball {d : ℕ} (hd : 1 ≤ d) {e : E d} (he : ‖e‖ = 1) :
    ∫⁻ w : (ℝ ∙ e)ᗮ, (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
        (fun w => ENNReal.ofReal √(1 - ‖w‖ ^ 2)) w = ENNReal.ofReal (kappa d / 2) := by
  have hball := aux_cm_volume_slice he (0 : E d) (measurableSet_closedBall (x := (0 : E d))
    (ε := 1))
  rw [volume_closedBall_eq_kappa hd] at hball
  have hslice : ∀ w : (ℝ ∙ e)ᗮ,
      volume {s : ℝ | (0 : E d) + (s • e + (w : E d)) ∈ closedBall (0 : E d) 1} =
        2 * (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
          (fun w => ENNReal.ofReal √(1 - ‖w‖ ^ 2)) w := by
    intro w
    have hmem : ∀ s : ℝ, (0 : E d) + (s • e + (w : E d)) ∈ closedBall (0 : E d) 1 ↔
        s ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
      intro s
      rw [zero_add, mem_closedBall_zero_iff, ← aux_cm_norm_sq he s w]
      constructor
      · intro h; nlinarith [norm_nonneg (s • e + (w : E d))]
      · intro h
        by_contra h'
        push Not at h'
        nlinarith
    by_cases hw : ‖w‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hw)]
      have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hR := Real.sq_sqrt h1
      have hR0 := Real.sqrt_nonneg (1 - ‖w‖ ^ 2)
      have : {s : ℝ | (0 : E d) + (s • e + (w : E d)) ∈ closedBall (0 : E d) 1} =
          Icc (-√(1 - ‖w‖ ^ 2)) √(1 - ‖w‖ ^ 2) := by
        ext s
        rw [mem_ofPred_eq, hmem, mem_Icc]
        constructor
        · intro h
          have := Real.abs_le_sqrt (x := s) (y := 1 - ‖w‖ ^ 2) (by nlinarith [sq_abs s])
          exact abs_le.1 this
        · rintro ⟨h1, h2⟩
          nlinarith
      rw [this, Real.volume_Icc, show √(1 - ‖w‖ ^ 2) - -√(1 - ‖w‖ ^ 2) =
        2 * √(1 - ‖w‖ ^ 2) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    · rw [indicator_of_notMem (fun h => hw (mem_closedBall_zero_iff.1 h)), mul_zero]
      have : {s : ℝ | (0 : E d) + (s • e + (w : E d)) ∈ closedBall (0 : E d) 1} = ∅ := by
        ext s
        rw [mem_ofPred_eq, hmem]
        simp only [mem_empty_iff_false, iff_false, not_le]
        push Not at hw
        nlinarith [sq_nonneg s, norm_nonneg w]
      rw [this, measure_empty]
  have hmeas : Measurable fun w : (ℝ ∙ e)ᗮ => (closedBall (0 : (ℝ ∙ e)ᗮ) 1).indicator
      (fun w => ENNReal.ofReal √(1 - ‖w‖ ^ 2)) w :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_closedBall
  rw [lintegral_congr hslice, lintegral_const_mul _ hmeas] at hball
  have h2 : ENNReal.ofReal (kappa d) = 2 * ENNReal.ofReal (kappa d / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [h2] at hball
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hball.symm

/-! ### Centres on a line -/

/-- Centres on the line `c + ℝ e` with coordinates in a convex set `I` have their convex hull in
`c + I e`. -/
private lemma aux_cm_hull_line {d : ℕ} {C : Finset (E d)} {c e : E d} {I : Set ℝ}
    (hI : Convex ℝ I) (hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e)
    (hpar : ∀ x ∈ C, ⟪x - c, e⟫ ∈ I) {p : E d} (hp : p ∈ convexHull ℝ (C : Set (E d))) :
    ∃ t ∈ I, p = c + t • e := by
  have hcvx : Convex ℝ {p : E d | ∃ t ∈ I, p = c + t • e} := by
    intro x hx y hy a b ha hb hab
    obtain ⟨t₁, h₁, rfl⟩ := hx
    obtain ⟨t₂, h₂, rfl⟩ := hy
    refine ⟨a * t₁ + b * t₂, hI h₁ h₂ ha hb hab, ?_⟩
    obtain rfl : b = 1 - a := by linarith
    module
  exact convexHull_min (fun x hx => by
    exact ⟨_, hpar x (Finset.mem_coe.1 hx), hline x (Finset.mem_coe.1 hx)⟩) hcvx hp

/-- On the line `c + ℝ e`, `x − c = ⟨x − c, e⟩ e`. -/
private lemma aux_cm_sub {d : ℕ} {C : Finset (E d)} {c e : E d}
    (hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e) {x : E d} (hx : x ∈ C) :
    x - c = ⟪x - c, e⟫ • e := by
  conv_lhs => rw [hline x hx]
  abel

/-- The Voronoi half-space test against a centre `c + t e` on the line, for the point
`c + (s e + w)`: `⟨x − c, y − c⟩ ≤ |y − c|²/2` reads `s t ≤ t²/2`. -/
private lemma aux_cm_vor {d : ℕ} {e : E d} (he : ‖e‖ = 1) (c : E d) (s t : ℝ) (w : (ℝ ∙ e)ᗮ) :
    (⟪c + (s • e + (w : E d)) - c, t • e⟫ ≤ ‖t • e‖ ^ 2 / 2) ↔ s * t ≤ t ^ 2 / 2 := by
  rw [add_sub_cancel_left, aux_cm_inner he, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

/-- A point of the line within distance `1` of `c + (s e + w)` forces `|w| ≤ 1`, and more
precisely `(s − t)² + |w|² ≤ 1` for the point `c + t e`. -/
private lemma aux_cm_hull_dist {d : ℕ} {e : E d} (he : ‖e‖ = 1) (c : E d) (s t : ℝ)
    (w : (ℝ ∙ e)ᗮ) (z : E d) (hz : z ∈ closedBall (0 : E d) 1)
    (hx : c + t • e + z = c + (s • e + (w : E d))) : (s - t) ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
  have hz' : z = (s - t) • e + (w : E d) := by
    have : z = c + (s • e + (w : E d)) - (c + t • e) := by rw [← hx]; abel
    rw [this, sub_smul]; abel
  rw [mem_closedBall_zero_iff] at hz
  rw [← aux_cm_norm_sq he, ← hz']
  nlinarith [norm_nonneg z]

/-! ### The two cell types -/

/-- **`lem:collinear`, an inner centre.** Let the centres lie on the line `c + ℝ e` (`|e| = 1`),
let `a` and `b` be the nearest centres below and above `c`, at coordinates
`⟨a − c, e⟩ < 0 < ⟨b − c, e⟩`. Then the Voronoi cell of `c` is the slab
`⟨a − c, e⟩/2 ≤ ⟨x − c, e⟩ ≤ ⟨b − c, e⟩/2`, its cell is a cylinder of that length over the unit
`(d−1)`-ball, `θ = 0`, and `μ = (⟨b − c, e⟩ − ⟨a − c, e⟩)/2 − 2`, which is
`(s_{j+1} − s_{j−1})/2 − 2`. -/
theorem mu_eq_of_collinear_interior {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} {c e a b : E d}
    (he : ‖e‖ = 1) (hc : c ∈ C) (hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e) (ha : a ∈ C)
    (hb : b ∈ C) (hpa : ⟪a - c, e⟫ < 0) (hpb : 0 < ⟪b - c, e⟫)
    (hgap : ∀ x ∈ C, ⟪x - c, e⟫ ≤ ⟪a - c, e⟫ ∨ x = c ∨ ⟪b - c, e⟫ ≤ ⟪x - c, e⟫) :
    mu C c = (⟪b - c, e⟫ - ⟪a - c, e⟫) / 2 - 2 := by
  classical
  set ta := ⟪a - c, e⟫ with hta
  set tb := ⟪b - c, e⟫ with htb
  -- the cell, in the coordinates `x = c + (s e + w)`
  have hcell : ∀ (s : ℝ) (w : (ℝ ∙ e)ᗮ), c + (s • e + (w : E d)) ∈ cellPiece C c ↔
      ‖w‖ ≤ 1 ∧ ta / 2 ≤ s ∧ s ≤ tb / 2 := by
    intro s w
    have hvor : c + (s • e + (w : E d)) ∈ voronoiCell C c ↔ ta / 2 ≤ s ∧ s ≤ tb / 2 := by
      rw [mem_voronoiCell_iff]
      constructor
      · intro h
        have h1 := h a ha
        have h2 := h b hb
        rw [aux_cm_sub hline ha, aux_cm_vor he] at h1
        rw [aux_cm_sub hline hb, aux_cm_vor he] at h2
        constructor <;> nlinarith
      · rintro ⟨h1, h2⟩ y hy
        rw [aux_cm_sub hline hy, aux_cm_vor he]
        rcases hgap y hy with h | rfl | h
        · nlinarith
        · rw [sub_self, inner_zero_left]; nlinarith
        · nlinarith
    rw [cellPiece, mem_inter_iff, hvor]
    constructor
    · rintro ⟨hs, hx⟩
      refine ⟨?_, hs⟩
      obtain ⟨p, hp, z, hz, hpz⟩ := Set.mem_add.1 hx
      obtain ⟨t, -, rfl⟩ := aux_cm_hull_line convex_univ hline (fun _ _ => mem_univ _) hp
      have := aux_cm_hull_dist he c s t w z hz hpz
      nlinarith [norm_nonneg w, sq_nonneg (s - t)]
    · rintro ⟨hw, hs⟩
      refine ⟨hs, Set.mem_add.2 ⟨c + s • e, ?_, (w : E d), mem_closedBall_zero_iff.2 hw,
        by abel⟩⟩
      have hab : 0 < tb - ta := by linarith
      have hθ : (s - ta) / (tb - ta) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith) hab.le
        · rw [div_le_one hab]; linarith
      have hmem := (convex_convexHull ℝ (C : Set (E d))).add_smul_sub_mem
        (subset_convexHull ℝ _ (Finset.mem_coe.2 ha)) (subset_convexHull ℝ _ (Finset.mem_coe.2 hb))
        hθ
      convert hmem using 1
      rw [hline a ha, hline b hb, ← hta, ← htb]
      have : (s - ta) / (tb - ta) * (tb - ta) = s - ta := div_mul_cancel₀ _ hab.ne'
      calc c + s • e = c + (ta + (s - ta) / (tb - ta) * (tb - ta)) • e := by rw [this]; ring_nf
        _ = _ := by module
  -- the volume, by slicing
  have hmeas : MeasurableSet (cellPiece C c) := (isCompact_cellPiece C c).isClosed.measurableSet
  have hvol : volume (cellPiece C c) =
      ENNReal.ofReal ((tb - ta) / 2) * ENNReal.ofReal (kappa (d - 1)) := by
    rw [aux_cm_volume_slice he c hmeas, ← aux_cm_volume_closedBall_orthogonal hd he,
      ← lintegral_indicator_const measurableSet_closedBall]
    refine lintegral_congr fun w => ?_
    by_cases hw : ‖w‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hw)]
      have : {s : ℝ | c + (s • e + (w : E d)) ∈ cellPiece C c} = Icc (ta / 2) (tb / 2) := by
        ext s; rw [mem_ofPred_eq, hcell, mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
      rw [this, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem (fun h => hw (mem_closedBall_zero_iff.1 h))]
      have : {s : ℝ | c + (s • e + (w : E d)) ∈ cellPiece C c} = ∅ := by
        ext s; rw [mem_ofPred_eq, hcell]; exact ⟨fun h => absurd h.1 hw, fun h => h.elim⟩
      rw [this, measure_empty]
  -- `θ = 0`: `−e` and `e` are centre directions
  have hθ : theta C c = 0 := by
    rw [theta_eq_zero_iff_centres hd C hc]
    have hdir : ∀ x ∈ C, x ≠ c → dir c x = (|⟪x - c, e⟫|)⁻¹ • ⟪x - c, e⟫ • e := by
      intro x hx _
      have hs := aux_cm_sub hline hx
      set t := ⟪x - c, e⟫
      rw [dir, hs, norm_smul, he, mul_one, Real.norm_eq_abs]
    have hac : a ≠ c := by
      intro h; rw [hta, h, sub_self, inner_zero_left] at hpa; exact lt_irrefl _ hpa
    have hbc : b ≠ c := by
      intro h; rw [htb, h, sub_self, inner_zero_left] at hpb; exact lt_irrefl _ hpb
    have hda : dir c a = -e := by
      rw [hdir a ha hac, ← hta, abs_of_neg hpa, smul_smul, inv_neg, neg_mul,
        inv_mul_cancel₀ hpa.ne, neg_one_smul]
    have hdb : dir c b = e := by
      rw [hdir b hb hbc, ← htb, abs_of_pos hpb, smul_smul, inv_mul_cancel₀ hpb.ne', one_smul]
    have h1 : -e ∈ (((C.erase c).image (dir c) : Finset (E d)) : Set (E d)) := by
      rw [← hda]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hac, ha⟩))
    have h2 : e ∈ (((C.erase c).image (dir c) : Finset (E d)) : Set (E d)) := by
      rw [← hdb]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hbc, hb⟩))
    have := (convex_convexHull ℝ _) (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert this using 1
    module
  rw [mu, hθ, Measure.real, hvol, ← ENNReal.ofReal_mul (by linarith),
    ENNReal.toReal_ofReal (mul_nonneg (by linarith) (kappa_pos _).le)]
  have hk := (kappa_pos (d - 1)).ne'
  field_simp
  ring

/-- **`lem:collinear`, an end centre.** Let the centres lie on the ray `c + ℝ_{≥0} e`
(`|e| = 1`), and let `b` be the nearest centre to `c`, at coordinate `⟨b − c, e⟩ > 0`. Then the
Voronoi cell of `c` is the half-space `⟨x − c, e⟩ ≤ ⟨b − c, e⟩/2`, its cell is a half-ball
together with a cylinder of length `⟨b − c, e⟩/2`, `θ = ½`, and `μ = ⟨b − c, e⟩/2 − 1`, which is
`s_2/2 − 1`. -/
theorem mu_eq_of_collinear_end {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} {c e b : E d}
    (he : ‖e‖ = 1) (hc : c ∈ C) (hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e) (hb : b ∈ C)
    (hpb : 0 < ⟪b - c, e⟫) (hgap : ∀ x ∈ C, x = c ∨ ⟪b - c, e⟫ ≤ ⟪x - c, e⟫) :
    mu C c = ⟪b - c, e⟫ / 2 - 1 := by
  classical
  set tb := ⟪b - c, e⟫ with htb
  have hpar : ∀ x ∈ C, ⟪x - c, e⟫ ∈ Ici (0 : ℝ) := by
    intro x hx
    rcases hgap x hx with rfl | h
    · rw [sub_self, inner_zero_left]; exact mem_Ici.2 le_rfl
    · exact mem_Ici.2 (hpb.le.trans h)
  -- the cell, in the coordinates `x = c + (s e + w)`
  have hcell : ∀ (s : ℝ) (w : (ℝ ∙ e)ᗮ), c + (s • e + (w : E d)) ∈ cellPiece C c ↔
      ‖w‖ ≤ 1 ∧ -√(1 - ‖w‖ ^ 2) ≤ s ∧ s ≤ tb / 2 := by
    intro s w
    have hvor : c + (s • e + (w : E d)) ∈ voronoiCell C c ↔ s ≤ tb / 2 := by
      rw [mem_voronoiCell_iff]
      constructor
      · intro h
        have h2 := h b hb
        rw [aux_cm_sub hline hb, aux_cm_vor he] at h2
        nlinarith
      · intro h2 y hy
        rw [aux_cm_sub hline hy, aux_cm_vor he]
        rcases hgap y hy with rfl | h
        · rw [sub_self, inner_zero_left]; nlinarith
        · nlinarith
    rw [cellPiece, mem_inter_iff, hvor]
    constructor
    · rintro ⟨hs, hx⟩
      obtain ⟨p, hp, z, hz, hpz⟩ := Set.mem_add.1 hx
      obtain ⟨t, ht, rfl⟩ := aux_cm_hull_line (convex_Ici 0) hline hpar hp
      have hd2 := aux_cm_hull_dist he c s t w z hz hpz
      have hw1 : ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w, sq_nonneg (s - t)]
      refine ⟨hw1, ?_, hs⟩
      have hR := Real.abs_le_sqrt (x := s - t) (y := 1 - ‖w‖ ^ 2) (by linarith)
      rw [abs_le] at hR
      linarith [mem_Ici.1 ht]
    · rintro ⟨hw, hlo, hs⟩
      refine ⟨hs, ?_⟩
      have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      rcases le_or_gt 0 s with hs0 | hs0
      · refine Set.mem_add.2 ⟨c + s • e, ?_, (w : E d), mem_closedBall_zero_iff.2 hw,
          by abel⟩
        have hθ : s / tb ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg hs0 hpb.le
          · rw [div_le_one hpb]; linarith
        have hmem := (convex_convexHull ℝ (C : Set (E d))).add_smul_sub_mem
          (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))
          (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) hθ
        convert hmem using 1
        rw [aux_cm_sub hline hb, ← htb, smul_smul, div_mul_cancel₀ _ hpb.ne']
      · refine Set.mem_add.2 ⟨c, subset_convexHull ℝ _ (Finset.mem_coe.2 hc),
          s • e + (w : E d), ?_, rfl⟩
        rw [mem_closedBall_zero_iff]
        have hn := aux_cm_norm_sq he s w
        have hR := Real.sq_sqrt h1
        have hsq : s ^ 2 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2)]
        nlinarith [norm_nonneg (s • e + (w : E d))]
  -- the volume, by slicing: a cylinder of length `tb/2` plus a half-ball
  have hmeas : MeasurableSet (cellPiece C c) := (isCompact_cellPiece C c).isClosed.measurableSet
  have hvol : volume (cellPiece C c) =
      ENNReal.ofReal (tb / 2) * ENNReal.ofReal (kappa (d - 1)) + ENNReal.ofReal (kappa d / 2) := by
    rw [aux_cm_volume_slice he c hmeas, ← aux_cm_volume_closedBall_orthogonal hd he,
      ← lintegral_indicator_const measurableSet_closedBall, ← aux_cm_half_ball hd he,
      ← lintegral_add_left (measurable_const.indicator measurableSet_closedBall)]
    refine lintegral_congr fun w => ?_
    by_cases hw : ‖w‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hw),
        indicator_of_mem (mem_closedBall_zero_iff.2 hw)]
      have : {s : ℝ | c + (s • e + (w : E d)) ∈ cellPiece C c} =
          Icc (-√(1 - ‖w‖ ^ 2)) (tb / 2) := by
        ext s; rw [mem_ofPred_eq, hcell, mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩
      rw [this, Real.volume_Icc, sub_neg_eq_add,
        ENNReal.ofReal_add (by linarith) (Real.sqrt_nonneg _)]
    · rw [indicator_of_notMem (fun h => hw (mem_closedBall_zero_iff.1 h)),
        indicator_of_notMem (fun h => hw (mem_closedBall_zero_iff.1 h)), add_zero]
      have : {s : ℝ | c + (s • e + (w : E d)) ∈ cellPiece C c} = ∅ := by
        ext s; rw [mem_ofPred_eq, hcell]; exact ⟨fun h => absurd h.1 hw, fun h => h.elim⟩
      rw [this, measure_empty]
  -- `θ = ½`: the normal cone is the half-space `⟨u, e⟩ ≤ 0`
  have hθ : theta C c = 1 / 2 := by
    have hN : normalCone C c = {u | ⟪u, e⟫ ≤ 0} := by
      rw [normalCone_eq_of_generators]
      ext u
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        have := h b hb
        rw [aux_cm_sub hline hb, ← htb, real_inner_smul_right] at this
        nlinarith
      · intro h y hy
        rw [aux_cm_sub hline hy, real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (mem_Ici.1 (hpar y hy)) h
    have h := thetaCode_singleton_eq_half hd he
    unfold thetaCode at h
    simp_rw [alphaE_singleton, ← inner_nonpos_iff_pi_div_two_le_angle] at h
    rw [theta, hN]
    exact h
  have hK : K d * kappa (d - 1) = kappa d := by
    unfold K; field_simp [(kappa_pos (d - 1)).ne']
  rw [mu, hθ, Measure.real, hvol, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg (by linarith) (kappa_pos _).le)
      (div_nonneg (kappa_pos _).le (by norm_num)),
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (by linarith) (kappa_pos _).le)
      (div_nonneg (kappa_pos _).le (by norm_num)))]
  have hk := (kappa_pos (d - 1)).ne'
  field_simp
  rw [← hK]
  ring

/-! ### `lem:collinear` in the paper's indexing, and its closing sentence -/

/-- **`lem:collinear`, the margins.** Centres `c_j = c_1 + s_j e`, `|e| = 1`, with
`0 = s_1 < s_2 < ⋯ < s_n` and `n ≥ 2` (indices shifted to `0, …, n − 1` here): `μ_1 = s_2/2 − 1`,
`μ_n = (s_n − s_{n−1})/2 − 1`, and `μ_j = (s_{j+1} − s_{j−1})/2 − 2` for `1 < j < n`. Only the
order of the `s_j` is used, not the gap condition `s_{j+1} − s_j ≥ 2`. -/
theorem collinear_margins {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : 2 ≤ n) {c₁ e : E d} (he : ‖e‖ = 1)
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs : ∀ j, j + 1 < n → s j < s (j + 1)) {C : Finset (E d)}
    (hCdef : C = (Finset.range n).image fun j => c₁ + s j • e) :
    mu C c₁ = s 1 / 2 - 1 ∧
      mu C (c₁ + s (n - 1) • e) = (s (n - 1) - s (n - 2)) / 2 - 1 ∧
      ∀ j, 0 < j → j + 1 < n → mu C (c₁ + s j • e) = (s (j + 1) - s (j - 1)) / 2 - 2 := by
  classical
  have hle : ∀ i j, i ≤ j → j < n → s i ≤ s j := by
    intro i j hij hjn
    induction j with
    | zero => obtain rfl : i = 0 := by omega
              exact le_rfl
    | succ k ih =>
      rcases Nat.lt_or_ge k i with hki | hik
      · obtain rfl : i = k + 1 := by omega
        exact le_rfl
      · exact (ih hik (by omega)).trans (hs k hjn).le
  have hlt : ∀ i j, i < j → j < n → s i < s j := by
    intro i j hij hjn
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (hle i k (by omega) (by omega)).trans_lt (hs k hjn)
  set p : ℕ → E d := fun j => c₁ + s j • e with hp
  have hmem : ∀ m, m < n → p m ∈ C := fun m hm => by
    rw [hCdef]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hm)
  have hmemC : ∀ x ∈ C, ∃ m, m < n ∧ x = p m := fun x hx => by
    rw [hCdef] at hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨m, Finset.mem_range.1 hm, rfl⟩
  have hsub : ∀ k m, p m - p k = (s m - s k) • e := fun k m => by
    simp only [hp, sub_smul]; abel
  have hpar : ∀ k m, ⟪p m - p k, e⟫ = s m - s k := fun k m => by
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hparn : ∀ k m, ⟪p m - p k, -e⟫ = s k - s m := fun k m => by
    rw [inner_neg_right, hpar]; ring
  have hline : ∀ k, ∀ x ∈ C, x = p k + ⟪x - p k, e⟫ • e := fun k x hx => by
    obtain ⟨m, -, rfl⟩ := hmemC x hx
    rw [hpar, ← hsub]; abel
  have hlinen : ∀ k, ∀ x ∈ C, x = p k + ⟪x - p k, -e⟫ • -e := fun k x hx => by
    rw [inner_neg_right, neg_smul_neg]; exact hline k x hx
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  refine ⟨?_, ?_, ?_⟩
  · -- the first centre
    have hp0 : p 0 = c₁ := by simp [hp, hs0]
    have h := mu_eq_of_collinear_end hd he (hmem 0 (by omega)) (hline 0) (hmem 1 (by omega))
      (by rw [hpar]; linarith [hs 0 (by omega)]) (fun x hx => by
        obtain ⟨m, hm, rfl⟩ := hmemC x hx
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact Or.inl rfl
        · right; rw [hpar, hpar]; linarith [hle 1 m hm0 hm])
    rw [hpar, hp0, hs0] at h
    rw [h]; ring
  · -- the last centre, seen from the other end
    have h := mu_eq_of_collinear_end hd hne (hmem (n - 1) (by omega)) (hlinen (n - 1))
      (hmem (n - 2) (by omega))
      (by rw [hparn]; linarith [hlt (n - 2) (n - 1) (by omega) (by omega)]) (fun x hx => by
        obtain ⟨m, hm, rfl⟩ := hmemC x hx
        rcases Nat.lt_or_ge m (n - 1) with hm1 | hm1
        · right; rw [hparn, hparn]; linarith [hle m (n - 2) (by omega) (by omega)]
        · obtain rfl : m = n - 1 := by omega
          exact Or.inl rfl)
    rw [hparn] at h
    exact h
  · -- an inner centre
    intro j hj0 hjn
    have h := mu_eq_of_collinear_interior hd he (hmem j (by omega)) (hline j)
      (hmem (j - 1) (by omega)) (hmem (j + 1) hjn)
      (by rw [hpar]; linarith [hlt (j - 1) j (by omega) (by omega)])
      (by rw [hpar]; linarith [hs j hjn]) (fun x hx => by
        obtain ⟨m, hm, rfl⟩ := hmemC x hx
        rcases lt_trichotomy m j with hmj | rfl | hmj
        · left; rw [hpar, hpar]; linarith [hle m (j - 1) (by omega) (by omega)]
        · exact Or.inr (Or.inl rfl)
        · right; right; rw [hpar, hpar]; linarith [hle (j + 1) m (by omega) hm])
    rw [hpar, hpar] at h
    rw [h]; ring

/-- On the line `c + ℝ e`, `dist x c = |⟨x − c, e⟩|`. -/
private lemma aux_cm_dist {d : ℕ} {C : Finset (E d)} {c e : E d} (he : ‖e‖ = 1)
    (hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e) {x : E d} (hx : x ∈ C) :
    dist x c = |⟪x - c, e⟫| := by
  have hs := aux_cm_sub hline hx
  set t := ⟪x - c, e⟫
  rw [dist_eq_norm, hs, norm_smul, he, mul_one, Real.norm_eq_abs]

/-- On the line `c + ℝ e`, the only centre at coordinate `0` is `c`. -/
private lemma aux_cm_eq_of_par {d : ℕ} {C : Finset (E d)} {c e : E d}
    (hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e) {x : E d} (hx : x ∈ C) (h0 : ⟪x - c, e⟫ = 0) :
    x = c := by
  rw [hline x hx, h0, zero_smul, add_zero]

/-- An end centre of a collinear packing has `μ ≥ 0`: the nearest centre is at distance `≥ 2`. -/
private lemma aux_cm_end_nonneg {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c e : E d} (he : ‖e‖ = 1) (hc : c ∈ C) (hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e)
    (hpos : ∃ x ∈ C, 0 < ⟪x - c, e⟫) (hray : ∀ x ∈ C, 0 ≤ ⟪x - c, e⟫) : 0 ≤ mu C c := by
  classical
  have hP : (C.filter fun x => 0 < ⟪x - c, e⟫).Nonempty := by
    obtain ⟨x, hx, h⟩ := hpos
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
  obtain ⟨b, hbP, hbmin⟩ := (C.filter fun x => 0 < ⟪x - c, e⟫).exists_min_image
    (fun x => ⟪x - c, e⟫) hP
  obtain ⟨hb, hpb⟩ := Finset.mem_filter.1 hbP
  have hgap : ∀ x ∈ C, x = c ∨ ⟪b - c, e⟫ ≤ ⟪x - c, e⟫ := by
    intro x hx
    rcases (hray x hx).eq_or_lt with h | h
    · exact Or.inl (aux_cm_eq_of_par hline hx h.symm)
    · exact Or.inr (hbmin x (Finset.mem_filter.2 ⟨hx, h⟩))
  have hbc : b ≠ c := fun h => by rw [h, sub_self, inner_zero_left] at hpb; exact lt_irrefl _ hpb
  have h2 : 2 ≤ ⟪b - c, e⟫ := by
    have := hC b hb c hc hbc
    rwa [aux_cm_dist he hline hb, abs_of_pos hpb] at this
  rw [mu_eq_of_collinear_end hd he hc hline hb hpb hgap]
  linarith

/-- **`lem:collinear`, closing sentence, the inequality**: every cell of a collinear packing has
`μ ≥ 0` (every `d ≥ 1`). This is `thm:local` (a) for collinear packings, by the margins of
`lem:collinear` rather than by `cor:far` and `lem:k01`. -/
theorem mu_nonneg_of_collinear {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    (hcol : Collinear ℝ (C : Set (E d))) {c : E d} (hc : c ∈ C) : 0 ≤ mu C c := by
  classical
  by_cases hs : ∃ q ∈ C, q ≠ c
  swap
  · -- `n = 1`: the cell identity gives `μ = 0`
    push Not at hs
    obtain rfl : C = {c} := Finset.eq_singleton_iff_unique_mem.2 ⟨hc, hs⟩
    have h := cell_identity hd {c} (Finset.singleton_nonempty c)
    rw [volume_hullBody_singleton hd, Finset.card_singleton, sub_self,
      Finset.sum_singleton] at h
    rcases mul_eq_zero.1 h.symm with h0 | h0
    · exact absurd h0 (kappa_pos _).ne'
    · exact h0.ge
  obtain ⟨q, hq, hqc⟩ := hs
  -- a unit direction of the line through `c`
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.2 hc)).1 hcol
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hv q (Finset.mem_coe.2 hq)
    exact hqc (by simpa using hr)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set e := ‖v‖⁻¹ • v with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hline : ∀ x ∈ C, x = c + ⟪x - c, e⟫ • e := by
    intro x hx
    obtain ⟨r, hr⟩ := hv x (Finset.mem_coe.2 hx)
    rw [vadd_eq_add] at hr
    have hsub : x - c = (r * ‖v‖) • e := by
      rw [hr, he_def, smul_smul, mul_assoc, mul_inv_cancel₀ hnv.ne', mul_one]; abel
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one, ← hsub]
    abel
  have hlinen : ∀ x ∈ C, x = c + ⟪x - c, -e⟫ • -e := fun x hx => by
    rw [inner_neg_right, neg_smul_neg]; exact hline x hx
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  by_cases hP : ∃ x ∈ C, 0 < ⟪x - c, e⟫
  · by_cases hN : ∃ x ∈ C, ⟪x - c, e⟫ < 0
    · -- an inner centre
      have hPn : (C.filter fun x => 0 < ⟪x - c, e⟫).Nonempty := by
        obtain ⟨x, hx, h⟩ := hP
        exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
      have hNn : (C.filter fun x => ⟪x - c, e⟫ < 0).Nonempty := by
        obtain ⟨x, hx, h⟩ := hN
        exact ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩
      obtain ⟨b, hbP, hbmin⟩ := (C.filter fun x => 0 < ⟪x - c, e⟫).exists_min_image
        (fun x => ⟪x - c, e⟫) hPn
      obtain ⟨a, haN, hamax⟩ := (C.filter fun x => ⟪x - c, e⟫ < 0).exists_max_image
        (fun x => ⟪x - c, e⟫) hNn
      obtain ⟨hb, hpb⟩ := Finset.mem_filter.1 hbP
      obtain ⟨ha, hpa⟩ := Finset.mem_filter.1 haN
      have hgap : ∀ x ∈ C, ⟪x - c, e⟫ ≤ ⟪a - c, e⟫ ∨ x = c ∨ ⟪b - c, e⟫ ≤ ⟪x - c, e⟫ := by
        intro x hx
        rcases lt_trichotomy ⟪x - c, e⟫ 0 with h | h | h
        · exact Or.inl (hamax x (Finset.mem_filter.2 ⟨hx, h⟩))
        · exact Or.inr (Or.inl (aux_cm_eq_of_par hline hx h))
        · exact Or.inr (Or.inr (hbmin x (Finset.mem_filter.2 ⟨hx, h⟩)))
      have hbc : b ≠ c := fun h => by
        rw [h, sub_self, inner_zero_left] at hpb; exact lt_irrefl _ hpb
      have hac : a ≠ c := fun h => by
        rw [h, sub_self, inner_zero_left] at hpa; exact lt_irrefl _ hpa
      have hb2 : 2 ≤ ⟪b - c, e⟫ := by
        have := hC b hb c hc hbc
        rwa [aux_cm_dist he hline hb, abs_of_pos hpb] at this
      have ha2 : 2 ≤ -⟪a - c, e⟫ := by
        have := hC a ha c hc hac
        rwa [aux_cm_dist he hline ha, abs_of_neg hpa] at this
      rw [mu_eq_of_collinear_interior hd he hc hline ha hb hpa hpb hgap]
      linarith
    · -- an end centre, the line going up
      push Not at hN
      exact aux_cm_end_nonneg hd hC he hc hline hP hN
  · -- an end centre, the line going down
    push Not at hP
    refine aux_cm_end_nonneg hd hC hne hc hlinen ?_ (fun x hx => ?_)
    · refine ⟨q, hq, ?_⟩
      rw [inner_neg_right, neg_pos]
      refine (hP q hq).lt_of_ne fun h => hqc (aux_cm_eq_of_par hline hq h)
    · rw [inner_neg_right, neg_nonneg]; exact hP x hx

/-- **`lem:collinear`, closing sentence, the equality**: for a collinear packing, every `μ_j = 0`
iff the centres form a sausage (every `d ≥ 1`). -/
theorem forall_mu_eq_zero_iff_isSausage_of_collinear {d : ℕ} (hd : 1 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) (hn : C.Nonempty) (hcol : Collinear ℝ (C : Set (E d))) :
    (∀ c ∈ C, mu C c = 0) ↔ IsSausage C := by
  rw [← equality_iff_mu_eq_zero hd C hn fun c hc => mu_nonneg_of_collinear hd hC hcol hc]
  exact (sausage_of_collinear hd hC hn hcol).2

end Sausage
