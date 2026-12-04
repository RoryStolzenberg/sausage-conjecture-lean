import SausageLean.Csikos.Walls
import SausageLean.Small.P55Defs
import SausageLean.Small.P55Rate4Parts

/-!
# The wall integrals of the cell `(5,5)` as flat parts: `lem:wall-parts` at `d = 5`

On the equal-radius wall of a pair `a, b` of unit vectors of `ℝ⁵`, the plane
`o + {a, b}^⊥` with `o` the wall centre for the cosines `(cos x, cos x)`, a function of the
membership of `u` in the caps `cap(y, x)`, `cap(y', x)` integrates over the open unit ball to a
linear form in the flat parts of the ball `B_ρ` of `ℝ³` (`lem:wall-parts`):

* `wall_integral_one`: one cut, `F(false)(vol − cap) + F(true) cap`;
* `wall_integral_two`: two cuts, the four parts `V⁰ = vol − cap − cap′ + V²`, `cap − V²`,
  `cap′ − V²`, `V²`, and for a function of the count of caps (`wall_integral_two_count`);

with `ρ = wallRho ⟪a, b⟫ x`, cuts `t = wallTau a b y · cos x`, `t′ = wallTau a b y′ · cos x`, and
angle `θ = arccos (wallCos a b y y′)` between the cuts' normals.

The proof:
* the plane measure is Lebesgue measure on `K = {a, b}^⊥` (dimension `3`) translated by `o`;
* on it `‖o + k‖² = ‖o‖² + ‖k‖²` with `‖o‖² = 2cos²x/(1 + g)`, so the ball becomes `‖k‖ < ρ`;
* `⟪o + k, y⟫ = ⟪o, y⟫ + ‖P y‖ ⟪k, n⟫` with `n = P y/‖P y‖`, `P` the projection onto `K`, so the
  cap becomes `t ≤ ⟪k, n⟫`;
* an orthonormal basis of `K` starting with `n` and the unit vector `m ⊥ n` in the plane of the
  two normals carries `K` isometrically onto `ℝ³` (`wall_frame`), where the cuts are
  `t ≤ w₀` and `t′ ≤ cos θ w₀ + sin θ w₁` (`integral_ball_two`).
The open ball and the closed ball of `vol3`, `cap3`, `v2part` differ by a null sphere. The one-cut
form is the two-cut form at `y′ = y` (`θ = 0`).
-/

open MeasureTheory Metric Set Module
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Csikos

/-! ### Integrals over a ball of `ℝ³` cut by two half-spaces -/

private lemma aux_lvw_ball_closed (ρ : ℝ) (S : Set (E 3)) :
    volume.real (ball (0 : E 3) ρ ∩ S) = volume.real (closedBall (0 : E 3) ρ ∩ S) := by
  simp only [measureReal_def]
  congr 1
  refine le_antisymm (measure_mono (inter_subset_inter_left _ ball_subset_closedBall)) ?_
  calc volume (closedBall (0 : E 3) ρ ∩ S)
      ≤ volume ((ball (0 : E 3) ρ ∩ S) ∪ sphere (0 : E 3) ρ) := by
        refine measure_mono fun w ⟨h1, h2⟩ => ?_
        rw [← ball_union_sphere] at h1
        rcases h1 with h1 | h1
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
    _ ≤ volume (ball (0 : E 3) ρ ∩ S) + volume (sphere (0 : E 3) ρ) := measure_union_le _ _
    _ = volume (ball (0 : E 3) ρ ∩ S) := by rw [Measure.addHaar_sphere, add_zero]

private lemma aux_lvw_int_ind (ρ : ℝ) {S : Set (E 3)} (hS : MeasurableSet S) :
    Integrable ((ball (0 : E 3) ρ ∩ S).indicator (1 : E 3 → ℝ)) :=
  (integrableOn_const (measure_ne_top_of_subset inter_subset_left
    measure_ball_lt_top.ne)).integrable_indicator (measurableSet_ball.inter hS)

private lemma aux_lvw_integral_ind (ρ : ℝ) {S : Set (E 3)} (hS : MeasurableSet S) :
    ∫ w, (ball (0 : E 3) ρ ∩ S).indicator (1 : E 3 → ℝ) w =
      volume.real (closedBall (0 : E 3) ρ ∩ S) := by
  rw [integral_indicator_one (measurableSet_ball.inter hS), aux_lvw_ball_closed]

/-- **Two cuts of a ball of `ℝ³`**: a function `F` of the memberships in `{t ≤ w₀}` and
`{t′ ≤ cos θ w₀ + sin θ w₁}`, integrated over the open ball `B_ρ`, is the linear form in the four
flat parts. -/
theorem integral_ball_two {ρ : ℝ} (hρ : 0 ≤ ρ) (t t' θ : ℝ) (F : Bool → Bool → ℝ) :
    ∫ w : E 3, (ball (0 : E 3) ρ).indicator (fun w => F (decide (t ≤ w 0))
        (decide (t' ≤ Real.cos θ * w 0 + Real.sin θ * w 1))) w =
      F false false * (vol3 ρ - cap3 ρ t - cap3 ρ t' + v2part ρ t t' θ) +
        F true false * (cap3 ρ t - v2part ρ t t' θ) +
        F false true * (cap3 ρ t' - v2part ρ t t' θ) +
        F true true * v2part ρ t t' θ := by
  set A : Set (E 3) := {w | t ≤ w 0} with hA
  set C : Set (E 3) := {w | t' ≤ Real.cos θ * w 0 + Real.sin θ * w 1} with hC
  have hAm : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hCm : MeasurableSet C := measurableSet_le measurable_const (by fun_prop)
  have hpt : ∀ w, (ball (0 : E 3) ρ).indicator (fun w => F (decide (t ≤ w 0))
      (decide (t' ≤ Real.cos θ * w 0 + Real.sin θ * w 1))) w =
      F false false * (ball (0 : E 3) ρ ∩ univ).indicator 1 w +
        (F true false - F false false) * (ball (0 : E 3) ρ ∩ A).indicator 1 w +
        (F false true - F false false) * (ball (0 : E 3) ρ ∩ C).indicator 1 w +
        (F true true - F true false - F false true + F false false) *
          (ball (0 : E 3) ρ ∩ (A ∩ C)).indicator 1 w := by
    intro w
    simp only [hA, hC]
    by_cases hb : w ∈ ball (0 : E 3) ρ <;> by_cases h1 : t ≤ w 0 <;>
      by_cases h2 : t' ≤ Real.cos θ * w 0 + Real.sin θ * w 1 <;> (simp [hb, h1, h2]; try ring)
  have i0 := aux_lvw_int_ind ρ MeasurableSet.univ
  have iA := aux_lvw_int_ind ρ hAm
  have iC := aux_lvw_int_ind ρ hCm
  have iAC := aux_lvw_int_ind ρ (hAm.inter hCm)
  set B := ball (0 : E 3) ρ with hB
  have g0 : Integrable (fun w => F false false * (B ∩ univ).indicator 1 w) := i0.const_mul _
  have gA : Integrable (fun w => (F true false - F false false) * (B ∩ A).indicator 1 w) :=
    iA.const_mul _
  have gC : Integrable (fun w => (F false true - F false false) * (B ∩ C).indicator 1 w) :=
    iC.const_mul _
  have gAC : Integrable (fun w => (F true true - F true false - F false true + F false false) *
      (B ∩ (A ∩ C)).indicator 1 w) := iAC.const_mul _
  have g01 : Integrable (fun w => F false false * (B ∩ univ).indicator 1 w +
      (F true false - F false false) * (B ∩ A).indicator 1 w) := g0.add gA
  have g012 : Integrable (fun w => F false false * (B ∩ univ).indicator 1 w +
      (F true false - F false false) * (B ∩ A).indicator 1 w +
      (F false true - F false false) * (B ∩ C).indicator 1 w) := g01.add gC
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add g012 gAC,
    integral_add g01 gC, integral_add g0 gA, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, aux_lvw_integral_ind ρ MeasurableSet.univ,
    aux_lvw_integral_ind ρ hAm, aux_lvw_integral_ind ρ hCm,
    aux_lvw_integral_ind ρ (hAm.inter hCm)]
  have e0 : volume.real (closedBall (0 : E 3) ρ ∩ univ) = vol3 ρ := by
    rw [inter_univ]; rfl
  have eA : volume.real (closedBall (0 : E 3) ρ ∩ A) = cap3 ρ t := rfl
  have eC : volume.real (closedBall (0 : E 3) ρ ∩ C) = cap3 ρ t' := by
    rw [cap3_eq hρ, ← cap_theta_eq hρ t' θ]
    rfl
  have eAC : volume.real (closedBall (0 : E 3) ρ ∩ (A ∩ C)) = v2part ρ t t' θ := by
    rw [← inter_assoc]; rfl
  rw [e0, eA, eC, eAC]
  ring

/-! ### The wall parameters as projections (`lem:wall-parts`) -/

section Frame

variable {a b y y' : E 5}

/-- Independence of `a, b, y` keeps `a, b` off each other's antipodes: `|⟪a, b⟫| < 1`. -/
private lemma aux_lvw_abs_inner_lt_one (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : LinearIndependent ℝ ![a, b, y]) : |⟪a, b⟫| < 1 := by
  have hz := Fintype.linearIndependent_iff.1 h
  refine abs_inner_lt_one_of_ne ha hb (fun hs => ?_) (fun hs => ?_)
  · have := hz ![1, -1, 0] (by simp [Fin.sum_univ_three, hs]) 0
    simp at this
  · have := hz ![1, 1, 0] (by simp [Fin.sum_univ_three, hs]) 0
    simp at this

/-- Independence of `a, b, y` keeps `y` off `span{a, b}`: its projection onto the wall's
direction is non-zero. -/
theorem starProjection_ne_zero_of_li (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : LinearIndependent ℝ ![a, b, y]) : (wallDir a b).starProjection y ≠ 0 := by
  have hg := aux_lvw_abs_inner_lt_one ha hb h
  intro h0
  rw [starProjection_wallDir ha hb hg, sub_eq_zero] at h0
  have hz := Fintype.linearIndependent_iff.1 h
  have := hz ![(⟪y, a⟫ - ⟪a, b⟫ * ⟪y, b⟫) / (1 - ⟪a, b⟫ ^ 2),
    (⟪y, b⟫ - ⟪a, b⟫ * ⟪y, a⟫) / (1 - ⟪a, b⟫ ^ 2), -1] (by
      rw [Fin.sum_univ_three]
      calc _ = wallCentre a b ⟪y, a⟫ ⟪y, b⟫ - y := by
            simp only [wallCentre, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_smul, one_smul]
            abel
        _ = 0 := sub_eq_zero.2 h0.symm) 2
  simp at this

/-- `‖P m‖² = wallC2 a b m` for a unit `m` (`c_m²` of `lem:wall-parts`). -/
theorem norm_sq_starProjection_eq_wallC2 {m : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hm : ‖m‖ = 1) (hg : |⟪a, b⟫| < 1) :
    ‖(wallDir a b).starProjection m‖ ^ 2 = wallC2 a b m := by
  have h1 := (one_sub_inner_sq_pos hg).ne'
  rw [norm_sq_starProjection_wallDir ha hb hg, hm, wallC2]
  field_simp
  ring

/-- `wallTau · cos x` is the cut of `cap(m, x)` on the equal-radius wall, in the unit normal
`P m/‖P m‖`. -/
theorem wallTau_mul_cos_eq {m : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hm : ‖m‖ = 1)
    (hg : |⟪a, b⟫| < 1) (x : ℝ) :
    (Real.cos x - ⟪wallCentre a b (Real.cos x) (Real.cos x), m⟫) /
        ‖(wallDir a b).starProjection m‖ = wallTau a b m * Real.cos x := by
  have h1 : 1 + ⟪a, b⟫ ≠ 0 := by linarith [(abs_lt.1 hg).1]
  rw [inner_wallCentre_same hg, wallTau, ← norm_sq_starProjection_eq_wallC2 ha hb hm hg,
    Real.sqrt_sq (norm_nonneg _)]
  field_simp

/-- `wallCos` is the cosine between the two projected normals. -/
theorem wallCos_eq_inner {m m' : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hm : ‖m‖ = 1)
    (hm' : ‖m'‖ = 1) (hg : |⟪a, b⟫| < 1) :
    ⟪(wallDir a b).starProjection m, (wallDir a b).starProjection m'⟫ /
        (‖(wallDir a b).starProjection m‖ * ‖(wallDir a b).starProjection m'‖) =
      wallCos a b m m' := by
  rw [inner_starProjection_wallDir ha hb hg, wallCos,
    ← norm_sq_starProjection_eq_wallC2 ha hb hm hg,
    ← norm_sq_starProjection_eq_wallC2 ha hb hm' hg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

private lemma aux_lvw_perp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] (hK : finrank ℝ K = 3) {n : K} (hn : ‖n‖ = 1) :
    ∃ m : K, ‖m‖ = 1 ∧ ⟪n, m⟫ = 0 := by
  obtain ⟨β, hβ⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin 3) (by rw [hK, Fintype.card_fin]) (v := fun _ => n) (s := {0}) (by
      refine ⟨fun _ => hn, fun i j hij => ?_⟩
      exact absurd (Subtype.ext (i.2.trans j.2.symm)) hij)
  refine ⟨β 1, β.orthonormal.1 1, ?_⟩
  rw [← hβ 0 rfl]
  exact β.orthonormal.2 (by decide)

private lemma aux_lvw_basis {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K] (hK : finrank ℝ K = 3) {n m : K} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hnm : ⟪n, m⟫ = 0) : ∃ β : OrthonormalBasis (Fin 3) ℝ K, β 0 = n ∧ β 1 = m := by
  obtain ⟨β, hβ⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin 3) (by rw [hK, Fintype.card_fin]) (v := ![n, m, n]) (s := {0, 1}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [hnm, real_inner_comm n m, hn, hm])
  exact ⟨β, hβ 0 (by simp), hβ 1 (by simp)⟩

/-- **The wall frame**: an orthonormal basis `β` of the wall's direction `K = {a, b}^⊥` in whose
coordinates `w = β.repr k` the two cuts read `⟪k, P y⟫ = ‖P y‖ w₀` and
`⟪k, P y′⟫ = ‖P y′‖ (cos θ w₀ + sin θ w₁)`, `θ = arccos (wallCos a b y y′)`. -/
theorem wall_frame (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1)
    (h : LinearIndependent ℝ ![a, b, y]) (h' : LinearIndependent ℝ ![a, b, y']) :
    ∃ β : OrthonormalBasis (Fin 3) ℝ (wallDir a b), ∀ k : wallDir a b,
      ⟪(k : E 5), (wallDir a b).starProjection y⟫ =
          ‖(wallDir a b).starProjection y‖ * β.repr k 0 ∧
        ⟪(k : E 5), (wallDir a b).starProjection y'⟫ =
          ‖(wallDir a b).starProjection y'‖ *
            (Real.cos (Real.arccos (wallCos a b y y')) * β.repr k 0 +
              Real.sin (Real.arccos (wallCos a b y y')) * β.repr k 1) := by
  have hg := aux_lvw_abs_inner_lt_one ha hb h
  have hW := wallCos_eq_inner ha hb hy hy' hg
  set K := wallDir a b with hKdef
  set P := K.starProjection with hPdef
  have hK : finrank ℝ K = 3 := by
    rw [hKdef, finrank_wallDir ha hb hg, finrank_euclideanSpace_fin]
  have hc : 0 < ‖P y‖ := norm_pos_iff.2 (starProjection_ne_zero_of_li ha hb h)
  have hc' : 0 < ‖P y'‖ := norm_pos_iff.2 (starProjection_ne_zero_of_li ha hb h')
  set n : K := ⟨‖P y‖⁻¹ • P y, K.smul_mem _ (starProjection_wallDir_mem ha hb hg y)⟩ with hndef
  set n' : K := ⟨‖P y'‖⁻¹ • P y', K.smul_mem _ (starProjection_wallDir_mem ha hb hg y')⟩
    with hn'def
  have hnv : (n : E 5) = ‖P y‖⁻¹ • P y := rfl
  have hn'v : (n' : E 5) = ‖P y'‖⁻¹ • P y' := rfl
  have hn : ‖n‖ = 1 := by
    rw [← Submodule.norm_coe, hnv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hn' : ‖n'‖ = 1 := by
    rw [← Submodule.norm_coe, hn'v, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc'.ne']
  set c := wallCos a b y y' with hcdef
  have hnn' : ⟪n, n'⟫ = c := by
    rw [Submodule.coe_inner, hnv, hn'v, real_inner_smul_left, real_inner_smul_right, ← hW]
    field_simp
  have hc1 : |c| ≤ 1 := by
    have := abs_real_inner_le_norm n n'
    rwa [hnn', hn, hn', one_mul] at this
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos (abs_le.1 hc1).1 (abs_le.1 hc1).2
  set s := Real.sin (Real.arccos c) with hsdef
  have hs0 : 0 ≤ s := by
    rw [hsdef, Real.sin_arccos]
    exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - c ^ 2 := by
    rw [hsdef, Real.sin_arccos, Real.sq_sqrt]
    nlinarith [abs_le.1 hc1]
  have hm : ∃ m : K, ‖m‖ = 1 ∧ ⟪n, m⟫ = 0 ∧ n' = c • n + s • m := by
    set r : K := n' - c • n with hr
    have hnr : ⟪n, r⟫ = 0 := by
      rw [hr, inner_sub_right, real_inner_smul_right, hnn', real_inner_self_eq_norm_sq, hn]
      ring
    have hr2 : ‖r‖ ^ 2 = s ^ 2 := by
      rw [hs2, ← real_inner_self_eq_norm_sq, hr, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm n n', hnn', real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hn, hn']
      ring
    have hrs : ‖r‖ = s := by
      rw [← Real.sqrt_sq (norm_nonneg r), hr2, Real.sqrt_sq hs0]
    by_cases hs : s = 0
    · obtain ⟨m, hm1, hm2⟩ := aux_lvw_perp hK hn
      refine ⟨m, hm1, hm2, ?_⟩
      have : r = 0 := norm_eq_zero.1 (hrs.trans hs)
      rw [hs, zero_smul, add_zero, ← sub_eq_zero]
      exact this
    · refine ⟨s⁻¹ • r, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg hs0, hrs, inv_mul_cancel₀ hs]
      · rw [real_inner_smul_right, hnr, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hs, one_smul, hr]
        abel
  obtain ⟨m, hm1, hm2, hm3⟩ := hm
  obtain ⟨β, hβ0, hβ1⟩ := aux_lvw_basis hK hn hm1 hm2
  refine ⟨β, fun k => ⟨?_, ?_⟩⟩
  · rw [OrthonormalBasis.repr_apply_apply, hβ0, Submodule.coe_inner, hnv, real_inner_smul_left,
      real_inner_comm]
    field_simp
  · rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, hβ0, hβ1, hcos]
    have e : ⟪n', k⟫ = c * ⟪n, k⟫ + s * ⟪m, k⟫ := by
      rw [hm3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [← e, Submodule.coe_inner, hn'v, real_inner_smul_left, real_inner_comm]
    field_simp

end Frame

/-! ### The wall integrals (`lem:wall-parts`) -/

/-- **`lem:wall-parts` at `d = 5`, two cuts.** On the equal-radius wall of the unit pair `a, b`
(the plane measure on `o + {a, b}^⊥`, `o` the wall centre for `(cos x, cos x)`), a function `F` of
the memberships of `u` in `cap(y, x)` and `cap(y′, x)`, integrated over the open unit ball, is the
linear form in the four flat parts of `B_ρ ⊂ ℝ³`: `ρ = wallRho ⟪a, b⟫ x`,
`t = wallTau a b y · cos x`, `t′ = wallTau a b y′ · cos x`, `θ = arccos (wallCos a b y y′)`. -/
theorem wall_integral_two {a b y y' : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hy : ‖y‖ = 1)
    (hy' : ‖y'‖ = 1) (h : LinearIndependent ℝ ![a, b, y])
    (h' : LinearIndependent ℝ ![a, b, y']) (x : ℝ) (F : Bool → Bool → ℝ) :
    ∫ u, (Metric.ball (0 : E 5) 1).indicator
        (fun u => F (decide (Real.cos x ≤ ⟪u, y⟫)) (decide (Real.cos x ≤ ⟪u, y'⟫))) u
        ∂(planeMeasure (wallDir a b) (wallCentre a b (Real.cos x) (Real.cos x))) =
      F false false * (vol3 (wallRho ⟪a, b⟫ x) -
          cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) -
          cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y' * Real.cos x) +
          v2part (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) (wallTau a b y' * Real.cos x)
            (Real.arccos (wallCos a b y y'))) +
        F true false * (cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) -
          v2part (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) (wallTau a b y' * Real.cos x)
            (Real.arccos (wallCos a b y y'))) +
        F false true * (cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y' * Real.cos x) -
          v2part (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) (wallTau a b y' * Real.cos x)
            (Real.arccos (wallCos a b y y'))) +
        F true true * v2part (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x)
          (wallTau a b y' * Real.cos x) (Real.arccos (wallCos a b y y')) := by
  obtain ⟨β, hβ⟩ := wall_frame ha hb hy hy' h h'
  have hg := aux_lvw_abs_inner_lt_one ha hb h
  have hc := norm_pos_iff.2 (starProjection_ne_zero_of_li ha hb h)
  have hc' := norm_pos_iff.2 (starProjection_ne_zero_of_li ha hb h')
  have hτ := wallTau_mul_cos_eq ha hb hy hg x
  have hτ' := wallTau_mul_cos_eq ha hb hy' hg x
  have ho2 := norm_sq_wallCentre_same ha hb hg (Real.cos x)
  have hρ0 : 0 ≤ wallRho ⟪a, b⟫ x := Real.sqrt_nonneg _
  set o := wallCentre a b (Real.cos x) (Real.cos x) with ho
  rw [integral_planeMeasure, ← (β.repr.symm.measurePreserving).integral_comp
    β.repr.symm.toHomeomorph.measurableEmbedding, ← integral_ball_two hρ0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have hkw : β.repr (β.repr.symm w) = w := LinearIsometryEquiv.apply_symm_apply _ _
  set k := β.repr.symm w with hk
  obtain ⟨e1, e2⟩ := hβ k
  rw [hkw] at e1 e2
  have hnk : ‖(k : E 5)‖ = ‖w‖ := by
    rw [Submodule.norm_coe, hk, LinearIsometryEquiv.norm_map]
  have hball : o + (k : E 5) ∈ ball (0 : E 5) 1 ↔ w ∈ ball (0 : E 3) (wallRho ⟪a, b⟫ x) := by
    have hok : ⟪o, (k : E 5)⟫ = 0 := inner_wallCentre_of_mem_wallDir k.2 _ _
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real hok
    rw [hnk] at hsq
    rw [mem_ball_zero_iff, mem_ball_zero_iff, wallRho, Real.lt_sqrt (norm_nonneg _), ← ho2]
    have h0 := norm_nonneg (o + (k : E 5))
    constructor
    · intro hl
      nlinarith
    · intro hl
      by_contra hn
      nlinarith
  have hd1 : (Real.cos x ≤ ⟪o + (k : E 5), y⟫) ↔ (wallTau a b y * Real.cos x ≤ w 0) := by
    rw [inner_add_of_mem_wallDir o y k.2, e1, ← hτ, div_le_iff₀ hc]
    constructor <;> intro hh <;> linarith
  have hd2 : (Real.cos x ≤ ⟪o + (k : E 5), y'⟫) ↔ (wallTau a b y' * Real.cos x ≤
      Real.cos (Real.arccos (wallCos a b y y')) * w 0 +
        Real.sin (Real.arccos (wallCos a b y y')) * w 1) := by
    rw [inner_add_of_mem_wallDir o y' k.2, e2, ← hτ', div_le_iff₀ hc']
    constructor <;> intro hh <;> linarith
  by_cases hw : w ∈ ball (0 : E 3) (wallRho ⟪a, b⟫ x)
  · rw [Set.indicator_of_mem (hball.2 hw), Set.indicator_of_mem hw]
    rw [decide_eq_decide.2 hd1, decide_eq_decide.2 hd2]
  · rw [Set.indicator_of_notMem (fun h => hw (hball.1 h)), Set.indicator_of_notMem hw]

/-- **`lem:wall-parts` at `d = 5`, one cut**: `F(false)(vol − cap) + F(true) cap`. It is the
two-cut form at `y′ = y`, where `θ = 0` and `V² = cap`. -/
theorem wall_integral_one {a b y : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hy : ‖y‖ = 1)
    (h : LinearIndependent ℝ ![a, b, y]) (x : ℝ) (F : Bool → ℝ) :
    ∫ u, (Metric.ball (0 : E 5) 1).indicator
        (fun u => F (decide (Real.cos x ≤ ⟪u, y⟫))) u
        ∂(planeMeasure (wallDir a b) (wallCentre a b (Real.cos x) (Real.cos x))) =
      F false * (vol3 (wallRho ⟪a, b⟫ x) -
          cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x)) +
        F true * cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) := by
  have hg := aux_lvw_abs_inner_lt_one ha hb h
  have H := wall_integral_two ha hb hy hy h h x (fun p _ => F p)
  have hcos1 : wallCos a b y y = 1 := by
    have hc := norm_pos_iff.2 (starProjection_ne_zero_of_li ha hb h)
    rw [← wallCos_eq_inner ha hb hy hy hg, real_inner_self_eq_norm_sq]
    field_simp
  have hv : ∀ ρ t, v2part ρ t t (Real.arccos (wallCos a b y y)) = cap3 ρ t := by
    intro ρ t
    rw [hcos1, Real.arccos_one, v2part, cap3]
    congr 2
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, Real.cos_zero, Real.sin_zero, one_mul, zero_mul,
      add_zero]
    tauto
  rw [hv] at H
  exact H.trans (by ring)

/-- The two-cut form for a function `G` of the COUNT of the two caps containing `u`. -/
theorem wall_integral_two_count {a b y y' : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (h : LinearIndependent ℝ ![a, b, y])
    (h' : LinearIndependent ℝ ![a, b, y']) (x : ℝ) (G : ℕ → ℝ) :
    ∫ u, (Metric.ball (0 : E 5) 1).indicator
        (fun u => G ((decide (Real.cos x ≤ ⟪u, y⟫)).toNat +
          (decide (Real.cos x ≤ ⟪u, y'⟫)).toNat)) u
        ∂(planeMeasure (wallDir a b) (wallCentre a b (Real.cos x) (Real.cos x))) =
      G 0 * (vol3 (wallRho ⟪a, b⟫ x) -
          cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) -
          cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y' * Real.cos x) +
          v2part (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) (wallTau a b y' * Real.cos x)
            (Real.arccos (wallCos a b y y'))) +
        G 1 * (cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x) +
          cap3 (wallRho ⟪a, b⟫ x) (wallTau a b y' * Real.cos x) -
          2 * v2part (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x)
            (wallTau a b y' * Real.cos x) (Real.arccos (wallCos a b y y'))) +
        G 2 * v2part (wallRho ⟪a, b⟫ x) (wallTau a b y * Real.cos x)
          (wallTau a b y' * Real.cos x) (Real.arccos (wallCos a b y y')) := by
  have H := wall_integral_two ha hb hy hy' h h' x (fun p q => G (p.toNat + q.toNat))
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Nat.zero_add,
    Nat.reduceAdd] at H
  exact H.trans (by ring)

end Sausage.Small.P55
