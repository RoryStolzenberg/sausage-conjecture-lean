import SausageLean.Trk.Family
import SausageLean.Trk.Poly

/-!
# The scale-free form: `∫_{Δ ∩ B} f₅(‖p‖) dp = c · ∫_{T3} h_ℓ(‖Σ bary x k • w k‖²) dx`
(`ssec:d5`; trkcert §2.1, tcread §1.1)

For `w : Fin 4 → W` (`dim W = 4`) and `Δ = convexHull {0, w 0, …, w 3}`, with the far face
clear of the origin (`‖Σ bary x k • w k‖ > 0` on `T3`), there is `c ≥ 0` with
`∫_{Δ ∩ closedBall 0 1} f₅(ℓ, ‖p‖) dp = c * ∫_{T3} h_ℓ(‖Σ_k bary x k • w k‖²) dx`
(`c = |det|`, never evaluated: only its sign is consumed). Route:

0. `w` linearly dependent: `Δ` is the convex hull of the affinely dependent `Fin.cons 0 w`
   (`affineIndependent_iff_linearIndependent_vsub` at base point `0`), null
   (`volume_convexHull_eq_zero_of_not_affineIndependent`, `Trk/Poly.lean`); take `c = 0`.
1. Transport `W` to `E4 := EuclideanSpace ℝ (Fin 4)` by the linear isometry
   `e := (stdOrthonormalBasis ℝ W).repr` reindexed along `finrank = 4`
   (`LinearIsometryEquiv.measurePreserving`, `MeasurePreserving.setIntegral_image_eq`-style
   lemmas); `e` maps convex hulls to convex hulls and the unit ball to itself; `‖e p‖ = ‖p‖`.
2. The linear map `A : E4 →ₗ[ℝ] E4`, `A s = Σ_k (s k − s (k+1)) • w' k` (`s 4 := 0`,
   `w' = e ∘ w`), maps `S4 := {s : 1 ≥ s 0 ≥ s 1 ≥ s 2 ≥ s 3 ≥ 0} = convexHull {0, u 0..3}`
   (`u k = (1,…,1,0,…,0)` with `k+1` ones; both inclusions directly) onto `Δ' = e '' Δ`
   (`LinearMap.image_convexHull`); `A` is injective when `w` is independent. Change of variables
   `integral_image_eq_integral_abs_det_fderiv_smul` (fderiv of a linear map is itself):
   `∫_{A '' S4 ∩ B} F(‖q‖) = ∫_{S4 ∩ A⁻¹' B} |det A| F(‖A s‖)` (`image_inter_preimage`).
3. The cone map `ψ : E4 → E4`, `ψ y = (y 0, y 0 * y 1, y 0 * y 2, y 0 * y 3)`, is injective on
   `s' := {y : 0 < y 0 ≤ 1} ∩ {1 ≥ y 1 ≥ y 2 ≥ y 3 ≥ 0}` with `ψ '' s' = S4 ∩ {s 0 > 0}`
   (`S4 ∩ {s 0 = 0} = {0}` is null); its derivative has the lower-triangular matrix with diagonal
   `(1, y 0, y 0, y 0)` (`Matrix.det_of_lowerTriangular` / `Matrix.det_fin_four`-free),
   `|det| = (y 0)^3`. Change of variables again.
4. Fubini: `E4 ≃ (Fin 4 → ℝ) ≃ ℝ × (Fin 3 → ℝ)` (`EuclideanSpace.volume_preserving_measurableEquiv`,
   `MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0`), `integral_prod`:
   `∫_{T3} (∫_0^1 λ³ |det A| f₅(ℓ, λ r x) 1[λ r x ≤ 1] dλ) dx` with
   `r x = ‖Σ_k bary x k • w' k‖` (note `A (ψ (λ, x)) = λ • Σ_k bary x k • w' k`).
5. For `r > 0`: `∫_0^1 λ³ f₅(λ r) 1[λ r ≤ 1] dλ = ∫_0^{min 1 (1/r)} λ³ f₅(λ r) dλ
   = r^{−4} ∫_0^{min r 1} t³ f₅(t) dt = r^{−4} N₅(min r 1) = h_ℓ(r²)` (`hK`,
   `Nprofile_five_eq_integral`, `intervalIntegral.integral_comp_mul_left`;
   `√(min (r²) 1) = min r 1`).
6. `c := |det A| ≥ 0`, and `‖Σ bary x k • w' k‖ = ‖Σ bary x k • w k‖` by the isometry.

As formalised, steps 1–3 are merged and the isometry is not used: `convexHull {0, w} =
{0} ∪ L(Φ((0, 1] × T3))` with `Φ y = y₀ • bary (y₁, y₂, y₃)` on `Fin 4 → ℝ` (`|det DΦ| = y₀³`, an
explicit `4 × 4` Jacobian) and `L β = Σ β_k w_k`; when `L` is injective it is a linear equivalence
and `volume = c • map L volume` by uniqueness of Haar measure (`isAddLeftInvariant_eq_smul`),
`c = addHaarScalarFactor ≥ 0`. Step 0 uses `addHaar_submodule` on `range L ≠ ⊤` instead of
affine dependence. Steps 4–6 are as above.

Lane `leantrk`, 2026-10-07. Helper: `leantrk-scalefree`.
-/

open Set MeasureTheory Metric

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

/-! ### Private helpers: the cone map on `Fin 4 → ℝ`

The route actually taken: the linear step and the cone step are merged into one polynomial map
`aux_sf_Phi y = y₀ • bary (y₁, y₂, y₃)` on `Fin 4 → ℝ` (Jacobian `y₀³`), followed by the linear
equivalence `β ↦ Σ β_k w_k` onto `W`, which scales Lebesgue measure by a constant
(`isAddLeftInvariant_eq_smul`, uniqueness of Haar measure) — the constant `c`, never evaluated. -/

/-- The splitting `y ↦ (y₀, (y₁, y₂, y₃))`, measure preserving. -/
abbrev aux_sf_e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

/-- The parameter domain `(0, 1] × T3` of the cone map. -/
def aux_sf_Dom : Set (Fin 4 → ℝ) := aux_sf_e ⁻¹' (Ioc 0 1 ×ˢ T3)

theorem aux_sf_e_apply (y : Fin 4 → ℝ) : aux_sf_e y = (y 0, Fin.tail y) := by
  simp [MeasurableEquiv.piFinSuccAbove]

theorem aux_sf_mem_Dom {y : Fin 4 → ℝ} :
    y ∈ aux_sf_Dom ↔ (0 < y 0 ∧ y 0 ≤ 1) ∧ Fin.tail y ∈ T3 := by
  simp [aux_sf_Dom]

theorem aux_sf_measurableSet_T3 : MeasurableSet T3 := by
  unfold T3
  refine MeasurableSet.inter (measurableSet_le measurable_const (measurable_pi_apply 2)) ?_
  refine MeasurableSet.inter (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)) ?_
  refine MeasurableSet.inter (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0)) ?_
  exact measurableSet_le (measurable_pi_apply 0) measurable_const

theorem aux_sf_measurableSet_Dom : MeasurableSet aux_sf_Dom :=
  aux_sf_e.measurable (measurableSet_Ioc.prod aux_sf_measurableSet_T3)

theorem aux_sf_isCompact_T3 : IsCompact T3 := by
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · unfold T3
    refine IsClosed.inter (isClosed_le continuous_const (continuous_apply 2)) ?_
    refine IsClosed.inter (isClosed_le (continuous_apply 2) (continuous_apply 1)) ?_
    refine IsClosed.inter (isClosed_le (continuous_apply 1) (continuous_apply 0)) ?_
    exact isClosed_le (continuous_apply 0) continuous_const
  · rintro x ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

theorem aux_sf_convex_Δ4 : Convex ℝ Δ4 := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2, mul_one, hab]

/-- The cone map `y ↦ y₀ • bary (y₁, y₂, y₃)`. -/
def aux_sf_Phi (y : Fin 4 → ℝ) : Fin 4 → ℝ := y 0 • bary (Fin.tail y)

theorem aux_sf_Phi_apply (y : Fin 4 → ℝ) : aux_sf_Phi y =
    ![y 0 * (1 - y 1), y 0 * (y 1 - y 2), y 0 * (y 2 - y 3), y 0 * y 3] := by
  funext i; fin_cases i <;> simp [aux_sf_Phi, bary, Fin.tail]

/-- The Jacobian matrix of `aux_sf_Phi` (rows: outputs, columns: inputs). -/
def aux_sf_J (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - y 1, -y 0, 0, 0; y 1 - y 2, y 0, -y 0, 0; y 2 - y 3, 0, y 0, -y 0; y 3, 0, 0, y 0]

/-- The derivative of `aux_sf_Phi` as a continuous linear map. -/
def aux_sf_D (y : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (aux_sf_J y))

theorem aux_sf_hasFDerivAt (y : Fin 4 → ℝ) : HasFDerivAt aux_sf_Phi (aux_sf_D y) y := by
  refine hasFDerivAt_pi'' fun i => ?_
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 y
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 1 y
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 y
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 y
  fin_cases i
  · convert h0.mul ((hasFDerivAt_const (1 : ℝ) y).sub h1) using 1
    · funext v; simp [aux_sf_Phi, bary, Fin.tail]
    · ext v; simp [aux_sf_D, aux_sf_J, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]; ring
  · convert h0.mul (h1.sub h2) using 1
    · funext v; simp [aux_sf_Phi, bary, Fin.tail]
    · ext v; simp [aux_sf_D, aux_sf_J, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]; ring
  · convert h0.mul (h2.sub h3) using 1
    · funext v; simp [aux_sf_Phi, bary, Fin.tail]
    · ext v; simp [aux_sf_D, aux_sf_J, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]; ring
  · convert h0.mul h3 using 1
    · funext v; simp [aux_sf_Phi, bary, Fin.tail]
    · ext v; simp [aux_sf_D, aux_sf_J, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]; ring

/-- `det (D Φ)(y) = y₀³`. -/
theorem aux_sf_det (y : Fin 4 → ℝ) : (aux_sf_D y).det = y 0 ^ 3 := by
  rw [aux_sf_D, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_succ_row_zero]
  simp [aux_sf_J, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
  ring

/-- `Φ` is injective on `(0, 1] × T3`: the coordinate sum recovers `y₀`. -/
theorem aux_sf_injOn : InjOn aux_sf_Phi aux_sf_Dom := by
  intro y hy y' _ h
  have hp : 0 < y 0 := (aux_sf_mem_Dom.1 hy).1.1
  have h0 : y 0 * (1 - y 1) = y' 0 * (1 - y' 1) := by simpa [aux_sf_Phi_apply] using congrFun h 0
  have h1 : y 0 * (y 1 - y 2) = y' 0 * (y' 1 - y' 2) := by
    simpa [aux_sf_Phi_apply] using congrFun h 1
  have h2 : y 0 * (y 2 - y 3) = y' 0 * (y' 2 - y' 3) := by
    simpa [aux_sf_Phi_apply] using congrFun h 2
  have h3 : y 0 * y 3 = y' 0 * y' 3 := by simpa [aux_sf_Phi_apply] using congrFun h 3
  have e0 : y 0 = y' 0 := by linarith
  rw [← e0] at h0 h1 h2 h3
  have e3 : y 3 = y' 3 := mul_left_cancel₀ hp.ne' h3
  have e2 : y 2 - y 3 = y' 2 - y' 3 := mul_left_cancel₀ hp.ne' h2
  have e1 : y 1 - y 2 = y' 1 - y' 2 := mul_left_cancel₀ hp.ne' h1
  funext i; fin_cases i
  · exact e0
  · simp; linarith
  · simp; linarith
  · exact e3

theorem aux_sf_sqrt_min {r : ℝ} (hr : 0 ≤ r) : Real.sqrt (min (r ^ 2) 1) = min r 1 := by
  rcases le_total r 1 with h | h
  · rw [min_eq_left (by nlinarith), min_eq_left h, Real.sqrt_sq hr]
  · rw [min_eq_right (by nlinarith), min_eq_right h, Real.sqrt_one]

/-- Step 5, the radial integral: `∫_0^1 λ³ 1[λ r ≤ 1] f₅(λ r) dλ = h_ℓ(r²)` for `r > 0`. -/
theorem aux_sf_inner (ℓ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * (if t * r ≤ 1 then f5 ℓ (t * r) else 0) = hK ℓ (r ^ 2) := by
  set m := min 1 (1 / r) with hm
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  have hset : Ioc (0 : ℝ) 1 ∩ {t | t * r ≤ 1} = Ioc 0 m := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, hm, le_min_iff, le_div_iff₀ hr]
    tauto
  have hrm : r * m = min r 1 := by
    rw [hm, mul_min_of_nonneg _ _ hr.le, mul_one, mul_one_div_cancel hr.ne']
  calc ∫ t in Ioc (0 : ℝ) 1, t ^ 3 * (if t * r ≤ 1 then f5 ℓ (t * r) else 0)
      = ∫ t in Ioc (0 : ℝ) 1, {t : ℝ | t * r ≤ 1}.indicator (fun t => t ^ 3 * f5 ℓ (t * r)) t := by
        congr 1; funext t; simp only [indicator, mem_ofPred_eq, mul_ite, mul_zero]
    _ = ∫ t in Ioc (0 : ℝ) 1 ∩ {t | t * r ≤ 1}, t ^ 3 * f5 ℓ (t * r) :=
        setIntegral_indicator (measurableSet_le (measurable_id.mul_const r) measurable_const)
    _ = ∫ t in (0 : ℝ)..m, t ^ 3 * f5 ℓ (t * r) := by
        rw [hset, intervalIntegral.integral_of_le hm0]
    _ = ∫ t in (0 : ℝ)..m, (r⁻¹) ^ 4 * r * (f5 ℓ (r * t) * (r * t) ^ 3) := by
        congr 1; funext t; field_simp
    _ = (r⁻¹) ^ 4 * r * ∫ t in (0 : ℝ)..m, f5 ℓ (r * t) * (r * t) ^ 3 :=
        intervalIntegral.integral_const_mul _ _
    _ = (r⁻¹) ^ 4 * Nprofile 5 ℓ (min r 1) := by
        rw [intervalIntegral.integral_comp_mul_left (fun t => f5 ℓ t * t ^ 3) hr.ne', mul_zero, hrm,
          ← Nprofile_five_eq_integral, smul_eq_mul, ← mul_assoc, mul_assoc _ r,
          mul_inv_cancel₀ hr.ne', mul_one]
    _ = hK ℓ (r ^ 2) := by
        rw [hK, aux_sf_sqrt_min hr.le]; field_simp

theorem aux_sf_continuous_f5 {ℓ : ℝ} (hℓ : 0 < ℓ) : Continuous (f5 ℓ) := by
  change Continuous fun r : ℝ => 1 - T 5 * (ℓ ^ 2 + r ^ 2) ^ (-(5 : ℝ) / 2)
  exact continuous_const.sub (continuous_const.mul
    ((continuous_const.add (continuous_pow 2)).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ 2) (sq_nonneg t)).ne'))

theorem aux_sf_continuous_bary : Continuous bary := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.sub (continuous_apply 0)
  · exact (continuous_apply 0).sub (continuous_apply 1)
  · exact (continuous_apply 1).sub (continuous_apply 2)
  · exact continuous_apply 2

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Step 1, the hull as the image of the cone map**:
`convexHull {0, w₀, …, w₃} = {0} ∪ L(Φ((0, 1] × T3))`, `L β = Σ β_k w_k`. -/
theorem aux_sf_hull (w : Fin 4 → W) :
    convexHull ℝ (insert 0 (range w)) =
      insert 0 (Fintype.linearCombination ℝ w '' (aux_sf_Phi '' aux_sf_Dom)) := by
  set L := Fintype.linearCombination ℝ w with hLdef
  have hL : ∀ β, L β = ∑ k, β k • w k := fun β => Fintype.linearCombination_apply ℝ w β
  have hH : convexHull ℝ (range w) ⊆ L '' Δ4 := by
    refine convexHull_min ?_ (aux_sf_convex_Δ4.linear_image L)
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ⟨fun j => ?_, by simp⟩, by simp [hL, Pi.single_apply]⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hH' : ∀ β ∈ Δ4, L β ∈ convexHull ℝ (range w) := fun β hβ => by
    rw [hL]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hβ.1 i) hβ.2
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))
  rw [convexHull_insert (range_nonempty w)]
  ext p
  simp only [mem_convexJoin, mem_singleton_iff, mem_insert_iff, exists_eq_left, segment_eq_image,
    mem_image, smul_zero, zero_add]
  constructor
  · rintro ⟨b, hb, θ, hθ, rfl⟩
    obtain ⟨β, hβ, rfl⟩ := hH hb
    by_cases hθ0 : θ = 0
    · left; simp [hθ0]
    right
    let y : Fin 4 → ℝ := Fin.cons θ ![β 1 + β 2 + β 3, β 2 + β 3, β 3]
    have hb : bary (Fin.tail y) = β := by
      have hs := hβ.2
      simp only [Fin.sum_univ_four] at hs
      funext i; fin_cases i <;> simp [y, bary, Fin.tail]
      linarith
    refine ⟨aux_sf_Phi y, ⟨y, ?_, rfl⟩, ?_⟩
    · rw [aux_sf_mem_Dom]
      have h0 := hβ.1 0; have h1 := hβ.1 1; have h2 := hβ.1 2; have h3 := hβ.1 3
      have hs := hβ.2
      simp only [Fin.sum_univ_four] at hs
      refine ⟨⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0), hθ.2⟩, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [y, Fin.tail] <;> linarith
    · rw [aux_sf_Phi, hb, map_smul]; rfl
  · rintro (rfl | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ⟨w 0, subset_convexHull ℝ _ (mem_range_self 0), 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have hy' := aux_sf_mem_Dom.1 hy
      refine ⟨L (bary (Fin.tail y)), hH' _ (bary_mem_Δ4 hy'.2), y 0, ⟨hy'.1.1.le, hy'.1.2⟩, ?_⟩
      rw [aux_sf_Phi, map_smul]

theorem aux_sf_continuous_v (w : Fin 4 → W) :
    Continuous fun x : Fin 3 → ℝ => ∑ k, bary x k • w k :=
  continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp aux_sf_continuous_bary).smul continuous_const

/-- The integrand on `(0, 1] × T3`: `λ³ 1[λ r(x) ≤ 1] f₅(λ r(x))`, `r(x) = ‖Σ bary x k • w k‖`. -/
def aux_sf_G (ℓ : ℝ) (w : Fin 4 → W) (z : ℝ × (Fin 3 → ℝ)) : ℝ :=
  z.1 ^ 3 * (if z.1 * ‖∑ k, bary z.2 k • w k‖ ≤ 1 then f5 ℓ (z.1 * ‖∑ k, bary z.2 k • w k‖) else 0)

/-- Fubini is licensed: the integrand is bounded and measurable on the bounded `T3 × (0, 1]`. -/
theorem aux_sf_integrableOn_G {ℓ : ℝ} (hℓ : 0 < ℓ) (w : Fin 4 → W) :
    IntegrableOn (fun z : (Fin 3 → ℝ) × ℝ => aux_sf_G ℓ w z.swap) (T3 ×ˢ Ioc 0 1)
      ((volume : Measure (Fin 3 → ℝ)).prod (volume : Measure ℝ)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (aux_sf_continuous_f5 hℓ).continuousOn
  have hcpt : IsCompact (T3 ×ˢ Icc (0 : ℝ) 1) := aux_sf_isCompact_T3.prod isCompact_Icc
  have hfin : (volume.prod volume) (T3 ×ˢ Ioc (0 : ℝ) 1) < ⊤ :=
    (measure_mono (prod_mono subset_rfl Ioc_subset_Icc_self)).trans_lt hcpt.measure_lt_top
  have hr : Continuous fun z : (Fin 3 → ℝ) × ℝ => ‖∑ k, bary z.1 k • w k‖ :=
    ((aux_sf_continuous_v w).comp continuous_fst).norm
  have hm : Measurable fun z : (Fin 3 → ℝ) × ℝ => aux_sf_G ℓ w z.swap := by
    unfold aux_sf_G
    simp only [Prod.fst_swap, Prod.snd_swap]
    refine (continuous_snd.pow 3).measurable.mul (Measurable.ite ?_ ?_ measurable_const)
    · exact measurableSet_le (continuous_snd.mul hr).measurable measurable_const
    · exact ((aux_sf_continuous_f5 hℓ).comp (continuous_snd.mul hr)).measurable
  refine IntegrableOn.of_bound hfin hm.aestronglyMeasurable (max C 0) ?_
  refine ae_restrict_of_forall_mem ((aux_sf_measurableSet_T3.prod measurableSet_Ioc)) ?_
  rintro ⟨x, t⟩ ⟨_, ht0, ht1⟩
  simp only [aux_sf_G, Prod.swap_prod_mk, norm_mul, norm_pow,
    Real.norm_eq_abs, abs_of_pos ht0]
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hb : |if t * ‖∑ k, bary x k • w k‖ ≤ 1 then f5 ℓ (t * ‖∑ k, bary x k • w k‖) else 0|
      ≤ max C 0 := by
    split_ifs with h
    · exact (hC _ ⟨mul_nonneg ht0.le (norm_nonneg _), h⟩).trans (le_max_left _ _)
    · simp
  calc t ^ 3 * |_| ≤ 1 * max C 0 :=
        mul_le_mul ht3 hb (abs_nonneg _) zero_le_one
    _ = max C 0 := one_mul _

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- **The independent case** (`L β = Σ β_k w_k` injective): the scale-free form with
`c = addHaarScalarFactor volume (map L volume)`. -/
theorem aux_sf_main_inj (hfr : Module.finrank ℝ W = 4) {ℓ : ℝ} (hℓ : 0 < ℓ) {w : Fin 4 → W}
    (hw : ∀ x ∈ T3, 0 < ‖∑ k, bary x k • w k‖)
    (hinj : Function.Injective (Fintype.linearCombination ℝ w)) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∫ p in convexHull ℝ (insert 0 (range w)) ∩ closedBall 0 1, f5 ℓ ‖p‖ =
        c * ∫ x in T3, hK ℓ (‖∑ k, bary x k • w k‖ ^ 2) := by
  set L := Fintype.linearCombination ℝ w with hLdef
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hfr])).1 hinj
  let Le : (Fin 4 → ℝ) ≃L[ℝ] W := (LinearEquiv.ofBijective L ⟨hinj, hs⟩).toContinuousLinearEquiv
  have hLe : ∀ β, Le β = ∑ k, β k • w k := fun β => Fintype.linearCombination_apply ℝ w β
  let ν : Measure W := Measure.map Le volume
  have hκ := Measure.isAddLeftInvariant_eq_smul (volume : Measure W) ν
  set κ := Measure.addHaarScalarFactor (volume : Measure W) ν
  have hmp : MeasurePreserving Le volume ν := ⟨Le.continuous.measurable, rfl⟩
  have hme : MeasurableEmbedding Le := Le.toHomeomorph.measurableEmbedding
  set g : W → ℝ := (closedBall (0 : W) 1).indicator (fun p => f5 ℓ ‖p‖) with hg
  refine ⟨κ, κ.coe_nonneg, ?_⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hfr]; norm_num)
  have hhull : convexHull ℝ (insert 0 (range w)) = insert 0 (Le '' (aux_sf_Phi '' aux_sf_Dom)) :=
    aux_sf_hull w
  calc ∫ p in convexHull ℝ (insert 0 (range w)) ∩ closedBall 0 1, f5 ℓ ‖p‖
      = ∫ p in convexHull ℝ (insert 0 (range w)), g p :=
        (setIntegral_indicator measurableSet_closedBall).symm
    _ = ∫ p in Le '' (aux_sf_Phi '' aux_sf_Dom), g p := by
        rw [hhull]; exact setIntegral_congr_set (insert_ae_eq_self _ _)
    _ = κ * ∫ p in Le '' (aux_sf_Phi '' aux_sf_Dom), g p ∂ν := by
        conv_lhs => rw [hκ]
        rw [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    _ = κ * ∫ β in aux_sf_Phi '' aux_sf_Dom, g (Le β) := by
        rw [hmp.setIntegral_image_emb hme]
    _ = κ * ∫ y in aux_sf_Dom, |(aux_sf_D y).det| • g (Le (aux_sf_Phi y)) := by
        rw [integral_image_eq_integral_abs_det_fderiv_smul volume aux_sf_measurableSet_Dom
          (fun y _ => (aux_sf_hasFDerivAt y).hasFDerivWithinAt) aux_sf_injOn (fun β => g (Le β))]
    _ = κ * ∫ y in aux_sf_Dom, aux_sf_G ℓ w (aux_sf_e y) := by
        congr 1
        refine setIntegral_congr_fun aux_sf_measurableSet_Dom fun y hy => ?_
        have hy' := aux_sf_mem_Dom.1 hy
        have hy0 : 0 < y 0 := hy'.1.1
        have hLP : Le (aux_sf_Phi y) = y 0 • ∑ k, bary (Fin.tail y) k • w k := by
          rw [aux_sf_Phi, map_smul, hLe]
        simp only [aux_sf_det, aux_sf_e_apply, aux_sf_G, hLP, hg, indicator,
          mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hy0, abs_pow,
          smul_eq_mul]
    _ = κ * ∫ z in Ioc 0 1 ×ˢ T3, aux_sf_G ℓ w z := by
        congr 1
        exact (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).setIntegral_preimage_emb
          aux_sf_e.measurableEmbedding (aux_sf_G ℓ w) (Ioc 0 1 ×ˢ T3)
    _ = κ * ∫ x in T3, ∫ t in Ioc 0 1, aux_sf_G ℓ w (t, x) := by
        have h1 := setIntegral_prod_swap (μ := (volume : Measure ℝ))
          (ν := (volume : Measure (Fin 3 → ℝ))) (Ioc (0 : ℝ) 1) T3 (aux_sf_G ℓ w)
        have h2 := setIntegral_prod (fun z => aux_sf_G ℓ w z.swap) (aux_sf_integrableOn_G hℓ w)
        congr 1
        rw [Measure.volume_eq_prod, ← h1, h2]
        rfl
    _ = κ * ∫ x in T3, hK ℓ (‖∑ k, bary x k • w k‖ ^ 2) := by
        congr 1
        exact setIntegral_congr_fun aux_sf_measurableSet_T3 fun x hx => aux_sf_inner ℓ (hw x hx)

/-- **The scale-free form.** -/
theorem integral_cone_eq (hfr : Module.finrank ℝ W = 4) {ℓ : ℝ} (hℓ : 0 < ℓ) {w : Fin 4 → W}
    (hw : ∀ x ∈ T3, 0 < ‖∑ k, bary x k • w k‖) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∫ p in convexHull ℝ (insert 0 (range w)) ∩ closedBall 0 1, f5 ℓ ‖p‖ =
        c * ∫ x in T3, hK ℓ (‖∑ k, bary x k • w k‖ ^ 2) := by
  by_cases hinj : Function.Injective (Fintype.linearCombination ℝ w)
  · exact aux_sf_main_inj hfr hℓ hw hinj
  · -- Step 0: the hull lies in the proper subspace `range L`, a null set.
    refine ⟨0, le_rfl, ?_⟩
    rw [zero_mul]
    set L := Fintype.linearCombination ℝ w
    have hns : ¬ Function.Surjective L := fun hs =>
      hinj ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hfr])).2 hs)
    have hne : LinearMap.range L ≠ ⊤ := fun h => hns (LinearMap.range_eq_top.1 h)
    have hsub : convexHull ℝ (insert 0 (range w)) ⊆ (LinearMap.range L : Set W) := by
      refine convexHull_min ?_ (LinearMap.range L).convex
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact (LinearMap.range L).zero_mem
      · exact ⟨Pi.single i 1, by simp [L, Fintype.linearCombination_apply, Pi.single_apply]⟩
    refine setIntegral_measure_zero _ (measure_mono_null (inter_subset_left.trans hsub) ?_)
    exact Measure.addHaar_submodule volume _ hne

set_option linter.unusedSectionVars false in
/-- The far-face integrand is integrable on `T3` (continuous on the compact `T3`, where the
norm is bounded away from `0`). -/
theorem integrableOn_hK_cone {ℓ : ℝ} (hℓ : 0 < ℓ) {w : Fin 4 → W}
    (hw : ∀ x ∈ T3, 0 < ‖∑ k, bary x k • w k‖) :
    IntegrableOn (fun x => hK ℓ (‖∑ k, bary x k • w k‖ ^ 2)) T3 := by
  refine ContinuousOn.integrableOn_compact aux_sf_isCompact_T3 ?_
  exact (continuousOn_hK hℓ).comp ((aux_sf_continuous_v w).norm.pow 2).continuousOn
    fun x hx => pow_pos (hw x hx) 2

/-- info: 'Sausage.Trk.integral_cone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_cone_eq

/--
info: 'Sausage.Trk.integrableOn_hK_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_hK_cone

end Sausage.Trk
