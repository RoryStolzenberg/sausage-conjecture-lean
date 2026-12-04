import SausageLean.Csikos.UnionLift

/-!
# `thm:csikos-union`: the union inequality for `p ≤ d + 2` points, on `[0, π/2]`

"Let `1 ≤ p ≤ d + 2`, and let `E = (η_1, …, η_p)` and `F = (f_1, …, f_p)` be `p`-tuples of
pairwise distinct points of `S^{d−1}` with `⟨f_i, f_j⟩ ≥ ⟨η_i, η_j⟩` for all `i < j`. Then
`G_E(x) ≥ G_F(x)`", proved here for `x ∈ [0, π/2]`, the range the census uses. The theorem is
Csikós 2006, Theorem 6 (the direction stated here is that of its proof, through Theorem 4 and
Corollary 4 there), in the form of Bezdek–Connelly 2004, Theorem 4. The paper's proof, followed
here, moves the points in a sphere of two more dimensions, as Bezdek and Connelly pass from
`ℝ^n` to `ℝ^{n+2}` (Bezdek–Connelly 2002, Lemmas 2, 6 and 7); the path of `lem:gram-path` then
exists because `p ≤ d + 2`.

## The route

With `ι : ℝ^d ⊂ ℝ^{d+2}` and `Ω_Y(λ) = ω_{d+2}(⋃ cap(ι y_i, arccos λ))`:

1. **Walls** (`inv_pow_mul_integral_pairJump_le`). On the wall of a pair `(x_i, x_j)` of
   `S^{d+1}` at cap cosine `λ = cos x`, the points are `λ(c + w)`, `w ⊥ x_i, x_j`, the other
   half-space memberships `⟨λ(c + w), x_m⟩ ≥ λ` do not involve `λ`, and the ball condition
   `|λ(c + w)| < 1` is `|w| < 1/λ`. So `λ^{−d}` times the wall integral of `cor:first-variation`
   is the integral over the wall at cosine `1` of a `λ`-free label on the ball of radius `1/λ`,
   and for the union label (`≤ 0`) it is non-increasing in `λ`.
2. **The path** (`lift_diff_le`). Along the path of `lem:gram-path` in `ℝ^{d+2}`, for
   `0 < λ₁ ≤ λ₂ < 1`, `Δ(s) = λ₁^{−d} Ω_{X(s)}(λ₁) − λ₂^{−d} Ω_{X(s)}(λ₂)` has derivative
   `≤ 0` by `cor:first-variation` (the radii `arccos λ` lie in `(0, π/2)`, so the
   `x = π/2` clauses are vacuous) and step 1; so `Δ(1) ≤ Δ(0)`.
3. **Inversion** (`integral_Gcos_sub_nonneg`, `Gcos_le_Gcos`). By `eq:cu-lift` at both ends,
   `Δ(0) − Δ(1) = d ∫_{λ₁}^{λ₂} (G_E − G_F)(u) u^{−d−1} du ≥ 0` for all `λ₁ < λ₂`, and `G_E − G_F`
   is continuous, so `G_E ≥ G_F` on `(0, 1)` in the cap cosine, i.e. on `(0, π/2)` in the radius.
4. **`csikos_union_gram`**: `x = 0` and `x = π/2` by continuity in `x`.

The paper's last paragraph, radii beyond `π/2`, is not formalised: the census needs only
`x ≤ π/2`.
-/

open MeasureTheory Metric Set Filter Topology InnerProductGeometry
open scoped RealInnerProductSpace Real ENNReal

noncomputable section

namespace Sausage.Csikos

variable {d p : ℕ}

/-! ### Walls: homogeneity in the cap cosine -/

/-- A ball has finite `planeMeasure`. -/
theorem planeMeasure_ball_lt_top {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : Submodule ℝ V) (o : V)
    (r : ℝ) : planeMeasure K o (ball 0 r) < ∞ := by
  rw [planeMeasure_apply]
  refine lt_of_le_of_lt (measure_mono ?_)
    (measure_closedBall_lt_top (x := (0 : K)) (r := r + ‖o‖))
  intro k hk
  rw [mem_preimage, mem_ball_zero_iff] at hk
  rw [mem_closedBall_zero_iff]
  calc ‖k‖ = ‖(o + (k : V)) - o‖ := by rw [add_sub_cancel_left, Submodule.norm_coe]
    _ ≤ ‖o + (k : V)‖ + ‖o‖ := norm_sub_le _ _
    _ ≤ r + ‖o‖ := by linarith

/-- `|Δ_ijΛ| ≤ 2`. -/
theorem abs_secondDiff_le {k : ℕ} (Λ : (Fin k → Bool) → Bool) (i j : Fin k) (v : Fin k → Bool) :
    |secondDiff Λ i j v| ≤ 2 := by
  simp only [secondDiff, entryJump]
  split_ifs <;> norm_num

/-- The wall integrand of `cor:first-variation` is integrable on every ball. -/
theorem integrable_indicator_ball_pairJump {D k : ℕ} (Λ : (Fin k → Bool) → Bool)
    (Y : Fin k → E D) (x : ℝ) (i j : Fin k) (K : Submodule ℝ (E D)) (o : E D) (r : ℝ) :
    Integrable ((ball (0 : E D) r).indicator (pairJump Λ Y x i j)) (planeMeasure K o) := by
  have hmeas : Measurable (pairJump Λ Y x i j) :=
    (measurable_of_countable (secondDiff Λ i j)).comp (measurable_capHalfVec Y _)
  refine (integrable_indicator_iff measurableSet_ball).2
    (Measure.integrableOn_of_bounded (M := 2) (planeMeasure_ball_lt_top K o r).ne
      hmeas.aestronglyMeasurable (ae_of_all _ fun u => ?_))
  rw [Real.norm_eq_abs]
  exact abs_secondDiff_le Λ i j _

/-- Scaling a point by `cos x > 0` turns the half-space memberships at cosine `cos x` into those
at cosine `1`: the label of the wall point `cos x · v` does not depend on `x`. -/
theorem pairJump_cos_smul {D k : ℕ} (Λ : (Fin k → Bool) → Bool) (Y : Fin k → E D) {x : ℝ}
    (hc : 0 < Real.cos x) (i j : Fin k) (v : E D) :
    pairJump Λ Y x i j (Real.cos x • v) = pairJump Λ Y 0 i j v := by
  unfold pairJump
  congr 1
  funext m
  simp only [capHalfVec, real_inner_smul_left, Real.cos_zero]
  exact decide_eq_decide.2 ⟨fun h => by nlinarith, fun h => by nlinarith⟩

/-- **Homogeneity of the union wall in the cap cosine.** For a pair `(y_i, y_j)` with wall
direction of dimension `n`, a label with `Δ_ijΛ ≤ 0` (the union), and radii `x₁, x₂` with
`0 < cos x₁ ≤ cos x₂`: `(cos x)^{−n} ∫_{W(y_i, y_j)} 1_B Δ_ijΛ` is non-decreasing from `x₁`
to `x₂`. (At cosine `λ` the wall is `λ · (wall at cosine 1)`, the label is unchanged along the
dilation, and the unit ball pulls back to the ball of radius `1/λ`.) -/
theorem inv_pow_mul_integral_pairJump_le {D k : ℕ} (Λ : (Fin k → Bool) → Bool)
    {Y : Fin k → E D} {i j : Fin k} {n : ℕ} (hn : Module.finrank ℝ (wallDir (Y i) (Y j)) = n)
    (hΛ : ∀ v, secondDiff Λ i j v ≤ 0) {x₁ x₂ : ℝ} (hc1 : 0 < Real.cos x₁)
    (hc12 : Real.cos x₁ ≤ Real.cos x₂) :
    (Real.cos x₁ ^ n)⁻¹ * ∫ u, (ball (0 : E D) 1).indicator (pairJump Λ Y x₁ i j) u
        ∂planeMeasure (wallDir (Y i) (Y j))
          (wallCentre (Y i) (Y j) (Real.cos x₁) (Real.cos x₁)) ≤
      (Real.cos x₂ ^ n)⁻¹ * ∫ u, (ball (0 : E D) 1).indicator (pairJump Λ Y x₂ i j) u
        ∂planeMeasure (wallDir (Y i) (Y j))
          (wallCentre (Y i) (Y j) (Real.cos x₂) (Real.cos x₂)) := by
  set K := wallDir (Y i) (Y j) with hKdef
  set o := wallCentre (Y i) (Y j) 1 1 with hodef
  -- the dilation by `cos x` carries the wall at cosine `1` onto the wall at cosine `cos x`
  have key : ∀ x : ℝ, 0 < Real.cos x →
      (Real.cos x ^ n)⁻¹ * ∫ u, (ball (0 : E D) 1).indicator (pairJump Λ Y x i j) u
        ∂planeMeasure K (wallCentre (Y i) (Y j) (Real.cos x) (Real.cos x)) =
      ∫ v, (ball (0 : E D) (Real.cos x)⁻¹).indicator (pairJump Λ Y 0 i j) v ∂planeMeasure K o := by
    intro x hc
    have h1 : wallCentre (Y i) (Y j) (Real.cos x) (Real.cos x) = 0 + Real.cos x • o := by
      rw [zero_add, hodef, ← wallCentre_smul, mul_one]
    have h2 := integral_comp_homothety_planeMeasure K o 0 hc.ne'
      ((ball (0 : E D) 1).indicator (pairJump Λ Y x i j))
    rw [abs_of_pos hc, hn, smul_eq_mul] at h2
    rw [h1, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [zero_add]
    have hnorm : ‖Real.cos x • v‖ = ‖v‖ * Real.cos x := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_comm]
    by_cases hv : v ∈ ball (0 : E D) (Real.cos x)⁻¹
    · have hv' : Real.cos x • v ∈ ball (0 : E D) 1 := by
        rw [mem_ball_zero_iff, ← one_div, lt_div_iff₀ hc] at hv
        rw [mem_ball_zero_iff, hnorm]; exact hv
      rw [indicator_of_mem hv', indicator_of_mem hv, pairJump_cos_smul Λ Y hc]
    · have hv' : Real.cos x • v ∉ ball (0 : E D) 1 := by
        intro h
        apply hv
        rw [mem_ball_zero_iff, hnorm] at h
        rw [mem_ball_zero_iff, ← one_div, lt_div_iff₀ hc]; exact h
      rw [indicator_of_notMem hv', indicator_of_notMem hv]
  rw [key x₁ hc1, key x₂ (hc1.trans_le hc12)]
  have hr : (Real.cos x₂)⁻¹ ≤ (Real.cos x₁)⁻¹ := inv_anti₀ hc1 hc12
  refine integral_mono (integrable_indicator_ball_pairJump Λ Y 0 i j K o _)
    (integrable_indicator_ball_pairJump Λ Y 0 i j K o _) fun v => ?_
  by_cases h2 : v ∈ ball (0 : E D) (Real.cos x₂)⁻¹
  · rw [indicator_of_mem h2, indicator_of_mem (ball_subset_ball hr h2)]
  · rw [indicator_of_notMem h2]
    by_cases h1 : v ∈ ball (0 : E D) (Real.cos x₁)⁻¹
    · rw [indicator_of_mem h1]; exact hΛ _
    · rw [indicator_of_notMem h1]

/-! ### The path in two more dimensions -/

/-- **The path step of `thm:csikos-union`.** For unit, injective `η, f : Fin p → ℝ^{d+2}` with
`⟨f_i, f_j⟩ ≥ ⟨η_i, η_j⟩` (`p ≤ d + 2`) and `0 < λ₁ ≤ λ₂ < 1`, with
`Ω_Y(λ) = ω_{d+2}(⋃ cap(y_i, arccos λ))`:
`λ₁^{−d} Ω_f(λ₁) − λ₂^{−d} Ω_f(λ₂) ≤ λ₁^{−d} Ω_η(λ₁) − λ₂^{−d} Ω_η(λ₂)`.
Along the path of `lem:gram-path`, `cor:first-variation` gives the derivative of each `Ω` as a
sum over walls with coefficients `g_ij′/sin γ_ij ≥ 0`, and the wall homogeneity makes the
difference's derivative `≤ 0`. -/
theorem lift_diff_le (hd : 1 ≤ d) (hpd : p ≤ d + 2) (η f : Fin p → E (d + 2))
    (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η)
    (hfi : Function.Injective f) (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {l₁ l₂ : ℝ}
    (h0 : 0 < l₁) (h12 : l₁ ≤ l₂) (h1 : l₂ < 1) :
    (l₁ ^ d)⁻¹ * (omega (d + 2)).real (⋃ i, cap (f i) (Real.arccos l₁)) -
        (l₂ ^ d)⁻¹ * (omega (d + 2)).real (⋃ i, cap (f i) (Real.arccos l₂)) ≤
      (l₁ ^ d)⁻¹ * (omega (d + 2)).real (⋃ i, cap (η i) (Real.arccos l₁)) -
        (l₂ ^ d)⁻¹ * (omega (d + 2)).real (⋃ i, cap (η i) (Real.arccos l₂)) := by
  have hd3 : 3 ≤ d + 2 := by omega
  have h02 : 0 < l₂ := h0.trans_le h12
  have h11 : l₁ < 1 := h12.trans_lt h1
  have hx₁0 : 0 < Real.arccos l₁ := Real.arccos_pos.2 h11
  have hx₂0 : 0 < Real.arccos l₂ := Real.arccos_pos.2 h1
  have hx₁2 : Real.arccos l₁ < π / 2 := Real.arccos_lt_pi_div_two.2 h0
  have hx₂2 : Real.arccos l₂ < π / 2 := Real.arccos_lt_pi_div_two.2 h02
  have hcos₁ : Real.cos (Real.arccos l₁) = l₁ := Real.cos_arccos (by linarith) h11.le
  have hcos₂ : Real.cos (Real.arccos l₂) = l₂ := Real.cos_arccos (by linarith) h1.le
  have hπ := Real.pi_pos
  have hΛle : ∀ i j : Fin p, i ≠ j → ∀ v,
      secondDiff (fun v => decide (∃ m, v m = true)) i j v ≤ 0 := by
    intro i j hij v
    rw [secondDiff_any hij]; split_ifs <;> norm_num
  rw [← capCombo_any_eq_iUnion, ← capCombo_any_eq_iUnion, ← capCombo_any_eq_iUnion,
    ← capCombo_any_eq_iUnion]
  have hk : Fintype.card (Fin p) ≤ Module.finrank ℝ (E (d + 2)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]; exact hpd
  obtain ⟨X, hX0, hX1, hX⟩ := exists_gramPath η f hk
  set F : (Fin p → E (d + 2)) → ℝ := fun Y =>
    (l₁ ^ d)⁻¹ * (omega (d + 2)).real
        (capCombo Y (fun _ => Real.arccos l₁) fun v => decide (∃ m, v m = true)) -
      (l₂ ^ d)⁻¹ * (omega (d + 2)).real
        (capCombo Y (fun _ => Real.arccos l₂) fun v => decide (∃ m, v m = true)) with hF
  have hFc : ContinuousOn F {Y | ∀ i, ‖Y i‖ = 1} :=
    (continuousOn_const.mul (continuousOn_measureReal_capCombo (by omega) _ _)).sub
      (continuousOn_const.mul (continuousOn_measureReal_capCombo (by omega) _ _))
  have hinv : ∀ (L : E (d + 2) ≃ₗᵢ[ℝ] E (d + 2)) (Y : Fin p → E (d + 2)),
      F (fun i => L (Y i)) = F Y :=
    fun L Y => by simp only [hF, measureReal_capCombo_linearIsometryEquiv]
  have hcont : ContinuousOn (fun s => F (X s)) (Icc 0 1) :=
    continuousOn_comp_gramPath hFc hinv hη hf hX
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ D ≤ 0, HasDerivAt (fun s => F (X s)) D s := by
    intro s hs
    have hXs := hX s (Ioo_subset_Icc_self hs)
    have hunit : ∀ i, ‖X s i‖ = 1 := norm_eq_one_of_gram_eq_gramSeg hη hf hXs
    have h₁ := (hasDerivAt_measureReal_capCombo_gramPath hd3 (fun v => decide (∃ m, v m = true))
      hx₁0 (by linarith) hη hf hηi hfi hX hs (fun h => absurd h hx₁2.ne)
      (fun h => absurd h hx₁2.ne)).const_mul (l₁ ^ d)⁻¹
    have h₂ := (hasDerivAt_measureReal_capCombo_gramPath hd3 (fun v => decide (∃ m, v m = true))
      hx₂0 (by linarith) hη hf hηi hfi hX hs (fun h => absurd h hx₂2.ne)
      (fun h => absurd h hx₂2.ne)).const_mul (l₂ ^ d)⁻¹
    simp only [hcos₁] at h₁
    simp only [hcos₂] at h₂
    refine ⟨_, ?_, h₁.sub h₂⟩
    have hA : ∀ (c S T : ℝ), (l₁ ^ d)⁻¹ * (c * S) - (l₂ ^ d)⁻¹ * (c * T) =
        c * ((l₁ ^ d)⁻¹ * S - (l₂ ^ d)⁻¹ * T) := fun c S T => by ring
    rw [hA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.2 (by have := kappa_pos (d + 2); positivity)) (Finset.sum_nonpos fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun j _ => ?_
    split_ifs with hij
    · rw [hA]
      refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg ?_ (Real.sqrt_nonneg _)) (sub_nonpos.2 ?_)
      · rw [Matrix.gram_apply, Matrix.gram_apply]; exact sub_nonneg.2 (hle i j hij.1)
      · have hne : X s j ≠ X s i := (gramPath_ne hη hf (Ioo_subset_Icc_self hs) hXs
          (hηi.ne hij.1.ne) (hfi.ne hij.1.ne)).symm
        have hg : |⟪X s i, X s j⟫| < 1 := abs_inner_lt_one_of_ne (hunit i) (hunit j) hne hij.2
        have hn : Module.finrank ℝ (wallDir (X s i) (X s j)) = d := by
          rw [finrank_wallDir (hunit i) (hunit j) hg, finrank_euclideanSpace_fin]; omega
        have hH := inv_pow_mul_integral_pairJump_le (fun v => decide (∃ m, v m = true)) hn
          (hΛle i j hij.1.ne) (x₁ := Real.arccos l₁) (x₂ := Real.arccos l₂)
          (by rw [hcos₁]; exact h0) (by rw [hcos₁, hcos₂]; exact h12)
        simpa only [hcos₁, hcos₂] using hH
    · simp
  have hanti : AntitoneOn (fun s => F (X s)) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont ?_ ?_
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, -, hD⟩ := hderiv s hs
      exact hD.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨D, hD0, hD⟩ := hderiv s hs
      rw [hD.deriv]; exact hD0
  have := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simpa only [hF, hX0, hX1] using this

/-! ### Inversion -/

variable {K : Submodule ℝ (E (d + 2))}

/-- **The interval form.** For `0 < a < b < 1`,
`∫_a^b (G_E − G_F)(u) u^{−d−1} du ≥ 0`: the path step at the lifted configurations, read through
`eq:cu-lift` at both ends. -/
theorem integral_Gcos_sub_nonneg (hd : 3 ≤ d) (hpd : p ≤ d + 2) (hK : Module.finrank ℝ K = d)
    (e : E d ≃ₗᵢ[ℝ] K) (η f : Fin p → E d) (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1)
    (hηi : Function.Injective η) (hfi : Function.Injective f)
    (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) : 0 ≤ ∫ t in a..b, (Gcos η t - Gcos f t) / t ^ (d + 1) := by
  have hd2 : 2 ≤ d := by omega
  have hB := lift_diff_le (by omega) hpd (fun i => liftPt e (η i)) (fun i => liftPt e (f i))
    (fun i => by rw [norm_liftPt, hη]) (fun i => by rw [norm_liftPt, hf])
    ((liftPt_injective e).comp hηi) ((liftPt_injective e).comp hfi)
    (fun i j hij => by rw [inner_liftPt, inner_liftPt]; exact hle i j hij) ha hab.le hb
  simp only [measureReal_iUnion_cap_lift hd2 hK e hη ha (hab.trans hb),
    measureReal_iUnion_cap_lift hd2 hK e hη (ha.trans hab) hb,
    measureReal_iUnion_cap_lift hd2 hK e hf ha (hab.trans hb),
    measureReal_iUnion_cap_lift hd2 hK e hf (ha.trans hab) hb] at hB
  have hsimp : ∀ I J : ℝ, (a ^ d)⁻¹ * (d * a ^ d * I) - (b ^ d)⁻¹ * (d * b ^ d * J) =
      d * (I - J) := fun I J => by
    have ha' : a ^ d ≠ 0 := pow_ne_zero _ ha.ne'
    have hb' : b ^ d ≠ 0 := pow_ne_zero _ (ha.trans hab).ne'
    field_simp
  rw [hsimp, hsimp] at hB
  have hI : ∀ Y : Fin p → E d, (∀ i, ‖Y i‖ = 1) → ∀ c c' : ℝ, a ≤ c → c ≤ c' → c' ≤ 1 →
      IntervalIntegrable (fun t => Gcos Y t / t ^ (d + 1)) volume c c' :=
    fun Y hY c c' hc hcc' hc' =>
      ((continuousOn_Gcos_div hd2 hY ha le_rfl).mono
        (Icc_subset_Icc hc hc')).intervalIntegrable_of_Icc hcc'
  have hsplit : ∀ Y : Fin p → E d, (∀ i, ‖Y i‖ = 1) →
      (∫ t in a..1, Gcos Y t / t ^ (d + 1)) - ∫ t in b..1, Gcos Y t / t ^ (d + 1) =
        ∫ t in a..b, Gcos Y t / t ^ (d + 1) := fun Y hY => by
    have h := intervalIntegral.integral_add_adjacent_intervals (hI Y hY a b le_rfl hab.le hb.le)
      (hI Y hY b 1 hab.le hb.le le_rfl)
    linarith
  rw [hsplit η hη, hsplit f hf] at hB
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hle' := le_of_mul_le_mul_left hB hd0
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub (hI η hη a b le_rfl hab.le hb.le)
    (hI f hf a b le_rfl hab.le hb.le)]
  exact sub_nonneg.2 hle'

/-- **`G_F ≤ G_E` on `(0, 1)` in the cap cosine.** If `G_E − G_F < 0` somewhere in `(0, 1)`,
it is negative on an interval by continuity, where the interval integral of the previous
lemma would be negative. -/
theorem Gcos_le_Gcos (hd : 3 ≤ d) (hpd : p ≤ d + 2) (hK : Module.finrank ℝ K = d)
    (e : E d ≃ₗᵢ[ℝ] K) (η f : Fin p → E d) (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1)
    (hηi : Function.Injective η) (hfi : Function.Injective f)
    (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Gcos f u ≤ Gcos η u := by
  have hd2 : 2 ≤ d := by omega
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hcont : ContinuousAt (fun t => Gcos η t - Gcos f t) u :=
    ((continuousOn_Gcos hd2 hη).sub (continuousOn_Gcos hd2 hf)).continuousAt
      (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2]))
  have h1 : ∀ᶠ t in 𝓝 u, Gcos η t - Gcos f t < 0 :=
    hcont.eventually (gt_mem_nhds (sub_neg.2 hlt))
  have h2 : ∀ᶠ t in 𝓝 u, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hu.1 hu.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have hdist : ∀ t ∈ Icc (u - ε / 2) (u + ε / 2), dist t u < ε := fun t ht => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hab : u - ε / 2 < u + ε / 2 := by linarith
  have ha0 : 0 < u - ε / 2 := (hball (hdist _ ⟨le_rfl, hab.le⟩)).2.1
  have hb1 : u + ε / 2 < 1 := (hball (hdist _ ⟨hab.le, le_rfl⟩)).2.2
  have hnn := integral_Gcos_sub_nonneg hd hpd hK e η f hη hf hηi hfi hle ha0 hab hb1
  have hpos : 0 < ∫ t in (u - ε / 2)..(u + ε / 2), -((Gcos η t - Gcos f t) / t ^ (d + 1)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) hab
    · refine ContinuousOn.intervalIntegrable_of_Icc hab.le ?_
      refine ((((continuousOn_Gcos hd2 hη).mono (Icc_subset_Icc (by linarith) hb1.le)).sub
        ((continuousOn_Gcos hd2 hf).mono (Icc_subset_Icc (by linarith) hb1.le))).div
        (continuousOn_id.pow _) fun t ht => pow_ne_zero _ (by linarith [ht.1] : t ≠ 0)).neg
    · have ht' := hball (hdist t (Ioo_subset_Icc_self ht))
      exact neg_pos.2 (div_neg_of_neg_of_pos ht'.1 (pow_pos ht'.2.1 _))
  rw [intervalIntegral.integral_neg] at hpos
  linarith

/-! ### `thm:csikos-union` on `[0, π/2]` -/

/-- `ℝ^{d+2}` has a `d`-dimensional subspace (the orthogonal complement of two coordinate
axes). -/
theorem exists_submodule_finrank_eq_self (d : ℕ) :
    ∃ K : Submodule ℝ (E (d + 2)), Module.finrank ℝ K = d := by
  refine ⟨wallDir (EuclideanSpace.single (0 : Fin (d + 2)) (1 : ℝ))
    (EuclideanSpace.single (1 : Fin (d + 2)) (1 : ℝ)), ?_⟩
  rw [finrank_wallDir (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left]),
    finrank_euclideanSpace_fin]
  omega

set_option linter.unusedVariables false in
/-- **`thm:csikos-union` on `[0, π/2]`**: "Let `1 ≤ p ≤ d + 2`, and let `E = (η_1, …, η_p)` and
`F = (f_1, …, f_p)` be `p`-tuples of pairwise distinct points of `S^{d−1}` with
`⟨f_i, f_j⟩ ≥ ⟨η_i, η_j⟩` for all `i < j`. Then `G_E(x) ≥ G_F(x)`", for every
`x ∈ [0, π/2]`. The statement is that of `lem:Cprime`'s union inequality with `p ≤ d + 2` in
place of `p ≤ d` and `x ≤ π/2` in place of `x ≤ π`; the hypothesis `1 ≤ p` is kept for that
reason (the inequality holds for `p = 0` as well). Radii `x ∈ (0, π/2)` are the inversion step
above; `x = 0` and `x = π/2` follow by continuity in `x`.
Paper: `ssec:app-union`. -/
theorem csikos_union_gram {d p : ℕ} (hd : 3 ≤ d) (hp : 1 ≤ p) (hpd : p ≤ d + 2)
    (η f : Fin p → E d) (hη : ∀ i, ‖η i‖ = 1) (hf : ∀ i, ‖f i‖ = 1)
    (hηi : Function.Injective η) (hfi : Function.Injective f)
    (hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    (omega d).real (⋃ i, cap (f i) x) ≤ (omega d).real (⋃ i, cap (η i) x) := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK⟩ := exists_submodule_finrank_eq_self d
  let e : E d ≃ₗᵢ[ℝ] K := ((stdOrthonormalBasis ℝ K).reindex (finCongr hK)).repr.symm
  have hmain : ∀ y ∈ Ioo (0 : ℝ) (π / 2),
      (omega d).real (⋃ i, cap (f i) y) ≤ (omega d).real (⋃ i, cap (η i) y) := by
    intro y hy
    have hc0 : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], hy.2⟩
    have hc1 : Real.cos y < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hy.2]) hy.1
    rw [← Gcos_cos_eq hf hy.1.le (by linarith [hy.2]),
      ← Gcos_cos_eq hη hy.1.le (by linarith [hy.2])]
    exact Gcos_le_Gcos hd hpd hK e η f hη hf hηi hfi hle ⟨hc0, hc1⟩
  have hcf : ContinuousOn (fun y => (omega d).real (⋃ i, cap (f i) y)) (Icc 0 (π / 2)) := by
    simpa only [capCombo_any_eq_iUnion] using
      (continuousOn_measureReal_capCombo_radius (by omega) (fun v => decide (∃ m, v m = true))
        hf).mono (Icc_subset_Icc le_rfl (by linarith))
  have hcη : ContinuousOn (fun y => (omega d).real (⋃ i, cap (η i) y)) (Icc 0 (π / 2)) := by
    simpa only [capCombo_any_eq_iUnion] using
      (continuousOn_measureReal_capCombo_radius (by omega) (fun v => decide (∃ m, v m = true))
        hη).mono (Icc_subset_Icc le_rfl (by linarith))
  exact le_on_Icc_of_le_on_Ioo_ne (a := 0) (b := π / 2) (c := π / 4) (by positivity)
    (by linarith) hcf hcη (fun y hy _ => hmain y hy) x ⟨hx0, hx⟩

end Sausage.Csikos
