import SausageLean.Small.K4PointLift
import SausageLean.Small.K4PointSlice
import SausageLean.Small.K4PointNode
import SausageLean.Small.K4Sound

/-!
# The k = 4 point value as Voronoi-slice integrals, and `PointLower` from the node facts

* `Mnear_two_eq_integral_psiTwo`: `𝔐(E, 2) = ∫ ψ_d(α_E) dω`.
* `integral_psiTwo_lift`: for a 4-tuple in the image of a linear isometry `J : E 4 → E d`, the integral
  over `S^{d−1}` equals `∫_{S³} Φ̃_d(max_i ⟨x, e_i⟩) dω₄` (`lem:R1-lift`, `integral_starProjection`).
* `integral_maxCos_eq_sum_slices`: on `S³`, `∫ f(max_i ⟨x, e_i⟩) dω₄ = Σ_i ∫_0^1 f(t) (2/π)√(1−t²) S_i(t) dt`
  for `f` vanishing on `(−∞, 0]` (Voronoi decomposition, geodesic polar coordinates about `e_i`, `t = cos r`).
* `Mnear_two_eq_slices`: the three together.
* `sliceS_monotoneOn`, `sliceS_nonneg`, `sliceS_le_one`: `S_i` is non-decreasing in `t` with values in
  `[0, 1]` (Theorem FW's `Ω` is non-increasing in the angle).
* `pointLower_of_slices`: `PointLower` of `K4Sound` from the node enclosures of `S_i` and the cell weights of
  `wK4 d`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4

/-- `𝔐(E, 2) = ∫ ψ_d(α_E) dω`: `Mnear`'s three terms under one integral (`θ(E)` is the integral of the
indicator of `α_E ≥ π/2`, and `ω` is a probability measure). -/
theorem Mnear_two_eq_integral_psiTwo {d : ℕ} (hd : 1 ≤ d) (D : Finset (E d)) :
    Mnear d D 2 = ∫ u, psiTwo d (alphaE D (u : E d)) ∂(omega d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : IsProbabilityMeasure (omega d) := omegaOf_isProbabilityMeasure
  have hw := integrable_wKernel D (show (0 : ℝ) ≤ 2 by norm_num)
  set S : Set (sphere (0 : E d) 1) := {u | π / 2 ≤ alphaE D (u : E d)} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_alphaE D)
  have hind : (fun u : sphere (0 : E d) 1 => if π / 2 ≤ alphaE D (u : E d) then (1 : ℝ) else 0) =
      S.indicator 1 := by
    funext u
    by_cases h : π / 2 ≤ alphaE D (u : E d)
    · simp [hSdef, Set.indicator, h]
    · simp [hSdef, Set.indicator, h]
  have hI : Integrable (fun u : sphere (0 : E d) 1 =>
      if π / 2 ≤ alphaE D (u : E d) then (1 : ℝ) else 0) (omega d) := by
    rw [hind]; exact (integrable_const (1 : ℝ)).indicator hS
  have h1 : Integrable (fun u : sphere (0 : E d) 1 => K d * wKernel d 2 (alphaE D (u : E d)) +
      (2 - K d) * (if π / 2 ≤ alphaE D (u : E d) then (1 : ℝ) else 0)) (omega d) :=
    (hw.const_mul _).add (hI.const_mul _)
  unfold psiTwo Mnear thetaCode
  rw [integral_sub h1 (integrable_const _),
    integral_add (hw.const_mul _) (hI.const_mul _), integral_const_mul, integral_const_mul, hind,
    integral_indicator_one hS, integral_const, probReal_univ, one_smul]

/-- `S_i` is non-decreasing in `t` (Theorem FW's `Ω` is non-increasing in the angle on `[0, π]`,
`Omega_antitoneOn`, and `arccos` is antitone). -/
theorem sliceS_monotoneOn (e : Fin 4 → E 4) (he : ∀ i, ‖e i‖ = 1) (i : Fin 4) :
    MonotoneOn (sliceS e i) (Icc (-1) 1) := by
  have hE : ∀ η ∈ Finset.univ.image e, ‖η‖ = 1 := by
    intro η hη
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
    exact he j
  have hanti := Omega_antitoneOn hE (Finset.mem_image_of_mem e (Finset.mem_univ i))
  intro s hs t ht hst
  exact hanti ⟨arccos_nonneg t, arccos_le_pi t⟩ ⟨arccos_nonneg s, arccos_le_pi s⟩
    (arccos_le_arccos hst)

theorem sliceS_nonneg (e : Fin 4 → E 4) (i : Fin 4) (t : ℝ) : 0 ≤ sliceS e i t :=
  Omega_nonneg _ _ _

theorem sliceS_le_one (e : Fin 4 → E 4) (he : ∀ i, ‖e i‖ = 1) (i : Fin 4) (t : ℝ) :
    sliceS e i t ≤ 1 :=
  Omega_le_one _ (he i) _

/-- `Φ̃_d(s) = 0` for `s ≤ 0`: every `arccos(s cos φ)` is at least `π/2` there. -/
theorem liftPsi_of_nonpos (d : ℕ) {s : ℝ} (hs : s ≤ 0) : liftPsi d s = 0 := by
  unfold liftPsi
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero,
    zero_div]
  intro φ hφ
  rw [uIcc_of_le (by positivity)] at hφ
  have hc : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have : π / 2 ≤ arccos (cos φ * s) := by
    rw [← arccos_zero]
    exact arccos_le_arccos (mul_nonpos_of_nonneg_of_nonpos hc hs)
  simp [psiTwo_of_half_pi_le this]

/-- The weight `cos³φ sin^{d−5}φ` is nonnegative on `[0, π/2]`. -/
private theorem weight_nonneg (d : ℕ) {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) (π / 2)) :
    0 ≤ cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1) :=
  mul_nonneg (pow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2⟩) _)
    (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, pi_pos])) _)

/-- `|Φ̃_d| ≤ 2·√2^d + 4` (an average of `ψ_d`, `abs_psiTwo_le`). -/
theorem abs_liftPsi_le {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : |liftPsi d s| ≤ 2 * √2 ^ d + 4 := by
  have hB := projConst_pos 4 d
  set M := 2 * √2 ^ d + 4
  have hcont : Continuous fun φ : ℝ => cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1) :=
    (continuous_cos.pow _).mul (continuous_sin.pow _)
  have hmeas : Measurable fun φ : ℝ => psiTwo d (arccos (cos φ * s)) *
      (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1)) :=
    ((measurable_psiTwo d).comp (continuous_arccos.comp (continuous_cos.mul continuous_const)).measurable).mul
      hcont.measurable
  have hle : |∫ φ in (0 : ℝ)..(π / 2), psiTwo d (arccos (cos φ * s)) *
      (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1))| ≤
      ∫ φ in (0 : ℝ)..(π / 2), M * (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    refine intervalIntegral.integral_mono_on (by positivity) ?_
      ((continuous_const.mul hcont).intervalIntegrable 0 (π / 2)) ?_
    · refine (hcont.intervalIntegrable 0 (π / 2)).const_mul M |>.mono_fun ?_ ?_
      · exact hmeas.abs.aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun φ hφ => ?_)
        have hφ' : φ ∈ Icc (0 : ℝ) (π / 2) := by
          rw [uIoc_of_le (by positivity)] at hφ; exact ⟨hφ.1.le, hφ.2⟩
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (weight_nonneg d hφ'),
          abs_mul, abs_of_nonneg (weight_nonneg d hφ')]
        exact mul_le_mul_of_nonneg_right ((abs_psiTwo_le hd (arccos_nonneg _)).trans
          (le_abs_self M)) (weight_nonneg d hφ')
    · intro φ hφ
      rw [abs_mul, abs_of_nonneg (weight_nonneg d hφ)]
      exact mul_le_mul_of_nonneg_right (abs_psiTwo_le hd (arccos_nonneg _)) (weight_nonneg d hφ)
  rw [intervalIntegral.integral_const_mul] at hle
  unfold liftPsi
  rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
  exact hle.trans_eq (by rw [projConst])

theorem measurable_liftPsi (d : ℕ) : Measurable (liftPsi d) := by
  have hF : StronglyMeasurable (Function.uncurry fun (s φ : ℝ) =>
      psiTwo d (arccos (cos φ * s)) * (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1))) :=
    (((measurable_psiTwo d).comp (continuous_arccos.comp
      ((continuous_cos.comp continuous_snd).mul continuous_fst)).measurable).mul
      (((continuous_cos.comp continuous_snd).pow _).mul
        ((continuous_sin.comp continuous_snd).pow _)).measurable).stronglyMeasurable
  have h : StronglyMeasurable fun s : ℝ => ∫ φ in Ioc 0 (π / 2),
      psiTwo d (arccos (cos φ * s)) * (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1)) :=
    hF.integral_prod_right' (ν := volume.restrict (Ioc 0 (π / 2)))
  have he : liftPsi d = fun s => (∫ φ in Ioc 0 (π / 2),
      psiTwo d (arccos (cos φ * s)) * (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1))) / projConst 4 d := by
    funext s
    unfold liftPsi
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ π / 2 by positivity)]
  rw [he]
  exact h.measurable.div_const _

theorem intervalIntegrable_wK4 {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    IntervalIntegrable (wK4 d) volume a b := by
  have hm : Measurable (wK4 d) :=
    (measurable_liftPsi d).mul (measurable_const.mul (continuous_sqrt.comp
      (continuous_const.sub (continuous_pow 2))).measurable)
  refine (intervalIntegrable_const (c := (2 * √2 ^ d + 4) * (2 / π))).mono_fun
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have hs0 : 0 ≤ √(1 - t ^ 2) := sqrt_nonneg _
  have hs1 : √(1 - t ^ 2) ≤ 1 := sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
  have hp : 0 < 2 / π := by positivity
  have hM0 : 0 ≤ 2 * √2 ^ d + 4 := by have := pow_nonneg (sqrt_nonneg (2 : ℝ)) d; positivity
  dsimp only
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hM0 hp.le), wK4, abs_mul, abs_of_nonneg (mul_nonneg hp.le hs0)]
  calc |liftPsi d t| * (2 / π * √(1 - t ^ 2)) ≤ (2 * √2 ^ d + 4) * (2 / π * 1) :=
        mul_le_mul (abs_liftPsi_le hd t) (mul_le_mul_of_nonneg_left hs1 hp.le)
          (mul_nonneg hp.le hs0) hM0
    _ = _ := by ring

/-- **The Voronoi-slice identity**: `𝔐(J ∘ e, 2) = Σ_i ∫_0^1 w_d(t) S_i(t) dt`. -/
theorem Mnear_two_eq_slices {d : ℕ} (hd : 5 ≤ d) (J : E 4 →ₗᵢ[ℝ] E d) (e : Fin 4 → E 4)
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) :
    Mnear d (Finset.univ.image (J ∘ e)) 2 = ∑ i, ∫ t in (0 : ℝ)..1, wK4 d t * sliceS e i t := by
  rw [Mnear_two_eq_integral_psiTwo (by omega), integral_psiTwo_lift hd J e he,
    integral_maxCos_eq_sum_slices e he hinj (measurable_liftPsi d) (abs_liftPsi_le (by omega))
      (fun s hs => liftPsi_of_nonpos d hs)]
  rfl

/-- **`PointLower` from the Voronoi-slice form**: node enclosures of `S_i(τ_a)` on a grid from `0` to `1`
and lower ends of the cell integrals of `max(w_d, 0)` and `min(w_d, 0)`. -/
theorem pointLower_of_slices {p d : ℕ} (hd : 5 ≤ d) (J : E 4 →ₗᵢ[ℝ] E d) (e : Fin 4 → E 4)
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {claims : Four (List (Int × Int))}
    {Wp Wm : List (Int × Int)} (τ : ℕ → ℝ) (hτ : Monotone τ) (n : ℕ) (hτ0 : τ 0 = 0) (hτn : τ n = 1)
    (hn : ∀ i, (claims.get i).length = n)
    (hclaim : ∀ (i : Fin 4) (a : ℕ) (c : Int × Int), (claims.get i)[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ sliceS e i (τ a) ∧ sliceS e i (τ a) ≤ (c.2 : ℝ) / 2 ^ p)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (wK4 d t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (wK4 d t) 0) :
    PointLower p d (J ∘ e) claims Wp Wm := by
  have hI : Icc (τ 0) (τ n) ⊆ Icc (-1) 1 := by
    rw [hτ0, hτn]; exact Icc_subset_Icc (by norm_num) le_rfl
  refine pointLower_of_integral τ hτ (wK4 d) (sliceS e) n hn (intervalIntegrable_wK4 (by omega) _ _)
    (fun i => (sliceS_monotoneOn e he i).mono hI) (fun i t _ => sliceS_nonneg e i t)
    (fun i t _ => sliceS_le_one e he i t) hclaim hWp hWm ?_
  rw [hτ0, hτn, Mnear_two_eq_slices hd J e he hinj]

/-! ### The cell weights: lower ends of `∫ max(w, 0)` and `∫ min(w, 0)` from integrals of `w`

`pointLower_of_slices` needs, per cell `[τ_a, τ_{a+1}]`, lower ends of `∫ max(w_d, 0)` and of
`∫ min(w_d, 0)`. A certificate of the weight encloses integrals of `w_d` itself, on pieces where its sign
is known. `max(w, 0) ≥ w` and `≥ 0` everywhere, so `∫ max(w, 0)` over a cell is at least `∫ w` over ANY
sub-interval (`le_integral_max_of_sub`); `min(w, 0)` is `w` where `w ≤ 0`, `0` where `w ≥ 0`, and at
least `−M` where `|w| ≤ M`, so for a cell `[a, b]` split at `a ≤ c₁ ≤ c₂ ≤ b` with `w ≤ 0` on
`[a, c₁]`, `|w| ≤ M` on `[c₁, c₂]` and `w ≥ 0` on `[c₂, b]` (a sign change enclosed in `[c₁, c₂]`),
`∫ min(w, 0) ≥ ∫_a^{c₁} w − M (c₂ − c₁)` (`integral_min_ge_of_split`; the mirror case swaps the roles of
the two ends). A merged cell is a union of master cells (`le_integral_of_cells`). -/

theorem le_integral_max_of_sub {w : ℝ → ℝ} {a b c c' : ℝ} (hac : a ≤ c) (hcc : c ≤ c') (hcb : c' ≤ b)
    (hw : IntervalIntegrable w volume a b) :
    ∫ t in c..c', w t ≤ ∫ t in a..b, max (w t) 0 := by
  have hab : a ≤ b := hac.trans (hcc.trans hcb)
  have hp : IntervalIntegrable (fun t => max (w t) 0) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hw ⊢; exact hw.pos_part
  have hsub : ∀ {x y}, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable (fun t => max (w t) 0) volume x y :=
    fun hx hxy hy => hp.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have hwc : IntervalIntegrable w volume c c' :=
    hw.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hcc]; exact Icc_subset_Icc hac hcb)
  have h1 : ∫ t in c..c', w t ≤ ∫ t in c..c', max (w t) 0 :=
    intervalIntegral.integral_mono_on hcc hwc (hsub hac hcc hcb) fun t _ => le_max_left _ _
  have h0 : ∀ {x y}, a ≤ x → x ≤ y → y ≤ b → 0 ≤ ∫ t in x..y, max (w t) 0 :=
    fun _ hxy _ => intervalIntegral.integral_nonneg hxy fun t _ => le_max_right _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hac (hcc.trans hcb))
      (hsub hac (hcc.trans hcb) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub hac hcc hcb) (hsub (hac.trans hcc) hcb le_rfl)]
  linarith [h0 le_rfl hac (hcc.trans hcb), h0 (hac.trans hcc) hcb le_rfl]

theorem integral_min_ge_of_split {w : ℝ → ℝ} {a b c₁ c₂ M : ℝ} (hac : a ≤ c₁) (hcc : c₁ ≤ c₂)
    (hcb : c₂ ≤ b) (hM0 : 0 ≤ M) (hw : IntervalIntegrable w volume a b)
    (hneg : ∀ t ∈ Icc a c₁, w t ≤ 0)
    (hmid : ∀ t ∈ Icc c₁ c₂, -M ≤ w t) (hpos : ∀ t ∈ Icc c₂ b, 0 ≤ w t) :
    (∫ t in a..c₁, w t) - M * (c₂ - c₁) ≤ ∫ t in a..b, min (w t) 0 := by
  have hab : a ≤ b := hac.trans (hcc.trans hcb)
  have hm : IntervalIntegrable (fun t => min (w t) 0) volume a b := by
    have : (fun t => min (w t) 0) = fun t => w t - max (w t) 0 := by
      funext t; rcases le_total (w t) 0 with h | h <;> simp [h]
    rw [this]
    refine hw.sub ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hw ⊢; exact hw.pos_part
  have hsub : ∀ {x y}, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable (fun t => min (w t) 0) volume x y :=
    fun hx hxy hy => hm.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have e1 : ∫ t in a..c₁, min (w t) 0 = ∫ t in a..c₁, w t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hac] at ht; exact min_eq_left (hneg t ht)
  have e3 : ∫ t in c₂..b, min (w t) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hcb] at ht; exact min_eq_right (hpos t ht)
  have e2 : -M * (c₂ - c₁) ≤ ∫ t in c₁..c₂, min (w t) 0 := by
    have := intervalIntegral.integral_mono_on hcc (intervalIntegrable_const (c := -M))
      (hsub hac hcc hcb) fun t ht => le_min (hmid t ht) (neg_nonpos.2 hM0)
    simpa [intervalIntegral.integral_const, mul_comm] using this
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub le_rfl hac (hcc.trans hcb))
      (hsub hac (hcc.trans hcb) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub hac hcc hcb) (hsub (hac.trans hcc) hcb le_rfl),
    e1, e3]
  linarith

/-- A merged cell `[σ m, σ m']` is the union of the master cells `[σ k, σ (k + 1)]`, so lower ends of
the master cells' integrals add to a lower end of the merged cell's. -/
theorem le_integral_of_cells {f : ℝ → ℝ} (σ : ℕ → ℝ) (m m' : ℕ) (hmm : m ≤ m')
    (hf : ∀ k, m ≤ k → k < m' → IntervalIntegrable f volume (σ k) (σ (k + 1))) (lo : ℕ → ℝ)
    (hlo : ∀ k, m ≤ k → k < m' → lo k ≤ ∫ t in σ k..σ (k + 1), f t) :
    ∑ k ∈ Finset.Ico m m', lo k ≤ ∫ t in σ m..σ m', f t := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hmm fun k hk => hf k hk.1 hk.2]
  exact Finset.sum_le_sum fun k hk => by
    rw [Finset.mem_Ico] at hk; exact hlo k hk.1 hk.2

end Sausage.Small.K4
