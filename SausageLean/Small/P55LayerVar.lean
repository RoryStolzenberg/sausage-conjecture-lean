import SausageLean.Small.P55LayerVarDeriv
import SausageLean.Small.P55LayerVarWall

/-!
# `lem:layer-box`: `LayerBoxPsi` and `XiBox` as theorems

`P55Defs` states the box inequalities of `lem:layer-box` for `𝔑` (`PsiB`, table form
`it:lb-table`) and `Ξ` (`Xi2`, box form `it:lb-box`) as the hypotheses `LayerBoxPsi` and `XiBox`
of the `(5,5)` certificate. This module proves them (`layerBoxPsi_holds`, `xiBox_holds`) from the
first-variation formula `cor:first-variation` along the Gram path of `lem:layer-var`:

* the functional in the parts form of `lem:layer-id` `it:li-parts` (`PsiB_eq_parts`,
  `Xi2_eq_parts`) is differentiated along the path (`hasDerivAt_phiParts_path`);
* on every wall the layer combination of the labels `Δ_{ii'}(layer j)` is a kernel of
  `eq:layer-rate` (`J^𝔑` = `kernPsiB`, `J^Ξ` = `kernXi`), by `lem:wall-parts` (`wall_integral_two`,
  `wall_integral_one`), so the derivative is `Σ_q γ_q′ R_q` with `R_q = rateB`/`rateXi` at the
  configuration of the path (`it:lv-rate`);
* (H3) holds on `[0, 1)` (`GP3_of_gramSeg`), so the rate hypothesis applies at every interior
  point, and the charge lemma (`charge_le`) integrates `R_q ≥ c(γ_q)`, resp. `R_q ≥ r_q`.
-/

open MeasureTheory Set InnerProductGeometry Filter
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Csikos Sausage.Small.K4

/-! ### Triples, pairs and counts -/

/-- (H3) gives the independence of any three distinct points. -/
theorem linearIndependent_of_GP3 {d k : ℕ} {Y : Fin k → E d} (h : GP3 Y) {p q r : Fin k}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : LinearIndependent ℝ ![Y p, Y q, Y r] := by
  have h3 := indep3_of_sorted h hpq hpr hqr
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := h3 (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
  intro i
  fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

theorem pair_distinct (q : Fin 6) :
    pairI q ≠ pairJ q ∧ pairI q ≠ pairK q ∧ pairI q ≠ pairL q ∧ pairJ q ≠ pairK q ∧
      pairJ q ≠ pairL q ∧ pairK q ≠ pairL q := by
  revert q; decide

theorem tri_distinct (q : Fin 3) : tri1 q ≠ tri2 q ∧ tri1 q ≠ tri3 q ∧ tri2 q ≠ tri3 q := by
  revert q; decide

/-- The index of the pair `i < i'` of a 4-tuple. -/
def pairIdx4 (i i' : Fin 4) : Fin 6 :=
  if i = 0 then (if i' = 1 then 0 else if i' = 2 then 1 else 2)
  else if i = 1 then (if i' = 2 then 3 else 4) else 5

theorem pairIdx4_spec {i i' : Fin 4} (h : i < i') :
    pairI (pairIdx4 i i') = i ∧ pairJ (pairIdx4 i i') = i' := by
  revert i i'; decide

theorem pairIdx4_pair (q : Fin 6) : pairIdx4 (pairI q) (pairJ q) = q := by
  revert q; decide

/-- The index of the pair `i < i'` of a 3-tuple. -/
def pairIdx3 (i i' : Fin 3) : Fin 3 := if i = 0 then (if i' = 1 then 0 else 1) else 2

theorem pairIdx3_spec {i i' : Fin 3} (h : i < i') :
    tri1 (pairIdx3 i i') = i ∧ tri2 (pairIdx3 i i') = i' := by
  revert i i'; decide

theorem pairIdx3_pair (q : Fin 3) : pairIdx3 (tri1 q) (tri2 q) = q := by
  revert q; decide

theorem sum_lt_pairs_four (g : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ i', (if i < i' then g i i' else 0) = ∑ q : Fin 6, g (pairI q) (pairJ q) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six]
  change (0 + g 0 1 + g 0 2 + g 0 3) + (0 + 0 + g 1 2 + g 1 3) + (0 + 0 + 0 + g 2 3) +
    (0 + 0 + 0 + 0) = g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3
  ring

theorem sum_lt_pairs_three (g : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ i', (if i < i' then g i i' else 0) = ∑ q : Fin 3, g (tri1 q) (tri2 q) := by
  simp only [Fin.sum_univ_three]
  change (0 + g 0 1 + g 0 2) + (0 + 0 + g 1 2) + (0 + 0 + 0) = g 0 1 + g 0 2 + g 1 2
  ring

theorem card_others_four (q : Fin 6) (v : Fin 4 → Bool) :
    (Finset.univ.filter fun m => m ≠ pairI q ∧ m ≠ pairJ q ∧ v m = true).card =
      (if v (pairK q) then 1 else 0) + (if v (pairL q) then 1 else 0) := by
  revert q v; decide

theorem card_others_three (q : Fin 3) (v : Fin 3 → Bool) :
    (Finset.univ.filter fun m => m ≠ tri1 q ∧ m ≠ tri2 q ∧ v m = true).card =
      (if v (tri3 q) then 1 else 0) := by
  revert q v; decide

/-! ### The layer labels on a wall (`cor:first-variation` `it:fvc-table`) -/

/-- The label of the layer `j` at a point lying in exactly `n` of the other half-spaces:
`1[n = j − 2] − 1[n = j − 1]`. -/
def layF (j n : ℕ) : ℝ := (if n + 2 = j then 1 else 0) - (if n + 1 = j then 1 else 0)

theorem pairJump_layer_four (Y : Fin 4 → E 5) (x : ℝ) (q : Fin 6) (j : ℕ) (u : E 5) :
    pairJump (layerΛ j) Y x (pairI q) (pairJ q) u =
      layF j ((if decide (Real.cos x ≤ ⟪u, Y (pairK q)⟫) then 1 else 0) +
        (if decide (Real.cos x ≤ ⟪u, Y (pairL q)⟫) then 1 else 0)) := by
  unfold pairJump layerΛ
  rw [secondDiff_layer (pair_distinct q).1, card_others_four]
  rfl

theorem pairJump_layer_three (Y : Fin 3 → E 5) (x : ℝ) (q : Fin 3) (j : ℕ) (u : E 5) :
    pairJump (layerΛ j) Y x (tri1 q) (tri2 q) u =
      layF j (if decide (Real.cos x ≤ ⟪u, Y (tri3 q)⟫) then 1 else 0) := by
  unfold pairJump layerΛ
  rw [secondDiff_layer (tri_distinct q).1, card_others_three]
  rfl

/-! ### The kernels of `eq:layer-rate` -/

/-- `𝔑`'s kernel on pair `q` of a 4-tuple at radius `x`: the integrand of `rateB`. -/
def lamPsi (Y : Fin 4 → E 5) (q : Fin 6) (x : ℝ) : ℝ :=
  kernPsiB x (vol3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x))
    (cap3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
        (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x) +
      cap3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
        (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x))
    (v2part (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
      (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x)
      (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x)
      (Real.arccos (wallCos (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) (Y (pairL q)))))

theorem rateB_eq (Y : Fin 4 → E 5) (q : Fin 6) :
    rateB Y q = rateOf (lamPsi Y q (π / 2)) (lamPsi Y q) := rfl

/-- `Ξ`'s kernel on pair `q` of a 3-tuple at radius `x` (on `(0, π/2)`): `lamXi` at the pair's
wall parameters. -/
def kerXi3 (Y : Fin 3 → E 5) (q : Fin 3) (x : ℝ) : ℝ :=
  lamXi ⟪Y (tri1 q), Y (tri2 q)⟫ (wallTau (Y (tri1 q)) (Y (tri2 q)) (Y (tri3 q))) x

theorem rateXi_eq (Y : Fin 3 → E 5) (q : Fin 3) :
    rateXi Y q = rateOf (kernXiEnd (vol3 1) (cap3 1 0)) (kerXi3 Y q) := rfl

theorem wallRho_half_pi (g : ℝ) : wallRho g (π / 2) = 1 := by
  simp [wallRho, Real.cos_pi_div_two]

/-! ### The kernels are the layer combinations of the wall integrals (`lem:wall-parts`) -/

theorem layer_kernel_four {Y : Fin 4 → E 5} (hY : ∀ i, ‖Y i‖ = 1) (hGP : GP3 Y) (q : Fin 6)
    (x : ℝ) :
    ∑ j ∈ Finset.range (4 + 1), coefPsi j x * wallW Y j x (pairI q) (pairJ q) =
      -lamPsi Y q x := by
  obtain ⟨hIJ, hIK, hIL, hJK, hJL, hKL⟩ := pair_distinct q
  have hW : ∀ j, wallW Y j x (pairI q) (pairJ q) =
      layF j 0 * (vol3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x) -
          cap3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x) -
          cap3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x) +
          v2part (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x)
            (Real.arccos (wallCos (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) (Y (pairL q))))) +
        layF j 1 * (cap3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x) -
          v2part (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x)
            (Real.arccos (wallCos (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) (Y (pairL q))))) +
        layF j 1 * (cap3 (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x) -
          v2part (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x)
            (Real.arccos (wallCos (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) (Y (pairL q))))) +
        layF j 2 * v2part (wallRho ⟪Y (pairI q), Y (pairJ q)⟫ x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x)
            (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x)
            (Real.arccos (wallCos (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) (Y (pairL q)))) := by
    intro j
    unfold wallW
    rw [show pairJump (layerΛ j) Y x (pairI q) (pairJ q) = _ from
      funext (pairJump_layer_four Y x q j)]
    rw [wall_integral_two (hY _) (hY _) (hY _) (hY _)
      (linearIndependent_of_GP3 hGP hIJ hIK hJK) (linearIndependent_of_GP3 hGP hIJ hIL hJL) x
      (fun b b' => layF j ((if b then 1 else 0) + (if b' then 1 else 0)))]
    simp
  simp only [hW, Finset.sum_range_succ, Finset.sum_range_zero, layF, coefPsi, lamPsi, kernPsiB]
  norm_num
  split_ifs <;> ring

theorem layer_kernel_three {Y : Fin 3 → E 5} (hY : ∀ i, ‖Y i‖ = 1) (hGP : GP3 Y) (q : Fin 3)
    (coef : ℕ → ℝ) (x : ℝ) :
    ∑ j ∈ Finset.range (3 + 1), coef j * wallW Y j x (tri1 q) (tri2 q) =
      coef 2 * (vol3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x) -
          2 * cap3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x)
            (wallTau (Y (tri1 q)) (Y (tri2 q)) (Y (tri3 q)) * Real.cos x)) +
        coef 3 * cap3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x)
            (wallTau (Y (tri1 q)) (Y (tri2 q)) (Y (tri3 q)) * Real.cos x) -
        coef 1 * (vol3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x) -
          cap3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x)
            (wallTau (Y (tri1 q)) (Y (tri2 q)) (Y (tri3 q)) * Real.cos x)) := by
  obtain ⟨h12, h13, h23⟩ := tri_distinct q
  have hW : ∀ j, wallW Y j x (tri1 q) (tri2 q) =
      layF j 0 * (vol3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x) -
          cap3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x)
            (wallTau (Y (tri1 q)) (Y (tri2 q)) (Y (tri3 q)) * Real.cos x)) +
        layF j 1 * cap3 (wallRho ⟪Y (tri1 q), Y (tri2 q)⟫ x)
            (wallTau (Y (tri1 q)) (Y (tri2 q)) (Y (tri3 q)) * Real.cos x) := by
    intro j
    unfold wallW
    rw [show pairJump (layerΛ j) Y x (tri1 q) (tri2 q) = _ from
      funext (pairJump_layer_three Y x q j)]
    rw [wall_integral_one (hY _) (hY _) (hY _) (linearIndependent_of_GP3 hGP h12 h13 h23) x
      (fun b => layF j (if b then 1 else 0))]
    simp
  simp only [hW, Finset.sum_range_succ, Finset.sum_range_zero, layF]
  norm_num
  ring

/-! ### Measurability and bounds of the kernels -/

theorem continuous_wallRho (g : ℝ) : Continuous (wallRho g) := by
  unfold wallRho; fun_prop

theorem wallRho_le_one {g : ℝ} (hg : -1 ≤ g) (x : ℝ) : wallRho g x ≤ 1 := by
  unfold wallRho
  refine Real.sqrt_le_one.2 ?_
  have : 0 ≤ 2 * Real.cos x ^ 2 / (1 + g) := div_nonneg (by positivity) (by linarith)
  linarith

theorem vol3_le_vol3 {ρ ρ' : ℝ} (h : ρ ≤ ρ') : vol3 ρ ≤ vol3 ρ' :=
  ENNReal.toReal_mono measure_closedBall_lt_top.ne
    (measure_mono (Metric.closedBall_subset_closedBall h))

theorem cap3_le_vol3 (ρ t : ℝ) : cap3 ρ t ≤ vol3 ρ :=
  ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono inter_subset_left)

theorem v2part_le_vol3 (ρ t t' θ : ℝ) : v2part ρ t t' θ ≤ vol3 ρ :=
  ENNReal.toReal_mono measure_closedBall_lt_top.ne
    (measure_mono (inter_subset_left.trans inter_subset_left))

theorem vol3_bound_nonneg : (0 : ℝ) ≤ 10 * vol3 1 := mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem measurable_lamPsi (Y : Fin 4 → E 5) (q : Fin 6) : Measurable (lamPsi Y q) := by
  set g := ⟪Y (pairI q), Y (pairJ q)⟫
  have hρ := continuous_wallRho g
  have hρ0 : ∀ x, 0 ≤ wallRho g x := fun x => Real.sqrt_nonneg _
  have hV : (fun x => vol3 (wallRho g x)) = fun x => capF (wallRho g x) (-wallRho g x) :=
    funext fun x => vol3_eq (hρ0 x)
  have hC : ∀ τ : ℝ, (fun x => cap3 (wallRho g x) (τ * Real.cos x)) =
      fun x => capF (wallRho g x) (τ * Real.cos x) := fun τ => funext fun x => cap3_eq (hρ0 x) _
  have mV : Measurable fun x => vol3 (wallRho g x) := by
    rw [hV]; exact (continuous_capF.comp (hρ.prodMk hρ.neg)).measurable
  have mC : ∀ τ : ℝ, Measurable fun x => cap3 (wallRho g x) (τ * Real.cos x) := fun τ => by
    rw [hC τ]; exact (continuous_capF.comp (hρ.prodMk (by fun_prop))).measurable
  have mW := measurable_v2part_comp (r := wallRho g)
    (a := fun x => wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x)
    (b := fun x => wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x)
    hρ.measurable (by fun_prop) (by fun_prop)
    (Real.arccos (wallCos (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) (Y (pairL q))))
  unfold lamPsi kernPsiB
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ?_ ?_ <;>
  · have mA := (mC (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)))).add
      (mC (wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q))))
    fun_prop

theorem abs_lamPsi_le {Y : Fin 4 → E 5} (hY : ∀ i, ‖Y i‖ = 1) (q : Fin 6) (x : ℝ) :
    |lamPsi Y q x| ≤ 10 * vol3 1 := by
  set g := ⟪Y (pairI q), Y (pairJ q)⟫
  have hg : -1 ≤ g := by
    have := abs_real_inner_le_norm (Y (pairI q)) (Y (pairJ q))
    rw [hY, hY, one_mul] at this
    exact (abs_le.1 this).1
  set ρ := wallRho g x
  have hV : vol3 ρ ≤ vol3 1 := vol3_le_vol3 (wallRho_le_one hg x)
  have hV0 : 0 ≤ vol3 ρ := ENNReal.toReal_nonneg
  set tK := wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) * Real.cos x
  set tL := wallTau (Y (pairI q)) (Y (pairJ q)) (Y (pairL q)) * Real.cos x
  set θ := Real.arccos (wallCos (Y (pairI q)) (Y (pairJ q)) (Y (pairK q)) (Y (pairL q)))
  have h1 := cap3_le_vol3 ρ tK
  have h2 := cap3_le_vol3 ρ tL
  have h3 := v2part_le_vol3 ρ tK tL θ
  have h1' : 0 ≤ cap3 ρ tK := ENNReal.toReal_nonneg
  have h2' : 0 ≤ cap3 ρ tL := ENNReal.toReal_nonneg
  have h3' : 0 ≤ v2part ρ tK tL θ := ENNReal.toReal_nonneg
  unfold lamPsi kernPsiB
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem abs_kerXi3_le {Y : Fin 3 → E 5} (hY : ∀ i, ‖Y i‖ = 1) (q : Fin 3) (x : ℝ) :
    |kerXi3 Y q x| ≤ 10 * vol3 1 := by
  set g := ⟪Y (tri1 q), Y (tri2 q)⟫
  have hg : -1 ≤ g := by
    have := abs_real_inner_le_norm (Y (tri1 q)) (Y (tri2 q))
    rw [hY, hY, one_mul] at this
    exact (abs_le.1 this).1
  set ρ := wallRho g x
  have hV : vol3 ρ ≤ vol3 1 := vol3_le_vol3 (wallRho_le_one hg x)
  have hV0 : 0 ≤ vol3 ρ := ENNReal.toReal_nonneg
  set t := wallTau (Y (tri1 q)) (Y (tri2 q)) (Y (tri3 q)) * Real.cos x
  have h1 := cap3_le_vol3 ρ t
  have h1' : 0 ≤ cap3 ρ t := ENNReal.toReal_nonneg
  unfold kerXi3 lamXi kernXi
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem measurable_coefPsi (j : ℕ) : Measurable (coefPsi j) := by
  unfold coefPsi
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const
  · exact measurable_const

theorem abs_coefPsi_le (j : ℕ) (x : ℝ) : |coefPsi j x| ≤ 1 := by
  unfold coefPsi; split_ifs <;> norm_num

theorem measurable_coefXi (j : ℕ) : Measurable (coefXi j) := by
  unfold coefXi
  split_ifs
  · exact measurable_const
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const)
  · exact measurable_const

theorem abs_coefXi_le (j : ℕ) (x : ℝ) : |coefXi j x| ≤ 1 := by
  unfold coefXi; split_ifs <;> norm_num

/-! ### Pairs of an (H3) tuple -/

theorem abs_inner_lt_one_of_GP3 {k : ℕ} {Y : Fin k → E 5} (hY : ∀ i, ‖Y i‖ = 1) (hGP : GP3 Y)
    {a b : Fin k} (hab : a ≠ b) (hc : ∃ c, c ≠ a ∧ c ≠ b) : |⟪Y a, Y b⟫| < 1 := by
  obtain ⟨c, hca, hcb⟩ := hc
  exact abs_inner_lt_one_of_li (hY a) (hY b)
    (linearIndependent_of_GP3 hGP hab (Ne.symm hca) (Ne.symm hcb))

theorem ne_neg_of_abs_inner_lt_one {u v : E 5} (hu : ‖u‖ = 1) (h : |⟪u, v⟫| < 1) : u ≠ -v := by
  intro huv
  have : ⟪u, v⟫ = -1 := by
    have hv : v = -u := by rw [huv, neg_neg]
    rw [hv, inner_neg_right, real_inner_self_eq_norm_sq, hu]; norm_num
  rw [this] at h
  norm_num at h

theorem ne_of_abs_inner_lt_one {u v : E 5} (hu : ‖u‖ = 1) (h : |⟪u, v⟫| < 1) : u ≠ v := by
  intro huv
  rw [huv, real_inner_self_eq_norm_sq, ← huv, hu] at h
  norm_num at h

theorem exists_third_four (a b : Fin 4) : ∃ c, c ≠ a ∧ c ≠ b := by
  revert a b; decide

theorem exists_third_three (a b : Fin 3) : ∃ c, c ≠ a ∧ c ≠ b := by
  revert a b; decide

theorem neg_one_le_inner {u v : E 5} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ ⟪u, v⟫ := by
  have := abs_real_inner_le_norm u v
  rw [hu, hv, one_mul] at this
  exact (abs_le.1 this).1

theorem angle_eq_arccos_of_unit {u v : E 5} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    angle u v = Real.arccos ⟪u, v⟫ := by
  rw [angle, hu, hv, mul_one, div_one]

/-! ### `lem:layer-box` `it:lb-table` for `𝔑`: `LayerBoxPsi` -/

/-- **`LayerBoxPsi gmin c` holds for every angle floor and every table** (`lem:layer-box`
`it:lb-table` for `𝔑`, `k = 4`, `d = 5`). -/
theorem layerBoxPsi_holds (gmin : ℝ) (c : ℝ → ℝ) : LayerBoxPsi gmin c := by
  intro hcm hcbb hTV e f he hf hinj hGP hang hle
  classical
  obtain ⟨m₀, hm₀⟩ := hcbb
  have hcm₀ : ∀ y, m₀ ≤ c y := fun y => hm₀ ⟨y, rfl⟩
  obtain ⟨X, hX0, hX1, hX⟩ := exists_gramPath f e (by simp)
  have hpair : ∀ i i' : Fin 4, i ≠ i' → |⟪f i, f i'⟫| < 1 := fun i i' h =>
    abs_inner_lt_one_of_GP3 hf hGP h (exists_third_four i i')
  have hinjf : Function.Injective f := by
    intro i i' h
    by_contra hne
    exact ne_of_abs_inner_lt_one (hf i) (hpair i i' hne) h
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ‖X s i‖ = 1 := fun s hs =>
    norm_eq_one_of_gram_eq_gramSeg hf he (hX s hs)
  have hGPs : ∀ s ∈ Ioo (0 : ℝ) 1, GP3 (X s) := fun s hs =>
    GP3_of_gramSeg hs.1.le hs.2 (hX s (Ioo_subset_Icc_self hs)) hGP
  have hanti : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i i', i ≠ i' → X s i ≠ -X s i' := fun s hs i i' h =>
    ne_neg_of_abs_inner_lt_one (hunit s (Ioo_subset_Icc_self hs) i)
      (abs_inner_lt_one_of_GP3 (hunit s (Ioo_subset_Icc_self hs)) (hGPs s hs) h
        (exists_third_four i i'))
  have hle' : ∀ i i', i ≠ i' → ⟪e i, e i'⟫ ≤ ⟪f i, f i'⟫ := by
    intro i i' h
    rcases lt_or_gt_of_ne h with h | h
    · exact hle i i' h
    · rw [real_inner_comm (e i') (e i), real_inner_comm (f i') (f i)]; exact hle i' i h
  have hg : ∀ i i' : Fin 4, i < i' → (-1 < ⟪f i, f i'⟫ ∧ ⟪f i, f i'⟫ < 1) ∧
      -1 ≤ ⟪e i, e i'⟫ ∧ ⟪e i, e i'⟫ ≤ ⟪f i, f i'⟫ := fun i i' h =>
    ⟨abs_lt.1 (hpair i i' h.ne), neg_one_le_inner (he i) (he i'), hle i i' h⟩
  set g₀ : Fin 6 → ℝ := fun q => ⟪f (pairI q), f (pairJ q)⟫
  set g₁ : Fin 6 → ℝ := fun q => ⟪e (pairI q), e (pairJ q)⟫
  have hq := fun q : Fin 6 => hg (pairI q) (pairJ q) (pair_complement q).2.1
  -- the derivative along the path
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => phiParts coefPsi coefPsi (X s))
      (∑ q, pathAngleDeriv (g₀ q) (g₁ q) s * rateB (X s) q) s := by
    intro s hs
    have h := hasDerivAt_phiParts_path (coefEnd := coefPsi) hf he hinjf hinj hg hX hanti
      (fun s hs => hGPs s hs) measurable_coefPsi abs_coefPsi_le
      (fun Y i i' x => lamPsi Y (pairIdx4 i i') x)
      (fun Y i i' => lamPsi Y (pairIdx4 i i') (π / 2))
      (fun s hs i i' => measurable_lamPsi (X s) _) (vol3_bound_nonneg)
      (fun s hs i i' x => abs_lamPsi_le (hunit s (Ioo_subset_Icc_self hs)) _ x)
      (fun s hs i i' hii x _ => by
        have hs' := pairIdx4_spec hii
        have := layer_kernel_four (hunit s (Ioo_subset_Icc_self hs)) (hGPs s hs)
          (pairIdx4 i i') x
        rwa [hs'.1, hs'.2] at this)
      (fun s hs i i' hii => by
        have hs' := pairIdx4_spec hii
        have := layer_kernel_four (hunit s (Ioo_subset_Icc_self hs)) (hGPs s hs)
          (pairIdx4 i i') (π / 2)
        rwa [hs'.1, hs'.2] at this) hs
    refine h.congr_deriv ?_
    have hsum := sum_lt_pairs_four (fun i i' => pathAngleDeriv ⟪f i, f i'⟫ ⟪e i, e i'⟫ s *
      rateB (X s) (pairIdx4 i i'))
    simp only [pairIdx4_pair] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    split_ifs
    · rw [rateB_eq, rateOf]
    · rfl
  -- the charge
  have hcont := continuousOn_phiParts_path coefPsi measurable_coefPsi abs_coefPsi_le hf he hX
  have hbound : ∀ s ∈ Ioo (0 : ℝ) 1, -∑ q, pathAngleDeriv (g₀ q) (g₁ q) s *
      (fun _ y => max 0 (-c y)) q (pathAngle (g₀ q) (g₁ q) s) ≤
      ∑ q, pathAngleDeriv (g₀ q) (g₁ q) s * rateB (X s) q := by
    intro s hs
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hs' := Ioo_subset_Icc_self hs
    have hangle : ∀ i j, i ≠ j → gmin ≤ angle (X s i) (X s j) := by
      intro i j hij
      rw [angle_eq_pathAngle hf he (hX s hs') i j]
      refine (hang i j hij).trans ?_
      rw [angle_eq_arccos_of_unit (hf i) (hf j), pathAngle]
      apply Real.arccos_le_arccos
      have := hle' i j hij
      nlinarith [hs.1, hs.2]
    have hc := hTV (X s) (hunit s hs') (hGPs s hs) hangle q
    rw [angle_eq_pathAngle hf he (hX s hs')] at hc
    have hd := pathAngleDeriv_nonneg (hq q).2.2 s
    have : -max 0 (-c (pathAngle (g₀ q) (g₁ q) s)) ≤ rateB (X s) q :=
      le_trans (by simp only [neg_le]; exact le_max_right _ _) hc
    nlinarith
  have hC := charge_le (fun q => (hq q).1) (fun q => (hq q).2.1) (fun q => (hq q).2.2)
    (h := fun _ y => max 0 (-c y)) (fun _ => measurable_const.max hcm.neg)
    (C := max 0 (-m₀)) (fun _ y => by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le_max le_rfl (neg_le_neg (hcm₀ y))) hcont hderiv hbound
  simp only [hX0, hX1] at hC
  rw [show phiParts coefPsi coefPsi f = PsiB 5 _ from (PsiB_eq_parts f hf hinjf).symm,
    show phiParts coefPsi coefPsi e = PsiB 5 _ from (PsiB_eq_parts e he hinj).symm] at hC
  have hsum : ∑ q : Fin 6,
      ∫ γ in angle (f (pairI q)) (f (pairJ q))..angle (e (pairI q)) (e (pairJ q)), max 0 (-c γ) =
      ∑ q, ∫ y in Real.arccos (g₀ q)..Real.arccos (g₁ q), max 0 (-c y) :=
    Finset.sum_congr rfl fun q _ => by
      rw [angle_eq_arccos_of_unit (hf _) (hf _), angle_eq_arccos_of_unit (he _) (he _)]
  rw [hsum]
  exact hC

/-! ### `lem:layer-box` `it:lb-box` for `Ξ`: `XiBox` -/

/-- **`XiBox` holds** (`lem:layer-box` `it:lb-box` for `Ξ`, `k = 3`, `d = 5`). -/
theorem xiBox_holds : XiBox := by
  intro e f r he hf hinj hGP hle hr
  classical
  obtain ⟨X, hX0, hX1, hX⟩ := exists_gramPath f e (by simp)
  have hpair : ∀ i i' : Fin 3, i ≠ i' → |⟪f i, f i'⟫| < 1 := fun i i' h =>
    abs_inner_lt_one_of_GP3 hf hGP h (exists_third_three i i')
  have hinjf : Function.Injective f := by
    intro i i' h
    by_contra hne
    exact ne_of_abs_inner_lt_one (hf i) (hpair i i' hne) h
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ‖X s i‖ = 1 := fun s hs =>
    norm_eq_one_of_gram_eq_gramSeg hf he (hX s hs)
  have hGPs : ∀ s ∈ Ioo (0 : ℝ) 1, GP3 (X s) := fun s hs =>
    GP3_of_gramSeg hs.1.le hs.2 (hX s (Ioo_subset_Icc_self hs)) hGP
  have hanti : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i i', i ≠ i' → X s i ≠ -X s i' := fun s hs i i' h =>
    ne_neg_of_abs_inner_lt_one (hunit s (Ioo_subset_Icc_self hs) i)
      (abs_inner_lt_one_of_GP3 (hunit s (Ioo_subset_Icc_self hs)) (hGPs s hs) h
        (exists_third_three i i'))
  have hg : ∀ i i' : Fin 3, i < i' → (-1 < ⟪f i, f i'⟫ ∧ ⟪f i, f i'⟫ < 1) ∧
      -1 ≤ ⟪e i, e i'⟫ ∧ ⟪e i, e i'⟫ ≤ ⟪f i, f i'⟫ := fun i i' h =>
    ⟨abs_lt.1 (hpair i i' h.ne), neg_one_le_inner (he i) (he i'), hle i i' h⟩
  set g₀ : Fin 3 → ℝ := fun q => ⟪f (tri1 q), f (tri2 q)⟫
  set g₁ : Fin 3 → ℝ := fun q => ⟪e (tri1 q), e (tri2 q)⟫
  have hq := fun q : Fin 3 => hg (tri1 q) (tri2 q) (tri_complement q).2
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => phiParts (fun j _ => coefXiEnd j) coefXi (X s))
        (∑ q, pathAngleDeriv (g₀ q) (g₁ q) s * rateXi (X s) q) s := by
    intro s hs
    have h := hasDerivAt_phiParts_path (coefEnd := fun j _ => coefXiEnd j) hf he hinjf hinj hg
      hX hanti (fun s hs => hGPs s hs) measurable_coefXi abs_coefXi_le
      (fun Y i i' x => kerXi3 Y (pairIdx3 i i') x)
      (fun _ _ _ => kernXiEnd (vol3 1) (cap3 1 0))
      (fun s hs i i' => measurable_lamXi _ _) (vol3_bound_nonneg)
      (fun s hs i i' x => abs_kerXi3_le (hunit s (Ioo_subset_Icc_self hs)) _ x)
      (fun s hs i i' hii x _ => by
        have hs' := pairIdx3_spec hii
        have := layer_kernel_three (hunit s (Ioo_subset_Icc_self hs)) (hGPs s hs)
          (pairIdx3 i i') (fun j => coefXi j x) x
        rw [hs'.1, hs'.2] at this
        rw [this]
        simp only [coefXi, kerXi3, lamXi, kernXi, hs'.1, hs'.2]
        norm_num
        split_ifs <;> ring)
      (fun s hs i i' hii => by
        have hs' := pairIdx3_spec hii
        have := layer_kernel_three (hunit s (Ioo_subset_Icc_self hs)) (hGPs s hs)
          (pairIdx3 i i') coefXiEnd (π / 2)
        rw [hs'.1, hs'.2] at this
        rw [this]
        simp only [coefXiEnd, kernXiEnd, wallRho_half_pi, Real.cos_pi_div_two, mul_zero]
        norm_num
        ring) hs
    refine h.congr_deriv ?_
    have hsum := sum_lt_pairs_three (fun i i' => pathAngleDeriv ⟪f i, f i'⟫ ⟪e i, e i'⟫ s *
      rateXi (X s) (pairIdx3 i i'))
    simp only [pairIdx3_pair] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    split_ifs
    · rw [rateXi_eq, rateOf]
    · rfl
  have hcont := continuousOn_phiParts_path (fun j _ => coefXiEnd j) measurable_coefXi
    abs_coefXi_le hf he hX
  have hbound : ∀ s ∈ Ioo (0 : ℝ) 1, -∑ q, pathAngleDeriv (g₀ q) (g₁ q) s *
      (fun q (_ : ℝ) => max 0 (-r q)) q (pathAngle (g₀ q) (g₁ q) s) ≤
      ∑ q, pathAngleDeriv (g₀ q) (g₁ q) s * rateXi (X s) q := by
    intro s hs
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hs' := Ioo_subset_Icc_self hs
    have hrq := hr (X s) (hunit s hs') (hGPs s hs) (fun i j hij =>
      inner_mem_of_gramSeg hs' (hX s hs') (hle i j hij)) q
    have hd := pathAngleDeriv_nonneg (hq q).2.2 s
    have : -max 0 (-r q) ≤ rateXi (X s) q :=
      le_trans (by simp only [neg_le]; exact le_max_right _ _) hrq
    nlinarith
  have hC := charge_le (fun q => (hq q).1) (fun q => (hq q).2.1) (fun q => (hq q).2.2)
    (h := fun q (_ : ℝ) => max 0 (-r q)) (fun _ => measurable_const)
    (C := ∑ q, max 0 (-r q)) (fun q _ => by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact Finset.single_le_sum (f := fun q => max 0 (-r q)) (fun _ _ => le_max_left _ _)
        (Finset.mem_univ q)) hcont hderiv hbound
  simp only [hX0, hX1] at hC
  rw [show phiParts (fun j _ => coefXiEnd j) coefXi f = Xi2 5 _ from
      (Xi2_eq_parts f hf hinjf).symm,
    show phiParts (fun j _ => coefXiEnd j) coefXi e = Xi2 5 _ from
      (Xi2_eq_parts e he hinj).symm] at hC
  have hsum : ∑ q : Fin 3, (angle (e (tri1 q)) (e (tri2 q)) - angle (f (tri1 q)) (f (tri2 q))) *
      max 0 (-r q) = ∑ q, ∫ _ in Real.arccos (g₀ q)..Real.arccos (g₁ q), max 0 (-r q) :=
    Finset.sum_congr rfl fun q _ => by
      rw [intervalIntegral.integral_const, smul_eq_mul, angle_eq_arccos_of_unit (he _) (he _),
        angle_eq_arccos_of_unit (hf _) (hf _)]
  rw [hsum]
  exact hC

end Sausage.Small.P55
