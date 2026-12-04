import SausageLean.Census.CapIntReal

/-!
# The panel integral `∫_{t_a}^{t_b} (∫_{u_a}^{u_b} F(t, u) w₄(u) du) w₅(t) dt`, and its calculus

The census leaf's object is the integral of a bounded function of the slice angles `(t, u)` over a panel
`[t_a, t_b] × [u_a, u_b]` of `[0, π]²` against the two cap densities `w₅(t) = (3/4) sin³ t` and
`w₄(u) = (2/π) sin² u` (`rem:union-general`, `lem:slice` twice). The soundness proofs of the leaf need
only elementary facts about this iterated integral: it is linear and monotone, the constant `1`
integrates to `ΔC₅ · ΔC₄` (`CapIntReal.integral_weight5/4`), `∫ (g)₊ ≥ (∫ g)₊`, and the threshold
`τ(t, u)` of `CapIntReal.tauFun` is admissible with the closed-form integral `capInt_closed_form`.

Admissibility (`Adm`) is interval integrability of the two WEIGHTED integrands, not boundedness of `F`:
`τ` is unbounded at the poles of the slicing but `τ · w₄` and `(∫ τ w₄) · w₅` are continuous.
-/

namespace Sausage.Census.BonfLeaf.PanelInt

open MeasureTheory Set Real CapIntReal

/-- `w₅(t) = (3/4) sin³ t`, the `S⁴` cap density. -/
noncomputable def w5 (t : ℝ) : ℝ := (3 / 4) * sin t ^ 3

/-- `w₄(u) = (2/π) sin² u`, the `S³` cap density. -/
noncomputable def w4 (u : ℝ) : ℝ := (2 / π) * sin u ^ 2

/-- The iterated panel integral of `F`. -/
noncomputable def pint (F : ℝ → ℝ → ℝ) (ta tb ua ub : ℝ) : ℝ :=
  ∫ t in ta..tb, (∫ u in ua..ub, F t u * w4 u) * w5 t

/-- `F` is admissible on the panel: the weighted inner integrand is interval integrable at every `t`, and
the weighted outer integrand is interval integrable. -/
structure Adm (F : ℝ → ℝ → ℝ) (ta tb ua ub : ℝ) : Prop where
  inner : ∀ t, IntervalIntegrable (fun u => F t u * w4 u) volume ua ub
  outer : IntervalIntegrable (fun t => (∫ u in ua..ub, F t u * w4 u) * w5 t) volume ta tb

theorem w5_nonneg {t : ℝ} (h0 : 0 ≤ t) (hπ : t ≤ π) : 0 ≤ w5 t :=
  mul_nonneg (by norm_num) (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 hπ) 3)

theorem w4_nonneg (u : ℝ) : 0 ≤ w4 u :=
  mul_nonneg (div_nonneg (by norm_num) pi_pos.le) (sq_nonneg _)

/-- A bounded measurable function of one real variable is interval integrable. -/
private theorem intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

private theorem w4_le (u : ℝ) : w4 u ≤ 2 / π := by
  unfold w4
  have h1 : sin u ^ 2 ≤ 1 := by
    have := sin_sq_add_cos_sq u
    nlinarith [sq_nonneg (cos u)]
  calc (2 / π) * sin u ^ 2 ≤ (2 / π) * 1 :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) pi_pos.le)
    _ = 2 / π := mul_one _

private theorem abs_w5_le (t : ℝ) : |w5 t| ≤ 3 / 4 := by
  unfold w5
  rw [abs_mul, abs_pow]
  have h1 : |sin t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sin_le_one t)
  calc |(3 / 4 : ℝ)| * |sin t| ^ 3 ≤ |(3 / 4 : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 3 / 4 := by norm_num

private theorem measurable_w4 : Measurable w4 := by unfold w4; fun_prop

private theorem measurable_w5 : Measurable w5 := by unfold w5; fun_prop

/-- A bounded function, measurable on `ℝ × ℝ`, is admissible on every panel. -/
theorem adm_of_bounded {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) {M : ℝ}
    (hM : ∀ t u, |F t u| ≤ M) (ta tb ua ub : ℝ) : Adm F ta tb ua ub := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hin : ∀ t u, |F t u * w4 u| ≤ M * (2 / π) := by
    intro t u
    rw [abs_mul, abs_of_nonneg (w4_nonneg u)]
    exact mul_le_mul (hM t u) (w4_le u) (w4_nonneg u) hM0
  have hmeas2 : Measurable (fun p : ℝ × ℝ => F p.1 p.2 * w4 p.2) :=
    hF.mul (measurable_w4.comp measurable_snd)
  refine ⟨fun t => intervalIntegrable_of_bound
    (hmeas2.comp (measurable_prodMk_left (m := inferInstance) (x := t))) (hin t) ua ub, ?_⟩
  have hmeasI : Measurable (fun t => ∫ u in ua..ub, F t u * w4 u) := by
    have h1 : Measurable (fun t => ∫ u in Ioc ua ub, F t u * w4 u) :=
      (hmeas2.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc ua ub))).measurable
    have h2 : Measurable (fun t => ∫ u in Ioc ub ua, F t u * w4 u) :=
      (hmeas2.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc ub ua))).measurable
    exact h1.sub h2
  refine intervalIntegrable_of_bound (hmeasI.mul measurable_w5)
    (C := M * (2 / π) * |ub - ua| * (3 / 4)) (fun t => ?_) ta tb
  show |(∫ u in ua..ub, F t u * w4 u) * w5 t| ≤ _
  rw [abs_mul]
  refine mul_le_mul ?_ (abs_w5_le t) (abs_nonneg _) (by positivity)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := ua) (b := ub)
    (f := fun u => F t u * w4 u) (C := M * (2 / π)) (fun u _ => by
      simpa [Real.norm_eq_abs] using hin t u)
  simpa [Real.norm_eq_abs] using this

theorem adm_const (c ta tb ua ub : ℝ) : Adm (fun _ _ => c) ta tb ua ub :=
  adm_of_bounded measurable_const (fun _ _ => le_refl |c|) ta tb ua ub

theorem adm_add {F G : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (hF : Adm F ta tb ua ub) (hG : Adm G ta tb ua ub) :
    Adm (fun t u => F t u + G t u) ta tb ua ub := by
  refine ⟨fun t => ?_, ?_⟩
  · simpa only [add_mul] using (hF.inner t).add (hG.inner t)
  · have he : (fun t => (∫ u in ua..ub, (F t u + G t u) * w4 u) * w5 t) =
        fun t => (∫ u in ua..ub, F t u * w4 u) * w5 t + (∫ u in ua..ub, G t u * w4 u) * w5 t := by
      funext t
      simp only [add_mul]
      rw [intervalIntegral.integral_add (hF.inner t) (hG.inner t), add_mul]
    rw [he]
    exact hF.outer.add hG.outer

theorem adm_neg {F : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (hF : Adm F ta tb ua ub) :
    Adm (fun t u => -F t u) ta tb ua ub := by
  refine ⟨fun t => ?_, ?_⟩
  · simp only [neg_mul]
    exact (hF.inner t).neg
  · simp only [neg_mul, intervalIntegral.integral_neg]
    exact hF.outer.neg

theorem adm_const_mul {F : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (c : ℝ) (hF : Adm F ta tb ua ub) :
    Adm (fun t u => c * F t u) ta tb ua ub := by
  refine ⟨fun t => ?_, ?_⟩
  · simpa only [mul_assoc] using (hF.inner t).const_mul c
  · simpa only [mul_assoc, intervalIntegral.integral_const_mul] using hF.outer.const_mul c

theorem adm_sub {F G : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (hF : Adm F ta tb ua ub) (hG : Adm G ta tb ua ub) :
    Adm (fun t u => F t u - G t u) ta tb ua ub := by
  simpa only [sub_eq_add_neg] using adm_add hF (adm_neg hG)

theorem adm_sum {ι : Type*} {ta tb ua ub : ℝ} (l : List ι) (F : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ l, Adm (F i) ta tb ua ub) :
    Adm (fun t u => (l.map fun i => F i t u).sum) ta tb ua ub := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using adm_const 0 ta tb ua ub
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact adm_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- `∫_{u_a}^{u_b} cos u sin u du = (sin² u_b − sin² u_a)/2`. -/
private theorem integral_cos_mul_sin' (a b : ℝ) :
    ∫ u in a..b, cos u * sin u = (sin b ^ 2 - sin a ^ 2) / 2 := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => sin y ^ 2 / 2) (cos x * sin x) x := by
    intro x _
    have h := ((hasDerivAt_sin x).pow 2).div_const 2
    convert h using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_cos.mul continuous_sin).intervalIntegrable _ _)]
  ring

/-- The weighted inner (`u`) integral of `τ`, in closed form, for each fixed `t`. -/
private theorem tau_inner_eq (α B1 B2 N2 t ua ub : ℝ) :
    (∫ u in ua..ub, tauFun α B1 B2 N2 t u * w4 u) * w5 t =
      3 / (2 * π) / N2 * ((cos ua - cos ub) * ((α - B1 * cos t) * sin t ^ 2) -
        (B2 * (sin ub ^ 2 - sin ua ^ 2) / 2) * sin t ^ 3) := by
  unfold w4 w5
  rw [← intervalIntegral.integral_mul_const]
  have hpt : ∀ u, tauFun α B1 B2 N2 t u * ((2 / π) * sin u ^ 2) * ((3 / 4) * sin t ^ 3) =
      3 / (2 * π) / N2 * (((α - B1 * cos t) * sin t ^ 2) * sin u -
        (B2 * sin t ^ 3) * (cos u * sin u)) := by
    intro u
    calc _ = 3 / (2 * π) * (tauFun α B1 B2 N2 t u * sin t ^ 3 * sin u ^ 2) := by ring
      _ = _ := by rw [tauFun_mul_weights]; ring
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
    integral_cos_mul_sin']
  ring

/-- The threshold `τ(t, u)` is admissible: `τ · w₄` and `(∫ τ w₄) · w₅` are continuous
(`CapIntReal.tauFun_mul_weights`). -/
theorem adm_tauFun (α B1 B2 N2 ta tb ua ub : ℝ) : Adm (tauFun α B1 B2 N2) ta tb ua ub := by
  refine ⟨fun t => ?_, ?_⟩
  · have he : (fun u => tauFun α B1 B2 N2 t u * w4 u) =
        fun u => (2 / π) * (((α - B1 * cos t) / sin t - B2 * cos u) * sin u / N2) := by
      funext u
      unfold tauFun w4
      by_cases hu : sin u = 0
      · simp [hu]
      by_cases hN : N2 = 0
      · simp [hN]
      field_simp
    rw [he]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · have he : (fun t => (∫ u in ua..ub, tauFun α B1 B2 N2 t u * w4 u) * w5 t) =
        fun t => 3 / (2 * π) / N2 * ((cos ua - cos ub) * ((α - B1 * cos t) * sin t ^ 2) -
          (B2 * (sin ub ^ 2 - sin ua ^ 2) / 2) * sin t ^ 3) := by
      funext t
      exact tau_inner_eq α B1 B2 N2 t ua ub
    rw [he]
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem pint_add {F G : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (hF : Adm F ta tb ua ub) (hG : Adm G ta tb ua ub) :
    pint (fun t u => F t u + G t u) ta tb ua ub = pint F ta tb ua ub + pint G ta tb ua ub := by
  unfold pint
  have he : ∀ t, (∫ u in ua..ub, (F t u + G t u) * w4 u) * w5 t =
      (∫ u in ua..ub, F t u * w4 u) * w5 t + (∫ u in ua..ub, G t u * w4 u) * w5 t := by
    intro t
    simp only [add_mul]
    rw [intervalIntegral.integral_add (hF.inner t) (hG.inner t), add_mul]
  simp only [he]
  exact intervalIntegral.integral_add hF.outer hG.outer

theorem pint_neg (F : ℝ → ℝ → ℝ) (ta tb ua ub : ℝ) :
    pint (fun t u => -F t u) ta tb ua ub = -pint F ta tb ua ub := by
  unfold pint
  simp only [neg_mul, intervalIntegral.integral_neg]

theorem pint_sub {F G : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (hF : Adm F ta tb ua ub) (hG : Adm G ta tb ua ub) :
    pint (fun t u => F t u - G t u) ta tb ua ub = pint F ta tb ua ub - pint G ta tb ua ub := by
  simp only [sub_eq_add_neg]
  rw [pint_add hF (adm_neg hG), pint_neg]

theorem pint_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ) (ta tb ua ub : ℝ) :
    pint (fun t u => c * F t u) ta tb ua ub = c * pint F ta tb ua ub := by
  unfold pint
  simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- The constant `c` integrates to `c · ΔC₅ · ΔC₄`. -/
theorem pint_const (c ta tb ua ub : ℝ) :
    pint (fun _ _ => c) ta tb ua ub = c * ((C5 tb - C5 ta) * (C4 ub - C4 ua)) := by
  have h4 : ∫ u in ua..ub, c * w4 u = c * (C4 ub - C4 ua) := by
    rw [intervalIntegral.integral_const_mul]
    unfold w4
    rw [integral_weight4]
  show ∫ t in ta..tb, (∫ u in ua..ub, c * w4 u) * w5 t = _
  rw [h4, intervalIntegral.integral_const_mul]
  unfold w5
  rw [integral_weight5]
  ring

theorem pint_sum {ι : Type*} {ta tb ua ub : ℝ} (l : List ι) (F : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ l, Adm (F i) ta tb ua ub) :
    pint (fun t u => (l.map fun i => F i t u).sum) ta tb ua ub =
      (l.map fun i => pint (F i) ta tb ua ub).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [pint_const]
    ring
  | cons i l ih =>
    have hl : ∀ j ∈ l, Adm (F j) ta tb ua ub := fun j hj => h j (List.mem_cons_of_mem i hj)
    simp only [List.map_cons, List.sum_cons]
    rw [pint_add (h i List.mem_cons_self) (adm_sum l F hl), ih hl]

/-- Monotonicity on the OPEN panel (the integrands may differ on the boundary, a null set). -/
theorem pint_mono {F G : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (hta : 0 ≤ ta) (htab : ta ≤ tb) (htb : tb ≤ π)
    (huab : ua ≤ ub) (hF : Adm F ta tb ua ub) (hG : Adm G ta tb ua ub)
    (h : ∀ t ∈ Ioo ta tb, ∀ u ∈ Ioo ua ub, F t u ≤ G t u) :
    pint F ta tb ua ub ≤ pint G ta tb ua ub := by
  unfold pint
  refine intervalIntegral.integral_mono_on_of_le_Ioo htab hF.outer hG.outer fun t ht => ?_
  refine mul_le_mul_of_nonneg_right ?_ (w5_nonneg (hta.trans ht.1.le) (ht.2.le.trans htb))
  refine intervalIntegral.integral_mono_on_of_le_Ioo huab (hF.inner t) (hG.inner t) fun u hu => ?_
  exact mul_le_mul_of_nonneg_right (h t ht u hu) (w4_nonneg u)

theorem pint_nonneg {F : ℝ → ℝ → ℝ} {ta tb ua ub : ℝ} (hta : 0 ≤ ta) (htab : ta ≤ tb) (htb : tb ≤ π)
    (huab : ua ≤ ub) (hF : Adm F ta tb ua ub) (h : ∀ t ∈ Ioo ta tb, ∀ u ∈ Ioo ua ub, 0 ≤ F t u) :
    0 ≤ pint F ta tb ua ub := by
  have h0 := pint_mono hta htab htb huab (adm_const 0 ta tb ua ub) hF h
  rw [pint_const, zero_mul] at h0
  exact h0

/-- `∫ (F − c)₊ ≥ (∫ F − c · ΔC₅ ΔC₄)₊` for bounded measurable `F`. -/
theorem pint_posPart_ge {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) {M : ℝ}
    (hM : ∀ t u, |F t u| ≤ M) {ta tb ua ub : ℝ} (hta : 0 ≤ ta) (htab : ta ≤ tb) (htb : tb ≤ π)
    (huab : ua ≤ ub) (c : ℝ) :
    max (pint F ta tb ua ub - c * ((C5 tb - C5 ta) * (C4 ub - C4 ua))) 0 ≤
      pint (fun t u => max (F t u - c) 0) ta tb ua ub := by
  have hAF := adm_of_bounded hF hM ta tb ua ub
  have hAc := adm_const c ta tb ua ub
  have hmP : Measurable (Function.uncurry fun t u => max (F t u - c) 0) :=
    (hF.sub measurable_const).max measurable_const
  have hbP : ∀ t u, |max (F t u - c) 0| ≤ M + |c| := by
    intro t u
    have h1 := hM t u
    rw [abs_le] at h1 ⊢
    have h2 := neg_abs_le c
    have h3 := le_abs_self c
    have h4 : 0 ≤ |c| := abs_nonneg c
    constructor
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact max_le (by linarith) (by linarith)
  have hAP := adm_of_bounded hmP hbP ta tb ua ub
  refine max_le ?_ (pint_nonneg hta htab htb huab hAP fun t _ u _ => le_max_right _ _)
  rw [← pint_const, ← pint_sub hAF hAc]
  exact pint_mono hta htab htb huab (adm_sub hAF hAc) hAP fun t _ u _ => le_max_left _ _

/-- The panel integral of `τ` is `CapIntReal.capIntClosed` (`capInt_closed_form` restated). -/
theorem pint_tauFun (α B1 B2 N2 ta tb ua ub : ℝ) :
    pint (tauFun α B1 B2 N2) ta tb ua ub = capIntClosed α B1 B2 N2 ta tb ua ub :=
  capInt_closed_form α B1 B2 N2 ta tb ua ub

/-- `(t, u) ↦ τ(t, u)` is measurable. -/
theorem measurable_tauFun (α B1 B2 N2 : ℝ) : Measurable (Function.uncurry (tauFun α B1 B2 N2)) := by
  unfold tauFun Function.uncurry
  fun_prop

end Sausage.Census.BonfLeaf.PanelInt
