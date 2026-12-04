import SausageLean.Small.P55Defs

/-!
# The 4-subcode reduction of the cell `(5,5)`: `thm:subcode-B` (pass-7c label)

A *pass-7c label* is a paper label from pass 7c, pending its formal notice.

**Theorem C.** For a 5-code `E` of pairwise distinct points of `S^{d−1}`,
`Σ_p Ψ_B(E ∖ e_p) ≤ 4 𝔐(E, 2)` (`four_Mnear_ge_PsiB`).

The proof is pointwise in `u`. With `β_j` the order statistics of the angles from `u` to the
code (`kthAngle`), removing a point shifts `β_j` to `β_{j+1}` exactly when the point's angle is at
most `β_j` (`kthAngle_erase`). Summed over the points of a `k`-code this is the layer identity
`Σ_p φ(β_j^{(E∖p)}) = (k − j)φ(β_j) + jφ(β_{j+1})` for every profile `φ`
(`sum_erase_kthAngle`). With `a_j = ψ(β_j)1[β_j < π/2]` and `b_j = ψ₊(β_j)1[β_j < π/2]` it gives,
at `k = 5`, `Σ_p a₁^{(p)} = 4a₁ + a₂`, `Σ_p a₂^{(p)} = 3a₂ + 2a₃`, `Σ_p b₃^{(p)} = 2b₃ + 3b₄`, so
`4(−a₁) − Σ_p [−a₁ + a₂/3 − b₃/3]^{(p)} = ⅔(b₃ − a₃) + b₄ ≥ 0` at every `u`. Integrating, with
`𝔐(E, 2) = −M₁(E)` (`Mnear_two_eq_neg_Mlay`; `eq:Mfun`), gives the theorem.

The order-statistic API (`kthAngle_le_iff`, `measurable_kthAngle`, `integrable_prof`) is stated
here for every consumer of the layer functionals.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage

variable {d : ℕ}

/-! ### The counting characterisation of `β_j` -/

theorem countWithin_mono (S : Finset (E d)) (u : E d) {x y : ℝ} (h : x ≤ y) :
    countWithin S u x ≤ countWithin S u y :=
  Finset.card_le_card (Finset.monotone_filter_right S fun _ _ hη => le_trans hη h)

theorem countWithin_le_card (S : Finset (E d)) (u : E d) (x : ℝ) : countWithin S u x ≤ S.card :=
  Finset.card_filter_le _ _

/-- Removing a point lowers `N_x(u)` by one exactly when the point is within angle `x`. -/
theorem countWithin_erase (S : Finset (E d)) (u : E d) {η : E d} (hη : η ∈ S) (x : ℝ) :
    countWithin S u x = countWithin (S.erase η) u x + if angle u η ≤ x then 1 else 0 := by
  unfold countWithin
  rw [Finset.filter_erase]
  split_ifs with h
  · exact (Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hη, h⟩)).symm
  · have hn : η ∉ S.filter (fun η' => angle u η' ≤ x) := fun hm => h (Finset.mem_filter.1 hm).2
    rw [Finset.erase_eq_of_notMem hn, add_zero]

theorem kthCands_nonempty {S : Finset (E d)} {j : ℕ} (u : E d) (hj : j ≤ S.card)
    (hS : S.Nonempty) : (kthCands S j u).Nonempty := by
  obtain ⟨η, hη, hmax⟩ := Finset.exists_max_image S (fun η => angle u η) hS
  refine ⟨angle u η, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hη, ?_⟩⟩
  have : countWithin S u (angle u η) = S.card := by
    unfold countWithin
    rw [Finset.filter_true_of_mem fun η' hη' => hmax η' hη']
  omega

/-- **The defining property of `β_j`**: for `1 ≤ j ≤ |E|`, `β_j(u) ≤ x ↔ N_x(u) ≥ j`. -/
theorem kthAngle_le_iff {S : Finset (E d)} {j : ℕ} (u : E d) (hj1 : 1 ≤ j) (hj : j ≤ S.card)
    (x : ℝ) : kthAngle S j u ≤ x ↔ j ≤ countWithin S u x := by
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  have hne := kthCands_nonempty u hj hS
  rw [kthAngle, dite_eq_left hne]
  constructor
  · intro h
    have hm := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    exact hm.trans (countWithin_mono S u h)
  · intro h
    have hT : (S.filter fun η => angle u η ≤ x).Nonempty :=
      Finset.card_pos.1 (by unfold countWithin at h; omega)
    obtain ⟨η, hη, hmax⟩ := Finset.exists_max_image _ (fun η => angle u η) hT
    have hη' := Finset.mem_filter.1 hη
    have hcnt : countWithin S u (angle u η) = countWithin S u x := by
      unfold countWithin
      congr 1
      refine Finset.filter_congr fun η' hη'S => ⟨fun h' => h'.trans hη'.2, fun h' => ?_⟩
      exact hmax η' (Finset.mem_filter.2 ⟨hη'S, h'⟩)
    have hmem : angle u η ∈ kthCands S j u :=
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hη'.1, hcnt ▸ h⟩
    exact (Finset.min'_le _ _ hmem).trans hη'.2

/-- Beyond the card, `β_j ≡ π`. -/
theorem kthAngle_of_card_lt {S : Finset (E d)} {j : ℕ} (u : E d) (hj : S.card < j) :
    kthAngle S j u = π := by
  have : ¬ (kthCands S j u).Nonempty := by
    rintro ⟨a, ha⟩
    have := (Finset.mem_filter.1 ha).2
    have := countWithin_le_card S u a
    omega
  rw [kthAngle, dite_eq_right this]

/-- `β_0 = β_1`: every angle value `a` of the code has `N_a ≥ 1`. -/
theorem kthAngle_zero (S : Finset (E d)) (u : E d) : kthAngle S 0 u = kthAngle S 1 u := by
  have h : kthCands S 0 u = kthCands S 1 u := by
    unfold kthCands
    refine Finset.filter_congr fun a ha => ⟨fun _ => ?_, fun _ => Nat.zero_le _⟩
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
    exact Finset.card_pos.2 ⟨η, Finset.mem_filter.2 ⟨hη, le_rfl⟩⟩
  unfold kthAngle
  simp only [h]

theorem kthAngle_nonneg (S : Finset (E d)) (j : ℕ) (u : E d) : 0 ≤ kthAngle S j u := by
  unfold kthAngle
  split_ifs with h
  · obtain ⟨η, -, hη⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.min'_mem _ h)).1
    rw [← hη]
    exact angle_nonneg _ _
  · exact Real.pi_pos.le

theorem kthAngle_le_pi (S : Finset (E d)) (j : ℕ) (u : E d) : kthAngle S j u ≤ π := by
  unfold kthAngle
  split_ifs with h
  · obtain ⟨η, -, hη⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.min'_mem _ h)).1
    rw [← hη]
    exact angle_le_pi _ _
  · exact le_rfl

/-- `β_1 = α_E`, the angle to the nearest point (`α_∅ = π = β_1` on the empty code). -/
theorem kthAngle_one (S : Finset (E d)) (u : E d) : kthAngle S 1 u = alphaE S u := by
  by_cases hS : S.Nonempty
  · have h1 : 1 ≤ S.card := Finset.card_pos.2 hS
    have hα : alphaE S u = S.inf' hS (fun η => angle u η) := by rw [alphaE, dite_eq_left hS]
    apply le_antisymm
    · rw [kthAngle_le_iff u le_rfl h1]
      obtain ⟨η, hη, heq⟩ := Finset.exists_mem_eq_inf' hS (fun η => angle u η)
      exact Finset.card_pos.2 ⟨η, Finset.mem_filter.2 ⟨hη, by rw [hα, heq]⟩⟩
    · have h := (kthAngle_le_iff u le_rfl h1 (kthAngle S 1 u)).1 le_rfl
      obtain ⟨η, hη⟩ := Finset.card_pos.1 h
      have hη' := Finset.mem_filter.1 hη
      rw [hα]
      exact (Finset.inf'_le _ hη'.1).trans hη'.2
  · have hS' : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
    subst hS'
    rw [kthAngle_of_card_lt u (by simp), alphaE, dite_eq_right hS]

/-! ### Removing one point -/

/-- **Removing a point from the code shifts `β_j` to `β_{j+1}` exactly when the point's angle is
at most `β_j`** (`1 ≤ j < |E|`). -/
theorem kthAngle_erase {S : Finset (E d)} {j : ℕ} (u : E d) (hj1 : 1 ≤ j) (hjk : j < S.card)
    {η : E d} (hη : η ∈ S) :
    kthAngle (S.erase η) j u =
      if angle u η ≤ kthAngle S j u then kthAngle S (j + 1) u else kthAngle S j u := by
  have hcard : (S.erase η).card = S.card - 1 := Finset.card_erase_of_mem hη
  have hj' : j ≤ (S.erase η).card := by omega
  have hA := kthAngle_le_iff (S := S) u hj1 hjk.le
  have hB := kthAngle_le_iff (S := S) u (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ S.card)
  have hE := kthAngle_le_iff (S := S.erase η) u hj1 hj'
  have hN := countWithin_erase S u hη
  set a := kthAngle S j u
  set b := kthAngle S (j + 1) u
  set β := kthAngle (S.erase η) j u
  have hab : a ≤ b := (hA b).2 (by have := (hB b).1 le_rfl; omega)
  have haβ : a ≤ β := (hA β).2 (by have := (hE β).1 le_rfl; have := hN β; omega)
  split_ifs with hη'
  · apply le_antisymm
    · refine (hE b).2 ?_
      have h1 := (hB b).1 le_rfl
      have h2 := hN b
      rw [ite_eq_left (hη'.trans hab)] at h2
      omega
    · refine (hB β).2 ?_
      have h1 := (hE β).1 le_rfl
      have h2 := hN β
      rw [ite_eq_left (hη'.trans haβ)] at h2
      omega
  · apply le_antisymm
    · refine (hE a).2 ?_
      have h1 := (hA a).1 le_rfl
      have h2 := hN a
      rw [ite_eq_right hη'] at h2
      omega
    · exact haβ

/-- **The layer identity in order-statistic form** (`lem:layer-id` `it:li-remove`, pass-7c
label): for `1 ≤ j < k = |E|` and every profile `φ`,
`Σ_{η ∈ E} φ(β_j^{(E∖η)}) = (k − j)φ(β_j) + jφ(β_{j+1})`. -/
theorem sum_erase_kthAngle (S : Finset (E d)) (u : E d) (φ : ℝ → ℝ) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j < S.card) :
    ∑ η ∈ S, φ (kthAngle (S.erase η) j u) =
      ((S.card - j : ℕ) : ℝ) * φ (kthAngle S j u) + (j : ℝ) * φ (kthAngle S (j + 1) u) := by
  classical
  rw [Finset.sum_congr rfl fun η hη => by rw [kthAngle_erase u hj1 hjk hη, apply_ite φ],
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  set a := kthAngle S j u
  set b := kthAngle S (j + 1) u
  have hA := kthAngle_le_iff (S := S) u hj1 hjk.le
  have hB := kthAngle_le_iff (S := S) u (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ S.card)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun η => angle u η ≤ a)
  have hcnt : (S.filter fun η => angle u η ≤ a).card = countWithin S u a := rfl
  have hja : j ≤ countWithin S u a := (hA a).1 le_rfl
  rcases (show a ≤ b from (hA b).2 (by have := (hB b).1 le_rfl; omega)).lt_or_eq with hlt | heq
  · have hc : countWithin S u a = j := by
      by_contra hne
      exact absurd ((hB a).2 (by omega)) (not_le.2 hlt)
    have hnot : (S.filter fun η => ¬ angle u η ≤ a).card = S.card - j := by omega
    rw [hcnt, hc, hnot]
    ring
  · rw [← heq, Nat.cast_sub hjk.le]
    have hcast : ((S.filter fun η => angle u η ≤ a).card : ℝ) +
        ((S.filter fun η => ¬ angle u η ≤ a).card : ℝ) = S.card := by
      exact_mod_cast hsplit
    linear_combination φ a * hcast

/-! ### Measurability and integrability of the layer integrands -/

private lemma aux_p55_angle_continuous (η : E d) :
    Continuous fun u : sphere (0 : E d) 1 => angle (u : E d) η := by
  have h : (fun u : sphere (0 : E d) 1 => angle (u : E d) η) =
      fun u : sphere (0 : E d) 1 => Real.arccos (⟪(u : E d), η⟫ / (1 * ‖η‖)) := by
    funext u
    rw [angle, norm_eq_of_mem_sphere u]
  rw [h]
  exact Real.continuous_arccos.comp ((continuous_subtype_val.inner continuous_const).div_const _)

theorem measurable_countWithin (S : Finset (E d)) (x : ℝ) :
    Measurable fun u : sphere (0 : E d) 1 => countWithin S (u : E d) x := by
  have h : (fun u : sphere (0 : E d) 1 => countWithin S (u : E d) x) =
      fun u : sphere (0 : E d) 1 => ∑ η ∈ S, if angle (u : E d) η ≤ x then 1 else 0 := by
    funext u
    rw [countWithin, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum S fun η _ =>
    Measurable.ite (measurableSet_le (aux_p55_angle_continuous η).measurable measurable_const)
      measurable_const measurable_const

theorem measurable_kthAngle (S : Finset (E d)) (j : ℕ) :
    Measurable fun u : sphere (0 : E d) 1 => kthAngle S j (u : E d) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp only [kthAngle_zero]
    exact aux_p55_measurable_pos S le_rfl
  · exact aux_p55_measurable_pos S hj1
where
  aux_p55_measurable_pos (S : Finset (E d)) {j : ℕ} (hj1 : 1 ≤ j) :
      Measurable fun u : sphere (0 : E d) 1 => kthAngle S j (u : E d) := by
    by_cases hj : j ≤ S.card
    · refine measurable_of_Iic fun x => ?_
      have hset : (fun u : sphere (0 : E d) 1 => kthAngle S j (u : E d)) ⁻¹' Iic x =
          (fun u : sphere (0 : E d) 1 => countWithin S (u : E d) x) ⁻¹' Ici j := by
        ext u
        simp only [mem_preimage, mem_Iic, mem_Ici]
        exact kthAngle_le_iff (u : E d) hj1 hj x
      rw [hset]
      exact measurable_countWithin S x MeasurableSet.of_discrete
    · have h : (fun u : sphere (0 : E d) 1 => kthAngle S j (u : E d)) = fun _ => π := by
        funext u
        exact kthAngle_of_card_lt _ (by omega)
      rw [h]
      exact measurable_const

/-- A measurable profile bounded on `[0, π]` composed with `β_j` is `ω`-integrable. -/
theorem integrable_prof {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, 0 ≤ x → x ≤ π → |φ x| ≤ C) (S : Finset (E d)) (j : ℕ) :
    Integrable (fun u : sphere (0 : E d) 1 => φ (kthAngle S j (u : E d))) (omega d) :=
  Integrable.of_bound (hφ.comp (measurable_kthAngle S j)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact hC _ (kthAngle_nonneg _ _ _) (kthAngle_le_pi _ _ _))

theorem measurable_psiW (d : ℕ) : Measurable (psiW d) :=
  measurable_const.sub (measurable_const.mul ((measurable_wRad 2).pow_const d))

theorem measurable_profM (d : ℕ) : Measurable (profM d) :=
  Measurable.ite measurableSet_Iio (measurable_psiW d) measurable_const

theorem measurable_profP (d : ℕ) : Measurable (profP d) :=
  Measurable.ite measurableSet_Iio ((measurable_psiW d).max measurable_const) measurable_const

/-- `|ψ_d(x)| ≤ 2 + K_d √2^d` on `[0, π]`. -/
theorem abs_psiW_le {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |psiW d x| ≤ 2 + K d * Real.sqrt 2 ^ d := by
  have hK := (K_pos d).le
  have hw0 : 0 ≤ wRad 2 x := zero_le_one.trans (one_le_wRad le_rfl hx0 hxπ)
  have hw : wKernel d 2 x ≤ Real.sqrt 2 ^ d := pow_le_pow_left₀ hw0 (wRad_le_sqrt_two hx0) d
  have hw' : 0 ≤ wKernel d 2 x := pow_nonneg hw0 d
  unfold psiW
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hw hK, mul_nonneg hK hw']

theorem psiW_bound_nonneg (d : ℕ) : 0 ≤ 2 + K d * Real.sqrt 2 ^ d :=
  add_nonneg zero_le_two (mul_nonneg (K_pos d).le (pow_nonneg (Real.sqrt_nonneg 2) d))

theorem abs_profM_le {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |profM d x| ≤ 2 + K d * Real.sqrt 2 ^ d := by
  unfold profM
  split_ifs
  · exact abs_psiW_le hx0 hxπ
  · rw [abs_zero]
    exact psiW_bound_nonneg d

theorem abs_profP_le {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |profP d x| ≤ 2 + K d * Real.sqrt 2 ^ d := by
  unfold profP
  split_ifs
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (abs_psiW_le hx0 hxπ)) (psiW_bound_nonneg d)
  · rw [abs_zero]
    exact psiW_bound_nonneg d

theorem profM_le_profP (d : ℕ) (x : ℝ) : profM d x ≤ profP d x := by
  unfold profM profP
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem profP_nonneg (d : ℕ) (x : ℝ) : 0 ≤ profP d x := by
  unfold profP
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem integrable_profM (S : Finset (E d)) (j : ℕ) :
    Integrable (fun u : sphere (0 : E d) 1 => profM d (kthAngle S j (u : E d))) (omega d) :=
  integrable_prof (measurable_profM d) (fun _ h0 hπ => abs_profM_le h0 hπ) S j

theorem integrable_profP (S : Finset (E d)) (j : ℕ) :
    Integrable (fun u : sphere (0 : E d) 1 => profP d (kthAngle S j (u : E d))) (omega d) :=
  integrable_prof (measurable_profP d) (fun _ h0 hπ => abs_profP_le h0 hπ) S j

/-! ### `𝔐 = −M₁` and `Ψ_B` as one integral -/

/-- **`𝔐(E, 2) = −M₁(E)`** (`eq:Mfun` in order-statistic form; `lem:layer-id` `it:li-parts`,
pass-7c label): `ω` is a probability measure, `w₂ = 1` from `π/2` on, `θ(E) = ω{α_E ≥ π/2}`
and `β_1 = α_E`. -/
theorem Mnear_two_eq_neg_Mlay (hd : 1 ≤ d) (S : Finset (E d)) : Mnear d S 2 = -Mlay d S 1 := by
  set T := {u : sphere (0 : E d) 1 | π / 2 ≤ alphaE S (u : E d)} with hTdef
  have hT : MeasurableSet T := measurableSet_le measurable_const (measurable_alphaE S)
  have hpt : (fun u : sphere (0 : E d) 1 => profM d (kthAngle S 1 (u : E d))) = fun u =>
      (2 - (2 - K d) * T.indicator 1 u) - K d * wKernel d 2 (alphaE S (u : E d)) := by
    funext u
    rw [kthAngle_one]
    unfold profM psiW
    by_cases h : alphaE S (u : E d) < π / 2
    · rw [ite_eq_left h, indicator_of_notMem (show u ∉ T from not_le.2 h)]
      ring
    · rw [ite_eq_right h, indicator_of_mem (show u ∈ T from not_lt.1 h), wKernel,
        wRad_of_half_pi_le (not_lt.1 h)]
      simp
  have hi1 : Integrable (fun u : sphere (0 : E d) 1 => (2 - K d) * T.indicator 1 u) (omega d) :=
    ((integrable_const (1 : ℝ)).indicator hT).const_mul _
  have hi2 : Integrable (fun u : sphere (0 : E d) 1 => K d * wKernel d 2 (alphaE S (u : E d)))
      (omega d) := (integrable_wKernel S (by norm_num)).const_mul _
  have hmass : (omega d).real univ = 1 := by
    rw [measureReal_def, omega_univ hd, ENNReal.toReal_one]
  have hi0 : Integrable (fun u : sphere (0 : E d) 1 => 2 - (2 - K d) * T.indicator 1 u)
      (omega d) := (integrable_const 2).sub hi1
  rw [Mlay, hpt, integral_sub hi0 hi2,
    integral_sub (integrable_const 2) hi1, integral_const, integral_const_mul,
    integral_const_mul, integral_indicator_one hT, hmass, Mnear]
  simp only [thetaCode, smul_eq_mul, one_mul]
  ring

/-- The integrand of `Ψ_B`: `−a₁ + a₂/3 − b₃/3`, `a_j = ψ(β_j)1[β_j < π/2]`,
`b_j = ψ₊(β_j)1[β_j < π/2]`. -/
def psiBInt (d : ℕ) (S : Finset (E d)) (u : E d) : ℝ :=
  -profM d (kthAngle S 1 u) + profM d (kthAngle S 2 u) / 3 - profP d (kthAngle S 3 u) / 3

theorem integrable_psiBInt (S : Finset (E d)) :
    Integrable (fun u : sphere (0 : E d) 1 => psiBInt d S (u : E d)) (omega d) :=
  (((integrable_profM S 1).neg).add ((integrable_profM S 2).div_const 3)).sub
    ((integrable_profP S 3).div_const 3)

theorem PsiB_eq_integral (hd : 1 ≤ d) (S : Finset (E d)) :
    PsiB d S = ∫ u, psiBInt d S (u : E d) ∂(omega d) := by
  unfold psiBInt
  have hA : Integrable (fun u : sphere (0 : E d) 1 => -profM d (kthAngle S 1 (u : E d)))
      (omega d) := (integrable_profM S 1).neg
  have hB : Integrable (fun u : sphere (0 : E d) 1 => profM d (kthAngle S 2 (u : E d)) / 3)
      (omega d) := (integrable_profM S 2).div_const 3
  have hC : Integrable (fun u : sphere (0 : E d) 1 => profP d (kthAngle S 3 (u : E d)) / 3)
      (omega d) := (integrable_profP S 3).div_const 3
  have hAB : Integrable (fun u : sphere (0 : E d) 1 =>
      -profM d (kthAngle S 1 (u : E d)) + profM d (kthAngle S 2 (u : E d)) / 3) (omega d) :=
    hA.add hB
  rw [integral_sub hAB hC, integral_add hA hB, integral_neg,
    integral_div, integral_div, PsiB, Mnear_two_eq_neg_Mlay hd, Mlay, Mlay, Play]

/-! ### Theorem C -/

/-- The 4-subcodes of an injective 5-tuple are the codes `E ∖ e_p`. -/
theorem image_succAbove {α : Type*} [DecidableEq α] {n : ℕ} (e : Fin (n + 1) → α)
    (hinj : Function.Injective e) (p : Fin (n + 1)) :
    Finset.univ.image (e ∘ p.succAbove) = (Finset.univ.image e).erase (e p) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Finset.mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne p i (hinj h), p.succAbove i, rfl⟩
  · rintro ⟨hx, i, rfl⟩
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (fun h : i = p => hx (h ▸ rfl))
    exact ⟨i', rfl⟩

/-- **Theorem C (`thm:subcode-B` `it:sb-four`, pass-7c label)**: for a 5-code `E` of pairwise
distinct points of `S^{d−1}`, `Σ_p Ψ_B(E ∖ e_p) ≤ 4 𝔐(E, 2)`. -/
theorem four_Mnear_ge_PsiB (hd : 1 ≤ d) (e : Fin 5 → E d) (hinj : Function.Injective e) :
    ∑ p : Fin 5, PsiB d (Finset.univ.image (e ∘ p.succAbove)) ≤
      4 * Mnear d (Finset.univ.image e) 2 := by
  classical
  set S := Finset.univ.image e with hSdef
  have hS : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ p : Fin 5, PsiB d (Finset.univ.image (e ∘ p.succAbove)) =
      ∑ η ∈ S, PsiB d (S.erase η) := by
    rw [Finset.sum_image fun x _ y _ h => hinj h]
    exact Finset.sum_congr rfl fun p _ => by rw [image_succAbove e hinj p]
  rw [hsum, Finset.sum_congr rfl fun η _ => PsiB_eq_integral hd (S.erase η),
    ← integral_finsetSum S fun η _ => integrable_psiBInt (S.erase η),
    Mnear_two_eq_neg_Mlay hd, Mlay, ← integral_neg, ← integral_const_mul]
  have h4 : Integrable (fun u : sphere (0 : E d) 1 => 4 * -profM d (kthAngle S 1 (u : E d)))
      (omega d) := (integrable_profM S 1).neg.const_mul 4
  refine integral_mono (integrable_finsetSum S fun η _ => integrable_psiBInt (S.erase η)) h4
    fun u => ?_
  simp only [psiBInt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_div]
  have h1 := sum_erase_kthAngle S (u : E d) (profM d) (j := 1) le_rfl (by omega)
  have h2 := sum_erase_kthAngle S (u : E d) (profM d) (j := 2) (by norm_num) (by omega)
  have h3 := sum_erase_kthAngle S (u : E d) (profP d) (j := 3) (by norm_num) (by omega)
  rw [hS] at h1 h2 h3
  norm_num at h1 h2 h3
  rw [h1, h2, h3]
  have hle := profM_le_profP d (kthAngle S 3 (u : E d))
  have hnn := profP_nonneg d (kthAngle S 4 (u : E d))
  linarith

end Sausage.Small.P55
