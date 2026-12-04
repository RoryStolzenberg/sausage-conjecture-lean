import SausageLean.Small.P55Subcode
import SausageLean.Small.K4PointDefs

/-!
# The order-statistic lift of the layer functionals (`lem:R1-lift` for every order statistic)

For a `j`-code `J ∘ e` in the image of a linear isometry `J : E j → E d` (`j + 1 ≤ d`) and a bounded
measurable profile `φ` of the angle, the layer integral `∫ φ(β_r(u)) dω_d` of `S^{d−1}` equals
`∫_{S^{j−1}} φ̃(c_r(x)) dω_j` (`integral_kthAngle_lift`). Here `c_r(x)` is the `r`-th LARGEST inner
product `⟨x, e_i⟩` (`kthCos`), and `φ̃ = liftProf j d φ` is the average of `φ(arccos(s cos ψ))`
against the law of the projection's polar angle `ψ`. This generalises the `k = 4` lift of the
nearest angle (`integral_psiTwo_lift`, `r = 1`, `j = 4`) to every order statistic and every `j`.

The route is the one of `lem:R1-lift`:
* `β_r(u) = arccos c_r(u)` on the sphere (`kthAngle_eq_arccos_kthCos`), since `arccos` reverses
  order;
* `c_r` depends on `u` only through its projection onto the `j`-space `K = range J`, because the
  inner products with the code are unchanged (`kthCos_congr`);
* the projection formula (`integral_starProjection`) writes the integral over `S(K)` with the polar
  weight in `ψ`;
* scaling by `cos ψ ≥ 0` preserves the ORDER of the inner products (`kthCos_smul`), so the inner
  integral is `φ̃` of `c_r` on `S(K)`;
* `J` carries `ω_j` to the normalised measure of `S(K)`.

For `1 ≤ r ≤ |D|` the order statistic `c_r` is characterised by `b ≤ c_r(x) ↔ #{η : b ≤ ⟨x, η⟩} ≥ r`
(`le_kthCos_iff`), the cosine form of `kthAngle_le_iff` and of `eq:layers`' equivalence
`N_{E,x} ≥ j ↔ β_{E,j} ≤ x`, which holds for `j ≤ k` only (beyond the card `β_j ≡ π` and
`c_r ≡ −1`). The lift is stated for `1 ≤ r ≤ j`, the range `1 ≤ j ≤ k` of `eq:layers` (here the code
size is `j` and the order `r`: the paper's `k` and `j`).
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Small.K4

variable {d : ℕ}

/-! ### The order statistics of the inner products -/

/-- `#{η ∈ D : b ≤ ⟨x, η⟩}`. -/
def countAbove (D : Finset (E d)) (x : E d) (b : ℝ) : ℕ :=
  (D.filter fun η => b ≤ ⟪x, η⟫).card

/-- The inner-product values `b = ⟨x, η⟩`, `η ∈ D`, with `#{η : b ≤ ⟨x, η⟩} ≥ r`. -/
def kthCosCands (D : Finset (E d)) (r : ℕ) (x : E d) : Finset ℝ :=
  (D.image fun η => ⟪x, η⟫).filter fun b => r ≤ countAbove D x b

/-- **`c_r(x)`, the `r`-th largest inner product `⟨x, η⟩`, `η ∈ D`** (counted with multiplicity), as
the greatest value `b` with `#{η : b ≤ ⟨x, η⟩} ≥ r`; `−1` beyond the card. For unit `x` and a code
of unit vectors, `β_r(x) = arccos c_r(x)` (`kthAngle_eq_arccos_kthCos`). -/
def kthCos (D : Finset (E d)) (r : ℕ) (x : E d) : ℝ :=
  if h : (kthCosCands D r x).Nonempty then (kthCosCands D r x).max' h else -1

theorem countAbove_anti (D : Finset (E d)) (x : E d) {b b' : ℝ} (h : b ≤ b') :
    countAbove D x b' ≤ countAbove D x b :=
  Finset.card_le_card (Finset.monotone_filter_right D fun _ _ hη => le_trans h hη)

theorem countAbove_le_card (D : Finset (E d)) (x : E d) (b : ℝ) : countAbove D x b ≤ D.card :=
  Finset.card_filter_le _ _

theorem kthCosCands_nonempty {D : Finset (E d)} {r : ℕ} (x : E d) (hr : r ≤ D.card)
    (hD : D.Nonempty) : (kthCosCands D r x).Nonempty := by
  obtain ⟨η, hη, hmin⟩ := Finset.exists_min_image D (fun η => ⟪x, η⟫) hD
  refine ⟨⟪x, η⟫, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hη, ?_⟩⟩
  have : countAbove D x ⟪x, η⟫ = D.card := by
    unfold countAbove
    rw [Finset.filter_true_of_mem fun η' hη' => hmin η' hη']
  omega

/-- **The defining property of `c_r`**: for `1 ≤ r ≤ |D|`, `b ≤ c_r(x) ↔ #{η : b ≤ ⟨x, η⟩} ≥ r`. -/
theorem le_kthCos_iff {D : Finset (E d)} {r : ℕ} (x : E d) (hr1 : 1 ≤ r) (hr : r ≤ D.card)
    (b : ℝ) : b ≤ kthCos D r x ↔ r ≤ countAbove D x b := by
  have hD : D.Nonempty := Finset.card_pos.1 (by omega)
  have hne := kthCosCands_nonempty x hr hD
  rw [kthCos, dite_eq_left hne]
  constructor
  · intro h
    have hm := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    exact hm.trans (countAbove_anti D x h)
  · intro h
    have hT : (D.filter fun η => b ≤ ⟪x, η⟫).Nonempty :=
      Finset.card_pos.1 (by unfold countAbove at h; omega)
    obtain ⟨η, hη, hmin⟩ := Finset.exists_min_image _ (fun η => ⟪x, η⟫) hT
    have hη' := Finset.mem_filter.1 hη
    have hcnt : countAbove D x ⟪x, η⟫ = countAbove D x b := by
      unfold countAbove
      congr 1
      refine Finset.filter_congr fun η' hη'D => ⟨fun h' => hη'.2.trans h', fun h' => ?_⟩
      exact hmin η' (Finset.mem_filter.2 ⟨hη'D, h'⟩)
    have hmem : ⟪x, η⟫ ∈ kthCosCands D r x :=
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hη'.1, hcnt ▸ h⟩
    exact hη'.2.trans (Finset.le_max' _ _ hmem)

/-- Beyond the card, `c_r ≡ −1`. -/
theorem kthCos_of_card_lt {D : Finset (E d)} {r : ℕ} (x : E d) (hr : D.card < r) :
    kthCos D r x = -1 := by
  have : ¬ (kthCosCands D r x).Nonempty := by
    rintro ⟨a, ha⟩
    have := (Finset.mem_filter.1 ha).2
    have := countAbove_le_card D x a
    omega
  rw [kthCos, dite_eq_right this]

/-- `c_r(x)` is one of the values `⟨x, η⟩` for `1 ≤ r ≤ |D|`. -/
theorem exists_kthCos_eq {D : Finset (E d)} {r : ℕ} (x : E d) (hr : r ≤ D.card)
    (hD : D.Nonempty) : ∃ η ∈ D, kthCos D r x = ⟪x, η⟫ := by
  have hne := kthCosCands_nonempty x hr hD
  obtain ⟨η, hη, heq⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1
  exact ⟨η, hη, by rw [kthCos, dite_eq_left hne, heq]⟩

/-- `c_r(x) ∈ [−1, 1]` for unit `x` and a code of unit vectors. -/
theorem kthCos_mem_Icc {D : Finset (E d)} (hD : ∀ η ∈ D, ‖η‖ = 1) (r : ℕ) {x : E d}
    (hx : ‖x‖ = 1) : kthCos D r x ∈ Icc (-1 : ℝ) 1 := by
  unfold kthCos
  split_ifs with h
  · obtain ⟨η, hη, heq⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.max'_mem _ h)).1
    rw [← heq]
    have hb := abs_real_inner_le_norm x η
    rw [hx, hD η hη, one_mul] at hb
    exact ⟨neg_le_of_abs_le hb, le_of_abs_le hb⟩
  · exact ⟨le_rfl, by norm_num⟩

/-- `c_r` sees `x` only through its inner products with the code. -/
theorem kthCos_congr {D : Finset (E d)} (r : ℕ) {x y : E d} (h : ∀ η ∈ D, ⟪x, η⟫ = ⟪y, η⟫) :
    kthCos D r x = kthCos D r y := by
  have hc : ∀ b, countAbove D x b = countAbove D y b := fun b => by
    unfold countAbove
    exact congrArg Finset.card (Finset.filter_congr fun η hη => by rw [h η hη])
  have hk : kthCosCands D r x = kthCosCands D r y := by
    unfold kthCosCands
    rw [Finset.image_congr fun η hη => h η hη]
    exact Finset.filter_congr fun b _ => by rw [hc b]
  unfold kthCos
  simp only [hk]

/-- Two reals with the same lower sets are equal. -/
private lemma aux_lift_eq_of_le_iff {a b : ℝ} (h : ∀ c, c ≤ a ↔ c ≤ b) : a = b :=
  le_antisymm ((h a).1 le_rfl) ((h b).2 le_rfl)

/-- **Scaling by `c ≥ 0` preserves the order of the inner products**: `c_r(c • x) = c · c_r(x)` for
`1 ≤ r ≤ |D|`. -/
theorem kthCos_smul {D : Finset (E d)} {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D.card) {c : ℝ}
    (hc : 0 ≤ c) (x : E d) : kthCos D r (c • x) = c * kthCos D r x := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, zero_mul]
    refine aux_lift_eq_of_le_iff fun b => ?_
    rw [le_kthCos_iff _ hr1 hr]
    unfold countAbove
    simp only [inner_zero_left]
    by_cases hb : b ≤ 0
    · rw [Finset.filter_true_of_mem fun _ _ => hb]
      exact ⟨fun _ => hb, fun _ => hr⟩
    · rw [Finset.filter_false_of_mem fun _ _ => hb, Finset.card_empty]
      exact ⟨fun h => by omega, fun h => absurd h hb⟩
  · refine aux_lift_eq_of_le_iff fun b => ?_
    rw [le_kthCos_iff _ hr1 hr, ← div_le_iff₀' hc, le_kthCos_iff _ hr1 hr]
    unfold countAbove
    simp only [real_inner_smul_left]
    have : ∀ η ∈ D, (b ≤ c * ⟪x, η⟫ ↔ b / c ≤ ⟪x, η⟫) := fun η _ => (div_le_iff₀' hc).symm
    rw [Finset.filter_congr this]

/-- The counts of a code given as an injective tuple are counts over the indices. -/
theorem countAbove_image {j : ℕ} {g : Fin j → E d} (hg : Function.Injective g) (x : E d) (b : ℝ) :
    countAbove (Finset.univ.image g) x b = (Finset.univ.filter fun i => b ≤ ⟪x, g i⟫).card := by
  unfold countAbove
  rw [Finset.filter_image, Finset.card_image_of_injective _ hg]

/-- `c_r` is carried along a linear isometry: `c_r^{J ∘ e}(J y) = c_r^{e}(y)`. -/
theorem kthCos_map {j : ℕ} (J : E j →ₗᵢ[ℝ] E d) {e : Fin j → E j} (hinj : Function.Injective e)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ j) (y : E j) :
    kthCos (Finset.univ.image (J ∘ e)) r (J y) = kthCos (Finset.univ.image e) r y := by
  have hJe : Function.Injective (J ∘ e) := J.injective.comp hinj
  have hc1 : (Finset.univ.image (J ∘ e)).card = j := by
    rw [Finset.card_image_of_injective _ hJe, Finset.card_univ, Fintype.card_fin]
  have hc2 : (Finset.univ.image e).card = j := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine aux_lift_eq_of_le_iff fun b => ?_
  rw [le_kthCos_iff _ hr1 (by rw [hc1]; exact hr), le_kthCos_iff _ hr1 (by rw [hc2]; exact hr),
    countAbove_image hJe,
    countAbove_image hinj]
  simp only [Function.comp_apply, LinearIsometry.inner_map_map]

/-- **`β_r = arccos c_r`** on the sphere, for a code of unit vectors and `r ≥ 1`. -/
theorem kthAngle_eq_arccos_kthCos {D : Finset (E d)} (hD : ∀ η ∈ D, ‖η‖ = 1) {r : ℕ}
    (hr1 : 1 ≤ r) {u : E d} (hu : ‖u‖ = 1) : kthAngle D r u = arccos (kthCos D r u) := by
  by_cases hr : r ≤ D.card
  · have hc := kthCos_mem_Icc hD r hu
    -- `arccos c ≤ y ↔ cos y ≤ c` for `c ∈ [−1, 1]`, `y ∈ [0, π]`
    have harc : ∀ {c y : ℝ}, c ∈ Icc (-1 : ℝ) 1 → y ∈ Icc 0 π → (arccos c ≤ y ↔ cos y ≤ c) := by
      intro c y hc hy
      have := Real.strictAntiOn_cos.le_iff_ge hy ⟨arccos_nonneg c, arccos_le_pi c⟩
      rw [cos_arccos hc.1 hc.2] at this
      exact this.symm
    have hiff : ∀ y ∈ Icc (0 : ℝ) π, (kthAngle D r u ≤ y ↔ arccos (kthCos D r u) ≤ y) := by
      intro y hy
      rw [kthAngle_le_iff u hr1 hr, harc hc hy, le_kthCos_iff u hr1 hr]
      have : countWithin D u y = countAbove D u (cos y) := by
        unfold countWithin countAbove
        refine congrArg Finset.card (Finset.filter_congr fun η hη => ?_)
        have hi := kthCos_mem_Icc (D := {η}) (by simpa using hD η hη) 1 hu
        have hb := abs_real_inner_le_norm u η
        rw [hu, hD η hη, one_mul] at hb
        rw [angle, hu, hD η hη, one_mul, div_one]
        exact harc ⟨neg_le_of_abs_le hb, le_of_abs_le hb⟩ hy
      rw [this]
    have h0 : kthAngle D r u ∈ Icc (0 : ℝ) π := ⟨kthAngle_nonneg _ _ _, kthAngle_le_pi _ _ _⟩
    have h1 : arccos (kthCos D r u) ∈ Icc (0 : ℝ) π := ⟨arccos_nonneg _, arccos_le_pi _⟩
    exact le_antisymm ((hiff _ h1).2 le_rfl) ((hiff _ h0).1 le_rfl)
  · push Not at hr
    rw [kthAngle_of_card_lt u hr, kthCos_of_card_lt u hr, arccos_neg_one]

/-- `x ↦ #{η : b ≤ ⟨x, η⟩}` is measurable. -/
theorem measurable_countAbove (D : Finset (E d)) (b : ℝ) :
    Measurable fun x : E d => countAbove D x b := by
  have h : (fun x : E d => countAbove D x b) =
      fun x : E d => ∑ η ∈ D, if b ≤ ⟪x, η⟫ then 1 else 0 := by
    funext x
    rw [countAbove, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum D fun η _ =>
    Measurable.ite (measurableSet_le measurable_const
      (continuous_id.inner continuous_const).measurable) measurable_const measurable_const

/-- `c_r` is measurable on the whole space. -/
theorem measurable_kthCos (D : Finset (E d)) (r : ℕ) : Measurable fun x : E d => kthCos D r x := by
  by_cases hr : 1 ≤ r ∧ r ≤ D.card
  · refine measurable_of_Ici fun b => ?_
    have hset : (fun x : E d => kthCos D r x) ⁻¹' Ici b =
        (fun x : E d => countAbove D x b) ⁻¹' Ici r := by
      ext x
      simp only [mem_preimage, mem_Ici]
      exact le_kthCos_iff x hr.1 hr.2 b
    rw [hset]
    exact measurable_countAbove D b MeasurableSet.of_discrete
  · rcases Nat.eq_zero_or_pos r with rfl | hr1
    · -- `r = 0`: every value qualifies, so `c_0 = c_1`
      have h0 : ∀ x : E d, kthCos D 0 x = kthCos D 1 x := by
        intro x
        have : kthCosCands D 0 x = kthCosCands D 1 x := by
          unfold kthCosCands
          refine Finset.filter_congr fun b hb => ⟨fun _ => ?_, fun _ => Nat.zero_le _⟩
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 hb
          exact Finset.card_pos.2 ⟨η, Finset.mem_filter.2 ⟨hη, le_rfl⟩⟩
        unfold kthCos
        simp only [this]
      simp only [h0]
      by_cases hD : 1 ≤ D.card
      · refine measurable_of_Ici fun b => ?_
        have hset : (fun x : E d => kthCos D 1 x) ⁻¹' Ici b =
            (fun x : E d => countAbove D x b) ⁻¹' Ici 1 := by
          ext x
          simp only [mem_preimage, mem_Ici]
          exact le_kthCos_iff x le_rfl hD b
        rw [hset]
        exact measurable_countAbove D b MeasurableSet.of_discrete
      · have : (fun x : E d => kthCos D 1 x) = fun _ => -1 := by
          funext x; exact kthCos_of_card_lt x (by omega)
        rw [this]; exact measurable_const
    · have : (fun x : E d => kthCos D r x) = fun _ => -1 := by
        funext x; exact kthCos_of_card_lt x (by omega)
      rw [this]; exact measurable_const

/-! ### The lifted profile -/

/-- **The lifted profile**
`φ̃(s) = ∫_0^{π/2} φ(arccos(s cos ψ)) cos^{j−1}ψ sin^{d−j−1}ψ dψ / B_{j,d}`: the average of `φ` over
the polar angle `ψ` of the projection of `S^{d−1}` onto a `j`-space (`lem:R1-lift`, the weight of
`integral_starProjection`). At `j = 4` and `φ = profM d` it is minus the `k = 4` lifted kernel
`liftPsi` (`liftProf_profM`). -/
def liftProf (j d : ℕ) (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ ψ in (0 : ℝ)..(π / 2), φ (arccos (cos ψ * s)) *
    (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1))) / projConst j d

/-- The polar weight `cos^{j−1}ψ sin^{d−j−1}ψ` is nonnegative on `[0, π/2]`. -/
private lemma aux_lift_weight_nonneg (j d : ℕ) {ψ : ℝ} (hψ : ψ ∈ Icc (0 : ℝ) (π / 2)) :
    0 ≤ cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1) :=
  mul_nonneg (pow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, pi_pos], hψ.2⟩) _)
    (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, pi_pos])) _)

private lemma aux_lift_continuous_weight (j d : ℕ) :
    Continuous fun ψ : ℝ => cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1) :=
  (continuous_cos.pow _).mul (continuous_sin.pow _)

/-- Two profiles that agree on `[0, π]` have the same lift. -/
theorem liftProf_congr (j d : ℕ) {φ φ' : ℝ → ℝ} (h : ∀ x, 0 ≤ x → x ≤ π → φ x = φ' x) :
    liftProf j d φ = liftProf j d φ' := by
  funext s
  unfold liftProf
  congr 1
  exact intervalIntegral.integral_congr fun ψ _ => by
    rw [h _ (arccos_nonneg _) (arccos_le_pi _)]

/-- The lift is linear: `(a φ + b φ')~ = a φ̃ + b φ̃′` for profiles bounded on `[0, π]`. -/
theorem liftProf_linear (j d : ℕ) {φ φ' : ℝ → ℝ} (hφ : Measurable φ) (hφ' : Measurable φ')
    {M M' : ℝ} (hM : ∀ x, 0 ≤ x → x ≤ π → |φ x| ≤ M) (hM' : ∀ x, 0 ≤ x → x ≤ π → |φ' x| ≤ M')
    (a b s : ℝ) :
    liftProf j d (fun x => a * φ x + b * φ' x) s =
      a * liftProf j d φ s + b * liftProf j d φ' s := by
  have hint : ∀ {g : ℝ → ℝ}, Measurable g → ∀ {C : ℝ}, (∀ x, 0 ≤ x → x ≤ π → |g x| ≤ C) →
      IntervalIntegrable (fun ψ => g (arccos (cos ψ * s)) *
        (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1))) volume 0 (π / 2) := by
    intro g hg C hC
    refine ((aux_lift_continuous_weight j d).intervalIntegrable 0 (π / 2)).const_mul C |>.mono_fun
      ((hg.comp (continuous_arccos.comp (continuous_cos.mul continuous_const)).measurable).mul
        (aux_lift_continuous_weight j d).measurable).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun ψ hψ => ?_)
    have hψ' : ψ ∈ Icc (0 : ℝ) (π / 2) := by
      rw [uIoc_of_le (by positivity)] at hψ; exact ⟨hψ.1.le, hψ.2⟩
    have hw := aux_lift_weight_nonneg j d hψ'
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (g _), abs_mul C, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right ((hC _ (arccos_nonneg _) (arccos_le_pi _)).trans
      (le_abs_self C)) hw
  unfold liftProf
  simp only [add_mul, mul_assoc]
  rw [intervalIntegral.integral_add ((hint hφ hM).const_mul a) ((hint hφ' hM').const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- `|φ̃| ≤ M` when `|φ| ≤ M` on `[0, π]`: the lift is an average. -/
theorem abs_liftProf_le (j d : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, 0 ≤ x → x ≤ π → |φ x| ≤ M) (s : ℝ) : |liftProf j d φ s| ≤ M := by
  have hB := projConst_pos j d
  have hcont := aux_lift_continuous_weight j d
  have hmeas : Measurable fun ψ : ℝ => φ (arccos (cos ψ * s)) *
      (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1)) :=
    (hφ.comp (continuous_arccos.comp (continuous_cos.mul continuous_const)).measurable).mul
      hcont.measurable
  have hle : |∫ ψ in (0 : ℝ)..(π / 2), φ (arccos (cos ψ * s)) *
      (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1))| ≤
      ∫ ψ in (0 : ℝ)..(π / 2), M * (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    refine intervalIntegral.integral_mono_on (by positivity) ?_
      ((continuous_const.mul hcont).intervalIntegrable 0 (π / 2)) ?_
    · refine (hcont.intervalIntegrable 0 (π / 2)).const_mul M |>.mono_fun ?_ ?_
      · exact hmeas.abs.aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun ψ hψ => ?_)
        have hψ' : ψ ∈ Icc (0 : ℝ) (π / 2) := by
          rw [uIoc_of_le (by positivity)] at hψ; exact ⟨hψ.1.le, hψ.2⟩
        have hw := aux_lift_weight_nonneg j d hψ'
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg hw, abs_mul,
          abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_right ((hM _ (arccos_nonneg _) (arccos_le_pi _)).trans
          (le_abs_self M)) hw
    · intro ψ hψ
      have hw := aux_lift_weight_nonneg j d hψ
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right (hM _ (arccos_nonneg _) (arccos_le_pi _)) hw
  rw [intervalIntegral.integral_const_mul] at hle
  unfold liftProf
  rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
  exact hle.trans_eq (by rw [projConst])

theorem measurable_liftProf (j d : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (liftProf j d φ) := by
  have hF : StronglyMeasurable (Function.uncurry fun (s ψ : ℝ) =>
      φ (arccos (cos ψ * s)) * (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1))) :=
    ((hφ.comp (continuous_arccos.comp
      ((continuous_cos.comp continuous_snd).mul continuous_fst)).measurable).mul
      (((continuous_cos.comp continuous_snd).pow _).mul
        ((continuous_sin.comp continuous_snd).pow _)).measurable).stronglyMeasurable
  have h : StronglyMeasurable fun s : ℝ => ∫ ψ in Ioc 0 (π / 2),
      φ (arccos (cos ψ * s)) * (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1)) :=
    hF.integral_prod_right' (ν := volume.restrict (Ioc 0 (π / 2)))
  have he : liftProf j d φ = fun s => (∫ ψ in Ioc 0 (π / 2),
      φ (arccos (cos ψ * s)) * (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1))) / projConst j d := by
    funext s
    unfold liftProf
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ π / 2 by positivity)]
  rw [he]
  exact h.measurable.div_const _

/-- `φ̃(s) = 0` for `s ≤ 0` when `φ` vanishes from `π/2` on (every layer profile does): every
`arccos(s cos ψ)` is at least `π/2` there. -/
theorem liftProf_of_nonpos (j d : ℕ) {φ : ℝ → ℝ} (hφ : ∀ x, π / 2 ≤ x → φ x = 0) {s : ℝ}
    (hs : s ≤ 0) : liftProf j d φ s = 0 := by
  unfold liftProf
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero,
    zero_div]
  intro ψ hψ
  rw [uIcc_of_le (by positivity)] at hψ
  have hc : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
  have : π / 2 ≤ arccos (cos ψ * s) := by
    rw [← arccos_zero]
    exact arccos_le_arccos (mul_nonpos_of_nonneg_of_nonpos hc hs)
  simp [hφ _ this]

/-- The `k = 4` integrand `psiTwo d` is minus the profile of `M_j`: `psiTwo d = −profM d`. -/
theorem psiTwo_eq_neg_profM (d : ℕ) (x : ℝ) : psiTwo d x = -profM d x := by
  unfold psiTwo profM psiW
  split_ifs with h1 h2 h2
  · exact absurd h1 (not_le.2 h2)
  · simp [wKernel, wRad_of_half_pi_le h1]
  · ring
  · exact absurd (not_lt.1 h2) h1

/-- At `j = 4` the lift of `M_j`'s profile is minus the `k = 4` lifted kernel:
`liftProf 4 d (profM d) = −Φ̃_d` (`liftPsi`), so the `k = 4` weight certificates of `Φ̃_d` serve the
layer `M_j` unchanged. -/
theorem liftProf_profM (d : ℕ) (s : ℝ) : liftProf 4 d (profM d) s = -liftPsi d s := by
  unfold liftProf liftPsi
  rw [← neg_div, ← intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_congr fun ψ _ => by rw [psiTwo_eq_neg_profM]; ring

/-! ### The lift -/

/-- `α`-free form of the scaling step, on `S(K)`. -/
private lemma aux_lift_inner_starProjection (K : Submodule ℝ (E d)) {η : E d} (hη : η ∈ K)
    (x : E d) : ⟪K.starProjection x, η⟫ = ⟪x, η⟫ := by
  have h := K.starProjection_inner_eq_zero x η hη
  rw [inner_sub_left] at h
  linarith

/-- **The order-statistic lift** (`lem:R1-lift` for the `r`-th order statistic of a `j`-code): for
unit, pairwise distinct `e_i ∈ E j`, a linear isometry `J : E j → E d` with `j + 1 ≤ d`,
`1 ≤ r ≤ j`, and a measurable profile `φ` bounded on `[0, π]`,
`∫_{S^{d−1}} φ(β_r^{J e}(u)) dω_d = ∫_{S^{j−1}} φ̃(c_r^{e}(x)) dω_j`, with `φ̃ = liftProf j d φ` and
`c_r` the `r`-th largest of the `⟨x, e_i⟩` (`kthCos`). -/
theorem integral_kthAngle_lift {j : ℕ} (hj : 1 ≤ j) (hjd : j + 1 ≤ d) (J : E j →ₗᵢ[ℝ] E d)
    (e : Fin j → E j) (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ j) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, 0 ≤ x → x ≤ π → |φ x| ≤ M) :
    ∫ u, φ (kthAngle (Finset.univ.image (J ∘ e)) r (u : E d)) ∂(omega d) =
      ∫ x, liftProf j d φ (kthCos (Finset.univ.image e) r (x : E j)) ∂(omega j) := by
  set D : Finset (E d) := Finset.univ.image (J ∘ e) with hDdef
  set K : Submodule ℝ (E d) := LinearMap.range J.toLinearMap with hKdef
  have hK : Module.finrank ℝ K = j := by
    rw [hKdef, LinearMap.finrank_range_of_inj J.injective, finrank_euclideanSpace_fin]
  have hDc : D.card = j := by
    rw [hDdef, Finset.card_image_of_injective _ (J.injective.comp hinj), Finset.card_univ,
      Fintype.card_fin]
  have hD : ∀ η ∈ D, ‖η‖ = 1 := by
    intro η hη
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
    simp [he i]
  have hDK : ∀ η ∈ D, η ∈ K := by
    intro η hη
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hη
    exact LinearMap.mem_range_self J.toLinearMap (e i)
  have hP : ∀ x : E d, kthCos D r (K.starProjection x) = kthCos D r x := fun x =>
    kthCos_congr r fun η hη => aux_lift_inner_starProjection K (hDK η hη) x
  set F : E d → ℝ := fun x => φ (arccos (kthCos D r x)) with hFdef
  have hFm : Measurable F :=
    hφ.comp (continuous_arccos.measurable.comp (measurable_kthCos D r))
  have hFM : ∀ x, |F x| ≤ M := fun x => hM _ (arccos_nonneg _) (arccos_le_pi _)
  have hL : ∫ u, φ (kthAngle D r (u : E d)) ∂(omega d) =
      ∫ u, F (K.starProjection (u : E d)) ∂(omega d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [F, hP]
    rw [kthAngle_eq_arccos_kthCos hD hr1 (mem_sphere_zero_iff_norm.1 u.2)]
  have hS := integral_starProjection K (by rw [hK]; exact hj) (by rw [hK]; exact hjd) hFm hFM
  rw [hK] at hS
  rw [hL, hS]
  -- the inner integral is the lifted profile of `c_r` on `S(K)`
  have hin : ∀ v : sphere (0 : K) 1,
      (∫ ψ in (0 : ℝ)..(π / 2), F (cos ψ • ((v : K) : E d)) *
        (cos ψ ^ (j - 1) * sin ψ ^ (d - j - 1))) / projConst j d =
        liftProf j d φ (kthCos D r ((v : K) : E d)) := by
    intro v
    unfold liftProf
    congr 1
    refine intervalIntegral.integral_congr fun ψ hψ => ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at hψ
    have hc : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hψ.1], hψ.2⟩
    simp only [F, kthCos_smul hr1 (hDc ▸ hr) hc]
  simp_rw [hin]
  -- transport `ω_j` to the normalised measure of `S(K)` along `J`
  set f : E j ≃ₗᵢ[ℝ] K := J.equivRange with hfdef
  let σ : sphere (0 : E j) 1 ≃ᵐ sphere (0 : K) 1 :=
    { toFun := fun y => ⟨f y, by simp⟩
      invFun := fun v => ⟨f.symm v, by simp⟩
      left_inv := fun y => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun v => Subtype.ext (f.apply_symm_apply _)
      measurable_toFun :=
        ((f.continuous.comp continuous_subtype_val).subtype_mk fun y => by simp).measurable
      measurable_invFun :=
        ((f.symm.continuous.comp continuous_subtype_val).subtype_mk fun v => by simp).measurable }
  have hσ : MeasurePreserving σ (omegaOf (E j)) (omegaOf K) := by
    refine ⟨σ.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply σ.measurable hs]
    exact omegaOf_preimage_linearIsometryEquiv f hs
  rw [omega_eq_omegaOf j, ← hσ.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show liftProf j d φ (kthCos D r ((f (y : E j) : K) : E d)) = _
  rw [hfdef, LinearIsometry.equivRange_apply_coe, hDdef, kthCos_map J hinj hr1 hr]

/-- The layer `M_r` of a lifted `j`-code: `M_r(J ∘ e) = ∫_{S^{j−1}} (profM d)~(c_r) dω_j`. -/
theorem Mlay_lift {j : ℕ} (hj : 1 ≤ j) (hjd : j + 1 ≤ d) (J : E j →ₗᵢ[ℝ] E d) (e : Fin j → E j)
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ j) :
    Mlay d (Finset.univ.image (J ∘ e)) r =
      ∫ x, liftProf j d (profM d) (kthCos (Finset.univ.image e) r (x : E j)) ∂(omega j) :=
  integral_kthAngle_lift hj hjd J e he hinj hr1 hr (measurable_profM d)
    (fun _ h0 hπ => abs_profM_le h0 hπ)

/-- The layer `P_r` of a lifted `j`-code: `P_r(J ∘ e) = ∫_{S^{j−1}} (profP d)~(c_r) dω_j`. -/
theorem Play_lift {j : ℕ} (hj : 1 ≤ j) (hjd : j + 1 ≤ d) (J : E j →ₗᵢ[ℝ] E d) (e : Fin j → E j)
    (he : ∀ i, ‖e i‖ = 1) (hinj : Function.Injective e) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ j) :
    Play d (Finset.univ.image (J ∘ e)) r =
      ∫ x, liftProf j d (profP d) (kthCos (Finset.univ.image e) r (x : E j)) ∂(omega j) :=
  integral_kthAngle_lift hj hjd J e he hinj hr1 hr (measurable_profP d)
    (fun _ h0 hπ => abs_profP_le h0 hπ)

end Sausage.Small.P55
