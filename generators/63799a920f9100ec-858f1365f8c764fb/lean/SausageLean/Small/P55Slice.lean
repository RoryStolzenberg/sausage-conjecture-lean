import SausageLean.Small.P55Lift
import SausageLean.Small.K4Glue
import SausageLean.Census.S2Caps
import SausageLean.Small.K4LatSlice

/-!
# The layer slices: the order statistics of a `j`-code as slice integrals of layer areas

On `S^{j−1}`, for unit pairwise distinct `e_i ∈ E j` and a bounded measurable `f` vanishing on
`(−∞, 0]` (the lift of every layer profile does, `liftProf_of_nonpos`),
`∫ f(c_r(x)) dω_j = Σ_i ∫_0^1 f(t) dens_j(t) (A_{r−1}^{(i)}(t) − A_r^{(i)}(t)) dt`
(`integral_kthCos_eq_layers`), with `dens_j(t) = (1 − t²)^{(j−3)/2} / ∫_0^π sin^{j−2}`
(`sliceDens`).

* **The rank.** `e_i` is the `r`-th nearest code point to `x` exactly when `r − 1` of the others are
  strictly nearer (`nearerCount`). Off the null great subspheres `{⟨x, e_i⟩ = ⟨x, e_k⟫}` the ranks
  are a permutation of `0, …, j − 1`, so `f(c_r(x)) = Σ_i [rank_i(x) = r − 1] f(⟨x, e_i⟩)`
  (`kthCos_eq_sum_rank`).
* **The slice** (`lem:slice`, `it:slice-int`). In geodesic polar coordinates about `e_i`,
  `x = t e_i + √(1 − t²) w`, the term of `e_i` is `f(t)` times the normalised measure of the `w` in
  the latitude sphere at which exactly `r − 1` others are strictly nearer. That is
  `A_{r−1}^{(i)}(t) − A_r^{(i)}(t)`, with the LAYER AREA `A_m^{(i)}(t)` the measure of the `w` at
  which AT LEAST `m` others are strictly nearer (`layerA`). Then `t = cos θ` on `(0, π/2]`; the half
  `θ ≥ π/2` drops because `f(cos θ) = 0` there.
* **The bracket's hypothesis.** Each `A_m^{(i)}` is non-increasing in `t` (`layerA_antitone`): the
  set of `θ` at which `e_k` is strictly nearer than `e_i` along a geodesic from `e_i` is an end
  interval of `[0, π]`, so each cap shrinks as `t` grows.

The functionals `𝔑` and `Ξ` of the cell `(5,5)` in the layer basis (`PsiB_eq_layers`,
`Xi2_eq_layers`) combine this with the lift (`integral_kthAngle_lift`) and `𝔐(E, 2) = −M₁(E)`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Small.K4 Sausage.Census.BonfLeaf.S2

variable {j : ℕ}

/-! ### Ranks and layer areas -/

/-- `#{k : ⟨x, e_i⟩ < ⟨x, e_k⟩}`, the number of code points strictly nearer to `x` than `e_i` (the
RANK of `e_i` at `x`, counted from `0`). -/
def nearerCount (e : Fin j → E j) (i : Fin j) (x : E j) : ℕ :=
  (Finset.univ.filter fun k => ⟪x, e i⟫ < ⟪x, e k⟫).card

/-- **The layer area `A_m^{(i)}(t)`**: the normalised measure of the latitude sphere at height
`t = ⟨x, e_i⟩` about `e_i` (`x = geod e_i w (arccos t)`, `w ∈ S(e_i^⊥)`) at which at least `m` code
points are strictly nearer to `x` than `e_i`. `A_0 = 1` (`layerA_zero`); `A_m = 0` for `m ≥ j`. -/
def layerA (e : Fin j → E j) (i : Fin j) (m : ℕ) (t : ℝ) : ℝ :=
  (omegaOf (ℝ ∙ e i)ᗮ).real
    {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 | m ≤ nearerCount e i (geod (e i) (w : E j) (arccos t))}

/-- `dens_j(t) = (1 − t²)^{(j−3)/2} / ∫_0^π sin^{j−2}`, the density of `t = ⟨x, e⟩` for `x` uniform
on `S^{j−1}` (`2/π √(1 − t²)` at `j = 4`, `1/2` at `j = 3`, `1/(π √(1 − t²))` at `j = 2`).
-/
def sliceDens (j : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ (((j : ℝ) - 3) / 2) / ∫ x in (0 : ℝ)..π, sin x ^ (j - 2)

/-- `e_i` is never strictly nearer than itself, so the rank is at most `j − 1`. -/
theorem nearerCount_lt (e : Fin j → E j) (i : Fin j) (x : E j) : nearerCount e i x < j := by
  have h : (Finset.univ.filter fun k => ⟪x, e i⟫ < ⟪x, e k⟫) ⊆ Finset.univ.erase i :=
    fun k hk => Finset.mem_erase.2 ⟨fun h => by subst h; simp at hk, Finset.mem_univ k⟩
  have := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have hj : 0 < j := Fin.pos i
  unfold nearerCount
  omega

/-- **The rank decomposition of `c_r`**: when the values `⟨x, e_i⟩` are pairwise distinct, exactly
one index has rank `r − 1`, and its value is `c_r(x)`. -/
theorem kthCos_eq_sum_rank {e : Fin j → E j} (hinj : Function.Injective e) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ j) {x : E j} (hx : ∀ i k, i ≠ k → ⟪x, e i⟫ ≠ ⟪x, e k⟫) (f : ℝ → ℝ) :
    f (kthCos (Finset.univ.image e) r x) =
      ∑ i, if nearerCount e i x = r - 1 then f ⟪x, e i⟫ else 0 := by
  -- the rank map is injective, hence onto `Fin j`
  set ρ : Fin j → Fin j := fun i => ⟨nearerCount e i x, nearerCount_lt e i x⟩ with hρ
  have hρinj : Function.Injective ρ := by
    intro i k hik
    by_contra hne
    have hv := hx i k hne
    have hlt : ∀ {a b : Fin j}, ⟪x, e a⟫ < ⟪x, e b⟫ → nearerCount e b x < nearerCount e a x := by
      intro a b hab
      refine Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ c, hab.trans (Finset.mem_filter.1 hc).2⟩
      · have := (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ b, hab⟩))).2
        exact lt_irrefl _ this
    have hik' : nearerCount e i x = nearerCount e k x := congrArg Fin.val hik
    rcases lt_or_gt_of_ne hv with h | h
    · exact absurd hik' (hlt h).ne'
    · exact absurd hik' (hlt h).ne
  obtain ⟨i₀, hi₀⟩ := (Finite.injective_iff_surjective.1 hρinj) ⟨r - 1, by omega⟩
  have hi₀' : nearerCount e i₀ x = r - 1 := congrArg Fin.val hi₀
  -- the value at rank `r − 1` is `c_r`
  have hcard : (Finset.univ.image e).card = j := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hval : kthCos (Finset.univ.image e) r x = ⟪x, e i₀⟫ := by
    refine eq_of_forall_le_iff fun b => ?_
    rw [le_kthCos_iff x hr1 (by rw [hcard]; exact hr), countAbove_image hinj]
    constructor
    · intro hb
      by_contra hlt
      push Not at hlt
      have hsub : (Finset.univ.filter fun k => b ≤ ⟪x, e k⟫) ⊆
          Finset.univ.filter fun k => ⟪x, e i₀⟫ < ⟪x, e k⟫ := fun k hk =>
        Finset.mem_filter.2 ⟨Finset.mem_univ k, hlt.trans_le (Finset.mem_filter.1 hk).2⟩
      have := Finset.card_le_card hsub
      unfold nearerCount at hi₀'
      omega
    · intro hb
      have hsub : insert i₀ (Finset.univ.filter fun k => ⟪x, e i₀⟫ < ⟪x, e k⟫) ⊆
          Finset.univ.filter fun k => b ≤ ⟪x, e k⟫ := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.trans (Finset.mem_filter.1 hk).2.le⟩
      have hni : i₀ ∉ Finset.univ.filter fun k => ⟪x, e i₀⟫ < ⟪x, e k⟫ := by simp
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hni] at this
      unfold nearerCount at hi₀'
      omega
  rw [hval, Finset.sum_eq_single i₀ (fun k _ hk => ?_) (fun h => (h (Finset.mem_univ _)).elim)]
  · simp [hi₀']
  have : nearerCount e k x ≠ r - 1 := fun h =>
    hk (hρinj (Fin.ext (by simp only [hρ]; rw [h, hi₀'])))
  simp [this]

/-! ### Measurability -/

theorem measurable_nearerCount (e : Fin j → E j) (i : Fin j) :
    Measurable fun u : sphere (0 : E j) 1 => nearerCount e i (u : E j) := by
  have h : (fun u : sphere (0 : E j) 1 => nearerCount e i (u : E j)) =
      fun u : sphere (0 : E j) 1 => ∑ k, if ⟪(u : E j), e i⟫ < ⟪(u : E j), e k⟫ then 1 else 0 := by
    funext u
    rw [nearerCount, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_lt (continuous_subtype_val.inner continuous_const).measurable
      (continuous_subtype_val.inner continuous_const).measurable) measurable_const measurable_const

theorem measurableSet_nearerCount_ge (e : Fin j → E j) (i : Fin j) (m : ℕ) :
    MeasurableSet {u : sphere (0 : E j) 1 | m ≤ nearerCount e i (u : E j)} :=
  measurable_nearerCount e i measurableSet_Ici

/-- `A_m^{(i)}` is the section at angle `arccos t` of the set `{rank_i ≥ m}`. -/
theorem layerA_eq_section (e : Fin j → E j) (he : ∀ i, ‖e i‖ = 1) (i : Fin j) (m : ℕ) (t : ℝ) :
    layerA e i m t = (omegaOf (ℝ ∙ e i)ᗮ).real
      {w | geodPolar (e i) (he i) (w, arccos t) ∈
        {u : sphere (0 : E j) 1 | m ≤ nearerCount e i (u : E j)}} := rfl

theorem measurable_layerA (e : Fin j → E j) (he : ∀ i, ‖e i‖ = 1) (i : Fin j) (m : ℕ) :
    Measurable (layerA e i m) := by
  have h : layerA e i m = (fun θ : ℝ => (omegaOf (ℝ ∙ e i)ᗮ).real
      {w | geodPolar (e i) (he i) (w, θ) ∈
        {u : sphere (0 : E j) 1 | m ≤ nearerCount e i (u : E j)}})
      ∘ arccos := by
    funext t; rfl
  rw [h]
  exact (measurable_section_geodPolar (he i) (measurableSet_nearerCount_ge e i m)).comp
    continuous_arccos.measurable

theorem layerA_nonneg (e : Fin j → E j) (i : Fin j) (m : ℕ) (t : ℝ) : 0 ≤ layerA e i m t :=
  measureReal_nonneg

theorem layerA_le_one (e : Fin j → E j) (i : Fin j) (m : ℕ) (t : ℝ) : layerA e i m t ≤ 1 := by
  unfold layerA
  rw [measureReal_def]
  have h1 : omegaOf (ℝ ∙ e i)ᗮ {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
      m ≤ nearerCount e i (geod (e i) (w : E j) (arccos t))} ≤ 1 := by
    refine (measure_mono (subset_univ _)).trans ?_
    by_cases hn : Nontrivial (ℝ ∙ e i)ᗮ
    · exact (omegaOf_univ).le
    · have : Subsingleton (ℝ ∙ e i)ᗮ := not_nontrivial_iff_subsingleton.1 hn
      have he : (univ : Set (sphere (0 : (ℝ ∙ e i)ᗮ) 1)) = ∅ := by
        refine eq_empty_of_forall_notMem fun w _ => ?_
        have h0 : (w : (ℝ ∙ e i)ᗮ) = 0 := Subsingleton.elim _ _
        have := norm_eq_of_mem_sphere w
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      rw [he, measure_empty]; exact zero_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

/-- `(ℝ ∙ η)ᗮ` is nontrivial in `E j`, `j ≥ 2`, for unit `η`. -/
theorem nontrivial_perp (hj : 2 ≤ j) {η : E j} (hη : ‖η‖ = 1) : Nontrivial (ℝ ∙ η)ᗮ := by
  have hη0 : η ≠ 0 := by rintro rfl; simp at hη
  have : Fact (Module.finrank ℝ (E j) = (j - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hfr : Module.finrank ℝ (ℝ ∙ η)ᗮ = j - 1 := Submodule.finrank_orthogonal_span_singleton hη0
  exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

/-- `A_0 = 1`. -/
theorem layerA_zero (hj : 2 ≤ j) (e : Fin j → E j) (he : ∀ i, ‖e i‖ = 1) (i : Fin j) (t : ℝ) :
    layerA e i 0 t = 1 := by
  have := nontrivial_perp hj (he i)
  unfold layerA
  simp only [zero_le, ofPred_true]
  exact probReal_univ

/-- `A_m = 0` for `m ≥ j`: at most `j − 1` points are nearer than `e_i`. -/
theorem layerA_of_le {e : Fin j → E j} (i : Fin j) {m : ℕ} (hm : j ≤ m) (t : ℝ) :
    layerA e i m t = 0 := by
  unfold layerA
  have : {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
      m ≤ nearerCount e i (geod (e i) (w : E j) (arccos t))} = ∅ :=
    eq_empty_of_forall_notMem fun w hw => by
      have := nearerCount_lt e i (geod (e i) (w : E j) (arccos t))
      simp only [mem_ofPred_eq] at hw
      omega
  rw [this, measureReal_empty]

/-- `A_m(1) = 0` for `m ≥ 1`: at `t = 1` the latitude sphere is the point `e_i`, where no code point
is strictly nearer (the upper end of the last cell of a node grid). -/
theorem layerA_at_one {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i : Fin j) {m : ℕ} (hm : 1 ≤ m) :
    layerA e i m 1 = 0 := by
  unfold layerA
  rw [arccos_one]
  have : {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
      m ≤ nearerCount e i (geod (e i) ((w : (ℝ ∙ e i)ᗮ) : E j) 0)} = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    simp only [mem_ofPred_eq, geod, cos_zero, sin_zero, one_smul, zero_smul, add_zero] at hw
    have h0 : nearerCount e i (e i) = 0 := by
      unfold nearerCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      have h1 := real_inner_le_norm (e i) (e k)
      rw [he i, he k, one_mul, real_inner_self_eq_norm_sq, he i, one_pow] at *
      linarith
    omega
  rw [this, measureReal_empty]

/-! ### Monotonicity: each cap shrinks as `t` grows -/

/-- Along a geodesic from `e_i`, once `e_k` is strictly nearer it stays strictly nearer: for
`θ' ≤ θ` in `[0, π]`, `⟨x(θ'), e_k − e_i⟩ > 0 → ⟨x(θ), e_k − e_i⟩ > 0`. -/
private lemma aux_slice_nearer_mono {η ζ w : E j} (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hηw : ⟪η, w⟫ = 0) {θ θ' : ℝ} (hθ' : 0 ≤ θ') (hθθ : θ' ≤ θ) (hθ : θ ≤ π)
    (h : ⟪geod η w θ', η⟫ < ⟪geod η w θ', ζ⟫) : ⟪geod η w θ, η⟫ < ⟪geod η w θ, ζ⟫ := by
  have hg : ⟪η, ζ⟫ ≤ 1 := by
    have := real_inner_le_norm η ζ
    rwa [hη, hζ, one_mul] at this
  set a := ⟪η, ζ⟫ - 1 with ha
  set s := ⟪w, ζ⟫ with hs
  have hval : ∀ φ, ⟪geod η w φ, ζ⟫ - ⟪geod η w φ, η⟫ = a * cos φ + s * sin φ := by
    intro φ
    rw [inner_geod_left hη hηw]
    simp only [geod, inner_add_left, real_inner_smul_left, ha, hs]
    ring
  have h' := hval θ'
  have hgoal := hval θ
  rw [← sub_pos] at h ⊢
  rw [h'] at h
  rw [hgoal]
  -- `h(θ) sin θ' − h(θ') sin θ = −a sin(θ − θ') ≥ 0`
  have hkey : (a * cos θ + s * sin θ) * sin θ' - (a * cos θ' + s * sin θ') * sin θ =
      -a * sin (θ - θ') := by
    rw [sin_sub]; ring
  have ha0 : a < 0 := by
    rcases hg.lt_or_eq with hlt | heq
    · linarith
    · exfalso
      have hζη : ζ = η := ((inner_eq_one_iff_of_norm_eq_one hη hζ).1 heq).symm
      have hs0 : s = 0 := by rw [hs, hζη, real_inner_comm]; exact hηw
      have ha' : a = 0 := by rw [ha, heq]; ring
      rw [hs0, ha'] at h
      simp at h
  have hsin : 0 ≤ sin (θ - θ') := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnn : 0 ≤ -a * sin (θ - θ') := mul_nonneg (by linarith) hsin
  have hs' : 0 ≤ sin θ' := sin_nonneg_of_nonneg_of_le_pi hθ' (by linarith)
  by_cases h0 : 0 < sin θ
  · by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hs', mul_pos h h0]
  · -- `sin θ = 0` on `[0, π]`: `θ = π`, or `θ = 0 = θ'`, where `h` fails
    have hθ0 : 0 ≤ θ := hθ'.trans hθθ
    rcases eq_or_lt_of_le hθ with hπ | hπ
    · rw [hπ, cos_pi, sin_pi]; linarith
    · rcases eq_or_lt_of_le hθ0 with h00 | h00
      · have : θ' = 0 := le_antisymm (h00 ▸ hθθ) hθ'
        rw [this, cos_zero, sin_zero] at h
        linarith
      · exact absurd (sin_pos_of_pos_of_lt_pi h00 hπ) h0

/-- **Each layer area is non-increasing in `t`** (the hypothesis of the monotone bracket): a point
strictly nearer than `e_i` at latitude angle `θ'` is strictly nearer at every `θ ∈ [θ', π]`. -/
theorem layerA_antitone {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i : Fin j) (m : ℕ) :
    Antitone (layerA e i m) := by
  intro t t' htt
  unfold layerA
  refine measureReal_mono fun w hw => ?_
  simp only [mem_ofPred_eq] at hw ⊢
  refine hw.trans (Finset.card_le_card fun k hk => ?_)
  have hk' := (Finset.mem_filter.1 hk).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
  have hwi : ⟪e i, ((w : (ℝ ∙ e i)ᗮ) : E j)⟫ = 0 := inner_orthogonal_singleton _
  exact aux_slice_nearer_mono (he i) (he k) hwi (arccos_nonneg t') (arccos_le_arccos htt)
    (arccos_le_pi t) hk'

/-! ### The slice decomposition -/

/-- `s · (s²)^{(j−3)/2} = s^{j−2}` for `s > 0`: the Jacobian of `t = cos θ` against the slice
density. -/
private lemma aux_slice_pow {s : ℝ} (hs : 0 < s) (hj : 2 ≤ j) :
    s * (s ^ 2) ^ (((j : ℝ) - 3) / 2) = s ^ (j - 2) := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s (j - 2),
    Nat.cast_sub hj]
  push_cast
  rw [show (2 : ℝ) * (((j : ℝ) - 3) / 2) = (j : ℝ) - 3 by ring]
  rw [show ((j : ℝ) - 2) = 1 + ((j : ℝ) - 3) by ring, Real.rpow_add hs, Real.rpow_one]

/-- `cos` maps `(0, π/2]` onto `[0, 1)`. -/
private lemma aux_slice_image_cos : cos '' Ioc 0 (π / 2) = Ico 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩, ?_⟩
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hx.2, pi_pos]) hx.1
    rwa [cos_zero] at this
  · rintro ⟨h0, h1⟩
    exact ⟨arccos t, ⟨arccos_pos.2 h1, arccos_le_pi_div_two.2 h0⟩,
      cos_arccos (by linarith) h1.le⟩

/-- **One index in geodesic polar coordinates about its point**: the term of `e_i` at rank `m`,
`∫ [rank_i = m] f(⟨x, e_i⟩) dω_j = ∫_0^1 f(t) dens_j(t) (A_m^{(i)}(t) − A_{m+1}^{(i)}(t)) dt`. -/
theorem integral_rank_eq_layer (hj : 2 ≤ j) {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i : Fin j)
    (m : ℕ) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (hf0 : ∀ s ≤ 0, f s = 0) :
    ∫ u, {u : sphere (0 : E j) 1 | nearerCount e i (u : E j) = m}.indicator
        (fun u : sphere (0 : E j) 1 => f ⟪(u : E j), e i⟫) u ∂(omega j) =
      ∫ t in (0 : ℝ)..1, f t * sliceDens j t * (layerA e i m t - layerA e i (m + 1) t) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set X : Set (sphere (0 : E j) 1) := {u | nearerCount e i (u : E j) = m} with hX
  have hXm : MeasurableSet X := measurable_nearerCount e i (measurableSet_singleton m)
  have hFm : Measurable (X.indicator fun u : sphere (0 : E j) 1 => f ⟪(u : E j), e i⟫) :=
    (hf.comp (continuous_subtype_val.inner continuous_const).measurable).indicator hXm
  have hFM : ∀ u, |X.indicator (fun u : sphere (0 : E j) 1 => f ⟪(u : E j), e i⟫) u| ≤ M := by
    intro u
    by_cases hu : u ∈ X
    · rw [indicator_of_mem hu]; exact hM _
    · rw [indicator_of_notMem hu, abs_zero]; exact hM0
  rw [integral_geodPolar' hj (he i) hFm hFM]
  -- the inner integral over the latitude sphere at angle `θ ∈ [0, π]`
  have hin : ∀ θ ∈ Icc (0 : ℝ) π,
      ∫ w, X.indicator (fun u : sphere (0 : E j) 1 => f ⟪(u : E j), e i⟫)
      (geodPolar (e i) (he i) (w, θ)) ∂(omegaOf (ℝ ∙ e i)ᗮ) =
        f (cos θ) * (layerA e i m (cos θ) - layerA e i (m + 1) (cos θ)) := by
    intro θ hθ
    set Y : Set (sphere (0 : (ℝ ∙ e i)ᗮ) 1) := {w | geodPolar (e i) (he i) (w, θ) ∈ X} with hY
    have hS : MeasurableSet Y :=
      hXm.preimage ((measurable_geodPolar (he i)).comp measurable_prodMk_right)
    have hfun : (fun w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 =>
        X.indicator (fun u : sphere (0 : E j) 1 => f ⟪(u : E j), e i⟫)
          (geodPolar (e i) (he i) (w, θ))) = Y.indicator (fun _ => f (cos θ)) := by
      funext w
      by_cases hw : geodPolar (e i) (he i) (w, θ) ∈ X
      · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ Y from hw), coe_geodPolar,
          inner_geod_left (he i) (inner_orthogonal_singleton (w : (ℝ ∙ e i)ᗮ))]
      · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ Y from hw)]
    rw [hfun, integral_indicator_const _ hS, smul_eq_mul, mul_comm]
    congr 1
    -- `{rank = m} = {rank ≥ m} \ {rank ≥ m + 1}`
    have harc : arccos (cos θ) = θ := arccos_cos hθ.1 hθ.2
    have hB : MeasurableSet {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 | geodPolar (e i) (he i) (w, θ) ∈
        {u : sphere (0 : E j) 1 | m + 1 ≤ nearerCount e i (u : E j)}} :=
      (measurableSet_nearerCount_ge e i (m + 1)).preimage
        ((measurable_geodPolar (he i)).comp measurable_prodMk_right)
    have hset : Y = {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 | geodPolar (e i) (he i) (w, θ) ∈
          {u : sphere (0 : E j) 1 | m ≤ nearerCount e i (u : E j)}} \
        {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 | geodPolar (e i) (he i) (w, θ) ∈
          {u : sphere (0 : E j) 1 | m + 1 ≤ nearerCount e i (u : E j)}} := by
      ext w
      simp only [hY, hX, mem_ofPred_eq, mem_sdiff]
      omega
    rw [hset, measureReal_sdiff (fun w hw => by simp only [mem_ofPred_eq] at hw ⊢; omega) hB,
      layerA_eq_section e he i m, layerA_eq_section e he i (m + 1), harc]
  rw [intervalIntegral.integral_congr (g := fun θ =>
      f (cos θ) * (layerA e i m (cos θ) - layerA e i (m + 1) (cos θ)) * sin θ ^ (j - 2))
    (fun θ hθ => by
      rw [uIcc_of_le pi_pos.le] at hθ
      simp only
      rw [hin θ hθ])]
  set k : ℝ → ℝ := fun θ =>
    f (cos θ) * (layerA e i m (cos θ) - layerA e i (m + 1) (cos θ)) * sin θ ^ (j - 2) with hk
  -- the half `[π/2, π]` contributes nothing: `cos ≤ 0` there
  have hhalf : ∫ θ in (0 : ℝ)..π, k θ = ∫ θ in Ioc 0 (π / 2), k θ := by
    rw [intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right (by linarith [pi_pos])) fun θ hθ => ?_
    have hθ2 : π / 2 < θ := by
      by_contra h
      exact hθ.2 ⟨hθ.1.1, not_lt.1 h⟩
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ2.le (by linarith [hθ.1.2, pi_pos])
    simp only [hk, hf0 _ hc, zero_mul]
  -- `t = cos θ` on `(0, π/2]`
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioc 0 (π / 2)) (f := cos)
    (f' := fun x => -sin x) measurableSet_Ioc (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt)
    (injOn_cos.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [pi_pos]))))
    (fun t => f t * sliceDens j t * (layerA e i m t - layerA e i (m + 1) t))
  rw [aux_slice_image_cos] at hcv
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc, hcv, hhalf,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
  have h0 : 0 < θ := hθ.1
  have hπ : θ < π := by linarith [hθ.2, pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hsc : 1 - cos θ ^ 2 = sin θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
  rw [abs_neg, abs_of_pos hs, smul_eq_mul]
  simp only [hk, sliceDens, hsc]
  rw [show sin θ * (f (cos θ) * ((sin θ ^ 2) ^ (((j : ℝ) - 3) / 2) /
      ∫ x in (0 : ℝ)..π, sin x ^ (j - 2)) * (layerA e i m (cos θ) - layerA e i (m + 1) (cos θ))) =
      f (cos θ) * (layerA e i m (cos θ) - layerA e i (m + 1) (cos θ)) *
        (sin θ * (sin θ ^ 2) ^ (((j : ℝ) - 3) / 2)) / ∫ x in (0 : ℝ)..π, sin x ^ (j - 2) by ring,
    aux_slice_pow hs hj]

/-- **The layer slice decomposition** (`lem:slice` per index, generalised from the nearest point to
every order statistic): for unit pairwise distinct `e_i ∈ E j`, `j ≥ 2`, `1 ≤ r ≤ j`, and a bounded
measurable `f` with `f = 0` on `(−∞, 0]`,
`∫_{S^{j−1}} f(c_r(x)) dω_j = Σ_i ∫_0^1 f(t) dens_j(t) (A_{r−1}^{(i)}(t) − A_r^{(i)}(t)) dt`. -/
theorem integral_kthCos_eq_layers (hj : 2 ≤ j) (e : Fin j → E j) (he : ∀ i, ‖e i‖ = 1)
    (hinj : Function.Injective e) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ j) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M) (hf0 : ∀ s ≤ 0, f s = 0) :
    ∫ x, f (kthCos (Finset.univ.image e) r (x : E j)) ∂(omega j) =
      ∑ i, ∫ t in (0 : ℝ)..1, f t * sliceDens j t * (layerA e i (r - 1) t - layerA e i r t) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set F : Fin j → sphere (0 : E j) 1 → ℝ := fun i =>
    {u : sphere (0 : E j) 1 | nearerCount e i (u : E j) = r - 1}.indicator
      (fun u : sphere (0 : E j) 1 => f ⟪(u : E j), e i⟫) with hF
  -- the ties `⟨x, e_i⟩ = ⟨x, e_k⟩` lie on null great subspheres
  set N : Set (sphere (0 : E j) 1) :=
    ⋃ i, ⋃ k, ⋃ (_ : i ≠ k), {u | ⟪(u : E j), e i - e k⟫ = 0} with hN
  have hN0 : omega j N = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun k => measure_iUnion_null fun hik =>
      omega_hyperplane_null (sub_ne_zero.2 (hinj.ne hik))
  have hae :
      (fun u : sphere (0 : E j) 1 => f (kthCos (Finset.univ.image e) r (u : E j))) =ᵐ[omega j]
      fun u => ∑ i, F i u := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with u hu
    have hx : ∀ i k, i ≠ k → ⟪(u : E j), e i⟫ ≠ ⟪(u : E j), e k⟫ := by
      intro i k hik heq
      refine hu (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hik, ?_⟩⟩⟩)
      show ⟪(u : E j), e i - e k⟫ = 0
      rw [inner_sub_right, heq, sub_self]
    rw [kthCos_eq_sum_rank hinj hr1 hr hx f]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : nearerCount e i (u : E j) = r - 1
    · simp only [hF]; rw [indicator_of_mem (show u ∈ {u : sphere (0 : E j) 1 |
        nearerCount e i (u : E j) = r - 1} from h)]; simp [h]
    · simp only [hF]; rw [indicator_of_notMem (show u ∉ {u : sphere (0 : E j) 1 |
        nearerCount e i (u : E j) = r - 1} from h)]; simp [h]
  have hint : ∀ i ∈ Finset.univ, Integrable (F i) (omega j) := by
    intro i _
    refine Integrable.of_bound ((hf.comp (continuous_subtype_val.inner
      continuous_const).measurable).indicator
        (measurable_nearerCount e i (measurableSet_singleton _))).aestronglyMeasurable
      M (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ {u : sphere (0 : E j) 1 | nearerCount e i (u : E j) = r - 1}
    · simp only [hF]; rw [indicator_of_mem hu]; exact hM _
    · simp only [hF]; rw [indicator_of_notMem hu, abs_zero]; exact hM0
  rw [integral_congr_ae hae, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := integral_rank_eq_layer hj he i (r - 1) hf hM hf0
  rwa [Nat.sub_add_cancel hr1] at h

/-! ### The slice densities, and the decomposition with each layer integrated alone -/

/-- `dens₄(t) = (2/π) √(1 − t²)`, the `k = 4` slice density (`wK4`'s factor). -/
theorem sliceDens_four (t : ℝ) : sliceDens 4 t = 2 / π * √(1 - t ^ 2) := by
  unfold sliceDens
  rw [show (((4 : ℕ) : ℝ) - 3) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    show (4 : ℕ) - 2 = 2 from rfl, integral_sin_sq]
  simp only [sin_zero, cos_zero, sin_pi, cos_pi, sub_zero, mul_neg, mul_one, neg_zero]
  field_simp
  ring

/-- `dens₃ ≡ 1/2`. -/
theorem sliceDens_three (t : ℝ) : sliceDens 3 t = 1 / 2 := by
  unfold sliceDens
  rw [show (((3 : ℕ) : ℝ) - 3) / 2 = 0 by norm_num, Real.rpow_zero,
    show (3 : ℕ) - 2 = 1 from rfl]
  simp only [pow_one, integral_sin, cos_zero, cos_pi]
  norm_num

/-- `dens₂(t) = 1/(π √(1 − t²))` on `[−1, 1]`. -/
theorem sliceDens_two {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    sliceDens 2 t = 1 / (π * √(1 - t ^ 2)) := by
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  unfold sliceDens
  rw [show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2) by norm_num, Real.rpow_neg h0, ← Real.sqrt_eq_rpow,
    show (2 : ℕ) - 2 = 0 from rfl]
  simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  field_simp

theorem measurable_sliceDens (j : ℕ) : Measurable (sliceDens j) :=
  ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).div_const _

/-- For `j ≥ 3` the density is bounded on `[−1, 1]`: `0 ≤ dens_j ≤ 1/∫_0^π sin^{j−2}`. -/
theorem sliceDens_mem_Icc (hj : 3 ≤ j) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    sliceDens j t ∈ Icc 0 (1 / ∫ x in (0 : ℝ)..π, sin x ^ (j - 2)) := by
  have hB : 0 < ∫ x in (0 : ℝ)..π, sin x ^ (j - 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_sin.pow _).intervalIntegrable _ _)
      (fun x hx => pow_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) _) pi_pos
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith
  have hc : 0 ≤ ((j : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  unfold sliceDens
  refine ⟨div_nonneg (Real.rpow_nonneg h0 _) hB.le, div_le_div_of_nonneg_right ?_ hB.le⟩
  exact Real.rpow_le_one h0 h1 hc

/-- For `j ≥ 3`, every layer piece `f · dens_j · A_m` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_layer (hj : 3 ≤ j) {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i : Fin j)
    (m : ℕ) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M) :
    IntervalIntegrable (fun t => f t * sliceDens j t * layerA e i m t) volume 0 1 := by
  set B := ∫ x in (0 : ℝ)..π, sin x ^ (j - 2)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine (intervalIntegrable_const (c := M * (1 / B))).mono_fun
    ((hf.mul (measurable_sliceDens j)).mul (measurable_layerA e he i m)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le zero_le_one] at ht
  have hd := sliceDens_mem_Icc hj ⟨by linarith [ht.1], ht.2⟩
  have hA0 := layerA_nonneg e i m t
  have hA1 := layerA_le_one e i m t
  have hB : 0 ≤ 1 / B := hd.1.trans hd.2
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM0 hB), abs_mul, abs_mul,
    abs_of_nonneg hd.1, abs_of_nonneg hA0]
  calc |f t| * sliceDens j t * layerA e i m t ≤ M * (1 / B) * 1 :=
        mul_le_mul (mul_le_mul (hM t) hd.2 hd.1 hM0) hA1 hA0 (mul_nonneg hM0 hB)
    _ = M * (1 / B) := mul_one _

/-- **The layer slice decomposition, layers apart** (`j ≥ 3`):
`∫ f(c_r) dω_j = Σ_i (∫_0^1 f dens_j A_{r−1}^{(i)} − ∫_0^1 f dens_j A_r^{(i)})`. -/
theorem integral_kthCos_eq_layers' (hj : 3 ≤ j) (e : Fin j → E j) (he : ∀ i, ‖e i‖ = 1)
    (hinj : Function.Injective e) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ j) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M) (hf0 : ∀ s ≤ 0, f s = 0) :
    ∫ x, f (kthCos (Finset.univ.image e) r (x : E j)) ∂(omega j) =
      ∑ i, ((∫ t in (0 : ℝ)..1, f t * sliceDens j t * layerA e i (r - 1) t) -
        ∫ t in (0 : ℝ)..1, f t * sliceDens j t * layerA e i r t) := by
  rw [integral_kthCos_eq_layers (by omega) e he hinj hr1 hr hf hM hf0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_sub (intervalIntegrable_layer hj he i _ hf hM)
    (intervalIntegrable_layer hj he i _ hf hM)]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-! ### `𝔑` (`PsiB`) and `Ξ` (`Xi2`) in the layer basis -/

/-- A layer profile's lift satisfies the slice hypotheses: measurable, bounded, zero on `(−∞, 0]`.
-/
theorem liftProf_slice_hyps (j d : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, 0 ≤ x → x ≤ π → |φ x| ≤ C) (hφ0 : ∀ x, π / 2 ≤ x → φ x = 0) :
    Measurable (liftProf j d φ) ∧ (∀ s, |liftProf j d φ s| ≤ C) ∧
      ∀ s ≤ 0, liftProf j d φ s = 0 :=
  ⟨measurable_liftProf j d hφ, abs_liftProf_le j d hφ hC, fun _ hs => liftProf_of_nonpos j d hφ0 hs⟩

theorem profM_of_le (d : ℕ) {x : ℝ} (hx : π / 2 ≤ x) : profM d x = 0 := by
  simp [profM, not_lt.2 hx]

theorem profP_of_le (d : ℕ) {x : ℝ} (hx : π / 2 ≤ x) : profP d x = 0 := by
  simp [profP, not_lt.2 hx]

/-- **The layer weights of `𝔑`** (`thm:subcode-B`'s functional in the layer basis): on the slice
`t = ⟨x, e_i⟩` of `S³`, `𝔑 = Σ_i ∫_0^1 Σ_{m=0}^{3} w_m(t) A_m^{(i)}(t) dt` with, in terms of the
lifts `ψ̃ = (profM d)~` and `ψ̃₊ = (profP d)~` (the lift of `ψ₊`, not the positive part of the
lift), `w₀ = −ψ̃ dens₄`, `w₁ = (4/3)ψ̃ dens₄`, `w₂ = −⅓(ψ̃ + ψ̃₊) dens₄`, `w₃ = ⅓ψ̃₊ dens₄`
(`Φ̃ = −ψ̃` is the `k = 4` lifted kernel, `liftProf_profM`). -/
def wPsiB (d m : ℕ) (t : ℝ) : ℝ :=
  sliceDens 4 t *
    match m with
    | 0 => -liftProf 4 d (profM d) t
    | 1 => 4 / 3 * liftProf 4 d (profM d) t
    | 2 => -(liftProf 4 d (profM d) t + liftProf 4 d (profP d) t) / 3
    | 3 => liftProf 4 d (profP d) t / 3
    | _ => 0

/-- `w₀` is the `k = 4` slice weight `w_d = Φ̃_d dens₄` (`wK4`), so its certificates carry over. -/
theorem wPsiB_zero (d : ℕ) (t : ℝ) : wPsiB d 0 t = wK4 d t := by
  simp only [wPsiB, wK4, liftProf_profM, sliceDens_four, neg_neg]
  ring

/-- `w₁ = −(4/3) w_d` (`wK4`). -/
theorem wPsiB_one (d : ℕ) (t : ℝ) : wPsiB d 1 t = -(4 / 3) * wK4 d t := by
  simp only [wPsiB, wK4, liftProf_profM, sliceDens_four]
  ring

/-- **`𝔑` of a lifted 4-code in the layer basis**: for unit pairwise distinct `e_i ∈ E 4` and a
linear isometry `J : E 4 → E d`, `d ≥ 5`, `𝔑(J ∘ e) = Σ_i Σ_{m=0}^{3} ∫_0^1 w_m(t) A_m^{(i)}(t) dt`
(`wPsiB`). -/
theorem PsiB_eq_layers (hd : 5 ≤ d) (J : E 4 →ₗᵢ[ℝ] E d) (e : Fin 4 → E 4) (he : ∀ i, ‖e i‖ = 1)
    (hinj : Function.Injective e) :
    PsiB d (Finset.univ.image (J ∘ e)) =
      ∑ i, ∑ m : Fin 4, ∫ t in (0 : ℝ)..1, wPsiB d m t * layerA e i m t := by
  set LM := liftProf 4 d (profM d)
  set LP := liftProf 4 d (profP d)
  obtain ⟨hMm, hMb, hM0⟩ := liftProf_slice_hyps 4 d (measurable_profM d)
    (fun _ h0 hπ => abs_profM_le h0 hπ) (fun _ hx => profM_of_le d hx)
  obtain ⟨hPm, hPb, hP0⟩ := liftProf_slice_hyps 4 d (measurable_profP d)
    (fun _ h0 hπ => abs_profP_le h0 hπ) (fun _ hx => profP_of_le d hx)
  have hlay : ∀ (L : ℝ → ℝ), Measurable L → ∀ {C : ℝ}, (∀ s, |L s| ≤ C) → (∀ s ≤ 0, L s = 0) →
      ∀ r, 1 ≤ r → r ≤ 4 → ∫ x, L (kthCos (Finset.univ.image e) r (x : E 4)) ∂(omega 4) =
        ∑ i, ((∫ t in (0 : ℝ)..1, L t * sliceDens 4 t * layerA e i (r - 1) t) -
          ∫ t in (0 : ℝ)..1, L t * sliceDens 4 t * layerA e i r t) :=
    fun L hL C hC hL0 r hr1 hr =>
      integral_kthCos_eq_layers' (by norm_num) e he hinj hr1 hr hL hC hL0
  rw [PsiB, Mnear_two_eq_neg_Mlay (by omega), Mlay_lift (by norm_num) hd J e he hinj le_rfl
      (by norm_num), Mlay_lift (by norm_num) hd J e he hinj (by norm_num) (by norm_num),
    Play_lift (by norm_num) hd J e he hinj (by norm_num) (by norm_num),
    hlay LM hMm hMb hM0 1 le_rfl (by norm_num), hlay LM hMm hMb hM0 2 (by norm_num) (by norm_num),
    hlay LP hPm hPb hP0 3 (by norm_num) (by norm_num)]
  simp only [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hI := fun (L : ℝ → ℝ) (hL : Measurable L) (C : ℝ) (hC : ∀ s, |L s| ≤ C) (m : ℕ) =>
    intervalIntegrable_layer (j := 4) (by norm_num) he i m hL hC
  rw [Fin.sum_univ_eq_sum_range (fun m => ∫ t in (0 : ℝ)..1, wPsiB d m t * layerA e i m t) 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, wPsiB]
  have e0 : ∫ t in (0 : ℝ)..1, sliceDens 4 t * -LM t * layerA e i 0 t =
      -∫ t in (0 : ℝ)..1, LM t * sliceDens 4 t * layerA e i 0 t := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t _ => by ring
  have e1 : ∫ t in (0 : ℝ)..1, sliceDens 4 t * (4 / 3 * LM t) * layerA e i 1 t =
      4 / 3 * ∫ t in (0 : ℝ)..1, LM t * sliceDens 4 t * layerA e i 1 t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have e2 : ∫ t in (0 : ℝ)..1, sliceDens 4 t * (-(LM t + LP t) / 3) * layerA e i 2 t =
      -(∫ t in (0 : ℝ)..1, LM t * sliceDens 4 t * layerA e i 2 t) / 3 -
        (∫ t in (0 : ℝ)..1, LP t * sliceDens 4 t * layerA e i 2 t) / 3 := by
    rw [intervalIntegral.integral_congr (g := fun t =>
        (-1 / 3) * (LM t * sliceDens 4 t * layerA e i 2 t) +
          (-1 / 3) * (LP t * sliceDens 4 t * layerA e i 2 t)) fun t _ => by simp only; ring,
      intervalIntegral.integral_add ((hI LM hMm _ hMb 2).const_mul _)
        ((hI LP hPm _ hPb 2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have e3 : ∫ t in (0 : ℝ)..1, sliceDens 4 t * (LP t / 3) * layerA e i 3 t =
      (∫ t in (0 : ℝ)..1, LP t * sliceDens 4 t * layerA e i 3 t) / 3 := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun t _ => by ring
  simp only [mul_assoc] at e0 e1 e2 e3 ⊢
  rw [e0, e1, e2, e3]
  simp only [show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
    show (3 : ℕ) - 1 = 2 from rfl]
  ring

theorem measurable_profXiWin (d : ℕ) : Measurable (profXiWin d) := by
  unfold profXiWin
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  refine (measurable_const.mul (measurable_const.add
    (Measurable.ite measurableSet_Iic (measurable_psiW d) measurable_const))).sub
    (measurable_const.mul ((measurable_const.mul
      (((measurable_wRad 2).comp (measurable_id.max measurable_const)).pow_const d)).sub
      measurable_const))

theorem profXiWin_of_le (d : ℕ) {x : ℝ} (hx : π / 2 ≤ x) : profXiWin d x = 0 := by
  simp [profXiWin, not_lt.2 hx]

/-- `|profXiWin| ≤ (3/2)(4 + 2K√2^d) + (3/4)(2K√2^d)` on `[0, π]` (crude, for integrability). -/
theorem abs_profXiWin_le {d : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    |profXiWin d x| ≤
      3 / 2 * (4 + 2 * (K d * Real.sqrt 2 ^ d)) + 3 / 4 * (2 * (K d * Real.sqrt 2 ^ d)) := by
  have hK := (K_pos d).le
  have hS : 0 ≤ K d * Real.sqrt 2 ^ d := mul_nonneg hK (pow_nonneg (Real.sqrt_nonneg 2) d)
  have hS1 : K d ≤ K d * Real.sqrt 2 ^ d :=
    le_mul_of_one_le_right hK (one_le_pow₀ (Real.one_le_sqrt.2 (by norm_num)))
  have hψ := abs_psiW_le (d := d) hx0 hxπ
  have hxm : 0 ≤ xMinus d := arccos_nonneg _
  set y := max x (π / 2 - xMinus d)
  have hy0 : 0 ≤ y := le_max_of_le_left hx0
  have hw0 : 0 ≤ wKernel d 2 y := pow_nonneg ((zero_le_one).trans
    (one_le_wRad le_rfl hy0 (max_le hxπ (by linarith [pi_pos])))) d
  have hw1 : wKernel d 2 y ≤ Real.sqrt 2 ^ d :=
    pow_le_pow_left₀ ((zero_le_one).trans (one_le_wRad le_rfl hy0 (max_le hxπ (by
      linarith [pi_pos])))) (wRad_le_sqrt_two hy0) d
  have hKw : |K d * wKernel d 2 y - K d| ≤ 2 * (K d * Real.sqrt 2 ^ d) := by
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left hw1 hK, mul_nonneg hK hw0]
  have hin : |(2 - K d) + (if x ≤ xMinus d then psiW d x else 0)| ≤
      4 + 2 * (K d * Real.sqrt 2 ^ d) := by
    have h1 : |(if x ≤ xMinus d then psiW d x else 0)| ≤ 2 + K d * Real.sqrt 2 ^ d := by
      split_ifs
      · exact hψ
      · rw [abs_zero]; positivity
    calc |(2 - K d) + (if x ≤ xMinus d then psiW d x else 0)|
        ≤ |2 - K d| + |(if x ≤ xMinus d then psiW d x else 0)| := abs_add_le _ _
      _ ≤ (2 + K d * Real.sqrt 2 ^ d) + (2 + K d * Real.sqrt 2 ^ d) := by
          refine add_le_add ?_ h1
          rw [abs_le]; constructor <;> linarith
      _ = 4 + 2 * (K d * Real.sqrt 2 ^ d) := by ring
  unfold profXiWin
  by_cases hx : x < π / 2
  · rw [ite_eq_left hx]
    calc |3 / 2 * ((2 - K d) + (if x ≤ xMinus d then psiW d x else 0)) -
          3 / 4 * (K d * wKernel d 2 y - K d)|
        ≤ |3 / 2 * ((2 - K d) + (if x ≤ xMinus d then psiW d x else 0))| +
          |3 / 4 * (K d * wKernel d 2 y - K d)| := abs_sub _ _
      _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
          exact add_le_add (mul_le_mul_of_nonneg_left hin (by norm_num))
            (mul_le_mul_of_nonneg_left hKw (by norm_num))
  · rw [ite_eq_right hx, abs_zero]; positivity

/-- **The layer weights of `Ξ`** (`lem:region3`'s 3-code functional in the layer basis): on the
slice of `S²`, `Ξ = Σ_i ∫_0^1 (w₁ A₁^{(i)} + w₂ A₂^{(i)}) dt` with `w₁ = ⅔ψ̃ dens₃` and
`w₂ = (−⅓ψ̃ − ψ̃₊ + W̃) dens₃`, `W̃` the lift of the window profile `profXiWin d`; `A₀` and `A₃`
carry no weight (`w₀ = w₃ = 0`; `A₃ ≡ 0` on a 3-code). -/
def wXi (d m : ℕ) (t : ℝ) : ℝ :=
  sliceDens 3 t *
    match m with
    | 1 => 2 / 3 * liftProf 3 d (profM d) t
    | 2 => -liftProf 3 d (profM d) t / 3 - liftProf 3 d (profP d) t + liftProf 3 d (profXiWin d) t
    | _ => 0

/-- **`Ξ` of a lifted 3-code in the layer basis**: for unit pairwise distinct `e_i ∈ E 3` and a
linear isometry `J : E 3 → E d`, `d ≥ 4`, `Ξ(J ∘ e) = Σ_i (∫_0^1 w₁ A₁^{(i)} + ∫_0^1 w₂ A₂^{(i)})`
(`wXi`). -/
theorem Xi2_eq_layers (hd : 4 ≤ d) (J : E 3 →ₗᵢ[ℝ] E d) (e : Fin 3 → E 3) (he : ∀ i, ‖e i‖ = 1)
    (hinj : Function.Injective e) :
    Xi2 d (Finset.univ.image (J ∘ e)) =
      ∑ i, ((∫ t in (0 : ℝ)..1, wXi d 1 t * layerA e i 1 t) +
        ∫ t in (0 : ℝ)..1, wXi d 2 t * layerA e i 2 t) := by
  set LM := liftProf 3 d (profM d)
  set LP := liftProf 3 d (profP d)
  set LW := liftProf 3 d (profXiWin d)
  obtain ⟨hMm, hMb, hM0⟩ := liftProf_slice_hyps 3 d (measurable_profM d)
    (fun _ h0 hπ => abs_profM_le h0 hπ) (fun _ hx => profM_of_le d hx)
  obtain ⟨hPm, hPb, hP0⟩ := liftProf_slice_hyps 3 d (measurable_profP d)
    (fun _ h0 hπ => abs_profP_le h0 hπ) (fun _ hx => profP_of_le d hx)
  obtain ⟨hWm, hWb, hW0⟩ := liftProf_slice_hyps 3 d (measurable_profXiWin d)
    (fun _ h0 hπ => abs_profXiWin_le h0 hπ) (fun _ hx => profXiWin_of_le d hx)
  have hlay : ∀ (L : ℝ → ℝ), Measurable L → ∀ {C : ℝ}, (∀ s, |L s| ≤ C) → (∀ s ≤ 0, L s = 0) →
      ∀ r, 1 ≤ r → r ≤ 3 → ∫ x, L (kthCos (Finset.univ.image e) r (x : E 3)) ∂(omega 3) =
        ∑ i, ((∫ t in (0 : ℝ)..1, L t * sliceDens 3 t * layerA e i (r - 1) t) -
          ∫ t in (0 : ℝ)..1, L t * sliceDens 3 t * layerA e i r t) :=
    fun L hL C hC hL0 r hr1 hr => integral_kthCos_eq_layers' le_rfl e he hinj hr1 hr hL hC hL0
  have hwin : ∫ u, profXiWin d (kthAngle (Finset.univ.image (J ∘ e)) 3 (u : E d)) ∂(omega d) =
      ∫ x, LW (kthCos (Finset.univ.image e) 3 (x : E 3)) ∂(omega 3) :=
    integral_kthAngle_lift (by norm_num) hd J e he hinj (by norm_num) le_rfl
      (measurable_profXiWin d) (fun _ h0 hπ => abs_profXiWin_le h0 hπ)
  rw [Xi2, hwin, Mlay_lift (by norm_num) hd J e he hinj (by norm_num) (by norm_num),
    Mlay_lift (by norm_num) hd J e he hinj (by norm_num) le_rfl,
    Play_lift (by norm_num) hd J e he hinj (by norm_num) le_rfl,
    hlay LM hMm hMb hM0 2 (by norm_num) (by norm_num), hlay LM hMm hMb hM0 3 (by norm_num) le_rfl,
    hlay LP hPm hPb hP0 3 (by norm_num) le_rfl, hlay LW hWm hWb hW0 3 (by norm_num) le_rfl]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : ∀ (L : ℝ → ℝ), ∫ t in (0 : ℝ)..1, L t * sliceDens 3 t * layerA e i 3 t = 0 :=
      fun L => by
    simp [layerA_of_le (e := e) i (le_refl 3)]
  have hI := fun (L : ℝ → ℝ) (hL : Measurable L) (C : ℝ) (hC : ∀ s, |L s| ≤ C) (m : ℕ) =>
    intervalIntegrable_layer (j := 3) le_rfl he i m hL hC
  have e1 : ∫ t in (0 : ℝ)..1, wXi d 1 t * layerA e i 1 t =
      2 / 3 * ∫ t in (0 : ℝ)..1, LM t * sliceDens 3 t * layerA e i 1 t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp only [wXi]; ring
  have e2 : ∫ t in (0 : ℝ)..1, wXi d 2 t * layerA e i 2 t =
      -(∫ t in (0 : ℝ)..1, LM t * sliceDens 3 t * layerA e i 2 t) / 3 -
        (∫ t in (0 : ℝ)..1, LP t * sliceDens 3 t * layerA e i 2 t) +
          ∫ t in (0 : ℝ)..1, LW t * sliceDens 3 t * layerA e i 2 t := by
    rw [intervalIntegral.integral_congr (g := fun t =>
        ((-1 / 3) * (LM t * sliceDens 3 t * layerA e i 2 t) +
          (-1) * (LP t * sliceDens 3 t * layerA e i 2 t)) +
            LW t * sliceDens 3 t * layerA e i 2 t) fun t _ => by simp only [wXi]; ring,
      intervalIntegral.integral_add (((hI LM hMm _ hMb 2).const_mul _).add
        ((hI LP hPm _ hPb 2).const_mul _)) (hI LW hWm _ hWb 2),
      intervalIntegral.integral_add ((hI LM hMm _ hMb 2).const_mul _)
        ((hI LP hPm _ hPb 2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [e1, e2, hz LM, hz LP, hz LW]
  simp only [show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
  ring

/-! ### The layer areas as regions of the latitude sphere

At height `t = ⟨x, e_i⟩`, `x = cos r · e_i + sin r · w`, the point `e_k` is strictly nearer than
`e_i` iff `w` lies in the OPEN cap `{⟨w, n_ik⟩ > μ b_ik}` of the latitude sphere, with
`μ = t/√(1 − t²)`, `b_ik = (1 − g_ik)/√(1 − g_ik²) = tan(γ_ik/2)` and `n_ik` the unit vector of
`e_k − g_ik e_i` (`nearer_iff_wall`; the closed complement is the Voronoi slice of
`sliceS_eq_region`). So `A_m^{(i)}` is the measure of the set of `w` lying in at least `m` of these
caps (`layerA_eq_wallCount`). -/

/-- The unit normal `n_ik` of the wall between `e_i` and `e_k`, in `e_i^⊥` (`wallNormal` at
`j = 4`). -/
def wallN (e : Fin j → E j) (i k : Fin j) : E j :=
  ‖e k - ⟪e k, e i⟫ • e i‖⁻¹ • (e k - ⟪e k, e i⟫ • e i)

/-- `b_ik = (1 − g_ik)/√(1 − g_ik²) = tan(γ_ik/2)` (`wallB` at `j = 4`). -/
def wallBj (e : Fin j → E j) (i k : Fin j) : ℝ :=
  (1 - ⟪e i, e k⟫) / √(1 - ⟪e i, e k⟫ ^ 2)

theorem wallN_four (e : Fin 4 → E 4) (i k : Fin 4) : wallN e i k = wallNormal e i k := rfl

theorem wallBj_four (e : Fin 4 → E 4) (i k : Fin 4) : wallBj e i k = wallB e i k := rfl

theorem wallN_mem {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i k : Fin j) :
    wallN e i k ∈ (ℝ ∙ e i)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  unfold wallN
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he i, real_inner_comm (e i) (e k)]
  ring

/-- **The open cap of a nearer point**: for `⟨e_i, e_k⟩ ∈ (−1, 1)`, `w ⊥ e_i` and `t ∈ [0, 1)`,
`e_k` is strictly nearer than `e_i` to `geod e_i w (arccos t)` iff `⟨w, n_ik⟩ > (t/√(1 − t²)) b_ik`.
-/
theorem nearer_iff_wall {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i k : Fin j)
    (hg : ⟪e i, e k⟫ ∈ Ioo (-1 : ℝ) 1) {w : E j} (hw : ⟪e i, w⟫ = 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ⟪geod (e i) w (arccos t), e i⟫ < ⟪geod (e i) w (arccos t), e k⟫ ↔
      t / √(1 - t ^ 2) * wallBj e i k < ⟪w, wallN e i k⟫ := by
  obtain ⟨hg0, hg1⟩ := hg
  set g := ⟪e i, e k⟫ with hgdef
  have hcr : cos (arccos t) = t := cos_arccos (by linarith) ht1.le
  have hsr : sin (arccos t) = √(1 - t ^ 2) := sin_arccos t
  have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 (by nlinarith)
  have hq : 0 < √(1 - g ^ 2) := sqrt_pos.2 (by nlinarith)
  have hN : ‖e k - ⟪e k, e i⟫ • e i‖ = √(1 - g ^ 2) := by
    have h : ‖e k - ⟪e k, e i⟫ • e i‖ ^ 2 = 1 - g ^ 2 := by
      rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he i, he k, real_inner_smul_right,
        real_inner_comm (e i) (e k), mul_one, sq_abs, hgdef]
      ring
    rw [← h, sqrt_sq (norm_nonneg _)]
  have hwk : ⟪w, e k⟫ = √(1 - g ^ 2) * ⟪w, wallN e i k⟫ := by
    unfold wallN
    have hwi' : ⟪w, e i⟫ = 0 := by rw [real_inner_comm]; exact hw
    rw [real_inner_smul_right, hN, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul, inner_sub_right,
      real_inner_smul_right, hwi', mul_zero, sub_zero]
  have hgi : ⟪geod (e i) w (arccos t), e i⟫ = t := by rw [inner_geod_left (he i) hw, hcr]
  have hgk : ⟪geod (e i) w (arccos t), e k⟫ = t * g + √(1 - t ^ 2) * ⟪w, e k⟫ := by
    unfold geod
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hcr, hsr, hgdef]
  rw [hgi, hgk, hwk, wallBj, ← hgdef, div_mul_div_comm, div_lt_iff₀ (mul_pos hs hq)]
  constructor <;> intro h <;> nlinarith

/-- **The layer area as a cap count on the latitude sphere**: for `t ∈ [0, 1)` and pair cosines of
`e_i` in `(−1, 1)`, `A_m^{(i)}(t)` is the normalised measure of the `w ∈ S(e_i^⊥)` lying in at least
`m` of the open caps `{⟨w, n_ik⟩ > (t/√(1 − t²)) b_ik}`, `k ≠ i`. -/
theorem layerA_eq_wallCount {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i : Fin j)
    (hg : ∀ k, k ≠ i → ⟪e i, e k⟫ ∈ Ioo (-1 : ℝ) 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    layerA e i m t = (omegaOf (ℝ ∙ e i)ᗮ).real {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
      m ≤ (Finset.univ.filter fun k =>
        k ≠ i ∧
          t / √(1 - t ^ 2) * wallBj e i k < ⟪((w : (ℝ ∙ e i)ᗮ) : E j), wallN e i k⟫).card} := by
  unfold layerA nearerCount
  congr 1
  ext w
  simp only [mem_ofPred_eq]
  have hwi : ⟪e i, ((w : (ℝ ∙ e i)ᗮ) : E j)⟫ = 0 := inner_orthogonal_singleton _
  rw [Finset.filter_congr fun k _ => show (⟪geod (e i) ((w : (ℝ ∙ e i)ᗮ) : E j) (arccos t), e i⟫ <
      ⟪geod (e i) ((w : (ℝ ∙ e i)ᗮ) : E j) (arccos t), e k⟫ ↔ k ≠ i ∧
        t / √(1 - t ^ 2) * wallBj e i k < ⟪((w : (ℝ ∙ e i)ᗮ) : E j), wallN e i k⟫) by
    by_cases hk : k = i
    · subst hk; simp
    · rw [nearer_iff_wall he i k (hg k hk) hwi ht0 ht1]; exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩]

/-- A filter over `Fin (n + 1)` that never holds at `i` counts over `i.succAbove`. -/
theorem card_filter_succAbove {n : ℕ} (i : Fin (n + 1)) (P : Fin (n + 1) → Prop) [DecidablePred P]
    (hi : ¬ P i) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun k : Fin n => P (i.succAbove k)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i, ite_eq_right hi, zero_add]

/-! ### Counting caps on a probability space: inclusion–exclusion in the layer basis -/

section Count

variable {α : Type*}

/-- The number of the predicates `P_k` holding at `a`, for `k : Fin 3`, as a sum of indicators. -/
private lemma aux_slice_card3 (P : Fin 3 → α → Prop) [∀ k, DecidablePred (P k)] (a : α) :
    (Finset.univ.filter fun k => P k a).card =
      (if P 0 a then 1 else 0) + (if P 1 a then 1 else 0) + (if P 2 a then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

/-- **At least two of three**: `μ{≥ 2} = μ(X₀∩X₁) + μ(X₀∩X₂) + μ(X₁∩X₂) − 2μ(X₀∩X₁∩X₂)` (pointwise
`[a + b + c ≥ 2] = ab + ac + bc − 2abc` on `{0, 1}`). -/
theorem real_two_of_three [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (P : Fin 3 → α → Prop) [∀ k, DecidablePred (P k)]
    (hP : ∀ k, MeasurableSet {a | P k a}) :
    μ.real {a | 2 ≤ (Finset.univ.filter fun k => P k a).card} =
      μ.real ({a | P 0 a} ∩ {a | P 1 a}) + μ.real ({a | P 0 a} ∩ {a | P 2 a}) +
        μ.real ({a | P 1 a} ∩ {a | P 2 a}) -
          2 * μ.real ({a | P 0 a} ∩ {a | P 1 a} ∩ {a | P 2 a}) := by
  have hS : MeasurableSet {a | 2 ≤ (Finset.univ.filter fun k => P k a).card} := by
    have : {a | 2 ≤ (Finset.univ.filter fun k => P k a).card} =
        ({a | P 0 a} ∩ {a | P 1 a}) ∪ ({a | P 0 a} ∩ {a | P 2 a}) ∪
          ({a | P 1 a} ∩ {a | P 2 a}) := by
      ext a
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
      rw [aux_slice_card3 P a]
      by_cases h0 : P 0 a <;> by_cases h1 : P 1 a <;> by_cases h2 : P 2 a <;> simp [h0, h1, h2]
    rw [this]
    exact (((hP 0).inter (hP 1)).union ((hP 0).inter (hP 2))).union ((hP 1).inter (hP 2))
  have h01 := (hP 0).inter (hP 1)
  have h02 := (hP 0).inter (hP 2)
  have h12 := (hP 1).inter (hP 2)
  have h012 := ((hP 0).inter (hP 1)).inter (hP 2)
  rw [← integral_indicator_one hS, ← integral_indicator_one h01, ← integral_indicator_one h02,
    ← integral_indicator_one h12, ← integral_indicator_one h012, ← integral_const_mul,
    ← integral_add ((integrable_const _).indicator h01) ((integrable_const _).indicator h02),
    ← integral_add (((integrable_const _).indicator h01).add ((integrable_const _).indicator h02))
      ((integrable_const _).indicator h12),
    ← integral_sub ((((integrable_const _).indicator h01).add
      ((integrable_const _).indicator h02)).add ((integrable_const _).indicator h12))
      (((integrable_const _).indicator h012).const_mul _)]
  congr 1
  funext a
  simp only [indicator, mem_ofPred_eq, mem_inter_iff, Pi.one_apply]
  rw [aux_slice_card3 P a]
  by_cases h0 : P 0 a <;> by_cases h1 : P 1 a <;> by_cases h2 : P 2 a <;> simp [h0, h1, h2]
  all_goals norm_num

/-- **All three**: `{≥ 3} = X₀ ∩ X₁ ∩ X₂`. -/
theorem setOf_three_of_three (P : Fin 3 → α → Prop) [∀ k, DecidablePred (P k)] :
    {a | 3 ≤ (Finset.univ.filter fun k => P k a).card} =
      {a | P 0 a} ∩ {a | P 1 a} ∩ {a | P 2 a} := by
  ext a
  simp only [mem_ofPred_eq, mem_inter_iff]
  rw [aux_slice_card3 P a]
  by_cases h0 : P 0 a <;> by_cases h1 : P 1 a <;> by_cases h2 : P 2 a <;> simp [h0, h1, h2]

/-- **At least one**: `{≥ 1}` is the complement of `{no P_k}`. -/
theorem setOf_one_le_card {n : ℕ} (P : Fin n → α → Prop) [∀ k, DecidablePred (P k)] :
    {a | 1 ≤ (Finset.univ.filter fun k => P k a).card} = {a | ∀ k, ¬ P k a}ᶜ := by
  ext a
  simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_not, Nat.one_le_iff_ne_zero, ne_eq,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]

/-- **Both of two**: `{≥ 2} = X₀ ∩ X₁` over `Fin 2`. -/
theorem setOf_two_of_two (P : Fin 2 → α → Prop) [∀ k, DecidablePred (P k)] :
    {a | 2 ≤ (Finset.univ.filter fun k => P k a).card} = {a | P 0 a} ∩ {a | P 1 a} := by
  ext a
  simp only [mem_ofPred_eq, mem_inter_iff]
  rw [Finset.card_filter, Fin.sum_univ_two]
  by_cases h0 : P 0 a <;> by_cases h1 : P 1 a <;> simp [h0, h1]

end Count

/-! ### The layer areas of a 4-code as regions of `S²`

On `S²` (`E 3`, through the isometry `perpIso` of `e_i^⊥`, with the cell's normals `cellNormals`),
at `t = μ/√(1 + μ²)`, the layer areas are the measures of "at least `m` of three open caps". With
the closed caps `C_k = capT n_k (μ b_{i, j_k})`, whose boundary circles are null
(`omega_circle_null`):
* `A₁ = 1 − s{w : ⟨w, n_k⟩ ≤ μ b_k, k = 0, 1, 2}`, the complement of the Voronoi slice
  (`layerA_four_one`, the region `regionL_sound` encloses);
* `A₂ = Σ_{k<l} s(C_k ∩ C_l) − 2 s(C₀ ∩ C₁ ∩ C₂)` (`layerA_four_two`, the lenses
  `pairOf_lens2_sound` encloses and the triple);
* `A₃ = s(C₀ ∩ C₁ ∩ C₂)` (`layerA_four_three`). -/

theorem measurableSet_capCount {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {N : ℕ} (n : Fin N → V) (c : Fin N → ℝ) (m : ℕ) :
    MeasurableSet
      {w : sphere (0 : V) 1 | m ≤ (Finset.univ.filter fun k => c k < ⟪(w : V), n k⟫).card} := by
  have h : Measurable fun w : sphere (0 : V) 1 =>
      (Finset.univ.filter fun k => c k < ⟪(w : V), n k⟫).card := by
    have : (fun w : sphere (0 : V) 1 => (Finset.univ.filter fun k => c k < ⟪(w : V), n k⟫).card) =
        fun w : sphere (0 : V) 1 => ∑ k, if c k < ⟪(w : V), n k⟫ then 1 else 0 := by
      funext w; rw [Finset.card_filter]
    rw [this]
    exact Finset.measurable_sum _ fun k _ => Measurable.ite (measurableSet_lt measurable_const
      (continuous_subtype_val.inner continuous_const).measurable) measurable_const measurable_const
  exact h measurableSet_Ici

/-- The open cap `{c < ⟨w, n⟩}` and the closed cap `capT n c` of `S²` differ by a null circle. -/
theorem openCap_ae_eq_capT {n : E 3} (hn : ‖n‖ = 1) (c : ℝ) :
    {w : Sph | c < ⟪(w : E 3), n⟫} =ᵐ[omega 3] capT n c := by
  refine ae_eq_set.2 ⟨?_, measure_mono_null (fun w hw => ?_) (omega_circle_null hn c)⟩
  · rw [show {w : Sph | c < ⟪(w : E 3), n⟫} \ capT n c = ∅ from
      eq_empty_of_forall_notMem fun w hw => hw.2 (show c ≤ ⟪(w : E 3), n⟫ from le_of_lt hw.1),
      measure_empty]
  · obtain ⟨h1, h2⟩ := hw
    simp only [capT, mem_ofPred_eq] at h1 h2 ⊢
    exact le_antisymm (not_lt.1 h2) h1

section Four

variable {e : Fin 4 → E 4}

/-- **The layer areas of a 4-code as cap counts on `S²`**: for `μ ≥ 0` and the pair cosines of cell
`i` in `(−1, 1)`, `A_m^{(i)}(μ/√(1 + μ²))` is the normalised measure of the `w ∈ S²` lying in at
least `m` of the open caps `{⟨w, n_k⟩ > μ b_{i, j_k}}` (the cell's normals `cellNormals`,
`j_k = i.succAbove k`). -/
theorem layerA_eq_capCount3 (he : ∀ i, ‖e i‖ = 1) (i : Fin 4)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) :
    layerA e i m (μ / √(1 + μ ^ 2)) = (omega 3).real {w : sphere (0 : E 3) 1 |
      m ≤ (Finset.univ.filter fun k : Fin 3 =>
        μ * wallB e i (i.succAbove k) < ⟪(w : E 3), cellNormals he i k⟫).card} := by
  obtain ⟨ht0, ht1, hrat⟩ := tau_props hμ
  have hg' : ∀ k, k ≠ i → ⟪e i, e k⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro k hk
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    exact hg k'
  rw [layerA_eq_wallCount he i hg' ht0 ht1 m, hrat, omega_eq_omegaOf, measureReal_def,
    measureReal_def, ← omegaOf_preimage_linearIsometryEquiv (perpIso (he i))
      (measurableSet_capCount _ _ m)]
  congr 2
  ext w
  simp only [mem_ofPred_eq, mem_preimage, cellNormals, LinearIsometryEquiv.inner_map_map]
  rw [card_filter_succAbove i _ (by simp)]
  have : ∀ k : Fin 3, (i.succAbove k ≠ i ∧ μ * wallBj e i (i.succAbove k) <
      ⟪((w : (ℝ ∙ e i)ᗮ) : E 4), wallN e i (i.succAbove k)⟫) ↔
      μ * wallB e i (i.succAbove k) < ⟪(w : (ℝ ∙ e i)ᗮ),
        (⟨wallNormal e i (i.succAbove k), wallNormal_mem he i _⟩ : (ℝ ∙ e i)ᗮ)⟫ :=
    fun k => ⟨fun h => h.2, fun h => ⟨Fin.succAbove_ne i k, h⟩⟩
  rw [Finset.filter_congr fun k _ => this k]

/-- The cell's normals are unit when its pair cosines lie in `(−1, 1)`. -/
theorem norm_cellNormals_of_Ioo (he : ∀ i, ‖e i‖ = 1) (i : Fin 4)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) (k : Fin 3) : ‖cellNormals he i k‖ = 1 :=
  norm_cellNormals he i k (sqrt_pos.2 (by nlinarith [(hg k).1, (hg k).2]))

/-- **`A₁` is the complement of the Voronoi slice**: `A₁^{(i)} = 1 − s{w : ⟨w, n_k⟩ ≤ μ b_k ∀ k}`.
-/
theorem layerA_four_one (he : ∀ i, ‖e i‖ = 1) (i : Fin 4)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    layerA e i 1 (μ / √(1 + μ ^ 2)) = 1 - (omega 3).real {w : sphere (0 : E 3) 1 |
      ∀ k, ⟪(w : E 3), cellNormals he i k⟫ ≤ μ * wallB e i (i.succAbove k)} := by
  have : IsProbabilityMeasure (omega 3) := omegaOf_isProbabilityMeasure
  rw [layerA_eq_capCount3 he i hg hμ, setOf_one_le_card, measureReal_compl
    (measurableSet_region3 _ _ |> fun h => by simpa only [not_lt] using h), probReal_univ]
  simp only [not_lt]

/-- **`A₃` is the triple intersection** of the closed caps. -/
theorem layerA_four_three (he : ∀ i, ‖e i‖ = 1) (i : Fin 4)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    layerA e i 3 (μ / √(1 + μ ^ 2)) = (omega 3).real
      (capT (cellNormals he i 0) (μ * wallB e i (i.succAbove 0)) ∩
        capT (cellNormals he i 1) (μ * wallB e i (i.succAbove 1)) ∩
          capT (cellNormals he i 2) (μ * wallB e i (i.succAbove 2))) := by
  have hn := norm_cellNormals_of_Ioo he i hg
  rw [layerA_eq_capCount3 he i hg hμ, setOf_three_of_three (fun k (w : sphere (0 : E 3) 1) =>
    μ * wallB e i (i.succAbove k) < ⟪(w : E 3), cellNormals he i k⟫)]
  exact measureReal_congr (((openCap_ae_eq_capT (hn 0) _).inter (openCap_ae_eq_capT (hn 1) _)).inter
    (openCap_ae_eq_capT (hn 2) _))

/-- **`A₂` from the lenses and the triple**: `A₂ = Σ_{k<l} s(C_k ∩ C_l) − 2 s(C₀ ∩ C₁ ∩ C₂)`. -/
theorem layerA_four_two (he : ∀ i, ‖e i‖ = 1) (i : Fin 4)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    layerA e i 2 (μ / √(1 + μ ^ 2)) =
      (omega 3).real (capT (cellNormals he i 0) (μ * wallB e i (i.succAbove 0)) ∩
          capT (cellNormals he i 1) (μ * wallB e i (i.succAbove 1))) +
        (omega 3).real (capT (cellNormals he i 0) (μ * wallB e i (i.succAbove 0)) ∩
          capT (cellNormals he i 2) (μ * wallB e i (i.succAbove 2))) +
        (omega 3).real (capT (cellNormals he i 1) (μ * wallB e i (i.succAbove 1)) ∩
          capT (cellNormals he i 2) (μ * wallB e i (i.succAbove 2))) -
        2 * (omega 3).real (capT (cellNormals he i 0) (μ * wallB e i (i.succAbove 0)) ∩
          capT (cellNormals he i 1) (μ * wallB e i (i.succAbove 1)) ∩
            capT (cellNormals he i 2) (μ * wallB e i (i.succAbove 2))) := by
  have : IsProbabilityMeasure (omega 3) := omegaOf_isProbabilityMeasure
  have hn := norm_cellNormals_of_Ioo he i hg
  have hO := fun k => openCap_ae_eq_capT (hn k) (μ * wallB e i (i.succAbove k))
  rw [layerA_eq_capCount3 he i hg hμ, real_two_of_three (fun k (w : sphere (0 : E 3) 1) =>
      μ * wallB e i (i.succAbove k) < ⟪(w : E 3), cellNormals he i k⟫)
      (fun k => measurableSet_lt measurable_const
        (continuous_subtype_val.inner continuous_const).measurable),
    measureReal_congr ((hO 0).inter (hO 1)), measureReal_congr ((hO 0).inter (hO 2)),
    measureReal_congr ((hO 1).inter (hO 2)), measureReal_congr (((hO 0).inter (hO 1)).inter (hO 2))]

/-- **`A₁` is one minus the `k = 4` Voronoi slice**: `A₁^{(i)}(t) = 1 − S_i(t)` (`sliceS`), at every
`t`. -/
theorem layerA_one_eq_sliceS (he : ∀ i, ‖e i‖ = 1) (i : Fin 4) (t : ℝ) :
    layerA e i 1 t = 1 - sliceS e i t := by
  have := nontrivial_perp (j := 4) (by norm_num) (he i)
  have hE : ∀ η ∈ Finset.univ.image e, ‖η‖ = 1 := by
    intro η hη
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hη
    exact he k
  have hV : MeasurableSet {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
      geodPolar (e i) (he i) (w, arccos t) ∈ sphVoronoiS (Finset.univ.image e) (e i)} :=
    (measurableSet_sphVoronoiS hE (he i)).preimage
      ((measurable_geodPolar (he i)).comp measurable_prodMk_right)
  have hc : layerA e i 1 t = (omegaOf (ℝ ∙ e i)ᗮ).real {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
      geodPolar (e i) (he i) (w, arccos t) ∈ sphVoronoiS (Finset.univ.image e) (e i)}ᶜ := by
    unfold layerA
    congr 1
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, sphVoronoiS, coe_geodPolar]
    rw [mem_sphVoronoi_iff hE (he i) (norm_geod_of_mem_sphere (he i) w _), Nat.one_le_iff_ne_zero,
      ne_eq, nearerCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h hall
      exact h fun k _ => not_lt.2 (hall (e k) (Finset.mem_image_of_mem e (Finset.mem_univ k)))
    · intro h hall
      refine h fun η hη => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hη
      exact not_lt.1 (hall (Finset.mem_univ k))
  rw [hc, measureReal_compl hV, probReal_univ]
  rfl

end Four

/-! ### The layer areas of a 3-code as arcs of the latitude circle

For a 3-code the latitude sphere about `e_i` is the circle `S(e_i^⊥)`, and the two other points cut
open ARCS `{⟨w, u_k⟩ > μ b_k}` of half-width `a_k = arccos(μ b_k)` about the unit wall normals `u_k`
(`arcNormal`). With `ov` the overlap of two arcs (`ovR`, `omegaOf_two_arcs`):
`A₂ = ov(a₀, a₁, δ)/2π` and `A₁ = (2a₀ + 2a₁ − ov(a₀, a₁, δ))/2π`, `cos δ = ⟨u₀, u₁⟩`
(`layerA_three_two`, `layerA_three_one`). -/

/-- `‖e_k − g e_i‖ = √(1 − g²)` for unit `e_i, e_k`, `g = ⟨e_i, e_k⟩`. -/
theorem norm_wallVec {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i k : Fin j) :
    ‖e k - ⟪e k, e i⟫ • e i‖ = √(1 - ⟪e i, e k⟫ ^ 2) := by
  have h : ‖e k - ⟪e k, e i⟫ • e i‖ ^ 2 = 1 - ⟪e i, e k⟫ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he i, he k, real_inner_smul_right,
      real_inner_comm (e i) (e k), mul_one, sq_abs]
    ring
  rw [← h, sqrt_sq (norm_nonneg _)]

theorem norm_wallN {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i k : Fin j)
    (hg : ⟪e i, e k⟫ ∈ Ioo (-1 : ℝ) 1) : ‖wallN e i k‖ = 1 := by
  have hq : 0 < √(1 - ⟪e i, e k⟫ ^ 2) := sqrt_pos.2 (by nlinarith [hg.1, hg.2])
  unfold wallN
  rw [norm_smul, norm_inv, norm_norm, norm_wallVec he i k]
  exact inv_mul_cancel₀ hq.ne'

/-- The wall normals' Gram: `⟨n_ik, n_il⟩ = (g_kl − g_ik g_il)/(√(1 − g_ik²) √(1 − g_il²))`. -/
theorem inner_wallN {e : Fin j → E j} (he : ∀ i, ‖e i‖ = 1) (i k l : Fin j)
    (hk : 0 < √(1 - ⟪e i, e k⟫ ^ 2)) (hl : 0 < √(1 - ⟪e i, e l⟫ ^ 2)) :
    ⟪wallN e i k, wallN e i l⟫ = (⟪e k, e l⟫ - ⟪e i, e k⟫ * ⟪e i, e l⟫) /
      (√(1 - ⟪e i, e k⟫ ^ 2) * √(1 - ⟪e i, e l⟫ ^ 2)) := by
  unfold wallN
  rw [norm_wallVec he i k, norm_wallVec he i l, real_inner_smul_left, real_inner_smul_right]
  have hi : ⟪e i, e i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he i]; norm_num
  have hin : ⟪e k - ⟪e k, e i⟫ • e i, e l - ⟪e l, e i⟫ • e i⟫ =
      ⟪e k, e l⟫ - ⟪e i, e k⟫ * ⟪e i, e l⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hi,
      real_inner_comm (e i) (e k), real_inner_comm (e i) (e l)]
    ring
  rw [hin]
  field_simp

/-- `b_ik ≥ 0` for `⟨e_i, e_k⟩ ∈ (−1, 1)`. -/
theorem wallBj_nonneg {e : Fin j → E j} {i k : Fin j} (hg : ⟪e i, e k⟫ ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ wallBj e i k :=
  div_nonneg (by linarith [hg.2]) (sqrt_nonneg _)

section Circle

variable {n₀ : E 3}

/-- **One arc**: `s{v ∈ S(n₀ᗮ) : κ ≤ ⟨v, u⟩} = arccos κ / π` for unit `u ∈ n₀ᗮ`. -/
theorem omegaOf_arc (h0 : ‖n₀‖ = 1) {u : (ℝ ∙ n₀)ᗮ} (hu : ‖u‖ = 1) (κ : ℝ) :
    (omegaOf (ℝ ∙ n₀)ᗮ).real {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} =
      arccos κ / π := by
  have h := Sausage.Small.K4Lat.omegaOf_two_arcs h0 hu hu κ (-1)
  have hset :
      {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫ ∧ -1 ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} =
      {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} := by
    ext v
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    have hb := abs_real_inner_le_norm (v : (ℝ ∙ n₀)ᗮ) u
    rw [norm_eq_of_mem_sphere v, hu, one_mul] at hb
    exact neg_le_of_abs_le hb
  rw [hset] at h
  rw [h, real_inner_self_eq_norm_sq, hu, one_pow, arccos_one, arccos_neg_one]
  have ha0 := arccos_nonneg κ
  have haπ := arccos_le_pi κ
  have hov : Sausage.Small.K4Lat.ovR (arccos κ) π 0 = 2 * arccos κ := by
    unfold Sausage.Small.K4Lat.ovR
    rw [min_eq_left (by linarith : arccos κ ≤ 0 + π), max_eq_left (by linarith : 0 - π ≤ -arccos κ),
      max_eq_right (by linarith : (0 : ℝ) ≤ arccos κ - -arccos κ),
      max_eq_left (by linarith : arccos κ + π + 0 - 2 * π ≤ 0)]
    ring
  rw [hov]
  field_simp

/-- A level set `{⟨v, u⟩ = κ}` of the circle `S(n₀ᗮ)` is null: it lies in arcs of measure
`(arccos κ − arccos(κ + ε))/π` for every `ε > 0`. -/
theorem omegaOf_circle_level_null (h0 : ‖n₀‖ = 1) {u : (ℝ ∙ n₀)ᗮ} (hu : ‖u‖ = 1) (κ : ℝ) :
    omegaOf (ℝ ∙ n₀)ᗮ {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫ = κ} = 0 := by
  have hmeas : ∀ c : ℝ, MeasurableSet {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | c ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} :=
    fun c => measurableSet_le measurable_const
      (continuous_subtype_val.inner continuous_const).measurable
  have hbound : ∀ ε > 0, (omegaOf (ℝ ∙ n₀)ᗮ).real
      {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫ = κ} ≤
        (arccos κ - arccos (κ + ε)) / π := by
    intro ε hε
    have hsub : {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫ = κ} ⊆
        {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} \
          {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ + ε ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} := by
      intro v hv
      simp only [mem_ofPred_eq, mem_sdiff] at hv ⊢
      exact ⟨hv.ge, by linarith⟩
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_sdiff (fun v hv => by simp only [mem_ofPred_eq] at hv ⊢; linarith) (hmeas _),
      omegaOf_arc h0 hu, omegaOf_arc h0 hu]
    ring_nf
    exact le_rfl
  have hlim : Filter.Tendsto (fun ε => (arccos κ - arccos (κ + ε)) / π) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have hc : Continuous fun ε : ℝ => (arccos κ - arccos (κ + ε)) / π := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hle := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  exact (measureReal_eq_zero_iff).1 (le_antisymm hle measureReal_nonneg)

/-- The open arc `{κ < ⟨v, u⟩}` and the closed arc `{κ ≤ ⟨v, u⟩}` differ by a null set. -/
theorem openArc_ae_eq (h0 : ‖n₀‖ = 1) {u : (ℝ ∙ n₀)ᗮ} (hu : ‖u‖ = 1) (κ : ℝ) :
    {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ < ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} =ᵐ[omegaOf (ℝ ∙ n₀)ᗮ]
      {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} := by
  refine ae_eq_set.2 ⟨?_, measure_mono_null (fun v hv => ?_) (omegaOf_circle_level_null h0 hu κ)⟩
  · rw [show {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ < ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} \
        {v : sphere (0 : (ℝ ∙ n₀)ᗮ) 1 | κ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫} = ∅ from
      eq_empty_of_forall_notMem fun v hv =>
        hv.2 (show κ ≤ ⟪(v : (ℝ ∙ n₀)ᗮ), u⟫ from le_of_lt hv.1), measure_empty]
  · obtain ⟨h1, h2⟩ := hv
    simp only [mem_ofPred_eq] at h1 h2 ⊢
    exact le_antisymm (not_lt.1 h2) h1

end Circle

section Three

variable {e : Fin 3 → E 3}

/-- The unit wall normal `u_k = n_{i, j_k}` (`j_k = i.succAbove k`) as a point of the plane `e_i^⊥`.
-/
def arcNormal (he : ∀ i, ‖e i‖ = 1) (i : Fin 3) (k : Fin 2) : (ℝ ∙ e i)ᗮ :=
  ⟨wallN e i (i.succAbove k), wallN_mem he i _⟩

theorem norm_arcNormal (he : ∀ i, ‖e i‖ = 1) (i : Fin 3)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) (k : Fin 2) : ‖arcNormal he i k‖ = 1 := by
  unfold arcNormal
  exact norm_wallN he i _ (hg k)

/-- **The layer areas of a 3-code as arc counts**: for `μ ≥ 0` and the pair cosines of `e_i` in
`(−1, 1)`, `A_m^{(i)}(μ/√(1 + μ²))` is the measure of the `w ∈ S(e_i^⊥)` lying in at least `m` of
the open arcs `{⟨w, u_k⟩ > μ b_{i, j_k}}`. -/
theorem layerA_eq_arcCount (he : ∀ i, ‖e i‖ = 1) (i : Fin 3)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) :
    layerA e i m (μ / √(1 + μ ^ 2)) = (omegaOf (ℝ ∙ e i)ᗮ).real {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
      m ≤ (Finset.univ.filter fun k : Fin 2 =>
        μ * wallBj e i (i.succAbove k) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i k⟫).card} := by
  obtain ⟨ht0, ht1, hrat⟩ := tau_props hμ
  have hg' : ∀ k, k ≠ i → ⟪e i, e k⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro k hk
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
    exact hg k'
  rw [layerA_eq_wallCount he i hg' ht0 ht1 m, hrat]
  congr 1
  ext w
  simp only [mem_ofPred_eq]
  rw [card_filter_succAbove i _ (by simp)]
  have : ∀ k : Fin 2, (i.succAbove k ≠ i ∧ μ * wallBj e i (i.succAbove k) <
      ⟪((w : (ℝ ∙ e i)ᗮ) : E 3), wallN e i (i.succAbove k)⟫) ↔
      μ * wallBj e i (i.succAbove k) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i k⟫ :=
    fun k => ⟨fun h => h.2, fun h => ⟨Fin.succAbove_ne i k, h⟩⟩
  rw [Finset.filter_congr fun k _ => this k]

/-- **`A₂` of a 3-code is the overlap of the two arcs**: `A₂ = ov(a₀, a₁, δ)/2π`,
`a_k = arccos(μ b_k)`, `cos δ = ⟨u₀, u₁⟩`. -/
theorem layerA_three_two (he : ∀ i, ‖e i‖ = 1) (i : Fin 3)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    layerA e i 2 (μ / √(1 + μ ^ 2)) =
      Sausage.Small.K4Lat.ovR (arccos (μ * wallBj e i (i.succAbove 0)))
        (arccos (μ * wallBj e i (i.succAbove 1)))
        (arccos ⟪arcNormal he i 0, arcNormal he i 1⟫) / (2 * π) := by
  have hn := norm_arcNormal he i hg
  rw [layerA_eq_arcCount he i hg hμ, setOf_two_of_two (fun k (w : sphere (0 : (ℝ ∙ e i)ᗮ) 1) =>
      μ * wallBj e i (i.succAbove k) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i k⟫),
    measureReal_congr ((openArc_ae_eq (he i) (hn 0) _).inter (openArc_ae_eq (he i) (hn 1) _))]
  exact Sausage.Small.K4Lat.omegaOf_two_arcs (he i) (hn 0) (hn 1) _ _

/-- **`A₁` of a 3-code is the union of the two arcs**: `A₁ = (2a₀ + 2a₁ − ov(a₀, a₁, δ))/2π`. -/
theorem layerA_three_one (he : ∀ i, ‖e i‖ = 1) (i : Fin 3)
    (hg : ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    layerA e i 1 (μ / √(1 + μ ^ 2)) =
      (2 * arccos (μ * wallBj e i (i.succAbove 0)) + 2 * arccos (μ * wallBj e i (i.succAbove 1)) -
        Sausage.Small.K4Lat.ovR (arccos (μ * wallBj e i (i.succAbove 0)))
          (arccos (μ * wallBj e i (i.succAbove 1)))
          (arccos ⟪arcNormal he i 0, arcNormal he i 1⟫)) / (2 * π) := by
  have := nontrivial_perp (j := 3) (by norm_num) (he i)
  have hn := norm_arcNormal he i hg
  set O : Fin 2 → Set (sphere (0 : (ℝ ∙ e i)ᗮ) 1) := fun k =>
    {w | μ * wallBj e i (i.succAbove k) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i k⟫} with hO
  have hOm : ∀ k, MeasurableSet (O k) := fun k =>
    measurableSet_lt measurable_const (continuous_subtype_val.inner continuous_const).measurable
  have hset : {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 | 1 ≤ (Finset.univ.filter fun k : Fin 2 =>
      μ * wallBj e i (i.succAbove k) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i k⟫).card} = O 0 ∪ O 1 := by
    ext w
    simp only [hO, mem_ofPred_eq, mem_union]
    rw [Finset.card_filter, Fin.sum_univ_two]
    by_cases h0 : μ * wallBj e i (i.succAbove 0) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i 0⟫ <;>
      by_cases h1 : μ * wallBj e i (i.succAbove 1) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i 1⟫ <;>
      simp only [h0, h1, ↓reduceIte] <;> norm_num
  have hu := measureReal_union_add_inter (μ := omegaOf (ℝ ∙ e i)ᗮ) (s := O 0) (hOm 1)
  have h2 := layerA_three_two he i hg hμ
  rw [layerA_eq_arcCount he i hg hμ, setOf_two_of_two (fun k (w : sphere (0 : (ℝ ∙ e i)ᗮ) 1) =>
    μ * wallBj e i (i.succAbove k) < ⟪(w : (ℝ ∙ e i)ᗮ), arcNormal he i k⟫)] at h2
  have h2' : (omegaOf (ℝ ∙ e i)ᗮ).real (O 0 ∩ O 1) = Sausage.Small.K4Lat.ovR
      (arccos (μ * wallBj e i (i.succAbove 0))) (arccos (μ * wallBj e i (i.succAbove 1)))
      (arccos ⟪arcNormal he i 0, arcNormal he i 1⟫) / (2 * π) := h2
  have e0 : (omegaOf (ℝ ∙ e i)ᗮ).real (O 0) = arccos (μ * wallBj e i (i.succAbove 0)) / π := by
    rw [measureReal_congr (openArc_ae_eq (he i) (hn 0) _), omegaOf_arc (he i) (hn 0)]
  have e1 : (omegaOf (ℝ ∙ e i)ᗮ).real (O 1) = arccos (μ * wallBj e i (i.succAbove 1)) / π := by
    rw [measureReal_congr (openArc_ae_eq (he i) (hn 1) _), omegaOf_arc (he i) (hn 1)]
  rw [layerA_eq_arcCount he i hg hμ, hset,
    show (omegaOf (ℝ ∙ e i)ᗮ).real (O 0 ∪ O 1) = (omegaOf (ℝ ∙ e i)ᗮ).real (O 0) +
      (omegaOf (ℝ ∙ e i)ᗮ).real (O 1) - (omegaOf (ℝ ∙ e i)ᗮ).real (O 0 ∩ O 1) by linarith [hu],
    e0, e1, h2']
  have hπ := pi_pos
  field_simp

end Three

/-! ### The layer area of a pair: the latitude sphere is `S⁰`

For a pair the latitude sphere about `e_i` is the two-point sphere `{±u}` of the line `e_i^⊥`, and
the other point is strictly nearer at exactly one of them, `u = n_ik`, iff `μ b_ik < 1`, i.e.
`t < √((1 + g)/2) = cos(γ/2)` (`g = cos γ`). So `A₁^{(i)}(t) = ½ · [t < cos(γ/2)]`
(`layerA_two_one`), and `∫_{S¹} f(c₂) dω₂ = ∫_0^{cos(γ/2)} f(t) dt / (π √(1 − t²))`
(`integral_kthCos_pair`), the reduction of `λ`'s lens integral. -/

section Two

variable {e : Fin 2 → E 2}

/-- A nonzero vector is not its own negative. -/
private lemma aux_slice_ne_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x : V}
    (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel x
  exact hx ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The unit sphere of a line is `{u, −u}`, each of normalised measure `½`. -/
theorem omegaOf_line_singleton {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hV : Module.finrank ℝ V = 1)
    (u : sphere (0 : V) 1) : (omegaOf V).real {u} = 1 / 2 := by
  have hu0 : (u : V) ≠ 0 := by
    intro h; have := norm_eq_of_mem_sphere u; rw [h, norm_zero] at this; exact zero_ne_one this
  have : Nontrivial V := ⟨⟨u, 0, hu0⟩⟩
  -- the antipode `−u`
  set v : sphere (0 : V) 1 := ⟨-(u : V), by simp⟩ with hv
  have huv : u ≠ v := by
    intro h
    exact aux_slice_ne_neg hu0 (congrArg Subtype.val h)
  -- every point of the sphere is `u` or `−u`
  have hcover : (univ : Set (sphere (0 : V) 1)) = {u} ∪ {v} := by
    refine (eq_univ_of_forall fun w => ?_).symm
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) (u : V) hu0).1 hV (w : V)
    have hn : |c| = 1 := by
      have h1 := norm_eq_of_mem_sphere w
      rw [← hc, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs] at h1
      exact h1
    rcases abs_eq (zero_le_one) |>.1 hn with h | h
    · left; exact Subtype.ext (by rw [← hc, h, one_smul])
    · right; exact Subtype.ext (by rw [← hc, h, neg_one_smul])
  -- negation preserves the measure and swaps the two points
  have hsym : (omegaOf V).real {v} = (omegaOf V).real {u} := by
    have h := omegaOf_preimage_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := V))
      (s := ({u} : Set (sphere (0 : V) 1))) (measurableSet_singleton u)
    have hpre : (fun w : sphere (0 : V) 1 => (⟨(LinearIsometryEquiv.neg ℝ (E := V)) w, by simp⟩ :
        sphere (0 : V) 1)) ⁻¹' {u} = {v} := by
      ext w
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        apply Subtype.ext
        have h' : -(w : V) = (u : V) := congrArg Subtype.val h
        show (w : V) = -(u : V)
        rw [← h', neg_neg]
      · intro h
        apply Subtype.ext
        rw [h]
        show -(-(u : V)) = (u : V)
        rw [neg_neg]
    rw [hpre] at h
    rw [measureReal_def, measureReal_def, h]
  have htot : (omegaOf V).real {u} + (omegaOf V).real {v} = 1 := by
    rw [← measureReal_union (disjoint_singleton.2 huv) (measurableSet_singleton v), ← hcover,
      probReal_univ]
  linarith

/-- `μ b < 1 ↔ t < √((1 + g)/2)` at `μ = t/√(1 − t²)`, `b = (1 − g)/√(1 − g²)`, `t ∈ [0, 1)`. -/
private lemma aux_slice_half_angle {t g : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hg : g ∈ Ioo (-1 : ℝ) 1) :
    t / √(1 - t ^ 2) * ((1 - g) / √(1 - g ^ 2)) < 1 ↔ t < √((1 + g) / 2) := by
  obtain ⟨hg0, hg1⟩ := hg
  have hs : 0 < √(1 - t ^ 2) := sqrt_pos.2 (by nlinarith)
  have hq : 0 < √(1 - g ^ 2) := sqrt_pos.2 (by nlinarith)
  rw [div_mul_div_comm, div_lt_one (mul_pos hs hq), ← sqrt_mul (by nlinarith),
    lt_sqrt (mul_nonneg ht0 (by linarith)), lt_sqrt ht0]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **The layer area of a pair**: for unit `e_0, e_1` with `g = ⟨e_0, e_1⟩ ∈ (−1, 1)` and
`t ∈ [0, 1]`, `A₁^{(i)}(t) = ½` if `t < √((1 + g)/2)` (`= cos(γ/2)`) and `0` otherwise. -/
theorem layerA_two_one (he : ∀ i, ‖e i‖ = 1) (i : Fin 2) (hg : ⟪e 0, e 1⟫ ∈ Ioo (-1 : ℝ) 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    layerA e i 1 t = if t < √((1 + ⟪e 0, e 1⟫) / 2) then 1 / 2 else 0 := by
  -- the other index `k`
  set k : Fin 2 := i.succAbove 0 with hk
  have hki : k ≠ i := Fin.succAbove_ne i 0
  have hgik : ⟪e i, e k⟫ = ⟪e 0, e 1⟫ := by
    fin_cases i
    · rfl
    · simp only [hk]; exact real_inner_comm _ _
  have hgik' : ⟪e i, e k⟫ ∈ Ioo (-1 : ℝ) 1 := hgik ▸ hg
  have hg' : ∀ l, l ≠ i → ⟪e i, e l⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro l hl
    obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    fin_cases l'
    exact hgik'
  have hthr : √((1 + ⟪e 0, e 1⟫) / 2) < 1 := by
    rw [sqrt_lt' one_pos]; linarith [hg.2]
  rcases ht1.lt_or_eq with ht1 | rfl
  · -- `t < 1`: the count over the other index
    have hfr : Module.finrank ℝ (ℝ ∙ e i)ᗮ = 1 := by
      have hη0 : e i ≠ 0 := by
        intro h; have := he i; rw [h, norm_zero] at this; exact zero_ne_one this
      have : Fact (Module.finrank ℝ (E 2) = 1 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
      exact Submodule.finrank_orthogonal_span_singleton hη0
    set u : sphere (0 : (ℝ ∙ e i)ᗮ) 1 := ⟨⟨wallN e i k, wallN_mem he i k⟩, by
      rw [mem_sphere_zero_iff_norm]; exact norm_wallN he i k hgik'⟩ with hu
    have hb0 : 0 ≤ t / √(1 - t ^ 2) * wallBj e i k :=
      mul_nonneg (div_nonneg ht0 (sqrt_nonneg _)) (wallBj_nonneg hgik')
    set c := t / √(1 - t ^ 2) * wallBj e i k with hc
    have hset : {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 | 1 ≤ (Finset.univ.filter fun l =>
        l ≠ i ∧ t / √(1 - t ^ 2) * wallBj e i l < ⟪((w : (ℝ ∙ e i)ᗮ) : E 2), wallN e i l⟫).card} =
        if c < 1 then {u} else ∅ := by
      ext w
      simp only [mem_ofPred_eq]
      rw [card_filter_succAbove i _ (by simp), Finset.card_filter, Fin.sum_univ_one]
      simp only [← hk, ne_eq, hki, not_false_eq_true, true_and, ← hc]
      -- `w = ±u` on the line
      have hu0 : (u : (ℝ ∙ e i)ᗮ) ≠ 0 := by
        intro h; have := norm_eq_of_mem_sphere u; rw [h, norm_zero] at this
        exact zero_ne_one this
      have hw : (w : (ℝ ∙ e i)ᗮ) = (u : (ℝ ∙ e i)ᗮ) ∨ (w : (ℝ ∙ e i)ᗮ) = -(u : (ℝ ∙ e i)ᗮ) := by
        obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) (u : (ℝ ∙ e i)ᗮ) hu0).1 hfr
          (w : (ℝ ∙ e i)ᗮ)
        have hn : |a| = 1 := by
          have h1 := norm_eq_of_mem_sphere w
          rw [← ha, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs] at h1
          exact h1
        rcases abs_eq (zero_le_one) |>.1 hn with h | h
        · left; rw [← ha, h, one_smul]
        · right; rw [← ha, h, neg_one_smul]
      have huu : ⟪((u : (ℝ ∙ e i)ᗮ) : E 2), wallN e i k⟫ = 1 := by
        rw [hu]
        show ⟪wallN e i k, wallN e i k⟫ = 1
        rw [real_inner_self_eq_norm_sq, norm_wallN he i k hgik']; norm_num
      rcases hw with hw | hw
      · have hwu : w = u := Subtype.ext hw
        rw [hw, huu]
        by_cases hlt : c < 1 <;> simp [hlt, hwu]
      · have hwu : w ≠ u := by
          intro h
          exact aux_slice_ne_neg hu0 (by rw [← hw, h])
        rw [hw, Submodule.coe_neg, inner_neg_left, huu]
        have hn1 : ¬ (c < -1) := by linarith
        by_cases hlt : c < 1 <;> simp [hlt, hwu, hn1]
    rw [layerA_eq_wallCount he i hg' ht0 ht1 1, hset]
    have hiff : c < 1 ↔ t < √((1 + ⟪e 0, e 1⟫) / 2) := by
      rw [← hgik]; exact aux_slice_half_angle ht0 ht1 hgik'
    by_cases hlt : c < 1
    · rw [ite_eq_left hlt, ite_eq_left (hiff.1 hlt), omegaOf_line_singleton hfr u]
    · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hiff.2 h)), measureReal_empty]
  · -- `t = 1`: the latitude sphere is the point `e_i` itself, where nothing is strictly nearer
    rw [ite_eq_right (not_lt.2 hthr.le)]
    unfold layerA
    rw [arccos_one]
    have : {w : sphere (0 : (ℝ ∙ e i)ᗮ) 1 |
        1 ≤ nearerCount e i (geod (e i) ((w : (ℝ ∙ e i)ᗮ) : E 2) 0)} = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      simp only [mem_ofPred_eq, geod, cos_zero, sin_zero, one_smul, zero_smul, add_zero,
        nearerCount, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall, not_not] at hw
      obtain ⟨l, hl⟩ := hw
      have h1 := real_inner_le_norm (e i) (e l)
      rw [he i, he l, one_mul, real_inner_self_eq_norm_sq, he i, one_pow] at *
      linarith
    rw [this, measureReal_empty]

/-- **The pair's second order statistic as a 1-D integral** (the reduction of `λ`): for unit
`e_0, e_1 ∈ E 2` with `g = ⟨e_0, e_1⟩ ∈ (−1, 1)` and a bounded measurable `f` with `f = 0` on
`(−∞, 0]`, `∫_{S¹} f(c₂(x)) dω₂ = ∫_0^1 f(t) dens₂(t) [t < √((1 + g)/2)] dt`
(`dens₂(t) = 1/(π √(1 − t²))`, `sliceDens_two`). -/
theorem integral_kthCos_pair (he : ∀ i, ‖e i‖ = 1) (hg : ⟪e 0, e 1⟫ ∈ Ioo (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ s, |f s| ≤ M) (hf0 : ∀ s ≤ 0, f s = 0) :
    ∫ x, f (kthCos (Finset.univ.image e) 2 (x : E 2)) ∂(omega 2) =
      ∫ t in (0 : ℝ)..1, f t * sliceDens 2 t * (if t < √((1 + ⟪e 0, e 1⟫) / 2) then 1 else 0) := by
  have h01 : e 0 ≠ e 1 := fun h => by
    have := hg.2
    rw [h, real_inner_self_eq_norm_sq, he 1, one_pow] at this
    exact lt_irrefl _ this
  have hinj : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h01
    · exact absurd hab.symm h01
    · rfl
  rw [integral_kthCos_eq_layers le_rfl e he hinj (by norm_num) le_rfl hf hM hf0, Fin.sum_univ_two]
  have hA : ∀ i : Fin 2, ∫ t in (0 : ℝ)..1, f t * sliceDens 2 t * (layerA e i (2 - 1) t -
      layerA e i 2 t) = 1 / 2 * ∫ t in (0 : ℝ)..1, f t * sliceDens 2 t *
        (if t < √((1 + ⟪e 0, e 1⟫) / 2) then 1 else 0) := by
    intro i
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [show (2 : ℕ) - 1 = 1 from rfl, layerA_two_one he i hg ht.1 ht.2,
      layerA_of_le (e := e) i (le_refl 2)]
    split_ifs <;> ring
  rw [hA 0, hA 1]
  ring

end Two

end Sausage.Small.P55
