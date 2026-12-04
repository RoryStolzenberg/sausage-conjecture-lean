import SausageLean.Small.P55Check
import SausageLean.Small.P55Xi
import SausageLean.Small.P55Defs

/-!
# The exact corner checks, the rate table and the `λ` lookup are sound

What the integer and table checks of `Small/P55Check.lean` mean for real configurations.

* `gminChk_sound`, `gminP55_le_angle`: a corner passing `gminChk` has every Gram cosine at most
  `gramCap`, hence every angle at least `gminP55 = arccos gramCap`, the angle floor of
  `TableValid` and `lem:tau-floor`.
* `h3Chk_sound`, `h3Chk3_sound`: a positive integer Gram determinant on every triple of the
  shipped vectors gives (H3) at the corner (`GP3`), through `linearIndependent_of_gram_det`.
* `measurable_tableFun`, `bddBelow_tableFun`: the shipped step table is a Borel function bounded
  below, the hypotheses `lem:layer-box` `it:lb-table` puts on a rate floor.
* `tabCharge_sound`: the charge of a pair is an upper end of `∫ max(0, −c)` over every
  sub-interval of `[a, b]`; the per-cell overlaps bound the integral whether or not the cells are
  disjoint, so the coverage refusal is not used here.
* `lamLookup_sound`: a `λ` upper end read from the table belongs to an entry at or below the
  lower angle.
* `triPair_spec`: `triPair m q` is the pair `(m.succAbove (tri1 q), m.succAbove (tri2 q))`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## Linear independence from a Gram determinant -/

section Gram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Three vectors whose Gram matrix has a non-zero determinant are linearly independent. -/
theorem linearIndependent_of_gram_det (v : Fin 3 → V)
    (h : (Matrix.of fun i j => ⟪v i, v j⟫).det ≠ 0) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hM : Matrix.mulVec (Matrix.of fun i j => ⟪v i, v j⟫) g = 0 := by
    funext i
    have h0 : ⟪v i, ∑ j, g j • v j⟫ = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, mul_comm]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hM)

/-- Normalising linearly independent vectors keeps them linearly independent. -/
theorem linearIndependent_normalize {v : Fin 3 → V} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun k => ‖v k‖⁻¹ • v k) :=
  hv.units_smul fun k => Units.mk0 ‖v k‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.2 (hv.ne_zero k)))

/-- `det3` is the determinant formula. -/
theorem det3_cast (a b c d e f g h i : Int) :
    ((det3 a b c d e f g h i : Int) : ℝ) =
      a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) := by
  unfold det3
  simp only [isub_eq]
  push_cast
  ring

end Gram

/-! ## The 4-corner -/

section Corner4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inner product of two frame vectors is the exact integer `dot4I` at scale `2^{2p}`. -/
theorem inner_vecOf_dot4I {u : Fin 4 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x y : Four Int) :
    ⟪vecOf p u x, vecOf p u y⟫ = (dot4I x y : ℝ) / (2 ^ p * 2 ^ p) := by
  rw [inner_vecOf hu, Fin.sum_univ_four]
  simp only [Four.get_zero, Four.get_one, Four.get_two, Four.get_three]
  unfold dot4I
  push_cast
  field_simp

/-- **The exact cap test**: if `⟨v, w⟩ = g/t`, `‖v‖² = n_v/t`, `‖w‖² = n_w/t` (`t > 0`) and
`capOk g n_v n_w`, then the cosine of `v`, `w` is at most `gramCap`. -/
theorem cos_le_gramCap_of_capOk {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) {g nv nw : Int} {t : ℝ}
    (ht : 0 < t) (hg : ⟪v, w⟫ = g / t) (hnv : ‖v‖ ^ 2 = nv / t) (hnw : ‖w‖ ^ 2 = nw / t)
    (h : capOk g nv nw = true) : ⟪v, w⟫ / (‖v‖ * ‖w‖) ≤ (gramCap : ℝ) := by
  have hP : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)
  have hq : (gramCap : ℝ) = (gramCapNum : ℝ) / 2 ^ 22 := by
    unfold gramCap gramCapNum; push_cast; norm_num
  have hq0 : (0 : ℝ) ≤ gramCap := by rw [hq]; unfold gramCapNum; positivity
  rw [div_le_iff₀ hP]
  unfold capOk at h
  rw [Bool.or_eq_true, ile_iff, ile_iff] at h
  rcases h with h | h
  · have : ⟪v, w⟫ ≤ 0 := by
      rw [hg]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) ht.le
    exact this.trans (mul_nonneg hq0 hP.le)
  · have hR : ((g : ℝ) * g * 2 ^ 44) ≤ (gramCapNum : ℝ) * gramCapNum * nv * nw := by
      have := (Int.cast_le (R := ℝ)).2 h
      push_cast [twoPow_cast] at this
      exact this
    refine le_of_sq_le_sq ?_ (mul_nonneg hq0 hP.le)
    rw [hg, mul_pow, mul_pow, hnv, hnw, hq]
    have ht2 : 0 < t ^ 2 := by positivity
    rw [div_pow, div_pow]
    calc (g : ℝ) ^ 2 / t ^ 2 = ((g : ℝ) * g * 2 ^ 44) / 2 ^ 44 / t ^ 2 := by ring
      _ ≤ ((gramCapNum : ℝ) * gramCapNum * nv * nw) / 2 ^ 44 / t ^ 2 := by gcongr
      _ = (gramCapNum : ℝ) ^ 2 / (2 ^ 22) ^ 2 * (nv / t * (nw / t)) := by ring

/-- A unit corner vector comes from a non-zero shipped vector. -/
theorem vecOf_ne_zero_of_unit {u : Fin 4 → V} {p : ℕ} {X : Four (Four Int)} {i : Fin 4}
    (h : ‖cornerOf p u X i‖ = 1) : vecOf p u (X.get i) ≠ 0 := by
  intro hz
  unfold cornerOf at h
  rw [hz, smul_zero, norm_zero] at h
  exact zero_ne_one h

/-- **The angle floor at the corner**: every Gram cosine of a unit corner passing `gminChk` is at
most `gramCap`. -/
theorem gminChk_sound {u : Fin 4 → V} (hu : Orthonormal ℝ u) {p : ℕ} {X : Four (Four Int)}
    (hF : ∀ i, ‖cornerOf p u X i‖ = 1) (h : gminChk X = true) (q : Fin 6) :
    ⟪cornerOf p u X (pairI q), cornerOf p u X (pairJ q)⟫ ≤ (gramCap : ℝ) := by
  have hne := fun i => vecOf_ne_zero_of_unit (hF i)
  have ht : (0 : ℝ) < 2 ^ p * 2 ^ p := by positivity
  have hn : ∀ x : Four Int, ‖vecOf p u x‖ ^ 2 = (dot4I x x : ℝ) / (2 ^ p * 2 ^ p) := fun x => by
    rw [← real_inner_self_eq_norm_sq, inner_vecOf_dot4I hu]
  have key : ∀ i j : Fin 4, capOk (dot4I (X.get i) (X.get j)) (dot4I (X.get i) (X.get i))
      (dot4I (X.get j) (X.get j)) = true →
      ⟪cornerOf p u X i, cornerOf p u X j⟫ ≤ (gramCap : ℝ) := fun i j hc => by
    rw [inner_cornerOf]
    exact cos_le_gramCap_of_capOk (hne i) (hne j) ht (inner_vecOf_dot4I hu p _ _) (hn _) (hn _) hc
  unfold gminChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩ := h
  fin_cases q
  · exact key 0 1 h01
  · exact key 0 2 h02
  · exact key 0 3 h03
  · exact key 1 2 h12
  · exact key 1 3 h13
  · exact key 2 3 h23

/-- Unit vectors with cosine at most `gramCap` are at least `gminP55` apart. -/
theorem gminP55_le_angle {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ⟪a, b⟫ ≤ (gramCap : ℝ)) :
    gminP55 ≤ angle a b := by
  rw [angle, ha, hb, mul_one, div_one]
  exact Real.arccos_le_arccos h

/-- Three shipped vectors with a positive integer Gram determinant give linearly independent frame
vectors. -/
theorem linearIndependent_vecOf {u : Fin 4 → V} (hu : Orthonormal ℝ u) (p : ℕ)
    {x y z : Four Int} (h : ile 1 (gramDet4 x y z) = true) :
    LinearIndependent ℝ ![vecOf p u x, vecOf p u y, vecOf p u z] := by
  apply linearIndependent_of_gram_det
  have hD : (1 : ℝ) ≤ (gramDet4 x y z : ℝ) := by exact_mod_cast (ile_iff _ _).1 h
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inner_vecOf_dot4I hu]
  have heq : ∀ s : ℝ, s = 2 ^ p * 2 ^ p →
      (dot4I x x : ℝ) / s * ((dot4I y y : ℝ) / s) * ((dot4I z z : ℝ) / s) -
        (dot4I x x : ℝ) / s * ((dot4I y z : ℝ) / s) * ((dot4I z y : ℝ) / s) -
        (dot4I x y : ℝ) / s * ((dot4I y x : ℝ) / s) * ((dot4I z z : ℝ) / s) +
        (dot4I x y : ℝ) / s * ((dot4I y z : ℝ) / s) * ((dot4I z x : ℝ) / s) +
        (dot4I x z : ℝ) / s * ((dot4I y x : ℝ) / s) * ((dot4I z y : ℝ) / s) -
        (dot4I x z : ℝ) / s * ((dot4I y y : ℝ) / s) * ((dot4I z x : ℝ) / s) =
      (gramDet4 x y z : ℝ) / s ^ 3 := by
    intro s _
    unfold gramDet4
    rw [det3_cast]
    unfold dot4I
    push_cast
    ring
  rw [heq _ rfl]
  exact div_ne_zero (by linarith) (by positivity)

/-- **(H3) at a 4-corner passing `h3Chk`.** -/
theorem h3Chk_sound {d : ℕ} {u : Fin 4 → E d} (hu : Orthonormal ℝ u) {p : ℕ} {X : Four (Four Int)}
    (h : h3Chk X = true) : GP3 (cornerOf p u X) := by
  unfold h3Chk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h012, h013⟩, h023⟩, h123⟩ := h
  have norm3 : ∀ {x y z : Four Int}, ile 1 (gramDet4 x y z) = true →
      LinearIndependent ℝ ![‖vecOf p u x‖⁻¹ • vecOf p u x, ‖vecOf p u y‖⁻¹ • vecOf p u y,
        ‖vecOf p u z‖⁻¹ • vecOf p u z] := fun hd => by
    have := linearIndependent_normalize (linearIndependent_vecOf hu p hd)
    convert this using 1
    funext k
    fin_cases k <;> rfl
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc
  · exact norm3 h012
  · exact norm3 h013
  · exact norm3 h023
  · exact norm3 h123

end Corner4

/-! ## The 3-corner -/

section Corner3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inner product of two frame vectors of a 3-corner is the exact integer `dot3I`. -/
theorem inner_vecOf3_dot3I {u : Fin 3 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x y : Tri Int) :
    ⟪vecOf3 p u x, vecOf3 p u y⟫ = (dot3I x y : ℝ) / (2 ^ p * 2 ^ p) := by
  rw [inner_vecOf3 hu, Fin.sum_univ_three]
  change ((x.v0 : ℝ) / 2 ^ p) * ((y.v0 : ℝ) / 2 ^ p) + ((x.v1 : ℝ) / 2 ^ p) * ((y.v1 : ℝ) / 2 ^ p) +
    ((x.v2 : ℝ) / 2 ^ p) * ((y.v2 : ℝ) / 2 ^ p) = _
  unfold dot3I
  push_cast
  field_simp

/-- **(H3) at a 3-corner passing `h3Chk3`.** -/
theorem h3Chk3_sound {d : ℕ} {u : Fin 3 → E d} (hu : Orthonormal ℝ u) {p : ℕ} {X : Tri (Tri Int)}
    (h : h3Chk3 X = true) : GP3 (cornerOf3 p u X) := by
  unfold h3Chk3 at h
  have hli : LinearIndependent ℝ ![vecOf3 p u X.v0, vecOf3 p u X.v1, vecOf3 p u X.v2] := by
    apply linearIndependent_of_gram_det
    have hD : (1 : ℝ) ≤ (gramDet3 X.v0 X.v1 X.v2 : ℝ) := by exact_mod_cast (ile_iff _ _).1 h
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, inner_vecOf3_dot3I hu]
    have heq : ∀ s : ℝ, s = 2 ^ p * 2 ^ p →
        (dot3I X.v0 X.v0 : ℝ) / s * ((dot3I X.v1 X.v1 : ℝ) / s) * ((dot3I X.v2 X.v2 : ℝ) / s) -
          (dot3I X.v0 X.v0 : ℝ) / s * ((dot3I X.v1 X.v2 : ℝ) / s) * ((dot3I X.v2 X.v1 : ℝ) / s) -
          (dot3I X.v0 X.v1 : ℝ) / s * ((dot3I X.v1 X.v0 : ℝ) / s) * ((dot3I X.v2 X.v2 : ℝ) / s) +
          (dot3I X.v0 X.v1 : ℝ) / s * ((dot3I X.v1 X.v2 : ℝ) / s) * ((dot3I X.v2 X.v0 : ℝ) / s) +
          (dot3I X.v0 X.v2 : ℝ) / s * ((dot3I X.v1 X.v0 : ℝ) / s) * ((dot3I X.v2 X.v1 : ℝ) / s) -
          (dot3I X.v0 X.v2 : ℝ) / s * ((dot3I X.v1 X.v1 : ℝ) / s) * ((dot3I X.v2 X.v0 : ℝ) / s) =
        (gramDet3 X.v0 X.v1 X.v2 : ℝ) / s ^ 3 := by
      intro s _
      unfold gramDet3
      rw [det3_cast]
      unfold dot3I
      push_cast
      ring
    rw [heq _ rfl]
    exact div_ne_zero (by linarith) (by positivity)
  have hn := linearIndependent_normalize hli
  intro a b c hab hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab hbc
  convert hn using 1
  funext k
  fin_cases k <;> rfl

/-- **A 3-corner passing `gramInside3`**, built in any orthonormal 3-frame, is a unit 3-tuple whose
pair cosines lie in the shipped enclosures. -/
theorem corner3_mem {u : Fin 3 → V} (hu : Orthonormal ℝ u) {p : ℕ} {C : Corner3}
    (hg : gramInside3 p C.X C.GF = true) :
    (∀ i, ‖cornerOf3 p u C.X i‖ = 1) ∧
      ∀ q, Mem p (C.GF.get q) ⟪cornerOf3 p u C.X (tri1 q), cornerOf3 p u C.X (tri2 q)⟫ := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  unfold gramInside3 at hg
  rcases hG : gramOfVecs3 p C.X with _ | G
  · rw [hG] at hg; cases hg
  rw [hG] at hg
  obtain ⟨hFu, hFG⟩ := mem_gramOfVecs3 (u := u) hu hG
  simp only [Bool.and_eq_true, ile_iff] at hg
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2⟩ := hg
  have widen : ∀ {I J : DI} {x : ℝ}, J.lo ≤ I.lo → I.hi ≤ J.hi → Mem p I x → Mem p J x :=
    fun hlo hhi hI => ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hlo) h2p.le).trans hI.1,
      hI.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) h2p.le)⟩
  refine ⟨hFu, fun q => ?_⟩
  fin_cases q
  · exact widen a1 a2 (hFG 0)
  · exact widen b1 b2 (hFG 1)
  · exact widen c1 c2 (hFG 2)

end Corner3

/-! ## The rate table -/

/-- The first cell of a table, unfolded. -/
theorem tableFun_cons (p : ℕ) (l h v : Int) (rest : List Int) :
    tableFun p (l :: h :: v :: rest) = fun γ =>
      if (l : ℝ) / 2 ^ p ≤ γ ∧ γ < (h : ℝ) / 2 ^ p then (v : ℝ) / 2 ^ p else tableFun p rest γ := by
  funext γ; rfl

/-- **The shipped table is Borel.** -/
theorem measurable_tableFun (p : ℕ) : ∀ tab : List Int, Measurable (tableFun p tab)
  | l :: h :: v :: rest => by
    rw [tableFun_cons]
    exact Measurable.ite measurableSet_Ico measurable_const (measurable_tableFun p rest)
  | [] => measurable_const
  | [_] => measurable_const
  | [_, _] => measurable_const

/-- The shipped table is bounded. -/
theorem abs_tableFun_le (p : ℕ) : ∀ tab : List Int, ∃ M, ∀ γ, |tableFun p tab γ| ≤ M
  | l :: h :: v :: rest => by
    obtain ⟨M, hM⟩ := abs_tableFun_le p rest
    refine ⟨max |(v : ℝ) / 2 ^ p| M, fun γ => ?_⟩
    rw [tableFun_cons]
    dsimp only
    split_ifs
    · exact le_max_left _ _
    · exact (hM γ).trans (le_max_right _ _)
  | [] => ⟨0, fun _ => by simp [tableFun]⟩
  | [_] => ⟨0, fun _ => by simp [tableFun]⟩
  | [_, _] => ⟨0, fun _ => by simp [tableFun]⟩

/-- **The shipped table is bounded below.** -/
theorem bddBelow_tableFun (p : ℕ) (tab : List Int) : BddBelow (Set.range (tableFun p tab)) := by
  obtain ⟨M, hM⟩ := abs_tableFun_le p tab
  exact ⟨-M, by rintro _ ⟨γ, rfl⟩; exact (abs_le.1 (hM γ)).1⟩

/-- `max(0, −c)` of the shipped table is interval-integrable. -/
theorem intervalIntegrable_negPart_tableFun (p : ℕ) (tab : List Int) (α β : ℝ) :
    IntervalIntegrable (fun γ => max 0 (-tableFun p tab γ)) volume α β := by
  obtain ⟨M, hM⟩ := abs_tableFun_le p tab
  refine (intervalIntegrable_const (c := M)).mono_fun
    (measurable_const.max (measurable_tableFun p tab).neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun γ => ?_)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM γ)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_left _ _), abs_of_nonneg hM0]
  exact max_le hM0 ((neg_le_abs _).trans (hM γ))

/-- The integral of a constant over the part of `[α, β]` inside `[l, h)` is at most the constant
times the overlap. -/
theorem integral_indicator_Ico_le {α β l h m : ℝ} (hαβ : α ≤ β) (hm : 0 ≤ m) :
    ∫ γ in α..β, (Set.Ico l h).indicator (fun _ => m) γ ≤ m * max 0 (min h β - max l α) := by
  rw [intervalIntegral.integral_of_le hαβ, integral_indicator_const _ measurableSet_Ico,
    measureReal_restrict_apply measurableSet_Ico, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hm
  have hsub : Set.Ico l h ∩ Set.Ioc α β ⊆ Set.Icc (max l α) (min h β) := by
    rintro γ ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨max_le h1 h3.le, le_min h2.le h4⟩
  calc volume.real (Set.Ico l h ∩ Set.Ioc α β) ≤ volume.real (Set.Icc (max l α) (min h β)) :=
        measureReal_mono hsub measure_Icc_lt_top.ne
    _ = max 0 (min h β - max l α) := by rw [Real.volume_real_Icc, max_comm]

/-- **The pointwise bound behind the charge**: `max(0, −c(γ))` is at most the sum over the cells
containing `γ` of `max(0, −v)`. -/
theorem negPart_tableFun_le (p : ℕ) (l h v : Int) (rest : List Int) (γ : ℝ) :
    max 0 (-tableFun p (l :: h :: v :: rest) γ) ≤
      (Set.Ico ((l : ℝ) / 2 ^ p) ((h : ℝ) / 2 ^ p)).indicator
          (fun _ => max 0 (-((v : ℝ) / 2 ^ p))) γ +
        max 0 (-tableFun p rest γ) := by
  rw [tableFun_cons]
  dsimp only
  split_ifs with hc
  · rw [Set.indicator_of_mem (show γ ∈ Set.Ico _ _ from hc)]
    exact le_add_of_nonneg_right (le_max_left _ _)
  · rw [Set.indicator_of_notMem (show γ ∉ Set.Ico _ _ from hc), zero_add]

/-- **The table charge integral**: for `a/2^p ≤ α ≤ β ≤ b/2^p`,
`∫_α^β max(0, −c) ≤ tabNeg tab a b / 2^{2p}`. -/
theorem integral_negPart_tableFun_le (p : ℕ) {a b : Int} {α β : ℝ}
    (hα : (a : ℝ) / 2 ^ p ≤ α) (hαβ : α ≤ β) (hβ : β ≤ (b : ℝ) / 2 ^ p) :
    ∀ tab : List Int,
      ∫ γ in α..β, max 0 (-tableFun p tab γ) ≤ (tabNeg tab a b : ℝ) / (2 ^ p * 2 ^ p)
  | l :: h :: v :: rest => by
    have ih := integral_negPart_tableFun_le p hα hαβ hβ rest
    have h2p : (0 : ℝ) < 2 ^ p := by positivity
    set m : ℝ := max 0 (-((v : ℝ) / 2 ^ p))
    have hm : 0 ≤ m := le_max_left _ _
    have hind : IntervalIntegrable
        (fun γ => (Set.Ico ((l : ℝ) / 2 ^ p) ((h : ℝ) / 2 ^ p)).indicator (fun _ => m) γ)
        volume α β :=
      (intervalIntegrable_const (c := m)).mono_fun
        (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
        (Filter.Eventually.of_forall fun γ => norm_indicator_le_norm_self (fun _ => m) γ)
    have hstep : ∫ γ in α..β, max 0 (-tableFun p (l :: h :: v :: rest) γ) ≤
        (∫ γ in α..β, (Set.Ico ((l : ℝ) / 2 ^ p) ((h : ℝ) / 2 ^ p)).indicator (fun _ => m) γ) +
          ∫ γ in α..β, max 0 (-tableFun p rest γ) := by
      rw [← intervalIntegral.integral_add hind (intervalIntegrable_negPart_tableFun p rest α β)]
      exact intervalIntegral.integral_mono_on hαβ (intervalIntegrable_negPart_tableFun p _ α β)
        (hind.add (intervalIntegrable_negPart_tableFun p rest α β))
        fun γ _ => negPart_tableFun_le p l h v rest γ
    have hcell := integral_indicator_Ico_le (l := (l : ℝ) / 2 ^ p) (h := (h : ℝ) / 2 ^ p) hαβ hm
    -- the overlap at real scale is below the integer overlap
    have hov : max 0 (min ((h : ℝ) / 2 ^ p) β - max ((l : ℝ) / 2 ^ p) α) ≤
        (imax 0 (isub (imin h b) (imax l a)) : ℝ) / 2 ^ p := by
      rw [imax_eq, isub_eq, imin_eq, imax_eq]
      push_cast
      have e1 : min ((h : ℝ) / 2 ^ p) β ≤ min (h : ℝ) b / 2 ^ p := by
        rw [le_div_iff₀ h2p]
        rcases le_total (h : ℝ) b with hb | hb
        · rw [min_eq_left hb]
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h2p.le).trans
            (by rw [div_mul_cancel₀ _ h2p.ne'])
        · rw [min_eq_right hb]
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h2p.le).trans
            ((mul_le_mul_of_nonneg_right hβ h2p.le).trans (by rw [div_mul_cancel₀ _ h2p.ne']))
      have e2 : max (l : ℝ) a / 2 ^ p ≤ max ((l : ℝ) / 2 ^ p) α := by
        rw [div_le_iff₀ h2p]
        rcases le_total (l : ℝ) a with hl | hl
        · rw [max_eq_right hl]
          calc (a : ℝ) = (a : ℝ) / 2 ^ p * 2 ^ p := by rw [div_mul_cancel₀ _ h2p.ne']
            _ ≤ α * 2 ^ p := mul_le_mul_of_nonneg_right hα h2p.le
            _ ≤ max ((l : ℝ) / 2 ^ p) α * 2 ^ p :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) h2p.le
        · rw [max_eq_left hl]
          calc (l : ℝ) = (l : ℝ) / 2 ^ p * 2 ^ p := by rw [div_mul_cancel₀ _ h2p.ne']
            _ ≤ max ((l : ℝ) / 2 ^ p) α * 2 ^ p :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) h2p.le
      calc max 0 (min ((h : ℝ) / 2 ^ p) β - max ((l : ℝ) / 2 ^ p) α)
          ≤ max 0 ((min (h : ℝ) b - max (l : ℝ) a) / 2 ^ p) :=
            max_le_max le_rfl (by rw [sub_div]; linarith)
        _ = max 0 (min (h : ℝ) b - max (l : ℝ) a) / 2 ^ p := by
            rw [← max_div_div_right h2p.le, zero_div]
    have hmv : m = (imax 0 (isub 0 v) : ℝ) / 2 ^ p := by
      simp only [m, imax_eq, isub_eq]
      push_cast
      rw [zero_sub, ← max_div_div_right h2p.le, zero_div, neg_div]
    calc ∫ γ in α..β, max 0 (-tableFun p (l :: h :: v :: rest) γ)
        ≤ m * max 0 (min ((h : ℝ) / 2 ^ p) β - max ((l : ℝ) / 2 ^ p) α) +
            (tabNeg rest a b : ℝ) / (2 ^ p * 2 ^ p) := hstep.trans (add_le_add hcell ih)
      _ ≤ m * ((imax 0 (isub (imin h b) (imax l a)) : ℝ) / 2 ^ p) +
            (tabNeg rest a b : ℝ) / (2 ^ p * 2 ^ p) := by gcongr
      _ = (tabNeg (l :: h :: v :: rest) a b : ℝ) / (2 ^ p * 2 ^ p) := by
        rw [hmv]
        simp only [tabNeg]
        push_cast
        field_simp
  | [] => by simp [tableFun, tabNeg]
  | [_] => by simp [tableFun, tabNeg]
  | [_, _] => by simp [tableFun, tabNeg]

/-- **The charge of one pair is sound**: if `tabCharge` returns `x`, then
`∫_α^β max(0, −c) ≤ x/2^p` for every `a/2^p ≤ α ≤ β ≤ b/2^p`. -/
theorem tabCharge_sound {p : ℕ} {tab : List Int} {a b x : Int} (h : tabCharge p tab a b = some x)
    {α β : ℝ} (hα : (a : ℝ) / 2 ^ p ≤ α) (hαβ : α ≤ β) (hβ : β ≤ (b : ℝ) / 2 ^ p) :
    ∫ γ in α..β, max 0 (-tableFun p tab γ) ≤ (x : ℝ) / 2 ^ p := by
  have hx : x = cdiv (tabNeg tab a b) (twoPow p) := by
    unfold tabCharge at h
    split at h
    · split_ifs at h
      exact (Option.some.inj h).symm
    · cases h
  subst hx
  refine (integral_negPart_tableFun_le p hα hαβ hβ tab).trans ?_
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ h2p.le
  have := le_cdiv (n := tabNeg tab a b) (twoPow_pos p)
  rwa [twoPow_cast] at this

/-- The six pair charges of `chargeAll`. -/
theorem chargeAll_sound {p : ℕ} {tab : List Int} {a hi : Six Int} {x : Int}
    (h : chargeAll p tab a hi = some x) :
    ∃ y : Fin 6 → Int, (∀ q, tabCharge p tab (a.get q) (hi.get q) = some (y q)) ∧
      x = y 0 + y 1 + y 2 + y 3 + y 4 + y 5 := by
  unfold chargeAll at h
  split at h
  · rename_i x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    refine ⟨![x0, x1, x2, x3, x4, x5], fun q => ?_, ?_⟩
    · fin_cases q
      exacts [h0, h1, h2, h3, h4, h5]
    · exact (Option.some.inj h).symm
  · cases h

/-! ## The `λ` lookup and the triple indexing -/

/-- **A looked-up `λ` upper end belongs to an entry at or below the lower angle.** -/
theorem lamLookup_sound : ∀ {lam : List (Int × Int)} {lo u : Int}, lamLookup lam lo = some u →
    ∃ e ∈ lam, e.1 ≤ lo ∧ e.2 = u
  | [], _, _, h => by simp [lamLookup] at h
  | e :: rest, lo, u, h => by
    unfold lamLookup at h
    rcases hr : lamLookup rest lo with _ | u'
    · rw [hr] at h
      dsimp only at h
      split_ifs at h with hle
      exact ⟨e, List.mem_cons_self, (ile_iff _ _).1 hle, Option.some.inj h⟩
    · rw [hr] at h
      dsimp only at h
      obtain ⟨e', he', hle', hu'⟩ := lamLookup_sound hr
      split_ifs at h with hle
      · have hu := Option.some.inj h
        rw [imin_eq] at hu
        rcases le_total e.2 u' with hm | hm
        · rw [min_eq_left hm] at hu
          exact ⟨e, List.mem_cons_self, (ile_iff _ _).1 hle, hu⟩
        · rw [min_eq_right hm] at hu
          exact ⟨e', List.mem_cons_of_mem _ he', hle', hu'.trans hu⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', hle', hu'.trans (Option.some.inj h)⟩

/-- `triPair m q` is pair `q` of the triple `m.succAbove`. -/
theorem triPair_spec : ∀ (m : Fin 4) (q : Fin 3),
    pairI (triPair m q) = m.succAbove (tri1 q) ∧ pairJ (triPair m q) = m.succAbove (tri2 q) := by
  decide

/-- Every pair of a 4-code is a pair of one of its triples. -/
theorem exists_triPair : ∀ q : Fin 6, ∃ m q', triPair m q' = q := by decide

end Sausage.Small.P55
