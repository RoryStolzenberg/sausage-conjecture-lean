import SausageLean.Small.DischargeCore
import SausageLean.Csikos.Cprime

/-!
# The discharge lemmas of Appendix A (frozen statements at `1140f98a`)

The lemmas the computer-verified items S.6–S.9 rest on, stated as the paper states them, each
docstring quoting its label.

The part that generated certificate rows import widely — `DPData` (`lem:dp-sound`),
`IsRegularCode`, `exists_tuple_of_card` — is in `Small/DischargeCore.lean`, imported here. This
module holds the rest; the census dispatch imports it (through `Census.FloorSem`, for
`lem:ds`).

* `InBox`, `Bands`, `Cb`, `Lam`, `sig`, `Fband`, `tree_pt`, `tree_box`, `tree_leaf`,
  `tree_leaf_credit`, `tree_empty_*` — **`prop:tree`**; the second criterion of (iii)
  is OUTLINE §4's **Lemma U′** (PROVISIONAL reading, leanscope 2026-10-08);
* `coupled` — **`lem:coupled`**;
* `cubic_ineq`, `cubic_mono`, `cubic_dec` — **`lem:cubic`**;
* `ds_ineq`, `ds_ineq_pairs` — **`lem:ds`** (a);
* `angle_reduction_wide`, `angle_reduction_narrow` — **`lem:angle-reduction`** (`lem:split` in the
  draft, i.e. **SPLIT**; PROVISIONAL reading); PROVED.

Conventions (`ssec:app-conventions`): a `k`-code at separation `γ` is `Ecode.card = k`,
unit points, `Separated Ecode γ`; `cap η x` is the closed cap; `G` is `G_E`; `Wcode` is `W_E`;
`lens` is `ℓ_d`. A list is a Finset of centres about `c` (`Small/List.lean`), or, where the paper
indexes it, `b : Fin k → E d` injective with `Q = image b`.

Lane `leansmall2`, 2026-10-08.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### Index bookkeeping -/

/-- The pairs `i < j` of `Fin k`. -/
def pairs (k : ℕ) : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2

/-- The triples `i < j < l` of `Fin k`. -/
def triples (k : ℕ) : Finset (Fin k × Fin k × Fin k) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

theorem sum_pairs {k : ℕ} (F : Fin k → Fin k → ℝ) :
    ∑ p ∈ pairs k, F p.1 p.2 = ∑ a, ∑ b ∈ Finset.Ioi a, F a b := by
  unfold pairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

theorem sum_triples {k : ℕ} (F : Fin k → Fin k → Fin k → ℝ) :
    ∑ t ∈ triples k, F t.1 t.2.1 t.2.2 =
      ∑ a, ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b, F a b c := by
  unfold triples
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : Fin k, (∑ c, if a < b ∧ b < c then F a b c else 0) =
      if a < b then ∑ c ∈ Finset.Ioi b, F a b c else 0 := by
    intro b
    split_ifs with hab
    · simp only [hab, true_and]
      rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
    · simp [hab]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]


/-! ### `lem:cubic`: a third binomial moment -/

section Cubic

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (A : Fin k → Set Ω)

open Classical in
/-- The hit set `{j : ω ∈ A_j}`; `N(ω) = |H(ω)|`. -/
private def hitSet (ω : Ω) : Finset (Fin k) := Finset.univ.filter fun j => ω ∈ A j

/-- The `n`-th binomial-moment integrand `Σ_{|t| = n} 1_{⋂_{j ∈ t} A_j}`. -/
private def bmom (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.powersetCard n (Finset.univ : Finset (Fin k)),
    (⋂ j ∈ t, A j).indicator (fun _ => (1 : ℝ)) ω

/-- `Σ_{|t| = n} 1_{⋂_{j∈t} A_j}(ω) = C(|H(ω)|, n)`: the `n`-subsets of the hit set. -/
private lemma bmom_eq (n : ℕ) (ω : Ω) : bmom A n ω = ((hitSet A ω).card.choose n : ℝ) := by
  classical
  unfold bmom
  have h : ∀ t ∈ Finset.powersetCard n (Finset.univ : Finset (Fin k)),
      (⋂ j ∈ t, A j).indicator (fun _ => (1 : ℝ)) ω = if t ⊆ hitSet A ω then 1 else 0 := by
    intro t _
    simp only [Set.indicator, Set.mem_iInter, hitSet, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [Finset.sum_congr rfl h, Finset.sum_boole, ← Finset.card_powersetCard]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, and_comm]

private lemma indicator_union_eq (ω : Ω) :
    (⋃ j, A j).indicator (fun _ => (1 : ℝ)) ω = if 1 ≤ (hitSet A ω).card then 1 else 0 := by
  classical
  by_cases h : ω ∈ ⋃ j, A j
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
    have hpos : 0 < (hitSet A ω).card := Finset.card_pos.2 ⟨j, by simp [hitSet, hj]⟩
    have h1 : 1 ≤ (hitSet A ω).card := hpos
    simp [Set.indicator_of_mem h, h1]
  · have hempty : hitSet A ω = ∅ := by
      ext j
      simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hj => h (Set.mem_iUnion.2 ⟨j, hj⟩)
    simp [Set.indicator_of_notMem h, hempty]

/-- `6 C(n, 3) = n(n−1)(n−2)`, by induction from `C(n+1, 3) = C(n, 2) + C(n, 3)`. -/
private lemma cast_choose_three (n : ℕ) : (n.choose 3 : ℝ) * 6 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h := Nat.choose_succ_succ m 2
    norm_num at h
    rw [h, Nat.cast_add, add_mul, ih, Nat.cast_choose_two]
    push_cast
    ring

/-- The cubic bound at the integers: `f(n) = 1 + (n−i)(n−i−1)(n−k)/(i(i+1)k) ≤ [n ≥ 1]` for
`0 ≤ n ≤ k`, expanded in the binomial basis `n, C(n,2), C(n,3)`. -/
private lemma cubic_poly_bound {k i n : ℕ} (hk : 3 ≤ k) (hi : 1 ≤ i) (hn : n ≤ k) :
    ((i : ℝ) + 2 * k - 1) / ((i + 1) * k) * n -
        2 * (2 * i + k - 2) / (i * (i + 1) * k) * (n.choose 2 : ℝ) +
        6 / (i * (i + 1) * k) * (n.choose 3 : ℝ) ≤ if 1 ≤ n then 1 else 0 := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast hn
  have c2 : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have c3 : (n.choose 3 : ℝ) = n * (n - 1) * (n - 2) / 6 := by
    rw [← cast_choose_three]; ring
  have hpos : (0 : ℝ) < i * (i + 1) * k := by positivity
  split_ifs with h1
  · have hprod : 0 ≤ ((n : ℝ) - i) * ((n : ℝ) - i - 1) := by
      rcases le_or_gt n i with h | h
      · have : (n : ℝ) ≤ i := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have hcub : ((n : ℝ) - i) * ((n : ℝ) - i - 1) * ((n : ℝ) - k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hprod (by linarith)
    have key : ((i : ℝ) + 2 * k - 1) / ((i + 1) * k) * n -
        2 * (2 * i + k - 2) / (i * (i + 1) * k) * (n.choose 2 : ℝ) +
        6 / (i * (i + 1) * k) * (n.choose 3 : ℝ) - 1 =
        ((n : ℝ) - i) * ((n : ℝ) - i - 1) * ((n : ℝ) - k) / (i * (i + 1) * k) := by
      rw [c2, c3]
      field_simp
      ring
    have := div_nonpos_iff.2 (Or.inr ⟨hcub, hpos.le⟩)
    linarith
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- **`lem:cubic` (a)**: "Let `A_1, …, A_k` be events,
`k ≥ 3`, with binomial moments `S_1, S_2, S_3`. For every integer `1 ≤ i ≤ k − 1`,
`Pr(⋃ A_j) ≥ (i+2k−1)/((i+1)k) S_1 − 2(2i+k−2)/(i(i+1)k) S_2 + 6/(i(i+1)k) S_3`." Events of a
probability measure `μ`; the binomial moments `S_n = Σ_{|t| = n} μ(⋂_{j ∈ t} A_j)` over the
`n`-subsets `t` of the index set (`S_1 = Σ_j μ(A_j)`). PROVED: with `H(ω) = {j : ω ∈ A_j}`,
`S_n = ∫ C(|H|, n)` and `Pr(⋃ A_j) = ∫ [|H| ≥ 1]`; the cubic
`f(z) = 1 + (z−i)(z−i−1)(z−k)/(i(i+1)k)` has `f(0) = 0` and `f(z) ≤ 1` at the integers
`1 ≤ z ≤ k` (`cubic_poly_bound`); `i ≤ k − 1` is not needed for the inequality. -/
theorem cubic_ineq (μ : Measure Ω) [IsProbabilityMeasure μ] (hk : 3 ≤ k)
    (hA : ∀ j, MeasurableSet (A j)) {i : ℕ} (hi : 1 ≤ i) (_hik : i ≤ k - 1) :
    ((i : ℝ) + 2 * k - 1) / ((i + 1) * k) * (∑ j, μ.real (A j)) -
        2 * (2 * i + k - 2) / (i * (i + 1) * k) *
          (∑ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin k)), μ.real (⋂ j ∈ t, A j)) +
        6 / (i * (i + 1) * k) *
          (∑ t ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin k)), μ.real (⋂ j ∈ t, A j)) ≤
      μ.real (⋃ j, A j) := by
  classical
  have hmeas : ∀ t : Finset (Fin k), MeasurableSet (⋂ j ∈ t, A j) :=
    fun t => Finset.measurableSet_biInter t fun j _ => hA j
  have hint : ∀ n, Integrable (bmom A n) μ := fun n =>
    integrable_finsetSum _ fun t _ => (integrable_const (1 : ℝ)).indicator (hmeas t)
  have hS : ∀ n, ∑ t ∈ Finset.powersetCard n (Finset.univ : Finset (Fin k)),
      μ.real (⋂ j ∈ t, A j) = ∫ ω, bmom A n ω ∂μ := by
    intro n
    unfold bmom
    rw [integral_finsetSum _ fun t _ => (integrable_const (1 : ℝ)).indicator (hmeas t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_indicator_const _ (hmeas t), smul_eq_mul, mul_one, measureReal_def]
  have hS1 : ∑ j, μ.real (A j) = ∫ ω, bmom A 1 ω ∂μ := by
    rw [← hS 1, Finset.powersetCard_one, Finset.sum_map]
    simp
  have hU : μ.real (⋃ j, A j) = ∫ ω, (⋃ j, A j).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    rw [integral_indicator_const _ (MeasurableSet.iUnion hA), smul_eq_mul, mul_one,
      measureReal_def]
  set α : ℝ := ((i : ℝ) + 2 * k - 1) / ((i + 1) * k) with hα
  set β : ℝ := 2 * (2 * i + k - 2) / (i * (i + 1) * k) with hβ
  set γ : ℝ := 6 / (i * (i + 1) * k) with hγ
  have hcomb : ∫ ω, (α * bmom A 1 ω - β * bmom A 2 ω + γ * bmom A 3 ω) ∂μ =
      α * (∫ ω, bmom A 1 ω ∂μ) - β * (∫ ω, bmom A 2 ω ∂μ) + γ * (∫ ω, bmom A 3 ω ∂μ) := by
    rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul]
    all_goals first
      | exact (hint 1).const_mul _
      | exact (hint 2).const_mul _
      | exact (hint 3).const_mul _
      | exact ((hint 1).const_mul _).sub ((hint 2).const_mul _)
  rw [hS1, hS 2, hS 3, hU, ← hcomb]
  refine integral_mono ((((hint 1).const_mul _).sub ((hint 2).const_mul _)).add
    ((hint 3).const_mul _)) ((integrable_const (1 : ℝ)).indicator (MeasurableSet.iUnion hA))
    fun ω => ?_
  simp only
  rw [bmom_eq, bmom_eq, bmom_eq, indicator_union_eq, Nat.choose_one_right]
  exact cubic_poly_bound hk hi (Finset.card_le_univ _ |>.trans (by simp))

end Cubic

/-- **`lem:cubic` (b)**: "For `d ≥ 3` and `x ∈ [0, π]`, the measure of
the intersection of three caps of radius `x` is non-increasing in each of the three angles between
their centres" — `lem:Cprime`'s intersection inequality at `p = 3`: if the angles of
`(f_1, f_2, f_3)` are at most those of `(η_1, η_2, η_3)` pairwise, the `f`-intersection is at
least the `η`-intersection. PROVED from `lem:Cprime` (`Csikos.cprime_inter_gram`). -/
theorem cubic_mono {d : ℕ} (hd : 3 ≤ d) (η f : Fin 3 → E d) (hη : ∀ i, ‖η i‖ = 1)
    (hf : ∀ i, ‖f i‖ = 1) (hηi : Function.Injective η) (hfi : Function.Injective f)
    (hle : ∀ i j, i < j → angle (f i) (f j) ≤ angle (η i) (η j)) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ π) :
    (omega d).real (⋂ i, cap (η i) x) ≤ (omega d).real (⋂ i, cap (f i) x) := by
  refine Csikos.cprime_inter_gram hd (by norm_num) hd η f hη hf hηi hfi (fun i j hij => ?_)
    hx0 hx
  have e1 : ⟪η i, η j⟫ = Real.cos (angle (η i) (η j)) := by
    rw [cos_angle, hη, hη, one_mul, div_one]
  have e2 : ⟪f i, f j⟫ = Real.cos (angle (f i) (f j)) := by
    rw [cos_angle, hf, hf, one_mul, div_one]
  rw [e1, e2]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _) (hle i j hij)

/-- **`lem:cubic` (c)**: "For `k ≥ 3` and any numbers `y_2, y_3`,
`y_2 S_2 + y_3 S_3 = Σ_t (y_3 Λ⁽³⁾_t + (y_2/(k−2)) Σ_{p ⊂ t} Λ⁽²⁾_p)`", the outer sum over triples,
the inner over the three pairs of the triple. Stated for any real-valued `Λ⁽²⁾` on pairs and
`Λ⁽³⁾` on triples. PROVED: "each pair lies in exactly `k − 2` triples" is
`|Ioi b| + |Ioo a b| + |Iio a| = k − 2` for the third index. -/
theorem cubic_dec {k : ℕ} (hk : 3 ≤ k) (Λ2 : Fin k → Fin k → ℝ) (Λ3 : Fin k → Fin k → Fin k → ℝ)
    (y2 y3 : ℝ) :
    y2 * (∑ p ∈ pairs k, Λ2 p.1 p.2) + y3 * (∑ t ∈ triples k, Λ3 t.1 t.2.1 t.2.2) =
      ∑ t ∈ triples k, (y3 * Λ3 t.1 t.2.1 t.2.2 +
        y2 / ((k : ℝ) - 2) * (Λ2 t.1 t.2.1 + Λ2 t.1 t.2.2 + Λ2 t.2.1 t.2.2)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (k : ℝ) - 2 ≠ 0 := by linarith
  -- each pair `a < b` lies in exactly `k − 2` triples: `|Ioi b| + |Ioo a b| + |Iio a| = k − 2`
  have hcount : ∀ a b : Fin k, a < b →
      ((Finset.Ioi b).card : ℝ) + ((Finset.Ioo a b).card : ℝ) + ((Finset.Iio a).card : ℝ) =
        (k : ℝ) - 2 := by
    intro a b hab
    have hb := b.isLt
    have ha : (a : ℕ) < b := Fin.lt_def.1 hab
    rw [Fin.card_Ioi, Fin.card_Ioo, Fin.card_Iio, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have P1 : ∀ a : Fin k, ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b, Λ2 a b =
      ∑ b ∈ Finset.Ioi a, ((Finset.Ioi b).card : ℝ) * Λ2 a b := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have P2 : ∀ a : Fin k, ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b, Λ2 a c =
      ∑ b ∈ Finset.Ioi a, ((Finset.Ioo a b).card : ℝ) * Λ2 a b := by
    intro a
    rw [Finset.sum_comm' (t' := Finset.Ioi a) (s' := fun c => Finset.Ioo a c)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · intro b c
      simp only [Finset.mem_Ioi, Finset.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h1.trans h2⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩⟩
  have P3 : ∑ a : Fin k, ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b, Λ2 b c =
      ∑ a : Fin k, ∑ b ∈ Finset.Ioi a, ((Finset.Iio a).card : ℝ) * Λ2 a b := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun b => Finset.Iio b)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    · intro a b
      simp only [Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio, true_and, and_true]
  have key : ∑ t ∈ triples k, (Λ2 t.1 t.2.1 + Λ2 t.1 t.2.2 + Λ2 t.2.1 t.2.2) =
      ((k : ℝ) - 2) * ∑ p ∈ pairs k, Λ2 p.1 p.2 := by
    have h3 := sum_triples (fun a b c => Λ2 a b + Λ2 a c + Λ2 b c)
    have h2 := sum_pairs Λ2
    rw [h3, h2, Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun a _ => P1 a), Finset.sum_congr rfl (fun a _ => P2 a), P3,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← hcount a b (Finset.mem_Ioi.1 hb)]
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, key]
  field_simp
  ring

/-! ### `lem:ds` (a): the Dawson–Sankoff (quadratic Bonferroni) inequality -/

section DS

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (A : Fin k → Set Ω)

/-- The quadratic bound at the integers: `2n/(κ+1) − 2 C(n,2)/(κ(κ+1)) ≤ [n ≥ 1]`, the difference
from `1` being `−(n−κ)(n−κ−1)/(κ(κ+1)) ≤ 0`. -/
private lemma ds_poly_bound {κ n : ℕ} (hκ : 1 ≤ κ) :
    2 / ((κ : ℝ) + 1) * n - 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * (n.choose 2 : ℝ) ≤
      if 1 ≤ n then 1 else 0 := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have c2 : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hpos : (0 : ℝ) < κ * (κ + 1) := by positivity
  split_ifs with h1
  · have hprod : 0 ≤ ((n : ℝ) - κ) * ((n : ℝ) - κ - 1) := by
      rcases le_or_gt n κ with h | h
      · have : (n : ℝ) ≤ κ := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have : (κ : ℝ) + 1 ≤ n := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have key : 2 / ((κ : ℝ) + 1) * n - 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * (n.choose 2 : ℝ) - 1 =
        -(((n : ℝ) - κ) * ((n : ℝ) - κ - 1)) / (κ * (κ + 1)) := by
      rw [c2]; field_simp; ring
    have : -(((n : ℝ) - κ) * ((n : ℝ) - κ - 1)) / (κ * (κ + 1)) ≤ 0 :=
      div_nonpos_iff.2 (Or.inr ⟨by linarith, hpos.le⟩)
    linarith
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- **`lem:ds` (a)** (`it:ds-ineq`), for a fixed `κ ≥ 1`: "Let `A_1, …, A_k` be events with
`S_1 = Σ_j Pr(A_j)` and `S_2 = Σ_{i<j} Pr(A_i ∩ A_j)`. Then `Pr(⋃ A_j) ≥ DS(S_1, S_2)`", where
`DS(S_1, S_2)` is the supremum over integers `κ ≥ 1` of `2S_1/(κ+1) − 2S_2/(κ(κ+1))`; Lean states
the bound at each such `κ`. Any finite measure; `S_2` over the `2`-subsets.
PROVED as `cubic_ineq`: the quadratic `2z/(κ+1) − 2C(z,2)/(κ(κ+1)) ≤ [z ≥ 1]` at the integers. -/
theorem ds_ineq (μ : Measure Ω) [IsFiniteMeasure μ] (hA : ∀ j, MeasurableSet (A j)) {κ : ℕ}
    (hκ : 1 ≤ κ) :
    2 / ((κ : ℝ) + 1) * (∑ j, μ.real (A j)) - 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) *
      (∑ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin k)), μ.real (⋂ j ∈ t, A j)) ≤
      μ.real (⋃ j, A j) := by
  classical
  have hmeas : ∀ t : Finset (Fin k), MeasurableSet (⋂ j ∈ t, A j) :=
    fun t => Finset.measurableSet_biInter t fun j _ => hA j
  have hint : ∀ n, Integrable (bmom A n) μ := fun n =>
    integrable_finsetSum _ fun t _ => (integrable_const (1 : ℝ)).indicator (hmeas t)
  have hS : ∀ n, ∑ t ∈ Finset.powersetCard n (Finset.univ : Finset (Fin k)),
      μ.real (⋂ j ∈ t, A j) = ∫ ω, bmom A n ω ∂μ := by
    intro n
    unfold bmom
    rw [integral_finsetSum _ fun t _ => (integrable_const (1 : ℝ)).indicator (hmeas t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_indicator_const _ (hmeas t), smul_eq_mul, mul_one, measureReal_def]
  have hS1 : ∑ j, μ.real (A j) = ∫ ω, bmom A 1 ω ∂μ := by
    rw [← hS 1, Finset.powersetCard_one, Finset.sum_map]
    simp
  have hU : μ.real (⋃ j, A j) = ∫ ω, (⋃ j, A j).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    rw [integral_indicator_const _ (MeasurableSet.iUnion hA), smul_eq_mul, mul_one,
      measureReal_def]
  set α : ℝ := 2 / ((κ : ℝ) + 1) with hα
  set β : ℝ := 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) with hβ
  have hcomb : ∫ ω, (α * bmom A 1 ω - β * bmom A 2 ω) ∂μ =
      α * (∫ ω, bmom A 1 ω ∂μ) - β * (∫ ω, bmom A 2 ω ∂μ) := by
    rw [integral_sub ((hint 1).const_mul _) ((hint 2).const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hS1, hS 2, hU, ← hcomb]
  refine integral_mono (((hint 1).const_mul _).sub ((hint 2).const_mul _))
    ((integrable_const (1 : ℝ)).indicator (MeasurableSet.iUnion hA)) fun ω => ?_
  simp only
  rw [bmom_eq, bmom_eq, indicator_union_eq, Nat.choose_one_right]
  exact ds_poly_bound hκ

/-- The `2`-subsets of `Fin k` are the pairs `i < j`. -/
theorem sum_powersetCard_two_eq_pairs {k : ℕ} (F : Finset (Fin k) → ℝ) :
    ∑ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin k)), F t =
      ∑ p ∈ pairs k, F {p.1, p.2} := by
  classical
  have hne : ∀ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin k)), t.Nonempty :=
    fun t ht => Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 ht).2]; norm_num)
  have hlt : ∀ p ∈ pairs k, p.1 < p.2 := fun p hp => by
    unfold pairs at hp; exact (Finset.mem_filter.1 hp).2
  symm
  refine Finset.sum_bij' (fun p _ => ({p.1, p.2} : Finset (Fin k)))
    (fun t ht => (t.min' (hne t ht), t.max' (hne t ht))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (hlt p hp).ne⟩
  · intro t ht
    unfold pairs
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2 : 1 < t.card := by rw [(Finset.mem_powersetCard.1 ht).2]; norm_num
    exact Finset.min'_lt_max'_of_card t h2
  · intro p hp
    have h := hlt p hp
    have h1 : p.1 ∈ ({p.1, p.2} : Finset (Fin k)) := by simp
    have h2 : p.2 ∈ ({p.1, p.2} : Finset (Fin k)) := by simp
    refine Prod.ext ?_ ?_
    · apply le_antisymm
      · exact Finset.min'_le _ p.1 h1
      · refine Finset.le_min' _ ⟨p.1, h1⟩ p.1 fun y hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact le_rfl
        · exact h.le
    · apply le_antisymm
      · refine Finset.max'_le _ ⟨p.1, h1⟩ p.2 fun y hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact h.le
        · exact le_rfl
      · exact Finset.le_max' _ p.2 h2
  · intro t ht
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 ht).2
    have hmin : ({x, y} : Finset (Fin k)).min' (hne _ ht) ∈ ({x, y} : Finset (Fin k)) :=
      Finset.min'_mem _ _
    have hmax : ({x, y} : Finset (Fin k)).max' (hne _ ht) ∈ ({x, y} : Finset (Fin k)) :=
      Finset.max'_mem _ _
    have hlt' : ({x, y} : Finset (Fin k)).min' (hne _ ht) < ({x, y} : Finset (Fin k)).max' (hne _ ht) :=
      Finset.min'_lt_max'_of_card _ (by rw [Finset.card_pair hxy]; norm_num)
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmin hmax ⊢
    constructor
    · rintro (rfl | rfl)
      · exact hmin
      · exact hmax
    · intro hz
      rcases hmin with h1 | h1 <;> rcases hmax with h2 | h2
      · rw [h1] at hlt'; rw [h2] at hlt'; exact absurd hlt' (lt_irrefl _)
      · rcases hz with rfl | rfl
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      · rcases hz with rfl | rfl
        · exact Or.inr h2.symm
        · exact Or.inl h1.symm
      · rw [h1] at hlt'; rw [h2] at hlt'; exact absurd hlt' (lt_irrefl _)
  · intro p _
    rfl

/-- `lem:ds` (a) with `S_2` over the pairs `i < j`, the form `DSmax` uses. -/
theorem ds_ineq_pairs (μ : Measure Ω) [IsFiniteMeasure μ] (hA : ∀ j, MeasurableSet (A j))
    {κ : ℕ} (hκ : 1 ≤ κ) :
    2 / ((κ : ℝ) + 1) * (∑ j, μ.real (A j)) - 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) *
      (∑ p ∈ pairs k, μ.real (A p.1 ∩ A p.2)) ≤ μ.real (⋃ j, A j) := by
  have := ds_ineq A μ hA hκ
  rw [sum_powersetCard_two_eq_pairs (fun t => μ.real (⋂ j ∈ t, A j))] at this
  simpa only [Finset.set_biInter_insert, Finset.set_biInter_singleton] using this

end DS

/-! ### `prop:tree`, `lem:coupled`: pointed lists with few points -/

/-- **A list in a box** (`ssec:app-tree`, `prop:tree`): `k` indexed centres
`b_i` about `c` (`y_i = b_i − c`), an admissible list, `L_Q ≥ L₀` ("`‖y_i‖ ≥ L₀`"), all norms
`< 2√2` (admissibility), and the angles `γ_ij = ∠(y_i, y_j)` in the box
`B = ∏_{i<j} [γ^lo_ij, γ^hi_ij]`. -/
structure InBox {d k : ℕ} (c : E d) (b : Fin k → E d) (L0 : ℝ) (glo ghi : Fin k → Fin k → ℝ) :
    Prop where
  inj : Function.Injective b
  adm : IsAdmissibleList c (Finset.univ.image b)
  L0_le : ∀ i, L0 ≤ dist (b i) c
  lo : ∀ i j, i < j → glo i j ≤ angle (b i - c) (b j - c)
  hi : ∀ i j, i < j → angle (b i - c) (b j - c) ≤ ghi i j
  /-- MODELLING: the paper's boxes are subsets of `[0, π]^{k(k−1)/2}` (`ssec:app-tree`,
  the angles "regarded as a point of `[0, π]^{k(k−1)/2}`"); without it (B-psd) is false, since
  `cos` is antitone only on `[0, π]`. -/
  box : ∀ i j, i < j → 0 ≤ glo i j ∧ ghi i j ≤ π

/-- The direction code of a list in a box: unit vectors whose angles are the list's. -/
theorem InBox.angle_dir {d k : ℕ} {c : E d} {b : Fin k → E d} {L0 : ℝ}
    {glo ghi : Fin k → Fin k → ℝ} (hB : InBox c b L0 glo ghi) (i j : Fin k) :
    angle (dir c (b i)) (dir c (b j)) = angle (b i - c) (b j - c) := by
  have hbi : b i ≠ c := hB.adm.ne_center (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have hbj : b j ≠ c := hB.adm.ne_center (Finset.mem_image_of_mem b (Finset.mem_univ j))
  rw [dir, dir, angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbi))),
    angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbj)))]

theorem InBox.norm_dir {d k : ℕ} {c : E d} {b : Fin k → E d} {L0 : ℝ}
    {glo ghi : Fin k → Fin k → ℝ} (hB : InBox c b L0 glo ghi) (i : Fin k) :
    ‖dir c (b i)‖ = 1 :=
  Sausage.norm_dir (hB.adm.ne_center (Finset.mem_image_of_mem b (Finset.mem_univ i)))

/-- **A partition into bands** `1 = v₀ < v₁ < … < v_N = √2` (`ssec:app-tree`). -/
structure Bands (v : ℕ → ℝ) (N : ℕ) : Prop where
  N_pos : 1 ≤ N
  v0 : v 0 = 1
  vN : v N = Real.sqrt 2
  mono : ∀ β < N, v β < v (β + 1)

/-- The bands are monotone: `v i ≤ v j` for `i ≤ j ≤ N`. -/
theorem Bands.le_of_le {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) {i j : ℕ} (hij : i ≤ j)
    (hjN : j ≤ N) : v i ≤ v j := by
  revert hjN
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ m him ih => exact fun h => (ih (by omega)).trans (hv.mono m (by omega)).le

/-- `1 ≤ v β` on `[0, N]`. -/
theorem Bands.one_le {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) {β : ℕ} (hβ : β ≤ N) : 1 ≤ v β := by
  rw [← hv.v0]; exact hv.le_of_le (Nat.zero_le _) hβ

/-- `v β ≤ √2` on `[0, N]`. -/
theorem Bands.le_sqrt_two {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) {β : ℕ} (hβ : β ≤ N) :
    v β ≤ Real.sqrt 2 := by
  rw [← hv.vN]; exact hv.le_of_le hβ le_rfl

/-- The `σ_β` integrand is continuous, hence interval integrable, on `[a, b] ⊂ (0, ∞)`. -/
theorem intervalIntegrable_sig_integrand (d : ℕ) (r : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (d : ℝ) * t ^ (d - 1) * capMeasure d (aRadOf r t)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  refine ((continuous_const.mul (continuous_pow (d - 1))).continuousOn).mul ?_
  exact (continuous_capMeasure d).comp_continuousOn
    ((continuousOn_aRadOf r).mono fun t ht => (lt_of_lt_of_le ha ht.1).ne')

/-- The `Λ_β` integrand is interval integrable on `[a, b] ⊂ [1, ∞)`: `t ↦ ℓ_d(b(t), γ)` is antitone
there (`1/t` decreases, `arcsin` increases, the lens grows with its radius), and the factor
`d t^{d−1}` is continuous. -/
theorem intervalIntegrable_lam_integrand (d : ℕ) (γ : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (d : ℝ) * t ^ (d - 1) * lens d (bRad t) γ) volume a b := by
  have hanti : AntitoneOn (fun t => lens d (bRad t) γ) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht t' _ htt'
    refine lens_mono_rad d ?_ γ
    unfold bRad
    exact Real.arcsin_le_arcsin (one_div_le_one_div_of_le (by linarith [ht.1]) htt')
  exact hanti.intervalIntegrable.continuousOn_mul
    (continuous_const.mul (continuous_pow (d - 1))).continuousOn

/-- `Cb_β = ∫_β d v^{d−1} C_d(b(v)) dv` (`ssec:app-tree`). -/
def Cb (d : ℕ) (v : ℕ → ℝ) (β : ℕ) : ℝ :=
  ∫ t in v (β - 1)..v β, (d : ℝ) * t ^ (d - 1) * capMeasure d (bRad t)

/-- `Λ_β(γ) = ∫_β d v^{d−1} ℓ_d(b(v), γ) dv`. -/
def Lam (d : ℕ) (v : ℕ → ℝ) (β : ℕ) (γ : ℝ) : ℝ :=
  ∫ t in v (β - 1)..v β, (d : ℝ) * t ^ (d - 1) * lens d (bRad t) γ

/-- `σ_β(r) = ∫_β d v^{d−1} C_d(a_r(v)) dv`. -/
def sig (d : ℕ) (v : ℕ → ℝ) (β : ℕ) (r : ℝ) : ℝ :=
  ∫ t in v (β - 1)..v β, (d : ℝ) * t ^ (d - 1) * capMeasure d (aRadOf r t)

/-- The Dawson–Sankoff term `max_{1 ≤ κ ≤ k} (2k A/(κ+1) − 2ξ/(κ(κ+1)))` (`ssec:app-tree`;
`lem:ds` (a)), as the `sSup` of a finite set (junk `0` at `k = 0`). -/
def DSmax (k : ℕ) (A ξ : ℝ) : ℝ :=
  sSup (((Finset.Icc 1 k).image fun κ : ℕ =>
    2 * k * A / ((κ : ℝ) + 1) - 2 * ξ / ((κ : ℝ) * ((κ : ℝ) + 1)) : Finset ℝ) : Set ℝ)

/-- The Dawson–Sankoff term is non-increasing in `ξ` (each term is, and the `sSup` of a
nonempty finite set is monotone termwise; at `k = 0` both sides are `sSup ∅`). -/
theorem DSmax_anti (k : ℕ) (A : ℝ) {ξ ξ' : ℝ} (hξ : ξ ≤ ξ') : DSmax k A ξ' ≤ DSmax k A ξ := by
  unfold DSmax
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.Icc_eq_empty (by norm_num)]; simp
  · have hne : (((Finset.Icc 1 k).image fun κ : ℕ =>
        2 * k * A / ((κ : ℝ) + 1) - 2 * ξ' / ((κ : ℝ) * ((κ : ℝ) + 1)) : Finset ℝ) : Set ℝ).Nonempty :=
      ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨le_rfl, hk⟩))⟩
    refine csSup_le hne fun y hy => ?_
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    refine le_trans ?_
      (le_csSup (Finset.bddAbove _) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hκ)))
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) _

/-- **`F_β(ξ, υ) = max{0, Cb_β, max_κ(2k Cb_β/(κ+1) − 2ξ/(κ(κ+1)))} − υ`**
(`ssec:app-tree`), with `A = Cb_β`. -/
def Fband (k : ℕ) (A ξ υ : ℝ) : ℝ := max (max 0 A) (DSmax k A ξ) - υ

/-- `I_lo(B) = Σ_β F_β(Σ_{i<j} Λ_β(γ^lo_ij), Σ*_β)` (`prop:tree` (b), `:725–728`). -/
def Ilo (d k : ℕ) (v : ℕ → ℝ) (N : ℕ) (glo : Fin k → Fin k → ℝ) (Sstar : ℕ → ℝ) : ℝ :=
  ∑ β ∈ Finset.Icc 1 N,
    Fband k (Cb d v β) (∑ p ∈ pairs k, Lam d v β (glo p.1 p.2)) (Sstar β)

/-- **`prop:tree` (a)**: for every list in question,
`I(Q) ≥ Σ_β F_β(Σ_{i<j} Λ_β(γ_ij), Σ_i σ_β(r_i))`. PROVED (Dawson–Sankoff on the big caps at each
`v`, Boole on the small caps, integrated over each band). -/
theorem tree_pt {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) {c : E d} {b : Fin k → E d} {L0 : ℝ}
    (hL0 : 2 ≤ L0) (hL0' : L0 < 2 * Real.sqrt 2) {glo ghi : Fin k → Fin k → ℝ}
    (hB : InBox c b L0 glo ghi) {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) :
    ∑ β ∈ Finset.Icc 1 N,
      Fband k (Cb d v β) (∑ p ∈ pairs k, Lam d v β (angle (b p.1 - c) (b p.2 - c)))
        (∑ i, sig d v β (dist (b i) c)) ≤ Ilist d c (Finset.univ.image b) := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hunit : ∀ i, ‖dir c (b i)‖ = 1 := fun i => hB.norm_dir i
  have hbR : ∀ t : ℝ, 1 ≤ t → 0 ≤ bRad t ∧ bRad t ≤ π / 2 := fun t ht =>
    ⟨Real.arcsin_nonneg.2 (by positivity), Real.arcsin_le_pi_div_two _⟩
  -- the two unions over `Fin k`
  have hUbig : ∀ t, Ubig c (Finset.univ.image b) t = ⋃ i, cap (dir c (b i)) (bRad t) := by
    intro t
    unfold Ubig
    rw [Finset.set_biUnion_finset_image]
    ext u; simp
  have hUsmall : ∀ t, Usmall c (Finset.univ.image b) t =
      ⋃ i, cap (dir c (b i)) (aRadOf (dist (b i) c) t) := by
    intro t
    unfold Usmall
    rw [Finset.set_biUnion_finset_image]
    ext u; simp [aRad]
  -- `S₁`, `S₂`, Dawson–Sankoff and Boole at a fixed `t`
  have hS1 : ∀ t : ℝ, 1 ≤ t →
      ∑ i, (omega d).real (cap (dir c (b i)) (bRad t)) = k * capMeasure d (bRad t) := by
    intro t ht
    rw [Finset.sum_congr rfl fun i _ => omega_cap hd2 (hunit i) (hbR t ht).1
      (by linarith [(hbR t ht).2, Real.pi_pos]), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hS2 : ∀ t : ℝ,
      ∑ p ∈ pairs k, (omega d).real (cap (dir c (b p.1)) (bRad t) ∩ cap (dir c (b p.2)) (bRad t)) =
        ∑ p ∈ pairs k, lens d (bRad t) (angle (b p.1 - c) (b p.2 - c)) := by
    intro t
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lens_eq_of_angle hd2 (hunit _) (hunit _), hB.angle_dir]
  have hDS : ∀ t : ℝ, 1 ≤ t → ∀ κ : ℕ, 1 ≤ κ →
      2 / ((κ : ℝ) + 1) * (k * capMeasure d (bRad t)) - 2 / ((κ : ℝ) * ((κ : ℝ) + 1)) *
        ∑ p ∈ pairs k, lens d (bRad t) (angle (b p.1 - c) (b p.2 - c)) ≤
        (omega d).real (Ubig c (Finset.univ.image b) t) := by
    intro t ht κ hκ
    rw [hUbig, ← hS1 t ht, ← hS2 t]
    exact ds_ineq_pairs (fun i => cap (dir c (b i)) (bRad t)) (omega d)
      (fun i => (isClosed_cap _ _).measurableSet) hκ
  have hBoole : ∀ t : ℝ, (omega d).real (Usmall c (Finset.univ.image b) t) ≤
      ∑ i, capMeasure d (aRadOf (dist (b i) c) t) := by
    intro t
    rw [hUsmall]
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (omega_cap hd2 (hunit i) (Real.arccos_nonneg (min 1 (dist (b i) c / (2 * t))))
      (Real.arccos_le_pi _)).le
  have hone : ∀ t : ℝ, 1 ≤ t →
      capMeasure d (bRad t) ≤ (omega d).real (Ubig c (Finset.univ.image b) t) := by
    intro t ht
    rw [hUbig, ← omega_cap hd2 (hunit ⟨0, by omega⟩) (hbR t ht).1
      (by linarith [(hbR t ht).2, Real.pi_pos])]
    exact measureReal_mono (Set.subset_iUnion (fun i => cap (dir c (b i)) (bRad t)) ⟨0, by omega⟩)
  -- integrability on a band `[a, a'] ⊆ [1, √2]`
  have hpow : ∀ t : ℝ, 1 ≤ t → 0 ≤ (d : ℝ) * t ^ (d - 1) := fun t ht =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  have hIU : ∀ a a' : ℝ, 1 ≤ a → a ≤ a' → IntervalIntegrable
      (fun t => (d : ℝ) * t ^ (d - 1) * (omega d).real (Ubig c (Finset.univ.image b) t))
      volume a a' := by
    intro a a' ha haa'
    have hanti : AntitoneOn (fun t => (omega d).real (Ubig c (Finset.univ.image b) t))
        (Set.uIcc a a') := by
      rw [Set.uIcc_of_le haa']
      intro t ht t' _ htt'
      refine measureReal_mono ?_
      rw [hUbig, hUbig]
      refine Set.iUnion_mono fun i u hu => ?_
      change angle _ _ ≤ _ at hu ⊢
      refine le_trans hu ?_
      unfold bRad
      exact Real.arcsin_le_arcsin (one_div_le_one_div_of_le (by linarith [ht.1]) htt')
    exact hanti.intervalIntegrable.continuousOn_mul
      (continuous_const.mul (continuous_pow (d - 1))).continuousOn
  have hIS : ∀ a a' : ℝ, 1 ≤ a → a ≤ a' → IntervalIntegrable
      (fun t => (d : ℝ) * t ^ (d - 1) * (omega d).real (Usmall c (Finset.univ.image b) t))
      volume a a' := by
    intro a a' ha haa'
    have hmono : MonotoneOn (fun t => (omega d).real (Usmall c (Finset.univ.image b) t))
        (Set.uIcc a a') := by
      rw [Set.uIcc_of_le haa']
      intro t ht t' _ htt'
      refine measureReal_mono ?_
      rw [hUsmall, hUsmall]
      refine Set.iUnion_mono fun i u hu => ?_
      change angle _ _ ≤ _ at hu ⊢
      refine le_trans hu ?_
      unfold aRadOf
      refine Real.arccos_le_arccos (min_le_min le_rfl ?_)
      exact div_le_div_of_nonneg_left dist_nonneg (by linarith [ht.1]) (by linarith)
    exact hmono.intervalIntegrable.continuousOn_mul
      (continuous_const.mul (continuous_pow (d - 1))).continuousOn
  have hIC : ∀ a a' : ℝ, 1 ≤ a → a ≤ a' → IntervalIntegrable
      (fun t => (d : ℝ) * t ^ (d - 1) * capMeasure d (bRad t)) volume a a' := by
    intro a a' ha haa'
    have hanti : AntitoneOn (fun t => capMeasure d (bRad t)) (Set.uIcc a a') := by
      rw [Set.uIcc_of_le haa']
      intro t ht t' ht' htt'
      have h1 := hbR t (ha.trans ht.1)
      have h2 := hbR t' (ha.trans ht'.1)
      refine capMeasure_mono hd2 ⟨h2.1, by linarith [h2.2, Real.pi_pos]⟩
        ⟨h1.1, by linarith [h1.2, Real.pi_pos]⟩ ?_
      unfold bRad
      exact Real.arcsin_le_arcsin (one_div_le_one_div_of_le (by linarith [ht.1]) htt')
    exact hanti.intervalIntegrable.continuousOn_mul
      (continuous_const.mul (continuous_pow (d - 1))).continuousOn
  have hISum : ∀ a a' : ℝ, 1 ≤ a → a ≤ a' → IntervalIntegrable
      (fun t => ∑ p ∈ pairs k, (d : ℝ) * t ^ (d - 1) * lens d (bRad t) (angle (b p.1 - c) (b p.2 - c)))
      volume a a' := by
    intro a a' ha haa'
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ fun p _ =>
      intervalIntegrable_iff.1 (intervalIntegrable_lam_integrand d _ ha haa')
  -- one band
  have hband : ∀ β, 1 ≤ β → β ≤ N →
      Fband k (Cb d v β) (∑ p ∈ pairs k, Lam d v β (angle (b p.1 - c) (b p.2 - c)))
        (∑ i, sig d v β (dist (b i) c)) ≤
      ∫ t in v (β - 1)..v β, (d : ℝ) * t ^ (d - 1) *
        ((omega d).real (Ubig c (Finset.univ.image b) t) -
          (omega d).real (Usmall c (Finset.univ.image b) t)) := by
    intro β hβ hβN
    have ha1 : 1 ≤ v (β - 1) := hv.one_le (by omega)
    have hab : v (β - 1) ≤ v β := hv.le_of_le (Nat.sub_le _ _) hβN
    have hU0 : 0 ≤ ∫ t in v (β - 1)..v β,
        (d : ℝ) * t ^ (d - 1) * (omega d).real (Ubig c (Finset.univ.image b) t) :=
      intervalIntegral.integral_nonneg hab fun t ht =>
        mul_nonneg (hpow t (ha1.trans ht.1)) measureReal_nonneg
    have hUC : Cb d v β ≤ ∫ t in v (β - 1)..v β,
        (d : ℝ) * t ^ (d - 1) * (omega d).real (Ubig c (Finset.univ.image b) t) := by
      unfold Cb
      refine intervalIntegral.integral_mono_on hab (hIC _ _ ha1 hab) (hIU _ _ ha1 hab)
        fun t ht => mul_le_mul_of_nonneg_left (hone t (ha1.trans ht.1)) (hpow t (ha1.trans ht.1))
    have hUDS : ∀ κ : ℕ, 1 ≤ κ →
        2 * k * Cb d v β / ((κ : ℝ) + 1) -
          2 * (∑ p ∈ pairs k, Lam d v β (angle (b p.1 - c) (b p.2 - c))) /
            ((κ : ℝ) * ((κ : ℝ) + 1)) ≤
        ∫ t in v (β - 1)..v β,
          (d : ℝ) * t ^ (d - 1) * (omega d).real (Ubig c (Finset.univ.image b) t) := by
      intro κ hκ
      have hint : ∫ t in v (β - 1)..v β,
          (2 * k / ((κ : ℝ) + 1) * ((d : ℝ) * t ^ (d - 1) * capMeasure d (bRad t)) -
            2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * ∑ p ∈ pairs k,
              (d : ℝ) * t ^ (d - 1) * lens d (bRad t) (angle (b p.1 - c) (b p.2 - c))) =
          2 * k * Cb d v β / ((κ : ℝ) + 1) -
            2 * (∑ p ∈ pairs k, Lam d v β (angle (b p.1 - c) (b p.2 - c))) /
              ((κ : ℝ) * ((κ : ℝ) + 1)) := by
        rw [intervalIntegral.integral_sub ((hIC _ _ ha1 hab).const_mul _)
          ((hISum _ _ ha1 hab).const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun p _ => intervalIntegrable_lam_integrand d _ ha1 hab]
        unfold Cb Lam
        ring
      rw [← hint]
      refine intervalIntegral.integral_mono_on hab
        (((hIC _ _ ha1 hab).const_mul _).sub ((hISum _ _ ha1 hab).const_mul _)) (hIU _ _ ha1 hab)
        fun t ht => ?_
      have h := mul_le_mul_of_nonneg_left (hDS t (ha1.trans ht.1) κ hκ) (hpow t (ha1.trans ht.1))
      have e : (d : ℝ) * t ^ (d - 1) * (2 / ((κ : ℝ) + 1) * (k * capMeasure d (bRad t)) -
          2 / ((κ : ℝ) * ((κ : ℝ) + 1)) *
            ∑ p ∈ pairs k, lens d (bRad t) (angle (b p.1 - c) (b p.2 - c))) =
          2 * k / ((κ : ℝ) + 1) * ((d : ℝ) * t ^ (d - 1) * capMeasure d (bRad t)) -
            2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * ∑ p ∈ pairs k,
              (d : ℝ) * t ^ (d - 1) * lens d (bRad t) (angle (b p.1 - c) (b p.2 - c)) := by
        have hsum : (d : ℝ) * t ^ (d - 1) * (2 / ((κ : ℝ) * ((κ : ℝ) + 1)) *
            ∑ p ∈ pairs k, lens d (bRad t) (angle (b p.1 - c) (b p.2 - c))) =
            2 / ((κ : ℝ) * ((κ : ℝ) + 1)) * ∑ p ∈ pairs k,
              (d : ℝ) * t ^ (d - 1) * lens d (bRad t) (angle (b p.1 - c) (b p.2 - c)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [mul_sub, hsum]
        ring
      rw [e] at h
      exact h
    have hmax : max (max 0 (Cb d v β))
        (DSmax k (Cb d v β) (∑ p ∈ pairs k, Lam d v β (angle (b p.1 - c) (b p.2 - c)))) ≤
        ∫ t in v (β - 1)..v β,
          (d : ℝ) * t ^ (d - 1) * (omega d).real (Ubig c (Finset.univ.image b) t) := by
      refine max_le (max_le hU0 hUC) ?_
      unfold DSmax
      refine csSup_le ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩))⟩ fun y hy => ?_
      obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hUDS κ (Finset.mem_Icc.1 hκ).1
    have hsmall : ∫ t in v (β - 1)..v β,
        (d : ℝ) * t ^ (d - 1) * (omega d).real (Usmall c (Finset.univ.image b) t) ≤
        ∑ i, sig d v β (dist (b i) c) := by
      unfold sig
      rw [← intervalIntegral.integral_finsetSum
        fun i _ => intervalIntegrable_sig_integrand d _ (by linarith) hab]
      refine intervalIntegral.integral_mono_on hab (hIS _ _ ha1 hab) ?_ fun t ht => ?_
      · rw [intervalIntegrable_iff]
        exact integrable_finsetSum _ fun i _ =>
          intervalIntegrable_iff.1 (intervalIntegrable_sig_integrand d _ (by linarith) hab)
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hBoole t) (hpow t (ha1.trans ht.1))
    have e2 : ∫ t in v (β - 1)..v β, (d : ℝ) * t ^ (d - 1) *
        ((omega d).real (Ubig c (Finset.univ.image b) t) -
          (omega d).real (Usmall c (Finset.univ.image b) t)) =
        (∫ t in v (β - 1)..v β,
          (d : ℝ) * t ^ (d - 1) * (omega d).real (Ubig c (Finset.univ.image b) t)) -
        ∫ t in v (β - 1)..v β,
          (d : ℝ) * t ^ (d - 1) * (omega d).real (Usmall c (Finset.univ.image b) t) := by
      simp_rw [mul_sub]
      exact intervalIntegral.integral_sub (hIU _ _ ha1 hab) (hIS _ _ ha1 hab)
    unfold Fband
    rw [e2]
    linarith
  -- sum the bands
  have hint' : ∀ m < N, IntervalIntegrable (fun t => (d : ℝ) * t ^ (d - 1) *
      ((omega d).real (Ubig c (Finset.univ.image b) t) -
        (omega d).real (Usmall c (Finset.univ.image b) t))) volume (v m) (v (m + 1)) := by
    intro m hm
    have e : (fun t => (d : ℝ) * t ^ (d - 1) *
        ((omega d).real (Ubig c (Finset.univ.image b) t) -
          (omega d).real (Usmall c (Finset.univ.image b) t))) =
        fun t => (d : ℝ) * t ^ (d - 1) * (omega d).real (Ubig c (Finset.univ.image b) t) -
          (d : ℝ) * t ^ (d - 1) * (omega d).real (Usmall c (Finset.univ.image b) t) := by
      funext t; ring
    rw [e]
    exact (hIU _ _ (hv.one_le (by omega)) (hv.mono m hm).le).sub
      (hIS _ _ (hv.one_le (by omega)) (hv.mono m hm).le)
  calc ∑ β ∈ Finset.Icc 1 N, Fband k (Cb d v β)
        (∑ p ∈ pairs k, Lam d v β (angle (b p.1 - c) (b p.2 - c))) (∑ i, sig d v β (dist (b i) c))
      ≤ ∑ β ∈ Finset.Icc 1 N, ∫ t in v (β - 1)..v β, (d : ℝ) * t ^ (d - 1) *
          ((omega d).real (Ubig c (Finset.univ.image b) t) -
            (omega d).real (Usmall c (Finset.univ.image b) t)) :=
        Finset.sum_le_sum fun β hβ => hband β (Finset.mem_Icc.1 hβ).1 (Finset.mem_Icc.1 hβ).2
    _ = ∑ m ∈ Finset.range N, ∫ t in v m..v (m + 1), (d : ℝ) * t ^ (d - 1) *
          ((omega d).real (Ubig c (Finset.univ.image b) t) -
            (omega d).real (Usmall c (Finset.univ.image b) t)) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by simp) fun m _ => ?_
        rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega]
    _ = ∫ t in v 0..v N, (d : ℝ) * t ^ (d - 1) *
          ((omega d).real (Ubig c (Finset.univ.image b) t) -
            (omega d).real (Usmall c (Finset.univ.image b) t)) :=
        intervalIntegral.sum_integral_adjacent_intervals hint'
    _ = Ilist d c (Finset.univ.image b) := by rw [hv.v0, hv.vN]; rfl

/-- **`prop:tree` (b), the monotonicities**: `Λ_β` is non-increasing
(on `[0, π]`: `lem:app-lens`), `σ_β` is non-increasing, `F_β` is non-increasing in both arguments.
PROVED. -/
theorem tree_box_mono {d : ℕ} (hd : 3 ≤ d) {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) {β : ℕ}
    (hβ : 1 ≤ β) (hβN : β ≤ N) (k : ℕ) :
    AntitoneOn (Lam d v β) (Icc 0 π) ∧ Antitone (sig d v β) ∧
      (∀ A, ∀ ξ ξ' υ, ξ ≤ ξ' → Fband k A ξ' υ ≤ Fband k A ξ υ) ∧
      (∀ A ξ υ υ', υ ≤ υ' → Fband k A ξ υ' ≤ Fband k A ξ υ) := by
  have hd2 : 2 ≤ d := by omega
  have ha1 : 1 ≤ v (β - 1) := hv.one_le (by omega)
  have hab : v (β - 1) ≤ v β := hv.le_of_le (Nat.sub_le _ _) hβN
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ hγ γ' hγ' hle
    unfold Lam
    refine intervalIntegral.integral_mono_on hab (intervalIntegrable_lam_integrand d γ' ha1 hab)
      (intervalIntegrable_lam_integrand d γ ha1 hab) fun t ht => ?_
    have ht1 : 1 ≤ t := ha1.trans ht.1
    have hb0 : 0 ≤ bRad t := Real.arcsin_nonneg.2 (by positivity)
    have hbπ : bRad t ≤ π / 2 := Real.arcsin_le_pi_div_two _
    exact mul_le_mul_of_nonneg_left (lens_antitone hd2 hb0 hbπ hγ hγ' hle)
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
  · intro r r' hrr'
    unfold sig
    refine intervalIntegral.integral_mono_on hab
      (intervalIntegrable_sig_integrand d r' (by linarith) hab)
      (intervalIntegrable_sig_integrand d r (by linarith) hab) fun t ht => ?_
    have ht1 : 1 ≤ t := ha1.trans ht.1
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
    have h1 : aRadOf r' t ≤ aRadOf r t := by
      unfold aRadOf
      exact Real.arccos_le_arccos
        (min_le_min le_rfl (div_le_div_of_nonneg_right hrr' (by linarith)))
    exact capMeasure_mono hd2 ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h1
  · intro A ξ ξ' υ hξ
    unfold Fband
    exact sub_le_sub_right (max_le_max le_rfl (DSmax_anti k A hξ)) υ
  · intro A ξ υ υ' hυ
    unfold Fband
    exact sub_le_sub_left hυ _

/-- **`prop:tree` (b), the box bound**: "if `Σ*_β ≥ Σ_i σ_β(r_i)` for
every `Q` in question, `I(Q) ≥ I_lo(B)`". From (a) and the monotonicities. PROVED. -/
theorem tree_box {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) {c : E d} {b : Fin k → E d} {L0 : ℝ}
    (hL0 : 2 ≤ L0) (hL0' : L0 < 2 * Real.sqrt 2) {glo ghi : Fin k → Fin k → ℝ}
    (hB : InBox c b L0 glo ghi) {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) (Sstar : ℕ → ℝ)
    (hSs : ∀ β, 1 ≤ β → β ≤ N → ∑ i, sig d v β (dist (b i) c) ≤ Sstar β) :
    Ilo d k v N glo Sstar ≤ Ilist d c (Finset.univ.image b) := by
  refine le_trans ?_ (tree_pt hd hk hL0 hL0' hB hv)
  unfold Ilo
  refine Finset.sum_le_sum fun β hβ => ?_
  obtain ⟨hβ1, hβN⟩ := Finset.mem_Icc.1 hβ
  obtain ⟨hLam, -, hFξ, hFυ⟩ := tree_box_mono hd hv hβ1 hβN k
  refine le_trans (hFυ _ _ _ _ (hSs β hβ1 hβN)) (hFξ _ _ _ _ ?_)
  refine Finset.sum_le_sum fun p hp => ?_
  have hp' : p.1 < p.2 := by unfold pairs at hp; exact (Finset.mem_filter.1 hp).2
  obtain ⟨hlo0, -⟩ := hB.box p.1 p.2 hp'
  exact hLam ⟨hlo0, (hB.lo _ _ hp').trans (angle_le_pi _ _)⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ (hB.lo _ _ hp')

/-- **`prop:tree` (c), first criterion**: "Let `θ_lo ≥ 0` be a lower
bound for `θ(E_Q)` over the lists in question. Then `𝔐(Q) ≥ 0` for all of them if
`I_lo(B) ≥ (1 − θ_lo)(T_d − 1)`, in particular if `I_lo(B) ≥ T_d − 1`." From `tree_box` and
`lem:app-layer` (c). PROVED. -/
theorem tree_leaf {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) {c : E d} {b : Fin k → E d} {L0 : ℝ}
    (hL0 : 2 ≤ L0) (hL0' : L0 < 2 * Real.sqrt 2) {glo ghi : Fin k → Fin k → ℝ}
    (hB : InBox c b L0 glo ghi) {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) (Sstar : ℕ → ℝ)
    (hSs : ∀ β, 1 ≤ β → β ≤ N → ∑ i, sig d v β (dist (b i) c) ≤ Sstar β) {θlo : ℝ}
    (hθ0 : 0 ≤ θlo) (hθ : θlo ≤ thetaCode (dirs c (Finset.univ.image b)))
    (hI : (1 - θlo) * (T d - 1) ≤ Ilo d k v N glo Sstar) :
    0 ≤ Mcap d c (Finset.univ.image b) := by
  have hIl := tree_box hd hk hL0 hL0' hB hv Sstar hSs
  have hne : (Finset.univ.image b).Nonempty :=
    ⟨b ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [Mcap_eq_layer hd c _ hne fun b' hb' => hB.adm.norm_ge b' hb']
  have hT : 1 < T d := one_lt_T (by omega)
  have h1 : 0 ≤ (thetaCode (dirs c (Finset.univ.image b)) - θlo) * (T d - 1) :=
    mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hT.le)
  exact mul_nonneg (K_pos d).le (by nlinarith)

/-- **`prop:tree` (c), second criterion = Lemma U′** (OUTLINE §4
L192 "the pointed credit threshold", PROVISIONAL identification, leanscope 2026-10-08): "and also
if `θ_lo ≥ (T_d − 𝒵)/(T_d − 1)`, where `𝒵 ≤ ∫ w_{L₀}(α_E) dω` for every `k`-code `E` whose angles
lie in `B`." Here `𝒵` is any number below the integral on every `k`-code with angles in the box
(the DP value of `lem:dp-sound` in practice). From `lem:app-layer` (a), (c):
`𝔐(Q)/K_d ≥ 𝒵 − 1 − (T_d − 1)(1 − θ) = (T_d − 1)θ − (T_d − 𝒵)`. PROVED. -/
theorem tree_leaf_credit {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) {c : E d} {b : Fin k → E d}
    {L0 : ℝ} (hL0 : 2 ≤ L0) (hL0' : L0 < 2 * Real.sqrt 2) {glo ghi : Fin k → Fin k → ℝ}
    (hB : InBox c b L0 glo ghi) {θlo : ℝ} (hθ0 : 0 ≤ θlo)
    (hθ : θlo ≤ thetaCode (dirs c (Finset.univ.image b))) {Zval : ℝ}
    (hZ : ∀ Ecode : Finset (E d), Ecode.card = k → (∀ η ∈ Ecode, ‖η‖ = 1) →
      (∃ e : Fin k → E d, Function.Injective e ∧ Finset.univ.image e = Ecode ∧
        ∀ i j, i < j → glo i j ≤ angle (e i) (e j) ∧ angle (e i) (e j) ≤ ghi i j) →
      Zval ≤ ∫ u, wKernel d L0 (alphaE Ecode (u : E d)) ∂(omega d))
    (hcred : (T d - Zval) / (T d - 1) ≤ θlo) :
    0 ≤ Mcap d c (Finset.univ.image b) := by
  classical
  set Q := Finset.univ.image b with hQdef
  rw [Mcap_eq_integral_wList (by omega) c Q]
  have hQc : ∀ b' ∈ Q, b' ≠ c := fun b' hb' => hB.adm.ne_center hb'
  have hLQ : ∀ b' ∈ Q, L0 ≤ dist b' c := by
    intro b' hb'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb'
    exact hB.L0_le i
  -- `∫ w_Q ≥ ∫ w_{L₀}(α_{E_Q})` (`lem:app-layer` (a))
  have h1 : ∫ u, wKernel d L0 (alphaE (dirs c Q) (u : E d)) ∂(omega d) ≤
      ∫ u, wList c Q (u : E d) ∂(omega d) :=
    integral_mono (integrable_wKernel _ (by linarith)) (integrable_wList c Q)
      fun u => wList_ge_wKernel c Q hQc (by linarith) hLQ u
  -- `E_Q` is a `k`-code whose angles lie in the box: `𝒵 ≤ ∫ w_{L₀}(α_{E_Q})`
  have hcardQ : Q.card = k := by
    rw [hQdef, Finset.card_image_of_injective _ hB.inj, Finset.card_univ, Fintype.card_fin]
  have himg : Finset.univ.image (fun i => dir c (b i)) = dirs c Q := by
    rw [hQdef, dirs, Finset.image_image]; rfl
  have hinj : Function.Injective fun i => dir c (b i) := by
    have hc : (Finset.univ.image fun i => dir c (b i)).card = (Finset.univ : Finset (Fin k)).card := by
      rw [himg, card_dirs_of_admissible hB.adm, hcardQ, Finset.card_univ, Fintype.card_fin]
    have := Finset.card_image_iff.1 hc
    rwa [Finset.coe_univ, Set.injOn_univ] at this
  have h2 : Zval ≤ ∫ u, wKernel d L0 (alphaE (dirs c Q) (u : E d)) ∂(omega d) :=
    hZ (dirs c Q) ((card_dirs_of_admissible hB.adm).trans hcardQ) (norm_dir_of_admissible hB.adm)
      ⟨fun i => dir c (b i), hinj, himg, fun i j hij => by
        rw [hB.angle_dir i j]; exact ⟨hB.lo i j hij, hB.hi i j hij⟩⟩
  have hK := K_pos d
  have hKT : K d * T d = 2 := by unfold T; field_simp
  have hT : 1 < T d := one_lt_T (by omega)
  have h3 : T d - Zval ≤ θlo * (T d - 1) := (div_le_iff₀ (by linarith)).1 hcred
  have h4 : θlo * (T d - 1) ≤ thetaCode (dirs c Q) * (T d - 1) :=
    mul_le_mul_of_nonneg_right hθ (by linarith)
  have h5 : 0 ≤ K d * (Zval + thetaCode (dirs c Q) * (T d - 1) - T d) :=
    mul_nonneg hK.le (by linarith)
  have h6 : K d * thetaCode (dirs c Q) * T d = 2 * thetaCode (dirs c Q) := by
    rw [mul_right_comm, hKT]
  have hKI : K d * Zval ≤ K d * ∫ u, wList c Q (u : E d) ∂(omega d) :=
    mul_le_mul_of_nonneg_left (h2.trans h1) hK.le
  nlinarith [h5, hKI, h6, hKT]

/-- **`prop:tree` (d), separation**: "A box contains no list if some
`γ^hi_ij < γ₀`". PROVED: `lem:near` (b) on the list. -/
theorem tree_empty_sep {d k : ℕ} {c : E d} {L0 : ℝ} {glo ghi : Fin k → Fin k → ℝ}
    (h : ∃ i j, i < j ∧ ghi i j < gamma0) : ¬ ∃ b : Fin k → E d, InBox c b L0 glo ghi := by
  rintro ⟨b, hB⟩
  obtain ⟨i, j, hij, hlt⟩ := h
  have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hB.inj h)
  have hbi : b i ∈ Finset.univ.image b := Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hbj : b j ∈ Finset.univ.image b := Finset.mem_image_of_mem b (Finset.mem_univ j)
  have := angle_ge_gamma0_of_dists (hB.adm.norm_ge _ hbi) (hB.adm.norm_ge _ hbj)
    (hB.adm.norm_lt _ hbi).le (hB.adm.norm_lt _ hbj).le (hB.adm.sep _ hbi _ hbj hne)
  linarith [hB.hi i j hij]

/-- **`prop:tree` (d), the triangle inequalities**: no list "if some
three angles violate the triangle inequality `γ_ij ≤ γ_il + γ_jl` or the bound
`γ_ij + γ_il + γ_jl ≤ 2π` throughout the box". The three triangle inequalities: PROVED
(`InnerProductGeometry.angle_le_angle_add_angle` on the difference vectors); the perimeter bound
is `tree_empty_tri_sum`. -/
theorem tree_empty_tri {d k : ℕ} {c : E d} {L0 : ℝ} {glo ghi : Fin k → Fin k → ℝ}
    (h : ∃ i j l, i < j ∧ j < l ∧
      (ghi i l + ghi j l < glo i j ∨ ghi i j + ghi j l < glo i l ∨ ghi i j + ghi i l < glo j l)) :
    ¬ ∃ b : Fin k → E d, InBox c b L0 glo ghi := by
  rintro ⟨b, hB⟩
  obtain ⟨i, j, l, hij, hjl, hcase⟩ := h
  have hil : i < l := hij.trans hjl
  have t1 : angle (b i - c) (b j - c) ≤ angle (b i - c) (b l - c) + angle (b j - c) (b l - c) := by
    rw [angle_comm (b j - c) (b l - c)]; exact angle_le_angle_add_angle _ _ _
  have t2 : angle (b i - c) (b l - c) ≤ angle (b i - c) (b j - c) + angle (b j - c) (b l - c) :=
    angle_le_angle_add_angle _ _ _
  have t3 : angle (b j - c) (b l - c) ≤ angle (b i - c) (b j - c) + angle (b i - c) (b l - c) := by
    rw [angle_comm (b i - c) (b j - c)]; exact angle_le_angle_add_angle _ _ _
  have := hB.lo i j hij; have := hB.hi i j hij; have := hB.lo i l hil; have := hB.hi i l hil
  have := hB.lo j l hjl; have := hB.hi j l hjl
  rcases hcase with h1 | h2 | h3 <;> linarith

/-- **`prop:tree` (d), the perimeter bound**: no list in a box whose least angles have
`γ^lo_ij + γ^lo_il + γ^lo_jl > 2π` (the three angles of three points of a sphere sum to at most
`2π`). PROVED: the triangle inequality `angle_le_angle_add_angle` applied to `(y_i, −y_j, y_l)`,
with `∠(x, −y) = π − ∠(x, y)`. -/
theorem tree_empty_tri_sum {d k : ℕ} {c : E d} {L0 : ℝ} {glo ghi : Fin k → Fin k → ℝ}
    (h : ∃ i j l, i < j ∧ j < l ∧ 2 * π < glo i j + glo i l + glo j l) :
    ¬ ∃ b : Fin k → E d, InBox c b L0 glo ghi := by
  rintro ⟨b, hB⟩
  obtain ⟨i, j, l, hij, hjl, hsum⟩ := h
  have hil : i < l := hij.trans hjl
  -- `∠(y_i, y_l) ≤ ∠(y_i, −y_j) + ∠(−y_j, y_l) = 2π − ∠(y_i, y_j) − ∠(y_j, y_l)`
  have t := angle_le_angle_add_angle (b i - c) (-(b j - c)) (b l - c)
  rw [angle_neg_right, angle_neg_left] at t
  have := hB.lo i j hij
  have := hB.lo i l hil
  have := hB.lo j l hjl
  linarith

/-- **`prop:tree` (d), (B-psd)** (`it:B-psd`): "There is a vector `w` with
`max_G wᵀGw < 0` over the matrices `G` with unit diagonal and off-diagonal entries in the box;
then no configuration lies in the box" — a Gram matrix is positive semidefinite. PROVED: the Gram
matrix of the direction code has unit diagonal, is symmetric, its entries `cos γ_ij` lie in
`[cos γ^hi, cos γ^lo]` (the box is in `[0, π]`), and `wᵀGw = ‖Σ w_i η_i‖² ≥ 0`. -/
theorem tree_empty_psd {d k : ℕ} {c : E d} {L0 : ℝ} {glo ghi : Fin k → Fin k → ℝ}
    (h : ∃ w : Fin k → ℝ, ∀ Gm : Matrix (Fin k) (Fin k) ℝ, (∀ i, Gm i i = 1) →
      (∀ i j, Gm i j = Gm j i) →
      (∀ i j, i < j → Real.cos (ghi i j) ≤ Gm i j ∧ Gm i j ≤ Real.cos (glo i j)) →
      ∑ i, ∑ j, w i * Gm i j * w j < 0) :
    ¬ ∃ b : Fin k → E d, InBox c b L0 glo ghi := by
  rintro ⟨b, hB⟩
  obtain ⟨w, hw⟩ := h
  set η : Fin k → E d := fun i => dir c (b i) with hη
  have hunit : ∀ i, ‖η i‖ = 1 := fun i => hB.norm_dir i
  have hcos : ∀ i j, ⟪η i, η j⟫ = Real.cos (angle (b i - c) (b j - c)) := by
    intro i j
    rw [← hB.angle_dir i j, cos_angle, hunit, hunit, one_mul, div_one]
  let Gm : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ⟪η i, η j⟫
  have h1 : ∀ i, Gm i i = 1 := fun i => by
    simp only [Gm, Matrix.of_apply, real_inner_self_eq_norm_sq, hunit, one_pow]
  have h2 : ∀ i j, Gm i j = Gm j i := fun i j => by
    simp only [Gm, Matrix.of_apply, real_inner_comm]
  have h3 : ∀ i j, i < j → Real.cos (ghi i j) ≤ Gm i j ∧ Gm i j ≤ Real.cos (glo i j) := by
    intro i j hij
    simp only [Gm, Matrix.of_apply, hcos]
    obtain ⟨hlo0, hhiπ⟩ := hB.box i j hij
    exact ⟨Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hhiπ (hB.hi i j hij),
      Real.cos_le_cos_of_nonneg_of_le_pi hlo0 (angle_le_pi _ _) (hB.lo i j hij)⟩
  have hneg := hw Gm h1 h2 h3
  have hsq : ∑ i, ∑ j, w i * Gm i j * w j = ‖∑ i, w i • η i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Gm, Matrix.of_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hsq] at hneg
  exact absurd hneg (not_lt.2 (sq_nonneg _))

/-- `g(ρ, ρ′) = arccos((ρ² + ρ′² − 4)/(2ρρ′))` (`lem:app-box-norms` (b)). -/
def gNorm (ρ ρ' : ℝ) : ℝ := Real.arccos ((ρ ^ 2 + ρ' ^ 2 - 4) / (2 * ρ * ρ'))

/-- A convex quadratic on an interval is at most its value at an endpoint:
`(x − m)² ≤ max{(a − m)², (a′ − m)²}` for `a ≤ x ≤ a′`. -/
private lemma aux_sq_le_max_ends {a x a' m : ℝ} (hax : a ≤ x) (hxa : x ≤ a') :
    (x - m) ^ 2 ≤ max ((a - m) ^ 2) ((a' - m) ^ 2) := by
  rcases le_or_gt (x + a - 2 * m) 0 with h | h
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

/-- `ρ² + ρ′² − 2ρρ′C` over a rectangle is at most its largest corner value (convex in each
variable: `lem:coupled`'s proof). -/
private lemma aux_quad_corners {a x a' b y b' C : ℝ} (hax : a ≤ x) (hxa : x ≤ a') (hby : b ≤ y)
    (hyb : y ≤ b') :
    x ^ 2 + y ^ 2 - 2 * x * y * C ≤
      max (max (a ^ 2 + b ^ 2 - 2 * a * b * C) (a ^ 2 + b' ^ 2 - 2 * a * b' * C))
        (max (a' ^ 2 + b ^ 2 - 2 * a' * b * C) (a' ^ 2 + b' ^ 2 - 2 * a' * b' * C)) := by
  -- in `x`: `x² + y² − 2xyC = (x − yC)² + y²(1 − C²)`
  have hx := aux_sq_le_max_ends (m := y * C) hax hxa
  have e1 : x ^ 2 + y ^ 2 - 2 * x * y * C = (x - y * C) ^ 2 + y ^ 2 * (1 - C ^ 2) := by ring
  have e2 : a ^ 2 + y ^ 2 - 2 * a * y * C = (a - y * C) ^ 2 + y ^ 2 * (1 - C ^ 2) := by ring
  have e3 : a' ^ 2 + y ^ 2 - 2 * a' * y * C = (a' - y * C) ^ 2 + y ^ 2 * (1 - C ^ 2) := by ring
  -- in `y`, at `x = a` and `x = a′`
  have hya := aux_sq_le_max_ends (m := a * C) hby hyb
  have hya' := aux_sq_le_max_ends (m := a' * C) hby hyb
  have f1 : a ^ 2 + y ^ 2 - 2 * a * y * C = (y - a * C) ^ 2 + a ^ 2 * (1 - C ^ 2) := by ring
  have f2 : a ^ 2 + b ^ 2 - 2 * a * b * C = (b - a * C) ^ 2 + a ^ 2 * (1 - C ^ 2) := by ring
  have f3 : a ^ 2 + b' ^ 2 - 2 * a * b' * C = (b' - a * C) ^ 2 + a ^ 2 * (1 - C ^ 2) := by ring
  have g1 : a' ^ 2 + y ^ 2 - 2 * a' * y * C = (y - a' * C) ^ 2 + a' ^ 2 * (1 - C ^ 2) := by ring
  have g2 : a' ^ 2 + b ^ 2 - 2 * a' * b * C = (b - a' * C) ^ 2 + a' ^ 2 * (1 - C ^ 2) := by ring
  have g3 : a' ^ 2 + b' ^ 2 - 2 * a' * b' * C = (b' - a' * C) ^ 2 + a' ^ 2 * (1 - C ^ 2) := by
    ring
  have hmax : ∀ p q s : ℝ, max p q + s ≤ max (p + s) (q + s) := by
    intro p q s
    rcases max_choice p q with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : a ^ 2 + y ^ 2 - 2 * a * y * C ≤
      max (a ^ 2 + b ^ 2 - 2 * a * b * C) (a ^ 2 + b' ^ 2 - 2 * a * b' * C) := by
    rw [f1, f2, f3]
    linarith [hmax ((b - a * C) ^ 2) ((b' - a * C) ^ 2) (a ^ 2 * (1 - C ^ 2))]
  have hA' : a' ^ 2 + y ^ 2 - 2 * a' * y * C ≤
      max (a' ^ 2 + b ^ 2 - 2 * a' * b * C) (a' ^ 2 + b' ^ 2 - 2 * a' * b' * C) := by
    rw [g1, g2, g3]
    linarith [hmax ((b - a' * C) ^ 2) ((b' - a' * C) ^ 2) (a' ^ 2 * (1 - C ^ 2))]
  calc x ^ 2 + y ^ 2 - 2 * x * y * C
      ≤ max (a ^ 2 + y ^ 2 - 2 * a * y * C) (a' ^ 2 + y ^ 2 - 2 * a' * y * C) := by
        rw [e1, e2, e3]
        linarith [hmax ((a - y * C) ^ 2) ((a' - y * C) ^ 2) (y ^ 2 * (1 - C ^ 2))]
    _ ≤ _ := max_le_max hA hA'

/-- The quotient `(ρ² + ρ′² − 4)/(2ρρ′)` is non-decreasing in `ρ` on `[2, 2√2]` (for
`ρ′ ∈ [2, 2√2]`): `lem:app-box-norms` (b), "`g` is non-increasing in each argument". -/
private lemma aux_gq_mono {ρ ρ₂ ρ' : ℝ} (h2 : 2 ≤ ρ) (hρ : ρ ≤ ρ₂) (hρ₂ : ρ₂ ≤ 2 * Real.sqrt 2)
    (h2' : 2 ≤ ρ') (hρ' : ρ' ≤ 2 * Real.sqrt 2) :
    (ρ ^ 2 + ρ' ^ 2 - 4) / (2 * ρ * ρ') ≤ (ρ₂ ^ 2 + ρ' ^ 2 - 4) / (2 * ρ₂ * ρ') := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hρ'8 : ρ' ^ 2 ≤ 8 := by nlinarith [Real.sqrt_nonneg 2]
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ') (sub_nonneg.2 hρ))
    (by nlinarith : (0:ℝ) ≤ ρ * ρ₂ - ρ' ^ 2 + 4)]

/-- **`lem:app-box-norms` (b)**: two points of a list with
`‖y_i − y_j‖ ≥ 2` and norms `r_i ≤ ρ`, `r_j ≤ ρ′`, all in `[2, 2√2]`, have
`∠(y_i, y_j) ≥ g(ρ, ρ′)`. -/
theorem angle_ge_gNorm {d : ℕ} {c bi bj : E d} (hi : 2 ≤ dist bi c) (hj : 2 ≤ dist bj c)
    (hsep : 2 ≤ dist bi bj) {ρ ρ' : ℝ} (hiρ : dist bi c ≤ ρ) (hjρ : dist bj c ≤ ρ')
    (hρ : ρ ≤ 2 * Real.sqrt 2) (hρ' : ρ' ≤ 2 * Real.sqrt 2) :
    gNorm ρ ρ' ≤ angle (bi - c) (bj - c) := by
  set ri := dist bi c with hri
  set rj := dist bj c with hrj
  have hni : ‖bi - c‖ = ri := by rw [hri, dist_eq_norm]
  have hnj : ‖bj - c‖ = rj := by rw [hrj, dist_eq_norm]
  have hD : 4 ≤ ‖(bi - c) - (bj - c)‖ ^ 2 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; nlinarith
  have hcos : Real.cos (angle (bi - c) (bj - c)) =
      (ri ^ 2 + rj ^ 2 - ‖(bi - c) - (bj - c)‖ ^ 2) / (2 * ri * rj) := by
    rw [cos_angle, norm_sub_sq_real, hni, hnj]
    field_simp
    ring
  have h1 : Real.cos (angle (bi - c) (bj - c)) ≤ (ri ^ 2 + rj ^ 2 - 4) / (2 * ri * rj) := by
    rw [hcos]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : (ri ^ 2 + rj ^ 2 - 4) / (2 * ri * rj) ≤ (ρ ^ 2 + rj ^ 2 - 4) / (2 * ρ * rj) :=
    aux_gq_mono hi hiρ hρ hj (hjρ.trans hρ')
  have h3 : (ρ ^ 2 + rj ^ 2 - 4) / (2 * ρ * rj) ≤ (ρ ^ 2 + ρ' ^ 2 - 4) / (2 * ρ * ρ') := by
    have := aux_gq_mono hj hjρ hρ' (hi.trans hiρ) hρ
    rw [show 2 * ρ * rj = 2 * rj * ρ by ring, show 2 * ρ * ρ' = 2 * ρ' * ρ by ring,
      add_comm (ρ ^ 2), add_comm (ρ ^ 2)]
    exact this
  unfold gNorm
  rw [← Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]
  exact Real.arccos_le_arccos (h1.trans (h2.trans h3))

/-- **`lem:coupled`**: "Let
`L₀ = e₀ < e₁ < … < e_K = 2√2`.
For `u ∈ {1, …, K}^k` call `u` feasible for `B` if for every pair `(i, j)` the largest value of
`ρ² + ρ′² − 2ρρ′ cos γ^hi_ij` over the four corners of `[e_{u_i−1}, e_{u_i}] × [e_{u_j−1}, e_{u_j}]`
is at least `4`, and put `φ_ij(u) = max{γ^lo_ij, g(e_{u_i}, e_{u_j})}`,
`V(u) = Σ_β F_β(Σ_{i<j} Λ_β(φ_ij(u)), Σ_i σ_β(e_{u_i−1}))`. Then every list `Q` as in `prop:tree`
has `I(Q) ≥ min{V(u) : u feasible}`." Here `u : Fin k → ℕ` with values in `[1, K]`; the minimum is
the `sInf` over the (finite) feasible set. PROVED. -/
theorem coupled {d k K : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (hK : 1 ≤ K) {c : E d} {b : Fin k → E d}
    {L0 : ℝ} (hL0 : 2 ≤ L0) (hL0' : L0 < 2 * Real.sqrt 2) {glo ghi : Fin k → Fin k → ℝ}
    (hB : InBox c b L0 glo ghi) {v : ℕ → ℝ} {N : ℕ} (hv : Bands v N) (e : ℕ → ℝ) (he0 : e 0 = L0)
    (heK : e K = 2 * Real.sqrt 2) (hemono : ∀ m < K, e m < e (m + 1)) :
    let feasible : (Fin k → ℕ) → Prop := fun u => (∀ i, 1 ≤ u i ∧ u i ≤ K) ∧
      ∀ i j, i < j → 4 ≤ max (max (e (u i - 1) ^ 2 + e (u j - 1) ^ 2 -
          2 * e (u i - 1) * e (u j - 1) * Real.cos (ghi i j))
        (e (u i - 1) ^ 2 + e (u j) ^ 2 - 2 * e (u i - 1) * e (u j) * Real.cos (ghi i j)))
        (max (e (u i) ^ 2 + e (u j - 1) ^ 2 - 2 * e (u i) * e (u j - 1) * Real.cos (ghi i j))
          (e (u i) ^ 2 + e (u j) ^ 2 - 2 * e (u i) * e (u j) * Real.cos (ghi i j)))
    let V : (Fin k → ℕ) → ℝ := fun u => ∑ β ∈ Finset.Icc 1 N,
      Fband k (Cb d v β)
        (∑ p ∈ pairs k, Lam d v β (max (glo p.1 p.2) (gNorm (e (u p.1)) (e (u p.2)))))
        (∑ i, sig d v β (e (u i - 1)))
    sInf (V '' {u | feasible u}) ≤ Ilist d c (Finset.univ.image b) := by
  classical
  intro feasible V
  have hmem : ∀ i, b i ∈ Finset.univ.image b := fun i =>
    Finset.mem_image_of_mem b (Finset.mem_univ i)
  have hr2 : ∀ i, 2 ≤ dist (b i) c := fun i => hB.adm.norm_ge _ (hmem i)
  have hrlt : ∀ i, dist (b i) c < 2 * Real.sqrt 2 := fun i => hB.adm.norm_lt _ (hmem i)
  have hemono : ∀ m m', m ≤ m' → m' ≤ K → e m ≤ e m' := by
    intro m m' hmm' hm'K
    revert hm'K
    induction m', hmm' using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n hmn ih => exact fun h => (ih (by omega)).trans (hemono n (by omega)).le
  have he2 : ∀ m ≤ K, 2 ≤ e m := fun m hm =>
    hL0.trans (he0 ▸ hemono 0 m (Nat.zero_le _) hm)
  have heK' : ∀ m ≤ K, e m ≤ 2 * Real.sqrt 2 := fun m hm => heK ▸ hemono m K hm le_rfl
  -- the norm band of each point
  have hex : ∀ i, ∃ m, 1 ≤ m ∧ m ≤ K ∧ e (m - 1) ≤ dist (b i) c ∧ dist (b i) c ≤ e m := by
    intro i
    have hexists : ∃ j, 1 ≤ j ∧ dist (b i) c ≤ e j := ⟨K, hK, heK ▸ (hrlt i).le⟩
    have hm := Nat.find_spec hexists
    refine ⟨Nat.find hexists, hm.1, Nat.find_min' hexists ⟨hK, heK ▸ (hrlt i).le⟩, ?_, hm.2⟩
    rcases Nat.lt_or_ge 1 (Nat.find hexists) with h1 | h1
    · have := Nat.find_min hexists (show Nat.find hexists - 1 < Nat.find hexists by omega)
      push Not at this
      exact (this (by omega)).le
    · have : Nat.find hexists = 1 := by omega
      rw [this, Nat.sub_self, he0]
      exact hB.L0_le i
  choose u hu using hex
  -- `u` is feasible
  have hfeas : feasible u := by
    refine ⟨fun i => ⟨(hu i).1, (hu i).2.1⟩, fun i j hij => ?_⟩
    have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hB.inj h)
    have hsep := hB.adm.sep _ (hmem i) _ (hmem j) hne
    obtain ⟨hlo0, hhiπ⟩ := hB.box i j hij
    -- `lem:app-box-norms` (a): the value at `(r_i, r_j)` is at least `4`
    have hq : 4 ≤ dist (b i) c ^ 2 + dist (b j) c ^ 2 -
        2 * dist (b i) c * dist (b j) c * Real.cos (ghi i j) := by
      have hD : 4 ≤ ‖(b i - c) - (b j - c)‖ ^ 2 := by
        rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; nlinarith
      rw [norm_sub_sq_real, ← cos_angle_mul_norm_mul_norm, ← dist_eq_norm, ← dist_eq_norm] at hD
      have hcc : Real.cos (ghi i j) ≤ Real.cos (angle (b i - c) (b j - c)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hhiπ (hB.hi i j hij)
      have hrr : 0 ≤ dist (b i) c * dist (b j) c := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hcc hrr]
    exact hq.trans (aux_quad_corners (hu i).2.2.1 (hu i).2.2.2 (hu j).2.2.1 (hu j).2.2.2)
  -- `φ_ij(u) ≤ γ_ij`
  have hφ : ∀ i j, i < j →
      max (glo i j) (gNorm (e (u i)) (e (u j))) ≤ angle (b i - c) (b j - c) := by
    intro i j hij
    have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hB.inj h)
    refine max_le (hB.lo i j hij) ?_
    exact angle_ge_gNorm (hr2 i) (hr2 j) (hB.adm.sep _ (hmem i) _ (hmem j) hne) (hu i).2.2.2
      (hu j).2.2.2 (heK' _ (hu i).2.1) (heK' _ (hu j).2.1)
  -- `V(u) ≤ I(Q)` by `prop:tree` (a), (b)
  have hV : V u ≤ Ilist d c (Finset.univ.image b) := by
    refine le_trans ?_ (tree_pt hd hk hL0 hL0' hB hv)
    refine Finset.sum_le_sum fun β hβ => ?_
    obtain ⟨hβ1, hβN⟩ := Finset.mem_Icc.1 hβ
    obtain ⟨hLam, hsig, hFξ, hFυ⟩ := tree_box_mono hd hv hβ1 hβN k
    refine le_trans (hFυ _ _ _ _ ?_) (hFξ _ _ _ _ ?_)
    · exact Finset.sum_le_sum fun i _ => hsig (hu i).2.2.1
    · refine Finset.sum_le_sum fun p hp => ?_
      have hp' : p.1 < p.2 := by unfold pairs at hp; exact (Finset.mem_filter.1 hp).2
      obtain ⟨hlo0, -⟩ := hB.box p.1 p.2 hp'
      exact hLam ⟨le_max_of_le_left hlo0, (hφ _ _ hp').trans (angle_le_pi _ _)⟩
        ⟨angle_nonneg _ _, angle_le_pi _ _⟩ (hφ _ _ hp')
  -- the feasible set is finite, so the infimum is attained below `V(u)`
  have hfin : (V '' {u | feasible u}).Finite := by
    refine Set.Finite.image V (Set.Finite.subset
      (Finset.finite_toSet (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 K)) ?_)
    intro w hw
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun i => Finset.mem_Icc.2 (hw.1 i)
  exact (csInf_le hfin.bddBelow ⟨u, hfeas, rfl⟩).trans hV

/-! ### `lem:angle-reduction` (SPLIT) -/

/-- **`lem:angle-reduction` (a)** (the draft's
`lem:split`, the brief's SPLIT, PROVISIONAL): "Let `k ≥ 2` and `γ₁ ∈ (γ₀, π)`. Every admissible
list `Q` with `|Q| = k` satisfies one of the following. (i) All angles between points of `E_Q`
are at least `γ₁`. Then `E_Q` is a `k`-code at separation `γ₁`, and for `L₀ ≤ L_Q` any lower bound
for `∫ w_{L₀}(α_E) dω` valid for all such codes `E` is a lower bound for `∫ w_Q dω`, whether or
not `Q` is pointed." PROVED: the code facts from `Small/List.lean`, the integral comparison
from `Mnear_le_Mcap_of_le` and `Mcap_eq_integral_wList`. -/
theorem angle_reduction_wide {d k : ℕ} (hd : 1 ≤ d) {c : E d} {Q : Finset (E d)}
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = k) {γ1 : ℝ}
    (hwide : Separated (dirs c Q) γ1) {L0 : ℝ} (hL0 : 0 ≤ L0) (hL0Q : L0 ≤ listL c Q) :
    (dirs c Q).card = k ∧ (∀ η ∈ dirs c Q, ‖η‖ = 1) ∧ Separated (dirs c Q) γ1 ∧
      ∫ u, wKernel d L0 (alphaE (dirs c Q) (u : E d)) ∂(omega d) ≤
        ∫ u, wList c Q (u : E d) ∂(omega d) := by
  refine ⟨(card_dirs_of_admissible hQ).trans hcard, norm_dir_of_admissible hQ, hwide, ?_⟩
  have h1 := Mnear_le_Mcap_of_le hd c Q (fun b hb => hQ.ne_center hb) hL0
    (fun b hb => hL0Q.trans (listL_le hb))
  rw [Mcap_eq_integral_wList hd c Q] at h1
  unfold Mnear at h1
  have hK := K_pos d
  nlinarith

/-- **`lem:angle-reduction` (b)**: "(ii) Some angle lies in
`(γ₀, γ₁)`. After a relabelling, the angles of `E_Q` then lie in the box with
`γ_12 ∈ [γ₀, γ₁]` and all other angles in `[γ₀, π]`." Stated on an indexed list: if the dichotomy
(i) fails, some pair has its angle in `[γ₀, γ₁)` and every pair's angle is in `[γ₀, π]` (the
relabelling is the choice of that pair). PROVED. -/
theorem angle_reduction_narrow {d k : ℕ} {c : E d} {b : Fin k → E d} (hinj : Function.Injective b)
    (hQ : IsAdmissibleList c (Finset.univ.image b)) {γ1 : ℝ}
    (hnarrow : ¬ ∀ i j, i < j → γ1 ≤ angle (b i - c) (b j - c)) :
    (∃ i j, i < j ∧ gamma0 ≤ angle (b i - c) (b j - c) ∧ angle (b i - c) (b j - c) < γ1) ∧
      ∀ i j, i < j → gamma0 ≤ angle (b i - c) (b j - c) ∧ angle (b i - c) (b j - c) ≤ π := by
  have hall : ∀ i j, i < j → gamma0 ≤ angle (b i - c) (b j - c) := by
    intro i j hij
    have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hinj h)
    have hbi : b i ∈ Finset.univ.image b := Finset.mem_image_of_mem b (Finset.mem_univ i)
    have hbj : b j ∈ Finset.univ.image b := Finset.mem_image_of_mem b (Finset.mem_univ j)
    exact angle_ge_gamma0_of_dists (hQ.norm_ge _ hbi) (hQ.norm_ge _ hbj) (hQ.norm_lt _ hbi).le
      (hQ.norm_lt _ hbj).le (hQ.sep _ hbi _ hbj hne)
  push Not at hnarrow
  obtain ⟨i, j, hij, hlt⟩ := hnarrow
  exact ⟨⟨i, j, hij, hall i j hij, hlt⟩, fun i j hij => ⟨hall i j hij, angle_le_pi _ _⟩⟩

end Sausage