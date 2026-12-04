import SausageLean.Simplex.Floor
import SausageLean.Census.ClassDefs

/-!
# The regular-simplex floor of a census row at the class cosine

`lem:contraction-bound` with a target `A` of five points whose types are given, and `B = ∅`: for a
code `E` of the census class `censusClass B cnt` and a multiset of five types `A ≤ cnt` (as a count
function), choose a 5-subset `S ⊆ E` with those types. Every pair of `S` has cosine at most
`sepCos` of its two class radii (`lem:ds` (c), built into `censusClass`), hence at most any `ρ̄`
above those values. Then
`G_E(x) ≥ G_S(x) ≥ G_{𝒮_5(arccos ρ̄)}(x) ≥ 1 − F_5^5(ρ̄, cos x)`:
the first step because `α_E ≤ α_S`, the second is `lem:sub` (`Csikos.sub_code_gram`, resting on
`lem:Cprime`), the third is `lem:simplex-rec` `it:sr-G` (`simplexF_compl_le_G`). An upper table
for `F_5^5(ρ̄, ·)` on the grid `x_m = mπ/M` (`UpperTab`, proved level by level from the certified
tables of `lem:simplex-rec` by `level_upper_sound` / `level_lower_sound`) then bounds the floor at
every `x ≥ x_Q`, since `F` is monotone in `t = cos x` (`census_regular_floor`).

`census_regular_floors` reads that floor at the nodes `x_i = m_i π / J` of a DP row through the
checker `floorWalk` (`Simplex/Core.lean`), exactly as `floors_sub` does at `cos γ₀ = 3/4`.

The tables of `lem:simplex-rec` at a rational `ρ̄ = a/b` run along `ρ_j = ρ̄/(1 + jρ̄) = a/(b + ja)`,
with `c_j² = (1 − ρ_j)/(1 + ρ_j) = (b + (j − 1)a)/(b + (j + 1)a)`; `rhoQ`, `rhoQ_succ` and `mem_cjQ`
are the facts a generated assembly needs at each level, in place of the `ρ̄ = 3/4` chain of
`Simplex/Sound.lean`.
-/

namespace Sausage.Census

open MeasureTheory Set Real InnerProductGeometry Sausage.Simplex Sausage.Simplex.Core
open scoped RealInnerProductSpace Real

/-! ### The chain `ρ_j = a/(b + ja)` -/

/-- `ρ_j = ρ̄/(1 + jρ̄)` for `ρ̄ = a/b`, i.e. `a/(b + ja)`. -/
noncomputable def rhoQ (a b j : ℕ) : ℝ := a / (b + j * a)

theorem rhoQ_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) : 0 < rhoQ a b j := by
  unfold rhoQ
  have : (0 : ℝ) < a := by exact_mod_cast ha
  have : (0 : ℝ) < b := by exact_mod_cast hb
  positivity

theorem rhoQ_lt_one {a b : ℕ} (hab : a < b) (j : ℕ) : rhoQ a b j < 1 := by
  unfold rhoQ
  have hb : (a : ℝ) < b := by exact_mod_cast hab
  have hj : (0 : ℝ) ≤ j * a := by positivity
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [div_lt_one (by linarith)]
  linarith

theorem rhoQ_succ {a b : ℕ} (hb : 0 < b) (j : ℕ) :
    rhoQ a b j / (1 + rhoQ a b j) = rhoQ a b (j + 1) := by
  unfold rhoQ
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (b : ℝ) + j * a ≠ 0 := by positivity
  have h2 : (b : ℝ) + j * a + a ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem rhoQ_zero (a b : ℕ) : rhoQ a b 0 = a / b := by
  unfold rhoQ
  simp

/-- `c_j = √((1 − ρ_j)/(1 + ρ_j)) = √((b + ja − a)/(b + (j + 1)a))`, from `sqrtNN` of the rational. -/
theorem mem_cjQ {P : ℕ} {a b : ℕ} (hab : a < b) (j : ℕ) {cj : IV}
    (h : (ile cj.1 (Sausage.Cert.DI.sqrtNN P (Sausage.Cert.DI.ofRat P (((b + j * a : ℕ) : Int) - a)
        (b + (j + 1) * a))).lo &&
      ile (Sausage.Cert.DI.sqrtNN P (Sausage.Cert.DI.ofRat P (((b + j * a : ℕ) : Int) - a)
        (b + (j + 1) * a))).hi cj.2) = true) :
    Mem P cj (Real.sqrt ((1 - rhoQ a b j) / (1 + rhoQ a b j))) := by
  have hden : 0 < b + (j + 1) * a := by omega
  have hm := Sausage.Cert.DI.mem_sqrtNN (Sausage.Cert.DI.mem_ofRat P (((b + j * a : ℕ) : Int) - a) hden)
  have heq : (1 - rhoQ a b j) / (1 + rhoQ a b j) =
      ((((b + j * a : ℕ) : Int) - a : Int) : ℝ) / ((b + (j + 1) * a : ℕ) : ℝ) := by
    unfold rhoQ
    have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have h1 : (b : ℝ) + j * a ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [heq]
  exact mem_of_DI_sub hm h

/-! ### Block `W`: the pair cosines of the two rational classes -/

theorem sepCos_W00 : sepCos (blockW.rho 0) (blockW.rho 0) = 1351 / 2601 := by
  simp only [sepCos, Block.rho, blockW]; norm_num

theorem sepCos_W01 : sepCos (blockW.rho 0) (blockW.rho 1) = 521 / 935 := by
  simp only [sepCos, Block.rho, blockW]; norm_num

theorem sepCos_W10 : sepCos (blockW.rho 1) (blockW.rho 0) = 521 / 935 := by
  simp only [sepCos, Block.rho, blockW]; norm_num

theorem sepCos_W11 : sepCos (blockW.rho 1) (blockW.rho 1) = 71 / 121 := by
  simp only [sepCos, Block.rho, blockW]; norm_num

/-- The pair condition of `census_regular_floor` for block `W` and a type count `A` with no point
of class `2`, from three comparisons of rationals. -/
theorem sepW_of {A : Fin 3 → ℕ} {ρ : ℝ} (h2 : A 2 = 0) (h00 : 2 ≤ A 0 → 1351 / 2601 ≤ ρ)
    (h01 : 1 ≤ A 0 → 1 ≤ A 1 → 521 / 935 ≤ ρ) (h11 : 2 ≤ A 1 → 71 / 121 ≤ ρ) :
    ∀ a b : Fin 3, 1 ≤ A a → 1 ≤ A b → (a = b → 2 ≤ A a) →
      sepCos (blockW.rho a) (blockW.rho b) ≤ ρ := by
  intro a b ha hb hab
  fin_cases a <;> fin_cases b <;> simp_all [sepCos_W00, sepCos_W01, sepCos_W10, sepCos_W11]

/-! ### A typed 5-subset of a census code -/

/-- A code with a type labelling of counts `cnt` has a subset of type counts `A` for any `A ≤ cnt`;
its pairs obey the pair bounds of the census class. -/
theorem exists_typed_subset {B : Block} {cnt A : Fin 3 → ℕ} (hAc : ∀ a, A a ≤ cnt a) {ρ : ℝ}
    (hsep : ∀ a b : Fin 3, 1 ≤ A a → 1 ≤ A b → (a = b → 2 ≤ A a) → sepCos (B.rho a) (B.rho b) ≤ ρ)
    {Ecode : Finset (E 5)} (hE : Ecode ∈ censusClass B cnt) :
    ∃ S ⊆ Ecode, S.card = A 0 + A 1 + A 2 ∧
      ∀ η ∈ S, ∀ η' ∈ S, η ≠ η' → ⟪η, η'⟫ ≤ ρ := by
  classical
  obtain ⟨-, τ, hcnt, hpair, -⟩ := hE
  choose Sf hSf hSfc using fun a => Finset.le_card_iff_exists_subset_card.1
    ((hAc a).trans (hcnt a).ge)
  set S := Finset.univ.biUnion Sf with hS
  have hτ : ∀ a, ∀ η ∈ Sf a, τ η = a := fun a η hη => (Finset.mem_filter.1 (hSf a hη)).2
  have hfilt : ∀ a, (S.filter fun η => τ η = a) = Sf a := by
    intro a
    ext η
    simp only [hS, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨b, hb⟩, rfl⟩
      rwa [hτ b η hb]
    · intro h
      exact ⟨⟨a, h⟩, hτ a η h⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro η hη
    simp only [hS, Finset.mem_biUnion, Finset.mem_univ, true_and] at hη
    obtain ⟨a, ha⟩ := hη
    exact (Finset.mem_filter.1 (hSf a ha)).1
  · rw [hS, Finset.card_biUnion]
    · rw [Fin.sum_univ_three, hSfc 0, hSfc 1, hSfc 2]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro η ha hb
      exact hab ((hτ a η ha).symm.trans (hτ b η hb))
  · intro η hη η' hη' hne
    have hmemE : ∀ ζ ∈ S, ζ ∈ Ecode := fun ζ hζ => by
      simp only [hS, Finset.mem_biUnion, Finset.mem_univ, true_and] at hζ
      obtain ⟨a, ha⟩ := hζ
      exact (Finset.mem_filter.1 (hSf a ha)).1
    refine (hpair η (hmemE η hη) η' (hmemE η' hη') hne).trans (hsep _ _ ?_ ?_ ?_)
    · rw [← hSfc, ← hfilt]
      exact Finset.card_pos.2 ⟨η, Finset.mem_filter.2 ⟨hη, rfl⟩⟩
    · rw [← hSfc, ← hfilt]
      exact Finset.card_pos.2 ⟨η', Finset.mem_filter.2 ⟨hη', rfl⟩⟩
    · intro hab
      rw [← hSfc, ← hfilt]
      have h2 : ({η, η'} : Finset (E 5)) ⊆ S.filter fun ζ => τ ζ = τ η := by
        intro ζ hζ
        rcases Finset.mem_insert.1 hζ with rfl | hζ
        · exact Finset.mem_filter.2 ⟨hη, rfl⟩
        · rw [Finset.mem_singleton.1 hζ]
          exact Finset.mem_filter.2 ⟨hη', hab.symm⟩
      calc 2 = ({η, η'} : Finset (E 5)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card h2

/-! ### The floor -/

/-- **The census regular floor.** For a code `E` of the census class, a type count `A ≤ cnt` of
five points, a cosine `ρ̄ ∈ (0, 1)` above `sepCos` of every pair of types `A` contains (two points
of one type counting as a pair of that type), and an upper table for `F_5^5(ρ̄, ·)` on the grid
`x_m = mπ/M`: `1 − T₀[Q]/2^P ≤ G_E(x)` for every `x ∈ [Qπ/M, π]`. -/
theorem census_regular_floor {B : Block} {cnt A : Fin 3 → ℕ} (hA : A 0 + A 1 + A 2 = 5)
    (hAc : ∀ a, A a ≤ cnt a) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsep : ∀ a b : Fin 3, 1 ≤ A a → 1 ≤ A b → (a = b → 2 ≤ A a) → sepCos (B.rho a) (B.rho b) ≤ ρ)
    {P M : ℕ} {T0 : List Int} (hT : UpperTab P M 5 5 ρ T0) {Q : ℕ} (hQ : Q ≤ M)
    {x : ℝ} (hxQ : Q * π / M ≤ x) (hxπ : x ≤ π) {Ecode : Finset (E 5)}
    (hE : Ecode ∈ censusClass B cnt) :
    1 - (T0.getD Q 0 : ℝ) / 2 ^ P ≤ G Ecode x := by
  classical
  have hunit : ∀ η ∈ Ecode, ‖η‖ = 1 := hE.1
  obtain ⟨S, hSE, hScard, hSpair⟩ := exists_typed_subset hAc hsep hE
  rw [hA] at hScard
  have hx0 : 0 ≤ x := (node_nonneg M Q).trans hxQ
  -- `G_S ≤ G_E`
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hEne : Ecode.Nonempty := hSne.mono hSE
  have hGSE : G S x ≤ G Ecode x := by
    unfold G
    refine measureReal_mono (fun u hu => ?_) (measure_ne_top _ _)
    simp only [mem_ofPred_eq] at hu ⊢
    refine le_trans ?_ hu
    simp only [alphaE, hSne, hEne, dite_true]
    rw [Finset.le_inf'_iff]
    intro η hη
    exact Finset.inf'_le _ (hSE hη)
  -- the regular code at `γ = arccos ρ̄`
  set γ := Real.arccos ρ with hγ
  have hcosγ : Real.cos γ = ρ := Real.cos_arccos (by linarith) hρ1.le
  have hγ0 : 0 < γ := Real.arccos_pos.2 hρ1
  have hγπ : γ ≤ π := Real.arccos_le_pi ρ
  obtain ⟨F, hF⟩ := exists_isRegularCode (d := 5) (p := 5) le_rfl (by norm_num) hγ0 hγπ
    (by rw [hcosγ]; norm_num; linarith)
  -- `G_F ≤ G_S` (`lem:sub`)
  have hSsep : Separated S γ := by
    intro η hη η' hη' hne
    have hu1 := hunit η (hSE hη)
    have hu2 := hunit η' (hSE hη')
    rw [angle, hu1, hu2, mul_one, div_one, hγ]
    exact Real.arccos_le_arccos (hSpair η hη η' hη' hne)
  have hF' : IsRegularCode F (min 5 5) γ := by simpa using hF
  have hFS := Csikos.sub_code_gram (d := 5) (m := 5) (by norm_num) (by norm_num) S hScard
    (fun η hη => hunit η (hSE hη)) hγ0.le hSsep
    (fun _ => by rw [hcosγ]; norm_num; linarith) F hF' hx0 hxπ
  -- `1 − T₀[Q]/2^P ≤ G_F` (`it:sr-G` and the table)
  have hcos : Real.cos x ≤ Real.cos (Q * π / M) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (node_nonneg M Q) hxπ hxQ
  have hreg : IsRegularFam (enumCode F hF.1) ρ := by
    rw [← hcosγ]; exact isRegularFam_enumCode hF
  have hFt := hT _ hreg Q hQ
  have hmono := simplexF_mono (enumCode F hF.1) hcos
  have hG := simplexF_compl_le_G (by norm_num) F hF.1 hF.2.1 hx0 hxπ
  linarith

/-- **The census regular floors of a DP row**: with an upper table for `F_5^5(ρ̄, ·)` and
`floorWalk` passing on the row's nodes `m_i ≤ J`, every `f_i/2^PP` is below `G_E(m_i π / J)` for
every code of the census class. -/
theorem census_regular_floors {B : Block} {cnt A : Fin 3 → ℕ} (hA : A 0 + A 1 + A 2 = 5)
    (hAc : ∀ a, A a ≤ cnt a) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsep : ∀ a b : Fin 3, 1 ≤ A a → 1 ≤ A b → (a = b → 2 ≤ A a) → sepCos (B.rho a) (B.rho b) ≤ ρ)
    {P PP M J W : ℕ} (hM : 0 < M) (hJ : 0 < J) (hPP : PP ≤ P) (hW : 0 < W) {T0 : List (List Int)}
    (hT0 : ChunkShape W T0) (hT : UpperTab P M 5 5 ρ T0.flatten) {ms : List ℕ} {fs : List Int}
    (hms : ms.all (fun m => decide (m ≤ J)) = true) (hwalk : floorWalk P PP M J W T0 ms fs = true) :
    ∀ i < ms.length, ∀ Ecode ∈ censusClass B cnt,
      (fs.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (ms.getD i 0 * π / J) := by
  obtain ⟨-, hcells⟩ := floorWalk_spec P PP M J W T0 ms fs hwalk
  intro i hi Ecode hE
  obtain ⟨tq, htq, hf⟩ := hcells i hi
  have htq' := getD_of_head_dropChunked hW hT0 htq
  set mi := ms.getD i 0 with hmi
  have hmiJ : mi ≤ J := by
    have hmem : mi ∈ ms := by
      rw [hmi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    have := List.all_eq_true.1 hms mi hmem
    simpa using this
  set Q := mi * M / J with hQ
  have hQM : Q ≤ M := by
    rw [hQ]
    exact Nat.div_le_of_le_mul (by nlinarith)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hxQ : (Q : ℝ) * π / M ≤ mi * π / J := by
    have h1 : Q * J ≤ mi * M := by rw [hQ]; exact Nat.div_mul_le_self _ _
    have h1' : (Q : ℝ) * J ≤ mi * M := by exact_mod_cast h1
    rw [div_le_div_iff₀ hMr hJr]
    nlinarith [Real.pi_pos]
  have hxiπ : (mi : ℝ) * π / J ≤ π := by
    rw [div_le_iff₀ hJr]
    have : (mi : ℝ) ≤ J := by exact_mod_cast hmiJ
    nlinarith [Real.pi_pos]
  have hfl := census_regular_floor hA hAc hρ0 hρ1 hsep hT hQM hxQ hxiπ hE
  rw [htq'] at hfl
  -- the literal: `f · 2^{P−PP} ≤ 2^P − tq`
  have h2pp := twoP_pos' PP
  rw [ile_iff, isub_eq] at hf
  have hf' : (fs.getD i 0 : ℝ) * 2 ^ (P - PP) ≤ 2 ^ P - tq := by
    have h' : ((fs.getD i 0 * twoPow (P - PP) : Int) : ℝ) ≤ ((twoPow P - tq : Int) : ℝ) := by
      exact_mod_cast hf
    push_cast at h'
    rw [twoPow_cast, twoPow_cast] at h'
    exact h'
  have hsplit : (2 : ℝ) ^ P = 2 ^ PP * 2 ^ (P - PP) := by
    rw [← pow_add, Nat.add_sub_cancel' hPP]
  have hfloor : (fs.getD i 0 : ℝ) / 2 ^ PP ≤ 1 - (tq : ℝ) / 2 ^ P := by
    have h2a : (0 : ℝ) < 2 ^ (P - PP) := by positivity
    have key : (fs.getD i 0 : ℝ) ≤ (2 ^ P - tq) / 2 ^ (P - PP) := by
      rw [le_div_iff₀ h2a]; exact hf'
    rw [div_le_iff₀ h2pp]
    refine key.trans (le_of_eq ?_)
    rw [hsplit]
    field_simp
  exact hfloor.trans hfl

end Sausage.Census
