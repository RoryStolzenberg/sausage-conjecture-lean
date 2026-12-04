import SausageLean.Peel
import SausageLean.HighArity
import SausageLean.Capsule
import SausageLean.Small.ListKey
import SausageLean.AllD.Dispatch

/-!
# Assembly: Theorem I(a) and the equality clause (Paper I §9–§10; Corollary I.2)

* `mu_nonneg_of_not_collinear`: `μ_i ≥ 0` at every cell of a NON-collinear packing, `d ∈ 𝒟`, by
  the dichotomy DEEP-HULL (`h_i ≥ τ_d`, Theorem 5.6) / `h_i < τ_d` with the near arity `k` on its
  rung (Prop. 3.6): `k ≤ 1` has a far claimant (else Lemma 2.3 makes `C` collinear) and goes
  through Prop. 6.3 and the `k ≤ 1` identities; `k ∈ {2, 3}` through Prop. 6.3 (`mu_ge_Mnear`,
  eq:M-compare at `L_min`) and the `k ≤ 3` rungs of the Key Proposition
  (`key_proposition_le_three`); `4 ≤ k ≤ m*_d − 1` through `cor:far` (a) (`lem:route` with `thm:far`)
  (`mu_ge_Mcap_near`: `μ_i ≥ M_cap(𝒴_i) ≥ M_cap(𝒴_i^<)`), `lem:admissible`
  (`isAdmissibleList_nearClaimants`: `h_i < τ_d` makes `𝒴_i^<` an admissible list) and the Key
  Proposition in the paper's LIST form on that rung (`ladder_rung_list`; the `d ≤ 7` lemmas
  (`lem:small`, `lem:five-norms`) are proved only in list form); `k ≥ m*_d` through Theorem 8.6.
  Collinear packings are settled outright by Lemma 10.2 (`sausage_of_collinear`, every
  `d ≥ 1`), which is why the
  `k ≤ 1`-without-far-claimants rung (the END cell) and Lemma 7.1's identity are not needed.
  Prop. 3.6's BURIED case is not used (OUTLINE N1 / Remark 4.6: redundant, §4 is off the
  critical path); the Lean split is `h_i ≥ τ_d ∨ h_i < τ_d`.
* **Cor. 10.1** [E1] is `equality_iff_mu_eq_zero` (`Cells.lean`).
* **Prop. 10.3 (rigid vertex)** `vertex_rigid` [E2]: a vertex cell (`θ_i > 0`) with `m_i ≥ 2` has
  `μ_i > 0` — eqproof §2.5 Lemma V-RIG, instrument by instrument: a vertex cell is never
  deep-hull (`θ_i > 0 ⟹ ζ_i ≤ 0`); `k = 0` and `k = 1` by Cor. 6.4 (F-STRICT); `k ∈ {2, 3}` by
  Prop. 6.3 and the Key Proposition's pointed strict clause (`key_proposition_pos_le_three`);
  `4 ≤ k ≤ m*_d − 1` by the list-form rung, which is strict outright (`ladder_rung_list`);
  `k ≥ m*_d` by Theorem 8.6.
* **Theorem I(b)** (eqproof §2.3, five lines): equality ⟹ every `μ_i = 0`; a non-collinear `C`
  has a vertex cell (`Σθ_i = 1`), which by Prop. 10.3 has `m_i ≤ 1`, so `C` is collinear
  (Lemma 2.3) — contradiction; collinear ⟹ Lemma 10.2.
* **Every `d ≥ 5`** (`sec:proof`: "Let `d ≥ 5` and fix `i`"; `ssec:deduction` proves `thm:main`
  for every `d ≥ 5`): there is no upper bound on `d` and no appeal to another paper. The rungs
  are the dispatch theorems of namespace `Sausage.AllD` (`SausageLean/AllD/Dispatch.lean`), with
  the threshold `mstar` of `tab:mstar` (`m* = d + 1` for `d ≥ 23`).
* **The near part at `d = 5`** (Lemma 5.5) is the hypothesis `h5 : NearPartFive` of every theorem
  here that reaches Theorem 5.6 or Theorem 8.6; Theorem I and `thm:local` (`LocalInequality`)
  supply it.

Milestone M2 (lane `leanm2`, 2026-10-06).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### Bookkeeping -/

/-- A packing with `m_i ≤ 1` at some cell is collinear (Lemma 2.3 (a), (b)). -/
theorem collinear_of_numClaimants_le_one {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) (hm : numClaimants C c ≤ 1) : Collinear ℝ (C : Set (E d)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h0 | h1
  · have h := (numClaimants_eq_zero_iff hd C hc).1 h0
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha, Finset.coe_singleton]
    exact collinear_singleton ℝ a
  · obtain ⟨η, -, hη⟩ := collinear_ray_of_numClaimants_eq_one C hc h1
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c, η, fun b hb => ?_⟩
    obtain ⟨t, -, rfl⟩ := hη b (Finset.mem_coe.1 hb)
    exact ⟨t, by rw [vadd_eq_add, add_comm]⟩

/-- `k ≤ 1` with no far claimant makes the packing collinear (the corrected `{0, 1}` rung,
`card_eq_one_or_ray_of_nearArity_le_one`). -/
theorem collinear_of_nearArity_le_one {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) (hfar : farClaimants C c = ∅) (hk : nearArity C c ≤ 1) :
    Collinear ℝ (C : Set (E d)) := by
  rcases card_eq_one_or_ray_of_nearArity_le_one hd C hc hfar hk with h | ⟨η, -, hη⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha, Finset.coe_singleton]
    exact collinear_singleton ℝ a
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c, η, fun b hb => ?_⟩
    obtain ⟨t, -, rfl⟩ := hη b (Finset.mem_coe.1 hb)
    exact ⟨t, by rw [vadd_eq_add, add_comm]⟩

/-- A vertex cell is never deep-hull: `θ_i > 0` gives a direction in `N_i`, so `ζ_i ≤ 0` and
`h_i ≤ 1 < τ_d` (eqproof §2.5 "a vertex cell is never deep-hull"; D §1.8 Prop 10.3).
Paper: `prop:cases`. -/
theorem hDepth_lt_of_theta_pos {d : ℕ} (hd : 2 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (hθ : 0 < theta C c) : hDepth C c < tau d := by
  classical
  have hne : {u : sphere (0 : E d) 1 | (u : E d) ∈ normalCone C c}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    unfold theta at hθ
    rw [h] at hθ
    simp at hθ
  obtain ⟨u, hu⟩ := hne
  have hu1 : ‖(u : E d)‖ = 1 := norm_eq_of_mem_sphere u
  rw [normalCone_eq_claimants C hc] at hu
  have hζ : zetaCell C c ≤ 0 := by
    unfold zetaCell
    rw [zeta_le_iff (by omega) _ (by norm_num)]
    refine ⟨u, hu1, fun η hη => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
    have hbc : b ≠ c := (Finset.mem_filter.1 hb).2.2.1
    have := hu b hb
    rw [dir, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  have hL : 0 ≤ Lmin C c := Lmin_nonneg C c
  have hτ := one_lt_tau hd
  unfold hDepth
  nlinarith [mul_nonneg hL (neg_nonneg.2 hζ)]

/-- `m_i = k + |𝒴_i^≥|` (the near/far partition). -/
theorem numClaimants_eq_nearArity_add {d : ℕ} (C : Finset (E d)) (c : E d) :
    numClaimants C c = nearArity C c + (farClaimants C c).card := by
  classical
  unfold numClaimants nearArity
  rw [← (nearClaimants_disjUnion_farClaimants C c).1,
    Finset.card_union_of_disjoint (nearClaimants_disjUnion_farClaimants C c).2]

/-- A nonempty packing has a vertex cell (`Σθ_i = 1`). -/
theorem exists_theta_pos {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) (hn : C.Nonempty) :
    ∃ c ∈ C, 0 < theta C c := by
  by_contra h
  push Not at h
  have h1 := sum_theta hd C hn
  have h2 : ∑ c ∈ C, theta C c ≤ 0 := Finset.sum_nonpos h
  linarith

/-! ### Theorem I(a): the dispatch -/

/-- **`μ_i ≥ 0` at every cell of a non-collinear packing**, every `d ≥ 5` (Prop. 3.6 + §5–§8;
see the module docstring for the rung-by-rung routing).
Paper: `thm:local`. -/
theorem mu_nonneg_of_not_collinear (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) (hcol : ¬ Collinear ℝ (C : Set (E d))) {c : E d} (hc : c ∈ C) :
    0 ≤ mu C c := by
  classical
  have hΨ := AllD.Psi1_nonneg (by omega : 3 ≤ d)
  rcases le_or_gt (tau d) (hDepth C c) with hdeep | hlt
  · exact deephull_nonneg h5 hd hC hc hdeep
  rcases le_or_gt (mstar d) (nearArity C c) with hk | hk
  · exact AllD.high_arity_mu_nonneg h5 hd hC hc hlt hk
  rcases Nat.lt_or_ge (nearArity C c) 2 with hk1 | hk2
  · -- `k ≤ 1`: a far claimant exists, else Lemma 2.3 makes `C` collinear
    have hfar : farClaimants C c ≠ ∅ := fun h =>
      hcol (collinear_of_nearArity_le_one (by omega) C hc h (by omega))
    have hne : (claimants C c).Nonempty :=
      (Finset.nonempty_iff_ne_empty.2 hfar).mono (farClaimants_subset C c)
    refine le_trans ?_ (mu_ge_Mnear (by omega) hΨ hC hc)
    rcases Nat.lt_or_ge (nearArity C c) 1 with h0 | h1
    · have : nearCode C c = ∅ := by
        rw [← Finset.card_eq_zero, card_nearCode]; omega
      rw [this]; exact (Mnear_empty (by omega) _).ge
    · have hk1' : nearArity C c = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hk1'
      have hcode : nearCode C c = {dir c y} := by
        unfold nearCode; rw [hy, Finset.image_singleton]
      have hycl : y ∈ claimants C c := by
        have : y ∈ nearClaimants C c := by rw [hy]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.1 this).1
      have hyc : y ≠ c := (Finset.mem_filter.1 hycl).2.2.1
      rw [hcode]
      exact Mnear_singleton_nonneg (by omega) (norm_dir hyc) (two_le_Lmin hC hc hne)
  · have hne : (claimants C c).Nonempty :=
      (Finset.card_pos.1 (by omega : 0 < nearArity C c)).mono (nearClaimants_subset C c)
    have hL2 := two_le_Lmin hC hc hne
    rcases Nat.lt_or_ge (nearArity C c) 4 with hk3 | hk4
    · -- `k ∈ {2, 3}`: Prop. 6.3 and the `k ≤ 3` rungs of the Key Proposition
      refine le_trans ?_ (mu_ge_Mnear (by omega) hΨ hC hc)
      exact AllD.key_proposition_le_three hd (nearCode C c) (by rw [card_nearCode]; omega)
        (norm_nearCode_eq_one C c) (separated_nearCode hC hc) hL2
    · -- `4 ≤ k ≤ m*_d − 1`: `μ_i ≥ M_cap(𝒴_i^<)` (Prop. FLOOR + Theorem 6.1), `𝒴_i^<` admissible
      -- (`lem:admissible`, the hole from §3's chain), the Key Proposition in LIST form
      refine le_trans ?_ (mu_ge_Mcap_near (by omega) hΨ hC hc)
      have hk' : (nearClaimants C c).card ≤ mstar d - 1 := by unfold nearArity at hk; omega
      exact (AllD.ladder_rung_list hd c _
        (isAdmissibleList_nearClaimants (by omega) hC hc hlt (by omega)) hk4 hk').le

/-! ### Prop. 10.3 and Theorem I(b) -/

/-- **Prop. 10.3 (rigid vertex)** [E2] (eqproof Lemma V-RIG): a vertex cell with `m_i ≥ 2` has
`μ_i > 0`, every `d ≥ 5`.
Paper: `thm:local`. -/
theorem vertex_rigid (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hθ : 0 < theta C c)
    (hm : 2 ≤ numClaimants C c) : 0 < mu C c := by
  classical
  have hΨ := AllD.Psi1_nonneg (by omega : 3 ≤ d)
  have hΨ' := AllD.Psi1_pos (by omega : 3 ≤ d)
  have hlt := hDepth_lt_of_theta_pos (by omega) C hc hθ
  rcases le_or_gt (mstar d) (nearArity C c) with hk | hk
  · exact AllD.high_arity_mu_pos h5 hd hC hc hlt hk
  rcases Nat.lt_or_ge (nearArity C c) 2 with hk1 | hk2
  · -- `k ≤ 1` with `m_i ≥ 2`: far claimants exist (Cor. 6.4, F-STRICT)
    have hcard := numClaimants_eq_nearArity_add C c
    have hfar : (farClaimants C c).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.card_empty] at hcard
      omega
    rcases Nat.lt_or_ge (nearArity C c) 1 with h0 | h1
    · exact mu_pos_of_nearArity_zero (by omega) hΨ hΨ' hC hc (by omega)
        (hfar.mono (farClaimants_subset C c))
    · exact mu_pos_of_nearArity_one_far hd hΨ hΨ' hC hc (by omega) hfar
  · have hne : (claimants C c).Nonempty :=
      (Finset.card_pos.1 (by omega : 0 < nearArity C c)).mono (nearClaimants_subset C c)
    rcases Nat.lt_or_ge (nearArity C c) 4 with hk3 | hk4
    · -- `k ∈ {2, 3}`: Prop. 6.3 and the Key Proposition's pointed strict clause
      refine lt_of_lt_of_le ?_ (mu_ge_Mnear (by omega) hΨ hC hc)
      exact AllD.key_proposition_pos_le_three hd (nearCode C c) (by rw [card_nearCode]; omega)
        (by rw [card_nearCode]; omega) (norm_nearCode_eq_one C c) (separated_nearCode hC hc)
        (two_le_Lmin hC hc hne) (thetaCode_nearCode_pos C hc hθ)
    · -- `4 ≤ k ≤ m*_d − 1`: the list-form rung is strict outright
      refine lt_of_lt_of_le ?_ (mu_ge_Mcap_near (by omega) hΨ hC hc)
      have hk' : (nearClaimants C c).card ≤ mstar d - 1 := by unfold nearArity at hk; omega
      exact AllD.ladder_rung_list hd c _
        (isAdmissibleList_nearClaimants (by omega) hC hc hlt (by omega)) hk4 hk'

/-- **Theorem I(a)** assembled, every `d ≥ 5`: collinear packings by Lemma 10.2, the others by
`μ_i ≥ 0` at every cell. -/
theorem sausage_inequality_aux (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) (C : Finset (E d))
    (hC : IsPacking C) (hn : C.Nonempty) : sausageBound d C.card ≤ volume.real (hullBody C) := by
  by_cases hcol : Collinear ℝ (C : Set (E d))
  · exact (sausage_of_collinear (by omega) hC hn hcol).1
  · exact sausage_inequality_of_mu_nonneg (by omega) C hn
      fun c hc => mu_nonneg_of_not_collinear h5 hd hC hcol hc

/-- **Theorem I(b)** assembled (eqproof §2.3's five lines), every `d ≥ 5`. -/
theorem sausage_equality_iff_aux (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) (C : Finset (E d))
    (hC : IsPacking C) (hn : C.Nonempty) :
    volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C := by
  by_cases hcol : Collinear ℝ (C : Set (E d))
  · exact (sausage_of_collinear (by omega) hC hn hcol).2
  · constructor
    · intro heq
      exfalso
      have hμ := (equality_iff_mu_eq_zero (by omega) C hn
        fun c hc => mu_nonneg_of_not_collinear h5 hd hC hcol hc).1 heq
      obtain ⟨c, hc, hθ⟩ := exists_theta_pos (by omega) C hn
      rcases le_or_gt (numClaimants C c) 1 with hm | hm
      · exact hcol (collinear_of_numClaimants_le_one (by omega) C hc hm)
      · have := vertex_rigid h5 hd hC hc hθ hm
        rw [hμ c hc] at this
        exact lt_irrefl _ this
    · intro hS
      exact volume_hullBody_of_isSausage (by omega) hn hS

end Sausage
