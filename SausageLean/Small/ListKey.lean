import SausageLean.Small.Frozen
import SausageLean.Small.SmallCells
import SausageLean.KeyProp
import SausageLean.Peel
import SausageLean.AllD.Statements
import SausageLean.AllD.DPSmall
import Gen5Disp.Main

/-!
# The Key Proposition in LIST form on the rung `4 ≤ k ≤ m*_d − 1` (paper §6.7, `prop:key`)

`prop:key`: "Let `d ≥ 5`, let `m*` be the threshold of
`tab:mstar`, and let `Q` be an admissible list with `|Q| ≤ m* − 1`. Then `𝔐(Q) ≥ 0`, with equality
if and only if `Q = ∅`, `Q = {y}` or `Q = {y, −y}`, where `‖y‖ = 2`." Its proof
(`ssec:keyprop-proof`) is a dispatch on `k = |Q|`; on `4 ≤ k ≤ m* − 1`
it "show[s] `𝔐(Q) > 0`" — strictly, for every list — from `lem:dp-bounds`, `lem:small` and
`lem:five-norms` through eq:M-compare. This file is that rung:

* `ladder_rung_list_small` — the rung at `d ∈ {5, 6, 7}`, a THEOREM (the proof of `prop:key`,
  the three cases `(d,k) ∈ 𝒫`; `d = 5`, `6 ≤ k ≤ 11`; the four small cells), with `lem:dp-bounds`
  in its uniform-floor form `AllD.dp_bounds_main` / `AllD.dp_bounds_five` (`AllD/DPSmall.lean`),
  `lem:small` in its positivity form `small_flat_pos` / `small_pointed_pos`
  (`Small/SmallCells.lean`), and `lem:five-norms` as `Census.Gen5Disp.five_norms_proof`, its proof
  from the 402 census row certificates (Supplement, item S.9);
* the rung at `d ≥ 8`, the dispatch over `d` (`ladder_rung_list`) and the `k ≤ 3` rungs
  (`key_proposition_le_three`, `key_proposition_pos_le_three`) are in namespace `Sausage.AllD`
  (`SausageLean/AllD/Dispatch.lean`), stated for every `d ≥ 5` with the threshold `mstar` of
  `tab:mstar`;
* `isAdmissibleList_nearClaimants` — **`lem:admissible`**: "Let `d ≥ 2`. If `h_i < τ_d`, then
  `𝒴_i^<` is an admissible list" (the norm and distance conditions from the packing, the hole
  from `τ_d < 2/√3`, `tau_lt_two_div_sqrt_three`);
* `mu_ge_Mcap_near` — `cor:far` (a), that is `lem:route` with `thm:far`: `μ_i ≥ M_cap(𝒴_i) ≥ M_cap(𝒴_i^<)`
  (`mu_ge_Mcap`, `Mcap_mono_far`; `reduction_to_near`'s last two links).

The threshold is `mstar` (`tab:mstar`: `m* = d + 1` for `d ≥ 23`). This rung replaced OUTLINE's
CODE-level form (`𝔐(E, L) ≥ 0` for a `γ₀`-separated code and ONE norm `L`), which the frozen
`d ≤ 7` lemmas cannot prove, since they use the norms of the list.

Lane `leansmall2`, 2026-10-08.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### `𝔐(E, L₀) > 0` from a DP-type bound (`ssec:keyprop-proof`) -/

/-- The computation of `ssec:keyprop-proof`: `𝔐(E, L₀) = K ∫ w_{L₀}(α_E) + (2 − K) θ(E) − 2 ≥
K (1 + ε) T_d − 2 + (2 − K) θ(E) = 2ε + (2 − K) θ(E) > 0`, using `K_d T_d = 2`, `K_d ≤ 2`,
`θ ≥ 0`. -/
theorem Mnear_pos_of_integral_ge {d : ℕ} (Ecode : Finset (E d)) {L ε : ℝ} (hε : 0 < ε)
    (hint : (1 + ε) * T d ≤ ∫ u, wKernel d L (alphaE Ecode (u : E d)) ∂(omega d)) :
    0 < Mnear d Ecode L := by
  have hK := K_pos d
  have hKT : K d * T d = 2 := by unfold T; field_simp
  have hK2 := K_le_two d
  have hθ : 0 ≤ thetaCode Ecode := by unfold thetaCode; exact measureReal_nonneg
  have h1 : K d * ((1 + ε) * T d) = 2 * (1 + ε) := by
    rw [show K d * ((1 + ε) * T d) = (1 + ε) * (K d * T d) by ring, hKT]; ring
  have h2 := mul_le_mul_of_nonneg_left hint hK.le
  rw [h1] at h2
  have h3 : 0 ≤ (2 - K d) * thetaCode Ecode := mul_nonneg (by linarith) hθ
  unfold Mnear
  linarith

/-! ### The rung at `d ≤ 7` -/

/-- **`prop:key` on `4 ≤ k ≤ m*_d − 1` at `d ∈ {5, 6, 7}`**, proved as `ssec:keyprop-proof`
proves it: for `(d,k) ∈ 𝒫`, eq:M-compare at `L = 2` and
`lem:dp-bounds` (a) (`ζ(E) ≤ t(L_Q) ≤ t(2)`); for `d = 5`, `6 ≤ k ≤ 11`, either `L_Q ≥ L₀` and
eq:M-compare at `L₀` with `lem:dp-bounds` (b), or `L_Q < L₀` and `lem:five-norms`; for the four
small cells, `lem:small` (a) or (b) by whether `E_Q` is pointed. Strict, as the paper's. -/
theorem ladder_rung_list_small {d : ℕ} (hd : 5 ≤ d) (hd7 : d ≤ 7) (c : E d) (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hk : 4 ≤ Q.card) (hk' : Q.card ≤ mstar d - 1) :
    0 < Mcap d c Q := by
  classical
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hcard := card_dirs_of_admissible hQ
  have hE := norm_dir_of_admissible hQ
  have hsep := separated_dirs_of_admissible hQ
  have hL2 := hQ.two_le_listL hne
  have hζ := hQ.hole_of_nonempty hne
  -- eq:M-compare at `L₀ ≤ L_Q`, then the computation above
  have step : ∀ L₀ ε : ℝ, 0 < ε → 2 ≤ L₀ → L₀ ≤ listL c Q →
      (1 + ε) * T d ≤ ∫ u, wKernel d L₀ (alphaE (dirs c Q) (u : E d)) ∂(omega d) →
      0 < Mcap d c Q := fun L₀ ε hε hL₀ hL₀Q hint =>
    (Mnear_pos_of_integral_ge _ hε hint).trans_le
      (Mnear_le_Mcap_of_le (by omega) c Q (fun b hb => hQ.ne_center hb) (by linarith)
        (fun b hb => hL₀Q.trans (listL_le hb)))
  -- the four small cells: `lem:small`
  have small : smallCell d Q.card → 0 < Mcap d c Q := fun hsc => by
    have hθ : 0 ≤ thetaCode (dirs c Q) := by unfold thetaCode; exact measureReal_nonneg
    rcases hθ.lt_or_eq with hpt | hflat
    · exact small_pointed_pos hsc c Q hQ rfl hpt
    · exact small_flat_pos hsc c Q hQ rfl hflat.symm
  -- `(d, k) ∈ 𝒫`: `lem:dp-bounds` (a) at `L₀ = 2`, uniform floor
  have dp : dpPair d Q.card → 0 < Mcap d c Q := fun hdp =>
    step 2 _ AllD.epsDPfloor_pos le_rfl hL2
      (AllD.dp_bounds_main hdp _ hcard hE hsep (hζ.trans (tHole_anti two_pos hL2)))
  -- `d = 5`, `6 ≤ k ≤ 11`: `lem:five-norms` below `L₀`, `lem:dp-bounds` (b) at `L₀` above
  have five : d = 5 → 6 ≤ Q.card → Q.card ≤ 11 → 0 < Mcap d c Q := by
    rintro rfl h6 h11
    rcases lt_or_ge (listL c Q) (L0five Q.card) with hL | hL
    · exact (by norm_num : (0 : ℝ) < 0.0001).trans_le
        (Census.Gen5Disp.five_norms_proof h6 h11 c Q hQ rfl hL)
    · have hL0 := two_lt_L0five Q.card
      exact step (L0five Q.card) _ AllD.epsDPfloor_pos
        hL0.le hL (AllD.dp_bounds_five h6 h11 _ hcard hE hsep
          (hζ.trans (tHole_anti (by linarith) hL)))
  -- the dispatch on `(d, k)`, with `m*_5 = 36`, `m*_6 = m*_7 = 39`
  have hm5 : mstar 5 = 36 := by decide
  have hm6 : mstar 6 = 39 := by decide
  have hm7 : mstar 7 = 39 := by decide
  rcases (by omega : d = 5 ∨ d = 6 ∨ d = 7) with rfl | rfl | rfl
  · rw [hm5] at hk'
    rcases (by omega : Q.card = 4 ∨ Q.card = 5 ∨ (6 ≤ Q.card ∧ Q.card ≤ 11) ∨
        (12 ≤ Q.card ∧ Q.card ≤ 35)) with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact small (Or.inl ⟨rfl, h⟩)
    · exact small (Or.inr (Or.inl ⟨rfl, h⟩))
    · exact five rfl h1 h2
    · exact dp (Or.inl ⟨rfl, h1, h2⟩)
  · rw [hm6] at hk'
    rcases (by omega : Q.card = 4 ∨ (5 ≤ Q.card ∧ Q.card ≤ 38)) with h | ⟨h1, h2⟩
    · exact small (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
    · exact dp (Or.inr (Or.inl ⟨rfl, h1, h2⟩))
  · rw [hm7] at hk'
    rcases (by omega : Q.card = 4 ∨ (5 ≤ Q.card ∧ Q.card ≤ 38)) with h | ⟨h1, h2⟩
    · exact small (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))
    · exact dp (Or.inr (Or.inr ⟨rfl, h1, h2⟩))

/-! ### `lem:admissible`: the near claimants of a shallow cell form an admissible list -/

/-- `L_{𝒴_i^<} = L_min` when `k ≥ 1`: the least claimant norm is `< 2√2`, so it is attained at a
near claimant (`ssec:near`: "If `k_i ≥ 1` then `L_min < 2√2`, and `L_min` is attained
at a near neighbour"). -/
theorem listL_nearClaimants {d : ℕ} (C : Finset (E d)) (c : E d) (hk : 0 < nearArity C c) :
    listL c (nearClaimants C c) = Lmin C c := by
  classical
  have hne : (nearClaimants C c).Nonempty := Finset.card_pos.1 hk
  have hneC : (claimants C c).Nonempty := hne.mono (nearClaimants_subset C c)
  refine le_antisymm ?_ ?_
  · obtain ⟨b, hb, hbeq⟩ := exists_listL_eq (c := c) hneC
    have hbn : b ∈ nearClaimants C c :=
      Finset.mem_filter.2 ⟨hb, by rw [hbeq]; exact Lmin_lt_of_nearArity_pos C c hk⟩
    rw [Lmin_eq_listL, ← hbeq]
    exact listL_le hbn
  · exact le_listL hne fun b hb =>
      csInf_le (Finset.bddBelow _)
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.1 hb).1))

/-- `τ_d < 2/√3` for every `d ≥ 2`, the condition the proof of `lem:admissible` reduces to. For
`d ≥ 5` it follows from `lem:constants` (e) (`tau_sub_one_le`: `τ_d ≤ 1.134`). For `d ≤ 4` it is
`T_d² < (4/3)^d`, from the exact values `T_2 = 4/π`, `T_3 = 3/2`, `T_4 = 16/(3π)` and `π > 3`;
at `d = 3` it reads `(3/2)² < (4/3)³`, i.e. `243 < 256`. -/
theorem tau_lt_two_div_sqrt_three {d : ℕ} (hd : 2 ≤ d) : tau d < 2 / Real.sqrt 3 := by
  rcases le_or_gt 5 d with h5 | h5
  · linarith [tau_sub_one_le h5, two_div_sqrt_three_sub_one_gt]
  have hpi := Real.pi_gt_three
  have hT : T d ^ 2 < (4 / 3 : ℝ) ^ d := by
    interval_cases d
    · have h : T 2 < 4 / 3 := by
        rw [T, K_two, div_lt_iff₀ (by positivity)]; linarith
      exact pow_lt_pow_left₀ h (T_pos 2).le two_ne_zero
    · rw [T, K_three]; norm_num
    · have hK4 : K 4 = 3 * π / 8 := by
        have h := K_mul_succ 2
        norm_num [K_three] at h
        linarith
      have h : T 4 < 16 / 9 := by
        rw [T, hK4, div_lt_iff₀ (by positivity)]; linarith
      calc T 4 ^ 2 < (16 / 9 : ℝ) ^ 2 := pow_lt_pow_left₀ h (T_pos 4).le two_ne_zero
        _ = (4 / 3 : ℝ) ^ 4 := by norm_num
  have hsq : (tau d ^ 2) ^ d < (4 / 3 : ℝ) ^ d := by
    rw [← pow_mul, mul_comm, pow_mul, tau_pow (by omega)]
    exact hT
  have h1 : tau d ^ 2 < (2 / Real.sqrt 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 / 3 = 4 / 3 by norm_num]
    exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (show d ≠ 0 by omega)).1 hsq
  exact (pow_lt_pow_iff_left₀ (tau_pos d).le (by positivity) two_ne_zero).1 h1

/-- **`lem:admissible`**: "Let `d ≥ 2`. If `h_i < τ_d`, then `𝒴_i^<` is an admissible list." The
norm and distance conditions hold by definition and by the packing condition. The hole clause is
`ζ(E_i) ≤ ζ_i < ζ_K < t(L_min)`, with `L_{𝒴_i^<} = L_min` by `listL_nearClaimants`; its last link
is `τ_d − 1 < 2/√3 − 1` (`tau_lt_two_div_sqrt_three`). Stated for `k ≥ 1` (at `k = 0` the empty
list is admissible outright; the assembly never needs it). -/
theorem isAdmissibleList_nearClaimants {d : ℕ} (hd : 2 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hlt : hDepth C c < tau d)
    (hk : 0 < nearArity C c) : IsAdmissibleList c (nearClaimants C c) := by
  classical
  have hmem : ∀ b ∈ nearClaimants C c, b ∈ C ∧ b ≠ c ∧ dist b c < 2 * Real.sqrt 2 :=
    fun b hb => ⟨claimants_subset C c (Finset.mem_filter.1 hb).1,
      (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2.2.1, (Finset.mem_filter.1 hb).2⟩
  refine ⟨fun b hb => hC b (hmem b hb).1 c hc (hmem b hb).2.1, fun b hb => (hmem b hb).2.2,
    fun b hb b' hb' hne => hC b (hmem b hb).1 b' (hmem b' hb').1 hne, Or.inr ?_⟩
  rw [listL_nearClaimants C c hk]
  have hne : (claimants C c).Nonempty := (Finset.card_pos.1 hk).mono (nearClaimants_subset C c)
  have hL : 0 < Lmin C c := by linarith [two_le_Lmin hC hc hne]
  have h1 := zeta_nearCode_le C c
  have h2 := zetaCell_lt_zetaK_of_hDepth_lt C c hL hlt
  have h3 : zetaK d (Lmin C c) < tHole (Lmin C c) := by
    unfold zetaK tHole
    apply div_lt_div_of_pos_right _ hL
    linarith [tau_lt_two_div_sqrt_three hd]
  exact (h1.trans_lt (h2.trans h3)).le

/-- **`cor:far` (a)**: `μ_i ≥ M_cap(𝒴_i) ≥ M_cap(𝒴_i^<)` — `lem:route`
(`mu_ge_Mcap`) and the far-claimant monotonicity (`Mcap_mono_far`), i.e. `reduction_to_near`'s
last two links. It does not use `lem:near-bound`, whose second part needs every facet
neighbour to be near.
Paper: `cor:far`. -/
theorem mu_ge_Mcap_near {d : ℕ} (hd : 3 ≤ d) (hΨ : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x)
    {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C) :
    Mcap d c (nearClaimants C c) ≤ mu C c :=
  (reduction_to_near hd hΨ hC hc).2.1.trans (reduction_to_near hd hΨ hC hc).2.2

end Sausage
