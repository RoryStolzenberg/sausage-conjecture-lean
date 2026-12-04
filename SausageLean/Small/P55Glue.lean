import SausageLean.Small.P55Subcode

/-!
# The cell `(5,5)` of `lem:small` from a 4-code floor on `𝔑`

* **Corollary C″** (`cor:five-from-four`; `Mnear_five_ge_of_PsiB`): if
  `𝔑(E′) ≥ τ` for every unit 4-tuple of `S^{d−1}` at pairwise angles `≥ γ₀` (antipodal pairs
  included, no pointedness restriction), then `𝔐(E, 2) ≥ (5/4) τ` for every unit 5-tuple at
  pairwise angles `≥ γ₀`. The five 4-subtuples are in the class, and `thm:subcode-B` sums
  them.
* **The glue to `lem:small` at `(5,5)`** (`small55_of_PsiB`): the directions `E_Q` of an
  admissible 5-list are such a 5-tuple (`card_dirs_of_admissible`, `norm_dir_of_admissible`,
  `separated_dirs_of_admissible`), and `eq:M-compare` at `L = 2` gives `𝔐(Q) ≥ 𝔐(E_Q, 2)`
  (`Mnear_le_Mcap_of_le`). Both items of `lem:small` (pointed or not) follow at once.
* **From the certificate's root** (`small55_flat_of_root`, `small55_pointed_of_root`): the root
  statement `P55Root` with its root box `⊇ [γ₀, π]` and `tau > 0`, and the two items of
  `lem:layer-box` (the theorems `layerBoxPsi_holds` and `xiBox_holds`), give `small55_flat` and
  `small55_pointed` in their exact statements (with the root and `lem:layer-box` as extra
  arguments). Nothing here rests on a `sorry`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage

/-- A finset of `p` elements as an injective tuple with that range (the statement of
`exists_tuple_of_card`, restated so this module's import closure holds no `sorry`). -/
private theorem aux_p55_exists_tuple_of_card {α : Type*} (S : Finset α) {p : ℕ}
    (h : S.card = p) :
    ∃ e : Fin p → α, Function.Injective e ∧ (∀ i, e i ∈ S) ∧ ∀ s ∈ S, ∃ i, e i = s := by
  refine ⟨fun i => (S.equivFin.symm (Fin.cast h.symm i)).1, ?_,
    fun i => (S.equivFin.symm _).2, fun s hs => ?_⟩
  · intro i j hij
    exact Fin.cast_injective _ (S.equivFin.symm.injective (Subtype.ext hij))
  · refine ⟨Fin.cast h (S.equivFin ⟨s, hs⟩), ?_⟩
    simp

theorem gamma0_pos : 0 < gamma0 := Real.arccos_pos.2 (by norm_num)

/-- **Corollary C″** (`cor:five-from-four`): a floor `τ` on `𝔑` over unit
4-tuples at pairwise angles `≥ γ₀` gives `𝔐(E, 2) ≥ (5/4) τ` over unit 5-tuples at pairwise
angles `≥ γ₀`. -/
theorem Mnear_five_ge_of_PsiB {d : ℕ} (hd : 1 ≤ d) {τ : ℝ}
    (hΨ : ∀ e : Fin 4 → E d, (∀ i, ‖e i‖ = 1) → (∀ i j, i ≠ j → gamma0 ≤ angle (e i) (e j)) →
      τ ≤ PsiB d (Finset.univ.image e))
    (e : Fin 5 → E d) (he : ∀ i, ‖e i‖ = 1)
    (hsep : ∀ i j, i ≠ j → gamma0 ≤ angle (e i) (e j)) :
    5 / 4 * τ ≤ Mnear d (Finset.univ.image e) 2 := by
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, angle_self (by rw [← norm_ne_zero_iff, he j]; norm_num)] at h
    exact absurd h (not_le.2 gamma0_pos)
  have hsub : ∀ p : Fin 5, τ ≤ PsiB d (Finset.univ.image (e ∘ p.succAbove)) := fun p =>
    hΨ _ (fun i => he _) fun i j hij => hsep _ _ (Fin.succAbove_right_injective.ne hij)
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hsub p
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hC := four_Mnear_ge_PsiB hd e hinj
  push_cast at hsum
  linarith

/-- **`lem:small` at `(5,5)` from a 4-code floor on `𝔑`**: every admissible 5-list `Q` in `ℝ⁵`
has `𝔐(Q) ≥ (5/4) τ`, pointed or not. -/
theorem small55_of_PsiB {τ : ℝ}
    (hΨ : ∀ e : Fin 4 → E 5, (∀ i, ‖e i‖ = 1) → (∀ i j, i ≠ j → gamma0 ≤ angle (e i) (e j)) →
      τ ≤ PsiB 5 (Finset.univ.image e))
    (c : E 5) (Q : Finset (E 5)) (hQ : IsAdmissibleList c Q) (hcard : Q.card = 5) :
    5 / 4 * τ ≤ Mcap 5 c Q := by
  classical
  obtain ⟨e, hinj, hmem, hsurj⟩ :=
    aux_p55_exists_tuple_of_card (dirs c Q) ((card_dirs_of_admissible hQ).trans hcard)
  have himg : Finset.univ.image e = dirs c Q := Finset.ext fun x =>
    ⟨fun hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hmem i,
     fun hx => by
      obtain ⟨i, rfl⟩ := hsurj x hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have he : ∀ i, ‖e i‖ = 1 := fun i => norm_dir_of_admissible hQ _ (hmem i)
  have hsep : ∀ i j, i ≠ j → gamma0 ≤ angle (e i) (e j) := fun i j hij =>
    separated_dirs_of_admissible hQ _ (hmem i) _ (hmem j) (hinj.ne hij)
  have h := Mnear_five_ge_of_PsiB (by norm_num) hΨ e he hsep
  rw [himg] at h
  exact h.trans
    (Mnear_le_Mcap_of_le (by norm_num) c Q (fun b hb => hQ.ne_center hb) (by norm_num) hQ.norm_ge)

/-- The certificate's root, with its box `[lo, hi]/2^p ⊇ [γ₀, π]` and `lem:layer-box`
supplied, is the 4-code floor of `small55_of_PsiB` at `τ = tau/2^p`. -/
theorem PsiB_floor_of_root {p : ℕ} {lo hi tau : Int} (hroot : P55Root p lo hi tau)
    (hD : ∀ gmin c, LayerBoxPsi gmin c) (hX : XiBox) (hlo : (lo : ℝ) / 2 ^ p ≤ gamma0)
    (hhi : π ≤ (hi : ℝ) / 2 ^ p) :
    ∀ e : Fin 4 → E 5, (∀ i, ‖e i‖ = 1) → (∀ i j, i ≠ j → gamma0 ≤ angle (e i) (e j)) →
      (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image e) :=
  fun e he hsep => hroot hD hX e he fun i j hij =>
    ⟨hlo.trans (hsep i j hij), (angle_le_pi _ _).trans hhi⟩

/-- **`lem:small` at `(5,5)` from the certificate's root**: `𝔐(Q) > 0` for every admissible
5-list `Q` in `ℝ⁵`, given the root, its box and floor, and `lem:layer-box`. -/
theorem small55_of_root {p : ℕ} {lo hi tau : Int} (hroot : P55Root p lo hi tau)
    (hD : ∀ gmin c, LayerBoxPsi gmin c) (hX : XiBox) (hlo : (lo : ℝ) / 2 ^ p ≤ gamma0)
    (hhi : π ≤ (hi : ℝ) / 2 ^ p) (htau : 0 < tau) (c : E 5) (Q : Finset (E 5))
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = 5) : 0 < Mcap 5 c Q := by
  have h := small55_of_PsiB (PsiB_floor_of_root hroot hD hX hlo hhi) c Q hQ hcard
  have hpos : (0 : ℝ) < 5 / 4 * ((tau : ℝ) / 2 ^ p) := by
    have : (0 : ℝ) < tau := by exact_mod_cast htau
    positivity
  exact hpos.trans_le h

/-- **`lem:small` (a) at `(5,5)`** in the statement of `small55_flat`, from the certificate's
root and `lem:layer-box`. -/
theorem small55_flat_of_root {p : ℕ} {lo hi tau : Int} (hroot : P55Root p lo hi tau)
    (hD : ∀ gmin c, LayerBoxPsi gmin c) (hX : XiBox) (hlo : (lo : ℝ) / 2 ^ p ≤ gamma0)
    (hhi : π ≤ (hi : ℝ) / 2 ^ p) (htau : 0 < tau) (c : E 5) (Q : Finset (E 5))
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = 5) (_hflat : thetaCode (dirs c Q) = 0) :
    0 < Mcap 5 c Q :=
  small55_of_root hroot hD hX hlo hhi htau c Q hQ hcard

/-- **`lem:small` (b) at `(5,5)`** in the statement of `small55_pointed`, from the certificate's
root and `lem:layer-box`. -/
theorem small55_pointed_of_root {p : ℕ} {lo hi tau : Int} (hroot : P55Root p lo hi tau)
    (hD : ∀ gmin c, LayerBoxPsi gmin c) (hX : XiBox) (hlo : (lo : ℝ) / 2 ^ p ≤ gamma0)
    (hhi : π ≤ (hi : ℝ) / 2 ^ p) (htau : 0 < tau) (c : E 5) (Q : Finset (E 5))
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = 5) (_hpt : 0 < thetaCode (dirs c Q)) :
    0 < Mcap 5 c Q :=
  small55_of_root hroot hD hX hlo hhi htau c Q hQ hcard

end Sausage.Small.P55
