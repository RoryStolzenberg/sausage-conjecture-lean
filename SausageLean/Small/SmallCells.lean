import SausageLean.Small.List
import SausageLean.Small.OneSidedWire
import SausageLean.Small.P55Glue
import SausageLean.Small.P55LayerVar
import SausageLean.Small.P55Region3
import SausageLean.Small.P55PartsSound
import K4Top
import P55Tab.Root
import P55Rows.Top

/-!
# `lem:small` cell by cell: the three `k = 4` cells and the cell `(5,5)` (Supplement S.11–S.12)

`lem:small` (as restated in pass 8): "Let `(d,k) ∈ {(5,4),(5,5),(6,4),(7,4)}` and let `Q` be an
admissible list in `ℝ^d` with `k` vectors. (a) If `E_Q` is not pointed, then `𝔐(Q) > 0`. (b) If
`E_Q` is pointed, then `𝔐(Q) > 0`." Pass 7b changed (a) from `𝔐(Q) ≥ 2δ_{d,k}` to `𝔐(Q) > 0`;
pass 8 deleted the record of the computation from both items and changed no claim. Its one
consumer, the proof of `prop:key` (`ssec:keyprop-proof`: "The remaining four pairs are
`lem:small`"), uses only `𝔐(Q) > 0`.

The two items are proved here from statements split by HOW each cell is certified:

* the three `k = 4` cells by the `k = 4` box tree (Supplement S.11, `ssec:four-point`: one
  subdivision of the root box, every leaf checked at each of `d = 5, 6, 7`) at the positivity
  floor, which covers every
  admissible 4-list whether or not `E_Q` is pointed. So one theorem, `small_k4`, gives both items
  at `k = 4`. It is PROVED by the glue lemma `small_k4_of_root` from `lem:box-ineq`
  `it:box-tuple` and the certificate's root statement at `d = 5, 6, 7` (`k4_root_five`,
  `k4_root_six`, `k4_root_seven`, of shape `K4Root`: the roots `k4_pos_d5`, `k4_pos_d6`,
  `k4_pos_d7` of the `k = 4` box tree);
* the cell `(5,5)` by its own box tree (Supplement S.12, `ssec:four-point`), at the positivity floor on `𝔑` over unit 4-codes of `ℝ⁵`
  with pairwise angles in the root box `⊇ [γ₀, π]` (`cor:five-from-four`), which covers every
  admissible 5-list whether or not `E_Q` is pointed.
  `small55_flat` and `small55_pointed` are PROVED by the glue lemmas `small55_flat_of_root`,
  `small55_pointed_of_root` from the certificate's root statement (`p55_root_five`, of shape
  `P55Root`: the root `p55_root` of the `(5,5)` box tree, with its three inputs supplied: the rate
  table's validity, `lem:region3` and the 3-code rate checker's soundness) and both items of
  `lem:layer-box` (`layerBoxPsi_holds`, `xiBox_holds`).

The paper's discussion of `lem:small` names other machinery (`lem:R1` for (a); `prop:tree`,
`lem:coupled` and `lem:cubic` for (b), `ssec:bnb`). The formal proof does not use it: at all four
cells it follows `app:five-from-four` (`rem:box-ineq` at `k = 4`, `cor:five-from-four` at
`(5,5)`), so `lem:R1` and `lem:R1-lift` are not on this path.

`small_flat_pos` and `small_pointed_pos` are the two items over all four cells, by case split.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

open Sausage.Cert Sausage.Small.K4

/-! ### The `k = 4` cells -/

/-- **The root statement of the `k = 4` positivity certificate at dimension `d`**, in exactly the
shape the generator `cert-gen-k4/k4gen.py` emits for `k4_pos_d<d>`: given `lem:box-ineq`
`it:box-tuple` for 4-tuples (`BoxTuple d`), every unit 4-tuple whose six pairwise angles lie in
the root box `[203431605571274, 884279719003556] / 2^48 ⊇ [γ₀, π]` has `2^-48 ≤ 𝔐(E, 2)`. -/
def K4Root (d : ℕ) : Prop :=
  BoxTuple d → ∀ e : Fin 4 → E d, (∀ i, ‖e i‖ = 1) →
    (∀ i j, i ≠ j → ((203431605571274 : Int) : ℝ) / 2 ^ 48 ≤ angle (e i) (e j) ∧
      angle (e i) (e j) ≤ ((884279719003556 : Int) : ℝ) / 2 ^ 48) →
    (((1 : Int) : ℝ) / 2 ^ 48 ≤ Mnear d (Finset.univ.image e) 2)

/-- The root box's lower end is at most `γ₀ = arccos(3/4)`: `cos(lo / 2^48) ≥ 3/4`. The margin is
`0.42` units of `2^-48` in the cosine, below the resolution of a 48-bit enclosure, so the cosine is
enclosed at 64 bits (`lo / 2^48 = (lo · 2^16) / 2^64`). -/
theorem k4_root_lo_le_gamma0 : ((203431605571274 : Int) : ℝ) / 2 ^ 48 ≤ gamma0 := by
  have hc := mem_cosPtD 64 13332093702719012864
  have hy : ((13332093702719012864 : Int) : ℝ) / 2 ^ 64 =
      ((203431605571274 : Int) : ℝ) / 2 ^ 48 := by
    norm_num
  rw [hy] at hc
  have hile : ile (3 * 2 ^ 62) (cosPtD 64 13332093702719012864).lo = true := by decide +kernel
  have h34 : (3 / 4 : ℝ) ≤ ((cosPtD 64 13332093702719012864).lo : ℝ) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := (ile_iff _ _).1 hile
    have h' : ((3 * 2 ^ 62 : Int) : ℝ) ≤ ((cosPtD 64 13332093702719012864).lo : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  have hcos : (3 / 4 : ℝ) ≤ Real.cos (((203431605571274 : Int) : ℝ) / 2 ^ 48) := h34.trans hc.1
  have h0 : (0 : ℝ) ≤ ((203431605571274 : Int) : ℝ) / 2 ^ 48 := by positivity
  have hπ : ((203431605571274 : Int) : ℝ) / 2 ^ 48 ≤ π := by
    have := Real.pi_gt_three
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  rw [← Real.arccos_cos h0 hπ]
  exact Real.arccos_le_arccos hcos

/-- The root box's upper end is at least `π` (Mathlib's twenty-digit `π < 3.14159265358979323847`;
the end exceeds `π` by `3.4·10⁻¹⁵`). -/
theorem pi_le_k4_root_hi : π ≤ ((884279719003556 : Int) : ℝ) / 2 ^ 48 := by
  have := Real.pi_lt_d20
  rw [le_div_iff₀ (by positivity)]
  push_cast
  nlinarith

/-- **The glue from the `k = 4` certificate root to `lem:small` at `k = 4`**: given `lem:box-ineq`
`it:box-tuple` for 4-tuples (`BoxTuple d`) and the root statement at `d ≥ 1`, every admissible
4-list `Q` in `ℝ^d` has `𝔐(Q) > 0`, pointed or not. The directions `E_Q` are four distinct unit
vectors (`card_dirs_of_admissible`) at pairwise angles `≥ γ₀` (`separated_dirs_of_admissible`), so
they lie in the root box; and eq:M-compare at `L = 2 ≤ L_Q` gives `𝔐(Q) ≥ 𝔐(E_Q, 2) ≥ 2^-48`
(`Mnear_le_Mcap_of_le`). Both cited inputs are hypotheses, so this lemma rests on no `sorry`.
Paper: `rem:box-ineq`. -/
theorem small_k4_of_root {d : ℕ} (hd : 1 ≤ d) (hA : BoxTuple d) (hroot : K4Root d) (c : E d)
    (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = 4) : 0 < Mcap d c Q := by
  classical
  obtain ⟨e, hinj, hmem, hsurj⟩ :=
    exists_tuple_of_card (dirs c Q) ((card_dirs_of_admissible hQ).trans hcard)
  have himg : Finset.univ.image e = dirs c Q := Finset.ext fun x =>
    ⟨fun hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hmem i,
     fun hx => by
      obtain ⟨i, rfl⟩ := hsurj x hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have he : ∀ i, ‖e i‖ = 1 := fun i => norm_dir_of_admissible hQ _ (hmem i)
  have hang : ∀ i j, i ≠ j → ((203431605571274 : Int) : ℝ) / 2 ^ 48 ≤ angle (e i) (e j) ∧
      angle (e i) (e j) ≤ ((884279719003556 : Int) : ℝ) / 2 ^ 48 := fun i j hij =>
    ⟨k4_root_lo_le_gamma0.trans
        (separated_dirs_of_admissible hQ _ (hmem i) _ (hmem j) (hinj.ne hij)),
      (angle_le_pi _ _).trans pi_le_k4_root_hi⟩
  have h := hroot hA e he hang
  rw [himg] at h
  have hpos : (0 : ℝ) < ((1 : Int) : ℝ) / 2 ^ 48 := by norm_num
  exact (hpos.trans_le h).trans_le
    (Mnear_le_Mcap_of_le (by omega) c Q (fun b hb => hQ.ne_center hb) (by norm_num) hQ.norm_ge)

/-- **The `k = 4` certificate root at `d = 5`** (Supplement S.11 at `(5,4)`, `rem:box-ineq`): the
root `k4_pos_d5` of the `k = 4` positivity tree, whose statement is `K4Root 5`. -/
theorem k4_root_five : K4Root 5 := Sausage.Small.K4.Rows.k4_pos_d5

/-- **The `k = 4` certificate root at `d = 6`** (Supplement S.11 at `(6,4)`, `rem:box-ineq`): the
root `k4_pos_d6` of the `k = 4` positivity tree, whose statement is `K4Root 6`. -/
theorem k4_root_six : K4Root 6 := Sausage.Small.K4.Rows.k4_pos_d6

/-- **The `k = 4` certificate root at `d = 7`** (Supplement S.11 at `(7,4)`, `rem:box-ineq`): the
root `k4_pos_d7` of the `k = 4` positivity tree, whose statement is `K4Root 7`. -/
theorem k4_root_seven : K4Root 7 := Sausage.Small.K4.Rows.k4_pos_d7

/-- **`lem:small` at the three `k = 4` cells**, both items: for `d ∈ {5, 6, 7}` and an admissible
4-list `Q` in `ℝ^d`, `𝔐(Q) > 0`. From the certificate root at each `d` and `lem:box-ineq`
`it:box-tuple` (`boxTuple_of_four_le`, from `lem:profile-rate` and `lem:Cprime`, both proved:
`Csikos.profile_rate_gram`, `Csikos.cprime_union_gram`).
Paper: `rem:box-ineq`. -/
theorem small_k4 {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) (c : E d) (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hcard : Q.card = 4) : 0 < Mcap d c Q := by
  rcases hd with rfl | rfl | rfl
  · exact small_k4_of_root (by norm_num) (boxTuple_of_four_le (by norm_num)) k4_root_five c Q hQ
      hcard
  · exact small_k4_of_root (by norm_num) (boxTuple_of_four_le (by norm_num)) k4_root_six c Q hQ
      hcard
  · exact small_k4_of_root (by norm_num) (boxTuple_of_four_le (by norm_num)) k4_root_seven c Q hQ
      hcard

/-! ### The cell `(5,5)` -/

/-- **The `(5,5)` certificate root** (Supplement S.12, `cor:five-from-four`): every unit 4-tuple
of `ℝ⁵` whose six pairwise angles lie in the root box
`[203431605571274, 884279719003556] / 2^48 ⊇ [γ₀, π]` has
`𝔑 ≥ 2^-48`, given `lem:layer-box` (the shape `P55Root`). It is the root `p55_root` of the `(5,5)`
box tree with its three inputs supplied: the validity of the rate table (`lem:layer-box`
`it:lb-table`'s hypothesis, the table certificate `tableValid_tab`), `lem:region3` at `d = 5`
(`PsiB_ge_rule3`) and the soundness of the 3-code rate checker (`rate3Sound_rate3Chk`). The root
box is the `k = 4` tree's, so its ends are `k4_root_lo_le_gamma0` and `pi_le_k4_root_hi`. -/
theorem p55_root_five : Small.P55.P55Root 48 203431605571274 884279719003556 1 :=
  Small.P55.Rows.p55_root Small.P55.Tab.tableValid_tab
    (fun e he hinj => Small.P55.PsiB_ge_rule3 (by norm_num) e he hinj)
    (Small.P55.rate3Sound_rate3Chk 48)

/-- **`lem:small` (a) at `(5,5)`**: an admissible 5-list `Q` in `ℝ⁵` with `E_Q` not pointed
(`θ(E_Q) = 0`) has `𝔐(Q) > 0`. From the certificate root `p55_root_five` and `lem:layer-box`
by `cor:five-from-four` (`small55_flat_of_root`). -/
theorem small55_flat (c : E 5) (Q : Finset (E 5)) (hQ : IsAdmissibleList c Q) (hcard : Q.card = 5)
    (hflat : thetaCode (dirs c Q) = 0) : 0 < Mcap 5 c Q :=
  Small.P55.small55_flat_of_root p55_root_five Small.P55.layerBoxPsi_holds Small.P55.xiBox_holds
    k4_root_lo_le_gamma0 pi_le_k4_root_hi (by norm_num) c Q hQ hcard hflat

/-- **`lem:small` (b) at `(5,5)`**: an admissible 5-list `Q` in `ℝ⁵` with `E_Q` pointed
(`θ(E_Q) > 0`) has `𝔐(Q) > 0`. From the certificate root `p55_root_five` and `lem:layer-box`
by `cor:five-from-four` (`small55_pointed_of_root`). -/
theorem small55_pointed (c : E 5) (Q : Finset (E 5)) (hQ : IsAdmissibleList c Q)
    (hcard : Q.card = 5) (hpt : 0 < thetaCode (dirs c Q)) : 0 < Mcap 5 c Q :=
  Small.P55.small55_pointed_of_root p55_root_five Small.P55.layerBoxPsi_holds
    Small.P55.xiBox_holds k4_root_lo_le_gamma0 pi_le_k4_root_hi (by norm_num) c Q hQ hcard hpt

/-! ### `lem:small` over the four cells -/

/-- **`lem:small` (a)** (`it:small-flat`): "Let `(d,k) ∈ {(5,4),(5,5),(6,4),(7,4)}` and let `Q` be
an admissible list in `ℝ^d` with `k` vectors. If `E_Q` is not pointed, then `𝔐(Q) > 0`." Not
pointed is `θ(E_Q) = 0`. The cell hypothesis is `smallCell d k` written out. -/
theorem small_flat_pos {d k : ℕ}
    (hdk : (d = 5 ∧ k = 4) ∨ (d = 5 ∧ k = 5) ∨ (d = 6 ∧ k = 4) ∨ (d = 7 ∧ k = 4)) (c : E d)
    (Q : Finset (E d)) (hQ : IsAdmissibleList c Q) (hcard : Q.card = k)
    (hflat : thetaCode (dirs c Q) = 0) : 0 < Mcap d c Q := by
  rcases hdk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact small_k4 (Or.inl rfl) c Q hQ hcard
  · exact small55_flat c Q hQ hcard hflat
  · exact small_k4 (Or.inr (Or.inl rfl)) c Q hQ hcard
  · exact small_k4 (Or.inr (Or.inr rfl)) c Q hQ hcard

/-- **`lem:small` (b)** (`it:small-pointed`): "If `E_Q` is pointed, then `𝔐(Q) > 0`", on the same
four cells. Pointed is `θ(E_Q) > 0`. -/
theorem small_pointed_pos {d k : ℕ}
    (hdk : (d = 5 ∧ k = 4) ∨ (d = 5 ∧ k = 5) ∨ (d = 6 ∧ k = 4) ∨ (d = 7 ∧ k = 4)) (c : E d)
    (Q : Finset (E d)) (hQ : IsAdmissibleList c Q) (hcard : Q.card = k)
    (hpt : 0 < thetaCode (dirs c Q)) : 0 < Mcap d c Q := by
  rcases hdk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact small_k4 (Or.inl rfl) c Q hQ hcard
  · exact small55_pointed c Q hQ hcard hpt
  · exact small_k4 (Or.inr (Or.inl rfl)) c Q hQ hcard
  · exact small_k4 (Or.inr (Or.inr rfl)) c Q hQ hcard

end Sausage
