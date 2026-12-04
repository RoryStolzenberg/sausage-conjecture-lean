import SausageLean.Small.OneSided
import SausageLean.Small.K4Sound

/-!
# `lem:box-ineq` `it:box-tuple` for the k = 4 box tree

`BoxTuple d`, the hypothesis of the discharged-box soundness lemmas `boxChk_sound` and
`boxChkL_sound`, is `lem:box-ineq` `it:box-tuple` for 4-tuples. `boxTuple_of_four_le` proves it for
`d ≥ 4` from `box_tuple` (at `p = 4`), so the discharged-box lemmas below keep only the node-value
hypothesis `PointLower`.
-/

open Sausage Sausage.Small.OneSided

namespace Sausage.Small.K4

/-- **`lem:box-ineq` `it:box-tuple` for 4-tuples**, `d ≥ 4` (the paper's `1 ≤ p ≤ d` at `p = 4`). -/
theorem boxTuple_of_four_le {d : ℕ} (hd : 4 ≤ d) : BoxTuple d :=
  fun e f he hf hei hfi hle => box_tuple (by omega) (by norm_num) hd e f he hf hei hfi hle

/-- **A discharged box**, `d ≥ 4`: `boxChk_sound` with `lem:box-ineq` supplied. -/
theorem boxChk_sound_of_four_le {p d : ℕ} (hd : 4 ≤ d) (u : Fin 4 → E d) (hu : Orthonormal ℝ u)
    {η floor : Int} {B : Box} {C : Corner} {parts : Six (List Int)}
    {claims : Four (List (Int × Int))} {Wp Wm : List (Int × Int)}
    (hg : gramInside p C.X C.GF = true) (hb : boxChk p d η B C parts claims Wp Wm floor = true)
    (hpt : PointLower p d (cornerOf p u C.X) claims Wp Wm)
    (e : Fin 4 → E d) (he : ∀ i, ‖e i‖ = 1) (hbox : InBox p B (angles e)) :
    (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image e) 2 :=
  boxChk_sound (boxTuple_of_four_le hd) u hu hg hb hpt e he hbox

/-- **A discharged box on flat data**, `d ≥ 4`: `boxChkL_sound` with `lem:box-ineq` supplied. -/
theorem boxChkL_sound_of_four_le {p d : ℕ} (hd : 4 ≤ d) (u : Fin 4 → E d)
    (hu : Orthonormal ℝ u) {η floor : Int} {box geo : List Int}
    {c0 c1 c2 c3 Wp Wm : List (Int × Int)}
    (hg : gramInsideL p geo = true) (hb : boxChkL p d η box geo c0 c1 c2 c3 Wp Wm floor = true)
    (hpt : ∀ C parts, decodeGeo geo = some (C, parts) →
      PointLower p d (cornerOf p u C.X) ⟨c0, c1, c2, c3⟩ Wp Wm) :
    ∀ B, Box.ofList box = some B → ∀ e : Fin 4 → E d, (∀ i, ‖e i‖ = 1) →
      InBox p B (angles e) → (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image e) 2 :=
  boxChkL_sound (boxTuple_of_four_le hd) u hu hg hb hpt

end Sausage.Small.K4
