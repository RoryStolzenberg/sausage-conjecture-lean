import SausageLean.Assembly
import cover.Top

/-!
# The sausage conjecture: statement

The statement of L. Fejes Tóth's sausage conjecture in dimensions d ≥ 5 (`thm:main`), against
Mathlib. The objects are in `SausageLean.Basic`; the cell identity and Step 0 are in
`SausageLean.Cells`.

The two statements below are the fixed point of the whole blueprint: their MEANING must not
change (brief `20261006-1700-leanbp`). Since M2 (lane `leanm2`, 2026-10-06) they are PROVED from
`Assembly.lean`'s dispatch, and they rest on no `sorry`: `Small/Check.lean` checks at every build
that the only axioms on their path (and on that of `thm:local`) are `propext`,
`Classical.choice` and `Quot.sound`.

The near part at `d = 5` (`thm:ball` at `d = 5`) enters here, as the argument
`Trk.near_part_nonneg_five_proof` of the assembled theorems: the `d = 5` certificate
(`lem:d5-cert`, Supplement S.1) through Rogers' flag dissection.
-/

open MeasureTheory Metric Set

noncomputable section

namespace Sausage

/-- **The sausage conjecture for `d ≥ 5`** (`thm:main`, the inequality).
MODELLING: volume is compared in `ℝ` via `Measure.real`; `volume_hullBody_lt_top` shows this
loses nothing.
Paper: `thm:main`. -/
theorem sausage_inequality {d : ℕ} (hd : 5 ≤ d) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    sausageBound d C.card ≤ volume.real (hullBody C) :=
  sausage_inequality_aux @Trk.near_part_nonneg_five_proof hd C hC hn

/-- **The equality clause** (`thm:main`, the equality case): equality iff the centres are
collinear and consecutively touching.
Paper: `thm:main`. -/
theorem sausage_equality_iff {d : ℕ} (hd : 5 ≤ d) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C :=
  sausage_equality_iff_aux @Trk.near_part_nonneg_five_proof hd C hC hn

end Sausage
