import SausageLean.Small.Frozen
import SausageLean.AllD.DPDefs

/-!
# `lem:dp-bounds` at `d ≤ 7`: from the group values of `tab:dp-bounds` to the uniform floor

A certificate row of `lem:dp-bounds` at `d ≤ 7` may state its bound against the group value
`epsDP d k` of `tab:dp-bounds` (`Small/Frozen.lean`) rather than against the uniform floor
`2.6·10⁻⁴` (`AllD.epsDPfloor`) that the lemma claims. `dp_floor_of_group` converts the first into
the second. The statements `AllD.dp_bounds_main` and `AllD.dp_bounds_five` are in
`AllD/DPSmall.lean`; the dispatch modules that prove them from the rows import this file and not
that one, so that `AllD/DPSmall.lean` can import the dispatch. Nothing here is a `sorry`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.AllD

/-- Every group value of `tab:dp-bounds` at `d ≤ 7` is at least the uniform floor:
`2.6·10⁻⁴ ≤ epsDP d k` on the rows of both items. -/
theorem epsDPfloor_le_epsDP {d k : ℕ} (h : dpPair d k ∨ (d = 5 ∧ 6 ≤ k ∧ k ≤ 11)) :
    epsDPfloor ≤ epsDP d k := by
  have := epsDP_ge d k h
  unfold epsDPfloor
  linarith

/-- **Monotonicity in `ε`**: a bound `(1 + ε) T_d ≤ I` with `ε` at least the floor gives the bound
with the floor, since `T_d > 0`. -/
theorem floor_bound_of_ge {d : ℕ} {ε I : ℝ} (hε : epsDPfloor ≤ ε) (h : (1 + ε) * T d ≤ I) :
    (1 + epsDPfloor) * T d ≤ I :=
  (mul_le_mul_of_nonneg_right (by linarith) (T_pos d).le).trans h

/-- A bound certified against the group value `epsDP d k` of a pair of either item is a bound
against the uniform floor. This is how a certificate row stated against `tab:dp-bounds`
discharges `AllD.dp_bounds_main` or `AllD.dp_bounds_five`. -/
theorem dp_floor_of_group {d k : ℕ} (hdk : dpPair d k ∨ (d = 5 ∧ 6 ≤ k ∧ k ≤ 11)) {I : ℝ}
    (h : (1 + epsDP d k) * T d ≤ I) : (1 + epsDPfloor) * T d ≤ I :=
  floor_bound_of_ge (epsDPfloor_le_epsDP hdk) h

end Sausage.AllD
