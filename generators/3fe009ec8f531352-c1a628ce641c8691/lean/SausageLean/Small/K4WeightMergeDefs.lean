/-!
# Merging master cell weights onto a box's grid: kernel checkers (definitions only)

The k = 4 master weights enclose `∫ max(w_d, 0)` and `∫ min(w_d, 0)` on each cell `[τ_m, τ_{m+1}]`
of the master grid (`τ_m = μ_m/√(1 + μ_m²)` from the master nodes `M`, `τ = 1` from index
`M.length` on). A discharged box reads its node values on a coarser grid `mus` whose nodes are
master nodes, so each box cell `[τ_{idx a}, τ_{idx (a+1)}]` is a union of consecutive master cells,
and a lower end of its weight is the sum of the master lower ends. This is sound for both parts
because each master cell's split of `w_d` into `max(w_d, 0)` and `min(w_d, 0)` is pointwise.

The box ships `idx`, one master index per box node plus one for the end of the last box cell:
* `mergeGridOk M mus idx`: `idx` has `mus.length + 1` entries, `mus[a] = M[idx[a]]` for every box
  node, and the last entry is `M.length` (the last box cell ends at `τ = 1` exactly when the last
  master cell does). It does not ask `idx[0] = 0` or `μ₀ = 0`: the box's node checks certify
  `μ₀ = 0`, and the merge is sound from any start.
* `mergeLoOk WM W idx`: `W` has one entry per box cell, `idx` is non-decreasing, and each
  `W[a].1` is at most the sum of `WM[m].1` over `m ∈ [idx a, idx (a+1))`. A master index without
  an entry refuses (`sumLo` returns `none`); nothing is read by default.

Only the lower ends `.1` of the merged pairs are checked; the box's point value reads no other.
The soundness lemmas are in `SausageLean.Small.K4WeightMerge`.
-/

namespace Sausage.Small.K4

/-- **The box grid is a sub-grid of the master grid** `M`: `mus[a] = M[idx[a]]` for every box node,
and `idx` ends with `M.length`. -/
def mergeGridOk (M : List Int) : List Int → List Nat → Bool
  | [], [i] => i == M.length
  | m :: mus, i :: i' :: idx => M[i]? == some m && mergeGridOk M mus (i' :: idx)
  | _, _ => false

/-- The sum of the lower ends `W[i].1 + … + W[i + k − 1].1`; `none` if an index has no entry. -/
def sumLo (W : List (Int × Int)) (i : Nat) : Nat → Option Int
  | 0 => some 0
  | k + 1 =>
    match W[i]?, sumLo W (i + 1) k with
    | some c, some s => some (c.1 + s)
    | _, _ => none

/-- **The merged lower ends**: box cell `a` spans the master cells `idx a, …, idx (a+1) − 1`, and
`W[a].1` is at most the sum of their lower ends `WM[m].1`. -/
def mergeLoOk (WM : List (Int × Int)) : List (Int × Int) → List Nat → Bool
  | [], [_] => true
  | c :: W, i :: i' :: idx =>
    decide (i ≤ i') &&
      (match sumLo WM i (i' - i) with
       | some s => decide (c.1 ≤ s)
       | none => false) &&
      mergeLoOk WM W (i' :: idx)
  | _, _ => false

end Sausage.Small.K4
