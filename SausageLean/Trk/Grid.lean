import SausageLean.Trk.Freudenthal
import SausageLean.Trk.HoldsDef

/-!
# The literal grids of `Cert/TrkGrid.lean` are `kuhnCells n` (`lem:d5-cert`)

`vertsN` lists the integer `b`-vectors in first-appearance order and `cellsN` the cells as
4-tuples of indices into it (both GENERATED from `build_grid`); dereferencing the indices gives
exactly `kuhnCells n`, the Lean re-enumeration of `build_grid`, in the same order — decided by
the kernel. Also the counts `n³` (the Python `assert`) and the vertex ranges. Lane `leantrk`,
2026-10-07.
-/

namespace Sausage.Trk

open Sausage.Cert.Trk

/-- The dereferenced cells: each index replaced by its `b`-vector. -/
def derefCells (n : ℕ) : List (List (List ℕ)) :=
  (cellsOf n).map (List.map fun i => (vertsOf n).getD i [])

theorem derefCells_four : derefCells 4 = kuhnCells 4 := by decide +kernel

theorem derefCells_eight : derefCells 8 = kuhnCells 8 := by decide +kernel

theorem derefCells_sixteen : derefCells 16 = kuhnCells 16 := by decide +kernel

theorem derefCells_eq {n : ℕ} (hn : n = 4 ∨ n = 8 ∨ n = 16) : derefCells n = kuhnCells n := by
  rcases hn with rfl | rfl | rfl
  exacts [derefCells_four, derefCells_eight, derefCells_sixteen]

theorem length_cells_four : cells4.length = 64 := by decide +kernel
theorem length_cells_eight : cells8.length = 512 := by decide +kernel
theorem length_cells_sixteen : cells16.length = 4096 := by decide +kernel

theorem length_cellsOf {n : ℕ} (hn : n = 4 ∨ n = 8 ∨ n = 16) : (cellsOf n).length = n * n * n := by
  rcases hn with rfl | rfl | rfl
  exacts [length_cells_four, length_cells_eight, length_cells_sixteen]

end Sausage.Trk
