import SausageLean.Trk.LeafDef

/-!
# `LeafCert.Holds` and the grids it names, without Mathlib (`lean/TRK-PLAN.md` §2, §5)

`cellsOf`/`vertsOf` (the literal grids of `Cert/TrkGrid.lean` by `n`), the chunking, and
`LeafCert.Holds` — the conjunction of what the run's generated files prove for one leaf plus
`leafSane` — moved here from `Trk/Grid.lean` and `Trk/Leaf.lean` (names unchanged) so that the
generated per-file glue modules (`lean/cert-gen-trk2/`), which prove `Holds` for every leaf of one
run file, import only the checker. `holds_nil`/`holds_cons` are the combinators that glue uses.
Lane `leantrk2`, 2026-10-07.
-/

namespace Sausage.Trk

open Sausage.Cert.Trk

/-- The cells of `TrkGrid` for `n ∈ {4, 8, 16}` (junk `[]` otherwise), as vertex-index lists. -/
def cellsOf (n : Nat) : List (List Nat) :=
  match n with
  | 4 => cells4
  | 8 => cells8
  | 16 => cells16
  | _ => []

/-- The vertices of `TrkGrid` for `n ∈ {4, 8, 16}` (junk `[]` otherwise). -/
def vertsOf (n : Nat) : List (List Nat) :=
  match n with
  | 4 => verts4
  | 8 => verts8
  | 16 => verts16
  | _ => []

/-- The number of `128`-cell chunks of the `n³` cells (`1, 4, 32` for `n = 4, 8, 16`). -/
def numChunks (n : Nat) : Nat := (n * n * n + 127) / 128

/-- The `i`-th chunk of cells (`TrkGen.chunksOf n 128`). -/
def chunkCells (n i : Nat) : List (List Nat) :=
  ((cellsOf n).drop (i * 128)).take (min 128 (n * n * n - i * 128))

/-- **The hypothesis a leaf's run theorems discharge.** -/
def LeafCert.Holds (L : LeafCert) : Prop :=
  (L.st = 3 ∧ gramInfeasible 48 L.box = true) ∨
  (L.st = 1 ∧ (L.n = 4 ∨ L.n = 8 ∨ L.n = 16) ∧ L.Ss.length = numChunks L.n ∧
    L.Qs.length = numChunks L.n ∧ leafSane L = true ∧
    (∀ i, i < numChunks L.n →
      chunkCheck 48 L.n (vertsOf L.n) (chunkCells L.n i) L.box L.route (Tv 48)
        (L.Ss.getD i 0) (L.Qs.getD i 0) = true) ∧
    leafFinal 48 (L.n * L.n * L.n) (vertsOf L.n) L.box L.route (Tv 48) L.Ss L.Qs = true)

/-- The empty leaf list holds. -/
theorem holds_nil : ∀ L ∈ ([] : List LeafCert), L.Holds := fun _ h => nomatch h

/-- Consing a holding leaf onto a holding list. -/
theorem holds_cons {L : LeafCert} {l : List LeafCert} (h : L.Holds) (t : ∀ L' ∈ l, L'.Holds) :
    ∀ L' ∈ L :: l, L'.Holds := by
  intro L' hL'
  rcases List.mem_cons.1 hL' with rfl | h'
  · exact h
  · exact t L' h'

/-- Appending two holding lists. -/
theorem holds_append {l₁ l₂ : List LeafCert} (h₁ : ∀ L ∈ l₁, L.Holds) (h₂ : ∀ L ∈ l₂, L.Holds) :
    ∀ L ∈ l₁ ++ l₂, L.Holds := by
  intro L hL
  rcases List.mem_append.1 hL with h | h
  · exact h₁ L h
  · exact h₂ L h

/-- `∀ i < 0` is vacuous (the start of a leaf's chunk chain). -/
theorem forall_lt_zero {P : Nat → Prop} : ∀ i < 0, P i := fun _ h => absurd h (Nat.not_lt_zero _)

/-- Extending `∀ i < k` by the case `k`. -/
theorem forall_lt_succ {P : Nat → Prop} {k : Nat} (h : ∀ i < k, P i) (hk : P k) :
    ∀ i < k + 1, P i := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
  · exact h i h'
  · exact hk

end Sausage.Trk
