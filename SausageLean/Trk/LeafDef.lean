import SausageLean.Cert.TrkLeaf

/-!
# Leaf certificates: the data structure and the non-degeneracy check (`lean/TRK-PLAN.md` §2)

`LeafCert` and `leafSane` live here, importing only the checker (`Cert/TrkLeaf.lean`, no Mathlib),
so that the generated `leafSane` pass files (`lean/cert-gen-trk2/`) load as light as the run's own
files do. `Trk/Leaf.lean` re-exports them with `LeafCert.Holds` and the rest; see its docstring
for what `leafSane` is for. Lane `leantrk2`, 2026-10-07.
-/

namespace Sausage.Trk

open Sausage.Cert.Trk

/-- One leaf of the run. -/
structure LeafCert where
  box : Box
  st : Nat
  n : Nat
  route : Bool
  Ss : List Int
  Qs : List Int

/-- The non-degeneracy check (`Trk/Leaf.lean`'s module docstring says why it is needed). -/
def leafSane (L : LeafCert) : Bool :=
  twoPow 48 ≤ L.box.l.lo &&
  (match radii 48 L.box (DI.mul 48 L.box.l L.box.l) with
    | none => false
    | some ts => ts.length == 4 && ts.all fun r => twoPow 24 ≤ r.lo) &&
  L.Qs.all fun Q => twoPow 24 ≤ Q

end Sausage.Trk
