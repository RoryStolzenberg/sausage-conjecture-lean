import SausageLean.Trk.HoldsDef
import SausageLean.Trk.CoverDef

/-!
# One part of the module-mode assembly (`lem:d5-cert`, `ssec:bnb`)

`PartOK X l`: every leaf of `l` holds, and the boxes of `l` lying inside `X` cover `X`
(`coverCheckL`). The generated part modules (`lean/cert-gen-trk2/mod/cover/`) prove one each; the
top module lists them (`parts_cons`) and `Trk/Cover.lean`'s `hcover_of_parts` / `hall_of_parts`
turn the list into `near_part_nonneg_five_of_certs`'s hypotheses. Imports only the checker.
Lane `leantrk2`, 2026-10-07.
-/

namespace Sausage.Trk

open Sausage.Cert.Trk

/-- A part: its leaves hold, and those of its leaves' boxes inside `X` cover `X`. -/
def PartOK (X : Box) (l : List LeafCert) : Prop :=
  (∀ L ∈ l, L.Holds) ∧ coverCheckL 64 X ((l.map LeafCert.box).filter fun B => B.subset X) = true

theorem parts_nil : ∀ p ∈ ([] : List (Box × List LeafCert)), PartOK p.1 p.2 := fun _ h => nomatch h

theorem parts_cons {X : Box} {l : List LeafCert} {ps : List (Box × List LeafCert)}
    (h : PartOK X l) (t : ∀ p ∈ ps, PartOK p.1 p.2) : ∀ p ∈ (X, l) :: ps, PartOK p.1 p.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | h'
  · exact h
  · exact t p h'

end Sausage.Trk
