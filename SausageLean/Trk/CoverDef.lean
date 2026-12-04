import SausageLean.Cert.TrkLeaf

/-!
# Coverage: the checker `coverCheck` and the domain box (`lem:d5-cert`, `ssec:bnb`)

The definitions only, importing only the checker (`Cert/TrkLeaf.lean`, no Mathlib), so that the
generated cover pass files (`lean/cert-gen-trk2/`) load light; `Trk/Cover.lean` has the module
docstring (what `coverCheck` does) and the soundness theorems. Lane `leantrk2`, 2026-10-07.
-/

open Sausage.Cert.Trk

namespace Sausage.Trk

/-- The `d`-th interval of a box: `0` is `ℓ`, `1..6` the Gram entries. -/
def _root_.Sausage.Cert.Trk.Box.coord (b : Box) (d : Nat) : DI :=
  if d = 0 then b.l else b.g.getD (d - 1) ⟨0, 0⟩

/-- `X ⊆ Y` coordinatewise (as closed boxes). -/
def _root_.Sausage.Cert.Trk.Box.subset (X Y : Box) : Bool :=
  (List.range 7).all fun d => ile (Y.coord d).lo (X.coord d).lo && ile (X.coord d).hi (Y.coord d).hi

/-- Replace the `d`-th interval. -/
def _root_.Sausage.Cert.Trk.Box.setCoord (X : Box) (d : Nat) (I : DI) : Box :=
  if d = 0 then ⟨I, X.g⟩ else ⟨X.l, X.g.set (d - 1) I⟩

/-- The coverage checker (see the module docstring). -/
def coverCheck : Nat → Box → List Box → Bool
  | 0, _, _ => false
  | fuel + 1, X, S =>
    if S.any fun L => X.subset L then true else
    (List.range 7).any fun d =>
      let I := X.coord d
      let m := (I.lo + I.hi) / 2
      if S.any fun L => !ile (L.coord d).hi (m + 2) && !ile (m - 2) (L.coord d).lo then false else
      let Sl := S.filter fun L => ile (L.coord d).hi (m + 2)
      let Sr := S.filter fun L => ile (m - 2) (L.coord d).lo
      match Sl, Sr with
      | [], _ => false
      | _, [] => false
      | L0 :: Sl', R0 :: Sr' =>
        let hs := Sl'.foldl (fun a L => imax a (L.coord d).hi) (L0.coord d).hi
        let ls := Sr'.foldl (fun a L => imin a (L.coord d).lo) (R0.coord d).lo
        if !(ile ls hs && !ile hs I.lo && !ile I.hi hs && !ile ls I.lo && !ile I.hi ls) then false
        else
          coverCheck fuel (X.setCoord d ⟨I.lo, hs⟩) Sl &&
          coverCheck fuel (X.setCoord d ⟨ls, I.hi⟩) Sr

/-- Whether `coverCheck`'s split of `S` at coordinate `d` is admissible at `X` (no straddling box,
both sides non-empty, the snapped endpoints strictly inside `X`'s interval and `ls ≤ hs`). -/
def splitOK (X : Box) (S : List Box) (d : Nat) : Bool :=
  let I := X.coord d
  let m := (I.lo + I.hi) / 2
  if S.any fun L => !ile (L.coord d).hi (m + 2) && !ile (m - 2) (L.coord d).lo then false else
  match S.filter (fun L => ile (L.coord d).hi (m + 2)),
      S.filter (fun L => ile (m - 2) (L.coord d).lo) with
  | [], _ => false
  | _, [] => false
  | L0 :: Sl', R0 :: Sr' =>
    let hs := Sl'.foldl (fun a L => imax a (L.coord d).hi) (L0.coord d).hi
    let ls := Sr'.foldl (fun a L => imin a (L.coord d).lo) (R0.coord d).lo
    ile ls hs && !ile hs I.lo && !ile I.hi hs && !ile ls I.lo && !ile I.hi ls

/-- `coverCheck` WITHOUT BACKTRACKING: the split coordinate is the first `d` with `splitOK`, and
the node fails if that split's children fail. Same splits as `coverCheck` wherever the first
admissible split succeeds; but a failing node costs one split instead of up to seven nested
retries — `coverCheck` on a leaf list with one box removed ran out to 36 GB before it was
stopped, so the kernel pass uses this one (`coverCheckNB_sound`). -/
def coverCheckNB : Nat → Box → List Box → Bool
  | 0, _, _ => false
  | fuel + 1, X, S =>
    if S.any fun L => X.subset L then true else
    match (List.range 7).find? (splitOK X S) with
    | none => false
    | some d =>
      let I := X.coord d
      let m := (I.lo + I.hi) / 2
      if S.any fun L => !ile (L.coord d).hi (m + 2) && !ile (m - 2) (L.coord d).lo then false else
      let Sl := S.filter fun L => ile (L.coord d).hi (m + 2)
      let Sr := S.filter fun L => ile (m - 2) (L.coord d).lo
      match Sl, Sr with
      | [], _ => false
      | _, [] => false
      | L0 :: Sl', R0 :: Sr' =>
        let hs := Sl'.foldl (fun a L => imax a (L.coord d).hi) (L0.coord d).hi
        let ls := Sr'.foldl (fun a L => imin a (L.coord d).lo) (R0.coord d).lo
        if !(ile ls hs && !ile hs I.lo && !ile I.hi hs && !ile ls I.lo && !ile I.hi ls) then false
        else
          coverCheckNB fuel (X.setCoord d ⟨I.lo, hs⟩) Sl &&
          coverCheckNB fuel (X.setCoord d ⟨ls, I.hi⟩) Sr

/-- The parameter domain `ℓ ∈ [1, 1.134] × g ∈ [0, 1]⁶` at scale `2⁴⁸`. -/
def domainBox : Box :=
  ⟨⟨twoPow 48, cdiv (1134 * twoPow 48) 1000⟩, List.replicate 6 ⟨0, twoPow 48⟩⟩

/-- `coverCheckNB` with the six-Gram-interval shape of `X` and of every box of `S` checked too, so
that a kernel `decide` of it needs no side conditions (`coverCheckL_sound`). -/
def coverCheckL (fuel : Nat) (X : Box) (S : List Box) : Bool :=
  X.g.length == 6 && S.all (fun L => L.g.length == 6) && coverCheckNB fuel X S

end Sausage.Trk
