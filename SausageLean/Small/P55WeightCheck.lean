import SausageLean.Small.K4WeightCheck

/-!
# Cell weights of a layer weight family: a generic kernel checker (definitions only)

The point values of `𝔑` and `Ξ` (`Small/P55NodeDefs.lean`, `Small/P55XiDefs.lean`) need, per
cell `[τ_a, τ_{a+1}]` of a `t`-grid, lower ends of `∫ max(w, 0)` and `∫ min(w, 0)` for each layer
weight `w` of the functional. This is `Small/K4WeightCheck.lean`'s checker with the weight
abstracted: a family is given by three interval evaluators (`WFamDI`),

* `sg`: an enclosure of a function `g` with the sign of `w` (for the sign checks of the pieces
  of kinds `0`, `1`; `w = g · h` with `h ≥ 0`, e.g. the lifted kernel without its density);
* `val`: an enclosure of `w` itself (for the bound of a piece of kind `2`);
* `prim`: an enclosure of an antiderivative `P` of `w` at a point (`∫_u^v w = P v − P u`);

each valid for arguments in `[0, 1]` when its bit is `true`. The soundness theorem
(`Small/P55WeightSound.lean`) takes the semantics of the three evaluators as hypotheses, so one
proof serves every family; a family's own module proves them from its closed forms.

**Grid, pieces, data.** As in `K4WeightCheck`: nodes `τ_a = μ_a/√(1 + μ_a²)` from dyadic
`μ_a ≥ 0` (`tauDI`), `τ_n = 1`; a cell is cut at dyadic points into pieces of kind `0`
(`w ≤ 0`), `1` (`w ≥ 0`) or `2` (`|w| ≤ bound`), each with its sign-check subdivision; the plan is
one flat `Int` list (`decodeCells`). **TESTED INEQUALITY, IN WORDS:** a cell passes when the
computed enclosure of each of its two integrals lies INSIDE the shipped pair.
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-- The interval evaluators of a weight family (see the module header). -/
structure WFamDI where
  sg : DI → DI × Bool
  val : DI → DI × Bool
  prim : DI → DI × Bool

/-- The sign check of one piece on one sub-interval `T`. -/
def famSignOk (F : WFamDI) (pc : WPiece) (T : DI) : Bool :=
  if pc.kind == 0 then
    let l := F.sg T
    l.2 && ile l.1.hi 0
  else if pc.kind == 1 then
    let l := F.sg T
    l.2 && ile 0 l.1.lo
  else
    let w := F.val T
    w.2 && ile (isub 0 pc.bound) w.1.lo && ile w.1.hi pc.bound

/-- A piece from `Xa` to `Xb`: the ends are ordered, inside `[0, 1]`, and the sign check passes on
the subdivision of `[Xa.lo, Xb.hi]`. -/
def famPieceOk (p : Nat) (F : WFamDI) (Xa Xb : DI) (pc : WPiece) : Bool :=
  ile 0 Xa.lo && ile Xb.hi (twoPow p) && ile Xa.hi Xb.lo &&
    subsOk (famSignOk F pc) Xa.lo pc.subs Xb.hi

/-- The pieces of a cell from `Xa` (antiderivative `Pa`) to the cell's end `Xb` (`Pb`), cut at the
dyadic points `cuts`: the sums of the contributions (`K4.contrib`), or `none` if a check fails. -/
def famCellGo (p : Nat) (F : WFamDI) (Xb Pb : DI) :
    DI → DI → List WPiece → List Int → Option (DI × DI)
  | Xa, Pa, [pc], [] => if famPieceOk p F Xa Xb pc then some (contrib p pc Xa Xb Pa Pb) else none
  | Xa, Pa, pc :: pcs, c :: cs =>
    let Xc : DI := ⟨c, c⟩
    let Pc := F.prim Xc
    if Pc.2 && famPieceOk p F Xa Xc pc then
      match famCellGo p F Xb Pb Xc Pc.1 pcs cs with
      | some (aP, aM) =>
        let cc := contrib p pc Xa Xc Pa Pc.1
        some (add cc.1 aP, add cc.2 aM)
      | none => none
    else none
  | _, _, _, _ => none

/-- One cell `[Ta, Tb]` against its shipped pairs `wp` (the `max` part) and `wm` (the `min` part). -/
def famCellChk (p : Nat) (F : WFamDI) (Ta Tb : DI) (plan : List WPiece × List Int)
    (wp wm : Int × Int) : Bool :=
  let Pa := F.prim Ta
  let Pb := F.prim Tb
  Pa.2 && Pb.2 &&
    match famCellGo p F Tb Pb.1 Ta Pa.1 plan.1 plan.2 with
    | some (aP, aM) => ile wp.1 aP.lo && ile aP.hi wp.2 && ile wm.1 aM.lo && ile aM.hi wm.2
    | none => false

/-- The cells of the grid in order: cell `a` runs from node `a` to node `a + 1`, the last one to
`1`; the four lists in lockstep. -/
def famGridGo (p : Nat) (F : WFamDI) :
    List Int → List (List WPiece × List Int) → List (Int × Int) → List (Int × Int) → Bool
  | [], [], [], [] => true
  | μ :: rest, c :: cs, wp :: wps, wm :: wms =>
    let A := tauDI p μ
    let B : DI × Bool := match rest with
      | [] => (ofInt p 1, true)
      | μ' :: _ => tauDI p μ'
    A.2 && B.2 && famCellChk p F A.1 B.1 c wp wm && famGridGo p F rest cs wps wms
  | _, _, _, _ => false

/-- **The cell-weight check of a family**: grid nodes `mus` (scale `2^p`), the flat cell plans, and
the shipped pairs `Wp` (enclosing `∫ max(w, 0)` per cell) and `Wm` (`∫ min(w, 0)`). -/
def famWeightChk (p : Nat) (F : WFamDI) (mus plans : List Int) (Wp Wm : List (Int × Int)) : Bool :=
  match decodeCells mus.length plans with
  | none => false
  | some cells => famGridGo p F mus cells Wp Wm

end Sausage.Small.P55
