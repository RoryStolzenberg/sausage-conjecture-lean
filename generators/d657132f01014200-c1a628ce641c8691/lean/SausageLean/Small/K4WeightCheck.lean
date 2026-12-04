import SausageLean.Small.K4Check

/-!
# The k = 4 master cell weights: kernel checkers (definitions only)

The k = 4 point value is `𝔐(F, 2) = Σ_i ∫_0^1 w_d S_i` (`Mnear_two_eq_slices`), and its certified
lower end needs, on each cell `[τ_a, τ_{a+1}]` of a `t`-grid, lower ends of `∫ max(w_d, 0)` and of
`∫ min(w_d, 0)` (`pointLower_of_slices`). For `d ∈ {5, 6, 7}` both the weight `w_d = wK4 d` and its
antiderivative are elementary (`liftPsi_eq_gK4`, `integral_wK4_eq`), so this file evaluates them in
dyadic interval arithmetic and checks shipped enclosures of the cell weights. The soundness lemmas
are in `SausageLean.Small.K4WeightSound`.

**Grid.** Nodes `τ_a = μ_a/√(1 + μ_a²)` from dyadic `μ_a ≥ 0` (`tauDI`), `a < n`, and `τ_n = 1`.

**A cell** is cut at dyadic points `c_1 < … < c_{m−1}` into `m` pieces, each of one KIND:
* `0`: `w_d ≤ 0` on the piece; it adds `∫ w_d` to the `min` part and `0` to the `max` part;
* `1`: `w_d ≥ 0`; it adds `∫ w_d` to the `max` part and `0` to the `min` part;
* any other: `|w_d| ≤ M` (the piece's `bound`); it adds `[0, M·len]` to the `max` part and
  `[−M·len, 0]` to the `min` part. This kind encloses the sign change of `w_d`, and the end `t = 1`
  at `d = 5`, where `w_5` vanishes to first order.

`∫ w_d` over a piece is `wPrim d` at its right end minus at its left end (`wPrimDI`, a point
evaluation with `arccos` by `acosFastPt`). The sign of a piece is checked on a subdivision of it
(the piece's `subs`), by the interval evaluation `liftDI` of `Φ̃_d = K_d G_d − 2` (or `wDI` of `w_d`
for kind `≥ 2`) on each sub-interval. A cell passes when every check passes and the sums enclose
inside the shipped pairs: `Wp.lo ≤ max-sum.lo`, `max-sum.hi ≤ Wp.hi`, and likewise for `Wm`.

**Data.** Per cell, a flat `Int` run: `m`, then per piece `kind, bound, ns, s_1 … s_ns`, then the
`m − 1` cuts; the cells follow one another and the list is consumed exactly (`decodeCells`).
Everything is at scale `2^p`; `sl` is `acosFastPt`'s slack exponent. Every guard failure returns
`false`.
-/

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Fast

/-! ## Interval evaluators -/

/-- `√2/2` as `√(1/2)`. -/
def halfRt2 (p : Nat) : DI := sqrtNN p (ofRat p 1 2)

/-- `t²`. -/
def sqI (p : Nat) (T : DI) : DI := mul p T T

/-- `r = √(1 − t²)`. -/
def rootR (p : Nat) (T : DI) : DI := sqrtNN p (sub (ofInt p 1) (sqI p T))

/-- `q = √(2t² − 1)`. -/
def rootQ (p : Nat) (T : DI) : DI := sqrtNN p (sub (add (sqI p T) (sqI p T)) (ofInt p 1))

/-- `2/π`; sound when `(piI p).lo > 0`, which every caller checks. -/
def twoPiInv (p : Nat) : DI := divPos p (ofInt p 2) (piI p)

/-- `π/2`. -/
def halfPi (p : Nat) : DI := halve (piI p) 1

/-- A polynomial in Horner form, coefficients from the highest degree down. -/
def hornerI (p : Nat) (X : DI) (cs : List Int) : DI :=
  cs.foldl (fun acc c => add (mul p acc X) (ofInt p c)) (ofInt p 0)

/-- `G_d = 1/(1 − t²)²` (below `√2/2`), guarded on a positive divisor. -/
def gLowDI (p : Nat) (T : DI) : DI × Bool :=
  let D := DI.pow p (sub (ofInt p 1) (sqI p T)) 2
  (divPos p (ofInt p 1) D, ile 1 D.lo)

/-- `G_d` above `√2/2` (`gHigh`), in Horner form in `x = t²`, guarded on a positive divisor;
`false` at every `d ∉ {5, 6, 7}`. -/
def gHighDI (p d : Nat) (T : DI) : DI × Bool :=
  let X := sqI p T
  let Q := rootQ p T
  if d == 5 then
    let N := hornerI p X [-4, 52, -42, 9]
    let T5 := mul p (ofInt p 2) (DI.pow p T 5)
    let D := mul p T5 (add T5 (mul p (sub (ofInt p 3) X) (DI.pow p Q 3)))
    (divPos p N D, ile 1 D.lo)
  else if d == 6 then
    let D := DI.pow p T 6
    (divPos p (sub (mul p (ofInt p 5) X) (ofInt p 2)) D, ile 1 D.lo)
  else if d == 7 then
    let N := hornerI p X [-284, 1112, -1412, 824, -230, 25]
    let T7 := mul p (ofInt p 2) (DI.pow p T 7)
    let D := mul p T7 (add T7 (mul p (hornerI p X [-12, 32, -23, 5]) Q))
    (divPos p N D, ile 1 D.lo)
  else (⟨0, 0⟩, false)

/-- `G_d = gK4 d` on an interval `T`: the branch it lies in, or the hull of both branches when `T`
contains `√2/2`. -/
def gK4DI (p d : Nat) (T : DI) : DI × Bool :=
  let S := halfRt2 p
  if ile T.hi S.lo then gLowDI p T
  else if ile S.hi T.lo then gHighDI p d T
  else
    let a := gLowDI p ⟨T.lo, S.hi⟩
    let b := gHighDI p d ⟨S.lo, T.hi⟩
    (hull a.1 b.1, a.2 && b.2)

/-- `Φ̃_d = K_d G_d − 2` on `T`, with `K` an enclosure of `K_d`. -/
def liftDI (p d : Nat) (K T : DI) : DI × Bool :=
  let g := gK4DI p d T
  (sub (mul p K g.1) (ofInt p 2), g.2)

/-- `w_d = Φ̃_d · (2/π) √(1 − t²)` on `T`. -/
def wDI (p d : Nat) (K T : DI) : DI × Bool :=
  let l := liftDI p d K T
  (mul p l.1 (mul p (twoPiInv p) (rootR p T)), l.2 && ile 1 (piI p).lo)

/-- `H_d = t/√(1 − t²)` below `√2/2`. -/
def hLowDI (p : Nat) (U : DI) : DI × Bool :=
  let R := rootR p U
  (divPos p U R, ile 1 R.lo)

/-- `arcsin(q/t)` for `t ∈ [√2/2, 1]`: `π/2 − arccos(q/t)` when `q ≤ r` (argument at most `√2/2`),
else `arccos(r/t)` (equal there, `(q/t)² + (r/t)² = 1`); `arccos` is well conditioned in both. -/
def thetaDI (p sl : Nat) (U : DI) : DI × Bool :=
  let Q := rootQ p U
  let R := rootR p U
  if ile Q.hi R.lo then
    let a := acosFastPt p sl (divPos p Q U)
    (sub (halfPi p) a.1, ile 1 U.lo && a.2)
  else
    let a := acosFastPt p sl (divPos p R U)
    (a.1, ile 1 U.lo && a.2)

/-- `H_d` above `√2/2` (`hHigh`), guarded on its divisors and `arccos`; `false` at every
`d ∉ {5, 6, 7}`. -/
def hHighDI (p sl d : Nat) (U : DI) : DI × Bool :=
  let X := sqI p U
  let Q := rootQ p U
  let R := rootR p U
  let th := thetaDI p sl U
  let UQ := add U Q
  if d == 5 then
    let U4 := mul p (ofInt p 16) (DI.pow p U 4)
    let A := divPos p R UQ
    let B := divPos p (mul p (mul p Q R) (sub (mul p (ofInt p 13) X) (ofInt p 6))) U4
    (add (add A B) (mul p (ofRat p 15 16) th.1), ile 1 UQ.lo && ile 1 U4.lo && th.2)
  else if d == 6 then
    let U5 := mul p (ofInt p 5) (DI.pow p U 5)
    (sub (ofRat p 8 5) (divPos p (mul p (DI.pow p R 3) (sub (mul p (ofInt p 7) X) (ofInt p 2))) U5),
      ile 1 U5.lo)
  else if d == 7 then
    let U6 := mul p (ofInt p 96) (DI.pow p U 6)
    let A := divPos p R UQ
    let B := divPos p (mul p (mul p Q R) (hornerI p X [203, -186, 40])) U6
    (add (add A B) (mul p (ofRat p 35 32) th.1), ile 1 UQ.lo && ile 1 U6.lo && th.2)
  else (⟨0, 0⟩, false)

/-- `H_d = hK4 d` at a point enclosure `U`; `false` when `U` contains `√2/2` (the generator never
puts a grid node or a cut there). -/
def hK4DI (p sl d : Nat) (U : DI) : DI × Bool :=
  let S := halfRt2 p
  if ile U.hi S.lo then hLowDI p U
  else if ile S.hi U.lo then hHighDI p sl d U
  else (⟨0, 0⟩, false)

/-- `arcsin t` for `t ∈ [0, 1]`: `π/2 − arccos t` when `t ≤ √(1 − t²)`, else `arccos √(1 − t²)`. -/
def asinDI (p sl : Nat) (U : DI) : DI × Bool :=
  let R := rootR p U
  if ile U.hi R.lo then
    let a := acosFastPt p sl U
    (sub (halfPi p) a.1, a.2)
  else
    let a := acosFastPt p sl R
    (a.1, ile 0 U.lo && a.2)

/-- `Q = t √(1 − t²) + arcsin t`. -/
def qK4DI (p sl : Nat) (U : DI) : DI × Bool :=
  let a := asinDI p sl U
  (add (mul p U (rootR p U)) a.1, a.2)

/-- `wPrim d = (2/π)(K_d H_d − Q)` at a point enclosure `U ⊆ [0, 1]`. -/
def wPrimDI (p sl d : Nat) (K U : DI) : DI × Bool :=
  let h := hK4DI p sl d U
  let q := qK4DI p sl U
  (mul p (twoPiInv p) (sub (mul p K h.1) q.1), h.2 && q.2 && ile 1 (piI p).lo)

/-- The grid node `τ = μ/√(1 + μ²)` from a dyadic `μ ≥ 0`. -/
def tauDI (p : Nat) (μ : Int) : DI × Bool :=
  let M : DI := ⟨μ, μ⟩
  let S := sqrtNN p (add (ofInt p 1) (mul p M M))
  (divPos p M S, ile 1 S.lo && ile 0 μ)

/-! ## Pieces, cells, the grid -/

/-- A piece of a cell: its kind (`0`: `w_d ≤ 0`; `1`: `w_d ≥ 0`; otherwise `|w_d| ≤ bound`) and the
interior points of its sign-check subdivision. -/
structure WPiece where
  kind : Nat
  bound : Int
  subs : List Int

/-- The sign check of one piece on one sub-interval `T`. -/
def signOk (p d : Nat) (K : DI) (pc : WPiece) (T : DI) : Bool :=
  if pc.kind == 0 then
    let l := liftDI p d K T
    l.2 && ile l.1.hi 0
  else if pc.kind == 1 then
    let l := liftDI p d K T
    l.2 && ile 0 l.1.lo
  else
    let w := wDI p d K T
    w.2 && ile (isub 0 pc.bound) w.1.lo && ile w.1.hi pc.bound

/-- `chk` on the consecutive sub-intervals `[lo, s₁], [s₁, s₂], …, [s_k, hi]`, which are ordered. -/
def subsOk (chk : DI → Bool) : Int → List Int → Int → Bool
  | lo, [], hi => ile lo hi && chk ⟨lo, hi⟩
  | lo, s :: ss, hi => ile lo s && chk ⟨lo, s⟩ && subsOk chk s ss hi

/-- A piece from `Xa` to `Xb`: the ends are ordered, and the sign check passes on the subdivision
of `[Xa.lo, Xb.hi]`. -/
def pieceOk (p d : Nat) (K : DI) (Xa Xb : DI) (pc : WPiece) : Bool :=
  ile Xa.hi Xb.lo && subsOk (signOk p d K pc) Xa.lo pc.subs Xb.hi

/-- What one piece adds to the `max` and the `min` parts, from the antiderivative values `Fa`, `Fb`
at its ends. -/
def contrib (p : Nat) (pc : WPiece) (Xa Xb Fa Fb : DI) : DI × DI :=
  if pc.kind == 0 then (⟨0, 0⟩, sub Fb Fa)
  else if pc.kind == 1 then (sub Fb Fa, ⟨0, 0⟩)
  else
    let e := (mul p ⟨pc.bound, pc.bound⟩ (sub Xb Xa)).hi
    (⟨0, e⟩, ⟨isub 0 e, 0⟩)

/-- The pieces of a cell from `Xa` (antiderivative `Fa`) to the cell's end `Xb` (`Fb`), cut at the
dyadic points `cuts`: the sums of the contributions, or `none` if a check fails. -/
def cellGo (p sl d : Nat) (K Xb Fb : DI) : DI → DI → List WPiece → List Int → Option (DI × DI)
  | Xa, Fa, [pc], [] => if pieceOk p d K Xa Xb pc then some (contrib p pc Xa Xb Fa Fb) else none
  | Xa, Fa, pc :: pcs, c :: cs =>
    let Xc : DI := ⟨c, c⟩
    let Fc := wPrimDI p sl d K Xc
    if Fc.2 && pieceOk p d K Xa Xc pc then
      match cellGo p sl d K Xb Fb Xc Fc.1 pcs cs with
      | some (aP, aM) =>
        let cc := contrib p pc Xa Xc Fa Fc.1
        some (add cc.1 aP, add cc.2 aM)
      | none => none
    else none
  | _, _, _, _ => none

/-- One cell `[Ta, Tb]` against its shipped pairs `wp` (the `max` part) and `wm` (the `min` part). -/
def cellChk (p sl d : Nat) (K Ta Tb : DI) (plan : List WPiece × List Int) (wp wm : Int × Int) :
    Bool :=
  let Fa := wPrimDI p sl d K Ta
  let Fb := wPrimDI p sl d K Tb
  Fa.2 && Fb.2 &&
    match cellGo p sl d K Tb Fb.1 Ta Fa.1 plan.1 plan.2 with
    | some (aP, aM) => ile wp.1 aP.lo && ile aP.hi wp.2 && ile wm.1 aM.lo && ile aM.hi wm.2
    | none => false

/-- The cells of the grid in order: cell `a` runs from node `a` to node `a + 1`, the last one to
`1`; the four lists in lockstep. -/
def gridGo (p sl d : Nat) (K : DI) :
    List Int → List (List WPiece × List Int) → List (Int × Int) → List (Int × Int) → Bool
  | [], [], [], [] => true
  | μ :: rest, c :: cs, wp :: wps, wm :: wms =>
    let A := tauDI p μ
    let B : DI × Bool := match rest with
      | [] => (ofInt p 1, true)
      | μ' :: _ => tauDI p μ'
    A.2 && B.2 && cellChk p sl d K A.1 B.1 c wp wm && gridGo p sl d K rest cs wps wms
  | _, _, _, _ => false

/-! ## Decoding the flat plan -/

/-- One piece: `kind, bound, ns, s_1 … s_ns`. -/
def decodePiece : List Int → Option (WPiece × List Int)
  | k :: M :: ns :: rest =>
    if ile 0 k && ile 0 ns then
      (takeExact ns.toNat rest).map fun r => (⟨k.toNat, M, r.1⟩, r.2)
    else none
  | _ => none

/-- `n` pieces. -/
def decodePieces : Nat → List Int → Option (List WPiece × List Int)
  | 0, l => some ([], l)
  | n + 1, l =>
    match decodePiece l with
    | some (pc, r) => (decodePieces n r).map fun x => (pc :: x.1, x.2)
    | none => none

/-- One cell: `m ≥ 1`, its `m` pieces, its `m − 1` cuts. -/
def decodeCell : List Int → Option ((List WPiece × List Int) × List Int)
  | m :: rest =>
    if ile 1 m then
      match decodePieces m.toNat rest with
      | some (pcs, r) => (takeExact (m.toNat - 1) r).map fun x => ((pcs, x.1), x.2)
      | none => none
    else none
  | [] => none

/-- `n` cells, consuming the list exactly. -/
def decodeCells : Nat → List Int → Option (List (List WPiece × List Int))
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, l =>
    match decodeCell l with
    | some (c, r) => (decodeCells n r).map (c :: ·)
    | none => none

/-- **The master-weight check** at dimension `d`: grid nodes `mus` (scale `2^p`), the flat cell
plans, and the shipped pairs `Wp` (enclosing `∫ max(w_d, 0)` per cell) and `Wm` (`∫ min(w_d, 0)`). -/
def weightChk (p sl d : Nat) (mus plans : List Int) (Wp Wm : List (Int × Int)) : Bool :=
  match Kd p d with
  | none => false
  | some K =>
    match decodeCells mus.length plans with
    | none => false
    | some cells => gridGo p sl d K mus cells Wp Wm

end Sausage.Small.K4
