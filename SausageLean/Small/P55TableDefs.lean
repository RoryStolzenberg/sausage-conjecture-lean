import SausageLean.Small.P55Rate4Defs
import SausageLean.Small.P55Check

/-!
# The universal rate table of `Ψ_B`: the table certificate (definitions)

`lem:layer-box` `it:lb-table` (pass-7c label) charges a point-value leaf with the integral of
`max(0, −c)` for a universal rate floor `c` valid at the angle floor `gminP55 = arccos gramCap`.
The shipped `c` is the step function `tableFun p tab` of flat cells `l h v` (`P55Check`). This
module holds the checks that make it valid:

* **the τ-floor** (`lem:tau-floor`, pass-7c label): on a cell of pair cosines `[g₁, g₂]`, every
  tuple whose other angles are at least `gminP55` (so the other cosines are at most
  `C = gramCap`) has `τ_m ≥ f`. `tauFloorPiece` checks one cosine piece `[a, b]` EXACTLY in
  integers: with `ν = 1 − 2C/(1 + a)`, either `ν ≥ 0` and `f ≤ ν`, or `ν < 0`, `f ≤ 0` and
  `f² D ≥ ν² Δ`, `D` the least of the Gram determinant `1 − g² − x² − y² + 2gxy` at the vertices
  `(C, C)`, `(C, 1 + a − C)`, `(1 + a − C, C)` and the ends `g ∈ {a, b}`, and
  `Δ = max_{[a,b]}(1 − g²)`. `tauFloorCover` chains the pieces over the cell.
* **the parameter cover** (`coverMatch`): a split tree over boxes `Box4` of
  `(τ, τ′, cos θ)` — `τ`-ends may be infinite (`none`) — whose leaves, in depth-first order, are
  the shipped leaf list. The root is `[f, ∞)² × [−1, 1]` (`[−∞, ∞)` without a floor).
* **the leaf** (`leaf4Chk`): `rate4Lo` on the leaf box is at least the cell's value `v`.
* **the cell** (`tableCellOk`): the floor and the cover, the pair cosines enclosed by
  `[cos h, cos l]`; **the table** (`tableCoverOk`): consecutive cells from at most `gminP55` to
  beyond `π`.
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## The τ-floor -/

/-- `Q³ D(X/Q, Y/Q, G/Q)` for the Gram determinant `D(x, y, g) = 1 − g² − x² − y² + 2gxy`. -/
def dqI (Q G X Y : Int) : Int := Q * Q * Q - Q * (G * G + X * X + Y * Y) + 2 * G * X * Y

/-- The least of `Q³ D` (`Q = 2^22 2^p`) at the vertices `(C, C)`, `(C, 1 + a − C)`,
`(1 + a − C, C)` and the ends `g ∈ {a, b}` (scale `2^p`; `C = gramCapNum/2^22`). -/
def tfDmin (p : Nat) (a b : Int) : Int :=
  let T := twoPow p
  let Cd := twoPow 22
  let Q := Cd * T
  let X1 := gramCapNum * T
  let X2 := Cd * (T + a) - gramCapNum * T
  imin (imin (imin (dqI Q (a * Cd) X1 X1) (dqI Q (b * Cd) X1 X1))
      (imin (dqI Q (a * Cd) X1 X2) (dqI Q (b * Cd) X1 X2)))
    (imin (dqI Q (a * Cd) X2 X1) (dqI Q (b * Cd) X2 X1))

/-- `T² max_{[a,b]}(1 − g²)` (`T = 2^p`). -/
def tfDelta (p : Nat) (a b : Int) : Int :=
  if ile a 0 && ile 0 b then twoPow p * twoPow p
  else isub (twoPow p * twoPow p) (imin (a * a) (b * b))

/-- **One cosine piece `[a, b]` of the τ-floor** (scale `2^p`) for the floor `f`, at
`C = gramCapNum/2^22`, exactly in integers (`lem:tau-floor`, pass-7c label):
`ν = N/Dn = 1 − 2C/(1 + a)`; either `ν ≥ 0` and `f ≤ ν`, or `f ≤ 0`, `D_min > 0` and
`f² D_min ≥ ν² Δ`. -/
def tauFloorPiece (p : Nat) (f a b : Int) : Bool :=
  let T := twoPow p
  let Cd := twoPow 22
  let N := Cd * (T + a) - 2 * gramCapNum * T
  let Dn := Cd * (T + a)
  let Q := Cd * T
  if ile 0 N then ile (f * Dn) (N * T)
  else ile f 0 && ile 1 (tfDmin p a b) &&
    ile (N * N * tfDelta p a b * (Q * Q * Q)) (f * f * tfDmin p a b * (Dn * Dn))

/-- The pieces `[a₀, a₁], [a₁, a₂], …` of a non-decreasing breakpoint list (at least two
breakpoints) all pass. -/
def tauFloorOk (p : Nat) (f : Int) : List Int → Bool
  | [a, b] => ile a b && tauFloorPiece p f a b
  | a :: b :: c :: rest => ile a b && tauFloorPiece p f a b && tauFloorOk p f (b :: c :: rest)
  | _ => false

/-- The last element of a list (`0` for the empty list). -/
def lastI : List Int → Int
  | [] => 0
  | [a] => a
  | _ :: b :: rest => lastI (b :: rest)

/-- **The τ-floor over a cell of pair cosines `G`**: the breakpoints cover `G`, start above `−1`,
end below `1`, and every piece passes. -/
def tauFloorCover (p : Nat) (f : Int) (G : DI) (bps : List Int) : Bool :=
  match bps with
  | a :: _ => ile a G.lo && ile (isub 1 (twoPow p)) a && ile G.hi (lastI bps) &&
      ile (lastI bps + 1) (twoPow p) && tauFloorOk p f bps
  | [] => false

/-! ## The parameter cover -/

/-- A box of the parameters `(τ, τ′, cos θ)` at scale `2^p`; a `τ`-end `none` is infinite. -/
structure Box4 where
  kLo : Option Int
  kHi : Option Int
  lLo : Option Int
  lHi : Option Int
  cLo : Int
  cHi : Int

/-- The enclosure of `τ`. -/
def Box4.tk (B : Box4) : TauE := ⟨B.kLo, B.kHi⟩

/-- The enclosure of `τ′`. -/
def Box4.tl (B : Box4) : TauE := ⟨B.lLo, B.lHi⟩

/-- The two halves of a box split at `v` along coordinate `k` (`0`: `τ`, `1`: `τ′`, else
`cos θ`). -/
def Box4.split (B : Box4) (k v : Int) : Box4 × Box4 :=
  if k == 0 then
    (⟨B.kLo, some v, B.lLo, B.lHi, B.cLo, B.cHi⟩, ⟨some v, B.kHi, B.lLo, B.lHi, B.cLo, B.cHi⟩)
  else if k == 1 then
    (⟨B.kLo, B.kHi, B.lLo, some v, B.cLo, B.cHi⟩, ⟨B.kLo, B.kHi, some v, B.lHi, B.cLo, B.cHi⟩)
  else (⟨B.kLo, B.kHi, B.lLo, B.lHi, B.cLo, v⟩, ⟨B.kLo, B.kHi, B.lLo, B.lHi, v, B.cHi⟩)

/-- Equality of optional ends. -/
def optEq : Option Int → Option Int → Bool
  | none, none => true
  | some a, some b => a == b
  | _, _ => false

/-- Equality of boxes. -/
def Box4.beq (A B : Box4) : Bool :=
  optEq A.kLo B.kLo && optEq A.kHi B.kHi && optEq A.lLo B.lLo && optEq A.lHi B.lHi &&
    A.cLo == B.cLo && A.cHi == B.cHi

/-- **The split tree covers the boxes of the stack with the shipped leaves**: the tree is a prefix
code, `0` a leaf, `1 k v` a split at `v` along coordinate `k` (left half first); each leaf
reached must equal the next shipped leaf. -/
def coverMatch : List Int → List Box4 → List Box4 → Bool
  | [], [], [] => true
  | 0 :: rest, B :: S, L :: Ls => B.beq L && coverMatch rest S Ls
  | 1 :: k :: v :: rest, B :: S, Ls =>
    coverMatch rest ((B.split k v).1 :: (B.split k v).2 :: S) Ls
  | _, _, _ => false

/-! ## The leaf, the cell, the table -/

/-- **One leaf**: the rate's lower end over the leaf box (pair cosines `G`, grid `grid`) is at
least the cell's value `v`. -/
def leaf4Chk (p sl : Nat) (G : DI) (grid : List Int) (v : Int) (B : Box4) : Bool :=
  match rate4Lo p sl G B.tk B.tl B.cLo B.cHi grid with
  | some R => ile v R
  | none => false

/-- The pair cosines of the cell `[l, h)`: `[cos h, cos l]` (`K4Check`'s `cosDn`, `cosUp`). -/
def cellG (p : Nat) (l h : Int) : DI := ⟨cosDn p h, cosUp p l⟩

/-- The root box of a cell with floor `f` (`none`: no floor). -/
def cellRoot (p : Nat) (f : Option Int) : Box4 := ⟨f, none, f, none, isub 0 (twoPow p), twoPow p⟩

/-- **The cell `[l, h)`**: the τ-floor `f` holds over its pair cosines, and the split tree
covers its root box with the shipped leaves. The leaves themselves are checked by `leaf4Chk`,
one declaration each. -/
def tableCellOk (p : Nat) (l h : Int) (f : Option Int) (bps tree : List Int)
    (leaves : List Box4) : Bool :=
  ile 0 l && (match f with
    | none => true
    | some fv => tauFloorCover p fv (cellG p l h) bps) && coverMatch tree [cellRoot p f] leaves

/-- **The table covers `[gminP55, π]`**: its cells are consecutive (`tabEnd`), the first starts at
a non-negative angle whose cosine is at least `gramCap` (so at or below `gminP55`), and the last
ends beyond `π`. -/
def tableCoverOk (p : Nat) (tab : List Int) : Bool :=
  match tab, tabEnd tab with
  | l :: _, some e =>
    ile 0 l && ile (gramCapNum * twoPow p) (cosDn p l * twoPow 22) && ile ((piI p).hi + 1) e
  | _, _ => false

/-- The cells `(l, h, v)` of a flat table. -/
def tabCells : List Int → List (Int × Int × Int)
  | l :: h :: v :: rest => (l, h, v) :: tabCells rest
  | _ => []

end Sausage.Small.P55
