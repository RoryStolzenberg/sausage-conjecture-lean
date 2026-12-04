import SausageLean.Cert.Fast

/-!
# The six-angle box tree of a 4-tuple: kernel checkers (definitions only)

`rem:box-ineq` proves `lem:small` at the pairs `(5,4)`, `(6,4)`, `(7,4)` by covering the six pair
angles `[γ₀, π]^6` of a 4-code with boxes, on each of which either no code exists, or no code is in
the canonical labelling, or `lem:box-ineq` (`it:box-box`) at one shipped corner `F` gives the floor.
This file holds the `Bool` checkers of that certificate, evaluated by `decide +kernel` on inert
dyadic `Int` data; `Small/K4Sound.lean` holds their soundness lemmas.

**Coordinates.** Pair `q : Fin 6` is `(i, j)`, in the order `(0,1), (0,2), (0,3), (1,2), (1,3),
(2,3)` (`Six`). Angles (radians), cosines, rates and weights are integers at the scale `2^p`.

**The tree** (`K4Tree L`, generic in the leaf type `L` and its check `chk`). A `split q mid` cuts
the box at `γ_q = mid`; a `leaf l` passes if `chk box l`; an `ext` leaf is a box certified by its
own declarations (a discharged box, or a subtree checked in a separate declaration), and the walk
only checks that the walked box lies inside the next box of a shipped list (`walk`, `coverOk`).
The walk consumes that list in order, so a list that is too short, too long or out of order FAILS.
For the k = 4 certificate the inline leaves are (`K4Leaf`, `k4LeafChk`):
* SYMM: the box misses the canonical region `γ₀₁ ≤ γ_q` (all `q`), `γ₀₂ ≤ γ₀₃, γ₁₂, γ₁₃`
  (`symmChk`);
* EMPTY: a witness `v ∈ ℤ⁴` with `vᵀ Gram v < 0` at every Gram matrix with cosines in the box, so
  no unit 4-tuple has its angles there (`emptyChk`; `prop:tree` `it:tree-empty` is the same
  test).

**A discharged box** (`boxChk`): the corner `F` is four dyadic vectors `X` (realisable by
construction); `gramInside` shows the shipped Gram enclosures `GF` contain its cosines;
`cornerChk` shows `⟨f_i, f_j⟩ ≥ cos lo_q` (so `Gram(F)` dominates the Gram matrix of every tuple of
the box entrywise) and `⟨f_i, f_j⟩ < 1`; `angLBChk` shows `a_q ≤ ∠(f_i, f_j)`; `lossAll` bounds the
charge `Σ_q ∫_{a_q}^{hi_q} q̂_d` (the rate `q̂_d` of `lem:box-ineq`, `qhatHi`) by upper Riemann sums
of the antitone `q̂_d`; `lowerOf` is a lower end of `𝔐(F, 2)` from shipped node values and cell
weights (a monotone bracket); and the box passes if `lower − charge ≥ floor`. The node values
themselves are checked by separate declarations whose semantics is a hypothesis of `boxChk`'s
soundness lemma, not part of `boxChk`.

**Data.** Every certificate list is a flat `List Int` (or `List (Int × Int)`), decoded here
(`Box.ofList`, `decodeTree`, `decodeGeo`): a decoder returns `none` on a malformed or wrongly sized
list, and every checker turns `none` into `false`. No default value stands for a missing entry.

**Imports.** `Cert/Fast` (the point evaluator `sinCosPt` and the dyadic interval arithmetic). That
module imports Mathlib for its own soundness proofs, so this file is NOT Mathlib-free; the
definitions here use none of it.

**Cost.** `DI.sqrtNN` evaluates `Nat.log2`, which the kernel does not accelerate (≈ 3 ms per call
at 96 bits); it is called 4 times per `gramInside` and once per partition point of `qhatHi` at odd
`d`, never in the tree walk.
-/

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI

/-! ## Six pair values and four vectors -/

/-- One value per pair `(i, j)`, `i < j`, of a 4-tuple. -/
structure Six (α : Type) where
  v01 : α
  v02 : α
  v03 : α
  v12 : α
  v13 : α
  v23 : α

namespace Six

variable {α β : Type}

/-- The value of pair `q` (`0 ↦ (0,1)`, …, `5 ↦ (2,3)`). -/
def get (s : Six α) (q : Fin 6) : α :=
  match q.val with
  | 0 => s.v01
  | 1 => s.v02
  | 2 => s.v03
  | 3 => s.v12
  | 4 => s.v13
  | _ => s.v23

/-- Replace the value of pair `q`. -/
def set (s : Six α) (q : Fin 6) (x : α) : Six α :=
  match q.val with
  | 0 => { s with v01 := x }
  | 1 => { s with v02 := x }
  | 2 => { s with v03 := x }
  | 3 => { s with v12 := x }
  | 4 => { s with v13 := x }
  | _ => { s with v23 := x }

/-- `f` holds at every pair. -/
def all2 (s : Six α) (t : Six β) (f : α → β → Bool) : Bool :=
  f s.v01 t.v01 && f s.v02 t.v02 && f s.v03 t.v03 && f s.v12 t.v12 && f s.v13 t.v13 &&
    f s.v23 t.v23

end Six

/-- Four values, one per point of a 4-tuple. -/
structure Four (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α

/-- The value of point `i`. -/
def Four.get {α : Type} (f : Four α) (i : Fin 4) : α :=
  match i.val with
  | 0 => f.v0
  | 1 => f.v1
  | 2 => f.v2
  | _ => f.v3

/-! ## Decoding flat integer lists (absence is a refusal) -/

/-- The first `n` entries and the rest; `none` if the list is shorter than `n`. -/
def takeExact {α : Type} : Nat → List α → Option (List α × List α)
  | 0, l => some ([], l)
  | n + 1, a :: l => (takeExact n l).map fun r => (a :: r.1, r.2)
  | _ + 1, [] => none

/-- Four entries from the front. -/
def take4 {α : Type} : List α → Option (Four α × List α)
  | a :: b :: c :: d :: rest => some (⟨a, b, c, d⟩, rest)
  | _ => none

/-- Six entries from the front. -/
def take6 {α : Type} : List α → Option (Six α × List α)
  | a :: b :: c :: d :: e :: f :: rest => some (⟨a, b, c, d, e, f⟩, rest)
  | _ => none

/-- Six intervals `(lo, hi)` from the front (twelve integers). -/
def takeDI6 : List Int → Option (Six DI × List Int)
  | a :: a' :: b :: b' :: c :: c' :: d :: d' :: e :: e' :: f :: f' :: rest =>
    some (⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨d, d'⟩, ⟨e, e'⟩, ⟨f, f'⟩⟩, rest)
  | _ => none

/-- A length-prefixed list `m, x₁, …, x_m` from the front. -/
def takeLen : List Int → Option (List Int × List Int)
  | m :: rest => takeExact m.toNat rest
  | [] => none

/-! ## Boxes -/

/-- A box `∏_q [lo_q, hi_q] / 2^p` in the six pair angles. -/
structure Box where
  lo : Six Int
  hi : Six Int

namespace Box

/-- A box from its twelve integers `lo₀₁ … lo₂₃ hi₀₁ … hi₂₃`; `none` for any other length. -/
def ofList (l : List Int) : Option Box :=
  match take6 l with
  | some (lo, r) =>
    match take6 r with
    | some (hi, []) => some ⟨lo, hi⟩
    | _ => none
  | none => none

/-- The lower half of a cut at `γ_q = m`. -/
def setHi (B : Box) (q : Fin 6) (m : Int) : Box := ⟨B.lo, B.hi.set q m⟩

/-- The upper half of a cut at `γ_q = m`. -/
def setLo (B : Box) (q : Fin 6) (m : Int) : Box := ⟨B.lo.set q m, B.hi⟩

/-- `B ⊆ C` (closed boxes). -/
def sub (B C : Box) : Bool :=
  Six.all2 C.lo B.lo ile && Six.all2 B.hi C.hi ile

end Box

/-! ## The tree and its walk -/

/-- A binary box tree over the six pair angles, with inline leaves of type `L` and `ext` leaves. -/
inductive K4Tree (L : Type) where
  | leaf (l : L)
  | ext
  | split (q : Fin 6) (mid : Int) (left right : K4Tree L)

/-- Walk the tree from box `B`: an inline leaf must pass `chk`; an `ext` leaf takes the next shipped
box of `ks` (twelve integers each) and must lie inside it. Returns the unconsumed rest of `ks`;
`none` if any check fails. -/
def walk {L : Type} (chk : Box → L → Bool) :
    K4Tree L → Box → List (List Int) → Option (List (List Int))
  | .leaf l, B, ks => if chk B l then some ks else none
  | .ext, B, k :: ks =>
    match Box.ofList k with
    | some C => if B.sub C then some ks else none
    | none => none
  | .ext, _, [] => none
  | .split q m l r, B, ks =>
    match walk chk l (B.setHi q m) ks with
    | some ks' => walk chk r (B.setLo q m) ks'
    | none => none

/-- **The cover check**: the walk passes and consumes the whole shipped list `ks`. -/
def coverOk {L : Type} (chk : Box → L → Bool) (t : K4Tree L) (B : Box) (ks : List (List Int)) :
    Bool :=
  match walk chk t B ks with
  | some [] => true
  | _ => false

/-- Decode a tree from its prefix code: `0, q, mid, ⟨left⟩, ⟨right⟩` is a split (`0 ≤ q < 6`), `1`
an `ext` leaf, and any other tag an inline leaf read by `decLeaf` (which receives the stream at the
tag). `fuel` bounds the number of nodes. -/
def decodeTree {L : Type} (decLeaf : List Int → Option (L × List Int)) :
    Nat → List Int → Option (K4Tree L × List Int)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, tag :: rest =>
    if ile tag 0 && ile 0 tag then
      match rest with
      | q :: m :: rest' =>
        if h : q.toNat < 6 then
          if ile 0 q then
            match decodeTree decLeaf fuel rest' with
            | some (l, r1) =>
              match decodeTree decLeaf fuel r1 with
              | some (r, r2) => some (.split ⟨q.toNat, h⟩ m l r, r2)
              | none => none
            | none => none
          else none
        else none
      | _ => none
    else if ile tag 1 && ile 1 tag then some (.ext, rest)
    else (decLeaf (tag :: rest)).map fun r => (.leaf r.1, r.2)

/-- `coverOk` on flat data: the tree's prefix code, the root box's twelve integers, the shipped
`ext` boxes. The whole code must decode (fuel: its length plus one). -/
def coverOkL {L : Type} (decLeaf : List Int → Option (L × List Int)) (chk : Box → L → Bool)
    (tree box : List Int) (ks : List (List Int)) : Bool :=
  match decodeTree decLeaf (tree.length + 1) tree, Box.ofList box with
  | some (t, []), some B => coverOk chk t B ks
  | _, _ => false

/-! ## Cosine ranges -/

/-- `cos` at the dyadic angle `g / 2^p` (the table point evaluator; the trivial pair `[-1, 1]`
outside its range). -/
def cosPtD (p : Nat) (g : Int) : DI := (Fast.sinCosPt p g).2

/-- An upper end of `cos γ` for `γ ∈ [lo / 2^p, π]`: `cos(lo / 2^p)` if `lo ≥ 0`, else `1`. -/
def cosUp (p : Nat) (lo : Int) : Int :=
  if ile 0 lo then (cosPtD p lo).hi else twoPow p

/-- A lower end of `cos γ` for `γ ∈ [0, hi / 2^p]`: `cos(hi / 2^p)` if `hi / 2^p ≤ π`, else `-1`. -/
def cosDn (p : Nat) (hi : Int) : Int :=
  if ile hi (piI p).lo then (cosPtD p hi).lo else isub 0 (twoPow p)

/-! ## The inline leaves -/

/-- **SYMM**: the box contains no canonically labelled angle vector, i.e. `lo₀₁ > hi_q` for some
`q ≠ (0,1)`, or `lo₀₂ > hi_q` for some `q ∈ {(0,3), (1,2), (1,3)}`. -/
def symmChk (B : Box) : Bool :=
  let l := B.lo.v01
  let m := B.lo.v02
  !ile l B.hi.v02 || !ile l B.hi.v03 || !ile l B.hi.v12 || !ile l B.hi.v13 || !ile l B.hi.v23 ||
    !ile m B.hi.v03 || !ile m B.hi.v12 || !ile m B.hi.v13

/-- An upper end of `w · cos γ` (scale `2^p`) over the box's range for pair angle `γ ∈ [lo, hi]`. -/
def wCosUp (p : Nat) (w lo hi : Int) : Int := imax (w * cosDn p hi) (w * cosUp p lo)

/-- **EMPTY**: `Σ v_i² + 2 Σ_{i<j} v_i v_j cos γ_ij < 0` at every angle vector of the box, so no
unit 4-tuple has its angles in the box (`vᵀ Gram v = ‖Σ v_i e_i‖² ≥ 0`). -/
def emptyChk (p : Nat) (B : Box) (v : Four Int) : Bool :=
  let s := (v.v0 * v.v0 + v.v1 * v.v1 + v.v2 * v.v2 + v.v3 * v.v3) * twoPow p
  let c := wCosUp p (v.v0 * v.v1) B.lo.v01 B.hi.v01 + wCosUp p (v.v0 * v.v2) B.lo.v02 B.hi.v02 +
    wCosUp p (v.v0 * v.v3) B.lo.v03 B.hi.v03 + wCosUp p (v.v1 * v.v2) B.lo.v12 B.hi.v12 +
    wCosUp p (v.v1 * v.v3) B.lo.v13 B.hi.v13 + wCosUp p (v.v2 * v.v3) B.lo.v23 B.hi.v23
  !ile 0 (s + 2 * c)

/-- The inline leaves of the k = 4 tree. -/
inductive K4Leaf where
  | symm
  | empty (v : Four Int)

/-- Prefix code of a `K4Leaf`: `2` is SYMM, `3, v₀, v₁, v₂, v₃` is EMPTY. -/
def K4Leaf.decode : List Int → Option (K4Leaf × List Int)
  | tag :: rest =>
    if ile tag 2 && ile 2 tag then some (.symm, rest)
    else if ile tag 3 && ile 3 tag then (take4 rest).map fun r => (.empty r.1, r.2)
    else none
  | [] => none

/-- The check of an inline k = 4 leaf. -/
def k4LeafChk (p : Nat) : Box → K4Leaf → Bool
  | B, .symm => symmChk B
  | B, .empty v => emptyChk p B v

/-- The k = 4 cover check on flat data. -/
def k4CoverOkL (p : Nat) (tree box : List Int) (ks : List (List Int)) : Bool :=
  coverOkL K4Leaf.decode (k4LeafChk p) tree box ks

/-! ## The corner -/

/-- The corner of a discharged box: four vectors `X` of `ℝ⁴` (coordinates at scale `2^p`), the
shipped enclosures `GF` of their six Gram cosines, and lower bounds `a` of their six angles. -/
structure Corner where
  X : Four (Four Int)
  GF : Six DI
  a : Six Int

/-- `⟨x, y⟩` at scale `2^p` (`x`, `y` at scale `2^p`): the exact sum at scale `2^{2p}`, rounded
outward once. -/
def dotX (p : Nat) (x y : Four Int) : DI :=
  let s := x.v0 * y.v0 + x.v1 * y.v1 + x.v2 * y.v2 + x.v3 * y.v3
  ⟨fdiv s (twoPow p), cdiv s (twoPow p)⟩

/-- The enclosure of `⟨x, y⟩ / (‖x‖ ‖y‖)` from the norm enclosures `nx`, `ny`; `none` unless the
enclosure of `‖x‖ ‖y‖` is positive. -/
def cosOf (p : Nat) (x y : Four Int) (nx ny : DI) : Option DI :=
  let d := mul p nx ny
  if ile 1 d.lo then some (divPos p (dotX p x y) d) else none

/-- **The Gram cosines of the corner** `f_i = x_i / ‖x_i‖`, one enclosure per pair. -/
def gramOfVecs (p : Nat) (X : Four (Four Int)) : Option (Six DI) :=
  let n0 := sqrtNN p (dotX p X.v0 X.v0)
  let n1 := sqrtNN p (dotX p X.v1 X.v1)
  let n2 := sqrtNN p (dotX p X.v2 X.v2)
  let n3 := sqrtNN p (dotX p X.v3 X.v3)
  match cosOf p X.v0 X.v1 n0 n1, cosOf p X.v0 X.v2 n0 n2, cosOf p X.v0 X.v3 n0 n3,
      cosOf p X.v1 X.v2 n1 n2, cosOf p X.v1 X.v3 n1 n3, cosOf p X.v2 X.v3 n2 n3 with
  | some a, some b, some c, some d, some e, some f => some ⟨a, b, c, d, e, f⟩
  | _, _, _, _, _, _ => none

/-- **The shipped enclosures contain the corner's Gram cosines.** -/
def gramInside (p : Nat) (X : Four (Four Int)) (GF : Six DI) : Bool :=
  match gramOfVecs p X with
  | some G => Six.all2 G GF fun c s => ile s.lo c.lo && ile c.hi s.hi
  | none => false

/-- **The corner dominates the box**: at every pair `cos lo_q ≤ ⟨f_i, f_j⟩` (so
`⟨f_i, f_j⟩ ≥ ⟨e_i, e_j⟩` for every tuple `e` of the box) and `⟨f_i, f_j⟩ ≤ 1 − η / 2^p` with
`η ≥ 1` (the points of `F`, and of every tuple of the box, are pairwise distinct). -/
def cornerChk (p : Nat) (η : Int) (GF : Six DI) (lo : Six Int) : Bool :=
  ile 1 η && Six.all2 GF lo fun g l => ile (cosUp p l) g.lo && ile g.hi (isub (twoPow p) η)

/-- **Angle lower bounds**: `0 ≤ a_q ≤ π` and `⟨f_i, f_j⟩ ≤ cos a_q`, so `a_q ≤ ∠(f_i, f_j)`. -/
def angLBChk (p : Nat) (GF : Six DI) (a : Six Int) : Bool :=
  Six.all2 GF a fun g x => ile 0 x && ile x (piI p).lo && ile g.hi (cosPtD p x).lo

/-! ## The charge: the rate `q̂_d` of `lem:box-ineq` -/

/-- `K_d` at `d = 5, 6, 7` (`16/15`, `5π/16`, `32/35`); `none` at every other `d`. -/
def Kd (p d : Nat) : Option DI :=
  if d == 5 then some (ofRat p 16 15)
  else if d == 6 then some (mul p (piI p) (ofRat p 5 16))
  else if d == 7 then some (ofRat p 32 35)
  else none

/-- `x^{d/2}` for `x ≥ 0`: `x^⌊d/2⌋`, times `√x` for odd `d`. -/
def powHalf (p d : Nat) (x : DI) : DI :=
  if d % 2 == 1 then mul p (DI.pow p x (d / 2)) (sqrtNN p x) else DI.pow p x (d / 2)

/-- **An upper end of `q̂_d(g / 2^p)`**, `q̂_d(γ) = (2 − K_d + K_d (2 cos γ / (1 + cos γ))_+^{d/2})
/ (2π)`, for the enclosure `K` of `K_d`. The rate is a non-decreasing function of `c = cos γ`, so
the upper end of `c`, clamped at `0` from below, is used; `2c / (1 + c) ≤ 1` lets its enclosure be
clamped at `1`. Valid at every `g ≥ 0` (beyond `π/2` the rate is the constant `(2 − K_d)/(2π)`). -/
def qhatHi (p d : Nat) (K : DI) (g : Int) : Int :=
  let ch := imax (cosPtD p g).hi 0
  let x := divPos p ⟨2 * ch, 2 * ch⟩ (add (ofInt p 1) ⟨ch, ch⟩)
  let xh := imin x.hi (twoPow p)
  let y := powHalf p d ⟨xh, xh⟩
  (divPos p (add (sub (ofInt p 2) K) (mul p K y)) (add (piI p) (piI p))).hi

/-- An upper end of `(g₁ − g₀) q̂_d(g₀)` (the rate is antitone, so this bounds `∫_{g₀}^{g₁} q̂_d`). -/
def lossPiece (p d : Nat) (K : DI) (g0 g1 : Int) : Int :=
  let w := isub g1 g0
  let q := qhatHi p d K g0
  (mul p ⟨w, w⟩ ⟨q, q⟩).hi

/-- **The charge of one pair**: an upper end of `∫_{g₀}^{hi} q̂_d` from the partition
`g₀ ≤ g₁ ≤ … ≤ g_m = hi` (`parts = [g₁, …, g_m]`); `none` unless the partition is non-decreasing
and ends at `hi`. -/
def lossPair (p d : Nat) (K : DI) (hi : Int) : Int → List Int → Option Int
  | g0, [] => if ile g0 hi && ile hi g0 then some 0 else none
  | g0, g :: gs =>
    if ile g0 g then (lossPair p d K hi g gs).map fun s => lossPiece p d K g0 g + s else none

/-- **The charge of the six pairs**, `Σ_q ∫_{a_q}^{hi_q} q̂_d`. -/
def lossAll (p d : Nat) (K : DI) (a hi : Six Int) (parts : Six (List Int)) : Option Int :=
  match lossPair p d K hi.v01 a.v01 parts.v01, lossPair p d K hi.v02 a.v02 parts.v02,
      lossPair p d K hi.v03 a.v03 parts.v03, lossPair p d K hi.v12 a.v12 parts.v12,
      lossPair p d K hi.v13 a.v13 parts.v13, lossPair p d K hi.v23 a.v23 parts.v23 with
  | some l0, some l1, some l2, some l3, some l4, some l5 => some (l0 + l1 + l2 + l3 + l4 + l5)
  | _, _, _, _, _, _ => none

/-! ## The point value: a monotone bracket on shipped node values -/

/-- The lower end of one cell's integral `∫_{cell} w S` from `S ≥ sLo` and `S ≤ sHi` on the cell and
the lower ends of the cell's weights `∫ w₊ ∈ wp`, `∫ w₋ ∈ wm`: `wp.lo · sLo + wm.lo · sHi`; `none`
unless `wp.lo ≥ 0 ≥ wm.lo`. -/
def cellTerm (p : Nat) (sLo sHi : Int) (wp wm : Int × Int) : Option Int :=
  if ile 0 wp.1 && ile wm.1 0 then
    some ((mul p ⟨wp.1, wp.1⟩ ⟨sLo, sLo⟩).lo + (mul p ⟨wm.1, wm.1⟩ ⟨sHi, sHi⟩).lo)
  else none

/-- **The bracket of one Voronoi cell**: node claims `S(τ_a) ∈ claim_a` for the cells `a = 0, …, n − 1`
(cell `a` runs from node `a` to node `a + 1`; the last cell's upper value is `1`) and the cell
weights `Wp`, `Wm`; the lists must have one length. -/
def cellSum (p : Nat) : List (Int × Int) → List (Int × Int) → List (Int × Int) → Option Int
  | s :: rest, wp :: wps, wm :: wms =>
    match rest, wps, wms with
    | [], [], [] => cellTerm p s.1 (twoPow p) wp wm
    | s' :: _, _ :: _, _ :: _ =>
      match cellTerm p s.1 s'.2 wp wm, cellSum p rest wps wms with
      | some x, some y => some (x + y)
      | _, _ => none
    | _, _, _ => none
  | _, _, _ => none
termination_by structural l => l

/-- **The lower end of `𝔐(F, 2)`**: the sum of the four Voronoi cells' brackets, with one weight list
shared by the cells. -/
def lowerOf (p : Nat) (claims : Four (List (Int × Int))) (Wp Wm : List (Int × Int)) : Option Int :=
  match cellSum p claims.v0 Wp Wm, cellSum p claims.v1 Wp Wm, cellSum p claims.v2 Wp Wm,
      cellSum p claims.v3 Wp Wm with
  | some a, some b, some c, some d => some (a + b + c + d)
  | _, _, _, _ => none

/-! ## The box check -/

/-- **A discharged box**: the corner dominates the box, the angle lower bounds hold, the charge and
the point value are computed, and `lower − charge ≥ floor` (all at scale `2^p`). The corner's
realisability (`gramInside`) and its node values are separate declarations. The weight lists `Wp`,
`Wm` are not tied to `d` here: the check passes with any lists whose lower end is large enough. The
soundness lemma's hypothesis `PointLower p d …` binds them, and discharging it needs their lower ends
as integrals of the dimension-`d` weight (`hWp`, `hWm` in `boxChkL_sound_of_nodeRuns`). -/
def boxChk (p d : Nat) (η : Int) (B : Box) (C : Corner) (parts : Six (List Int))
    (claims : Four (List (Int × Int))) (Wp Wm : List (Int × Int)) (floor : Int) : Bool :=
  match Kd p d with
  | none => false
  | some K =>
    match lossAll p d K C.a B.hi parts, lowerOf p claims Wp Wm with
    | some L, some lower => cornerChk p η C.GF B.lo && angLBChk p C.GF C.a && ile (floor + L) lower
    | _, _ => false

/-- A corner and its six partitions from one flat list: `X` (16 integers, the vectors in turn),
`GF` (12: `(lo, hi)` per pair), `a` (6), then per pair a length-prefixed partition `m, g₁, …, g_m`.
`none` unless the list is exactly that long. -/
def decodeGeo (geo : List Int) : Option (Corner × Six (List Int)) :=
  match take4 geo with
  | none => none
  | some (x0, r0) =>
  match take4 r0 with
  | none => none
  | some (x1, r1) =>
  match take4 r1 with
  | none => none
  | some (x2, r2) =>
  match take4 r2 with
  | none => none
  | some (x3, r3) =>
  match takeDI6 r3 with
  | none => none
  | some (GF, r4) =>
  match take6 r4 with
  | none => none
  | some (a, r5) =>
  match takeLen r5 with
  | none => none
  | some (q0, s0) =>
  match takeLen s0 with
  | none => none
  | some (q1, s1) =>
  match takeLen s1 with
  | none => none
  | some (q2, s2) =>
  match takeLen s2 with
  | none => none
  | some (q3, s3) =>
  match takeLen s3 with
  | none => none
  | some (q4, s4) =>
  match takeLen s4 with
  | some (q5, []) => some (⟨⟨x0, x1, x2, x3⟩, GF, a⟩, ⟨q0, q1, q2, q3, q4, q5⟩)
  | _ => none

/-- `gramInside` on the flat corner data. -/
def gramInsideL (p : Nat) (geo : List Int) : Bool :=
  match decodeGeo geo with
  | some (C, _) => gramInside p C.X C.GF
  | none => false

/-- `boxChk` on flat data: the box's twelve integers, the corner data of `decodeGeo`, the four Voronoi
cells' node claims, the cell weights, the floor. As in `boxChk`, nothing here ties the weights to
dimension `d`; the soundness lemma's weight hypotheses do. -/
def boxChkL (p d : Nat) (η : Int) (box geo : List Int) (c0 c1 c2 c3 Wp Wm : List (Int × Int))
    (floor : Int) : Bool :=
  match Box.ofList box, decodeGeo geo with
  | some B, some (C, parts) => boxChk p d η B C parts ⟨c0, c1, c2, c3⟩ Wp Wm floor
  | _, _ => false

end Sausage.Small.K4
