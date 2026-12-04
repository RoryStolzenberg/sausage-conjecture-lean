import SausageLean.Small.P55NodeDefs

/-!
# The `Ξ` point value of a 3-code: corner, arc node evaluator, node checks, bracket (definitions)

`lem:region3`'s 3-code functional `Ξ` (pass-7c label; `Xi2`) at a corner `F` of three points, the
mirror of `Small/P55NodeDefs.lean` for 3-codes. Sliced about `f_i` (`Xi2_eq_layers`), the latitude
sphere is a circle, and the two other points cut the open arcs `{⟨w, u_k⟩ > μ b_k}` of half-width
`a_k = arccos(μ b_k)` about the unit wall normals `u_k`, `cos δ = ⟨u₀, u₁⟩`
(`layerA_three_one`, `layerA_three_two`): with `ov = ovR(a₀, a₁, δ)`,
`A₁ = (2a₀ + 2a₁ − ov)/2π` and `A₂ = ov/2π`. No region evaluator is needed: three `arccos`.

* **The corner** (`Corner3`, `decodeGeo3`): three vectors of `ℝ³` (scale `2^p`) and the shipped
  enclosures of their three Gram cosines, in the pair order `(0,1), (0,2), (1,2)`; `gramInside3`
  checks the enclosures against the vectors (the `k = 4` `gramInside` with three vectors).
* **The cell data** (`cellData3`): for cell `i` with neighbours `j_k = i.succAbove k`,
  `h_k = ⟨f_i, f_{j_k}⟩`, `⟨u₀, u₁⟩ = (⟨f_{j₀}, f_{j₁}⟩ − h₀ h₁)/(√(1 − h₀²) √(1 − h₁²))` and
  `b_k = (1 − h_k)/√(1 − h_k²)` (`inner_wallN`, `wallBj`).
* **The evaluator** (`arcLayers`): `(A₁, A₂)` from `⟨u₀, u₁⟩` and the radii `c_k = μ b_k ≥ 0`; an
  arc with `c_k ≥ 1` is empty (`arccos c_k = 0`); a radius enclosure straddling `1` is refused.
* **The bracket** (`lowerOfXi`): `Ξ = Σ_i (∫ w₁ A₁^{(i)} + ∫ w₂ A₂^{(i)})` with `w_m = wXi 5 m`;
  both layers are non-increasing in `t`, so each is bracketed by `cellSumA`.
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3 Sausage.Small.K4

/-! ## Three values -/

/-- One value per point of a 3-code, or per pair `(0,1), (0,2), (1,2)`. -/
structure Tri (α : Type) where
  v0 : α
  v1 : α
  v2 : α

/-- The value at index `i`. -/
def Tri.get {α : Type} (t : Tri α) (i : Fin 3) : α :=
  match i.val with
  | 0 => t.v0
  | 1 => t.v1
  | _ => t.v2

/-- Three entries from the front. -/
def take3 {α : Type} : List α → Option (Tri α × List α)
  | a :: b :: c :: rest => some (⟨a, b, c⟩, rest)
  | _ => none

/-! ## The corner of a 3-code -/

/-- The corner of a 3-code: three vectors of `ℝ³` (scale `2^p`) and the enclosures of their Gram
cosines in the pair order `(0,1), (0,2), (1,2)`. -/
structure Corner3 where
  X : Tri (Tri Int)
  GF : Tri DI

/-- `⟨x, y⟩` at scale `2^p`, rounded outward once. -/
def dot3 (p : Nat) (x y : Tri Int) : DI :=
  let s := x.v0 * y.v0 + x.v1 * y.v1 + x.v2 * y.v2
  ⟨fdiv s (twoPow p), cdiv s (twoPow p)⟩

/-- The enclosure of `⟨x, y⟩/(‖x‖ ‖y‖)`; `none` unless the norm product is positive. -/
def cosOf3 (p : Nat) (x y : Tri Int) (nx ny : DI) : Option DI :=
  let d := mul p nx ny
  if ile 1 d.lo then some (divPos p (dot3 p x y) d) else none

/-- **The Gram cosines of the corner** `f_i = x_i/‖x_i‖`. -/
def gramOfVecs3 (p : Nat) (X : Tri (Tri Int)) : Option (Tri DI) :=
  let n0 := sqrtNN p (dot3 p X.v0 X.v0)
  let n1 := sqrtNN p (dot3 p X.v1 X.v1)
  let n2 := sqrtNN p (dot3 p X.v2 X.v2)
  match cosOf3 p X.v0 X.v1 n0 n1, cosOf3 p X.v0 X.v2 n0 n2, cosOf3 p X.v1 X.v2 n1 n2 with
  | some a, some b, some c => some ⟨a, b, c⟩
  | _, _, _ => none

/-- **The shipped enclosures contain the corner's Gram cosines.** -/
def gramInside3 (p : Nat) (X : Tri (Tri Int)) (GF : Tri DI) : Bool :=
  match gramOfVecs3 p X with
  | some G =>
    (ile GF.v0.lo G.v0.lo && ile G.v0.hi GF.v0.hi) &&
      (ile GF.v1.lo G.v1.lo && ile G.v1.hi GF.v1.hi) &&
      (ile GF.v2.lo G.v2.lo && ile G.v2.hi GF.v2.hi)
  | none => false

/-- The corner from one flat list: `X` (9 integers, the vectors in turn), then `GF` (6: `(lo, hi)`
per pair); `none` for any other length. -/
def decodeGeo3 (geo : List Int) : Option Corner3 :=
  match take3 geo with
  | none => none
  | some (x0, r0) =>
  match take3 r0 with
  | none => none
  | some (x1, r1) =>
  match take3 r1 with
  | none => none
  | some (x2, r2) =>
  match r2 with
  | [a, a', b, b', c, c'] => some ⟨⟨x0, x1, x2⟩, ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩⟩
  | _ => none

/-- `gramInside3` on the flat corner data. -/
def gramInside3L (p : Nat) (geo : List Int) : Bool :=
  match decodeGeo3 geo with
  | some C => gramInside3 p C.X C.GF
  | none => false

/-! ## The cell data and the arc evaluator -/

/-- Cell `i`'s view of the three pair enclosures: `(h₀, h₁, g)` with `h_k ∋ ⟨f_i, f_{j_k}⟩` for the
neighbours `j_k = i.succAbove k` and `g ∋ ⟨f_{j₀}, f_{j₁}⟩`. -/
def cellGram3 (G : Tri DI) (i : Fin 3) : DI × DI × DI :=
  match i.val with
  | 0 => (G.v0, G.v1, G.v2)
  | 1 => (G.v0, G.v2, G.v1)
  | _ => (G.v1, G.v2, G.v0)

/-- The data of cell `i`: the arc normals' cosine `u01`, the `b_k` of the two walls, and the guard
bit (`√(1 − h_k²)` and their product have positive lower ends). -/
structure CellData3 where
  u01 : DI
  b0 : DI
  b1 : DI
  ok : Bool

/-- **The data of cell `i`** from the pair enclosures `G`. -/
def cellData3 (p : Nat) (G : Tri DI) (i : Fin 3) : CellData3 :=
  let c := cellGram3 G i
  let one := ofInt p 1
  let s0 := sqrtNN p (sub one (mul p c.1 c.1))
  let s1 := sqrtNN p (sub one (mul p c.2.1 c.2.1))
  let s01 := mul p s0 s1
  { u01 := divPos p (sub c.2.2 (mul p c.1 c.2.1)) s01
    b0 := divPos p (sub one c.1) s0
    b1 := divPos p (sub one c.2.1) s1
    ok := ile 1 s0.lo && ile 1 s1.lo && ile 1 s01.lo }

/-- `min` and `max` of two enclosures. -/
def minI (I J : DI) : DI := ⟨imin I.lo J.lo, imin I.hi J.hi⟩

/-- See `minI`. -/
def maxI (I J : DI) : DI := ⟨imax I.lo J.lo, imax I.hi J.hi⟩

/-- `arccos c` for a radius `c ≥ 0`: `0` when `c ≥ 1` (an empty arc), refused when the enclosure
straddles `1`. -/
def arcHalf (p sl : Nat) (C : DI) : DI × Bool :=
  if ile (twoPow p) C.lo then (zI, true)
  else
    let a := Fast.acosFastPt p sl C
    (a.1, a.2 && !ile (twoPow p) C.hi)

/-- **The arc layer evaluator**: `(A₁, A₂)` of the two open arcs of half-widths `arccos c₀`,
`arccos c₁` whose centres are at angle `arccos g` (`ov = ovR`), as fractions of `2π`. -/
def arcLayers (p sl : Nat) (g c0 c1 : DI) : (DI × DI) × Bool :=
  let twoPi := add (piI p) (piI p)
  let a0 := arcHalf p sl c0
  let a1 := arcHalf p sl c1
  let dl := Fast.acosFastPt p sl g
  let o1 := maxI zI (sub (minI a0.1 (add dl.1 a1.1)) (maxI (neg a0.1) (sub dl.1 a1.1)))
  let o2 := maxI zI (sub (add (add a0.1 a1.1) dl.1) twoPi)
  let ov := add o1 o2
  let two := ofInt p 2
  ((divPos p (sub (add (mul p two a0.1) (mul p two a1.1)) ov) twoPi, divPos p ov twoPi),
   a0.2 && a1.2 && dl.2 && ile 0 c0.lo && ile 0 c1.lo && ile 1 twoPi.lo)

/-! ## The node checks of the three cells -/

/-- **One node**: at `μ = mu / 2^p ≥ 0`, the enclosures of cell `i`'s `A₁`, `A₂` lie inside the
claims `x1`, `x2`. -/
def nodeChkXi (ev : DI → DI → DI → (DI × DI) × Bool) (p : Nat) (G : Tri DI) (i : Fin 3)
    (mu : Int) (x1 x2 : Int × Int) : Bool :=
  let cd := cellData3 p G i
  let m : DI := ⟨mu, mu⟩
  let r := ev cd.u01 (mul p m cd.b0) (mul p m cd.b1)
  ile 0 mu && cd.ok && r.2 && inClaim x1 r.1.1 && inClaim x2 r.1.2

/-- **The node at index `a`** of cell `i`, with the grid's local conditions of `K4.nodeAt`. -/
def nodeAtXi (ev : DI → DI → DI → (DI × DI) × Bool) (p : Nat) (G : Tri DI) (i : Fin 3)
    (mus : List Int) (c1 c2 : List (Int × Int)) (a : Nat) : Bool :=
  match mus[a]?, c1[a]?, c2[a]? with
  | some m, some x, some y =>
    (if a == 0 then ile m 0 && ile 0 m else true) &&
      (match mus[a + 1]? with
        | some m' => ile m m'
        | none => true) &&
      nodeChkXi ev p G i m x y
  | _, _, _ => false

/-- **A run of `k` consecutive nodes** `a, …, a + k − 1` of cell `i`; the grid and the two claim
lists have one length. -/
def nodeRunXi (ev : DI → DI → DI → (DI × DI) × Bool) (p : Nat) (G : Tri DI) (i : Fin 3)
    (mus : List Int) (c1 c2 : List (Int × Int)) (a : Nat) : Nat → Bool
  | 0 => mus.length == c1.length && mus.length == c2.length
  | k + 1 => nodeAtXi ev p G i mus c1 c2 a && nodeRunXi ev p G i mus c1 c2 (a + 1) k

/-- `nodeRunXi` on the flat corner data of `decodeGeo3`. -/
def nodeRunXiL (ev : DI → DI → DI → (DI × DI) × Bool) (p : Nat) (geo : List Int) (i : Fin 3)
    (mus : List Int) (c1 c2 : List (Int × Int)) (a k : Nat) : Bool :=
  match decodeGeo3 geo with
  | some C => nodeRunXi ev p C.GF i mus c1 c2 a k
  | none => false

/-! ## The bracket -/

/-- `cellSumA` summed over the three cells of a 3-code, with one pair of weight lists. -/
def sumA3 (p : Nat) (claims : Tri (List (Int × Int))) (Wp Wm : List (Int × Int)) : Option Int :=
  match cellSumA p claims.v0 Wp Wm, cellSumA p claims.v1 Wp Wm, cellSumA p claims.v2 Wp Wm with
  | some a, some b, some c => some (a + b + c)
  | _, _, _ => none

/-- **The lower end of `Ξ(F)`** (scale `2^p`): the brackets of `A₁` and `A₂` against the layer
weights `w₁ = wXi 5 1` (weights `W1p`, `W1m`) and `w₂ = wXi 5 2` (`W2p`, `W2m`). -/
def lowerOfXi (p : Nat) (c1 c2 : Tri (List (Int × Int))) (W1p W1m W2p W2m : List (Int × Int)) :
    Option Int :=
  match sumA3 p c1 W1p W1m, sumA3 p c2 W2p W2m with
  | some a, some b => some (a + b)
  | _, _ => none

/-- **The point-value check of a 3-code**: the lower end exists and is at least `floor`. -/
def xiPointChk (p : Nat) (c1 c2 : Tri (List (Int × Int))) (W1p W1m W2p W2m : List (Int × Int))
    (floor : Int) : Bool :=
  match lowerOfXi p c1 c2 W1p W1m W2p W2m with
  | some L => ile floor L
  | none => false

end Sausage.Small.P55
