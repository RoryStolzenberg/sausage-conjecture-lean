import SausageLean.Small.K4Check

/-!
# The node checks of a k = 4 discharged box: kernel checkers (definitions only)

`lowerOf` (`Small/K4Check.lean`) reads shipped enclosures of the Voronoi-slice values `S_i(τ_a)` of
the corner `F` at the nodes `τ_a` of a grid. This file holds the checks that certify those
enclosures, one cell `i` and a run of consecutive nodes per declaration; `Small/K4Glue.lean` holds
their soundness.

**The node value** (`rem:box-ineq`'s point value at `L = 2`, sliced as in Theorem FW). At height
`t = ⟨v, f_i⟩` the slice of the Voronoi cell of `f_i` is the region
`{w ∈ S(f_i^⊥) : ⟨w, n_ij⟩ ≤ μ b_ij, j ≠ i}` of a 2-sphere, with `μ = t/√(1 − t²)`, `n_ij` the unit
vector of `f_j − g_ij f_i`, `g_ij = ⟨f_i, f_j⟩` and `b_ij = (1 − g_ij)/√(1 − g_ij²)`. The normals'
Gram is `⟨n_ij, n_il⟩ = (g_jl − g_ij g_il)/(√(1 − g_ij²) √(1 − g_il²))`. `cellData` encloses these
from the shipped Gram enclosures `GF`; a three-cap evaluator `ev` (argument of the checks) encloses
the region's normalised measure from the normals' Gram and the cosine radii `μ b_ij`.

**The grid.** Nodes are dyadic `μ_a` (scale `2^p`), `τ_a = μ_a/√(1 + μ_a²)`, and the last cell runs
from the last node to `τ = 1`. A node check at index `a` also checks the grid locally: `μ₀ = 0`,
`μ_a ≤ μ_{a+1}`, `μ_a ≥ 0`, and the grid has as many nodes as the cell has claims; so the checks of
every node of a cell certify the whole grid, and no separate grid declaration is needed.

**Neighbours.** Cell `i`'s three neighbours are `j_k = i.succAbove k` (`k = 0, 1, 2`, in increasing
order); `cellGram` reads their pair enclosures from `GF` without an index default.
-/

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI

/-- Cell `i`'s view of the six pair enclosures: `h_k ∋ ⟨f_i, f_{j_k}⟩` for the neighbours
`j_k = i.succAbove k`, and `g_kl ∋ ⟨f_{j_k}, f_{j_l}⟩` for `k < l`. -/
structure CellGram where
  h0 : DI
  h1 : DI
  h2 : DI
  g01 : DI
  g02 : DI
  g12 : DI

/-- The pair enclosures of cell `i` (neighbours `1, 2, 3` / `0, 2, 3` / `0, 1, 3` / `0, 1, 2`). -/
def cellGram (G : Six DI) (i : Fin 4) : CellGram :=
  match i.val with
  | 0 => ⟨G.v01, G.v02, G.v03, G.v12, G.v13, G.v23⟩
  | 1 => ⟨G.v01, G.v12, G.v13, G.v02, G.v03, G.v23⟩
  | 2 => ⟨G.v02, G.v12, G.v23, G.v01, G.v03, G.v13⟩
  | _ => ⟨G.v03, G.v13, G.v23, G.v01, G.v02, G.v12⟩

/-- The data of Voronoi cell `i`: the wall normals' Gram (`n01`, `n02`, `n12`), the `b_ij` of the
three walls (`b0`, `b1`, `b2`), and the guard bit (`√(1 − g_ij²)` and the products of two of them
have positive lower ends, so every division is by a positive enclosure). -/
structure CellData where
  n01 : DI
  n02 : DI
  n12 : DI
  b0 : DI
  b1 : DI
  b2 : DI
  ok : Bool

/-- **The data of Voronoi cell `i`** from the pair enclosures `G`. -/
def cellData (p : Nat) (G : Six DI) (i : Fin 4) : CellData :=
  let c := cellGram G i
  let one := ofInt p 1
  let s0 := sqrtNN p (sub one (mul p c.h0 c.h0))
  let s1 := sqrtNN p (sub one (mul p c.h1 c.h1))
  let s2 := sqrtNN p (sub one (mul p c.h2 c.h2))
  let s01 := mul p s0 s1
  let s02 := mul p s0 s2
  let s12 := mul p s1 s2
  { n01 := divPos p (sub c.g01 (mul p c.h0 c.h1)) s01
    n02 := divPos p (sub c.g02 (mul p c.h0 c.h2)) s02
    n12 := divPos p (sub c.g12 (mul p c.h1 c.h2)) s12
    b0 := divPos p (sub one c.h0) s0
    b1 := divPos p (sub one c.h1) s1
    b2 := divPos p (sub one c.h2) s2
    ok := ile 1 s0.lo && ile 1 s1.lo && ile 1 s2.lo && ile 1 s01.lo && ile 1 s02.lo &&
      ile 1 s12.lo }

/-- **One node**: at `μ = mu / 2^p ≥ 0`, the evaluator's enclosure of cell `i`'s slice value lies
inside the shipped `claim`. `ev` takes the normals' Gram and the three cosine radii `μ b_ij`. -/
def nodeChk (ev : DI → DI → DI → DI → DI → DI → DI × Bool) (p : Nat) (G : Six DI) (i : Fin 4)
    (mu : Int) (claim : Int × Int) : Bool :=
  let cd := cellData p G i
  let m : DI := ⟨mu, mu⟩
  let r := ev cd.n01 cd.n02 cd.n12 (mul p m cd.b0) (mul p m cd.b1) (mul p m cd.b2)
  ile 0 mu && cd.ok && r.2 && ile claim.1 r.1.lo && ile r.1.hi claim.2

/-- **The node at index `a`** of cell `i`: the node check at `μ_a` against `claims[a]`, with the
grid's local conditions `μ₀ = 0` and `μ_a ≤ μ_{a+1}` (when `a + 1` is a node). -/
def nodeAt (ev : DI → DI → DI → DI → DI → DI → DI × Bool) (p : Nat) (G : Six DI) (i : Fin 4)
    (mus : List Int) (claims : List (Int × Int)) (a : Nat) : Bool :=
  match mus[a]?, claims[a]? with
  | some m, some c =>
    (if a == 0 then ile m 0 && ile 0 m else true) &&
      (match mus[a + 1]? with
        | some m' => ile m m'
        | none => true) &&
      nodeChk ev p G i m c
  | _, _ => false

/-- **A run of `k` consecutive nodes** `a, a + 1, …, a + k − 1` of cell `i`, and the grid has one
entry per claim. -/
def nodeRun (ev : DI → DI → DI → DI → DI → DI → DI × Bool) (p : Nat) (G : Six DI) (i : Fin 4)
    (mus : List Int) (claims : List (Int × Int)) (a : Nat) : Nat → Bool
  | 0 => mus.length == claims.length
  | k + 1 => nodeAt ev p G i mus claims a && nodeRun ev p G i mus claims (a + 1) k

/-- `nodeRun` on the flat corner data of `decodeGeo` (the form the node theorems state). -/
def nodeRunL (ev : DI → DI → DI → DI → DI → DI → DI × Bool) (p : Nat) (geo : List Int) (i : Fin 4)
    (mus : List Int) (claims : List (Int × Int)) (a k : Nat) : Bool :=
  match decodeGeo geo with
  | some (C, _) => nodeRun ev p C.GF i mus claims a k
  | none => false

end Sausage.Small.K4
