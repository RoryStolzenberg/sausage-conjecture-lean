import SausageLean.Small.P55XiDefs

/-!
# The `(5,5)` box tree of a 4-code: the leaf checkers (definitions only)

The cell `(5,5)` of `lem:small` is certified on 4-codes: `cor:five-from-four` (pass-7c label)
reduces it to a floor `𝔑 ≥ τ` on every 4-code of `S⁴` at separation `γ₀`, and that floor is
proved by covering the six pair angles of a canonically labelled 4-tuple with boxes, as for the
`k = 4` cells (the tree, its walk, SYMM and EMPTY leaves and the canonical labelling are
`Small/K4Check.lean`'s, unchanged). This file holds the `Bool` checkers of the two new leaf kinds,
evaluated by `decide +kernel` on inert dyadic `Int` data; `Small/P55Sound.lean` holds their
soundness.

**The point-value (PV) leaf** (`pv55ChkL`) discharges a box `B` from one shipped corner `F` by
`lem:layer-box` `it:lb-table` (pass-7c label):
`𝔑(E) ≥ 𝔑(F) − Σ_q ∫_{∠F_q}^{∠E_q} max(0, −c)` for a universal rate floor `c`. It checks:
* `cornerChk`, `angLBChk` (`Small/K4Check.lean`): `Gram(F)` dominates every tuple of the box and
  the shipped `a_q` are lower ends of `F`'s angles;
* `gminChk`: every Gram entry of `F` is at most `gramCap = 3/4 + 2⁻²²`, EXACTLY (integer
  arithmetic on the shipped vectors, no rounding), so every angle of `F` is at least the table's
  angle floor `arccos gramCap`;
* `h3Chk`: (H3) at `F`, by the integer Gram determinants of its four triples, again exact;
* the lower end `lowerOfPsi` of `𝔑(F)` (`Small/P55NodeDefs.lean`; the node runs are separate
  declarations, `nodeRunPsiXL` below);
* the charge `chargeAll`: for each pair the integral of `max(0, −c)` over `[a_q, hi_q]`, `c` the
  shipped step table (`tabCharge`; an interval the table does not cover is refused);
* `tau + charge ≤ lower`.

**The region (RL) leaf** (`rl55ChkL`) discharges a box by `lem:region3` (pass-7c label):
`𝔑(E) ≥ Σ_m Ξ(E ∖ e_m) − ½ Σ_q λ(γ_q)`. Per triple `m` (the 3-code `E ∘ m.succAbove`) it ships a
corner `F_m` of three vectors of `ℝ³` with angle lower ends `a` and lower ends `r` of the triple's
three pair rates; `triOk` checks domination, the angle ends, (H3) at `F_m` and each rate claim
against the rate checker `rchk` on the Gram box between the box's upper angles and `F_m`
(`lem:layer-box` `it:lb-box`). The `Ξ` lower ends are `lowerOfXi` (`Small/P55XiDefs.lean`; node
runs in `xiTriChk`), the `λ` upper ends are read from a shipped `λ` table at the box's lower
angles (`lamLookup`), and the leaf passes when the rule's arithmetic clears `tau`.

**Node runs with per-node auxiliary data** (`nodeRunPsiXL`). The `𝔑` node evaluator is a
parameter `ev : Aux → …`, applied at node `a` to the `a`-th entry of a shipped `aux` list, so an
evaluator that consumes per-node data (e.g. shipped `arccos` brackets) serves as well as
`regionLayers` (`Aux = Unit`).

**Data.** As in `Small/K4Check.lean`: flat integer lists, decoded here; every decoder returns
`none` on a malformed or wrongly sized list and every checker turns `none` into `false`. No
default value stands for a missing entry. The rate table is a flat list `l₀ h₀ v₀ l₁ h₁ v₁ …` of
cells `[l, h)` with value `v` (all at scale `2^p`).
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## Node runs of the `𝔑` evaluator with per-node auxiliary data -/

/-- A layer node evaluator taking per-node auxiliary data of type `Aux`. -/
abbrev LayerEvX (Aux : Type) : Type :=
  Aux → DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool

/-- **The node at index `a`** of cell `i`: `nodeAtPsi` with the evaluator `ev x`, `x = aux[a]`. -/
def nodeAtPsiX {Aux : Type} (ev : LayerEvX Aux) (p : Nat) (G : Six DI) (i : Fin 4)
    (mus : List Int) (aux : List Aux) (cS c2 c3 : List (Int × Int)) (a : Nat) : Bool :=
  match aux[a]? with
  | some x => nodeAtPsi (ev x) p G i mus cS c2 c3 a
  | none => false

/-- **A run of `k` consecutive nodes** `a, …, a + k − 1` of cell `i`; the grid, the auxiliary data
and the three claim lists have one length. -/
def nodeRunPsiX {Aux : Type} (ev : LayerEvX Aux) (p : Nat) (G : Six DI) (i : Fin 4)
    (mus : List Int) (aux : List Aux) (cS c2 c3 : List (Int × Int)) (a : Nat) : Nat → Bool
  | 0 => mus.length == aux.length && mus.length == cS.length && mus.length == c2.length &&
      mus.length == c3.length
  | k + 1 =>
    nodeAtPsiX ev p G i mus aux cS c2 c3 a && nodeRunPsiX ev p G i mus aux cS c2 c3 (a + 1) k

/-- `nodeRunPsiX` on the flat corner data of `decodeGeo` (the form the node theorems state). -/
def nodeRunPsiXL {Aux : Type} (ev : LayerEvX Aux) (p : Nat) (geo : List Int) (i : Fin 4)
    (mus : List Int) (aux : List Aux) (cS c2 c3 : List (Int × Int)) (a k : Nat) : Bool :=
  match decodeGeo geo with
  | some (C, _) => nodeRunPsiX ev p C.GF i mus aux cS c2 c3 a k
  | none => false

/-! ## Exact checks on the shipped vectors -/

/-- `⟨x, y⟩` of two shipped vectors of `ℝ⁴`, exactly (integers at scale `2^{2p}`). -/
def dot4I (x y : Four Int) : Int := x.v0 * y.v0 + x.v1 * y.v1 + x.v2 * y.v2 + x.v3 * y.v3

/-- `⟨x, y⟩` of two shipped vectors of `ℝ³`, exactly. -/
def dot3I (x y : Tri Int) : Int := x.v0 * y.v0 + x.v1 * y.v1 + x.v2 * y.v2

/-- `gramCap = 3/4 + 2⁻²²` at scale `2^22`. -/
def gramCapNum : Int := 3145729

/-- **`g / √(n_x n_y) ≤ gramCap`, exactly**, for `g = ⟨x, y⟩`, `n_x = ‖x‖²`, `n_y = ‖y‖²` (integers
at one scale): `g ≤ 0`, or `2^44 g² ≤ gramCapNum² n_x n_y`. -/
def capOk (g nx ny : Int) : Bool :=
  ile g 0 || ile (g * g * twoPow 44) (gramCapNum * gramCapNum * nx * ny)

/-- **The angle floor at the corner**: every Gram cosine of `f_i = x_i/‖x_i‖` is at most
`gramCap`, so every angle of the corner is at least `arccos gramCap`. -/
def gminChk (X : Four (Four Int)) : Bool :=
  let n0 := dot4I X.v0 X.v0
  let n1 := dot4I X.v1 X.v1
  let n2 := dot4I X.v2 X.v2
  let n3 := dot4I X.v3 X.v3
  capOk (dot4I X.v0 X.v1) n0 n1 && capOk (dot4I X.v0 X.v2) n0 n2 &&
    capOk (dot4I X.v0 X.v3) n0 n3 && capOk (dot4I X.v1 X.v2) n1 n2 &&
    capOk (dot4I X.v1 X.v3) n1 n3 && capOk (dot4I X.v2 X.v3) n2 n3

/-- The determinant of the matrix with rows `(a, b, c)`, `(d, e, f)`, `(g, h, i)`. -/
def det3 (a b c d e f g h i : Int) : Int :=
  isub (a * isub (e * i) (f * h) + c * isub (d * h) (e * g)) (b * isub (d * i) (f * g))

/-- The Gram determinant of three vectors of `ℝ⁴`, exactly (scale `2^{6p}`). -/
def gramDet4 (x y z : Four Int) : Int :=
  det3 (dot4I x x) (dot4I x y) (dot4I x z) (dot4I x y) (dot4I y y) (dot4I y z)
    (dot4I x z) (dot4I y z) (dot4I z z)

/-- The Gram determinant of three vectors of `ℝ³`, exactly. -/
def gramDet3 (x y z : Tri Int) : Int :=
  det3 (dot3I x x) (dot3I x y) (dot3I x z) (dot3I x y) (dot3I y y) (dot3I y z)
    (dot3I x z) (dot3I y z) (dot3I z z)

/-- **(H3) at a 4-corner**: every three of the shipped vectors have a positive Gram determinant,
so they are linearly independent. -/
def h3Chk (X : Four (Four Int)) : Bool :=
  ile 1 (gramDet4 X.v0 X.v1 X.v2) && ile 1 (gramDet4 X.v0 X.v1 X.v3) &&
    ile 1 (gramDet4 X.v0 X.v2 X.v3) && ile 1 (gramDet4 X.v1 X.v2 X.v3)

/-- **(H3) at a 3-corner.** -/
def h3Chk3 (X : Tri (Tri Int)) : Bool := ile 1 (gramDet3 X.v0 X.v1 X.v2)

/-! ## The rate table and its charge -/

/-- **The rate table as a function**: on the cell `[l/2^p, h/2^p)` of the flat list
`l₀ h₀ v₀ l₁ h₁ v₁ …` it is `v/2^p` (the first cell containing the angle wins), and `0` outside
every cell. -/
noncomputable def tableFun (p : ℕ) : List Int → ℝ → ℝ
  | l :: h :: v :: rest, γ =>
    if (l : ℝ) / 2 ^ p ≤ γ ∧ γ < (h : ℝ) / 2 ^ p then (v : ℝ) / 2 ^ p else tableFun p rest γ
  | _, _ => 0

/-- `Σ_cells |[l, h) ∩ [a, b]| · max(0, −v)` (scale `2^{2p}`): the integral of `max(0, −c)` over
`[a, b]` when the cells are disjoint, and an upper end of it in every case. -/
def tabNeg : List Int → Int → Int → Int
  | l :: h :: v :: rest, a, b =>
    imax 0 (isub (imin h b) (imax l a)) * imax 0 (isub 0 v) + tabNeg rest a b
  | _, _, _ => 0

/-- The cells after an end `e`: each starts at the previous end and is non-empty; the last end, or
`none` (structural recursion, so the kernel evaluates it). -/
def tabEndFrom : Int → List Int → Option Int
  | e, [] => some e
  | e, l :: h :: _ :: rest => if ile e l && ile l e && ile (l + 1) h then tabEndFrom h rest else none
  | _, _ => none

/-- The table's cells are non-empty and consecutive (each cell's `h` is the next cell's `l`); the
last `h`, or `none`. -/
def tabEnd : List Int → Option Int
  | l :: h :: _ :: rest => if ile (l + 1) h then tabEndFrom h rest else none
  | _ => none

/-- **The charge of one pair** (scale `2^p`): an upper end of `∫_{a/2^p}^{b/2^p} max(0, −c)`;
`none` unless the table is well formed and covers `[a, b]`. -/
def tabCharge (p : Nat) (tab : List Int) (a b : Int) : Option Int :=
  match tab, tabEnd tab with
  | l :: _, some e =>
    if ile l a && ile a b && ile b e then some (cdiv (tabNeg tab a b) (twoPow p)) else none
  | _, _ => none

/-- **The charge of the six pairs**, `Σ_q ∫_{a_q}^{hi_q} max(0, −c)`. -/
def chargeAll (p : Nat) (tab : List Int) (a hi : Six Int) : Option Int :=
  match tabCharge p tab a.v01 hi.v01, tabCharge p tab a.v02 hi.v02, tabCharge p tab a.v03 hi.v03,
      tabCharge p tab a.v12 hi.v12, tabCharge p tab a.v13 hi.v13, tabCharge p tab a.v23 hi.v23 with
  | some x0, some x1, some x2, some x3, some x4, some x5 => some (x0 + x1 + x2 + x3 + x4 + x5)
  | _, _, _, _, _, _ => none

/-! ## The point-value leaf -/

/-- The six partitions of `decodeGeo` are empty (the PV leaf's charge needs none). -/
def partsEmpty (parts : Six (List Int)) : Bool :=
  parts.v01.isEmpty && parts.v02.isEmpty && parts.v03.isEmpty && parts.v12.isEmpty &&
    parts.v13.isEmpty && parts.v23.isEmpty

/-- **A point-value leaf**: the corner dominates the box with distinct points, the angle lower
ends hold, the corner clears the angle floor and (H3) exactly, and `tau + charge ≤ lower` for the
lower end of `𝔑(F)` and the table charge. The weight lists are not tied to `d = 5` here: the
soundness lemma's hypothesis `PsiWeights` names the weights. -/
def pv55Chk (p : Nat) (tab : List Int) (B : Box) (C : Corner) (parts : Six (List Int))
    (cS c2 c3 : Four (List (Int × Int))) (Wp Wm W2p W2m W3p W3m : List (Int × Int))
    (tau : Int) : Bool :=
  match lowerOfPsi p cS c2 c3 Wp Wm W2p W2m W3p W3m, chargeAll p tab C.a B.hi with
  | some L, some Ch =>
    partsEmpty parts && cornerChk p 1 C.GF B.lo && angLBChk p C.GF C.a && gminChk C.X &&
      h3Chk C.X && ile (tau + Ch) L
  | _, _ => false

/-- `pv55Chk` on flat data: the box's twelve integers and the corner data of `decodeGeo`. -/
def pv55ChkL (p : Nat) (tab box geo : List Int) (cS c2 c3 : Four (List (Int × Int)))
    (Wp Wm W2p W2m W3p W3m : List (Int × Int)) (tau : Int) : Bool :=
  match Box.ofList box, decodeGeo geo with
  | some B, some (C, parts) => pv55Chk p tab B C parts cS c2 c3 Wp Wm W2p W2m W3p W3m tau
  | _, _ => false

/-! ## The region leaf -/

/-- **A rate checker for 3-codes**: from enclosures `(lo, hi)` (scale `2^p`) of the three Gram
cosines in the pair order `(0,1), (0,2), (1,2)`, a pair `q`, a claimed lower end `r` and its
certificate data, `true` claims `r/2^p ≤ R^Ξ_q` at every (H3) 3-code of the Gram box. -/
abbrev RateChk3 : Type := Tri (Int × Int) → Fin 3 → Int → List Int → Bool

/-- The pair of the 4-code holding pair `q` of triple `m` (the 3-code `e ∘ m.succAbove`). -/
def triPair (m : Fin 4) (q : Fin 3) : Fin 6 :=
  match m.val, q.val with
  | 0, 0 => 3
  | 0, 1 => 4
  | 0, _ => 5
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, _ => 5
  | 2, 0 => 0
  | 2, 1 => 2
  | 2, _ => 4
  | _, 0 => 0
  | _, 1 => 1
  | _, _ => 3

/-- **One pair of a triple's corner**: domination (`cos lo ≤ ⟨f, f′⟩ < 1`), the angle lower end
(`0 ≤ a ≤ π`, `⟨f, f′⟩ ≤ cos a`) and the rate claim on the Gram box `G`. -/
def triPairOk (p : Nat) (rchk : RateChk3) (G : Tri (Int × Int)) (q : Fin 3) (lo : Int) (g : DI)
    (a r : Int) (cert : List Int) : Bool :=
  ile (cosUp p lo) g.lo && ile g.hi (isub (twoPow p) 1) && ile 0 a && ile a (piI p).lo &&
    ile g.hi (cosPtD p a).lo && rchk G q r cert

/-- **The Gram box of triple `m`'s path**: per pair, from `cos` of the box's upper angle to the
corner's upper end. Every 3-code whose Gram lies between a tuple of the box and the corner is in
it. -/
def triBox (p : Nat) (B : Box) (m : Fin 4) (GF : Tri DI) : Tri (Int × Int) :=
  ⟨(cosDn p (B.hi.get (triPair m 0)), GF.v0.hi), (cosDn p (B.hi.get (triPair m 1)), GF.v1.hi),
    (cosDn p (B.hi.get (triPair m 2)), GF.v2.hi)⟩

/-- **The corner of triple `m`**: each pair passes `triPairOk` on the Gram box `triBox`, and (H3)
holds at the corner. -/
def triOk (p : Nat) (rchk : RateChk3) (B : Box) (m : Fin 4) (C : Corner3) (a r : Tri Int)
    (rc : Tri (List Int)) : Bool :=
  let G := triBox p B m C.GF
  triPairOk p rchk G 0 (B.lo.get (triPair m 0)) C.GF.v0 a.v0 r.v0 rc.v0 &&
    triPairOk p rchk G 1 (B.lo.get (triPair m 1)) C.GF.v1 a.v1 r.v1 rc.v1 &&
    triPairOk p rchk G 2 (B.lo.get (triPair m 2)) C.GF.v2 a.v2 r.v2 rc.v2 && h3Chk3 C.X

/-- **The charge of triple `m`** (scale `2^{2p}`): `Σ_q (hi_q − a_q) max(0, −r_q)`. -/
def triCharge (B : Box) (m : Fin 4) (a r : Tri Int) : Int :=
  isub (B.hi.get (triPair m 0)) a.v0 * imax 0 (isub 0 r.v0) +
    isub (B.hi.get (triPair m 1)) a.v1 * imax 0 (isub 0 r.v1) +
    isub (B.hi.get (triPair m 2)) a.v2 * imax 0 (isub 0 r.v2)

/-- **The `λ` upper end at a pair's lower angle `lo`**: the least `hi` over the table entries
`(g, hi)` with `g ≤ lo`; `none` if there is none. -/
def lamLookup : List (Int × Int) → Int → Option Int
  | [], _ => none
  | e :: rest, lo =>
    match lamLookup rest lo with
    | none => if ile e.1 lo then some e.2 else none
    | some u => if ile e.1 lo then some (imin e.2 u) else some u

/-- **A region leaf** (scale `2^p`; `L_m` the `Ξ` lower ends, `ch_m` the triple charges, `u_q` the
`λ` upper ends): every triple passes `triOk`, and
`2 tau 2^p ≤ 2 (2^p Σ_m L_m − Σ_m ch_m) − 2^p Σ_q u_q`. -/
def rl55Chk (p : Nat) (rchk : RateChk3) (B : Box) (C : Four Corner3) (a r : Four (Tri Int))
    (rc : Four (Tri (List Int))) (c1 c2 : Four (Tri (List (Int × Int))))
    (W1p W1m W2p W2m : List (Int × Int)) (lam : List (Int × Int)) (tau : Int) : Bool :=
  match lowerOfXi p c1.v0 c2.v0 W1p W1m W2p W2m, lowerOfXi p c1.v1 c2.v1 W1p W1m W2p W2m,
      lowerOfXi p c1.v2 c2.v2 W1p W1m W2p W2m, lowerOfXi p c1.v3 c2.v3 W1p W1m W2p W2m,
      lamLookup lam B.lo.v01, lamLookup lam B.lo.v02, lamLookup lam B.lo.v03,
      lamLookup lam B.lo.v12, lamLookup lam B.lo.v13, lamLookup lam B.lo.v23 with
  | some L0, some L1, some L2, some L3, some u0, some u1, some u2, some u3, some u4, some u5 =>
    let T := twoPow p
    let ch := triCharge B 0 a.v0 r.v0 + triCharge B 1 a.v1 r.v1 + triCharge B 2 a.v2 r.v2 +
      triCharge B 3 a.v3 r.v3
    triOk p rchk B 0 C.v0 a.v0 r.v0 rc.v0 && triOk p rchk B 1 C.v1 a.v1 r.v1 rc.v1 &&
      triOk p rchk B 2 C.v2 a.v2 r.v2 rc.v2 && triOk p rchk B 3 C.v3 a.v3 r.v3 rc.v3 &&
      ile (2 * tau * T)
        (isub (2 * isub ((L0 + L1 + L2 + L3) * T) ch) (T * (u0 + u1 + u2 + u3 + u4 + u5)))
  | _, _, _, _, _, _, _, _, _, _ => false

/-- A triple's angle lower ends and rate claims from one flat list `a₀ a₁ a₂ r₀ r₁ r₂`. -/
def decodeAR : List Int → Option (Tri Int × Tri Int)
  | [a0, a1, a2, r0, r1, r2] => some (⟨a0, a1, a2⟩, ⟨r0, r1, r2⟩)
  | _ => none

/-- `rl55Chk` on flat data: the box's twelve integers, per triple the corner data of `decodeGeo3`
and the list of `decodeAR`. -/
def rl55ChkL (p : Nat) (rchk : RateChk3) (box : List Int) (geo ar : Four (List Int))
    (rc : Four (Tri (List Int))) (c1 c2 : Four (Tri (List (Int × Int))))
    (W1p W1m W2p W2m : List (Int × Int)) (lam : List (Int × Int)) (tau : Int) : Bool :=
  match Box.ofList box, decodeGeo3 geo.v0, decodeGeo3 geo.v1, decodeGeo3 geo.v2,
      decodeGeo3 geo.v3, decodeAR ar.v0, decodeAR ar.v1, decodeAR ar.v2, decodeAR ar.v3 with
  | some B, some C0, some C1, some C2, some C3, some x0, some x1, some x2, some x3 =>
    rl55Chk p rchk B ⟨C0, C1, C2, C3⟩ ⟨x0.1, x1.1, x2.1, x3.1⟩ ⟨x0.2, x1.2, x2.2, x3.2⟩ rc c1 c2
      W1p W1m W2p W2m lam tau
  | _, _, _, _, _, _, _, _, _ => false

/-- **The `Ξ` node checks of one triple's corner**: `gramInside3` and one node run per cell over the
whole grid. -/
def xiTriChk (ev : DI → DI → DI → (DI × DI) × Bool) (p : Nat) (geo mus : List Int)
    (c1 c2 : Tri (List (Int × Int))) : Bool :=
  gramInside3L p geo && nodeRunXiL ev p geo 0 mus c1.v0 c2.v0 0 c1.v0.length &&
    nodeRunXiL ev p geo 1 mus c1.v1 c2.v1 0 c1.v1.length &&
    nodeRunXiL ev p geo 2 mus c1.v2 c2.v2 0 c1.v2.length

end Sausage.Small.P55
