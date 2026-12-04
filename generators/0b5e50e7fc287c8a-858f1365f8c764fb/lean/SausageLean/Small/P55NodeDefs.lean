import SausageLean.Small.K4Lat
import SausageLean.Small.K4GlueDefs

/-!
# The `𝔑` point value of a 4-code: the layer node evaluator and the bracket (definitions only)

The point value of `thm:subcode-B` `it:sb-four`'s functional `𝔑` (pass-7c label) at a corner `F`
of a box is sliced exactly as the `k = 4` point value is (`Small/K4GlueDefs.lean`): at height
`t = ⟨v, f_i⟩` about the point `f_i` of `F`, the other three points cut three caps
`C_k = {⟨w, n_k⟩ ≥ μ b_k}` of the slice sphere `S²` (`μ = t/√(1 − t²)`; the normals and the `b_k`
are `cellData`'s). `𝔑` needs three layer areas of those caps (`eq:layers`, pass-7c label): the
complement `S = s(S² ∖ ∪ C_k)` of the union (the `k = 4` slice value), the area
`A₂ = Σ_{k<l} s(C_k ∩ C_l) − 2 s(C₀ ∩ C₁ ∩ C₂)` of the points in exactly two caps or more counted
as in `lem:slice`'s layer identity, and the triple area `A₃ = s(C₀ ∩ C₁ ∩ C₂)`; `s` is the
normalised measure of `S²`.

**The evaluator** (`regionLayers`). It is the `k = 4` evaluator `regionL` (`Small/K4Lat.lean`)
returning two more numbers. Its first component is `regionL`'s value in every branch (the
empty-cap dispatch of `regionWith` unchanged), so `regionL`'s soundness covers `S`. With three caps,
`regionLat3` computes the three lenses `Σ s(C_k ∩ C_l)` and the triple internally; here the
precomputation (`pre`, `lenses`) is done once and shared (`lat3Core` is `regionLat3`'s body after
it, so `regionLat3 = lat3Core ∘ (pre, lenses)` by definition), and the layers are read from `S` and
the lenses: `A₃ = (1 − S) − (Σ cap − Σ lens)/4π` (inclusion–exclusion) and
`A₂ = Σ lens/4π − 2 A₃`. With two caps the lens is `cap_k + cap_l − union` and `A₃ = 0`; with one
cap or none both are `0`.

**The bracket** (`lowerOfPsi`). In the layer basis (`Small/P55Slice.lean`'s `wPsiB`, with `A₀ = 1`,
`A₁ = 1 − S` and `∫_0^1 wK4 5 = 0`),
`𝔑 = Σ_i ∫_0^1 [(4/3) w S_i + w₂ A₂^{(i)} + w₃ A₃^{(i)}] dt` with `w = wK4 5` (the `k = 4` slice
weight), `w₂ = wPsiB 5 2` and `w₃ = wPsiB 5 3`. `S` is non-decreasing in `t` and is bracketed by
`K4.lowerOf`; `A₂`, `A₃` are non-increasing (`layerA_antitone`), so on a cell `[τ_a, τ_{a+1}]` the
positive part of a weight meets the right node's value and the negative part the left node's
(`cellSumA`). The last cell ends at `t = 1`, where `A_m = 0` for `m ≥ 1`. Each weight enters only
through lower ends of its cell integrals `∫ w₊`, `∫ w₋`.

**Data.** As in `Small/K4Check.lean`: the corner is `decodeGeo`'s, the node grid is dyadic `μ_a`
at scale `2^p`, and the claims are `(lo, hi)` pairs at scale `2^p`, one list per cell and layer.
Every malformed input is a refusal.
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3 Sausage.Small.K4 Sausage.Small.K4Lat

/-! ## The three-cap layers -/

/-- `regionLat3`'s body after its precomputation `q = pre …` and `L = lenses p q`: the node value
`S` and its bit (`regionLat3_eq_core`). -/
def lat3Core (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) (q : Pre)
    (L : (DI × Bool) × (DI × Bool) × (DI × Bool)) : DI × Bool :=
  let T := twoPow p
  let one := ofInt p 1
  let twoPi := add (piI p) (piI p)
  let fourPi := add twoPi twoPi
  let s1 := sqrtNN p (sub one (mul p c1 c1))
  let s2 := sqrtNN p (sub one (mul p c2 c2))
  let S1 : Side := ⟨g01, q.r01, c1, s1, q.cap1, L.1, 2, 3⟩
  let S2 : Side := ⟨g02, q.r02, c2, s2, q.cap2, L.2.1, 4, 5⟩
  let dden := mul p q.r01 q.r02
  let dlA := Fast.acosFastPt p sl (divPos p (sub g12 (mul p g01 g02)) dden)
  let dl := dlA.1
  let tp (S : Side) : DI := add (mul p S.c S.h) (mul p S.rho S.s)
  let tm (S : Side) : DI := sub (mul p S.c S.h) (mul p S.rho S.s)
  let den := sub one (mul p g12 g12)
  let al := divPos p (sub c1 (mul p g12 c2)) den
  let be := divPos p (sub c2 (mul p g12 c1)) den
  let gam2 := sub (sub one (mul p al c1)) (mul p be c2)
  let t3 := mul p (mul p g01 g02) g12
  let detG := sub (sub (sub (add one (add t3 t3)) (mul p g01 g01)) (mul p g02 g02)) (mul p g12 g12)
  let meet := ile 1 gam2.lo
  let apart := ile gam2.hi (-1)
  let zc := add (mul p al g01) (mul p be g02)
  let off := mul p (sqrtNN p gam2) (sqrtNN p (divPos p detG den))
  let verts : List BP := if meet then [⟨add zc off, 6⟩, ⟨sub zc off, 6⟩] else []
  let cand : List BP := [⟨tp S1, 2⟩, ⟨tm S1, 3⟩, ⟨tp S2, 4⟩, ⟨tm S2, 5⟩] ++ verts
  let kept := cand.filter (fun b => !(ile (b.z.hi + 1) (isub 0 T) || ile (c0.hi + 1) b.z.lo))
  let bps : List BP := sortBP ([⟨⟨isub 0 T, isub 0 T⟩, 0⟩, ⟨c0, 1⟩] ++ kept)
  let cls := clusterize bps
  let ends := match cls.head?, cls.getLast? with
    | some A, some Z =>
      ile A.lo (isub 0 T) && ile (isub 0 T) A.hi && ile Z.lo c0.lo && ile c0.hi Z.hi
    | _, _ => false
  let ov := sumBands p sl twoPi one dl (isub 0 T) c0.lo S1 S2 cls
  let Tr := sub L.2.2.1 ov.1
  let tmin := imin (imin L.1.1.hi L.2.1.1.hi) L.2.2.1.hi
  let Tc : DI := ⟨imax Tr.lo 0, imin Tr.hi tmin⟩
  let capSum := add (add q.cap0 q.cap1) q.cap2
  let lsum := add (add L.1.1 L.2.1.1) L.2.2.1
  let u := add (sub capSum lsum) Tc
  (sub one (divPos p u fourPi),
   q.guard && L.1.2 && L.2.1.2 && L.2.2.2 && dlA.2 && ile 1 dden.lo && ile 1 den.lo &&
     (meet || apart) && ends && ov.2 && ile 1 fourPi.lo && ile Tc.lo Tc.hi)

/-- **Three caps**: `(S, A₂, A₃)` and the bit, with the precomputation shared. `S` and the bit are
`regionLat3`'s; `A₃ = (1 − S) − (Σ cap − Σ lens)/4π` and `A₂ = Σ lens/4π − 2 A₃`. -/
def lat3Layers (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : (DI × DI × DI) × Bool :=
  let one := ofInt p 1
  let twoPi := add (piI p) (piI p)
  let fourPi := add twoPi twoPi
  let q := pre p sl g01 g02 g12 c0 c1 c2
  let L := lenses p q
  let R := lat3Core p sl g01 g02 g12 c0 c1 c2 q L
  let capSum := add (add q.cap0 q.cap1) q.cap2
  let lsum := add (add L.1.1 L.2.1.1) L.2.2.1
  let A3 := sub (sub one R.1) (divPos p (sub capSum lsum) fourPi)
  let A2 := sub (divPos p lsum fourPi) (add A3 A3)
  ((R.1, A2, A3), R.2)

/-- **The layer node evaluator**: `(S, A₂, A₃)` of the caps `C_k = {⟨w, n_k⟩ ≥ c_k}` (Gram of the
normals `g01, g02, g12`, cosine radii `c0, c1, c2`), and its bit. The dispatch is `regionWith`'s: a
cap with `c_k ≥ 1` is empty. -/
def regionLayers (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : (DI × DI × DI) × Bool :=
  let T := twoPow p
  let one := ofInt p 1
  let e0 := ile T c0.lo
  let e1 := ile T c1.lo
  let e2 := ile T c2.lo
  let ok := ile 0 c0.lo && ile 0 c1.lo && ile 0 c2.lo &&
    (e0 || !ile T c0.hi) && (e1 || !ile T c1.hi) && (e2 || !ile T c2.hi)
  let two (g ca cb : DI) : (DI × DI × DI) × Bool :=
    let U := union2 p sl g ca cb
    ((sub one U.1, sub (add (halve (sub one ca) 1) (halve (sub one cb) 1)) U.1, zI), U.2 && ok)
  match e0, e1, e2 with
  | true, true, true => ((one, zI, zI), ok)
  | false, true, true => ((halve (add one c0) 1, zI, zI), ok)
  | true, false, true => ((halve (add one c1) 1, zI, zI), ok)
  | true, true, false => ((halve (add one c2) 1, zI, zI), ok)
  | true, false, false => two g12 c1 c2
  | false, true, false => two g02 c0 c2
  | false, false, true => two g01 c0 c1
  | false, false, false => lat3Layers p sl g01 g02 g12 c0 c1 c2

/-! ## The node checks of the four cells -/

/-- An enclosure `I` lies inside the claim `c = (lo, hi)`. -/
def inClaim (c : Int × Int) (I : DI) : Bool := ile c.1 I.lo && ile I.hi c.2

/-- **One node**: at `μ = mu / 2^p ≥ 0`, the evaluator's enclosures of cell `i`'s `S`, `A₂`, `A₃`
lie inside the claims `cS`, `c2`, `c3` (the `k = 4` `nodeChk` with two more layers). -/
def nodeChkPsi (ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool) (p : Nat) (G : Six DI)
    (i : Fin 4) (mu : Int) (cS c2 c3 : Int × Int) : Bool :=
  let cd := cellData p G i
  let m : DI := ⟨mu, mu⟩
  let r := ev cd.n01 cd.n02 cd.n12 (mul p m cd.b0) (mul p m cd.b1) (mul p m cd.b2)
  ile 0 mu && cd.ok && r.2 && inClaim cS r.1.1 && inClaim c2 r.1.2.1 && inClaim c3 r.1.2.2

/-- **The node at index `a`** of cell `i`, with the grid's local conditions of `K4.nodeAt`. -/
def nodeAtPsi (ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool) (p : Nat) (G : Six DI)
    (i : Fin 4) (mus : List Int) (cS c2 c3 : List (Int × Int)) (a : Nat) : Bool :=
  match mus[a]?, cS[a]?, c2[a]?, c3[a]? with
  | some m, some x, some y, some z =>
    (if a == 0 then ile m 0 && ile 0 m else true) &&
      (match mus[a + 1]? with
        | some m' => ile m m'
        | none => true) &&
      nodeChkPsi ev p G i m x y z
  | _, _, _, _ => false

/-- **A run of `k` consecutive nodes** `a, …, a + k − 1` of cell `i`; the grid and the three claim
lists have one length. -/
def nodeRunPsi (ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool) (p : Nat) (G : Six DI)
    (i : Fin 4) (mus : List Int) (cS c2 c3 : List (Int × Int)) (a : Nat) : Nat → Bool
  | 0 => mus.length == cS.length && mus.length == c2.length && mus.length == c3.length
  | k + 1 => nodeAtPsi ev p G i mus cS c2 c3 a && nodeRunPsi ev p G i mus cS c2 c3 (a + 1) k

/-- `nodeRunPsi` on the flat corner data of `decodeGeo` (the form the node theorems state). -/
def nodeRunPsiL (ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool) (p : Nat)
    (geo : List Int) (i : Fin 4) (mus : List Int) (cS c2 c3 : List (Int × Int)) (a k : Nat) :
    Bool :=
  match decodeGeo geo with
  | some (C, _) => nodeRunPsi ev p C.GF i mus cS c2 c3 a k
  | none => false

/-! ## The bracket -/

/-- The lower end of one cell's `∫_{cell} w A` for a NON-INCREASING `A` with `A ≥ aLo` at the cell's
right node and `A ≤ aHi` at its left node, from the lower ends `wp.1 ≥ 0 ≥ wm.1` of `∫ w₊`, `∫ w₋`:
`wp.lo · aLo + wm.lo · aHi`. -/
def cellTermA (p : Nat) (aLo aHi : Int) (wp wm : Int × Int) : Option Int :=
  if ile 0 wp.1 && ile wm.1 0 then
    some ((mul p ⟨wp.1, wp.1⟩ ⟨aLo, aLo⟩).lo + (mul p ⟨wm.1, wm.1⟩ ⟨aHi, aHi⟩).lo)
  else none

/-- **The bracket of a non-increasing layer** on one Voronoi cell: claims `A(τ_a) ∈ claim_a`
(cell `a` runs from node `a` to node `a + 1`; the last cell ends at `t = 1`, where `A = 0`) and the
cell weights `Wp`, `Wm` (lower ends read); the lists must have one length. -/
def cellSumA (p : Nat) : List (Int × Int) → List (Int × Int) → List (Int × Int) → Option Int
  | s :: rest, wp :: wps, wm :: wms =>
    match rest, wps, wms with
    | [], [], [] => cellTermA p 0 s.2 wp wm
    | s' :: _, _ :: _, _ :: _ =>
      match cellTermA p s'.1 s.2 wp wm, cellSumA p rest wps wms with
      | some x, some y => some (x + y)
      | _, _ => none
    | _, _, _ => none
  | _, _, _ => none
termination_by structural l => l

/-- `cellSumA` summed over the four Voronoi cells, with one pair of weight lists. -/
def sumA (p : Nat) (claims : Four (List (Int × Int))) (Wp Wm : List (Int × Int)) : Option Int :=
  match cellSumA p claims.v0 Wp Wm, cellSumA p claims.v1 Wp Wm, cellSumA p claims.v2 Wp Wm,
      cellSumA p claims.v3 Wp Wm with
  | some a, some b, some c, some d => some (a + b + c + d)
  | _, _, _, _ => none

/-- **The lower end of `𝔑(F)`** (scale `2^p`): `⌊4 L_S / 3⌋ + L₂ + L₃`, from the bracket `L_S` of
`S` against `w = wK4 5` (weights `Wp`, `Wm`; `K4.lowerOf`) and the brackets `L₂`, `L₃` of `A₂`, `A₃`
against the layer weights `w₂ = wPsiB 5 2`, `w₃ = wPsiB 5 3` (weights `W2p`, `W2m`, `W3p`,
`W3m`). -/
def lowerOfPsi (p : Nat) (cS c2 c3 : Four (List (Int × Int)))
    (Wp Wm W2p W2m W3p W3m : List (Int × Int)) : Option Int :=
  match lowerOf p cS Wp Wm, sumA p c2 W2p W2m, sumA p c3 W3p W3m with
  | some a, some b, some c => some (fdiv (4 * a) 3 + b + c)
  | _, _, _ => none

/-- **The point-value check**: the lower end exists and is at least `floor` (scale `2^p`). -/
def psiPointChk (p : Nat) (cS c2 c3 : Four (List (Int × Int)))
    (Wp Wm W2p W2m W3p W3m : List (Int × Int)) (floor : Int) : Bool :=
  match lowerOfPsi p cS c2 c3 Wp Wm W2p W2m W3p W3m with
  | some L => ile floor L
  | none => false

end Sausage.Small.P55
