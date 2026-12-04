import SausageLean.Cert.Union3

/-!
# The k = 4 node evaluator: the S² node value of a Voronoi slice by latitude bands, lens formula only

STATUS: LIVE — the production node evaluator for `lem:small` at k = 4 (route (L′), decided by measurement
by lane `k4eval`; this module by lane `k4fin`, 2026-10-12). Its soundness theorems `regionLat3_sound` and
`regionL_sound` are in `Small/K4LatSound.lean`; the real analysis behind them is spread over the
`Small/K4Lat*.lean` modules named there. Consumers: the k = 4 node check (`K4Check`) calls `regionL`.

## What is computed

The node (`sliceS_eq_region`): `S = s{w ∈ S² : ⟨w, n_j⟩ ≤ c_j, j = 0, 1, 2}` for unit `n_j` with Gram cosines
`g_jk` and thresholds `c_j ≥ 0`, as a fraction of `4π`. With the caps `C_j = {⟨w, n_j⟩ ≥ c_j}`,
`S = 1 − Σ cap_j + Σ lens_jk − T` (inclusion–exclusion, steradians, divided by `4π`) and
`T = s(C₀ ∩ C₁ ∩ C₂) = lens₁₂ − T_b`, `T_b = s(C₁ ∩ C₂ ∩ {⟨w, n₀⟩ < c₀})`.

In latitude coordinates about `n₀` (height `z = ⟨w, n₀⟩`), the slice at height `z` is a circle on which
`C_j` (`j = 1, 2`) cuts an arc of half-width `β_j(z) = arccos κ_j(z)`,
`κ_j(z) = (c_j − z h_j)/(ρ_j √(1 − z²))`, `h_j = g₀ⱼ`, `ρ_j = √(1 − h_j²)`, the two arcs' centres `δ` apart
(`cos δ = (g₁₂ − h₁ h₂)/(ρ₁ ρ₂)`). So `T_b = (1/4π) ∫_{−1}^{c₀} ov(z) dz` where
`ov = |[−β₁, β₁] ∩ [δ − β₂, δ + β₂]|` (an arc-length on the circle `ℝ/2πℤ`) is piecewise LINEAR in
`(β₁, β₂, δ, π)`. Its linear branch changes only where two arc endpoints coincide — a point of `∂C₁ ∩ ∂C₂`,
whose two heights are `α h₁ + β h₂ ± √(γ²) √(det G/(1 − g₁₂²))` — or where an arc is clamped to empty or full,
the tangency heights `c_j h_j ± ρ_j s_j`. Between consecutive breakpoints the band integral is therefore a
fixed combination of `∫ β_j dz`, and `∫_{z_a}^{z_b} β_j dz = (ℓ_j(z_a) − ℓ_j(z_b))/2` with `ℓ_j(z)` the
lens (steradians) of the latitude cap `{⟨w, n₀⟩ ≥ z}` and `C_j` — the two-cap lens `Union3.lens2`, whose real
form is census's `lens_eq_Phi`. The linear branch of each band is read off `β₁, β₂` at a dyadic midpoint.
Overlapping breakpoint enclosures are merged into CLUSTERS; inside a cluster the integrand is only bounded
(`0 ≤ ov ≤ 2π`), and the lens at a cluster end is taken from a member whose value is known in closed form
(the ends `−1`, `c₀`; a tangency height) widened by the Lipschitz bound `|ℓ_j'| ≤ 2π`, or from `lens2` at the
end itself.

Every arithmetic step is `Dyadic`/`Fast` interval arithmetic; `.2` is the conjunction of every guard and
decision bit. A refused decision returns bit `false`.

## The guards beyond the measured probe

Four cheap guards make every soundness step LOCAL to a band or a cluster instead of an argument about the
breakpoint sort: every band lies inside `[−1, c₀]` (`bandOv`), every cluster hull is a proper interval
(`sumBands`), and the first cluster reaches `−1` while the last reaches `c₀` (`regionLat3`). They cost a
handful of integer comparisons per node.
-/

namespace Sausage.Small.K4Lat

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3

/-! ## Two caps: the union, for the nodes where one cap is empty -/

/-- The normalised area of the union of two caps (cosine radii `ca, cb`, Gram `g`). -/
def union2 (p sl : Nat) (g ca cb : DI) : DI × Bool :=
  let one := ofInt p 1
  let twoPi := add (piI p) (piI p)
  let s0 := sqrtNN p (sub one (mul p ca ca))
  let s1 := sqrtNN p (sub one (mul p cb cb))
  let r := sqrtNN p (sub one (mul p g g))
  let P := pairOf p sl (eta p) g ca cb s0 s1 r
  let capA := mul p twoPi (sub one ca)
  let capB := mul p twoPi (sub one cb)
  let l := lens2 p twoPi ca cb capA capB P
  let fourPi := add twoPi twoPi
  (divPos p (sub (add capA capB) l.1) fourPi, l.2 && P.guard && ile 1 fourPi.lo)

/-- The node value by a three-cap evaluator `u3` (the complement of the union of three caps), with the
empty-cap cases: a cap `C_j` with `c_j ≥ 1` is empty and its constraint drops. -/
def regionWith (u3 : DI → DI → DI → DI → DI → DI → DI × Bool) (p sl : Nat)
    (g01 g02 g12 c0 c1 c2 : DI) : DI × Bool :=
  let T := twoPow p
  let one := ofInt p 1
  let e0 := ile T c0.lo
  let e1 := ile T c1.lo
  let e2 := ile T c2.lo
  let ok := ile 0 c0.lo && ile 0 c1.lo && ile 0 c2.lo &&
    (e0 || !ile T c0.hi) && (e1 || !ile T c1.hi) && (e2 || !ile T c2.hi)
  let comp (u : DI × Bool) : DI × Bool := (sub one u.1, u.2 && ok)
  match e0, e1, e2 with
  | true, true, true => (one, ok)
  | false, true, true => (halve (add one c0) 1, ok)
  | true, false, true => (halve (add one c1) 1, ok)
  | true, true, false => (halve (add one c2) 1, ok)
  | true, false, false => comp (union2 p sl g12 c1 c2)
  | false, true, false => comp (union2 p sl g02 c0 c2)
  | false, false, true => comp (union2 p sl g01 c0 c1)
  | false, false, false => u3 g01 g02 g12 c0 c1 c2

/-! ## Latitude bands about `n₀`, lens formula only -/

/-- A breakpoint: an enclosure of a height and its kind (`0` the end `−1`, `1` the end `c₀`, `2`/`3` the
upper/lower tangency of circle 1, `4`/`5` of circle 2, `6` a vertex of `∂C₁ ∩ ∂C₂`). -/
structure BP where
  z : DI
  k : Nat

def insBP (b : BP) : List BP → List BP
  | [] => [b]
  | c :: cs => if ile b.z.lo c.z.lo then b :: c :: cs else c :: insBP b cs

/-- Insertion sort by lower ends. -/
def sortBP : List BP → List BP
  | [] => []
  | b :: bs => insBP b (sortBP bs)

/-- A cluster of overlapping breakpoint enclosures: its hull `[lo, hi]` (dyadic) and its members. Bands run
between clusters; inside a cluster the integrand is only bounded (`0 ≤ ov ≤ 2π`). -/
structure Cl where
  lo : Int
  hi : Int
  ks : List BP

/-- Group a list (sorted by lower ends, for the clusters to come out in order) into clusters of
overlapping enclosures. A merged hull is the hull of its members whatever the input order; the order only
decides whether the clusters form a chain, which `sumBands` checks. -/
def clusterize : List BP → List Cl
  | [] => []
  | b :: bs =>
    match clusterize bs with
    | [] => [⟨b.z.lo, b.z.hi, [b]⟩]
    | c :: cs => if ile c.lo b.z.hi then ⟨imin b.z.lo c.lo, imax b.z.hi c.hi, b :: c.ks⟩ :: cs
      else ⟨b.z.lo, b.z.hi, [b]⟩ :: c :: cs

/-- `k · I` for an integer `k`. -/
def scaleI (k : Int) (I : DI) : DI :=
  if ile 0 k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

/-- The data of one side circle `j ∈ {1, 2}` against the axis `n₀`: `h = g₀ⱼ`, `rho = √(1 − h²)`, the
threshold `c = c_j`, `s = √(1 − c²)`, the cap area `cap = 2π(1 − c)`, the lens `L0` of `C₀` and `C_j`, and
the breakpoint kinds of its two tangency heights. -/
structure Side where
  h : DI
  rho : DI
  c : DI
  s : DI
  cap : DI
  L0 : DI × Bool
  kp : Nat
  km : Nat

/-- `ℓ_j` (steradians: the lens of `{⟨w, n₀⟩ ≥ z}` and `C_j`) at the TRUE height of a member whose value
is known in closed form: the end `−1` (`cap_j`), the end `c₀` (`lens(C₀, C_j)`), and the circle's own
tangency heights (`0`, the latitude cap, `cap_j`, or the cover value, by the decided configuration). -/
def knownLens (p : Nat) (twoPi one : DI) (S : Side) (b : BP) : Option (DI × Bool) :=
  if b.k == 0 then some (S.cap, true)
  else if b.k == 1 then some S.L0
  else if b.k == S.kp then
    -- `z₊ = cos(θ − d)`: externally tangent (`h ≤ c`) or the latitude cap inside `C_j` (`c < h`)
    if ile S.h.hi S.c.lo then some (zI, true)
    else if ile (S.c.hi + 1) S.h.lo then some (mul p twoPi (sub one b.z), true)
    else some (zI, false)
  else if b.k == S.km then
    -- `z₋ = cos(θ + d)`: `C_j` inside the latitude cap (`−c ≤ h`) or the two cover the sphere (`h < −c`)
    if ile (isub 0 S.c.lo) S.h.lo then some (S.cap, true)
    else if ile (S.h.hi + 1) (isub 0 S.c.hi) then some (neg (mul p twoPi (add b.z S.c)), true)
    else some (zI, false)
  else none

def firstKnown (p : Nat) (twoPi one : DI) (S : Side) : List BP → Option (DI × Bool)
  | [] => none
  | b :: bs => match knownLens p twoPi one S b with
    | some v => some v
    | none => firstKnown p twoPi one S bs

/-- `ℓ_j` at the cluster end `e` (`up`: the upper end): from a member's closed form, widened by the
Lipschitz bound `|ℓ_j'| ≤ 2π` over the hull (`ℓ_j` is non-increasing); else `lens2` at the point `e`. -/
def lensEnd (p sl : Nat) (twoPi one : DI) (S : Side) (C : Cl) (up : Bool) : DI × Bool :=
  let w := mul p twoPi ⟨isub C.hi C.lo, isub C.hi C.lo⟩
  match firstKnown p twoPi one S C.ks with
  | some v => if up then (⟨isub v.1.lo w.hi, v.1.hi⟩, v.2) else (⟨v.1.lo, v.1.hi + w.hi⟩, v.2)
  | none =>
    let e : Int := if up then C.hi else C.lo
    let z : DI := ⟨e, e⟩
    let sz := sqrtNN p (sub one (mul p z z))
    let P := pairOf p sl (eta p) S.h z S.c sz S.s S.rho
    let L := lens2 p twoPi z S.c (mul p twoPi (sub one z)) S.cap P
    (L.1, L.2 && P.guard)

/-- `κ_j` at a point height `m`, its status (`0`: `β ≡ 0`, `1`: `β ≡ π`, `2`: an arc, `3`: undecided). -/
def kapAt (p : Nat) (one : DI) (S : Side) (m : DI) : DI × Nat :=
  let T := twoPow p
  let den := mul p S.rho (sqrtNN p (sub one (mul p m m)))
  let k := divPos p (sub S.c (mul p m S.h)) den
  let st := if !ile 1 den.lo then 3
    else if ile T k.lo then 0
    else if ile k.hi (isub 0 T) then 1
    else if ile (isub 0 T + 1) k.lo && ile (k.hi + 1) T then 2 else 3
  (k, st)

/-- The linear branch of `ov = |[−β₁, β₁] ∩ [δ − β₂, δ + β₂]|` at `(β₁, β₂)`: coefficients of
`(β₁, β₂, δ, π)` and the decision bit (every deciding form's sign certified). -/
def ovBranch (twoPi b1 b2 dl : DI) : (Int × Int × Int × Int) × Bool :=
  let P := sub (sub b1 b2) dl
  let Q := add (sub b1 b2) dl
  let R := sub (add b1 b2) dl
  let W := sub (add (add b1 b2) dl) twoPi
  let pos (x : DI) : Bool := ile 1 x.lo
  let negv (x : DI) : Bool := ile x.hi (-1)
  let dec (x : DI) : Bool := pos x || negv x
  let first : (Int × Int × Int × Int) × Bool :=
    if negv R then ((0, 0, 0, 0), true)
    else if pos R then
      -- `min(β₁, δ + β₂) − max(−β₁, δ − β₂)`
      let mn : Int × Int × Int × Int := if negv P then (1, 0, 0, 0) else (0, 1, 1, 0)
      let mx : Int × Int × Int × Int := if pos Q then (0, -1, 1, 0) else (-1, 0, 0, 0)
      ((mn.1 - mx.1, mn.2.1 - mx.2.1, mn.2.2.1 - mx.2.2.1, mn.2.2.2 - mx.2.2.2), dec P && dec Q)
    else ((0, 0, 0, 0), false)
  let second : Int × Int × Int × Int := if pos W then (1, 1, 1, -2) else (0, 0, 0, 0)
  let f := first.1
  ((f.1 + second.1, f.2.1 + second.2.1, f.2.2.1 + second.2.2.1, f.2.2.2 + second.2.2.2),
   first.2 && dec W)

/-- `∫_band β_j` over the band from cluster `A` to cluster `B` (as `Δℓ/2`, or `π·width` / `0` where the
arc is the whole circle / empty). -/
def intBeta (p sl : Nat) (twoPi one wd : DI) (S : Side) (st : Nat) (A B : Cl) : DI × Bool :=
  if st == 0 then (zI, true)
  else if st == 1 then (mul p (piI p) wd, true)
  else
    let la := lensEnd p sl twoPi one S A true
    let lb := lensEnd p sl twoPi one S B false
    (halve (sub la.1 lb.1) 1, la.2 && lb.2)

/-- One band, from the upper end of cluster `A` to the lower end of cluster `B`: `∫ ov dz`, its bit. The
band must lie inside `[zlo, zhi]` (the integration range `[−1, c₀]`) and be a proper interval. -/
def bandOv (p sl : Nat) (twoPi one dl : DI) (zlo zhi : Int) (S1 S2 : Side) (A B : Cl) : DI × Bool :=
  let m0 : Int := fdiv (A.hi + B.lo) 2
  let m : DI := ⟨m0, m0⟩
  let mOK := ile (A.hi + 1) m0 && ile (m0 + 1) B.lo && ile zlo A.hi && ile B.lo zhi
  let wd : DI := ⟨isub B.lo A.hi, isub B.lo A.hi⟩
  let k1 := kapAt p one S1 m
  let k2 := kapAt p one S2 m
  let ok0 := mOK && k1.2 != 3 && k2.2 != 3
  if k1.2 == 0 || k2.2 == 0 then (zI, ok0)
  else if k1.2 == 1 && k2.2 == 1 then (mul p twoPi wd, ok0)
  else if k1.2 == 1 then
    let i2 := intBeta p sl twoPi one wd S2 k2.2 A B
    (add i2.1 i2.1, ok0 && i2.2)
  else if k2.2 == 1 then
    let i1 := intBeta p sl twoPi one wd S1 k1.2 A B
    (add i1.1 i1.1, ok0 && i1.2)
  else
    let b1 := Fast.acosFastPt p sl k1.1
    let b2 := Fast.acosFastPt p sl k2.1
    let br := ovBranch twoPi b1.1 b2.1 dl
    let c := br.1
    let i1 := intBeta p sl twoPi one wd S1 2 A B
    let i2 := intBeta p sl twoPi one wd S2 2 A B
    let lin := add (scaleI c.2.2.1 dl) (scaleI c.2.2.2 (piI p))
    (add (add (scaleI c.1 i1.1) (scaleI c.2.1 i2.1)) (mul p lin wd),
     ok0 && b1.2 && b2.2 && br.2 && i1.2 && i2.2)

/-- `[0, 2π·|hull|]`: the bound on `∫ ov` inside a cluster, with the hull required to be a proper interval. -/
def clusterOv (p : Nat) (twoPi : DI) (A : Cl) : DI × Bool :=
  (⟨0, (mul p twoPi ⟨isub A.hi A.lo, isub A.hi A.lo⟩).hi⟩, ile A.lo A.hi)

/-- `∫ ov` over the bands between consecutive clusters, plus `[0, 2π·|hull|]` inside every cluster. -/
def sumBands (p sl : Nat) (twoPi one dl : DI) (zlo zhi : Int) (S1 S2 : Side) : List Cl → DI × Bool
  | A :: B :: rest =>
    let x := bandOv p sl twoPi one dl zlo zhi S1 S2 A B
    let r := sumBands p sl twoPi one dl zlo zhi S1 S2 (B :: rest)
    let inA := clusterOv p twoPi A
    (add (add x.1 inA.1) r.1, x.2 && inA.2 && r.2)
  | [A] => clusterOv p twoPi A
  | [] => (zI, true)

/-- **(L′)**: the three-cap complement `S` by latitude bands about `n₀` (fraction of `4π`) and its bit. -/
def regionLat3 (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : DI × Bool :=
  let T := twoPow p
  let one := ofInt p 1
  let twoPi := add (piI p) (piI p)
  let fourPi := add twoPi twoPi
  let q := pre p sl g01 g02 g12 c0 c1 c2
  let L := lenses p q
  let s1 := sqrtNN p (sub one (mul p c1 c1))
  let s2 := sqrtNN p (sub one (mul p c2 c2))
  let S1 : Side := ⟨g01, q.r01, c1, s1, q.cap1, L.1, 2, 3⟩
  let S2 : Side := ⟨g02, q.r02, c2, s2, q.cap2, L.2.1, 4, 5⟩
  -- the angle between the two arcs' centres
  let dden := mul p q.r01 q.r02
  let dlA := Fast.acosFastPt p sl (divPos p (sub g12 (mul p g01 g02)) dden)
  let dl := dlA.1
  -- tangency heights
  let tp (S : Side) : DI := add (mul p S.c S.h) (mul p S.rho S.s)
  let tm (S : Side) : DI := sub (mul p S.c S.h) (mul p S.rho S.s)
  -- vertex heights of `∂C₁ ∩ ∂C₂`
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
  -- drop the candidates certified outside `[−1, c₀]`; the rest are clustered with the two ends
  let kept := cand.filter (fun b => !(ile (b.z.hi + 1) (isub 0 T) || ile (c0.hi + 1) b.z.lo))
  let bps : List BP := sortBP ([⟨⟨isub 0 T, isub 0 T⟩, 0⟩, ⟨c0, 1⟩] ++ kept)
  let cls := clusterize bps
  -- the first cluster reaches `−1`, the last reaches `c₀`
  let ends := match cls.head?, cls.getLast? with
    | some A, some Z => ile A.lo (isub 0 T) && ile (isub 0 T) A.hi && ile Z.lo c0.lo && ile c0.hi Z.hi
    | _, _ => false
  let ov := sumBands p sl twoPi one dl (isub 0 T) c0.lo S1 S2 cls
  -- `T = lens₁₂ − ∫ ov`, clamped to `[0, min lens]`
  let Tr := sub L.2.2.1 ov.1
  let tmin := imin (imin L.1.1.hi L.2.1.1.hi) L.2.2.1.hi
  let Tc : DI := ⟨imax Tr.lo 0, imin Tr.hi tmin⟩
  let capSum := add (add q.cap0 q.cap1) q.cap2
  let lsum := add (add L.1.1 L.2.1.1) L.2.2.1
  let u := add (sub capSum lsum) Tc
  (sub one (divPos p u fourPi),
   q.guard && L.1.2 && L.2.1.2 && L.2.2.2 && dlA.2 && ile 1 dden.lo && ile 1 den.lo &&
     (meet || apart) && ends && ov.2 && ile 1 fourPi.lo && ile Tc.lo Tc.hi)

/-- **The k = 4 node evaluator**: the node value with the empty-cap cases dispatched to `union2` and the
single-cap closed forms, the three-cap case to `regionLat3`. -/
def regionL (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : DI × Bool :=
  regionWith (regionLat3 p sl) p sl g01 g02 g12 c0 c1 c2

end Sausage.Small.K4Lat
