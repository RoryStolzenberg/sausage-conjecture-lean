import SausageLean.Census.ChkCore
import SausageLean.Small.DPCertBarDefs

/-!
# The per-row semantic check of a `lem:five-norms` census row (kernel-evaluated definitions)

A census row is a `DPCertBar` (the walk, verified by `dpCheckBar`) together with the semantic
literals that tie it to `lem:dp-sound` for the norm kernel of `prop:norm-kernel` (iii) on the
census class of `lem:norm-classes`. `CRow` holds those literals; `rowSemChk` decides, in interval
arithmetic at scale `2^48` (the segment's panel recurrence at `2^64`; the shipped integers are at
`2^40`), every hypothesis of
`lem:dp-sound` that is a property of the data:

* the kernel parameters (`R ∈ {1, 2}` rungs at grid angles, `μ` non-increasing and non-negative,
  `τ = 1`, `L₁ ≤ L₀ ≤ 2√2`, the rung fact `c cos a_R ≤ sin a_R`);
* the class separation `γ = arccos(sepCos ρ_a ρ_b)` of the pair type `(a, b)` of least separation,
  `x₀ ≤ γ/2` and `k C₅(γ/2) < 1`;
* the band bounds `b_i ≤ inf φ` by the band rule of `rem:kern-bands`, split at `π/4`;
* the segment `s ≤ k ∫_0^{x₀} φ dC₅` by a 4096-panel lower sum (`rem:dp-x0`);
* the hole `q_θ h ≤ θ₀ = arccos t(L₁)`, the windows `ĉ_i` (whole range, Boole, or the hole), the
  set `𝒟`, the start `j_s`, the slope bounds `g_i` and `Δ`;
* the charge of `prop:norm-kernel` (iii) and the target.

The floors enter only as thresholds `C̄[m_i + a_i].hi` (`a_i` the certificate's), whose validity
on the class is a hypothesis of the soundness theorem. `censusBandsMatch` ties the literals to the
certificate. The soundness side is `Census/RowSem.lean`.
-/

namespace Sausage.Census.RowChk

open Sausage.Cert Sausage.Cert.DI Sausage.Census.Chk Sausage.Small.DP

/-- The working scale of the interval checks. -/
def PK : Nat := 48

/-- A guarded lookup: `optB o f` is `f x` when `o = some x` and fails on `none`. -/
def optB {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | some x => f x
  | none => false

/-- `∀ i < n, f i`, as a Boolean. -/
def allIdxB (f : Nat → Bool) (n : Nat) : Bool := (List.range n).all f

/-- A strictly increasing list, checked on adjacent pairs. -/
def sortedLtB : List Nat → Bool
  | a :: b :: t => decide (a < b) && sortedLtB (b :: t)
  | _ => true

/-- `a < b` on integers through `ile`. -/
def ilt (a b : Int) : Bool := ile (a + 1) b

/-- `l` cut into blocks of 64 entries (at most `fuel` blocks). -/
def blocks {α : Type} : Nat → List α → List (List α)
  | 0, _ => []
  | fuel + 1, l =>
    match l with
    | [] => []
    | _ :: _ => l.take 64 :: blocks fuel (l.drop 64)

/-- `l[i]?` read through the blocks of `l`: block `i / 64`, entry `i % 64`. In the kernel a lookup
walks `i / 64` block heads and at most 63 entries, instead of `i` entries; the blocks themselves are
one closed term per list, so they are formed once per declaration. -/
def bget {α : Type} (l : List α) (i : Nat) : Option α :=
  ((blocks l.length l)[i / 64]?).bind fun bl => bl[i % 64]?

/-- The semantic literals of one census row. -/
structure CRow where
  /-- the block `(L₁, L₂, L₃)` -/
  blk : BlockLit
  /-- the class counts -/
  c0 : Nat
  c1 : Nat
  c2 : Nat
  J : Nat
  /-- the grid nodes `m_0 < … < m_n = J` -/
  nodes : List Nat
  /-- the grid table `C̄[q] ∋ C₅(qπ/J)` at scale `2^40` -/
  Cbar : List (Int × Int)
  /-- the kernel's `L₀ = L0n/L0d` (`= L₁` for the plain kernel `w_{L₁}`) -/
  L0n : Int
  L0d : Nat
  /-- the rungs `a_1 < … < a_R` as grid indices, `R ∈ {1, 2}` -/
  rungs : List Nat
  /-- `μ_1 ≥ … ≥ μ_R ≥ 0` as rationals `(num, den)` -/
  mu : List (Int × Nat)
  /-- the bound on the number of points of norm below `L₀` -/
  kless : Nat
  /-- the pair type of least separation -/
  ga : Nat
  gb : Nat
  /-- per band `i < n`: `b_i`, `a_i`, `c_i`, `[i ∈ 𝒟]` -/
  bL : List Int
  aL : List Nat
  cL : List Nat
  inDL : List Bool
  lastInD : Bool
  sL : Int
  deltaHi : Int
  target : Int
  charge : Int
  /-- `g_i`, `i ≤ n` (`g_0` includes the factor `2` of `ū₀ − U_{j_s} = 2h`) -/
  gL : List Int
  qth : Nat
  js : Nat

/-- The constant `1`. -/
def oneI : DI := ofInt PK 1
/-- `√2`. -/
def sqrt2I : DI := sqrtNN PK (ofInt PK 2)

/-- `⌈(1 + 5·10⁻⁵) T₅ 2⁴⁰⌉ + 1`, `T₅ = 15/8`: the target of every census row, before the charge. -/
def targetBase : Int := 2061687381297

namespace CRow

variable (R : CRow)

/-- The code size `k`. -/
def k : Nat := R.c0 + R.c1 + R.c2

/-- The number of bands. -/
def n : Nat := R.nodes.length - 1

/-- The count of class `a`. -/
def cnt (a : Nat) : Nat := if a = 0 then R.c0 else if a = 1 then R.c1 else R.c2

/-- `(sin, cos)` at the grid point `qπ/J`. -/
def scAt (q : Nat) : DI × DI := Fast.sinCosTab PK (gridXc PK R.J q) 2

/-- `c = L₀/2`. -/
def cI : DI := ofRat PK R.L0n (2 * R.L0d)
/-- `c₁ = L₁/2`. -/
def c1I : DI := ofRat PK R.blk.n1 (2 * R.blk.d1)

/-- `μ_{r+1}` (list index `r`). -/
def muI (r : Nat) : DI :=
  match R.mu[r]? with
  | some m => ofRat PK m.1 m.2
  | none => ⟨0, 0⟩

/-- `sec a_r` (`a_0 = 0`; `a_r` the `r`-th rung). -/
def secI (r : Nat) : DI :=
  if r = 0 then oneI else divPos PK oneI (R.scAt (R.rungs.getD (r - 1) 0)).2

/-- The guard of `secI`. -/
def secOk : Bool :=
  decide (R.rungs.length = 1) || ilt 0 (R.scAt (R.rungs.getD 0 0)).2.lo

/-- The radius `wRad (2cc)` at a grid point below `π/2` from its `(sin, cos)`. -/
def wRadI (cc : DI) (q : Nat) (S C : DI) : DI :=
  if 4 * q ≤ R.J then minI (divPos PK cc C) sqrt2I
  else minI (minI (divPos PK cc C) sqrt2I) (minI (divPos PK oneI S) sqrt2I)

/-- `I⁵` by repeated squaring (three products). -/
def pow5 (I : DI) : DI := mul PK (mul PK (mul PK I I) (mul PK I I)) I

/-- `C₅(t) = (2 − 3c + c³)/4` at scale `2^p` from `C ∋ c = cos t`, with `3c` exact and
`c³ = c·c²`. -/
def cap5P (p : Nat) (C : DI) : DI :=
  divNat (add (sub (ofInt p 2) ⟨3 * C.lo, 3 * C.hi⟩) (mul p C (mul p C C))) 4

/-- `Kern_μ` from enclosures of the two radii `φ_L = wRad (2c)` and `φ₂ = wRad (2c₁)`. Since
`x ↦ x⁵` is monotone, `K_r⁵ = max{φ₂⁵, min{sec⁵ a_{r−1}, φ_L⁵}}`, so the two fifth powers are
taken once. -/
def kernOf (pL p2 : DI) : DI :=
  let pL5 := pow5 pL
  let p25 := pow5 p2
  let v1 := minI pL5 (add (maxI p25 (minI (pow5 (R.secI 0)) pL5)) (R.muI 0))
  if R.rungs.length = 1 then v1
  else minI v1 (add (maxI p25 (minI (pow5 (R.secI 1)) pL5)) (R.muI 1))

/-- `Kern_μ` at the grid point `qπ/J` (`1` from `π/2` on). -/
def kernI (q : Nat) : DI :=
  if R.J ≤ 2 * q then oneI else
  let SC := R.scAt q
  R.kernOf (R.wRadI R.cI q SC.1 SC.2) (R.wRadI R.c1I q SC.1 SC.2)

/-- The guards of `kernI q`: positive cosine, and positive sine above `π/4`. -/
def kernOk (q : Nat) : Bool :=
  decide (R.J ≤ 2 * q) ||
    (ilt 0 (R.scAt q).2.lo && (decide (4 * q ≤ R.J) || ilt 0 (R.scAt q).1.lo))

/-- The band rule at band `[m, m₁]`: `b ≤ inf φ` (`ν = 0`), split at `π/4`. -/
def bandOk (mi mi1 : Nat) (bi : Int) : Bool :=
  let B := bi * twoPow 8
  if R.J ≤ 2 * mi then ile bi (twoPow 40) else
  (!(decide (4 * mi < R.J)) ||
      (R.kernOk mi && R.kernOk (min mi1 (R.J / 4)) &&
        ile B (minI (R.kernI mi) (R.kernI (min mi1 (R.J / 4)))).lo)) &&
    (!(decide (R.J < 4 * mi1)) ||
      (R.kernOk (max mi (R.J / 4)) && R.kernOk (min mi1 (R.J / 2)) &&
        ile B (minI (R.kernI (max mi (R.J / 4))) (R.kernI (min mi1 (R.J / 2)))).lo))

/-- `t(L₁) = (2/√3 − 1)/L₁`. -/
def tI : DI :=
  divPos PK (sub (divPos PK (ofInt PK 2) (sqrtNN PK (ofInt PK 3))) (ofInt PK 1))
    (ofRat PK R.blk.n1 R.blk.d1)

/-- The guards of `tI`. -/
def tOk : Bool := ilt 0 (sqrtNN PK (ofInt PK 3)).lo && ilt 0 (ofRat PK R.blk.n1 R.blk.d1).lo

/-- The pair cosine `sepCos ρ_a ρ_b` of two classes. -/
def qI (a b : Nat) : DI := sepCosI PK (radI PK (R.blk.rad a)) (radI PK (R.blk.rad b))

/-- The guard of `qI a b`. -/
def qGuard (a b : Nat) : Bool := sepCosOk PK (radI PK (R.blk.rad a)) (radI PK (R.blk.rad b))

/-- The pair type `(a, b)`, `a ≤ b ≤ 2`, occurs in the class. -/
def present (a b : Nat) : Bool :=
  decide (a ≤ b) && decide (b ≤ 2) && decide (1 ≤ R.cnt a) && decide (1 ≤ R.cnt b) &&
    (decide (a ≠ b) || decide (2 ≤ R.cnt a))

/-- `(ga, gb)` is a present pair of largest cosine bound. -/
def gammaOk : Bool :=
  R.present R.ga R.gb && R.qGuard R.ga R.gb && qOk PK (R.qI R.ga R.gb) &&
    ((List.range 3).all fun a => (List.range 3).all fun b =>
      !(R.present a b) || (decide (a = R.ga) && decide (b = R.gb)) ||
        (R.qGuard a b && ile (R.qI a b).hi (R.qI R.ga R.gb).lo))

/-- `x₀ ≤ γ/2`, `4 m₀ ≤ J`, `k C₅(γ/2) < 1`. -/
def x0Ok : Bool :=
  optB R.nodes[0]? fun m0 =>
    let cH := cosHalfI PK (R.qI R.ga R.gb)
    decide (1 ≤ m0) && decide (4 * m0 ≤ R.J) && ile cH.hi (R.scAt m0).2.lo &&
      ilt (mul PK (ofInt PK R.k) (cap5Encl PK cH)).hi (twoPow PK)

/-- The kernel parameters. -/
def kernParamOk : Bool :=
  decide (R.rungs.length = 1 ∨ R.rungs.length = 2) && decide (R.mu.length = R.rungs.length) &&
  decide (1 ≤ R.blk.d1) && decide (1 ≤ R.blk.d2) && decide (1 ≤ R.blk.d3) && decide (1 ≤ R.L0d) &&
  -- `2 ≤ L₁ ≤ L₀`, `L₀² ≤ 8`
  ile (2 * (R.blk.d1 : Int)) R.blk.n1 && ile (R.blk.n1 * R.L0d) (R.L0n * R.blk.d1) &&
  ile (R.L0n * R.L0n) (8 * (R.L0d : Int) * R.L0d) &&
  -- rungs: `0 < a_1 < a_2`, `2 a_R < J`, `c cos a_R ≤ sin a_R`
  sortedLtB (0 :: R.rungs) && decide (2 * R.rungs.getLastD 0 < R.J) &&
  ile (mul PK R.cI (R.scAt (R.rungs.getLastD 0)).2).hi (R.scAt (R.rungs.getLastD 0)).1.lo &&
  R.secOk &&
  -- `μ`: denominators positive, non-increasing, last `≥ 0`
  (R.mu.all fun m => decide (1 ≤ m.2)) &&
  (match R.mu with
    | [m1] => ile 0 m1.1
    | [m1, m2] => ile (m2.1 * m1.2) (m1.1 * m2.2) && ile 0 m2.1
    | _ => false)

/-- The grid point `q h` lies strictly below `θ₀`: `cos(qh) > t(L₁)`. -/
def belowTheta (q : Nat) : Bool := ilt R.tI.hi (R.scAt q).2.lo

/-- `C₅′`-slope bound: `g ≥ mult · (3/4)(π/J) sin³(top h)`. -/
def gOk (top mult : Nat) (g : Int) : Bool :=
  let S := (R.scAt top).1
  let S' : DI := ⟨max S.lo 0, S.hi⟩
  ile (mul PK (mul PK (ofRat PK (3 * mult) 4) (divNat (piI PK) R.J)) (pow PK S' 3)).hi
    (g * twoPow 8)

/-- Band `i < n`. -/
def bandCheckAt (i : Nat) : Bool :=
  optB (bget R.nodes i) fun mi => optB (bget R.nodes (i + 1)) fun mi1 => optB (bget R.bL i) fun bi =>
  optB (bget R.aL i) fun ai => optB (bget R.cL i) fun ci => optB (bget R.inDL i) fun di =>
  optB (bget R.gL i) fun gi => optB (bget R.Cbar mi) fun gm =>
    let kC : Int := (R.k : Int) * gm.2
    R.bandOk mi mi1 bi &&
    -- the threshold `C̄[m_i + a_i].hi ∈ [0, 1]`
    decide (ai + mi ≤ R.J) &&
    (decide (ai = 0) || optB (bget R.Cbar (ai + mi)) fun g => ile 0 g.2 && ile g.2 (twoPow 40)) &&
    -- `ĉ_i = c_i h`: the whole range, Boole, or the hole
    (decide (R.J ≤ ci + mi) ||
      (decide (mi + ci ≤ R.J) && ilt kC (twoPow 40) &&
        optB (bget R.Cbar (mi + ci)) fun g => ile kC g.1) ||
      (R.belowTheta mi && decide (R.J ≤ ci + R.qth))) &&
    -- `𝒟`
    (decide (i = 0) || di || ilt kC (twoPow 40) || R.belowTheta mi) &&
    -- `g_i`
    (if i = 0 then
      R.gOk (min (mi + R.js + 2) (R.J / 2)) 2 gi
    else if R.J ≤ 2 * mi then R.gOk mi 1 gi
    else R.gOk (min (mi + ci) (R.J / 2)) 1 gi)

/-- `Σ_{i<m} |b_i − b_{i+1}| g_{i+1}`. -/
def tvSum (bL gL : List Int) : Nat → Int
  | 0 => 0
  | m + 1 => tvSum bL gL m + |bL.getD m 0 - bL.getD (m + 1) 0| * gL.getD (m + 1) 0

/-- `Σ_m |b_m − b_{m+1}| g_{m+1}` over consecutive pairs, walking the two lists in lockstep (`g`
indexed like `b`). It equals `tvSum b g (b.length − 1)` (`tvGo_eq`). -/
def tvGo : List Int → List Int → Int
  | b0 :: b1 :: bs, _ :: g1 :: gs => |b0 - b1| * g1 + tvGo (b1 :: bs) (g1 :: gs)
  | _, _ => 0

/-- `Δ`: `|b_0| g_0 + Σ_{i=1}^{n−1} |b_{i−1} − b_i| g_i ≤ deltaHi · 2⁴⁰`. -/
def deltaOk : Bool :=
  ile (|R.bL.getD 0 0| * R.gL.getD 0 0 + tvGo R.bL R.gL) (R.deltaHi * twoPow 40)

/-- The start `j_s` (`D6`). -/
def startOk : Bool :=
  optB R.nodes[0]? fun m0 =>
    decide (m0 + R.js + 2 ≤ R.J) &&
    (optB R.Cbar[m0]? fun g0 => optB R.Cbar[m0 + R.js]? fun gj => optB R.Cbar[m0 + R.js + 2]? fun gj2 =>
      ile gj.2 ((R.k : Int) * g0.1) && ile ((R.k : Int) * g0.2) gj2.1)

/-- The scale of the segment's cosine recurrence (`2^64`; `Kern` itself is evaluated at `2^48`). -/
def PR : Nat := 64

/-- `(sin, cos)` at the panel point `t_j = j x₀/4096` (`x₀ = m₀π/J`), at scale `2^64`. -/
def scP (m0 j : Nat) : DI × DI := Fast.sinCosTab PR (gridXc PR (4096 * R.J) (m0 * j)) 2

/-- `(sin, cos)` of `u + v` from those of `u` and of `v` (the angle-addition formulas). -/
def rot (a v : DI × DI) : DI × DI :=
  (add (mul PR a.1 v.2) (mul PR a.2 v.1), sub (mul PR a.2 v.2) (mul PR a.1 v.1))

/-- `Kern` at a panel point below `π/4` (where `wRad = min{c sec, √2}`) from its cosine at
scale `2^64`. -/
def kernC (C : DI) : DI :=
  let C' := halve C 16
  R.kernOf (minI (divPos PK R.cI C') sqrt2I) (minI (divPos PK R.c1I C') sqrt2I)

/-- The panel walk over `fuel` panels. The state is the panel point's `(sin, cos)` (scale `2^64`,
advanced by the rotation by `t_1`), its `Kern` and `C₅`, and the running sum of
`min(K_j, K_{j+1}) · (C₅(t_{j+1}) − C₅(t_j))` (scale `2^48`); `none` on a non-positive cosine. -/
def panelWalk (R : CRow) (m0 : Nat) : Nat → DI × DI → DI → DI → DI → Option DI
  | 0, _, _, _, acc => some acc
  | fuel + 1, sc, k, c5, acc =>
    let sc' := rot sc (R.scP m0 1)
    if ilt 0 (halve sc'.2 16).lo then
      panelWalk R m0 fuel sc' (R.kernC sc'.2) (cap5P PR sc'.2)
        (add acc (mul PK (minI k (R.kernC sc'.2)) (halve (sub (cap5P PR sc'.2) c5) 16)))
    else none

/-- Panels `wB, …, wB + B − 1` of the segment, the walk started from `sinCosTab` at `t_{wB}`. -/
def segChunk (m0 B w : Nat) (acc : DI) : Option DI :=
  if ilt 0 (halve (R.scP m0 (w * B)).2 16).lo then
    R.panelWalk m0 B (R.scP m0 (w * B)) (R.kernC (R.scP m0 (w * B)).2)
      (cap5P PR (R.scP m0 (w * B)).2) acc
  else none

/-- `cnt` consecutive chunks of `B` panels from chunk `w`. -/
def segGo (R : CRow) (m0 B : Nat) : Nat → Nat → DI → Option DI
  | 0, _, acc => some acc
  | cnt + 1, w, acc => (R.segChunk m0 B w acc).bind fun a => segGo R m0 B cnt (w + 1) a

/-- `s ≤ k ∫_0^{x₀} φ dC₅` by 4096 panels, in 8 chunks of 512. -/
def sOk : Bool :=
  optB R.nodes[0]? fun m0 =>
    optB (R.segGo m0 512 8 0 ⟨0, 0⟩) fun tot =>
      ile (R.sL * twoPow 8) (mul PK (ofInt PK R.k) tot).lo

/-- The charge `Σ_r (μ_r − μ_{r+1}) min{2⁴⁰, k^< C̄[a_r].hi} ≤ charge` (exact). -/
def chargeOk : Bool :=
  match R.rungs, R.mu with
  | [q1], [m1] =>
    optB R.Cbar[q1]? fun g1 =>
      ile (m1.1 * min (twoPow 40) ((R.kless : Int) * g1.2)) (R.charge * m1.2)
  | [q1, q2], [m1, m2] =>
    optB R.Cbar[q1]? fun g1 => optB R.Cbar[q2]? fun g2 =>
      ile ((m1.1 * m2.2 - m2.1 * m1.2) * min (twoPow 40) ((R.kless : Int) * g1.2) +
          m2.1 * m1.2 * min (twoPow 40) ((R.kless : Int) * g2.2))
        (R.charge * m1.2 * m2.2)
  | _, _ => false

/-- The shape of the literals. -/
def shapeOk : Bool :=
  decide (1 ≤ R.n) && sortedLtB R.nodes && decide (R.nodes.getLast? = some R.J) &&
  decide (R.J % 4 = 0) && decide (4 ≤ R.J) && decide (R.Cbar.length = R.J + 1) &&
  decide (R.bL.length = R.n) && decide (R.aL.length = R.n) && decide (R.cL.length = R.n) &&
  decide (R.inDL.length = R.n) && decide (R.gL.length = R.n + 1) && decide (1 ≤ R.k) &&
  decide (R.qth ≤ R.J) && R.lastInD

/-- The hole on the grid: `cos(q_θ h) ≥ t(L₁)`, so `q_θ h ≤ θ₀`. -/
def thetaOk : Bool := ile R.tI.hi (R.scAt R.qth).2.lo

/-- The row-level checks other than the bands and the segment. -/
def headOk : Bool :=
  R.shapeOk && R.kernParamOk && R.gammaOk && R.x0Ok && R.tOk && R.thetaOk && R.deltaOk &&
    R.startOk && R.chargeOk && ile targetBase (R.target - R.charge)

/-- **The row's semantic gate.** A certificate module proves its three parts separately (the bands
and the segment in chunks, `bandChunkOk` and `segChunk` from a shipped accumulator). -/
def rowSemChk : Bool := R.headOk && allIdxB R.bandCheckAt R.n && R.sOk

/-- The bands `lo, …, lo + len − 1`. -/
def bandChunkOk (lo len : Nat) : Bool := (List.range' lo len).all R.bandCheckAt

/-- The bands of a certificate against the band literals, in lockstep: per band `b_i`, the node `m_i`,
`a_i`, `c_i`, `[i ∈ 𝒟]`. -/
def matchGo : List BandBar → List Nat → List Int → List Nat → List Nat → List Bool → Bool
  | [], _, _, _, _, _ => true
  | B :: Bs, m :: ms, b :: bs, a :: as, c :: cs, d :: ds =>
    decide (B.b = b) && decide (B.m = m) && decide (B.a = a) && decide (B.c = c) &&
      decide (B.inD = d) && matchGo Bs ms bs as cs ds
  | _ :: _, _, _, _, _, _ => false

/-- **The certificate matches the literals**: scale `2^40`, `J`, `j_s`, `s`, `Δ`, the target,
`[n ∈ 𝒟]`, and per band `b_i`, the node `m_i`, `a_i`, `c_i`, `[i ∈ 𝒟]`. -/
def censusBandsMatch (C : DPCertBar) : Bool :=
  decide (C.p = 40) && decide (C.J = R.J) && decide (C.js = R.js) && decide (C.s = R.sL) &&
  decide (C.deltaHi = R.deltaHi) && decide (C.target = R.target) &&
  decide (C.lastInD = R.lastInD) && decide (C.bands.length = R.n) &&
  matchGo C.bands R.nodes R.bL R.aL R.cL R.inDL

end CRow

/-- `I ∩ [0, 1]` at scale `2^40`. -/
def clamp01c (I : DI) : DI := ⟨max I.lo 0, min I.hi (twoPow 40)⟩

/-- The grid-table check from index `m` on: `C̄[q] ⊇ C₅(qπ/J)`, computed at `2^48` and halved to
`2^40`. A table is checked in chunks, each from its own first index. -/
def famGridChkFrom (J : Nat) : Nat → List (Int × Int) → Bool
  | _, [] => true
  | m, g :: gs =>
    let E := clamp01c (halve (cap5Encl 48 (Fast.sinCosTab 48 (gridXc 48 J m) 2).2) 8)
    ile g.1 E.lo && ile E.hi g.2 && famGridChkFrom J (m + 1) gs

end Sausage.Census.RowChk
