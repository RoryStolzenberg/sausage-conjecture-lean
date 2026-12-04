import SausageLean.Cert.TrkDyadic
import SausageLean.Cert.TrkGrid

/-!
# The trkcert leaf checker (Lemma 5.5, `d = 5`; `lean/DEEP-PLAN.md` §2.2–§2.3)

A kernel-reducible re-evaluation of `chain/trkcert_cert.py`'s per-box certificate on dyadic
intervals (`Cert/Dyadic.lean`): for a leaf box `(ℓ, g₂₃, …, g₄₅)` of the innermost family and a
Freudenthal size `n`, a certified lower bound of the scale-free `G(ℓ, g) = E_β[h_ℓ(βᵀMβ)]`
over the box (`leafBound`), the cap clearance of Lemma C (inside `leafBound`), and the
Gram-infeasibility test (`gramInfeasible`). The record's float error model (`REL`, `HERR`, `U`)
is replaced by outward-rounded dyadic arithmetic; the quadratic forms at the integer vertices of
the grid are EXACT `Int` sums. Every verdict is `lb > 0` on an `Int`; a non-positive divisor, a
`q`-range touching `0`, or a Gram row with `g.hi ≤ 0` makes the leaf FAIL (`none`), never pass
(rule 11: absence is `none`, not a number).

The MEANING of each quantity is trkcert §2 / tcread §1 (K1–K3, Lemma C, the chord/Jensen cell
bound, the exact cell mean `(Σq(v_i) + q(Σv_i))/20`, the vertex-interpolation identity with
`Σ_{i<j}λ_iλ_j ≤ 3/8`). The soundness lemma (`checkLeaf = true → ∀ (ℓ, g) ∈ box, G > 0`) is
DEEP-PLAN §2.1 item 9 and is NOT in this file; this file is the arithmetic and its cost.
No `partial`, no well-founded recursion (everything is a `List` fold or explicitly unrolled over
the four vertices); Mathlib-free (`Cert/TrkDyadic.lean`, the verbatim copy of `Dyadic.lean`'s
definitions) so a kernel process costs ≈ 100 MB, not 3.4 GB; every `Int` comparison, min, max
and subtraction goes through the negation-free `ile`/`imin`/`imax`/`isub` (CERT-PLAN §4: the
`Int.neg` path is 25× slower in the kernel).

CHUNKING (memory): the kernel retains ≈ 100 KB per interval operation inside one declaration, so
a leaf's cells are certified in CHUNKS (`chunkCheck`: `Σ cval ≥ Sb` and `min qa ≥ Qb` over a
sub-list of cells, with `Sb`, `Qb` proposed by an interpreter run of `chunkSum`), and the leaf
verdict `leafFinal` combines the chunk bounds (`fdiv (Σ Sb) C > 0` and the clearance at
`min Qb`). Lane `leandeep`, 2026-10-07.
-/

namespace Sausage.Cert.Trk


/-! ### Boxes, constants, scalar helpers -/

/-- A leaf box at scale `p`: `ℓ` and the six Gram entries in the order
`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` (vertices `0..3` are `c₂..c₅`). -/
structure Box where
  l : DI
  g : List DI
deriving Repr

def pidx : Nat → Nat → Nat
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | _, _ => 5

def Box.gOf (b : Box) (i k : Nat) : DI := b.g.getD (pidx i k) ⟨0, 0⟩

def thin (x : Int) : DI := ⟨x, x⟩

/-- Lower / upper bound of `x * y` at scale `p` for `x, y ≥ 0`. -/
def mulLo (p : Nat) (x y : Int) : Int := fdiv (x * y) (twoPow p)
def mulHi (p : Nat) (x y : Int) : Int := cdiv (x * y) (twoPow p)
/-- Lower / upper bound of `x / y` at scale `p` for `x ≥ 0`, `y > 0`. -/
def divLo (p : Nat) (x y : Int) : Int := fdiv (x * twoPow p) y
def divHi (p : Nat) (x y : Int) : Int := cdiv (x * twoPow p) y

/-- `r_k² = 4/3, 3/2, 8/5, 5/3` for `k = 0..3`. -/
def r2 (p : Nat) : Nat → DI
  | 0 => DI.ofRat p 4 3
  | 1 => DI.ofRat p 3 2
  | 2 => DI.ofRat p 8 5
  | _ => DI.ofRat p 5 3

/-- `T = 15/8`. -/
def Tv (p : Nat) : DI := DI.ofRat p 15 8

/-- The fixed cap `3`. -/
def tcap (p : Nat) : Int := 3 * twoPow p

/-! ### The family: radii, caps, the entrywise enclosure of `M` -/

/-- A radius enclosure `[lo, hi]`; `unb = true` means "unbounded above" (a Gram entry that may
vanish on the box), in which case `hi` is not meaningful. -/
structure Rad where
  lo : Int
  hi : Int
  unb : Bool
deriving Repr

/-- `a_k = √(r_k² − ℓ²)` (the lower end clamped at `0` by `sqrtNN`). -/
def aK (p : Nat) (l2 : DI) (k : Nat) : DI := DI.sqrtNN p (DI.sub (r2 p k) l2)

/-- `t_k = max(a_k, max_{i<k} t_i / g_ik)` from the radii `ts` of `i < k` (`none` if some
`g_ik.hi ≤ 0`). -/
def tStep (p : Nat) (b : Box) (ts : List Rad) (k : Nat) (ak : DI) : Option Rad :=
  (List.range k).foldl (fun (o : Option Rad) i => o.bind fun r =>
      let ti := ts.getD i ⟨0, 0, true⟩
      let gik := b.gOf i k
      if ile gik.hi 0 then none else
      let lo' := divLo p ti.lo gik.hi
      let unb' := ti.unb || ile gik.lo 0
      let hi' := if unb' then r.hi else divHi p ti.hi gik.lo
      some ⟨imax r.lo lo', imax r.hi hi', r.unb || unb'⟩)
    (some ⟨ak.lo, ak.hi, false⟩)

/-- The four sequentially minimal radii. -/
def radii (p : Nat) (b : Box) (l2 : DI) : Option (List Rad) :=
  let a0 := aK p l2 0
  let t0 : Rad := ⟨a0.lo, a0.hi, false⟩
  (tStep p b [t0] 1 (aK p l2 1)).bind fun t1 =>
  (tStep p b [t0, t1] 2 (aK p l2 2)).bind fun t2 =>
  (tStep p b [t0, t1, t2] 3 (aK p l2 3)).map fun t3 => [t0, t1, t2, t3]

/-- The caps: `none` for `v₂` (never capped); the fixed cap `3`, or the box cap
`min(3, t_k^lo)` for a vertex whose radius is loose (`unb`, `hi > 3`, or `hi > 1.25 lo`). -/
def caps (p : Nat) (boxRoute : Bool) (ts : List Rad) : List (Option Int) :=
  (List.range 4).map fun k =>
    if k = 0 then none else
    let r := ts.getD k ⟨0, 0, true⟩
    if boxRoute && (r.unb || !ile r.hi (tcap p) || !ile (4 * r.hi) (5 * r.lo)) then
      some (imin (tcap p) r.lo)
    else some (tcap p)

/-- The capped radius enclosure and the "may be capped on the box" flag. -/
def capT (τ : Option Int) (r : Rad) : (Int × Int) × Bool :=
  match τ with
  | none => ((r.lo, r.hi), false)
  | some t => ((imin r.lo t, if r.unb then t else imin r.hi t), r.unb || !ile r.hi t)

/-- The entrywise enclosure of `M` in the order `M₀₀ M₁₁ M₂₂ M₃₃ M₀₁ M₀₂ M₀₃ M₁₂ M₁₃ M₂₃`
(`quad_coefs` order), as two `Int` lists, plus the `capped` flag. -/
def mEncl (p : Nat) (b : Box) (l2 : DI) (ts : List Rad) (τs : List (Option Int)) :
    List Int × List Int × Bool :=
  let tc := (List.range 4).map fun k => capT (τs.getD k none) (ts.getD k ⟨0, 0, true⟩)
  let tclo := fun k => ((tc.getD k ((0, 0), true)).1).1
  let tchi := fun k => ((tc.getD k ((0, 0), true)).1).2
  let capped := tc.any fun x => x.2
  let diagLo := (List.range 4).map fun k => imax 0 (mulLo p (tclo k) (tclo k))
  let diagHi := (List.range 4).map fun k => mulHi p (tchi k) (tchi k)
  let pairs : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  let offLo := pairs.map fun jk =>
    let j := jk.1; let k := jk.2
    let gjk := b.gOf j k
    let ak := aK p l2 k
    let tj := ts.getD j ⟨0, 0, true⟩
    let τk := (τs.getD k none).getD (tcap p)
    let s0 := imax (mulLo p ak.lo gjk.lo) tj.lo
    let s1 := (List.range k).foldl (fun s i =>
      if i = j then s else
      let ti := ts.getD i ⟨0, 0, true⟩
      let gik := b.gOf i k
      imax s (divLo p (mulLo p ti.lo gjk.lo) gik.hi)) s0
    let s2 := imin s1 (mulLo p τk gjk.lo)
    imax 0 (mulLo p (tclo j) s2)
  let offHi := pairs.map fun jk =>
    let j := jk.1; let k := jk.2
    let gjk := b.gOf j k
    let ak := aK p l2 k
    let tj := ts.getD j ⟨0, 0, true⟩
    let τk := (τs.getD k none).getD (tcap p)
    let capv := mulHi p τk gjk.hi
    let unbJ := tj.unb
    let s0 := imax (mulHi p ak.hi gjk.hi) tj.hi
    let s1 : Int × Bool := (List.range k).foldl (fun (s : Int × Bool) i =>
      if i = j then s else
      let ti := ts.getD i ⟨0, 0, true⟩
      let gik := b.gOf i k
      if ti.unb || ile gik.lo 0 then (s.1, true) else
      (imax s.1 (divHi p (mulHi p ti.hi gjk.hi) gik.lo), s.2)) (s0, unbJ)
    let s2 := if s1.2 then capv else imin s1.1 capv
    mulHi p (tchi j) s2
  (diagLo ++ offLo, diagHi ++ offHi, capped)

/-! ### Quadratic forms at integer vertices (exact) -/

/-- The 10 coefficients of `bᵀ M b` on the entries of `M` (`quad_coefs` order), `b` a vertex. -/
def coefN (bv : List Nat) : List Nat :=
  let b0 := bv.getD 0 0; let b1 := bv.getD 1 0; let b2 := bv.getD 2 0; let b3 := bv.getD 3 0
  [b0 * b0, b1 * b1, b2 * b2, b3 * b3, 2 * b0 * b1, 2 * b0 * b2, 2 * b0 * b3, 2 * b1 * b2,
    2 * b1 * b3, 2 * b2 * b3]

/-- The same for a signed edge vector. -/
def coefZ (e : List Int) : List Int :=
  let b0 := e.getD 0 0; let b1 := e.getD 1 0; let b2 := e.getD 2 0; let b3 := e.getD 3 0
  [b0 * b0, b1 * b1, b2 * b2, b3 * b3, 2 * b0 * b1, 2 * b0 * b2, 2 * b0 * b3, 2 * b1 * b2,
    2 * b1 * b3, 2 * b2 * b3]

/-- Exact `Nat` dot product (every `M` entry is `≥ 0`): the kernel's accelerated `Nat` path. -/
def dotN (c : List Nat) (M : List Nat) : Nat :=
  (List.zipWith (· * ·) c M).foldl (· + ·) 0

def dotZ (c : List Int) (M : List Int) : Int :=
  (List.zipWith (· * ·) c M).foldl (· + ·) 0

def vadd (a b : List Nat) : List Nat := List.zipWith (· + ·) a b
def vmin (a b : List Nat) : List Nat := List.zipWith Nat.min a b
def vmax (a b : List Nat) : List Nat := List.zipWith Nat.max a b

/-! ### The kernel `h_ℓ(q)` -/

/-- Per-leaf constants for `h`: `ℓ` (thin, at `ℓ_lo` by (K1)), `ℓ²`, `2/(3ℓ)`, `ℓ²/3`, `T`. -/
structure HC where
  l : DI
  l2 : DI
  c1 : DI
  c2 : DI
  T : DI
  one : DI

def mkHC (p : Nat) (llo : Int) (T : DI) : HC :=
  let l := thin llo
  let l2 := DI.mul p l l
  ⟨l, l2, DI.divPos p (DI.ofRat p 2 3) l, DI.divNat l2 3, T, DI.ofInt p 1⟩

/-- `h_ℓ(q) = N_ℓ(√(min q 1)) / q²`, `N(ρ) = ρ⁴/4 − T [2/(3ℓ) − w^{−1/2} + (ℓ²/3) w^{−3/2}]`,
`w = ℓ² + min(q, 1)`; requires `q.lo > 0`. -/
def hFun (p : Nat) (c : HC) (q : DI) : DI :=
  let qq := DI.minI q c.one
  let w := DI.add c.l2 qq
  let sw := DI.sqrtNN p w
  let i1 := DI.divPos p c.one sw
  let i3 := DI.divPos p i1 w
  let br := DI.add (DI.sub c.c1 i1) (DI.mul p c.c2 i3)
  let N := DI.sub (DI.divNat (DI.mul p qq qq) 4) (DI.mul p c.T br)
  DI.divPos p N (DI.mul p q q)

/-! ### The cell bound -/

/-- One Freudenthal cell: returns `(cval, qa)` — the certified lower bound of the cell mean of
`h` and the cell's lower `q` — or `none` when the `q`-range touches `0`. -/
def cellBound (p n : Nat) (c : HC) (verts : List (List Nat)) (Mlo Mhi : List Nat)
    (qv : List (Nat × Nat)) (corrLo corrHi : Nat) (cell : List Nat) : Option (Int × Int) :=
  let i0 := cell.getD 0 0; let i1 := cell.getD 1 0; let i2 := cell.getD 2 0; let i3 := cell.getD 3 0
  let b0 := verts.getD i0 []; let b1 := verts.getD i1 []
  let b2 := verts.getD i2 []; let b3 := verts.getD i3 []
  let q0 := qv.getD i0 (0, 0); let q1 := qv.getD i1 (0, 0)
  let q2 := qv.getD i2 (0, 0); let q3 := qv.getD i3 (0, 0)
  let vmn := Nat.min (Nat.min q0.1 q1.1) (Nat.min q2.1 q3.1)
  let wmx := Nat.max (Nat.max q0.2 q1.2) (Nat.max q2.2 q3.2)
  let bsum := vadd (vadd b0 b1) (vadd b2 b3)
  let bmn := vmin (vmin b0 b1) (vmin b2 b3)
  let bmx := vmax (vmax b0 b1) (vmax b2 b3)
  let sl := dotN (coefN bsum) Mlo
  let sh := dotN (coefN bsum) Mhi
  let hl := dotN (coefN bmn) Mlo
  let hh := dotN (coefN bmx) Mhi
  let n2 : Nat := n * n
  -- `q ≥ 0` always (`M ≥ 0`, `β ≥ 0`), so the truncated `vmn − corrLo` is a valid lower bound
  let qaB := Nat.max (vmn - corrLo) hl
  let qbB := Nat.min (wmx + corrHi) hh
  let EaB := Nat.max ((q0.1 + q1.1 + q2.1 + q3.1 + sl) / 20) qaB
  let EbB := Nat.min ((q0.2 + q1.2 + q2.2 + q3.2 + sh + 19) / 20) qbB
  let qa : Int := qaB / n2
  let qb : Int := (qbB + n2 - 1) / n2
  let Ea : Int := EaB / n2
  let Eb : Int := (EbB + n2 - 1) / n2
  if ile qa 0 then none else
  let one := c.one.lo
  let cval :=
    if ile qb one then
      let ha := hFun p c (thin qa)
      let hb := hFun p c (thin qb)
      let den := isub qb qa
      if !ile den 0 then
        let lam := DI.divPos p (DI.sub ⟨Ea, Eb⟩ (thin qa)) (thin den)
        let lam := ⟨imax 0 lam.lo, imin one lam.hi⟩
        (DI.add ha (DI.mul p lam (DI.sub hb ha))).lo
      else imin ha.lo hb.lo
    else if ile one qa then
      (hFun p c (thin Eb)).lo
    else
      imin (hFun p c (thin qa)).lo (hFun p c (thin qb)).lo
  some (cval, qa)

/-! ### The leaf -/

/-- The per-leaf setup shared by every chunk: the radii, caps, `M` enclosure, `capped` flag, the
`h`-constants, the vertex `q`-values and the edge corrections. -/
structure Setup where
  ts : List Rad
  τs : List (Option Int)
  Mlo : List Nat
  Mhi : List Nat
  capped : Bool
  c : HC
  qv : List (Nat × Nat)
  corrLo : Nat
  corrHi : Nat

def setup (p : Nat) (verts : List (List Nat)) (b : Box) (boxRoute : Bool) (T : DI) :
    Option Setup :=
  let l2 := DI.mul p b.l b.l
  (radii p b l2).map fun ts =>
  let τs := caps p boxRoute ts
  let me := mEncl p b l2 ts τs
  let MloZ := me.1; let MhiZ := me.2.1; let capped := me.2.2
  let Mlo := MloZ.map Int.toNat; let Mhi := MhiZ.map Int.toNat
  let c := mkHC p b.l.lo T
  let qv := verts.map fun bv => (dotN (coefN bv) Mlo, dotN (coefN bv) Mhi)
  let eUp := edgeTypes.foldl (fun m e => imax m (dotZ (coefZ e) MloZ)) 0
  let eDn := edgeTypes.foldl (fun m e => imin m (dotZ (coefZ e) MhiZ)) 0
  ⟨ts, τs, Mlo, Mhi, capped, c, qv, (cdiv (3 * eUp) 8).toNat, (cdiv (3 * (isub 0 eDn)) 8).toNat⟩

/-- The exact chunk sum `(Σ cval, min qa)` over a sub-list of cells (`none` on a refusal). -/
def chunkSum (p n : Nat) (verts chunk : List (List Nat)) (b : Box) (boxRoute : Bool) (T : DI) :
    Option (Int × Int) :=
  (setup p verts b boxRoute T).bind fun S =>
  chunk.foldl (fun (o : Option (Int × Int)) cell => o.bind fun s =>
      (cellBound p n S.c verts S.Mlo S.Mhi S.qv S.corrLo S.corrHi cell).map fun r =>
        (s.1 + r.1, imin s.2 r.2)) (some (0, tcap p * 100))

/-- The chunk certificate: the chunk sum is `≥ Sb` and its least `qa` is `≥ Qb`. -/
def chunkCheck (p n : Nat) (verts chunk : List (List Nat)) (b : Box) (boxRoute : Bool) (T : DI)
    (Sb Qb : Int) : Bool :=
  match chunkSum p n verts chunk b boxRoute T with
  | some (S, Q) => ile Sb S && ile Qb Q
  | none => false

/-- The cap clearance of Lemma C at the leaf's least `qa` (route (a) numeric, route (b)
analytic), needed only when some vertex may be capped. -/
def clearance (p : Nat) (b : Box) (S : Setup) (qamin : Int) : Bool :=
  let rho0sq := (DI.sub (DI.ofRat p 12859 10000) (DI.mul p (thin b.l.lo) (thin b.l.lo))).hi
  let routeA := ile rho0sq qamin
  let t2sqLo := (DI.sub (DI.ofRat p 4 3) (DI.mul p (thin b.l.hi) (thin b.l.hi))).lo
  let routeB :=
    if ile t2sqLo 0 then false else
    let inv0 := divHi p S.c.one.lo t2sqLo
    let inv := (List.range 4).foldl (fun s k =>
      if k = 0 then s else
      let r := S.ts.getD k ⟨0, 0, true⟩
      let τ := (S.τs.getD k none).getD (tcap p)
      if r.unb || !ile r.hi τ then s + divHi p S.c.one.lo (mulLo p τ τ) else s) inv0
    let qlow := divLo p S.c.one.lo inv
    ile rho0sq qlow
  !S.capped || routeA || routeB

/-- The leaf verdict from its chunk bounds: `fdiv (Σ Sb) C > 0` and the clearance at `min Qb`
(`C` = the number of cells, `n³`). -/
def leafFinal (p C : Nat) (verts : List (List Nat)) (b : Box) (boxRoute : Bool) (T : DI)
    (Sbs Qbs : List Int) : Bool :=
  match setup p verts b boxRoute T with
  | none => false
  | some S =>
    let lb := fdiv (Sbs.foldl (· + ·) 0) C
    let qamin := Qbs.foldl imin (tcap p * 100)
    !ile lb 0 && clearance p b S qamin

/-- The certified lower bound of `G` over the box at Freudenthal size `n` with the given cap
route and the constant `T` (the plant of trkcert stage 2 feeds `T′ = 1.9030`), together with the
cap clearance; `none` on any refusal. One declaration per leaf — for evaluation and small leaves;
the kernel run uses the chunked form. -/
def leafBoundT (p n : Nat) (verts cells : List (List Nat)) (b : Box) (boxRoute : Bool) (T : DI) :
    Option (Int × Bool) :=
  (setup p verts b boxRoute T).bind fun S =>
  (chunkSum p n verts cells b boxRoute T).map fun s =>
    (fdiv s.1 cells.length, clearance p b S s.2)

/-- `leafBoundT` at the true `T = 15/8`. -/
def leafBound (p n : Nat) (verts cells : List (List Nat)) (b : Box) (boxRoute : Bool) :
    Option (Int × Bool) :=
  leafBoundT p n verts cells b boxRoute (Tv p)

/-- The verdict for a status-1 leaf: `lb > 0` AND the clearance holds. -/
def checkLeaf (p n : Nat) (verts cells : List (List Nat)) (b : Box) (boxRoute : Bool) : Bool :=
  match leafBound p n verts cells b boxRoute with
  | some (lb, ok) => !ile lb 0 && ok
  | none => false

/-- Status 3: some 3×3 principal minor `1 + 2abc − a² − b² − c²` of the Gram matrix is negative
on the whole box (an outward interval evaluation whose upper end is `< 0`). -/
def gramInfeasible (p : Nat) (b : Box) : Bool :=
  let triples : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
  let one := DI.ofInt p 1
  triples.any fun t =>
    let a := b.gOf t.1 t.2.1; let bb := b.gOf t.1 t.2.2; let c := b.gOf t.2.1 t.2.2
    let abc := DI.mul p (DI.mul p a bb) c
    let e := DI.sub (DI.sub (DI.sub (DI.add one (DI.add abc abc)) (DI.mul p a a))
      (DI.mul p bb bb)) (DI.mul p c c)
    !ile 0 e.hi

end Sausage.Cert.Trk
