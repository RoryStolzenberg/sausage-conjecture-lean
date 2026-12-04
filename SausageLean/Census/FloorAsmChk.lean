import SausageLean.Census.Lens5Chk
import SausageLean.Census.FloorChk
import SausageLean.Census.RowChk
import SausageLean.Census.AdmitChk

/-!
# The floor assembly of a census row: the checker

`lem:dp-sound` needs, at every node `x_i` of a census row of `lem:five-norms` where the certificate
uses `a_i ≠ 0`, the threshold `C̄[m_i + a_i].hi / 2⁴⁰ ≤ G_E(x_i)` for every code `E` of the row's
census class. Each threshold is covered by a floor at some node `x_j ≤ x_i`, and `G_E` is
non-decreasing. The floors come from several sources, each a list of `(m, v)` with
`v / 2⁴⁰ ≤ G_E(mπ/J)` on the class:

* Theorem FW (`eq:fw-pointwise`) at the class separation, along the whole grid;
* the regular-simplex floor of `lem:Cprime` (the regular rows);
* auxiliary entries checked here: `lem:ds` (ii) (Dawson–Sankoff), `lem:contraction-bound` (i)
  with `A = ∅` (sequential Bonferroni along the classes in order), and the general-node floor of
  `lem:contraction-bound` (ii) with `thm:csikos-union`, whose leaf bound `G_lo` is certified by the
  slicing check of `rem:union-general`.

`auxChk` checks the auxiliary entries in increasing `m` against the row's grid table (for `C̄[m].lo`)
and the lens tables of `lem:app-lens` (one per present pair of classes), walking each table in
step with the entries. `walkChk` walks the nodes in increasing order, absorbing every source entry
with `m ≤ m_i` into a running maximum, and compares the threshold of each node with it. The
soundness proof is in `Census/FloorAsm.lean`.
-/

namespace Sausage.Census.FloorAsm

open Sausage.Cert Sausage.Census.FloorChk Sausage.Census.Chk

/-- The data of a census row that the floor assembly reads. -/
structure FRow where
  blk : BlockLit
  c0 : Nat
  c1 : Nat
  c2 : Nat
  J : Nat
  nodes : List Nat
  aL : List Nat
  Cbar : List (Int × Int)

/-- The fields of a row literal that the floor assembly reads. -/
def _root_.Sausage.Census.RowChk.CRow.toFRow (R : RowChk.CRow) : FRow :=
  ⟨R.blk, R.c0, R.c1, R.c2, R.J, R.nodes, R.aL, R.Cbar⟩

namespace FRow

variable (F : FRow)

/-- The class counts. -/
def cnt (a : Fin 3) : Nat := if a.val = 0 then F.c0 else if a.val = 1 then F.c1 else F.c2

/-- The code size. -/
def k : Nat := F.c0 + F.c1 + F.c2

/-- The pair `a ≤ b` of classes occurs in the class. -/
def presentP (a b : Fin 3) : Bool :=
  decide (a ≤ b) && decide (1 ≤ F.cnt a) && decide (1 ≤ F.cnt b) &&
    (decide (a ≠ b) || decide (2 ≤ F.cnt a))

end FRow

/-- The index of the pair `a ≤ b` in the order `(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)`. -/
def pidx (a b : Fin 3) : Nat :=
  if a.val = 0 then b.val else if a.val = 1 then b.val + 2 else 5

/-- An auxiliary floor entry at the grid index `m`: the claimed floor `v` and its kind
(`0` Dawson–Sankoff, `1` sequential Bonferroni, `2` general node with leaf bound `Glo` and
contracted / leftover class lists `ty`, `bty`). -/
structure AuxE where
  m : Nat
  v : Int
  kind : Nat
  Glo : Int
  ty : List (Fin 3)
  bty : List (Fin 3)

/-- A lens table: the entries `(m, lh, witness)` from index `m` on. `seekT m T` returns the shipped
bound at `m` and the table from that entry on. -/
def seekT (m : Nat) : List (Nat × Int × LensWit) → Option (Int × List (Nat × Int × LensWit))
  | [] => none
  | e :: rest => if e.1 < m then seekT m rest else if e.1 = m then some (e.2.1, e :: rest) else none

/-- The grid table from index `i` on: `seekC q i l` returns `l`'s entry at index `q ≥ i` and the
table from it on. -/
def seekC (q : Nat) : Nat → List (Int × Int) → Option ((Int × Int) × Nat × List (Int × Int))
  | _, [] => none
  | i, g :: r => if i < q then seekC q (i + 1) r else if i = q then some (g, i, g :: r) else none

/-- The six lens bounds of an entry, read from the six tables (present pairs) or `2⁴⁰` (pairs that
do not occur in the class); with the tables advanced. -/
def lhGo (F : FRow) (m : Nat) : List (Fin 3 × Fin 3) → List (List (Nat × Int × LensWit)) →
    Option (List Int × List (List (Nat × Int × LensWit)))
  | [], [] => some ([], [])
  | (a, b) :: ps, T :: Ts =>
    if F.presentP a b then
      match seekT m T, lhGo F m ps Ts with
      | some (v, T'), some (vs, Ts') => some (v :: vs, T' :: Ts')
      | _, _ => none
    else
      match lhGo F m ps Ts with
      | some (vs, Ts') => some (two40 :: vs, T :: Ts')
      | none => none
  | _, _ => none

/-- The six pairs in `pidx` order. -/
def pairs6 : List (Fin 3 × Fin 3) := [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- The lens function of six bounds in `pidx` order. -/
def lhOf (vs : List Int) (a b : Fin 3) : Int := vs.getD (pidx a b) two40

/-- The classes in increasing order, each `cnt a` times. -/
def canon (F : FRow) : List (Fin 3) :=
  List.replicate F.c0 0 ++ List.replicate F.c1 1 ++ List.replicate F.c2 2

/-- The claimed floor of one auxiliary entry against its formula. -/
def auxVal (F : FRow) (e : AuxE) (clo : Int) (vs : List Int) : Bool :=
  if e.kind = 0 then ile e.v (dsInt F.k clo (s2Int F.cnt (lhOf vs)))
  else if e.kind = 1 then ile e.v (bfInt (canon F) clo (lhOf vs))
  else if e.kind = 2 then
    ile e.v (min two40 (e.Glo + lamInt e.ty e.bty clo (lhOf vs))) &&
      decide (e.ty.length ≤ 7) &&
      ((e.ty ++ e.bty).count 0 == F.c0 && (e.ty ++ e.bty).count 1 == F.c1 &&
        (e.ty ++ e.bty).count 2 == F.c2)
  else false

/-- The auxiliary entries in strictly increasing `m` (`lo` is the least admissible `m`), each at a
node `2m ≤ J`, with `C̄[m].lo` from the grid table cursor `(i, l)` and the lens bounds from the
table cursors. -/
def auxGo (F : FRow) : Nat → Nat → List (Int × Int) → List (List (Nat × Int × LensWit)) →
    List AuxE → Bool
  | _, _, _, _, [] => true
  | lo, i, l, Ts, e :: es =>
    decide (lo ≤ e.m) && decide (2 * e.m ≤ F.J) &&
      match seekC e.m i l, lhGo F e.m pairs6 Ts with
      | some (g, i', l'), some (vs, Ts') => auxVal F e g.1 vs && auxGo F (e.m + 1) i' l' Ts' es
      | _, _ => false

/-- **The auxiliary entries check**, against the lens tables `lt` (six, in `pidx` order). -/
def auxChk (F : FRow) (lt : List (List (Nat × Int × LensWit))) (aux : List AuxE) : Bool :=
  decide (lt.length = 6) && auxGo F 0 0 F.Cbar lt aux

/-- The `(m, v)` floors of the auxiliary entries. -/
def auxSrc (aux : List AuxE) : List (Nat × Int) := aux.map fun e => (e.m, e.v)

/-- Absorb the entries with key `≤ m` of a key-sorted source into the running maximum `b`. -/
def absorb (m : Nat) : List (Nat × Int) → Int → Int × List (Nat × Int)
  | [], b => (b, [])
  | e :: r, b => if e.1 ≤ m then absorb m r (max b e.2) else (b, e :: r)

/-- `absorb` over several sources. -/
def absorbAll (m : Nat) : List (List (Nat × Int)) → Int → Int × List (List (Nat × Int))
  | [], b => (b, [])
  | L :: Ls, b =>
    let r := absorb m L b
    let s := absorbAll m Ls r.1
    (s.1, r.2 :: s.2)

/-- The grid table entry at index `q`, from the cursor `(i, l)` when `i ≤ q`, else from the
start. The restart branch is a guard: the shipped entries are in increasing grid order, so the
walk never takes it (a positional re-walk of the table if it did). -/
def cbAt (full : List (Int × Int)) (q i : Nat) (l : List (Int × Int)) :
    Option ((Int × Int) × Nat × List (Int × Int)) :=
  if q < i then seekC q 0 full else seekC q i l

/-- The node walk: node `idx` at grid index `m` with certificate `a`; the nodes strictly increase;
at `1 ≤ idx` with `a ≠ 0` (bands `idx < n`, so not the last node) the threshold `C̄[m + a].hi` is
at most the running maximum of the source floors with key `≤ m`. -/
def walkGo (F : FRow) : Nat → Nat → List (List (Nat × Int)) → Int → Nat → List (Int × Int) →
    List Nat → List Nat → Bool
  | _, _, _, _, _, _, [], _ => true
  | _, _, _, _, _, _, _ :: _, [] => true
  | idx, lo, srcs, b, i, l, m :: ms, a :: as =>
    decide (lo ≤ m) &&
      let r := absorbAll m srcs b
      (if idx = 0 ∨ a = 0 then walkGo F (idx + 1) (m + 1) r.2 r.1 i l ms as
       else
        match cbAt F.Cbar (m + a) i l with
        | some (g, i', l') => ile g.2 r.1 && walkGo F (idx + 1) (m + 1) r.2 r.1 i' l' ms as
        | none => false)

/-- **The floor walk** of a row against its floor sources. -/
def walkChk (F : FRow) (srcs : List (List (Nat × Int))) : Bool :=
  decide (F.aL.length + 1 = F.nodes.length) && walkGo F 0 0 srcs 0 0 F.Cbar F.nodes F.aL

/-! ### Data decoders (the generated modules ship flat integer lists) -/

/-- A class index from an integer (`x mod 3`). -/
def finOf (x : Int) : Fin 3 := ⟨x.toNat % 3, Nat.mod_lt _ (by decide)⟩

/-- The first `n` integers as class indices, and the rest. -/
def takeFin : Nat → List Int → List (Fin 3) × List Int
  | 0, l => ([], l)
  | _ + 1, [] => ([], [])
  | n + 1, x :: l =>
    let r := takeFin n l
    (finOf x :: r.1, r.2)

/-- Auxiliary entries from `m, v, kind, Glo, |ty|, ty…, |bty|, bty…, m, …` (at most `fuel`). -/
def auxGoD : Nat → List Int → List AuxE
  | 0, _ => []
  | fuel + 1, m :: v :: kind :: glo :: nty :: rest =>
    let r1 := takeFin nty.toNat rest
    match r1.2 with
    | nb :: rest2 =>
      let r2 := takeFin nb.toNat rest2
      ⟨m.toNat, v, kind.toNat, glo, r1.1, r2.1⟩ :: auxGoD fuel r2.2
    | [] => []
  | _ + 1, _ => []

/-- The auxiliary entries of a flat integer list. -/
def auxOf (l : List Int) : List AuxE := auxGoD l.length l

/-- `(m, v)` pairs of a flat integer list `m, v, m, v, …`. -/
def pairsOf : List Int → List (Nat × Int)
  | m :: v :: r => (m.toNat, v) :: pairsOf r
  | _ => []

/-! ### The general entries' leaves -/

/-- Every general entry has a leaf `(m, G_lo, pts)` in `genL` with its node and leaf bound, whose target
is admitted (`admitChk`) with the entry's classes. -/
def genCovChk (F : FRow) (aux : List AuxE) (genL : List (Nat × Int × List Int)) : Bool :=
  aux.all fun e => !(e.kind == 2) ||
    genL.any fun g => g.1 == e.m && g.2.1 == e.Glo && AdmitChk.admitChk F.blk (e.ty.map Fin.val) g.2.2

end Sausage.Census.FloorAsm
