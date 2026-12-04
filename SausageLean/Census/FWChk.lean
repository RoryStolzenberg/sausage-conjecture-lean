import SausageLean.Census.ChkCore

/-!
# The Theorem FW floor of a census row: the checker

For a unit `k`-code in `ℝ⁵` at separation `γ`, `lem:constraints` (i) gives `G(x) = k C₅(x)` for
`0 ≤ x ≤ γ/2`, and its integrated form `eq:fw-pointwise` gives, for `γ/2 ≤ x < π/2`,
`G(x) ≥ k C₅(γ/2) + ∫_{γ/2}^x k C₅′(s) [1 − (k−1) C₄(β(s))]₊ ds`, `β(s) = arccos(tan(γ/2)/tan s)`.
A census row of `lem:five-norms` ships floors `f_fw,i ≤ G(x_i)` at its grid nodes `x_i = m_i π/J`,
built from Riemann lower sums of that integral: every band `[x_i, x_{i+1}]` below `π/2` (band `0`
from `γ/2`) is cut into 64 pieces, and each piece ships a width `w`, `A ≤ C₅′` at its left end and
`B ≥ C₄(β)` at its right end, at scale `2^40`. Here `γ` is the class separation
`arccos (sepCos ρ_a ρ_b)` of `lem:ds` (iii) for the pair of class radii of least separation.

The checker accepts the shipped integers unchanged and recomputes the floors with the same exact
integer recursion (`fwRowCheck`), so the floors a row uses are bit for bit the shipped ones.

* `FwFam`: one `(grid, γ)` family. Its pieces depend on the grid and on `γ` only, so one table
  serves every row of the family; each row supplies its `k` and floor list to `fwRowCheck`.
* Piece points are dyadic (scale `2^64`): `P_l = L + ⌊l (H − L)/64⌋`, `l = 0, …, 64`, with
  `L ≥ x_i` (or `L ≥ γ/2` on band `0`) and `H ≤ x_{i+1}` the outer ends of the grid-point
  enclosures. The gaps between `[L, H]` and `[x_i, x_{i+1}]` are dropped, which is sound since the
  integrand is non-negative.
* `A`: `A·2^24 ≤ ⌊(3/4) sin³ P_l⌋` (`C₅′ = (3/4) sin³`). `B`: a shipped `θ ≥ β(P_{l+1})`, certified
  by `cos θ ≤ 0` (then `θ ≥ π/2 ≥ β`) or by `cos θ ≤ tan(γ/2)/tan P_{l+1}`, and
  `(θ − sin θ cos θ)/π ≤ B·2^-40` (`C₄(t) = (t − sin t cos t)/π` is increasing).
* The family head certifies `tan(γ/2)` (`tg`), a dyadic bracket `[g2lo, g2hi] ∋ γ/2`,
  `x₀ ≤ γ/2`, `c0 ≤ C₅(x₀)` and `cg2 ≤ C₅(γ/2)` (each at scale `2^40`).

This module holds kernel-evaluated definitions and the two list lemmas a generated family module
needs to assemble `fwFamCheck` from per-chunk theorems; the soundness proof is in
`Census/FWSem.lean`.
-/

namespace Sausage.Census

open Sausage.Cert Sausage.Cert.DI Sausage.Census.Chk

/-- One `(grid, γ)` family of FW pieces. `J`, `nodes` (`m_0 < ⋯ < m_n`) are the grid; `ra`, `rb`
the class radii with `γ = arccos (sepCos ra rb)`; `tg ∋ tan(γ/2)` and `g2lo ≤ γ/2 ≤ g2hi` at
scale `2^64`; `c0`, `cg2` at scale `2^40`; per FW band `i`, one width `W[i]` and the 64 values
`A[i]`, `B[i]`, `TH[i]` (`TH` at scale `2^64`). -/
structure FwFam where
  J : Nat
  nodes : List Nat
  ra : RadLit
  rb : RadLit
  tg : Int × Int
  g2lo : Int
  g2hi : Int
  c0 : Int
  cg2 : Int
  W : List Int
  A : List (List Int)
  B : List (List Int)
  TH : List (List Int)

/-- A radius literal is well formed (positive denominator). -/
def radOkB : RadLit → Bool
  | .rat _ den => decide (0 < den)
  | .twoSqrt2 => true

/-- A strictly increasing list of naturals, in one pass. -/
def natStrictMono : List Nat → Bool
  | a :: b :: l => decide (a < b) && natStrictMono (b :: l)
  | _ => true

namespace FwFam

/-- `cos γ = sepCos ra rb`, enclosed. -/
def Q (F : FwFam) : DI := sepCosI 64 (radI 64 F.ra) (radI 64 F.rb)

/-- The shipped enclosure of `tan(γ/2)`. -/
def TGI (F : FwFam) : DI := ⟨F.tg.1, F.tg.2⟩

/-- The grid point `x_0 = m_0 π/J`, enclosed. -/
def x0I (F : FwFam) : DI := gridXc 64 F.J (F.nodes.headD 0)

/-- **The family head**: the radii and the class cosine are well formed; `tg ⊇ tanHalfI`;
`0 ≤ g2lo ≤ g2hi`, `2 g2hi ≤ π`, `cos g2lo ≥ cos(γ/2) ≥ cos g2hi`; `x_0 ≤ g2lo`;
`c0 ≤ C₅(x_0)`, `cg2 ≤ C₅(γ/2)`; `J > 0` and the nodes strictly increasing. -/
def head (F : FwFam) : Bool :=
  let A := radI 64 F.ra
  let B := radI 64 F.rb
  let CH := cosHalfI 64 F.Q
  let TG := tanHalfI 64 F.Q
  radOkB F.ra && radOkB F.rb && sepCosOk 64 A B && qOk 64 F.Q && decide (0 < F.J) &&
    natStrictMono F.nodes && ile F.tg.1 TG.lo && ile TG.hi F.tg.2 &&
    ile 0 F.g2lo && ile F.g2lo F.g2hi && ile (2 * F.g2hi) (piI 64).lo &&
    ile CH.hi (Fast.sinCosPt 64 F.g2lo).2.lo && ile (Fast.sinCosPt 64 F.g2hi).2.hi CH.lo &&
    ile F.x0I.hi F.g2lo &&
    ile (F.c0 * twoPow 24) (cap5Encl 64 (Fast.sinCosTab 64 F.x0I 2).2).lo &&
    ile (F.cg2 * twoPow 24) (cap5Encl 64 CH).lo

/-- The left end of band `i` (scale `2^64`): `g2hi` on band `0`, else the upper end of `x_i`. -/
def bandLo (F : FwFam) (i mi : Nat) : Int := if i = 0 then F.g2hi else (gridXc 64 F.J mi).hi

/-- The right end of a band ending at node `m_j`: the lower end of `x_j`. -/
def bandHi (F : FwFam) (mj : Nat) : Int := (gridXc 64 F.J mj).lo

end FwFam

/-- Piece point `l` of a band `[L, H]` (scale `2^64`). -/
def piecePt (L H : Int) (l : Nat) : Int := L + fdiv ((l : Int) * (H - L)) 64

/-- `C₅′(t) = (3/4) sin³ t` from an enclosure `S ∋ sin t`. -/
def dens5I (S : DI) : DI := divNat (mul 64 (ofInt 64 3) (pow 64 S 3)) 4

/-- `C₄(θ) = (θ − sin θ cos θ)/π` at the dyadic point `θ = T/2^64`. -/
def cap4At (T : Int) : DI :=
  let SC := Fast.sinCosPt 64 T
  divPos 64 (sub ⟨T, T⟩ (mul 64 SC.1 SC.2)) (piI 64)

/-- `cos θ ≤ tan(γ/2)/tan t` at the right end `t` of a piece, from `SC ∋ (sin t, cos t)`, with
`sin t`, `cos t` certified positive. -/
def zBranch (TG : DI) (SC : DI × DI) (cosThi : Int) : Bool :=
  let tanb := divPos 64 SC.1 SC.2
  ile 1 SC.2.lo && ile 1 SC.1.lo && ile 1 tanb.lo && ile cosThi (divPos 64 TG tanb).lo

/-- **One piece** `[P_a, P_b]` with shipped width `w`, `A`, `B` and witness `T`: `w ≤ P_b − P_a`,
`0 ≤ A ≤ C₅′(P_a)`, `T ∈ [0, π]` with `T ≥ β(P_b)`, and `C₄(T) ≤ B` (shipped values at `2^40`). -/
def pieceOk (TG : DI) (w Pa Pb : Int) (SCa SCb : DI × DI) (A B T : Int) : Bool :=
  let cosThi := (Fast.sinCosPt 64 T).2.hi
  ile (w * twoPow 24) (Pb - Pa) && ile 0 A && ile (A * twoPow 24) (dens5I SCa.1).lo &&
    ile 0 T && ile T (piI 64).lo && (ile cosThi 0 || zBranch TG SCb cosThi) &&
    ile (cap4At T).hi (B * twoPow 24)

/-- The pieces of a band from piece `l` on, the three lists in lockstep, ending at piece `64`
(one `sinCosPt` per piece point, shared by the two pieces that meet there). -/
def pieceWalk (TG : DI) (w L H : Int) : Nat → DI × DI → List Int → List Int → List Int → Bool
  | l, SCa, a :: as, b :: bs, t :: ts =>
      let Pb := piecePt L H (l + 1)
      let SCb := Fast.sinCosPt 64 Pb
      pieceOk TG w (piecePt L H l) Pb SCa SCb a b t && pieceWalk TG w L H (l + 1) SCb as bs ts
  | l, _, [], [], [] => decide (l = 64)
  | _, _, _, _, _ => false

/-- **One band** `i` between the nodes `m_i`, `m_j`: `2 m_j ≤ J`, `g2hi ≤ L ≤ H`, `0 ≤ w`, and
its 64 pieces. -/
def bandOk (F : FwFam) (i mi mj : Nat) (w : Int) (As Bs Ts : List Int) : Bool :=
  let L := F.bandLo i mi
  let H := F.bandHi mj
  decide (2 * mj ≤ F.J) && ile F.g2hi L && ile L H && ile 0 w &&
    pieceWalk F.TGI w L H 0 (Fast.sinCosPt 64 L) As Bs Ts

/-- The bands from band `i` on, with the node list from `m_i` on, in lockstep. -/
def bandsOk (F : FwFam) : Nat → List Nat → List Int → List (List Int) → List (List Int) →
    List (List Int) → Bool
  | i, mi :: mj :: ms, w :: ws, a :: as, b :: bs, t :: ts =>
      bandOk F i mi mj w a b t && bandsOk F (i + 1) (mj :: ms) ws as bs ts
  | _, _, [], [], [], [] => true
  | _, _, _, _, _, _ => false

/-- **The family check**: the head, and every band of the table. -/
def fwFamCheck (F : FwFam) : Bool := F.head && bandsOk F 0 F.nodes F.W F.A F.B F.TH

/-! ### The row recursion -/

/-- The exact integer term of one piece, `⌊w k A max(0, 2^40 − (k−1) B) / 2^80⌋` (scale `2^40`),
the generator's. -/
def termG (k : Nat) (w A B : Int) : Int :=
  w * k * A * imax 0 (twoPow 40 - ((k : Int) - 1) * B) / (twoPow 40 * twoPow 40)

/-- The sum of a band's terms. -/
def bandSum (k : Nat) (w : Int) : List Int → List Int → Int
  | a :: as, b :: bs => termG k w a b + bandSum k w as bs
  | _, _ => 0

/-- Node by node after `x_0`: across band `i` the accumulator grows by the band's sum and the
node floor is at most `min(acc, 2^40)`; after the last band the floor is at most the previous
node's value. `prev` is the previous node's value, `acc` the running sum. -/
def rowGo (k : Nat) : Int → Int → List Nat → List Int → List Int → List (List Int) →
    List (List Int) → Bool
  | acc, _, _ :: ms, f :: fs, w :: ws, a :: as, b :: bs =>
      let acc' := acc + bandSum k w a b
      let v := imin acc' (twoPow 40)
      ile f v && rowGo k acc' v ms fs ws as bs
  | acc, prev, _ :: ms, f :: fs, [], [], [] => ile f prev && rowGo k acc prev ms fs [] [] []
  | _, _, [], [], [], [], [] => true
  | _, _, _, _, _, _, _ => false

/-- **The row check**: the floor list has one entry per node; `f_0 ≤ k·c0`; from `acc = k·cg2`,
the recursion bounds every later entry. -/
def fwRowCheck (F : FwFam) (k : Nat) (fL : List Int) : Bool :=
  match F.nodes, fL with
  | _ :: ms, f0 :: fs => ile f0 ((k : Int) * F.c0) &&
      rowGo k ((k : Int) * F.cg2) ((k : Int) * F.c0) ms fs F.W F.A F.B
  | _, _ => false

/-! ### Assembling `fwFamCheck` from chunks (used by generated family modules) -/

theorem bandsOk_nil (F : FwFam) (i : Nat) (ms : List Nat) : bandsOk F i ms [] [] [] [] = true := by
  rcases ms with _ | ⟨a, _ | ⟨b, ms⟩⟩ <;> rfl

theorem bandsOk_nil_inv {F : FwFam} {i : Nat} {ms : List Nat} {as bs ts : List (List Int)}
    (h : bandsOk F i ms [] as bs ts = true) : as = [] ∧ bs = [] ∧ ts = [] := by
  rcases ms with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rcases as with _ | _ <;> rcases bs with _ | _ <;>
    rcases ts with _ | _ <;> simp_all [bandsOk]

theorem bandsOk_append_gen (F : FwFam) :
    ∀ (ws1 : List Int) (i : Nat) (ms : List Nat) (ws2 : List Int)
      (as1 as2 bs1 bs2 ts1 ts2 : List (List Int)),
      bandsOk F i ms ws1 as1 bs1 ts1 = true →
      bandsOk F (i + ws1.length) (ms.drop ws1.length) ws2 as2 bs2 ts2 = true →
      bandsOk F i ms (ws1 ++ ws2) (as1 ++ as2) (bs1 ++ bs2) (ts1 ++ ts2) = true := by
  intro ws1
  induction ws1 with
  | nil =>
    intro i ms ws2 as1 as2 bs1 bs2 ts1 ts2 h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := bandsOk_nil_inv h1
    simpa using h2
  | cons w ws1 ih =>
    intro i ms ws2 as1 as2 bs1 bs2 ts1 ts2 h1 h2
    rcases ms with _ | ⟨mi, _ | ⟨mj, ms⟩⟩ <;> rcases as1 with _ | ⟨a, as1⟩ <;>
      rcases bs1 with _ | ⟨b, bs1⟩ <;> rcases ts1 with _ | ⟨t, ts1⟩ <;>
      simp only [bandsOk, Bool.false_eq_true] at h1
    change (bandOk F i mi mj w a b t && bandsOk F (i + 1) (mj :: ms) ws1 as1 bs1 ts1) = true at h1
    change (bandOk F i mi mj w a b t &&
      bandsOk F (i + 1) (mj :: ms) (ws1 ++ ws2) (as1 ++ as2) (bs1 ++ bs2) (ts1 ++ ts2)) = true
    rw [Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (i + 1) (mj :: ms) ws2 as1 as2 bs1 bs2 ts1 ts2 h1.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using h2

/-- The chunk step of a generated family proof: chunk `1` from band `i`, chunk `2` from band
`j = i + |chunk 1|`, each against the node list from its first band. -/
theorem bandsOk_append {F : FwFam} {i j : Nat} {ws1 ws2 : List Int}
    {as1 as2 bs1 bs2 ts1 ts2 : List (List Int)} (hj : i + ws1.length = j)
    (h1 : bandsOk F i (F.nodes.drop i) ws1 as1 bs1 ts1 = true)
    (h2 : bandsOk F j (F.nodes.drop j) ws2 as2 bs2 ts2 = true) :
    bandsOk F i (F.nodes.drop i) (ws1 ++ ws2) (as1 ++ as2) (bs1 ++ bs2) (ts1 ++ ts2) = true := by
  refine bandsOk_append_gen F ws1 i _ ws2 as1 as2 bs1 bs2 ts1 ts2 h1 ?_
  rw [List.drop_drop, hj]
  exact h2

end Sausage.Census
