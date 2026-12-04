import SausageLean.Cert.Fast

/-!
# Shared interval primitives of the census semantic checkers

Kernel-evaluated definitions used by the per-row semantic checks of `lem:five-norms`: the grid
point `mπ/J`, the cap measure `C₅` from a cosine enclosure, the class radii of a block, the pair
cosine bound of `lem:ds` (iii), and `tan(γ/2)`, `cos(γ/2)` for `γ = arccos q`. This module holds
no proofs; their enclosure lemmas are in `Census/ChkCoreSound.lean`. Certificate modules import
this file (and not the soundness file), so they reach no unproved statement.
-/

namespace Sausage.Census.Chk

open Sausage.Cert Sausage.Cert.DI

/-- The grid point `mπ/J` at scale `2^p`. -/
def gridXc (p J m : Nat) : DI := divNat (mul p (ofInt p m) (piI p)) J

/-- `C₅(t) = (2 − 3 cos t + cos³ t)/4` from an enclosure `C ∋ cos t`. -/
def cap5Encl (p : Nat) (C : DI) : DI :=
  divNat (add (sub (ofInt p 2) (mul p (ofInt p 3) C)) (pow p C 3)) 4

/-- A class radius: a positive rational `num/den`, or `2√2`. -/
inductive RadLit where
  | rat (num : Int) (den : Nat)
  | twoSqrt2
deriving Repr, DecidableEq

/-- The enclosure of a class radius. -/
def radI (p : Nat) : RadLit → DI
  | .rat num den => ofRat p num den
  | .twoSqrt2 => sqrtNN p (ofInt p 8)

/-- A block literal `(L₁, L₂, L₃)`, each `num/den`. -/
structure BlockLit where
  n1 : Int
  d1 : Nat
  n2 : Int
  d2 : Nat
  n3 : Int
  d3 : Nat
deriving Repr, DecidableEq

/-- The class radius of class `a` (`0 ↦ L₂`, `1 ↦ L₃`, otherwise `2√2`). -/
def BlockLit.rad (B : BlockLit) (a : Nat) : RadLit :=
  if a = 0 then .rat B.n2 B.d2 else if a = 1 then .rat B.n3 B.d3 else .twoSqrt2

/-- `(ρ² + ρ′² − 4)/(2ρρ′)`. The caller guards `0 < (mul p (ofInt p 2) (mul p A B)).lo`. -/
def sepCosI (p : Nat) (A B : DI) : DI :=
  divPos p (sub (add (mul p A A) (mul p B B)) (ofInt p 4)) (mul p (ofInt p 2) (mul p A B))

/-- The guard of `sepCosI`: the denominator's enclosure is positive. -/
def sepCosOk (p : Nat) (A B : DI) : Bool := ile 1 (mul p (ofInt p 2) (mul p A B)).lo

/-- `tan(γ/2) = √((1 − q)/(1 + q))` for `γ = arccos q`. The caller guards `0 < (1 + Q).lo`. -/
def tanHalfI (p : Nat) (Q : DI) : DI :=
  sqrtNN p (divPos p (sub (ofInt p 1) Q) (add (ofInt p 1) Q))

/-- `cos(γ/2) = √((1 + q)/2)` for `γ = arccos q`. -/
def cosHalfI (p : Nat) (Q : DI) : DI := sqrtNN p (divNat (add (ofInt p 1) Q) 2)

/-- The guard shared by `tanHalfI` and the soundness lemmas: `−1 < q < 1` certified. -/
def qOk (p : Nat) (Q : DI) : Bool :=
  ile 1 (add (ofInt p 1) Q).lo && ile 1 (sub (ofInt p 1) Q).lo

end Sausage.Census.Chk
