/-!
# A Mathlib-free copy of `Cert/Dyadic.lean`'s DEFINITIONS (lane `leandeep`; DEEP-PLAN §2.2)

Every `def` below is the verbatim text of the same-named definition in `SausageLean/Cert/Dyadic.lean`
(extracted mechanically by `lean/cert-gen-trk/trk_core.py`; the `DI` operations are written
`DI.add` etc. because the copy does not open a `DI` namespace), placed in the namespace
`Sausage.Cert.Trk` with NO Mathlib import, so that a kernel run of the trkcert checker costs a
few hundred MB per process instead of the 3.4 GB Mathlib import (D7-PLAN §4.1; leand7's
definitions/semantics split is not yet written, and `Cert/Dyadic.lean` is leand7's file, rule 2).
The semantics are NOT restated here: `Cert/TrkSound.lean` (to come) proves each copy equal to
its original by `rfl` and transfers `Dyadic.lean`'s `mem_*` lemmas. No `partial`, no
well-founded recursion, no `native_decide`. GENERATED: regenerate, do not edit.
-/

namespace Sausage.Cert.Trk

def twoPow (p : Nat) : Int := ((2 ^ p : Nat) : Int)

def fdiv (n d : Int) : Int := n / d

def cdiv (n d : Int) : Int := (n + d - 1) / d

def isub : Int → Int → Int
  | .ofNat m, .ofNat n => Int.subNatNat m n
  | .ofNat m, .negSucc n => .ofNat (m + n + 1)
  | .negSucc m, .ofNat n => .negSucc (m + n)
  | .negSucc m, .negSucc n => Int.subNatNat n m

def ile : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

def imin (a b : Int) : Int := if ile a b then a else b

def imax (a b : Int) : Int := if ile a b then b else a

structure DI where
  lo : Int
  hi : Int
deriving Repr, DecidableEq, Inhabited

def DI.add (I J : DI) : DI := ⟨I.lo + J.lo, I.hi + J.hi⟩

def DI.neg (I : DI) : DI := ⟨isub 0 I.hi, isub 0 I.lo⟩

def DI.sub (I J : DI) : DI := ⟨isub I.lo J.hi, isub I.hi J.lo⟩

def DI.minI (I J : DI) : DI := ⟨imin I.lo J.lo, imin I.hi J.hi⟩

def DI.maxI (I J : DI) : DI := ⟨imax I.lo J.lo, imax I.hi J.hi⟩

def DI.hull (I J : DI) : DI := ⟨imin I.lo J.lo, imax I.hi J.hi⟩

def DI.ofInt (p : Nat) (n : Int) : DI := ⟨n * twoPow p, n * twoPow p⟩

def DI.ofRat (p : Nat) (num : Int) (den : Nat) : DI :=
  ⟨fdiv (num * twoPow p) den, cdiv (num * twoPow p) den⟩

def DI.mul (p : Nat) (I J : DI) : DI :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨fdiv (imin (imin a b) (imin c d)) (twoPow p), cdiv (imax (imax a b) (imax c d)) (twoPow p)⟩

def DI.divPos (p : Nat) (I J : DI) : DI :=
  let a := I.lo * twoPow p
  let b := I.hi * twoPow p
  ⟨imin (imin (fdiv a J.hi) (fdiv a J.lo)) (imin (fdiv b J.hi) (fdiv b J.lo)),
   imax (imax (cdiv a J.hi) (cdiv a J.lo)) (imax (cdiv b J.hi) (cdiv b J.lo))⟩

def DI.divNat (I : DI) (n : Nat) : DI := ⟨fdiv I.lo n, cdiv I.hi n⟩

def DI.halve (I : DI) (k : Nat) : DI := ⟨fdiv I.lo (twoPow k), cdiv I.hi (twoPow k)⟩

def DI.pow (p : Nat) (I : DI) : Nat → DI
  | 0 => DI.ofInt p 1
  | n + 1 => DI.mul p (DI.pow p I n) I

def sqrtIter (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let y := (x + n / x) / 2
    if y < x then sqrtIter n fuel y else x

def sqrtStart (n : Nat) : Nat := 2 ^ (Nat.log2 n / 2 + 1)

def sqrtLo (n : Nat) : Nat :=
  let r := sqrtIter n 64 (sqrtStart n)
  if r * r ≤ n then r else 0

def sqrtHi (n : Nat) : Nat :=
  let r := sqrtIter n 64 (sqrtStart n) + 1
  if n ≤ r * r then r else n

def DI.sqrtNN (p : Nat) (I : DI) : DI :=
  ⟨(sqrtLo ((imax I.lo 0).toNat * 2 ^ p) : Nat), (sqrtHi ((imax I.hi 0).toNat * 2 ^ p) : Nat)⟩

end Sausage.Cert.Trk
