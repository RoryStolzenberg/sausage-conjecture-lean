import SausageLean.Census.ChkCore

/-!
# The checker of the shipped lens upper bounds (`lem:app-lens`, d = 5)

The census floors of `lem:five-norms` use upper bounds `lh/2^40` on the lens `ℓ₅(x, γ)` of two
caps of angular radius `x = mπ/J` (a grid node) whose centres are at angle `γ = arccos q`, with `q`
the pair cosine bound of `lem:ds` (iii) for two class radii. `lensChk` decides one such bound at
scale `2^64` from three shipped witnesses (`LensWit`), by interval arithmetic on the closed form
printed in the proof of `lem:app-lens`:

`ℓ₅ = (1 − c)/2 − c s²/4 + (c² t R/2 + c (1 + s²/2) arcsin(c t/s) − arctan(t/R))/π`,

with `c = cos x`, `s = sin x`, `t = tan(γ/2)`, `R = √(s² − c² t²)`, valid for `0 ≤ γ < 2x`.

* `zero`: the enclosure of `R² = s² − c² t²` is `≤ 0`, so `γ ≥ 2x` and the lens is empty.
* `closed alHi beLo`: the enclosure of `R²` is positive. The two arc functions are replaced by
  shipped dyadic angles, `alHi ≥ arcsin(c t/s)` (checked by `sin alHi ≥ c t/s`, `alHi ≤ π/2`) and
  `beLo ≤ arctan(t/R)` (checked by `sin beLo · R ≤ cos beLo · t`, `beLo ≤ π/2`). Since `c ≥ 0`,
  the closed form with these angles is an upper bound.
* `lune gLo`: `x = π/2` exactly (`2m = J`), where the closed form is the lune `(π − γ)/(2π)`; a
  shipped `gLo ≤ γ` (checked by `cos gLo ≥ q`, `gLo ≤ π`) bounds it.

A bound passes when the upper end of the enclosure, at scale `2^64`, is at most `lh · 2^24`. The
soundness theorems are in `Census/Lens5ChkSound.lean`; this module holds definitions only, so
the generated family tables that import it depend on no unproved statement.
-/

namespace Sausage.Census

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Fast Sausage.Census.Chk

/-- The witness shipped with one lens value. -/
inductive LensWit where
  /-- `γ ≥ 2x`: the lens is empty. -/
  | zero
  /-- The closed form, with dyadic angles `alHi/2^64 ≥ arcsin(c t/s)`, `beLo/2^64 ≤ arctan(t/R)`. -/
  | closed (alHi beLo : Int)
  /-- `x = π/2`: the lune `(π − γ)/(2π)`, with a dyadic angle `gLo/2^64 ≤ γ`. -/
  | lune (gLo : Int)
deriving Repr, DecidableEq

/-- `R² = s² − c² t²` from enclosures `S ∋ sin x`, `C ∋ cos x`, `T ∋ tan(γ/2)`. -/
def lensR2 (S C T : DI) : DI := sub (mul 64 S S) (mul 64 (mul 64 C C) (mul 64 T T))

/-- The closed form of `lem:app-lens` at d = 5 with the angles `al/2^64`, `be/2^64` in place of
`arcsin(c t/s)` and `arctan(t/R)`, from enclosures `S, C, T, R`. -/
def lensVal (S C T R : DI) (al be : Int) : DI :=
  let S2 := mul 64 S S
  let one := ofInt 64 1
  let head := sub (divNat (sub one C) 2) (divNat (mul 64 C S2) 4)
  let inner := sub (add (divNat (mul 64 (mul 64 (mul 64 C C) T) R) 2)
    (mul 64 (mul 64 C (add one (divNat S2 2))) ⟨al, al⟩)) ⟨be, be⟩
  add head (divPos 64 inner (piI 64))

/-- The lune `(π − g)/(2π)` at `g = gLo/2^64`. -/
def lensLuneVal (gLo : Int) : DI :=
  divPos 64 (sub (piI 64) ⟨gLo, gLo⟩) (mul 64 (ofInt 64 2) (piI 64))

/-- The check of one bound `lh/2^40` on `ℓ₅(mπ/J, γ)`, from enclosures `Q ∋ cos γ` and
`T ∋ tan(γ/2)`. -/
def lensCore (J m : Nat) (Q T : DI) (lh : Int) : LensWit → Bool
  | .zero =>
    let sc := sinCosTab 64 (gridXc 64 J m) 2
    ile (lensR2 sc.1 sc.2 T).hi 0 && ile 0 lh
  | .closed al be =>
    let sc := sinCosTab 64 (gridXc 64 J m) 2
    let S := sc.1
    let C := sc.2
    let R2 := lensR2 S C T
    let R := sqrtNN 64 R2
    let y := divPos 64 (mul 64 C T) S
    let a := sinCosTab 64 ⟨al, al⟩ 2
    let b := sinCosTab 64 ⟨be, be⟩ 2
    let halfPi := (divNat (piI 64) 2).lo
    ile 1 R2.lo && ile 1 S.lo &&
      ile 0 al && ile al halfPi && ile y.hi a.1.lo &&
      ile 0 be && ile be halfPi && ile (mul 64 b.1 R).hi (mul 64 b.2 T).lo &&
      ile (lensVal S C T R al be).hi (lh * twoPow 24)
  | .lune g =>
    Nat.beq (2 * m) J && ile Q.hi (sinCosTab 64 ⟨g, g⟩ 2).2.lo && ile g (piI 64).lo &&
      ile (lensLuneVal g).hi (lh * twoPow 24)

/-- **The lens check**: `lh/2^40 ≥ ℓ₅(mπ/J, arccos q)` for `q` the pair cosine bound of the class
radii `ra`, `rb` (`lem:ds` (iii)), with the shipped witness `w`. -/
def lensChk (J m : Nat) (ra rb : RadLit) (lh : Int) (w : LensWit) : Bool :=
  let A := radI 64 ra
  let B := radI 64 rb
  let Q := sepCosI 64 A B
  sepCosOk 64 A B && qOk 64 Q && lensCore J m Q (tanHalfI 64 Q) lh w

/-- A family table: per grid index `m ≤ J/2`, the shipped bound `lh` and its witness. -/
def lensTabCheck (J : Nat) (ra rb : RadLit) : List (Nat × Int × LensWit) → Bool
  | [] => true
  | (m, lh, w) :: rest => Nat.ble (2 * m) J && lensChk J m ra rb lh w && lensTabCheck J ra rb rest

/-- The witness of the integer triple `(tag, a, b)`: `0 ↦ zero`, `1 ↦ closed a b`, `2 ↦ lune a`.
Any other tag decodes to `closed (-1) (-1)`, which `lensCore` refuses (`0 ≤ alHi` fails). -/
def lensWitOf (tag a b : Int) : LensWit :=
  if tag == 0 then .zero else if tag == 1 then .closed a b else if tag == 2 then .lune a
  else .closed (-1) (-1)

/-- A family table from its flat integer list `m, lh, tag, a, b, m, lh, …` (the data form of the
generated modules). Every decoded entry is checked by `lensTabCheck`; a trailing group of fewer
than five integers decodes to nothing. -/
def lensTabOf : List Int → List (Nat × Int × LensWit)
  | m :: lh :: tag :: a :: b :: rest => (m.toNat, lh, lensWitOf tag a b) :: lensTabOf rest
  | _ => []

end Sausage.Census
