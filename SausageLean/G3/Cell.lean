import SausageLean.Cert.M5Leaf
import SausageLean.Cert1D.Gamma3Gen

/-!
# The stage-2 evaluator for `Γ₃` at `d = 5, 6`: the 2-D cell sum on the sphere of the triple's
span (lane `leang3`)

STATUS: LIVE — lane `leang3`, 2026-10-07. Definitions only; the soundness
lemmas live in `G3/CellSound.lean`.

The remainder of the bridge of `lem:gamma3-exact` (`Cert1D/TripleBridge.lean`:
`𝔐(E, 2) = Σ F(γ_ij) + K (R − θ)`) is, by the rank-3 projection law and the chart
`v(x, θ) = cos x · η₁ + sin x (cos θ · b₂ + sin θ · b₃)` of the 2-sphere of the span
(`G3/Chart.lean`),

`R − θ = (1/4π) ∫_0^π ∫_0^{2π} Ψ̃_d(μ(x, θ)) dθ sin x dx`,  `μ(x, θ) = min_j ⟨v(x, θ), η_j⟩`,

with `Ψ̃_d(μ) = E_t[φ(tμ)] − 1` for `μ > 0` (`0` otherwise), `t` the radial law
`t² (1 − t²)^{(d−5)/2}` on `[0, 1]`, `φ(a) = min(1/a, 1/√(1 − a²))^d`. On a cell `X × Θ` with `μ ∈ [a, b]`, `0 < a ≤ b ≤ 1`:

`Ψ̃_d(μ) ≥ Ψlo_d(a, b) − 1`,  `Ψlo_d(a, b) := E_t[min((1 − t²a²)^{−d/2}, (tb)^{−d})]`

(`G3/Radial.lean`: the two branches are monotone in opposite directions, and the switch is at
`t₁ = 1/√(a² + b²)`), whose two pieces are elementary:

* `d = 5` (`E_t = 3 ∫ · t² dt`): `3 ∫_0^{T} t²(1 − a²t²)^{−5/2} = T³ (1 − a²T²)^{−3/2}`,
  `3 ∫_T^1 (tb)^{−5} t² = (3/2) b^{−5} (T^{−2} − 1)`;
* `d = 6` (`E_t = (16/π) ∫ · t² √(1 − t²) dt`): `(16/π) ∫_0^T t² √(1 − t²) (1 − a²t²)^{−3}
  = (16/π) [U/(8(1 + U²)) − U/(4(1 + U²)²) + arctan U / 8] / κ³`, `κ = √(1 − a²)`,
  `U = κ T/√(1 − T²)` (`= κ^{−3}` at `T = 1`); `(16/π) ∫_T^1 (tb)^{−6} t² √(1 − t²)
  = (16/(3π)) b^{−6} (1 − T²)^{3/2} / T³`; `arctan U = arccos(1/√(1 + U²))` through `acosV`.

The frame: `η₁ = b₁`, `η₂ = c₁₂ b₁ + s₁₂ b₂`, `η₃ = c₁₃ b₁ + s₁₃ cos δ · b₂ + s₁₃ sin δ · b₃` with
`cos δ = (c₂₃ − c₁₂ c₁₃)/(s₁₂ s₁₃)` (`G3/Frame.lean`), every coordinate an interval over the
`γ`-box. The cell sum: rows `X_i = [i h_x, (i + 1) h_x]` on `[0, π/2)` with weight
`cos(i h_x) − cos((i + 1) h_x)`, columns `Θ_j = [j h_θ, (j + 1) h_θ]` on `[0, 2π)`; the sum
`S = Σ_i w_i Σ_j (Ψlo − 1)⁺_{ij} h_θ ≤ 4π (R − θ)`, so `K S ≤ 4π K (R − θ)`.

TESTED INEQUALITY, IN WORDS (`G3/Sweep.lean`): a stage-2 box is certified when the sum of the three
kernel lower bounds of `4π F` on its sides PLUS `K · S` is GREATER THAN ZERO.
-/

open Sausage.Cert Sausage.Cert.DI

namespace Sausage.G3

/-! ### `sin`, `cos` on `[0, 2π]` from the endpoints -/

/-- `2π` at scale `p`. -/
def twoPiI (p : Nat) : DI := mul p (ofInt p 2) (piI p)
/-- `3π/2` at scale `p`. -/
def threePiHalfI (p : Nat) : DI := divNat (mul p (ofInt p 3) (piI p)) 2

/-- `cos(t / 2^p)` for a dyadic `t ∈ [0, 2π]`: `cos t = cos(2π − t)` beyond `π`. -/
def cosPt (p m : Nat) (t : Int) : DI :=
  if ile t (piI p).lo then cosC p m ⟨t, t⟩ else cosC p m (sub (twoPiI p) ⟨t, t⟩)

/-- `sin(t / 2^p)` for a dyadic `t ∈ [0, 2π]`, by quadrant reflection. -/
def sinPt (p m : Nat) (t : Int) : DI :=
  if ile t (halve (piI p) 1).lo then sinC p m ⟨t, t⟩
  else if ile t (piI p).lo then sinC p m (sub (piI p) ⟨t, t⟩)
  else if ile t (threePiHalfI p).lo then neg (sinC p m (sub ⟨t, t⟩ (piI p)))
  else neg (sinC p m (sub (twoPiI p) ⟨t, t⟩))

/-- `cos` on a cell `Θ ⊆ [0, 2π]`: the hull of the endpoint values, and `−1` if `π ∈ Θ`. -/
def cosFull (p m : Nat) (Θ : DI) : DI :=
  let a := cosPt p m Θ.lo
  let b := cosPt p m Θ.hi
  let h := hull a b
  if ile Θ.lo (piI p).hi && ile (piI p).lo Θ.hi then ⟨-twoPow p, h.hi⟩ else h

/-- `sin` on a cell `Θ ⊆ [0, 2π]`: the hull of the endpoint values, `1` if `π/2 ∈ Θ`, `−1` if
`3π/2 ∈ Θ`. -/
def sinFull (p m : Nat) (Θ : DI) : DI :=
  let a := sinPt p m Θ.lo
  let b := sinPt p m Θ.hi
  let h := hull a b
  let h1 := if ile Θ.lo (halve (piI p) 1).hi && ile (halve (piI p) 1).lo Θ.hi
    then ⟨h.lo, twoPow p⟩ else h
  if ile Θ.lo (threePiHalfI p).hi && ile (threePiHalfI p).lo Θ.hi then ⟨-twoPow p, h1.hi⟩ else h1

/-! ### The frame of a `γ`-box -/

/-- The frame coordinates of `η₂ = (c₁₂, s₁₂, 0)` and `η₃ = (c₁₃, u₃, w₃)`. -/
structure Frame where
  c12 : DI
  s12 : DI
  c13 : DI
  u3 : DI
  w3 : DI

/-- The frame of the box `G12 × G13 × G23` (angles in radians at scale `p`), with the guard
`0 < (s₁₂ s₁₃).lo`; `cos δ` clamped to `[−1, 1]`, `sin δ = √(1 − cos² δ) ≥ 0`. -/
def frameOf (p m : Nat) (G12 G13 G23 : DI) : Frame × Bool :=
  let c12 := cosC p m G12
  let s12 := sinC p m G12
  let c13 := cosC p m G13
  let s13 := sinC p m G13
  let c23 := cosC p m G23
  let den := mul p s12 s13
  let cd := divPos p (sub c23 (mul p c12 c13)) den
  let cd' : DI := ⟨imax cd.lo (-twoPow p), imin cd.hi (twoPow p)⟩
  let sd := sqrtNN p (sub (ofInt p 1) (mul p cd' cd'))
  (⟨c12, s12, c13, mul p s13 cd', mul p s13 sd⟩, ile 1 den.lo)

/-! ### `Ψlo_d(a, b)` -/

/-- `(1 − a²)^{−3/2}` at a dyadic `a ∈ [0, 1)` (guarded). -/
def psiFull (p : Nat) (a : Int) : DI × Bool :=
  let om := sub (ofInt p 1) (mul p ⟨a, a⟩ ⟨a, a⟩)
  divG p (ofInt p 1) (mul p om (sqrtNN p om))

/-- `3 ∫_0^{T} t² (1 − a²t²)^{−5/2} dt = T³ (1 − a²T²)^{−3/2}` (guarded). -/
def a5 (p : Nat) (a T : Int) : DI × Bool :=
  let om := sub (ofInt p 1) (mul p (mul p ⟨a, a⟩ ⟨a, a⟩) (mul p ⟨T, T⟩ ⟨T, T⟩))
  divG p (pow p ⟨T, T⟩ 3) (mul p om (sqrtNN p om))

/-- `3 ∫_T^1 (tb)^{−5} t² dt = (3/2) b^{−5} (T^{−2} − 1)` (guarded); `0` at `T = 1`. -/
def s5 (p : Nat) (b T : Int) : DI × Bool :=
  if ile (twoPow p) T then (⟨0, 0⟩, true) else
  let iT := divG p (ofInt p 1) (mul p ⟨T, T⟩ ⟨T, T⟩)
  let ib := divG p (ofInt p 1) (pow p ⟨b, b⟩ 5)
  (divNat (mul p (ofInt p 3) (mul p ib.1 (sub iT.1 (ofInt p 1)))) 2, iT.2 && ib.2)

/-- `(16/π) ∫_0^T t² √(1 − t²) (1 − a²t²)^{−3} dt` at `T < 1`:
`(16/π) [U/(8(1 + U²)) − U/(4(1 + U²)²) + arctan U / 8] / κ³`, `κ = √(1 − a²)`,
`U = κ T / √(1 − T²)`, `arctan U = arccos(1/√(1 + U²))` by `acosV` with `m + 2` term pairs
(the verification of `acosV` fails at `m = 2` on the cells near the pole, measured) (guarded). -/
def a6 (p m : Nat) (a T : Int) : DI × Bool :=
  let om := sub (ofInt p 1) (mul p ⟨a, a⟩ ⟨a, a⟩)
  let k := sqrtNN p om
  let oT := sub (ofInt p 1) (mul p ⟨T, T⟩ ⟨T, T⟩)
  let U := divG p (mul p k ⟨T, T⟩) (sqrtNN p oT)
  let U2 := add (ofInt p 1) (mul p U.1 U.1)
  let z := divG p (ofInt p 1) (sqrtNN p U2)
  let at_ := Sausage.Cert.M5.acosV p (m + 2) 30 z.1
  let t1 := divG p U.1 (mul p (ofInt p 8) U2)
  let t2 := divG p U.1 (mul p (ofInt p 4) (mul p U2 U2))
  let num := add (sub t1.1 t2.1) (halve at_.1 3)
  let r := divG p (mul p (ofInt p 16) num) (mul p (piI p) (mul p k om))
  (r.1, U.2 && z.2 && at_.2 && t1.2 && t2.2 && r.2)

/-- `(16/π) ∫_T^1 (tb)^{−6} t² √(1 − t²) dt = (16/(3π)) b^{−6} (1 − T²)^{3/2} / T³` (guarded); `0` at
`T = 1`. -/
def s6 (p : Nat) (b T : Int) : DI × Bool :=
  if ile (twoPow p) T then (⟨0, 0⟩, true) else
  let oT := sub (ofInt p 1) (mul p ⟨T, T⟩ ⟨T, T⟩)
  let num := mul p (ofInt p 16) (mul p oT (sqrtNN p oT))
  let den := mul p (ofInt p 3) (mul p (piI p) (mul p (pow p ⟨b, b⟩ 6) (pow p ⟨T, T⟩ 3)))
  divG p num den

/-- `Ψlo_d(a, b)` for dyadic `0 < a ≤ b ≤ 1`: `(1 − a²)^{−3/2}` when `a² + b² ≤ 1`; otherwise the two
pieces at `T₁ = ⌊1/√(a² + b²)⌋`, `T₂ = ⌈1/√(a² + b²)⌉` (capped at `1`). -/
def psiLo (p m d : Nat) (a b : Int) : DI × Bool :=
  let S2 := add (mul p ⟨a, a⟩ ⟨a, a⟩) (mul p ⟨b, b⟩ ⟨b, b⟩)
  if ile S2.hi (twoPow p) then psiFull p a else
  let T := divG p (ofInt p 1) (sqrtNN p S2)
  let T1 := imin T.1.lo (twoPow p)
  let T2 := imin T.1.hi (twoPow p)
  if ile (twoPow p) T1 then
    let r := psiFull p a
    (r.1, r.2 && T.2)
  else if d = 5 then
    let A := a5 p a T1
    let S := s5 p b T2
    (add A.1 S.1, T.2 && A.2 && S.2)
  else
    let A := a6 p m a T1
    let S := s6 p b T2
    (add A.1 S.1, T.2 && A.2 && S.2)

/-! ### One cell, one row, one box -/

/-- The lower bound of `Ψ̃_d` on a cell from the trig enclosures `CX, SX` (row) and `CT, ST`
(column): `0` where the `μ`-enclosure reaches `0`, else `(Ψlo_d(μ.lo, min μ.hi 1) − 1)⁺`. -/
def cellLo (p m d : Nat) (fr : Frame) (CX SX CT ST : DI) : Int × Bool :=
  let m2 := add (mul p CX fr.c12) (mul p SX (mul p CT fr.s12))
  let m3 := add (mul p CX fr.c13) (mul p SX (add (mul p CT fr.u3) (mul p ST fr.w3)))
  let mu := minI CX (minI m2 m3)
  if ile mu.lo 0 then (0, true) else
  let r := psiLo p m d mu.lo (imin mu.hi (twoPow p))
  (imax (r.1.lo - twoPow p) 0, r.2)

/-- The row sum `Σ_j cellLo_j · h_θ` over columns `j ∈ [lo, hi)` (balanced), at scale `p`. -/
def rowSum (p m d : Nat) (fr : Frame) (CX SX : DI) (hθ : Int) :
    Nat → Nat → Nat → Int × Bool
  | 0, _, _ => (0, false)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then (0, true)
    else if hi = lo + 1 then
      let Θ : DI := ⟨lo * hθ, (lo + 1) * hθ⟩
      let c := cellLo p m d fr CX SX (cosFull p m Θ) (sinFull p m Θ)
      (fdiv (c.1 * hθ) (twoPow p), c.2)
    else
      let r1 := rowSum p m d fr CX SX hθ fuel lo ((lo + hi) / 2)
      let r2 := rowSum p m d fr CX SX hθ fuel ((lo + hi) / 2) hi
      (r1.1 + r2.1, r1.2 && r2.2)

/-- The box sum `Σ_i w_i · rowSum_i` over rows `i ∈ [lo, hi)` (balanced), `w_i = cos(i h_x) −
cos((i + 1) h_x)` floored at `0`, columns `[0, nθ)`; at scale `p`. -/
def boxSum (p m d : Nat) (fr : Frame) (hx hθ : Int) (nθ : Nat) :
    Nat → Nat → Nat → Int × Bool
  | 0, _, _ => (0, false)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then (0, true)
    else if hi = lo + 1 then
      let X : DI := ⟨lo * hx, (lo + 1) * hx⟩
      let CX := cosC p m X
      let SX := sinC p m X
      let w := imax (sub (cosC p m ⟨lo * hx, lo * hx⟩) (cosC p m ⟨(lo + 1) * hx, (lo + 1) * hx⟩)).lo 0
      let r := rowSum p m d fr CX SX hθ 64 0 nθ
      (fdiv (w * r.1) (twoPow p), r.2)
    else
      let r1 := boxSum p m d fr hx hθ nθ fuel lo ((lo + hi) / 2)
      let r2 := boxSum p m d fr hx hθ nθ fuel ((lo + hi) / 2) hi
      (r1.1 + r2.1, r1.2 && r2.2)

/-- `K · S` for the box `G12 × G13 × G23`: a lower bound of `4π K (R − θ)` at scale `p`, with the
frame guard. -/
def rhoBox (p m d : Nat) (K : DI) (G12 G13 G23 : DI) (hx hθ : Int) (nx nθ : Nat) : Int × Bool :=
  let fr := frameOf p m G12 G13 G23
  let S := boxSum p m d fr.1 hx hθ nθ 64 0 nx
  (fdiv (K.lo * imax S.1 0) (twoPow p), fr.2 && S.2)

end Sausage.G3
