import SausageLean.Small.P55PartsDefs
import SausageLean.Cert.Union3

/-!
# The rate of `Ψ_B` on a pair of a 4-code over a parameter box: the kernel checker (definitions)

`eq:layer-rate` (pass-7c label) at `d = 5`: the rate of `Ψ_B` on a pair is
`R = [(2 − K) J(π/2) + K ∫_0^{π/2} w₂′(x) J(x) dx]/(5κ₅)`, where `J(x)` is a linear form in the
flat volumes `(vol, A, v₂)` of the pair's wall `B_ρ` cut by the half-spaces `H = {⟨w, e₀⟩ ≥ t}`
and `H′ = {⟨w, n_θ⟩ ≥ t′}` of the other two points (`lem:wall-parts`, pass-7c label),
`ρ = √(1 − 2cos²x/(1 + g))`, `t = τ cos x`, `t′ = τ′ cos x`, `A = a(ρ, t) + a(ρ, t′)`:
`J = −(4/3)vol + (5/3)A − 2v₂` on the band `(x₋, π/2 − x₋)` where `ψ < 0`, and
`J = −(4/3)vol + 2A − 3v₂` elsewhere and at `π/2`. `rate4Lo` is a lower end of `R` at every
parameter tuple `(g, τ, τ′, cos θ)` of a box (`lem:parts-mono`, pass-7c label, and the bound
displayed after it):

* **`v₂` at a corner** (`v2posD`): for `t, t′ ≥ 0` the closed form of `lem:parts-mono` `it:pm-div`,
  `v₂ = ⅓(ρ·ρ²L − t·A₁ − t′·A₂)`, with `L = 4π ω(capT e₀ (t/ρ) ∩ capT n_θ (t′/ρ))` the two-cap
  lens of `S²` (the census's `pairOf`/`lens2`) and `A₁`, `A₂` circular segments (`segD`). The
  other sign patterns reduce to it by reflecting a cut (`v2D`); the trivial bounds
  `max(0, a + a′ − vol) ≤ v₂ ≤ min(a, a′)` clamp the result and replace it where an `arccos` or
  a lens decision is not certified.
* **the parts over an `x`-cell** (`parts4`): `ρ` and the clamped `t`, `t′` over the cell
  (`it:pm-cell`), `cos θ ∈ [c₁, c₂]`; `vol`, `A` at their corners; `v₂` and
  `v₀ = vol − A + v₂` each at its own extremal corner (`it:pm-mono`: `v₂` is non-increasing and
  `v₀` non-decreasing in `t`, `t′`, both non-decreasing in `ρ` and non-increasing in `θ`).
* **the form** (`form3`): the best of the three representations in `(vol, A, v₂)`,
  `(v₀, v₁, v₂)`, `(vol, v₀, v₂)`, `v₁ = A − 2v₂ = vol − v₀ − v₂ ≥ 0`.
* **the cells and the rate** (`cell4Lo`, `cells4Lo`, `rate4Lo`): as for the 3-code rate, with the
  band form, the form elsewhere, or the worse of the two on a cell that meets a band end.
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3

/-! ## Circular segments -/

/-- **The area of a circular segment** from enclosures `R2 ∋ R²` and `H ∋ h`:
`R² arccos(h/R) − h√(R² − h²)`, `0` when `h ≥ R`, `πR²` when `h ≤ −R`, and the trivial
`[0, πR²]` when `R` is not certified positive. The bit is the `arccos` verification. -/
def segD (p sl : Nat) (R2 H : DI) : DI × Bool :=
  let R := sqrtNN p R2
  let full := mul p (piI p) R2
  if ile R.hi H.lo then (⟨0, 0⟩, true)
  else if ile H.hi (isub 0 R.hi) then (full, true)
  else if ile 1 R.lo then
    let a := Fast.acosFastPt p sl (divPos p H R)
    (sub (mul p R2 a.1) (mul p H (sqrtNN p (sub R2 (sqD p H)))), a.2)
  else (⟨0, full.hi⟩, true)

/-! ## `v₂` at a corner -/

/-- **`v₂` at a corner with non-negative thresholds** `(ρ, t, t′, cos θ) = (r, tk, tl, c)/2^p`,
`0 ≤ tk, tl < r`, `−1 < c < 1`: `⅓(ρ·ρ²L − t·A₁ − t′·A₂)` (`lem:parts-mono` `it:pm-div`), with
the lens `L` of the caps `capT e₀ (t/ρ)`, `capT n_θ (t′/ρ)` and the segments
`A₁ = seg(√(ρ² − t²), (t′ − t cos θ)/sin θ)`, `A₂ = seg(√(ρ² − t′²), (t − t′ cos θ)/sin θ)`. The bit
certifies the lens's decisions, the `arccos` values and the divisors. -/
def v2posD (p sl : Nat) (r tk tl c : Int) : DI × Bool :=
  let one := ofInt p 1
  let rI := ptD r
  let G := ptD c
  let CA := divPos p (ptD tk) rI
  let CB := divPos p (ptD tl) rI
  let SA := sqrtNN p (sub one (sqD p CA))
  let SB := sqrtNN p (sub one (sqD p CB))
  let S := sqrtNN p (sub one (sqD p G))
  let twoPi := add (piI p) (piI p)
  let P := pairOf p sl (eta p) G CA CB SA SB S
  let L := lens2 p twoPi CA CB (mul p twoPi (sub one CA)) (mul p twoPi (sub one CB)) P
  let r2 := sqD p rI
  let A1 := segD p sl (sub r2 (sqD p (ptD tk))) (divPos p (sub (ptD tl) (mul p (ptD tk) G)) S)
  let A2 := segD p sl (sub r2 (sqD p (ptD tl))) (divPos p (sub (ptD tk) (mul p (ptD tl) G)) S)
  (divNat (sub (sub (mul p rI (mul p r2 L.1)) (mul p (ptD tk) A1.1)) (mul p (ptD tl) A2.1)) 3,
    P.guard && L.2 && A1.2 && A2.2 && ile 1 S.lo && ile 1 r && ile (tk + 1) r &&
      ile (tl + 1) r && ile 0 tk && ile 0 tl)

/-- The trivial bounds `[max(0, a + a′ − vol), min(a, a′)]` of `v₂` at a corner. -/
def v2Triv (p : Nat) (r tk tl : Int) : DI :=
  ⟨imax 0 (isub ((capD p r tk).lo + (capD p r tl).lo) (capD p r (isub 0 r)).hi),
   imin (capD p r tk).hi (capD p r tl).hi⟩

/-- A certified enclosure clamped to the trivial bounds `B`, or `B` itself when not certified. -/
def clampV (B : DI) (x : DI × Bool) : DI :=
  if x.2 then ⟨imax x.1.lo B.lo, imin x.1.hi B.hi⟩ else B

/-- **`v₂` at a corner, any signs** `(ρ, t, t′, cos θ) = (r, tk, tl, c)/2^p`, `r ≥ 0`: a negative
threshold is reflected (`B ∩ H ∩ H′ = (B ∩ H) ∖ (B ∩ H ∩ {⟨w, n_θ⟩ < t′})`, and likewise), so the
closed form is used at non-negative thresholds only; the result is clamped to the trivial
bounds `[max(0, a + a′ − vol), min(a, a′)]`, which replace it where the closed form is not
certified. -/
def v2D (p sl : Nat) (r tk tl c : Int) : DI :=
  let B := v2Triv p r tk tl
  if ile tk (isub 0 1) then
    if ile tl (isub 0 1) then
      clampV B (let w := v2posD p sl r (isub 0 tk) (isub 0 tl) c
        (add (sub (sub (capD p r (isub 0 r)) (capD p r (isub 0 tk))) (capD p r (isub 0 tl))) w.1,
          w.2))
    else clampV B (let w := v2posD p sl r (isub 0 tk) tl (isub 0 c); (sub (capD p r tl) w.1, w.2))
  else if ile tl (isub 0 1) then
    clampV B (let w := v2posD p sl r tk (isub 0 tl) (isub 0 c); (sub (capD p r tk) w.1, w.2))
  else clampV B (v2posD p sl r tk tl c)

/-! ## The parts over an `x`-cell, and the kernel's forms -/

/-- Enclosures of `vol`, `A = a + a′`, `v₂` and `v₀ = vol − A + v₂` over a cell. -/
structure Parts4 where
  V : DI
  A : DI
  v2 : DI
  v0 : DI

/-- **The parts over a box** `ρ ∈ [r1, r2]`, `t ∈ [k1, k2]`, `t′ ∈ [l1, l2]`,
`cos θ ∈ [c1, c2]` (`lem:parts-mono` `it:pm-cell`): each volume at its extremal corner. -/
def parts4 (p sl : Nat) (r1 r2 k1 k2 l1 l2 c1 c2 : Int) : Parts4 :=
  let w0l := add (sub (sub (capD p r1 (isub 0 r1)) (capD p r1 k1)) (capD p r1 l1))
    (v2D p sl r1 k1 l1 c1)
  let w0h := add (sub (sub (capD p r2 (isub 0 r2)) (capD p r2 k2)) (capD p r2 l2))
    (v2D p sl r2 k2 l2 c2)
  ⟨⟨(capD p r1 (isub 0 r1)).lo, (capD p r2 (isub 0 r2)).hi⟩,
   ⟨(capD p r1 k2).lo + (capD p r1 l2).lo, (capD p r2 k1).hi + (capD p r2 l1).hi⟩,
   ⟨(v2D p sl r1 k2 l2 c1).lo, (v2D p sl r2 k1 l1 c2).hi⟩,
   ⟨imax w0l.lo 0, w0h.hi⟩⟩

/-- `v₁ = A − 2v₂ = vol − v₀ − v₂ ≥ 0` from the parts. -/
def Parts4.v1 (P : Parts4) : DI :=
  ⟨imax (imax (isub P.A.lo (2 * P.v2.hi)) (isub (isub P.V.lo P.v0.hi) P.v2.hi)) 0,
   imin (isub P.A.hi (2 * P.v2.lo)) (isub (isub P.V.hi P.v0.lo) P.v2.lo)⟩

/-- **The form `(aV·vol + aA·A + a₂·v₂)/3`** over the parts: the best of the representations in
`(vol, A, v₂)`, `(v₀, v₁, v₂)` and `(vol, v₀, v₂)` (lower end, upper end). -/
def form3 (aV aA a2 : Int) (P : Parts4) : Int × Int :=
  let r1 := add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)
  let r2 := add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2)
  let r3 := add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2)
  (fdiv (imax (imax r1.lo r2.lo) r3.lo) 3, cdiv (imin (imin r1.hi r2.hi) r3.hi) 3)

/-! ## The cells and the rate -/

/-- The kernel's form on the open cell `(arccos(ca/2^p), arccos(cb/2^p))`: the band form
`(−4, 5, −6)/3` if the cell lies in `[x₋, π/2 − x₋]`, the form `(−4, 6, −9)/3` if it lies outside
`(x₋, π/2 − x₋)`, else the worse of the two (lower end, upper end). -/
def kern4 (p : Nat) (ca cb : Int) (P : Parts4) : Int × Int :=
  let band := form3 (-4) 5 (-6) P
  let spl := form3 (-4) 6 (-9) P
  if !(ltXm p ca) && leXp p cb then band
  else if leXm p cb || !(ltXp p ca) then spl
  else (imin band.1 spl.1, imax band.2 spl.2)

/-- **One cell's term** `∫_{x_a}^{x_b} w₂′ J` (lower end), `cos x_a = ca`, `cos x_b = cb`, `wa, wb`
the weights `w₂` there, `g ∈ G`, `τ ∈ tk`, `τ′ ∈ tl`, `cos θ ∈ [c1, c2]`. -/
def cell4Lo (p sl : Nat) (G : DI) (tk tl : TauE) (c1 c2 ca cb : Int) (wa wb : DI) : Int :=
  let one := ofInt p 1
  let P := parts4 p sl (rhoLo p (add one G).lo ca) (rhoHi p (add one G).hi cb)
    (tLo p tk ca cb) (tHi p tk ca cb) (tLo p tl ca cb) (tHi p tl ca cb) c1 c2
  let J := kern4 p ca cb P
  if secSide p cb then (mul p (sub wb wa) (ptD J.1)).lo
  else if secSide p ca then
    (mul p (sub (wQ p) wa) (ptD J.1)).lo + (mul p (sub wb (wQ p)) (ptD J.2)).lo
  else (mul p (sub wb wa) (ptD J.2)).lo

/-- **The `x`-integral over the cells** from `x = arccos(c/2^p)` (weight `wc`) to `π/2`: the grid
must decrease to `0`. -/
def cells4Lo (p sl : Nat) (G : DI) (tk tl : TauE) (c1 c2 : Int) : Int → DI → List Int → Option Int
  | c, _, [] => if c == 0 then some 0 else none
  | c, wc, c' :: rest =>
    if ile 0 c' && ile c' c then
      match wAt p c' with
      | some wc' =>
        match cells4Lo p sl G tk tl c1 c2 c' wc' rest with
        | some s => some (cell4Lo p sl G tk tl c1 c2 c c' wc wc' + s)
        | none => none
      | none => none
    else none

/-- **The rate's lower end** from the end term's lower end `Je` and the integral's `I`:
`((2 − K)Je + K·I)/(5κ₅)`, `K = 16/15`, `5κ₅ = 8π²/3`. -/
def rate4FromI (p : Nat) (Je I : Int) : Option Int :=
  let num := add (mul p (ofRat p 14 15) (ptD Je)) (mul p (ofRat p 16 15) (ptD I))
  let den := divNat (mul p (ofInt p 8) (mul p (piI p) (piI p))) 3
  if ile 1 den.lo then some (divPos p num den).lo else none

/-- **The lower end of `R^Ψ`** over the pair cosines `G`, the wall parameters `τ ∈ tk`,
`τ′ ∈ tl` and `cos θ ∈ [c1, c2]`, on the cosine grid `grid` (from `2^p` down to `0`). The end term
is the form `(−4, 6, −9)/3` at `ρ = 1`, `t = t′ = 0`. -/
def rate4Lo (p sl : Nat) (G : DI) (tk tl : TauE) (c1 c2 : Int) : List Int → Option Int
  | c :: rest =>
    if c == twoPow p && ile c1 c2 && ile (isub 0 (twoPow p)) c1 && ile c2 (twoPow p) then
      match wAt p c with
      | some wc =>
        match cells4Lo p sl G tk tl c1 c2 c wc rest with
        | some I =>
          rate4FromI p
            (form3 (-4) 6 (-9) (parts4 p sl (twoPow p) (twoPow p) 0 0 0 0 c1 c2)).1 I
        | none => none
      | none => none
    else none
  | [] => none

end Sausage.Small.P55
