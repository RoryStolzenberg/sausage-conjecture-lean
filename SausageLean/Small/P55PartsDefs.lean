import SausageLean.Small.P55XiDefs

/-!
# The rate of `Ξ` on a pair of a 3-code: the kernel checker `rate3Chk` (definitions only)

`lem:layer-box` `it:lb-box` (pass-7c label) charges a region leaf's 3-code corner with a lower
end `r` of the rate `R^Ξ_q` of `eq:layer-rate` (pass-7c label) over every (H3) 3-code whose Gram
cosines lie in a box. `rate3Chk p G q r cert` checks `r/2^p ≤ R^Ξ_q(X)` for every unit (H3)
3-code `X` of `E 5` whose three Gram cosines lie in the box `G` (scale `2^p`, pair order
`(0,1), (0,2), (1,2)`); the certificate is `j :: k :: grid` (below). Its soundness is
`Small/P55PartsSound.lean`.

**The object.** At `d = 5`, `R^Ξ_q = [(2 − K) J(π/2) + K ∫_0^{π/2} w₂′(x) J(x) dx]/(5κ₅)`, where
`J(x) = −⅔ vol + κ(x) cap` is `Ξ`'s kernel on the wall `B_ρ ∩ {⟨w, n⟩ ≥ t}` of the pair
(`lem:wall-parts`, pass-7c label), `ρ = √(1 − 2cos²x/(1 + g))`, `t = τ cos x`, and the coefficient
`κ(x)` is `½` on `[0, x₋]`, `1` on the band `(x₋, π/2 − x₋)`, `5/4` from `π/2 − x₋` on. Only the
pair cosine `g` and the wall parameter `τ` of the third point enter.

**The checker** (`lem:parts-mono` (pass-7c label) and the bound displayed after it):
* `τ` over the box (`tauSub`): `τ = n/c` with `n = 1 − (g_ik + g_jk)/(1 + g)` by interval
  arithmetic (each cosine once), and
  `c² = 1 − (g_ik + g_jk)²/(2(1 + g)) − (g_ik − g_jk)²/(2(1 − g))`
  (`lem:wall-parts` `it:wp-cut`'s `c_m²`, rewritten so that the two other cosines enter once each).
  The sign of `n` fixes one end of `τ` through the upper end of `c`, which never vanishes, so the
  enclosure survives boxes that reach a degenerate triple (`c → 0`), where the other end is
  infinite (`none`). A box with `c² ≤ 0` throughout holds no (H3) triple. The box may be bisected
  `k` times first (`8^k` sub-boxes, enclosures united).
* the `x`-cells (`cellsLo`): a shipped decreasing list of dyadic cosines from `1` to `0`, so the
  cells `[arccos c_a, arccos c_b]` partition `[0, π/2]`. On a cell, `ρ` and the clamp of `t` to
  `[−1, 1]` lie between their values at the cell's corners (`it:pm-cell`), and `cap`, `vol − cap`,
  `vol` are monotone in `(ρ, t)` (`it:pm-mono`), with `cap` in closed form (`it:pm-cap`). The
  coefficient `κ` is non-decreasing in `x`, so on a cell it lies between its value just right of
  the start and just left of the end (`coefR`, `coefL`; exact integer tests against
  `cos x₋ = (8/15)^{1/5}`).
* the weights: `w₂ = sec⁵` on `[0, π/4]` (`w₂′ ≥ 0`) and `csc⁵` on `[π/4, π/2]` (`w₂′ ≤ 0`), so
  a cell's weight `w₂(x_b) − w₂(x_a)` is computed from its end cosines (`wAt`), a cell that
  straddles `π/4` is split there (`w₂(π/4) = √2⁵`), and the cell's term is the weight times the
  lower end of `J` where `w₂′ ≥ 0` and times its upper end where `w₂′ ≤ 0`.

* the box itself may be bisected `j` times first, each box checked on its own (`rate3ChkSub`).

No weight, no parameter and no rate value is shipped: the certificate is the two bisection depths
and the cosine grid.
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI

/-! ## Interval helpers -/

/-- The point interval `[x, x]`. -/
def ptD (x : Int) : DI := ⟨x, x⟩

/-- The interval square, `[0, ·]` when the interval straddles `0`. -/
def sqD (p : Nat) (x : DI) : DI :=
  if ile 0 x.lo || ile x.hi 0 then mul p x x else ⟨0, (mul p x x).hi⟩

/-- `v` clamped to `[−2^p, 2^p]` (the reals `[−1, 1]`). -/
def clampOne (p : Nat) (v : Int) : Int := imax (isub 0 (twoPow p)) (imin v (twoPow p))

/-! ## The wall parameter `τ` over a box of cosines -/

/-- An enclosure of `τ` whose ends may be infinite: `none` is `−∞` (lower) or `+∞` (upper). -/
structure TauE where
  lo : Option Int
  hi : Option Int

/-- The enclosure that says nothing. -/
def TauE.whole : TauE := ⟨none, none⟩

/-- **`τ` over one box** `g, a, b` (`g` the pair cosine, `a, b` the cosines of the pair's two
points with the third). `none`: the box holds no triple with `c² > 0`. -/
def tauEncl (p : Nat) (g a b : DI) : Option TauE :=
  let one := ofInt p 1
  let og := add one g
  let om := sub one g
  if ile 1 og.lo && ile 1 om.lo then
    let s := add a b
    let d := sub a b
    let n := sub one (divPos p s og)
    let c2 := sub (sub one (divPos p (sqD p s) (add og og))) (divPos p (sqD p d) (add om om))
    if ile c2.hi 0 then none
    else
      let cs := sqrtNN p c2
      let chi := imin cs.hi (twoPow p)
      if ile 1 chi then
        some ⟨if ile 0 n.lo then some (divPos p (ptD n.lo) (ptD chi)).lo
              else if ile 1 cs.lo then some (divPos p (ptD n.lo) (ptD cs.lo)).lo else none,
              if ile n.hi 0 then some (divPos p (ptD n.hi) (ptD chi)).hi
              else if ile 1 cs.lo then some (divPos p (ptD n.hi) (ptD cs.lo)).hi else none⟩
      else some TauE.whole
  else some TauE.whole

/-- The lower ends united (`−∞` absorbs). -/
def joinLo : Option Int → Option Int → Option Int
  | some x, some y => some (imin x y)
  | _, _ => none

/-- The upper ends united (`+∞` absorbs). -/
def joinHi : Option Int → Option Int → Option Int
  | some x, some y => some (imax x y)
  | _, _ => none

/-- Two enclosures united; an empty box (`none`) contributes nothing. -/
def joinT : Option TauE → Option TauE → Option TauE
  | none, e => e
  | e, none => e
  | some e, some f => some ⟨joinLo e.lo f.lo, joinHi e.hi f.hi⟩

/-- The lower (`false`) or upper (`true`) half of an interval. -/
def halfD (x : DI) (up : Bool) : DI :=
  if up then ⟨fdiv (x.lo + x.hi) 2, x.hi⟩ else ⟨x.lo, fdiv (x.lo + x.hi) 2⟩

/-- **`τ` over a box bisected `k` times** (`8^k` sub-boxes, enclosures united). -/
def tauSub (p : Nat) : Nat → DI → DI → DI → Option TauE
  | 0, g, a, b => tauEncl p g a b
  | k + 1, g, a, b =>
    let f (u v w : Bool) : Option TauE := tauSub p k (halfD g u) (halfD a v) (halfD b w)
    joinT (joinT (joinT (f false false false) (f false false true))
      (joinT (f false true false) (f false true true)))
      (joinT (joinT (f true false false) (f true false true))
        (joinT (f true true false) (f true true true)))

/-! ## The parts of the wall in closed form -/

/-- **`cap = vol(B_ρ ∩ {⟨w, n⟩ ≥ t})`** at a dyadic point `ρ ≥ 0`, `t`:
`(π/3)(ρ − t′)²(2ρ + t′)`, `t′` the clamp of `t` to `[−ρ, ρ]` (`lem:parts-mono` `it:pm-cap`,
pass-7c label). The cubic is exact in integers (scale `2^{3p}`); only the factor `π/3` rounds. -/
def capD (p : Nat) (r t : Int) : DI :=
  let tc := imax (isub 0 r) (imin t r)
  let dd := isub r tc
  let v := dd * dd * (r + r + tc)
  let den := 3 * twoPow (3 * p)
  ⟨fdiv ((piI p).lo * v) den, cdiv ((piI p).hi * v) den⟩

/-- An integer multiple of an interval, exact. -/
def smulD (c : Int) (X : DI) : DI :=
  if ile 0 c then ⟨c * X.lo, c * X.hi⟩ else ⟨c * X.hi, c * X.lo⟩

/-- `12 J` with `J = −⅔ vol + (k4/4) cap`, written in `(vol, cap)` and in `(V⁰, cap)`,
`V⁰ = vol − cap = cap(ρ, −t)`; lower end at the corners `ρ ∈ [r1, r2]`, `t ∈ [t1, t2]` (each volume at the corner
where its coefficient makes the form smallest; the better of the two). -/
def lamLo (p : Nat) (k4 r1 r2 t1 t2 : Int) : Int :=
  let A := add (smulD (-8) (capD p r2 (isub 0 r2))) (smulD (3 * k4) (capD p r1 t2))
  let capB := if ile 8 (3 * k4) then capD p r1 t2 else capD p r2 t1
  let B := add (smulD (-8) (capD p r2 (isub 0 t2))) (smulD (3 * k4 - 8) capB)
  fdiv (imax A.lo B.lo) 12

/-- The upper end of `J` at the corners (the mirror of `lamLo`). -/
def lamHi (p : Nat) (k4 r1 r2 t1 t2 : Int) : Int :=
  let A := add (smulD (-8) (capD p r1 (isub 0 r1))) (smulD (3 * k4) (capD p r2 t1))
  let capB := if ile 8 (3 * k4) then capD p r2 t1 else capD p r1 t2
  let B := add (smulD (-8) (capD p r1 (isub 0 t1))) (smulD (3 * k4 - 8) capB)
  cdiv (imin A.hi B.hi) 12

/-! ## The `x`-cells -/

/-- `x = arccos(c/2^p) ≤ π/4`, i.e. `2c² ≥ 4^p`. -/
def secSide (p : Nat) (c : Int) : Bool := ile (twoPow p * twoPow p) (2 * (c * c))

/-- `arccos(c/2^p) < x₋`, i.e. `c/2^p > cos x₋ = (8/15)^{1/5}`, i.e. `15c⁵ > 8·2^{5p}`. -/
def ltXm (p : Nat) (c : Int) : Bool := !(ile (15 * (c * c * c * c * c)) (8 * twoPow (5 * p)))

/-- `arccos(c/2^p) ≤ x₋`. -/
def leXm (p : Nat) (c : Int) : Bool := ile (8 * twoPow (5 * p)) (15 * (c * c * c * c * c))

/-- `arccos(c/2^p) < π/2 − x₋`, i.e. `(1 − c²/4^p)⁵ < cos¹⁰x₋ = 64/225`. -/
def ltXp (p : Nat) (c : Int) : Bool :=
  let m := isub (twoPow (2 * p)) (c * c)
  !(ile (64 * twoPow (10 * p)) (225 * (m * m * m * m * m)))

/-- `arccos(c/2^p) ≤ π/2 − x₋`. -/
def leXp (p : Nat) (c : Int) : Bool :=
  let m := isub (twoPow (2 * p)) (c * c)
  ile (225 * (m * m * m * m * m)) (64 * twoPow (10 * p))

/-- `4κ` just right of `x = arccos(c/2^p)`: a lower end of `4κ` on any cell starting there. -/
def coefR (p : Nat) (c : Int) : Int := if ltXm p c then 2 else if ltXp p c then 4 else 5

/-- `4κ` just left of `x = arccos(c/2^p)`: an upper end of `4κ` on any cell ending there. -/
def coefL (p : Nat) (c : Int) : Int := if leXm p c then 2 else if leXp p c then 4 else 5

/-- **`w₂` at `x = arccos(c/2^p)`**: `c⁻⁵` on the `sec` side, `(1 − c²)^{−5/2}` on the `csc`
side. -/
def wAt (p : Nat) (c : Int) : Option DI :=
  let one := ofInt p 1
  if secSide p c then
    if ile 1 c then some (pow p (divPos p one (ptD c)) 5) else none
  else
    let s := sqrtNN p (sub one (mul p (ptD c) (ptD c)))
    if ile 1 s.lo then some (pow p (divPos p one s) 5) else none

/-- `w₂(π/4) = √2⁵`. -/
def wQ (p : Nat) : DI := pow p (sqrtNN p (ofInt p 2)) 5

/-- A lower end of `ρ` at `cos x = ca/2^p` and `1 + g = og/2^p` (`0` when `og < 1`). -/
def rhoLo (p : Nat) (og ca : Int) : Int :=
  if ile 1 og then
    (sqrtNN p (sub (ofInt p 1) (divPos p (mul p (ofInt p 2) (mul p (ptD ca) (ptD ca)))
      (ptD og)))).lo
  else 0

/-- An upper end of `ρ` at `cos x = cb/2^p` and `1 + g = og/2^p`, at most `1`. -/
def rhoHi (p : Nat) (og cb : Int) : Int :=
  if ile 1 og then
    imin (sqrtNN p (sub (ofInt p 1) (divPos p (mul p (ofInt p 2) (mul p (ptD cb) (ptD cb)))
      (ptD og)))).hi (twoPow p)
  else twoPow p

/-- The lower end of `t = τ cos x` over `cos x ∈ [cb, ca]`, clamped to `[−1, 1]`. -/
def tLo (p : Nat) (te : TauE) (ca cb : Int) : Int :=
  match te.lo with
  | some v => clampOne p (imin (mul p (ptD v) (ptD ca)).lo (mul p (ptD v) (ptD cb)).lo)
  | none => isub 0 (twoPow p)

/-- The upper end of `t = τ cos x` over `cos x ∈ [cb, ca]`, clamped to `[−1, 1]`. -/
def tHi (p : Nat) (te : TauE) (ca cb : Int) : Int :=
  match te.hi with
  | some v => clampOne p (imax (mul p (ptD v) (ptD ca)).hi (mul p (ptD v) (ptD cb)).hi)
  | none => twoPow p

/-- **One cell's term** `∫_{x_a}^{x_b} w₂′ J` (lower end), `cos x_a = ca`, `cos x_b = cb`,
`wa, wb` the weights `w₂` there; `g = [g1, g2]` the pair cosine. -/
def cellLo (p : Nat) (g : DI) (te : TauE) (ca cb : Int) (wa wb : DI) : Int :=
  let one := ofInt p 1
  let r1 := rhoLo p (add one g).lo ca
  let r2 := rhoHi p (add one g).hi cb
  let t1 := tLo p te ca cb
  let t2 := tHi p te ca cb
  if secSide p cb then
    (mul p (sub wb wa) (ptD (lamLo p (coefR p ca) r1 r2 t1 t2))).lo
  else if secSide p ca then
    (mul p (sub (wQ p) wa) (ptD (lamLo p (coefR p ca) r1 r2 t1 t2))).lo +
      (mul p (sub wb (wQ p)) (ptD (lamHi p (coefL p cb) r1 r2 t1 t2))).lo
  else
    (mul p (sub wb wa) (ptD (lamHi p (coefL p cb) r1 r2 t1 t2))).lo

/-- **The `x`-integral over the cells** from `x = arccos(c/2^p)` (weight `wc`) to `π/2`: the
grid must decrease to `0`. -/
def cellsLo (p : Nat) (g : DI) (te : TauE) : Int → DI → List Int → Option Int
  | c, _, [] => if c == 0 then some 0 else none
  | c, wc, c' :: rest =>
    if ile 0 c' && ile c' c then
      match wAt p c' with
      | some wc' =>
        match cellsLo p g te c' wc' rest with
        | some s => some (cellLo p g te c c' wc wc' + s)
        | none => none
      | none => none
    else none

/-- **The rate's lower end** from the integral's lower end `I`:
`((2 − K)(−5π/9) + K·I)/(5κ₅)`, `K = 16/15`, `5κ₅ = 8π²/3`. -/
def rateFromI (p : Nat) (I : Int) : Option Int :=
  let num := add (mul p (ofRat p (-14) 27) (piI p)) (mul p (ofRat p 16 15) (ptD I))
  let den := divNat (mul p (ofInt p 8) (mul p (piI p) (piI p))) 3
  if ile 1 den.lo then some (divPos p num den).lo else none

/-- **The lower end of `R^Ξ`** over the pair cosines `g` and the parameter enclosure `te`, on the
cosine grid `grid` (from `2^p` down to `0`). -/
def rateLo (p : Nat) (g : DI) (te : TauE) : List Int → Option Int
  | c :: rest =>
    if c == twoPow p then
      match wAt p c with
      | some wc =>
        match cellsLo p g te c wc rest with
        | some I => rateFromI p I
        | none => none
      | none => none
    else none
  | [] => none

/-! ## The checker -/

/-- The pair of a 3-code joining the first point of pair `q` to the third point. -/
def triA (q : Fin 3) : Fin 3 :=
  match q.val with
  | 0 => 1
  | 1 => 0
  | _ => 0

/-- The pair of a 3-code joining the second point of pair `q` to the third point. -/
def triB (q : Fin 3) : Fin 3 :=
  match q.val with
  | 0 => 2
  | 1 => 2
  | _ => 1

/-- An `(lo, hi)` pair as an interval. -/
def ofPair (x : Int × Int) : DI := ⟨x.1, x.2⟩

/-- **The 3-code rate check on one box**: `cert = k :: grid`, `k` the bisection depth of the `τ`
enclosure and `grid` the decreasing cosine grid of the `x`-cells. `true` claims `r/2^p ≤ R^Ξ_q` at
every unit (H3) 3-code of `E 5` whose Gram cosines lie in `G`. A box whose `τ` enclosure is empty
holds no (H3) 3-code, and passes. -/
def rate3ChkOne (p : Nat) (G : Tri (Int × Int)) (q : Fin 3) (r : Int) (cert : List Int) : Bool :=
  match cert with
  | k :: grid =>
    match tauSub p k.toNat (ofPair (G.get q)) (ofPair (G.get (triA q)))
        (ofPair (G.get (triB q))) with
    | none => true
    | some te =>
      match rateLo p (ofPair (G.get q)) te grid with
      | some R => ile r R
      | none => false
  | [] => false

/-- The lower (`false`) or upper (`true`) half of an `(lo, hi)` pair. -/
def halfP (x : Int × Int) (up : Bool) : Int × Int :=
  if up then (fdiv (x.1 + x.2) 2, x.2) else (x.1, fdiv (x.1 + x.2) 2)

/-- `rate3ChkOne` on every box of `j` bisections of the Gram box (`8^j` boxes). -/
def rate3ChkSub (p : Nat) : Nat → Tri (Int × Int) → Fin 3 → Int → List Int → Bool
  | 0, G, q, r, cert => rate3ChkOne p G q r cert
  | j + 1, G, q, r, cert =>
    let f (u v w : Bool) : Bool :=
      rate3ChkSub p j ⟨halfP G.v0 u, halfP G.v1 v, halfP G.v2 w⟩ q r cert
    f false false false && f false false true && f false true false && f false true true &&
      f true false false && f true false true && f true true false && f true true true

/-- **The 3-code rate checker** (type `RateChk3`): `cert = j :: k :: grid`; the Gram box is
bisected `j` times (`8^j` boxes, each checked by `rate3ChkOne` with `k :: grid`). -/
def rate3Chk (p : Nat) (G : Tri (Int × Int)) (q : Fin 3) (r : Int) (cert : List Int) : Bool :=
  match cert with
  | j :: rest => rate3ChkSub p j.toNat G q r rest
  | [] => false

end Sausage.Small.P55
