import SausageLean.Cert.Fast

/-!
# The structure-free S² leaf of the d = 5 census: the kernel checker

`rem:union-general` bounds `G_F(x) = ω₅(⋃_i cap(f_i, x))`, for `F = (f₁, …, f_k)` in
`ℝ⁵ ∖ {0}` with `k ≤ 7`, by applying `lem:slice` twice (`S⁴ → S³ → S²`): writing a point of `S⁴` as
`cos t·e₁ + sin t·(cos t'·e₂ + sin t'·w)`, `w ∈ S²`, it lies in `cap(f_i, x)` iff `⟨w, ŵ_i⟩ ≥ τ_i(t, t')`,
`τ_i(t, t') = ((|f_i| cos x − f_{i1} cos t)/sin t − f_{i2} cos t')/(|f_i''| sin t')`, `ŵ_i = f_i''/|f_i''|`,
`f_i'' = (f_{i3}, f_{i4}, f_{i5})`. Hence
`G_F(x) = ∫∫ A(τ(t, t')) dλ₄(t') dλ₅(t)`, `A(τ) = ω₃(⋃_i {w : ⟨w, ŵ_i⟩ ≥ τ_i})`,
with `dλ₅ = (3/4) sin³t dt`, `dλ₄ = (2/π) sin²t' dt'` on `[0, π]`, and `A` non-increasing in each `τ_i`.

This module is the KERNEL-EVALUATED half of the certificate for that bound (the soundness lemma, which
says what a passing check certifies, is `Census/BonfLeafSound.lean`). Everything here is `Int`/`Nat`/`List`
arithmetic on the dyadic intervals of `Cert/Dyadic.lean` at scale `p` (in production the data is at
scale `pD = 48` and the check runs at `p = 64`, see `chunkVal`); the only
transcendental evaluations are `Fast.sinCosTab` (angles) and `Fast.sinCosPt` (the verification of shipped
`arccos` brackets and of the inscribed-cap radii). No `arccos` is computed in the kernel.

## What is checked, per node `(F, x)`

The certificate lists PANELS `P = [πq/dq, π(q+1)/dq] × [πr/dr, π(r+1)/dr]` of `[0, π]²` with, per panel:
a flag (A: point leaf; B: integrated leaf), a kind (value / full / empty / cover), ONE cap order (the
sub-collection it names), whether the triple-corrected form is used, the positional `arccos` brackets of
its crossing pairs, and its inscribed caps. The checker

* walks the panel list as a BISECTION TREE of `[0, π]²` (`boxWalk`): a box with one panel equal to it is
  a leaf; otherwise every panel must be strictly thinner than the box in `t` (then the box is cut at its
  `t`-midpoint) or in `t'` (cut at its `t'`-midpoint), and a panel crossing the cut is a refusal. This
  certifies that the listed panels are pairwise disjoint sub-rectangles of `[0, π]²`, which the sum of
  panel bounds needs, and it lets the edge angles and the level-1 threshold extrema be computed once per
  tree node rather than once per panel;
* per panel computes the threshold extrema `τ⁺_i ≥ sup_P τ_i`, `τ⁻_i ≤ inf_P τ_i` (`thrMax`/`thrMin`, the
  one-critical-point fact of `rem:union-general`, applied at both levels), then
  * (A) the sequential Bonferroni lower bound on `A(τ⁺)` along the shipped order, times `λ₅(P) λ₄(P)`;
  * (B) `Σ_s (ã_s − W·Ū_s)₊` with the cap terms integrated EXACTLY over the panel (`capInt`, a closed
    form in the edge cosines and sines, no `arccos`) and the overlap terms at `τ⁻`;
  where each lens is the exact two-cap lens `1/2 − (c_a β_ab + c_b β_ba + E_ab)/(2π)` evaluated from the
  shipped, VERIFIED brackets of its three `arccos` values, each triple term is a shipped inscribed cap
  whose containment is verified in cosine form, and each four-fold term is the least of the six lenses;
* sums the panel values up the tree and compares with the row's floor `G_lo`.

A failed verification (a bracket, a tag, an inscribed cap, a malformed entry) REFUSES the panel, and with
it the node: a refusal is `none`, never a value.
-/

namespace Sausage.Census.BonfLeaf

open Sausage.Cert Sausage.Cert.DI

/-! ### Small interval helpers -/

def zero : DI := ⟨0, 0⟩
def pt (a : Int) : DI := ⟨a, a⟩
/-- certainly `a < b` -/
def clt (a b : DI) : Bool := ile (a.hi + 1) b.lo
/-- certainly `a ≤ b` -/
def cle (a b : DI) : Bool := ile a.hi b.lo
def has0 (a : DI) : Bool := ile a.lo 0 && ile 0 a.hi
def getI (l : List DI) (i : Nat) : DI := l.getD i zero
def get2 (l : List (List DI)) (i j : Nat) : DI := (l.getD i []).getD j zero
def twoPiI (p : Nat) : DI := add (piI p) (piI p)
def halfOf (x : Int) : DI := ⟨fdiv x 2, cdiv x 2⟩

/-- `(1 − τ)/2` for a point threshold `τ` at scale `p`: the normalised area of the cap `{⟨w, ŵ⟩ ≥ τ}`. -/
def capFrac (p : Nat) (t : Int) : DI := halfOf (twoPow p - t)

/-- The number of terms in the Leibniz brackets of `sinCosTab`. The enclosures are sound for every `p`
and every term count; at the production scale `p = 64`, `2` terms give widths of about ten units of
`2^-64` (measured). -/
def SC_TERMS : Nat := 2

/-! ### Exact rationals (for the target points and the inscribed-cap centres) -/

/-- A rational `num / den` with `den > 0`. -/
abbrev Rat' := Int × Nat

def ratAdd (a b : Rat') : Rat' := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def ratMul (a b : Rat') : Rat' := (a.1 * b.1, a.2 * b.2)
def ratZero : Rat' := (0, 1)

/-- `Σ aᵢ bᵢ` exactly. -/
def ratDot : List Rat' → List Rat' → Rat'
  | a :: as, b :: bs => ratAdd (ratMul a b) (ratDot as bs)
  | _, _ => ratZero

def ratToDI (p : Nat) (a : Rat') : DI := ofRat p a.1 a.2

/-! ### The target: constants of the slicing from the rational points -/

/-- The slicing constants of a target `F = (f_1, …, f_k)`, `f_i ∈ ℚ⁵`: `A_i = |f_i|`, `B1_i = f_{i1}`,
`B2_i = f_{i2}`, `N2_i = |f_i''|`, the pairwise `cos d_ij = ⟨ŵ_i, ŵ_j⟩`, `sin d_ij`, and the `S²` coordinates
`f_i''` themselves (for the inscribed caps). -/
structure Tgt where
  k : Nat
  A : List DI
  B1 : List DI
  B2 : List DI
  N2 : List DI
  cosd : List (List DI)
  sind : List (List DI)
  w3 : List (List Rat')

/-- One point: its five coordinates as rationals (dens positive), or `none`. -/
def parsePoint : List Int → Option (List Rat' × List Int)
  | n0 :: d0 :: n1 :: d1 :: n2 :: d2 :: n3 :: d3 :: n4 :: d4 :: rest =>
    if ile 1 d0 && ile 1 d1 && ile 1 d2 && ile 1 d3 && ile 1 d4 then
      some ([(n0, d0.toNat), (n1, d1.toNat), (n2, d2.toNat), (n3, d3.toNat), (n4, d4.toNat)], rest)
    else none
  | _ => none

def parsePoints : Nat → List Int → Option (List (List Rat'))
  | 0, [] => some []
  | 0, _ :: _ => none
  | k + 1, l =>
    match parsePoint l with
    | some (f, rest) => match parsePoints k rest with
      | some fs => some (f :: fs)
      | none => none
    | none => none

/-- The constants from the points; `none` if some `N2_i`, or some product `N2_i N2_j` as the checker
rounds it, is not certainly positive (the target must have `f_i'' ≠ 0`, `rem:union-general`'s rotation;
`divPos` is sound only for a divisor whose lower end is positive, and the product's lower end is rounded
down from `N2_i.lo N2_j.lo / 2^p`, which is `0` for small `|f_i''|` even when both factors pass). -/
def tgtOfPoints (p : Nat) (pts : List (List Rat')) : Option Tgt :=
  let one := ofInt p 1
  let k := pts.length
  let w3 := pts.map (fun f => f.drop 2)
  let A := pts.map fun f => sqrtNN p (ratToDI p (ratDot f f))
  let B1 := pts.map fun f => ratToDI p (f.getD 0 ratZero)
  let B2 := pts.map fun f => ratToDI p (f.getD 1 ratZero)
  let N2 := w3.map fun g => sqrtNN p (ratToDI p (ratDot g g))
  if N2.all (fun n => ile 1 n.lo) &&
      (List.range k).all (fun i => (List.range k).all fun j =>
        ile 1 (mul p (getI N2 i) (getI N2 j)).lo) then
    let cosd := (List.range k).map fun i => (List.range k).map fun j =>
      if i == j then one else
      divPos p (ratToDI p (ratDot (w3.getD i []) (w3.getD j []))) (mul p (getI N2 i) (getI N2 j))
    let sind := cosd.map fun row => row.map fun c => sqrtNN p (sub one (mul p c c))
    some ⟨k, A, B1, B2, N2, cosd, sind, w3⟩
  else none

/-- The target from its flat data `[k, n₀ d₀ … n₄ d₄ (point 1), …]`; `k ≥ 1` (an empty target has no
floor to certify). -/
def tgtOf (p : Nat) : List Int → Option Tgt
  | k :: rest =>
    if ile 1 k then
      match parsePoints k.toNat rest with
      | some pts => tgtOfPoints p pts
      | none => none
    else none
  | [] => none

/-! ### Angles `π n/D` and the grid functions `C₅`, `C₄` -/

/-- `cos`, `sin` of the angle `π n/D`, with the position `n/D` kept for `C₄`. -/
structure Ang where
  c : DI
  s : DI
  n : Nat
  D : Nat

def angOf (p : Nat) (n D : Nat) : Ang :=
  let y : DI := ⟨fdiv ((piI p).lo * n) D, cdiv ((piI p).hi * n) D⟩
  let sc := Fast.sinCosTab p y SC_TERMS
  ⟨sc.2, sc.1, n, D⟩

/-- `C₅(t) = (2 − 3 cos t + cos³ t)/4`. -/
def c5 (p : Nat) (a : Ang) : DI :=
  halve (add (ofInt p 2) (sub (mul p (mul p a.c a.c) a.c) (mul p (ofInt p 3) a.c))) 2

/-- `C₄(t) = t/π − sin t cos t/π` at `t = π n/D`. -/
def c4 (p : Nat) (a : Ang) : DI :=
  sub (ofRat p a.n a.D) (divPos p (mul p a.s a.c) (piI p))

/-! ### Threshold extrema over an angular interval (`rem:union-general`)

`g(t) = (α − β cos t)/sin t` on `[t_a, t_b] ⊆ [0, π]` has `g'(t) = (β − α cos t)/sin² t`: at most one
critical point, `cos t* = β/α`, a minimum if `α > 0` and a maximum, of value `−√(α² − β²)`, if `α < 0`.
So its supremum is an endpoint value, or `−√(α² − β²)` when `α < 0` and `t*` may lie in the interval;
its infimum is an endpoint value, or `√(α² − β²)` when `α > 0` and `t*` may lie in the interval. An
endpoint whose sine enclosure contains `0` may be a pole, where `g → ±∞` with the sign of the
numerator: a numerator of the sign that sends `g` to the extremum being bounded gives `none` (for the
supremum the slice cap is empty there and the cap is dropped; for the infimum the cap may be the whole
sphere); the opposite sign gives a POLE CANDIDATE: `g(a) = num/sin a` with `num ≤ num.hi < 0` and
`0 < sin a ≤ s.hi` is at most `num.hi/s.hi` (a near-pole endpoint whose sine the enclosure could not
separate from `0` keeps a sound candidate, and an exact pole gets a harmless one), and symmetrically for
the infimum. The candidate lists are supersets of the true extremal values wherever a decision is not
certain. -/

/-- May the critical point `cos t* = β/α` lie in `[t_a, t_b]`? (`α` certainly negative: `β/α = (−β)/(−α)`.) -/
def critInNeg (p : Nat) (α β ca cb : DI) : Bool :=
  let r := divPos p (neg β) (neg α)
  !(clt r cb || clt ca r)

/-- The same for `α` certainly positive. -/
def critInPos (p : Nat) (α β ca cb : DI) : Bool :=
  let r := divPos p β α
  !(clt r cb || clt ca r)

/-- An UPPER bound on `sup_{[t_a, t_b]} (α − β cos t)/sin t`; `none` = `+∞`. -/
def thrMax (p : Nat) (α β ca sa cb sb : DI) : Option DI :=
  let one (c s : DI) : Option DI :=
    let num := sub α (mul p β c)
    if has0 s then
      (if clt num zero then some (pt (cdiv (num.hi * twoPow p) (imax s.hi 1))) else none)
    else some (divPos p num s)
  match one ca sa, one cb sb with
  | none, _ => none
  | _, none => none
  | some e1, some e2 =>
    let extra : List DI :=
      if clt α zero then
        let a2 := mul p α α
        let b2 := mul p β β
        if clt b2 a2 && critInNeg p α β ca cb then [neg (sqrtNN p (sub a2 b2))]
        else if !(cle a2 b2) && critInNeg p α β ca cb then [zero] else []
      else if has0 α then [zero] else []
    some ((e2 :: extra).foldl maxI e1)

/-- A LOWER bound on `inf_{[t_a, t_b]} (α − β cos t)/sin t`; `none` = `−∞`. -/
def thrMin (p : Nat) (α β ca sa cb sb : DI) : Option DI :=
  let one (c s : DI) : Option DI :=
    let num := sub α (mul p β c)
    if has0 s then
      (if clt zero num then some (pt (fdiv (num.lo * twoPow p) (imax s.hi 1))) else none)
    else some (divPos p num s)
  match one ca sa, one cb sb with
  | none, _ => none
  | _, none => none
  | some e1, some e2 =>
    let extra : List DI :=
      if clt zero α then
        let a2 := mul p α α
        let b2 := mul p β β
        if clt b2 a2 && critInPos p α β ca cb then [sqrtNN p (sub a2 b2)]
        else if !(cle a2 b2) && critInPos p α β ca cb then [zero] else []
      else if has0 α then [zero] else []
    some ((e2 :: extra).foldl minI e1)

/-- Level 1: the extrema of `T_i(t) = (|f_i| cos x − f_{i1} cos t)/sin t` over `[t_a, t_b]`, per cap. -/
def level1 (p : Nat) (T : Tgt) (cosx : DI) (ta tb : Ang) : List (Option DI) × List (Option DI) :=
  let go := (List.range T.k).map fun i =>
    let α := mul p (getI T.A i) cosx
    (thrMax p α (getI T.B1 i) ta.c ta.s tb.c tb.s, thrMin p α (getI T.B1 i) ta.c ta.s tb.c tb.s)
  (go.map Prod.fst, go.map Prod.snd)

/-- Level 2: `τ⁺_i` (upper ends, `none` = `+∞`) and `τ⁻_i` (lower ends, `none` = `−∞`) over the panel. -/
def level2 (p : Nat) (T : Tgt) (Tmax Tmin : List (Option DI)) (ua ub : Ang) :
    List (Option Int) × List (Option Int) :=
  let go := (List.range T.k).map fun i =>
    let hi : Option Int := match Tmax.getD i none with
      | none => none
      | some tm => match thrMax p tm (getI T.B2 i) ua.c ua.s ub.c ub.s with
        | none => none
        | some tp => some (divPos p tp (getI T.N2 i)).hi
    let lo : Option Int := match Tmin.getD i none with
      | none => none
      | some tn => match thrMin p tn (getI T.B2 i) ua.c ua.s ub.c ub.s with
        | none => none
        | some tq => some (divPos p tq (getI T.N2 i)).lo
    (hi, lo)
  (go.map Prod.fst, go.map Prod.snd)

/-! ### The certificate entries -/

/-- A shipped `arccos` bracket triple for the crossing pair `(i, j)`: `β_ij ∈ [y1, y2]`, `β_ji ∈ [y3, y4]`,
`E_ij ∈ [y5, y6]` (angles at scale `p`). -/
structure Br where
  i : Nat
  j : Nat
  y1 : Int
  y2 : Int
  y3 : Int
  y4 : Int
  y5 : Int
  y6 : Int

/-- A shipped inscribed cap for the triple `(i, j, k)`: rational centre `(n0/d0, n1/d1, n2/d2)` in the `S²`
coordinates, angular radius `ρ = rho/2^p`. -/
structure Cap3 where
  i : Nat
  j : Nat
  k : Nat
  c : List Rat'
  rho : Int

/-- One panel of the certificate. -/
structure Pan where
  q : Nat
  dq : Nat
  r : Nat
  dr : Nat
  /-- `0` = the point leaf (A), `1` = the integrated leaf (B) -/
  flag : Nat
  /-- `0` value, `1` full, `2` empty, `3` cover -/
  kind : Nat
  tri : Bool
  order : List Nat
  pairs : List Br
  caps3 : List Cap3

/-- A box of the bisection tree, `[πq/dq, π(q+1)/dq] × [πr/dr, π(r+1)/dr]`. -/
structure Box where
  q : Nat
  dq : Nat
  r : Nat
  dr : Nat
deriving DecidableEq

def Pan.box (P : Pan) : Box := ⟨P.q, P.dq, P.r, P.dr⟩

/-! #### Parsing from flat integer data

A panel is `q dq r dr flag kind tri n_order order… n_pairs (i j y1 … y6)… n_caps3 (i j k n0 d0 n1 d1 n2 d2 rho)…`.
Anything malformed is `none`. -/

def natOf (a : Int) : Option Nat := if ile 0 a then some a.toNat else none

def parseNats : Nat → List Int → Option (List Nat × List Int)
  | 0, l => some ([], l)
  | n + 1, a :: l => match natOf a, parseNats n l with
    | some x, some (xs, rest) => some (x :: xs, rest)
    | _, _ => none
  | _ + 1, [] => none

/-- Shipped angles and radii are at the DATA scale `pD`; the checker works at scale `p ≥ pD`, so each is
multiplied by `sc = 2^(p − pD)` on parsing (exact). -/
def parseBrs (sc : Int) : Nat → List Int → Option (List Br × List Int)
  | 0, l => some ([], l)
  | n + 1, i :: j :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: l =>
    match natOf i, natOf j, parseBrs sc n l with
    | some i', some j', some (bs, rest) =>
      some (⟨i', j', y1 * sc, y2 * sc, y3 * sc, y4 * sc, y5 * sc, y6 * sc⟩ :: bs, rest)
    | _, _, _ => none
  | _ + 1, _ => none

def parseCaps3 (sc : Int) : Nat → List Int → Option (List Cap3 × List Int)
  | 0, l => some ([], l)
  | n + 1, i :: j :: k :: n0 :: d0 :: n1 :: d1 :: n2 :: d2 :: rho :: l =>
    match natOf i, natOf j, natOf k, parseCaps3 sc n l with
    | some i', some j', some k', some (cs, rest) =>
      if ile 1 d0 && ile 1 d1 && ile 1 d2 then
        some (⟨i', j', k', [(n0, d0.toNat), (n1, d1.toNat), (n2, d2.toNat)], rho * sc⟩ :: cs, rest)
      else none
    | _, _, _, _ => none
  | _ + 1, _ => none

def parsePan (sc : Int) : List Int → Option (Pan × List Int)
  | q :: dq :: r :: dr :: flag :: kind :: tri :: nord :: l =>
    match natOf q, natOf dq, natOf r, natOf dr, natOf flag, natOf kind, natOf nord with
    | some q', some dq', some r', some dr', some flag', some kind', some nord' =>
      if (tri == 0 || tri == 1) && ile 1 dq && ile 1 dr then
        match parseNats nord' l with
        | some (ord, l1) => match l1 with
          | npairs :: l2 => match natOf npairs with
            | some np => match parseBrs sc np l2 with
              | some (brs, l3) => match l3 with
                | ncaps :: l4 => match natOf ncaps with
                  | some nc => match parseCaps3 sc nc l4 with
                    | some (cs, rest) =>
                      some (⟨q', dq', r', dr', flag', kind', tri == 1, ord, brs, cs⟩, rest)
                    | none => none
                  | none => none
                | [] => none
              | none => none
            | none => none
          | [] => none
        | none => none
      else none
    | _, _, _, _, _, _, _ => none
  | _ => none

/-- `n` panels from flat data; the data must be consumed exactly. -/
def parsePans (sc : Int) : Nat → List Int → Option (List Pan)
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, l => match parsePan sc l with
    | some (P, rest) => match parsePans sc n rest with
      | some Ps => some (P :: Ps)
      | none => none
    | none => none

/-! ### Shipped `arccos` brackets, verified -/

/-- `arccos z ∈ [ylo, yhi]/2^p` for every `z ∈ Z`, verified by `0 ≤ ylo ≤ yhi ≤ π`, `cos ylo ≥ Z.hi` and
`cos yhi ≤ Z.lo` (`cos` is decreasing on `[0, π]`). -/
def acShip (p : Nat) (Z : DI) (ylo yhi : Int) : Option DI :=
  let clo := (Fast.sinCosPt p ylo).2
  let chi := (Fast.sinCosPt p yhi).2
  if ile 0 ylo && ile ylo yhi && ile yhi (piI p).lo && ile Z.hi clo.lo && ile chi.hi Z.lo then
    some ⟨ylo, yhi⟩
  else none

/-! ### The caps of a panel and the pair table -/

/-- An active cap: its index; its cap TERM `v` (an `Int` at scale `p`: for A the fraction `(1 − τ⁺)/2`, for B
the weighted integrated term `ã`); its lens threshold `tau` (A: `τ⁺`; B: `τ⁻`, or `none` when the cap may
be the whole sphere somewhere on the panel); the cap fraction `a` and `sin θ` at that threshold. -/
structure Cap where
  i : Nat
  v : Int
  tau : Option Int
  a : DI
  sn : DI

/-- The result of one pair: a lens UPPER bound with the overlap flag (`false` iff the pair is certified
disjoint) and the remaining brackets; a certified cover of `S²` by the two caps; or a refusal. -/
inductive PR where
  | lens (L : Int) (ov : Bool) (rest : List Br)
  | cover (rest : List Br)
  | fail

/-- One pair `(A, B)`, `A.i < B.i` in the active order, by the κ-decisions (`Cert/Union3.lean`): with
`g = cos d`, `r = sin d`, `κ_ab = (τ_b − τ_a g)/(s_a r)`; `κ_ab ≥ 1`: circle `a` outside cap `b`; `κ_ab ≤ −1`:
inside. outside/outside: disjoint, lens `0`; outside/inside: nested, lens = the smaller cap; inside/inside:
cover; both crossing with `e = (g − τ_a τ_b)/(s_a s_b) ∈ (−1, 1)`: the two-cap lens
`1/2 − (τ_a β_ab + τ_b β_ba + E)/(2π)` from the next shipped bracket (its tag must be `(A.i, B.i)`);
anything undecided: the sound fallback `min(a_a, a_b)`. -/
def pairLens (p : Nat) (T : Tgt) (A B : Cap) (brs : List Br) : PR :=
  let fb : Int := imin A.a.hi B.a.hi
  match A.tau, B.tau with
  | none, none => .lens fb true brs
  | none, some _ => .lens B.a.hi true brs
  | some _, none => .lens A.a.hi true brs
  | some ta, some tb =>
    let g := get2 T.cosd A.i B.i
    let r := get2 T.sind A.i B.i
    let dA := mul p A.sn r
    let dB := mul p B.sn r
    if !(ile 1 dA.lo && ile 1 dB.lo) then .lens fb true brs else
    let kA := divPos p (sub (pt tb) (mul p (pt ta) g)) dA
    let kB := divPos p (sub (pt ta) (mul p (pt tb) g)) dB
    let one := ofInt p 1
    let m1 : DI := ⟨isub 0 (twoPow p), isub 0 (twoPow p)⟩
    let missA := cle one kA
    let insA := cle kA m1
    let missB := cle one kB
    let insB := cle kB m1
    if missA && missB then .lens 0 false brs else
    if missA && insB then .lens B.a.hi true brs else
    if insA && missB then .lens A.a.hi true brs else
    if insA && insB then .cover brs else
    if !(clt m1 kA && clt kA one && clt m1 kB && clt kB one) then .lens fb true brs else
    let dE := mul p A.sn B.sn
    if !(ile 1 dE.lo) then .lens fb true brs else
    let e := divPos p (sub g (mul p (pt ta) (pt tb))) dE
    if !(clt m1 e && clt e one) then .lens fb true brs else
    match brs with
    | [] => .fail
    | b :: rest =>
      if b.i == A.i && b.j == B.i then
        match acShip p kA b.y1 b.y2, acShip p kB b.y3 b.y4, acShip p e b.y5 b.y6 with
        | some bA, some bB, some E =>
          let t := add (add (mul p (pt ta) bA) (mul p (pt tb) bB)) E
          let q := divPos p t (twoPiI p)
          let L := sub (halfOf (twoPow p)) q
          .lens (imin (imax L.hi 0) fb) true rest
        | _, _, _ => .fail
      else .fail

/-- A pair-table entry: indices, lens upper end, overlap flag. -/
abbrev PairE := Nat × Nat × Int × Bool

/-- The pairs `(a, b)` of a list with `a` before `b`, in pair order. -/
def pairsOf : List Cap → List (Cap × Cap)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ pairsOf rest

/-- The table for every pair of the active caps, in pair order, consuming the brackets positionally; the
brackets must be consumed exactly. `.inl true` = a certified cover (A only), `.inl false` = refusal. -/
def allLens (p : Nat) (T : Tgt) (coverOk : Bool) :
    List (Cap × Cap) → List Br → List PairE → Sum Bool (List PairE)
  | [], brs, acc => if brs.isEmpty then .inr acc else .inl false
  | (a, b) :: rest, brs, acc =>
    match pairLens p T a b brs with
    | .lens L ov brs' => allLens p T coverOk rest brs' ((a.i, b.i, L, ov) :: acc)
    | .cover _ => if coverOk then .inl true else
        allLens p T coverOk rest brs ((a.i, b.i, imin a.a.hi b.a.hi, true) :: acc)
    | .fail => .inl false

def findPair (tbl : List PairE) (i j : Nat) : Option PairE :=
  tbl.find? (fun e => (e.1 == i && e.2.1 == j) || (e.1 == j && e.2.1 == i))

/-- A missing pair counts as a full lens (sound: its term is then `≤ 0`). -/
def lensOf (p : Nat) (tbl : List PairE) (i j : Nat) : Int :=
  match findPair tbl i j with
  | some e => e.2.2.1
  | none => twoPow p

def ovOf (tbl : List PairE) (i j : Nat) : Bool :=
  match findPair tbl i j with
  | some e => e.2.2.2
  | none => true

/-! ### Inscribed caps (triple terms) -/

/-- A triple-table entry: the sorted indices and the lower bound `(1 − cos ρ)/2`. -/
abbrev TriE := Nat × Nat × Nat × Int

def sort3 (i j k : Nat) : Nat × Nat × Nat :=
  let a := min i (min j k)
  let c := max i (max j k)
  (a, i + j + k - a - c, c)

/-- The shipped inscribed radius is shrunk by `2^-40` before verification: the generator chooses the
radius as the exact slack `θ_m − d_m` of its tightest cap (rounded down by less than one unit of its
scale), which an interval verification cannot certify; the margin costs `≈ 2^-41` of the triple's value. -/
def RHO_MARGIN_LOG2 : Nat := 40

/-- Verify one shipped inscribed cap against the caps at the thresholds `tmax` (which must be certainly
in `(−1, 1)` for its three indices): with `ρ` the shipped radius less `2^-40` and
`cos d_m = ⟨c, w_m⟩/(|c| |w_m|)` (the rounded product `|c| |w_m|` must be certainly positive, as
`divPos` needs, and the centre must be three rationals with nonzero denominators: a zero denominator
makes `ratDot` collapse to `0`, so the exact dot products would not mean what they say), require `0 ≤ ρ ≤ π`, `cos d_m + cos ρ ≥ 0` (so `d_m + ρ ≤ π`) and
`cos d_m cos ρ − sin d_m sin ρ ≥ τ_m` (so `d_m + ρ ≤ θ_m`), hence `cap(ĉ, ρ) ⊆ cap(ŵ_m, θ_m)`. Returns the
triple's lower bound `(1 − cos ρ)/2`, lower end. The centre-shape check is unreachable from `parsePans`
(`parseCaps3` builds three rationals with positive denominators); it is kept because
`cap3Verify_sound` is stated for every `Cap3`. -/
def cap3Verify (p : Nat) (T : Tgt) (tmax : List (Option Int)) (C : Cap3) : Option TriE :=
  let one := ofInt p 1
  let m1 : DI := ⟨isub 0 (twoPow p), isub 0 (twoPow p)⟩
  let rho := isub C.rho (twoPow (p - RHO_MARGIN_LOG2))
  if !(C.c.length == 3 && C.c.all (fun a => a.2 != 0)) then none else
  if !(ile 0 rho && ile rho (piI p).lo) then none else
  let sc := Fast.sinCosPt p rho
  let sr := sc.1
  let cr := sc.2
  let nc := sqrtNN p (ratToDI p (ratDot C.c C.c))
  if !(ile 1 nc.lo) then none else
  let okm := fun (m : Nat) =>
    match tmax.getD m none with
    | none => false
    | some t =>
      let tm := pt t
      if !(clt m1 tm && clt tm one) then false else
      let wm := T.w3.getD m []
      let den := mul p nc (getI T.N2 m)
      if !(ile 1 den.lo) then false else
      let cd := divPos p (ratToDI p (ratDot C.c wm)) den
      let sd := sqrtNN p (sub one (mul p cd cd))
      ile 0 (add cd cr).lo && ile t (sub (mul p cd cr) (mul p sd sr)).lo
  if okm C.i && okm C.j && okm C.k then
    let s := sort3 C.i C.j C.k
    some (s.1, s.2.1, s.2.2, fdiv (twoPow p - cr.hi) 2)
  else none

def cap3All (p : Nat) (T : Tgt) (tmax : List (Option Int)) : List Cap3 → Option (List TriE)
  | [] => some []
  | C :: Cs => match cap3Verify p T tmax C, cap3All p T tmax Cs with
    | some e, some es => some (e :: es)
    | _, _ => none

def triOf (trips : List TriE) (i j k : Nat) : Int :=
  let s := sort3 i j k
  match trips.find? (fun e => e.1 == s.1 && e.2.1 == s.2.1 && e.2.2.1 == s.2.2) with
  | some e => e.2.2.2
  | none => 0

/-! ### The sequential sum along the shipped order -/

/-- The six lenses among four caps: the least is an upper bound on their four-fold intersection. -/
def quadOf (p : Nat) (tbl : List PairE) (s r r' r'' : Nat) : Int :=
  imin (imin (imin (lensOf p tbl s r) (lensOf p tbl s r')) (imin (lensOf p tbl s r'') (lensOf p tbl r r')))
    (imin (lensOf p tbl r r'') (lensOf p tbl r' r''))

/-- `U_s` for a cap `s` with (overlapping) priors `prior`: `Σ lens − Σ tri + Σ quad` when the triple form is
on and there are at most three priors, else `Σ lens`. -/
def overlapTerm (p : Nat) (tbl : List PairE) (trips : List TriE) (tri : Bool) (s : Nat)
    (prior : List Nat) : Int :=
  let pairSum := prior.foldl (fun t r => t + lensOf p tbl s r) 0
  if tri then
    match prior with
    | [] => pairSum
    | [_] => pairSum
    | [r, r'] => pairSum - triOf trips s r r'
    | [r, r', r''] => pairSum - triOf trips s r r' - triOf trips s r r'' - triOf trips s r' r''
        + quadOf p tbl s r r' r''
    | _ => pairSum
  else pairSum

/-- `Σ_s (v_s − scale(U_s))₊` along the order; `Wm = none` (A) leaves `U_s` as is, `Wm = some W` (B)
multiplies it by the panel weight (upper end). -/
def seqGo (p : Nat) (Wm : Option DI) (tbl : List PairE) (trips : List TriE) (tri : Bool) :
    List Cap → List Nat → Int → Int
  | [], _, acc => acc
  | c :: cs, prev, acc =>
    let prior := prev.filter (fun r => ovOf tbl c.i r)
    let U := overlapTerm p tbl trips tri c.i prior
    let U' := match Wm with
      | none => U
      | some W => (mul p W (pt U)).hi
    seqGo p Wm tbl trips tri cs (c.i :: prev) (acc + imax (c.v - U') 0)

/-- The caps named by the shipped order, each active and no index twice. -/
def capsOfOrder (caps : List Cap) : List Nat → Option (List Cap)
  | [] => some []
  | i :: is =>
    if is.contains i then none else
    match caps.find? (fun c => c.i == i), capsOfOrder caps is with
    | some c, some cs => some (c :: cs)
    | _, _ => none

/-! ### The exact cap integral (B) -/

/-- `∫∫_P τ_i dλ₅ dλ₄` in closed form: with `α = |f_i| cos x`, `Δ C₄(t) = C₄(t_b) − C₄(t_a)` at the level-1
angles, `Δ sin³ t = sin³ t_b − sin³ t_a`,
`[ (cos t'_a − cos t'_b)·((3/4) α ΔC₄(t) − B1 Δsin³t/(2π)) − B2 λ₅(P) (sin² t'_b − sin² t'_a)/π ] / N2`. -/
def capInt (p : Nat) (T : Tgt) (cosx : DI) (ta tb ua ub : Ang) (w5 : DI) (i : Nat) : DI :=
  let α := mul p (getI T.A i) cosx
  let dC4 := sub (c4 p tb) (c4 p ta)
  let s3 := sub (mul p (mul p tb.s tb.s) tb.s) (mul p (mul p ta.s ta.s) ta.s)
  let dcp := sub ua.c ub.c
  let ds2 := sub (mul p ub.s ub.s) (mul p ua.s ua.s)
  let first := mul p dcp (sub (mul p (ofRat p 3 4) (mul p α dC4))
    (divPos p (mul p (getI T.B1 i) s3) (twoPiI p)))
  let second := divPos p (mul p (mul p (getI T.B2 i) w5) ds2) (piI p)
  divPos p (sub first second) (getI T.N2 i)

/-! ### One panel -/

/-- The context a panel is evaluated in: its four edge angles and the level-1 extrema of its `t`-interval. -/
structure Ctx where
  ta : Ang
  tb : Ang
  ua : Ang
  ub : Ang
  Tmax : List (Option DI)
  Tmin : List (Option DI)

def ctxOf (p : Nat) (T : Tgt) (cosx : DI) (b : Box) : Ctx :=
  let ta := angOf p b.q b.dq
  let tb := angOf p (b.q + 1) b.dq
  let l1 := level1 p T cosx ta tb
  ⟨ta, tb, angOf p b.r b.dr, angOf p (b.r + 1) b.dr, l1.1, l1.2⟩

/-- The sin of the cap's boundary circle at threshold `t`. -/
def snOf (p : Nat) (t : Int) : DI := sqrtNN p (sub (ofInt p 1) (mul p (pt t) (pt t)))

/-- The active caps of the point leaf (A): those with a threshold `τ⁺ < 1`, each with the cap fraction
`(1 − τ⁺)/2` (lower end as its term) and `sin θ` at `τ⁺`. -/
def actA (p : Nat) (T : Tgt) (tmax : List (Option Int)) : List Cap :=
  (List.range T.k).filterMap fun i =>
    match tmax.getD i none with
    | none => none
    | some t => if ile (twoPow p) t then none else
        let a := capFrac p t
        some ⟨i, a.lo, some t, a, snOf p t⟩

/-- The point leaf (A) on the active caps at `τ⁺`, along the shipped order: the sequential sum's lower end,
clamped to `[0, 1]`, times the panel weight; `W.lo` on a certified cover. -/
def leafA (p : Nat) (T : Tgt) (W : DI) (tmax : List (Option Int)) (P : Pan) : Option Int :=
  let one := twoPow p
  let act := actA p T tmax
  match allLens p T true (pairsOf act) P.pairs [] with
  | .inl true => some W.lo
  | .inl false => none
  | .inr tbl =>
    match capsOfOrder act P.order, cap3All p T tmax P.caps3 with
    | some ord, some trips =>
      let v := seqGo p none tbl trips P.tri ord [] 0
      some (mul p W (pt (imax 0 (imin v one)))).lo
    | _, _ => none

/-- The cap entry of the integrated leaf (B) for point `i`, or `none` when the cap is inactive (`τ⁻ ≥ 1`):
its term is `max((W − ∫∫τ)/2, W·(1 − τ⁺)₊/2)` where `τ⁻ ≥ −1` is certified, else the constant alone; its
lens threshold is `τ⁻` when `τ⁻ ≥ −1 + 2^-p`, else `none` (the cap may be the whole sphere somewhere on
the panel, and its lens bound is then the other cap). -/
def capB (p : Nat) (T : Tgt) (cosx : DI) (c : Ctx) (W w5 : DI) (tmax tmin : List (Option Int))
    (i : Nat) : Option Cap :=
  let one := twoPow p
  let activeI := match tmin.getD i none with
    | some t => ile (t + 1) one
    | none => true
  if !activeI then none else
  let cst : Int := match tmax.getD i none with
    | none => 0
    | some t => (mul p W (maxI (halfOf (isub one t)) zero)).lo
  match tmin.getD i none with
  | some t =>
    let v := if ile (isub 0 one) t then
        imax cst (halve (sub W (capInt p T cosx c.ta c.tb c.ua c.ub w5 i)) 1).lo else cst
    if ile (isub 1 one) t then some ⟨i, v, some t, capFrac p t, snOf p t⟩
    else some ⟨i, v, none, ⟨one, one⟩, zero⟩
  | none => some ⟨i, cst, none, ⟨one, one⟩, zero⟩

/-- The active caps of the integrated leaf (B). -/
def actB (p : Nat) (T : Tgt) (cosx : DI) (c : Ctx) (W w5 : DI) (tmax tmin : List (Option Int)) :
    List Cap :=
  (List.range T.k).filterMap (capB p T cosx c W w5 tmax tmin)

/-- The integrated leaf (B): cap terms `max((W − ∫∫τ)/2, W·(1 − τ⁺)₊/2)` where `τ⁻ ≥ −1` is certified
(else the constant), lenses at `τ⁻`, inscribed caps at `τ⁺`, `Σ_s (ã_s − W·U_s)₊` along the shipped order. -/
def leafB (p : Nat) (T : Tgt) (cosx : DI) (c : Ctx) (W w5 : DI) (tmax tmin : List (Option Int))
    (P : Pan) : Option Int :=
  let act := actB p T cosx c W w5 tmax tmin
  match allLens p T false (pairsOf act) P.pairs [] with
  | .inl _ => none
  | .inr tbl =>
    match capsOfOrder act P.order, cap3All p T tmax P.caps3 with
    | some ord, some trips => some (imax 0 (seqGo p (some W) tbl trips P.tri ord [] 0))
    | _, _ => none

/-- The cover entry (kind 3, A only): one pair `(i, j)`, `i ≠ j`, whose κ-decisions at `τ⁺` are
inside/inside. -/
def coverChk (p : Nat) (T : Tgt) (tmax : List (Option Int)) (P : Pan) : Bool :=
  match P.pairs with
  | [b] =>
    if b.i == b.j then false else
    match tmax.getD b.i none, tmax.getD b.j none with
    | some ti, some tj =>
      let one := ofInt p 1
      let m1 : DI := ⟨isub 0 (twoPow p), isub 0 (twoPow p)⟩
      let Ti := pt ti
      let Tj := pt tj
      if !(clt m1 Ti && clt Ti one && clt m1 Tj && clt Tj one) then false else
      let g := get2 T.cosd b.i b.j
      let r := get2 T.sind b.i b.j
      let dA := mul p (snOf p ti) r
      let dB := mul p (snOf p tj) r
      if !(ile 1 dA.lo && ile 1 dB.lo) then false else
      let kA := divPos p (sub Tj (mul p Ti g)) dA
      let kB := divPos p (sub Ti (mul p Tj g)) dB
      cle kA m1 && cle kB m1
    | _, _ => false
  | _ => false

/-- One panel's certified lower bound on `∫_P A(τ) dλ₄ dλ₅` (an `Int` at scale `p`), or a refusal. -/
def panelVal (p : Nat) (T : Tgt) (cosx : DI) (c : Ctx) (P : Pan) : Option Int :=
  let w5 := maxI (sub (c5 p c.tb) (c5 p c.ta)) zero
  let w4 := maxI (sub (c4 p c.ub) (c4 p c.ua)) zero
  let W := mul p w5 w4
  let l2 := level2 p T c.Tmax c.Tmin c.ua c.ub
  let tmax := l2.1
  let tmin := l2.2
  let one := twoPow p
  if (List.range T.k).any (fun i => match tmax.getD i none with
      | some t => ile t (isub 0 one) | none => false) then some W.lo else
  if P.kind == 1 then none else
  if P.kind == 2 then some 0 else
  if P.kind == 3 then (if P.flag == 0 && coverChk p T tmax P then some W.lo else none) else
  if P.kind != 0 then none else
  if P.flag == 0 then leafA p T W tmax P else
  if P.flag == 1 then leafB p T cosx c W w5 tmax tmin P else none

/-! ### The bisection tree -/

/-- Is the `t`-interval of `P` in the lower / upper half of the box's? (`none`: it crosses the midpoint.) -/
def sideT (b : Box) (P : Box) : Option Bool :=
  if (P.q + 1) * (2 * b.dq) ≤ (2 * b.q + 1) * P.dq then some false
  else if P.q * (2 * b.dq) ≥ (2 * b.q + 1) * P.dq then some true
  else none

def sideU (b : Box) (P : Box) : Option Bool :=
  if (P.r + 1) * (2 * b.dr) ≤ (2 * b.r + 1) * P.dr then some false
  else if P.r * (2 * b.dr) ≥ (2 * b.r + 1) * P.dr then some true
  else none

/-- Split a list by a side function; `none` if some element has no side. -/
def splitBy {α : Type} (side : α → Option Bool) : List α → Option (List α × List α)
  | [] => some ([], [])
  | x :: xs => match side x, splitBy side xs with
    | some false, some (lo, hi) => some (x :: lo, hi)
    | some true, some (lo, hi) => some (lo, x :: hi)
    | _, _ => none

/-- The walk. `keyOf` gives an item's box, `ev` its value in the context of its box. At a box: no item,
`0`; one item whose box is this box, `ev`; otherwise cut in `t` (every item strictly thinner in `t`) or
in `t'`, and add the halves. `fuel` bounds the depth. -/
def boxWalk {α : Type} (p : Nat) (T : Tgt) (cosx : DI) (keyOf : α → Box) (ev : Ctx → α → Option Int) :
    Nat → Box → Ctx → List α → Option Int
  | _, _, _, [] => some 0
  | 0, _, _, _ :: _ => none
  | fuel + 1, b, c, xs =>
    let split : Unit → Option Int := fun _ =>
      if xs.all (fun x => b.dq < (keyOf x).dq) then
        match splitBy (fun x => sideT b (keyOf x)) xs with
        | some (lo, hi) =>
          let mid := angOf p (2 * b.q + 1) (2 * b.dq)
          let bl : Box := ⟨2 * b.q, 2 * b.dq, b.r, b.dr⟩
          let bh : Box := ⟨2 * b.q + 1, 2 * b.dq, b.r, b.dr⟩
          let l1l := level1 p T cosx c.ta mid
          let l1h := level1 p T cosx mid c.tb
          match boxWalk p T cosx keyOf ev fuel bl ⟨c.ta, mid, c.ua, c.ub, l1l.1, l1l.2⟩ lo,
              boxWalk p T cosx keyOf ev fuel bh ⟨mid, c.tb, c.ua, c.ub, l1h.1, l1h.2⟩ hi with
          | some vl, some vh => some (vl + vh)
          | _, _ => none
        | none => none
      else if xs.all (fun x => b.dr < (keyOf x).dr) then
        match splitBy (fun x => sideU b (keyOf x)) xs with
        | some (lo, hi) =>
          let mid := angOf p (2 * b.r + 1) (2 * b.dr)
          let bl : Box := ⟨b.q, b.dq, 2 * b.r, 2 * b.dr⟩
          let bh : Box := ⟨b.q, b.dq, 2 * b.r + 1, 2 * b.dr⟩
          match boxWalk p T cosx keyOf ev fuel bl ⟨c.ta, c.tb, c.ua, mid, c.Tmax, c.Tmin⟩ lo,
              boxWalk p T cosx keyOf ev fuel bh ⟨c.ta, c.tb, mid, c.ub, c.Tmax, c.Tmin⟩ hi with
          | some vl, some vh => some (vl + vh)
          | _, _ => none
        | none => none
      else none
    match xs with
    | [x] => if keyOf x = b then ev c x else split ()
    | _ => split ()

/-- The depth bound of the walk: each cut, in either axis, spends one unit, so a panel `P` under the
walk's box `b` needs `log₂(dq_P/dq_b) + log₂(dr_P/dr_b) ≤ 63` (the census panels reach `15 + 15`). -/
def FUEL : Nat := 64

def rootBox : Box := ⟨0, 1, 0, 1⟩

/-! ### The theorems a certificate states -/

/-- A CHUNK: the panels (flat data at scale `pD`, `n` of them) under the box `b`; their certified sum at
the working scale `p ≥ pD`, or a refusal. The target is the flat point data, the node angle is `x = π m/J`.
The working scale is higher than the data scale because the threshold chain loses ≈ 2^7 units of its scale
to interval rounding, and the shipped brackets are widened by only `2^-40`. -/
def chunkVal (p pD : Nat) (pts : List Int) (m J : Nat) (b : Box) (n : Nat) (data : List Int) :
    Option Int :=
  match tgtOf p pts, parsePans (twoPow (p - pD)) n data with
  | some T, some pans =>
    let cosx := (angOf p m J).c
    boxWalk p T cosx Pan.box (panelVal p T cosx) FUEL b (ctxOf p T cosx b) pans
  | _, _ => none

/-- The chunk's check: its certified sum is at least the `claimed` value (an `Int` at scale `pD`; the node
then sums the claims). -/
def chunkChk (p pD : Nat) (pts : List Int) (m J : Nat) (b : Box) (n : Nat) (data : List Int)
    (claimed : Int) : Bool :=
  match chunkVal p pD pts m J b n data with
  | some v => ile (claimed * twoPow (p - pD)) v
  | none => false

/-- The NODE: the chunk boxes with their claimed sums (at scale `pD`) tile disjointly under `[0, π]²`,
and the total is at least the floor `G_lo` (an `Int` at scale `pG ≤ pD`). -/
def nodeChk (p pD : Nat) (pts : List Int) (m J : Nat) (pG : Nat) (Glo : Int)
    (chunks : List (Box × Int)) : Bool :=
  match tgtOf p pts with
  | some T =>
    let cosx := (angOf p m J).c
    match boxWalk p T cosx Prod.fst (fun _ c => some c.2) FUEL rootBox (ctxOf p T cosx rootBox)
        chunks with
    | some S => ile (Glo * twoPow (pD - pG)) S
    | none => false
  | none => false

end Sausage.Census.BonfLeaf
