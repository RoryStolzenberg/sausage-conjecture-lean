import SausageLean.DPMid.Gates

/-!
# The table gate of `lem:fw-cert` (one table per `d ∈ [42, 99]`)

`lem:fw-cert` (Supplement, item S.4): `B(d, k) ≥ 1.1421 T_d` for `d ∈ [42, 99]` and `k ∈ [3, d]`.
By `lem:constants` (ii) (`Z_d T_d = 2d/(d − 1)`) this is `1.1421 · 2d/(d − 1) ≤ Z_d B(d, k)`, and

`Z_d B(d, k) = Z_d + Z_d ∫_0^{π/2} (w₂ − 1) φ_{d,k}`.

The integral is bounded below by Riemann LOWER sums in two variables, so that no trigonometric
function is evaluated at a grid point:

* on `[π/4, π/2)`, in `t = cot x` (`lem:fw-large`'s substitution):
  `Z_d (w₂ − 1) φ_{d,k} dx = k (1 − (1 + t²)^{−d/2}) [1 − (k − 1) C_{d−1}(arccos(t/√7))]₊ dt`;
* on `[0, π/4]`, in `s = tan x`:
  `Z_d (w₂ − 1) φ_{d,k} dx = k s^{d−2} (1 − (1 + s²)^{−d/2}) [1 − (k − 1) C_{d−1}(β)]₊ ds`,
  `cos β = 1/(√7 s)` (and `C_{d−1}(β) = 0` once `√7 s ≤ 1`, i.e. `x ≤ γ₀/2`).

On a piece the weight is increasing in the variable, and the bracket is increasing in `t` and
decreasing in `s`, so a piece `[t_i, t_{i+1}]` is bounded below by its weight and bracket at `t_i`,
and a piece `[s_j, s_{j+1}]` by its weight at `s_j` and its bracket at `s_{j+1}`. The table ships,
per piece, a weight floor `W ≤ (weight)·(length)` and a cap ceiling `U ≥ C_{d−1}(β)` at scale
`2^PM`, together with the witnesses that certify them: `(1 + a²)^{−1/2}` (checked by squaring
against `1/(1 + a²)`), and for odd `d` an upper `θ ≥ arccos z` (checked by one `cos`) and
`√(1 − z²)` (checked by squaring). `C_{d−1}(arccos z) = Jsin (d−3) 0 θ / Jsin (d−3) 0 π` is
evaluated by the reduction-formula evaluators `jsOddP`/`jsEvenP`.

The points are dyadic at scale `2^64`; each part's points run from its first positive point to
`1` (the pieces before the first point have a nonnegative integrand and are dropped). A part is
shipped in blocks, each block one theorem; a block's last point is the next block's first.

Per `k` the exact integer sum `Σ W · max(0, 2^PM − (k − 1) U)` over both parts is compared with
`1.1421 · 2d/(d − 1) − Z_d`, `Z_d` from below by `zEncl`.
-/

namespace Sausage.AllD.FWCert

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.AllD.DPMid

/-- The piece table of one `d`: the two parts in blocks, and the two checked constants. -/
structure FwcG where
  d : ℕ
  /-- `∋ tan(γ₀/2) = 1/√7` at `2^64`. -/
  tg : Int × Int
  /-- `∋ 1/Z_{d−1} = 1/∫_0^π sin^{d−3}` at `2^64`. -/
  izl : Int × Int
  /-- `≤ Z_d = ∫_0^π sin^{d−2}` at `2^64` (checked once against `zEncl d`). -/
  zlo : Int
  /-- `[0, π/4]` in `s = tan x`: points at `2^64`, then per piece `W`, `U`, the two ends of
  `(1 + s²)^{−1/2}`, and `θ`, `sin θ` (lower, upper) for the bracket at the piece's right end. -/
  P1 : List (List Int)
  W1 : List (List Int)
  U1 : List (List Int)
  RL1 : List (List Int)
  RH1 : List (List Int)
  TH1 : List (List Int)
  SL1 : List (List Int)
  SH1 : List (List Int)
  /-- `[π/4, π/2)` in `t = cot x`: the same lists, the bracket taken at the piece's left end. -/
  P2 : List (List Int)
  W2 : List (List Int)
  U2 : List (List Int)
  RL2 : List (List Int)
  RH2 : List (List Int)
  TH2 : List (List Int)
  SL2 : List (List Int)
  SH2 : List (List Int)

namespace FwcG

variable (W : FwcG)

def TGI : DI := ⟨W.tg.1, W.tg.2⟩
def IZl : DI := ⟨W.izl.1, W.izl.2⟩

/-- `1/(1 + a²)` from `a` at scale `2^64`. -/
def invOnePlusSq (a : Int) : DI :=
  divPos 64 (ofInt 64 1) (add (ofInt 64 1) (mulPos 64 ⟨a, a⟩ ⟨a, a⟩))

/-- `sin² θ = 1 − z²` for `cos θ = z`. -/
def sinSqOf (z : DI) : DI := clamp0 (sub (ofInt 64 1) (mulPos 64 z z))

/-- `C_{d−1}(arccos z)` enclosed from `z`, with `θ ≤ th` and `sin θ ∈ [sl, sh]` for odd `d`
(`Jsin (d−3) 0 θ · (1/Z_{d−1})`). -/
def capEnc (z : DI) (th sl sh : Int) : DI :=
  let Jv := if (W.d - 3) % 2 = 1 then (jsOddP 64 (sinSqOf z) z ((W.d - 3) / 2)).1
    else (jsEvenP 64 ⟨0, th⟩ ⟨sl, sh⟩ (sinSqOf z) z ((W.d - 3) / 2)).1
  mul 64 Jv W.IZl

/-- The side conditions under which `capEnc` encloses `C_{d−1}(arccos z)`: `0 ≤ z ≤ 1`, and for odd
`d` `0 ≤ th ≤ π`, `cos th ≤ z` (so `arccos z ≤ th`) and `[sl, sh] ∋ √(1 − z²)`. -/
def capSide (z : DI) (th sl sh : Int) : Bool :=
  ile 0 z.lo && ile z.hi (twoPow 64) &&
    (decide ((W.d - 3) % 2 = 1) ||
      (ile 0 th && ile th (piI 64).lo && ile (Fast.sinCosPt 64 th).2.hi z.lo &&
        sqrtCheck 64 (sinSqOf z) ⟨sl, sh⟩))

/-- A piece `[b, b']` of the `s = tan x` part: weight at `b`, bracket at `b'`. If `z ≥ 1` at `b'`
(`x ≤ γ₀/2`) the cap is `0` and only `U ≥ 0` is asked. -/
def p1Ok (b b' w u rl rh th sl sh : Int) : Bool :=
  let P := powSqP 64 ⟨rl, rh⟩ 8 W.d
  let G := mulPos 64 (mulPos 64 (powSqP 64 ⟨b, b⟩ 8 (W.d - 2)) (clamp0 (sub (ofInt 64 1) P)))
    ⟨b' - b, b' - b⟩
  let z := divPos 64 W.TGI ⟨b', b'⟩
  decide (0 < b) && decide (b < b') && ile b' (twoPow 64) &&
    sqrtCheck 64 (invOnePlusSq b) ⟨rl, rh⟩ && ile 0 w && ile w (halve G 16).lo && ile 0 u &&
    (ile (twoPow 64) z.lo ||
      (W.capSide z th sl sh && ile (halve (W.capEnc z th sl sh) 16).hi u))

/-- A piece `[a, a']` of the `t = cot x` part: weight and bracket at `a`. -/
def p2Ok (a a' w u rl rh th sl sh : Int) : Bool :=
  let P := powSqP 64 ⟨rl, rh⟩ 8 W.d
  let G := mulPos 64 (clamp0 (sub (ofInt 64 1) P)) ⟨a' - a, a' - a⟩
  let z := mulPos 64 W.TGI ⟨a, a⟩
  decide (0 < a) && decide (a < a') && ile a' (twoPow 64) &&
    sqrtCheck 64 (invOnePlusSq a) ⟨rl, rh⟩ && ile 0 w && ile w (halve G 16).lo &&
    W.capSide z th sl sh && ile (halve (W.capEnc z th sl sh) 16).hi u

/-- The pieces of one block of a part, the point list one longer than the data lists. -/
def walk (ok : Int → Int → Int → Int → Int → Int → Int → Int → Int → Bool) :
    List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | b :: b' :: bs, w :: ws, u :: us, rl :: rls, rh :: rhs, th :: ths, sl :: sls, sh :: shs =>
      ok b b' w u rl rh th sl sh && walk ok (b' :: bs) ws us rls rhs ths sls shs
  | [_], [], [], [], [], [], [], [] => true
  | _, _, _, _, _, _, _, _ => false

/-- A block of the `s` part (one theorem each in a generated table). -/
def blk1 (P Ws Us RL RH TH SL SH : List Int) : Bool := walk W.p1Ok P Ws Us RL RH TH SL SH

/-- A block of the `t` part. -/
def blk2 (P Ws Us RL RH TH SL SH : List Int) : Bool := walk W.p2Ok P Ws Us RL RH TH SL SH

/-- Consecutive blocks share their boundary point, and the last block ends at `1`. -/
def chain : List (List Int) → Bool
  | P :: Q :: Ps => decide (P.getLast? = Q.head?) && chain (Q :: Ps)
  | [P] => decide (P.getLast? = some (twoPow 64))
  | [] => false

/-- The first point of a part is positive. -/
def firstPos : List (List Int) → Bool
  | (b :: _) :: _ => decide (0 < b)
  | _ => false

/-- The table's head: `d`, the three checked constants, and both parts' chains and first
points. -/
def head : Bool :=
  decide (4 ≤ W.d) && invCheck 64 (zEncl (W.d - 1)) W.IZl && sqrtCheck 64 (ofRat 64 1 7) W.TGI &&
    ile W.zlo (zEncl W.d).lo && chain W.P1 && chain W.P2 && firstPos W.P1 && firstPos W.P2

/-- The blocks of a part in lockstep (`blk` is `blk1` or `blk2`). -/
def allBlk (blk : List Int → List Int → List Int → List Int → List Int → List Int → List Int →
    List Int → Bool) :
    List (List Int) → List (List Int) → List (List Int) → List (List Int) → List (List Int) →
      List (List Int) → List (List Int) → List (List Int) → Bool
  | P :: Ps, w :: ws, u :: us, rl :: rls, rh :: rhs, th :: ths, sl :: sls, sh :: shs =>
      blk P w u rl rh th sl sh && allBlk blk Ps ws us rls rhs ths sls shs
  | [], [], [], [], [], [], [], [] => true
  | _, _, _, _, _, _, _, _ => false

theorem allBlk_cons {blk : List Int → List Int → List Int → List Int → List Int → List Int →
    List Int → List Int → Bool} {P w u rl rh th sl sh : List Int}
    {Ps ws us rls rhs ths sls shs : List (List Int)} :
    allBlk blk (P :: Ps) (w :: ws) (u :: us) (rl :: rls) (rh :: rhs) (th :: ths) (sl :: sls)
        (sh :: shs) = true ↔
      blk P w u rl rh th sl sh = true ∧ allBlk blk Ps ws us rls rhs ths sls shs = true := by
  simp [allBlk]

/-- **The table gate**: the head, and every block of both parts. -/
def tabCheck : Bool :=
  W.head && allBlk W.blk1 W.P1 W.W1 W.U1 W.RL1 W.RH1 W.TH1 W.SL1 W.SH1 &&
    allBlk W.blk2 W.P2 W.W2 W.U2 W.RL2 W.RH2 W.TH2 W.SL2 W.SH2

/-- `Σ w · max(0, 2^PM − (k − 1) u)` over two lists in lockstep (scale `2^{2PM}`; `none` on a
length mismatch). -/
def sumK (k : ℕ) : List Int → List Int → Option Int
  | w :: ws, u :: us => (sumK k ws us).map (w * max 0 (twoPow PM - ((k : Int) - 1) * u) + ·)
  | [], [] => some 0
  | _, _ => none

/-- `sumK` block by block (each block's recursion is at most one block deep). -/
def sumB (k : ℕ) : List (List Int) → List (List Int) → Option Int
  | w :: ws, u :: us =>
      match sumK k w u, sumB k ws us with
      | some s, some t => some (s + t)
      | _, _ => none
  | [], [] => some 0
  | _, _ => none

/-- **The `k` gate**: `11421 · 2d · 2^{2PM+64} ≤ 10000 (d − 1) (Z_lo 2^{2PM} + k S_k 2^64)`, with
`Z_lo/2^64 ≤ Z_d` and `S_k/2^{2PM}` the two parts' sums. -/
def kOk (k : ℕ) : Bool :=
  match sumB k W.W1 W.U1, sumB k W.W2 W.U2 with
  | some s1, some s2 =>
      decide (11421 * (2 * (W.d : Int)) * (twoPow PM * twoPow PM * twoPow 64) ≤
        10000 * ((W.d : Int) - 1) *
          (W.zlo * (twoPow PM * twoPow PM) + (k : Int) * (s1 + s2) * twoPow 64))
  | _, _ => false

end FwcG

end Sausage.AllD.FWCert
