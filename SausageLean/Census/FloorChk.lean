/-!
# Integer floors of the census DP rows

Dawson–Sankoff, sequential Bonferroni and the contraction leftover.

Kernel-evaluated integer functions, at scale `2^40`, that recompute three lower bounds on
`G_E(x) = ω{α_E ≤ x}` at a grid node `x ≤ π/2` for a code with `cnt a` points of norm class `a`:

* `dsInt`: `lem:ds` (ii), the Dawson–Sankoff bound (Dawson and Sankoff 1967) with
  `S₁ = k·C̄lo` and `S₂ = s2Int cnt lh = Σ_{a ≤ b} cnt_ab · lh(a, b)`, maximised over
  `κ = 1, …, k`, clamped to `[0, 2^40]`;
* `bfInt`: `lem:contraction-bound` (i) with `A = ∅`, the sequential Bonferroni bound along an order
  of the classes, clamped to `2^40`;
* `lamInt`: `lem:contraction-bound` (ii), the Dawson–Sankoff bound of the leftover `B` after the
  points of `A` are contracted.

Here `C̄lo` is a lower bound on `C₅(x)` and `lh a b` (for `a ≤ b`) an upper bound on the lens
`ℓ₅(x, g_ab)`; `lhs` reads `lh` at the sorted pair. Every division is `Int.ediv` by a positive
divisor, which is floor division. The soundness theorems are in `Census/FloorSem.lean`; this module
holds no proofs and imports nothing, so certificate modules may import it.
-/

namespace Sausage.Census.FloorChk

/-- The scale `2^40` of the census integers. -/
def two40 : Int := 1099511627776

/-- `lh` read at the sorted pair: `lhs lh a b = lh (min a b) (max a b)`. -/
def lhs (lh : Fin 3 → Fin 3 → Int) (a b : Fin 3) : Int :=
  if a ≤ b then lh a b else lh b a

/-- `max(0, max_{κ = 1..n} ⌊(2 S₁ κ − 2 S₂) / (κ (κ + 1))⌋)`, the Dawson–Sankoff maximum of
`lem:ds` (i) on integers. -/
def dsGo (S1 S2 : Int) : Nat → Int
  | 0 => 0
  | κ + 1 => max (dsGo S1 S2 κ)
      ((2 * S1 * ((κ + 1 : Nat) : Int) - 2 * S2) / (((κ + 1) * (κ + 2) : Nat) : Int))

/-- `S₂ = Σ_{a ≤ b} cnt_ab · lh(a, b)` with `cnt_aa = c_a (c_a − 1)/2` and `cnt_ab = c_a c_b`: the
lens sum of `lem:ds` (ii) over the pairs of a code with `cnt a` points of class `a`. -/
def s2Int (cnt : Fin 3 → Nat) (lh : Fin 3 → Fin 3 → Int) : Int :=
  ((cnt 0 * (cnt 0 - 1) / 2 : Nat) : Int) * lh 0 0 + ((cnt 0 * cnt 1 : Nat) : Int) * lh 0 1 +
    ((cnt 0 * cnt 2 : Nat) : Int) * lh 0 2 + ((cnt 1 * (cnt 1 - 1) / 2 : Nat) : Int) * lh 1 1 +
    ((cnt 1 * cnt 2 : Nat) : Int) * lh 1 2 + ((cnt 2 * (cnt 2 - 1) / 2 : Nat) : Int) * lh 2 2

/-- `lem:ds` (ii) on integers: `min(2^40, DS(k·C̄lo, S₂))`. -/
def dsInt (k : Nat) (Clo S2 : Int) : Int :=
  min two40 (dsGo ((k : Int) * Clo) S2 k)

/-- `Σ_{a ∈ A} lh(b, a)`, the lens sum of a point of class `b` against the classes `A`. -/
def aSum (lh : Fin 3 → Fin 3 → Int) (A : List (Fin 3)) (b : Fin 3) : Int :=
  (A.map (lhs lh b)).sum

/-- The sequential sum of `lem:contraction-bound` (i):
`Σ_s max(0, C̄lo − Σ_{a ∈ A} lh(b_s, a) − Σ_{r < s} lh(b_s, b_r))` along `rest`, with the classes
already placed collected in `prior`. -/
def seqGo (lh : Fin 3 → Fin 3 → Int) (Clo : Int) (A : List (Fin 3)) :
    List (Fin 3) → List (Fin 3) → Int
  | _, [] => 0
  | prior, b :: rest =>
      max 0 (Clo - aSum lh A b - aSum lh prior b) + seqGo lh Clo A (b :: prior) rest

/-- `lem:contraction-bound` (i) on integers along the class order `B`. -/
def seqInt (lh : Fin 3 → Fin 3 → Int) (Clo : Int) (A B : List (Fin 3)) : Int :=
  seqGo lh Clo A [] B

/-- The sequential Bonferroni floor: `lem:contraction-bound` (i) with `A = ∅` along `order`,
clamped to `2^40`. -/
def bfInt (order : List (Fin 3)) (Clo : Int) (lh : Fin 3 → Fin 3 → Int) : Int :=
  min two40 (seqInt lh Clo [] order)

/-- `S₁′ = Σ_{b ∈ B} max(0, C̄lo − Σ_{a ∈ A} lh(b, a))` of `lem:contraction-bound` (ii). -/
def s1Int (lh : Fin 3 → Fin 3 → Int) (Clo : Int) (A B : List (Fin 3)) : Int :=
  (B.map fun b => max 0 (Clo - aSum lh A b)).sum

/-- `Σ_{p < q} f(l_p, l_q)`, the sum over the pairs of positions of a list. -/
def pairSum {α β : Type} [Add β] [Zero β] (f : α → α → β) : List α → β
  | [] => 0
  | a :: l => (l.map (f a)).sum + pairSum f l

/-- `lem:contraction-bound` (ii) on integers: `DS(S₁′, S₂′)` maximised over `κ = 1..|B|`, with
`S₂′ = Σ_{b < b′ ∈ B} lh(b, b′)`; it is `0` when `B` is empty. -/
def lamInt (A B : List (Fin 3)) (Clo : Int) (lh : Fin 3 → Fin 3 → Int) : Int :=
  dsGo (s1Int lh Clo A B) (pairSum (lhs lh) B) B.length

/-- `order` lists each class `a` exactly `cnt a` times. -/
def orderOk (cnt : Fin 3 → Nat) (order : List (Fin 3)) : Bool :=
  order.count 0 == cnt 0 && order.count 1 == cnt 1 && order.count 2 == cnt 2

end Sausage.Census.FloorChk
