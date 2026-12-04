/-!
# `lem:fw-check`: the integer checker (Mathlib-free)

`lem:fw-check` asserts three inequalities at `d = 100` (Supplement S.5): with `M = 400`,
`a = 3/4`, `K₀ = 11`,

* `S_k(100) > 1.0364 · 200/99` for `3 ≤ k ≤ 10`,
* `Λ(100) > 1.0460 · 200/99`,
* `1 − 99 ŝ₁₀₀(3/4) > 0.768`.

Every quantity involved is an explicit real number: `ŝ₁₀₀(t) = √7 (1 − t²/7)^{49}/(98 t Z₉₉)`
with `Z₉₉ = K₉₇ = 2 ∏_{j<48} (2j + 2)/(2j + 3)` a rational, and `(1 + t²)^{−50}` a rational at
rational `t`. This module computes, in natural numbers scaled by `2^64`, a LOWER bound `lA i` for
`1 − (1 + (i/400)²)^{−50}` and an UPPER bound `uS i` for `ŝ₁₀₀(i/400)` (with `√7 ≤ 2.6457513111`),
and checks the three inequalities on these bounds; the kernel evaluates `fwCheckAll` by
`decide +kernel`. The soundness lemmas — that `lA i/2^64` and `uS i/2^64` bound the real
quantities and that the checks imply the lemma — are in `AllD/FWCheck.lean`.

The module imports nothing, so that the kernel reduction of `fwCheckAll` goes through core
`Nat` arithmetic only.
-/

namespace Sausage.AllD

/-- The scale `2^64` of the integer bounds. -/
def fwScale : Nat := 2 ^ 64

/-- `∏_{j<n} (2j + 2)`. -/
def prodEven : Nat → Nat
  | 0 => 1
  | n + 1 => prodEven n * (2 * n + 2)

/-- `∏_{j<n} (2j + 3)`. -/
def prodOdd : Nat → Nat
  | 0 => 1
  | n + 1 => prodOdd n * (2 * n + 3)

/-- `K₉₇ = 2 ∏_{j<48} (2j + 2)/(2j + 3) = k97Num / k97Den`. -/
def k97Num : Nat := 2 * prodEven 48

def k97Den : Nat := prodOdd 48

/-- `160000^{50}` and `1120000^{49}`, named so that consumers can keep them as atoms. -/
def pow50 : Nat := 160000 ^ 50

def pow49 : Nat := 1120000 ^ 49

/-- `A_i = (160000 + i²)^{50}`: `1 − (1 + (i/400)²)^{−50} = (A_i − 160000^{50})/A_i`. -/
def lADen (i : Nat) : Nat := (160000 + i * i) ^ 50

def lANum (i : Nat) : Nat := lADen i - pow50

/-- `lA i ≤ 2^64 (1 − (1 + (i/400)²)^{−50})`, floored. -/
def lA (i : Nat) : Nat := fwScale * lANum i / lADen i

/-- `ŝ₁₀₀(i/400) = √7 (1120000 − i²)^{49} · 400 · k97Den / (1120000^{49} · 98 · i · k97Num)`, and
`√7 ≤ 26457513111/10^10`: so `ŝ₁₀₀(i/400) ≤ uSNum i / uSDen i`. -/
def uSNum (i : Nat) : Nat := 26457513111 * (1120000 - i * i) ^ 49 * 400 * k97Den

def uSDen (i : Nat) : Nat := 10 ^ 10 * pow49 * 98 * i * k97Num

/-- `uS i ≥ 2^64 ŝ₁₀₀(i/400)`: the quotient is taken with `Nat.div` and one is added, so the
result exceeds the real quotient `2^64 uSNum i / uSDen i`. -/
def uS (i : Nat) : Nat := fwScale * uSNum i / uSDen i + 1

/-- The `i`-th term of `S_k(100)`, bounded below and scaled by `2^128`:
`lA i · [2^64 − (k − 1) uS i]₊`. -/
def fwTerm (k i : Nat) : Nat := lA i * (fwScale - (k - 1) * uS i)

/-- `Σ_{i=1}^{n} fwTerm k i`. -/
def fwSumAux (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => fwSumAux k n + fwTerm k (n + 1)

/-- `Σ_{i=1}^{399} fwTerm k i ≤ 400 · 2^128 · S_k(100)/k`. -/
def fwSum (k : Nat) : Nat := fwSumAux k 399

/-- `1.0364 · 200/99 < k · fwSum k/(400 · 2^128)`, cleared of denominators. -/
def ssumCheck (k : Nat) : Bool :=
  decide (10364 * 200 * 400 * fwScale * fwScale < 10000 * 99 * k * fwSum k)

/-- `99 uS 300 ≤ 2^64` (so `1 − 99 ŝ₁₀₀(3/4) ≥ 0` on the bounds) and
`1.0460 · 200/99 < 11 · (1/4) · lA 300 (2^64 − 99 uS 300)/2^128`, cleared of denominators. -/
def lamCheck : Bool :=
  decide (99 * uS 300 ≤ fwScale) &&
    decide (10460 * 200 * 4 * fwScale * fwScale <
      10000 * 99 * 11 * (lA 300 * (fwScale - 99 * uS 300)))

/-- `0.768 < 1 − 99 uS 300/2^64`, cleared of denominators. -/
def shatCheck : Bool :=
  decide (99 * uS 300 ≤ fwScale) && decide (768 * fwScale < 1000 * (fwScale - 99 * uS 300))

/-- The three facts of `lem:fw-check` on the integer bounds, `k = 3, …, 10` for the first. -/
def fwCheckAll : Bool :=
  ssumCheck 3 && ssumCheck 4 && ssumCheck 5 && ssumCheck 6 && ssumCheck 7 && ssumCheck 8 &&
    ssumCheck 9 && ssumCheck 10 && lamCheck && shatCheck

theorem fwCheckAll_eq_true : fwCheckAll = true := by decide +kernel

/-! ### Positivity and size facts, stated here so that consumers never unfold the literals -/

theorem fwScale_pos : 0 < fwScale := Nat.two_pow_pos 64

theorem prodEven_pos : ∀ n, 0 < prodEven n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (prodEven_pos n) (by omega)

theorem prodOdd_pos : ∀ n, 0 < prodOdd n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (prodOdd_pos n) (by omega)

theorem k97Num_pos : 0 < k97Num := Nat.mul_pos (by decide) (prodEven_pos 48)

theorem k97Den_pos : 0 < k97Den := prodOdd_pos 48

theorem lADen_pos (i : Nat) : 0 < lADen i := Nat.pow_pos (by omega)

theorem pow50_le_lADen (i : Nat) : pow50 ≤ lADen i :=
  Nat.pow_le_pow_left (Nat.le_add_right _ _) 50

theorem uSDen_pos {i : Nat} (hi : 0 < i) : 0 < uSDen i :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide) : 0 < pow49)) (by decide)) hi) k97Num_pos

/-- `uS i · uSDen i > 2^64 · uSNum i` (the quotient was floored and one was added). -/
theorem fwScale_mul_uSNum_lt {i : Nat} (hi : 0 < i) : fwScale * uSNum i < uS i * uSDen i := by
  rw [uS, Nat.add_mul, Nat.one_mul]
  exact Nat.lt_div_mul_add (uSDen_pos hi)

theorem mul_self_le_of_le_400 {i : Nat} (hi : i ≤ 400) : i * i ≤ 1120000 :=
  Nat.le_trans (Nat.mul_le_mul hi hi) (by decide)

end Sausage.AllD
