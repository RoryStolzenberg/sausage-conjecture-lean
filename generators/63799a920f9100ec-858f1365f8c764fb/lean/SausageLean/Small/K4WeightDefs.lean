import SausageLean.Small.K4PointDefs

/-!
# The k = 4 slice weight in closed form: the objects

The slice weight `w_d(t) = Φ̃_d(t) · (2/π) √(1 − t²)` (`wK4`) enters the k = 4 point value `𝔐(F, 2)
= Σ_i ∫_0^1 w_d S_i` only through its integrals over the cells of a `t`-grid. For `d ∈ {5, 6, 7}`
both layers are elementary, so those integrals are point evaluations of one function.

**The lifted kernel.** For `0 < s < 1`, `ψ_d(arccos y) = K_d W(y) − 2` on `y = s cos φ ∈ (0, s]`,
with `W(y) = (1 − y²)^{−d/2}` for `y ≤ √2/2` and `W(y) = y^{−d}` above (the two branches of `w₂ =
csc, sec`). With `u = sin φ` the `φ`-average of the first branch has the antiderivative `u^{d−4} (α
+ β u²) (1 − s² + s² u²)^{−(d−2)/2}`, `α = 1/((d−4) a)`, `β = (2s² − (d−4) a)/((d−2)(d−4) a²)`, `a
= 1 − s²`, against the mass `B_{4,d} = 2/((d−2)(d−4))`; the second branch integrates through
`tan^{d−4} φ/(d−4)`. Hence `Φ̃_d(s) = K_d G_d(s) − 2` with `G_d(s) = 1/(1 − s²)²` for `s ≤ √2/2`
(`gLow`, every `d ≥ 5`) and, above `√2/2`, the per-`d` form `gHigh` (`q = √(2s² − 1)`):

* `G_5 = (9 − 42 s² + 52 s⁴ − 4 s⁶) / (2 s⁵ (2 s⁵ + (3 − s²) q³))`,
* `G_6 = (5 s² − 2) / s⁶`,
* `G_7 = (25 − 230 s² + 824 s⁴ − 1412 s⁶ + 1112 s⁸ − 284 s¹⁰) / (2 s⁷ (2 s⁷ + (5 − 23 s² + 32 s⁴ −
  12 s⁶) q))`.

The odd-`d` forms are the quotient `(A + B q)/(2 s^d (1 − s²)²)` of the direct evaluation
multiplied by `A − B q`: `A² − B² q²` carries the factor `(1 − s²)²`, so the forms above have no
`0/0` at `s = 1` (`G_5(1) = 15/8`, `G_6(1) = 3`, `G_7(1) = 35/8`). The two branches agree at `√2/2`
(value `4`).

**The cell integral.** `G_d(t) √(1 − t²)` has the antiderivative `hK4 d`: `t/√(1 − t²)` below
`√2/2` (`hLow`: `(1 − t²)^{−3/2}` integrates to it), and `hHigh d` above, found with `z = √((2t² −
1)/(1 − t²))`, which makes the odd-`d` integrands rational in `z`; `arctan z = arcsin(q/t)`.
Writing `r = √(1 − t²)`:

* `H_5 = r/(t + q) + q r (13 t² − 6)/(16 t⁴) + (15/16) arcsin(q/t)`,
* `H_6 = 8/5 − r³ (7 t² − 2)/(5 t⁵)`,
* `H_7 = r/(t + q) + q r (203 t⁴ − 186 t² + 40)/(96 t⁶) + (35/32) arcsin(q/t)`.

Each takes the value `1` at `√2/2`, so `hK4 d` is continuous on `[0, 1]`; `r/(t + q)` is `t/r − z`,
the cancellation-free form of the two terms that diverge separately at `t = 1`. With `qK4 t = t √(1
− t²) + arcsin t` (`(qK4)′ = 2√(1 − t²)`), `wPrim d = (2/π)(K_d hK4 d − qK4)` is an antiderivative
of `w_d` on `(0, 1)`, and `∫_u^v w_d = wPrim d v − wPrim d u` for `0 ≤ u ≤ v ≤ 1`.
-/

open Real

noncomputable section

namespace Sausage.Small.K4

/-- `G_d(s) = 1/(1 − s²)²` below `√2/2` (every `d ≥ 5`). -/
def gLow (s : ℝ) : ℝ := 1 / (1 - s ^ 2) ^ 2

/-- `G_d(s)` above `√2/2`, per `d ∈ {5, 6, 7}` (`0` for any other `d`), in the form free of
cancellation at `s = 1`. -/
def gHigh (d : ℕ) (s : ℝ) : ℝ :=
  match d with
  | 5 => (9 - 42 * s ^ 2 + 52 * s ^ 4 - 4 * s ^ 6) /
      (2 * s ^ 5 * (2 * s ^ 5 + (3 - s ^ 2) * √(2 * s ^ 2 - 1) ^ 3))
  | 6 => (5 * s ^ 2 - 2) / s ^ 6
  | 7 => (25 - 230 * s ^ 2 + 824 * s ^ 4 - 1412 * s ^ 6 + 1112 * s ^ 8 - 284 * s ^ 10) /
      (2 * s ^ 7 * (2 * s ^ 7 + (5 - 23 * s ^ 2 + 32 * s ^ 4 - 12 * s ^ 6) * √(2 * s ^ 2 - 1)))
  | _ => 0

/-- `G_d`, the `φ`-average of `W` in `Φ̃_d = K_d G_d − 2`. -/
def gK4 (d : ℕ) (s : ℝ) : ℝ := if s ≤ √2 / 2 then gLow s else gHigh d s

/-- The antiderivative of `G_d(t) √(1 − t²)` below `√2/2`. -/
def hLow (t : ℝ) : ℝ := t / √(1 - t ^ 2)

/-- The antiderivative of `G_d(t) √(1 − t²)` above `√2/2`, per `d ∈ {5, 6, 7}` (`0` otherwise). -/
def hHigh (d : ℕ) (t : ℝ) : ℝ :=
  match d with
  | 5 => √(1 - t ^ 2) / (t + √(2 * t ^ 2 - 1)) +
      √(2 * t ^ 2 - 1) * √(1 - t ^ 2) * (13 * t ^ 2 - 6) / (16 * t ^ 4) +
      15 / 16 * arcsin (√(2 * t ^ 2 - 1) / t)
  | 6 => 8 / 5 - √(1 - t ^ 2) ^ 3 * (7 * t ^ 2 - 2) / (5 * t ^ 5)
  | 7 => √(1 - t ^ 2) / (t + √(2 * t ^ 2 - 1)) +
      √(2 * t ^ 2 - 1) * √(1 - t ^ 2) * (203 * t ^ 4 - 186 * t ^ 2 + 40) / (96 * t ^ 6) +
      35 / 32 * arcsin (√(2 * t ^ 2 - 1) / t)
  | _ => 0

/-- The antiderivative `H_d` of `G_d(t) √(1 − t²)` on `[0, 1]`. -/
def hK4 (d : ℕ) (t : ℝ) : ℝ := if t ≤ √2 / 2 then hLow t else hHigh d t

/-- `t √(1 − t²) + arcsin t`, an antiderivative of `2 √(1 − t²)`. -/
def qK4 (t : ℝ) : ℝ := t * √(1 - t ^ 2) + arcsin t

/-- `(2/π)(K_d H_d − Q)`, an antiderivative of the slice weight `w_d` on `(0, 1)`. -/
def wPrim (d : ℕ) (t : ℝ) : ℝ := 2 / π * (K d * hK4 d t - qK4 t)

end Sausage.Small.K4
