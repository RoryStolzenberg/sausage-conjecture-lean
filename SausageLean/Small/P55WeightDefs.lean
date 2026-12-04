import SausageLean.Small.P55Slice

/-!
# The lift `ψ̃₊` of `ψ₊` at `d = 5`, `j = 4`, in closed form: the objects

`wPsiB 5 2` and `wPsiB 5 3` (`Small/P55Slice.lean`) are the two layer weights of `𝔑` that involve
`ψ̃₊ = liftProf 4 5 (profP 5)`, the polar-angle average of `ψ₊ = max(ψ, 0)` (the lift of `ψ₊`, not
the positive part of the lift; `lem:R1-lift`). At `d = 5` it is algebraic.

**The truncation.** `ψ(arccos y) = 2 − K W(y)` with `W(y) = (1 − y²)^{−5/2}` for `y ≤ √2/2` and
`W(y) = y^{−5}` above, `K = K₅ = 16/15 = 2c⁵`. `ψ ≥ 0` exactly on `y ≥ c` (`c = cos x₋ =
(8/15)^{1/5}`) and on `0 ≤ y ≤ s₋` (`s₋ = sin x₋`, `σ = s₋² = 1 − c²`). In
`liftProf 4 5 φ s = (3/2) ∫_0^{π/2} φ(arccos(s cos θ)) cos³θ dθ`, with `u = sin θ`
(`cos³θ dθ = (1 − u²) du`, `1 − s² cos²θ = a + s²u²`, `a = 1 − s²`):

* the band `y ≤ s₋` is `u ≥ u₂ = √(s² − σ)/s` (all of `[0, 1]` when `s ≤ s₋`), where
  `(1 − u²)(a + s²u²)^{−5/2} = F′(u)`, `F(u) = u(α + βu²)(a + s²u²)^{−3/2}`, `α = 1/a`,
  `β = (2s² − a)/(3a²)`;
* the band `y ≥ c` (only when `s > c`) is `u ≤ u₁ = √(s² − c²)/s`, where
  `(1 − u²)(s√(1 − u²))^{−5} = s^{−5}(1 − u²)^{−3/2}`, of antiderivative `s^{−5} u/√(1 − u²)`.

Hence, for `0 < s < 1`, `ψ̃₊(s) = psipC s` with
* `s ≤ s₋`: `psipLow s = 2 − K/(1 − s²)²` (the whole `u`-range; equal to the lift of `ψ` there);
* `s₋ ≤ s`: `psipMid s = 2 − 3u₂ + u₂³ − (3/2) K (F(1) − F(u₂))`; the difference is written free
  of the cancellation at `s = 1`: `F(1) − F(u₂) = σ³(1/s² − ρ)/(3 s⁴ c³ (2c³ + u₂ B))`,
  `B = 2 − 3σ + σ/s²`, `ρ = 4 − 3/σ`, because `(2c³ − u₂B)(2c³ + u₂B) = σ³(x − 1)²(x − ρ)` in
  `x = 1/s²`;
* `s ≥ c`: `psipHigh s = psipMid s + 3u₁ − u₁³ − 3c⁴u₁/s⁴`.

`uPsi = ψ̃₊ · dens₄` is the weight whose cell integrals the certificate of `wPsiB 5 2 =
(wK4 5 − uPsi)/3` and `wPsiB 5 3 = uPsi/3` needs.
-/

open Real

noncomputable section

namespace Sausage.Small.P55

/-- `c = cos x₋ = (8/15)^{1/5}` (`K₅ w₂(x₋) = 2`). -/
def cM : ℝ := (8 / 15 : ℝ) ^ ((1 : ℝ) / 5)

/-- `σ = sin² x₋ = 1 − c²`. -/
def sigM : ℝ := 1 - cM ^ 2

/-- `ψ̃₊` below `s₋`: `2 − K/(1 − s²)²`. -/
def psipLow (s : ℝ) : ℝ := 2 - 16 / 15 / (1 - s ^ 2) ^ 2

/-- `ψ̃₊` on `[s₋, c]`, in the form free of cancellation at `s = 1`. -/
def psipMid (s : ℝ) : ℝ :=
  2 - 3 * (√(s ^ 2 - sigM) / s) + (√(s ^ 2 - sigM) / s) ^ 3 -
    8 / 5 * (sigM ^ 3 * (1 / s ^ 2 - (4 - 3 / sigM)) /
      (3 * s ^ 4 * cM ^ 3 * (2 * cM ^ 3 + √(s ^ 2 - sigM) / s * (2 - 3 * sigM + sigM / s ^ 2))))

/-- `ψ̃₊` above `c`: `psipMid` plus the band `y ≥ c`. -/
def psipHigh (s : ℝ) : ℝ :=
  psipMid s + 3 * (√(s ^ 2 - cM ^ 2) / s) - (√(s ^ 2 - cM ^ 2) / s) ^ 3 -
    3 * cM ^ 4 * (√(s ^ 2 - cM ^ 2) / s) / s ^ 4

/-- **`ψ̃₊` in closed form** on `(0, 1)`. -/
def psipC (s : ℝ) : ℝ := if s ≤ √sigM then psipLow s else if s ≤ cM then psipMid s else psipHigh s

/-- `u = ψ̃₊ · dens₄`, the new weight of `𝔑`'s layers `A₂`, `A₃`. -/
def uPsi (t : ℝ) : ℝ := liftProf 4 5 (profP 5) t * sliceDens 4 t

end Sausage.Small.P55
