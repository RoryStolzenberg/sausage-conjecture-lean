import SausageLean.Small.P55WeightDefs

/-!
# The 3-code lifts at `d = 5`: `ψ̃`, `ψ̃₊` and the window profile, in closed form (the objects)

`Ξ`'s layer weights (`Small/P55Slice.lean`'s `wXi`) are `wXi 5 1 = ⅓ψ̃` and
`wXi 5 2 = ½(−ψ̃/3 − ψ̃₊ + W̃)`, with the `j = 3` lifts `ψ̃ = liftProf 3 5 (profM 5)`,
`ψ̃₊ = liftProf 3 5 (profP 5)`, `W̃ = liftProf 3 5 (profXiWin 5)` and `dens₃ = 1/2`. At `j = 3`,
`d = 5` the polar weight is `cos²θ sin θ` against `projConst 3 5 = 1/3`, so with `y = s cos θ`,
`liftProf 3 5 φ s = 3 s^{−3} ∫_0^s φ(arccos y) y² dy`, and every profile is elementary in `y`:
`ψ(arccos y) = 2 − K(1 − y²)^{−5/2}` for `y ≤ √2/2`, `2 − K y^{−5}` above; `∫ y²(1 − y²)^{−5/2} =
y³/(3(1 − y²)^{3/2})` and `∫ y^{−3} = −1/(2y²)`; `K = 2c⁵`, so `K/c³ = 2c²`. With
`h = √2/2`, `s₋ = √σ`, `c` as in `Small/P55WeightDefs.lean`, on `(0, 1]`:

* `ψ̃ = 2 − K(1 − s²)^{−3/2}` on `(0, h]`, `2 − K(8s² − 3)/(2s⁵)` on `[h, 1]` (`psi3C`);
* `ψ̃₊ = 2 − K(1 − s²)^{−3/2}` on `(0, s₋]`, `2σ^{5/2}/s³` on `[s₋, c]`,
  `2σ^{5/2}/s³ + 2 − 5c³/s³ + 3c⁵/s⁵` on `[c, 1]` (`psip3C`);
* `W̃ = 3 − 3K/4 − (3K/4)(1 − s²)^{−3/2}` on `(0, s₋]`, `(3/2)σ^{5/2}/s³ + (3/4)(2 − K)` on
  `[s₋, c]`, `(3/2)σ^{5/2}/s³ + (3/4)(2 − K) + 3 − (15/2)c³/s³ + (9/2)c⁵/s⁵` on `[c, 1]` (`win3C`).
-/

open Real

noncomputable section

namespace Sausage.Small.P55

/-- `ψ̃ = liftProf 3 5 (profM 5)` in closed form on `(0, 1]`. -/
def psi3C (s : ℝ) : ℝ :=
  if s ≤ √2 / 2 then 2 - 16 / 15 / √(1 - s ^ 2) ^ 3
  else 2 - 16 / 15 * (8 * s ^ 2 - 3) / (2 * s ^ 5)

/-- `ψ̃₊ = liftProf 3 5 (profP 5)` in closed form on `(0, 1]`. -/
def psip3C (s : ℝ) : ℝ :=
  if s ≤ √sigM then 2 - 16 / 15 / √(1 - s ^ 2) ^ 3
  else if s ≤ cM then 2 * (sigM ^ 2 * √sigM) / s ^ 3
  else 2 * (sigM ^ 2 * √sigM) / s ^ 3 + 2 - 5 * cM ^ 3 / s ^ 3 + 3 * cM ^ 5 / s ^ 5

/-- `W̃ = liftProf 3 5 (profXiWin 5)` in closed form on `(0, 1]`. -/
def win3C (s : ℝ) : ℝ :=
  if s ≤ √sigM then 3 - 3 * (16 / 15) / 4 - 3 * (16 / 15) / 4 / √(1 - s ^ 2) ^ 3
  else if s ≤ cM then 3 / 2 * (sigM ^ 2 * √sigM) / s ^ 3 + 3 / 4 * (2 - 16 / 15)
  else 3 / 2 * (sigM ^ 2 * √sigM) / s ^ 3 + 3 / 4 * (2 - 16 / 15) + 3 -
    15 / 2 * cM ^ 3 / s ^ 3 + 9 / 2 * cM ^ 5 / s ^ 5

end Sausage.Small.P55
