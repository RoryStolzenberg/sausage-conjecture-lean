import SausageLean.Small.P55PartsVol
import SausageLean.Census.S2Caps

/-!
# The two-cut parts of a wall in `ℝ³`: the closed form of `v₂`, its statement

`lem:parts-mono` (pass-7c label) for two cuts, the case of a 4-code pair. At `d = 5` the wall of a
pair is a ball `B_ρ` of a 3-space cut by the half-spaces `H = {⟨w, e₀⟩ ≥ t}` and
`H′ = {⟨w, n_θ⟩ ≥ t′}` of the other two points, `n_θ = cos θ e₀ + sin θ e₁` (`v2part`).

* `segArea R h = R² arccos(h/R) − h√(R² − h²)`: the area of the circular segment
  `{y : |y| ≤ R, y₀ ≥ h}` of a disc of radius `R ≥ 0` (`0` for `h ≥ R`, `πR²` for `h ≤ −R`, through
  the clamps of `arccos` and of `√`).
* `V2Closed`, `lem:parts-mono` `it:pm-div` for non-negative thresholds: by the divergence
  theorem for the field `w ↦ w` on the convex body `K = B_ρ ∩ H ∩ H′`,
  `v₂ = ⅓(ρ A₀ − t A − t′ A′)`, where `A₀ = ρ²·4π ω(capT e₀ (t/ρ) ∩ capT n_θ (t′/ρ))` is the area
  of the spherical face, and `A`, `A′` are the areas of the flat faces: the disc of radius
  `√(ρ² − t²)` of the plane `{⟨w, e₀⟩ = t}` cut by `H′`, a segment at distance
  `(t′ − t cos θ)/sin θ` from its centre, and likewise for the other plane.
-/

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Census.BonfLeaf.S2

/-- The unit vector `e_i` of `ℝ³`. -/
def e3 (i : Fin 3) : E 3 := EuclideanSpace.single i 1

/-- The second cut's normal `n_θ = cos θ e₀ + sin θ e₁` (the first cut's normal is `e₀`). -/
def nTheta (θ : ℝ) : E 3 := Real.cos θ • e3 0 + Real.sin θ • e3 1

/-- **The area of a circular segment** `{y ∈ ℝ² : |y| ≤ R, y₀ ≥ h}` of a disc of radius `R ≥ 0`:
`R² arccos(h/R) − h√(R² − h²)`. Through the clamps of `arccos` and `√` it is `0` for `h ≥ R` and
`πR²` for `h ≤ −R`, and `0` at `R = 0`. -/
def segArea (R h : ℝ) : ℝ := R ^ 2 * Real.arccos (h / R) - h * √(R ^ 2 - h ^ 2)

/-- **`lem:parts-mono` `it:pm-div` (pass-7c label) for non-negative thresholds**, as a statement:
for `ρ > 0`, `t, t′ ≥ 0` and `0 < θ < π`,
`v₂ = ⅓(ρ·ρ²·4π ω(capT e₀ (t/ρ) ∩ capT n_θ (t′/ρ)) − t·A − t′·A′)` with
`A = segArea(√(ρ² − t²), (t′ − t cos θ)/sin θ)` and
`A′ = segArea(√(ρ² − t′²), (t − t′ cos θ)/sin θ)`,
the areas of the faces of `B_ρ ∩ H ∩ H′` on the planes `{⟨w, e₀⟩ = t}` and `{⟨w, n_θ⟩ = t′}`. -/
def V2Closed : Prop :=
  ∀ ρ t t' θ : ℝ, 0 < ρ → 0 ≤ t → 0 ≤ t' → 0 < θ → θ < π →
    v2part ρ t t' θ =
      (ρ * (ρ ^ 2 * (4 * π * (omega 3).real (capT (e3 0) (t / ρ) ∩ capT (nTheta θ) (t' / ρ)))) -
        t * segArea √(ρ ^ 2 - t ^ 2) ((t' - t * Real.cos θ) / Real.sin θ) -
        t' * segArea √(ρ ^ 2 - t' ^ 2) ((t - t' * Real.cos θ) / Real.sin θ)) / 3

end Sausage.Small.P55
