import SausageLean.Census.S2Caps
import SausageLean.Circle

/-!
# The (L′) node evaluator's real side: the objects its soundness proof speaks about

STATUS: LIVE — lane `k4fin`, 2026-10-12. Definitions only; the theorems are in `Small/K4LatSlice.lean`
(the latitude slice of `C₁ ∩ C₂ ∩ C₀ᶜ`), `Small/K4LatLens.lean` (`Union3.lens2` against `lens_eq_Phi`, the
κ-clamp lemma, the tangency closed forms), `Small/K4LatVertex.lean` and `Small/K4LatBand.lean` (the vertex
heights of `∂C₁ ∩ ∂C₂`; `∫ β_j dz = 2π ΔL_j`), `Small/K4LatBranch.lean` (the branch of `ov` is constant on a
breakpoint-free band), `Small/K4LatBands.lean` and `Small/K4LatSound.lean` (the interval-arithmetic glue up
to `regionLat3_sound`). The evaluator itself is `Small/K4Lat.lean`.

Conventions. Caps are `capT n c = {w : ⟨w, n⟩ ≥ c}` (`Census/S2Caps.lean`); `omega 3` is the normalised
measure on `S²`. About the axis `n₀`, a side cap `C_j = capT n_j c_j` (`j = 1, 2`) has `h_j = ⟨n₀, n_j⟩`,
`ρ_j = √(1 − h_j²)`; the latitude circle at height `z` meets it in an arc of half-width
`β_j(z) = arccos κ_j(z)`, `κ_j(z) = (c_j − z h_j)/(√(1 − z²) ρ_j)` — which is `LensDeriv.kab h_j c_j z`,
the quantity whose `arccos` is minus `2π` times the derivative of the lens of the latitude cap with `C_j`
(`hasDerivAt_latLens`). The two arcs' centres are the unit projections of `n₁, n₂` to `n₀ᗮ`, an angle `δ`
apart with `cos δ = (g₁₂ − h₁ h₂)/(ρ₁ ρ₂)`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace
open Sausage.Census.BonfLeaf.S2

noncomputable section

namespace Sausage.Small.K4Lat

/-- `κ_j(z) = (c − z h)/(√(1 − z²) √(1 − h²))`: the cosine of the half-width of the arc that the cap
`{⟨w, n_j⟩ ≥ c}` cuts on the latitude circle at height `z` about `n₀`, `h = ⟨n₀, n_j⟩`. -/
def kap (h c z : ℝ) : ℝ := Sausage.Census.BonfLeaf.LensDeriv.kab h c z

theorem kap_def (h c z : ℝ) : kap h c z = (c - z * h) / (√(1 - z ^ 2) * √(1 - h ^ 2)) := rfl

/-- The arc half-width `β_j(z) = arccos κ_j(z) ∈ [0, π]` (`0` when the arc is empty, `π` when it is the
whole circle). -/
def beta (h c z : ℝ) : ℝ := arccos (kap h c z)

/-- `ov(b₁, b₂, δ)`: the length of the intersection of the arcs `[−b₁, b₁]` and `[δ − b₂, δ + b₂]` of the
circle `ℝ/2πℤ`, for `b₁, b₂, δ ∈ [0, π]` — the direct overlap plus the overlap across the antipode. -/
def ovR (b1 b2 δ : ℝ) : ℝ :=
  max 0 (min b1 (δ + b2) - max (-b1) (δ - b2)) + max 0 (b1 + b2 + δ - 2 * π)

/-- The normalised lens of the latitude cap `{⟨w, n₀⟩ ≥ z}` with the cap `{⟨w, n_j⟩ ≥ c_j}`. -/
def latLens (n₀ nj : E 3) (cj z : ℝ) : ℝ := (omega 3).real (capT n₀ z ∩ capT nj cj)

/-- `cos δ = (g₁₂ − h₁ h₂)/(ρ₁ ρ₂)`, the cosine of the angle between the two arcs' centres. -/
def cosDelta (n₀ n₁ n₂ : E 3) : ℝ :=
  (⟪n₁, n₂⟫ - ⟪n₀, n₁⟫ * ⟪n₀, n₂⟫) / (√(1 - ⟪n₀, n₁⟫ ^ 2) * √(1 - ⟪n₀, n₂⟫ ^ 2))

/-- The band integrand `F(z) = ov(β₁(z), β₂(z), δ)`: `2π` times the normalised length of the slice of
`C₁ ∩ C₂` at height `z`. -/
def bandF (n₀ n₁ n₂ : E 3) (c₁ c₂ z : ℝ) : ℝ :=
  ovR (beta ⟪n₀, n₁⟫ c₁ z) (beta ⟪n₀, n₂⟫ c₂ z) (arccos (cosDelta n₀ n₁ n₂))

/-- The upper tangency height `s₊ = c h + √(1 − h²) √(1 − c²) = cos(θ − d)` of the latitude circle with
the circle `∂C_j` (`cos θ = c`, `cos d = h`). -/
def sPlus (h c : ℝ) : ℝ := c * h + √(1 - h ^ 2) * √(1 - c ^ 2)

/-- The lower tangency height `s₋ = c h − √(1 − h²) √(1 − c²) = cos(θ + d)`. -/
def sMinus (h c : ℝ) : ℝ := c * h - √(1 - h ^ 2) * √(1 - c ^ 2)

/-! ### The two points of `∂C₁ ∩ ∂C₂`

A unit `w` with `⟨w, n₁⟩ = c₁`, `⟨w, n₂⟩ = c₂` is `α n₁ + β n₂ + γ m` with `m ⊥ n₁, n₂`, where
`α = (c₁ − g c₂)/(1 − g²)`, `β = (c₂ − g c₁)/(1 − g²)`, `γ² = 1 − α c₁ − β c₂` (`g = ⟨n₁, n₂⟩`); its height
is `α h₁ + β h₂ ± √γ² √(det G/(1 − g²))`, `det G` the Gram determinant of `(n₀, n₁, n₂)`. -/

def vAlpha (g c₁ c₂ : ℝ) : ℝ := (c₁ - g * c₂) / (1 - g ^ 2)
def vBeta (g c₁ c₂ : ℝ) : ℝ := (c₂ - g * c₁) / (1 - g ^ 2)
def vGam2 (g c₁ c₂ : ℝ) : ℝ := 1 - vAlpha g c₁ c₂ * c₁ - vBeta g c₁ c₂ * c₂
def detG (h₁ h₂ g : ℝ) : ℝ := 1 + 2 * h₁ * h₂ * g - h₁ ^ 2 - h₂ ^ 2 - g ^ 2
def vZc (h₁ h₂ g c₁ c₂ : ℝ) : ℝ := vAlpha g c₁ c₂ * h₁ + vBeta g c₁ c₂ * h₂
def vOff (h₁ h₂ g c₁ c₂ : ℝ) : ℝ :=
  √(vGam2 g c₁ c₂) * √(detG h₁ h₂ g / (1 - g ^ 2))

/-- A breakpoint height of the band decomposition about `n₀`: a tangency height of circle 1 or 2 with
the latitude circle, or the height of a point of `∂C₁ ∩ ∂C₂`. Between consecutive breakpoints the linear
branch of `ov` is constant (`Small/K4LatBranch.lean`). -/
def IsBreak (n₀ n₁ n₂ : E 3) (c₁ c₂ z : ℝ) : Prop :=
  z = sPlus ⟪n₀, n₁⟫ c₁ ∨ z = sMinus ⟪n₀, n₁⟫ c₁ ∨ z = sPlus ⟪n₀, n₂⟫ c₂ ∨ z = sMinus ⟪n₀, n₂⟫ c₂ ∨
    ∃ w : E 3, ‖w‖ = 1 ∧ ⟪w, n₁⟫ = c₁ ∧ ⟪w, n₂⟫ = c₂ ∧ ⟪w, n₀⟫ = z

end Sausage.Small.K4Lat
