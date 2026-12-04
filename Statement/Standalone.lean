import Mathlib

/-!
# The sausage conjecture for `d ≥ 5`: the four top statements, self-contained

This file imports Mathlib and nothing else. It defines every object the four top theorems of
the formalization mention, in the words of the paper, and states the four theorems with `sorry`
proofs. It is the file to read in order to know WHAT is proved; nothing in it proves anything.

* `Standalone` (§1): the definitions, in dependency order. Each docstring quotes the paper
  definition it renders and cites its label (`ssec:conjecture`, `ssec:definitions`, `def:cell`).
* `Standalone.Challenge` (§2): the four statements. Each is a `sorry`: THE CHALLENGE.

A companion file, `Statement/Identity.lean`, imports this file AND the formalization's own
definitions modules, and proves that each definition here equals the formalization's, and that
each statement here is the same proposition as the type of the corresponding proved theorem
(`Sausage.sausage_inequality`, `Sausage.sausage_equality_iff`, `Sausage.mu_nonneg`,
`Sausage.local_inequality`).

Mathlib vocabulary used: `EuclideanSpace ℝ (Fin d)` is `ℝ^d` with the Euclidean norm, `dist`
and inner product `⟪·,·⟫`; `volume` is Lebesgue measure on it, and `volume.real s` is its value
as a real number; `convexHull ℝ S` is the convex hull; `s + t` of two sets is the Minkowski sum
`{x + y : x ∈ s, y ∈ t}`; `closedBall x r` is the closed ball; `sphere 0 1` is the unit sphere;
`Measure.toSphere` is the surface (cone) measure on it; `vectorSpan ℝ S` is the linear space
spanned by the differences of points of `S`, so its dimension is that of the affine hull of `S`.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace Standalone

/-! ## §1. Definitions -/

/-- Euclidean `d`-space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `κ_m`, the volume of the unit ball in `ℝ^m` (`ssec:conjecture`), by the Gamma-function
formula `κ_m = π^{m/2} / Γ(m/2 + 1)`. -/
def kappa (m : ℕ) : ℝ := Real.sqrt Real.pi ^ m / Real.Gamma (m / 2 + 1)

/-- `K_d = κ_d / κ_{d−1}` (`ssec:definitions`). -/
def K (d : ℕ) : ℝ := kappa d / kappa (d - 1)

/-- A packing of unit balls with centre set `C`: `‖c_i − c_j‖ ≥ 2` for `i ≠ j`
(`ssec:conjecture`). A `Finset`, so the `n = |C|` centres are distinct. -/
def IsPacking {d : ℕ} (C : Finset (E d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

/-- The body `conv C + B^d`, `B^d` the closed unit ball (`thm:main`, `eq:SC`). -/
def hullBody {d : ℕ} (C : Finset (E d)) : Set (E d) :=
  convexHull ℝ (C : Set (E d)) + closedBall (0 : E d) 1

/-- The sausage volume `2(n − 1)κ_{d−1} + κ_d` (`eq:sausage-volume`), with `n − 1` in `ℝ`. -/
def sausageBound (d n : ℕ) : ℝ := 2 * ((n : ℝ) - 1) * kappa (d - 1) + kappa d

/-- `C` is a sausage: its centres lie on a line with consecutive centres at distance 2; a single
ball is a sausage (`ssec:conjecture`). Written as `C = {a + 2i·v : 0 ≤ i < |C|}` for a point `a`
and a unit vector `v`. -/
def IsSausage {d : ℕ} (C : Finset (E d)) : Prop :=
  ∃ a v : E d, ‖v‖ = 1 ∧
    C = (Finset.range C.card).image (fun i : ℕ => a + (2 * (i : ℝ)) • v)

/-- `ω`, the rotation-invariant probability measure on the unit sphere `S^{d−1}`
(`ssec:definitions`): the surface measure, divided by its total mass. -/
def omega (d : ℕ) : Measure (sphere (0 : E d) 1) :=
  ((volume : Measure (E d)).toSphere univ)⁻¹ • (volume : Measure (E d)).toSphere

/-- The Voronoi cell `H_i = {x : ‖x − c_i‖ ≤ ‖x − c_j‖ for all j}` of `c = c_i`
(`def:cell` (a)). -/
def voronoiCell {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {x | ∀ b ∈ C, dist x c ≤ dist x b}

/-- The cell `D_i = H_i ∩ (conv C + B^d)` of `c = c_i` (`def:cell` (a)). -/
def cellPiece {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  voronoiCell C c ∩ hullBody C

/-- The bisector `∂P_j = {x : ‖x − c_i‖ = ‖x − c_j‖}` of `c = c_i` and `b = c_j`
(`def:cell` (b)). -/
def bisector {d : ℕ} (c b : E d) : Set (E d) := {x | dist x c = dist x b}

/-- `b = c_j` is a facet neighbour of `c = c_i`: `j ≠ i` and `H_i ∩ ∂P_j` has dimension `d − 1`
(`def:cell` (b)). "Dimension `d − 1`" means nonempty with a `(d − 1)`-dimensional affine
hull. -/
def IsFacetNeighbour {d : ℕ} (C : Finset (E d)) (c b : E d) : Prop :=
  b ∈ C ∧ b ≠ c ∧ (voronoiCell C c ∩ bisector c b).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (voronoiCell C c ∩ bisector c b)) = d - 1

open Classical in
/-- `m_i`, the number of facet neighbours of `c = c_i` (`def:cell` (b)). -/
def numFacetNeighbours {d : ℕ} (C : Finset (E d)) (c : E d) : ℕ :=
  (C.filter (fun b => IsFacetNeighbour C c b)).card

/-- The normal cone `N_i = {u : ⟪u, c_j − c_i⟫ ≤ 0 for all j}` of `conv C` at `c = c_i`
(`def:cell` (c)). -/
def normalCone {d : ℕ} (C : Finset (E d)) (c : E d) : Set (E d) :=
  {u | ∀ b ∈ C, ⟪u, b - c⟫ ≤ 0}

/-- `θ_i = ω(N_i ∩ S^{d−1})` (`def:cell` (c), `ssec:definitions`). -/
def theta {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (omega d).real {u | (u : E d) ∈ normalCone C c}

/-- The margin `μ_i = (2 − K_d) θ_i + v_i − 2`, where `v_i = vol(D_i)/κ_{d−1}`
(`def:cell` (d)). -/
def mu {d : ℕ} (C : Finset (E d)) (c : E d) : ℝ :=
  (2 - K d) * theta C c + volume.real (cellPiece C c) / kappa (d - 1) - 2

/-- `c` is a vertex of `conv C` (`thm:local`): it is not a convex combination of the other
centres. -/
def IsVertex {d : ℕ} (C : Finset (E d)) (c : E d) : Prop :=
  c ∉ convexHull ℝ ((C : Set (E d)) \ {c})

/-! ## §2. The four statements -/

namespace Challenge

/-- **`thm:main`, inequality.** Let `d ≥ 5`, and let `C` be the centre set of a packing of
`n ≥ 1` unit balls in `ℝ^d`. Then `vol(conv C + B^d) ≥ 2(n − 1)κ_{d−1} + κ_d`. -/
theorem sausage_inequality {d : ℕ} (hd : 5 ≤ d) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    sausageBound d C.card ≤ volume.real (hullBody C) :=
  sorry -- THE CHALLENGE

/-- **`thm:main`, equality case.** Under the same hypotheses, equality holds if and only if `C`
is a sausage. -/
theorem sausage_equality_iff {d : ℕ} (hd : 5 ≤ d) (C : Finset (E d)) (hC : IsPacking C)
    (hn : C.Nonempty) :
    volume.real (hullBody C) = sausageBound d C.card ↔ IsSausage C :=
  sorry -- THE CHALLENGE

/-- **`thm:local`, first sentence.** Let `d ≥ 5` and `C` the centre set of a packing of unit
balls in `ℝ^d`. Then `μ_i ≥ 0` for every `i`. -/
theorem mu_nonneg {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : 0 ≤ mu C c :=
  sorry -- THE CHALLENGE

/-- **`thm:local`.** Under the same hypotheses `μ_i ≥ 0`; if moreover `c_i` is a vertex of
`conv C` and its Voronoi cell has at least two facets, then `μ_i > 0`. -/
theorem local_inequality {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    0 ≤ mu C c ∧ (IsVertex C c → 2 ≤ numFacetNeighbours C c → 0 < mu C c) :=
  sorry -- THE CHALLENGE

end Challenge

end Standalone
