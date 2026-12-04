import SausageLean.Caps

/-!
# The census classes of `lem:five-norms`: blocks, norm classes, pair cosines

`lem:norm-classes` sorts the vectors of an admissible list `Q` in `ℝ⁵` with `L_Q ∈ [L₁, L₂)` into
three norm classes, `[L₁, L₂)`, `[L₂, L₃)` and `[L₃, 2√2)`, with class radii `ρ = L₂`, `L₃`,
`2√2` (the paper's `r̄`), and `lem:ds` (c) bounds every angle of `E_Q` by the radii of the classes of its two
endpoints: `⟨ŷ, ŷ′⟩ ≤ (ρ² + ρ′² − 4)/(2ρρ′)`. `rem:class-count` fixes three blocks
`(L₁, L₂, L₃)`: `(2, 2.04, 2.20)`, `(2.04, 2.10, 2.20)` and `(2.10, 2.20, 2.40)`.

`censusClass B cnt` is the set of codes the DP row of the block `B` and the class counts `cnt`
must bound: unit codes in `ℝ⁵` with a labelling by norm class of the given counts, every pair
cosine at most the bound of its two classes, and a hole `ζ(E) ≤ t(L₁)`. Every quantity a row
certifies is stated over this set; the passage from an admissible list to it is
`lem:norm-classes` with `lem:ds` (c).
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Census

/-- A census block `(L₁, L₂, L₃)` of `rem:class-count`, with rational thresholds. -/
structure Block where
  L1 : ℚ
  L2 : ℚ
  L3 : ℚ

/-- The block `(2, 2.04, 2.20)`, lists with `6 ≤ k ≤ 11`. -/
def blockW : Block := ⟨2, 51 / 25, 11 / 5⟩

/-- The block `(2.04, 2.10, 2.20)`, lists with `6 ≤ k ≤ 9`. -/
def blockB3a : Block := ⟨51 / 25, 21 / 10, 11 / 5⟩

/-- The block `(2.10, 2.20, 2.40)`, lists with `k = 6`. -/
def blockB3b : Block := ⟨21 / 10, 11 / 5, 12 / 5⟩

/-- The class radii `ρ₀ = L₂`, `ρ₁ = L₃`, `ρ₂ = 2√2` of `lem:norm-classes` (the paper's `r̄`). -/
def Block.rho (B : Block) : Fin 3 → ℝ :=
  ![(B.L2 : ℝ), (B.L3 : ℝ), 2 * Real.sqrt 2]

/-- The pair cosine bound of `lem:ds` (c): `(r̄_i² + r̄_j² − 4)/(2 r̄_i r̄_j)`. -/
def sepCos (r r' : ℝ) : ℝ := (r ^ 2 + r' ^ 2 - 4) / (2 * r * r')

/-- **The census class** of the block `B` and the class counts `cnt`: unit codes in `ℝ⁵` with a
labelling `τ` by norm class having `cnt a` points of class `a`, every pair cosine at most
`sepCos (ρ (τ η)) (ρ (τ η′))`, and `ζ(E) ≤ t(L₁)`. -/
def censusClass (B : Block) (cnt : Fin 3 → ℕ) : Set (Finset (E 5)) :=
  {Ecode | (∀ η ∈ Ecode, ‖η‖ = 1) ∧ ∃ τ : E 5 → Fin 3,
    (∀ a, (Ecode.filter fun η => τ η = a).card = cnt a) ∧
    (∀ η ∈ Ecode, ∀ η' ∈ Ecode, η ≠ η' → ⟪η, η'⟫ ≤ sepCos (B.rho (τ η)) (B.rho (τ η'))) ∧
    zeta Ecode ≤ tHole B.L1}

/-- A code in the class has `cnt 0 + cnt 1 + cnt 2` points. -/
theorem card_of_mem_censusClass {B : Block} {cnt : Fin 3 → ℕ} {Ecode : Finset (E 5)}
    (h : Ecode ∈ censusClass B cnt) : Ecode.card = cnt 0 + cnt 1 + cnt 2 := by
  classical
  obtain ⟨-, τ, hcnt, -, -⟩ := h
  rw [← hcnt 0, ← hcnt 1, ← hcnt 2]
  have hsplit : Ecode.card = ∑ a : Fin 3, (Ecode.filter fun η => τ η = a).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext η
      simp
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro η _ h1 h2
      exact hab (h1.symm.trans h2)
  rw [hsplit, Fin.sum_univ_three]

end Sausage.Census
