import Mathlib

/-!
# The canonical labelling of a 4-tuple

The six-angle box tree of `rem:box-ineq` covers only the CANONICAL angle vectors: pair `(0,1)` is a
closest pair, and pair `(0,2)` is closest among the four pairs `(0,2), (0,3), (1,2), (1,3)` that
the stabiliser `{id, (0 1), (2 3), (0 1)(2 3)}` of `{0, 1}` permutes. Every 4-tuple has a
canonical relabelling (`exists_canonical_perm`), and relabelling does not change the code
`{e_0, …, e_3}`, so a statement about codes needs only the canonical tuples.

Pairs: `q : Fin 6` is `(pairI q, pairJ q)`, in the order `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`.
-/

namespace Sausage.Small.K4

/-- The first point of pair `q`. -/
def pairI (q : Fin 6) : Fin 4 :=
  match q.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | _ => 2

/-- The second point of pair `q`. -/
def pairJ (q : Fin 6) : Fin 4 :=
  match q.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | _ => 3

/-- The canonical region: `γ₀₁ ≤ γ_q` for every pair `q`, and `γ₀₂ ≤ γ₀₃, γ₁₂, γ₁₃`. -/
def Canonical (γ : Fin 6 → ℝ) : Prop :=
  (∀ q, γ 0 ≤ γ q) ∧ γ 1 ≤ γ 2 ∧ γ 1 ≤ γ 3 ∧ γ 1 ≤ γ 4

/-- **Every symmetric matrix of pair values has a canonical relabelling.** -/
theorem exists_canonical_perm_of_symm (A : Fin 4 → Fin 4 → ℝ) (hA : ∀ i j, A i j = A j i) :
    ∃ σ : Equiv.Perm (Fin 4), Canonical (fun q => A (σ (pairI q)) (σ (pairJ q))) := by
  classical
  -- First stage: minimise the value of pair `(0,1)`.
  obtain ⟨σ₁, hσ₁⟩ := Finite.exists_min (fun τ : Equiv.Perm (Fin 4) => A (τ 0) (τ 1))
  -- Second stage: among the first-stage minimisers, minimise the value of pair `(0,2)`.
  obtain ⟨σ, hσS, hσ⟩ := Finset.exists_min_image
    (Finset.univ.filter fun τ : Equiv.Perm (Fin 4) => A (τ 0) (τ 1) = A (σ₁ 0) (σ₁ 1))
    (fun τ => A (τ 0) (τ 2)) ⟨σ₁, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσS hσ
  -- Minimality, read off at a relabelling `τ` through the values `τ 0, τ 1, τ 2`.
  have h1 : ∀ (τ : Equiv.Perm (Fin 4)) (i j : Fin 4), τ 0 = i → τ 1 = j →
      A (σ 0) (σ 1) ≤ A (σ i) (σ j) := by
    rintro τ i j rfl rfl
    exact hσS ▸ hσ₁ (σ * τ)
  have h2 : ∀ (τ : Equiv.Perm (Fin 4)) (i j k : Fin 4), τ 0 = i → τ 1 = j → τ 2 = k →
      A (σ i) (σ j) = A (σ 0) (σ 1) → A (σ 0) (σ 2) ≤ A (σ i) (σ k) := by
    rintro τ i j k rfl rfl rfl hτ
    exact hσ (σ * τ) (hτ.trans hσS)
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro q
    fin_cases q
    · exact le_rfl
    · exact h1 (Equiv.swap 1 2) 0 2 (by decide) (by decide)
    · exact h1 (Equiv.swap 1 3) 0 3 (by decide) (by decide)
    · exact h1 (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 (by decide) (by decide)
    · exact h1 (Equiv.swap 0 1 * Equiv.swap 1 3) 1 3 (by decide) (by decide)
    · exact h1 (Equiv.swap 0 2 * Equiv.swap 1 3) 2 3 (by decide) (by decide)
  · exact h2 (Equiv.swap 2 3) 0 1 3 (by decide) (by decide) (by decide) rfl
  · exact h2 (Equiv.swap 0 1) 1 0 2 (by decide) (by decide) (by decide) (hA _ _)
  · exact h2 (Equiv.swap 0 1 * Equiv.swap 2 3) 1 0 3 (by decide) (by decide) (by decide)
      (hA _ _)

section Angles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The six pair angles of a 4-tuple. -/
noncomputable def angles (e : Fin 4 → V) : Fin 6 → ℝ :=
  fun q => InnerProductGeometry.angle (e (pairI q)) (e (pairJ q))

/-- **Every 4-tuple has a canonical relabelling.** -/
theorem exists_canonical_perm (e : Fin 4 → V) :
    ∃ σ : Equiv.Perm (Fin 4), Canonical (angles (e ∘ σ)) :=
  exists_canonical_perm_of_symm (fun i j => InnerProductGeometry.angle (e i) (e j))
    (fun i j => InnerProductGeometry.angle_comm (e i) (e j))

end Angles

end Sausage.Small.K4
