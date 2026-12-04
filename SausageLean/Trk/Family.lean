import SausageLean.Trk.Kernel
import SausageLean.Trk.Circum

/-!
# The innermost family `(ℓ, g)` and the scale-free `G` (`ssec:d5`)

The real-number objects the certificate is about (trkcert §2.1, tcread §2): Gram entries
`g : Fin 6 → ℝ` of the four foot directions in pair order `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`
(`gOf`, diagonal `1`); the floors `aR ℓ k = √(r_k² − ℓ²)`; the sequentially minimal radii
`tmin` (`t₀ = a₀`, `t_k = max(a_k, max_{i<k} t_i / g_ik)`); caps `τ` and the capped radii
`tcap`; `Mfam ℓ g τ i j = t'_i t'_j g_ij`; the quadratic form `qR M β = βᵀMβ`; the parameter
simplex `T3 = {1 ≥ x₀ ≥ x₁ ≥ x₂ ≥ 0}` (Kuhn coordinates, volume `1/6`) with barycentric
`bary x = (1 − x₀, x₀ − x₁, x₁ − x₂, x₂)`; `GR ℓ M = 6 ∫_{T3} h_ℓ(qR M (bary x)) dx = E_β[h_ℓ(βᵀMβ)]`;
and `CertOK ℓ g`, the bare certificate predicate (vacuous: what a certified leaf says about a
parameter point is `CertOK'`, in `Leaf.lean`). Lane `leantrk`, 2026-10-07.
-/

open Set MeasureTheory

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

/-- The pair index of `(i, j)` (`i ≠ j`) in the order `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`;
junk `0` on the diagonal. -/
def pidxF : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- The Gram entry of the pair `(i, j)`; `1` on the diagonal. -/
def gOf (g : Fin 6 → ℝ) (i j : Fin 4) : ℝ := if i = j then 1 else g (pidxF i j)

theorem gOf_symm (g : Fin 6 → ℝ) (i j : Fin 4) : gOf g i j = gOf g j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem gOf_self (g : Fin 6 → ℝ) (i : Fin 4) : gOf g i i = 1 := by simp [gOf]

/-- `a_k(ℓ) = √(r_k² − ℓ²)`. -/
def aR (ℓ : ℝ) (k : Fin 4) : ℝ := Real.sqrt (rk2 k - ℓ ^ 2)

/-- The sequentially minimal radii (tkread §4.2): `t₀ = a₀`, `t_k = max(a_k, max_{i<k} t_i/g_ik)`. -/
def tmin0 (ℓ : ℝ) : ℝ := aR ℓ 0

def tmin1 (ℓ : ℝ) (g : Fin 6 → ℝ) : ℝ := max (aR ℓ 1) (tmin0 ℓ / gOf g 0 1)

def tmin2 (ℓ : ℝ) (g : Fin 6 → ℝ) : ℝ :=
  max (aR ℓ 2) (max (tmin0 ℓ / gOf g 0 2) (tmin1 ℓ g / gOf g 1 2))

def tmin3 (ℓ : ℝ) (g : Fin 6 → ℝ) : ℝ :=
  max (aR ℓ 3) (max (tmin0 ℓ / gOf g 0 3) (max (tmin1 ℓ g / gOf g 1 3) (tmin2 ℓ g / gOf g 2 3)))

def tmin (ℓ : ℝ) (g : Fin 6 → ℝ) : Fin 4 → ℝ := ![tmin0 ℓ, tmin1 ℓ g, tmin2 ℓ g, tmin3 ℓ g]

/-- The capped radii: `min (t k) c` where a cap `some c` is given, `t k` otherwise. -/
def tcap (τ : Fin 4 → Option ℝ) (t : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  match τ k with
  | none => t k
  | some c => min (t k) c

theorem tcap_le (τ : Fin 4 → Option ℝ) (t : Fin 4 → ℝ) (k : Fin 4) : tcap τ t k ≤ t k := by
  unfold tcap; cases τ k <;> simp

/-- `M_ij = t'_i t'_j g_ij` with the capped innermost radii. -/
def Mfam (ℓ : ℝ) (g : Fin 6 → ℝ) (τ : Fin 4 → Option ℝ) (i j : Fin 4) : ℝ :=
  tcap τ (tmin ℓ g) i * tcap τ (tmin ℓ g) j * gOf g i j

/-- The quadratic form `βᵀ M β`. -/
def qR (M : Fin 4 → Fin 4 → ℝ) (β : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, β i * β j * M i j

/-- Barycentric coordinates from Kuhn coordinates: `(1 − x₀, x₀ − x₁, x₁ − x₂, x₂)`. -/
def bary (x : Fin 3 → ℝ) : Fin 4 → ℝ := ![1 - x 0, x 0 - x 1, x 1 - x 2, x 2]

/-- The parameter simplex `{1 ≥ x₀ ≥ x₁ ≥ x₂ ≥ 0}` in Kuhn coordinates (volume `1/6`). -/
def T3 : Set (Fin 3 → ℝ) := {x | 0 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1}

/-- The barycentric simplex `{β ≥ 0, Σβ = 1}`. -/
def Δ4 : Set (Fin 4 → ℝ) := {β | (∀ i, 0 ≤ β i) ∧ ∑ i, β i = 1}

theorem sum_bary (x : Fin 3 → ℝ) : ∑ i, bary x i = 1 := by
  simp [bary, Fin.sum_univ_four]

theorem bary_mem_Δ4 {x : Fin 3 → ℝ} (hx : x ∈ T3) : bary x ∈ Δ4 := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  refine ⟨fun i => ?_, sum_bary x⟩
  fin_cases i <;> simp [bary] <;> linarith

/-- `G(ℓ, M) = E_β[h_ℓ(βᵀMβ)]`, `β` uniform on the 3-simplex (trkcert §2.1). -/
def GR (ℓ : ℝ) (M : Fin 4 → Fin 4 → ℝ) : ℝ := 6 * ∫ x in T3, hK ℓ (qR M (bary x))

/-- The `3×3` principal Gram minor `1 + 2abc − a² − b² − c²` of the triple `(i, j, k)`. -/
def minor3 (g : Fin 6 → ℝ) (i j k : Fin 4) : ℝ :=
  1 + 2 * gOf g i j * gOf g i k * gOf g j k - gOf g i j ^ 2 - gOf g i k ^ 2 - gOf g j k ^ 2

/-- The parameter domain of the certificate: `ℓ ∈ [1, 1.134]`, `g ∈ [0, 1]⁶`. -/
def InDomain (ℓ : ℝ) (g : Fin 6 → ℝ) : Prop :=
  1 ≤ ℓ ∧ ℓ ≤ 1134 / 1000 ∧ ∀ k, 0 ≤ g k ∧ g k ≤ 1

/-- **The bare certificate predicate**: either the point is Gram-infeasible (a negative principal
`3×3` minor), or for some caps `τ` the scale-free `G` is positive and the capped far face clears
`ρ₀`. It is VACUOUS: the clearance at `e_k` gives only `t'_k² ≥ ρ₀²` (`qR M (e_k) = t'_k²`), not
`t'_k > 0`, and the constant negative cap `τ ≡ some (−2)` witnesses it at every `g ≥ 0`
(`Simplex.aux_sx_certOK_negCap`). It is off the proof path (its other use, the conclusion of
`Enclosure4.leaf_certOK`, has no consumer). What a certified leaf says about a parameter point
is `CertOK'` (`Leaf.lean`), which adds the cap-positivity clause `∀ k c, τ k = some c → 0 < c`.
-/
def CertOK (ℓ : ℝ) (g : Fin 6 → ℝ) : Prop :=
  (∃ i j k : Fin 4, i < j ∧ j < k ∧ minor3 g i j k < 0) ∨
  ∃ τ : Fin 4 → Option ℝ, 0 < GR ℓ (Mfam ℓ g τ) ∧ ∀ β ∈ Δ4, rho0sq ℓ ≤ qR (Mfam ℓ g τ) β

/-- The pair of a pair index: `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`. -/
def pairOf : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem pidxF_pairOf (p : Fin 6) : pidxF (pairOf p).1 (pairOf p).2 = p := by
  fin_cases p <;> rfl

theorem pairOf_pidxF {i j : Fin 4} (hij : i ≠ j) :
    pairOf (pidxF i j) = (i, j) ∨ pairOf (pidxF i j) = (j, i) := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact Or.inl rfl | exact Or.inr rfl

/-- The six Gram entries of a family of vectors, in pair order. -/
def gram6 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u : Fin 4 → W) :
    Fin 6 → ℝ := fun p => ⟪u (pairOf p).1, u (pairOf p).2⟫

/-- For unit vectors, `gOf (gram6 u) i j = ⟪u i, u j⟫`. -/
theorem gOf_gram6 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {u : Fin 4 → W}
    (hu : ∀ k, ‖u k‖ = 1) (i j : Fin 4) : gOf (gram6 u) i j = ⟪u i, u j⟫ := by
  by_cases hij : i = j
  · subst hij; rw [gOf_self, real_inner_self_eq_norm_sq, hu, one_pow]
  · unfold gOf gram6
    rw [if_neg hij]
    rcases pairOf_pidxF hij with h | h <;> rw [h]
    exact real_inner_comm _ _

/-- The Gram matrix of a family of vectors. -/
def gramOf {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (w : Fin 4 → W)
    (i j : Fin 4) : ℝ := ⟪w i, w j⟫

/-- `‖Σ β_k w_k‖² = βᵀ (Gram w) β`. -/
theorem norm_sum_smul_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : Fin 4 → W) (β : Fin 4 → ℝ) : ‖∑ k, β k • w k‖ ^ 2 = qR (gramOf w) β := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  unfold qR gramOf
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Sausage.Trk
