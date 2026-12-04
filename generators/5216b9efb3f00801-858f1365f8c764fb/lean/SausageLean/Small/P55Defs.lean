import SausageLean.Kernel
import SausageLean.Small.Layer
import SausageLean.Small.K4Perm

/-!
# The cell `(5,5)` of `lem:small`: layer functionals, rates, and the first-variation statements

A *pass-7c label* is a paper label from pass 7c, pending its formal notice.

The cell `(5,5)` is certified on 4-codes, not 5-codes. For a 5-code `E` at separation `γ₀`,
`4 𝔐(E, 2) ≥ Σ_p Ψ_B(E ∖ e_p)` (`thm:subcode-B`, pass-7c label), so a floor
`Ψ_B ≥ τ` on 4-codes gives `𝔐(E, 2) ≥ (5/4) τ` (`cor:five-from-four`, pass-7c label). This
module holds the definitions every step of that route uses, and the statements of the first
variation of the layers (`lem:layer-box`, pass-7c label) as `Prop`s, so the certificate takes them
as hypotheses (the pattern of `BoxTuple d` for `lem:box-ineq`).

* **Layers** (`eq:layers`, pass-7c label). For a code `E`, `N_x(u)` counts the points within
  angle `x` of `u`, and `G_j(x) = ω{N_x ≥ j}`. The `j`-th order statistic `β_j(u)` (`kthAngle`)
  satisfies `β_j(u) ≤ x ↔ N_x(u) ≥ j` for `1 ≤ j ≤ |E|` (beyond the card `β_j ≡ π`, and the
  equivalence fails at `x = π`), so `G_j(x) = ω{β_j ≤ x}`, and the Stieltjes integrals
  `M_j = ∫_{[0,π/2]} ψ dG_j`, `P_j = ∫ ψ₊ dG_j` with `ψ = 2 − K_d w₂` are `ω`-integrals of
  `ψ(β_j)`, `ψ₊(β_j)` over `{β_j < π/2}` (`Mlay`, `Play`). The boundary `{β_j = π/2}` is null.
* **Functionals.** `Ψ_B = 𝔐 + ⅓M₂ − ⅓P₃` on 4-codes (`PsiB`); `Ξ′` on 3-codes and `Λ` on pairs,
  the two sides of the 3-subcode rule `lem:region3` (pass-7c label) (`Xi2`, `Lam`).
* **Rates.** `eq:layer-rate` with `lem:layer-var` (pass-7c labels): the rate of a functional along
  the Gram path is, per pair, `[(2 − K)Λ^{π/2} + K ∫₀^{π/2} w₂′ Λ(x) dx]/|S⁴|`, with `Λ(x)` a linear
  form in the flat 3-volumes of the parts of the two-cap wall `P_ij ∩ M̃`, a ball of radius `ρ(x)`
  cut by the other points' half-spaces (`lem:walls-inter`, `lem:wall-parts`, pass-7c labels; Csikós
  2001, Theorem 5.1). `rateB` is `Ψ_B`'s rate on a pair of a 4-code, `rateXi` is `Ξ′`'s rate on a
  pair of a 3-code. Both are defined from the wall PARAMETERS `(g, τ_k, τ_l, cos θ)`, which are
  functions of the Gram matrix.
* **Hypotheses.** `TableValid` (a universal rate floor `c`), `LayerBoxPsi` (`lem:layer-box`
  `it:lb-table`: the table form of the box inequality for `Ψ_B`), `XiBox` (`it:lb-box`: the box
  form for `Ξ′`), and `P55Root`, the shape of the certificate's root theorem.
* **The angle floor.** `gramCap`, ONE exact Gram threshold shared by the τ-floor certificate,
  `TableValid`'s `gmin` (`gminP55`) and the leaf check of a corner's angles. (H3) keeps every pair
  off the antipodal end (`one_add_inner_pos_of_GP3`), the well-formedness every rate-table cell
  carries.

All definitions take the code as a `Finset`, so they are invariant under relabelling.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Small.K4

/-! ### Order statistics of the angles to a code (`eq:layers`, pass-7c label) -/

/-- `N_x(u)`: the number of points of the code within angle `x` of `u`. -/
def countWithin {d : ℕ} (Ecode : Finset (E d)) (u : E d) (x : ℝ) : ℕ :=
  (Ecode.filter (fun η => angle u η ≤ x)).card

/-- The angle values `a = ∠(u, η)`, `η ∈ E`, with `N_a(u) ≥ j`. -/
def kthCands {d : ℕ} (Ecode : Finset (E d)) (j : ℕ) (u : E d) : Finset ℝ :=
  (Ecode.image (fun η => angle u η)).filter (fun a => j ≤ countWithin Ecode u a)

/-- **`β_j(u)`, the `j`-th smallest angle from `u` to the code** (counted with multiplicity),
as the least angle value `a` with `N_a(u) ≥ j`; `π` when `j` exceeds the card. Its defining
property is `β_j(u) ≤ x ↔ j ≤ N_x(u)` for `1 ≤ j ≤ |E|`, so `G_j(x) = ω{β_j ≤ x}`. -/
def kthAngle {d : ℕ} (Ecode : Finset (E d)) (j : ℕ) (u : E d) : ℝ :=
  if h : (kthCands Ecode j u).Nonempty then (kthCands Ecode j u).min' h else π

/-! ### The layer functionals -/

/-- `ψ_d(x) = 2 − K_d w₂(x)`, the profile of `𝔐(E, 2) = −M₁(E)` (`eq:Mfun`) on `[0, π/2)`. -/
def psiW (d : ℕ) (x : ℝ) : ℝ := 2 - K d * wKernel d 2 x

/-- The profile of `M_j`: `ψ_d(x)` for `x < π/2`, `0` from `π/2` on. -/
def profM (d : ℕ) (x : ℝ) : ℝ := if x < π / 2 then psiW d x else 0

/-- The profile of `P_j`: `ψ_d(x)₊` for `x < π/2`, `0` from `π/2` on. -/
def profP (d : ℕ) (x : ℝ) : ℝ := if x < π / 2 then max (psiW d x) 0 else 0

/-- **`M_j(E) = ∫_{[0,π/2]} ψ dG_j`** (`eq:layers`, pass-7c label), in order-statistic form
`∫ ψ(β_j) 1[β_j < π/2] dω`, for `1 ≤ j ≤ |E|` (`eq:layers`); beyond the card `β_j ≡ π` and
`M_j = 0` (at `j = 0` it is `M_1`, since `β_0 = β_1`). -/
def Mlay (d : ℕ) (Ecode : Finset (E d)) (j : ℕ) : ℝ :=
  ∫ u, profM d (kthAngle Ecode j (u : E d)) ∂(omega d)

/-- **`P_j(E) = ∫_{[0,π/2]} ψ₊ dG_j`** (`eq:layers`, pass-7c label), in order-statistic form, for
`1 ≤ j ≤ |E|` (`eq:layers`); beyond the card `β_j ≡ π` and `P_j = 0`. -/
def Play (d : ℕ) (Ecode : Finset (E d)) (j : ℕ) : ℝ :=
  ∫ u, profP d (kthAngle Ecode j (u : E d)) ∂(omega d)

/-- **`Ψ_B(E′) = 𝔐(E′, 2) + ⅓M₂(E′) − ⅓P₃(E′)`**, the functional of 4-codes of
`thm:subcode-B` (pass-7c label). -/
def PsiB (d : ℕ) (Ecode : Finset (E d)) : ℝ :=
  Mnear d Ecode 2 + Mlay d Ecode 2 / 3 - Play d Ecode 3 / 3

/-- `x₋`, the first zero of `ψ_d`: `cos x₋ = (K_d/2)^{1/d}` (`x₋ = 28.13°` at `d = 5`, on the
`sec` branch of `w₂`, so `K_d w₂(x₋) = 2`). -/
def xMinus (d : ℕ) : ℝ := Real.arccos ((K d / 2) ^ ((1 : ℝ) / d))

/-- The window terms of `Ξ′` at the top-layer angle `β` of a 3-code: the integrand of
`(3/2)P̂_lo − (3/4)C_hi`, with `P̂_lo = (2 − K)G(π/2) + K∫₀^{x₋} w₂′ G dx` and
`C_hi = K∫_{π/2−x₋}^{π/2} |w₂′| G dx` for the top layer `G(x) = ω{β ≤ x}`. The two `x`-integrals
are evaluated: `K∫₀^{x₋} w₂′ 1[β ≤ x] dx = ψ(β) 1[β ≤ x₋]` and, for `β < π/2`,
`K∫_{π/2−x₋}^{π/2} |w₂′| 1[β ≤ x] dx = K w₂(max(β, π/2 − x₋)) − K`. -/
def profXiWin (d : ℕ) (β : ℝ) : ℝ :=
  if β < π / 2 then
    3 / 2 * ((2 - K d) + (if β ≤ xMinus d then psiW d β else 0)) -
      3 / 4 * (K d * wKernel d 2 (max β (π / 2 - xMinus d)) - K d)
  else 0

/-- **`Ξ′(T) = ⅔M₂ + ⅓M₃ − P₃ + (3/2)P̂_lo − (3/4)C_hi`**, the 3-code side of the region rule
`lem:region3` (pass-7c label), form (C₃.2). -/
def Xi2 (d : ℕ) (T : Finset (E d)) : ℝ :=
  2 / 3 * Mlay d T 2 + Mlay d T 3 / 3 - Play d T 3 +
    ∫ u, profXiWin d (kthAngle T 3 (u : E d)) ∂(omega d)

/-- **`Λ(γ) = (2 − K)ℓ(π/2, γ) + K∫₀^{x₋} w₂′ ℓ(x, γ) dx`**, the pair side of `lem:region3`
(pass-7c label), `ℓ` the lens of a pair at angle `γ`. -/
def Lam (d : ℕ) (γ : ℝ) : ℝ :=
  (2 - K d) * lens d (π / 2) γ +
    K d * ∫ x in (0 : ℝ)..(xMinus d), deriv (wKernel d 2) x * lens d x γ

/-- **(H3)**: every three of the points are linearly independent. -/
def GP3 {d k : ℕ} (X : Fin k → E d) : Prop :=
  ∀ a b c : Fin k, a < b → b < c → LinearIndependent ℝ ![X a, X b, X c]

/-- Unit vectors that are not antipodal have `0 < 1 + ⟨a, b⟩`. -/
theorem one_add_inner_pos {d : ℕ} {a b : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) :
    0 < 1 + ⟪a, b⟫ := by
  have hle : -1 ≤ ⟪a, b⟫ := by
    have h := abs_real_inner_le_norm a b
    rw [ha, hb, one_mul] at h
    exact (abs_le.1 h).1
  rcases hle.lt_or_eq with hlt | heq
  · linarith
  · refine absurd ?_ hab
    have h2 : ‖a + b‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, ha, hb, ← heq]
      ring
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- Three linearly independent unit vectors are pairwise non-antipodal: `0 < 1 + g` on each
pair. -/
theorem one_add_inner_pos_of_li {d : ℕ} {a b c : E d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (h : LinearIndependent ℝ ![a, b, c]) :
    0 < 1 + ⟪a, b⟫ ∧ 0 < 1 + ⟪a, c⟫ ∧ 0 < 1 + ⟪b, c⟫ := by
  have hz := Fintype.linearIndependent_iff.1 h
  refine ⟨one_add_inner_pos ha hb fun hs => ?_, one_add_inner_pos ha hc fun hs => ?_,
    one_add_inner_pos hb hc fun hs => ?_⟩
  · have := hz ![1, 1, 0] (by simp [Fin.sum_univ_three, hs]) 0
    simp at this
  · have := hz ![1, 0, 1] (by simp [Fin.sum_univ_three, hs]) 0
    simp at this
  · have := hz ![0, 1, 1] (by simp [Fin.sum_univ_three, hs]) 1
    simp at this

/-! ### Pair and triple indexing -/

/-- The smaller of the two indices outside pair `q` (pairs in the order of `pairI`/`pairJ`). -/
def pairK (q : Fin 6) : Fin 4 :=
  match q.val with
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | _ => 0

/-- The larger of the two indices outside pair `q`. -/
def pairL (q : Fin 6) : Fin 4 :=
  match q.val with
  | 0 => 3
  | 1 => 3
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | _ => 1

/-- The four indices of a pair and its complement are `0, 1, 2, 3`, each once. -/
theorem pair_complement (q : Fin 6) :
    ({pairI q, pairJ q, pairK q, pairL q} : Finset (Fin 4)) = Finset.univ ∧
      pairI q < pairJ q ∧ pairK q < pairL q := by
  revert q; decide

/-- The first point of pair `q` of a 3-code: pairs `(0,1), (0,2), (1,2)`. -/
def tri1 (q : Fin 3) : Fin 3 :=
  match q.val with
  | 0 => 0
  | 1 => 0
  | _ => 1

/-- The second point of pair `q` of a 3-code. -/
def tri2 (q : Fin 3) : Fin 3 :=
  match q.val with
  | 0 => 1
  | 1 => 2
  | _ => 2

/-- The point outside pair `q` of a 3-code. -/
def tri3 (q : Fin 3) : Fin 3 :=
  match q.val with
  | 0 => 2
  | 1 => 1
  | _ => 0

/-- The three indices of a 3-code pair and its complement are `0, 1, 2`, each once. -/
theorem tri_complement (q : Fin 3) :
    ({tri1 q, tri2 q, tri3 q} : Finset (Fin 3)) = Finset.univ ∧ tri1 q < tri2 q := by
  revert q; decide

/-- **(H3) keeps every pair of a unit 4-code off the antipodal end**, `0 < 1 + g`: the
well-formedness every parameter cell of the rate table must carry (the wall formulas divide by
`1 + g`, and Lean's `x/0 = 0` turns the empty wall at `g = −1` into a full one). -/
theorem one_add_inner_pos_of_GP3 {X : Fin 4 → E 5} (hX : ∀ i, ‖X i‖ = 1) (h : GP3 X)
    (q : Fin 6) : 0 < 1 + ⟪X (pairI q), X (pairJ q)⟫ := by
  have h012 := one_add_inner_pos_of_li (hX 0) (hX 1) (hX 2) (h 0 1 2 (by decide) (by decide))
  have h013 := one_add_inner_pos_of_li (hX 0) (hX 1) (hX 3) (h 0 1 3 (by decide) (by decide))
  have h023 := one_add_inner_pos_of_li (hX 0) (hX 2) (hX 3) (h 0 2 3 (by decide) (by decide))
  fin_cases q
  · exact h012.1
  · exact h012.2.1
  · exact h013.2.1
  · exact h012.2.2
  · exact h013.2.2
  · exact h023.2.2

/-- **(H3) keeps every pair of a unit 3-code off the antipodal end**, `0 < 1 + g`. -/
theorem one_add_inner_pos_of_GP3_three {X : Fin 3 → E 5} (hX : ∀ i, ‖X i‖ = 1) (h : GP3 X)
    (q : Fin 3) : 0 < 1 + ⟪X (tri1 q), X (tri2 q)⟫ := by
  have h012 := one_add_inner_pos_of_li (hX 0) (hX 1) (hX 2) (h 0 1 2 (by decide) (by decide))
  fin_cases q
  · exact h012.1
  · exact h012.2.1
  · exact h012.2.2

/-! ### The angle floor of the certificate -/

/-- **The `(5,5)` certificate's angle floor, as ONE exact Gram threshold** `q = 3/4 + 2⁻²²`
(`= 0.7500002384…`). Three objects use this single number: the τ-floor certificate
(`lem:tau-floor`, pass-7c label) at `C = q`; `TableValid` at
`gmin = arccos q` (`gminP55`); and the leaf check of a corner's angles, which tests every Gram
entry `≤ q` exactly. The traced table used `C = cos 41.4096° = 0.750000255`, and the raised corners
cap their Gram entries at `3/4`, so `q ∈ [3/4, 0.750000255]` matches the trace. The generator must
round each shipped corner so that its exact Gram entries stay `≤ q`: a margin of `2.4·10⁻⁷` above
`3/4`. -/
def gramCap : ℚ := 3 / 4 + 1 / 2 ^ 22

/-- `gmin = arccos q`, the angle floor of `TableValid` for the shipped table. -/
def gminP55 : ℝ := Real.arccos (gramCap : ℝ)

/-- The floor is at most `γ₀`, so every pair of the cell's class (angles `≥ γ₀`) clears it. -/
theorem gminP55_le_gamma0 : gminP55 ≤ gamma0 :=
  Real.arccos_le_arccos (by unfold gramCap; push_cast; norm_num)

/-! ### The wall parameters (`lem:wall-parts`, pass-7c label) at `d = 5` -/

/-- `c_m² = (1 − g² − g_im² − g_jm² + 2g g_im g_jm)/(1 − g²)`, the squared distance from
`e_m` to `span(e_i, e_j)`, `g = ⟨e_i, e_j⟩` (here `a = e_i`, `b = e_j`, `m = e_m`). -/
def wallC2 (a b m : E 5) : ℝ :=
  (1 - ⟪a, b⟫ ^ 2 - ⟪a, m⟫ ^ 2 - ⟪b, m⟫ ^ 2 + 2 * ⟪a, b⟫ * ⟪a, m⟫ * ⟪b, m⟫) / (1 - ⟪a, b⟫ ^ 2)

/-- `τ_m = (1 − (g_im + g_jm)/(1 + g))/c_m`: the cut of the `m`-th cap on the wall
`P_ij(x) ∩ M̃` is the half-space `⟨w, n_m⟩ ≥ τ_m cos x` of the wall's ball. Junk where
`c_m = 0`, which (H3) excludes. -/
def wallTau (a b m : E 5) : ℝ :=
  (1 - (⟪a, m⟫ + ⟪b, m⟫) / (1 + ⟪a, b⟫)) / Real.sqrt (wallC2 a b m)

/-- `cos θ = ⟨n_m, n_{m′}⟩ = (g_{mm′} − π_{mm′})/(c_m c_{m′})`, the cosine of the angle between
the two cuts' normals, with
`π_{mm′} = [g_im g_im′ + g_jm g_jm′ − g(g_im g_jm′ + g_jm g_im′)]/(1 − g²)` the inner product
of the projections of `e_m`, `e_{m′}` on `span(e_i, e_j)`. -/
def wallCos (a b m m' : E 5) : ℝ :=
  (⟪m, m'⟫ - (⟪a, m⟫ * ⟪a, m'⟫ + ⟪b, m⟫ * ⟪b, m'⟫ -
      ⟪a, b⟫ * (⟪a, m⟫ * ⟪b, m'⟫ + ⟪b, m⟫ * ⟪a, m'⟫)) / (1 - ⟪a, b⟫ ^ 2)) /
    (Real.sqrt (wallC2 a b m) * Real.sqrt (wallC2 a b m'))

/-- `ρ(x) = √(1 − 2cos²x/(1 + g))`, the radius of the wall's ball `P_ij(x) ∩ M̃`
(`0` where the wall is empty). -/
def wallRho (g x : ℝ) : ℝ := Real.sqrt (1 - 2 * Real.cos x ^ 2 / (1 + g))

/-! ### The flat parts of the wall in `ℝ³` -/

/-- `vol = vol₃(B_ρ)`. -/
def vol3 (ρ : ℝ) : ℝ := (volume (closedBall (0 : E 3) ρ)).toReal

/-- `cap = vol₃(B_ρ ∩ {w₀ ≥ t})`. -/
def cap3 (ρ t : ℝ) : ℝ := (volume (closedBall (0 : E 3) ρ ∩ {w | t ≤ w 0})).toReal

/-- `V² = vol₃(B_ρ ∩ H_k ∩ H_l)`, `H_k = {w₀ ≥ t_k}`, `H_l = {cos θ w₀ + sin θ w₁ ≥ t_l}`: the
part of the wall inside both cuts. -/
def v2part (ρ tk tl θ : ℝ) : ℝ :=
  (volume (closedBall (0 : E 3) ρ ∩ {w | tk ≤ w 0} ∩
    {w | tl ≤ Real.cos θ * w 0 + Real.sin θ * w 1})).toReal

/-! ### The rates (`eq:layer-rate`, pass-7c label) -/

/-- **The rate of a kernel**: `[(2 − K)Λ^{π/2} + K∫₀^{π/2} w₂′(x) Λ(x) dx]/|S⁴|` at `d = 5`,
`|S⁴| = 5κ₅`. -/
def rateOf (lamEnd : ℝ) (lam : ℝ → ℝ) : ℝ :=
  ((2 - K 5) * lamEnd + K 5 * ∫ x in (0 : ℝ)..(π / 2), deriv (wKernel 5 2) x * lam x) /
    (5 * kappa 5)

/-- **`Ψ_B`'s kernel** on a pair of a 4-code at `x`, as a linear form in `(vol, A, V²)`,
`A = cap_k + cap_l`, `V⁰ = vol − A + V²`, `V¹ = A − 2V²`: `−(4/3)V⁰ + ⅓V¹` on the band
`(x₋, π/2 − x₋)` where `ψ < 0`, `−(4/3)V⁰ + ⅔V¹ − ⅓V²` elsewhere and at `π/2`. -/
def kernPsiB (x vol A V2 : ℝ) : ℝ :=
  if xMinus 5 < x ∧ x < π / 2 - xMinus 5 then -(4 / 3) * (vol - A + V2) + (A - 2 * V2) / 3
  else -(4 / 3) * (vol - A + V2) + 2 / 3 * (A - 2 * V2) - V2 / 3

/-- `Ψ_B`'s per-pair rate at the wall parameters `(g, τ_k, τ_l, cos θ)`: the parts at `x` are
those of `B_ρ(x)` cut at `t_m = τ_m cos x`. The end term `Λ^{π/2}` is the kernel at `x = π/2`
(`ρ = 1`, `t = 0`), the limit `x ↑ π/2` of the parts. -/
def rateParB (g τk τl cθ : ℝ) : ℝ :=
  let lam : ℝ → ℝ := fun x =>
    kernPsiB x (vol3 (wallRho g x))
      (cap3 (wallRho g x) (τk * Real.cos x) + cap3 (wallRho g x) (τl * Real.cos x))
      (v2part (wallRho g x) (τk * Real.cos x) (τl * Real.cos x) (Real.arccos cθ))
  rateOf (lam (π / 2)) lam

/-- **`R^Ψ_q`, `Ψ_B`'s rate on pair `q` of the 4-code `X`** (`eq:layer-rate`,
pass-7c label), from the Gram entries of `X` through the wall parameters. -/
def rateB (X : Fin 4 → E 5) (q : Fin 6) : ℝ :=
  rateParB ⟪X (pairI q), X (pairJ q)⟫
    (wallTau (X (pairI q)) (X (pairJ q)) (X (pairK q)))
    (wallTau (X (pairI q)) (X (pairJ q)) (X (pairL q)))
    (wallCos (X (pairI q)) (X (pairJ q)) (X (pairK q)) (X (pairL q)))

/-- **`Ξ′`'s kernel** on a pair of a 3-code at `x`, one cut (`V⁰ = vol − cap`, `V¹ = cap`,
`V² = 0`): `−⅔vol + ½cap` on `[0, x₋]`, `−⅔vol + cap` on the band, `−⅔vol + (5/4)cap` on
`[π/2 − x₋, π/2)`. The end term at `π/2` is `−⅔vol + ½cap` (`kernXiEnd`), not the upper-window
form. -/
def kernXi (x vol cap : ℝ) : ℝ :=
  if x ≤ xMinus 5 then -(2 / 3) * vol + cap / 2
  else if x < π / 2 - xMinus 5 then -(2 / 3) * vol + cap
  else -(2 / 3) * vol + 5 / 4 * cap

/-- `Ξ′`'s end kernel at `π/2`. -/
def kernXiEnd (vol cap : ℝ) : ℝ := -(2 / 3) * vol + cap / 2

/-- `Ξ′`'s per-pair rate at the wall parameters `(g, τ)`. -/
def rateParXi (g τ : ℝ) : ℝ :=
  rateOf (kernXiEnd (vol3 1) (cap3 1 0))
    (fun x => kernXi x (vol3 (wallRho g x)) (cap3 (wallRho g x) (τ * Real.cos x)))

/-- **`R^{Ξ′}_q`, `Ξ′`'s rate on pair `q` of the 3-code `X`** (`eq:layer-rate`,
pass-7c label). -/
def rateXi (X : Fin 3 → E 5) (q : Fin 3) : ℝ :=
  rateParXi ⟪X (tri1 q), X (tri2 q)⟫ (wallTau (X (tri1 q)) (X (tri2 q)) (X (tri3 q)))

/-! ### The first variation as hypotheses (`lem:layer-box`, pass-7c label) -/

/-- **A universal rate floor**: `c(γ_q) ≤ R^Ψ_q` on every pair of every unit (H3) 4-code with all
six angles `≥ gmin`. The table certificate proves this for the shipped table. -/
def TableValid (gmin : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ X : Fin 4 → E 5, (∀ i, ‖X i‖ = 1) → GP3 X → (∀ i j, i ≠ j → gmin ≤ angle (X i) (X j)) →
    ∀ q, c (angle (X (pairI q)) (X (pairJ q))) ≤ rateB X q

/-- **`lem:layer-box` `it:lb-table` (pass-7c label), the table form of the box inequality for
`Ψ_B`**: for a measurable, bounded-below rate floor `c` valid at angle floor `gmin`, a unit (H3)
4-code `f` with all angles `≥ gmin`, and a unit 4-code `e` with `⟨e_i, e_j⟩ ≤ ⟨f_i, f_j⟩`,
`Ψ_B(e) ≥ Ψ_B(f) − Σ_q ∫_{γ^f_q}^{γ^e_q} max(0, −c)`. Every configuration on the Gram path from
`f` to `e` has angles between `f`'s and `e`'s, hence `≥ gmin`, so a floor valid only above
`gmin` suffices. `Measurable c` and `BddBelow` make the charge an honest integral: without them a
`c` with a non-integrable singularity would have charge `0`, and the statement would be false. -/
def LayerBoxPsi (gmin : ℝ) (c : ℝ → ℝ) : Prop :=
  Measurable c → BddBelow (Set.range c) → TableValid gmin c →
  ∀ e f : Fin 4 → E 5, (∀ i, ‖e i‖ = 1) → (∀ i, ‖f i‖ = 1) → Function.Injective e → GP3 f →
    (∀ i j, i ≠ j → gmin ≤ angle (f i) (f j)) → (∀ i j, i < j → ⟪e i, e j⟫ ≤ ⟪f i, f j⟫) →
    PsiB 5 (Finset.univ.image f) -
        ∑ q : Fin 6, ∫ γ in angle (f (pairI q)) (f (pairJ q))..angle (e (pairI q)) (e (pairJ q)),
          max 0 (-c γ) ≤
      PsiB 5 (Finset.univ.image e)

/-- **`lem:layer-box` `it:lb-box` (pass-7c label), the box form for `Ξ′` on 3-codes**: if `r q`
is below `R^{Ξ′}_q` on every unit (H3) 3-code whose Gram entries lie between `e`'s and `f`'s,
then `Ξ′(e) ≥ Ξ′(f) − Σ_q (γ^e_q − γ^f_q) max(0, −r q)`. -/
def XiBox : Prop :=
  ∀ (e f : Fin 3 → E 5) (r : Fin 3 → ℝ), (∀ i, ‖e i‖ = 1) → (∀ i, ‖f i‖ = 1) →
    Function.Injective e → GP3 f → (∀ i j, i < j → ⟪e i, e j⟫ ≤ ⟪f i, f j⟫) →
    (∀ X : Fin 3 → E 5, (∀ i, ‖X i‖ = 1) → GP3 X →
      (∀ i j, i < j → ⟪e i, e j⟫ ≤ ⟪X i, X j⟫ ∧ ⟪X i, X j⟫ ≤ ⟪f i, f j⟫) →
      ∀ q, r q ≤ rateXi X q) →
    Xi2 5 (Finset.univ.image f) -
        ∑ q : Fin 3, (angle (e (tri1 q)) (e (tri2 q)) - angle (f (tri1 q)) (f (tri2 q))) *
          max 0 (-r q) ≤
      Xi2 5 (Finset.univ.image e)

/-- **The root statement of the `(5,5)` certificate**, the shape the generator's root theorem
must have (the pattern of `K4Root`): given `lem:layer-box` (both items, every table), every unit
4-tuple whose six angles lie in the root box `[lo, hi] / 2^p` has `Ψ_B ≥ tau / 2^p`. The table's
validity (`TableValid`) is not a hypothesis: the table certificate discharges it inside the
tree. -/
def P55Root (p : ℕ) (lo hi tau : Int) : Prop :=
  (∀ gmin c, LayerBoxPsi gmin c) → XiBox →
    ∀ e : Fin 4 → E 5, (∀ i, ‖e i‖ = 1) →
      (∀ i j, i ≠ j → (lo : ℝ) / 2 ^ p ≤ angle (e i) (e j) ∧ angle (e i) (e j) ≤ (hi : ℝ) / 2 ^ p) →
      (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image e)

end Sausage.Small.P55
