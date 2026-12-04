import SausageLean.Trk.Enclosure3

/-!
# Enclosure, part 4: the leaf verdict (`lem:d5-cert`; `Cert/TrkLeaf.lean`
`clearance`, `leafFinal`; `Trk/Leaf.lean` `LeafCert.Holds`)

For a leaf `L` with `L.Holds`, `L.st = 1`, and a parameter point `(ℓ, g)` of its box (`ℓ ≥ 1`,
`g ∈ (0,1]⁶`), with `S` its setup and `M' = MofS ℓ g S = Mfam ℓ g (leafCaps L)`:
* **`G > 0`**: the chunks `chunkCells n i`, `i < numChunks n`, flatten to `cellsOf n`
  (`chunkCells_flatten`), whose dereferencing is `kuhnCells n` (`derefCells_eq`); by
  `chunkCheck_sound` the chunk sums give
  `(Σ_i Sb_i)/2⁴⁸ · vol ≤ Σ_{cells} ∫_cell h_ℓ(qR M' (bary x)) = ∫_{T3} h_ℓ(qR M' (bary x))`
  (`integral_T3_eq_sum_cells`; integrability: `hK` continuous on `(0, ∞)` and `qR M' (bary x) ≥`
  the positive `Qb` bound on every cell, or directly `≥ tmin₀² > 0`), and `leafFinal`'s
  `lb = ⌊Σ Sb / C⌋ > 0` with `C = n³` gives `GR ℓ M' = 6 ∫_{T3} … ≥ 6 · vol · Σ Sb /2⁴⁸ = (Σ Sb)/(n³ 2⁴⁸) ≥ lb/2⁴⁸ > 0`.
* **clearance** `∀ β ∈ Δ4, ρ₀² ≤ qR M' β`: `β = bary x` for some `x ∈ T3`
  (`x = (β₁+β₂+β₃, β₂+β₃, β₃)`), in some cell (`T3_subset_cells`). `clearance 48 b S qamin = true`
  with `qamin = min Qb` is `!capped ∨ routeA ∨ routeB`:
  - `!capped`: no cap active (`capped_spec`), so `M' = Mfam ℓ g τ` with `tcap = tmin`; every entry
    `M'_ij ≥ tmin₀²` (`tmin_k g_jk ≥ tmin_j ≥ tmin₀` for `j < k` by construction, and `tmin_j ≥
    tmin₀` since `g ≤ 1`), hence `qR M' β ≥ tmin₀² (Σβ)² = tmin₀² = 4/3 − ℓ² ≥ τ₅² − ℓ² = ρ₀²`
    (`tau_five_sq_lt_four_thirds`; `aR ℓ 0² = 4/3 − ℓ²` as `ℓ² < 4/3`).
  - `routeA`: `rho0sq ≤ qamin` where `rho0sq = (1.2859 − ℓ_lo²).hi ≥ τ₅² − ℓ²`
    (`tau_five_sq_le`, `ℓ_lo ≤ ℓ`), and `qamin/2⁴⁸ ≤ qR M' (bary x)` on every cell (`chunkCheck_sound`).
  - `routeB`: `rho0sq ≤ qlow`, `qlow = ⌊1/inv⌋`, `inv ≥ 1/t2sqLo + Σ_{k flagged} 1/τ_k²`,
    `t2sqLo ≤ 4/3 − ℓ_hi² ≤ tmin₀²` (`ℓ ≤ ℓ_hi`). Real side: with `C(x) := {k ≥ 1 : τ_k < tmin_k}`
    (actually capped; `⊆` flagged by `capped_spec`), `U := {0} ∪ (uncapped)`: `M'_jk ≥ tmin₀²` for
    `j, k ∈ U` (as in `!capped`), `M'_kk = τ_k²` for `k ∈ C(x)`, all entries `≥ 0`; so
    `qR M' β ≥ tmin₀² (Σ_U β)² + Σ_{C(x)} τ_k² β_k² ≥ 1/(1/tmin₀² + Σ_{C(x)} 1/τ_k²)` (the minimum of
    `A u² + Σ w_k v_k²` on `u + Σ v_k = 1` is `1/(1/A + Σ 1/w_k)`, by Cauchy–Schwarz)
    `≥ 1/(1/t2sqLo + Σ_{flagged} 1/τ_k²) ≥ qlow/2⁴⁸` (more terms, each `≥ 0`, in the denominator;
    the checker's `divHi`/`divLo` round outward; `τ_k ≥ 2²⁴ · 2⁻⁴⁸ > 0` from `leafSane`'s radius
    bound, as `τ_k ∈ {3, min(3, lo_k)}`).
* `leaf_certOK`: status `3` gives the minor alternative (`gram_sound`); status `1` the other.

Lane `leantrk`, 2026-10-07. Helper: `leantrk-encl4`.
-/

open Sausage.Cert.Trk MeasureTheory

noncomputable section

namespace Sausage.Trk

/-! ### Scalar primitives (the checker's integer helpers, as real one-sided bounds) -/

private theorem aux_e4_S_pos : (0 : ℝ) < 2 ^ 48 := by positivity

private theorem aux_e4_twoPow : ((twoPow 48 : ℤ) : ℝ) = 2 ^ 48 := by
  unfold twoPow; push_cast; norm_num

private theorem aux_e4_twoPow_pos : (0 : ℤ) < twoPow 48 := by
  unfold twoPow; positivity

private theorem aux_e4_imin (a b : ℤ) : imin a b = min a b := by
  rw [Sausage.Cert.Trk.imin_eq, Sausage.Cert.imin_eq]

private theorem aux_e4_ile (a b : ℤ) : ile a b = true ↔ a ≤ b := by
  rw [Sausage.Cert.Trk.ile_eq, Sausage.Cert.ile_iff]

private theorem aux_e4_fdiv_le {n d : ℤ} (hd : 0 < d) : ((fdiv n d : ℤ) : ℝ) ≤ (n : ℝ) / d :=
  Sausage.Cert.fdiv_le hd

private theorem aux_e4_le_cdiv {n d : ℤ} (hd : 0 < d) : (n : ℝ) / d ≤ ((cdiv n d : ℤ) : ℝ) :=
  Sausage.Cert.le_cdiv hd

private theorem aux_e4_mulLo (x y : ℤ) :
    ((mulLo 48 x y : ℤ) : ℝ) / 2 ^ 48 ≤ ((x : ℝ) / 2 ^ 48) * ((y : ℝ) / 2 ^ 48) := by
  have h := aux_e4_fdiv_le (n := x * y) aux_e4_twoPow_pos
  rw [aux_e4_twoPow] at h
  unfold mulLo
  calc ((fdiv (x * y) (twoPow 48) : ℤ) : ℝ) / 2 ^ 48 ≤ ((x * y : ℤ) : ℝ) / 2 ^ 48 / 2 ^ 48 :=
        div_le_div_of_nonneg_right h aux_e4_S_pos.le
    _ = _ := by push_cast; ring

private theorem aux_e4_divLo (x y : ℤ) (hy : 0 < y) :
    ((divLo 48 x y : ℤ) : ℝ) / 2 ^ 48 ≤ ((x : ℝ) / 2 ^ 48) / ((y : ℝ) / 2 ^ 48) := by
  have h := aux_e4_fdiv_le (n := x * twoPow 48) hy
  unfold divLo
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  calc ((fdiv (x * twoPow 48) y : ℤ) : ℝ) / 2 ^ 48 ≤ ((x * twoPow 48 : ℤ) : ℝ) / y / 2 ^ 48 :=
        div_le_div_of_nonneg_right h aux_e4_S_pos.le
    _ = _ := by push_cast; rw [aux_e4_twoPow]; field_simp

private theorem aux_e4_divHi (x y : ℤ) (hy : 0 < y) :
    ((x : ℝ) / 2 ^ 48) / ((y : ℝ) / 2 ^ 48) ≤ ((divHi 48 x y : ℤ) : ℝ) / 2 ^ 48 := by
  have h := aux_e4_le_cdiv (n := x * twoPow 48) hy
  unfold divHi
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  calc ((x : ℝ) / 2 ^ 48) / ((y : ℝ) / 2 ^ 48) = ((x * twoPow 48 : ℤ) : ℝ) / y / 2 ^ 48 := by
        push_cast; rw [aux_e4_twoPow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h aux_e4_S_pos.le

/-! ### Real facts about `tmin` -/

private theorem aux_e4_gOf_pos {g : Fin 6 → ℝ} (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (i k : Fin 4) :
    0 < gOf g i k := by
  unfold gOf; split_ifs
  · norm_num
  · exact (hg _).1

private theorem aux_e4_gOf_le {g : Fin 6 → ℝ} (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (i k : Fin 4) :
    gOf g i k ≤ 1 := by
  unfold gOf; split_ifs
  · exact le_rfl
  · exact (hg _).2

private theorem aux_e4_tmin_aR (ℓ : ℝ) (g : Fin 6 → ℝ) (k : Fin 4) : aR ℓ k ≤ tmin ℓ g k := by
  fin_cases k
  · exact le_refl _
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_left _ _

private theorem aux_e4_tmin_nn (ℓ : ℝ) (g : Fin 6 → ℝ) (k : Fin 4) : 0 ≤ tmin ℓ g k :=
  (Real.sqrt_nonneg _).trans (aux_e4_tmin_aR ℓ g k)

private theorem aux_e4_tmin_L (ℓ : ℝ) (g : Fin 6 → ℝ) {i k : Fin 4} (hik : i < k) :
    tmin ℓ g i / gOf g i k ≤ tmin ℓ g k := by
  fin_cases i <;> fin_cases k <;> simp at hik
  · exact le_max_right _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- For `i < k`: `t_i ≤ t_k g_ik` (the `max` branch `t_i / g_ik` of `t_k`). -/
private theorem aux_e4_tmin_mul {ℓ : ℝ} {g : Fin 6 → ℝ} (hg : ∀ k, 0 < g k ∧ g k ≤ 1)
    {i k : Fin 4} (hik : i < k) : tmin ℓ g i ≤ tmin ℓ g k * gOf g i k := by
  have h := aux_e4_tmin_L ℓ g hik
  rwa [div_le_iff₀ (aux_e4_gOf_pos hg i k)] at h

/-- `t₀ ≤ t_k` (as `t₀ ≤ t₀ / g_0k ≤ t_k`, `0 < g ≤ 1`). -/
private theorem aux_e4_tmin0_le {ℓ : ℝ} {g : Fin 6 → ℝ} (hg : ∀ k, 0 < g k ∧ g k ≤ 1)
    (k : Fin 4) : tmin ℓ g 0 ≤ tmin ℓ g k := by
  by_cases hk : k = 0
  · subst hk; exact le_rfl
  · have hlt : (0 : Fin 4) < k := by
      fin_cases k
      · exact absurd rfl hk
      all_goals decide
    exact (le_div_self (aux_e4_tmin_nn ℓ g 0) (aux_e4_gOf_pos hg 0 k) (aux_e4_gOf_le hg 0 k)).trans
      (aux_e4_tmin_L ℓ g hlt)

/-- An entry of `Mfam` at two uncapped indices is `≥ t₀²`. -/
private theorem aux_e4_entry {ℓ : ℝ} {g : Fin 6 → ℝ} (hg : ∀ k, 0 < g k ∧ g k ≤ 1)
    {τ : Fin 4 → Option ℝ} {i j : Fin 4} (hi : tcap τ (tmin ℓ g) i = tmin ℓ g i)
    (hj : tcap τ (tmin ℓ g) j = tmin ℓ g j) : tmin ℓ g 0 ^ 2 ≤ Mfam ℓ g τ i j := by
  have key : ∀ i j : Fin 4, i ≤ j → tmin ℓ g 0 ^ 2 ≤ tmin ℓ g i * tmin ℓ g j * gOf g i j := by
    intro i j hij
    have h0 := aux_e4_tmin_nn ℓ g 0
    have hi0 := aux_e4_tmin0_le (ℓ := ℓ) hg i
    have hii : tmin ℓ g 0 ^ 2 ≤ tmin ℓ g i * tmin ℓ g i := by
      rw [sq]; exact mul_le_mul hi0 hi0 h0 (h0.trans hi0)
    rcases hij.lt_or_eq with hlt | rfl
    · have h := aux_e4_tmin_mul (ℓ := ℓ) hg hlt
      calc tmin ℓ g 0 ^ 2 ≤ tmin ℓ g i * tmin ℓ g i := hii
        _ ≤ tmin ℓ g i * (tmin ℓ g j * gOf g i j) :=
          mul_le_mul_of_nonneg_left h (h0.trans hi0)
        _ = _ := by ring
    · rw [gOf_self, mul_one]; exact hii
  unfold Mfam; rw [hi, hj]
  rcases le_total i j with h | h
  · exact key i j h
  · rw [gOf_symm, mul_comm (tmin ℓ g i)]; exact key j i h

private theorem aux_e4_tcap_eq {τ : Fin 4 → Option ℝ} {t : Fin 4 → ℝ} {k : Fin 4}
    (h : ∀ c, τ k = some c → t k ≤ c) : tcap τ t k = t k := by
  unfold tcap
  split
  · rfl
  · rename_i c hc; exact min_eq_left (h c hc)

private theorem aux_e4_tmin0_sq {ℓ : ℝ} {g : Fin 6 → ℝ} (hℓ : ℓ ^ 2 < 4 / 3) :
    tmin ℓ g 0 ^ 2 = 4 / 3 - ℓ ^ 2 := by
  show aR ℓ 0 ^ 2 = _
  unfold aR
  rw [Real.sq_sqrt] <;> simp [rk2]; linarith

/-! ### The three lemmas -/

/-- A barycentric vector is `bary` of a point of `T3`. -/
theorem exists_T3_bary {β : Fin 4 → ℝ} (hβ : β ∈ Δ4) : ∃ x ∈ T3, bary x = β := by
  obtain ⟨h0, h1⟩ := hβ
  rw [Fin.sum_univ_four] at h1
  have := h0 0; have := h0 1; have := h0 2; have := h0 3
  refine ⟨![β 1 + β 2 + β 3, β 2 + β 3, β 3], ?_, ?_⟩
  · simp only [T3, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp; all_goals linarith
  · funext i; fin_cases i <;> simp [bary]; all_goals linarith

/-- Every entry of the uncapped `Mfam` is `≥ tmin₀²` (`tmin ℓ g 0 = aR ℓ 0`), and
`tmin₀² ≥ ρ₀²` for `ℓ² < 4/3`. -/
theorem tmin_zero_sq_le_Mfam {ℓ : ℝ} {g : Fin 6 → ℝ} (hg : ∀ k, 0 < g k ∧ g k ≤ 1)
    (hℓ : ℓ ^ 2 < 4 / 3) {τ : Fin 4 → Option ℝ} (hτ : ∀ k c, τ k = some c → tmin ℓ g k ≤ c)
    (i j : Fin 4) : tmin ℓ g 0 ^ 2 ≤ Mfam ℓ g τ i j :=
  aux_e4_entry hg (aux_e4_tcap_eq (hτ i)) (aux_e4_tcap_eq (hτ j))

theorem rho0sq_le_tmin_zero_sq {ℓ : ℝ} (hℓ : ℓ ^ 2 < 4 / 3) : rho0sq ℓ ≤ tmin ℓ g 0 ^ 2 := by
  unfold rho0sq
  rw [aux_e4_tmin0_sq hℓ]
  linarith [tau_five_sq_lt_four_thirds]

/-! ### The route-(b) quadratic bound

`A u² + Σ_{k ∈ P} c_k² β_k² ≥ 1/(1/A + Σ_{k ∈ P} 1/c_k²)` on the simplex, `u = Σ_{k ∉ P} β_k`, by the
tangent-line bound `a x² ≥ 2 t x − t²/a` at `t = 1/D` summed termwise. -/

private theorem aux_e4_tangent {a : ℝ} (ha : 0 < a) (t x : ℝ) :
    2 * t * x - t ^ 2 * (1 / a) ≤ a * x ^ 2 := by
  have h := div_nonneg (sq_nonneg (a * x - t)) ha.le
  have e : (a * x - t) ^ 2 / a = a * x ^ 2 - 2 * t * x + t ^ 2 * (1 / a) := by
    field_simp; ring
  linarith

private theorem aux_e4_lower {β : Fin 4 → ℝ} (hβ0 : ∀ i, 0 ≤ β i) (hβ1 : ∑ i, β i = 1)
    {A : ℝ} (hA : 0 < A) (P : Fin 4 → Prop) [DecidablePred P] {c : Fin 4 → ℝ}
    (hc : ∀ k, P k → 0 < c k) {M : Fin 4 → Fin 4 → ℝ} (hM0 : ∀ i j, 0 ≤ M i j)
    (hMA : ∀ i j, ¬ P i → ¬ P j → A ≤ M i j) (hMc : ∀ k, P k → c k ^ 2 ≤ M k k) {D : ℝ}
    (hD : 1 / A + ∑ k, (if P k then 1 / c k ^ 2 else 0) ≤ D) : 1 / D ≤ qR M β := by
  set u := ∑ i, (if P i then 0 else β i) with hu
  -- step 1: drop the mixed terms
  have h1 : A * u ^ 2 + ∑ k, (if P k then c k ^ 2 * β k ^ 2 else 0) ≤ qR M β := by
    have hN : ∀ i j, β i * β j * ((if P i then 0 else 1) * (if P j then 0 else 1) * A +
        (if i = j then (if P i then c i ^ 2 else 0) else 0)) ≤ β i * β j * M i j := by
      intro i j
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hβ0 i) (hβ0 j))
      by_cases hi : P i <;> by_cases hj : P j
      · by_cases hij : i = j
        · subst hij; simp only [hi, ite_true, mul_zero, zero_mul, zero_add]; exact hMc i hi
        · simp only [hi, hij, ite_true, ite_false, zero_mul, add_zero]; exact hM0 i j
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [hi, hj, hij, ite_true, ite_false, zero_mul, add_zero]; exact hM0 i j
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp only [hi, hj, hij, ite_true, ite_false, mul_zero, zero_mul, add_zero]; exact hM0 i j
      · simp only [hi, hj, ite_false, one_mul, ite_self, add_zero]; exact hMA i j hi hj
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hN i j)
    simp only [hu, Fin.sum_univ_four]
    by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
      simp [h0, h1, h2, h3] <;> ring
  -- step 2: the tangent bound termwise
  have hE : 0 ≤ ∑ k, (if P k then 1 / c k ^ 2 else 0) :=
    Finset.sum_nonneg fun k _ => by split_ifs with h <;> [exact (one_div_pos.2 (pow_pos (hc k h) 2)).le; exact le_rfl]
  have hDpos : 0 < D := lt_of_lt_of_le (by have := one_div_pos.2 hA; linarith) hD
  set t := 1 / D with ht
  have h2 : ∑ k, (if P k then 2 * t * β k - t ^ 2 * (1 / c k ^ 2) else 0) ≤
      ∑ k, (if P k then c k ^ 2 * β k ^ 2 else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · exact aux_e4_tangent (pow_pos (hc k h) 2) t (β k)
    · exact le_rfl
  have h3 := aux_e4_tangent hA t u
  have e1 : ∑ k, (if P k then 2 * t * β k - t ^ 2 * (1 / c k ^ 2) else 0) =
      2 * t * ∑ k, (if P k then β k else 0) - t ^ 2 * ∑ k, (if P k then 1 / c k ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have e2 : u + ∑ k, (if P k then β k else 0) = 1 := by
    rw [hu, ← Finset.sum_add_distrib, ← hβ1]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have htD : t ^ 2 * D = t := by rw [ht]; field_simp
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  have h4 : t ^ 2 * (1 / A + ∑ k, (if P k then 1 / c k ^ 2 else 0)) ≤ t ^ 2 * D :=
    mul_le_mul_of_nonneg_left hD ht0
  rw [e1] at h2
  have e3 : 2 * t * u + 2 * t * ∑ k, (if P k then β k else 0) = 2 * t := by
    rw [← mul_add, e2, mul_one]
  have h4' : t ^ 2 * (1 / A) + t ^ 2 * ∑ k, (if P k then 1 / c k ^ 2 else 0) ≤ t := by
    rw [← mul_add]; exact h4.trans htD.le
  linarith

/-! ### List and measure bookkeeping -/

private theorem aux_e4_foldl_imin : ∀ (l : List ℤ) (a : ℤ),
    l.foldl imin a ≤ a ∧ ∀ Q ∈ l, l.foldl imin a ≤ Q
  | [], a => ⟨le_rfl, by simp⟩
  | x :: l, a => by
    obtain ⟨h1, h2⟩ := aux_e4_foldl_imin l (imin a x)
    have hm : l.foldl imin (imin a x) ≤ min a x := (aux_e4_imin a x) ▸ h1
    rw [List.foldl_cons]
    refine ⟨hm.trans (min_le_left _ _), fun Q hQ => ?_⟩
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact hm.trans (min_le_right _ _)
    · exact h2 Q hQ

private theorem aux_e4_sum_scale (l : List ℤ) (v : ℝ) :
    (l.map fun s : ℤ => (s : ℝ) / 2 ^ 48 * v).sum = ((l.sum : ℤ) : ℝ) / 2 ^ 48 * v := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

private theorem aux_e4_map_range_getD (l : List ℤ) (f : ℤ → ℝ) :
    (List.range l.length).map (fun i => f (l.getD i 0)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]

private theorem aux_e4_sum_flatMap {α : Type*} (l : List α) (f : α → List (List ℕ))
    (F : List ℕ → ℝ) : ((l.flatMap f).map F).sum = (l.map fun a => ((f a).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem aux_e4_continuous_qR (M : Fin 4 → Fin 4 → ℝ) :
    Continuous fun x : Fin 3 → ℝ => qR M (bary x) := by
  have hb : ∀ i, Continuous fun x : Fin 3 → ℝ => bary x i := by
    intro i
    fin_cases i
    · exact continuous_const.sub (continuous_apply 0)
    · exact (continuous_apply 0).sub (continuous_apply 1)
    · exact (continuous_apply 1).sub (continuous_apply 2)
    · exact continuous_apply 2
  unfold qR
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hb i).mul (hb j)).mul continuous_const

private theorem aux_e4_isCompact_T3 : IsCompact T3 := by
  have hc : IsClosed T3 := by
    have e : T3 = {x : Fin 3 → ℝ | 0 ≤ x 2} ∩ ({x | x 2 ≤ x 1} ∩ ({x | x 1 ≤ x 0} ∩
        {x | x 0 ≤ 1})) := by
      ext x; simp [T3]
    rw [e]
    exact (isClosed_le continuous_const (continuous_apply 2)).inter
      ((isClosed_le (continuous_apply 2) (continuous_apply 1)).inter
        ((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
          (isClosed_le (continuous_apply 0) continuous_const)))
  refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro x hx
  obtain ⟨h0, h1, h2, h3⟩ := hx
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

private theorem aux_e4_qR_const (c : ℝ) (β : Fin 4 → ℝ) :
    qR (fun _ _ => c) β = c * (∑ i, β i) ^ 2 := by
  simp only [qR, Fin.sum_univ_four]; ring

/-! ### The checker's route (b), unfolded -/

/-- The checker's "may be capped" flag of vertex `k` in `clearance`'s route (b). -/
private def aux_e4_flag (S : Setup) (k : ℕ) : Bool :=
  (S.ts.getD k ⟨0, 0, true⟩).unb ||
    !ile (S.ts.getD k ⟨0, 0, true⟩).hi ((S.τs.getD k none).getD (Sausage.Cert.Trk.tcap 48))

/-- The checker's increment `1/τ_k²` (rounded up) of vertex `k`. -/
private def aux_e4_dk (S : Setup) (k : ℕ) : ℤ :=
  divHi 48 S.c.one.lo (mulLo 48 ((S.τs.getD k none).getD (Sausage.Cert.Trk.tcap 48))
    ((S.τs.getD k none).getD (Sausage.Cert.Trk.tcap 48)))

/-- One step of route (b)'s fold. -/
private def aux_e4_step (S : Setup) (s : ℤ) (k : ℕ) : ℤ :=
  if k = 0 then s else if aux_e4_flag S k then s + aux_e4_dk S k else s

private def aux_e4_d (S : Setup) (k : ℕ) : ℤ := if aux_e4_flag S k then aux_e4_dk S k else 0

private theorem aux_e4_inv_eq (S : Setup) (x : ℤ) :
    (List.range 4).foldl (aux_e4_step S) x = x + aux_e4_d S 1 + aux_e4_d S 2 + aux_e4_d S 3 := by
  show aux_e4_step S (aux_e4_step S (aux_e4_step S (aux_e4_step S x 0) 1) 2) 3 = _
  unfold aux_e4_step aux_e4_d
  simp only [one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  split_ifs <;> ring

/-- `clearance` unfolded: `!capped`, route (a), or route (b). -/
private theorem aux_e4_clearance {b : Box} {S : Setup} {qamin : ℤ}
    (h : clearance 48 b S qamin = true) :
    S.capped = false ∨
    ile (DI.sub (DI.ofRat 48 12859 10000) (DI.mul 48 (thin b.l.lo) (thin b.l.lo))).hi qamin = true ∨
    (¬ ile (DI.sub (DI.ofRat 48 4 3) (DI.mul 48 (thin b.l.hi) (thin b.l.hi))).lo 0 = true ∧
      ile (DI.sub (DI.ofRat 48 12859 10000) (DI.mul 48 (thin b.l.lo) (thin b.l.lo))).hi
        (divLo 48 S.c.one.lo ((List.range 4).foldl (aux_e4_step S)
          (divHi 48 S.c.one.lo
            (DI.sub (DI.ofRat 48 4 3) (DI.mul 48 (thin b.l.hi) (thin b.l.hi))).lo))) = true) := by
  have e : clearance 48 b S qamin =
      (!S.capped ||
        ile (DI.sub (DI.ofRat 48 12859 10000) (DI.mul 48 (thin b.l.lo) (thin b.l.lo))).hi qamin ||
        (if ile (DI.sub (DI.ofRat 48 4 3) (DI.mul 48 (thin b.l.hi) (thin b.l.hi))).lo 0 then false
        else ile (DI.sub (DI.ofRat 48 12859 10000) (DI.mul 48 (thin b.l.lo) (thin b.l.lo))).hi
          (divLo 48 S.c.one.lo ((List.range 4).foldl (aux_e4_step S)
            (divHi 48 S.c.one.lo
              (DI.sub (DI.ofRat 48 4 3) (DI.mul 48 (thin b.l.hi) (thin b.l.hi))).lo))))) := rfl
  rw [e, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    split_ifs at h with ht
    exact ⟨ht, h⟩

/-- A cap `c ≥ 2²⁴` gives a positive `mulLo c c` and `1/(c/2⁴⁸)² ≤ divHi(1, mulLo c c)`. -/
private theorem aux_e4_capterm {c : ℤ} (hc : twoPow 24 ≤ c) :
    0 < mulLo 48 c c ∧
      1 / ((c : ℝ) / 2 ^ 48) ^ 2 ≤ ((divHi 48 (1 * twoPow 48) (mulLo 48 c c) : ℤ) : ℝ) / 2 ^ 48 := by
  have h24 : (2 : ℤ) ^ 24 ≤ c := by
    have : twoPow 24 = (2 : ℤ) ^ 24 := by unfold twoPow; push_cast
    rwa [this] at hc
  have hm : 0 < mulLo 48 c c := by
    unfold mulLo
    rw [fdiv_eq]
    unfold Sausage.Cert.fdiv
    have h48 : twoPow 48 = (2 : ℤ) ^ 48 := by unfold twoPow; push_cast
    rw [h48]
    have hpos : (0 : ℤ) < 2 ^ 48 := by positivity
    have : (1 : ℤ) ≤ c * c / 2 ^ 48 := by
      rw [Int.le_ediv_iff_mul_le hpos]
      have : (2 : ℤ) ^ 48 = 2 ^ 24 * 2 ^ 24 := by norm_num
      rw [one_mul, this]
      exact mul_le_mul h24 h24 (by positivity) (le_trans (by positivity) h24)
    omega
  refine ⟨hm, ?_⟩
  have hd := aux_e4_divHi (1 * twoPow 48) (mulLo 48 c c) hm
  have hl := aux_e4_mulLo c c
  have hm' : (0 : ℝ) < ((mulLo 48 c c : ℤ) : ℝ) / 2 ^ 48 :=
    div_pos (by exact_mod_cast hm) aux_e4_S_pos
  have e1 : (((1 * twoPow 48 : ℤ)) : ℝ) / 2 ^ 48 = 1 := by
    push_cast; rw [aux_e4_twoPow]; field_simp
  rw [e1] at hd
  calc 1 / ((c : ℝ) / 2 ^ 48) ^ 2 ≤ 1 / (((mulLo 48 c c : ℤ) : ℝ) / 2 ^ 48) := by
        apply one_div_le_one_div_of_le hm'; rw [sq]; exact hl
    _ ≤ _ := hd

/-- **The leaf verdict is sound**: `G > 0` and the clearance at every point of the box. -/
theorem leaf_sound (L : LeafCert) (hL : L.Holds) (hst : L.st = 1) {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : L.box.Mem ℓ g) (hℓ : 1 ≤ ℓ) (hℓτ : ℓ < tau 5) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) :
    0 < GR ℓ (Mfam ℓ g (leafCaps L)) ∧
      ∀ β ∈ Δ4, rho0sq ℓ ≤ qR (Mfam ℓ g (leafCaps L)) β := by
  classical
  rcases hL with ⟨h3, _⟩ | ⟨_, hn, hSlen, hQlen, hsane, hchunks, hfinal⟩
  · rw [hst] at h3; exact absurd h3 (by norm_num)
  -- the leaf verdict: the setup, `lb > 0`, the clearance
  unfold leafFinal at hfinal
  cases hS : setup 48 (vertsOf L.n) L.box L.route (Tv 48) with
  | none => rw [hS] at hfinal; exact absurd hfinal (by simp)
  | some S =>
  rw [hS] at hfinal
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfinal
  obtain ⟨hlb, hcl⟩ := hfinal
  obtain ⟨ts, hts, hSts, hSτs, -, -, hScap, hSc⟩ := setup_eq hS
  -- the sanity check
  unfold leafSane at hsane
  rw [hts] at hsane
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hsane
  obtain ⟨⟨hlo, hts4, hts24⟩, hQ24⟩ := hsane
  have hcaps : leafCaps L = capsR S.τs := by
    unfold leafCaps; simp only [hts, hSτs]
  rw [hcaps]
  change 0 < GR ℓ (MofS ℓ g S) ∧ ∀ β ∈ Δ4, rho0sq ℓ ≤ qR (MofS ℓ g S) β
  have hn0 : 0 < L.n := by rcases hn with h | h | h <;> rw [h] <;> norm_num
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le one_pos hℓ
  -- the chunks
  have hchunk : ∀ i, ∀ cell ∈ chunkCells L.n i, cell ∈ cellsOf L.n := fun i cell h =>
    List.mem_of_mem_drop (List.mem_of_mem_take h)
  have hQmem : ∀ i, i < numChunks L.n → L.Qs.getD i 0 ∈ L.Qs := fun i hi => by
    rw [List.getD_eq_getElem _ _ (hQlen ▸ hi)]; exact List.getElem_mem _
  have hQb : ∀ i, i < numChunks L.n → twoPow 24 ≤ L.Qs.getD i 0 := fun i hi =>
    hQ24 _ (hQmem i hi)
  have hCS := fun i (hi : i < numChunks L.n) =>
    chunkCheck_sound hn hS hlo hmem hℓ hg (hchunk i) (hQb i hi) (hchunks i hi)
  -- every point of `T3` is in a chunk's cell
  have hlow : ∀ x ∈ T3, ∃ i, i < numChunks L.n ∧
      ((L.Qs.getD i 0 : ℤ) : ℝ) / 2 ^ 48 ≤ qR (MofS ℓ g S) (bary x) := by
    intro x hx
    obtain ⟨rc, hrc, hxrc⟩ := T3_subset_cells hn0 hx
    rw [← derefCells_eq hn] at hrc
    obtain ⟨cell, hcell, rfl⟩ := List.mem_map.1 hrc
    rw [← chunkCells_flatten hn] at hcell
    obtain ⟨i, hi, hci⟩ := List.mem_flatMap.1 hcell
    have hi' := List.mem_range.1 hi
    exact ⟨i, hi', (hCS i hi').1 cell hci x hxrc⟩
  have hpos : ∀ x ∈ T3, 0 < qR (MofS ℓ g S) (bary x) := by
    intro x hx
    obtain ⟨i, hi, h⟩ := hlow x hx
    refine lt_of_lt_of_le (div_pos ?_ aux_e4_S_pos) h
    have h24 : (0 : ℤ) < twoPow 24 := by unfold twoPow; positivity
    exact_mod_cast h24.trans_le (hQb i hi)
  have hint : IntegrableOn (fun x => hK ℓ (qR (MofS ℓ g S) (bary x))) T3 :=
    ContinuousOn.integrableOn_compact aux_e4_isCompact_T3
      ((continuousOn_hK hℓ0).comp (aux_e4_continuous_qR _).continuousOn
        fun x hx => Set.mem_Ioi.2 (hpos x hx))
  refine ⟨?_, fun β hβ => ?_⟩
  · -- `G > 0`: the chunk sums, the tiling identity, and `lb > 0`
    have hsum : ((L.Ss.sum : ℤ) : ℝ) / 2 ^ 48 * (1 / (6 * (L.n : ℝ) ^ 3)) ≤
        ∫ x in T3, hK ℓ (qR (MofS ℓ g S) (bary x)) := by
      rw [integral_T3_eq_sum_cells hn0 hint, ← derefCells_eq hn]
      unfold derefCells
      rw [List.map_map, ← chunkCells_flatten hn, aux_e4_sum_flatMap, ← aux_e4_sum_scale,
        ← aux_e4_map_range_getD L.Ss, hSlen]
      exact List.sum_le_sum fun i hi => (hCS i (List.mem_range.1 hi)).2
    have hC : (0 : ℤ) < ((L.n * L.n * L.n : ℕ) : ℤ) := by positivity
    have hlb' : ¬ (fdiv (L.Ss.foldl (· + ·) 0) ((L.n * L.n * L.n : ℕ) : ℤ) ≤ 0) := by
      rw [← aux_e4_ile]; simpa using hlb
    have hfd := aux_e4_fdiv_le (n := L.Ss.foldl (· + ·) 0) hC
    have hfold : L.Ss.foldl (· + ·) 0 = L.Ss.sum := List.sum_eq_foldl.symm
    rw [hfold] at hlb' hfd
    have hCR : (0 : ℝ) < (((L.n * L.n * L.n : ℕ) : ℤ) : ℝ) := by exact_mod_cast hC
    have hq : (0 : ℝ) < ((L.Ss.sum : ℤ) : ℝ) / (((L.n * L.n * L.n : ℕ) : ℤ) : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast (show (0 : ℤ) < _ by omega)) hfd
    have hS0 : (0 : ℝ) < ((L.Ss.sum : ℤ) : ℝ) := (div_pos_iff_of_pos_right hCR).1 hq
    have hpos' : (0 : ℝ) < ((L.Ss.sum : ℤ) : ℝ) / 2 ^ 48 * (1 / (6 * (L.n : ℝ) ^ 3)) := by
      positivity
    unfold GR
    linarith
  · -- the clearance at `β = bary x`
    obtain ⟨x, hxT, rfl⟩ := exists_T3_bary hβ
    have hβ0 : ∀ i, 0 ≤ bary x i := (bary_mem_Δ4 hxT).1
    have hβ1 : ∑ i, bary x i = 1 := sum_bary x
    have hqx : ((L.Qs.foldl imin (Sausage.Cert.Trk.tcap 48 * 100) : ℤ) : ℝ) / 2 ^ 48 ≤
        qR (MofS ℓ g S) (bary x) := by
      obtain ⟨i, hi, h⟩ := hlow x hxT
      refine le_trans (div_le_div_of_nonneg_right ?_ aux_e4_S_pos.le) h
      exact_mod_cast (aux_e4_foldl_imin L.Qs _).2 _ (hQmem i hi)
    have hℓsq : ℓ ^ 2 < 4 / 3 := by
      have := tau_five_sq_lt_four_thirds
      nlinarith
    have hlo' : (L.box.l.lo : ℝ) / 2 ^ 48 ≤ ℓ := hmem.1.1
    have hhi' : ℓ ≤ (L.box.l.hi : ℝ) / 2 ^ 48 := hmem.1.2
    have hlo1 : (1 : ℝ) ≤ (L.box.l.lo : ℝ) / 2 ^ 48 := by
      rw [le_div_iff₀ aux_e4_S_pos, one_mul, ← aux_e4_twoPow]; exact_mod_cast hlo
    have hrhoI : rho0sq ℓ ≤ (((DI.sub (DI.ofRat 48 12859 10000)
        (DI.mul 48 (thin L.box.l.lo) (thin L.box.l.lo))).hi : ℤ) : ℝ) / 2 ^ 48 := by
      have hm : ((12859 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) -
          (L.box.l.lo : ℝ) / 2 ^ 48 * ((L.box.l.lo : ℝ) / 2 ^ 48) ≤ (((DI.sub (DI.ofRat 48 12859 10000)
            (DI.mul 48 (thin L.box.l.lo) (thin L.box.l.lo))).hi : ℤ) : ℝ) / 2 ^ 48 :=
        (mem_sub (mem_ofRat 48 12859 (den := 10000) (by norm_num))
          (mem_mul (thin_mem L.box.l.lo) (thin_mem L.box.l.lo))).2
      have hsq : (L.box.l.lo : ℝ) / 2 ^ 48 * ((L.box.l.lo : ℝ) / 2 ^ 48) ≤ ℓ ^ 2 := by nlinarith
      have ht := tau_five_sq_le
      unfold rho0sq
      push_cast at hm
      linarith
    rcases aux_e4_clearance hcl with hcap0 | hA | ⟨ht2, hB⟩
    · -- (i) no cap is active: every entry is `≥ t₀²`
      rw [hScap] at hcap0
      have hτ := (capped_spec hts (route := L.route) hmem hg).1 hcap0
      rw [← hSτs] at hτ
      have hM : ∀ i j, (fun _ _ => tmin ℓ g 0 ^ 2) i j ≤ MofS ℓ g S i j := fun i j =>
        tmin_zero_sq_le_Mfam hg hℓsq hτ i j
      calc rho0sq ℓ ≤ tmin ℓ g 0 ^ 2 := rho0sq_le_tmin_zero_sq hℓsq
        _ = qR (fun _ _ => tmin ℓ g 0 ^ 2) (bary x) := by rw [aux_e4_qR_const, hβ1]; ring
        _ ≤ _ := qR_mono_M hM hβ0
    · -- (ii) route (a): `ρ₀² ≤ qamin`
      have h := (aux_e4_ile _ _).1 hA
      have h' := div_le_div_of_nonneg_right (show ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) by exact_mod_cast h)
        aux_e4_S_pos.le
      linarith
    · -- (iii) route (b): `ρ₀² ≤ qlow ≤ 1/(1/t₀² + Σ_{capped} 1/τ_k²) ≤ qR M' β`
      have hone : S.c.one.lo = 1 * twoPow 48 := by rw [hSc]; rfl
      have e1 : (((1 * twoPow 48 : ℤ)) : ℝ) / 2 ^ 48 = 1 := by
        push_cast; rw [aux_e4_twoPow]; field_simp
      rw [aux_e4_inv_eq, hone] at hB
      set t2 := (DI.sub (DI.ofRat 48 4 3) (DI.mul 48 (thin L.box.l.hi) (thin L.box.l.hi))).lo
        with ht2def
      have ht2pos : 0 < t2 := by rw [aux_e4_ile, not_le] at ht2; exact ht2
      have ha0 : 0 < (t2 : ℝ) / 2 ^ 48 := div_pos (by exact_mod_cast ht2pos) aux_e4_S_pos
      have ha : (t2 : ℝ) / 2 ^ 48 ≤ tmin ℓ g 0 ^ 2 := by
        rw [aux_e4_tmin0_sq hℓsq]
        have hm : (t2 : ℝ) / 2 ^ 48 ≤ ((4 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) -
            (L.box.l.hi : ℝ) / 2 ^ 48 * ((L.box.l.hi : ℝ) / 2 ^ 48) :=
          (mem_sub (mem_ofRat 48 4 (den := 3) (by norm_num))
            (mem_mul (thin_mem L.box.l.hi) (thin_mem L.box.l.hi))).1
        have hsq : ℓ ^ 2 ≤ (L.box.l.hi : ℝ) / 2 ^ 48 * ((L.box.l.hi : ℝ) / 2 ^ 48) := by
          nlinarith
        push_cast at hm
        linarith
      have hA0 : 0 < tmin ℓ g 0 ^ 2 := lt_of_lt_of_le ha0 ha
      have hinv0 : 1 / tmin ℓ g 0 ^ 2 ≤ ((divHi 48 (1 * twoPow 48) t2 : ℤ) : ℝ) / 2 ^ 48 := by
        have h := aux_e4_divHi (1 * twoPow 48) t2 ht2pos
        rw [e1] at h
        exact (one_div_le_one_div_of_le ha0 ha).trans h
      -- the caps of the leaf
      have hk0 : S.τs.getD 0 none = none := by rw [hSτs]; exact (caps_spec L.route ts).2.1
      have h3pos : twoPow 24 ≤ Sausage.Cert.Trk.tcap 48 := by
        unfold Sausage.Cert.Trk.tcap twoPow; push_cast
      have hcapk : ∀ k : Fin 4, k ≠ 0 →
          ∃ cI : ℤ, S.τs.getD k none = some cI ∧ twoPow 24 ≤ cI := by
        intro k hk
        obtain ⟨cI, hcI, hcv⟩ := (caps_spec L.route ts).2.2 k hk
        refine ⟨cI, hSτs ▸ hcI, ?_⟩
        rcases hcv with rfl | rfl
        · exact h3pos
        · rw [aux_e4_imin]
          refine le_min h3pos (hts24 _ ?_)
          rw [List.getD_eq_getElem _ _ (by rw [hts4]; exact k.isLt)]
          exact List.getElem_mem _
      set τ := capsR S.τs with hτdef
      have hτk : ∀ k : Fin 4, ∀ cI : ℤ, S.τs.getD k none = some cI →
          τ k = some ((cI : ℝ) / 2 ^ 48) := by
        intro k cI h; rw [hτdef]; unfold capsR; rw [h]; rfl
      have hτ0 : τ 0 = none := by rw [hτdef]; unfold capsR; rw [show ((0 : Fin 4) : ℕ) = 0 from rfl, hk0]; rfl
      let P : Fin 4 → Prop := fun k => tcap τ (tmin ℓ g) k < tmin ℓ g k
      let c : Fin 4 → ℝ := fun k => tcap τ (tmin ℓ g) k
      have hc0 : c 0 = tmin ℓ g 0 := by
        show tcap τ (tmin ℓ g) 0 = _; unfold tcap; rw [hτ0]
      have hcnn : ∀ k, 0 ≤ c k := by
        intro k
        by_cases hk : k = 0
        · subst hk; rw [hc0]; exact aux_e4_tmin_nn ℓ g 0
        · obtain ⟨cI, hcI, h24⟩ := hcapk k hk
          show 0 ≤ tcap τ (tmin ℓ g) k
          unfold tcap; rw [hτk k cI hcI]
          have : (0 : ℤ) ≤ cI := le_trans (by unfold twoPow; positivity) h24
          exact le_min (aux_e4_tmin_nn ℓ g k) (div_nonneg (by exact_mod_cast this) aux_e4_S_pos.le)
      have hnP : ∀ k, ¬ P k → c k = tmin ℓ g k := fun k h =>
        le_antisymm (tcap_le τ (tmin ℓ g) k) (not_lt.1 h)
      have hP : ∀ k, P k → ∃ cI : ℤ, S.τs.getD k none = some cI ∧ twoPow 24 ≤ cI ∧
          c k = (cI : ℝ) / 2 ^ 48 ∧ (cI : ℝ) / 2 ^ 48 < tmin ℓ g k := by
        intro k hPk
        by_cases hk : k = 0
        · subst hk; exact absurd hc0 (ne_of_lt hPk)
        · obtain ⟨cI, hcI, h24⟩ := hcapk k hk
          have hck : c k = min (tmin ℓ g k) ((cI : ℝ) / 2 ^ 48) := by
            show tcap τ (tmin ℓ g) k = _; unfold tcap; rw [hτk k cI hcI]
          have hlt : (cI : ℝ) / 2 ^ 48 < tmin ℓ g k := by
            have h := hPk; change c k < tmin ℓ g k at h; rw [hck] at h
            rcases min_lt_iff.1 h with h | h
            · exact absurd h (lt_irrefl _)
            · exact h
          exact ⟨cI, hcI, h24, by rw [hck]; exact min_eq_right hlt.le, hlt⟩
      have hflag : ∀ k : Fin 4, ∀ cI : ℤ, S.τs.getD k none = some cI →
          (cI : ℝ) / 2 ^ 48 < tmin ℓ g k → aux_e4_flag S k = true := by
        intro k cI hcI hlt
        have h := (capped_spec hts (route := L.route) hmem hg).2 k _
          (by rw [← hSτs]; exact hτk k cI hcI) hlt
        unfold aux_e4_flag
        rw [hSts, hSτs]
        rcases h with h | h
        · rw [h, Bool.true_or]
        · rw [Bool.eq_false_iff.2 h, Bool.not_false, Bool.or_true]
      -- the per-vertex terms of the denominator
      have hterm : ∀ k : Fin 4, k ≠ 0 →
          (if P k then 1 / c k ^ 2 else 0) ≤ ((aux_e4_d S k : ℤ) : ℝ) / 2 ^ 48 := by
        intro k hk
        obtain ⟨cI, hcI, h24⟩ := hcapk k hk
        have hdk : aux_e4_dk S k = divHi 48 (1 * twoPow 48) (mulLo 48 cI cI) := by
          unfold aux_e4_dk; rw [hcI, hone]; rfl
        obtain ⟨_, hct⟩ := aux_e4_capterm h24
        rw [← hdk] at hct
        have hct0 : 0 ≤ ((aux_e4_dk S k : ℤ) : ℝ) / 2 ^ 48 := by
          refine le_trans ?_ hct
          positivity
        by_cases hPk : P k
        · obtain ⟨cI', hcI', -, hck, hlt⟩ := hP k hPk
          rw [hcI] at hcI'
          cases Option.some.inj hcI'
          have hfl := hflag k cI hcI hlt
          rw [ite_eq_left hPk, hck]
          unfold aux_e4_d; rw [ite_eq_left hfl]
          exact hct
        · rw [ite_eq_right hPk]
          unfold aux_e4_d
          split_ifs
          · exact hct0
          · simp
      have hD : 1 / tmin ℓ g 0 ^ 2 + ∑ k, (if P k then 1 / c k ^ 2 else 0) ≤
          (((divHi 48 (1 * twoPow 48) t2 + aux_e4_d S 1 + aux_e4_d S 2 + aux_e4_d S 3 : ℤ)) : ℝ) /
            2 ^ 48 := by
        have h1 : (if P 1 then 1 / c 1 ^ 2 else 0) ≤ ((aux_e4_d S 1 : ℤ) : ℝ) / 2 ^ 48 :=
          hterm 1 (by decide)
        have h2 : (if P 2 then 1 / c 2 ^ 2 else 0) ≤ ((aux_e4_d S 2 : ℤ) : ℝ) / 2 ^ 48 :=
          hterm 2 (by decide)
        have h3 : (if P 3 then 1 / c 3 ^ 2 else 0) ≤ ((aux_e4_d S 3 : ℤ) : ℝ) / 2 ^ 48 :=
          hterm 3 (by decide)
        have h0 : (if P 0 then 1 / c 0 ^ 2 else 0) = 0 :=
          ite_eq_right fun h => absurd hc0 (ne_of_lt h)
        rw [Fin.sum_univ_four, h0]
        push_cast
        rw [add_div, add_div, add_div]
        linarith
      have hc : ∀ k, P k → 0 < c k := by
        intro k hPk
        obtain ⟨cI, -, h24, hck, -⟩ := hP k hPk
        rw [hck]
        have : (0 : ℤ) < cI := lt_of_lt_of_le (by unfold twoPow; positivity) h24
        exact div_pos (by exact_mod_cast this) aux_e4_S_pos
      have hM0 : ∀ i j, 0 ≤ MofS ℓ g S i j := fun i j =>
        mul_nonneg (mul_nonneg (hcnn i) (hcnn j)) (aux_e4_gOf_pos hg i j).le
      have hMA : ∀ i j, ¬ P i → ¬ P j → tmin ℓ g 0 ^ 2 ≤ MofS ℓ g S i j := fun i j hi hj =>
        aux_e4_entry hg (hnP i hi) (hnP j hj)
      have hMc : ∀ k, P k → c k ^ 2 ≤ MofS ℓ g S k k := by
        intro k _
        show c k ^ 2 ≤ c k * c k * gOf g k k
        rw [gOf_self]; nlinarith
      have hlow2 := aux_e4_lower hβ0 hβ1 hA0 P hc hM0 hMA hMc hD
      -- the integer side: `ρ₀²_int ≤ qlow ≤ 1/inv`
      set inv := divHi 48 (1 * twoPow 48) t2 + aux_e4_d S 1 + aux_e4_d S 2 + aux_e4_d S 3
        with hinvdef
      have hE : 0 ≤ ∑ k, (if P k then 1 / c k ^ 2 else 0) :=
        Finset.sum_nonneg fun k _ => by
          split_ifs with h
          · exact (one_div_pos.2 (pow_pos (hc k h) 2)).le
          · exact le_rfl
      have hinvR : 0 < ((inv : ℤ) : ℝ) / 2 ^ 48 :=
        lt_of_lt_of_le (by have := one_div_pos.2 hA0; linarith) hD
      have hinvZ : 0 < inv := by
        have : (0 : ℝ) < (inv : ℝ) := (div_pos_iff_of_pos_right aux_e4_S_pos).1 hinvR
        exact_mod_cast this
      have hql := aux_e4_divLo (1 * twoPow 48) inv hinvZ
      rw [e1] at hql
      have hB' := (aux_e4_ile _ _).1 hB
      have hB'' := div_le_div_of_nonneg_right
        (show ((_ : ℤ) : ℝ) ≤ ((_ : ℤ) : ℝ) by exact_mod_cast hB') aux_e4_S_pos.le
      linarith

/-- A leaf that holds certifies every parameter point of its box. -/
theorem leaf_certOK (L : LeafCert) (hL : L.Holds) {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : L.box.Mem ℓ g)
    (hℓ : 1 ≤ ℓ) (hℓτ : ℓ < tau 5) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) : CertOK ℓ g := by
  rcases hL with ⟨_, hgram⟩ | hL1
  · exact Or.inl (gram_sound hgram hmem)
  · have hst : L.st = 1 := hL1.1
    obtain ⟨hG, hcl⟩ := leaf_sound L (Or.inr hL1) hst hmem hℓ hℓτ hg
    exact Or.inr ⟨leafCaps L, hG, hcl⟩

/-- The caps of a sane leaf are positive: `3`, or `min 3 (lo_k/2⁴⁸)` with `lo_k ≥ 2²⁴`
(`leafSane`, `caps_spec`). -/
theorem leafCaps_pos (L : LeafCert) (hsane : leafSane L = true) :
    ∀ k c, leafCaps L k = some c → 0 < c := by
  intro k c hk
  unfold leafSane at hsane
  rcases h : radii 48 L.box (DI.mul 48 L.box.l L.box.l) with _ | ts
  · simp [h] at hsane
  · simp only [h, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsane
    obtain ⟨⟨_, hlen, hts⟩, _⟩ := hsane
    simp only [leafCaps, h, capsR, Option.map_eq_some_iff] at hk
    obtain ⟨c', hc', rfl⟩ := hk
    obtain ⟨_, h0, hspec⟩ := caps_spec L.route ts
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp only [Fin.val_zero, h0] at hc'
      exact absurd hc' (by simp)
    obtain ⟨c'', hc'', hor⟩ := hspec k hk0
    rw [hc''] at hc'
    cases hc'
    have hk4 : (k : ℕ) < ts.length := by rw [hlen]; exact k.isLt
    have hmem : ts.getD k ⟨0, 0, true⟩ ∈ ts := by
      rw [List.getD_eq_getElem _ _ hk4]; exact List.getElem_mem _
    have hlo := hts _ hmem
    have h3 : (0 : ℤ) < Sausage.Cert.Trk.tcap 48 := by
      unfold Sausage.Cert.Trk.tcap Sausage.Cert.Trk.twoPow; norm_num
    have h24 : (0 : ℤ) < Sausage.Cert.Trk.twoPow 24 := by
      unfold Sausage.Cert.Trk.twoPow; norm_num
    have hpos : 0 < c'' := by
      rcases hor with rfl | rfl
      · exact h3
      · unfold Sausage.Cert.Trk.imin
        split_ifs
        · exact h3
        · exact lt_of_lt_of_le h24 hlo
    exact div_pos (by exact_mod_cast hpos) (by positivity)

/-- A leaf that holds certifies every parameter point of its box, with positive caps. -/
theorem leaf_certOK' (L : LeafCert) (hL : L.Holds) {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : L.box.Mem ℓ g)
    (hℓ : 1 ≤ ℓ) (hℓτ : ℓ < tau 5) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) : CertOK' ℓ g := by
  rcases hL with ⟨_, hgram⟩ | hL1
  · exact Or.inl (gram_sound hgram hmem)
  · have hst : L.st = 1 := hL1.1
    have hsane : leafSane L = true := hL1.2.2.2.2.1
    obtain ⟨hG, hcl⟩ := leaf_sound L (Or.inr hL1) hst hmem hℓ hℓτ hg
    exact Or.inr ⟨leafCaps L, leafCaps_pos L hsane, hG, hcl⟩

/-! ### Axiom audit -/

/-- info: 'Sausage.Trk.leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leaf_sound

/-- info: 'Sausage.Trk.leaf_certOK'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms leaf_certOK'

end Sausage.Trk
