import SausageLean.Deep.Bridge

/-!
# (R_n): the circumradius bound for `n` centres of a packing (`lem:circum`)

`n` centres of a packing (pairwise `≥ 2` apart) at a common distance `r` from a point `z`
satisfy `2(n−1)/n ≤ r²`:
`Σ_{x,y ∈ S} ‖x − y‖² = 2n Σ_x ‖x − z‖² − 2 ‖Σ_x (x − z)‖² ≤ 2n² r²`, and the left side is
`≥ 4 n(n−1)` (ordered pairs of distinct centres). This is Rogers 1958 p. 611's LEMMA at
`i = n − 1`, re-proved by the
Blichfeldt sum as `Deep/Bridge.lean`'s (R3) is for `n = 4`.

Wall form: a point `p` of the wall of claimant `b` that is tight for `k` DISTINCT claimant rows
is equidistant from `k + 2` centres (`c`, `b`, and the `k` claimants), so
`2(k+1)/(k+2) ≤ ℓ² + ‖p‖²` (`k = 1..4`: `4/3, 3/2, 8/5, 5/3`). Lane `leantrk`, 2026-10-07.
Helper: `leantrk-circum`.
-/

open Set Finset

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

open Sausage.Deep

/-- **(R_n)**: `n ≥ 1` centres of a packing at a common distance `r` from `z` have
`2(n−1)/n ≤ r²`. -/
theorem circum_bound {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {S : Finset (E d)}
    (hS : S ⊆ C) (hn : 0 < S.card) {z : E d} {r : ℝ} (hr : ∀ x ∈ S, dist z x = r) :
    2 * ((S.card : ℝ) - 1) / S.card ≤ r ^ 2 := by
  have hu : ∀ x ∈ S, ‖x - z‖ = r := by
    intro x hx; rw [← dist_eq_norm, dist_comm]; exact hr x hx
  have hterm : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ^ 2 = 2 * r ^ 2 - 2 * ⟪x - z, y - z⟫ := by
    intro x hx y hy
    rw [show x - y = (x - z) - (y - z) by abel, norm_sub_sq_real, hu x hx, hu y hy]; ring
  -- Upper bound: `Σ_{x,y} ‖x − y‖² = 2 n² r² − 2 ‖Σ_x (x − z)‖² ≤ 2 n² r²`.
  have hsum : ∑ x ∈ S, ∑ y ∈ S, ‖x - y‖ ^ 2 =
      (S.card : ℝ) * S.card * (2 * r ^ 2) - 2 * ‖∑ x ∈ S, (x - z)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  -- Lower bound: each row has `n − 1` off-diagonal terms, each `≥ 4`.
  have hrow : ∀ x ∈ S, ((S.card : ℝ) - 1) * 4 ≤ ∑ y ∈ S, ‖x - y‖ ^ 2 := by
    intro x hx
    rw [← Finset.add_sum_erase S _ hx, sub_self, norm_zero]
    have h4 : ∀ y ∈ S.erase x, (4 : ℝ) ≤ ‖x - y‖ ^ 2 := by
      intro y hy
      obtain ⟨hyx, hyS⟩ := Finset.mem_erase.1 hy
      have h2 := hC x (hS hx) y (hS hyS) (Ne.symm hyx)
      rw [dist_eq_norm] at h2
      nlinarith [norm_nonneg (x - y)]
    have := Finset.card_nsmul_le_sum (S.erase x) _ 4 h4
    rw [Finset.card_erase_of_mem hx, nsmul_eq_mul, Nat.cast_pred hn] at this
    linarith
  have hlow : (S.card : ℝ) * (((S.card : ℝ) - 1) * 4) ≤ ∑ x ∈ S, ∑ y ∈ S, ‖x - y‖ ^ 2 := by
    have := Finset.card_nsmul_le_sum S _ _ hrow
    rwa [nsmul_eq_mul] at this
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast hn
  have hsq : 0 ≤ ‖∑ x ∈ S, (x - z)‖ ^ 2 := sq_nonneg _
  rw [div_le_iff₀ hnpos]
  have key : (S.card : ℝ) * (2 * ((S.card : ℝ) - 1)) ≤ (S.card : ℝ) * (r ^ 2 * S.card) := by
    nlinarith
  exact le_of_mul_le_mul_left key hnpos

/-- **(R_k), wall form**: a point of the wall of `b` tight for the `k = B.card` distinct claimant
rows of `B` has `2(k+1)/(k+2) ≤ ℓ_b² + ‖p‖²`. (`tight_iff_dist_eq`, `wallFoot_add_mem_bisector`,
`norm_sq_wallFoot_add` of `Deep/Bridge.lean`, `NearPart.lean`.) -/
theorem tight_bound {d : ℕ} {C : Finset (E d)} (hC : IsPacking C) {c : E d} (hc : c ∈ C)
    {b : E d} (hb : b ∈ claimants C c) {B : Finset (E d)} (hB : B ⊆ rowIdx C c b)
    {p : (ℝ ∙ dir c b)ᗮ} (hp : ∀ b' ∈ B, tight (rowM c b) (rowH c b) b' p) :
    2 * ((B.card : ℝ) + 1) / (B.card + 2) ≤ wallDist c b ^ 2 + ‖p‖ ^ 2 := by
  classical
  obtain ⟨hbC, hbc, -⟩ := (Finset.mem_filter.1 hb).2
  have hBcl : ∀ b' ∈ B, b' ∈ claimants C c ∧ b' ≠ b := by
    intro b' hb'
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (hB hb')
    exact ⟨h2, h1⟩
  have hBC : ∀ b' ∈ B, b' ∈ C ∧ b' ≠ c := by
    intro b' hb'
    obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 (hBcl b' hb').1).2
    exact ⟨h1, h2⟩
  set x : E d := wallFoot c b + (p : E d) with hx
  set S : Finset (E d) := insert c (insert b B) with hSdef
  have hbB : b ∉ B := fun h => (hBcl b h).2 rfl
  have hcbB : c ∉ insert b B := by
    rw [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hbc, fun h => (hBC c h).2 rfl⟩
  have hcard : S.card = B.card + 2 := by
    rw [hSdef, Finset.card_insert_of_notMem hcbB, Finset.card_insert_of_notMem hbB]
  have hSC : S ⊆ C := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hc
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hbC
    exact (hBC y hy).1
  have hr : ∀ y ∈ S, dist x y = dist x c := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rfl
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (wallFoot_add_mem_bisector c hbc p).symm
    exact ((tight_iff_dist_eq (hBC y hy).2 p).1 (hp y hy)).symm
  have hbound := circum_bound hC hSC (by rw [hcard]; omega) hr
  rw [dist_eq_norm, norm_sq_wallFoot_add hbc, hcard] at hbound
  push_cast at hbound
  convert hbound using 2; ring

/-- The four constants of the innermost family: `rk2 k = 2(k+2)/(k+3)` for `k = 0..3`
(`c₂..c₅`), i.e. `4/3, 3/2, 8/5, 5/3`. -/
def rk2 : Fin 4 → ℝ := ![4 / 3, 3 / 2, 8 / 5, 5 / 3]

theorem rk2_eq (k : Fin 4) : rk2 k = 2 * ((k : ℝ) + 2) / ((k : ℝ) + 3) := by
  fin_cases k <;> simp [rk2] <;> norm_num

/-- Every `rk2 k ≤ 5/3 < 2`. -/
theorem rk2_le (k : Fin 4) : rk2 k ≤ 5 / 3 := by
  fin_cases k <;> simp [rk2] <;> norm_num

/-- Every `rk2 k ≥ 4/3`. -/
theorem four_thirds_le_rk2 (k : Fin 4) : 4 / 3 ≤ rk2 k := by
  fin_cases k <;> simp [rk2] <;> norm_num

/-- info: 'Sausage.Trk.circum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circum_bound

/-- info: 'Sausage.Trk.tight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tight_bound

end Sausage.Trk
