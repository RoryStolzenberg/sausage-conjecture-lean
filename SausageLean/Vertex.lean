import SausageLean.LocalInequality

/-!
# `thm:local` (b) with "vertex of `conv C`"

`thm:local` (b) assumes that `c_i` is a vertex of `conv C`. `local_inequality` states (b) with
`0 < θ_i` in its place, which `lem:neighbours` (c) shows is the same condition. This module proves
that equivalence and states (b) in the paper's words:

* `theta_eq_zero_iff_mem_convexHull_sdiff`: `θ_i = 0` iff `c_i ∈ conv (C ∖ {c_i})`, from
  `theta_eq_zero_iff_centres` (`θ_i = 0` iff `0` is a convex combination of the unit directions
  to the other centres);
* `theta_pos_iff_vertex`: `lem:neighbours` (c), with "vertex" read as `c_i ∉ conv (C ∖ {c_i})`,
  the reading of the paper's own proof of (c) ("Otherwise `0 = Σ λ_j y_j` with `λ_j ≥ 0` and
  `Σ λ_j = 1`");
* `local_inequality_vertex`: `thm:local` (b) as the paper states it.

The two equivalence proofs were first written as elaborated probes for the statement-fidelity
review of 2026-10-22 and are carried over unchanged.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage

/-- `θ_i = 0` iff `c_i` is a convex combination of the other centres (`d ≥ 1`, `c_i ∈ C`).
Paper: `lem:neighbours` (c). -/
theorem theta_eq_zero_iff_mem_convexHull_sdiff {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d}
    (hc : c ∈ C) :
    theta C c = 0 ↔ c ∈ convexHull ℝ ((C : Set (E d)) \ {c}) := by
  classical
  rw [theta_eq_zero_iff_centres hd C hc, ← Finset.coe_erase]
  constructor
  · intro h0
    obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.1 h0
    set D := (C.erase c).image (dir c) with hD
    have hrep : ∀ η ∈ D, ∃ b ∈ C.erase c, dir c b = η := fun η hη => Finset.mem_image.1 hη
    choose! rep hmem hdir using hrep
    have hrc : ∀ η ∈ D, rep η ≠ c := fun η hη => Finset.ne_of_mem_erase (hmem η hη)
    have hnpos : ∀ η ∈ D, 0 < ‖rep η - c‖⁻¹ := fun η hη =>
      inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 (hrc η hη)))
    set lam : E d → ℝ := fun η => w η * ‖rep η - c‖⁻¹ with hlam
    have hlam0 : ∀ η ∈ D, 0 ≤ lam η := fun η hη => mul_nonneg (hw0 η hη) (hnpos η hη).le
    set S := ∑ η ∈ D, lam η with hS
    have hSpos : 0 < S := by
      rcases (Finset.sum_nonneg hlam0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hlam0).1 h.symm
        have : ∑ η ∈ D, w η = 0 := Finset.sum_eq_zero fun η hη =>
          (mul_eq_zero.1 (hz η hη)).resolve_right (hnpos η hη).ne'
        rw [hw1] at this; exact one_ne_zero this
    -- `Σ w η • η = 0` rewritten through the representatives: `Σ lam η • (rep η − c) = 0`
    have h1 : ∑ η ∈ D, lam η • (rep η - c) = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun η hη => ?_
      simp only [hlam, mul_smul]
      have : η = ‖rep η - c‖⁻¹ • (rep η - c) :=
        calc η = dir c (rep η) := (hdir η hη).symm
          _ = ‖rep η - c‖⁻¹ • (rep η - c) := rfl
      rw [← this]
    have h2 : ∑ η ∈ D, lam η • rep η = S • c := by
      have := h1
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at this
      exact sub_eq_zero.1 this
    have h3' : ∀ η ∈ D, (lam η / S) • rep η = S⁻¹ • (lam η • rep η) := fun η _ => by
      rw [div_eq_inv_mul, mul_smul]
    have h3 : ∑ η ∈ D, (lam η / S) • rep η = c := by
      rw [Finset.sum_congr rfl h3', ← Finset.smul_sum, h2, smul_smul, inv_mul_cancel₀ hSpos.ne',
        one_smul]
    have hmem' : (∑ η ∈ D, (lam η / S) • rep η) ∈
        convexHull ℝ ((C.erase c : Finset (E d)) : Set (E d)) :=
      (convex_convexHull ℝ _).sum_mem (fun η hη => div_nonneg (hlam0 η hη) hSpos.le)
        (by rw [← Finset.sum_div, div_self hSpos.ne'])
        (fun η hη => subset_convexHull ℝ _ (Finset.mem_coe.2 (hmem η hη)))
    rwa [h3] at hmem'
  · intro h
    obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.1 h
    have hnpos : ∀ b ∈ C.erase c, 0 < ‖b - c‖ := fun b hb =>
      norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hb))
    set lam : E d → ℝ := fun b => w b * ‖b - c‖ with hlam
    have hlam0 : ∀ b ∈ C.erase c, 0 ≤ lam b := fun b hb => mul_nonneg (hw0 b hb) (hnpos b hb).le
    set S := ∑ b ∈ C.erase c, lam b with hS
    have hSpos : 0 < S := by
      rcases (Finset.sum_nonneg hlam0).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hlam0).1 h.symm
        have : ∑ b ∈ C.erase c, w b = 0 := Finset.sum_eq_zero fun b hb =>
          (mul_eq_zero.1 (hz b hb)).resolve_right (hnpos b hb).ne'
        rw [hw1] at this; exact one_ne_zero this
    -- `Σ lam b • dir c b = Σ w b • (b − c) = c − c = 0`
    have h1 : ∑ b ∈ C.erase c, lam b • dir c b = 0 := by
      have : ∀ b ∈ C.erase c, lam b • dir c b = w b • (b - c) := fun b hb => by
        simp only [hlam, dir, smul_smul, mul_assoc, mul_inv_cancel₀ (hnpos b hb).ne', mul_one]
      rw [Finset.sum_congr rfl this]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, hw1, one_smul,
        sub_self]
    have h3' : ∀ b ∈ C.erase c, (lam b / S) • dir c b = S⁻¹ • (lam b • dir c b) := fun b _ => by
      rw [div_eq_inv_mul, mul_smul]
    have h3 : ∑ b ∈ C.erase c, (lam b / S) • dir c b = 0 := by
      rw [Finset.sum_congr rfl h3', ← Finset.smul_sum, h1, smul_zero]
    have hmem' : (∑ b ∈ C.erase c, (lam b / S) • dir c b) ∈
        convexHull ℝ (((C.erase c).image (dir c) : Finset (E d)) : Set (E d)) :=
      (convex_convexHull ℝ _).sum_mem (fun b hb => div_nonneg (hlam0 b hb) hSpos.le)
        (by rw [← Finset.sum_div, div_self hSpos.ne'])
        (fun b hb => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb)))
    rwa [h3] at hmem'

/-- **`lem:neighbours` (c)**: `θ_i > 0` iff `c_i` is a vertex of `conv C`, i.e. not in the convex
hull of the other centres (`d ≥ 1`, `c_i ∈ C`). -/
theorem theta_pos_iff_vertex {d : ℕ} (hd : 1 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C) :
    0 < theta C c ↔ c ∉ convexHull ℝ ((C : Set (E d)) \ {c}) := by
  rw [← theta_eq_zero_iff_mem_convexHull_sdiff hd C hc]
  have h0 : 0 ≤ theta C c := measureReal_nonneg
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne h0 (Ne.symm h)⟩

/-- **`thm:local` (b), in the paper's words**: let `d ≥ 5` and `C` the centre set of a packing of
unit balls in `ℝ^d`; if `c_i` is a vertex of `conv C` and its Voronoi cell has at least two facets
(`m_i ≥ 2` facet neighbours), then `μ_i > 0`. It is `local_inequality` (b) through
`theta_pos_iff_vertex`. -/
theorem local_inequality_vertex {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) (hv : c ∉ convexHull ℝ ((C : Set (E d)) \ {c}))
    (hm : 2 ≤ numClaimants C c) : 0 < mu C c :=
  (local_inequality hd hC hc).2 ((theta_pos_iff_vertex (by omega) C hc).2 hv) hm

end Sausage
