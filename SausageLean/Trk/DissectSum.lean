import SausageLean.Trk.DissectCover
import SausageLean.Trk.DissectDisjoint

/-!
# The dissection sum: `∫_{rows ∩ B} f = Σ_{distinct simplices Δ} ∫_{Δ ∩ B} f`
(`ssec:rogers`)

`rows = ⋃_{L ∈ flags} simplex L` (`rows_subset_iUnion_simplex`, `simplex_subset_rows`), the
DISTINCT simplices (the image `(flags n s).image (simplex s m h)`, which absorbs duplicate rows)
are pairwise a.e.-disjoint (`volume_simplex_inter_eq_zero`) and measurable
(`measurableSet_simplex`), so the integral over `rows ∩ B` of an integrable `f` is the finite sum
over the image (`MeasureTheory.integral_iUnion_ae` on the subtype of the image, or
`integral_biUnion_finset` after removing the null overlaps with `setIntegral_congr_set`).
Consequence: non-negativity on every simplex gives non-negativity on `rows ∩ B`.
Lane `leantrk`, 2026-10-07. Helper: `leantrk-sum`.
-/

open Set MeasureTheory

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

open Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {m : ι → W} {h : ι → ℝ}

/-- **The dissection sum.** -/
theorem integral_rows_eq_sum {n : ℕ} (hfr : Module.finrank ℝ W = n)
    (hb : Bornology.IsBounded (rows s m h)) {B : Set W} (hB : MeasurableSet B) {f : W → ℝ}
    (hf : IntegrableOn f (rows s m h)) :
    ∫ p in rows s m h ∩ B, f p =
      ∑ Δ ∈ (flags n s).image (simplex s m h), ∫ p in Δ ∩ B, f p := by
  classical
  set D := (flags n s).image (simplex s m h) with hD
  -- (1) the union of the pieces is `rows ∩ B`
  have hunion : (⋃ i : ↥D, (i : Set W) ∩ B) = rows s m h ∩ B := by
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      obtain ⟨L, -, hL⟩ := Finset.mem_image.1 i.2
      rw [← hL]
      exact inter_subset_inter_left _ (simplex_subset_rows L)
    · rintro p ⟨hp, hpB⟩
      have := rows_subset_iUnion_simplex hfr hb hp
      simp only [mem_iUnion] at this
      obtain ⟨L, hL, hpL⟩ := this
      exact mem_iUnion.2 ⟨⟨simplex s m h L, Finset.mem_image_of_mem _ hL⟩, hpL, hpB⟩
  -- (2) the pieces are pairwise a.e.-disjoint
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun i : ↥D => (i : Set W) ∩ B) := by
    intro i j hij
    obtain ⟨L, hL, hLi⟩ := Finset.mem_image.1 i.2
    obtain ⟨L', hL', hLj⟩ := Finset.mem_image.1 j.2
    have hne : simplex s m h L ≠ simplex s m h L' := by
      rw [hLi, hLj]; exact fun e => hij (Subtype.ext e)
    have h0 := volume_simplex_inter_eq_zero hfr hL hL' hne
    rw [hLi, hLj] at h0
    change volume (((i : Set W) ∩ B) ∩ ((j : Set W) ∩ B)) = 0
    exact measure_mono_null (fun x (hx : x ∈ ((i : Set W) ∩ B) ∩ ((j : Set W) ∩ B)) =>
      (⟨hx.1.1, hx.2.1⟩ : x ∈ (i : Set W) ∩ (j : Set W))) h0
  -- (3) measurability
  have hmeas : ∀ i : ↥D, NullMeasurableSet ((i : Set W) ∩ B) volume := by
    intro i
    obtain ⟨L, -, hL⟩ := Finset.mem_image.1 i.2
    rw [← hL]
    exact ((measurableSet_simplex L).inter hB).nullMeasurableSet
  -- (4) integrability on the union
  have hint : IntegrableOn f (⋃ i : ↥D, (i : Set W) ∩ B) volume := by
    rw [hunion]; exact hf.mono_set inter_subset_left
  have key := integral_iUnion_ae hmeas hdisj hint
  rw [hunion] at key
  rw [key, tsum_fintype]
  exact Finset.sum_coe_sort D (fun Δ => ∫ p in Δ ∩ B, f p)

/-- Non-negativity on every flag's simplex gives non-negativity on `rows ∩ B`. -/
theorem integral_rows_nonneg {n : ℕ} (hfr : Module.finrank ℝ W = n)
    (hb : Bornology.IsBounded (rows s m h)) {B : Set W} (hB : MeasurableSet B) {f : W → ℝ}
    (hf : IntegrableOn f (rows s m h))
    (hpos : ∀ L ∈ flags n s, 0 ≤ ∫ p in simplex s m h L ∩ B, f p) :
    0 ≤ ∫ p in rows s m h ∩ B, f p := by
  rw [integral_rows_eq_sum hfr hb hB hf]
  refine Finset.sum_nonneg fun Δ hΔ => ?_
  obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hΔ
  exact hpos L hL

/-- info: 'Sausage.Trk.integral_rows_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_rows_nonneg

end Sausage.Trk
