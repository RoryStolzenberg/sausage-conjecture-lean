import SausageLean.Trk.Family
import SausageLean.Deep.StarPolar

/-!
# The cap comparison (the general form of `lem:boxcap`), per direction

For `Δ = convexHull {0, w 0..3}` and the shrunk `Δ' = convexHull {0, s k • w k}` with
`0 < s k ≤ 1`, both in a `4`-dimensional `W`, with `ℓ ∈ [1, τ₅)` and the CLEARANCE
`‖Σ β_k (s k • w k)‖² ≥ ρ₀² = τ₅² − ℓ²` on the barycentric simplex (the far face of `Δ'` is outside
the sphere where `f₅` changes sign):
`∫_{Δ' ∩ B(0,1)} f₅(ℓ, ‖p‖) ≤ ∫_{Δ ∩ B(0,1)} f₅(ℓ, ‖p‖)`.

Route: `Δ' ⊆ Δ` (`s k • w k ∈ segment 0 (w k)`); polar coordinates about `0`
(`Deep/StarPolar.integral_star_near` at `d = 5`, `dim W = 4`) for the compact convex sets
`Δ ∩ B`, `Δ' ∩ B` with the exit radii `exitRad` (`t • u ∈ S ↔ t ≤ exitRad S u` for `t > 0`, by
convexity, closedness and `0 ∈ S`; measurable in `u` because `{exitRad ≥ c} = {u | c • u ∈ S}` is
closed for `c > 0`): the integrals are `∫ N₅(R(u)) dσ(u)` and `∫ N₅(R'(u)) dσ(u)`, `R' ≤ R ≤ 1`.
Pointwise: if `R u = 0` then `R' u = 0`; else `R' u ≥ (min_k s k) · R u > 0`, and the exit point
`R'(u) • u` of `Δ' ∩ B` is either on the sphere (`R' = 1 = R`) or the exit point of `Δ'`, which lies
on the far face `convexHull (range (s • w))` (a point `Σ μ_k (s k • w k)` with `Σ μ < 1` is not
the farthest point of the ray), so `R'(u)² ≥ ρ₀²`; then `N₅` is nondecreasing on
`[√ρ₀², ∞)` (`Nprofile_five_mono`), giving `N₅(R') ≤ N₅(R)`. Integrate (`integral_mono`).
Lane `leantrk`, 2026-10-07. Helper: `leantrk-lemmac`.
-/

open Set MeasureTheory Metric

open scoped RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Sausage.Trk

open Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The exit radius of a set along a direction: `sup {t ≥ 0 : t • u ∈ S}` (`0` if that set is
empty or unbounded in the `sSup` sense). -/
def exitRad (S : Set W) (u : W) : ℝ := sSup {t : ℝ | 0 ≤ t ∧ t • u ∈ S}

/-- The ray set `{t ≥ 0 : t • u ∈ S}` of a compact `S ∋ 0` along a unit `u` is nonempty, bounded
above and closed. -/
private lemma aux_lc_ray {S : Set W} (hS : IsCompact S) (h0 : (0 : W) ∈ S) {u : W}
    (hu : ‖u‖ = 1) :
    ({t : ℝ | 0 ≤ t ∧ t • u ∈ S}).Nonempty ∧ BddAbove {t : ℝ | 0 ≤ t ∧ t • u ∈ S} ∧
      IsClosed {t : ℝ | 0 ≤ t ∧ t • u ∈ S} := by
  refine ⟨⟨0, le_rfl, by simpa using h0⟩, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hS.isBounded.exists_norm_le
    refine ⟨C, fun t ht => ?_⟩
    have := hC _ ht.2
    rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1] at this
  · exact isClosed_Ici.inter (hS.isClosed.preimage (continuous_id.smul continuous_const))

/-- For a compact convex `S ∋ 0` and `t > 0`: `t • u ∈ S ↔ t ≤ exitRad S u`. -/
theorem smul_mem_iff_le_exitRad {S : Set W} (hS : IsCompact S) (hc : Convex ℝ S)
    (h0 : (0 : W) ∈ S) {u : W} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    t • u ∈ S ↔ t ≤ exitRad S u := by
  obtain ⟨hne, hbdd, hcl⟩ := aux_lc_ray hS h0 hu
  have hmem := hcl.csSup_mem hne hbdd
  refine ⟨fun h => le_csSup hbdd ⟨ht.le, h⟩, fun h => ?_⟩
  set T := exitRad S u with hT
  have hTpos : 0 < T := ht.trans_le h
  have hmemT : T • u ∈ S := hmem.2
  have := hc.smul_mem_of_zero_mem h0 hmemT (t := t / T)
    ⟨div_nonneg ht.le hTpos.le, (div_le_one hTpos).2 h⟩
  rwa [smul_smul, div_mul_cancel₀ _ hTpos.ne'] at this

theorem exitRad_nonneg {S : Set W} (h0 : (0 : W) ∈ S) (hS : IsCompact S) (u : W) :
    0 ≤ exitRad S u :=
  Real.sSup_nonneg fun _ ht => ht.1

theorem exitRad_le_one {S : Set W} (hS : S ⊆ closedBall 0 1) {u : W} (hu : ‖u‖ = 1) :
    exitRad S u ≤ 1 := by
  refine Real.sSup_le (fun t ht => ?_) zero_le_one
  have := mem_closedBall_zero_iff.1 (hS ht.2)
  rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1] at this

theorem exitRad_mono {S S' : Set W} (hS : IsCompact S) (hc : Convex ℝ S) (h0 : (0 : W) ∈ S)
    (hS' : IsCompact S') (hc' : Convex ℝ S') (h0' : (0 : W) ∈ S') (hsub : S' ⊆ S) {u : W}
    (hu : ‖u‖ = 1) : exitRad S' u ≤ exitRad S u := by
  obtain ⟨hne', -, -⟩ := aux_lc_ray hS' h0' hu
  obtain ⟨-, hbdd, -⟩ := aux_lc_ray hS h0 hu
  exact csSup_le_csSup hbdd hne' fun t ht => ⟨ht.1, hsub ht.2⟩

theorem measurable_exitRad {S : Set W} (hS : IsCompact S) (hc : Convex ℝ S) (h0 : (0 : W) ∈ S) :
    Measurable fun u : sphere (0 : W) 1 => exitRad S (u : W) := by
  refine measurable_of_Ici fun c => ?_
  rcases le_or_gt c 0 with hc0 | hc0
  · convert MeasurableSet.univ
    ext u
    simpa using hc0.trans (exitRad_nonneg h0 hS (u : W))
  · have hset : (fun u : sphere (0 : W) 1 => exitRad S (u : W)) ⁻¹' Ici c =
        (fun u : sphere (0 : W) 1 => c • (u : W)) ⁻¹' S := by
      ext u
      simp only [mem_preimage, mem_Ici]
      exact (smul_mem_iff_le_exitRad hS hc h0 (norm_eq_of_mem_sphere u) hc0).symm
    rw [hset]
    exact (hS.isClosed.preimage (continuous_const.smul continuous_subtype_val)).measurableSet

/-- The exit point of the cone `convexHull {0, w k}` along a direction with positive exit radius
lies on the far face. -/
theorem exitRad_smul_mem_convexHull_range {w : Fin 4 → W} {u : W} (hu : ‖u‖ = 1)
    (hpos : 0 < exitRad (convexHull ℝ (insert 0 (range w))) u) :
    exitRad (convexHull ℝ (insert 0 (range w))) u • u ∈ convexHull ℝ (range w) := by
  set Δ := convexHull ℝ (insert 0 (range w)) with hΔ
  set R := exitRad Δ u with hR
  have hΔc : IsCompact Δ := ((Set.finite_range w).insert 0).isCompact_convexHull ℝ
  have hΔv : Convex ℝ Δ := convex_convexHull ℝ _
  have hΔ0 : (0 : W) ∈ Δ := subset_convexHull ℝ _ (mem_insert _ _)
  have hy : R • u ∈ Δ := (smul_mem_iff_le_exitRad hΔc hΔv hΔ0 hu hpos).2 le_rfl
  have hne : (range w).Nonempty := range_nonempty w
  rw [hΔ, convexHull_insert hne, convexJoin_singleton_left] at hy
  simp only [mem_iUnion] at hy
  obtain ⟨b, hb, hyb⟩ := hy
  rw [segment_eq_image'] at hyb
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := hyb
  simp only [zero_add, sub_zero] at hθ
  -- `R • u = θ • b`
  rcases eq_or_lt_of_le hθ1 with h1 | h1
  · rw [← hθ, h1, one_smul]; exact hb
  exfalso
  have hθpos : 0 < θ := by
    rcases eq_or_lt_of_le hθ0 with h | h
    · rw [← h, zero_smul] at hθ
      have := congrArg norm hθ
      rw [norm_zero, norm_smul, hu, mul_one, Real.norm_of_nonneg hpos.le] at this
      exact absurd this.symm hpos.ne'
    · exact h
  have hb' : (R / θ) • u = b := by
    rw [div_eq_inv_mul, mul_smul, ← hθ, smul_smul, inv_mul_cancel₀ hθpos.ne', one_smul]
  have hbΔ : b ∈ Δ := convexHull_mono (subset_insert _ _) hb
  rw [← hb'] at hbΔ
  have hle := (smul_mem_iff_le_exitRad hΔc hΔv hΔ0 hu (div_pos hpos hθpos)).1 hbΔ
  rw [← hR, div_le_iff₀ hθpos] at hle
  nlinarith

/-- Points of the far face are `Σ β_k • w k` with `β ∈ Δ4`. -/
theorem mem_convexHull_range_iff {w : Fin 4 → W} {y : W} :
    y ∈ convexHull ℝ (range w) ↔ ∃ β ∈ Δ4, y = ∑ k, β k • w k := by
  constructor
  · intro hy
    refine convexHull_min (t := {y | ∃ β ∈ Δ4, y = ∑ k, β k • w k}) ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ⟨fun k => ?_, ?_⟩, ?_⟩
      · by_cases h : k = i
        · subst h; simp
        · simp [h]
      · simp
      · simp [Pi.single_apply, ite_smul]
    · rintro _ ⟨β, ⟨hβ0, hβ1⟩, rfl⟩ _ ⟨β', ⟨hβ0', hβ1'⟩, rfl⟩ a b ha hb hab
      refine ⟨a • β + b • β', ⟨fun k => ?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hβ0 k)) (mul_nonneg hb (hβ0' k))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hβ1, hβ1', hab, mul_one]
      · simp only [Finset.smul_sum, smul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_smul, Finset.sum_add_distrib]
  · rintro ⟨β, ⟨hβ0, hβ1⟩, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hβ0 k) hβ1
      (fun k _ => subset_convexHull ℝ _ (mem_range_self k))

/-- **The cap comparison** (the general form of `lem:boxcap`), per direction.
Paper: `lem:boxcap`, `lem:innermost`. -/
theorem lemmaC (hfr : Module.finrank ℝ W = 4) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓτ : ℓ < tau 5)
    {w : Fin 4 → W} {s : Fin 4 → ℝ} (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    (hcl : ∀ β ∈ Δ4, rho0sq ℓ ≤ ‖∑ k, β k • (s k • w k)‖ ^ 2) :
    ∫ p in convexHull ℝ (insert 0 (range fun k => s k • w k)) ∩ closedBall 0 1, f5 ℓ ‖p‖ ≤
      ∫ p in convexHull ℝ (insert 0 (range w)) ∩ closedBall 0 1, f5 ℓ ‖p‖ := by
  have hℓ0 : 0 < ℓ := by linarith
  set w' : Fin 4 → W := fun k => s k • w k with hw'
  set Δ := convexHull ℝ (insert 0 (range w)) with hΔ
  set Δ' := convexHull ℝ (insert 0 (range w')) with hΔ'
  set B := closedBall (0 : W) 1 with hB
  have hΔc : IsCompact Δ := ((Set.finite_range w).insert 0).isCompact_convexHull ℝ
  have hΔc' : IsCompact Δ' := ((Set.finite_range w').insert 0).isCompact_convexHull ℝ
  have hΔv : Convex ℝ Δ := convex_convexHull ℝ _
  have hΔv' : Convex ℝ Δ' := convex_convexHull ℝ _
  have hΔ0 : (0 : W) ∈ Δ := subset_convexHull ℝ _ (mem_insert _ _)
  have hΔ0' : (0 : W) ∈ Δ' := subset_convexHull ℝ _ (mem_insert _ _)
  have hSc : IsCompact (Δ ∩ B) := hΔc.inter_right isClosed_closedBall
  have hSc' : IsCompact (Δ' ∩ B) := hΔc'.inter_right isClosed_closedBall
  have hSv : Convex ℝ (Δ ∩ B) := hΔv.inter (convex_closedBall 0 1)
  have hSv' : Convex ℝ (Δ' ∩ B) := hΔv'.inter (convex_closedBall 0 1)
  have hS0 : (0 : W) ∈ Δ ∩ B := ⟨hΔ0, mem_closedBall_self zero_le_one⟩
  have hS0' : (0 : W) ∈ Δ' ∩ B := ⟨hΔ0', mem_closedBall_self zero_le_one⟩
  -- `Δ' ⊆ Δ`
  have hsub : Δ' ⊆ Δ := by
    refine convexHull_min ?_ hΔv
    rintro _ (rfl | ⟨k, rfl⟩)
    · exact hΔ0
    · exact hΔv.smul_mem_of_zero_mem hΔ0
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self k))) ⟨(hs0 k).le, hs1 k⟩
  have hsubS : Δ' ∩ B ⊆ Δ ∩ B := inter_subset_inter_left _ hsub
  -- `λ • Δ ⊆ Δ'` for `λ = min_k s k`
  set lam := Finset.univ.inf' Finset.univ_nonempty s with hlam
  have hlam0 : 0 < lam := (Finset.lt_inf'_iff _).2 fun k _ => hs0 k
  have hlam1 : ∀ k, lam ≤ s k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  have hscale : ∀ y ∈ Δ, lam • y ∈ Δ' := by
    intro y hy
    refine convexHull_min (t := (fun z => lam • z) ⁻¹' Δ') ?_ (hΔv'.smul_preimage lam) hy
    rintro _ (rfl | ⟨k, rfl⟩)
    · simpa using hΔ0'
    · change lam • w k ∈ Δ'
      have hk : w' k ∈ Δ' := subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self k))
      have := hΔv'.smul_mem_of_zero_mem hΔ0' hk (t := lam / s k)
        ⟨div_nonneg hlam0.le (hs0 k).le, (div_le_one (hs0 k)).2 (hlam1 k)⟩
      rwa [hw', smul_smul, div_mul_cancel₀ _ (hs0 k).ne'] at this
  -- the radial functions
  set R : sphere (0 : W) 1 → ℝ := fun u => exitRad (Δ ∩ B) (u : W) with hRdef
  set R' : sphere (0 : W) 1 → ℝ := fun u => exitRad (Δ' ∩ B) (u : W) with hR'def
  have hRm : Measurable R := measurable_exitRad hSc hSv hS0
  have hRm' : Measurable R' := measurable_exitRad hSc' hSv' hS0'
  have hR0 : ∀ u, 0 ≤ R u := fun u => exitRad_nonneg hS0 hSc _
  have hR0' : ∀ u, 0 ≤ R' u := fun u => exitRad_nonneg hS0' hSc' _
  have hR1 : ∀ u, R u ≤ 1 := fun u => exitRad_le_one inter_subset_right (norm_eq_of_mem_sphere u)
  have hR1' : ∀ u, R' u ≤ 1 :=
    fun u => exitRad_le_one inter_subset_right (norm_eq_of_mem_sphere u)
  have hstar : ∀ u : sphere (0 : W) 1, ∀ t : ℝ, 0 < t → (t • (u : W) ∈ Δ ∩ B ↔ t ≤ R u) :=
    fun u t ht => smul_mem_iff_le_exitRad hSc hSv hS0 (norm_eq_of_mem_sphere u) ht
  have hstar' : ∀ u : sphere (0 : W) 1, ∀ t : ℝ, 0 < t → (t • (u : W) ∈ Δ' ∩ B ↔ t ≤ R' u) :=
    fun u t ht => smul_mem_iff_le_exitRad hSc' hSv' hS0' (norm_eq_of_mem_sphere u) ht
  have hfr' : Module.finrank ℝ W = 5 - 1 := hfr
  have hP := integral_star_near (d := 5) (by norm_num) hfr' hSc.isClosed.measurableSet
    inter_subset_right hRm hR0 hR1 hstar hℓ0
  have hP' := integral_star_near (d := 5) (by norm_num) hfr' hSc'.isClosed.measurableSet
    inter_subset_right hRm' hR0' hR1' hstar' hℓ0
  have e : ∀ S : Set W, ∫ p in S, f5 ℓ ‖p‖ =
      ∫ p in S, (1 - T 5 * (ℓ ^ 2 + ‖p‖ ^ 2) ^ (-((5 : ℕ) : ℝ) / 2)) := fun S => by
    congr 1
  rw [e, e, hP, hP']
  -- integrability
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_Nprofile 5 hℓ0).continuousOn
  have hint : ∀ Q : sphere (0 : W) 1 → ℝ, Measurable Q → (∀ u, 0 ≤ Q u) → (∀ u, Q u ≤ 1) →
      Integrable (fun u => Nprofile 5 ℓ (Q u)) ((volume : Measure W).toSphere) :=
    fun Q hQ hQ0 hQ1 => Integrable.of_bound
      ((continuous_Nprofile 5 hℓ0).measurable.comp hQ).aestronglyMeasurable M
      (ae_of_all _ fun u => hM _ ⟨hQ0 u, hQ1 u⟩)
  refine integral_mono (hint R' hRm' hR0' hR1') (hint R hRm hR0 hR1) fun u => ?_
  dsimp only
  -- the pointwise comparison
  have hu := norm_eq_of_mem_sphere u
  have hRR : R' u ≤ R u := exitRad_mono hSc hSv hS0 hSc' hSv' hS0' hsubS hu
  rcases eq_or_lt_of_le (hR0 u) with h0 | hRpos
  · rw [le_antisymm hRR (by rw [← h0]; exact hR0' u)]
  have hR'pos : 0 < R' u := by
    have hmem : R u • (u : W) ∈ Δ ∩ B := (hstar u _ hRpos).2 le_rfl
    have hlR : 0 < lam * R u := mul_pos hlam0 hRpos
    have hmem' : (lam * R u) • (u : W) ∈ Δ' ∩ B := by
      refine ⟨?_, ?_⟩
      · rw [mul_smul]; exact hscale _ hmem.1
      · rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg hlR.le]
        have := hlam1 0
        have := hs1 0
        have := hR1 u
        nlinarith
    exact hlR.trans_le ((hstar' u _ hlR).1 hmem')
  rcases eq_or_lt_of_le (hR1' u) with h1 | h1
  · rw [le_antisymm (hR1 u) (h1 ▸ hRR), h1]
  -- the exit point of `Δ' ∩ B` is the exit point of `Δ'`
  have hE : exitRad Δ' (u : W) = R' u := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have ht : R' u < min (exitRad Δ' (u : W)) 1 := lt_min hlt h1
      have htpos : 0 < min (exitRad Δ' (u : W)) 1 := hR'pos.trans ht
      have hmem : min (exitRad Δ' (u : W)) 1 • (u : W) ∈ Δ' ∩ B := by
        refine ⟨(smul_mem_iff_le_exitRad hΔc' hΔv' hΔ0' hu htpos).2 (min_le_left _ _), ?_⟩
        rw [mem_closedBall_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg htpos.le]
        exact min_le_right _ _
      exact absurd ((hstar' u _ htpos).1 hmem) (not_le.2 ht)
    · exact exitRad_mono hΔc' hΔv' hΔ0' hSc' hSv' hS0' inter_subset_left hu
  have hface : exitRad Δ' (u : W) • (u : W) ∈ convexHull ℝ (range w') :=
    exitRad_smul_mem_convexHull_range hu (by rw [hE]; exact hR'pos)
  rw [hE] at hface
  obtain ⟨β, hβ, hβeq⟩ := mem_convexHull_range_iff.1 hface
  have hρ : rho0sq ℓ ≤ R' u ^ 2 := by
    have h := hcl β hβ
    have hn : ‖∑ k, β k • (s k • w k)‖ = R' u := by
      rw [show (∑ k, β k • (s k • w k)) = R' u • (u : W) from hβeq.symm, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (hR0' u)]
    rwa [hn] at h
  exact Nprofile_five_mono hℓ0 (hR0' u) hRR hρ

/-! ### Axiom audit -/

/-- info: 'Sausage.Trk.lemmaC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemmaC

end Sausage.Trk
