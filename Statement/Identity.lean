import Statement.Standalone
import SausageLean.Basic
import SausageLean.Cells
import SausageLean.Claimants

/-!
# Identity: the standalone statements are the formalization's statements

`Statement/Standalone.lean` defines its objects from Mathlib alone and states the four top
theorems. This file imports it together with the formalization's definitions modules
(`SausageLean.Basic`, `SausageLean.Cells`, `SausageLean.Claimants`; not the root, and nothing
that proves the theorems) and proves:

* §1, one lemma per standalone definition: it EQUALS the formalization's. All but two are `rfl`
  (the bodies are the same terms). The two exceptions are written in the paper's words rather
  than the formalization's:
  - `normalCone` tests the centres `c_j` (`def:cell` (c)), the formalization's tests every
    point of `conv C`; equal by `Sausage.normalCone_eq_of_generators`, hence so are `theta`
    and `mu`;
  - `IsVertex C c` ("`c` is a vertex of `conv C`", `thm:local`) is not a definition of the
    formalization, which states `thm:local` with `0 < θ_i` instead; `isVertex_iff_theta_pos`
    proves them equivalent for `c ∈ C` (`lem:neighbours` (c)).
  Two bridges to Mathlib's own notions: `isVertex_iff_mem_extremePoints` (`IsVertex C c` iff `c` is
  an extreme point of `conv C`) and `volume_closedBall_eq_kappa` (`kappa d` is the volume of the
  unit ball).
* §2, one theorem per statement: the standalone statement `=` the formalization's, written out
  over the formalization's definitions. A separate checker, run outside the library build,
  confirms that each right-hand side is `Expr.equal` to the type stored in the compiled theorem
  (`SausageLean.Statement`, `SausageLean.LocalInequality`), read from the `.olean` without
  importing it. Two are `rfl`;
  `mu_nonneg` and `local_inequality` go through §1's two exceptions.
-/

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace StatementIdentity

/-! ## §1. Definitions -/

theorem E_eq (d : ℕ) : Standalone.E d = Sausage.E d := rfl

theorem kappa_eq : Standalone.kappa = Sausage.kappa := rfl

theorem K_eq : Standalone.K = Sausage.K := rfl

theorem isPacking_eq : @Standalone.IsPacking = @Sausage.IsPacking := rfl

theorem hullBody_eq : @Standalone.hullBody = @Sausage.hullBody := rfl

theorem sausageBound_eq : Standalone.sausageBound = Sausage.sausageBound := rfl

theorem isSausage_eq : @Standalone.IsSausage = @Sausage.IsSausage := rfl

theorem omega_eq : Standalone.omega = Sausage.omega := rfl

theorem voronoiCell_eq : @Standalone.voronoiCell = @Sausage.voronoiCell := rfl

theorem cellPiece_eq : @Standalone.cellPiece = @Sausage.cellPiece := rfl

theorem bisector_eq : @Standalone.bisector = @Sausage.bisector := rfl

theorem isFacetNeighbour_eq : @Standalone.IsFacetNeighbour = @Sausage.IsFacetClaimant := rfl

theorem numFacetNeighbours_eq : @Standalone.numFacetNeighbours = @Sausage.numClaimants := rfl

/-- The normal cone over the centres equals the formalization's normal cone over `conv C`. -/
theorem normalCone_eq : @Standalone.normalCone = @Sausage.normalCone := by
  funext d C c
  exact (Sausage.normalCone_eq_of_generators C c).symm

theorem theta_eq : @Standalone.theta = @Sausage.theta := by
  funext d C c
  simp only [Standalone.theta, Sausage.theta, normalCone_eq, omega_eq]

theorem mu_eq : @Standalone.mu = @Sausage.mu := by
  funext d C c
  simp only [Standalone.mu, Sausage.mu, theta_eq, K_eq, kappa_eq, cellPiece_eq]

/-- `θ_i = 0` iff `c_i` is a convex combination of the other centres, from
`Sausage.theta_eq_zero_iff_centres` (`θ_i = 0` iff `0` is a convex combination of the unit
directions to the other centres). The same proof is `Sausage.theta_eq_zero_iff_mem_convexHull_sdiff`
in `SausageLean.Vertex` (both were first written for the statement-fidelity review of 2026-10-22);
it is repeated here because this file imports no module that proves the theorems. -/
theorem theta_eq_zero_iff_mem_convexHull_sdiff {d : ℕ} (hd : 1 ≤ d) (C : Finset (Sausage.E d))
    {c : Sausage.E d} (hc : c ∈ C) :
    Sausage.theta C c = 0 ↔ c ∈ convexHull ℝ ((C : Set (Sausage.E d)) \ {c}) := by
  classical
  rw [Sausage.theta_eq_zero_iff_centres hd C hc, ← Finset.coe_erase]
  constructor
  · intro h0
    obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.1 h0
    set D := (C.erase c).image (Sausage.dir c) with hD
    have hrep : ∀ η ∈ D, ∃ b ∈ C.erase c, Sausage.dir c b = η := fun η hη =>
      Finset.mem_image.1 hη
    choose! rep hmem hdir using hrep
    have hrc : ∀ η ∈ D, rep η ≠ c := fun η hη => Finset.ne_of_mem_erase (hmem η hη)
    have hnpos : ∀ η ∈ D, 0 < ‖rep η - c‖⁻¹ := fun η hη =>
      inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 (hrc η hη)))
    set lam : Sausage.E d → ℝ := fun η => w η * ‖rep η - c‖⁻¹ with hlam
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
    have h1 : ∑ η ∈ D, lam η • (rep η - c) = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun η hη => ?_
      simp only [hlam, mul_smul]
      have : η = ‖rep η - c‖⁻¹ • (rep η - c) :=
        calc η = Sausage.dir c (rep η) := (hdir η hη).symm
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
        convexHull ℝ ((C.erase c : Finset (Sausage.E d)) : Set (Sausage.E d)) :=
      (convex_convexHull ℝ _).sum_mem (fun η hη => div_nonneg (hlam0 η hη) hSpos.le)
        (by rw [← Finset.sum_div, div_self hSpos.ne'])
        (fun η hη => subset_convexHull ℝ _ (Finset.mem_coe.2 (hmem η hη)))
    rwa [h3] at hmem'
  · intro h
    obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.1 h
    have hnpos : ∀ b ∈ C.erase c, 0 < ‖b - c‖ := fun b hb =>
      norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hb))
    set lam : Sausage.E d → ℝ := fun b => w b * ‖b - c‖ with hlam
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
    have h1 : ∑ b ∈ C.erase c, lam b • Sausage.dir c b = 0 := by
      have : ∀ b ∈ C.erase c, lam b • Sausage.dir c b = w b • (b - c) := fun b hb => by
        simp only [hlam, Sausage.dir, smul_smul, mul_assoc, mul_inv_cancel₀ (hnpos b hb).ne',
          mul_one]
      rw [Finset.sum_congr rfl this]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, hw1, one_smul,
        sub_self]
    have h3' : ∀ b ∈ C.erase c, (lam b / S) • Sausage.dir c b =
        S⁻¹ • (lam b • Sausage.dir c b) := fun b _ => by
      rw [div_eq_inv_mul, mul_smul]
    have h3 : ∑ b ∈ C.erase c, (lam b / S) • Sausage.dir c b = 0 := by
      rw [Finset.sum_congr rfl h3', ← Finset.smul_sum, h1, smul_zero]
    have hmem' : (∑ b ∈ C.erase c, (lam b / S) • Sausage.dir c b) ∈
        convexHull ℝ (((C.erase c).image (Sausage.dir c) : Finset (Sausage.E d)) :
          Set (Sausage.E d)) :=
      (convex_convexHull ℝ _).sum_mem (fun b hb => div_nonneg (hlam0 b hb) hSpos.le)
        (by rw [← Finset.sum_div, div_self hSpos.ne'])
        (fun b hb => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb)))
    rwa [h3] at hmem'

/-- `lem:neighbours` (c): for a centre `c ∈ C` (`d ≥ 1`), `c` is a vertex of `conv C` iff
`θ_i > 0`. -/
theorem isVertex_iff_theta_pos {d : ℕ} (hd : 1 ≤ d) (C : Finset (Sausage.E d))
    {c : Sausage.E d} (hc : c ∈ C) :
    Standalone.IsVertex C c ↔ 0 < Sausage.theta C c := by
  rw [Standalone.IsVertex, ← theta_eq_zero_iff_mem_convexHull_sdiff hd C hc]
  have h0 : 0 ≤ Sausage.theta C c := measureReal_nonneg
  exact ⟨fun h => lt_of_le_of_ne h0 (Ne.symm h), fun h => h.ne'⟩

/-- "`c` is a vertex of `conv C`" in Mathlib's own terms: for a centre `c ∈ C`, `IsVertex C c`
(`c ∉ conv (C ∖ {c})`) holds iff `c` is an extreme point of `conv C`. One direction is Mathlib's
`Convex.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff`; the other uses that the convex hull of a
finite set is the closed convex hull of its extreme points (`closure_convexHull_extremePoints`). -/
theorem isVertex_iff_mem_extremePoints {d : ℕ} (C : Finset (Standalone.E d)) {c : Standalone.E d}
    (hc : c ∈ C) :
    Standalone.IsVertex C c ↔ c ∈ (convexHull ℝ (C : Set (Standalone.E d))).extremePoints ℝ := by
  rw [Standalone.IsVertex]
  have hfin : (C : Set (Standalone.E d)).Finite := C.finite_toSet
  constructor
  · intro hv
    by_contra hne
    apply hv
    have hcl := closure_convexHull_extremePoints (hfin.isCompact_convexHull (𝕜 := ℝ))
      (convex_convexHull ℝ (C : Set (Standalone.E d)))
    have hsub : (convexHull ℝ (C : Set (Standalone.E d))).extremePoints ℝ ⊆
        (C : Set (Standalone.E d)) \ {c} := fun x hx =>
      ⟨extremePoints_convexHull_subset hx, fun h => hne (by rwa [mem_singleton_iff.1 h] at hx)⟩
    have hclosed : IsClosed (convexHull ℝ ((C : Set (Standalone.E d)) \ {c})) :=
      ((hfin.subset sdiff_subset).isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hle : convexHull ℝ (C : Set (Standalone.E d)) ⊆
        convexHull ℝ ((C : Set (Standalone.E d)) \ {c}) := by
      rw [← hcl]
      exact closure_minimal (convexHull_mono hsub) hclosed
    exact hle (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))
  · intro hx hmem
    have h := ((convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).1 hx
    have hmono : (C : Set (Standalone.E d)) \ {c} ⊆ convexHull ℝ (C : Set (Standalone.E d)) \ {c} :=
      fun y hy => ⟨subset_convexHull ℝ _ hy.1, hy.2⟩
    exact h.2 (convexHull_mono hmono hmem)

/-- `kappa d` is the volume of the closed unit ball of `ℝ^d` (`d ≥ 1`), as `ssec:conjecture`
reads `κ_d`: the standalone Gamma formula, checked against Mathlib's measure. -/
theorem volume_closedBall_eq_kappa {d : ℕ} (hd : 1 ≤ d) :
    volume (closedBall (0 : Standalone.E d) 1) = ENNReal.ofReal (Standalone.kappa d) := by
  rw [kappa_eq]
  exact Sausage.volume_closedBall_eq_kappa hd 0

/-! ## §2. The statements are the same propositions

Each theorem says: the standalone statement (the type of `Standalone.Challenge.<name>`) EQUALS
the proposition on the right, which is the type of the formalization's proved theorem
`Sausage.<name>` written over its own definitions, with the same binders (names and implicitness
included). A separate checker, run outside the library build, confirms that each right-hand side
is `Expr.equal` to the type stored in the compiled theorem, read from its `.olean` without
importing it. -/

-- The binder names are part of the compared type, so they are kept although unused.
set_option linter.unusedVariables false

theorem sausage_inequality_same :
    type_of% @Standalone.Challenge.sausage_inequality =
      ∀ {d : ℕ} (hd : 5 ≤ d) (C : Finset (Sausage.E d)) (hC : Sausage.IsPacking C)
        (hn : C.Nonempty),
        Sausage.sausageBound d C.card ≤ volume.real (Sausage.hullBody C) :=
  rfl

theorem sausage_equality_iff_same :
    type_of% @Standalone.Challenge.sausage_equality_iff =
      ∀ {d : ℕ} (hd : 5 ≤ d) (C : Finset (Sausage.E d)) (hC : Sausage.IsPacking C)
        (hn : C.Nonempty),
        (volume.real (Sausage.hullBody C) = Sausage.sausageBound d C.card ↔ Sausage.IsSausage C) :=
  rfl

theorem mu_nonneg_same :
    type_of% @Standalone.Challenge.mu_nonneg =
      ∀ {d : ℕ} (hd : 5 ≤ d) {C : Finset (Sausage.E d)} (hC : Sausage.IsPacking C)
        {c : Sausage.E d} (hc : c ∈ C),
        0 ≤ Sausage.mu C c := by
  rw [mu_eq]
  rfl

theorem local_inequality_same :
    type_of% @Standalone.Challenge.local_inequality =
      ∀ {d : ℕ} (hd : 5 ≤ d) {C : Finset (Sausage.E d)} (hC : Sausage.IsPacking C)
        {c : Sausage.E d} (hc : c ∈ C),
        0 ≤ Sausage.mu C c ∧
          (0 < Sausage.theta C c → 2 ≤ Sausage.numClaimants C c → 0 < Sausage.mu C c) := by
  rw [mu_eq]
  refine propext ⟨fun h d hd C hC c hc => ?_, fun h d hd C hC c hc => ?_⟩
  · refine ⟨(h hd hC hc).1, fun hθ hm => (h hd hC hc).2 ?_ hm⟩
    exact (isVertex_iff_theta_pos (by omega) C hc).2 hθ
  · refine ⟨(h hd hC hc).1, fun hv hm => (h hd hC hc).2 ?_ hm⟩
    exact (isVertex_iff_theta_pos (by omega) C hc).1 hv

end StatementIdentity
