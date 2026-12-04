import SausageLean.Small.K4WeightMergeDefs
import SausageLean.Small.K4WeightMaster

/-!
# Merging master cell weights onto a box's grid: soundness

`merge_hW`: if `mergeGridOk M mus idx` and `mergeLoOk WM W idx` pass and the master entries `WM`
are lower ends of `∫ f` over the master cells of `tauGrid p M`, then the merged entries `W` are
lower ends of `∫ f` over the cells of `tauGrid p mus`. The route: the box grid is the master grid
read at `idx` (`tauGrid_of_mergeGridOk`), and a box cell's integral is the sum of its master cells'
integrals (`sumLo_sound`, by adjacent intervals).

`mergeWeights_{five,six,seven}_hWp/_hWm` instantiate it with `f = max(w_d, 0)`, `min(w_d, 0)` and
the certified master weights (`masterWeights_*_hWp/_hWm`). Their conclusions are exactly the
`hWp`/`hWm` hypotheses of `pointLower_of_nodeRuns` on the box grid `tauGrid 48 mus`, so a box at
scale `2^48` consumes them with its two `decide +kernel` facts and no further proof.
-/

open MeasureTheory Real

noncomputable section

namespace Sausage.Small.K4

theorem tauGrid_cons_succ (p : ℕ) (m : Int) (mus : List Int) (a : ℕ) :
    tauGrid p (m :: mus) (a + 1) = tauGrid p mus a := by
  simp [tauGrid]

/-- **The box grid is the master grid read at `idx`**, at every entry of `idx` (the box nodes and
the end `τ = 1`). -/
theorem tauGrid_of_mergeGridOk (p : ℕ) (M : List Int) :
    ∀ (mus : List Int) (idx : List ℕ), mergeGridOk M mus idx = true →
      ∀ (a i : ℕ), idx[a]? = some i → tauGrid p mus a = tauGrid p M i := by
  intro mus
  induction mus with
  | nil =>
    intro idx h a i hi
    match idx, h with
    | [j], h =>
      simp only [mergeGridOk, beq_iff_eq] at h
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi h
        simp [tauGrid]
      | succ a => simp at hi
  | cons m mus ih =>
    intro idx h a i hi
    match idx, h with
    | j :: j' :: idx, h =>
      simp only [mergeGridOk, Bool.and_eq_true, beq_iff_eq] at h
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp [tauGrid, h.1]
      | succ a =>
        rw [tauGrid_cons_succ]
        exact ih (j' :: idx) h.2 a i (by simpa using hi)

/-- **A run of master cells**: if `sumLo W i k = some s` and every entry of `W` is a lower end of
`∫ f` over its cell `[σ j, σ (j+1)]`, then `s` is a lower end of `∫ f` over `[σ i, σ (i + k)]`. -/
theorem sumLo_sound {p : ℕ} {f : ℝ → ℝ} (σ : ℕ → ℝ)
    (hf : ∀ x y, IntervalIntegrable f volume x y) {W : List (Int × Int)}
    (hW : ∀ (j : ℕ) (c : Int × Int), W[j]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in σ j..σ (j + 1), f t) :
    ∀ (k i : ℕ) (s : Int), sumLo W i k = some s →
      (s : ℝ) / 2 ^ p ≤ ∫ t in σ i..σ (i + k), f t := by
  intro k
  induction k with
  | zero =>
    intro i s h
    simp only [sumLo, Option.some.injEq] at h
    subst h
    simp
  | succ k ih =>
    intro i s h
    simp only [sumLo] at h
    rcases hc : W[i]? with _ | c
    · simp [hc] at h
    rcases hs : sumLo W (i + 1) k with _ | s'
    · simp [hc, hs] at h
    simp only [hc, hs, Option.some.injEq] at h
    subst h
    have h1 := hW i c hc
    have h2 := ih (i + 1) s' hs
    rw [show i + 1 + k = i + (k + 1) by omega] at h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf (σ i) (σ (i + 1)))
      (hf (σ (i + 1)) (σ (i + (k + 1))))]
    push_cast
    rw [add_div]
    exact add_le_add h1 h2

/-- **The merged lower ends, read off `idx`**: each entry `W[a]` lies below the integral of `f`
over the master cells `[σ (idx a), σ (idx (a+1))]`. -/
theorem mergeLoOk_sound {p : ℕ} {f : ℝ → ℝ} (σ : ℕ → ℝ)
    (hf : ∀ x y, IntervalIntegrable f volume x y) {WM : List (Int × Int)}
    (hWM : ∀ (j : ℕ) (c : Int × Int), WM[j]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in σ j..σ (j + 1), f t) :
    ∀ (W : List (Int × Int)) (idx : List ℕ), mergeLoOk WM W idx = true →
      ∀ (a : ℕ) (c : Int × Int), W[a]? = some c → ∃ i i' : ℕ, idx[a]? = some i ∧
        idx[a + 1]? = some i' ∧ (c.1 : ℝ) / 2 ^ p ≤ ∫ t in σ i..σ i', f t := by
  intro W
  induction W with
  | nil => intro idx _ a c hc; simp at hc
  | cons c0 W ih =>
    intro idx h a c hc
    match idx, h with
    | i :: i' :: idx, h =>
      simp only [mergeLoOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hii, hsum⟩, hrest⟩ := h
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        refine ⟨i, i', rfl, rfl, ?_⟩
        rcases hs : sumLo WM i (i' - i) with _ | s
        · simp [hs] at hsum
        simp only [hs, decide_eq_true_eq] at hsum
        have := sumLo_sound σ hf hWM (i' - i) i s hs
        rw [show i + (i' - i) = i' by omega] at this
        exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hsum) (by positivity)) this
      | succ a =>
        obtain ⟨j, j', hj, hj', hle⟩ := ih (i' :: idx) hrest a c (by simpa using hc)
        exact ⟨j, j', by simpa using hj, by simpa using hj', hle⟩

/-- **The merge**: lower ends of `∫ f` on the master cells of `tauGrid p M` give, through `idx`,
lower ends of `∫ f` on the cells of the box grid `tauGrid p mus`. -/
theorem merge_hW {p : ℕ} {f : ℝ → ℝ} (hf : ∀ x y, IntervalIntegrable f volume x y)
    {M : List Int} {WM : List (Int × Int)}
    (hWM : ∀ (j : ℕ) (c : Int × Int), WM[j]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p M j..tauGrid p M (j + 1), f t)
    {mus : List Int} {idx : List ℕ} {W : List (Int × Int)}
    (hg : mergeGridOk M mus idx = true) (hl : mergeLoOk WM W idx = true) :
    ∀ (a : ℕ) (c : Int × Int), W[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), f t := by
  intro a c hc
  obtain ⟨i, i', hi, hi', hle⟩ := mergeLoOk_sound (tauGrid p M) hf hWM W idx hl a c hc
  rw [tauGrid_of_mergeGridOk p M mus idx hg a i hi,
    tauGrid_of_mergeGridOk p M mus idx hg (a + 1) i' hi']
  exact hle

theorem intervalIntegrable_max_wK4 {d : ℕ} (hd : 2 ≤ d) (x y : ℝ) :
    IntervalIntegrable (fun t => max (wK4 d t) 0) volume x y :=
  ⟨(intervalIntegrable_wK4 hd x y).1.pos_part, (intervalIntegrable_wK4 hd x y).2.pos_part⟩

theorem intervalIntegrable_min_wK4 {d : ℕ} (hd : 2 ≤ d) (x y : ℝ) :
    IntervalIntegrable (fun t => min (wK4 d t) 0) volume x y := by
  have : (fun t => min (wK4 d t) 0) = fun t => wK4 d t - max (wK4 d t) 0 := by
    funext t; rcases le_total (wK4 d t) 0 with h | h <;> simp [h]
  rw [this]
  exact (intervalIntegrable_wK4 hd x y).sub (intervalIntegrable_max_wK4 hd x y)

/-- `pointLower_of_nodeRuns`'s `hWp` on a box grid merged from the master grid, `d = 5`. -/
theorem mergeWeights_five_hWp {mus : List Int} {idx : List ℕ} {Wp : List (Int × Int)}
    (hg : mergeGridOk musMaster mus idx = true) (hl : mergeLoOk Wpfive Wp idx = true) :
    ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 mus a..tauGrid 48 mus (a + 1), max (wK4 5 t) 0 :=
  merge_hW (intervalIntegrable_max_wK4 (by norm_num)) masterWeights_five_hWp hg hl

/-- `pointLower_of_nodeRuns`'s `hWm` on a box grid merged from the master grid, `d = 5`. -/
theorem mergeWeights_five_hWm {mus : List Int} {idx : List ℕ} {Wm : List (Int × Int)}
    (hg : mergeGridOk musMaster mus idx = true) (hl : mergeLoOk Wmfive Wm idx = true) :
    ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 mus a..tauGrid 48 mus (a + 1), min (wK4 5 t) 0 :=
  merge_hW (intervalIntegrable_min_wK4 (by norm_num)) masterWeights_five_hWm hg hl

/-- `hWp` on a merged box grid, `d = 6`. -/
theorem mergeWeights_six_hWp {mus : List Int} {idx : List ℕ} {Wp : List (Int × Int)}
    (hg : mergeGridOk musMaster mus idx = true) (hl : mergeLoOk Wpsix Wp idx = true) :
    ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 mus a..tauGrid 48 mus (a + 1), max (wK4 6 t) 0 :=
  merge_hW (intervalIntegrable_max_wK4 (by norm_num)) masterWeights_six_hWp hg hl

/-- `hWm` on a merged box grid, `d = 6`. -/
theorem mergeWeights_six_hWm {mus : List Int} {idx : List ℕ} {Wm : List (Int × Int)}
    (hg : mergeGridOk musMaster mus idx = true) (hl : mergeLoOk Wmsix Wm idx = true) :
    ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 mus a..tauGrid 48 mus (a + 1), min (wK4 6 t) 0 :=
  merge_hW (intervalIntegrable_min_wK4 (by norm_num)) masterWeights_six_hWm hg hl

/-- `hWp` on a merged box grid, `d = 7`. -/
theorem mergeWeights_seven_hWp {mus : List Int} {idx : List ℕ} {Wp : List (Int × Int)}
    (hg : mergeGridOk musMaster mus idx = true) (hl : mergeLoOk Wpseven Wp idx = true) :
    ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 mus a..tauGrid 48 mus (a + 1), max (wK4 7 t) 0 :=
  merge_hW (intervalIntegrable_max_wK4 (by norm_num)) masterWeights_seven_hWp hg hl

/-- `hWm` on a merged box grid, `d = 7`. -/
theorem mergeWeights_seven_hWm {mus : List Int} {idx : List ℕ} {Wm : List (Int × Int)}
    (hg : mergeGridOk musMaster mus idx = true) (hl : mergeLoOk Wmseven Wm idx = true) :
    ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 mus a..tauGrid 48 mus (a + 1), min (wK4 7 t) 0 :=
  merge_hW (intervalIntegrable_min_wK4 (by norm_num)) masterWeights_seven_hWm hg hl

end Sausage.Small.K4

#print axioms Sausage.Small.K4.merge_hW
#print axioms Sausage.Small.K4.mergeWeights_five_hWp
#print axioms Sausage.Small.K4.mergeWeights_five_hWm
#print axioms Sausage.Small.K4.mergeWeights_six_hWp
#print axioms Sausage.Small.K4.mergeWeights_six_hWm
#print axioms Sausage.Small.K4.mergeWeights_seven_hWp
#print axioms Sausage.Small.K4.mergeWeights_seven_hWm
