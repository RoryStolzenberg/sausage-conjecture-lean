import Mathlib

/-!
# Extrema of `g(t) = (α − β cos t)/sin t` on an angular interval (`rem:union-general`)

The threshold functions of the census slicing have this shape at both levels: `T_i(t) = (|f_i| cos x −
f_{i1} cos t)/sin t` and `τ_i(t, t') = (T_i − f_{i2} cos t')/(|f_i''| sin t')`. `rem:union-general`:
`g'(t) = (β − α cos t)/sin² t`, so `g` has at most one critical point, at
`cos t* = β/α`, a minimum if `α > 0` and a maximum, of value `−√(α² − β²)`, if `α < 0`; the supremum over
`[t_a, t_b]` is an endpoint value, or that maximum when `α < 0` and `t*` may lie in the interval.

These are the real-analysis facts behind the kernel checker's `thrMax`/`thrMin` candidate lists
(`Census/BonfLeaf.lean`): the supremum form (`gfun_le_*`), the infimum form (`*_le_gfun`, by
`gfun (−α) (−β) = −gfun α β`), the Cauchy–Schwarz global bound at the critical value, and the pole
limits (`g → ∓∞` at an endpoint where `sin = 0`, with the sign of the numerator), which let the
checker drop a pole endpoint from the candidates.
-/

namespace Sausage.Census.BonfLeaf.ThrReal

open Real Set

/-- `g_{α,β}(t) = (α − β cos t)/sin t`. -/
noncomputable def gfun (α β t : ℝ) : ℝ := (α - β * cos t) / sin t

theorem gfun_neg (α β t : ℝ) : gfun (-α) (-β) t = -gfun α β t := by
  unfold gfun; ring

/-- On `[a, b]` with `0 ≤ a`, `b ≤ π` and `sin a, sin b > 0`, `sin` is positive throughout. -/
private lemma sin_pos_of_mem_Icc {a b s : ℝ} (ha0 : 0 ≤ a) (hbπ : b ≤ π) (hsa : 0 < sin a)
    (hsb : 0 < sin b) (hs : s ∈ Icc a b) : 0 < sin s := by
  have ha : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h, sin_zero] at hsa; exact absurd hsa (lt_irrefl 0)
  have hb : b < π := by
    rcases hbπ.lt_or_eq with h | h
    · exact h
    · rw [h, sin_pi] at hsb; exact absurd hsb (lt_irrefl 0)
  exact sin_pos_of_pos_of_lt_pi (ha.trans_le hs.1) (hs.2.trans_lt hb)

/-- `g'(t) = (β − α cos t)/sin² t` where `sin t ≠ 0`. -/
private lemma gfun_hasDerivAt (α β : ℝ) {t : ℝ} (hst : sin t ≠ 0) :
    HasDerivAt (gfun α β) ((β - α * cos t) / sin t ^ 2) t := by
  have hN : HasDerivAt (fun x => α - β * cos x) (β * sin t) t := by
    simpa using ((hasDerivAt_cos t).const_mul β).const_sub α
  refine (hN.div (hasDerivAt_sin t) hst).congr_deriv ?_
  have : sin t ^ 2 + cos t ^ 2 = 1 := sin_sq_add_cos_sq t
  congr 1
  linear_combination β * this

/-- If `β − α cos ≥ 0` on `[c, d]` (where `sin > 0`), then `g(c) ≤ g(d)`. -/
private lemma gfun_le_of_num_nonneg {α β c d : ℝ} (hcd : c ≤ d)
    (hpos : ∀ s ∈ Icc c d, 0 < sin s) (hh : ∀ s ∈ Icc c d, 0 ≤ β - α * cos s) :
    gfun α β c ≤ gfun α β d := by
  have hmono : MonotoneOn (gfun α β) (Icc c d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => (β - α * cos x) / sin x ^ 2)
      (convex_Icc c d) ?_ ?_ ?_
    · intro x hx
      exact (gfun_hasDerivAt α β (hpos x hx).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (gfun_hasDerivAt α β (hpos x (Ioo_subset_Icc_self hx)).ne').hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact div_nonneg (hh x (Ioo_subset_Icc_self hx)) (sq_nonneg _)
  exact hmono (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd

/-- If `β − α cos ≤ 0` on `[c, d]` (where `sin > 0`), then `g(d) ≤ g(c)`. -/
private lemma gfun_le_of_num_nonpos {α β c d : ℝ} (hcd : c ≤ d)
    (hpos : ∀ s ∈ Icc c d, 0 < sin s) (hh : ∀ s ∈ Icc c d, β - α * cos s ≤ 0) :
    gfun α β d ≤ gfun α β c := by
  have hanti : AntitoneOn (gfun α β) (Icc c d) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (β - α * cos x) / sin x ^ 2)
      (convex_Icc c d) ?_ ?_ ?_
    · intro x hx
      exact (gfun_hasDerivAt α β (hpos x hx).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (gfun_hasDerivAt α β (hpos x (Ioo_subset_Icc_self hx)).ne').hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact div_nonpos_of_nonpos_of_nonneg (hh x (Ioo_subset_Icc_self hx)) (sq_nonneg _)
  exact hanti (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd

/-- If `β − α cos` has one sign on all of `[a, b]`, `g` is monotone there and `g(t)` is at most the
larger endpoint value. -/
private lemma gfun_le_max_of_sign {α β a b t : ℝ} (ha0 : 0 ≤ a) (hbπ : b ≤ π) (hsa : 0 < sin a)
    (hsb : 0 < sin b) (ht : t ∈ Icc a b)
    (hsign : (∀ s ∈ Icc a b, 0 ≤ β - α * cos s) ∨ (∀ s ∈ Icc a b, β - α * cos s ≤ 0)) :
    gfun α β t ≤ max (gfun α β a) (gfun α β b) := by
  have hpos : ∀ s ∈ Icc a b, 0 < sin s := fun s hs => sin_pos_of_mem_Icc ha0 hbπ hsa hsb hs
  rcases hsign with h | h
  · refine le_max_of_le_right
      (gfun_le_of_num_nonneg ht.2 (fun s hs => hpos s ?_) (fun s hs => h s ?_))
    · exact ⟨ht.1.trans hs.1, hs.2⟩
    · exact ⟨ht.1.trans hs.1, hs.2⟩
  · refine le_max_of_le_left
      (gfun_le_of_num_nonpos ht.1 (fun s hs => hpos s ?_) (fun s hs => h s ?_))
    · exact ⟨hs.1, hs.2.trans ht.2⟩
    · exact ⟨hs.1, hs.2.trans ht.2⟩

/-- `g → −∞` at `0⁺` when the numerator there, `α − β`, is negative. -/
private lemma tendsto_gfun_nhdsGT_zero {α β : ℝ} (hnum : α - β < 0) :
    Filter.Tendsto (gfun α β) (nhdsWithin 0 (Ioi 0)) Filter.atBot := by
  have h1 : Filter.Tendsto (fun x => α - β * cos x) (nhdsWithin 0 (Ioi 0)) (nhds (α - β)) := by
    have hc : Continuous (fun x => α - β * cos x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun x => (sin x)⁻¹) (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx using sin_pos_of_pos_of_lt_pi hx.1 hx.2
  exact (h1.neg_mul_atTop hnum h2).congr fun x => (div_eq_mul_inv _ _).symm

/-- `g → −∞` at `π⁻` when the numerator there, `α + β`, is negative. -/
private lemma tendsto_gfun_nhdsLT_pi {α β : ℝ} (hnum : α + β < 0) :
    Filter.Tendsto (gfun α β) (nhdsWithin π (Iio π)) Filter.atBot := by
  have h1 : Filter.Tendsto (fun x => α - β * cos x) (nhdsWithin π (Iio π)) (nhds (α + β)) := by
    have hc : Continuous (fun x => α - β * cos x) := by fun_prop
    simpa using (hc.tendsto π).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun x => (sin x)⁻¹) (nhdsWithin π (Iio π)) Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_sin.tendsto π).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT pi_pos] with x hx using sin_pos_of_pos_of_lt_pi hx.1 hx.2
  exact (h1.neg_mul_atTop hnum h2).congr fun x => (div_eq_mul_inv _ _).symm

/-! ### The supremum over an interior interval `[a, b] ⊆ (0, π)` -/

/-- `α ≥ 0`: `g` is quasi-convex (decreasing then increasing), so its maximum is at an endpoint. -/
theorem gfun_le_max_of_nonneg {α β a b t : ℝ} (hα : 0 ≤ α) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbπ : b ≤ π)
    (hsa : 0 < sin a) (hsb : 0 < sin b) (ht : t ∈ Icc a b) :
    gfun α β t ≤ max (gfun α β a) (gfun α β b) := by
  -- `a ≤ b` is implied by `t ∈ [a, b]` and is not used.
  have _ := hab
  have hpos : ∀ s ∈ Icc a b, 0 < sin s := fun s hs => sin_pos_of_mem_Icc ha0 hbπ hsa hsb hs
  -- `β − α cos` is nondecreasing on `[0, π]` when `α ≥ 0`.
  have hcos : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s ≤ r → β - α * cos s ≤ β - α * cos r := by
    intro s hs r hr hsr
    have := cos_le_cos_of_nonneg_of_le_pi (ha0.trans hs.1) (hr.2.trans hbπ) hsr
    nlinarith
  rcases le_or_gt 0 (β - α * cos t) with h | h
  · refine le_max_of_le_right (gfun_le_of_num_nonneg ht.2 (fun s hs => hpos s ?_) ?_)
    · exact ⟨ht.1.trans hs.1, hs.2⟩
    · intro s hs
      exact h.trans (hcos t ht s ⟨ht.1.trans hs.1, hs.2⟩ hs.1)
  · refine le_max_of_le_left (gfun_le_of_num_nonpos ht.1 (fun s hs => hpos s ?_) ?_)
    · exact ⟨hs.1, hs.2.trans ht.2⟩
    · intro s hs
      exact (hcos s ⟨hs.1, hs.2.trans ht.2⟩ t ht hs.2).trans h.le

/-- `α < 0`, `α² ≤ β²`: no interior critical point, `g` is monotone, maximum at an endpoint. -/
theorem gfun_le_max_of_neg_of_sq_le {α β a b t : ℝ} (hα : α < 0) (hβ : α ^ 2 ≤ β ^ 2) (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hbπ : b ≤ π) (hsa : 0 < sin a) (hsb : 0 < sin b) (ht : t ∈ Icc a b) :
    gfun α β t ≤ max (gfun α β a) (gfun α β b) := by
  -- `a ≤ b` is implied by `t ∈ [a, b]` and is not used.
  have _ := hab
  refine gfun_le_max_of_sign ha0 hbπ hsa hsb ht ?_
  rcases le_or_gt 0 β with hβ0 | hβ0
  · left
    intro s _
    have h1 := cos_le_one s
    have h2 := neg_one_le_cos s
    have : -α ≤ β := by nlinarith
    nlinarith
  · right
    intro s _
    have h1 := cos_le_one s
    have h2 := neg_one_le_cos s
    have : β ≤ α := by nlinarith
    nlinarith

/-- `α < 0`, `β² < α²`, and the critical point `cos t* = β/α` lies outside `[cos b, cos a]`: `g` is
monotone on `[a, b]`, maximum at an endpoint. -/
theorem gfun_le_max_of_neg_of_crit_out {α β a b t : ℝ} (hα : α < 0) (hβ : β ^ 2 < α ^ 2)
    (hcrit : β / α < cos b ∨ cos a < β / α) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbπ : b ≤ π)
    (hsa : 0 < sin a) (hsb : 0 < sin b) (ht : t ∈ Icc a b) :
    gfun α β t ≤ max (gfun α β a) (gfun α β b) := by
  -- Unused: `β² < α²` (it only places `β/α` in `(−1, 1)`) and `a ≤ b` (implied by `t ∈ [a, b]`).
  have _ := hβ; have _ := hab
  refine gfun_le_max_of_sign ha0 hbπ hsa hsb ht ?_
  have hβα : α * (β / α) = β := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ β hα.ne
  rcases hcrit with h | h
  · left
    intro s hs
    have hc := cos_le_cos_of_nonneg_of_le_pi (ha0.trans hs.1) hbπ hs.2
    nlinarith
  · right
    intro s hs
    have hc := cos_le_cos_of_nonneg_of_le_pi ha0 (hs.2.trans hbπ) hs.1
    nlinarith

/-- `α < 0`, `β² ≤ α²`: the GLOBAL bound `g ≤ −√(α² − β²)` wherever `sin t > 0` (Cauchy–Schwarz:
`β cos t − √(α² − β²) sin t ≤ |α| = −α`). -/
theorem gfun_le_neg_sqrt {α β t : ℝ} (hα : α < 0) (hβ : β ^ 2 ≤ α ^ 2) (hst : 0 < sin t) :
    gfun α β t ≤ -Real.sqrt (α ^ 2 - β ^ 2) := by
  unfold gfun
  set r := Real.sqrt (α ^ 2 - β ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = α ^ 2 - β ^ 2 := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ hst]
  -- Cauchy–Schwarz: `(β cos t − r sin t)² ≤ (β² + r²)(cos² t + sin² t) = α²`.
  have hcs : (β * cos t - r * sin t) ^ 2 ≤ α ^ 2 := by
    have := sin_sq_add_cos_sq t
    nlinarith [sq_nonneg (β * sin t + r * cos t)]
  have : α ≤ β * cos t - r * sin t := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    nlinarith
  linarith

/-! ### The infimum, by `gfun (−α) (−β) = −gfun α β` -/

theorem min_le_gfun_of_nonpos {α β a b t : ℝ} (hα : α ≤ 0) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbπ : b ≤ π)
    (hsa : 0 < sin a) (hsb : 0 < sin b) (ht : t ∈ Icc a b) :
    min (gfun α β a) (gfun α β b) ≤ gfun α β t := by
  have h := gfun_le_max_of_nonneg (β := -β) (neg_nonneg.2 hα) ha0 hab hbπ hsa hsb ht
  simp only [gfun_neg] at h
  rw [min_le_iff]
  rcases le_max_iff.1 h with h | h
  · left; linarith
  · right; linarith

theorem min_le_gfun_of_pos_of_sq_le {α β a b t : ℝ} (hα : 0 < α) (hβ : α ^ 2 ≤ β ^ 2) (ha0 : 0 ≤ a)
    (hab : a ≤ b) (hbπ : b ≤ π) (hsa : 0 < sin a) (hsb : 0 < sin b) (ht : t ∈ Icc a b) :
    min (gfun α β a) (gfun α β b) ≤ gfun α β t := by
  have h := gfun_le_max_of_neg_of_sq_le (β := -β) (neg_lt_zero.2 hα) (by simpa using hβ) ha0 hab
    hbπ hsa hsb ht
  simp only [gfun_neg] at h
  rw [min_le_iff]
  rcases le_max_iff.1 h with h | h
  · left; linarith
  · right; linarith

theorem min_le_gfun_of_pos_of_crit_out {α β a b t : ℝ} (hα : 0 < α) (hβ : β ^ 2 < α ^ 2)
    (hcrit : β / α < cos b ∨ cos a < β / α) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbπ : b ≤ π)
    (hsa : 0 < sin a) (hsb : 0 < sin b) (ht : t ∈ Icc a b) :
    min (gfun α β a) (gfun α β b) ≤ gfun α β t := by
  have h := gfun_le_max_of_neg_of_crit_out (β := -β) (neg_lt_zero.2 hα) (by simpa using hβ)
    (by rwa [neg_div_neg_eq]) ha0 hab hbπ hsa hsb ht
  simp only [gfun_neg] at h
  rw [min_le_iff]
  rcases le_max_iff.1 h with h | h
  · left; linarith
  · right; linarith

theorem sqrt_le_gfun {α β t : ℝ} (hα : 0 < α) (hβ : β ^ 2 ≤ α ^ 2) (hst : 0 < sin t) :
    Real.sqrt (α ^ 2 - β ^ 2) ≤ gfun α β t := by
  have h := gfun_le_neg_sqrt (β := -β) (neg_lt_zero.2 hα) (by simpa using hβ) hst
  simp only [gfun_neg, neg_sq] at h
  linarith

/-! ### Pole limits: near an endpoint where `sin = 0`, `g` is unbounded with the sign of the numerator

At `t = 0` the numerator is `α − β`, at `t = π` it is `α + β`. These give, for any bound `M`, a point
of the interval beyond which `g` is below (resp. above) `M`; the checker uses them to drop a pole
endpoint whose numerator certainly has the sign that sends `g` away from the extremum it bounds. -/

theorem exists_gfun_le_near_zero {α β : ℝ} (hnum : α - β < 0) (M t : ℝ) (ht : 0 < t) :
    ∃ a' ∈ Ioo 0 t, gfun α β a' ≤ M := by
  obtain ⟨x, hx1, hx2⟩ :=
    (((tendsto_gfun_nhdsGT_zero hnum).eventually (Filter.eventually_le_atBot M)).and
      (Ioo_mem_nhdsGT ht)).exists
  exact ⟨x, hx2, hx1⟩

theorem exists_le_gfun_near_zero {α β : ℝ} (hnum : 0 < α - β) (M t : ℝ) (ht : 0 < t) :
    ∃ a' ∈ Ioo 0 t, M ≤ gfun α β a' := by
  obtain ⟨x, hx, hle⟩ := exists_gfun_le_near_zero (α := -α) (β := -β) (by linarith) (-M) t ht
  refine ⟨x, hx, ?_⟩
  rw [gfun_neg] at hle
  linarith

theorem exists_gfun_le_near_pi {α β : ℝ} (hnum : α + β < 0) (M t : ℝ) (ht : t < π) :
    ∃ b' ∈ Ioo t π, gfun α β b' ≤ M := by
  obtain ⟨x, hx1, hx2⟩ :=
    (((tendsto_gfun_nhdsLT_pi hnum).eventually (Filter.eventually_le_atBot M)).and
      (Ioo_mem_nhdsLT ht)).exists
  exact ⟨x, hx2, hx1⟩

theorem exists_le_gfun_near_pi {α β : ℝ} (hnum : 0 < α + β) (M t : ℝ) (ht : t < π) :
    ∃ b' ∈ Ioo t π, M ≤ gfun α β b' := by
  obtain ⟨x, hx, hle⟩ := exists_gfun_le_near_pi (α := -α) (β := -β) (by linarith) (-M) t ht
  refine ⟨x, hx, ?_⟩
  rw [gfun_neg] at hle
  linarith

end Sausage.Census.BonfLeaf.ThrReal
