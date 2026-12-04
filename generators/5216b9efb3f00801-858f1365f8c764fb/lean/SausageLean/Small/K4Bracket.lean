import Mathlib
import SausageLean.Small.K4Check

/-!
# The monotone bracket on a point value: soundness of `cellSum` and `lowerOf`

A point value `∫_{τ₀}^{τ_n} w(t) S(t) dt`, with `S` non-decreasing and `0 ≤ S ≤ 1`, splits into
cells `[τ_a, τ_{a+1}]`; on cell `a`, `w₊ S ≥ S(τ_a) w₊` and `w₋ S ≥ S(τ_{a+1}) w₋` pointwise
(`w₊ = max(w, 0)`, `w₋ = min(w, 0)`), so the integral is at least
`Σ_a (S(τ_a) ∫ w₊ + S(τ_{a+1}) ∫ w₋)`, and lower ends of the node values and of the cell weights
make that an integer bound (`cellSum`). The last cell's upper value is `1`. `lowerOf` sums the
four Voronoi cells of a 4-code, which share the weight `w`.
-/

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI MeasureTheory

/-- A product `f S` with `f` interval-integrable and `S` non-decreasing with `0 ≤ S ≤ 1` on the
interval is interval-integrable. -/
private theorem mul_S_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {f S : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hS : MonotoneOn S (Set.Icc a b))
    (hS0 : ∀ t ∈ Set.Icc a b, 0 ≤ S t) (hS1 : ∀ t ∈ Set.Icc a b, S t ≤ 1) :
    IntervalIntegrable (fun t => f t * S t) volume a b := by
  have hSi : IntervalIntegrable S volume a b := by
    apply MonotoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf hSi ⊢
  refine hf.mul_bdd (c := 1) hSi.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' := Set.Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hS0 t ht')]; exact hS1 t ht'

/-- One cell, pointwise: `w S = w₊ S + w₋ S ≥ S(a) w₊ + U w₋` when `S` is non-decreasing on the
cell, `0 ≤ S ≤ 1` there and `S ≤ U` there. -/
private theorem cell_integral_le {a b : ℝ} (hab : a ≤ b) {w S : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) (hS : MonotoneOn S (Set.Icc a b))
    (hS0 : ∀ t ∈ Set.Icc a b, 0 ≤ S t) (hS1 : ∀ t ∈ Set.Icc a b, S t ≤ 1)
    {U : ℝ} (hU : ∀ t ∈ Set.Icc a b, S t ≤ U) :
    S a * (∫ t in a..b, max (w t) 0) + U * (∫ t in a..b, min (w t) 0)
      ≤ ∫ t in a..b, w t * S t := by
  have hbdd : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume a b →
      IntervalIntegrable (fun t => f t * S t) volume a b :=
    fun hf => mul_S_intervalIntegrable hab hf hS hS0 hS1
  have hpos : IntervalIntegrable (fun t => max (w t) 0) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hw ⊢
    exact hw.pos_part
  have hneg : IntervalIntegrable (fun t => min (w t) 0) volume a b := by
    have : (fun t => min (w t) 0) = fun t => w t - max (w t) 0 := by
      funext t; rcases le_total (w t) 0 with h | h <;> simp [h]
    rw [this]; exact hw.sub hpos
  calc S a * (∫ t in a..b, max (w t) 0) + U * (∫ t in a..b, min (w t) 0)
      = (∫ t in a..b, S a * max (w t) 0) + ∫ t in a..b, U * min (w t) 0 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (∫ t in a..b, max (w t) 0 * S t) + ∫ t in a..b, min (w t) 0 * S t := by
        refine add_le_add (intervalIntegral.integral_mono_on hab (hpos.const_mul _) (hbdd hpos)
          fun t ht => ?_) (intervalIntegral.integral_mono_on hab (hneg.const_mul _) (hbdd hneg)
          fun t ht => ?_)
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hS (Set.left_mem_Icc.2 hab) ht ht.1) (le_max_right _ _)
        · rw [mul_comm]
          exact mul_le_mul_of_nonpos_left (hU t ht) (min_le_right _ _)
    _ = ∫ t in a..b, (max (w t) 0 * S t + min (w t) 0 * S t) :=
        (intervalIntegral.integral_add (hbdd hpos) (hbdd hneg)).symm
    _ = ∫ t in a..b, w t * S t := by
        congr 1; funext t; rcases le_total (w t) 0 with h | h <;> simp [h]

/-- One cell, integers: `cellTerm` is a lower end of `s₀ ∫ w₊ + U ∫ w₋` from `s₀ ≥ sLo`,
`0 ≤ U ≤ sHi` and the weights' lower ends (all at scale `2^p`), with `s₀ ≥ 0`. -/
private theorem cellTerm_le {p : ℕ} {sLo sHi : Int} {wp wm : Int × Int} {x : Int}
    (h : cellTerm p sLo sHi wp wm = some x) {s₀ U Ip Im : ℝ}
    (hs₀ : (sLo : ℝ) / 2 ^ p ≤ s₀) (hs₀0 : 0 ≤ s₀) (hU0 : 0 ≤ U) (hU : U ≤ (sHi : ℝ) / 2 ^ p)
    (hIp : (wp.1 : ℝ) / 2 ^ p ≤ Ip) (hIm : (wm.1 : ℝ) / 2 ^ p ≤ Im) :
    (x : ℝ) / 2 ^ p ≤ s₀ * Ip + U * Im := by
  unfold cellTerm at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, ile_iff] at hc
  obtain ⟨hp0, hm0⟩ := hc
  have hx := (Option.some.inj h).symm
  subst hx
  have h2p := twoPow_cast_pos p
  have pt : ∀ z : Int, Mem p ⟨z, z⟩ ((z : ℝ) / 2 ^ p) := fun z => ⟨le_rfl, le_rfl⟩
  have hA := (mem_mul (pt wp.1) (pt sLo)).1
  have hB := (mem_mul (pt wm.1) (pt sHi)).1
  have hwp0 : (0 : ℝ) ≤ (wp.1 : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hp0) h2p.le
  have hwm0 : (wm.1 : ℝ) / 2 ^ p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) h2p.le
  have h1 : (wp.1 : ℝ) / 2 ^ p * ((sLo : ℝ) / 2 ^ p) ≤ s₀ * Ip :=
    calc (wp.1 : ℝ) / 2 ^ p * ((sLo : ℝ) / 2 ^ p) ≤ (wp.1 : ℝ) / 2 ^ p * s₀ :=
          mul_le_mul_of_nonneg_left hs₀ hwp0
      _ = s₀ * ((wp.1 : ℝ) / 2 ^ p) := mul_comm _ _
      _ ≤ s₀ * Ip := mul_le_mul_of_nonneg_left hIp hs₀0
  have h2 : (wm.1 : ℝ) / 2 ^ p * ((sHi : ℝ) / 2 ^ p) ≤ U * Im :=
    calc (wm.1 : ℝ) / 2 ^ p * ((sHi : ℝ) / 2 ^ p) ≤ (wm.1 : ℝ) / 2 ^ p * U :=
          mul_le_mul_of_nonpos_left hU hwm0
      _ = U * ((wm.1 : ℝ) / 2 ^ p) := mul_comm _ _
      _ ≤ U * Im := mul_le_mul_of_nonneg_left hIm hU0
  push_cast
  rw [add_div]
  linarith

/-- **`cellSum` is a lower end of the point value of one cell.** The claims, weights and nodes are
read by index (`l[a]?`); only the LOWER ends of the shipped weights are used. -/
theorem cellSum_le {p : ℕ} {claims Wp Wm : List (Int × Int)} {L : Int}
    (h : cellSum p claims Wp Wm = some L) (τ : ℕ → ℝ) (hτ : Monotone τ) (w S : ℝ → ℝ)
    (hw : IntervalIntegrable w volume (τ 0) (τ claims.length))
    (hS : MonotoneOn S (Set.Icc (τ 0) (τ claims.length)))
    (hS0 : ∀ t ∈ Set.Icc (τ 0) (τ claims.length), 0 ≤ S t)
    (hS1 : ∀ t ∈ Set.Icc (τ 0) (τ claims.length), S t ≤ 1)
    (hclaim : ∀ (a : ℕ) (c : Int × Int), claims[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ S (τ a) ∧ S (τ a) ≤ (c.2 : ℝ) / 2 ^ p)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (w t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (w t) 0) :
    (L : ℝ) / 2 ^ p ≤ ∫ t in τ 0..τ claims.length, w t * S t := by
  induction claims generalizing τ Wp Wm L with
  | nil => simp [cellSum] at h
  | cons s rest ih =>
    rcases Wp with _ | ⟨wp, wps⟩
    · simp [cellSum] at h
    rcases Wm with _ | ⟨wm, wms⟩
    · simp [cellSum] at h
    have h2p := twoPow_cast_pos p
    have hτ01 : τ 0 ≤ τ 1 := hτ (Nat.zero_le 1)
    have hτ0n : τ 0 ≤ τ (s :: rest).length := hτ (Nat.zero_le _)
    have hsub : Set.Icc (τ 0) (τ 1) ⊆ Set.Icc (τ 0) (τ (s :: rest).length) :=
      Set.Icc_subset_Icc le_rfl (hτ (by simp))
    have hw0 : IntervalIntegrable w volume (τ 0) (τ 1) :=
      hw.mono_set (by rw [Set.uIcc_of_le hτ01, Set.uIcc_of_le hτ0n]; exact hsub)
    have hc0 := hclaim 0 s rfl
    have hWp0 := hWp 0 wp rfl
    have hWm0 := hWm 0 wm rfl
    have hS00 : 0 ≤ S (τ 0) := hS0 _ (Set.left_mem_Icc.2 hτ0n)
    rcases rest with _ | ⟨s', rest'⟩ <;> rcases wps with _ | ⟨wp', wps'⟩ <;>
      rcases wms with _ | ⟨wm', wms'⟩
    all_goals first | (simp [cellSum] at h; done) | skip
    · -- the last cell: its upper value is `1`
      have h' : cellTerm p s.1 (twoPow p) wp wm = some L := by rw [cellSum] at h; exact h
      have key := cell_integral_le hτ01 hw0 (hS.mono hsub) (fun t ht => hS0 t (hsub ht))
        (fun t ht => hS1 t (hsub ht)) (U := 1) (fun t ht => hS1 t (hsub ht))
      have hT := cellTerm_le h' hc0.1 hS00 zero_le_one
        (by rw [twoPow_cast, div_self h2p.ne']) hWp0 hWm0
      show _ ≤ ∫ t in τ 0..τ 1, w t * S t
      linarith
    · -- an interior cell, then the rest of the list
      have h' : (match cellTerm p s.1 s'.2 wp wm, cellSum p (s' :: rest') (wp' :: wps') (wm' :: wms')
          with
          | some x, some y => some (x + y)
          | _, _ => none) = some L := by rw [cellSum] at h; exact h
      rcases hx : cellTerm p s.1 s'.2 wp wm with _ | x <;>
        rcases hy : cellSum p (s' :: rest') (wp' :: wps') (wm' :: wms') with _ | y <;>
        rw [hx, hy] at h' <;> simp only [reduceCtorEq, Option.some.injEq] at h'
      subst h'
      have hlen : (s :: s' :: rest').length = (s' :: rest').length + 1 := rfl
      have hτ1n : τ 1 ≤ τ (s :: s' :: rest').length := hτ (by simp)
      have hsub' : Set.Icc (τ 1) (τ (s :: s' :: rest').length) ⊆
          Set.Icc (τ 0) (τ (s :: s' :: rest').length) := Set.Icc_subset_Icc hτ01 le_rfl
      have hw1 : IntervalIntegrable w volume (τ 1) (τ (s :: s' :: rest').length) :=
        hw.mono_set (by rw [Set.uIcc_of_le hτ1n, Set.uIcc_of_le hτ0n]; exact hsub')
      have hc1 := hclaim 1 s' rfl
      have hτ1mem : τ 1 ∈ Set.Icc (τ 0) (τ (s :: s' :: rest').length) := ⟨hτ01, hτ1n⟩
      have key := cell_integral_le hτ01 hw0 (hS.mono hsub) (fun t ht => hS0 t (hsub ht))
        (fun t ht => hS1 t (hsub ht)) (U := S (τ 1))
        (fun t ht => hS (hsub ht) hτ1mem ht.2)
      have hT := cellTerm_le hx hc0.1 hS00 (hS0 _ hτ1mem) hc1.2 hWp0 hWm0
      have hR := ih hy (fun a => τ (a + 1)) (fun a b hab => hτ (Nat.succ_le_succ hab))
        (by rw [← hlen]; exact hw1) (by rw [← hlen]; exact hS.mono hsub')
        (by rw [← hlen]; exact fun t ht => hS0 t (hsub' ht))
        (by rw [← hlen]; exact fun t ht => hS1 t (hsub' ht))
        (fun a c hc => hclaim (a + 1) c (by simpa using hc))
        (fun a c hc => hWp (a + 1) c (by simpa using hc))
        (fun a c hc => hWm (a + 1) c (by simpa using hc))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (mul_S_intervalIntegrable hτ01 hw0 (hS.mono hsub) (fun t ht => hS0 t (hsub ht))
          (fun t ht => hS1 t (hsub ht)))
        (mul_S_intervalIntegrable hτ1n hw1 (hS.mono hsub') (fun t ht => hS0 t (hsub' ht))
          (fun t ht => hS1 t (hsub' ht)))
      have hR' : (y : ℝ) / 2 ^ p ≤ ∫ t in τ 1..τ (s :: s' :: rest').length, w t * S t := hR
      rw [← hadd]
      push_cast
      rw [add_div]
      linarith

/-- **`lowerOf` is a lower end of the sum of the four cells' point values**, under `cellSum_le`'s
hypotheses for each cell (one weight `w`, one node sequence `τ`). -/
theorem lowerOf_le {p : ℕ} {claims : Four (List (Int × Int))} {Wp Wm : List (Int × Int)} {L : Int}
    (h : lowerOf p claims Wp Wm = some L) (τ : ℕ → ℝ) (hτ : Monotone τ) (w : ℝ → ℝ)
    (S : Fin 4 → ℝ → ℝ) (n : ℕ)
    (hn : ∀ i, (claims.get i).length = n)
    (hw : IntervalIntegrable w volume (τ 0) (τ n))
    (hS : ∀ i, MonotoneOn (S i) (Set.Icc (τ 0) (τ n)))
    (hS0 : ∀ i, ∀ t ∈ Set.Icc (τ 0) (τ n), 0 ≤ S i t)
    (hS1 : ∀ i, ∀ t ∈ Set.Icc (τ 0) (τ n), S i t ≤ 1)
    (hclaim : ∀ (i : Fin 4) (a : ℕ) (c : Int × Int), (claims.get i)[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ S i (τ a) ∧ S i (τ a) ≤ (c.2 : ℝ) / 2 ^ p)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (w t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (w t) 0) :
    (L : ℝ) / 2 ^ p ≤ ∑ i, ∫ t in τ 0..τ n, w t * S i t := by
  have one : ∀ (i : Fin 4) {x : Int}, cellSum p (claims.get i) Wp Wm = some x →
      (x : ℝ) / 2 ^ p ≤ ∫ t in τ 0..τ n, w t * S i t := by
    intro i x hx
    have := cellSum_le hx τ hτ w (S i) (by rw [hn i]; exact hw) (by rw [hn i]; exact hS i)
      (by rw [hn i]; exact hS0 i) (by rw [hn i]; exact hS1 i) (hclaim i) hWp hWm
    rwa [hn i] at this
  unfold lowerOf at h
  rcases h0 : cellSum p claims.v0 Wp Wm with _ | a <;>
    rcases h1 : cellSum p claims.v1 Wp Wm with _ | b <;>
    rcases h2 : cellSum p claims.v2 Wp Wm with _ | c <;>
    rcases h3 : cellSum p claims.v3 Wp Wm with _ | d <;>
    rw [h0, h1, h2, h3] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
  subst h
  have e0 := one 0 h0
  have e1 := one 1 h1
  have e2 := one 2 h2
  have e3 := one 3 h3
  rw [Fin.sum_univ_four]
  push_cast
  rw [add_div, add_div, add_div]
  linarith

end Sausage.Small.K4
