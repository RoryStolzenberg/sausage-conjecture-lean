import SausageLean.Small.K4Bracket
import SausageLean.Small.P55NodeDefs

/-!
# The monotone bracket on a NON-INCREASING layer: soundness of `cellSumA` and `sumA`

The mirror of `Small/K4Bracket.lean`'s `cellSum_le` for a layer area `A` that is non-increasing in
`t` (`layerA_antitone`). On a cell `[τ_a, τ_{a+1}]`, `A(τ_{a+1}) ≤ A ≤ A(τ_a)`, so
`w₊ A ≥ A(τ_{a+1}) w₊` and `w₋ A ≥ A(τ_a) w₋` pointwise (`w₊ = max(w, 0)`, `w₋ = min(w, 0)`), and
the integral is at least `Σ_a (A(τ_{a+1}) ∫ w₊ + A(τ_a) ∫ w₋)`; lower ends of the node values at the
right nodes, upper ends at the left nodes and lower ends of the cell weights make that an integer
bound (`cellSumA`). On the last cell the right value is replaced by `0 ≤ A`.
-/

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4 MeasureTheory

/-- A product `f A` with `f` interval-integrable and `A` non-increasing with `0 ≤ A ≤ 1` on the
interval is interval-integrable. -/
private theorem mul_A_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {f A : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hA : AntitoneOn A (Set.Icc a b))
    (hA0 : ∀ t ∈ Set.Icc a b, 0 ≤ A t) (hA1 : ∀ t ∈ Set.Icc a b, A t ≤ 1) :
    IntervalIntegrable (fun t => f t * A t) volume a b := by
  have hAi : IntervalIntegrable A volume a b := by
    apply AntitoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf hAi ⊢
  refine hf.mul_bdd (c := 1) hAi.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' := Set.Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hA0 t ht')]; exact hA1 t ht'

/-- One cell, pointwise: `w A = w₊ A + w₋ A ≥ V w₊ + A(a) w₋` when `A` is non-increasing on the
cell, `0 ≤ A ≤ 1` there and `V ≤ A` there. -/
private theorem cell_integral_le_anti {a b : ℝ} (hab : a ≤ b) {w A : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) (hA : AntitoneOn A (Set.Icc a b))
    (hA0 : ∀ t ∈ Set.Icc a b, 0 ≤ A t) (hA1 : ∀ t ∈ Set.Icc a b, A t ≤ 1)
    {V : ℝ} (hV : ∀ t ∈ Set.Icc a b, V ≤ A t) :
    V * (∫ t in a..b, max (w t) 0) + A a * (∫ t in a..b, min (w t) 0)
      ≤ ∫ t in a..b, w t * A t := by
  have hbdd : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume a b →
      IntervalIntegrable (fun t => f t * A t) volume a b :=
    fun hf => mul_A_intervalIntegrable hab hf hA hA0 hA1
  have hpos : IntervalIntegrable (fun t => max (w t) 0) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hw ⊢
    exact hw.pos_part
  have hneg : IntervalIntegrable (fun t => min (w t) 0) volume a b := by
    have : (fun t => min (w t) 0) = fun t => w t - max (w t) 0 := by
      funext t; rcases le_total (w t) 0 with h | h <;> simp [h]
    rw [this]; exact hw.sub hpos
  calc V * (∫ t in a..b, max (w t) 0) + A a * (∫ t in a..b, min (w t) 0)
      = (∫ t in a..b, V * max (w t) 0) + ∫ t in a..b, A a * min (w t) 0 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (∫ t in a..b, max (w t) 0 * A t) + ∫ t in a..b, min (w t) 0 * A t := by
        refine add_le_add (intervalIntegral.integral_mono_on hab (hpos.const_mul _) (hbdd hpos)
          fun t ht => ?_) (intervalIntegral.integral_mono_on hab (hneg.const_mul _) (hbdd hneg)
          fun t ht => ?_)
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hV t ht) (le_max_right _ _)
        · rw [mul_comm]
          exact mul_le_mul_of_nonpos_left (hA (Set.left_mem_Icc.2 hab) ht ht.1)
            (min_le_right _ _)
    _ = ∫ t in a..b, (max (w t) 0 * A t + min (w t) 0 * A t) :=
        (intervalIntegral.integral_add (hbdd hpos) (hbdd hneg)).symm
    _ = ∫ t in a..b, w t * A t := by
        congr 1; funext t; rcases le_total (w t) 0 with h | h <;> simp [h]

/-- One cell, integers: `cellTermA` is a lower end of `V ∫ w₊ + U ∫ w₋` from `V ≥ aLo`, `V ≥ 0`,
`0 ≤ U ≤ aHi` and the weights' lower ends (all at scale `2^p`). -/
private theorem cellTermA_le {p : ℕ} {aLo aHi : Int} {wp wm : Int × Int} {x : Int}
    (h : cellTermA p aLo aHi wp wm = some x) {V U Ip Im : ℝ}
    (hV : (aLo : ℝ) / 2 ^ p ≤ V) (hV0 : 0 ≤ V) (hU0 : 0 ≤ U) (hU : U ≤ (aHi : ℝ) / 2 ^ p)
    (hIp : (wp.1 : ℝ) / 2 ^ p ≤ Ip) (hIm : (wm.1 : ℝ) / 2 ^ p ≤ Im) :
    (x : ℝ) / 2 ^ p ≤ V * Ip + U * Im := by
  unfold cellTermA at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, ile_iff] at hc
  obtain ⟨hp0, hm0⟩ := hc
  have hx := (Option.some.inj h).symm
  subst hx
  have h2p := twoPow_cast_pos p
  have pt : ∀ z : Int, Mem p ⟨z, z⟩ ((z : ℝ) / 2 ^ p) := fun z => ⟨le_rfl, le_rfl⟩
  have hA := (mem_mul (pt wp.1) (pt aLo)).1
  have hB := (mem_mul (pt wm.1) (pt aHi)).1
  have hwp0 : (0 : ℝ) ≤ (wp.1 : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hp0) h2p.le
  have hwm0 : (wm.1 : ℝ) / 2 ^ p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) h2p.le
  have h1 : (wp.1 : ℝ) / 2 ^ p * ((aLo : ℝ) / 2 ^ p) ≤ V * Ip :=
    calc (wp.1 : ℝ) / 2 ^ p * ((aLo : ℝ) / 2 ^ p) ≤ (wp.1 : ℝ) / 2 ^ p * V :=
          mul_le_mul_of_nonneg_left hV hwp0
      _ = V * ((wp.1 : ℝ) / 2 ^ p) := mul_comm _ _
      _ ≤ V * Ip := mul_le_mul_of_nonneg_left hIp hV0
  have h2 : (wm.1 : ℝ) / 2 ^ p * ((aHi : ℝ) / 2 ^ p) ≤ U * Im :=
    calc (wm.1 : ℝ) / 2 ^ p * ((aHi : ℝ) / 2 ^ p) ≤ (wm.1 : ℝ) / 2 ^ p * U :=
          mul_le_mul_of_nonpos_left hU hwm0
      _ = U * ((wm.1 : ℝ) / 2 ^ p) := mul_comm _ _
      _ ≤ U * Im := mul_le_mul_of_nonneg_left hIm hU0
  push_cast
  rw [add_div]
  linarith

/-- **`cellSumA` is a lower end of a non-increasing layer's integral over one Voronoi cell.** The
claims and weights are read by index (`l[a]?`); only the LOWER ends of the weights are used. -/
theorem cellSumA_le {p : ℕ} {claims Wp Wm : List (Int × Int)} {L : Int}
    (h : cellSumA p claims Wp Wm = some L) (τ : ℕ → ℝ) (hτ : Monotone τ) (w A : ℝ → ℝ)
    (hw : IntervalIntegrable w volume (τ 0) (τ claims.length))
    (hA : AntitoneOn A (Set.Icc (τ 0) (τ claims.length)))
    (hA0 : ∀ t ∈ Set.Icc (τ 0) (τ claims.length), 0 ≤ A t)
    (hA1 : ∀ t ∈ Set.Icc (τ 0) (τ claims.length), A t ≤ 1)
    (hclaim : ∀ (a : ℕ) (c : Int × Int), claims[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ A (τ a) ∧ A (τ a) ≤ (c.2 : ℝ) / 2 ^ p)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (w t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (w t) 0) :
    (L : ℝ) / 2 ^ p ≤ ∫ t in τ 0..τ claims.length, w t * A t := by
  induction claims generalizing τ Wp Wm L with
  | nil => simp [cellSumA] at h
  | cons s rest ih =>
    rcases Wp with _ | ⟨wp, wps⟩
    · simp [cellSumA] at h
    rcases Wm with _ | ⟨wm, wms⟩
    · simp [cellSumA] at h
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
    have hA00 : 0 ≤ A (τ 0) := hA0 _ (Set.left_mem_Icc.2 hτ0n)
    rcases rest with _ | ⟨s', rest'⟩ <;> rcases wps with _ | ⟨wp', wps'⟩ <;>
      rcases wms with _ | ⟨wm', wms'⟩
    all_goals first | (simp [cellSumA] at h; done) | skip
    · -- the last cell: its lower value is `0`
      have h' : cellTermA p 0 s.2 wp wm = some L := by rw [cellSumA] at h; exact h
      have key := cell_integral_le_anti hτ01 hw0 (hA.mono hsub) (fun t ht => hA0 t (hsub ht))
        (fun t ht => hA1 t (hsub ht)) (V := 0) (fun t ht => hA0 t (hsub ht))
      have hT := cellTermA_le h' (by simp) le_rfl hA00 hc0.2 hWp0 hWm0
      change _ ≤ ∫ t in τ 0..τ 1, w t * A t
      linarith
    · -- an interior cell, then the rest of the list
      have h' : (match cellTermA p s'.1 s.2 wp wm,
          cellSumA p (s' :: rest') (wp' :: wps') (wm' :: wms') with
          | some x, some y => some (x + y)
          | _, _ => none) = some L := by rw [cellSumA] at h; exact h
      rcases hx : cellTermA p s'.1 s.2 wp wm with _ | x <;>
        rcases hy : cellSumA p (s' :: rest') (wp' :: wps') (wm' :: wms') with _ | y <;>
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
      have key := cell_integral_le_anti hτ01 hw0 (hA.mono hsub) (fun t ht => hA0 t (hsub ht))
        (fun t ht => hA1 t (hsub ht)) (V := A (τ 1))
        (fun t ht => hA (hsub ht) hτ1mem ht.2)
      have hT := cellTermA_le hx hc1.1 (hA0 _ hτ1mem) hA00 hc0.2 hWp0 hWm0
      have hR := ih hy (fun a => τ (a + 1)) (fun a b hab => hτ (Nat.succ_le_succ hab))
        (by rw [← hlen]; exact hw1) (by rw [← hlen]; exact hA.mono hsub')
        (by rw [← hlen]; exact fun t ht => hA0 t (hsub' ht))
        (by rw [← hlen]; exact fun t ht => hA1 t (hsub' ht))
        (fun a c hc => hclaim (a + 1) c (by simpa using hc))
        (fun a c hc => hWp (a + 1) c (by simpa using hc))
        (fun a c hc => hWm (a + 1) c (by simpa using hc))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (mul_A_intervalIntegrable hτ01 hw0 (hA.mono hsub) (fun t ht => hA0 t (hsub ht))
          (fun t ht => hA1 t (hsub ht)))
        (mul_A_intervalIntegrable hτ1n hw1 (hA.mono hsub') (fun t ht => hA0 t (hsub' ht))
          (fun t ht => hA1 t (hsub' ht)))
      have hR' : (y : ℝ) / 2 ^ p ≤ ∫ t in τ 1..τ (s :: s' :: rest').length, w t * A t := hR
      rw [← hadd]
      push_cast
      rw [add_div]
      linarith

/-- **`sumA` is a lower end of the sum of the four cells' layer integrals**, under `cellSumA_le`'s
hypotheses for each cell (one weight `w`, one node sequence `τ`). -/
theorem sumA_le {p : ℕ} {claims : Four (List (Int × Int))} {Wp Wm : List (Int × Int)} {L : Int}
    (h : sumA p claims Wp Wm = some L) (τ : ℕ → ℝ) (hτ : Monotone τ) (w : ℝ → ℝ)
    (A : Fin 4 → ℝ → ℝ) (n : ℕ)
    (hn : ∀ i, (claims.get i).length = n)
    (hw : IntervalIntegrable w volume (τ 0) (τ n))
    (hA : ∀ i, AntitoneOn (A i) (Set.Icc (τ 0) (τ n)))
    (hA0 : ∀ i, ∀ t ∈ Set.Icc (τ 0) (τ n), 0 ≤ A i t)
    (hA1 : ∀ i, ∀ t ∈ Set.Icc (τ 0) (τ n), A i t ≤ 1)
    (hclaim : ∀ (i : Fin 4) (a : ℕ) (c : Int × Int), (claims.get i)[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ A i (τ a) ∧ A i (τ a) ≤ (c.2 : ℝ) / 2 ^ p)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (w t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (w t) 0) :
    (L : ℝ) / 2 ^ p ≤ ∑ i, ∫ t in τ 0..τ n, w t * A i t := by
  have one : ∀ (i : Fin 4) {x : Int}, cellSumA p (claims.get i) Wp Wm = some x →
      (x : ℝ) / 2 ^ p ≤ ∫ t in τ 0..τ n, w t * A i t := by
    intro i x hx
    have := cellSumA_le hx τ hτ w (A i) (by rw [hn i]; exact hw) (by rw [hn i]; exact hA i)
      (by rw [hn i]; exact hA0 i) (by rw [hn i]; exact hA1 i) (hclaim i) hWp hWm
    rwa [hn i] at this
  unfold sumA at h
  rcases h0 : cellSumA p claims.v0 Wp Wm with _ | a <;>
    rcases h1 : cellSumA p claims.v1 Wp Wm with _ | b <;>
    rcases h2 : cellSumA p claims.v2 Wp Wm with _ | c <;>
    rcases h3 : cellSumA p claims.v3 Wp Wm with _ | d <;>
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

end Sausage.Small.P55
