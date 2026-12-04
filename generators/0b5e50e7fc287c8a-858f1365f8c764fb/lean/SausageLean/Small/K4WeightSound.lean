import SausageLean.Small.K4WeightCheck
import SausageLean.Small.K4WeightInt
import SausageLean.Small.K4Point

/-!
# The k = 4 master cell weights: soundness of the kernel checker

`weightChk_sound`: if `weightChk p sl d mus plans Wp Wm = true`, then `d ∈ {5, 6, 7}`, the grid
`τ_a = μ_a/√(1 + μ_a²)` (`τ_n = 1`) is non-decreasing in `[0, 1]`, and on each cell `[τ_a, τ_{a+1}]`
the shipped pairs enclose `∫ max(w_d, 0)` (`Wp`) and `∫ min(w_d, 0)` (`Wm`), `w_d = wK4 d`.
`weightChk_hWp` and `weightChk_hWm` are the lower ends in the shape `pointLower_of_slices` takes.

The route:
* one `Mem` lemma per interval evaluator of the checker (`mem_gK4DI`, `mem_wDI`, `mem_wPrimDI`,
  `mem_tauDI`, …), compositional from the dyadic operations;
* the sign of a piece is read on the closed form `wClosed d = (K_d G_d − 2)(2/π)√(1 − t²)`, which
  the evaluators enclose at EVERY real `t` (only the divisor and `π` guards are needed). It equals
  `w_d` on `(0, 1]` (`liftPsi_eq_gK4`, and both vanish at `t = 1`), so the cell integrals of
  `max(·, 0)` and `min(·, 0)` agree (`integral_max_wK4_eq`, `integral_min_wK4_eq`);
* a piece of kind `0` (resp. `1`) has `wClosed d ≤ 0` (`≥ 0`) on it, so its `max` (`min`) part is
  `0` and its other part is `∫ wClosed d = wPrim d v − wPrim d u` (`integral_closed_eq`); a piece
  of any other kind has `|wClosed d| ≤ M` on it, so both parts lie within `M · len` of `0`;
* the pieces of a cell add up (`cellGo_sound`), the cells of the grid follow (`gridGo_sound`).
-/

open MeasureTheory Set
open scoped Real Interval

noncomputable section

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Fast

variable {p : ℕ}

/-! ## Interval evaluators -/

private theorem aux_kws_mem_eq {I : DI} {x y : ℝ} (h : Mem p I x) (e : x = y) : Mem p I y :=
  e ▸ h

private theorem aux_kws_mem_one (p : ℕ) : Mem p (ofInt p 1) 1 := by
  simpa using mem_ofInt p 1

private theorem aux_kws_pos {I : DI} (h : ile 1 I.lo = true) : 0 < I.lo := by
  have := (ile_iff _ _).1 h; omega

theorem mem_halfRt2 (p : ℕ) : Mem p (halfRt2 p) (√2 / 2) := by
  have h := mem_sqrtNN (mem_ofRat p 1 (den := 2) (by norm_num))
  refine aux_kws_mem_eq h ?_
  rw [show ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = (√2 / 2) ^ 2 by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

theorem mem_sqI {T : DI} {t : ℝ} (ht : Mem p T t) : Mem p (sqI p T) (t ^ 2) :=
  aux_kws_mem_eq (mem_mul ht ht) (sq t).symm

theorem mem_rootR {T : DI} {t : ℝ} (ht : Mem p T t) : Mem p (rootR p T) (√(1 - t ^ 2)) :=
  mem_sqrtNN (mem_sub (aux_kws_mem_one p) (mem_sqI ht))

theorem mem_rootQ {T : DI} {t : ℝ} (ht : Mem p T t) : Mem p (rootQ p T) (√(2 * t ^ 2 - 1)) :=
  aux_kws_mem_eq (mem_sqrtNN (mem_sub (mem_add (mem_sqI ht) (mem_sqI ht)) (aux_kws_mem_one p)))
    (by congr 1; ring)

theorem mem_twoPiInv (hπ : ile 1 (piI p).lo = true) : Mem p (twoPiInv p) (2 / π) :=
  aux_kws_mem_eq (mem_divPos (aux_kws_pos hπ) (mem_ofInt p 2) (mem_piI p)) (by norm_num)

theorem mem_halfPi (p : ℕ) : Mem p (halfPi p) (π / 2) :=
  aux_kws_mem_eq (mem_halve 1 (mem_piI p)) (by norm_num)

private theorem aux_kws_mem_fold {X A : DI} {x a : ℝ} (hX : Mem p X x) (hA : Mem p A a)
    (cs : List Int) :
    Mem p (cs.foldl (fun acc c => add (mul p acc X) (ofInt p c)) A)
      (cs.foldl (fun acc (c : Int) => acc * x + (c : ℝ)) a) := by
  induction cs generalizing A a with
  | nil => exact hA
  | cons c cs ih => exact ih (mem_add (mem_mul hA hX) (mem_ofInt p c))

/-- `hornerI` encloses the real Horner value (coefficients from the highest degree down). -/
theorem mem_hornerI {X : DI} {x : ℝ} (hX : Mem p X x) (cs : List Int) :
    Mem p (hornerI p X cs) (cs.foldl (fun acc (c : Int) => acc * x + (c : ℝ)) 0) :=
  aux_kws_mem_eq (aux_kws_mem_fold hX (mem_ofInt p 0) cs) (by rw [Int.cast_zero])

theorem mem_gLowDI {T : DI} {t : ℝ} (ht : Mem p T t) (hg : (gLowDI p T).2 = true) :
    Mem p (gLowDI p T).1 (gLow t) := by
  simp only [gLowDI] at hg ⊢
  exact mem_divPos (aux_kws_pos hg) (aux_kws_mem_one p)
    (mem_pow (mem_sub (aux_kws_mem_one p) (mem_sqI ht)) 2)

/-- `gHighDI` encloses `gHigh d t` at every real `t ∈ T`, `d ∈ {5, 6, 7}`. -/
theorem mem_gHighDI {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {T : DI} {t : ℝ} (ht : Mem p T t)
    (hg : (gHighDI p d T).2 = true) : Mem p (gHighDI p d T).1 (gHigh d t) := by
  have hX := mem_sqI ht
  have hQ := mem_rootQ ht
  rcases hd with rfl | rfl | rfl
  · simp only [gHighDI, Nat.reduceBEq, Bool.false_eq_true, reduceIte] at hg ⊢
    have hT5 := mem_mul (mem_ofInt p 2) (mem_pow ht 5)
    refine aux_kws_mem_eq (mem_divPos (aux_kws_pos hg) (mem_hornerI hX [-4, 52, -42, 9])
      (mem_mul hT5 (mem_add hT5 (mem_mul (mem_sub (mem_ofInt p 3) hX) (mem_pow hQ 3))))) ?_
    simp only [List.foldl, gHigh]
    push_cast
    ring
  · simp only [gHighDI, Nat.reduceBEq, Bool.false_eq_true, reduceIte] at hg ⊢
    refine aux_kws_mem_eq (mem_divPos (aux_kws_pos hg)
      (mem_sub (mem_mul (mem_ofInt p 5) hX) (mem_ofInt p 2)) (mem_pow ht 6)) ?_
    simp only [gHigh]
    push_cast
    ring
  · simp only [gHighDI, Nat.reduceBEq, Bool.false_eq_true, reduceIte] at hg ⊢
    have hT7 := mem_mul (mem_ofInt p 2) (mem_pow ht 7)
    refine aux_kws_mem_eq (mem_divPos (aux_kws_pos hg)
      (mem_hornerI hX [-284, 1112, -1412, 824, -230, 25])
      (mem_mul hT7 (mem_add hT7 (mem_mul (mem_hornerI hX [-12, 32, -23, 5]) hQ)))) ?_
    simp only [List.foldl, gHigh]
    push_cast
    ring

/-- `gK4DI` encloses `gK4 d t` at every real `t ∈ T`. At `T ∋ √2/2` the hull covers both
branches: `t ≤ √2/2` lies in `[T.lo, S.hi]`, `t > √2/2` in `[S.lo, T.hi]`. -/
theorem mem_gK4DI {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {T : DI} {t : ℝ} (ht : Mem p T t)
    (hg : (gK4DI p d T).2 = true) : Mem p (gK4DI p d T).1 (gK4 d t) := by
  have hS := mem_halfRt2 p
  unfold gK4DI at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h1 h2
  · rw [gK4_eq_gLow (ht.le_of_hi_le hS ((ile_iff _ _).1 h1))]
    exact mem_gLowDI ht hg
  · rw [gK4_eq_gHigh hd (hS.le_of_hi_le ht ((ile_iff _ _).1 h2))]
    exact mem_gHighDI hd ht hg
  · rw [Bool.and_eq_true] at hg
    rcases le_or_gt t (√2 / 2) with h | h
    · rw [gK4_eq_gLow h]
      exact mem_hull_left (mem_gLowDI ⟨ht.1, h.trans hS.2⟩ hg.1)
    · rw [gK4_eq_gHigh hd h.le]
      exact mem_hull_right (mem_gHighDI hd ⟨hS.1.trans h.le, ht.2⟩ hg.2)

theorem mem_liftDI {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc T : DI} {t : ℝ}
    (hK : Mem p Kc (Sausage.K d)) (ht : Mem p T t) (hg : (liftDI p d Kc T).2 = true) :
    Mem p (liftDI p d Kc T).1 (Sausage.K d * gK4 d t - 2) :=
  aux_kws_mem_eq (mem_sub (mem_mul hK (mem_gK4DI hd ht hg)) (mem_ofInt p 2)) (by norm_num)

/-- The closed form `(K_d G_d(t) − 2)(2/π)√(1 − t²)` of the slice weight; it equals `wK4 d t` on
`(0, 1]` (`wK4_eq_wClosed`). -/
def wClosed (d : ℕ) (t : ℝ) : ℝ := (Sausage.K d * gK4 d t - 2) * (2 / π * √(1 - t ^ 2))

theorem mem_wDI {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc T : DI} {t : ℝ}
    (hK : Mem p Kc (Sausage.K d)) (ht : Mem p T t) (hg : (wDI p d Kc T).2 = true) :
    Mem p (wDI p d Kc T).1 (wClosed d t) := by
  simp only [wDI, Bool.and_eq_true] at hg
  exact mem_mul (mem_liftDI hd hK ht hg.1) (mem_mul (mem_twoPiInv hg.2) (mem_rootR ht))

theorem mem_hLowDI {U : DI} {u : ℝ} (hu : Mem p U u) (hg : (hLowDI p U).2 = true) :
    Mem p (hLowDI p U).1 (hLow u) :=
  mem_divPos (aux_kws_pos hg) hu (mem_rootR hu)

/-- `thetaDI` encloses `arcsin(q/u)` for `u ≤ 1` (the guard gives `u > 0`). -/
theorem mem_thetaDI {sl : ℕ} {U : DI} {u : ℝ} (hu : Mem p U u) (hu1 : u ≤ 1)
    (hg : (thetaDI p sl U).2 = true) :
    Mem p (thetaDI p sl U).1 (Real.arcsin (√(2 * u ^ 2 - 1) / u)) := by
  have hQ := mem_rootQ hu
  have hR := mem_rootR hu
  unfold thetaDI at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h1
  · rw [Bool.and_eq_true] at hg
    have ha := mem_acosFastPt (sl := sl) (mem_divPos (aux_kws_pos hg.1) hQ hu) hg.2
    exact aux_kws_mem_eq (mem_sub (mem_halfPi p) ha)
      (Real.arcsin_eq_pi_div_two_sub_arccos _).symm
  · rw [Bool.and_eq_true] at hg
    have hu0 : 0 < u := hu.pos_of_lo_pos (aux_kws_pos hg.1)
    have ha := mem_acosFastPt (sl := sl) (mem_divPos (aux_kws_pos hg.1) hR hu) hg.2
    refine aux_kws_mem_eq ha ?_
    rw [Real.arccos_eq_arcsin (div_nonneg (Real.sqrt_nonneg _) hu0.le)]
    congr 1
    rw [div_pow, Real.sq_sqrt (by nlinarith),
      show 1 - (1 - u ^ 2) / u ^ 2 = (2 * u ^ 2 - 1) / u ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (sq_nonneg u), Real.sqrt_sq hu0.le]

/-- `hHighDI` encloses `hHigh d u` for `u ≤ 1`, `d ∈ {5, 6, 7}` (the guards give `u > 0`). -/
theorem mem_hHighDI {sl d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {U : DI} {u : ℝ} (hu : Mem p U u)
    (hu1 : u ≤ 1) (hg : (hHighDI p sl d U).2 = true) : Mem p (hHighDI p sl d U).1 (hHigh d u) := by
  have hX := mem_sqI hu
  have hQ := mem_rootQ hu
  have hR := mem_rootR hu
  rcases hd with rfl | rfl | rfl
  · simp only [hHighDI, Nat.reduceBEq, Bool.false_eq_true, reduceIte, Bool.and_eq_true] at hg ⊢
    refine aux_kws_mem_eq (mem_add (mem_add (mem_divPos (aux_kws_pos hg.1.1) hR (mem_add hu hQ))
      (mem_divPos (aux_kws_pos hg.1.2)
        (mem_mul (mem_mul hQ hR) (mem_sub (mem_mul (mem_ofInt p 13) hX) (mem_ofInt p 6)))
        (mem_mul (mem_ofInt p 16) (mem_pow hu 4))))
      (mem_mul (mem_ofRat p 15 (by norm_num)) (mem_thetaDI hu hu1 hg.2))) ?_
    simp only [hHigh]
    push_cast
    ring
  · simp only [hHighDI, Nat.reduceBEq, Bool.false_eq_true, reduceIte] at hg ⊢
    refine aux_kws_mem_eq (mem_sub (mem_ofRat p 8 (by norm_num)) (mem_divPos (aux_kws_pos hg)
      (mem_mul (mem_pow hR 3) (mem_sub (mem_mul (mem_ofInt p 7) hX) (mem_ofInt p 2)))
      (mem_mul (mem_ofInt p 5) (mem_pow hu 5)))) ?_
    simp only [hHigh]
    push_cast
    ring
  · simp only [hHighDI, Nat.reduceBEq, Bool.false_eq_true, reduceIte, Bool.and_eq_true] at hg ⊢
    refine aux_kws_mem_eq (mem_add (mem_add (mem_divPos (aux_kws_pos hg.1.1) hR (mem_add hu hQ))
      (mem_divPos (aux_kws_pos hg.1.2)
        (mem_mul (mem_mul hQ hR) (mem_hornerI hX [203, -186, 40]))
        (mem_mul (mem_ofInt p 96) (mem_pow hu 6))))
      (mem_mul (mem_ofRat p 35 (by norm_num)) (mem_thetaDI hu hu1 hg.2))) ?_
    simp only [hHigh, List.foldl]
    push_cast
    ring

/-- `hK4DI` encloses `hK4 d u` for `u ≤ 1`. -/
theorem mem_hK4DI {sl d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {U : DI} {u : ℝ} (hu : Mem p U u)
    (hu1 : u ≤ 1) (hg : (hK4DI p sl d U).2 = true) : Mem p (hK4DI p sl d U).1 (hK4 d u) := by
  have hS := mem_halfRt2 p
  unfold hK4DI at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h1 h2
  · rw [hK4_eq_hLow (hu.le_of_hi_le hS ((ile_iff _ _).1 h1))]
    exact mem_hLowDI hu hg
  · rw [hK4_eq_hHigh hd (hS.le_of_hi_le hu ((ile_iff _ _).1 h2))]
    exact mem_hHighDI hd hu hu1 hg

/-- `asinDI` encloses `arcsin u` (the second branch's guard gives `u ≥ 0`). -/
theorem mem_asinDI {sl : ℕ} {U : DI} {u : ℝ} (hu : Mem p U u) (hg : (asinDI p sl U).2 = true) :
    Mem p (asinDI p sl U).1 (Real.arcsin u) := by
  have hR := mem_rootR hu
  unfold asinDI at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h1
  · exact aux_kws_mem_eq (mem_sub (mem_halfPi p) (mem_acosFastPt hu hg))
      (Real.arcsin_eq_pi_div_two_sub_arccos _).symm
  · rw [Bool.and_eq_true] at hg
    have hu0 : 0 ≤ u := hu.nonneg_of_lo_nonneg ((ile_iff _ _).1 hg.1)
    exact aux_kws_mem_eq (mem_acosFastPt hR hg.2) (Real.arcsin_eq_arccos hu0).symm

theorem mem_qK4DI {sl : ℕ} {U : DI} {u : ℝ} (hu : Mem p U u) (hg : (qK4DI p sl U).2 = true) :
    Mem p (qK4DI p sl U).1 (qK4 u) :=
  mem_add (mem_mul hu (mem_rootR hu)) (mem_asinDI hu hg)

/-- `wPrimDI` encloses `wPrim d u` for `u ≤ 1`. -/
theorem mem_wPrimDI {sl d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc U : DI} {u : ℝ}
    (hK : Mem p Kc (Sausage.K d)) (hu : Mem p U u) (hu1 : u ≤ 1)
    (hg : (wPrimDI p sl d Kc U).2 = true) : Mem p (wPrimDI p sl d Kc U).1 (wPrim d u) := by
  simp only [wPrimDI, Bool.and_eq_true] at hg
  exact mem_mul (mem_twoPiInv hg.2)
    (mem_sub (mem_mul hK (mem_hK4DI hd hu hu1 hg.1.1)) (mem_qK4DI hu hg.1.2))

/-- The grid node of a dyadic `μ`: `τ = m/√(1 + m²)`, `m = μ/2^p`. -/
def tauVal (p : ℕ) (μ : Int) : ℝ := (μ : ℝ) / 2 ^ p / √(1 + ((μ : ℝ) / 2 ^ p) ^ 2)

theorem mem_tauDI {μ : Int} (hg : (tauDI p μ).2 = true) : Mem p (tauDI p μ).1 (tauVal p μ) := by
  simp only [tauDI, Bool.and_eq_true] at hg ⊢
  exact mem_divPos (aux_kws_pos hg.1) (mem_pt p μ) (aux_kws_mem_eq
    (mem_sqrtNN (mem_add (aux_kws_mem_one p) (mem_mul (mem_pt p μ) (mem_pt p μ)))) (by rw [sq]))

theorem tauVal_mem {μ : Int} (hg : (tauDI p μ).2 = true) : 0 ≤ tauVal p μ ∧ tauVal p μ ≤ 1 := by
  simp only [tauDI, Bool.and_eq_true] at hg
  have hμ : (0 : ℝ) ≤ (μ : ℝ) / 2 ^ p :=
    div_nonneg (by exact_mod_cast (ile_iff _ _).1 hg.2) (by positivity)
  set m := (μ : ℝ) / 2 ^ p
  have hs : 0 < √(1 + m ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨div_nonneg hμ hs.le, (div_le_one hs).2 ?_⟩
  exact Real.le_sqrt_of_sq_le (by linarith)

/-! ## Sign checks -/

private theorem aux_kws_le_zero {I : DI} {x : ℝ} (h : Mem p I x) (hh : ile I.hi 0 = true) :
    x ≤ 0 :=
  h.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (ile_iff _ _).1 hh)
    (by positivity))

private theorem aux_kws_zero_le {I : DI} {x : ℝ} (h : Mem p I x) (hl : ile 0 I.lo = true) :
    0 ≤ x :=
  h.nonneg_of_lo_nonneg ((ile_iff _ _).1 hl)

/-- What a piece's sign check says about `wClosed d t` at a real `t ∈ T`, by kind. -/
def SignFact (p : ℕ) (pc : WPiece) (y : ℝ) : Prop :=
  (pc.kind = 0 → y ≤ 0) ∧ (pc.kind = 1 → 0 ≤ y) ∧
    (pc.kind ≠ 0 → pc.kind ≠ 1 → |y| ≤ (pc.bound : ℝ) / 2 ^ p)

theorem signOk_sound {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc T : DI} {pc : WPiece} {t : ℝ}
    (hK : Mem p Kc (Sausage.K d)) (h : signOk p d Kc pc T = true) (ht : Mem p T t) :
    SignFact p pc (wClosed d t) := by
  have hρ : 0 ≤ 2 / π * √(1 - t ^ 2) := by positivity
  unfold signOk at h
  split_ifs at h with h0 h1
  · rw [Bool.and_eq_true] at h
    have hL := aux_kws_le_zero (mem_liftDI hd hK ht h.1) h.2
    have hw : wClosed d t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL hρ
    exact ⟨fun _ => hw, fun h1' => absurd h1' (by rw [beq_iff_eq.1 h0]; omega),
      fun h0' => absurd (beq_iff_eq.1 h0) h0'⟩
  · rw [Bool.and_eq_true] at h
    have hL := aux_kws_zero_le (mem_liftDI hd hK ht h.1) h.2
    have hw : 0 ≤ wClosed d t := mul_nonneg hL hρ
    exact ⟨fun h0' => absurd h0' (by rw [beq_iff_eq.1 h1]; omega), fun _ => hw,
      fun _ h1' => absurd (beq_iff_eq.1 h1) h1'⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := h
    have hw := mem_wDI hd hK ht hg
    refine ⟨fun h0' => absurd (beq_iff_eq.2 h0') h0, fun h1' => absurd (beq_iff_eq.2 h1') h1,
      fun _ _ => abs_le.2 ⟨?_, ?_⟩⟩
    · refine le_trans ?_ hw.1
      rw [← neg_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := (ile_iff _ _).1 hlo
      rw [isub_eq, zero_sub] at this
      exact_mod_cast this
    · refine hw.2.trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (ile_iff _ _).1 hhi

/-- A passing `subsOk` covers `[lo, hi]` (scale `2^p`) by sub-intervals on which `chk` passes. -/
theorem subsOk_sound {chk : DI → Bool} :
    ∀ {lo hi : Int} {ss : List Int}, subsOk chk lo ss hi = true →
      lo ≤ hi ∧ ∀ t : ℝ, (lo : ℝ) / 2 ^ p ≤ t → t ≤ (hi : ℝ) / 2 ^ p →
        ∃ T, chk T = true ∧ Mem p T t
  | lo, hi, [], h => by
    simp only [subsOk, Bool.and_eq_true] at h
    exact ⟨(ile_iff _ _).1 h.1, fun t h1 h2 => ⟨⟨lo, hi⟩, h.2, h1, h2⟩⟩
  | lo, hi, s :: ss, h => by
    simp only [subsOk, Bool.and_eq_true] at h
    obtain ⟨⟨hls, hc⟩, hr⟩ := h
    obtain ⟨hsh, hcov⟩ := subsOk_sound hr
    refine ⟨((ile_iff _ _).1 hls).trans hsh, fun t h1 h2 => ?_⟩
    rcases le_or_gt t ((s : ℝ) / 2 ^ p) with h | h
    · exact ⟨⟨lo, s⟩, hc, h1, h⟩
    · exact hcov t h.le h2

/-- A passing `pieceOk`: the ends are ordered, and the sign fact holds at every real point of
`[Xa.lo, Xb.hi]` (scale `2^p`). -/
theorem pieceOk_sound {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc Xa Xb : DI} {pc : WPiece}
    (hK : Mem p Kc (Sausage.K d)) (h : pieceOk p d Kc Xa Xb pc = true) :
    Xa.hi ≤ Xb.lo ∧ ∀ t : ℝ, (Xa.lo : ℝ) / 2 ^ p ≤ t → t ≤ (Xb.hi : ℝ) / 2 ^ p →
      SignFact p pc (wClosed d t) := by
  simp only [pieceOk, Bool.and_eq_true] at h
  refine ⟨(ile_iff _ _).1 h.1, fun t h1 h2 => ?_⟩
  obtain ⟨T, hT, htT⟩ := (subsOk_sound (p := p) h.2).2 t h1 h2
  exact signOk_sound hd hK hT htT

/-! ## The closed form on `[0, 1]` -/

theorem wK4_eq_wClosed {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    wK4 d t = wClosed d t := by
  unfold wK4 wClosed
  rcases h1.lt_or_eq with h1 | rfl
  · rw [liftPsi_eq_gK4 hd h0 h1]
  · simp

private theorem aux_kws_eqOn {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {x y : ℝ} (h0 : 0 ≤ x)
    (hxy : x ≤ y) (h1 : y ≤ 1) : EqOn (wK4 d) (wClosed d) (Ι x y) := by
  intro t ht
  rw [uIoc_of_le hxy] at ht
  exact wK4_eq_wClosed hd (h0.trans_lt ht.1) (ht.2.trans h1)

theorem intervalIntegrable_wClosed {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {x y : ℝ} (h0 : 0 ≤ x)
    (hxy : x ≤ y) (h1 : y ≤ 1) : IntervalIntegrable (wClosed d) volume x y :=
  IntervalIntegrable.congr (aux_kws_eqOn hd h0 hxy h1)
    (intervalIntegrable_wK4 (by omega) x y)

theorem integral_max_wK4_eq {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {x y : ℝ} (h0 : 0 ≤ x)
    (hxy : x ≤ y) (h1 : y ≤ 1) :
    ∫ t in x..y, max (wK4 d t) 0 = ∫ t in x..y, max (wClosed d t) 0 :=
  intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
    rw [aux_kws_eqOn hd h0 hxy h1 ht])

theorem integral_min_wK4_eq {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {x y : ℝ} (h0 : 0 ≤ x)
    (hxy : x ≤ y) (h1 : y ≤ 1) :
    ∫ t in x..y, min (wK4 d t) 0 = ∫ t in x..y, min (wClosed d t) 0 :=
  intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
    rw [aux_kws_eqOn hd h0 hxy h1 ht])

/-! ## One piece, generic in the weight -/

section Generic

variable {w : ℝ → ℝ} {x y : ℝ}

theorem intervalIntegrable_max_zero (hw : IntervalIntegrable w volume x y) :
    IntervalIntegrable (fun t => max (w t) 0) volume x y :=
  ⟨hw.1.pos_part, hw.2.pos_part⟩

theorem intervalIntegrable_min_zero (hw : IntervalIntegrable w volume x y) :
    IntervalIntegrable (fun t => min (w t) 0) volume x y := by
  have e : (fun t => min (w t) 0) = fun t => w t - max (w t) 0 := by
    funext t; rcases le_total (w t) 0 with h | h <;> simp [h]
  rw [e]
  exact hw.sub (intervalIntegrable_max_zero hw)

theorem integral_parts_of_nonpos (hxy : x ≤ y) (hw : ∀ t ∈ Icc x y, w t ≤ 0) :
    ∫ t in x..y, max (w t) 0 = 0 ∧ ∫ t in x..y, min (w t) 0 = ∫ t in x..y, w t := by
  constructor
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hxy] at ht; exact max_eq_right (hw t ht)
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hxy] at ht; exact min_eq_left (hw t ht)

theorem integral_parts_of_nonneg (hxy : x ≤ y) (hw : ∀ t ∈ Icc x y, 0 ≤ w t) :
    ∫ t in x..y, max (w t) 0 = ∫ t in x..y, w t ∧ ∫ t in x..y, min (w t) 0 = 0 := by
  constructor
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hxy] at ht; exact max_eq_left (hw t ht)
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le hxy] at ht; exact min_eq_right (hw t ht)

theorem integral_parts_of_abs_le {M : ℝ} (hxy : x ≤ y) (hi : IntervalIntegrable w volume x y)
    (hw : ∀ t ∈ Icc x y, |w t| ≤ M) :
    (0 ≤ ∫ t in x..y, max (w t) 0 ∧ ∫ t in x..y, max (w t) 0 ≤ M * (y - x)) ∧
      (-(M * (y - x)) ≤ ∫ t in x..y, min (w t) 0 ∧ ∫ t in x..y, min (w t) 0 ≤ 0) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hw x ⟨le_rfl, hxy⟩)
  have hc : ∀ c : ℝ, ∫ _ in x..y, c = c * (y - x) := fun c => by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  refine ⟨⟨intervalIntegral.integral_nonneg hxy fun t _ => le_max_right _ _, ?_⟩, ?_, ?_⟩
  · have := intervalIntegral.integral_mono_on hxy (intervalIntegrable_max_zero hi)
      intervalIntegrable_const
      fun t ht => max_le (abs_le.1 (hw t ht)).2 hM
    rwa [hc] at this
  · have := intervalIntegral.integral_mono_on hxy intervalIntegrable_const
      (intervalIntegrable_min_zero hi)
      fun t ht => le_min (abs_le.1 (hw t ht)).1 (neg_nonpos.2 hM)
    rwa [hc, neg_mul] at this
  · have := intervalIntegral.integral_mono_on hxy (intervalIntegrable_min_zero hi)
      intervalIntegrable_const
      fun t _ => min_le_right (w t) 0
    rwa [hc, zero_mul] at this

end Generic

/-! ## Pieces and cells -/

private theorem aux_kws_mem_zero (p : ℕ) : Mem p ⟨0, 0⟩ 0 :=
  aux_kws_mem_eq (mem_pt p 0) (by simp)

private theorem aux_kws_lo {I : DI} {x : ℝ} {a : Int} (h : Mem p I x) (hl : ile a I.lo = true) :
    (a : ℝ) / 2 ^ p ≤ x :=
  (div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hl) (by positivity)).trans h.1

private theorem aux_kws_hi {I : DI} {x : ℝ} {b : Int} (h : Mem p I x) (hh : ile I.hi b = true) :
    x ≤ (b : ℝ) / 2 ^ p :=
  h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hh) (by positivity))

/-- One piece `[xa, xb] ⊆ [0, 1]`: `contrib` encloses its `max` and `min` parts. -/
theorem contrib_sound {d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc Xa Xb Fa Fb : DI} {pc : WPiece}
    {xa xb : ℝ} (hK : Mem p Kc (Sausage.K d)) (hxa : Mem p Xa xa) (hxb : Mem p Xb xb)
    (h0 : 0 ≤ xa) (h1 : xb ≤ 1) (hFa : Mem p Fa (wPrim d xa)) (hFb : Mem p Fb (wPrim d xb))
    (h : pieceOk p d Kc Xa Xb pc = true) :
    xa ≤ xb ∧ Mem p (contrib p pc Xa Xb Fa Fb).1 (∫ t in xa..xb, max (wClosed d t) 0) ∧
      Mem p (contrib p pc Xa Xb Fa Fb).2 (∫ t in xa..xb, min (wClosed d t) 0) := by
  obtain ⟨hord, hsign⟩ := pieceOk_sound hd hK h
  have hxy : xa ≤ xb := hxa.le_of_hi_le hxb hord
  have hS : ∀ t ∈ Icc xa xb, SignFact p pc (wClosed d t) := fun t ht =>
    hsign t (hxa.1.trans ht.1) (ht.2.trans hxb.2)
  have hI : ∫ t in xa..xb, wClosed d t = wPrim d xb - wPrim d xa :=
    integral_closed_eq hd h0 hxy h1
  have hF := mem_sub hFb hFa
  refine ⟨hxy, ?_⟩
  unfold contrib
  split_ifs with k0 k1
  · obtain ⟨e1, e2⟩ := integral_parts_of_nonpos hxy fun t ht => (hS t ht).1 (beq_iff_eq.1 k0)
    rw [e1, e2, hI]
    exact ⟨aux_kws_mem_zero p, hF⟩
  · obtain ⟨e1, e2⟩ := integral_parts_of_nonneg hxy fun t ht => (hS t ht).2.1 (beq_iff_eq.1 k1)
    rw [e1, e2, hI]
    exact ⟨hF, aux_kws_mem_zero p⟩
  · have hk0 : pc.kind ≠ 0 := fun e => k0 (beq_iff_eq.2 e)
    have hk1 : pc.kind ≠ 1 := fun e => k1 (beq_iff_eq.2 e)
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := integral_parts_of_abs_le hxy
      (intervalIntegrable_wClosed hd h0 hxy h1) fun t ht => (hS t ht).2.2 hk0 hk1
    have hm := (mem_mul (mem_pt p pc.bound) (mem_sub hxb hxa)).2
    simp only [Mem, Int.cast_zero, zero_div]
    refine ⟨⟨a1, a2.trans hm⟩, ?_, b2⟩
    rw [isub_eq, zero_sub, Int.cast_neg, neg_div]
    linarith

/-- The cuts of a passing `cellGo` are ordered: its start lies below its end. -/
theorem cellGo_order {sl d : ℕ} {Kc Xb Fb : DI} :
    ∀ {pcs : List WPiece} {cs : List Int} {Xa Fa : DI} {r : DI × DI},
      cellGo p sl d Kc Xb Fb Xa Fa pcs cs = some r → Xa.hi ≤ Xb.lo
  | [], _, _, _, _, h => by simp [cellGo] at h
  | [_], [], _, _, _, h => by
    simp only [cellGo] at h
    split_ifs at h with hp
    simp only [pieceOk, Bool.and_eq_true] at hp
    exact (ile_iff _ _).1 hp.1
  | _ :: _ :: _, [], _, _, _, h => by simp [cellGo] at h
  | _ :: _, c :: _, _, _, _, h => by
    simp only [cellGo] at h
    split_ifs at h with hp
    split at h
    next aP aM hrec =>
      simp only [pieceOk, Bool.and_eq_true] at hp
      exact ((ile_iff _ _).1 hp.2.1).trans (cellGo_order hrec)
    next => simp at h

/-- The pieces of a cell from `xa ≥ 0` to `xb ≤ 1` add up: a passing `cellGo` encloses the cell's
`max` and `min` parts of `wClosed d`. -/
theorem cellGo_sound {sl d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc Xb Fb : DI} {xb : ℝ}
    (hK : Mem p Kc (Sausage.K d)) (hxb : Mem p Xb xb) (hxb1 : xb ≤ 1)
    (hFb : Mem p Fb (wPrim d xb)) :
    ∀ {pcs : List WPiece} {cs : List Int} {Xa Fa : DI} {xa : ℝ} {aP aM : DI},
      Mem p Xa xa → 0 ≤ xa → Mem p Fa (wPrim d xa) →
      cellGo p sl d Kc Xb Fb Xa Fa pcs cs = some (aP, aM) →
      xa ≤ xb ∧ Mem p aP (∫ t in xa..xb, max (wClosed d t) 0) ∧
        Mem p aM (∫ t in xa..xb, min (wClosed d t) 0)
  | [], _, _, _, _, _, _, _, _, _, h => by simp [cellGo] at h
  | [_], [], _, _, _, _, _, hxa, hxa0, hFa, h => by
    simp only [cellGo] at h
    split_ifs at h with hp
    obtain ⟨hxy, h1, h2⟩ := contrib_sound hd hK hxa hxb hxa0 hxb1 hFa hFb hp
    have e := Option.some.inj h
    simp only [Prod.ext_iff] at e
    rw [← e.1, ← e.2]
    exact ⟨hxy, h1, h2⟩
  | _ :: _ :: _, [], _, _, _, _, _, _, _, _, h => by simp [cellGo] at h
  | _ :: _, c :: _, _, _, _, _, _, hxa, hxa0, hFa, h => by
    simp only [cellGo] at h
    split_ifs at h with hp
    rw [Bool.and_eq_true] at hp
    split at h
    next aP' aM' hrec =>
      have hc := mem_pt p c
      have hcb : (c : ℝ) / 2 ^ p ≤ xb := hc.le_of_hi_le hxb (cellGo_order hrec)
      have hFc := mem_wPrimDI hd hK hc (hcb.trans hxb1) hp.1
      obtain ⟨hxc, hP1, hM1⟩ := contrib_sound hd hK hxa hc hxa0 (hcb.trans hxb1) hFa hFc hp.2
      obtain ⟨-, hP2, hM2⟩ := cellGo_sound hd hK hxb hxb1 hFb hc (hxa0.trans hxc) hFc hrec
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi1 := intervalIntegrable_wClosed hd hxa0 hxc (hcb.trans hxb1)
      have hi2 := intervalIntegrable_wClosed hd (hxa0.trans hxc) hcb hxb1
      refine ⟨hxc.trans hcb, ?_, ?_⟩
      · rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_max_zero hi1)
          (intervalIntegrable_max_zero hi2)]
        exact mem_add hP1 hP2
      · rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_min_zero hi1)
          (intervalIntegrable_min_zero hi2)]
        exact mem_add hM1 hM2
    next => simp at h

/-- A passing `cellChk` on a cell `[x, y]`, `0 ≤ x`, `y ≤ 1`: the ends are ordered and the shipped
pairs enclose the cell's `∫ max(w_d, 0)` and `∫ min(w_d, 0)`. -/
theorem cellChk_sound {sl d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc Ta Tb : DI}
    {plan : List WPiece × List Int} {wp wm : Int × Int} {x y : ℝ} (hK : Mem p Kc (Sausage.K d))
    (hx : Mem p Ta x) (hy : Mem p Tb y) (hx0 : 0 ≤ x) (hy1 : y ≤ 1)
    (h : cellChk p sl d Kc Ta Tb plan wp wm = true) :
    x ≤ y ∧
      ((wp.1 : ℝ) / 2 ^ p ≤ ∫ t in x..y, max (wK4 d t) 0 ∧
        ∫ t in x..y, max (wK4 d t) 0 ≤ (wp.2 : ℝ) / 2 ^ p) ∧
      ((wm.1 : ℝ) / 2 ^ p ≤ ∫ t in x..y, min (wK4 d t) 0 ∧
        ∫ t in x..y, min (wK4 d t) 0 ≤ (wm.2 : ℝ) / 2 ^ p) := by
  simp only [cellChk, Bool.and_eq_true] at h
  obtain ⟨⟨hFa, hFb⟩, h⟩ := h
  split at h
  next aP aM hgo =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hxy : x ≤ y := hx.le_of_hi_le hy (cellGo_order hgo)
    obtain ⟨-, hP, hM⟩ := cellGo_sound hd hK hy hy1 (mem_wPrimDI hd hK hy hy1 hFb) hx hx0
      (mem_wPrimDI hd hK hx (hxy.trans hy1) hFa) hgo
    rw [integral_max_wK4_eq hd hx0 hxy hy1, integral_min_wK4_eq hd hx0 hxy hy1]
    exact ⟨hxy, ⟨aux_kws_lo hP h1, aux_kws_hi hP h2⟩, aux_kws_lo hM h3, aux_kws_hi hM h4⟩
  next => simp at h

/-! ## The grid -/

/-- The right end of a grid cell: the next node, or `1` after the last. -/
def nextNode (p : ℕ) : List Int → DI × Bool
  | [] => (ofInt p 1, true)
  | μ' :: _ => tauDI p μ'

private theorem aux_kws_gridGo_cons (p sl d : ℕ) (Kc : DI) (μ : Int) (rest : List Int)
    (c : List WPiece × List Int) (cs : List (List WPiece × List Int)) (wp wm : Int × Int)
    (wps wms : List (Int × Int)) :
    gridGo p sl d Kc (μ :: rest) (c :: cs) (wp :: wps) (wm :: wms) =
      ((tauDI p μ).2 && (nextNode p rest).2 &&
        cellChk p sl d Kc (tauDI p μ).1 (nextNode p rest).1 c wp wm &&
        gridGo p sl d Kc rest cs wps wms) := by
  cases rest <;> rfl

private theorem aux_kws_nextNode {τ : ℕ → ℝ} {rest : List Int} (μ : Int)
    (hτ : ∀ (a : ℕ) (ha : a < (μ :: rest).length), τ a = tauVal p (μ :: rest)[a])
    (hτn : τ (μ :: rest).length = 1) (hB : (nextNode p rest).2 = true) :
    Mem p (nextNode p rest).1 (τ 1) ∧ 0 ≤ τ 1 ∧ τ 1 ≤ 1 := by
  cases rest with
  | nil =>
    simp only [List.length_cons, List.length_nil, zero_add] at hτn
    rw [hτn]
    exact ⟨aux_kws_mem_one p, zero_le_one, le_rfl⟩
  | cons μ' rest' =>
    have h1 : τ 1 = tauVal p μ' := hτ 1 (by simp)
    rw [h1]
    exact ⟨mem_tauDI hB, tauVal_mem hB⟩

/-- A passing `gridGo`: the lists run in lockstep, the grid is non-decreasing in `[0, 1]`, and each
cell's shipped pairs enclose its `∫ max(w_d, 0)` and `∫ min(w_d, 0)`. -/
theorem gridGo_sound {sl d : ℕ} (hd : d = 5 ∨ d = 6 ∨ d = 7) {Kc : DI}
    (hK : Mem p Kc (Sausage.K d)) :
    ∀ {mus : List Int} {cells : List (List WPiece × List Int)} {Wp Wm : List (Int × Int)}
      (τ : ℕ → ℝ), gridGo p sl d Kc mus cells Wp Wm = true →
      (∀ (a : ℕ) (ha : a < mus.length), τ a = tauVal p mus[a]) → τ mus.length = 1 →
      Wp.length = mus.length ∧ Wm.length = mus.length ∧
      (∀ a, a < mus.length → 0 ≤ τ a ∧ τ a ≤ τ (a + 1) ∧ τ (a + 1) ≤ 1) ∧
      (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
        (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (wK4 d t) 0 ∧
          ∫ t in τ a..τ (a + 1), max (wK4 d t) 0 ≤ (c.2 : ℝ) / 2 ^ p) ∧
      (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
        (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (wK4 d t) 0 ∧
          ∫ t in τ a..τ (a + 1), min (wK4 d t) 0 ≤ (c.2 : ℝ) / 2 ^ p)
  | [], cells, Wp, Wm, _, h, _, _ => by
    rcases cells with _ | ⟨_, _⟩ <;> rcases Wp with _ | ⟨_, _⟩ <;>
      rcases Wm with _ | ⟨_, _⟩ <;> simp [gridGo] at h ⊢
  | μ :: rest, [], _, _, _, h, _, _ => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [gridGo] at h
  | μ :: rest, _ :: _, [], _, _, h, _, _ => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [gridGo] at h
  | μ :: rest, _ :: _, _ :: _, [], _, h, _, _ => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [gridGo] at h
  | μ :: rest, c :: cs, wp :: wps, wm :: wms, τ, h, hτ, hτn => by
    rw [aux_kws_gridGo_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hA, hB⟩, hc⟩, hg⟩ := h
    have hτ0 : τ 0 = tauVal p μ := hτ 0 (by simp)
    have hA' : Mem p (tauDI p μ).1 (τ 0) := hτ0 ▸ mem_tauDI hA
    have h00 : 0 ≤ τ 0 := hτ0 ▸ (tauVal_mem hA).1
    obtain ⟨hB', -, hB1⟩ := aux_kws_nextNode μ hτ hτn hB
    obtain ⟨h01, hWp0, hWm0⟩ := cellChk_sound hd hK hA' hB' h00 hB1 hc
    obtain ⟨ihWp, ihWm, ihτ, ihP, ihM⟩ := gridGo_sound hd hK (fun a => τ (a + 1)) hg
      (fun a ha => by
        have := hτ (a + 1) (by simp; omega)
        rwa [List.getElem_cons_succ] at this) (by simpa using hτn)
    refine ⟨by simp [ihWp], by simp [ihWm], ?_, ?_, ?_⟩
    · intro a ha
      cases a with
      | zero => exact ⟨h00, h01, hB1⟩
      | succ a => exact ihτ a (by simp at ha; omega)
    · intro a c' hc'
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
        subst hc'
        exact hWp0
      | succ a => exact ihP a c' (by simpa using hc')
    · intro a c' hc'
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
        subst hc'
        exact hWm0
      | succ a => exact ihM a c' (by simpa using hc')

/-! ## The master-weight check -/

/-- **Soundness of the master-weight check** (`pointLower_of_slices`'s cell weights): a passing
`weightChk` at `d` gives `d ∈ {5, 6, 7}`, a non-decreasing grid `τ_a = μ_a/√(1 + μ_a²)` in
`[0, 1]` ending at `τ_n = 1`, and per cell `[τ_a, τ_{a+1}]` enclosures of `∫ max(w_d, 0)` (`Wp`)
and `∫ min(w_d, 0)` (`Wm`). -/
theorem weightChk_sound {p sl d : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : weightChk p sl d mus plans Wp Wm = true) (τ : ℕ → ℝ)
    (hτ : ∀ (a : ℕ) (ha : a < mus.length),
      τ a = ((mus[a] : Int) : ℝ) / 2 ^ p / √(1 + (((mus[a] : Int) : ℝ) / 2 ^ p) ^ 2))
    (hτn : τ mus.length = 1) :
    (d = 5 ∨ d = 6 ∨ d = 7) ∧ Wp.length = mus.length ∧ Wm.length = mus.length ∧
    (∀ a, a < mus.length → 0 ≤ τ a ∧ τ a ≤ τ (a + 1) ∧ τ (a + 1) ≤ 1) ∧
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (wK4 d t) 0 ∧
        ∫ t in τ a..τ (a + 1), max (wK4 d t) 0 ≤ (c.2 : ℝ) / 2 ^ p) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (wK4 d t) 0 ∧
        ∫ t in τ a..τ (a + 1), min (wK4 d t) 0 ≤ (c.2 : ℝ) / 2 ^ p) := by
  unfold weightChk at h
  split at h
  next => simp at h
  next Kc hKd =>
    split at h
    next => simp at h
    next cells _ =>
      obtain ⟨hK, hd⟩ := mem_Kd hKd
      exact ⟨hd, gridGo_sound hd hK τ h (fun a ha => hτ a ha) hτn⟩

/-- The `max` cell weights of a passing `weightChk`, in the shape of `pointLower_of_slices`'s
`hWp`. -/
theorem weightChk_hWp {p sl d : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : weightChk p sl d mus plans Wp Wm = true) (τ : ℕ → ℝ)
    (hτ : ∀ (a : ℕ) (ha : a < mus.length),
      τ a = ((mus[a] : Int) : ℝ) / 2 ^ p / √(1 + (((mus[a] : Int) : ℝ) / 2 ^ p) ^ 2))
    (hτn : τ mus.length = 1) :
    ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (wK4 d t) 0 :=
  fun a c hc => ((weightChk_sound h τ hτ hτn).2.2.2.2.1 a c hc).1

/-- The `min` cell weights of a passing `weightChk`, in the shape of `pointLower_of_slices`'s
`hWm`. -/
theorem weightChk_hWm {p sl d : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : weightChk p sl d mus plans Wp Wm = true) (τ : ℕ → ℝ)
    (hτ : ∀ (a : ℕ) (ha : a < mus.length),
      τ a = ((mus[a] : Int) : ℝ) / 2 ^ p / √(1 + (((mus[a] : Int) : ℝ) / 2 ^ p) ^ 2))
    (hτn : τ mus.length = 1) :
    ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (wK4 d t) 0 :=
  fun a c hc => ((weightChk_sound h τ hτ hτn).2.2.2.2.2 a c hc).1

end Sausage.Small.K4

#print axioms Sausage.Small.K4.weightChk_sound
#print axioms Sausage.Small.K4.weightChk_hWp
#print axioms Sausage.Small.K4.weightChk_hWm
