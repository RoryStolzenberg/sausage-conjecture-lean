import SausageLean.Trk.Leaf

/-!
# Enclosure, part 2: `hFun` encloses `h_ℓ`; `gramInfeasible` is sound; Gram minors are `≥ 0`
(`lem:d5-cert`; `Cert/TrkLeaf.lean` `mkHC`, `hFun`, `gramInfeasible`)

* `hFun 48 (mkHC 48 llo (Tv 48)) (thin q)` encloses `hK (llo/2⁴⁸) (q/2⁴⁸)` for `llo ≥ 2⁴⁸`,
  `q ≥ 2²⁴` (the thresholds that keep every `DI.divPos` divisor's `lo` positive: `√w ≥ 1`,
  `w ≥ 1`, `q² ≥ 2⁻⁴⁸`): `hK ℓ q = N₅(√(min q 1))/q²` with the closed form `Nprofile_five_eq`
  (`w = ℓ² + min q 1`, `N = w'²/4 − T(2/(3ℓ) − w^{−1/2} + (ℓ²/3) w^{−3/2})`, `w' = min q 1`),
  assembled from `Cert/TrkSound.lean`'s `mem_add`, `mem_sub`, `mem_mul`, `mem_divPos`,
  `mem_divNat`, `mem_minI`, `mem_sqrtNN`, `mem_ofInt`, `mem_ofRat` (note `w^{−1/2} = 1/√w` and
  `w^{−3/2} = (1/√w)/w` — `Real.rpow_neg`, `Real.sqrt_eq_rpow`).
* `gramInfeasible 48 b = true ⟹` some principal `3×3` minor `1 + 2abc − a² − b² − c²` is negative at
  every `g` in the box (the interval evaluation's `hi < 0`; `mem_*` again).
* For unit vectors `u`, every such minor of `gram6 u` is `≥ 0`: with `a = ⟪u i, u j⟫`,
  `b = ⟪u i, u k⟫`, `c = ⟪u j, u k⟫`, Cauchy–Schwarz on `v := u j − a • u i` and
  `w := u k − b • u i` (`⟪v, w⟫ = c − ab`, `‖v‖² = 1 − a²`, `‖w‖² = 1 − b²`) gives
  `(c − ab)² ≤ (1 − a²)(1 − b²)`, i.e. the minor `≥ 0` (`real_inner_mul_inner_self_le`).

`sqrtLo` and the `divPos` by `√w`: `DI.sqrtLo n` returns `0` (not a refusal) when its 64-step
Newton iteration has not reached `⌊√n⌋`, and `DI.divPos` by an interval with `lo = 0` returns
junk (`Int` division by zero). `hFun_mem` does not need `sqrtLo > 0` as a hypothesis:
`aux_e2_sqrtIter_start` proves the iteration reaches `⌊√n⌋` within its fuel for `1 ≤ n < 2¹⁹²`
(two plain steps, five quadratic steps, then halving), so `sw.lo = 0` forces `w ≥ 2⁹⁶`, and the
junk interval `[≤ 0, ≥ 1]/2⁴⁸` then still contains `1/√w ≤ 2⁻⁴⁸`.

Lane `leantrk`, 2026-10-07. Helper: `leantrk-encl2`.
-/

open Sausage.Cert.Trk

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

/-- `Tv 48` encloses `T 5 = 15/8`. -/
theorem Tv_mem : DI.Mem 48 (Tv 48) (T 5) := by
  have h := mem_ofRat 48 15 (den := 8) (by norm_num)
  rw [T_five]
  change DI.Mem 48 (DI.ofRat 48 15 8) _
  convert h using 1

/-- `thin q` encloses `q / 2⁴⁸`. -/
theorem thin_mem (q : Int) : DI.Mem 48 (thin q) ((q : ℝ) / 2 ^ 48) :=
  ⟨le_refl _, le_refl _⟩

/-! ### `sqrtLo`: the Newton iteration converges within its fuel for `n < 2¹⁹²` -/

private theorem aux_e2_sqrtIter_succ (n f x : ℕ) :
    sqrtIter n (f + 1) x = if (x + n / x) / 2 < x then sqrtIter n f ((x + n / x) / 2) else x :=
  rfl

private theorem aux_e2_sqrtIter_zero (n x : ℕ) : sqrtIter n 0 x = x := rfl

/-- One Newton step never drops below `⌊√n⌋` (AM–GM in floor arithmetic). -/
private theorem aux_e2_ge (n x : ℕ) (hx : 0 < x) : Nat.sqrt n ≤ (x + n / x) / 2 := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_div_mul_add (a := n) hx
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  by_contra h
  have h3 : x + n / x + 1 ≤ 2 * Nat.sqrt n := by omega
  have h4 := Nat.mul_le_mul h3 h3
  generalize n / x = q at h2 h4
  generalize Nat.sqrt n = s at h1 h4
  zify at h1 h2 h4
  nlinarith [sq_nonneg ((x : ℤ) - q - 1)]

private theorem aux_e2_div_le {n x : ℕ} (hlt : Nat.sqrt n < x) : n / x ≤ Nat.sqrt n := by
  have h := Nat.lt_succ_sqrt n
  have hx : 0 < x := by omega
  have : n / x < Nat.sqrt n + 1 := by
    rw [Nat.div_lt_iff_lt_mul hx]
    calc n < (Nat.sqrt n).succ * (Nat.sqrt n).succ := h
      _ ≤ (Nat.sqrt n + 1) * x := Nat.mul_le_mul_left _ hlt
  omega

/-- Above `⌊√n⌋` a Newton step strictly decreases and halves the excess. -/
private theorem aux_e2_half {n x : ℕ} (hlt : Nat.sqrt n < x) :
    (x + n / x) / 2 < x ∧ (x + n / x) / 2 - Nat.sqrt n ≤ (x - Nat.sqrt n) / 2 := by
  have := aux_e2_div_le hlt
  omega

/-- The quadratic decrease: `2s (y − s) ≤ (x − s)² + 2s`. -/
private theorem aux_e2_quad {n x : ℕ} (hlt : Nat.sqrt n < x) :
    2 * Nat.sqrt n * ((x + n / x) / 2 - Nat.sqrt n) ≤
      (x - Nat.sqrt n) * (x - Nat.sqrt n) + 2 * Nat.sqrt n := by
  have hx : 0 < x := by omega
  have hge := aux_e2_ge n x hx
  have h := Nat.lt_succ_sqrt n
  have hq := Nat.div_mul_le_self n x
  have hy : 2 * ((x + n / x) / 2) ≤ x + n / x := Nat.mul_div_le _ 2
  generalize (x + n / x) / 2 = y at hge hy ⊢
  generalize n / x = q at hq hy
  generalize Nat.sqrt n = s at hlt hge h ⊢
  have hsx : s ≤ x := hlt.le
  have hsy : (s : ℤ) ≤ y := by exact_mod_cast hge
  have hsx' : (s : ℤ) ≤ x := by exact_mod_cast hsx
  zify [hge, hsx] at h hq hy ⊢
  have hns : (n : ℤ) ≤ s * s + 2 * s := by nlinarith
  have hyx : 0 ≤ (y : ℤ) - s := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hsx' hyx,
    mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg x)]

private theorem aux_e2_step {n f x : ℕ} (hn : 0 < n) (hx : Nat.sqrt n ≤ x)
    (h : Nat.sqrt n < x → sqrtIter n f ((x + n / x) / 2) = Nat.sqrt n) :
    sqrtIter n (f + 1) x = Nat.sqrt n := by
  rw [aux_e2_sqrtIter_succ]
  rcases hx.lt_or_eq with hlt | heq
  · simp only [(aux_e2_half hlt).1, ↓reduceIte]; exact h hlt
  · have hs : 0 < Nat.sqrt n := Nat.sqrt_pos.2 hn
    have := aux_e2_ge n x (heq ▸ hs)
    have hc : ¬ (x + n / x) / 2 < x := by omega
    simp only [hc, ↓reduceIte]; exact heq.symm

private theorem aux_e2_stop {n : ℕ} (hn : 0 < n) :
    ∀ f x, Nat.sqrt n ≤ x → x - Nat.sqrt n < 2 ^ f → sqrtIter n f x = Nat.sqrt n
  | 0, x, hx, hd => by rw [aux_e2_sqrtIter_zero]; simp at hd; omega
  | f + 1, x, hx, hd => aux_e2_step hn hx fun hlt => by
      have h1 := (aux_e2_half hlt).2
      have h2 := aux_e2_ge n x (by omega)
      refine aux_e2_stop hn f _ h2 ?_
      rw [pow_succ] at hd; omega

private theorem aux_e2_qstep {n f : ℕ} (hn : 0 < n) {P Q : ℕ} (hP : 4 ≤ P) (hQ : Q = 2 * P * P)
    (h : ∀ y, Nat.sqrt n ≤ y → (y - Nat.sqrt n) * Q ≤ Nat.sqrt n + 2 * Q →
      sqrtIter n f y = Nat.sqrt n)
    (x : ℕ) (hx : Nat.sqrt n ≤ x) (hd : (x - Nat.sqrt n) * P ≤ Nat.sqrt n + 2 * P) :
    sqrtIter n (f + 1) x = Nat.sqrt n := by
  refine aux_e2_step hn hx fun hlt => h _ (aux_e2_ge n x (by omega)) ?_
  have hhalf := (aux_e2_half hlt).2
  have hquad := aux_e2_quad hlt
  subst hQ
  generalize (x + n / x) / 2 - Nat.sqrt n = e at hhalf hquad ⊢
  generalize x - Nat.sqrt n = d at hhalf hquad hd
  generalize Nat.sqrt n = s at hhalf hquad hd ⊢
  rcases lt_or_ge s P with hsP | hPs
  · have hd2 : d ≤ 2 := by
      by_contra hc
      have : 3 * P ≤ d * P := Nat.mul_le_mul_right _ (by omega)
      omega
    have he : e ≤ 1 := by omega
    have := Nat.mul_le_mul_right (2 * P * P) he
    omega
  · have hs : 0 < s := by omega
    have h1 := Nat.mul_le_mul hd hd
    have h2 := Nat.mul_le_mul_right (P * P) hquad
    have h3 : s * P * 4 ≤ s * P * P := Nat.mul_le_mul_left (s * P) hP
    have h4 : P * P ≤ s * P := Nat.mul_le_mul_right _ hPs
    have : s * (e * (2 * P * P)) ≤ s * (s + 2 * (2 * P * P)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hs

/-- **The Newton iteration of `sqrtLo` converges within its fuel for `n < 2¹⁹²`**: two plain
steps, five quadratic steps (excess `≤ s/2^P` with `P = 3, 7, 15, 31, 63, 127`), then halving. -/
private theorem aux_e2_sqrtIter_start {n : ℕ} (hn : 0 < n) (hn' : n < 2 ^ 192) :
    sqrtIter n 64 (sqrtStart n) = Nat.sqrt n := by
  have hs : Nat.sqrt n < 2 ^ 96 := by
    rw [Nat.sqrt_lt]; calc n < 2 ^ 192 := hn'
      _ = 2 ^ 96 * 2 ^ 96 := by norm_num
  have L57 : ∀ y, Nat.sqrt n ≤ y → (y - Nat.sqrt n) * 2 ^ 127 ≤ Nat.sqrt n + 2 * 2 ^ 127 →
      sqrtIter n 57 y = Nat.sqrt n := fun y hy hd =>
    aux_e2_stop hn 57 y hy (by norm_num at hd hs ⊢; omega)
  have L58 := aux_e2_qstep hn (P := 2 ^ 63) (Q := 2 ^ 127) (by norm_num) (by norm_num) L57
  have L59 := aux_e2_qstep hn (P := 2 ^ 31) (Q := 2 ^ 63) (by norm_num) (by norm_num) L58
  have L60 := aux_e2_qstep hn (P := 2 ^ 15) (Q := 2 ^ 31) (by norm_num) (by norm_num) L59
  have L61 := aux_e2_qstep hn (P := 2 ^ 7) (Q := 2 ^ 15) (by norm_num) (by norm_num) L60
  have L62 := aux_e2_qstep hn (P := 8) (Q := 2 ^ 7) (by norm_num) (by norm_num) L61
  have L63 : ∀ x, Nat.sqrt n ≤ x → (x - Nat.sqrt n) * 2 ≤ Nat.sqrt n →
      sqrtIter n 63 x = Nat.sqrt n := fun x hx hd =>
    aux_e2_step hn hx fun hlt => L62 _ (aux_e2_ge n x (by omega)) (by
      have hq := aux_e2_quad hlt
      have hs0 : 0 < Nat.sqrt n := by omega
      generalize (x + n / x) / 2 - Nat.sqrt n = e at hq ⊢
      generalize x - Nat.sqrt n = d at hq hd
      generalize Nat.sqrt n = s at hq hd hs0 ⊢
      have h1 := Nat.mul_le_mul hd hd
      have : s * (e * 8) ≤ s * (s + 2 * 8) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this hs0)
  -- the start `2^(⌊log₂ n⌋/2 + 1)` lies in `[s, 2s]`
  have hL1 := Nat.lt_log2_self (n := n)
  have hL2 := Nat.log2_self_le (n := n) (by omega)
  set L := n.log2
  have hlo : 2 ^ (L / 2) ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt, ← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hL2
  have hhi : Nat.sqrt n < sqrtStart n := by
    rw [Nat.sqrt_lt, sqrtStart, ← pow_add]
    exact lt_of_lt_of_le hL1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hst : sqrtStart n = 2 * 2 ^ (L / 2) := by rw [sqrtStart, pow_succ]; ring
  exact aux_e2_step hn hhi.le fun hlt => L63 _ (aux_e2_ge n _ (by omega)) (by
    have := (aux_e2_half hlt).2; omega)

/-- `sqrtLo n > 0` for `1 ≤ n < 2¹⁹²`. -/
private theorem aux_e2_sqrtLo_pos {n : ℕ} (hn : 0 < n) (hn' : n < 2 ^ 192) : 0 < sqrtLo n := by
  unfold sqrtLo
  simp only [aux_e2_sqrtIter_start hn hn', Nat.sqrt_le n, ↓reduceIte]
  exact Nat.sqrt_pos.2 hn


/-! ### `hFun` -/

private theorem aux_e2_imin (a b : Int) : imin a b = min a b := by
  rw [imin_eq, Sausage.Cert.imin_eq]

private theorem aux_e2_imax (a b : Int) : imax a b = max a b := by
  rw [imax_eq, Sausage.Cert.imax_eq]

private theorem aux_e2_rpow_half {w : ℝ} (hw : 0 < w) :
    w ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt w := by
  rw [neg_div, Real.rpow_neg hw.le, Real.sqrt_eq_rpow]
  exact inv_eq_one_div _

private theorem aux_e2_rpow_three_half {w : ℝ} (hw : 0 < w) :
    w ^ (-(3 : ℝ) / 2) = 1 / Real.sqrt w / w := by
  rw [neg_div, Real.rpow_neg hw.le, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add hw, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp

/-- The closed form of `h_ℓ(x)` in the shape `hFun` evaluates. -/
private theorem aux_e2_hK_eq {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx : 0 < x) :
    hK ℓ x = (min x 1 * min x 1 / 4 - T 5 * (2 / 3 / ℓ - 1 / Real.sqrt (ℓ * ℓ + min x 1) +
      ℓ * ℓ / 3 * (1 / Real.sqrt (ℓ * ℓ + min x 1) / (ℓ * ℓ + min x 1)))) / (x * x) := by
  have hm : 0 < min x 1 := lt_min hx one_pos
  have hW : 0 < ℓ * ℓ + min x 1 := by positivity
  unfold hK
  rw [Nprofile_five_eq hℓ (Real.sqrt_nonneg _), Real.sq_sqrt hm.le,
    show Real.sqrt (min x 1) ^ 4 = min x 1 * min x 1 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hm.le]; ring,
    show ℓ ^ 2 + min x 1 = ℓ * ℓ + min x 1 by ring, aux_e2_rpow_half hW,
    aux_e2_rpow_three_half hW]
  ring

/-- **`hFun` encloses `h_ℓ`** at the thin `ℓ = llo/2⁴⁸ ≥ 1` and thin `q ≥ 2⁻²⁴`. -/
theorem hFun_mem {llo : Int} (hllo : twoPow 48 ≤ llo) {q : Int} (hq : twoPow 24 ≤ q) :
    DI.Mem 48 (hFun 48 (mkHC 48 llo (Tv 48)) (thin q)) (hK ((llo : ℝ) / 2 ^ 48) ((q : ℝ) / 2 ^ 48)) := by
  have h48 : twoPow 48 = 281474976710656 := by decide
  have h24 : twoPow 24 = 16777216 := by decide
  rw [h48] at hllo
  rw [h24] at hq
  set ℓ : ℝ := (llo : ℝ) / 2 ^ 48 with hℓdef
  set x : ℝ := (q : ℝ) / 2 ^ 48 with hxdef
  have hℓ : 0 < ℓ := by
    have : (0 : ℝ) < llo := by exact_mod_cast (by omega : (0 : ℤ) < llo)
    positivity
  have hx : 0 < x := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : (0 : ℤ) < q)
    positivity
  -- the integer positivity facts the `divPos` steps need
  set one := DI.ofInt 48 1 with hone
  set l2 := DI.mul 48 (thin llo) (thin llo) with hl2
  set qq := DI.minI (thin q) one with hqq
  set w := DI.add l2 qq with hw
  set sw := DI.sqrtNN 48 w with hsw
  have hl2lo : 281474976710656 ≤ l2.lo := by
    simp only [hl2, DI.mul, thin, aux_e2_imin, min_self, fdiv, h48]
    rw [Int.le_ediv_iff_mul_le (by norm_num)]
    nlinarith
  have hqqlo : 0 < qq.lo := by
    simp only [hqq, hone, DI.minI, thin, DI.ofInt, aux_e2_imin, h48]
    omega
  have hwlo : 0 < w.lo := by simp only [hw, DI.add]; omega
  have hqqm : 0 < (DI.mul 48 (thin q) (thin q)).lo := by
    simp only [DI.mul, thin, aux_e2_imin, min_self, fdiv, h48]
    have : 1 ≤ q * q / 281474976710656 := by
      rw [Int.le_ediv_iff_mul_le (by norm_num)]; nlinarith
    omega
  -- the real enclosures
  have mL := thin_mem llo
  have mQ := thin_mem q
  have mOne : DI.Mem 48 one 1 := by have := mem_ofInt 48 1; simpa using this
  have mL2 : DI.Mem 48 l2 (ℓ * ℓ) := mem_mul mL mL
  have mQQ : DI.Mem 48 qq (min x 1) := mem_minI mQ mOne
  have mW : DI.Mem 48 w (ℓ * ℓ + min x 1) := mem_add mL2 mQQ
  have mSW : DI.Mem 48 sw (Real.sqrt (ℓ * ℓ + min x 1)) := mem_sqrtNN mW
  have mI1 : DI.Mem 48 (DI.divPos 48 one sw) (1 / Real.sqrt (ℓ * ℓ + min x 1)) := by
    by_cases hswlo : 0 < sw.lo
    · exact mem_divPos hswlo mOne mSW
    -- `sw.lo = 0`: `sqrtLo`'s Newton iteration ran out of fuel, which needs `w ≥ 2⁹⁶`; then
    -- `divPos` by `sw` returns the junk `[≤ 0, ≥ 1] / 2⁴⁸`, which still contains `1/√w ≤ 2⁻⁴⁸`
    have hswlo' : sw.lo = ((sqrtLo ((imax w.lo 0).toNat * 2 ^ 48) : ℕ) : ℤ) := rfl
    have hlo0 : sw.lo = 0 := by omega
    have hbig : 2 ^ 192 ≤ (imax w.lo 0).toNat * 2 ^ 48 := by
      by_contra hc
      have hpos : 0 < (imax w.lo 0).toNat * 2 ^ 48 := by
        rw [aux_e2_imax, max_eq_left hwlo.le]
        exact Nat.mul_pos (by omega) (by positivity)
      have := aux_e2_sqrtLo_pos hpos (by omega)
      omega
    have hwbig : (2 : ℤ) ^ 144 ≤ w.lo := by
      rw [aux_e2_imax, max_eq_left hwlo.le,
        show (2 : ℕ) ^ 192 = 2 ^ 144 * 2 ^ 48 by norm_num] at hbig
      have := Nat.le_of_mul_le_mul_right hbig (by positivity)
      norm_num at this ⊢
      omega
    have hWr : (2 : ℝ) ^ 96 ≤ ℓ * ℓ + min x 1 := by
      have h1 := mW.1
      have : ((2 : ℝ) ^ 144) ≤ (w.lo : ℝ) := by exact_mod_cast hwbig
      calc (2 : ℝ) ^ 96 = 2 ^ 144 / 2 ^ 48 := by norm_num
        _ ≤ (w.lo : ℝ) / 2 ^ 48 := by gcongr
        _ ≤ _ := h1
    have hsq : (2 : ℝ) ^ 48 ≤ Real.sqrt (ℓ * ℓ + min x 1) := by
      calc (2 : ℝ) ^ 48 = Real.sqrt (((2 : ℝ) ^ 48) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by norm_num at hWr ⊢; exact hWr)
    have hswhi : 0 < sw.hi := by
      have h1 := mSW.2
      have : (0 : ℝ) < (sw.hi : ℝ) / 2 ^ 48 := lt_of_lt_of_le (by positivity) (hsq.trans h1)
      have : (0 : ℝ) < (sw.hi : ℝ) := by
        rwa [div_pos_iff_of_pos_right (by positivity)] at this
      exact_mod_cast this
    have hI1lo : (DI.divPos 48 one sw).lo ≤ 0 := by
      simp only [DI.divPos, aux_e2_imin, hlo0, fdiv, Int.ediv_zero]
      exact min_le_of_left_le (min_le_right _ _)
    have hI1hi : 1 ≤ (DI.divPos 48 one sw).hi := by
      simp only [DI.divPos, aux_e2_imax, cdiv, hone, DI.ofInt, h48]
      refine le_max_of_le_left (le_max_of_le_left ?_)
      rw [Int.le_ediv_iff_mul_le hswhi]
      omega
    have hlo' : ((DI.divPos 48 one sw).lo : ℝ) ≤ 0 := by exact_mod_cast hI1lo
    have hhi' : (1 : ℝ) ≤ ((DI.divPos 48 one sw).hi : ℝ) := by exact_mod_cast hI1hi
    refine ⟨?_, ?_⟩
    · change ((DI.divPos 48 one sw).lo : ℝ) / 2 ^ 48 ≤ _
      exact le_trans (div_nonpos_of_nonpos_of_nonneg hlo' (by positivity)) (by positivity)
    · change _ ≤ ((DI.divPos 48 one sw).hi : ℝ) / 2 ^ 48
      calc 1 / Real.sqrt (ℓ * ℓ + min x 1) ≤ 1 / 2 ^ 48 :=
            one_div_le_one_div_of_le (by positivity) hsq
        _ ≤ _ := by gcongr
  have mC1 : DI.Mem 48 (DI.divPos 48 (DI.ofRat 48 2 3) (thin llo)) (2 / 3 / ℓ) := by
    have := mem_divPos (show 0 < (thin llo).lo by change 0 < llo; omega)
      (mem_ofRat 48 2 (den := 3) (by norm_num)) mL
    simpa using this
  have mC2 : DI.Mem 48 (DI.divNat l2 3) (ℓ * ℓ / 3) := by
    have := mem_divNat (n := 3) (by norm_num) mL2
    simpa using this
  have mI3 := mem_divPos hwlo mI1 mW
  have mBr := mem_add (mem_sub mC1 mI1) (mem_mul mC2 mI3)
  have mN := mem_sub (mem_divNat (n := 4) (by norm_num) (mem_mul mQQ mQQ)) (mem_mul Tv_mem mBr)
  have mH := mem_divPos hqqm mN (mem_mul mQ mQ)
  rw [aux_e2_hK_eq hℓ hx]
  convert mH using 2
  · rfl

/-- One triple of `gramInfeasible`: a negative upper end bounds the real minor. -/
private theorem aux_e2_triple {A B C : DI} {a bb c : ℝ} (hA : DI.Mem 48 A a) (hB : DI.Mem 48 B bb)
    (hC : DI.Mem 48 C c)
    (h : (!ile 0 (DI.sub (DI.sub (DI.sub (DI.add (DI.ofInt 48 1)
      (DI.add (DI.mul 48 (DI.mul 48 A B) C) (DI.mul 48 (DI.mul 48 A B) C)))
      (DI.mul 48 A A)) (DI.mul 48 B B)) (DI.mul 48 C C)).hi) = true) :
    1 + 2 * a * bb * c - a ^ 2 - bb ^ 2 - c ^ 2 < 0 := by
  have m := mem_sub (mem_sub (mem_sub (mem_add (mem_ofInt 48 1)
    (mem_add (mem_mul (mem_mul hA hB) hC) (mem_mul (mem_mul hA hB) hC)))
    (mem_mul hA hA)) (mem_mul hB hB)) (mem_mul hC hC)
  set E := DI.sub (DI.sub (DI.sub (DI.add (DI.ofInt 48 1)
      (DI.add (DI.mul 48 (DI.mul 48 A B) C) (DI.mul 48 (DI.mul 48 A B) C)))
      (DI.mul 48 A A)) (DI.mul 48 B B)) (DI.mul 48 C C)
  have h1 : ¬ (0 ≤ E.hi) := by
    rw [← Sausage.Cert.ile_iff, ← ile_eq]
    simpa using h
  have h2 : (E.hi : ℝ) / 2 ^ 48 < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast (not_le.1 h1)) (by positivity)
  have h3 : 1 + (a * bb * c + a * bb * c) - a * a - bb * bb - c * c ≤ (E.hi : ℝ) / 2 ^ 48 := by
    have := m.2; push_cast at this; exact this
  nlinarith

/-- **`gramInfeasible` is sound**: a negative principal minor on the whole box. -/
theorem gram_sound {b : Box} (h : gramInfeasible 48 b = true) {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : b.Mem ℓ g) : ∃ i j k : Fin 4, i < j ∧ j < k ∧ minor3 g i j k < 0 := by
  have hg : ∀ p : Fin 6, DI.Mem 48 (b.g.getD p ⟨0, 0⟩) (g p) := hmem.2
  simp only [gramInfeasible, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
  rcases h with h | h | h | h
  · refine ⟨0, 1, 2, by decide, by decide, ?_⟩
    have := aux_e2_triple (hg 0) (hg 1) (hg 3) h
    simpa [minor3, gOf, pidxF] using this
  · refine ⟨0, 1, 3, by decide, by decide, ?_⟩
    have := aux_e2_triple (hg 0) (hg 2) (hg 4) h
    simpa [minor3, gOf, pidxF] using this
  · refine ⟨0, 2, 3, by decide, by decide, ?_⟩
    have := aux_e2_triple (hg 1) (hg 2) (hg 5) h
    simpa [minor3, gOf, pidxF] using this
  · refine ⟨1, 2, 3, by decide, by decide, ?_⟩
    have := aux_e2_triple (hg 3) (hg 4) (hg 5) h
    simpa [minor3, gOf, pidxF] using this

/-- The principal `3×3` Gram minors of unit vectors are non-negative. -/
theorem minor3_gram6_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {u : Fin 4 → W} (hu : ∀ k, ‖u k‖ = 1) (i j k : Fin 4) : 0 ≤ minor3 (gram6 u) i j k := by
  unfold minor3
  rw [gOf_gram6 hu, gOf_gram6 hu, gOf_gram6 hu]
  have hii : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hcs := real_inner_mul_inner_self_le (u j - ⟪u i, u j⟫ • u i) (u k - ⟪u i, u k⟫ • u i)
  have hjj : ⟪u j, u j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hkk : ⟪u k, u k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hii,
    hjj, hkk, real_inner_comm (u i) (u j), real_inner_comm (u i) (u k)] at hcs
  nlinarith [hcs]

/--
info: 'Sausage.Trk.hFun_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hFun_mem

/--
info: 'Sausage.Trk.gram_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gram_sound

/--
info: 'Sausage.Trk.minor3_gram6_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms minor3_gram6_nonneg

end Sausage.Trk
