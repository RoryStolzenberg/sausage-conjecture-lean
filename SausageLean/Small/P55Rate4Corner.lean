import SausageLean.Small.P55Rate4Defs
import SausageLean.Small.P55Rate4Div
import SausageLean.Small.P55Rate4Parts
import SausageLean.Small.P55PartsTau
import SausageLean.Small.K4LatLens

/-!
# The rate of `Ψ_B` over a parameter box: the corner values of the parts are sound

`lem:parts-mono` (pass-7c label) for two cuts, at the checker's corners:

* `mem_segD`: `segD` encloses the circular segment `segArea R h` (`0 ≤ segArea ≤ πR²`,
  `segArea_bounds`, its value when the chord misses the disc, `segArea_of_le`,
  `segArea_of_le_neg`);
* `mem_v2posD`: for non-negative thresholds, `v2posD` encloses `v₂` through the closed form
  `it:pm-div` (`v2Closed`), the two-cap lens of `S²` (`pairOf_lens2_sound`) and the segments;
* `mem_v2D`: for every sign, `v2D` encloses `v₂` (the reflections of a cut, and the trivial bounds
  `max(0, a + a′ − vol) ≤ v₂ ≤ min(a, a′)`);
* `parts4_sound`: on a box of `(ρ, t, t′, cos θ)` each part lies between its values at its
  extremal corners (`it:pm-mono`, `it:pm-cell`);
* `form3_sound`: the best of the three representations of a form bounds it.
-/

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3 Sausage.Census.BonfLeaf.S2

private lemma aux_rc_pt (p : Nat) (x : Int) : Mem p (ptD x) ((x : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

private lemma aux_rc_one (p : Nat) : Mem p (ofInt p 1) 1 := by
  have := mem_ofInt p 1; rwa [Int.cast_one] at this

/-! ## Circular segments -/

/-- The segment's area when the chord misses the disc on the far side. -/
theorem segArea_of_le {R h : ℝ} (hR : 0 ≤ R) (h1 : R ≤ h) : segArea R h = 0 := by
  unfold segArea
  have hs : √(R ^ 2 - h ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by nlinarith)
  rcases hR.lt_or_eq with hR0 | hR0
  · rw [Real.arccos_eq_zero.2 ((one_le_div hR0).2 h1), hs]; ring
  · subst hR0; rw [hs]; ring

/-- The segment's area when the chord misses the disc on the near side: the whole disc. -/
theorem segArea_of_le_neg {R h : ℝ} (hR : 0 ≤ R) (h1 : h ≤ -R) : segArea R h = π * R ^ 2 := by
  unfold segArea
  have hs : √(R ^ 2 - h ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by nlinarith)
  rcases hR.lt_or_eq with hR0 | hR0
  · rw [Real.arccos_eq_pi.2 ((div_le_iff₀ hR0).2 (by linarith)), hs]; ring
  · subst hR0; rw [hs]; ring

private lemma aux_rc_sin_mul_cos {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    0 ≤ Real.sin φ * Real.cos φ ∧ Real.sin φ * Real.cos φ ≤ φ := by
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hc0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1
  have hc1 := Real.cos_le_one φ
  have hs := Real.sin_le h0
  exact ⟨mul_nonneg hs0 hc0, by nlinarith⟩

/-- **`0 ≤ segArea R h ≤ πR²`** for `R ≥ 0`. -/
theorem segArea_bounds {R h : ℝ} (hR : 0 ≤ R) : 0 ≤ segArea R h ∧ segArea R h ≤ π * R ^ 2 := by
  have hpi := pi_pos
  rcases le_total R h with h1 | h1
  · rw [segArea_of_le hR h1]; exact ⟨le_rfl, by positivity⟩
  rcases le_total h (-R) with h2 | h2
  · rw [segArea_of_le_neg hR h2]; exact ⟨by positivity, le_rfl⟩
  rcases hR.lt_or_eq with hR0 | hR0
  swap
  · subst hR0
    have : √((0 : ℝ) ^ 2 - h ^ 2) = 0 := Real.sqrt_eq_zero'.2 (by nlinarith)
    unfold segArea; simp only [this]; simp
  set z := h / R
  have hz1 : -1 ≤ z := by rw [le_div_iff₀ hR0]; linarith
  have hz2 : z ≤ 1 := by rw [div_le_iff₀ hR0]; linarith
  set φ := Real.arccos z
  have hcos : Real.cos φ = z := Real.cos_arccos hz1 hz2
  have hsin : Real.sin φ = √(1 - z ^ 2) := Real.sin_arccos z
  have hh : h = R * z := by simp only [z]; field_simp
  have hsq : √(R ^ 2 - h ^ 2) = R * Real.sin φ := by
    rw [hsin, hh, show R ^ 2 - (R * z) ^ 2 = R ^ 2 * (1 - z ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]
  have e1 : Real.arccos (h / R) = φ := rfl
  have hval : segArea R h = R ^ 2 * (φ - Real.sin φ * Real.cos φ) := by
    unfold segArea; rw [hsq, e1, hcos, hh]; ring
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg z
  have hφπ : φ ≤ π := Real.arccos_le_pi z
  have key : 0 ≤ φ - Real.sin φ * Real.cos φ ∧ φ - Real.sin φ * Real.cos φ ≤ π := by
    rcases le_total φ (π / 2) with hφ | hφ
    · obtain ⟨a, b⟩ := aux_rc_sin_mul_cos hφ0 hφ
      constructor <;> linarith
    · have hψ := aux_rc_sin_mul_cos (φ := π - φ) (by linarith) (by linarith)
      rw [Real.sin_pi_sub, Real.cos_pi_sub] at hψ
      constructor <;> nlinarith [hψ.1, hψ.2]
  rw [hval]
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  constructor
  · exact mul_nonneg hR2 key.1
  · nlinarith [key.2]

/-- **`segD` encloses the segment's area** `segArea R h`, from `R2 ∋ R²` and `H ∋ h`. -/
theorem mem_segD {p sl : Nat} {R2 H : DI} {R h : ℝ} (hR : 0 ≤ R) (hR2 : Mem p R2 (R ^ 2))
    (hH : Mem p H h) (hb : (segD p sl R2 H).2 = true) : Mem p (segD p sl R2 H).1 (segArea R h) := by
  have h2p := twoPow_cast_pos p
  have hRm : Mem p (sqrtNN p R2) R := by
    have := mem_sqrtNN hR2; rwa [Real.sqrt_sq hR] at this
  have hfull : Mem p (mul p (piI p) R2) (π * R ^ 2) := mem_mul (mem_piI p) hR2
  unfold segD at hb ⊢
  simp only at hb ⊢
  split_ifs at hb ⊢ with c1 c2 c3
  · -- the chord misses the disc on the far side
    rw [ile_iff] at c1
    have : R ≤ h := hRm.2.trans ((div_le_div_iff_of_pos_right h2p).2 (by exact_mod_cast c1)
      |>.trans hH.1)
    rw [segArea_of_le hR this]; exact ⟨by simp, by simp⟩
  · rw [ile_iff, isub_eq] at c2
    have : h ≤ -R := by
      have h1 : h ≤ (H.hi : ℝ) / 2 ^ p := hH.2
      have c2' : (H.hi : ℝ) ≤ -((sqrtNN p R2).hi : ℝ) := by
        exact_mod_cast (by omega : H.hi ≤ -(sqrtNN p R2).hi)
      have h2 : (H.hi : ℝ) / 2 ^ p ≤ -((sqrtNN p R2).hi : ℝ) / 2 ^ p :=
        (div_le_div_iff_of_pos_right h2p).2 c2'
      have h3 : -((sqrtNN p R2).hi : ℝ) / 2 ^ p ≤ -R := by rw [neg_div]; linarith [hRm.2]
      linarith
    rw [segArea_of_le_neg hR this]; exact hfull
  · rw [ile_iff] at c3
    have hRlo : (0 : Int) < (sqrtNN p R2).lo := by omega
    have hRpos : 0 < R := hRm.pos_of_lo_pos hRlo
    have ha := Fast.mem_acosFastPt (mem_divPos hRlo hH hRm) hb
    have hsq : Mem p (sqrtNN p (sub R2 (sqD p H))) √(R ^ 2 - h ^ 2) :=
      mem_sqrtNN (mem_sub hR2 (mem_sqD hH))
    exact mem_sub (mem_mul hR2 ha) (mem_mul hH hsq)
  · obtain ⟨b0, b1⟩ := segArea_bounds (h := h) hR
    exact ⟨by simp only [Int.cast_zero, zero_div]; exact b0, b1.trans hfull.2⟩

/-! ## `v₂` at a corner -/

private lemma aux_rc_inner_e0_nTheta (θ : ℝ) : ⟪e3 0, nTheta θ⟫ = Real.cos θ := by
  rw [inner_nTheta]; simp [e3]

/-- **`v2posD` encloses `v₂`** at a corner with non-negative thresholds, through the closed
form `lem:parts-mono` `it:pm-div` (pass-7c label). -/
theorem mem_v2posD {p sl : Nat} {r tk tl c : Int} (hb : (v2posD p sl r tk tl c).2 = true) :
    Mem p (v2posD p sl r tk tl c).1
      (v2part ((r : ℝ) / 2 ^ p) ((tk : ℝ) / 2 ^ p) ((tl : ℝ) / 2 ^ p)
        (Real.arccos ((c : ℝ) / 2 ^ p))) := by
  have h2p := twoPow_cast_pos p
  unfold v2posD at hb ⊢
  simp only [Bool.and_eq_true, ile_iff] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hguard, hbit⟩, hA1⟩, hA2⟩, hS⟩, hr1⟩, hk⟩, hl⟩, hk0⟩, hl0⟩ := hb
  set ρ : ℝ := (r : ℝ) / 2 ^ p
  set t : ℝ := (tk : ℝ) / 2 ^ p
  set t' : ℝ := (tl : ℝ) / 2 ^ p
  set z : ℝ := (c : ℝ) / 2 ^ p
  set θ := Real.arccos z
  have hρ : 0 < ρ := div_pos (by exact_mod_cast (by omega : (0 : Int) < r)) h2p
  have ht0 : 0 ≤ t := div_nonneg (by exact_mod_cast hk0) h2p.le
  have ht'0 : 0 ≤ t' := div_nonneg (by exact_mod_cast hl0) h2p.le
  have htρ : t < ρ := (div_lt_div_iff_of_pos_right h2p).2 (by exact_mod_cast (by omega : tk < r))
  have ht'ρ : t' < ρ := (div_lt_div_iff_of_pos_right h2p).2 (by exact_mod_cast (by omega : tl < r))
  have hone := aux_rc_one p
  have hG : Mem p (ptD c) z := aux_rc_pt p c
  have hSm : Mem p (sqrtNN p (sub (ofInt p 1) (sqD p (ptD c)))) √(1 - z ^ 2) :=
    mem_sqrtNN (mem_sub hone (mem_sqD hG))
  have hspos : 0 < √(1 - z ^ 2) := hSm.pos_of_lo_pos (by omega)
  have hz : z ∈ Ioo (-1 : ℝ) 1 := by
    have : 0 < 1 - z ^ 2 := Real.sqrt_pos.1 hspos
    constructor <;> nlinarith
  have hθ0 : 0 < θ := Real.arccos_pos.2 hz.2
  have hθπ : θ < π := Real.arccos_lt_pi.2 hz.1
  have hcos : Real.cos θ = z := Real.cos_arccos hz.1.le hz.2.le
  have hsin : Real.sin θ = √(1 - z ^ 2) := Real.sin_arccos z
  rw [v2Closed ρ t t' θ hρ ht0 ht'0 hθ0 hθπ, hcos, hsin]
  have hrI : Mem p (ptD r) ρ := aux_rc_pt p r
  have hrlo : (0 : Int) < (ptD r).lo := by show 0 < r; omega
  have hCA : Mem p (divPos p (ptD tk) (ptD r)) (t / ρ) := mem_divPos hrlo (aux_rc_pt p tk) hrI
  have hCB : Mem p (divPos p (ptD tl) (ptD r)) (t' / ρ) := mem_divPos hrlo (aux_rc_pt p tl) hrI
  have hca : t / ρ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by have := div_nonneg ht0 hρ.le; linarith, (div_le_one hρ).2 htρ.le⟩
  have hcb : t' / ρ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by have := div_nonneg ht'0 hρ.le; linarith, (div_le_one hρ).2 ht'ρ.le⟩
  have h2π : Mem p (add (piI p) (piI p)) (2 * π) := by
    have := mem_add (mem_piI p) (mem_piI p); rwa [← two_mul] at this
  have hGi : Mem p (ptD c) ⟪e3 0, nTheta θ⟫ := by rw [aux_rc_inner_e0_nTheta, hcos]; exact hG
  have hRi : Mem p (sqrtNN p (sub (ofInt p 1) (sqD p (ptD c)))) √(1 - ⟪e3 0, nTheta θ⟫ ^ 2) := by
    rw [aux_rc_inner_e0_nTheta, hcos]; exact hSm
  have hη : (0 : Int) ≤ eta p := by
    unfold eta fdiv; exact Int.ediv_nonneg (twoPow_pos p).le (by norm_num)
  have hL := Sausage.Small.K4Lat.pairOf_lens2_sound (sl := sl) hη (norm_e3 0) (norm_nTheta θ)
    hca hcb hGi hCA hCB (mem_sqrtNN (mem_sub hone (mem_sqD hCA)))
    (mem_sqrtNN (mem_sub hone (mem_sqD hCB))) hRi (mem_mul h2π (mem_sub hone hCA))
    (mem_mul h2π (mem_sub hone hCB)) h2π hguard hbit
  have hr2 : Mem p (sqD p (ptD r)) (ρ ^ 2) := mem_sqD hrI
  have hR1 : Mem p (sub (sqD p (ptD r)) (sqD p (ptD tk))) (√(ρ ^ 2 - t ^ 2) ^ 2) := by
    rw [Real.sq_sqrt (by nlinarith)]; exact mem_sub hr2 (mem_sqD (aux_rc_pt p tk))
  have hR2 : Mem p (sub (sqD p (ptD r)) (sqD p (ptD tl))) (√(ρ ^ 2 - t' ^ 2) ^ 2) := by
    rw [Real.sq_sqrt (by nlinarith)]; exact mem_sub hr2 (mem_sqD (aux_rc_pt p tl))
  have hSlo : (0 : Int) < (sqrtNN p (sub (ofInt p 1) (sqD p (ptD c)))).lo := by omega
  have hH1 := mem_divPos hSlo (mem_sub (aux_rc_pt p tl) (mem_mul (aux_rc_pt p tk) hG)) hSm
  have hH2 := mem_divPos hSlo (mem_sub (aux_rc_pt p tk) (mem_mul (aux_rc_pt p tl) hG)) hSm
  have hA1m := mem_segD (Real.sqrt_nonneg _) hR1 hH1 hA1
  have hA2m := mem_segD (Real.sqrt_nonneg _) hR2 hH2 hA2
  have := mem_divNat (n := 3) (by norm_num)
    (mem_sub (mem_sub (mem_mul hrI (mem_mul hr2 hL)) (mem_mul (aux_rc_pt p tk) hA1m))
      (mem_mul (aux_rc_pt p tl) hA2m))
  push_cast at this
  exact this

private lemma aux_rc_neg (p : Nat) (x : Int) :
    ((isub 0 x : Int) : ℝ) / 2 ^ p = -((x : ℝ) / 2 ^ p) := by
  rw [isub_eq]; push_cast; ring

/-- A result clamped to valid trivial bounds `B`, or replaced by them, encloses `v`. -/
theorem mem_clampV {p : Nat} {B : DI} {x : DI × Bool} {v : ℝ} (hB : Mem p B v)
    (hx : x.2 = true → Mem p x.1 v) : Mem p (clampV B x) v := by
  have h2p := twoPow_cast_pos p
  unfold clampV
  split_ifs with h
  · obtain ⟨h1, h2⟩ := hx h
    refine ⟨?_, ?_⟩
    · show ((imax x.1.lo B.lo : Int) : ℝ) / 2 ^ p ≤ v
      rw [imax_eq, Int.cast_max, ← max_div_div_right h2p.le]; exact max_le h1 hB.1
    · show v ≤ ((imin x.1.hi B.hi : Int) : ℝ) / 2 ^ p
      rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le]; exact le_min h2 hB.2
  · exact hB

/-- **`v2D` encloses `v₂`** at every corner with `r ≥ 0`, every sign of the thresholds
(`lem:parts-mono`, pass-7c label: a negative threshold's cut is reflected). -/
theorem mem_v2D {p sl : Nat} {r tk tl c : Int} (hr : 0 ≤ r) :
    Mem p (v2D p sl r tk tl c)
      (v2part ((r : ℝ) / 2 ^ p) ((tk : ℝ) / 2 ^ p) ((tl : ℝ) / 2 ^ p)
        (Real.arccos ((c : ℝ) / 2 ^ p))) := by
  have h2p := twoPow_cast_pos p
  set ρ : ℝ := (r : ℝ) / 2 ^ p
  set t : ℝ := (tk : ℝ) / 2 ^ p
  set t' : ℝ := (tl : ℝ) / 2 ^ p
  set θ := Real.arccos ((c : ℝ) / 2 ^ p)
  have hρ : 0 ≤ ρ := div_nonneg (by exact_mod_cast hr) h2p.le
  have hk := mem_capD p hr tk
  have hl := mem_capD p hr tl
  have hv := mem_capD p hr (isub 0 r)
  rw [aux_rc_neg] at hv
  have hk' := mem_capD p hr (isub 0 tk)
  have hl' := mem_capD p hr (isub 0 tl)
  rw [aux_rc_neg] at hk' hl'
  have hc' : Real.arccos (((isub 0 c : Int) : ℝ) / 2 ^ p) = π - θ := by
    rw [aux_rc_neg, Real.arccos_neg]
  have e0 := v0part_eq hρ t t' θ
  have n0 := v0part_nonneg ρ t t' θ
  have le1 := v2part_le_left hρ t t' θ
  have le2 := v2part_le_right hρ t t' θ
  have nn := v2part_nonneg ρ t t' θ
  have hB : Mem p (v2Triv p r tk tl) (v2part ρ t t' θ) := by
    unfold v2Triv Mem
    dsimp only
    constructor
    · rw [imax_eq, Int.cast_max, ← max_div_div_right h2p.le, isub_eq]
      refine max_le (by simpa using nn) ?_
      push_cast
      rw [sub_div, add_div]
      linarith [hk.1, hl.1, hv.2]
    · rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le]
      exact le_min (le1.trans hk.2) (le2.trans hl.2)
  unfold v2D
  split_ifs with h1 h2 h3
  · -- both thresholds negative: `B ∩ H ∩ H′ = B ∖ (H₋ ∪ H′₋)` with the reflected cuts
    refine mem_clampV hB fun hb => ?_
    have hw := mem_v2posD hb
    rw [aux_rc_neg, aux_rc_neg] at hw
    have e1 := v0part_eq hρ (-t) (-t') θ
    have e2 := v0part_eq_neg hρ (-t) (-t') θ
    rw [neg_neg, neg_neg] at e2
    have : v2part ρ t t' θ =
        capF ρ (-ρ) - capF ρ (-t) - capF ρ (-t') + v2part ρ (-t) (-t') θ := by linarith
    rw [this]
    exact mem_add (mem_sub (mem_sub hv hk') hl') hw
  · -- `t < 0 ≤ t′`
    refine mem_clampV hB fun hb => ?_
    have hw := mem_v2posD hb
    rw [aux_rc_neg, hc'] at hw
    rw [v2part_refl_left hρ t t' θ]
    exact mem_sub hl hw
  · -- `t′ < 0 ≤ t`
    refine mem_clampV hB fun hb => ?_
    have hw := mem_v2posD hb
    rw [aux_rc_neg, hc'] at hw
    rw [v2part_refl_right hρ t t' θ]
    exact mem_sub hk hw
  · exact mem_clampV hB fun hb => mem_v2posD hb

/-! ## The parts over a box, and the forms -/

/-- **The parts over a box** (`lem:parts-mono` `it:pm-mono`, `it:pm-cell`, pass-7c label): for
`ρ`, `t`, `t′`, `cos θ` in the box, `parts4` encloses `vol`, `A = a + a′`, `v₂` and `v₀`, each
volume being evaluated at its extremal corner. -/
theorem parts4_sound {p sl : Nat} {r1 r2 k1 k2 l1 l2 c1 c2 : Int} {ρ t t' z : ℝ}
    (hr1 : 0 ≤ r1) (hρ1 : (r1 : ℝ) / 2 ^ p ≤ ρ) (hρ2 : ρ ≤ (r2 : ℝ) / 2 ^ p)
    (ht1 : (k1 : ℝ) / 2 ^ p ≤ t) (ht2 : t ≤ (k2 : ℝ) / 2 ^ p)
    (hl1 : (l1 : ℝ) / 2 ^ p ≤ t') (hl2 : t' ≤ (l2 : ℝ) / 2 ^ p)
    (hz1 : (c1 : ℝ) / 2 ^ p ≤ z) (hz2 : z ≤ (c2 : ℝ) / 2 ^ p) :
    Mem p (parts4 p sl r1 r2 k1 k2 l1 l2 c1 c2).V (capF ρ (-ρ)) ∧
      Mem p (parts4 p sl r1 r2 k1 k2 l1 l2 c1 c2).A (capF ρ t + capF ρ t') ∧
      Mem p (parts4 p sl r1 r2 k1 k2 l1 l2 c1 c2).v2 (v2part ρ t t' (Real.arccos z)) ∧
      Mem p (parts4 p sl r1 r2 k1 k2 l1 l2 c1 c2).v0 (v0part ρ t t' (Real.arccos z)) := by
  have h2p := twoPow_cast_pos p
  have hρ10 : 0 ≤ (r1 : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hr1) h2p.le
  have hρ0 : 0 ≤ ρ := hρ10.trans hρ1
  have hr2 : 0 ≤ r2 := by
    have : (0 : ℝ) ≤ (r2 : ℝ) / 2 ^ p := hρ0.trans hρ2
    have := (div_nonneg_iff.1 this)
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact_mod_cast h
    · exact absurd h (not_le.2 h2p)
  set ρ1 := (r1 : ℝ) / 2 ^ p
  set ρ2 := (r2 : ℝ) / 2 ^ p
  set θ := Real.arccos z
  set θ1 := Real.arccos ((c1 : ℝ) / 2 ^ p)
  set θ2 := Real.arccos ((c2 : ℝ) / 2 ^ p)
  have hθ0 : 0 ≤ θ2 := Real.arccos_nonneg _
  have hθ2 : θ2 ≤ θ := Real.arccos_le_arccos hz2
  have hθ1 : θ ≤ θ1 := Real.arccos_le_arccos hz1
  have hθπ : θ1 ≤ π := Real.arccos_le_pi _
  have hθ0' : 0 ≤ θ := Real.arccos_nonneg _
  have hcap : ∀ (r : Int) (x : Int), 0 ≤ r → Mem p (capD p r x)
      (capF ((r : ℝ) / 2 ^ p) ((x : ℝ) / 2 ^ p)) := fun r x hr => mem_capD p hr x
  have hvol : ∀ r : Int, 0 ≤ r → Mem p (capD p r (isub 0 r))
      (capF ((r : ℝ) / 2 ^ p) (-((r : ℝ) / 2 ^ p))) := fun r hr => by
    have := mem_capD p hr (isub 0 r); rwa [aux_rc_neg] at this
  have v2lo := (mem_v2D (p := p) (sl := sl) (tk := k2) (tl := l2) (c := c1) hr1).1
  have v2hi := (mem_v2D (p := p) (sl := sl) (tk := k1) (tl := l1) (c := c2) hr2).2
  have w0l := mem_add (mem_sub (mem_sub (hvol r1 hr1) (hcap r1 k1 hr1)) (hcap r1 l1 hr1))
    (mem_v2D (p := p) (sl := sl) (tk := k1) (tl := l1) (c := c1) hr1)
  have w0h := mem_add (mem_sub (mem_sub (hvol r2 hr2) (hcap r2 k2 hr2)) (hcap r2 l2 hr2))
    (mem_v2D (p := p) (sl := sl) (tk := k2) (tl := l2) (c := c2) hr2)
  dsimp only [parts4]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (hvol r1 hr1).1.trans (capF_mono hρ10 hρ1 (by linarith))
  · exact (capF_mono hρ0 hρ2 (by linarith)).trans (hvol r2 hr2).2
  · push_cast; rw [add_div]
    exact add_le_add ((hcap r1 k2 hr1).1.trans (capF_mono hρ10 hρ1 ht2))
      ((hcap r1 l2 hr1).1.trans (capF_mono hρ10 hρ1 hl2))
  · push_cast; rw [add_div]
    exact add_le_add ((capF_mono hρ0 hρ2 ht1).trans (hcap r2 k1 hr2).2)
      ((capF_mono hρ0 hρ2 hl1).trans (hcap r2 l1 hr2).2)
  · exact v2lo.trans ((v2part_anti_theta hθ0' hθ1 hθπ).trans (v2part_mono hρ1 ht2 hl2 θ))
  · exact (v2part_mono hρ2 ht1 hl1 θ).trans ((v2part_anti_theta hθ0 hθ2 (hθ1.trans hθπ)).trans v2hi)
  · rw [imax_eq, Int.cast_max, ← max_div_div_right h2p.le]
    refine max_le ?_ (by simpa using v0part_nonneg ρ t t' θ)
    refine w0l.1.trans ?_
    have a1 : v2part ρ1 ((k1 : ℝ) / 2 ^ p) ((l1 : ℝ) / 2 ^ p) (Real.arccos ((c1 : ℝ) / 2 ^ p)) ≤
        v2part ρ1 ((k1 : ℝ) / 2 ^ p) ((l1 : ℝ) / 2 ^ p) θ := v2part_anti_theta hθ0' hθ1 hθπ
    have m := v0part_mono hρ1 ht1 hl1 θ
    rw [v0part_eq hρ10] at m
    linarith
  · refine le_trans ?_ w0h.2
    have a1 : v2part ρ2 ((k2 : ℝ) / 2 ^ p) ((l2 : ℝ) / 2 ^ p) θ ≤
        v2part ρ2 ((k2 : ℝ) / 2 ^ p) ((l2 : ℝ) / 2 ^ p) (Real.arccos ((c2 : ℝ) / 2 ^ p)) :=
      v2part_anti_theta hθ0 hθ2 (hθ1.trans hθπ)
    have m := v0part_mono hρ2 ht2 hl2 θ
    rw [v0part_eq (hρ0.trans hρ2)] at m
    linarith

private lemma aux_rc_smul {p : Nat} (c : Int) {X : DI} {x : ℝ} (hx : Mem p X x) :
    Mem p (smulD c X) ((c : ℝ) * x) := mem_smulD c hx

/-- **The form `(aV·vol + aA·A + a₂·v₂)/3` lies between the ends of `form3`**, given enclosures
of the parts with `v₀ = vol − A + v₂` and `v₁ = A − 2v₂ ≥ 0`. -/
theorem form3_sound {p : Nat} {P : Parts4} {V A v2 v0 : ℝ} (aV aA a2 : Int)
    (hV : Mem p P.V V) (hA : Mem p P.A A) (h2 : Mem p P.v2 v2) (h0 : Mem p P.v0 v0)
    (he : v0 = V - A + v2) (h1 : 0 ≤ A - 2 * v2) :
    ((form3 aV aA a2 P).1 : ℝ) / 2 ^ p ≤ (aV * V + aA * A + a2 * v2) / 3 ∧
      (aV * V + aA * A + a2 * v2) / 3 ≤ ((form3 aV aA a2 P).2 : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hv1 : Mem p P.v1 (A - 2 * v2) := by
    unfold Parts4.v1 Mem
    dsimp only
    obtain ⟨a1, a2'⟩ := hA; obtain ⟨b1, b2⟩ := h2; obtain ⟨c1, c2⟩ := h0; obtain ⟨d1, d2⟩ := hV
    constructor
    · rw [imax_eq, imax_eq, Int.cast_max, Int.cast_max, ← max_div_div_right h2p.le,
        ← max_div_div_right h2p.le, isub_eq, isub_eq, isub_eq]
      refine max_le (max_le ?_ ?_) (by simpa using h1)
      · push_cast; rw [sub_div, mul_div_assoc]; linarith
      · push_cast; rw [sub_div, sub_div]; linarith
    · rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le, isub_eq, isub_eq, isub_eq]
      refine le_min ?_ ?_
      · push_cast; rw [sub_div, mul_div_assoc]; linarith
      · push_cast; rw [sub_div, sub_div]; linarith
  set F := (aV : ℝ) * V + aA * A + a2 * v2
  have m1 : Mem p (add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)) F :=
    mem_add (mem_add (aux_rc_smul aV hV) (aux_rc_smul aA hA)) (aux_rc_smul a2 h2)
  have m2 : Mem p (add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2))
      F := by
    have := mem_add (mem_add (aux_rc_smul aV h0) (aux_rc_smul (aV + aA) hv1))
      (aux_rc_smul (aV + 2 * aA + a2) h2)
    convert this using 1
    rw [he]; push_cast; ring
  have m3 : Mem p (add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2))
      F := by
    have := mem_add (mem_add (aux_rc_smul (aV + aA) hV) (aux_rc_smul (isub 0 aA) h0))
      (aux_rc_smul (aA + a2) h2)
    convert this using 1
    rw [he, isub_eq]; push_cast; ring
  unfold form3
  dsimp only
  constructor
  · have hf := fdiv_le (n := imax (imax (add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)).lo
      (add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2)).lo)
      (add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2)).lo)
      (d := 3) (by norm_num)
    have hm : ((imax (imax (add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)).lo
        (add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2)).lo)
        (add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2)).lo :
          Int) : ℝ) / 2 ^ p ≤ F := by
      rw [imax_eq, imax_eq, Int.cast_max, Int.cast_max, ← max_div_div_right h2p.le,
        ← max_div_div_right h2p.le]
      exact max_le (max_le m1.1 m2.1) m3.1
    calc _ ≤ ((imax (imax (add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)).lo
          (add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2)).lo)
          (add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2)).lo :
            Int) : ℝ) / ((3 : Int) : ℝ) / 2 ^ p := div_le_div_of_nonneg_right hf h2p.le
      _ ≤ F / 3 := by rw [div_right_comm]; push_cast; linarith
  · have hc := le_cdiv (n := imin (imin (add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)).hi
      (add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2)).hi)
      (add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2)).hi)
      (d := 3) (by norm_num)
    have hm : F ≤ ((imin (imin (add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)).hi
        (add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2)).hi)
        (add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2)).hi :
          Int) : ℝ) / 2 ^ p := by
      rw [imin_eq, imin_eq, Int.cast_min, Int.cast_min, ← min_div_div_right h2p.le,
        ← min_div_div_right h2p.le]
      exact le_min (le_min m1.2 m2.2) m3.2
    calc F / 3 ≤ ((imin (imin (add (add (smulD aV P.V) (smulD aA P.A)) (smulD a2 P.v2)).hi
          (add (add (smulD aV P.v0) (smulD (aV + aA) P.v1)) (smulD (aV + 2 * aA + a2) P.v2)).hi)
          (add (add (smulD (aV + aA) P.V) (smulD (isub 0 aA) P.v0)) (smulD (aA + a2) P.v2)).hi :
            Int) : ℝ) / ((3 : Int) : ℝ) / 2 ^ p := by rw [div_right_comm]; push_cast; linarith
      _ ≤ _ := div_le_div_of_nonneg_right hc h2p.le

end Sausage.Small.P55
