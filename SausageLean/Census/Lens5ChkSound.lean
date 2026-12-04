import SausageLean.Census.Lens5Chk
import SausageLean.Census.ChkCoreSound
import SausageLean.Census.Lens5

/-!
# Soundness of the lens checker (`lem:app-lens`, d = 5)

`lensChk_sound`: a passing `lensChk J m ra rb lh w` certifies `ℓ₅(mπ/J, arccos q) ≤ lh/2^40` for
`2m ≤ J`, with `q` the pair cosine bound of `lem:ds` (c) for the class radii `ra`, `rb`;
`lensTab_sound` is the same for every entry of a checked family table.

The three witnesses:
* `zero`: `sin² x − cos² x tan²(γ/2) ≤ 0` forces `γ ≥ 2x` (`lt_two_mul_iff`), and the lens is empty
  (`lens_eq_zero_of_two_mul_le`, `lem:app-lens`);
* `closed`: the same quantity is positive, so `γ < 2x` and `ℓ₅` is the closed form of
  `lem:app-lens` (`lens_five_eq`); the shipped angles bound `arcsin` from above and `arctan` from
  below, and the closed form is monotone in both terms because `cos x ≥ 0`;
* `lune`: at `x = π/2` the closed form is `(π − γ)/(2π)`, decreasing in `γ`, and the shipped angle
  is at most `γ` because `cos` is decreasing on `[0, π]`.
-/

open Real
open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Fast Sausage.Census.Chk

noncomputable section

namespace Sausage.Census

namespace LensChk

/-- For `0 ≤ x ≤ π/2` and `0 ≤ γ < π`: `γ < 2x` iff `cos² x tan²(γ/2) < sin² x`. The difference is
`sin(x − γ/2) sin(x + γ/2) / cos²(γ/2)`. -/
theorem lt_two_mul_iff {x γ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (hγ0 : 0 ≤ γ) (hγ : γ < π) :
    γ < 2 * x ↔ 0 < Real.sin x ^ 2 - Real.cos x ^ 2 * Real.tan (γ / 2) ^ 2 := by
  have hp := pi_pos
  have hch : 0 < Real.cos (γ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have key : Real.sin x ^ 2 - Real.cos x ^ 2 * Real.tan (γ / 2) ^ 2 =
      Real.sin (x - γ / 2) * Real.sin (x + γ / 2) / Real.cos (γ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.sin_add]
    field_simp
    ring
  rw [key]
  constructor
  · intro hlt
    apply div_pos _ (by positivity)
    apply mul_pos
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · intro hpos
    by_contra hge
    rw [not_lt] at hge
    have h1 : Real.sin (x - γ / 2) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have h2 : 0 ≤ Real.sin (x + γ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h3 : Real.sin (x - γ / 2) * Real.sin (x + γ / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 h2
    have h4 : Real.sin (x - γ / 2) * Real.sin (x + γ / 2) / Real.cos (γ / 2) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h3 (by positivity)
    linarith

/-- An enclosure whose upper end is at most `lh · 2^24` (scale `2^64`) bounds by `lh/2^40`. -/
theorem le_of_hi_le_target {V : DI} {v : ℝ} (hV : Mem 64 V v) {lh : Int}
    (h : ile V.hi (lh * twoPow 24) = true) : v ≤ (lh : ℝ) / 2 ^ 40 := by
  have h' : (V.hi : ℝ) ≤ (lh : ℝ) * 2 ^ 24 := by
    have := (ile_iff _ _).1 h
    have h2 : ((lh * twoPow 24 : Int) : ℝ) = (lh : ℝ) * 2 ^ 24 := by push_cast [twoPow_cast]; ring
    rw [← h2]
    exact_mod_cast this
  calc v ≤ (V.hi : ℝ) / 2 ^ 64 := hV.2
    _ ≤ (lh : ℝ) * 2 ^ 24 / 2 ^ 64 := div_le_div_of_nonneg_right h' (by positivity)
    _ = (lh : ℝ) / 2 ^ 40 := by field_simp

theorem piI_lo_pos : 0 < (piI 64).lo := by decide

theorem two_piI_lo_pos : 0 < (mul 64 (ofInt 64 2) (piI 64)).lo := by decide

theorem mem_one : Mem 64 (ofInt 64 1) 1 := by
  have := mem_ofInt 64 1
  push_cast at this
  exact this

theorem mem_halfPi : Mem 64 (divNat (piI 64) 2) (π / 2) := by
  have := mem_divNat (p := 64) (n := 2) (by norm_num) (mem_piI 64)
  push_cast at this
  exact this

/-- A dyadic angle `a/2^64` with `0 ≤ a ≤ (π/2).lo` lies in `[0, π/2]`. -/
theorem angle_bounds {a : Int} (h0 : ile 0 a = true) (h1 : ile a (divNat (piI 64) 2).lo = true) :
    0 ≤ (a : ℝ) / 2 ^ 64 ∧ (a : ℝ) / 2 ^ 64 ≤ π / 2 := by
  refine ⟨div_nonneg (by exact_mod_cast (ile_iff _ _).1 h0) (by positivity), ?_⟩
  exact (mem_point (p := 64) a).le_of_hi_le mem_halfPi ((ile_iff _ _).1 h1)

/-- The closed form at `x = π/2` is the lune `(π − γ)/(2π)`. -/
theorem lensClosed5_half_pi {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < π) :
    lensClosed5 (π / 2) γ = (π - γ) / (2 * π) := by
  have hp := pi_pos
  have ha : Real.arctan (Real.tan (γ / 2)) = γ / 2 := Real.arctan_tan (by linarith) (by linarith)
  simp only [lensClosed5, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
    Real.sqrt_one, div_one, ha, zero_div, add_zero]
  field_simp
  ring

/-- `R²` encloses `sin² x − cos² x · t²`. -/
theorem mem_lensR2 {S C T : DI} {x t : ℝ} (hS : Mem 64 S (Real.sin x)) (hC : Mem 64 C (Real.cos x))
    (hT : Mem 64 T t) : Mem 64 (lensR2 S C T) (Real.sin x ^ 2 - Real.cos x ^ 2 * t ^ 2) := by
  have := mem_sub (mem_mul hS hS) (mem_mul (mem_mul hC hC) (mem_mul hT hT))
  unfold lensR2
  convert this using 1
  ring

/-- The `zero` witness: `hi(R²) ≤ 0` forces `γ ≥ 2x`, where the lens vanishes. -/
theorem zero_case {x γ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (hγ0 : 0 ≤ γ) (hγπ : γ < π)
    {S C T : DI} (hS : Mem 64 S (Real.sin x)) (hC : Mem 64 C (Real.cos x))
    (hT : Mem 64 T (Real.tan (γ / 2))) {lh : Int}
    (h1 : ile (lensR2 S C T).hi 0 = true) (h2 : ile 0 lh = true) :
    lens 5 x γ ≤ (lh : ℝ) / 2 ^ 40 := by
  have hR2 := mem_lensR2 hS hC hT
  have hle : Real.sin x ^ 2 - Real.cos x ^ 2 * Real.tan (γ / 2) ^ 2 ≤ 0 := by
    have h0 : ((lensR2 S C T).hi : ℝ) ≤ 0 := by exact_mod_cast (ile_iff _ _).1 h1
    have : ((lensR2 S C T).hi : ℝ) / 2 ^ 64 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    linarith [hR2.2]
  have hge : 2 * x ≤ γ := by
    by_contra hlt
    rw [not_le] at hlt
    have := (lt_two_mul_iff hx0 hx hγ0 hγπ).1 hlt
    linarith
  rw [lens_eq_zero_of_two_mul_le (by norm_num) hx0 hx hge hγπ.le]
  have : (0 : ℝ) ≤ lh := by exact_mod_cast (ile_iff _ _).1 h2
  positivity

/-- The `closed` witness: `lo(R²) > 0` gives `γ < 2x`, so `ℓ₅` is the closed form of
`lem:app-lens`; the angles `al/2^64 ≥ arcsin(c t/s)` and `be/2^64 ≤ arctan(t/R)` bound it. -/
theorem closed_case {x γ : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ π / 2) (hγ0 : 0 ≤ γ) (hγπ : γ < π)
    {S C T : DI} (hS : Mem 64 S (Real.sin x)) (hC : Mem 64 C (Real.cos x))
    (hT : Mem 64 T (Real.tan (γ / 2))) {lh al be : Int}
    (hR2lo : ile 1 (lensR2 S C T).lo = true) (hSlo : ile 1 S.lo = true)
    (hal0 : ile 0 al = true) (hal1 : ile al (divNat (piI 64) 2).lo = true)
    (hy : ile (divPos 64 (mul 64 C T) S).hi (sinCosTab 64 ⟨al, al⟩ 2).1.lo = true)
    (hbe0 : ile 0 be = true) (hbe1 : ile be (divNat (piI 64) 2).lo = true)
    (hb : ile (mul 64 (sinCosTab 64 ⟨be, be⟩ 2).1 (sqrtNN 64 (lensR2 S C T))).hi
      (mul 64 (sinCosTab 64 ⟨be, be⟩ 2).2 T).lo = true)
    (hV : ile (lensVal S C T (sqrtNN 64 (lensR2 S C T)) al be).hi (lh * twoPow 24) = true) :
    lens 5 x γ ≤ (lh : ℝ) / 2 ^ 40 := by
  have hp := pi_pos
  set t := Real.tan (γ / 2) with htdef
  have hR2 := mem_lensR2 hS hC hT
  have hpos : 0 < Real.sin x ^ 2 - Real.cos x ^ 2 * t ^ 2 :=
    hR2.pos_of_lo_pos (by have := (ile_iff _ _).1 hR2lo; omega)
  have hlt : γ < 2 * x := (lt_two_mul_iff hx0 hx hγ0 hγπ).2 hpos
  have hxpos : 0 < x := by linarith
  have hc0 : 0 ≤ Real.cos x := cos_nonneg_of_mem_Icc ⟨by linarith, hx⟩
  have hSpos : 0 < S.lo := by have := (ile_iff _ _).1 hSlo; omega
  set Rr := Real.sqrt (Real.sin x ^ 2 - Real.cos x ^ 2 * t ^ 2) with hRrdef
  have hR := mem_sqrtNN hR2
  have hRpos : 0 < Rr := Real.sqrt_pos.2 hpos
  -- the arcsin bracket
  obtain ⟨ha0, haπ⟩ := angle_bounds hal0 hal1
  set α : ℝ := (al : ℝ) / 2 ^ 64 with hαdef
  have hsa := (mem_sinCosTab (mem_point (p := 64) al) 2).1
  have hyle : Real.cos x * t / Real.sin x ≤ Real.sin α :=
    (mem_divPos hSpos (mem_mul hC hT) hS).le_of_hi_le hsa ((ile_iff _ _).1 hy)
  have harc : Real.arcsin (Real.cos x * t / Real.sin x) ≤ α := by
    calc Real.arcsin (Real.cos x * t / Real.sin x) ≤ Real.arcsin (Real.sin α) :=
          Real.arcsin_le_arcsin hyle
      _ = α := Real.arcsin_sin (by linarith) haπ
  -- the arctan bracket
  obtain ⟨hb0, hbπ⟩ := angle_bounds hbe0 hbe1
  set β : ℝ := (be : ℝ) / 2 ^ 64 with hβdef
  obtain ⟨hsb, hcb⟩ := mem_sinCosTab (mem_point (p := 64) be) 2
  have hsbR : Real.sin β * Rr ≤ Real.cos β * t :=
    (mem_mul hsb hR).le_of_hi_le (mem_mul hcb hT) ((ile_iff _ _).1 hb)
  have hatan : β ≤ Real.arctan (t / Rr) := by
    rcases hbπ.lt_or_eq with hlt' | heq
    · have hcbpos : 0 < Real.cos β := cos_pos_of_mem_Ioo ⟨by linarith, hlt'⟩
      have htan : Real.tan β ≤ t / Rr := by
        rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcbpos hRpos]
        linarith
      calc β = Real.arctan (Real.tan β) := (Real.arctan_tan (by linarith) hlt').symm
        _ ≤ Real.arctan (t / Rr) := Real.arctan_strictMono.monotone htan
    · rw [heq, Real.sin_pi_div_two, Real.cos_pi_div_two] at hsbR
      linarith
  -- the enclosure of the closed form with the two angles
  have hVal : Mem 64 (lensVal S C T (sqrtNN 64 (lensR2 S C T)) al be)
      ((1 - Real.cos x) / 2 - Real.cos x * Real.sin x ^ 2 / 4 +
        (Real.cos x ^ 2 * t * Rr / 2 + Real.cos x * (1 + Real.sin x ^ 2 / 2) * α - β) / π) := by
    have hS2 := mem_mul hS hS
    have h1 := mem_divNat (p := 64) (n := 2) (by norm_num) (mem_sub mem_one hC)
    have h2 := mem_divNat (p := 64) (n := 4) (by norm_num) (mem_mul hC hS2)
    have h3 := mem_divNat (p := 64) (n := 2) (by norm_num) (mem_mul (mem_mul (mem_mul hC hC) hT) hR)
    have hS2h := mem_divNat (p := 64) (n := 2) (by norm_num) hS2
    have h4 := mem_mul (mem_mul hC (mem_add mem_one hS2h)) (mem_point (p := 64) al)
    have h5 := mem_sub (mem_add h3 h4) (mem_point (p := 64) be)
    have h6 := mem_divPos piI_lo_pos h5 (mem_piI 64)
    have := mem_add (mem_sub h1 h2) h6
    unfold lensVal
    push_cast at this
    convert this using 1
    ring
  rw [lens_five_eq hxpos hx hγ0 hlt]
  refine le_trans ?_ (le_of_hi_le_target hVal hV)
  simp only [lensClosed5]
  rw [← htdef, ← hRrdef]
  have hcoef : 0 ≤ Real.cos x * (1 + Real.sin x ^ 2 / 2) := by positivity
  have hmono := mul_le_mul_of_nonneg_left harc hcoef
  have hnum : Real.cos x ^ 2 * t * Rr / 2 +
        Real.cos x * (1 + Real.sin x ^ 2 / 2) * Real.arcsin (Real.cos x * t / Real.sin x) -
        Real.arctan (t / Rr) ≤
      Real.cos x ^ 2 * t * Rr / 2 + Real.cos x * (1 + Real.sin x ^ 2 / 2) * α - β := by
    linarith
  have := div_le_div_of_nonneg_right hnum hp.le
  linarith

/-- The `lune` witness at `x = π/2`: `cos(g/2^64) ≥ q` and `g/2^64 ≤ π` give `g/2^64 ≤ γ`, and the
lens is the lune `(π − γ)/(2π)`. -/
theorem lune_case {q : ℝ} (hq1 : -1 < q) (hq2 : q < 1) {Q : DI} (hQ : Mem 64 Q q) {g lh : Int}
    (hq : ile Q.hi (sinCosTab 64 ⟨g, g⟩ 2).2.lo = true) (hgπ : ile g (piI 64).lo = true)
    (hV : ile (lensLuneVal g).hi (lh * twoPow 24) = true) :
    lens 5 (π / 2) (Real.arccos q) ≤ (lh : ℝ) / 2 ^ 40 := by
  have hp := pi_pos
  have hγ0 : 0 < Real.arccos q := Real.arccos_pos.2 hq2
  have hγπ : Real.arccos q < π := Real.arccos_lt_pi.2 hq1
  set gr : ℝ := (g : ℝ) / 2 ^ 64 with hgrdef
  have hcg := (mem_sinCosTab (mem_point (p := 64) g) 2).2
  have hqc : q ≤ Real.cos gr := hQ.le_of_hi_le hcg ((ile_iff _ _).1 hq)
  have hgπ' : gr ≤ π := (mem_point (p := 64) g).le_of_hi_le (mem_piI 64) ((ile_iff _ _).1 hgπ)
  have hgγ : gr ≤ Real.arccos q := by
    by_contra hlt
    rw [not_le] at hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hγ0.le hgπ' hlt
    rw [Real.cos_arccos hq1.le hq2.le] at this
    linarith
  have hVal : Mem 64 (lensLuneVal g) ((π - gr) / (2 * π)) := by
    have := mem_divPos two_piI_lo_pos (mem_sub (mem_piI 64) (mem_point (p := 64) g))
      (mem_mul (mem_ofInt 64 2) (mem_piI 64))
    unfold lensLuneVal
    push_cast at this
    exact this
  rw [lens_five_eq (by positivity) le_rfl hγ0.le (by linarith), lensClosed5_half_pi hγ0.le hγπ]
  refine le_trans ?_ (le_of_hi_le_target hVal hV)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **The check of one value**, from enclosures `Q ∋ q`, `T ∋ tan(arccos q / 2)`. -/
theorem lensCore_sound {J m : Nat} (hJ : 0 < J) (hm : 2 * m ≤ J) {Q T : DI} {q : ℝ}
    (hQ : Mem 64 Q q) (hq1 : -1 < q) (hq2 : q < 1)
    (hT : Mem 64 T (Real.tan (Real.arccos q / 2))) {lh : Int} {w : LensWit}
    (h : lensCore J m Q T lh w = true) :
    lens 5 ((m : ℝ) * π / J) (Real.arccos q) ≤ (lh : ℝ) / 2 ^ 40 := by
  have hp := pi_pos
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : 0 ≤ (m : ℝ) * π / J := by positivity
  have hx : (m : ℝ) * π / J ≤ π / 2 := by
    rw [div_le_div_iff₀ hJr (by norm_num : (0 : ℝ) < 2)]
    have : (2 * m : ℝ) ≤ J := by exact_mod_cast hm
    nlinarith
  have hγ0 : 0 ≤ Real.arccos q := Real.arccos_nonneg q
  have hγπ : Real.arccos q < π := Real.arccos_lt_pi.2 hq1
  obtain ⟨hS, hC⟩ := mem_sinCosTab (mem_gridXc 64 hJ m) 2
  cases w with
  | zero =>
    simp only [lensCore, Bool.and_eq_true] at h
    exact zero_case hx0 hx hγ0 hγπ hS hC hT h.1 h.2
  | closed al be =>
    simp only [lensCore, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR2lo, hSlo⟩, hal0⟩, hal1⟩, hy⟩, hbe0⟩, hbe1⟩, hb⟩, hV⟩ := h
    exact closed_case hx0 hx hγ0 hγπ hS hC hT hR2lo hSlo hal0 hal1 hy hbe0 hbe1 hb hV
  | lune g =>
    simp only [lensCore, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hJm, hq⟩, hgπ⟩, hV⟩ := h
    have hmr : (2 * m : ℝ) = J := by exact_mod_cast Nat.eq_of_beq_eq_true hJm
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0] at hmr
      linarith
    have hxh : (m : ℝ) * π / J = π / 2 := by
      rw [← hmr]
      field_simp
    rw [hxh]
    exact lune_case hq1 hq2 hQ hq hgπ hV

end LensChk

open LensChk in
/-- **Soundness of the lens check** (`lem:app-lens`, d = 5): a passing `lensChk` certifies
`ℓ₅(mπ/J, arccos q) ≤ lh/2^40` for `2m ≤ J`, `q` the pair cosine bound of `lem:ds` (c). -/
theorem lensChk_sound {J m : Nat} (hJ : 0 < J) (hm : 2 * m ≤ J) {ra rb : Chk.RadLit} (hra : ra.ok)
    (hrb : rb.ok) {lh : Int} {w : LensWit} (h : lensChk J m ra rb lh w = true) :
    lens 5 ((m : ℝ) * Real.pi / J) (Real.arccos (sepCos ra.val rb.val)) ≤ (lh : ℝ) / 2 ^ 40 := by
  simp only [lensChk, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hqok⟩, hcore⟩ := h
  have hQ := mem_sepCosI 64 (mem_radI 64 hra) (mem_radI 64 hrb) hok
  obtain ⟨hq1, hq2⟩ := qOk_bounds hQ hqok
  exact lensCore_sound hJ hm hQ hq1 hq2 (mem_tanHalfI 64 hQ hqok) hcore

/-- A family table: per grid index `m`, the shipped `lens_hi` and its witness. -/
theorem lensTab_sound {J : Nat} (hJ : 0 < J) {ra rb : Chk.RadLit} (hra : ra.ok) (hrb : rb.ok)
    {tab : List (Nat × Int × LensWit)} (h : lensTabCheck J ra rb tab = true) :
    ∀ e ∈ tab,
      lens 5 ((e.1 : ℝ) * Real.pi / J) (Real.arccos (sepCos ra.val rb.val)) ≤ (e.2.1 : ℝ) / 2 ^ 40 := by
  induction tab with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨m, lh, w⟩ := e
    simp only [lensTabCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hm, hchk⟩, hrest⟩ := h
    intro e he
    rcases List.mem_cons.1 he with rfl | he'
    · exact lensChk_sound hJ (Nat.le_of_ble_eq_true hm) hra hrb hchk
    · exact ih hrest e he'

/-- info: 'Sausage.Census.lensChk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lensChk_sound

/-- info: 'Sausage.Census.lensTab_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lensTab_sound

end Sausage.Census
