import SausageLean.Small.P55Lam
import SausageLean.Small.P55WeightEval

/-!
# The `λ` upper table: a kernel checker and its soundness

A region leaf of `lem:region3` (pass-7c label) charges `½ Σ_q λ(γ_q)` with each `γ_q` at least the
box's lower angle, so it needs UPPER ends of `λ` on `[γ_k, π]`. `λ` is non-increasing
(`Lam_antitone`), so an upper end of `λ(γ_k)` serves every `γ ≥ γ_k`. Each entry `(g, hi)` of the
table is checked by an upper end of `lamC (g/2^p)` (`Lam_five_eq`): the first term with the
enclosure of `π`, and the window integral by an upper Riemann sum of the non-decreasing,
non-negative `lamDens` over `n` cells of an interval containing `[c, cos(γ_k/2)]`.

**Data.** Entries `(g, hi)` at scale `2^p`, `0 < g/2^p ≤ π`. **TESTED INEQUALITY, IN WORDS:** an
entry passes when the computed upper end of `λ(g/2^p)` is at most the shipped `hi`.

**The evaluator** `lamUp p sl n g` (`γ = g/2^p`):
* the first term `(2 − 16/15)(1/2 − γ/(2π))` in interval arithmetic (`lamFirst`), upper end;
* `X = cos(γ/2) ≤ cos(⌊g/2⌋/2^p)` (`cos` is decreasing on `[0, π]`), enclosed by the point
  evaluator `cosPtD`; if its upper end is at most the lower end of `c ∈ C` (`cMI`), the window
  `[c, max(c, X)]` is a point and the window term is `0`;
* otherwise the window lies in `[a, b]`, `a = C.lo`, `b = max(X.hi, C.hi)` (scale `2^p`), and
  `lamCells` sums, over the cells `[x, min(x + st, b)]` (`st = ⌈(b − a)/n⌉`), the upper end of
  `length × lamDens(right end)` (`lamDensDI`); the walk must end exactly at `b`. Since `lamDens`
  is non-decreasing on `(0, 1)` (`lamDens_monotoneOn`) and non-negative (`lamDens_nonneg`), the
  integral over a cell is at most the cell's term, and the integral over the window is at most
  the integral over `[a, b]`. The guards require `0 < a`, `b < 1`, `st ≥ 0` and positive
  divisors; any failure returns `none`. (The slack argument is unused: no `arccos` is evaluated.)
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## The checker -/

/-- `lamDens` on an interval `T` (with `C ∋ c`), guarded on the positive divisors `t²` and
`π√(1 − t²)`. -/
def lamDensDI (p : Nat) (C T : DI) : DI × Bool :=
  let T2 := sqI p T
  let W := sub (ofInt p 1) (divPos p (sqI p C) T2)
  let D := mul p (piI p) (rootR p T)
  (divPos p (mul p (ofInt p 2) (mul p (DI.pow p W 2) (sqrtNN p W))) D, ile 1 T2.lo && ile 1 D.lo)

/-- The upper Riemann sum of `lamDens` from `x` to `b` (scale `2^p`): `k` cells
`[x, min(x + st, b)]`, each contributing the upper end of `length × lamDens(right end)`; `none`
unless the last cell ends at `b`, or if a guard of `lamDensDI` fails. -/
def lamCells (p : Nat) (C : DI) (b st : Int) : Nat → Int → Option Int
  | 0, x => if ile b x then some 0 else none
  | k + 1, x =>
    let y := imin (x + st) b
    let f := lamDensDI p C ⟨y, y⟩
    match f.2, lamCells p C b st k y with
    | true, some r => some ((mul p ⟨isub y x, isub y x⟩ f.1).hi + r)
    | _, _ => none

/-- The first term `(2 − 16/15)(1/2 − γ/(2π))` of `lamC` at `γ = g/2^p`. -/
def lamFirst (p : Nat) (g : Int) : DI :=
  mul p (ofRat p 14 15) (sub (ofRat p 1 2) (divPos p ⟨g, g⟩ (mul p (ofInt p 2) (piI p))))

/-- The upper end of `λ(g/2^p)` (scale `2^p`; `n` Riemann cells; the `arccos`/`cos` slack `_sl` is
unused: `cos` is evaluated at a point, and no `arccos` is needed), or `none` if a guard fails. -/
def lamUp (p _sl n : Nat) (g : Int) : Option Int :=
  let c := cMI p
  let F := (lamFirst p g).hi
  let xh := (cosPtD p (fdiv g 2)).hi
  if c.2 && ile 1 c.1.lo && ile 1 (mul p (ofInt p 2) (piI p)).lo then
    if ile xh c.1.lo then some F
    else
      let b := imax xh c.1.hi
      let st := cdiv (isub b c.1.lo) n
      if ile (b + 1) (twoPow p) && ile 0 st then
        match lamCells p c.1 b st n c.1.lo with
        | some r => some (F + r)
        | none => none
      else none
  else none

/-- **The `λ` table check**: every entry's computed upper end is at most its shipped `hi`. -/
def lamTableChk (p sl n : Nat) (tab : List (Int × Int)) : Bool :=
  tab.all fun e =>
    ile 1 e.1 && ile e.1 (piI p).lo &&
      match lamUp p sl n e.1 with
      | some u => ile u e.2
      | none => false

/-! ## The density: sign, monotonicity, integrability -/

/-- `lamDens ≥ 0` everywhere. -/
theorem lamDens_nonneg (t : ℝ) : 0 ≤ lamDens t := by
  unfold lamDens
  have := Real.pi_pos
  positivity

/-- `lamDens` is non-decreasing on `(0, 1)`: the numerator is `0` while `t ≤ c` and increasing
after, and the denominator `π√(1 − t²)` is positive and decreasing. -/
theorem lamDens_monotoneOn : MonotoneOn lamDens (Ioo 0 1) := by
  intro s hs t ht hst
  have hu : 1 - cM ^ 2 / s ^ 2 ≤ 1 - cM ^ 2 / t ^ 2 := by
    have : cM ^ 2 / t ^ 2 ≤ cM ^ 2 / s ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hs.1 2) (pow_le_pow_left₀ hs.1.le hst 2)
    linarith
  have hDt : 0 < π * √(1 - t ^ 2) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.2 (by nlinarith [ht.1, ht.2]))
  have hDle : π * √(1 - t ^ 2) ≤ π * √(1 - s ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [hs.1, hst])) Real.pi_pos.le
  rcases le_or_gt (1 - cM ^ 2 / s ^ 2) 0 with h0 | h0
  · have hs0 : lamDens s = 0 := by
      unfold lamDens
      rw [Real.sqrt_eq_zero'.2 h0]
      simp
    rw [hs0]
    exact lamDens_nonneg t
  · have hN : 2 * ((1 - cM ^ 2 / s ^ 2) ^ 2 * √(1 - cM ^ 2 / s ^ 2)) ≤
        2 * ((1 - cM ^ 2 / t ^ 2) ^ 2 * √(1 - cM ^ 2 / t ^ 2)) := by
      have h1 := pow_le_pow_left₀ h0.le hu 2
      have h2 := Real.sqrt_le_sqrt hu
      have : (1 - cM ^ 2 / s ^ 2) ^ 2 * √(1 - cM ^ 2 / s ^ 2) ≤
          (1 - cM ^ 2 / t ^ 2) ^ 2 * √(1 - cM ^ 2 / t ^ 2) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (sq_nonneg _)
      linarith
    unfold lamDens
    exact div_le_div₀ (by positivity) hN hDt hDle

private theorem aux_p5lt_ii {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    IntervalIntegrable lamDens volume u v :=
  (lamDens_monotoneOn.mono (by
    rw [uIcc_of_le huv]
    exact fun x hx => ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩)).intervalIntegrable

/-- One cell of the upper Riemann sum: `∫_u^v lamDens ≤ (v − u)·lamDens v` on `(0, 1)`. -/
private theorem aux_p5lt_cell {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    ∫ t in u..v, lamDens t ≤ (v - u) * lamDens v := by
  calc ∫ t in u..v, lamDens t ≤ ∫ _ in u..v, lamDens v :=
        intervalIntegral.integral_mono_on huv (aux_p5lt_ii hu huv hv) intervalIntegrable_const
          (fun x hx => lamDens_monotoneOn ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩
            ⟨hu.trans_le huv, hv⟩ hx.2)
    _ = (v - u) * lamDens v := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Widening the window: `∫_c^m lamDens ≤ ∫_a^b lamDens` for `0 < a ≤ c ≤ m ≤ b < 1`. -/
private theorem aux_p5lt_win {a c m b : ℝ} (ha : 0 < a) (hac : a ≤ c) (hcm : c ≤ m) (hmb : m ≤ b)
    (hb : b < 1) : ∫ t in c..m, lamDens t ≤ ∫ t in a..b, lamDens t := by
  have i1 := aux_p5lt_ii ha hac (by linarith)
  have i2 := aux_p5lt_ii (by linarith) hcm (by linarith)
  have i3 := aux_p5lt_ii (by linarith) hmb hb
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3]
  have n1 := intervalIntegral.integral_nonneg (μ := volume) hac (fun u _ => lamDens_nonneg u)
  have n3 := intervalIntegral.integral_nonneg (μ := volume) hmb (fun u _ => lamDens_nonneg u)
  linarith

/-! ## Soundness of the evaluators -/

variable {p : ℕ}

private theorem aux_p5lt_eq {I : DI} {x y : ℝ} (h : Mem p I x) (e : x = y) : Mem p I y :=
  e ▸ h

private theorem aux_p5lt_pos {I : DI} (h : ile 1 I.lo = true) : 0 < I.lo := by
  have := (ile_iff _ _).1 h; omega

private theorem aux_p5lt_pt (v : Int) : Mem p ⟨v, v⟩ ((v : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

private theorem aux_p5lt_le {a b : Int} (h : a ≤ b) : (a : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (twoPow_cast_pos p).le

theorem mem_lamDensDI {C T : DI} {t : ℝ} (hC : Mem p C cM) (hT : Mem p T t)
    (hg : (lamDensDI p C T).2 = true) : Mem p (lamDensDI p C T).1 (lamDens t) := by
  simp only [lamDensDI, Bool.and_eq_true] at hg ⊢
  obtain ⟨g1, g2⟩ := hg
  have hW : Mem p (sub (ofInt p 1) (divPos p (sqI p C) (sqI p T))) (1 - cM ^ 2 / t ^ 2) :=
    aux_p5lt_eq (mem_sub (mem_ofInt p 1) (mem_divPos (aux_p5lt_pos g1) (mem_sqI hC) (mem_sqI hT)))
      (by push_cast; ring)
  have hN := mem_mul (mem_ofInt p 2) (mem_mul (mem_pow hW 2) (mem_sqrtNN hW))
  have hD := mem_mul (mem_piI p) (mem_rootR hT)
  refine aux_p5lt_eq (mem_divPos (aux_p5lt_pos g2) hN hD) ?_
  unfold lamDens
  push_cast
  ring

theorem mem_lamFirst (g : Int) (h : ile 1 (mul p (ofInt p 2) (piI p)).lo = true) :
    Mem p (lamFirst p g) ((2 - 16 / 15) * (1 / 2 - (g : ℝ) / 2 ^ p / (2 * π))) := by
  unfold lamFirst
  refine aux_p5lt_eq (mem_mul (mem_ofRat p 14 (den := 15) (by norm_num))
    (mem_sub (mem_ofRat p 1 (den := 2) (by norm_num))
      (mem_divPos (aux_p5lt_pos h) (aux_p5lt_pt g) (mem_mul (mem_ofInt p 2) (mem_piI p))))) ?_
  push_cast
  ring

/-- **The Riemann walk is an upper end** of `∫_x^b lamDens` (scale `2^p`) for `0 < x ≤ b < 1`. -/
theorem lamCells_sound {C : DI} (hC : Mem p C cM) {b st : Int} (hb : (b : ℝ) / 2 ^ p < 1)
    (hst : 0 ≤ st) : ∀ (k : ℕ) (x r : Int), 0 < (x : ℝ) / 2 ^ p → x ≤ b →
      lamCells p C b st k x = some r →
      ∫ t in (x : ℝ) / 2 ^ p..(b : ℝ) / 2 ^ p, lamDens t ≤ (r : ℝ) / 2 ^ p := by
  intro k
  induction k with
  | zero =>
    intro x r _ hxb h
    simp only [lamCells] at h
    split_ifs at h with h1
    have hx : x = b := le_antisymm hxb ((ile_iff _ _).1 h1)
    subst hx
    cases h
    simp
  | succ k ih =>
    intro x r hx hxb h
    simp only [lamCells] at h
    split at h
    · rename_i r' hf hr'
      cases h
      have hyb : imin (x + st) b ≤ b := by rw [imin_eq]; exact min_le_right _ _
      have hxy : x ≤ imin (x + st) b := by rw [imin_eq]; exact le_min (by omega) hxb
      have hxyR := aux_p5lt_le (p := p) hxy
      have hybR := aux_p5lt_le (p := p) hyb
      have hy0 := hx.trans_le hxyR
      have hy1 := hybR.trans_lt hb
      have hm := DI.mem_mul (aux_p5lt_eq (aux_p5lt_pt (p := p) (isub (imin (x + st) b) x))
          (by rw [isub_eq, Int.cast_sub, sub_div]))
        (mem_lamDensDI hC (aux_p5lt_pt _) hf)
      rw [← intervalIntegral.integral_add_adjacent_intervals (aux_p5lt_ii hx hxyR hy1)
        (aux_p5lt_ii hy0 hybR hb)]
      calc _ ≤ _ + _ := add_le_add ((aux_p5lt_cell hx hxyR hy1).trans hm.2) (ih _ r' hy0 hyb hr')
        _ = _ := by push_cast; ring
    · cases h

/-- **`lamUp` is an upper end of `lamC`** at `γ = g/2^p ∈ (0, π]`. -/
theorem lamUp_sound {sl n : ℕ} {g u : Int} (hg1 : 1 ≤ g) (hgπ : (g : ℝ) / 2 ^ p ≤ π)
    (h : lamUp p sl n g = some u) : lamC ((g : ℝ) / 2 ^ p) ≤ (u : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  -- `cos(γ/2) ≤ cos(⌊g/2⌋/2^p) ≤ X.hi`
  have hX : Real.cos ((g : ℝ) / 2 ^ p / 2) ≤ ((cosPtD p (fdiv g 2)).hi : ℝ) / 2 ^ p := by
    have hfd : ((fdiv g 2 : Int) : ℝ) ≤ (g : ℝ) / 2 := by
      have := fdiv_le (n := g) (d := 2) (by norm_num)
      push_cast at this
      exact this
    have hfd0 : 0 ≤ fdiv g 2 := by unfold fdiv; omega
    have hpt : Mem p (cosPtD p (fdiv g 2)) (Real.cos (((fdiv g 2 : Int) : ℝ) / 2 ^ p)) :=
      (Fast.mem_sinCosPt p (fdiv g 2)).2
    refine le_trans (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) ?_) hpt.2
    rw [div_div, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right hfd h2p.le
  unfold lamUp at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · -- the window is a point
    cases h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨hc, _⟩, hπ⟩ := h1
    have hC := mem_cMI hc
    have hmax : max cM (Real.cos ((g : ℝ) / 2 ^ p / 2)) = cM :=
      max_eq_left (hX.trans ((aux_p5lt_le ((ile_iff _ _).1 h2)).trans hC.1))
    unfold lamC
    rw [hmax, intervalIntegral.integral_same, add_zero]
    exact (mem_lamFirst g hπ).2
  · simp only [Bool.and_eq_true] at h1 h3
    obtain ⟨⟨hc, hlo⟩, hπ⟩ := h1
    obtain ⟨hb1, hst⟩ := h3
    have hC := mem_cMI hc
    split at h
    · rename_i r hr
      cases h
      have hxh : (cMI p).1.lo < (cosPtD p (fdiv g 2)).hi := by
        have := (ile_iff (cosPtD p (fdiv g 2)).hi (cMI p).1.lo).not.1 (by simpa using h2)
        omega
      have hbx : (cosPtD p (fdiv g 2)).hi ≤ imax (cosPtD p (fdiv g 2)).hi (cMI p).1.hi := by
        rw [imax_eq]; exact le_max_left _ _
      have hbc : (cMI p).1.hi ≤ imax (cosPtD p (fdiv g 2)).hi (cMI p).1.hi := by
        rw [imax_eq]; exact le_max_right _ _
      have hb : ((imax (cosPtD p (fdiv g 2)).hi (cMI p).1.hi : Int) : ℝ) / 2 ^ p < 1 := by
        have hlt := (ile_iff _ _).1 hb1
        have e : ((twoPow p : Int) : ℝ) = 2 ^ p := by unfold twoPow; push_cast; rfl
        rw [div_lt_one h2p, ← e]
        exact_mod_cast (by omega : imax (cosPtD p (fdiv g 2)).hi (cMI p).1.hi < twoPow p)
      have ha : 0 < (((cMI p).1.lo : Int) : ℝ) / 2 ^ p :=
        div_pos (by exact_mod_cast aux_p5lt_pos hlo) h2p
      have hR := lamCells_sound hC hb ((ile_iff _ _).1 hst) n _ r ha (by omega) hr
      have hW := aux_p5lt_win ha hC.1 (le_max_left cM (Real.cos ((g : ℝ) / 2 ^ p / 2)))
        (max_le (hC.2.trans (aux_p5lt_le hbc)) (hX.trans (aux_p5lt_le hbx))) hb
      unfold lamC
      have hF := (mem_lamFirst g hπ).2
      push_cast
      rw [add_div]
      linarith
    · cases h

/-- **Soundness of the `λ` table**: for every entry `(g, hi)` and every `γ ∈ [g/2^p, π]`,
`λ(γ) ≤ hi/2^p`. -/
theorem lamTable_sound {p sl n : ℕ} {tab : List (Int × Int)} (h : lamTableChk p sl n tab = true) :
    ∀ e ∈ tab, ∀ γ : ℝ, (e.1 : ℝ) / 2 ^ p ≤ γ → γ ≤ π → Lam 5 γ ≤ (e.2 : ℝ) / 2 ^ p := by
  intro e he γ hγ1 hγπ
  unfold lamTableChk at h
  rw [List.all_eq_true] at h
  have he' := h e he
  simp only [Bool.and_eq_true] at he'
  obtain ⟨⟨h1, h2⟩, h3⟩ := he'
  split at h3
  · rename_i u hu
    have hg1 : 1 ≤ e.1 := (ile_iff _ _).1 h1
    have hgπ : (e.1 : ℝ) / 2 ^ p ≤ π :=
      (aux_p5lt_le ((ile_iff _ _).1 h2)).trans (mem_piI p).1
    have hγ0 : 0 < (e.1 : ℝ) / 2 ^ p :=
      div_pos (by exact_mod_cast (by omega : (0 : Int) < e.1)) (twoPow_cast_pos p)
    calc Lam 5 γ ≤ Lam 5 ((e.1 : ℝ) / 2 ^ p) :=
          Lam_antitone ⟨hγ0, hgπ⟩ ⟨hγ0.trans_le hγ1, hγπ⟩ hγ1
      _ = lamC ((e.1 : ℝ) / 2 ^ p) := Lam_five_eq hγ0 hgπ
      _ ≤ (u : ℝ) / 2 ^ p := lamUp_sound hg1 hgπ hu
      _ ≤ (e.2 : ℝ) / 2 ^ p := aux_p5lt_le ((ile_iff _ _).1 h3)
  · cases h3

end Sausage.Small.P55
