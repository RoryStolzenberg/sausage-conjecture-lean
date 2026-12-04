import SausageLean.G3.Cell
import SausageLean.G3.Radial
import SausageLean.G3.Frame

/-!
# Soundness of the stage-2 evaluator (lane `leang3`; helper `leang3-cellsound`)

STATUS: LIVE — lane `leang3`, 2026-10-07. Statements are FROZEN;
the helper proves them. Every definition is in `G3/Cell.lean`; every closed form in
`G3/Radial.lean` (`A5`, `S5`, `A6`, `S6`, `PsiFull`, `PsiT`, and the lemmas `PsiT_ge_full`,
`PsiT_ge_split5/6`, `PsiT_ge_A5/6`); `cosDelta`, `sinDelta` in `G3/Frame.lean`.

Conventions: a dyadic `n : Int` at scale `p` is the real `n / 2^p`; `Mem p I x` is
`I.lo/2^p ≤ x ≤ I.hi/2^p` (`Cert/Dyadic.lean`). The `mem_*` lemmas of `Cert/Dyadic.lean`,
`Cert/Trig.lean`, `Cert/Psi1.lean` (`mem_sinC`, `mem_cosC`, `mem_divG`), `Cert/M5Leaf.lean`
(`mem_acosV`) are the tools; `Real.arctan_eq_arccos` turns `acosV`'s enclosure into one of
`arctan`.

* `mem_cosPt`, `mem_sinPt`: point trig on `[0, 2π]` by reflection (`cos t = cos(2π − t)`,
  `sin t = sin(π − t) = −sin(t − π) = −sin(2π − t)` — identities true for EVERY `t`).
* `mem_cosFull`, `mem_sinFull`: the cell enclosures from the endpoints (monotonicity of `cos` on
  `[0, π]`, `[π, 2π]` and of `sin` on `[0, π/2]`, `[π/2, 3π/2]`, `[3π/2, 2π]`; the flags add the
  extrema where a turning point may lie in the cell).
* `frameOf_sound`: the five frame coordinates of an actual triple are enclosed.
* `mem_psiFull`, `mem_a5`, `mem_s5`, `mem_a6`, `mem_s6`: the closed-form pieces are enclosed.
* `psiLo_sound`, `cellLo_sound`: the cell bound is below `Ψ̃_d(μ)`.
* `rowSum_sound`, `boxSum_sound`, `rhoBox_sound`: the sums are below the integrals.
-/

open Real MeasureTheory Sausage.Cert Sausage.Cert.DI
open scoped Real

noncomputable section

namespace Sausage.G3

open Sausage

/-- The real `μ(x, θ) = min_j ⟨v(x, θ), η_j⟩` of a frame `(c₁₂, s₁₂, c₁₃, u₃, w₃)`, in the shape
`cellLo` evaluates. -/
def muF (c12 s12 c13 u3 w3 x θ : ℝ) : ℝ :=
  min (cos x) (min (cos x * c12 + sin x * (cos θ * s12))
    (cos x * c13 + sin x * (cos θ * u3 + sin θ * w3)))

/-- The frame enclosure of real coordinates. -/
structure FrameMem (p : Nat) (fr : Frame) (c12 s12 c13 u3 w3 : ℝ) : Prop where
  c12 : Mem p fr.c12 c12
  s12 : Mem p fr.s12 s12
  c13 : Mem p fr.c13 c13
  u3 : Mem p fr.u3 u3
  w3 : Mem p fr.w3 w3

/-! ### Private helpers -/

private lemma aux_cs_le {p : Nat} {a b : Int} (h : a ≤ b) : (a : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (twoPow_cast_pos p).le

private lemma aux_cs_lt {p : Nat} {a b : Int} (h : a < b) : (a : ℝ) / 2 ^ p < (b : ℝ) / 2 ^ p :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (twoPow_cast_pos p)

private lemma aux_cs_one (p : Nat) : ((twoPow p : Int) : ℝ) / 2 ^ p = 1 := by
  rw [twoPow_cast, div_self (twoPow_cast_pos p).ne']

private lemma aux_cs_neg_one (p : Nat) : ((-twoPow p : Int) : ℝ) / 2 ^ p = -1 := by
  rw [Int.cast_neg, neg_div, aux_cs_one]

private lemma aux_cs_hull_lo {p : Nat} (I J : DI) :
    ((hull I J).lo : ℝ) / 2 ^ p = min ((I.lo : ℝ) / 2 ^ p) ((J.lo : ℝ) / 2 ^ p) := by
  unfold hull; simp only [imin_eq]; exact min_cast_div p _ _

private lemma aux_cs_hull_hi {p : Nat} (I J : DI) :
    ((hull I J).hi : ℝ) / 2 ^ p = max ((I.hi : ℝ) / 2 ^ p) ((J.hi : ℝ) / 2 ^ p) := by
  unfold hull; simp only [imax_eq]; exact max_cast_div p _ _

/-- `cos` on `[l, u] ⊆ [0, 2π]` is at most its larger endpoint value. -/
private lemma aux_cs_cos_up {l u θ : ℝ} (hl0 : 0 ≤ l) (hu : u ≤ 2 * π) (hlθ : l ≤ θ) (hθu : θ ≤ u) :
    cos θ ≤ cos l ∨ cos θ ≤ cos u := by
  rcases le_total θ π with h | h
  · exact Or.inl (Real.cos_le_cos_of_nonneg_of_le_pi hl0 h hlθ)
  · right
    rw [← Real.cos_two_pi_sub θ, ← Real.cos_two_pi_sub u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- `sin` on `[l, u] ⊆ [0, 2π]` not containing `π/2` is at most its larger endpoint value. -/
private lemma aux_cs_sin_up {l u θ : ℝ} (hl0 : 0 ≤ l) (hu : u ≤ 2 * π) (hlθ : l ≤ θ) (hθu : θ ≤ u)
    (hf : u < π / 2 ∨ π / 2 < l) : sin θ ≤ sin l ∨ sin θ ≤ sin u := by
  have hπ := Real.pi_pos
  rcases hf with hf | hf
  · exact Or.inr (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hf.le hθu)
  · rcases le_total θ (3 * π / 2) with h | h
    · left
      rw [← Real.sin_pi_sub θ, ← Real.sin_pi_sub l]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    · right
      rw [← Real.sin_sub_two_pi θ, ← Real.sin_sub_two_pi u]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `sin` on `[l, u] ⊆ [0, 2π]` not containing `3π/2` is at least its smaller endpoint value. -/
private lemma aux_cs_sin_lo {l u θ : ℝ} (hl0 : 0 ≤ l) (hu : u ≤ 2 * π) (hlθ : l ≤ θ) (hθu : θ ≤ u)
    (hf : u < 3 * π / 2 ∨ 3 * π / 2 < l) : sin l ≤ sin θ ∨ sin u ≤ sin θ := by
  have hπ := Real.pi_pos
  rcases hf with hf | hf
  · rcases le_total θ (π / 2) with h | h
    · exact Or.inl (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hlθ)
    · right
      rw [← Real.sin_pi_sub θ, ← Real.sin_pi_sub u]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · left
    rw [← Real.sin_sub_two_pi θ, ← Real.sin_sub_two_pi l]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-! ### Trig on `[0, 2π]` -/

theorem mem_twoPiI (p : Nat) : Mem p (twoPiI p) (2 * π) := by
  have h := mem_mul (mem_ofInt p 2) (mem_piI p)
  unfold twoPiI
  simpa using h

theorem mem_threePiHalfI (p : Nat) : Mem p (threePiHalfI p) (3 * π / 2) := by
  have h := mem_divNat (n := 2) (by norm_num) (mem_mul (mem_ofInt p 3) (mem_piI p))
  unfold threePiHalfI
  simpa using h

theorem mem_cosPt (p m : Nat) (t : Int) : Mem p (cosPt p m t) (cos ((t : ℝ) / 2 ^ p)) := by
  unfold cosPt
  split_ifs with h
  · exact mem_cosC (mem_point t)
  · have := mem_cosC (m := m) (mem_sub (mem_twoPiI p) (mem_point (p := p) t))
    rwa [Real.cos_two_pi_sub] at this

theorem mem_sinPt (p m : Nat) (t : Int) : Mem p (sinPt p m t) (sin ((t : ℝ) / 2 ^ p)) := by
  unfold sinPt
  split_ifs with h1 h2 h3
  · exact mem_sinC (mem_point t)
  · have := mem_sinC (m := m) (mem_sub (mem_piI p) (mem_point (p := p) t))
    rwa [Real.sin_pi_sub] at this
  · have := mem_neg (mem_sinC (m := m) (mem_sub (mem_point (p := p) t) (mem_piI p)))
    rwa [Real.sin_sub_pi, neg_neg] at this
  · have := mem_neg (mem_sinC (m := m) (mem_sub (mem_twoPiI p) (mem_point (p := p) t)))
    rwa [Real.sin_two_pi_sub, neg_neg] at this

theorem mem_cosFull {p m : Nat} {Θ : DI} {θ : ℝ} (hΘ : Mem p Θ θ) (h0 : 0 ≤ Θ.lo)
    (h2 : (Θ.hi : ℝ) / 2 ^ p ≤ 2 * π) : Mem p (cosFull p m Θ) (cos θ) := by
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  have ha := mem_cosPt p m Θ.lo
  have hb := mem_cosPt p m Θ.hi
  have hl0 : 0 ≤ (Θ.lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast h0) h2p.le
  obtain ⟨hlθ, hθu⟩ := hΘ
  have hhi : cos θ ≤ ((hull (cosPt p m Θ.lo) (cosPt p m Θ.hi)).hi : ℝ) / 2 ^ p := by
    rw [aux_cs_hull_hi]
    rcases aux_cs_cos_up hl0 h2 hlθ hθu with h | h
    · exact h.trans (ha.2.trans (le_max_left _ _))
    · exact h.trans (hb.2.trans (le_max_right _ _))
  unfold cosFull
  dsimp only
  split_ifs with hf
  · refine ⟨?_, hhi⟩
    rw [aux_cs_neg_one]
    exact Real.neg_one_le_cos θ
  · refine ⟨?_, hhi⟩
    rw [aux_cs_hull_lo]
    simp only [Bool.and_eq_true, ile_iff, not_and_or, not_le] at hf
    rcases hf with hf | hf
    · -- the cell lies in `(π, 2π]`, where `cos` increases
      have hπl : π < (Θ.lo : ℝ) / 2 ^ p := hpi.2.trans_lt (aux_cs_lt hf)
      refine (min_le_left _ _).trans (ha.1.trans ?_)
      rw [← Real.cos_two_pi_sub θ, ← Real.cos_two_pi_sub ((Θ.lo : ℝ) / 2 ^ p)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    · -- the cell lies in `[0, π)`, where `cos` decreases
      have hπu : (Θ.hi : ℝ) / 2 ^ p < π := (aux_cs_lt hf).trans_le hpi.1
      exact (min_le_right _ _).trans (hb.1.trans
        (Real.cos_le_cos_of_nonneg_of_le_pi (hl0.trans hlθ) hπu.le hθu))

theorem mem_sinFull {p m : Nat} {Θ : DI} {θ : ℝ} (hΘ : Mem p Θ θ) (h0 : 0 ≤ Θ.lo)
    (h2 : (Θ.hi : ℝ) / 2 ^ p ≤ 2 * π) : Mem p (sinFull p m Θ) (sin θ) := by
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  have hpi2 : Mem p (halve (piI p) 1) (π / 2) := by simpa using mem_halve (p := p) 1 hpi
  have hpi3 := mem_threePiHalfI p
  have ha := mem_sinPt p m Θ.lo
  have hb := mem_sinPt p m Θ.hi
  have hl0 : 0 ≤ (Θ.lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast h0) h2p.le
  obtain ⟨hlθ, hθu⟩ := hΘ
  have hhi : ¬ (ile Θ.lo (halve (piI p) 1).hi && ile (halve (piI p) 1).lo Θ.hi) = true →
      sin θ ≤ ((hull (sinPt p m Θ.lo) (sinPt p m Θ.hi)).hi : ℝ) / 2 ^ p := by
    intro hf
    simp only [Bool.and_eq_true, ile_iff, not_and_or, not_le] at hf
    have hf' : (Θ.hi : ℝ) / 2 ^ p < π / 2 ∨ π / 2 < (Θ.lo : ℝ) / 2 ^ p := by
      rcases hf with hf | hf
      · exact Or.inr (hpi2.2.trans_lt (aux_cs_lt hf))
      · exact Or.inl ((aux_cs_lt hf).trans_le hpi2.1)
    rw [aux_cs_hull_hi]
    rcases aux_cs_sin_up hl0 h2 hlθ hθu hf' with h | h
    · exact h.trans (ha.2.trans (le_max_left _ _))
    · exact h.trans (hb.2.trans (le_max_right _ _))
  have hlo : ¬ (ile Θ.lo (threePiHalfI p).hi && ile (threePiHalfI p).lo Θ.hi) = true →
      ((hull (sinPt p m Θ.lo) (sinPt p m Θ.hi)).lo : ℝ) / 2 ^ p ≤ sin θ := by
    intro hf
    simp only [Bool.and_eq_true, ile_iff, not_and_or, not_le] at hf
    have hf' : (Θ.hi : ℝ) / 2 ^ p < 3 * π / 2 ∨ 3 * π / 2 < (Θ.lo : ℝ) / 2 ^ p := by
      rcases hf with hf | hf
      · exact Or.inr (hpi3.2.trans_lt (aux_cs_lt hf))
      · exact Or.inl ((aux_cs_lt hf).trans_le hpi3.1)
    rw [aux_cs_hull_lo]
    rcases aux_cs_sin_lo hl0 h2 hlθ hθu hf' with h | h
    · exact (min_le_left _ _).trans (ha.1.trans h)
    · exact (min_le_right _ _).trans (hb.1.trans h)
  unfold sinFull
  dsimp only
  split_ifs with h3 h1 h1
  · refine ⟨?_, ?_⟩
    · rw [aux_cs_neg_one]; exact Real.neg_one_le_sin θ
    · rw [aux_cs_one]; exact Real.sin_le_one θ
  · exact ⟨by rw [aux_cs_neg_one]; exact Real.neg_one_le_sin θ, hhi h1⟩
  · exact ⟨hlo h3, by rw [aux_cs_one]; exact Real.sin_le_one θ⟩
  · exact ⟨hlo h3, hhi h1⟩

/-! ### The frame -/

theorem frameOf_sound {p m : Nat} {G12 G13 G23 : DI} {γ₁₂ γ₁₃ γ₂₃ : ℝ} (h12 : Mem p G12 γ₁₂)
    (h13 : Mem p G13 γ₁₃) (h23 : Mem p G23 γ₂₃) (hcd : |cosDelta γ₁₂ γ₁₃ γ₂₃| ≤ 1)
    (hg : (frameOf p m G12 G13 G23).2 = true) :
    FrameMem p (frameOf p m G12 G13 G23).1 (cos γ₁₂) (sin γ₁₂) (cos γ₁₃)
      (sin γ₁₃ * cosDelta γ₁₂ γ₁₃ γ₂₃) (sin γ₁₃ * sinDelta γ₁₂ γ₁₃ γ₂₃) := by
  unfold frameOf at hg ⊢
  dsimp only at hg ⊢
  have hpos : 0 < (mul p (sinC p m G12) (sinC p m G13)).lo :=
    lt_of_lt_of_le one_pos ((ile_iff _ _).1 hg)
  have hc12 := mem_cosC (m := m) h12
  have hs12 := mem_sinC (m := m) h12
  have hc13 := mem_cosC (m := m) h13
  have hs13 := mem_sinC (m := m) h13
  have hc23 := mem_cosC (m := m) h23
  have hcdm : Mem p (divPos p (sub (cosC p m G23) (mul p (cosC p m G12) (cosC p m G13)))
      (mul p (sinC p m G12) (sinC p m G13))) (cosDelta γ₁₂ γ₁₃ γ₂₃) :=
    mem_divPos hpos (mem_sub hc23 (mem_mul hc12 hc13)) (mem_mul hs12 hs13)
  obtain ⟨hm1, hp1⟩ := abs_le.1 hcd
  set cd := divPos p (sub (cosC p m G23) (mul p (cosC p m G12) (cosC p m G13)))
      (mul p (sinC p m G12) (sinC p m G13)) with hcd_def
  have hcd' : Mem p ⟨imax cd.lo (-twoPow p), imin cd.hi (twoPow p)⟩ (cosDelta γ₁₂ γ₁₃ γ₂₃) := by
    unfold Mem
    dsimp only
    rw [imax_eq, imin_eq, max_cast_div, min_cast_div, aux_cs_neg_one, aux_cs_one]
    exact ⟨max_le hcdm.1 hm1, le_min hcdm.2 hp1⟩
  have hsd := mem_sqrtNN (mem_sub (mem_ofInt p 1) (mem_mul hcd' hcd'))
  have hsd_eq : sinDelta γ₁₂ γ₁₃ γ₂₃ =
      √(((1 : Int) : ℝ) - cosDelta γ₁₂ γ₁₃ γ₂₃ * cosDelta γ₁₂ γ₁₃ γ₂₃) := by
    rw [sinDelta, sq, Int.cast_one]
  refine ⟨hc12, hs12, hc13, mem_mul hs13 hcd', ?_⟩
  rw [hsd_eq]
  exact mem_mul hs13 hsd

/-! ### The closed-form pieces -/

theorem mem_psiFull {p : Nat} {a : Int} (hg : (psiFull p a).2 = true) :
    Mem p (psiFull p a).1 (PsiFull ((a : ℝ) / 2 ^ p)) := by
  unfold psiFull at hg ⊢
  dsimp only at hg ⊢
  have hom := mem_sub (mem_ofInt p 1) (mem_mul (mem_point (p := p) a) (mem_point a))
  have h := mem_divG (mem_ofInt p 1) (mem_mul hom (mem_sqrtNN hom)) hg
  convert h using 1
  simp only [PsiFull, sq, Int.cast_one]

theorem mem_a5 {p : Nat} {a T : Int} (hg : (a5 p a T).2 = true) :
    Mem p (a5 p a T).1 (A5 ((a : ℝ) / 2 ^ p) ((T : ℝ) / 2 ^ p)) := by
  unfold a5 at hg ⊢
  dsimp only at hg ⊢
  have hom := mem_sub (mem_ofInt p 1) (mem_mul (mem_mul (mem_point (p := p) a) (mem_point a))
    (mem_mul (mem_point (p := p) T) (mem_point T)))
  have h := mem_divG (mem_pow (mem_point (p := p) T) 3) (mem_mul hom (mem_sqrtNN hom)) hg
  convert h using 1
  simp only [A5, sq, Int.cast_one]

theorem mem_s5 {p : Nat} {b T : Int} (hT0 : 0 < T) (hT1 : T ≤ twoPow p)
    (hg : (s5 p b T).2 = true) :
    Mem p (s5 p b T).1 (S5 ((b : ℝ) / 2 ^ p) ((T : ℝ) / 2 ^ p)) := by
  unfold s5 at hg ⊢
  split_ifs at hg ⊢ with h
  · have hT : T = twoPow p := le_antisymm hT1 ((ile_iff _ _).1 h)
    rw [hT, aux_cs_one]
    simp [S5, Mem]
  · dsimp only at hg ⊢
    simp only [Bool.and_eq_true] at hg
    have hiT := mem_divG (mem_ofInt p 1) (mem_mul (mem_point (p := p) T) (mem_point T)) hg.1
    have hib := mem_divG (mem_ofInt p 1) (mem_pow (mem_point (p := p) b) 5) hg.2
    have h := mem_divNat (n := 2) (by norm_num)
      (mem_mul (mem_ofInt p 3) (mem_mul hib (mem_sub hiT (mem_ofInt p 1))))
    convert h using 1
    simp only [S5, sq]
    push_cast
    ring

theorem mem_a6 {p m : Nat} {a T : Int} (ha0 : 0 ≤ a) (ha1 : a < twoPow p) (hT0 : 0 ≤ T)
    (hT1 : T < twoPow p) (hg : (a6 p m a T).2 = true) :
    Mem p (a6 p m a T).1 (A6 ((a : ℝ) / 2 ^ p) ((T : ℝ) / 2 ^ p)) := by
  have h2p := twoPow_cast_pos p
  have ha0' : (0 : ℝ) ≤ (a : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast ha0) h2p.le
  have ha1' : (a : ℝ) / 2 ^ p < 1 := by
    rw [div_lt_one h2p]
    have := (Int.cast_lt (R := ℝ)).2 ha1
    rwa [twoPow_cast] at this
  have hT0' : (0 : ℝ) ≤ (T : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hT0) h2p.le
  unfold a6 at hg ⊢
  dsimp only at hg ⊢
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hU, hz⟩, hat⟩, ht1⟩, ht2⟩, hr⟩ := hg
  have hom := mem_sub (mem_ofInt p 1) (mem_mul (mem_point (p := p) a) (mem_point a))
  have hk := mem_sqrtNN hom
  have hoT := mem_sub (mem_ofInt p 1) (mem_mul (mem_point (p := p) T) (mem_point T))
  have hUm := mem_divG (mem_mul hk (mem_point (p := p) T)) (mem_sqrtNN hoT) hU
  have hU2 := mem_add (mem_ofInt p 1) (mem_mul hUm hUm)
  have hzm := mem_divG (mem_ofInt p 1) (mem_sqrtNN hU2) hz
  have hatm := Sausage.Cert.M5.mem_acosV hzm hat
  have ht1m := mem_divG hUm (mem_mul (mem_ofInt p 8) hU2) ht1
  have ht2m := mem_divG hUm (mem_mul (mem_ofInt p 4) (mem_mul hU2 hU2)) ht2
  have hnum := mem_add (mem_sub ht1m ht2m) (mem_halve 3 hatm)
  have hrm := mem_divG (mem_mul (mem_ofInt p 16) hnum) (mem_mul (mem_piI p) (mem_mul hk hom)) hr
  convert hrm using 1
  simp only [A6, Int.cast_one, Int.cast_ofNat]
  set a' := (a : ℝ) / 2 ^ p
  set T' := (T : ℝ) / 2 ^ p
  have hκ2 : √(1 - a' * a') ^ 2 = 1 - a' * a' := Real.sq_sqrt (by nlinarith)
  rw [sq a', sq T']
  set κ := √(1 - a' * a')
  set U := κ * T' / √(1 - T' * T') with hUdef
  have hU0 : 0 ≤ U := by positivity
  have hat_eq : arctan U = arccos (1 / √(1 + U * U)) := by
    rw [Real.arctan_eq_arccos hU0, one_div, sq]
  rw [hat_eq, ← hκ2]
  ring

theorem mem_s6 {p : Nat} {b T : Int} (hT0 : 0 < T) (hT1 : T ≤ twoPow p)
    (hg : (s6 p b T).2 = true) :
    Mem p (s6 p b T).1 (S6 ((b : ℝ) / 2 ^ p) ((T : ℝ) / 2 ^ p)) := by
  unfold s6 at hg ⊢
  split_ifs at hg ⊢ with h
  · have hT : T = twoPow p := le_antisymm hT1 ((ile_iff _ _).1 h)
    rw [hT, aux_cs_one]
    simp [S6, Mem]
  · dsimp only at hg ⊢
    have hoT := mem_sub (mem_ofInt p 1) (mem_mul (mem_point (p := p) T) (mem_point T))
    have h := mem_divG (mem_mul (mem_ofInt p 16) (mem_mul hoT (mem_sqrtNN hoT)))
      (mem_mul (mem_ofInt p 3) (mem_mul (mem_piI p)
        (mem_mul (mem_pow (mem_point (p := p) b) 6) (mem_pow (mem_point (p := p) T) 3)))) hg
    convert h using 1
    simp only [S6, sq]
    push_cast
    ring

/-- The quotient of a non-negative interval by one with non-negative ends has a non-negative lower
end (every corner is a floor quotient of non-negatives). -/
private lemma aux_cs_divPos_lo_nonneg {p : Nat} {I J : DI} (hI : 0 ≤ I.lo) (hI' : 0 ≤ I.hi)
    (hJ : 0 ≤ J.lo) (hJ' : 0 ≤ J.hi) : 0 ≤ (divPos p I J).lo := by
  have h2 := (twoPow_pos p).le
  unfold divPos
  simp only [imin_eq, fdiv]
  exact le_min
    (le_min (Int.ediv_nonneg (mul_nonneg hI h2) hJ') (Int.ediv_nonneg (mul_nonneg hI h2) hJ))
    (le_min (Int.ediv_nonneg (mul_nonneg hI' h2) hJ') (Int.ediv_nonneg (mul_nonneg hI' h2) hJ))

private lemma aux_cs_sq_le {T s : ℝ} (hs : 0 < s) (hT0 : 0 ≤ T) (h : T ≤ 1 / √s) :
    T ^ 2 * s ≤ 1 := by
  have hq := Real.sqrt_pos.2 hs
  rw [le_div_iff₀ hq] at h
  have h' : (T * √s) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hT0 hq.le]
  calc T ^ 2 * s = (T * √s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le]
    _ ≤ 1 := h'

private lemma aux_cs_one_le_sq {T s : ℝ} (hs : 0 < s) (h : 1 / √s ≤ T) : 1 ≤ T ^ 2 * s := by
  have hq := Real.sqrt_pos.2 hs
  rw [div_le_iff₀ hq] at h
  have h' : 1 ≤ (T * √s) ^ 2 := by nlinarith
  calc (1 : ℝ) ≤ (T * √s) ^ 2 := h'
    _ = T ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs.le]

private lemma aux_cs_s_le_one {s : ℝ} (hs : 0 ≤ s) (h : 1 ≤ 1 / √s) : s ≤ 1 := by
  rcases (Real.sqrt_nonneg s).lt_or_eq with hq | hq
  · rw [le_div_iff₀ hq, one_mul] at h
    nlinarith [Real.mul_self_sqrt hs]
  · rw [← hq, div_zero] at h; norm_num at h

/-- **The cell minorant is enclosed**: for dyadic `0 < a ≤ b ≤ 1` and `μ ∈ [a, b]`,
`(psiLo …).lo / 2^p − 1 ≤ Ψ̃_d(μ)`, `d ∈ {5, 6}`. -/
theorem psiLo_sound {p m d : Nat} (hd : d = 5 ∨ d = 6) {a b : Int} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ twoPow p) {μ : ℝ} (hμa : (a : ℝ) / 2 ^ p ≤ μ) (hμb : μ ≤ (b : ℝ) / 2 ^ p)
    (hg : (psiLo p m d a b).2 = true) :
    ((psiLo p m d a b).1.lo : ℝ) / 2 ^ p - 1 ≤ PsiT d μ := by
  have h2p := twoPow_cast_pos p
  have ha' : (0 : ℝ) < (a : ℝ) / 2 ^ p := div_pos (by exact_mod_cast ha) h2p
  have hb1 : (b : ℝ) / 2 ^ p ≤ 1 := by rw [← aux_cs_one p]; exact aux_cs_le hb
  have hab' : (a : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p := aux_cs_le hab
  have hS2 := mem_add (mem_mul (mem_point (p := p) a) (mem_point a))
    (mem_mul (mem_point (p := p) b) (mem_point b))
  set a' := (a : ℝ) / 2 ^ p with ha'def
  set b' := (b : ℝ) / 2 ^ p with hb'def
  have hs0 : 0 < a' * a' + b' * b' := add_pos_of_pos_of_nonneg (mul_pos ha' ha') (mul_self_nonneg _)
  have hsq : a' ^ 2 + b' ^ 2 = a' * a' + b' * b' := by ring
  unfold psiLo at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h1 h2 h3
  · -- `a² + b² ≤ 1`: the full csc branch
    have hs : a' * a' + b' * b' ≤ 1 := by
      refine hS2.2.trans ?_
      rw [← aux_cs_one p]; exact aux_cs_le ((ile_iff _ _).1 h1)
    have hP := mem_psiFull hg
    have key := PsiT_ge_full hd ha' hμa hμb hb1 (by rw [hsq]; exact hs)
    linarith [hP.1]
  · -- `T.lo ≥ 1`, hence `a² + b² ≤ 1` again
    simp only [Bool.and_eq_true] at hg
    have hT := mem_divG (mem_ofInt p 1) (mem_sqrtNN hS2) hg.2
    have h2' := (ile_iff _ _).1 h2
    rw [imin_eq] at h2'
    have hTlo : twoPow p ≤ (divG p (ofInt p 1) (sqrtNN p (add (mul p ⟨a, a⟩ ⟨a, a⟩)
        (mul p ⟨b, b⟩ ⟨b, b⟩)))).1.lo := h2'.trans (min_le_left _ _)
    have h1T : (1 : ℝ) ≤ 1 / √(a' * a' + b' * b') := by
      have := (aux_cs_le (p := p) hTlo).trans hT.1
      rwa [aux_cs_one, Int.cast_one] at this
    have hs := aux_cs_s_le_one hs0.le h1T
    have hP := mem_psiFull hg.1
    have key := PsiT_ge_full hd ha' hμa hμb hb1 (by rw [hsq]; exact hs)
    linarith [hP.1]
  all_goals
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨hgT, hgA⟩, hgS⟩ := hg
    have hT := mem_divG (mem_ofInt p 1) (mem_sqrtNN hS2) hgT
    rw [Int.cast_one] at hT
    set Tq := (divG p (ofInt p 1) (sqrtNN p (add (mul p ⟨a, a⟩ ⟨a, a⟩)
        (mul p ⟨b, b⟩ ⟨b, b⟩)))).1 with hTq
    have hTlo0 : 0 ≤ Tq.lo := by
      apply aux_cs_divPos_lo_nonneg
      · unfold ofInt; exact mul_nonneg zero_le_one (twoPow_pos p).le
      · unfold ofInt; exact mul_nonneg zero_le_one (twoPow_pos p).le
      · unfold sqrtNN; exact Int.natCast_nonneg _
      · unfold sqrtNN; exact Int.natCast_nonneg _
    have h2' : ¬ twoPow p ≤ imin Tq.lo (twoPow p) := fun h => h2 ((ile_iff _ _).2 h)
    rw [imin_eq] at h2'
    have hTlt : Tq.lo < twoPow p := by
      by_contra hc; exact h2' (by rw [min_eq_right (not_lt.1 hc)])
    have hT1eq : imin Tq.lo (twoPow p) = Tq.lo := by rw [imin_eq, min_eq_left hTlt.le]
    rw [hT1eq] at hgA ⊢
    have hT10 : (0 : ℝ) ≤ (Tq.lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hTlo0) h2p.le
    have hT11 : (Tq.lo : ℝ) / 2 ^ p < 1 := by rw [← aux_cs_one p]; exact aux_cs_lt hTlt
    have hh1 : ((Tq.lo : ℝ) / 2 ^ p) ^ 2 * (a' ^ 2 + b' ^ 2) ≤ 1 := by
      rw [hsq]; exact aux_cs_sq_le hs0 hT10 hT.1
    have hTloHi : (Tq.lo : ℝ) / 2 ^ p ≤ (Tq.hi : ℝ) / 2 ^ p := hT.1.trans hT.2
    have hThi0 : 0 < Tq.hi := by
      have : (0 : ℝ) < (Tq.hi : ℝ) / 2 ^ p :=
        (one_div_pos.2 (Real.sqrt_pos.2 hs0)).trans_le hT.2
      have := (div_pos_iff_of_pos_right h2p).1 this
      exact_mod_cast this
    have hT2pos : 0 < imin Tq.hi (twoPow p) := by
      rw [imin_eq]; exact lt_min hThi0 (twoPow_pos p)
    have hT2le : imin Tq.hi (twoPow p) ≤ twoPow p := by rw [imin_eq]; exact min_le_right _ _
  · -- `d = 5`
    subst h3
    have hA := mem_a5 hgA
    have hS := mem_s5 hT2pos hT2le hgS
    rw [← ha'def] at hA
    rw [← hb'def] at hS
    unfold add
    dsimp only
    push_cast
    rw [add_div]
    rcases le_or_gt (twoPow p) Tq.hi with hh | hh
    · rw [imin_eq, min_eq_right hh] at hS ⊢
      rw [aux_cs_one] at hS
      have hS0 : S5 b' 1 = 0 := by simp [S5]
      rw [hS0] at hS
      have key := PsiT_ge_A5 ha' hμa hμb hb1 hT10 hT11.le hh1
      linarith [hA.1, hS.1]
    · rw [imin_eq, min_eq_left hh.le] at hS ⊢
      have hh2 : 1 ≤ ((Tq.hi : ℝ) / 2 ^ p) ^ 2 * (a' ^ 2 + b' ^ 2) := by
        rw [hsq]; exact aux_cs_one_le_sq hs0 hT.2
      have hT21 : (Tq.hi : ℝ) / 2 ^ p ≤ 1 := by rw [← aux_cs_one p]; exact aux_cs_le hh.le
      have key := PsiT_ge_split5 ha' hμa hμb hb1 hT10 hTloHi hT21 hT11 hh1 hh2
      linarith [hA.1, hS.1]
  · -- `d = 6`
    have h6 : d = 6 := hd.resolve_left h3
    subst h6
    have ha1 : a < twoPow p := by
      rcases (hab.trans hb).lt_or_eq with h | h
      · exact h
      · exfalso
        -- `a = 1`: the divisor `π κ (1 − a²)` of `a6` encloses `0`, so its guard fails
        unfold a6 at hgA
        dsimp only at hgA
        simp only [Bool.and_eq_true] at hgA
        have hr := hgA.2
        unfold divG at hr
        have hr' := (ile_iff _ _).1 hr
        have hom := mem_sub (mem_ofInt p 1) (mem_mul (mem_point (p := p) a) (mem_point a))
        have hden := mem_mul (mem_piI p) (mem_mul (mem_sqrtNN hom) hom)
        have ha1' : ((a : ℝ) / 2 ^ p) = 1 := by rw [h, aux_cs_one]
        rw [ha1'] at hden
        have h0 := hden.1
        norm_num at h0
        have : ((mul p (piI p) (mul p (sqrtNN p (sub (ofInt p 1) (mul p ⟨a, a⟩ ⟨a, a⟩)))
            (sub (ofInt p 1) (mul p ⟨a, a⟩ ⟨a, a⟩)))).lo : ℝ) ≤ 0 := by
          have := (div_le_iff₀ h2p).1 h0; simpa using this
        have : (1 : ℝ) ≤ 0 := le_trans (by exact_mod_cast hr') this
        norm_num at this
    have hA := mem_a6 ha.le ha1 hTlo0 hTlt hgA
    have hS := mem_s6 hT2pos hT2le hgS
    rw [← ha'def] at hA
    rw [← hb'def] at hS
    unfold add
    dsimp only
    push_cast
    rw [add_div]
    rcases le_or_gt (twoPow p) Tq.hi with hh | hh
    · rw [imin_eq, min_eq_right hh] at hS ⊢
      rw [aux_cs_one] at hS
      have hS0 : S6 b' 1 = 0 := by simp [S6]
      rw [hS0] at hS
      have key := PsiT_ge_A6 ha' hμa hμb hb1 hT10 hT11 hh1
      linarith [hA.1, hS.1]
    · rw [imin_eq, min_eq_left hh.le] at hS ⊢
      have hh2 : 1 ≤ ((Tq.hi : ℝ) / 2 ^ p) ^ 2 * (a' ^ 2 + b' ^ 2) := by
        rw [hsq]; exact aux_cs_one_le_sq hs0 hT.2
      have hT21 : (Tq.hi : ℝ) / 2 ^ p ≤ 1 := by rw [← aux_cs_one p]; exact aux_cs_le hh.le
      have key := PsiT_ge_split6 ha' hμa hμb hb1 hT10 hTloHi hT21 hT11 hh1 hh2
      linarith [hA.1, hS.1]

/-- `⌊n / 2^p⌋ / 2^p ≤ n / 2^p / 2^p`. -/
private lemma aux_cs_fdiv (p : Nat) (n : Int) :
    ((fdiv n (twoPow p) : Int) : ℝ) / 2 ^ p ≤ (n : ℝ) / 2 ^ p / 2 ^ p := by
  have := fdiv_le (n := n) (twoPow_pos p)
  rw [twoPow_cast] at this
  exact div_le_div_of_nonneg_right this (twoPow_cast_pos p).le

private lemma aux_cs_muF_cont (c12 s12 c13 u3 w3 : ℝ) :
    Continuous fun q : ℝ × ℝ => muF c12 s12 c13 u3 w3 q.1 q.2 := by
  unfold muF; fun_prop

/-! ### One cell, one row, one box -/

/-- The cell bound is below `Ψ̃_d(μ(x, θ))` for every `x`, `θ` the trig enclosures cover. -/
theorem cellLo_sound {p m d : Nat} (hd : d = 5 ∨ d = 6) {fr : Frame} {c12 s12 c13 u3 w3 : ℝ}
    (hfr : FrameMem p fr c12 s12 c13 u3 w3) {CX SX CT ST : DI} {x θ : ℝ} (hCX : Mem p CX (cos x))
    (hSX : Mem p SX (sin x)) (hCT : Mem p CT (cos θ)) (hST : Mem p ST (sin θ))
    (hg : (cellLo p m d fr CX SX CT ST).2 = true) :
    ((cellLo p m d fr CX SX CT ST).1 : ℝ) / 2 ^ p ≤ PsiT d (muF c12 s12 c13 u3 w3 x θ) := by
  have h2p := twoPow_cast_pos p
  have hm2 := mem_add (mem_mul hCX hfr.c12) (mem_mul hSX (mem_mul hCT hfr.s12))
  have hm3 := mem_add (mem_mul hCX hfr.c13)
    (mem_mul hSX (mem_add (mem_mul hCT hfr.u3) (mem_mul hST hfr.w3)))
  have hmu : Mem p (minI CX (minI (add (mul p CX fr.c12) (mul p SX (mul p CT fr.s12)))
      (add (mul p CX fr.c13) (mul p SX (add (mul p CT fr.u3) (mul p ST fr.w3))))))
      (muF c12 s12 c13 u3 w3 x θ) := mem_minI hCX (mem_minI hm2 hm3)
  have hμ1 : muF c12 s12 c13 u3 w3 x θ ≤ 1 := (min_le_left _ _).trans (Real.cos_le_one x)
  unfold cellLo at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h0
  · simpa using PsiT_nonneg d _
  · set mu := minI CX (minI (add (mul p CX fr.c12) (mul p SX (mul p CT fr.s12)))
      (add (mul p CX fr.c13) (mul p SX (add (mul p CT fr.u3) (mul p ST fr.w3))))) with hmu_def
    have hpos : 0 < mu.lo := by
      by_contra hc; exact h0 ((ile_iff _ _).2 (not_lt.1 hc))
    have hlo1 : mu.lo ≤ twoPow p := by
      have : (mu.lo : ℝ) / 2 ^ p ≤ ((twoPow p : Int) : ℝ) / 2 ^ p := by
        rw [aux_cs_one]; exact hmu.1.trans hμ1
      have := (div_le_div_iff_of_pos_right h2p).1 this
      exact_mod_cast this
    have hlohi : mu.lo ≤ mu.hi := by
      have := (div_le_div_iff_of_pos_right h2p).1 (hmu.1.trans hmu.2)
      exact_mod_cast this
    have hab : mu.lo ≤ imin mu.hi (twoPow p) := by rw [imin_eq]; exact le_min hlohi hlo1
    have hb : imin mu.hi (twoPow p) ≤ twoPow p := by rw [imin_eq]; exact min_le_right _ _
    have hμb : muF c12 s12 c13 u3 w3 x θ ≤ ((imin mu.hi (twoPow p) : Int) : ℝ) / 2 ^ p := by
      rw [imin_eq, min_cast_div, aux_cs_one]; exact le_min hmu.2 hμ1
    have key := psiLo_sound (m := m) hd hpos hab hb hmu.1 hμb hg
    rw [imax_eq, max_cast_div]
    refine max_le ?_ (by simpa using PsiT_nonneg d _)
    rw [Int.cast_sub, sub_div, aux_cs_one]
    exact key

/-- The row sum is below the `θ`-integral over `[lo h_θ, hi h_θ] / 2^p`, for every `x` the
trig enclosures `CX, SX` cover. -/
theorem rowSum_sound {p m d : Nat} (hd : d = 5 ∨ d = 6) {fr : Frame} {c12 s12 c13 u3 w3 : ℝ}
    (hfr : FrameMem p fr c12 s12 c13 u3 w3) {CX SX : DI} {x : ℝ} (hCX : Mem p CX (cos x))
    (hSX : Mem p SX (sin x)) {hθ : Int} (hh : 0 < hθ) (fuel : Nat) :
    ∀ (lo hi : Nat), lo ≤ hi → ((hi : ℝ) * hθ / 2 ^ p ≤ 2 * π) →
      (rowSum p m d fr CX SX hθ fuel lo hi).2 = true →
      ((rowSum p m d fr CX SX hθ fuel lo hi).1 : ℝ) / 2 ^ p ≤
        ∫ θ in ((lo : ℝ) * hθ / 2 ^ p)..((hi : ℝ) * hθ / 2 ^ p),
          PsiT d (muF c12 s12 c13 u3 w3 x θ) := by
  have h2p := twoPow_cast_pos p
  have hhr : (0 : ℝ) < hθ := by exact_mod_cast hh
  have hcont : Continuous fun θ => PsiT d (muF c12 s12 c13 u3 w3 x θ) :=
    (continuous_PsiT d).comp ((aux_cs_muF_cont c12 s12 c13 u3 w3).comp
      (continuous_const.prodMk continuous_id))
  induction fuel with
  | zero => intro lo hi _ _ hg; simp [rowSum] at hg
  | succ fuel ih =>
    intro lo hi hlh hhi hg
    by_cases hle : hi ≤ lo
    · have : hi = lo := le_antisymm hle hlh
      subst this
      simp [rowSum]
    · by_cases heq : hi = lo + 1
      · subst heq
        simp only [rowSum, if_neg hle, if_true] at hg ⊢
        set L : ℝ := (lo : ℝ) * hθ / 2 ^ p with hL
        set R : ℝ := ((lo + 1 : Nat) : ℝ) * hθ / 2 ^ p with hR
        have hLR : L ≤ R := by
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhr.le
          exact_mod_cast Nat.le_succ lo
        have hRL : R - L = hθ / 2 ^ p := by rw [hL, hR]; push_cast; ring
        set c := cellLo p m d fr CX SX (cosFull p m ⟨lo * hθ, (lo + 1) * hθ⟩)
          (sinFull p m ⟨lo * hθ, (lo + 1) * hθ⟩) with hc
        have hcell : ∀ θ ∈ Set.Icc L R, (c.1 : ℝ) / 2 ^ p ≤ PsiT d (muF c12 s12 c13 u3 w3 x θ) := by
          intro θ hθm
          have hΘ : Mem p ⟨lo * hθ, (lo + 1) * hθ⟩ θ := by
            constructor
            · have := hθm.1; rw [hL] at this; push_cast; exact this
            · have := hθm.2; rw [hR] at this; push_cast at this ⊢; exact this
          have h0 : (0 : Int) ≤ (⟨lo * hθ, (lo + 1) * hθ⟩ : DI).lo :=
            mul_nonneg (Int.natCast_nonneg lo) hh.le
          have h2 : (((⟨lo * hθ, (lo + 1) * hθ⟩ : DI).hi : Int) : ℝ) / 2 ^ p ≤ 2 * π := by
            have := hhi; rw [hR] at this; push_cast at this ⊢; exact this
          exact cellLo_sound hd hfr hCX hSX (mem_cosFull hΘ h0 h2) (mem_sinFull hΘ h0 h2) hg
        have hint := intervalIntegral.integral_mono_on (μ := volume) hLR intervalIntegrable_const
          (hcont.intervalIntegrable L R) hcell
        rw [intervalIntegral.integral_const, smul_eq_mul, hRL] at hint
        refine (aux_cs_fdiv p _).trans (le_trans (le_of_eq ?_) hint)
        push_cast
        ring
      · simp only [rowSum, if_neg hle, if_neg heq, Bool.and_eq_true] at hg ⊢
        have hmid1 : lo ≤ (lo + hi) / 2 := by omega
        have hmid2 : (lo + hi) / 2 ≤ hi := by omega
        have hmid : (((lo + hi) / 2 : Nat) : ℝ) * hθ / 2 ^ p ≤ 2 * π := by
          refine le_trans ?_ hhi
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhr.le
          exact_mod_cast hmid2
        have h1 := ih lo ((lo + hi) / 2) hmid1 hmid hg.1
        have h2 := ih ((lo + hi) / 2) hi hmid2 hhi hg.2
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (b := (((lo + hi) / 2 : Nat) : ℝ) * hθ / 2 ^ p) (hcont.intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _)]
        push_cast
        rw [add_div]
        exact add_le_add h1 h2

/-- The box sum is below the double integral over `[lo h_x, hi h_x] × [0, nθ h_θ] / 2^p`
(rows inside `[0, π]`, so the row weight `cos x_i − cos x_{i+1} = ∫ sin ≥ 0`). -/
theorem boxSum_sound {p m d : Nat} (hd : d = 5 ∨ d = 6) {fr : Frame} {c12 s12 c13 u3 w3 : ℝ}
    (hfr : FrameMem p fr c12 s12 c13 u3 w3) {hx hθ : Int} (hhx : 0 < hx) (hhθ : 0 < hθ)
    {nθ : Nat} (hnθ : (nθ : ℝ) * hθ / 2 ^ p ≤ 2 * π) (fuel : Nat) :
    ∀ (lo hi : Nat), lo ≤ hi → ((hi : ℝ) * hx / 2 ^ p ≤ π) →
      (boxSum p m d fr hx hθ nθ fuel lo hi).2 = true →
      ((boxSum p m d fr hx hθ nθ fuel lo hi).1 : ℝ) / 2 ^ p ≤
        ∫ x in ((lo : ℝ) * hx / 2 ^ p)..((hi : ℝ) * hx / 2 ^ p),
          (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p), PsiT d (muF c12 s12 c13 u3 w3 x θ)) *
            sin x := by
  have h2p := twoPow_cast_pos p
  have hhxr : (0 : ℝ) < hx := by exact_mod_cast hhx
  have hhθr : (0 : ℝ) < hθ := by exact_mod_cast hhθ
  have hB0 : (0 : ℝ) ≤ (nθ : ℝ) * hθ / 2 ^ p := by positivity
  have hF : Continuous (Function.uncurry fun x θ => PsiT d (muF c12 s12 c13 u3 w3 x θ)) :=
    (continuous_PsiT d).comp (aux_cs_muF_cont c12 s12 c13 u3 w3)
  have hI : Continuous fun x => ∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
      PsiT d (muF c12 s12 c13 u3 w3 x θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  have hJ : Continuous fun x => (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
      PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x := hI.mul continuous_sin
  have hInn : ∀ x, 0 ≤ ∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
      PsiT d (muF c12 s12 c13 u3 w3 x θ) := fun x =>
    intervalIntegral.integral_nonneg hB0 fun θ _ => PsiT_nonneg d _
  induction fuel with
  | zero => intro lo hi _ _ hg; simp [boxSum] at hg
  | succ fuel ih =>
    intro lo hi hlh hhi hg
    by_cases hle : hi ≤ lo
    · have : hi = lo := le_antisymm hle hlh
      subst this
      simp [boxSum]
    · by_cases heq : hi = lo + 1
      · subst heq
        simp only [boxSum, if_neg hle, if_true] at hg ⊢
        set L : ℝ := (lo : ℝ) * hx / 2 ^ p with hL
        set R : ℝ := ((lo + 1 : Nat) : ℝ) * hx / 2 ^ p with hR
        have hL0 : 0 ≤ L := by positivity
        have hLR : L ≤ R := by
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhxr.le
          exact_mod_cast Nat.le_succ lo
        set r := rowSum p m d fr (cosC p m ⟨lo * hx, (lo + 1) * hx⟩)
          (sinC p m ⟨lo * hx, (lo + 1) * hx⟩) hθ 64 0 nθ with hr
        -- the row bound, for every `x` in the row
        have hrow : ∀ x ∈ Set.Icc L R, (r.1 : ℝ) / 2 ^ p ≤
            ∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p), PsiT d (muF c12 s12 c13 u3 w3 x θ) := by
          intro x hxm
          have hX : Mem p ⟨lo * hx, (lo + 1) * hx⟩ x := by
            constructor
            · have := hxm.1; rw [hL] at this; push_cast; exact this
            · have := hxm.2; rw [hR] at this; push_cast at this ⊢; exact this
          have := rowSum_sound hd hfr (mem_cosC (m := m) hX) (mem_sinC (m := m) hX) hhθ 64 0 nθ
            (Nat.zero_le _) hnθ hg
          rwa [Nat.cast_zero, zero_mul, zero_div] at this
        -- the weight
        have hw0 := mem_sub (mem_cosC (m := m) (mem_point (p := p) (lo * hx)))
          (mem_cosC (m := m) (mem_point (p := p) ((lo + 1) * hx)))
        have hcL : ((lo * hx : Int) : ℝ) / 2 ^ p = L := by rw [hL]; push_cast; ring
        have hcR : (((lo + 1) * hx : Int) : ℝ) / 2 ^ p = R := by rw [hR]; push_cast; ring
        rw [hcL, hcR] at hw0
        set w := imax (sub (cosC p m ⟨lo * hx, lo * hx⟩)
          (cosC p m ⟨(lo + 1) * hx, (lo + 1) * hx⟩)).lo 0 with hw
        have hwle : (w : ℝ) / 2 ^ p ≤ cos L - cos R := by
          rw [hw, imax_eq, max_cast_div]
          refine max_le hw0.1 ?_
          have : cos R ≤ cos L := Real.cos_le_cos_of_nonneg_of_le_pi hL0 hhi hLR
          simp only [Int.cast_zero, zero_div]; linarith
        have hw0' : (0 : ℝ) ≤ (w : ℝ) / 2 ^ p := by
          rw [hw, imax_eq, max_cast_div]; exact le_max_of_le_right (by simp)
        have hsin : ∀ x ∈ Set.Icc L R, 0 ≤ sin x := fun x hx =>
          Real.sin_nonneg_of_nonneg_of_le_pi (hL0.trans hx.1) (hx.2.trans hhi)
        have hRHS0 : 0 ≤ ∫ x in L..R, (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
            PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x :=
          intervalIntegral.integral_nonneg hLR fun x hx => mul_nonneg (hInn x) (hsin x hx)
        refine (aux_cs_fdiv p _).trans ?_
        have hsplit : ((w * r.1 : Int) : ℝ) / 2 ^ p / 2 ^ p =
            ((w : ℝ) / 2 ^ p) * ((r.1 : ℝ) / 2 ^ p) := by
          push_cast; ring
        rw [hsplit]
        rcases le_or_gt 0 ((r.1 : ℝ) / 2 ^ p) with hr0 | hr0
        · have hcI : IntervalIntegrable (fun x => ((r.1 : ℝ) / 2 ^ p) * sin x) volume L R :=
            (continuous_const.mul continuous_sin).intervalIntegrable L R
          have hmono := intervalIntegral.integral_mono_on hLR hcI (hJ.intervalIntegrable L R)
            (fun x hx => mul_le_mul_of_nonneg_right (hrow x hx) (hsin x hx))
          rw [intervalIntegral.integral_const_mul, integral_sin] at hmono
          calc ((w : ℝ) / 2 ^ p) * ((r.1 : ℝ) / 2 ^ p)
              ≤ (cos L - cos R) * ((r.1 : ℝ) / 2 ^ p) := mul_le_mul_of_nonneg_right hwle hr0
            _ = ((r.1 : ℝ) / 2 ^ p) * (cos L - cos R) := by ring
            _ ≤ _ := hmono
        · exact (mul_nonpos_of_nonneg_of_nonpos hw0' hr0.le).trans hRHS0
      · simp only [boxSum, if_neg hle, if_neg heq, Bool.and_eq_true] at hg ⊢
        have hmid1 : lo ≤ (lo + hi) / 2 := by omega
        have hmid2 : (lo + hi) / 2 ≤ hi := by omega
        have hmid : (((lo + hi) / 2 : Nat) : ℝ) * hx / 2 ^ p ≤ π := by
          refine le_trans ?_ hhi
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhxr.le
          exact_mod_cast hmid2
        have h1 := ih lo ((lo + hi) / 2) hmid1 hmid hg.1
        have h2 := ih ((lo + hi) / 2) hi hmid2 hhi hg.2
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (b := (((lo + hi) / 2 : Nat) : ℝ) * hx / 2 ^ p) (hJ.intervalIntegrable _ _)
          (hJ.intervalIntegrable _ _)]
        push_cast
        rw [add_div]
        exact add_le_add h1 h2

/-- **The box bound**: for an actual triple with angles in the box (`|cos δ| ≤ 1`),
`(rhoBox …) / 2^p ≤ K_d · ∫_0^{n_x h_x} (∫_0^{n_θ h_θ} Ψ̃_d(μ(x, θ)) dθ) sin x dx`. -/
theorem rhoBox_sound {p m d : Nat} (hd : d = 5 ∨ d = 6) {K : DI} (hK : Mem p K (Sausage.K d))
    {G12 G13 G23 : DI} {γ₁₂ γ₁₃ γ₂₃ : ℝ} (h12 : Mem p G12 γ₁₂) (h13 : Mem p G13 γ₁₃)
    (h23 : Mem p G23 γ₂₃) (hcd : |cosDelta γ₁₂ γ₁₃ γ₂₃| ≤ 1) {hx hθ : Int} (hhx : 0 < hx)
    (hhθ : 0 < hθ) {nx nθ : Nat} (hnx : (nx : ℝ) * hx / 2 ^ p ≤ π)
    (hnθ : (nθ : ℝ) * hθ / 2 ^ p ≤ 2 * π)
    (hg : (rhoBox p m d K G12 G13 G23 hx hθ nx nθ).2 = true) :
    ((rhoBox p m d K G12 G13 G23 hx hθ nx nθ).1 : ℝ) / 2 ^ p ≤
      Sausage.K d * ∫ x in (0 : ℝ)..((nx : ℝ) * hx / 2 ^ p),
        (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
          PsiT d (muF (cos γ₁₂) (sin γ₁₂) (cos γ₁₃) (sin γ₁₃ * cosDelta γ₁₂ γ₁₃ γ₂₃)
            (sin γ₁₃ * sinDelta γ₁₂ γ₁₃ γ₂₃) x θ)) * sin x := by
  have h2p := twoPow_cast_pos p
  have hhxr : (0 : ℝ) < hx := by exact_mod_cast hhx
  have hhθr : (0 : ℝ) < hθ := by exact_mod_cast hhθ
  unfold rhoBox at hg ⊢
  dsimp only at hg ⊢
  simp only [Bool.and_eq_true] at hg
  have hfr := frameOf_sound (m := m) h12 h13 h23 hcd hg.1
  have hS := boxSum_sound hd hfr hhx hhθ hnθ 64 0 nx (Nat.zero_le _) hnx hg.2
  rw [Nat.cast_zero, zero_mul, zero_div] at hS
  have hA0 : (0 : ℝ) ≤ (nx : ℝ) * hx / 2 ^ p := by positivity
  have hB0 : (0 : ℝ) ≤ (nθ : ℝ) * hθ / 2 ^ p := by positivity
  have hInt0 : 0 ≤ ∫ x in (0 : ℝ)..((nx : ℝ) * hx / 2 ^ p),
      (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
        PsiT d (muF (cos γ₁₂) (sin γ₁₂) (cos γ₁₃) (sin γ₁₃ * cosDelta γ₁₂ γ₁₃ γ₂₃)
          (sin γ₁₃ * sinDelta γ₁₂ γ₁₃ γ₂₃) x θ)) * sin x :=
    intervalIntegral.integral_nonneg hA0 fun x hx =>
      mul_nonneg (intervalIntegral.integral_nonneg hB0 fun θ _ => PsiT_nonneg d _)
        (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hnx))
  set S := boxSum p m d (frameOf p m G12 G13 G23).1 hx hθ nθ 64 0 nx with hSdef
  set IV := ∫ x in (0 : ℝ)..((nx : ℝ) * hx / 2 ^ p),
      (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
        PsiT d (muF (cos γ₁₂) (sin γ₁₂) (cos γ₁₃) (sin γ₁₃ * cosDelta γ₁₂ γ₁₃ γ₂₃)
          (sin γ₁₃ * sinDelta γ₁₂ γ₁₃ γ₂₃) x θ)) * sin x with hIV
  have hM0 : (0 : ℝ) ≤ ((imax S.1 0 : Int) : ℝ) / 2 ^ p := by
    rw [imax_eq, max_cast_div]; exact le_max_of_le_right (by simp)
  have hM : ((imax S.1 0 : Int) : ℝ) / 2 ^ p ≤ IV := by
    rw [imax_eq, max_cast_div]
    exact max_le hS (by simpa using hInt0)
  refine (aux_cs_fdiv p _).trans ?_
  have hsplit : ((K.lo * imax S.1 0 : Int) : ℝ) / 2 ^ p / 2 ^ p =
      ((K.lo : ℝ) / 2 ^ p) * (((imax S.1 0 : Int) : ℝ) / 2 ^ p) := by
    push_cast; ring
  rw [hsplit]
  calc ((K.lo : ℝ) / 2 ^ p) * (((imax S.1 0 : Int) : ℝ) / 2 ^ p)
      ≤ Sausage.K d * (((imax S.1 0 : Int) : ℝ) / 2 ^ p) := mul_le_mul_of_nonneg_right hK.1 hM0
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (Sausage.K_pos d).le

#print axioms rhoBox_sound

end Sausage.G3
