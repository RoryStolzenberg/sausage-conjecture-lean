import SausageLean.Cert1D.Gamma3Gen

/-!
# Stage 1 as numbers: the per-panel lower bounds of `4π F` (lane `leang3`)

STATUS: LIVE — lane `leang3`, 2026-10-07.

`Cert1D/Gamma3Gen.lean` certifies `F > 0` panel by panel (`verdict3`, `checkObt`) but exports no
VALUE. The stage-2 sweep needs the lower bounds themselves, so this file re-exports the enclosures
those verdicts test as integers (`fLoAcute`, `fLoObt`: the `G.lo` of each) with the same soundness
proofs, the verdict replaced by the value:

* `fLoAcute p K h i P T` — on the acute panel `[2 i h, 2 (i + P) h] / 2^p` with the prefix sum `T`
  of `Gamma3Gen.lean`'s walk (`invT`), `(fLoAcute …) / 2^p ≤ 4π F(γ)` (`fLoAcute_sound`,
  the proof of `verdict3_sound`);
* `walkL` — `walk3` emitting, instead of a verdict, the function `i ↦ fLoAcute … i …` on the
  panel-start indices (as a tree of `if`s), with `walkL_sound`;
* `fLoObt p m K A B` — on the obtuse panel `[A, B] / 2^p`, `(fLoObt …).1 / 2^p ≤ 4π F(γ)` under
  its guards (`fLoObt_sound`, the proof of `checkObt_sound`);
* `obtMin` — the minimum of `fLoObt` over a range of obtuse panels, with `obtMin_sound`.
-/

open Real Sausage.Cert Sausage.Cert.DI MeasureTheory InnerProductGeometry Sausage

namespace Sausage.G3

open Sausage.Cert1D

/-! ### The acute side -/

/-- The enclosure's lower end at box index `i` from the prefix sum `T` (`verdict3`'s `G`). -/
def fLoAcute (p : Nat) (K : DI) (h : Int) (i P : Nat) (T : Int) : Int :=
  let v := fdiv (T * h) (twoPow p)
  let gb : DI := ⟨2 * ((i + P : Nat) : Int) * h, 2 * ((i + P : Nat) : Int) * h⟩
  let G := sub (add (mul p (ofInt p 4) (mul p K ⟨v, v⟩))
    (mul p (add (ofInt p 2) K) (sub (twoPiThird p) gb))) (eightPiThird p)
  G.lo

/-- What a panel bound says: `L / 2^p ≤ 4π F(γ)` on the panel `[2 i h, 2 (i + P) h] / 2^p`. -/
def PanelLB (p d : Nat) (h : Int) (i P : Nat) (L : Int) : Prop :=
  ∀ γ : ℝ, 2 * (i : ℝ) * h / 2 ^ p ≤ γ → γ ≤ 2 * ((i : ℝ) + P) * h / 2 ^ p →
    (L : ℝ) / 2 ^ p ≤ 4 * π * Fgam d γ

/-- `cot(γ/2) ≤ 1` for `γ ∈ [π/2, π]`. -/
private lemma aux_s1_cot_le_one {γ : ℝ} (h1 : π / 2 ≤ γ) (h2 : γ ≤ π) :
    Real.cos (γ / 2) / Real.sin (γ / 2) ≤ 1 := by
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (γ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [div_le_one hs, ← Real.sin_pi_div_two_sub]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `Jcl γ ≤ 1/π` on `[π/2, π]`. -/
private lemma aux_s1_Jcl_le {d : ℕ} {γ : ℝ} (h1 : π / 2 ≤ γ) (h2 : γ ≤ π) (hd : 3 ≤ d) :
    Jcl d γ ≤ 1 / π := by
  have hp := Real.pi_pos
  unfold Jcl
  split_ifs with hle hlt
  · have hγ : γ = π / 2 := le_antisymm hle h1
    subst hγ
    rw [show π / 2 / 2 = π / 4 by ring, integral_Ghat_quarter hd]
    have hK := K_pos d
    have e : 1 / Sausage.K d - (π / Sausage.K d - 1) / π = 1 / π := by field_simp; ring
    rw [e]
  · exact div_le_div_of_nonneg_right (aux_s1_cot_le_one h1 h2) hp.le
  · positivity

/-- The acute panel bound is sound (the proof of `verdict3_sound`, value in place of verdict). -/
theorem fLoAcute_sound {p d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {h : Int} (hh : 0 < h) {i P : Nat} {T : Int} (hT : invT p d h i T)
    (hbox : (i : ℝ) * h / 2 ^ p ≤ π / 4) (hend : 2 * ((i : ℝ) + P) * h / 2 ^ p ≤ π) :
    PanelLB p d h i P (fLoAcute p K h i P T) := by
  intro γ hγa hγb
  have hp := Real.pi_pos
  have h2p := twoPow_cast_pos p
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hKpos := K_pos d
  unfold fLoAcute
  dsimp only
  set v : Int := fdiv (T * h) (twoPow p) with hvdef
  have hvL : (v : ℝ) / 2 ^ p ≤ (T : ℝ) / 2 ^ p * ((h : ℝ) / 2 ^ p) := by
    have := fdiv_le (n := T * h) (twoPow_pos p)
    push_cast [twoPow_cast] at this
    rw [hvdef]
    calc ((fdiv (T * h) (twoPow p) : Int) : ℝ) / 2 ^ p ≤ ((T : ℝ) * h / 2 ^ p) / 2 ^ p :=
          div_le_div_of_nonneg_right this h2p.le
      _ = _ := by ring
  have hc := continuous_Ghat hd
  have hGnn : ∀ x, 0 ≤ Ghat d x := fun x => zero_le_one.trans (one_le_Ghat hd x)
  have hint : (v : ℝ) / 2 ^ p ≤ ∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x :=
    hvL.trans hT.2
  have hvm : Mem p ⟨v, v⟩ ((v : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have h4 : Mem p (ofInt p 4) 4 := by simpa using mem_ofInt p 4
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hgb : Mem p ⟨2 * ((i + P : Nat) : Int) * h, 2 * ((i + P : Nat) : Int) * h⟩
      (2 * ((i : ℝ) + P) * h / 2 ^ p) := by
    constructor <;> push_cast <;> exact le_rfl
  have hG := mem_sub (mem_add (mem_mul h4 (mem_mul hK hvm))
    (mem_mul (mem_add h2 hK) (mem_sub (mem_twoPiThird p) hgb))) (mem_eightPiThird p)
  refine hG.1.trans ?_
  set γb := 2 * ((i : ℝ) + P) * h / 2 ^ p with hγbdef
  have hlin : (2 + Sausage.K d) * (2 * π / 3 - γb) ≤ (2 + Sausage.K d) * (2 * π / 3 - γ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold Fgam
  by_cases hγ2 : γ ≤ π / 2
  · have hJ : Jcl d γ = 1 / Sausage.K d - (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) / π := by
      unfold Jcl; rw [if_pos hγ2]
    rw [hJ]
    have hmono : (∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x) ≤
        ∫ x in (0 : ℝ)..(γ / 2), Ghat d x := by
      refine intervalIntegral.integral_mono_interval le_rfl (by positivity) (by
        have e : (i : ℝ) * h / 2 ^ p = (2 * (i : ℝ) * h / 2 ^ p) / 2 := by ring
        rw [e]; linarith)
        (Filter.Eventually.of_forall hGnn) (hc.intervalIntegrable _ _)
    have hI := hint.trans hmono
    have e : 4 * π * (1 / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) / (4 * π) -
        Sausage.K d * (1 / Sausage.K d - (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) / π)) =
        4 * Sausage.K d * (∫ m in (0 : ℝ)..(γ / 2), Ghat d m) - 8 * π / 3 +
          (2 + Sausage.K d) * (2 * π / 3 - γ) := by
      field_simp
      try ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hI hKpos.le]
  · push_neg at hγ2
    have hJ := aux_s1_Jcl_le hγ2.le (hγb.trans hend) hd
    have hmono : (∫ x in (0 : ℝ)..((i : ℝ) * h / 2 ^ p), Ghat d x) ≤
        ∫ x in (0 : ℝ)..(π / 4), Ghat d x := by
      refine intervalIntegral.integral_mono_interval le_rfl (by positivity) hbox
        (Filter.Eventually.of_forall hGnn) (hc.intervalIntegrable _ _)
    rw [integral_Ghat_quarter hd] at hmono
    have hI := hint.trans hmono
    have e : 4 * π * (1 / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) / (4 * π) -
        Sausage.K d * Jcl d γ) = 4 * π / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) -
          4 * π * Sausage.K d * Jcl d γ := by
      field_simp
      try ring
    rw [e]
    have hKJ : 4 * π * Sausage.K d * Jcl d γ ≤ 4 * Sausage.K d := by
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * π * Sausage.K d)
      rwa [show 4 * π * Sausage.K d * (1 / π) = 4 * Sausage.K d by field_simp] at this
    have hKL : 4 * Sausage.K d * ((v : ℝ) / 2 ^ p) ≤ 4 * π - 4 * Sausage.K d := by
      have := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 4 * Sausage.K d)
      rwa [show 4 * Sausage.K d * (π / Sausage.K d - 1) = 4 * π - 4 * Sausage.K d by
        field_simp] at this
    linarith

/-- The acute walk, emitting the panel bounds as a function of the box index (a tree of `if`s). -/
def walkL (p m d : Nat) (K : DI) (h : Int) (n₀ P : Nat) :
    Nat → Nat → Nat → Int → Int × (Nat → Int) × Bool
  | 0, _, _, T => (T, fun _ => 0, false)
  | fuel + 1, lo, hi, T =>
    if hi ≤ lo then (T, fun _ => 0, true)
    else if hi = lo + 1 then
      let L := if n₀ ≤ lo ∧ (lo - n₀) % P = 0 then fLoAcute p K h lo P T else 0
      (T + boxLo2 p m d h lo, fun _ => L, true)
    else
      let r1 := walkL p m d K h n₀ P fuel lo ((lo + hi) / 2) T
      let r2 := walkL p m d K h n₀ P fuel ((lo + hi) / 2) hi r1.1
      (r2.1, fun i => if i < (lo + hi) / 2 then r1.2.1 i else r2.2.1 i, r1.2.2 && r2.2.2)

theorem walkL_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {h : Int} (hh : 0 < h) (n₀ P M : Nat)
    (hend : ∀ i, n₀ ≤ i → (i - n₀) % P = 0 → i < M → 2 * ((i : ℝ) + P) * h / 2 ^ p ≤ π)
    (fuel : Nat) :
    ∀ (lo hi : Nat) (T : Int), lo ≤ hi → hi ≤ M → ((hi : ℝ) * h / 2 ^ p ≤ π / 4) →
      invT p d h lo T →
      (walkL p m d K h n₀ P fuel lo hi T).2.2 = true →
      invT p d h hi (walkL p m d K h n₀ P fuel lo hi T).1 ∧
        ∀ i, lo ≤ i → i < hi → n₀ ≤ i → (i - n₀) % P = 0 →
          PanelLB p d h i P ((walkL p m d K h n₀ P fuel lo hi T).2.1 i) := by
  induction fuel with
  | zero => intro lo hi T _ _ _ _ hw; simp [walkL] at hw
  | succ fuel ih =>
    intro lo hi T hlh hM hbox hT hw
    have h2p := twoPow_cast_pos p
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    by_cases hle : hi ≤ lo
    · have : hi = lo := le_antisymm hle hlh
      subst this
      rw [walkL, if_pos le_rfl]
      exact ⟨hT, fun i h1 h2 => by omega⟩
    · by_cases heq : hi = lo + 1
      · subst heq
        rw [walkL, if_neg hle, if_pos rfl] at hw ⊢
        have hbox' : ((lo : ℝ) + 1) * h / 2 ^ p ≤ π / 4 := by push_cast at hbox; exact hbox
        refine ⟨invT_step2 hd hh hbox' hT, fun i h1 h2 h3 h4 => ?_⟩
        have : i = lo := by omega
        subst this
        show PanelLB p d h i P (if n₀ ≤ i ∧ (i - n₀) % P = 0 then fLoAcute p K h i P T else 0)
        rw [if_pos ⟨h3, h4⟩]
        have hbox0 : (i : ℝ) * h / 2 ^ p ≤ π / 4 := by
          refine le_trans ?_ hbox'
          apply div_le_div_of_nonneg_right _ h2p.le
          nlinarith
        exact fLoAcute_sound hd hK hh hT hbox0 (hend i h3 h4 (by omega))
      · rw [walkL, if_neg hle, if_neg heq] at hw ⊢
        simp only [Bool.and_eq_true] at hw
        have hmid1 : lo ≤ (lo + hi) / 2 := by omega
        have hmid2 : (lo + hi) / 2 ≤ hi := by omega
        have hmid : (((lo + hi) / 2 : Nat) : ℝ) * h / 2 ^ p ≤ π / 4 := by
          refine le_trans ?_ hbox
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhr.le
          exact_mod_cast hmid2
        obtain ⟨hT1, hP1⟩ := ih lo ((lo + hi) / 2) T hmid1 (by omega) hmid hT hw.1
        obtain ⟨hT2, hP2⟩ := ih ((lo + hi) / 2) hi _ hmid2 hM hbox hT1 hw.2
        refine ⟨hT2, fun i h1 h2 h3 h4 => ?_⟩
        show PanelLB p d h i P (if i < (lo + hi) / 2 then _ else _)
        by_cases hi' : i < (lo + hi) / 2
        · rw [if_pos hi']; exact hP1 i h1 hi' h3 h4
        · rw [if_neg hi']; exact hP2 i (by omega) h2 h3 h4

/-! ### The obtuse side -/

/-- The obtuse panel `[A, B] / 2^p ⊆ (π/2, π]`: the enclosure's lower end and the guards of
`checkObt` (without its verdict). -/
def fLoObt (p m : Nat) (K : DI) (A B : Int) : Int × Bool :=
  let ha := halve ⟨A, A⟩ 1
  let ct := divG p (cosC p m ha) (sinC p m ha)
  let G := sub (add (fourPiThird p) (mul p (add (ofInt p 2) K) (sub (twoPiThird p) ⟨B, B⟩)))
    (mul p (ofInt p 4) (mul p K ct.1))
  (G.lo, ile ((piI p).hi + 1) (2 * A) && ile A B && ile (A + 1) (piI p).lo && ct.2)

theorem fLoObt_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {A B : Int} (h : (fLoObt p m K A B).2 = true) :
    ∀ γ : ℝ, (A : ℝ) / 2 ^ p ≤ γ → γ ≤ (B : ℝ) / 2 ^ p → γ ≤ π →
      ((fLoObt p m K A B).1 : ℝ) / 2 ^ p ≤ 4 * π * Fgam d γ := by
  intro γ hγa hγb hγπ
  have hp := Real.pi_pos
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  have hKpos := K_pos d
  unfold fLoObt at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hA, hAB⟩, hAπ⟩, hct⟩ := h
  set a : ℝ := (A : ℝ) / 2 ^ p with hadef
  have ha2 : π / 2 < a := by
    have h' : (((piI p).hi + 1 : Int) : ℝ) ≤ ((2 * A : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hA)
    push_cast at h'
    have := hpi.2
    rw [le_div_iff₀ h2p] at this
    rw [hadef, lt_div_iff₀ h2p]
    linarith
  have haπ : a < π := by
    have h' : ((A + 1 : Int) : ℝ) ≤ (((piI p).lo : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hAπ)
    push_cast at h'
    have := hpi.1
    rw [div_le_iff₀ h2p] at this
    rw [hadef, div_lt_iff₀ h2p]
    linarith
  have hAm : Mem p ⟨A, A⟩ a := ⟨le_rfl, le_rfl⟩
  have ham : Mem p (halve ⟨A, A⟩ 1) (a / 2) := by
    have := mem_halve (p := p) 1 hAm; simpa using this
  have hcot := mem_divG (mem_cosC (m := m) ham) (mem_sinC (m := m) ham) hct
  have hBm : Mem p ⟨B, B⟩ ((B : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have h4 : Mem p (ofInt p 4) 4 := by simpa using mem_ofInt p 4
  have h2 : Mem p (ofInt p 2) 2 := by simpa using mem_ofInt p 2
  have hGm := mem_sub (mem_add (mem_fourPiThird p)
    (mem_mul (mem_add h2 hK) (mem_sub (mem_twoPiThird p) hBm))) (mem_mul h4 (mem_mul hK hcot))
  refine hGm.1.trans ?_
  have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hca : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hJ : Jcl d γ ≤ Real.cos (a / 2) / Real.sin (a / 2) / π := by
    unfold Jcl
    split_ifs with hle hlt
    · exact absurd (hle.trans_lt ha2) (not_lt.2 hγa)
    · apply div_le_div_of_nonneg_right _ hp.le
      have hsγ : 0 < Real.sin (γ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [div_le_div_iff₀ hsγ hsa]
      have hc1 : Real.cos (γ / 2) ≤ Real.cos (a / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have hs1 : Real.sin (a / 2) ≤ Real.sin (γ / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      exact mul_le_mul hc1 hs1 hsa.le hca
    · positivity
  have hlin : (2 + Sausage.K d) * (2 * π / 3 - (B : ℝ) / 2 ^ p) ≤
      (2 + Sausage.K d) * (2 * π / 3 - γ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hKJ : 4 * π * Sausage.K d * Jcl d γ ≤
      4 * Sausage.K d * (Real.cos (a / 2) / Real.sin (a / 2)) := by
    have := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * π * Sausage.K d)
    rwa [show 4 * π * Sausage.K d * (Real.cos (a / 2) / Real.sin (a / 2) / π) =
      4 * Sausage.K d * (Real.cos (a / 2) / Real.sin (a / 2)) by field_simp] at this
  have e : 4 * π * Fgam d γ = 4 * π / 3 + (2 + Sausage.K d) * (2 * π / 3 - γ) -
      4 * π * Sausage.K d * Jcl d γ := by
    unfold Fgam; field_simp; try ring
  rw [e]
  linarith

/-- The minimum of the obtuse bounds over the panels `[i W, (i + 1) W] / 2^p`, `i ∈ [lo, hi)`
(balanced), with the guards. -/
def obtMin (p m : Nat) (K : DI) (W : Int) : Nat → Nat → Nat → Int × Bool
  | 0, _, _ => (0, false)
  | fuel + 1, lo, hi =>
    if hi ≤ lo then (0, true)
    else if hi = lo + 1 then fLoObt p m K (lo * W) ((lo + 1) * W)
    else
      let r1 := obtMin p m K W fuel lo ((lo + hi) / 2)
      let r2 := obtMin p m K W fuel ((lo + hi) / 2) hi
      (imin r1.1 r2.1, r1.2 && r2.2)

theorem obtMin_sound {p m : Nat} {K : DI} {W : Int} (fuel : Nat) :
    ∀ (lo hi : Nat), lo < hi → (obtMin p m K W fuel lo hi).2 = true →
      ∀ i, lo ≤ i → i < hi → (fLoObt p m K (i * W) ((i + 1) * W)).2 = true ∧
        (obtMin p m K W fuel lo hi).1 ≤ (fLoObt p m K (i * W) ((i + 1) * W)).1 := by
  induction fuel with
  | zero => intro lo hi _ h; simp [obtMin] at h
  | succ fuel ih =>
    intro lo hi hlh h i h1 h2
    have hle : ¬ hi ≤ lo := by omega
    by_cases heq : hi = lo + 1
    · subst heq
      rw [obtMin, if_neg hle, if_pos rfl] at h ⊢
      have : i = lo := by omega
      subst this
      exact ⟨h, le_rfl⟩
    · rw [obtMin, if_neg hle, if_neg heq] at h ⊢
      simp only [Bool.and_eq_true] at h
      show _ ∧ imin _ _ ≤ _
      rw [imin_eq]
      by_cases hi' : i < (lo + hi) / 2
      · obtain ⟨hg, hb⟩ := ih lo _ (by omega) h.1 i h1 hi'
        exact ⟨hg, (min_le_left _ _).trans hb⟩
      · obtain ⟨hg, hb⟩ := ih _ hi (by omega) h.2 i (by omega) h2
        exact ⟨hg, (min_le_right _ _).trans hb⟩

end Sausage.G3
