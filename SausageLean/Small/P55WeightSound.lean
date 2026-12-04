import SausageLean.Small.P55WeightCheck
import SausageLean.Small.K4WeightSound
import SausageLean.Small.K4Glue

/-!
# Soundness of the generic family-weight checker

`famWeightChk_sound`: if the three evaluators of a family `F` enclose, on `[0, 1]`, a function
`g` with the sign of `w`, the weight `w` itself and an antiderivative `P` of `w`, then a passing
`famWeightChk` gives, per cell `[τ_a, τ_{a+1}]` of the grid `tauGrid p mus`, enclosures of
`∫ max(w, 0)` (`Wp`) and `∫ min(w, 0)` (`Wm`) — the `hWp`/`hWm` hypotheses of the point-value
soundness theorems. The proof is `Small/K4WeightSound.lean`'s for the `k = 4` weight, with the
weight's semantics taken as hypotheses.
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

variable {p : ℕ}

/-! ## Dyadic facts -/

private theorem aux_p5ws_mem_one (p : ℕ) : Mem p (ofInt p 1) 1 := by
  simpa using mem_ofInt p 1

private theorem aux_p5ws_mem_zero (p : ℕ) : Mem p ⟨0, 0⟩ 0 := ⟨by simp, by simp⟩

private theorem aux_p5ws_le_zero {I : DI} {x : ℝ} (h : Mem p I x) (hh : ile I.hi 0 = true) :
    x ≤ 0 :=
  h.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (ile_iff _ _).1 hh)
    (by positivity))

private theorem aux_p5ws_zero_le {I : DI} {x : ℝ} (h : Mem p I x) (hl : ile 0 I.lo = true) :
    0 ≤ x :=
  h.nonneg_of_lo_nonneg ((ile_iff _ _).1 hl)

private theorem aux_p5ws_lo {I : DI} {x : ℝ} {a : Int} (h : Mem p I x)
    (hl : ile a I.lo = true) : (a : ℝ) / 2 ^ p ≤ x :=
  (div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hl) (by positivity)).trans h.1

private theorem aux_p5ws_hi {I : DI} {x : ℝ} {b : Int} (h : Mem p I x)
    (hh : ile I.hi b = true) : x ≤ (b : ℝ) / 2 ^ p :=
  h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hh) (by positivity))

/-! ## The semantics of a family, bundled -/

/-- The hypotheses of `famWeightChk_sound`: the three evaluators enclose `g`, `w`, `P` on
`[0, 1]`, `g` has the sign of `w` there, `P` is an antiderivative of `w` there, and `w` is
integrable on `[0, 1]`. -/
private structure FamSem (p : ℕ) (F : WFamDI) (w g P : ℝ → ℝ) : Prop where
  sg : ∀ (T : DI) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → Mem p T t → (F.sg T).2 = true →
    Mem p (F.sg T).1 (g t)
  sgn : ∀ t ∈ Icc (0 : ℝ) 1, (g t ≤ 0 → w t ≤ 0) ∧ (0 ≤ g t → 0 ≤ w t)
  val : ∀ (T : DI) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → Mem p T t → (F.val T).2 = true →
    Mem p (F.val T).1 (w t)
  prim : ∀ (U : DI) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → Mem p U x → (F.prim U).2 = true →
    Mem p (F.prim U).1 (P x)
  intP : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → ∫ t in u..v, w t = P v - P u
  intw : IntervalIntegrable w volume 0 1

section Family

variable {F : WFamDI} {w g P : ℝ → ℝ}

private theorem aux_p5ws_ii (S : FamSem p F w g P) {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y)
    (h1 : y ≤ 1) : IntervalIntegrable w volume x y :=
  S.intw.mono_set (by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc h0 h1)

/-! ## Sign checks and pieces -/

/-- A passing sign check on `T` gives the piece's sign fact for `w` at every `t ∈ T ∩ [0, 1]`. -/
private theorem famSignOk_sound (S : FamSem p F w g P) {T : DI} {pc : WPiece} {t : ℝ}
    (h : famSignOk F pc T = true) (ht : Mem p T t) (h01 : t ∈ Icc (0 : ℝ) 1) :
    SignFact p pc (w t) := by
  unfold famSignOk at h
  split_ifs at h with h0 h1
  · rw [Bool.and_eq_true] at h
    have hw : w t ≤ 0 := (S.sgn t h01).1 (aux_p5ws_le_zero (S.sg T t h01 ht h.1) h.2)
    exact ⟨fun _ => hw, fun h1' => absurd h1' (by rw [beq_iff_eq.1 h0]; omega),
      fun h0' => absurd (beq_iff_eq.1 h0) h0'⟩
  · rw [Bool.and_eq_true] at h
    have hw : 0 ≤ w t := (S.sgn t h01).2 (aux_p5ws_zero_le (S.sg T t h01 ht h.1) h.2)
    exact ⟨fun h0' => absurd h0' (by rw [beq_iff_eq.1 h1]; omega), fun _ => hw,
      fun _ h1' => absurd (beq_iff_eq.1 h1) h1'⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hg, hlo⟩, hhi⟩ := h
    have hw := S.val T t h01 ht hg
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

/-- A passing `famPieceOk`: the piece's real span `[Xa.lo, Xb.hi]` (scale `2^p`) lies in
`[0, 1]`, the ends are ordered, and the sign fact holds at every point of the span. -/
private theorem famPieceOk_sound (S : FamSem p F w g P) {Xa Xb : DI} {pc : WPiece}
    (h : famPieceOk p F Xa Xb pc = true) :
    0 ≤ (Xa.lo : ℝ) / 2 ^ p ∧ (Xb.hi : ℝ) / 2 ^ p ≤ 1 ∧ Xa.hi ≤ Xb.lo ∧
      ∀ t : ℝ, (Xa.lo : ℝ) / 2 ^ p ≤ t → t ≤ (Xb.hi : ℝ) / 2 ^ p → SignFact p pc (w t) := by
  simp only [famPieceOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have e0 : 0 ≤ (Xa.lo : ℝ) / 2 ^ p :=
    div_nonneg (by exact_mod_cast (ile_iff _ _).1 h0) (by positivity)
  have e1 : (Xb.hi : ℝ) / 2 ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h' : ((Xb.hi : Int) : ℝ) ≤ ((twoPow p : Int) : ℝ) := by
      exact_mod_cast (ile_iff _ _).1 h1
    rwa [twoPow_cast] at h'
  refine ⟨e0, e1, (ile_iff _ _).1 h2, fun t ht1 ht2 => ?_⟩
  obtain ⟨T, hT, htT⟩ := (subsOk_sound (p := p) h3).2 t ht1 ht2
  exact famSignOk_sound S hT htT ⟨e0.trans ht1, ht2.trans e1⟩

/-- The ends of a passing piece are ordered inside `[0, 1]`. -/
private theorem famPieceOk_ends (S : FamSem p F w g P) {Xa Xb : DI} {pc : WPiece} {xa xb : ℝ}
    (hxa : Mem p Xa xa) (hxb : Mem p Xb xb) (h : famPieceOk p F Xa Xb pc = true) :
    0 ≤ xa ∧ xa ≤ xb ∧ xb ≤ 1 := by
  obtain ⟨e0, e1, hord, -⟩ := famPieceOk_sound S h
  exact ⟨e0.trans hxa.1, hxa.le_of_hi_le hxb hord, hxb.2.trans e1⟩

/-- One piece `[xa, xb]`: `contrib` encloses its `max` and `min` parts of `w`. -/
private theorem famContrib_sound (S : FamSem p F w g P) {Xa Xb Fa Fb : DI} {pc : WPiece}
    {xa xb : ℝ} (hxa : Mem p Xa xa) (hxb : Mem p Xb xb) (hFa : Mem p Fa (P xa))
    (hFb : Mem p Fb (P xb)) (h : famPieceOk p F Xa Xb pc = true) :
    Mem p (contrib p pc Xa Xb Fa Fb).1 (∫ t in xa..xb, max (w t) 0) ∧
      Mem p (contrib p pc Xa Xb Fa Fb).2 (∫ t in xa..xb, min (w t) 0) := by
  obtain ⟨-, -, -, hsign⟩ := famPieceOk_sound S h
  obtain ⟨h0, hxy, h1⟩ := famPieceOk_ends S hxa hxb h
  have hS : ∀ t ∈ Icc xa xb, SignFact p pc (w t) := fun t ht =>
    hsign t (hxa.1.trans ht.1) (ht.2.trans hxb.2)
  have hI : ∫ t in xa..xb, w t = P xb - P xa := S.intP xa xb h0 hxy h1
  have hF := mem_sub hFb hFa
  unfold contrib
  split_ifs with k0 k1
  · obtain ⟨e1, e2⟩ := integral_parts_of_nonpos hxy fun t ht => (hS t ht).1 (beq_iff_eq.1 k0)
    rw [e1, e2, hI]
    exact ⟨aux_p5ws_mem_zero p, hF⟩
  · obtain ⟨e1, e2⟩ := integral_parts_of_nonneg hxy fun t ht => (hS t ht).2.1 (beq_iff_eq.1 k1)
    rw [e1, e2, hI]
    exact ⟨hF, aux_p5ws_mem_zero p⟩
  · have hk0 : pc.kind ≠ 0 := fun e => k0 (beq_iff_eq.2 e)
    have hk1 : pc.kind ≠ 1 := fun e => k1 (beq_iff_eq.2 e)
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := integral_parts_of_abs_le hxy (aux_p5ws_ii S h0 hxy h1)
      fun t ht => (hS t ht).2.2 hk0 hk1
    have hm := (mem_mul (mem_pt p pc.bound) (mem_sub hxb hxa)).2
    simp only [Mem, Int.cast_zero, zero_div]
    refine ⟨⟨a1, a2.trans hm⟩, ?_, b2⟩
    rw [isub_eq, zero_sub, Int.cast_neg, neg_div]
    linarith

/-! ## Cells -/

/-- The pieces of a cell add up: a passing `famCellGo` from `xa` to `xb` encloses the cell's
`max` and `min` parts of `w`, and its ends are ordered inside `[0, 1]`. -/
private theorem famCellGo_sound (S : FamSem p F w g P) {Xb Pb : DI} {xb : ℝ}
    (hxb : Mem p Xb xb) (hPb : Mem p Pb (P xb)) :
    ∀ {pcs : List WPiece} {cs : List Int} {Xa Pa : DI} {xa : ℝ} {aP aM : DI},
      Mem p Xa xa → Mem p Pa (P xa) →
      famCellGo p F Xb Pb Xa Pa pcs cs = some (aP, aM) →
      0 ≤ xa ∧ xa ≤ xb ∧ xb ≤ 1 ∧ Mem p aP (∫ t in xa..xb, max (w t) 0) ∧
        Mem p aM (∫ t in xa..xb, min (w t) 0)
  | [], _, _, _, _, _, _, _, _, h => by simp [famCellGo] at h
  | [_], [], _, _, _, _, _, hxa, hPa, h => by
    simp only [famCellGo] at h
    split_ifs at h with hp
    obtain ⟨e0, exy, e1⟩ := famPieceOk_ends S hxa hxb hp
    obtain ⟨h1, h2⟩ := famContrib_sound S hxa hxb hPa hPb hp
    have e := Option.some.inj h
    simp only [Prod.ext_iff] at e
    rw [← e.1, ← e.2]
    exact ⟨e0, exy, e1, h1, h2⟩
  | _ :: _ :: _, [], _, _, _, _, _, _, _, h => by simp [famCellGo] at h
  | _ :: _, c :: _, _, _, _, _, _, hxa, hPa, h => by
    simp only [famCellGo] at h
    split_ifs at h with hp
    rw [Bool.and_eq_true] at hp
    split at h
    next aP' aM' hrec =>
      have hc := mem_pt p c
      obtain ⟨hxa0, hxc, hc1⟩ := famPieceOk_ends S hxa hc hp.2
      have hPc := S.prim _ _ ⟨hxa0.trans hxc, hc1⟩ hc hp.1
      obtain ⟨hP1, hM1⟩ := famContrib_sound S hxa hc hPa hPc hp.2
      obtain ⟨-, hcb, hxb1, hP2, hM2⟩ := famCellGo_sound S hxb hPb hc hPc hrec
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi1 := aux_p5ws_ii S hxa0 hxc hc1
      have hi2 := aux_p5ws_ii S (hxa0.trans hxc) hcb hxb1
      refine ⟨hxa0, hxc.trans hcb, hxb1, ?_, ?_⟩
      · rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_max_zero hi1)
          (intervalIntegrable_max_zero hi2)]
        exact mem_add hP1 hP2
      · rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_min_zero hi1)
          (intervalIntegrable_min_zero hi2)]
        exact mem_add hM1 hM2
    next => simp at h

/-- A passing `famCellChk` on a cell `[x, y]` with both ends in `[0, 1]`: the shipped pairs
enclose the cell's `∫ max(w, 0)` and `∫ min(w, 0)`. -/
private theorem famCellChk_sound (S : FamSem p F w g P) {Ta Tb : DI}
    {plan : List WPiece × List Int} {wp wm : Int × Int} {x y : ℝ} (hx : Mem p Ta x)
    (hy : Mem p Tb y) (hx01 : x ∈ Icc (0 : ℝ) 1) (hy01 : y ∈ Icc (0 : ℝ) 1)
    (h : famCellChk p F Ta Tb plan wp wm = true) :
    ((wp.1 : ℝ) / 2 ^ p ≤ ∫ t in x..y, max (w t) 0 ∧
        ∫ t in x..y, max (w t) 0 ≤ (wp.2 : ℝ) / 2 ^ p) ∧
      ((wm.1 : ℝ) / 2 ^ p ≤ ∫ t in x..y, min (w t) 0 ∧
        ∫ t in x..y, min (w t) 0 ≤ (wm.2 : ℝ) / 2 ^ p) := by
  simp only [famCellChk, Bool.and_eq_true] at h
  obtain ⟨⟨hPa, hPb⟩, h⟩ := h
  split at h
  next aP aM hgo =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨-, -, -, hP, hM⟩ := famCellGo_sound S hy (S.prim Tb y hy01 hy hPb) hx
      (S.prim Ta x hx01 hx hPa) hgo
    exact ⟨⟨aux_p5ws_lo hP h1, aux_p5ws_hi hP h2⟩, aux_p5ws_lo hM h3, aux_p5ws_hi hM h4⟩
  next => simp at h

/-! ## The grid -/

private theorem aux_p5ws_gridGo_cons (p : ℕ) (F : WFamDI) (μ : Int) (rest : List Int)
    (c : List WPiece × List Int) (cs : List (List WPiece × List Int)) (wp wm : Int × Int)
    (wps wms : List (Int × Int)) :
    famGridGo p F (μ :: rest) (c :: cs) (wp :: wps) (wm :: wms) =
      ((tauDI p μ).2 && (nextNode p rest).2 &&
        famCellChk p F (tauDI p μ).1 (nextNode p rest).1 c wp wm &&
        famGridGo p F rest cs wps wms) := by
  cases rest <;> rfl

private theorem aux_p5ws_nextNode {τ : ℕ → ℝ} {rest : List Int} (μ : Int)
    (hτ : ∀ (a : ℕ) (ha : a < (μ :: rest).length), τ a = tauVal p (μ :: rest)[a])
    (hτn : τ (μ :: rest).length = 1) (hB : (nextNode p rest).2 = true) :
    Mem p (nextNode p rest).1 (τ 1) ∧ 0 ≤ τ 1 ∧ τ 1 ≤ 1 := by
  cases rest with
  | nil =>
    simp only [List.length_cons, List.length_nil, zero_add] at hτn
    rw [hτn]
    exact ⟨aux_p5ws_mem_one p, zero_le_one, le_rfl⟩
  | cons μ' rest' =>
    have h1 : τ 1 = tauVal p μ' := hτ 1 (by simp)
    rw [h1]
    exact ⟨mem_tauDI hB, tauVal_mem hB⟩

/-- A passing `famGridGo` on a grid `τ` (`τ_a = τ(μ_a)`, `τ_n = 1`): the lists run in lockstep,
and each cell's shipped pairs enclose its `∫ max(w, 0)` and `∫ min(w, 0)`. -/
private theorem famGridGo_sound (S : FamSem p F w g P) :
    ∀ {mus : List Int} {cells : List (List WPiece × List Int)} {Wp Wm : List (Int × Int)}
      (τ : ℕ → ℝ), famGridGo p F mus cells Wp Wm = true →
      (∀ (a : ℕ) (ha : a < mus.length), τ a = tauVal p mus[a]) → τ mus.length = 1 →
      Wp.length = mus.length ∧ Wm.length = mus.length ∧
      (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
        (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (w t) 0 ∧
          ∫ t in τ a..τ (a + 1), max (w t) 0 ≤ (c.2 : ℝ) / 2 ^ p) ∧
      (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
        (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (w t) 0 ∧
          ∫ t in τ a..τ (a + 1), min (w t) 0 ≤ (c.2 : ℝ) / 2 ^ p)
  | [], cells, Wp, Wm, _, h, _, _ => by
    rcases cells with _ | ⟨_, _⟩ <;> rcases Wp with _ | ⟨_, _⟩ <;>
      rcases Wm with _ | ⟨_, _⟩ <;> simp [famGridGo] at h ⊢
  | μ :: rest, [], _, _, _, h, _, _ => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, _ :: _, [], _, _, h, _, _ => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, _ :: _, _ :: _, [], _, h, _, _ => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, c :: cs, wp :: wps, wm :: wms, τ, h, hτ, hτn => by
    rw [aux_p5ws_gridGo_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hA, hB⟩, hc⟩, hg⟩ := h
    have hτ0 : τ 0 = tauVal p μ := hτ 0 (by simp)
    have hA' : Mem p (tauDI p μ).1 (τ 0) := hτ0 ▸ mem_tauDI hA
    have hA01 : τ 0 ∈ Icc (0 : ℝ) 1 := hτ0 ▸ tauVal_mem hA
    obtain ⟨hB', hB0, hB1⟩ := aux_p5ws_nextNode μ hτ hτn hB
    obtain ⟨hWp0, hWm0⟩ := famCellChk_sound S hA' hB' hA01 ⟨hB0, hB1⟩ hc
    obtain ⟨ihWp, ihWm, ihP, ihM⟩ := famGridGo_sound S (fun a => τ (a + 1)) hg
      (fun a ha => by
        have := hτ (a + 1) (by simp; omega)
        rwa [List.getElem_cons_succ] at this) (by simpa using hτn)
    refine ⟨by simp [ihWp], by simp [ihWm], ?_, ?_⟩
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

end Family

/-! ## The family-weight check -/

/-- **Soundness of the family-weight check.** -/
theorem famWeightChk_sound {p : ℕ} {F : WFamDI} {w g P : ℝ → ℝ}
    (hsg : ∀ (T : DI) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → Mem p T t → (F.sg T).2 = true →
      Mem p (F.sg T).1 (g t))
    (hsgn : ∀ t ∈ Icc (0 : ℝ) 1, (g t ≤ 0 → w t ≤ 0) ∧ (0 ≤ g t → 0 ≤ w t))
    (hval : ∀ (T : DI) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → Mem p T t → (F.val T).2 = true →
      Mem p (F.val T).1 (w t))
    (hprim : ∀ (U : DI) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → Mem p U x → (F.prim U).2 = true →
      Mem p (F.prim U).1 (P x))
    (hP : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → ∫ t in u..v, w t = P v - P u)
    (hw : IntervalIntegrable w volume 0 1)
    {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : famWeightChk p F mus plans Wp Wm = true) :
    Wp.length = mus.length ∧ Wm.length = mus.length ∧
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (w t) 0 ∧
        ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (w t) 0 ≤ (c.2 : ℝ) / 2 ^ p) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (w t) 0 ∧
        ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (w t) 0 ≤ (c.2 : ℝ) / 2 ^ p) := by
  unfold famWeightChk at h
  split at h
  next => simp at h
  next cells _ =>
    exact famGridGo_sound ⟨hsg, hsgn, hval, hprim, hP, hw⟩ (tauGrid p mus) h
      (fun a ha => by simp [tauGrid, tauOf, tauVal, List.getElem?_eq_getElem ha])
      (by simp [tauGrid])

end Sausage.Small.P55
