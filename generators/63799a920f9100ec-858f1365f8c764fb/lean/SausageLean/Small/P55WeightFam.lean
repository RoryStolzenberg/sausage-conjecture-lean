import SausageLean.Small.P55WeightEval
import SausageLean.Small.P55WeightSound
import SausageLean.Small.P55Point

/-!
# The weight families `wPsiB 5 2` and `wPsiB 5 3`: evaluators and the cell weights they certify

`𝔑`'s layer weights beyond the `k = 4` one (`Small/P55NodeDefs.lean`'s bracket):
`w₂ = wPsiB 5 2 = (wK4 5 − uPsi)/3 = (Φ̃ − ψ̃₊) dens₄/3` and `w₃ = wPsiB 5 3 = uPsi/3 = ψ̃₊ dens₄/3`,
with `Φ̃ = liftPsi 5 = K gK4 5 − 2` (`liftPsi_eq_gK4`) and `ψ̃₊ = psipC` (`liftProf_profP_five`) on
`(0, 1)`. Their antiderivatives are `(wPrim 5 − uPrim)/3` and `uPrim/3` (`integral_wK4_eq`,
`integral_uPsi_eq`).

* `w2Fam`, `w3Fam`: the `WFamDI` evaluators of `Small/P55WeightCheck.lean` (sign function `g` with
  `w = g · dens₄/3`, the weight, the antiderivative).
* `w2_hW`, `w3_hW`: a passing `famWeightChk` gives exactly the `hW2p`/`hW2m` (`hW3p`/`hW3m`)
  hypotheses of `pointLowerPsi_of_nodeRuns` on the grid `tauGrid p mus`. The closed forms agree
  with `wPsiB` on `(0, 1)`, so the cell integrals agree (the endpoints are null).
-/

open MeasureTheory Set Real
open scoped Interval

noncomputable section

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-- `K₅ = 16/15` at scale `2^p`. -/
def K5I (p : Nat) : DI := ofRat p 16 15

/-- `(1/3)(2/π)√(1 − t²)` on `T`: the positive factor of both weights. -/
def densThirdDI (p : Nat) (T : DI) : DI := mul p (ofRat p 1 3) (mul p (twoPiInv p) (rootR p T))

/-- **The family `w₂ = wPsiB 5 2`**: sign function `Φ̃ − ψ̃₊`, weight `(Φ̃ − ψ̃₊) dens₄/3`,
antiderivative `(wPrim 5 − uPrim)/3`. -/
def w2Fam (p sl : Nat) : WFamDI where
  sg T :=
    let a := liftDI p 5 (K5I p) T
    let b := psipDI p T
    (sub a.1 b.1, a.2 && b.2)
  val T :=
    let a := liftDI p 5 (K5I p) T
    let b := psipDI p T
    (mul p (sub a.1 b.1) (densThirdDI p T), a.2 && b.2 && ile 1 (piI p).lo)
  prim U :=
    let a := wPrimDI p sl 5 (K5I p) U
    let b := uPrimDI p sl U
    (mul p (ofRat p 1 3) (sub a.1 b.1), a.2 && b.2)

/-- **The family `w₃ = wPsiB 5 3`**: sign function `ψ̃₊`, weight `ψ̃₊ dens₄/3`, antiderivative
`uPrim/3`. -/
def w3Fam (p sl : Nat) : WFamDI where
  sg T := psipDI p T
  val T :=
    let b := psipDI p T
    (mul p b.1 (densThirdDI p T), b.2 && ile 1 (piI p).lo)
  prim U :=
    let b := uPrimDI p sl U
    (mul p (ofRat p 1 3) b.1, b.2)

/-! ## Closed forms on all of `ℝ` -/

/-- The closed form of `w₂` on all of `ℝ`: `(K₅ G₅ − 2 − psipC) · (1/3)(2/π)√(1 − t²)`. It equals
`wPsiB 5 2` on `(0, 1]`. -/
def w2C (t : ℝ) : ℝ := (Sausage.K 5 * gK4 5 t - 2 - psipC t) * (1 / 3 * (2 / π * √(1 - t ^ 2)))

/-- The closed form of `w₃` on all of `ℝ`: `psipC · (1/3)(2/π)√(1 − t²)`. It equals `wPsiB 5 3`
on `(0, 1]`. -/
def w3C (t : ℝ) : ℝ := psipC t * (1 / 3 * (2 / π * √(1 - t ^ 2)))

/-- The antiderivative `(wPrim 5 − uPrim)/3` of `w2C` on `[0, 1]`. -/
def w2P (x : ℝ) : ℝ := 1 / 3 * (wPrim 5 x - uPrim x)

/-- The antiderivative `uPrim/3` of `w3C` on `[0, 1]`. -/
def w3P (x : ℝ) : ℝ := 1 / 3 * uPrim x

private theorem aux_p5wf_d5 : (5 : ℕ) = 5 ∨ (5 : ℕ) = 6 ∨ (5 : ℕ) = 7 := Or.inl rfl

private theorem aux_p5wf_mem_eq {p : ℕ} {I : DI} {x y : ℝ} (h : Mem p I x) (e : x = y) :
    Mem p I y :=
  e ▸ h

private theorem aux_p5wf_mem_K5 (p : ℕ) : Mem p (K5I p) (Sausage.K 5) := by
  rw [Sausage.Cert.K_five]
  exact aux_p5wf_mem_eq (mem_ofRat p 16 (den := 15) (by norm_num)) (by norm_num)

private theorem aux_p5wf_mem_third (p : ℕ) : Mem p (ofRat p 1 3) (1 / 3) :=
  aux_p5wf_mem_eq (mem_ofRat p 1 (den := 3) (by norm_num)) (by norm_num)

private theorem aux_p5wf_mem_dens {p : ℕ} {T : DI} {t : ℝ} (ht : Mem p T t)
    (hπ : ile 1 (piI p).lo = true) :
    Mem p (densThirdDI p T) (1 / 3 * (2 / π * √(1 - t ^ 2))) :=
  mem_mul (aux_p5wf_mem_third p) (mem_mul (mem_twoPiInv hπ) (mem_rootR ht))

private theorem aux_p5wf_dens_nonneg (t : ℝ) : 0 ≤ 1 / 3 * (2 / π * √(1 - t ^ 2)) := by
  have := pi_pos
  positivity

/-! ## Integrability and the cell integrals of the closed forms -/

/-- `uPsi` is integrable on `[0, 1]`: a bounded measurable lift times the continuous density. -/
private theorem aux_p5wf_ii_uPsi : IntervalIntegrable uPsi volume 0 1 := by
  obtain ⟨hPm, hPb, -⟩ := liftProf_slice_hyps 4 5 (measurable_profP 5)
    (fun _ h0 hπ => abs_profP_le h0 hπ) (fun _ hx => profP_of_le 5 hx)
  have hL : IntervalIntegrable (liftProf 4 5 (profP 5)) volume 0 1 := by
    refine (intervalIntegrable_const (c := 2 + Sausage.K 5 * √2 ^ 5)).mono_fun
      hPm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs]
    exact (hPb t).trans (le_abs_self _)
  have e : uPsi = fun t => liftProf 4 5 (profP 5) t * (2 / π * √(1 - t ^ 2)) := by
    funext t
    rw [uPsi, sliceDens_four]
  rw [e]
  exact hL.mul_continuousOn (by fun_prop)

/-- `uPsi` equals the closed-form integrand `psipC · (2/π)√(1 − t²)` on `(0, 1]`. -/
private theorem aux_p5wf_uPsi_eq {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    uPsi t = psipC t * (2 / π * √(1 - t ^ 2)) := by
  unfold uPsi
  rw [sliceDens_four]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [liftProf_profP_five h0 h1]
  · simp

/-- The closed-form integrand of `ψ̃₊` is integrable on every `[u, v] ⊆ [0, 1]`. -/
private theorem aux_p5wf_ii_psip {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable (fun t => psipC t * (2 / π * √(1 - t ^ 2))) volume u v := by
  have h := aux_p5wf_ii_uPsi.mono_set (a := 0) (b := 1) (c := u) (d := v) (by
    rw [uIcc_of_le huv, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu hv)
  refine IntervalIntegrable.congr ?_ h
  intro t ht
  rw [uIoc_of_le huv] at ht
  exact aux_p5wf_uPsi_eq (hu.trans_lt ht.1) (ht.2.trans hv)

private theorem aux_p5wf_w2C_eq (t : ℝ) :
    w2C t = 1 / 3 * ((Sausage.K 5 * gK4 5 t - 2) * (2 / π * √(1 - t ^ 2)) -
      psipC t * (2 / π * √(1 - t ^ 2))) := by
  unfold w2C
  ring

private theorem aux_p5wf_w3C_eq (t : ℝ) :
    w3C t = 1 / 3 * (psipC t * (2 / π * √(1 - t ^ 2))) := by
  unfold w3C
  ring

private theorem aux_p5wf_int_w2C {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, w2C t = w2P v - w2P u := by
  have hi : IntervalIntegrable (fun t => (Sausage.K 5 * gK4 5 t - 2) * (2 / π * √(1 - t ^ 2)))
      volume u v := intervalIntegrable_wClosed aux_p5wf_d5 hu huv hv
  simp only [aux_p5wf_w2C_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi
    (aux_p5wf_ii_psip hu huv hv),
    integral_closed_eq aux_p5wf_d5 hu huv hv, integral_psipC_eq hu huv hv]
  unfold w2P
  ring

private theorem aux_p5wf_int_w3C {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, w3C t = w3P v - w3P u := by
  simp only [aux_p5wf_w3C_eq]
  rw [intervalIntegral.integral_const_mul, integral_psipC_eq hu huv hv]
  unfold w3P
  ring

private theorem aux_p5wf_ii_w2C : IntervalIntegrable w2C volume 0 1 := by
  have e : w2C = fun t => 1 / 3 * ((Sausage.K 5 * gK4 5 t - 2) * (2 / π * √(1 - t ^ 2)) -
      psipC t * (2 / π * √(1 - t ^ 2))) := funext aux_p5wf_w2C_eq
  rw [e]
  exact ((intervalIntegrable_wClosed aux_p5wf_d5 le_rfl zero_le_one le_rfl).sub
    (aux_p5wf_ii_psip le_rfl zero_le_one le_rfl)).const_mul _

private theorem aux_p5wf_ii_w3C : IntervalIntegrable w3C volume 0 1 := by
  have e : w3C = fun t => 1 / 3 * (psipC t * (2 / π * √(1 - t ^ 2))) := funext aux_p5wf_w3C_eq
  rw [e]
  exact (aux_p5wf_ii_psip le_rfl zero_le_one le_rfl).const_mul _

/-! ## The closed forms are the weights on `(0, 1]` -/

private theorem aux_p5wf_wPsiB_two {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : wPsiB 5 2 t = w2C t := by
  simp only [wPsiB, w2C, liftProf_profM, sliceDens_four]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [liftPsi_eq_gK4 aux_p5wf_d5 h0 h1, liftProf_profP_five h0 h1]
    ring
  · simp

private theorem aux_p5wf_wPsiB_three {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    wPsiB 5 3 t = w3C t := by
  simp only [wPsiB, w3C, sliceDens_four]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [liftProf_profP_five h0 h1]
    ring
  · simp

/-- Two functions equal on `(0, 1]` have the same `∫ max(·, 0)` and `∫ min(·, 0)` between any two
points of `[0, 1]` (the cell's lower end is null). -/
private theorem aux_p5wf_int_congr {f g : ℝ → ℝ} (hfg : ∀ t, 0 < t → t ≤ 1 → f t = g t) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (∫ t in x..y, max (f t) 0) = (∫ t in x..y, max (g t) 0) ∧
      (∫ t in x..y, min (f t) 0) = (∫ t in x..y, min (g t) 0) := by
  have key : ∀ t ∈ Ι x y, f t = g t := by
    intro t ht
    rcases mem_uIoc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hfg t (hx.1.trans_lt h1) (h2.trans hy.2)
    · exact hfg t (hy.1.trans_lt h1) (h2.trans hx.2)
  exact ⟨intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
      rw [key t ht]),
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => by
      rw [key t ht])⟩

/-! ## The grid lies in `[0, 1]` -/

private theorem aux_p5wf_gridGo_cons (p : ℕ) (F : WFamDI) (μ : Int) (rest : List Int)
    (c : List WPiece × List Int) (cs : List (List WPiece × List Int)) (wp wm : Int × Int)
    (wps wms : List (Int × Int)) :
    famGridGo p F (μ :: rest) (c :: cs) (wp :: wps) (wm :: wms) =
      ((tauDI p μ).2 && (nextNode p rest).2 &&
        famCellChk p F (tauDI p μ).1 (nextNode p rest).1 c wp wm &&
        famGridGo p F rest cs wps wms) := by
  cases rest <;> rfl

/-- A passing `famGridGo` has passed `tauDI`'s guard (`μ ≥ 0`) at every node. -/
private theorem aux_p5wf_gridGo_nodes {p : ℕ} {F : WFamDI} :
    ∀ {mus : List Int} {cells : List (List WPiece × List Int)} {Wp Wm : List (Int × Int)},
      famGridGo p F mus cells Wp Wm = true → ∀ μ ∈ mus, (tauDI p μ).2 = true
  | [], _, _, _, _ => fun _ hμ => by simp at hμ
  | μ :: rest, [], _, _, h => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, _ :: _, [], _, h => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, _ :: _, _ :: _, [], h => by
    rcases rest with _ | ⟨_, _⟩ <;> simp [famGridGo] at h
  | μ :: rest, c :: cs, wp :: wps, wm :: wms, h => by
    rw [aux_p5wf_gridGo_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hA, -⟩, -⟩, hg⟩ := h
    intro ν hν
    rcases List.mem_cons.1 hν with rfl | hν
    · exact hA
    · exact aux_p5wf_gridGo_nodes hg ν hν

/-- A passing family check puts every grid point `tauGrid p mus a` in `[0, 1]`. -/
private theorem aux_p5wf_tauGrid_mem {p : ℕ} {F : WFamDI} {mus plans : List Int}
    {Wp Wm : List (Int × Int)} (h : famWeightChk p F mus plans Wp Wm = true) (a : ℕ) :
    tauGrid p mus a ∈ Icc (0 : ℝ) 1 := by
  have hn : ∀ μ ∈ mus, (tauDI p μ).2 = true := by
    unfold famWeightChk at h
    split at h
    next => simp at h
    next cells _ => exact aux_p5wf_gridGo_nodes h
  unfold tauGrid
  split
  next m hm => exact tauVal_mem (hn m (List.mem_of_getElem? hm))
  next => exact ⟨zero_le_one, le_rfl⟩

/-! ## The two families -/

private theorem aux_p5wf_w2_sound {p sl : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : famWeightChk p (w2Fam p sl) mus plans Wp Wm = true) :
    Wp.length = mus.length ∧ Wm.length = mus.length ∧
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (w2C t) 0 ∧
        ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (w2C t) 0 ≤ (c.2 : ℝ) / 2 ^ p) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (w2C t) 0 ∧
        ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (w2C t) 0 ≤ (c.2 : ℝ) / 2 ^ p) := by
  have hK := aux_p5wf_mem_K5 p
  refine famWeightChk_sound (w := w2C) (g := fun t => Sausage.K 5 * gK4 5 t - 2 - psipC t)
    (P := w2P) ?_ ?_ ?_ ?_ (fun u v hu huv hv => aux_p5wf_int_w2C hu huv hv) aux_p5wf_ii_w2C h
  · intro T t ht hT hg
    simp only [w2Fam, Bool.and_eq_true] at hg ⊢
    exact mem_sub (mem_liftDI aux_p5wf_d5 hK hT hg.1) (mem_psipDI ht.1 ht.2 hT hg.2)
  · intro t _
    have hd := aux_p5wf_dens_nonneg t
    exact ⟨fun hg => mul_nonpos_of_nonpos_of_nonneg hg hd, fun hg => mul_nonneg hg hd⟩
  · intro T t ht hT hg
    simp only [w2Fam, Bool.and_eq_true] at hg ⊢
    exact mem_mul (mem_sub (mem_liftDI aux_p5wf_d5 hK hT hg.1.1)
      (mem_psipDI ht.1 ht.2 hT hg.1.2)) (aux_p5wf_mem_dens hT hg.2)
  · intro U x hx hU hg
    simp only [w2Fam, Bool.and_eq_true] at hg ⊢
    exact mem_mul (aux_p5wf_mem_third p) (mem_sub (mem_wPrimDI aux_p5wf_d5 hK hU hx.2 hg.1)
      (mem_uPrimDI hx.1 hx.2 hU hg.2))

private theorem aux_p5wf_w3_sound {p sl : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : famWeightChk p (w3Fam p sl) mus plans Wp Wm = true) :
    Wp.length = mus.length ∧ Wm.length = mus.length ∧
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (w3C t) 0 ∧
        ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (w3C t) 0 ≤ (c.2 : ℝ) / 2 ^ p) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (w3C t) 0 ∧
        ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (w3C t) 0 ≤ (c.2 : ℝ) / 2 ^ p) := by
  refine famWeightChk_sound (w := w3C) (g := psipC) (P := w3P) ?_ ?_ ?_ ?_
    (fun u v hu huv hv => aux_p5wf_int_w3C hu huv hv) aux_p5wf_ii_w3C h
  · intro T t ht hT hg
    exact mem_psipDI ht.1 ht.2 hT hg
  · intro t _
    have hd := aux_p5wf_dens_nonneg t
    exact ⟨fun hg => mul_nonpos_of_nonpos_of_nonneg hg hd, fun hg => mul_nonneg hg hd⟩
  · intro T t ht hT hg
    simp only [w3Fam, Bool.and_eq_true] at hg ⊢
    exact mem_mul (mem_psipDI ht.1 ht.2 hT hg.1) (aux_p5wf_mem_dens hT hg.2)
  · intro U x hx hU hg
    simp only [w3Fam] at hg ⊢
    exact mem_mul (aux_p5wf_mem_third p) (mem_uPrimDI hx.1 hx.2 hU hg)

/-- **The cell weights of `w₂`** from a passing family check, in the shape of
`pointLowerPsi_of_nodeRuns`'s `hW2p`, `hW2m`. -/
theorem w2_hW {p sl : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : famWeightChk p (w2Fam p sl) mus plans Wp Wm = true) :
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wPsiB 5 2 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wPsiB 5 2 t) 0) := by
  obtain ⟨-, -, hP, hM⟩ := aux_p5wf_w2_sound h
  have hg := aux_p5wf_tauGrid_mem h
  refine ⟨fun a c hc => ?_, fun a c hc => ?_⟩
  · rw [(aux_p5wf_int_congr (fun t h0 h1 => aux_p5wf_wPsiB_two h0 h1) (hg a) (hg (a + 1))).1]
    exact (hP a c hc).1
  · rw [(aux_p5wf_int_congr (fun t h0 h1 => aux_p5wf_wPsiB_two h0 h1) (hg a) (hg (a + 1))).2]
    exact (hM a c hc).1

/-- **The cell weights of `w₃`** from a passing family check, in the shape of
`pointLowerPsi_of_nodeRuns`'s `hW3p`, `hW3m`. -/
theorem w3_hW {p sl : ℕ} {mus plans : List Int} {Wp Wm : List (Int × Int)}
    (h : famWeightChk p (w3Fam p sl) mus plans Wp Wm = true) :
    (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wPsiB 5 3 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wPsiB 5 3 t) 0) := by
  obtain ⟨-, -, hP, hM⟩ := aux_p5wf_w3_sound h
  have hg := aux_p5wf_tauGrid_mem h
  refine ⟨fun a c hc => ?_, fun a c hc => ?_⟩
  · rw [(aux_p5wf_int_congr (fun t h0 h1 => aux_p5wf_wPsiB_three h0 h1) (hg a) (hg (a + 1))).1]
    exact (hP a c hc).1
  · rw [(aux_p5wf_int_congr (fun t h0 h1 => aux_p5wf_wPsiB_three h0 h1) (hg a) (hg (a + 1))).2]
    exact (hM a c hc).1

end Sausage.Small.P55
