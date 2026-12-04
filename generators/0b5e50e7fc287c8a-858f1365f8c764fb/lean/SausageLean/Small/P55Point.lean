import SausageLean.Small.P55Node
import SausageLean.Small.P55Bracket
import SausageLean.Small.K4WeightInt

/-!
# `PointLowerPsi`: the `𝔑` point value of a corner from its node checks and cell weights

`thm:subcode-B`'s functional `𝔑` (pass-7c label; `PsiB`) at a corner `F` of a box, certified from
the node theorems of `Small/P55NodeDefs.lean` and lower ends of the cell integrals of three weights.

* `integral_wK4_five`: `∫_0^1 wK4 5 = 0` (`wPrim 5 1 = wPrim 5 0 = 0`; the single-point identity
  `𝔐({p}, 2) = 0` in the slice form).
* `PsiB_eq_bracket`: for a lifted 4-code, `𝔑 = Σ_i ∫_0^1 [(4/3) w S_i + w₂ A₂^{(i)} + w₃ A₃^{(i)}]`
  with `w = wK4 5`, `w₂ = wPsiB 5 2`, `w₃ = wPsiB 5 3` (`PsiB_eq_layers` with `wPsiB_zero`,
  `wPsiB_one`, `A₀ = 1`, `A₁ = 1 − S`).
* `PointLowerPsi`, `pointLowerPsi_of_nodeRuns`: the node runs of the four cells and the weights'
  lower ends give a lower end of `𝔑(F)` for the corner `F` built in any orthonormal 4-frame of
  `E 5`, in the form `K4Glue.pointLower_of_nodeRuns` gives `𝔐(F, 2)`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-- A product `f S` with `f` interval-integrable and `S` non-decreasing with `0 ≤ S ≤ 1` on the
interval is interval-integrable. -/
private theorem mul_S_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {f S : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hS : MonotoneOn S (Set.Icc a b))
    (hS0 : ∀ t ∈ Set.Icc a b, 0 ≤ S t) (hS1 : ∀ t ∈ Set.Icc a b, S t ≤ 1) :
    IntervalIntegrable (fun t => f t * S t) volume a b := by
  have hSi : IntervalIntegrable S volume a b := by
    apply MonotoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf hSi ⊢
  refine hf.mul_bdd (c := 1) hSi.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' := Set.Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hS0 t ht')]; exact hS1 t ht'

/-- `dens₄ · g` is interval-integrable for a measurable bounded `g` (`dens₄ ≤ 2/π`). -/
private theorem dens_mul_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s, |g s| ≤ C) {a b : ℝ} :
    IntervalIntegrable (fun t => sliceDens 4 t * g t) volume a b := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hp : 0 < 2 / π := by positivity
  refine (intervalIntegrable_const (c := 2 / π * C)).mono_fun
    ((measurable_sliceDens 4).mul hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  have hs0 : 0 ≤ √(1 - t ^ 2) := sqrt_nonneg _
  have hs1 : √(1 - t ^ 2) ≤ 1 := sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hp.le hC0), sliceDens_four, abs_mul,
    abs_of_nonneg (mul_nonneg hp.le hs0)]
  calc 2 / π * √(1 - t ^ 2) * |g t| ≤ 2 / π * 1 * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 hp.le) (hC t) (abs_nonneg _)
          (mul_nonneg hp.le zero_le_one)
    _ = 2 / π * C := by ring

/-- `∫_0^1 wK4 5 = 0`. -/
theorem integral_wK4_five : ∫ t in (0 : ℝ)..1, wK4 5 t = 0 := by
  rw [integral_wK4_eq (d := 5) (Or.inl rfl) le_rfl zero_le_one le_rfl]
  have hs2 : √2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h0 : wPrim 5 0 = 0 := by
    have : (0 : ℝ) ≤ √2 / 2 := by positivity
    simp [wPrim, hK4, hLow, qK4, this]
  have h1 : wPrim 5 1 = 0 := by
    have hn : ¬ (1 : ℝ) ≤ √2 / 2 := by rw [not_le]; linarith
    simp only [wPrim, hK4, hn, ↓reduceIte, hHigh, qK4, K_five]
    norm_num
    ring
  rw [h0, h1, sub_zero]

/-- The layer weights `wPsiB 5 m` are interval-integrable on every interval. -/
theorem intervalIntegrable_wPsiB (m : ℕ) (a b : ℝ) : IntervalIntegrable (wPsiB 5 m) volume a b := by
  obtain ⟨hMm, hMb, -⟩ := liftProf_slice_hyps 4 5 (measurable_profM 5)
    (fun _ h0 hπ => abs_profM_le h0 hπ) (fun _ hx => profM_of_le 5 hx)
  obtain ⟨hPm, hPb, -⟩ := liftProf_slice_hyps 4 5 (measurable_profP 5)
    (fun _ h0 hπ => abs_profP_le h0 hπ) (fun _ hx => profP_of_le 5 hx)
  set LM := liftProf 4 5 (profM 5)
  set LP := liftProf 4 5 (profP 5)
  set C := 2 + K 5 * √2 ^ 5
  rcases m with _ | _ | _ | _ | m
  · exact dens_mul_intervalIntegrable (g := fun t => -LM t) hMm.neg (C := C)
      (fun s => by rw [abs_neg]; exact hMb s)
  · exact dens_mul_intervalIntegrable (g := fun t => 4 / 3 * LM t) (hMm.const_mul _)
      (C := 4 / 3 * C) (fun s => by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
        exact mul_le_mul_of_nonneg_left (hMb s) (by norm_num))
  · exact dens_mul_intervalIntegrable (g := fun t => -(LM t + LP t) / 3)
      ((hMm.add hPm).neg.div_const _) (C := (C + C) / 3) (fun s => by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hMb s) (hPb s)))
          (by norm_num))
  · exact dens_mul_intervalIntegrable (g := fun t => LP t / 3) (hPm.div_const _) (C := C / 3)
      (fun s => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact div_le_div_of_nonneg_right (hPb s) (by norm_num))
  · exact dens_mul_intervalIntegrable (g := fun _ => 0) measurable_const (C := 0)
      (fun s => by simp)

/-- **`𝔑` of a lifted 4-code in the bracket basis.** -/
theorem PsiB_eq_bracket (J : E 4 →ₗᵢ[ℝ] E 5) (e : Fin 4 → E 4) (he : ∀ i, ‖e i‖ = 1)
    (hinj : Function.Injective e) :
    PsiB 5 (Finset.univ.image (J ∘ e)) =
      ∑ i, (4 / 3 * (∫ t in (0 : ℝ)..1, wK4 5 t * sliceS e i t) +
        (∫ t in (0 : ℝ)..1, wPsiB 5 2 t * layerA e i 2 t) +
        ∫ t in (0 : ℝ)..1, wPsiB 5 3 t * layerA e i 3 t) := by
  rw [PsiB_eq_layers (by norm_num) J e he hinj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_four]
  change (∫ t in (0 : ℝ)..1, wPsiB 5 0 t * layerA e i 0 t) +
      (∫ t in (0 : ℝ)..1, wPsiB 5 1 t * layerA e i 1 t) +
      (∫ t in (0 : ℝ)..1, wPsiB 5 2 t * layerA e i 2 t) +
      (∫ t in (0 : ℝ)..1, wPsiB 5 3 t * layerA e i 3 t) = _
  have e0 : ∫ t in (0 : ℝ)..1, wPsiB 5 0 t * layerA e i 0 t = 0 := by
    rw [intervalIntegral.integral_congr (g := wK4 5) fun t _ => by
      simp only [wPsiB_zero, layerA_zero (by norm_num) e he, mul_one]]
    exact integral_wK4_five
  have hw := intervalIntegrable_wK4 (d := 5) (by norm_num) 0 1
  have hS : IntervalIntegrable (fun t => wK4 5 t * sliceS e i t) volume 0 1 :=
    mul_S_intervalIntegrable zero_le_one hw
      ((sliceS_monotoneOn e he i).mono (Icc_subset_Icc (by norm_num) le_rfl))
      (fun t _ => sliceS_nonneg e i t) (fun t _ => sliceS_le_one e he i t)
  have e1 : ∫ t in (0 : ℝ)..1, wPsiB 5 1 t * layerA e i 1 t =
      4 / 3 * ∫ t in (0 : ℝ)..1, wK4 5 t * sliceS e i t := by
    rw [intervalIntegral.integral_congr (g := fun t => -(4 / 3) * wK4 5 t +
        4 / 3 * (wK4 5 t * sliceS e i t)) fun t _ => by
      simp only [wPsiB_one, layerA_one_eq_sliceS he]; ring,
      intervalIntegral.integral_add (hw.const_mul _) (hS.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_wK4_five]
    ring
  rw [e0, e1, zero_add]

/-- **`lowerOfPsi` is a lower end of `𝔑(F)`** (the hypothesis a point-value leaf's soundness
consumes). -/
def PointLowerPsi (p : ℕ) (F : Fin 4 → E 5) (cS c2 c3 : Four (List (Int × Int)))
    (Wp Wm W2p W2m W3p W3m : List (Int × Int)) : Prop :=
  ∀ L, lowerOfPsi p cS c2 c3 Wp Wm W2p W2m W3p W3m = some L →
    (L : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image F)

/-- **`PointLowerPsi` from the node runs**: if the evaluator is sound, the corner data pass
`gramInside`, every node of each of the four cells passes its node check on the grid `mus`, and the
weight lists are lower ends of `∫ max(w, 0)`, `∫ min(w, 0)` over the cells of `tauGrid p mus` for
`w = wK4 5` (`Wp`, `Wm`), `wPsiB 5 2` (`W2p`, `W2m`) and `wPsiB 5 3` (`W3p`, `W3m`), then
`lowerOfPsi` is a lower end of `𝔑(F)` for the corner `F` built in any orthonormal 4-frame of
`E 5`. -/
theorem pointLowerPsi_of_nodeRuns {p : ℕ}
    {ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool} (hev : RegionLayersSound p ev)
    (u : Fin 4 → E 5) (hu : Orthonormal ℝ u) {geo mus : List Int}
    {cS c2 c3 : Four (List (Int × Int))} {Wp Wm W2p W2m W3p W3m : List (Int × Int)}
    (hg : gramInsideL p geo = true)
    (h0 : nodeRunPsiL ev p geo 0 mus cS.v0 c2.v0 c3.v0 0 cS.v0.length = true)
    (h1 : nodeRunPsiL ev p geo 1 mus cS.v1 c2.v1 c3.v1 0 cS.v1.length = true)
    (h2 : nodeRunPsiL ev p geo 2 mus cS.v2 c2.v2 c3.v2 0 cS.v2.length = true)
    (h3 : nodeRunPsiL ev p geo 3 mus cS.v3 c2.v3 c3.v3 0 cS.v3.length = true)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wK4 5 t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wK4 5 t) 0)
    (hW2p : ∀ (a : ℕ) (c : Int × Int), W2p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wPsiB 5 2 t) 0)
    (hW2m : ∀ (a : ℕ) (c : Int × Int), W2m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wPsiB 5 2 t) 0)
    (hW3p : ∀ (a : ℕ) (c : Int × Int), W3p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wPsiB 5 3 t) 0)
    (hW3m : ∀ (a : ℕ) (c : Int × Int), W3m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wPsiB 5 3 t) 0) :
    ∀ C parts, decodeGeo geo = some (C, parts) →
      PointLowerPsi p (cornerOf p u C.X) cS c2 c3 Wp Wm W2p W2m W3p W3m := by
  intro C parts hdg L hL
  unfold lowerOfPsi at hL
  rcases ha : lowerOf p cS Wp Wm with _ | a <;>
    rcases hb : sumA p c2 W2p W2m with _ | b <;>
    rcases hc : sumA p c3 W3p W3m with _ | c <;>
    rw [ha, hb, hc] at hL <;> simp only [reduceCtorEq, Option.some.injEq] at hL
  subst hL
  have hgi : gramInside p C.X C.GF = true := by
    unfold gramInsideL at hg; rw [hdg] at hg; exact hg
  set e := cornerOf p (frame4 (le_refl 4)) C.X with he_def
  obtain ⟨he, hG⟩ := corner_std hgi
  -- the four runs, read as facts about every node
  have hrun : ∀ i : Fin 4, (mus.length = (cS.get i).length ∧ mus.length = (c2.get i).length ∧
      mus.length = (c3.get i).length) ∧ ∀ a < (cS.get i).length,
        nodeAtPsi ev p C.GF i mus (cS.get i) (c2.get i) (c3.get i) a = true := by
    intro i
    have hr : nodeRunPsi ev p C.GF i mus (cS.get i) (c2.get i) (c3.get i) 0
        (cS.get i).length = true := by
      fin_cases i
      · unfold nodeRunPsiL at h0; rw [hdg] at h0; exact h0
      · unfold nodeRunPsiL at h1; rw [hdg] at h1; exact h1
      · unfold nodeRunPsiL at h2; rw [hdg] at h2; exact h2
      · unfold nodeRunPsiL at h3; rw [hdg] at h3; exact h3
    obtain ⟨hl, h⟩ := (nodeRunPsi_iff 0 _).1 hr
    exact ⟨hl, fun a ha => by simpa using h a ha⟩
  have hnode : ∀ (i : Fin 4) (a : ℕ), a < mus.length → ∃ m xS x2 x3, mus[a]? = some m ∧
      (cS.get i)[a]? = some xS ∧ (c2.get i)[a]? = some x2 ∧ (c3.get i)[a]? = some x3 ∧
      (a = 0 → m = 0) ∧ (∀ m', mus[a + 1]? = some m' → m ≤ m') ∧
      nodeChkPsi ev p C.GF i m xS x2 x3 = true := fun i a ha =>
    nodeAtPsi_sound ((hrun i).2 a (by rw [← (hrun i).1.1]; exact ha))
  have hlen : 0 < mus.length := by
    rw [(hrun 0).1.1]; exact List.length_pos_iff.2 (lowerOf_ne_nil ha 0)
  -- the pair cosines: every cell's node 0
  have hIoo : ∀ i : Fin 4, ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro i
    obtain ⟨m, xS, x2, x3, -, -, -, -, -, -, hn⟩ := hnode i 0 hlen
    exact (nodeChkPsi_sound hev he hG hn).1
  have hinj : Function.Injective e := by
    refine injective_of_inner_lt he fun q => ?_
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (pairJ_ne_pairI q)
    rw [← hk]
    exact (hIoo (pairI q) k).2
  -- the grid
  have hm0 : ∀ (a : ℕ) (m : Int), mus[a]? = some m → 0 ≤ m := by
    intro a m hm
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨m', xS, x2, x3, hm', -, -, -, -, -, hn⟩ := hnode 0 a ha
    rw [hm] at hm'
    cases hm'
    exact (nodeChkPsi_sound hev he hG hn).2.1
  have hstep : ∀ (a : ℕ) (m m' : Int), mus[a]? = some m → mus[a + 1]? = some m' → m ≤ m' := by
    intro a m m' hm hm'
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨m'', xS, x2, x3, hm'', -, -, -, -, hs, -⟩ := hnode 0 a ha
    rw [hm] at hm''
    cases hm''
    exact hs m' hm'
  have hτ0 : tauGrid p mus 0 = 0 := by
    obtain ⟨m, xS, x2, x3, hm, -, -, -, hz, -, -⟩ := hnode 0 0 hlen
    rw [tauGrid, hm, hz rfl]
    simp [tauOf]
  have hτn : tauGrid p mus mus.length = 1 := by
    rw [tauGrid, List.getElem?_eq_none_iff.2 le_rfl]
  have hτ := tauGrid_monotone (p := p) hm0 hstep
  -- the node claims
  have hnodeAt : ∀ (i : Fin 4) (a : ℕ), a < mus.length → ∃ m xS x2 x3, mus[a]? = some m ∧
      (cS.get i)[a]? = some xS ∧ (c2.get i)[a]? = some x2 ∧ (c3.get i)[a]? = some x3 ∧
      ((xS.1 : ℝ) / 2 ^ p ≤ sliceS e i (tauGrid p mus a) ∧
        sliceS e i (tauGrid p mus a) ≤ (xS.2 : ℝ) / 2 ^ p) ∧
      ((x2.1 : ℝ) / 2 ^ p ≤ layerA e i 2 (tauGrid p mus a) ∧
        layerA e i 2 (tauGrid p mus a) ≤ (x2.2 : ℝ) / 2 ^ p) ∧
      ((x3.1 : ℝ) / 2 ^ p ≤ layerA e i 3 (tauGrid p mus a) ∧
        layerA e i 3 (tauGrid p mus a) ≤ (x3.2 : ℝ) / 2 ^ p) := by
    intro i a ha
    obtain ⟨m, xS, x2, x3, hm, hxS, hx2, hx3, -, -, hn⟩ := hnode i a ha
    have := nodeChkPsi_sound hev he hG hn
    rw [tauGrid, hm]
    exact ⟨m, xS, x2, x3, rfl, hxS, hx2, hx3, this.2.2⟩
  have hcS : ∀ (i : Fin 4) (a : ℕ) (x : Int × Int), (cS.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ sliceS e i (tauGrid p mus a) ∧
        sliceS e i (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, xS, x2, x3, -, hxS, -, -, hS, -, -⟩ :=
      hnodeAt i a (by rw [(hrun i).1.1]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hxS; cases hxS; exact hS
  have hc2 : ∀ (i : Fin 4) (a : ℕ) (x : Int × Int), (c2.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ layerA e i 2 (tauGrid p mus a) ∧
        layerA e i 2 (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, xS, x2, x3, -, -, hx2, -, -, h2', -⟩ :=
      hnodeAt i a (by rw [(hrun i).1.2.1]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hx2; cases hx2; exact h2'
  have hc3 : ∀ (i : Fin 4) (a : ℕ) (x : Int × Int), (c3.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ layerA e i 3 (tauGrid p mus a) ∧
        layerA e i 3 (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, xS, x2, x3, -, -, -, hx3, -, -, h3'⟩ :=
      hnodeAt i a (by rw [(hrun i).1.2.2]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hx3; cases hx3; exact h3'
  -- the three brackets
  have hI : Icc (tauGrid p mus 0) (tauGrid p mus mus.length) ⊆ Icc (-1) 1 := by
    rw [hτ0, hτn]; exact Icc_subset_Icc (by norm_num) le_rfl
  have hS := lowerOf_le ha (tauGrid p mus) hτ (wK4 5) (sliceS e) mus.length
    (fun i => ((hrun i).1.1).symm) (intervalIntegrable_wK4 (by norm_num) _ _)
    (fun i => (sliceS_monotoneOn e he i).mono hI) (fun i t _ => sliceS_nonneg e i t)
    (fun i t _ => sliceS_le_one e he i t) hcS hWp hWm
  have hA2 := sumA_le hb (tauGrid p mus) hτ (wPsiB 5 2) (fun i => layerA e i 2) mus.length
    (fun i => ((hrun i).1.2.1).symm) (intervalIntegrable_wPsiB 2 _ _)
    (fun i => (layerA_antitone he i 2).antitoneOn _) (fun i t _ => layerA_nonneg e i 2 t)
    (fun i t _ => layerA_le_one e i 2 t) hc2 hW2p hW2m
  have hA3 := sumA_le hc (tauGrid p mus) hτ (wPsiB 5 3) (fun i => layerA e i 3) mus.length
    (fun i => ((hrun i).1.2.2).symm) (intervalIntegrable_wPsiB 3 _ _)
    (fun i => (layerA_antitone he i 3).antitoneOn _) (fun i t _ => layerA_nonneg e i 3 t)
    (fun i t _ => layerA_le_one e i 3 t) hc3 hW3p hW3m
  rw [hτ0, hτn] at hS hA2 hA3
  rw [cornerOf_eq_comp hu p C.X, PsiB_eq_bracket (frameMap u hu) e he hinj,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the integer floor: `⌊4 a / 3⌋ ≤ 4 a / 3`
  have h2p := twoPow_cast_pos p
  have hf : ((fdiv (4 * a) 3 : Int) : ℝ) / 2 ^ p ≤ 4 / 3 * ((a : ℝ) / 2 ^ p) :=
    calc ((fdiv (4 * a) 3 : Int) : ℝ) / 2 ^ p ≤ ((4 * a : Int) : ℝ) / (3 : Int) / 2 ^ p :=
          div_le_div_of_nonneg_right (Sausage.Cert.fdiv_le (by norm_num)) h2p.le
      _ = 4 / 3 * ((a : ℝ) / 2 ^ p) := by push_cast; ring
  push_cast
  rw [add_div, add_div]
  linarith

end Sausage.Small.P55
