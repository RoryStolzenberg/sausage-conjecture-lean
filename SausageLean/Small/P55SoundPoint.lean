import SausageLean.Small.P55Check
import SausageLean.Small.P55Point
import SausageLean.Small.P55WeightFam
import SausageLean.Small.K4WeightSound

/-!
# The `𝔑` point value from node runs with per-node auxiliary data

`Small/P55Point.lean`'s `pointLowerPsi_of_nodeRuns` certifies the lower end `lowerOfPsi` of
`𝔑(F)` (`thm:subcode-B` `it:sb-four`) from node runs of ONE layer evaluator. Here
the evaluator is `ev : Aux → …`, applied at node `a` to the `a`-th entry of a shipped list `aux`
(`nodeRunPsiXL`), and every `ev x` meets `RegionLayersSound`. Then an evaluator consuming per-node
data (shipped `arccos` brackets, say) serves a leaf exactly as `regionLayers` does; the proof is
`pointLowerPsi_of_nodeRuns`'s with the node facts read through `ev x`.

* `nodeRunPsiX_iff`, `nodeRunPsiXL_append`: what a run says about each node, and how chunked runs
  join (for the generated glue).
* `nodeRunPsiXL_of_const`: a run of one evaluator (`nodeRunPsiL`) is a run of the constant family
  `fun _ : Unit => ev` with `aux` the list of `()`.
* `PsiWeights`: the six weight hypotheses, naming the dimension-5 weights `wK4 5`, `wPsiB 5 2`,
  `wPsiB 5 3` (so the weight lists a leaf ships are tied to `d = 5` by this hypothesis, not by the
  checker); `psiWeights_of`, `psiWeights_of_weightChk` build it from weight certificates.
* `pointLowerPsiX_of_nodeRuns`: `PointLowerPsi` for the corner in any orthonormal 4-frame of `E 5`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

section Runs

variable {Aux : Type} {ev : LayerEvX Aux} {p : ℕ} {G : Six DI} {i : Fin 4} {mus : List Int}
  {aux : List Aux} {cS c2 c3 : List (Int × Int)}

theorem nodeRunPsiX_iff (a k : ℕ) :
    nodeRunPsiX ev p G i mus aux cS c2 c3 a k = true ↔
      (mus.length = aux.length ∧ mus.length = cS.length ∧ mus.length = c2.length ∧
        mus.length = c3.length) ∧ ∀ b < k, nodeAtPsiX ev p G i mus aux cS c2 c3 (a + b) = true := by
  induction k generalizing a with
  | zero => simp [nodeRunPsiX, and_assoc]
  | succ k ih =>
    simp only [nodeRunPsiX, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hl, h⟩
      refine ⟨hl, fun j hj => ?_⟩
      rcases j with _ | j
      · simpa using h0
      · have := h j (by omega)
        rwa [show a + 1 + j = a + (j + 1) by omega] at this
    · rintro ⟨hl, h⟩
      refine ⟨by simpa using h 0 (by omega), hl, fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rw [show a + 1 + j = a + (j + 1) by omega]
      exact this

/-- Two runs of consecutive nodes make one. -/
theorem nodeRunPsiX_append {a k k' : ℕ} (h : nodeRunPsiX ev p G i mus aux cS c2 c3 a k = true)
    (h' : nodeRunPsiX ev p G i mus aux cS c2 c3 (a + k) k' = true) :
    nodeRunPsiX ev p G i mus aux cS c2 c3 a (k + k') = true := by
  rw [nodeRunPsiX_iff] at h h' ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  by_cases hjk : j < k
  · exact h.2 j hjk
  · have := h'.2 (j - k) (by omega)
    rwa [show a + k + (j - k) = a + j by omega] at this

/-- `nodeRunPsiX_append` on the flat corner data, for the generated glue. The indices are separate
variables with their sums as hypotheses (`rfl` on numerals), so that elaborating a chain of appends
unifies numerals only and never unfolds a node check. -/
theorem nodeRunPsiXL_append {geo : List Int} {a k b k' c : ℕ}
    (h : nodeRunPsiXL ev p geo i mus aux cS c2 c3 a k = true)
    (h' : nodeRunPsiXL ev p geo i mus aux cS c2 c3 b k' = true) (hb : a + k = b)
    (hc : k + k' = c) : nodeRunPsiXL ev p geo i mus aux cS c2 c3 a c = true := by
  subst hb hc
  unfold nodeRunPsiXL at h h' ⊢
  split at h
  · rename_i C parts hC
    rw [hC] at h'
    exact nodeRunPsiX_append h h'
  · cases h

theorem nodeAtPsiX_sound {a : ℕ} (h : nodeAtPsiX ev p G i mus aux cS c2 c3 a = true) :
    ∃ x, aux[a]? = some x ∧ nodeAtPsi (ev x) p G i mus cS c2 c3 a = true := by
  unfold nodeAtPsiX at h
  rcases hx : aux[a]? with _ | x <;> rw [hx] at h
  · cases h
  · exact ⟨x, rfl, h⟩

end Runs

/-- **A run of one evaluator is a run of the constant family** with `aux = [(), …, ()]`. -/
theorem nodeRunPsiXL_of_const {ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool}
    {p : ℕ} {geo mus : List Int} {i : Fin 4} {cS c2 c3 : List (Int × Int)} {a k : ℕ}
    (h : nodeRunPsiL ev p geo i mus cS c2 c3 a k = true) :
    nodeRunPsiXL (fun _ : Unit => ev) p geo i mus (List.replicate mus.length ()) cS c2 c3 a k =
      true := by
  unfold nodeRunPsiL at h
  unfold nodeRunPsiXL
  split at h
  · rename_i C parts hC
    rw [hC]
    dsimp only
    rw [nodeRunPsi_iff] at h
    rw [nodeRunPsiX_iff]
    refine ⟨⟨by simp, h.1⟩, fun b hb => ?_⟩
    have hn := h.2 b hb
    obtain ⟨m, -, -, -, hm, -⟩ := nodeAtPsi_sound hn
    have hlt := (List.getElem?_eq_some_iff.1 hm).1
    unfold nodeAtPsiX
    rw [List.getElem?_replicate_of_lt hlt]
    exact hn
  · cases h

/-- **The six weight hypotheses of a point-value leaf** on the grid `mus`: the lists are lower ends
of `∫ max(w, 0)`, `∫ min(w, 0)` over the cells of `tauGrid p mus` for `w = wK4 5` (`Wp`, `Wm`),
`wPsiB 5 2` (`W2p`, `W2m`) and `wPsiB 5 3` (`W3p`, `W3m`). -/
def PsiWeights (p : ℕ) (mus : List Int) (Wp Wm W2p W2m W3p W3m : List (Int × Int)) : Prop :=
  (∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wK4 5 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wK4 5 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), W2p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wPsiB 5 2 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), W2m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wPsiB 5 2 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), W3p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wPsiB 5 3 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), W3m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wPsiB 5 3 t) 0)

/-- `PsiWeights` from the `wK4 5` cell weights and the two family certificates (`w2Fam`,
`w3Fam`). -/
theorem psiWeights_of {p sl : ℕ} {mus plans2 plans3 : List Int}
    {Wp Wm W2p W2m W3p W3m : List (Int × Int)}
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wK4 5 t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wK4 5 t) 0)
    (h2 : famWeightChk p (w2Fam p sl) mus plans2 W2p W2m = true)
    (h3 : famWeightChk p (w3Fam p sl) mus plans3 W3p W3m = true) :
    PsiWeights p mus Wp Wm W2p W2m W3p W3m :=
  ⟨hWp, hWm, (w2_hW h2).1, (w2_hW h2).2, (w3_hW h3).1, (w3_hW h3).2⟩

/-- `tauGrid` on a node list is the grid `weightChk_sound` takes. -/
private theorem tauGrid_nodes (p : ℕ) (mus : List Int) :
    (∀ (a : ℕ) (ha : a < mus.length),
      tauGrid p mus a = ((mus[a] : Int) : ℝ) / 2 ^ p / √(1 + (((mus[a] : Int) : ℝ) / 2 ^ p) ^ 2)) ∧
    tauGrid p mus mus.length = 1 := by
  refine ⟨fun a ha => ?_, ?_⟩
  · simp [tauGrid, tauOf, List.getElem?_eq_getElem ha]
  · simp [tauGrid]

/-- `PsiWeights` from a `wK4 5` certificate on the grid itself (`weightChk`, the `k = 4` checker
at `d = 5`) and the two family certificates. -/
theorem psiWeights_of_weightChk {p sl sl' : ℕ} {mus plans plans2 plans3 : List Int}
    {Wp Wm W2p W2m W3p W3m : List (Int × Int)} (h : weightChk p sl 5 mus plans Wp Wm = true)
    (h2 : famWeightChk p (w2Fam p sl') mus plans2 W2p W2m = true)
    (h3 : famWeightChk p (w3Fam p sl') mus plans3 W3p W3m = true) :
    PsiWeights p mus Wp Wm W2p W2m W3p W3m :=
  psiWeights_of (weightChk_hWp h _ (tauGrid_nodes p mus).1 (tauGrid_nodes p mus).2)
    (weightChk_hWm h _ (tauGrid_nodes p mus).1 (tauGrid_nodes p mus).2) h2 h3

/-- **`PointLowerPsi` from node runs with per-node auxiliary data**: every `ev x` is a sound layer
evaluator, the corner data pass `gramInside`, every node of each of the four cells passes its node
check on the grid `mus` with its auxiliary entry, and the weights meet `PsiWeights`; then
`lowerOfPsi` is a lower end of `𝔑(F)` for the corner `F` built in any orthonormal 4-frame of
`E 5`. -/
theorem pointLowerPsiX_of_nodeRuns {p : ℕ} {Aux : Type} {ev : LayerEvX Aux}
    (hev : ∀ x, RegionLayersSound p (ev x)) (u : Fin 4 → E 5) (hu : Orthonormal ℝ u)
    {geo mus : List Int} {aux0 aux1 aux2 aux3 : List Aux} {cS c2 c3 : Four (List (Int × Int))}
    {Wp Wm W2p W2m W3p W3m : List (Int × Int)} (hg : gramInsideL p geo = true)
    (h0 : nodeRunPsiXL ev p geo 0 mus aux0 cS.v0 c2.v0 c3.v0 0 mus.length = true)
    (h1 : nodeRunPsiXL ev p geo 1 mus aux1 cS.v1 c2.v1 c3.v1 0 mus.length = true)
    (h2 : nodeRunPsiXL ev p geo 2 mus aux2 cS.v2 c2.v2 c3.v2 0 mus.length = true)
    (h3 : nodeRunPsiXL ev p geo 3 mus aux3 cS.v3 c2.v3 c3.v3 0 mus.length = true)
    (hW : PsiWeights p mus Wp Wm W2p W2m W3p W3m) :
    ∀ C parts, decodeGeo geo = some (C, parts) →
      PointLowerPsi p (cornerOf p u C.X) cS c2 c3 Wp Wm W2p W2m W3p W3m := by
  obtain ⟨hWp, hWm, hW2p, hW2m, hW3p, hW3m⟩ := hW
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
  set aux : Four (List Aux) := ⟨aux0, aux1, aux2, aux3⟩
  -- the four runs, read as facts about every node
  have hrun : ∀ i : Fin 4, (mus.length = (aux.get i).length ∧ mus.length = (cS.get i).length ∧
      mus.length = (c2.get i).length ∧ mus.length = (c3.get i).length) ∧ ∀ a < mus.length,
        nodeAtPsiX ev p C.GF i mus (aux.get i) (cS.get i) (c2.get i) (c3.get i) a = true := by
    intro i
    have hr : nodeRunPsiX ev p C.GF i mus (aux.get i) (cS.get i) (c2.get i) (c3.get i) 0
        mus.length = true := by
      fin_cases i
      · unfold nodeRunPsiXL at h0; rw [hdg] at h0; exact h0
      · unfold nodeRunPsiXL at h1; rw [hdg] at h1; exact h1
      · unfold nodeRunPsiXL at h2; rw [hdg] at h2; exact h2
      · unfold nodeRunPsiXL at h3; rw [hdg] at h3; exact h3
    obtain ⟨hl, h⟩ := (nodeRunPsiX_iff 0 _).1 hr
    exact ⟨hl, fun a ha => by simpa using h a ha⟩
  have hnode : ∀ (i : Fin 4) (a : ℕ), a < mus.length → ∃ x m xS x2 x3, mus[a]? = some m ∧
      (cS.get i)[a]? = some xS ∧ (c2.get i)[a]? = some x2 ∧ (c3.get i)[a]? = some x3 ∧
      (a = 0 → m = 0) ∧ (∀ m', mus[a + 1]? = some m' → m ≤ m') ∧
      nodeChkPsi (ev x) p C.GF i m xS x2 x3 = true := fun i a ha => by
    obtain ⟨x, -, hx⟩ := nodeAtPsiX_sound ((hrun i).2 a ha)
    exact ⟨x, nodeAtPsi_sound hx⟩
  have hlen : 0 < mus.length := by
    rw [(hrun 0).1.2.1]; exact List.length_pos_iff.2 (lowerOf_ne_nil ha 0)
  -- the pair cosines: every cell's node 0
  have hIoo : ∀ i : Fin 4, ∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1 := by
    intro i
    obtain ⟨x, m, xS, x2, x3, -, -, -, -, -, -, hn⟩ := hnode i 0 hlen
    exact (nodeChkPsi_sound (hev x) he hG hn).1
  have hinj : Function.Injective e := by
    refine injective_of_inner_lt he fun q => ?_
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (pairJ_ne_pairI q)
    rw [← hk]
    exact (hIoo (pairI q) k).2
  -- the grid
  have hm0 : ∀ (a : ℕ) (m : Int), mus[a]? = some m → 0 ≤ m := by
    intro a m hm
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨x, m', xS, x2, x3, hm', -, -, -, -, -, hn⟩ := hnode 0 a ha
    rw [hm] at hm'
    cases hm'
    exact (nodeChkPsi_sound (hev x) he hG hn).2.1
  have hstep : ∀ (a : ℕ) (m m' : Int), mus[a]? = some m → mus[a + 1]? = some m' → m ≤ m' := by
    intro a m m' hm hm'
    have ha := (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨x, m'', xS, x2, x3, hm'', -, -, -, -, hs, -⟩ := hnode 0 a ha
    rw [hm] at hm''
    cases hm''
    exact hs m' hm'
  have hτ0 : tauGrid p mus 0 = 0 := by
    obtain ⟨x, m, xS, x2, x3, hm, -, -, -, hz, -, -⟩ := hnode 0 0 hlen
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
    obtain ⟨x, m, xS, x2, x3, hm, hxS, hx2, hx3, -, -, hn⟩ := hnode i a ha
    have := nodeChkPsi_sound (hev x) he hG hn
    rw [tauGrid, hm]
    exact ⟨m, xS, x2, x3, rfl, hxS, hx2, hx3, this.2.2⟩
  have hcS : ∀ (i : Fin 4) (a : ℕ) (x : Int × Int), (cS.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ sliceS e i (tauGrid p mus a) ∧
        sliceS e i (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, xS, x2, x3, -, hxS, -, -, hS, -, -⟩ :=
      hnodeAt i a (by rw [(hrun i).1.2.1]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hxS; cases hxS; exact hS
  have hc2 : ∀ (i : Fin 4) (a : ℕ) (x : Int × Int), (c2.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ layerA e i 2 (tauGrid p mus a) ∧
        layerA e i 2 (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, xS, x2, x3, -, -, hx2, -, -, h2', -⟩ :=
      hnodeAt i a (by rw [(hrun i).1.2.2.1]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hx2; cases hx2; exact h2'
  have hc3 : ∀ (i : Fin 4) (a : ℕ) (x : Int × Int), (c3.get i)[a]? = some x →
      (x.1 : ℝ) / 2 ^ p ≤ layerA e i 3 (tauGrid p mus a) ∧
        layerA e i 3 (tauGrid p mus a) ≤ (x.2 : ℝ) / 2 ^ p := by
    intro i a x hx
    obtain ⟨m, xS, x2, x3, -, -, -, hx3, -, -, h3'⟩ :=
      hnodeAt i a (by rw [(hrun i).1.2.2.2]; exact (List.getElem?_eq_some_iff.1 hx).1)
    rw [hx] at hx3; cases hx3; exact h3'
  -- the three brackets
  have hI : Icc (tauGrid p mus 0) (tauGrid p mus mus.length) ⊆ Icc (-1) 1 := by
    rw [hτ0, hτn]; exact Icc_subset_Icc (by norm_num) le_rfl
  have hS := lowerOf_le ha (tauGrid p mus) hτ (wK4 5) (sliceS e) mus.length
    (fun i => ((hrun i).1.2.1).symm) (intervalIntegrable_wK4 (by norm_num) _ _)
    (fun i => (sliceS_monotoneOn e he i).mono hI) (fun i t _ => sliceS_nonneg e i t)
    (fun i t _ => sliceS_le_one e he i t) hcS hWp hWm
  have hA2 := sumA_le hb (tauGrid p mus) hτ (wPsiB 5 2) (fun i => layerA e i 2) mus.length
    (fun i => ((hrun i).1.2.2.1).symm) (intervalIntegrable_wPsiB 2 _ _)
    (fun i => (layerA_antitone he i 2).antitoneOn _) (fun i t _ => layerA_nonneg e i 2 t)
    (fun i t _ => layerA_le_one e i 2 t) hc2 hW2p hW2m
  have hA3 := sumA_le hc (tauGrid p mus) hτ (wPsiB 5 3) (fun i => layerA e i 3) mus.length
    (fun i => ((hrun i).1.2.2.2).symm) (intervalIntegrable_wPsiB 3 _ _)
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
