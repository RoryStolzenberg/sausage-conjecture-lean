import SausageLean.Small.P55SoundPoint
import SausageLean.Small.P55SoundCorner
import SausageLean.Small.P55LamTable
import SausageLean.Small.P55XiWeightFam

/-!
# The `(5,5)` box tree: soundness of the two leaves and the root assembly

What `Small/P55Check.lean`'s leaf checks mean, and how a passing tree gives `P55Root`, the shape of
the certificate's root theorem (`Small/P55Defs.lean`).

**Hypotheses.** Five statements enter as hypotheses of the theorems below; each is proved:
* `LayerBoxPsi gminP55 c` and `XiBox`: `lem:layer-box` `it:lb-table`, `it:lb-box`, the first
  variation of the layers (`layerBoxPsi_holds`, `xiBox_holds`);
* `TableValid gminP55 c`: the shipped rate table `c = tableFun p tab` is a rate floor at the
  angle floor `gminP55` (the table certificate `tableValid_tab`);
* `Region3`: `lem:region3` at `d = 5`, the region rule
  `𝔑(E) ≥ Σ_m Ξ(E ∖ e_m) − ½ Σ_q λ(γ_q)`, the case `d = 5` of `PsiB_ge_rule3`;
* `Rate3Sound p rchk`: a passing 3-code rate check `rchk` gives a lower end of `R^Ξ_q` on its Gram
  box (`rate3Sound_rate3Chk` for the shipped checker `rate3Chk`).
`P55Root` takes the first two; `p55Root_of_floor` takes the other three.

* `pv55ChkL_sound`: a point-value leaf gives `tau/2^p ≤ 𝔑(E)` on its box, from `LayerBoxPsi`,
  `TableValid`, the node runs (`pointLowerPsiX_of_nodeRuns`) and the weights (`PsiWeights`).
* `rl55ChkL_sound`: a region leaf gives the same from `Region3`, `XiBox`, `Rate3Sound`, the `λ`
  table (`lamTable_sound`), the `Ξ` node runs (`pointLowerXi_of_nodeRuns`) and the weights
  (`XiWeights`).
* `boxFloor_of_cover`, `psiB_floor_of_tree`: the `k = 4` cover walk, SYMM and EMPTY leaves and
  canonical labelling (`Small/K4Sound.lean`) with the floor `tau/2^p ≤ 𝔑`.
* `p55Root_of_floor`: `P55Root p lo hi tau` from a tree on the root box `[lo, hi]^6`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## The hypotheses and the floor -/

/-- **`lem:region3` at `d = 5`**, the hypothesis of the region leaf and the root (the case
`d = 5` of `PsiB_ge_rule3`): for a unit 4-code `e` of distinct points,
`Σ_m Ξ(e ∘ m.succAbove) − ½ Σ_q λ(γ_q) ≤ 𝔑(e)`. -/
def Region3 : Prop :=
  ∀ e : Fin 4 → E 5, (∀ i, ‖e i‖ = 1) → Function.Injective e →
    ∑ m : Fin 4, Xi2 5 (Finset.univ.image (e ∘ m.succAbove)) -
        1 / 2 * ∑ q : Fin 6, Lam 5 (angle (e (pairI q)) (e (pairJ q))) ≤
      PsiB 5 (Finset.univ.image e)

/-- **A 3-code rate checker is sound** (`eq:layer-rate`, the rate `R^Ξ` of `lem:layer-var`
`it:lv-rate`): a passing check of the claim `r` on pair `q` and the Gram box `G`
gives `r/2^p ≤ R^Ξ_q(X)` at every unit (H3) 3-code `X` of `E 5` whose Gram cosines lie in `G`. -/
def Rate3Sound (p : ℕ) (rchk : RateChk3) : Prop :=
  ∀ (G : Tri (Int × Int)) (q : Fin 3) (r : Int) (cert : List Int), rchk G q r cert = true →
    ∀ X : Fin 3 → E 5, (∀ i, ‖X i‖ = 1) → GP3 X →
      (∀ k : Fin 3, ((G.get k).1 : ℝ) / 2 ^ p ≤ ⟪X (tri1 k), X (tri2 k)⟫ ∧
        ⟪X (tri1 k), X (tri2 k)⟫ ≤ ((G.get k).2 : ℝ) / 2 ^ p) →
      (r : ℝ) / 2 ^ p ≤ rateXi X q

/-- **The floor on a box**: every canonically labelled unit 4-tuple of `E 5` whose angles lie in
the box has `𝔑 ≥ tau/2^p`. -/
def BoxFloor (p : ℕ) (tau : Int) (box : List Int) : Prop :=
  ∀ B, Box.ofList box = some B → ∀ e : Fin 4 → E 5, (∀ i, ‖e i‖ = 1) →
    InBox p B (angles e) → Canonical (angles e) → (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image e)

/-- The four weight hypotheses of a region leaf on the grid `mus`, naming `wXi 5 1`, `wXi 5 2`. -/
def XiWeights (p : ℕ) (mus : List Int) (W1p W1m W2p W2m : List (Int × Int)) : Prop :=
  (∀ (a : ℕ) (c : Int × Int), W1p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wXi 5 1 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), W1m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wXi 5 1 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), W2p[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), max (wXi 5 2 t) 0) ∧
    (∀ (a : ℕ) (c : Int × Int), W2m[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in tauGrid p mus a..tauGrid p mus (a + 1), min (wXi 5 2 t) 0)

/-- `XiWeights` from the two family certificates (`xi1Fam`, `xi2Fam`). -/
theorem xiWeights_of {p : ℕ} {mus plans1 plans2 : List Int} {W1p W1m W2p W2m : List (Int × Int)}
    (h1 : famWeightChk p (xi1Fam p) mus plans1 W1p W1m = true)
    (h2 : famWeightChk p (xi2Fam p) mus plans2 W2p W2m = true) :
    XiWeights p mus W1p W1m W2p W2m :=
  ⟨(xi1_hW h1).1, (xi1_hW h1).2, (xi2_hW h2).1, (xi2_hW h2).2⟩

/-! ## Facts about unit tuples -/

/-- The angle of unit vectors is the `arccos` of their inner product. -/
theorem angle_eq_arccos {a b : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    angle a b = Real.arccos ⟪a, b⟫ := by
  rw [angle, ha, hb, mul_one, div_one]

/-- A Gram domination at every pair of a 4-tuple, read at every `i < j`. -/
theorem inner_le_of_pairs {e f : Fin 4 → E 5}
    (h : ∀ q, ⟪e (pairI q), e (pairJ q)⟫ ≤ ⟪f (pairI q), f (pairJ q)⟫) :
    ∀ i j, i < j → ⟪e i, e j⟫ ≤ ⟪f i, f j⟫ := by
  intro i j hij
  obtain ⟨q, rfl, rfl⟩ := pair_exists i j hij
  exact h q

/-! ## The point-value leaf -/

/-- **A point-value leaf on decoded data**: from `lem:layer-box` `it:lb-table` for the shipped
table, its validity, the corner's realisability and its `𝔑` lower end, every unit 4-tuple of the
box has `𝔑 ≥ tau/2^p`. -/
theorem pv55Chk_sound {p : ℕ} {tab : List Int}
    (hD : LayerBoxPsi gminP55 (tableFun p tab)) (hT : TableValid gminP55 (tableFun p tab))
    {B : Box} {C : Corner} {parts : Six (List Int)} {cS c2 c3 : Four (List (Int × Int))}
    {Wp Wm W2p W2m W3p W3m : List (Int × Int)} {tau : Int}
    (hg : gramInside p C.X C.GF = true)
    (hpt : PointLowerPsi p (cornerOf p (frame4 (by norm_num : 4 ≤ 5)) C.X) cS c2 c3
      Wp Wm W2p W2m W3p W3m)
    (hb : pv55Chk p tab B C parts cS c2 c3 Wp Wm W2p W2m W3p W3m tau = true)
    (e : Fin 4 → E 5) (he : ∀ i, ‖e i‖ = 1) (hbox : InBox p B (angles e)) :
    (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image e) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hu := orthonormal_frame4 (by norm_num : 4 ≤ 5)
  set F := cornerOf p (frame4 (by norm_num : 4 ≤ 5)) C.X with hF_def
  -- the corner: unit, Gram cosines inside `GF`
  unfold gramInside at hg
  rcases hG : gramOfVecs p C.X with _ | G
  · rw [hG] at hg; cases hg
  rw [hG, Six.all2_iff] at hg
  obtain ⟨hFu, hFG⟩ := mem_gramOfVecs (u := frame4 (by norm_num : 4 ≤ 5)) hu hG
  have hcF : ∀ q, Mem p (C.GF.get q) ⟪F (pairI q), F (pairJ q)⟫ := by
    intro q
    have hq := hg q
    simp only [Bool.and_eq_true, ile_iff] at hq
    exact ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hq.1) h2p.le) (hFG q).1,
      (hFG q).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hq.2) h2p.le)⟩
  -- the leaf check
  unfold pv55Chk at hb
  rcases hlow : lowerOfPsi p cS c2 c3 Wp Wm W2p W2m W3p W3m with _ | L
  · rw [hlow] at hb; cases hb
  rcases hch : chargeAll p tab C.a B.hi with _ | Ch
  · rw [hlow, hch] at hb; cases hb
  rw [hlow, hch] at hb
  dsimp only at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨-, hcorner⟩, hang⟩, hgm⟩, hh3⟩, hfl⟩ := hb
  rw [ile_iff] at hfl
  obtain ⟨hlt1, hdom⟩ := cornerChk_sound hcorner hcF
  -- domination, distinctness, (H3), the angle floor
  have heF : ∀ q, ⟪e (pairI q), e (pairJ q)⟫ ≤ ⟪F (pairI q), F (pairJ q)⟫ := by
    intro q
    rw [inner_eq_cos_angles he]
    exact hdom q _ (hbox q).1 (angle_le_pi _ _)
  have hinj : Function.Injective e :=
    injective_of_inner_lt he fun q => (heF q).trans_lt (hlt1 q)
  have hGP : GP3 F := h3Chk_sound hu hh3
  have hgmin : ∀ i j, i ≠ j → gminP55 ≤ angle (F i) (F j) := by
    have hq : ∀ q, gminP55 ≤ angle (F (pairI q)) (F (pairJ q)) := fun q =>
      gminP55_le_angle (hFu _) (hFu _) (gminChk_sound hu hFu hgm q)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨q, rfl, rfl⟩ := pair_exists i j h
      exact hq q
    · obtain ⟨q, hi, hj⟩ := pair_exists j i h
      rw [angle_comm, ← hi, ← hj]
      exact hq q
  have hD' := hD (measurable_tableFun p tab) (bddBelow_tableFun p tab) hT e F he hFu hinj hGP
    hgmin (inner_le_of_pairs heF)
  -- the charge
  obtain ⟨y, hy, rfl⟩ := chargeAll_sound hch
  have hang' := angLBChk_sound hang hcF
  have hcharge : ∀ q : Fin 6, ∫ γ in angle (F (pairI q)) (F (pairJ q))..angle (e (pairI q))
      (e (pairJ q)), max 0 (-tableFun p tab γ) ≤ (y q : ℝ) / 2 ^ p := by
    intro q
    refine tabCharge_sound (hy q) ?_ ?_ (hbox q).2
    · rw [angle_eq_arccos (hFu _) (hFu _)]; exact (hang' q).2
    · rw [angle_eq_arccos (hFu _) (hFu _), angle_eq_arccos (he _) (he _)]
      exact Real.arccos_le_arccos (heF q)
  have hsum : ∑ q : Fin 6, ∫ γ in angle (F (pairI q)) (F (pairJ q))..angle (e (pairI q))
      (e (pairJ q)), max 0 (-tableFun p tab γ) ≤
        ((y 0 + y 1 + y 2 + y 3 + y 4 + y 5 : Int) : ℝ) / 2 ^ p := by
    refine (Finset.sum_le_sum fun q _ => hcharge q).trans (le_of_eq ?_)
    rw [Fin.sum_univ_six]
    push_cast
    ring
  -- the point value and the comparison
  have hpt' := hpt L hlow
  have hfl' : (tau : ℝ) / 2 ^ p + ((y 0 + y 1 + y 2 + y 3 + y 4 + y 5 : Int) : ℝ) / 2 ^ p ≤
      (L : ℝ) / 2 ^ p := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hfl) h2p.le
  linarith

/-- **A point-value leaf on flat data** (the form the generated leaf theorems state): the node
runs with per-node auxiliary data, the evaluator family's soundness and the weights discharge the
`𝔑` lower end, and the box's canonical unit 4-tuples have `𝔑 ≥ tau/2^p`. -/
theorem pv55ChkL_sound {p : ℕ} {Aux : Type} {ev : LayerEvX Aux}
    (hev : ∀ x, RegionLayersSound p (ev x)) {tab box geo mus : List Int}
    {aux0 aux1 aux2 aux3 : List Aux} {cS c2 c3 : Four (List (Int × Int))}
    {Wp Wm W2p W2m W3p W3m : List (Int × Int)} {tau : Int}
    (hD : LayerBoxPsi gminP55 (tableFun p tab)) (hT : TableValid gminP55 (tableFun p tab))
    (hW : PsiWeights p mus Wp Wm W2p W2m W3p W3m)
    (hb : pv55ChkL p tab box geo cS c2 c3 Wp Wm W2p W2m W3p W3m tau = true)
    (hg : gramInsideL p geo = true)
    (h0 : nodeRunPsiXL ev p geo 0 mus aux0 cS.v0 c2.v0 c3.v0 0 mus.length = true)
    (h1 : nodeRunPsiXL ev p geo 1 mus aux1 cS.v1 c2.v1 c3.v1 0 mus.length = true)
    (h2 : nodeRunPsiXL ev p geo 2 mus aux2 cS.v2 c2.v2 c3.v2 0 mus.length = true)
    (h3 : nodeRunPsiXL ev p geo 3 mus aux3 cS.v3 c2.v3 c3.v3 0 mus.length = true) :
    BoxFloor p tau box := by
  intro B hB e he hbox _
  unfold pv55ChkL at hb
  rcases hdg : decodeGeo geo with _ | ⟨C, parts⟩
  · rw [hdg] at hb; rw [hB] at hb; cases hb
  rw [hdg, hB] at hb
  have hgi : gramInside p C.X C.GF = true := by
    unfold gramInsideL at hg; rw [hdg] at hg; exact hg
  exact pv55Chk_sound hD hT hgi
    (pointLowerPsiX_of_nodeRuns hev _ (orthonormal_frame4 _) hg h0 h1 h2 h3 hW C parts hdg)
    hb e he hbox

/-! ## The region leaf -/

/-- **One pair of a triple's corner** (`triPairOk`): the corner's cosine `c` is below `1`,
dominates every angle `γ ≥ lo`, has angle at least `a`, and the rate claim passes. -/
theorem triPairOk_sound {p : ℕ} {rchk : RateChk3} {G : Tri (Int × Int)} {q : Fin 3} {lo : Int}
    {g : DI} {a r : Int} {cert : List Int} (h : triPairOk p rchk G q lo g a r cert = true)
    {c : ℝ} (hc : Mem p g c) :
    c < 1 ∧ (∀ γ : ℝ, (lo : ℝ) / 2 ^ p ≤ γ → γ ≤ π → Real.cos γ ≤ c) ∧
      (0 ≤ (a : ℝ) / 2 ^ p ∧ (a : ℝ) / 2 ^ p ≤ Real.arccos c) ∧ rchk G q r cert = true := by
  unfold triPairOk at h
  simp only [Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨⟨⟨⟨hlo, hhi⟩, ha0⟩, hapi⟩, hcos⟩, hr⟩ := h
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨?_, fun γ hγ hπ => ?_, ?_, hr⟩
  · have h2 : (g.hi : ℝ) ≤ ((isub (twoPow p) 1 : Int) : ℝ) := by exact_mod_cast hhi
    rw [isub_eq, Int.cast_sub, twoPow_cast, Int.cast_one] at h2
    calc c ≤ (g.hi : ℝ) / 2 ^ p := hc.2
      _ ≤ (2 ^ p - 1) / 2 ^ p := div_le_div_of_nonneg_right h2 h2p.le
      _ < 1 := by rw [div_lt_one h2p]; linarith
  · calc Real.cos γ ≤ (cosUp p lo : ℝ) / 2 ^ p := cos_le_cosUp hγ hπ
      _ ≤ (g.lo : ℝ) / 2 ^ p := div_le_div_of_nonneg_right (by exact_mod_cast hlo) h2p.le
      _ ≤ c := hc.1
  · have ha0' : 0 ≤ (a : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast ha0) h2p.le
    have hapi' : (a : ℝ) / 2 ^ p ≤ π :=
      (div_le_div_of_nonneg_right (show (a : ℝ) ≤ ((piI p).lo : ℝ) by exact_mod_cast hapi)
        h2p.le).trans (mem_piI p).1
    refine ⟨ha0', ?_⟩
    have hle : c ≤ Real.cos ((a : ℝ) / 2 ^ p) :=
      hc.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcos) h2p.le).trans
        (mem_cosPtD p _).1)
    calc (a : ℝ) / 2 ^ p = Real.arccos (Real.cos ((a : ℝ) / 2 ^ p)) :=
          (Real.arccos_cos ha0' hapi').symm
      _ ≤ Real.arccos c := Real.arccos_le_arccos hle

/-- `triOk`, read pair by pair. -/
theorem triOk_get {p : ℕ} {rchk : RateChk3} {B : Box} {m : Fin 4} {C : Corner3} {a r : Tri Int}
    {rc : Tri (List Int)} (h : triOk p rchk B m C a r rc = true) :
    h3Chk3 C.X = true ∧ ∀ q, triPairOk p rchk (triBox p B m C.GF) q (B.lo.get (triPair m q))
      (C.GF.get q) (a.get q) (r.get q) (rc.get q) = true := by
  unfold triOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨h3, fun q => ?_⟩
  fin_cases q
  exacts [h0, h1, h2]

/-- The lower end of the Gram box `triBox` is `cosDn` of the box's upper angle. -/
theorem triBox_get (p : ℕ) (B : Box) (m : Fin 4) (GF : Tri DI) (q : Fin 3) :
    (triBox p B m GF).get q = (cosDn p (B.hi.get (triPair m q)), (GF.get q).hi) := by
  fin_cases q <;> rfl

/-- **One triple of a region leaf**: for a unit 4-tuple `e` of the box with distinct points, the
triple's `Ξ` lower end minus its charge is a lower end of `Ξ(e ∘ m.succAbove)` (`XiBox` along the
path from the corner, the rate claims by `Rate3Sound`). -/
theorem tri_bound {p : ℕ} {rchk : RateChk3} (hX : XiBox) (hrate : Rate3Sound p rchk) {B : Box}
    {m : Fin 4} {C : Corner3} {a r : Tri Int} {rc : Tri (List Int)}
    {c1 c2 : Tri (List (Int × Int))} {W1p W1m W2p W2m : List (Int × Int)} {L : Int}
    (hg : gramInside3 p C.X C.GF = true)
    (hpt : PointLowerXi p (cornerOf3 p (frame3 (by norm_num : 3 ≤ 5)) C.X) c1 c2 W1p W1m W2p W2m)
    (hL : lowerOfXi p c1 c2 W1p W1m W2p W2m = some L) (hok : triOk p rchk B m C a r rc = true)
    (e : Fin 4 → E 5) (he : ∀ i, ‖e i‖ = 1) (hbox : InBox p B (angles e))
    (hinj : Function.Injective e) :
    (L : ℝ) / 2 ^ p - (triCharge B m a r : ℝ) / (2 ^ p * 2 ^ p) ≤
      Xi2 5 (Finset.univ.image (e ∘ m.succAbove)) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hu := orthonormal_frame3 (by norm_num : 3 ≤ 5)
  set f := cornerOf3 p (frame3 (by norm_num : 3 ≤ 5)) C.X with hf_def
  set e3 : Fin 3 → E 5 := e ∘ m.succAbove with he3_def
  obtain ⟨hfu, hfG⟩ := corner3_mem hu hg
  obtain ⟨hh3, hpair⟩ := triOk_get hok
  have hpq := fun q => triPairOk_sound (hpair q) (hfG q)
  -- the triple's pairs are the 4-tuple's pairs `triPair m q`
  have he3q : ∀ q, ⟪e3 (tri1 q), e3 (tri2 q)⟫ =
      ⟪e (pairI (triPair m q)), e (pairJ (triPair m q))⟫ := fun q => by
    simp only [he3_def, Function.comp_apply, (triPair_spec m q).1, (triPair_spec m q).2]
  have hang3 : ∀ q, angle (e3 (tri1 q)) (e3 (tri2 q)) = angles e (triPair m q) := fun q => by
    simp only [he3_def, Function.comp_apply, angles, (triPair_spec m q).1, (triPair_spec m q).2]
  have hdom : ∀ q, ⟪e3 (tri1 q), e3 (tri2 q)⟫ ≤ ⟪f (tri1 q), f (tri2 q)⟫ := fun q => by
    rw [he3q, inner_eq_cos_angles he]
    exact (hpq q).2.1 _ (hbox _).1 (angle_le_pi _ _)
  have hdom' : ∀ i j, i < j → ⟪e3 i, e3 j⟫ ≤ ⟪f i, f j⟫ := by
    intro i j hij
    obtain ⟨q, rfl, rfl⟩ := tri_pair_exists i j hij
    exact hdom q
  have he3u : ∀ i, ‖e3 i‖ = 1 := fun i => he _
  have hinj3 : Function.Injective e3 := hinj.comp (Fin.succAbove_right_injective)
  -- the rate claims hold on every 3-code of the path
  set rr : Fin 3 → ℝ := fun q => (r.get q : ℝ) / 2 ^ p with hrr
  have hR : ∀ X : Fin 3 → E 5, (∀ i, ‖X i‖ = 1) → GP3 X →
      (∀ i j, i < j → ⟪e3 i, e3 j⟫ ≤ ⟪X i, X j⟫ ∧ ⟪X i, X j⟫ ≤ ⟪f i, f j⟫) →
      ∀ q, rr q ≤ rateXi X q := by
    intro X hXu hXg hXb q
    refine hrate _ q _ _ (hpq q).2.2.2 X hXu hXg fun k => ?_
    rw [triBox_get]
    have hk := hXb _ _ (tri_complement k).2
    refine ⟨?_, hk.2.trans (hfG k).2⟩
    calc ((cosDn p (B.hi.get (triPair m k)) : Int) : ℝ) / 2 ^ p ≤
          Real.cos (angles e (triPair m k)) := cosDn_le_cos (angle_nonneg _ _) (hbox _).2
      _ = ⟪e3 (tri1 k), e3 (tri2 k)⟫ := by rw [he3q, inner_eq_cos_angles he]
      _ ≤ ⟪X (tri1 k), X (tri2 k)⟫ := hk.1
  have hXb := hX e3 f rr he3u hfu hinj3 (h3Chk3_sound hu hh3) hdom' hR
  -- the charge
  have hterm : ∀ q, (angle (e3 (tri1 q)) (e3 (tri2 q)) - angle (f (tri1 q)) (f (tri2 q))) *
      max 0 (-rr q) ≤ ((isub (B.hi.get (triPair m q)) (a.get q) * imax 0 (isub 0 (r.get q)) :
        Int) : ℝ) / (2 ^ p * 2 ^ p) := by
    intro q
    have hm : 0 ≤ max 0 (-rr q) := le_max_left _ _
    have hdiff : angle (e3 (tri1 q)) (e3 (tri2 q)) - angle (f (tri1 q)) (f (tri2 q)) ≤
        ((B.hi.get (triPair m q) : Int) : ℝ) / 2 ^ p - ((a.get q : Int) : ℝ) / 2 ^ p := by
      rw [hang3]
      have h1 := (hbox (triPair m q)).2
      have h2 : ((a.get q : Int) : ℝ) / 2 ^ p ≤ angle (f (tri1 q)) (f (tri2 q)) := by
        rw [angle_eq_arccos (hfu _) (hfu _)]; exact (hpq q).2.2.1.2
      linarith
    have hmr : max 0 (-rr q) = ((imax 0 (isub 0 (r.get q)) : Int) : ℝ) / 2 ^ p := by
      simp only [hrr, imax_eq, isub_eq]
      push_cast
      rw [zero_sub, ← max_div_div_right h2p.le, zero_div, neg_div]
    calc (angle (e3 (tri1 q)) (e3 (tri2 q)) - angle (f (tri1 q)) (f (tri2 q))) * max 0 (-rr q)
        ≤ (((B.hi.get (triPair m q) : Int) : ℝ) / 2 ^ p - ((a.get q : Int) : ℝ) / 2 ^ p) *
            max 0 (-rr q) := mul_le_mul_of_nonneg_right hdiff hm
      _ = _ := by
        rw [hmr, isub_eq, isub_eq]
        push_cast
        field_simp
  have hcharge : ∑ q : Fin 3, (angle (e3 (tri1 q)) (e3 (tri2 q)) -
      angle (f (tri1 q)) (f (tri2 q))) * max 0 (-rr q) ≤
        (triCharge B m a r : ℝ) / (2 ^ p * 2 ^ p) := by
    refine (Finset.sum_le_sum fun q _ => hterm q).trans (le_of_eq ?_)
    rw [Fin.sum_univ_three, ← add_div, ← add_div]
    unfold triCharge
    push_cast
    rfl
  have hpt' := hpt L hL
  linarith

/-- A 4-tuple of a region leaf's box has distinct points: each pair lies in a triple whose corner
cosine is below `1` and dominates it. -/
theorem injective_of_triOk {p : ℕ} {rchk : RateChk3} {B : Box} {C : Four Corner3}
    {a r : Four (Tri Int)} {rc : Four (Tri (List Int))}
    (hg : ∀ m, gramInside3 p (C.get m).X (C.get m).GF = true)
    (hok : ∀ m, triOk p rchk B m (C.get m) (a.get m) (r.get m) (rc.get m) = true)
    (e : Fin 4 → E 5) (he : ∀ i, ‖e i‖ = 1) (hbox : InBox p B (angles e)) :
    Function.Injective e := by
  refine injective_of_inner_lt he fun Q => ?_
  obtain ⟨m, q, rfl⟩ := exists_triPair Q
  obtain ⟨-, hfG⟩ := corner3_mem (orthonormal_frame3 (by norm_num : 3 ≤ 5)) (hg m)
  have hpq := triPairOk_sound ((triOk_get (hok m)).2 q) (hfG q)
  rw [inner_eq_cos_angles he]
  exact (hpq.2.1 _ (hbox _).1 (angle_le_pi _ _)).trans_lt hpq.1

/-- **A region leaf on decoded data**: from `lem:region3`, `lem:layer-box` `it:lb-box`, the rate
checker's soundness, the `λ` table and the four triples' `Ξ` lower ends, every unit 4-tuple of
the box has `𝔑 ≥ tau/2^p`. -/
theorem rl55Chk_sound {p sl n : ℕ} {rchk : RateChk3} (hR3 : Region3) (hX : XiBox)
    (hrate : Rate3Sound p rchk) {lam : List (Int × Int)} (hlam : lamTableChk p sl n lam = true)
    {B : Box} {C : Four Corner3} {a r : Four (Tri Int)} {rc : Four (Tri (List Int))}
    {c1 c2 : Four (Tri (List (Int × Int)))} {W1p W1m W2p W2m : List (Int × Int)} {tau : Int}
    (hg : ∀ m, gramInside3 p (C.get m).X (C.get m).GF = true)
    (hpt : ∀ m, PointLowerXi p (cornerOf3 p (frame3 (by norm_num : 3 ≤ 5)) (C.get m).X)
      (c1.get m) (c2.get m) W1p W1m W2p W2m)
    (hb : rl55Chk p rchk B C a r rc c1 c2 W1p W1m W2p W2m lam tau = true)
    (e : Fin 4 → E 5) (he : ∀ i, ‖e i‖ = 1) (hbox : InBox p B (angles e)) :
    (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image e) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  unfold rl55Chk at hb
  split at hb
  case h_2 => cases hb
  rename_i L0 L1 L2 L3 u0 u1 u2 u3 u4 u5 hL0 hL1 hL2 hL3 hu0 hu1 hu2 hu3 hu4 hu5
  dsimp only at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hok0, hok1⟩, hok2⟩, hok3⟩, hfl⟩ := hb
  have hok : ∀ m, triOk p rchk B m (C.get m) (a.get m) (r.get m) (rc.get m) = true := by
    intro m; fin_cases m
    exacts [hok0, hok1, hok2, hok3]
  have hinj := injective_of_triOk hg hok e he hbox
  -- the four triples
  have t0 := tri_bound hX hrate (hg 0) (hpt 0) hL0 hok0 e he hbox hinj
  have t1 := tri_bound hX hrate (hg 1) (hpt 1) hL1 hok1 e he hbox hinj
  have t2 := tri_bound hX hrate (hg 2) (hpt 2) hL2 hok2 e he hbox hinj
  have t3 := tri_bound hX hrate (hg 3) (hpt 3) hL3 hok3 e he hbox hinj
  -- the six `λ` upper ends
  have hlamq : ∀ (q : Fin 6) (u : Int), lamLookup lam (B.lo.get q) = some u →
      Lam 5 (angle (e (pairI q)) (e (pairJ q))) ≤ (u : ℝ) / 2 ^ p := by
    intro q u hu
    obtain ⟨x, hx, hxl, rfl⟩ := lamLookup_sound hu
    refine lamTable_sound hlam x hx _ ?_ (angle_le_pi _ _)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hxl) h2p.le).trans (hbox q).1
  have l0 := hlamq 0 u0 hu0
  have l1 := hlamq 1 u1 hu1
  have l2 := hlamq 2 u2 hu2
  have l3 := hlamq 3 u3 hu3
  have l4 := hlamq 4 u4 hu4
  have l5 := hlamq 5 u5 hu5
  -- the region rule and the arithmetic
  have hrule := hR3 e he hinj
  rw [Fin.sum_univ_four, Fin.sum_univ_six] at hrule
  rw [ile_iff] at hfl
  have hfl' : ((2 * tau * twoPow p : Int) : ℝ) ≤
      ((isub (2 * isub ((L0 + L1 + L2 + L3) * twoPow p)
        (triCharge B 0 a.v0 r.v0 + triCharge B 1 a.v1 r.v1 +
          triCharge B 2 a.v2 r.v2 + triCharge B 3 a.v3 r.v3))
        (twoPow p * (u0 + u1 + u2 + u3 + u4 + u5)) : Int) : ℝ) := by exact_mod_cast hfl
  simp only [isub_eq] at hfl'
  push_cast [twoPow_cast] at hfl'
  have hT : (0 : ℝ) < 2 ^ p * 2 ^ p := by positivity
  have key : (tau : ℝ) / 2 ^ p ≤
      ((L0 : ℝ) / 2 ^ p - (triCharge B 0 a.v0 r.v0 : ℝ) / (2 ^ p * 2 ^ p)) +
        ((L1 : ℝ) / 2 ^ p - (triCharge B 1 a.v1 r.v1 : ℝ) / (2 ^ p * 2 ^ p)) +
        ((L2 : ℝ) / 2 ^ p - (triCharge B 2 a.v2 r.v2 : ℝ) / (2 ^ p * 2 ^ p)) +
        ((L3 : ℝ) / 2 ^ p - (triCharge B 3 a.v3 r.v3 : ℝ) / (2 ^ p * 2 ^ p)) -
        1 / 2 * ((u0 : ℝ) / 2 ^ p + (u1 : ℝ) / 2 ^ p + (u2 : ℝ) / 2 ^ p + (u3 : ℝ) / 2 ^ p +
          (u4 : ℝ) / 2 ^ p + (u5 : ℝ) / 2 ^ p) := by
    rw [div_le_iff₀ h2p]
    have e2 : (2 : ℝ) ^ p * 2 ^ p = 2 ^ p * 2 ^ p := rfl
    field_simp
    nlinarith [h2p, hfl']
  have hΛ : 1 / 2 * (Lam 5 (angle (e (pairI 0)) (e (pairJ 0))) +
      Lam 5 (angle (e (pairI 1)) (e (pairJ 1))) + Lam 5 (angle (e (pairI 2)) (e (pairJ 2))) +
      Lam 5 (angle (e (pairI 3)) (e (pairJ 3))) + Lam 5 (angle (e (pairI 4)) (e (pairJ 4))) +
      Lam 5 (angle (e (pairI 5)) (e (pairJ 5)))) ≤
      1 / 2 * ((u0 : ℝ) / 2 ^ p + (u1 : ℝ) / 2 ^ p + (u2 : ℝ) / 2 ^ p + (u3 : ℝ) / 2 ^ p +
        (u4 : ℝ) / 2 ^ p + (u5 : ℝ) / 2 ^ p) := by
    gcongr
  linarith

/-- **A region leaf on flat data** (the form the generated leaf theorems state). -/
theorem rl55ChkL_sound {p sl n : ℕ} {rchk : RateChk3} {ev : DI → DI → DI → (DI × DI) × Bool}
    (hev : ArcLayersSound p ev) (hR3 : Region3) (hX : XiBox) (hrate : Rate3Sound p rchk)
    {lam : List (Int × Int)} (hlam : lamTableChk p sl n lam = true)
    {box mus : List Int} {geo ar : Four (List Int)} {rc : Four (Tri (List Int))}
    {c1 c2 : Four (Tri (List (Int × Int)))} {W1p W1m W2p W2m : List (Int × Int)} {tau : Int}
    (hW : XiWeights p mus W1p W1m W2p W2m)
    (hb : rl55ChkL p rchk box geo ar rc c1 c2 W1p W1m W2p W2m lam tau = true)
    (h0 : xiTriChk ev p geo.v0 mus c1.v0 c2.v0 = true)
    (h1 : xiTriChk ev p geo.v1 mus c1.v1 c2.v1 = true)
    (h2 : xiTriChk ev p geo.v2 mus c1.v2 c2.v2 = true)
    (h3 : xiTriChk ev p geo.v3 mus c1.v3 c2.v3 = true) :
    BoxFloor p tau box := by
  obtain ⟨hW1p, hW1m, hW2p, hW2m⟩ := hW
  intro B hB e he hbox _
  unfold rl55ChkL at hb
  rw [hB] at hb
  split at hb
  case h_2 => cases hb
  rename_i B' C0 C1 C2 C3 x0 x1 x2 x3 hB' hC0 hC1 hC2 hC3 hx0 hx1 hx2 hx3
  cases hB'
  have hrun : ∀ m : Fin 4, decodeGeo3 (geo.get m) = some ((⟨C0, C1, C2, C3⟩ : Four Corner3).get m) →
      xiTriChk ev p (geo.get m) mus (c1.get m) (c2.get m) = true →
      gramInside3 p ((⟨C0, C1, C2, C3⟩ : Four Corner3).get m).X
          ((⟨C0, C1, C2, C3⟩ : Four Corner3).get m).GF = true ∧
        PointLowerXi p (cornerOf3 p (frame3 (by norm_num : 3 ≤ 5))
          ((⟨C0, C1, C2, C3⟩ : Four Corner3).get m).X) (c1.get m) (c2.get m) W1p W1m W2p W2m := by
    intro m hdg ht
    unfold xiTriChk at ht
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨hgi, n0⟩, n1⟩, n2⟩ := ht
    refine ⟨?_, pointLowerXi_of_nodeRuns hev _ (orthonormal_frame3 _) hgi n0 n1 n2 hW1p hW1m
      hW2p hW2m _ hdg⟩
    unfold gramInside3L at hgi
    rw [hdg] at hgi
    exact hgi
  have r0 := hrun 0 hC0 h0
  have r1 := hrun 1 hC1 h1
  have r2 := hrun 2 hC2 h2
  have r3 := hrun 3 hC3 h3
  exact rl55Chk_sound hR3 hX hrate hlam
    (fun m => by fin_cases m; exacts [r0.1, r1.1, r2.1, r3.1])
    (fun m => by fin_cases m; exacts [r0.2, r1.2, r2.2, r3.2]) hb e he hbox

/-! ## The cover and the root -/

/-- **The floor on a walked box**: a passing `k = 4` cover walk (SYMM and EMPTY leaves inline)
whose shipped boxes all carry the floor gives the floor on its root box. -/
theorem boxFloor_of_cover {p : ℕ} {tau : Int} {tree box : List Int} {ks : List (List Int)}
    (hcov : k4CoverOkL p tree box ks = true) (hks : ∀ k ∈ ks, BoxFloor p tau k) :
    BoxFloor p tau box :=
  k4_cover_sound (fun x : Fin 4 → E 5 => (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image x)) hcov
    hks

/-- No shipped boxes (for the generated glue). -/
theorem allFloors_nil {p : ℕ} {tau : Int} : ∀ k ∈ ([] : List (List Int)), BoxFloor p tau k :=
  fun _ hk => absurd hk List.not_mem_nil

/-- One more shipped box (for the generated glue). -/
theorem allFloors_cons {p : ℕ} {tau : Int} {k : List Int} {ks : List (List Int)}
    (h : BoxFloor p tau k) (hs : ∀ k' ∈ ks, BoxFloor p tau k') :
    ∀ k' ∈ k :: ks, BoxFloor p tau k' := by
  intro k' hk'
  rcases List.mem_cons.1 hk' with rfl | hk'
  · exact h
  · exact hs k' hk'

/-- **The `𝔑` floor from a passing tree** (the twin of `k4_floor_of_tree`): if the tree covers
the root box `[lo, hi]^6` and every shipped box carries the floor, then every unit 4-tuple of
`E 5` whose pairwise angles all lie in `[lo, hi]/2^p` has `𝔑 ≥ tau/2^p`. -/
theorem psiB_floor_of_tree {p : ℕ} {lo hi tau : Int} {tree : List Int} {ks : List (List Int)}
    (hcov : k4CoverOkL p tree [lo, lo, lo, lo, lo, lo, hi, hi, hi, hi, hi, hi] ks = true)
    (hks : ∀ k ∈ ks, BoxFloor p tau k) (e : Fin 4 → E 5) (he : ∀ i, ‖e i‖ = 1)
    (hang : ∀ i j, i ≠ j → (lo : ℝ) / 2 ^ p ≤ angle (e i) (e j) ∧
      angle (e i) (e j) ≤ (hi : ℝ) / 2 ^ p) :
    (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image e) :=
  k4_root_sound (fun x : Fin 4 → E 5 => (tau : ℝ) / 2 ^ p ≤ PsiB 5 (Finset.univ.image x))
    (fun x σ h => by simpa only [image_comp_perm] using h)
    (boxFloor_of_cover hcov hks _ rfl) e he (inBox_uniform hang)

/-- **The hypotheses every leaf of the tree may use**, bundled: `LayerBoxPsi` and `TableValid`
for the shipped table `tab`, `XiBox`, `Region3` and the rate checker's soundness. -/
structure P55Hyps (p : ℕ) (tab : List Int) (rchk : RateChk3) : Prop where
  layerBox : LayerBoxPsi gminP55 (tableFun p tab)
  xiBox : XiBox
  tableValid : TableValid gminP55 (tableFun p tab)
  region3 : Region3
  rate3 : Rate3Sound p rchk

/-- **The root**: a tree on `[lo, hi]^6` whose shipped boxes carry the floor under the bundled
hypotheses gives `P55Root p lo hi tau`, given the table's validity, the region rule and the rate
checker's soundness (`P55Root` itself supplies `lem:layer-box`). -/
theorem p55Root_of_floor {p : ℕ} {lo hi tau : Int} {tab : List Int} {rchk : RateChk3}
    (hT : TableValid gminP55 (tableFun p tab)) (hR3 : Region3) (hrate : Rate3Sound p rchk)
    {tree : List Int} {ks : List (List Int)}
    (hcov : k4CoverOkL p tree [lo, lo, lo, lo, lo, lo, hi, hi, hi, hi, hi, hi] ks = true)
    (hks : P55Hyps p tab rchk → ∀ k ∈ ks, BoxFloor p tau k) : P55Root p lo hi tau :=
  fun hD hX e he hang => psiB_floor_of_tree hcov (hks ⟨hD _ _, hX, hT, hR3, hrate⟩) e he hang

end Sausage.Small.P55
