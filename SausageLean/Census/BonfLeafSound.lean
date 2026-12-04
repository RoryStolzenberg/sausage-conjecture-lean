import SausageLean.Census.BonfLeaf
import SausageLean.Census.S2Caps
import SausageLean.Census.ThrReal
import SausageLean.Census.CapIntReal
import SausageLean.Census.BonfReal
import SausageLean.Census.PanelInt
import SausageLean.GeodesicPolar

/-!
# Soundness of the census leaf checker: what a passing node certifies

`Census/BonfLeaf.lean` is kernel code on dyadic intervals; this module says what it means. The chain, from
the data to `lem:five-norms`'s floor:

1. **Real semantics of the data.** The flat point data parse to rationals, hence to vectors `f_i ∈ ℝ⁵`
   (`ptVec`); `f_i'' ∈ ℝ³` is the vector of coordinates `2, 3, 4` (`ptW3`), `ŵ_i = f_i''/|f_i''|`. The slice
   threshold of cap `i` at `(t, u)` is `τ_i(t, u) = ((|f_i| cos x − f_{i0} cos t)/sin t − f_{i1} cos u)/
   (|f_i''| sin u)` (`tauR`, `rem:union-general`), and the leaf's object is
   `A(t, u) = ω₃(⋃_i {w ∈ S² : ⟨w, ŵ_i⟩ ≥ τ_i(t, u)})` (`unionAt`); a panel's integral is
   `∫_{t_a}^{t_b} ∫_{u_a}^{u_b} A(t, u) (2/π) sin² u du (3/4) sin³ t dt` (`panelInt`, the `pint` of
   `Census/PanelInt.lean`).
2. **Interval enclosures** (`TgtSound`, `AngSound`, `CtxSound`): every `DI` the checker builds from the
   data encloses the real quantity it stands for (`tgtOf_sound`, `angOf_sound`, `level1_sound`).
3. **Thresholds** (`thrMax_sound`, `thrMin_sound`, `level2_sound`): the panel's `τ⁺_i`/`τ⁻_i` bound the
   slice thresholds above/below on the OPEN panel — `Census/ThrReal.lean`'s one-critical-point facts.
4. **The leaf** (`leafA_sound`, `leafB_sound`): the sequential sum along the shipped order is at most the
   area of the union (`Census/BonfReal.lean`), with each lens, triple and four-fold term certified by
   `Census/S2Caps.lean` (the κ-decisions, the two-cap lens identity, the inscribed cap) and each shipped
   `arccos` bracket verified (`acShip_sound`); the integrated leaf's cap terms are the exact panel
   integrals of `(1 − τ_i)/2` (`Census/CapIntReal.lean`) and `∫ (g)₊ ≥ (∫ g)₊`. The intermediate
   objects (`CapSound`, `PairESound`, `TriESound`) say what a cap entry, a pair-table entry and a
   triple-table entry certify about the sets they stand for.
5. **The panel and the tree** (`panelVal_sound`, `boxWalk_sound`): a panel's value is at most its
   `panelInt`; a box's walk sums its halves' bounds, and `∫_a^b = ∫_a^m + ∫_m^b` at the midpoint angle.
6. **The slicing** (`G_eq_panelInt_root`): `lem:slice` applied twice (`omega_eq_map_geodPolar` about `e₁`,
   then about `e₂`) identifies `G_F(x) = ω₅(⋃_i cap(f_i, x))` with the root panel's integral.
7. **The node** (`nodeChk_sound`): with every chunk's check passing, `G_lo/2^{pG} ≤ G_F(x)`.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Census.BonfLeaf

open Sausage.Cert Sausage.Cert.DI S2 ThrReal CapIntReal BonfReal LensDeriv PanelInt

/-! ### 1. Real semantics of the data -/

/-- The real value of a rational `(num, den)`. -/
def ratVal (a : Rat') : ℝ := (a.1 : ℝ) / (a.2 : ℝ)

/-- A target point `f ∈ ℝ⁵` from its five rationals. -/
def ptVec (f : List Rat') : E 5 := WithLp.toLp 2 fun j => ratVal (f.getD j ratZero)

/-- Its `S²` part `f'' = (f₂, f₃, f₄) ∈ ℝ³`. -/
def ptW3 (f : List Rat') : E 3 := WithLp.toLp 2 fun j => ratVal (f.getD (j.val + 2) ratZero)

/-- The unit `S²` centre `ŵ = f''/|f''|`. -/
def unitW3 (f : List Rat') : E 3 := (‖ptW3 f‖)⁻¹ • ptW3 f

/-- The level-1 threshold `T(t) = (|f| cos x − f₀ cos t)/sin t`. -/
def T1R (f : List Rat') (x t : ℝ) : ℝ := gfun (‖ptVec f‖ * cos x) (ratVal (f.getD 0 ratZero)) t

/-- The slice threshold `τ(t, u)` of the cap of `f`. -/
def tauR (f : List Rat') (x t u : ℝ) : ℝ :=
  tauFun (‖ptVec f‖ * cos x) (ratVal (f.getD 0 ratZero)) (ratVal (f.getD 1 ratZero)) (‖ptW3 f‖) t u

/-- The slice cap of point `i` at `(t, u)`: `{w ∈ S² : ⟨w, ŵ_i⟩ ≥ τ_i(t, u)}`. (For `i ≥ fs.length` this is
a junk cap; every bound stated about it below is trivially true, so no index needs special treatment.) -/
def capAt (fs : List (List Rat')) (x t u : ℝ) (i : ℕ) : Set Sph :=
  capT (unitW3 (fs.getD i [])) (tauR (fs.getD i []) x t u)

/-- `A(t, u)`: the normalised area of the union of the slice caps of the points `fs` at `(t, u)`. -/
def unionAt (fs : List (List Rat')) (x t u : ℝ) : ℝ :=
  (omega 3).real (⋃ i ∈ Finset.range fs.length, capAt fs x t u i)

/-- The panel integral `∫_{t_a}^{t_b} ∫_{u_a}^{u_b} A(t, u) dλ₄(u) dλ₅(t)`. -/
def panelInt (fs : List (List Rat')) (x ta tb ua ub : ℝ) : ℝ :=
  ∫ t in ta..tb, (∫ u in ua..ub, unionAt fs x t u * ((2 / π) * sin u ^ 2)) * ((3 / 4) * sin t ^ 3)

theorem panelInt_eq_pint (fs : List (List Rat')) (x ta tb ua ub : ℝ) :
    panelInt fs x ta tb ua ub = pint (unionAt fs x) ta tb ua ub := rfl

/-- The grid angle `π n/D`. -/
def angR (n D : ℕ) : ℝ := π * n / D

/-- The angles of a box. -/
def Box.ta (b : Box) : ℝ := angR b.q b.dq
def Box.tb (b : Box) : ℝ := angR (b.q + 1) b.dq
def Box.ua (b : Box) : ℝ := angR b.r b.dr
def Box.ub (b : Box) : ℝ := angR (b.r + 1) b.dr

/-- The target points as a code (a `Finset` of vectors), the object of `G` in `Caps.lean`. -/
def targetFinset (fs : List (List Rat')) : Finset (E 5) := (fs.map ptVec).toFinset

theorem unionAt_nonneg (fs : List (List Rat')) (x t u : ℝ) : 0 ≤ unionAt fs x t u :=
  measureReal_nonneg

theorem unionAt_le_one (fs : List (List Rat')) (x t u : ℝ) : unionAt fs x t u ≤ 1 := by
  unfold unionAt
  rw [omega_eq_omegaOf]
  exact measureReal_le_one

/-- The slice cap of point `f`, as a set of `(ℝ × ℝ) × S²`, is measurable. -/
private theorem measurableSet_capGraph (f : List Rat') (x : ℝ) :
    MeasurableSet {q : (ℝ × ℝ) × Sph | tauR f x q.1.1 q.1.2 ≤ ⟪(q.2 : E 3), unitW3 f⟫} := by
  have hτ : Measurable fun p : ℝ × ℝ => tauR f x p.1 p.2 :=
    measurable_tauFun (‖ptVec f‖ * cos x) (ratVal (f.getD 0 ratZero)) (ratVal (f.getD 1 ratZero))
      (‖ptW3 f‖)
  have hin : Continuous fun u : Sph => ⟪(u : E 3), unitW3 f⟫ :=
    continuous_subtype_val.inner continuous_const
  exact measurableSet_le (hτ.comp measurable_fst) (hin.measurable.comp measurable_snd)

/-- `(t, u) ↦ A(t, u)` is measurable (the measure of the section of a measurable set of
`(ℝ × ℝ) × S²`). -/
theorem measurable_unionAt (fs : List (List Rat')) (x : ℝ) :
    Measurable fun p : ℝ × ℝ => unionAt fs x p.1 p.2 := by
  set S : Set ((ℝ × ℝ) × Sph) := ⋃ i ∈ Finset.range fs.length,
    {q | tauR (fs.getD i []) x q.1.1 q.1.2 ≤ ⟪(q.2 : E 3), unitW3 (fs.getD i [])⟫} with hSdef
  have hS : MeasurableSet S :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_capGraph (fs.getD i []) x
  have he : (fun p : ℝ × ℝ => unionAt fs x p.1 p.2) =
      fun p => (omega 3 (Prod.mk p ⁻¹' S)).toReal := by
    funext p
    unfold unionAt
    rw [measureReal_def]
    congr 2
    ext z
    simp [hSdef, capAt, capT]
  rw [he]
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-- `(t, u) ↦ ω₃(C_i(t, u))` is measurable (`capArea ∘ τ_i`). -/
theorem measurable_capAt (fs : List (List Rat')) (x : ℝ) (i : ℕ) :
    Measurable fun p : ℝ × ℝ => (omega 3).real (capAt fs x p.1 p.2 i) := by
  have he : (fun p : ℝ × ℝ => (omega 3).real (capAt fs x p.1 p.2 i)) =
      fun p => (omega 3 (Prod.mk p ⁻¹' {q : (ℝ × ℝ) × Sph |
        tauR (fs.getD i []) x q.1.1 q.1.2 ≤ ⟪(q.2 : E 3), unitW3 (fs.getD i [])⟫})).toReal := by
    funext p
    rw [measureReal_def]
    rfl
  rw [he]
  exact (measurable_measure_prodMk_left (measurableSet_capGraph (fs.getD i []) x)).ennreal_toReal

theorem panelInt_nonneg (fs : List (List Rat')) (x : ℝ) {ta tb ua ub : ℝ} (hta : 0 ≤ ta) (htab : ta ≤ tb)
    (htb : tb ≤ π) (huab : ua ≤ ub) :
    0 ≤ panelInt fs x ta tb ua ub := by
  unfold panelInt
  refine intervalIntegral.integral_nonneg htab fun t ht => ?_
  refine mul_nonneg (intervalIntegral.integral_nonneg huab fun u hu => ?_) ?_
  · exact mul_nonneg (unionAt_nonneg _ _ _ _)
      (mul_nonneg (by positivity) (sq_nonneg _))
  · exact mul_nonneg (by norm_num)
      (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi (hta.trans ht.1) (ht.2.trans htb)) 3)

/-- `A` is admissible on every panel: bounded by `1` and measurable. -/
private theorem adm_unionAt (fs : List (List Rat')) (x ua ub a b : ℝ) :
    Adm (unionAt fs x) a b ua ub :=
  adm_of_bounded (F := unionAt fs x) (measurable_unionAt fs x)
    (fun t u => abs_le.2 ⟨by linarith [unionAt_nonneg fs x t u], unionAt_le_one fs x t u⟩) a b ua ub

/-- The outer integrand is interval integrable on `[0, π]` (bounded and measurable). -/
theorem intervalIntegrable_outer (fs : List (List Rat')) (x ua ub a b : ℝ) :
    IntervalIntegrable
      (fun t => (∫ u in ua..ub, unionAt fs x t u * ((2 / π) * sin u ^ 2)) * ((3 / 4) * sin t ^ 3))
      volume a b :=
  (adm_unionAt fs x ua ub a b).outer

/-- `∫_a^b = ∫_a^m + ∫_m^b` for the panel integral, in `t`. -/
theorem panelInt_split_t (fs : List (List Rat')) (x ta tm tb ua ub : ℝ) :
    panelInt fs x ta tb ua ub = panelInt fs x ta tm ua ub + panelInt fs x tm tb ua ub := by
  unfold panelInt
  rw [intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_outer fs x ua ub ta tm)
    (intervalIntegrable_outer fs x ua ub tm tb)]

/-- The inner integrand is interval integrable (bounded and measurable). -/
theorem intervalIntegrable_inner (fs : List (List Rat')) (x t a b : ℝ) :
    IntervalIntegrable (fun u => unionAt fs x t u * ((2 / π) * sin u ^ 2)) volume a b :=
  (adm_unionAt fs x a b 0 0).inner t

/-- `∫_a^b = ∫_a^m + ∫_m^b` for the panel integral, in `u`. -/
theorem panelInt_split_u (fs : List (List Rat')) (x ta tb ua um ub : ℝ) :
    panelInt fs x ta tb ua ub = panelInt fs x ta tb ua um + panelInt fs x ta tb um ub := by
  unfold panelInt
  rw [← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_inner fs x t ua um)
      (intervalIntegrable_inner fs x t um ub), add_mul]
  · exact intervalIntegrable_outer fs x ua um ta tb
  · exact intervalIntegrable_outer fs x um ub ta tb

/-! ### 2. Interval enclosures of the data -/

/-- The checker's target constants enclose the real ones. -/
structure TgtSound (p : ℕ) (T : Tgt) (fs : List (List Rat')) : Prop where
  k_eq : T.k = fs.length
  w3_eq : T.w3 = fs.map (fun f => f.drop 2)
  /-- what `parsePoints` admits: five rationals per point, positive denominators (a zero denominator
  makes `ratDot` collapse to `0`, so the exact dot products would not mean what they say) -/
  wf : ∀ f ∈ fs, f.length = 5 ∧ ∀ a ∈ f, 0 < a.2
  A : ∀ i < T.k, Mem p (getI T.A i) ‖ptVec (fs.getD i [])‖
  B1 : ∀ i < T.k, Mem p (getI T.B1 i) (ratVal ((fs.getD i []).getD 0 ratZero))
  B2 : ∀ i < T.k, Mem p (getI T.B2 i) (ratVal ((fs.getD i []).getD 1 ratZero))
  N2 : ∀ i < T.k, Mem p (getI T.N2 i) ‖ptW3 (fs.getD i [])‖
  /-- the checker's guard, which `divPos` by `N2_i` needs (`level2`, `capInt`) -/
  N2_lo : ∀ i < T.k, 1 ≤ (getI T.N2 i).lo
  N2_pos : ∀ i < T.k, 0 < ‖ptW3 (fs.getD i [])‖
  cosd : ∀ i < T.k, ∀ j < T.k, i ≠ j →
    Mem p (get2 T.cosd i j) ⟪unitW3 (fs.getD i []), unitW3 (fs.getD j [])⟫
  sind : ∀ i < T.k, ∀ j < T.k, i ≠ j →
    Mem p (get2 T.sind i j) (√(1 - ⟪unitW3 (fs.getD i []), unitW3 (fs.getD j [])⟫ ^ 2))

/-! #### The exact rationals of the data -/

private theorem ratVal_ratAdd {a b : Rat'} (ha : 0 < a.2) (hb : 0 < b.2) :
    ratVal (ratAdd a b) = ratVal a + ratVal b := by
  unfold ratVal ratAdd
  have ha' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp

private theorem ratVal_ratMul (a b : Rat') : ratVal (ratMul a b) = ratVal a * ratVal b := by
  unfold ratVal ratMul
  push_cast
  rw [mul_div_mul_comm]

/-- `ratDot` is exact: its denominator is positive and its value is the real dot product of the common
prefix. -/
private theorem ratDot_spec : ∀ (f g : List Rat'), (∀ a ∈ f, 0 < a.2) → (∀ b ∈ g, 0 < b.2) →
    0 < (ratDot f g).2 ∧
      ratVal (ratDot f g) = (List.zipWith (fun a b => ratVal a * ratVal b) f g).sum
  | a :: as, b :: bs, hf, hg => by
    have ha : 0 < a.2 := hf a List.mem_cons_self
    have hb : 0 < b.2 := hg b List.mem_cons_self
    obtain ⟨h0, h1⟩ := ratDot_spec as bs (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    have hm : 0 < (ratMul a b).2 := Nat.mul_pos ha hb
    refine ⟨?_, ?_⟩
    · show 0 < (ratAdd (ratMul a b) (ratDot as bs)).2
      exact Nat.mul_pos hm h0
    · show ratVal (ratAdd (ratMul a b) (ratDot as bs)) = _
      rw [ratVal_ratAdd hm h0, ratVal_ratMul, h1, List.zipWith_cons_cons, List.sum_cons]
  | [], _, _, _ => by simp [ratDot, ratZero, ratVal]
  | _ :: _, [], _, _ => by simp [ratDot, ratZero, ratVal]

private theorem mem_ratToDI (p : ℕ) {a : Rat'} (ha : 0 < a.2) : Mem p (ratToDI p a) (ratVal a) :=
  mem_ofRat p a.1 ha

private theorem getD_den_pos {f : List Rat'} (h : ∀ a ∈ f, 0 < a.2) (j : ℕ) :
    0 < (f.getD j ratZero).2 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hj : f[j]? with _ | a
  · simp [ratZero]
  · simpa using h a (List.mem_of_getElem? hj)

/-- A parsed point is a list of five rationals with positive denominators. -/
private theorem parsePoint_spec {l : List Int} {f : List Rat'} {rest : List Int}
    (h : parsePoint l = some (f, rest)) : f.length = 5 ∧ ∀ a ∈ f, 0 < a.2 := by
  unfold parsePoint at h
  split at h
  · split_ifs at h with hg
    simp only [Bool.and_eq_true, ile_iff] at hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> omega
  · simp at h

private theorem parsePoints_spec : ∀ (k : ℕ) (l : List Int) (fs : List (List Rat')),
    parsePoints k l = some fs → ∀ f ∈ fs, f.length = 5 ∧ ∀ a ∈ f, 0 < a.2
  | 0, [], fs, h => by
    simp only [parsePoints, Option.some.injEq] at h
    subst h
    simp
  | 0, _ :: _, fs, h => by simp [parsePoints] at h
  | k + 1, l, fs, h => by
    simp only [parsePoints] at h
    rcases hp : parsePoint l with _ | ⟨f, rest⟩
    · rw [hp] at h; simp at h
    rw [hp] at h
    dsimp only at h
    rcases hq : parsePoints k rest with _ | fs'
    · rw [hq] at h; simp at h
    rw [hq] at h
    simp only [Option.some.injEq] at h
    subst h
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact parsePoint_spec hp
    · exact parsePoints_spec k rest fs' hq g hg

/-! #### Norms and inner products of the parsed points -/

private theorem norm_ptVec {f : List Rat'} (hl : f.length = 5) (hd : ∀ a ∈ f, 0 < a.2) :
    ‖ptVec f‖ = √(ratVal (ratDot f f)) := by
  rcases f with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, t⟩⟩⟩⟩⟩⟩ <;> simp at hl
  rw [(ratDot_spec _ _ hd hd).2, EuclideanSpace.norm_eq, Fin.sum_univ_five]
  congr 1
  simp [ptVec, sq]
  ring

private theorem norm_ptW3 {f : List Rat'} (hl : f.length = 5) (hd : ∀ a ∈ f, 0 < a.2) :
    ‖ptW3 f‖ = √(ratVal (ratDot (f.drop 2) (f.drop 2))) := by
  have hd' : ∀ a ∈ f.drop 2, 0 < a.2 := fun a ha => hd a (List.mem_of_mem_drop ha)
  rw [(ratDot_spec _ _ hd' hd').2]
  rcases f with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, t⟩⟩⟩⟩⟩⟩ <;> simp at hl
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp [ptW3, sq]
  ring

private theorem inner_ptW3 {f g : List Rat'} (hf : f.length = 5) (hg : g.length = 5)
    (hfd : ∀ a ∈ f, 0 < a.2) (hgd : ∀ a ∈ g, 0 < a.2) :
    ⟪ptW3 f, ptW3 g⟫ = ratVal (ratDot (f.drop 2) (g.drop 2)) := by
  have hfd' : ∀ a ∈ f.drop 2, 0 < a.2 := fun a ha => hfd a (List.mem_of_mem_drop ha)
  have hgd' : ∀ a ∈ g.drop 2, 0 < a.2 := fun a ha => hgd a (List.mem_of_mem_drop ha)
  rw [(ratDot_spec _ _ hfd' hgd').2]
  rcases f with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, t⟩⟩⟩⟩⟩⟩ <;> simp at hf
  rcases g with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, t⟩⟩⟩⟩⟩⟩ <;> simp at hg
  simp [ptW3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem inner_unitW3 (f g : List Rat') :
    ⟪unitW3 f, unitW3 g⟫ = ⟪ptW3 f, ptW3 g⟫ / (‖ptW3 f‖ * ‖ptW3 g‖) := by
  unfold unitW3
  rw [real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]
  ring

/-! #### Reading the checker's tables -/

private theorem getD_map_lt {γ δ : Type} (g : γ → δ) {l : List γ} {i : ℕ} (hi : i < l.length)
    (d : δ) (d' : γ) : (l.map g).getD i d = g (l.getD i d') := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_range_map {γ : Type} (F : ℕ → γ) (d : γ) {k i : ℕ} (hi : i < k) :
    ((List.range k).map F).getD i d = F i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem get2_map_map {L : List (List DI)} (h : DI → DI) {i j : ℕ} (hi : i < L.length)
    (hj : j < (L.getD i []).length) : get2 (L.map fun row => row.map h) i j = h (get2 L i j) := by
  unfold get2
  rw [getD_map_lt _ hi [] [], getD_map_lt _ hj zero zero]

private theorem mem_sqrt_one_sub {p : ℕ} {c : DI} {x : ℝ} (hc : Mem p c x) :
    Mem p (sqrtNN p (sub (ofInt p 1) (mul p c c))) (√(1 - x ^ 2)) := by
  have h := mem_sqrtNN (mem_sub (mem_ofInt p 1) (mem_mul hc hc))
  rwa [show ((1 : Int) : ℝ) - x * x = 1 - x ^ 2 by push_cast; ring] at h

/-- `tgtOfPoints` builds sound constants from points of five rationals with positive denominators. -/
private theorem tgtOfPoints_sound {p : ℕ} {fs : List (List Rat')} {T : Tgt}
    (hfs : ∀ f ∈ fs, f.length = 5 ∧ ∀ a ∈ f, 0 < a.2) (h : tgtOfPoints p fs = some T) :
    TgtSound p T fs := by
  unfold tgtOfPoints at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, ile_iff] at hg
  obtain ⟨hg1, hg2⟩ := hg
  have hmem : ∀ i < fs.length, fs.getD i [] ∈ fs := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hN2 : ∀ i < fs.length,
      Mem p (getI ((fs.map fun f => f.drop 2).map fun g => sqrtNN p (ratToDI p (ratDot g g))) i)
        ‖ptW3 (fs.getD i [])‖ := by
    intro i hi
    obtain ⟨hl, hd⟩ := hfs _ (hmem i hi)
    have hd' : ∀ a ∈ (fs.getD i []).drop 2, 0 < a.2 := fun a ha => hd a (List.mem_of_mem_drop ha)
    unfold getI
    rw [getD_map_lt _ (by simpa using hi) zero [], getD_map_lt _ hi [] [], norm_ptW3 hl hd]
    exact mem_sqrtNN (mem_ratToDI p (ratDot_spec _ _ hd' hd').1)
  have hN2lo : ∀ i < fs.length,
      1 ≤ (getI ((fs.map fun f => f.drop 2).map fun g => sqrtNN p (ratToDI p (ratDot g g))) i).lo := by
    intro i hi
    apply hg1
    unfold getI
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    exact List.getElem_mem _
  refine ⟨rfl, rfl, hfs, ?_, ?_, ?_, hN2, hN2lo,
    fun i hi => (hN2 i hi).pos_of_lo_pos (by have := hN2lo i hi; omega), ?_, ?_⟩
  · intro i hi
    obtain ⟨hl, hd⟩ := hfs _ (hmem i hi)
    unfold getI
    rw [getD_map_lt _ hi zero [], norm_ptVec hl hd]
    exact mem_sqrtNN (mem_ratToDI p (ratDot_spec _ _ hd hd).1)
  · intro i hi
    obtain ⟨-, hd⟩ := hfs _ (hmem i hi)
    unfold getI
    rw [getD_map_lt _ hi zero []]
    exact mem_ratToDI p (getD_den_pos hd 0)
  · intro i hi
    obtain ⟨-, hd⟩ := hfs _ (hmem i hi)
    unfold getI
    rw [getD_map_lt _ hi zero []]
    exact mem_ratToDI p (getD_den_pos hd 1)
  -- `sind` is read off the `cosd` entry; both goals then have the same shape
  swap
  intro i hi j hj hij
  rw [get2_map_map _ (by simpa using hi) (by rw [getD_range_map _ _ hi]; simpa using hj)]
  refine mem_sqrt_one_sub ?_
  revert hij hj j hi i
  all_goals
    intro i hi j hj hij
    obtain ⟨hli, hdi⟩ := hfs _ (hmem i hi)
    obtain ⟨hlj, hdj⟩ := hfs _ (hmem j hj)
    have hdi' : ∀ a ∈ (fs.getD i []).drop 2, 0 < a.2 := fun a ha => hdi a (List.mem_of_mem_drop ha)
    have hdj' : ∀ a ∈ (fs.getD j []).drop 2, 0 < a.2 := fun a ha => hdj a (List.mem_of_mem_drop ha)
    unfold get2
    rw [getD_range_map _ _ hi, getD_range_map _ _ hj]
    simp only [beq_iff_eq, hij, ↓reduceIte]
    rw [getD_map_lt _ hi [] [], getD_map_lt _ hj [] [], inner_unitW3, inner_ptW3 hli hlj hdi hdj]
    exact mem_divPos (by have := hg2 i hi j hj; omega)
      (mem_ratToDI p (ratDot_spec _ _ hdi' hdj').1) (mem_mul (hN2 i hi) (hN2 j hj))

/-- `tgtOf` parses the points and builds sound constants. -/
theorem tgtOf_sound {p : ℕ} {pts : List Int} {T : Tgt} (h : tgtOf p pts = some T) :
    ∃ fs, parsePoints (pts.headD 0).toNat pts.tail = some fs ∧ TgtSound p T fs := by
  rcases pts with _ | ⟨k, rest⟩
  · simp [tgtOf] at h
  dsimp only [tgtOf] at h
  split_ifs at h with hk
  rcases hq : parsePoints k.toNat rest with _ | fs
  · rw [hq] at h; simp at h
  rw [hq] at h
  exact ⟨fs, hq, tgtOfPoints_sound (parsePoints_spec _ _ _ hq) h⟩

/-- A sound angle datum: `c, s` enclose `cos, sin` of `π n/D`, `0 < D`, `n ≤ D`. -/
structure AngSound (p : ℕ) (a : Ang) : Prop where
  c : Mem p a.c (cos (angR a.n a.D))
  s : Mem p a.s (sin (angR a.n a.D))
  D_pos : 0 < a.D
  n_le : a.n ≤ a.D

theorem angOf_sound {p : ℕ} {n D : ℕ} (hD : 0 < D) (hn : n ≤ D) :
    AngSound p (angOf p n D) := by
  have hpi := mem_piI p
  have hDz : (0 : Int) < (D : Int) := by exact_mod_cast hD
  have h2p := twoPow_cast_pos p
  have h1 := fdiv_le (n := (piI p).lo * n) hDz
  have h2 := le_cdiv (n := (piI p).hi * n) hDz
  push_cast at h1 h2
  have hy : Mem p ⟨fdiv ((piI p).lo * n) D, cdiv ((piI p).hi * n) D⟩ (angR n D) := by
    unfold angR
    constructor
    · calc ((fdiv ((piI p).lo * n) D : Int) : ℝ) / 2 ^ p ≤ ((piI p).lo : ℝ) * n / D / 2 ^ p :=
            div_le_div_of_nonneg_right h1 h2p.le
        _ = ((piI p).lo : ℝ) / 2 ^ p * n / D := by ring
        _ ≤ π * n / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi.1 (Nat.cast_nonneg n))
            (Nat.cast_nonneg D)
    · calc π * n / D ≤ ((piI p).hi : ℝ) / 2 ^ p * n / D :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi.2 (Nat.cast_nonneg n))
            (Nat.cast_nonneg D)
        _ = ((piI p).hi : ℝ) * n / D / 2 ^ p := by ring
        _ ≤ ((cdiv ((piI p).hi * n) D : Int) : ℝ) / 2 ^ p := div_le_div_of_nonneg_right h2 h2p.le
  have hsc := Fast.mem_sinCosTab hy SC_TERMS
  exact ⟨hsc.2, hsc.1, hD, hn⟩

theorem c5_sound {p : ℕ} {a : Ang} (ha : AngSound p a) : Mem p (c5 p a) (C5 (angR a.n a.D)) := by
  have hc := ha.c
  have h := mem_halve 2 (mem_add (mem_ofInt p 2)
    (mem_sub (mem_mul (mem_mul hc hc) hc) (mem_mul (mem_ofInt p 3) hc)))
  have heq : C5 (angR a.n a.D) = (((2 : Int) : ℝ) + (cos (angR a.n a.D) * cos (angR a.n a.D) *
      cos (angR a.n a.D) - ((3 : Int) : ℝ) * cos (angR a.n a.D))) / 2 ^ 2 := by
    unfold C5; push_cast; ring
  rw [heq]
  exact h

/-- The lower end of the `π` enclosure is at least `1` (it is `⌊3.14… · 2^p⌋`). -/
private theorem one_le_piI_lo (p : ℕ) : 1 ≤ (piI p).lo := by
  unfold piI fdiv
  have h : (1 : Int) ≤ twoPow p := by have := twoPow_pos p; omega
  apply Int.le_ediv_of_mul_le (by norm_num)
  nlinarith

theorem c4_sound {p : ℕ} {a : Ang} (ha : AngSound p a) : Mem p (c4 p a) (C4 (angR a.n a.D)) := by
  have hpilo : 0 < (piI p).lo := by have := one_le_piI_lo p; omega
  have h := mem_sub (mem_ofRat p (a.n : Int) ha.D_pos)
    (mem_divPos hpilo (mem_mul ha.s ha.c) (mem_piI p))
  have hD : (a.D : ℝ) ≠ 0 := by exact_mod_cast ha.D_pos.ne'
  have heq : C4 (angR a.n a.D) = (((a.n : Int) : ℝ) / (a.D : ℝ)) -
      sin (angR a.n a.D) * cos (angR a.n a.D) / π := by
    unfold C4
    rw [sub_div]
    congr 1
    unfold angR
    push_cast
    field_simp
  rw [heq]
  exact h

/-! ### 3. Thresholds -/

/-! #### Interval facts used by the threshold extrema -/

private theorem mem_lo_le_hi {p : ℕ} {I : DI} {x : ℝ} (h : Mem p I x) : I.lo ≤ I.hi := by
  have h1 : (I.lo : ℝ) / 2 ^ p ≤ (I.hi : ℝ) / 2 ^ p := h.1.trans h.2
  have h2 := (div_le_div_iff_of_pos_right (twoPow_cast_pos p)).1 h1
  exact_mod_cast h2

private theorem mem_zeroI (p : ℕ) : Mem p zero 0 := by
  unfold Mem zero; simp

private theorem mem_ptI (p : ℕ) (a : Int) : Mem p (pt a) ((a : ℝ) / 2 ^ p) := by
  unfold Mem pt; simp

private theorem lt_of_clt {p : ℕ} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y)
    (h : clt I J = true) : x < y := by
  unfold clt at h
  rw [ile_iff] at h
  exact hx.lt_of_hi_lt hy (by omega)

private theorem le_of_cle {p : ℕ} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y)
    (h : cle I J = true) : x ≤ y := by
  unfold cle at h
  rw [ile_iff] at h
  exact hx.le_of_hi_le hy h

/-- An enclosure of a nonnegative real that does not certainly contain `0` has a positive lower end. -/
private theorem lo_pos_of_has0_false {p : ℕ} {s : DI} {x : ℝ} (hs : Mem p s x) (hx : 0 ≤ x)
    (h : has0 s = false) : 0 < s.lo := by
  have hhi : 0 ≤ s.hi := by
    by_contra hneg
    push Not at hneg
    have : (s.hi : ℝ) / 2 ^ p < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hneg) (twoPow_cast_pos p)
    linarith [hs.2]
  by_contra hlo
  push Not at hlo
  have : has0 s = true := by simp [has0, (ile_iff _ _).2 hlo, (ile_iff _ _).2 hhi]
  rw [h] at this
  exact Bool.false_ne_true this

/-- Neither certainly negative nor possibly `0`: the lower end is positive. -/
private theorem lo_pos_of_not_clt_not_has0 {I : DI} (hn : ¬ clt I zero = true) (h0 : ¬ has0 I = true) :
    0 < I.lo := by
  by_contra hlo
  push Not at hlo
  by_cases hhi : 0 ≤ I.hi
  · exact h0 (by simp [has0, (ile_iff _ _).2 hlo, (ile_iff _ _).2 hhi])
  · exact hn (by unfold clt; rw [ile_iff]; simp only [zero]; omega)

/-- Certainly positive: the lower end is positive. -/
private theorem lo_pos_of_clt_zero {I : DI} (h : clt zero I = true) : 0 < I.lo := by
  unfold clt at h; rw [ile_iff] at h; simp only [zero] at h; omega

/-- Certainly negative: the negation's lower end is positive. -/
private theorem neg_lo_pos_of_clt {I : DI} (h : clt I zero = true) : 0 < (neg I).lo := by
  unfold clt at h; rw [ile_iff] at h; simp only [zero] at h
  simp only [neg, isub_eq]; omega

/-- The upper pole candidate: with `num ≤ num.hi < 0` and `0 < σ ≤ s.hi`, `num/σ ≤ num.hi/s.hi`, rounded up. -/
private theorem pole_max {p : ℕ} {num s : DI} {n σ : ℝ} (hn : Mem p num n) (hs : Mem p s σ) (hσ : 0 < σ)
    (hneg : clt num zero = true) :
    n / σ ≤ ((cdiv (num.hi * twoPow p) (imax s.hi 1) : Int) : ℝ) / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have hnh : num.hi + 1 ≤ 0 := by
    unfold clt at hneg; rw [ile_iff] at hneg; simpa [zero] using hneg
  have hshi : 0 < s.hi := by
    by_contra hc
    push Not at hc
    have : (s.hi : ℝ) / 2 ^ p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) h2p.le
    linarith [hs.2]
  have hmax : imax s.hi 1 = s.hi := by rw [imax_eq]; exact max_eq_left (by omega)
  rw [hmax]
  have hc := le_cdiv (n := num.hi * twoPow p) hshi
  have hS : (0 : ℝ) < s.hi := by exact_mod_cast hshi
  have hN : (num.hi : ℝ) < 0 := by exact_mod_cast (show num.hi < 0 by omega)
  have heq : ((num.hi * twoPow p : Int) : ℝ) / (s.hi : ℝ) / 2 ^ p =
      ((num.hi : ℝ) / 2 ^ p) / ((s.hi : ℝ) / 2 ^ p) := by
    rw [Int.cast_mul, twoPow_cast]; field_simp
  calc n / σ ≤ ((num.hi : ℝ) / 2 ^ p) / σ := div_le_div_of_nonneg_right hn.2 hσ.le
    _ ≤ ((num.hi : ℝ) / 2 ^ p) / ((s.hi : ℝ) / 2 ^ p) := by
        have hNp : 0 ≤ -((num.hi : ℝ) / 2 ^ p) := by
          have : (num.hi : ℝ) / 2 ^ p < 0 := div_neg_of_neg_of_pos hN h2p
          linarith
        have := div_le_div_of_nonneg_left hNp hσ hs.2
        rw [neg_div, neg_div] at this
        linarith
    _ = ((num.hi * twoPow p : Int) : ℝ) / (s.hi : ℝ) / 2 ^ p := heq.symm
    _ ≤ _ := div_le_div_of_nonneg_right hc h2p.le

/-- The lower pole candidate: with `num ≥ num.lo > 0` and `0 < σ ≤ s.hi`, `num/σ ≥ num.lo/s.hi`, rounded down. -/
private theorem pole_min {p : ℕ} {num s : DI} {n σ : ℝ} (hn : Mem p num n) (hs : Mem p s σ) (hσ : 0 < σ)
    (hpos : clt zero num = true) :
    ((fdiv (num.lo * twoPow p) (imax s.hi 1) : Int) : ℝ) / 2 ^ p ≤ n / σ := by
  have h2p := twoPow_cast_pos p
  have hnl : 1 ≤ num.lo := by
    unfold clt at hpos; rw [ile_iff] at hpos; simpa [zero] using hpos
  have hshi : 0 < s.hi := by
    by_contra hc
    push Not at hc
    have : (s.hi : ℝ) / 2 ^ p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) h2p.le
    linarith [hs.2]
  have hmax : imax s.hi 1 = s.hi := by rw [imax_eq]; exact max_eq_left (by omega)
  rw [hmax]
  have hc := fdiv_le (n := num.lo * twoPow p) hshi
  have hN : (0 : ℝ) < num.lo := by exact_mod_cast (show 0 < num.lo by omega)
  have heq : ((num.lo * twoPow p : Int) : ℝ) / (s.hi : ℝ) / 2 ^ p =
      ((num.lo : ℝ) / 2 ^ p) / ((s.hi : ℝ) / 2 ^ p) := by
    rw [Int.cast_mul, twoPow_cast]; field_simp
  calc _ ≤ ((num.lo * twoPow p : Int) : ℝ) / (s.hi : ℝ) / 2 ^ p := div_le_div_of_nonneg_right hc h2p.le
    _ = ((num.lo : ℝ) / 2 ^ p) / ((s.hi : ℝ) / 2 ^ p) := heq
    _ ≤ ((num.lo : ℝ) / 2 ^ p) / σ := div_le_div_of_nonneg_left (div_pos hN h2p).le hσ hs.2
    _ ≤ n / σ := div_le_div_of_nonneg_right hn.1 hσ.le

/-- The upper end of a `maxI` fold dominates every folded upper end, and the fold stays nonempty. -/
private theorem foldl_maxI_spec : ∀ (cs : List DI) (c : DI), (∀ I ∈ c :: cs, I.lo ≤ I.hi) →
    (cs.foldl maxI c).lo ≤ (cs.foldl maxI c).hi ∧ ∀ I ∈ c :: cs, I.hi ≤ (cs.foldl maxI c).hi
  | [], c, h => ⟨h c (by simp), by simp⟩
  | d :: cs, c, h => by
    have hc := h c (by simp)
    have hd := h d (by simp)
    have ih := foldl_maxI_spec cs (maxI c d) (by
      intro I hI
      rcases List.mem_cons.1 hI with rfl | hI
      · simp only [maxI, imax_eq]; omega
      · exact h I (by simp [hI]))
    simp only [List.foldl_cons]
    refine ⟨ih.1, fun I hI => ?_⟩
    have hm := ih.2 (maxI c d) (by simp)
    have hmx : (maxI c d).hi = max c.hi d.hi := by simp [maxI, imax_eq]
    rw [hmx] at hm
    rcases List.mem_cons.1 hI with rfl | hI
    · omega
    rcases List.mem_cons.1 hI with rfl | hI
    · omega
    · exact ih.2 I (by simp [hI])

/-- The lower end of a `minI` fold is below every folded lower end, and the fold stays nonempty. -/
private theorem foldl_minI_spec : ∀ (cs : List DI) (c : DI), (∀ I ∈ c :: cs, I.lo ≤ I.hi) →
    (cs.foldl minI c).lo ≤ (cs.foldl minI c).hi ∧ ∀ I ∈ c :: cs, (cs.foldl minI c).lo ≤ I.lo
  | [], c, h => ⟨h c (by simp), by simp⟩
  | d :: cs, c, h => by
    have hc := h c (by simp)
    have hd := h d (by simp)
    have ih := foldl_minI_spec cs (minI c d) (by
      intro I hI
      rcases List.mem_cons.1 hI with rfl | hI
      · simp only [minI, imin_eq]; omega
      · exact h I (by simp [hI]))
    simp only [List.foldl_cons]
    refine ⟨ih.1, fun I hI => ?_⟩
    have hm := ih.2 (minI c d) (by simp)
    have hmx : (minI c d).lo = min c.lo d.lo := by simp [minI, imin_eq]
    rw [hmx] at hm
    rcases List.mem_cons.1 hI with rfl | hI
    · omega
    rcases List.mem_cons.1 hI with rfl | hI
    · omega
    · exact ih.2 I (by simp [hI])

/-- If each value of `g` on `S` is at most a real enclosed by some candidate, the `maxI` fold of the
candidates encloses a real (its upper end) dominating `g` on `S`. -/
private theorem exists_of_foldl_maxI {p : ℕ} {L cs : List DI} {c : DI} (hL : L = c :: cs)
    (hne : ∀ I ∈ L, I.lo ≤ I.hi) {S : Set ℝ} {g : ℝ → ℝ}
    (hdom : ∀ t ∈ S, ∃ I ∈ L, ∃ y, Mem p I y ∧ g t ≤ y) :
    ∃ M' : ℝ, Mem p (cs.foldl maxI c) M' ∧ ∀ t ∈ S, g t ≤ M' := by
  subst hL
  have hs := foldl_maxI_spec cs c hne
  have h2p := twoPow_cast_pos p
  refine ⟨((cs.foldl maxI c).hi : ℝ) / 2 ^ p,
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hs.1) h2p.le, le_rfl⟩, fun t ht => ?_⟩
  obtain ⟨I, hI, y, hy, hle⟩ := hdom t ht
  exact hle.trans (hy.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hs.2 I hI) h2p.le))

/-- The mirror of `exists_of_foldl_maxI` for a `minI` fold (its lower end). -/
private theorem exists_of_foldl_minI {p : ℕ} {L cs : List DI} {c : DI} (hL : L = c :: cs)
    (hne : ∀ I ∈ L, I.lo ≤ I.hi) {S : Set ℝ} {g : ℝ → ℝ}
    (hdom : ∀ t ∈ S, ∃ I ∈ L, ∃ y, Mem p I y ∧ y ≤ g t) :
    ∃ M' : ℝ, Mem p (cs.foldl minI c) M' ∧ ∀ t ∈ S, M' ≤ g t := by
  subst hL
  have hs := foldl_minI_spec cs c hne
  have h2p := twoPow_cast_pos p
  refine ⟨((cs.foldl minI c).lo : ℝ) / 2 ^ p,
    ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast hs.1) h2p.le⟩, fun t ht => ?_⟩
  obtain ⟨I, hI, y, hy, hle⟩ := hdom t ht
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hs.2 I hI) h2p.le).trans (hy.1.trans hle)

/-! #### The checker's `thrMax`/`thrMin`, restated with named parts -/

/-- `thrMax`'s per-endpoint candidate (`none` = `+∞`). -/
private def oneMx (p : ℕ) (α β c s : DI) : Option DI :=
  if has0 s then
    (if clt (sub α (mul p β c)) zero then
      some (pt (cdiv ((sub α (mul p β c)).hi * twoPow p) (imax s.hi 1))) else none)
  else some (divPos p (sub α (mul p β c)) s)

/-- `thrMax`'s interior candidates. -/
private def extraMx (p : ℕ) (α β ca cb : DI) : List DI :=
  if clt α zero then
    if clt (mul p β β) (mul p α α) && critInNeg p α β ca cb then
      [neg (sqrtNN p (sub (mul p α α) (mul p β β)))]
    else if !(cle (mul p α α) (mul p β β)) && critInNeg p α β ca cb then [zero] else []
  else if has0 α then [zero] else []

/-- `thrMin`'s per-endpoint candidate (`none` = `−∞`). -/
private def oneMn (p : ℕ) (α β c s : DI) : Option DI :=
  if has0 s then
    (if clt zero (sub α (mul p β c)) then
      some (pt (fdiv ((sub α (mul p β c)).lo * twoPow p) (imax s.hi 1))) else none)
  else some (divPos p (sub α (mul p β c)) s)

/-- `thrMin`'s interior candidates. -/
private def extraMn (p : ℕ) (α β ca cb : DI) : List DI :=
  if clt zero α then
    if clt (mul p β β) (mul p α α) && critInPos p α β ca cb then
      [sqrtNN p (sub (mul p α α) (mul p β β))]
    else if !(cle (mul p α α) (mul p β β)) && critInPos p α β ca cb then [zero] else []
  else if has0 α then [zero] else []

private theorem thrMax_some {p : ℕ} {αI βI ca sa cb sb M : DI} (h : thrMax p αI βI ca sa cb sb = some M) :
    ∃ e1 e2 c cs, oneMx p αI βI ca sa = some e1 ∧ oneMx p αI βI cb sb = some e2 ∧
      [e1] ++ [e2] ++ extraMx p αI βI ca cb = c :: cs ∧ M = cs.foldl maxI c := by
  have key : thrMax p αI βI ca sa cb sb = match oneMx p αI βI ca sa, oneMx p αI βI cb sb with
      | none, _ => none
      | _, none => none
      | some e1, some e2 => some ((e2 :: extraMx p αI βI ca cb).foldl maxI e1) := rfl
  rw [key] at h
  rcases h1 : oneMx p αI βI ca sa with _ | e1
  · rw [h1] at h; exact absurd h (by simp)
  rcases h2 : oneMx p αI βI cb sb with _ | e2
  · rw [h1, h2] at h; exact absurd h (by simp)
  rw [h1, h2] at h
  simp only [Option.some.injEq] at h
  exact ⟨e1, e2, e1, e2 :: extraMx p αI βI ca cb, rfl, rfl, rfl, h.symm⟩

private theorem thrMin_some {p : ℕ} {αI βI ca sa cb sb M : DI} (h : thrMin p αI βI ca sa cb sb = some M) :
    ∃ e1 e2 c cs, oneMn p αI βI ca sa = some e1 ∧ oneMn p αI βI cb sb = some e2 ∧
      [e1] ++ [e2] ++ extraMn p αI βI ca cb = c :: cs ∧ M = cs.foldl minI c := by
  have key : thrMin p αI βI ca sa cb sb = match oneMn p αI βI ca sa, oneMn p αI βI cb sb with
      | none, _ => none
      | _, none => none
      | some e1, some e2 => some ((e2 :: extraMn p αI βI ca cb).foldl minI e1) := rfl
  rw [key] at h
  rcases h1 : oneMn p αI βI ca sa with _ | e1
  · rw [h1] at h; exact absurd h (by simp)
  rcases h2 : oneMn p αI βI cb sb with _ | e2
  · rw [h1, h2] at h; exact absurd h (by simp)
  rw [h1, h2] at h
  simp only [Option.some.injEq] at h
  exact ⟨e1, e2, e1, e2 :: extraMn p αI βI ca cb, rfl, rfl, rfl, h.symm⟩

/-! #### Endpoints: a candidate, or (at a pole) a nearby point where `g` is already small/large -/

private theorem oneMx_ne {p : ℕ} {αI βI c s : DI} {α β cc σ : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hc : Mem p c cc) (hs : Mem p s σ) (hσ : 0 ≤ σ) {e : DI} (h1 : oneMx p αI βI c s = some e) :
    ∀ I ∈ [e], I.lo ≤ I.hi := by
  unfold oneMx at h1
  split_ifs at h1 with hs0 hc0
  · cases h1; simp [pt]
  · cases h1
    simp only [List.mem_singleton]
    rintro I rfl
    exact mem_lo_le_hi (mem_divPos (lo_pos_of_has0_false hs hσ (by simpa using hs0))
      (mem_sub hα (mem_mul hβ hc)) hs)

private theorem oneMn_ne {p : ℕ} {αI βI c s : DI} {α β cc σ : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hc : Mem p c cc) (hs : Mem p s σ) (hσ : 0 ≤ σ) {e : DI} (h1 : oneMn p αI βI c s = some e) :
    ∀ I ∈ [e], I.lo ≤ I.hi := by
  unfold oneMn at h1
  split_ifs at h1 with hs0 hc0
  · cases h1; simp [pt]
  · cases h1
    simp only [List.mem_singleton]
    rintro I rfl
    exact mem_lo_le_hi (mem_divPos (lo_pos_of_has0_false hs hσ (by simpa using hs0))
      (mem_sub hα (mem_mul hβ hc)) hs)

private theorem extraMx_ne {p : ℕ} {αI βI ca cb : DI} {α β : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β) :
    ∀ I ∈ extraMx p αI βI ca cb, I.lo ≤ I.hi := by
  have hs := mem_lo_le_hi (mem_neg (mem_sqrtNN (mem_sub (mem_mul hα hα) (mem_mul hβ hβ))))
  have hz := mem_lo_le_hi (mem_zeroI p)
  unfold extraMx
  split_ifs <;> simp [hs, hz]

private theorem extraMn_ne {p : ℕ} {αI βI ca cb : DI} {α β : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β) :
    ∀ I ∈ extraMn p αI βI ca cb, I.lo ≤ I.hi := by
  have hs := mem_lo_le_hi (mem_sqrtNN (mem_sub (mem_mul hα hα) (mem_mul hβ hβ)))
  have hz := mem_lo_le_hi (mem_zeroI p)
  unfold extraMn
  split_ifs <;> simp [hs, hz]

/-- The left endpoint of `thrMax`: either `g(a)` is enclosed below a candidate, or `a = 0` is a pole with
negative numerator and some `a' ∈ (0, t)` already has `g(a') < g(t)`. -/
private theorem endL_max {p : ℕ} {αI βI ca sa : DI} {α β a b : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hca : Mem p ca (cos a)) (hsa : Mem p sa (sin a)) (ha0 : 0 ≤ a) (hbπ : b ≤ π)
    {e : DI} (h1 : oneMx p αI βI ca sa = some e) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ a', a ≤ a' ∧ a' < t ∧ 0 < sin a' ∧
      (gfun α β a' < gfun α β t ∨ ∃ I ∈ [e], ∃ y, Mem p I y ∧ gfun α β a' ≤ y) := by
  have hnum : Mem p (sub αI (mul p βI ca)) (α - β * cos a) := mem_sub hα (mem_mul hβ hca)
  have hsa0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [ht.1, ht.2])
  unfold oneMx at h1
  split_ifs at h1 with hs hc
  · cases h1
    rcases hsa0.lt_or_eq with hpos | hzero
    · exact ⟨a, le_rfl, ht.1, hpos,
        Or.inr ⟨_, by simp, _, mem_ptI p _, pole_max hnum hsa hpos hc⟩⟩
    · have ha : a = 0 := by
        rcases ha0.lt_or_eq with h | h
        · exact absurd hzero.symm (sin_pos_of_pos_of_lt_pi h (by linarith [ht.1, ht.2])).ne'
        · exact h.symm
      subst ha
      have hneg : α - β < 0 := by
        have := lt_of_clt hnum (mem_zeroI p) hc
        simpa using this
      obtain ⟨a', ha', hle⟩ := exists_gfun_le_near_zero hneg (gfun α β t - 1) t ht.1
      exact ⟨a', ha'.1.le, ha'.2, sin_pos_of_pos_of_lt_pi ha'.1 (by linarith [ht.2, ha'.2]),
        Or.inl (by linarith)⟩
  · cases h1
    have hlo := lo_pos_of_has0_false hsa hsa0 (by simpa using hs)
    exact ⟨a, le_rfl, ht.1, hsa.pos_of_lo_pos hlo,
      Or.inr ⟨_, by simp, _, mem_divPos hlo hnum hsa, le_rfl⟩⟩

/-- The right endpoint of `thrMax` (the pole there is `b = π`, numerator `α + β`). -/
private theorem endR_max {p : ℕ} {αI βI cb sb : DI} {α β a b : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hcb : Mem p cb (cos b)) (hsb : Mem p sb (sin b)) (ha0 : 0 ≤ a) (hbπ : b ≤ π)
    {e : DI} (h1 : oneMx p αI βI cb sb = some e) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ b', t < b' ∧ b' ≤ b ∧ 0 < sin b' ∧
      (gfun α β b' < gfun α β t ∨ ∃ I ∈ [e], ∃ y, Mem p I y ∧ gfun α β b' ≤ y) := by
  have hnum : Mem p (sub αI (mul p βI cb)) (α - β * cos b) := mem_sub hα (mem_mul hβ hcb)
  have hsb0 : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, ht.2]) hbπ
  unfold oneMx at h1
  split_ifs at h1 with hs hc
  · cases h1
    rcases hsb0.lt_or_eq with hpos | hzero
    · exact ⟨b, ht.2, le_rfl, hpos,
        Or.inr ⟨_, by simp, _, mem_ptI p _, pole_max hnum hsb hpos hc⟩⟩
    · have hb : b = π := by
        rcases hbπ.lt_or_eq with h | h
        · exact absurd hzero.symm (sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ht.2]) h).ne'
        · exact h
      subst hb
      have hneg : α + β < 0 := by
        have := lt_of_clt hnum (mem_zeroI p) hc
        simpa using this
      obtain ⟨b', hb', hle⟩ := exists_gfun_le_near_pi hneg (gfun α β t - 1) t ht.2
      exact ⟨b', hb'.1, hb'.2.le, sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hb'.1]) hb'.2,
        Or.inl (by linarith)⟩
  · cases h1
    have hlo := lo_pos_of_has0_false hsb hsb0 (by simpa using hs)
    exact ⟨b, ht.2, le_rfl, hsb.pos_of_lo_pos hlo,
      Or.inr ⟨_, by simp, _, mem_divPos hlo hnum hsb, le_rfl⟩⟩

/-- The left endpoint of `thrMin` (the mirror of `endL_max`). -/
private theorem endL_min {p : ℕ} {αI βI ca sa : DI} {α β a b : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hca : Mem p ca (cos a)) (hsa : Mem p sa (sin a)) (ha0 : 0 ≤ a) (hbπ : b ≤ π)
    {e : DI} (h1 : oneMn p αI βI ca sa = some e) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ a', a ≤ a' ∧ a' < t ∧ 0 < sin a' ∧
      (gfun α β t < gfun α β a' ∨ ∃ I ∈ [e], ∃ y, Mem p I y ∧ y ≤ gfun α β a') := by
  have hnum : Mem p (sub αI (mul p βI ca)) (α - β * cos a) := mem_sub hα (mem_mul hβ hca)
  have hsa0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [ht.1, ht.2])
  unfold oneMn at h1
  split_ifs at h1 with hs hc
  · cases h1
    rcases hsa0.lt_or_eq with hpos | hzero
    · exact ⟨a, le_rfl, ht.1, hpos,
        Or.inr ⟨_, by simp, _, mem_ptI p _, pole_min hnum hsa hpos hc⟩⟩
    · have ha : a = 0 := by
        rcases ha0.lt_or_eq with h | h
        · exact absurd hzero.symm (sin_pos_of_pos_of_lt_pi h (by linarith [ht.1, ht.2])).ne'
        · exact h.symm
      subst ha
      have hpos : 0 < α - β := by
        have := lt_of_clt (mem_zeroI p) hnum hc
        simpa using this
      obtain ⟨a', ha', hle⟩ := exists_le_gfun_near_zero hpos (gfun α β t + 1) t ht.1
      exact ⟨a', ha'.1.le, ha'.2, sin_pos_of_pos_of_lt_pi ha'.1 (by linarith [ht.2, ha'.2]),
        Or.inl (by linarith)⟩
  · cases h1
    have hlo := lo_pos_of_has0_false hsa hsa0 (by simpa using hs)
    exact ⟨a, le_rfl, ht.1, hsa.pos_of_lo_pos hlo,
      Or.inr ⟨_, by simp, _, mem_divPos hlo hnum hsa, le_rfl⟩⟩

/-- The right endpoint of `thrMin` (the mirror of `endR_max`). -/
private theorem endR_min {p : ℕ} {αI βI cb sb : DI} {α β a b : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hcb : Mem p cb (cos b)) (hsb : Mem p sb (sin b)) (ha0 : 0 ≤ a) (hbπ : b ≤ π)
    {e : DI} (h1 : oneMn p αI βI cb sb = some e) {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ b', t < b' ∧ b' ≤ b ∧ 0 < sin b' ∧
      (gfun α β t < gfun α β b' ∨ ∃ I ∈ [e], ∃ y, Mem p I y ∧ y ≤ gfun α β b') := by
  have hnum : Mem p (sub αI (mul p βI cb)) (α - β * cos b) := mem_sub hα (mem_mul hβ hcb)
  have hsb0 : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, ht.2]) hbπ
  unfold oneMn at h1
  split_ifs at h1 with hs hc
  · cases h1
    rcases hsb0.lt_or_eq with hpos | hzero
    · exact ⟨b, ht.2, le_rfl, hpos,
        Or.inr ⟨_, by simp, _, mem_ptI p _, pole_min hnum hsb hpos hc⟩⟩
    · have hb : b = π := by
        rcases hbπ.lt_or_eq with h | h
        · exact absurd hzero.symm (sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ht.2]) h).ne'
        · exact h
      subst hb
      have hpos : 0 < α + β := by
        have := lt_of_clt (mem_zeroI p) hnum hc
        simpa using this
      obtain ⟨b', hb', hle⟩ := exists_le_gfun_near_pi hpos (gfun α β t + 1) t ht.2
      exact ⟨b', hb'.1, hb'.2.le, sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hb'.1]) hb'.2,
        Or.inl (by linarith)⟩
  · cases h1
    have hlo := lo_pos_of_has0_false hsb hsb0 (by simpa using hs)
    exact ⟨b, ht.2, le_rfl, hsb.pos_of_lo_pos hlo,
      Or.inr ⟨_, by simp, _, mem_divPos hlo hnum hsb, le_rfl⟩⟩

/-! #### The interior: `rem:union-general`'s one-critical-point fact -/

/-- Away from the critical maximum, `g` on `[a', b']` is at most an endpoint value. -/
private theorem gfun_le_ends {α β a' b' t : ℝ} (ha0 : 0 ≤ a') (hbπ : b' ≤ π) (hsa : 0 < sin a')
    (hsb : 0 < sin b') (ht : t ∈ Icc a' b')
    (hcase : 0 ≤ α ∨ α ^ 2 ≤ β ^ 2 ∨ β / α < cos b' ∨ cos a' < β / α) :
    gfun α β t ≤ max (gfun α β a') (gfun α β b') := by
  have hab : a' ≤ b' := ht.1.trans ht.2
  rcases le_or_gt 0 α with hα | hα
  · exact gfun_le_max_of_nonneg hα ha0 hab hbπ hsa hsb ht
  rcases le_or_gt (α ^ 2) (β ^ 2) with hsq | hsq
  · exact gfun_le_max_of_neg_of_sq_le hα hsq ha0 hab hbπ hsa hsb ht
  rcases hcase with h | h | h
  · exact absurd h (not_le.2 hα)
  · exact absurd h (not_le.2 hsq)
  · exact gfun_le_max_of_neg_of_crit_out hα hsq h ha0 hab hbπ hsa hsb ht

/-- Away from the critical minimum, `g` on `[a', b']` is at least an endpoint value. -/
private theorem ends_le_gfun {α β a' b' t : ℝ} (ha0 : 0 ≤ a') (hbπ : b' ≤ π) (hsa : 0 < sin a')
    (hsb : 0 < sin b') (ht : t ∈ Icc a' b')
    (hcase : α ≤ 0 ∨ α ^ 2 ≤ β ^ 2 ∨ β / α < cos b' ∨ cos a' < β / α) :
    min (gfun α β a') (gfun α β b') ≤ gfun α β t := by
  have hab : a' ≤ b' := ht.1.trans ht.2
  rcases le_or_gt α 0 with hα | hα
  · exact min_le_gfun_of_nonpos hα ha0 hab hbπ hsa hsb ht
  rcases le_or_gt (α ^ 2) (β ^ 2) with hsq | hsq
  · exact min_le_gfun_of_pos_of_sq_le hα hsq ha0 hab hbπ hsa hsb ht
  rcases hcase with h | h | h
  · exact absurd h (not_le.2 hα)
  · exact absurd h (not_le.2 hsq)
  · exact min_le_gfun_of_pos_of_crit_out hα hsq h ha0 hab hbπ hsa hsb ht

/-- `thrMax` bounds the supremum of `g_{α,β}` over the open interval: some value `M*` in the returned
interval dominates `g` there (`none` claims nothing). -/
theorem thrMax_sound {p : ℕ} {αI βI ca sa cb sb : DI} {α β a b : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hca : Mem p ca (cos a)) (hsa : Mem p sa (sin a)) (hcb : Mem p cb (cos b)) (hsb : Mem p sb (sin b))
    (ha0 : 0 ≤ a) (hab : a < b) (hbπ : b ≤ π) {M : DI} (h : thrMax p αI βI ca sa cb sb = some M) :
    ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo a b, gfun α β t ≤ M' := by
  obtain ⟨e1, e2, c, cs, h1, h2, hL, rfl⟩ := thrMax_some h
  have hsa0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  have hsb0 : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith) hbπ
  have hne : ∀ I ∈ [e1] ++ [e2] ++ extraMx p αI βI ca cb, I.lo ≤ I.hi := by
    intro I hI
    simp only [List.mem_append] at hI
    rcases hI with (hI | hI) | hI
    · exact oneMx_ne hα hβ hca hsa hsa0 h1 I hI
    · exact oneMx_ne hα hβ hcb hsb hsb0 h2 I hI
    · exact extraMx_ne hα hβ I hI
  refine exists_of_foldl_maxI hL hne fun t ht => ?_
  have hmemX : ∀ I ∈ extraMx p αI βI ca cb, I ∈ [e1] ++ [e2] ++ extraMx p αI βI ca cb :=
    fun I hI => List.mem_append_right _ hI
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨a', ha'1, ha'2, hsa', hA⟩ := endL_max hα hβ hca hsa ha0 hbπ h1 ht
  obtain ⟨b', hb'1, hb'2, hsb', hB⟩ := endR_max hα hβ hcb hsb ha0 hbπ h2 ht
  have hcosa : cos a' ≤ cos a := cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [ht.2]) ha'1
  have hcosb : cos b ≤ cos b' := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) hbπ hb'2
  -- an endpoint bound on `g(t)` is dominated by an endpoint candidate
  have hends : (0 ≤ α ∨ α ^ 2 ≤ β ^ 2 ∨ β / α < cos b' ∨ cos a' < β / α) →
      ∃ I ∈ [e1] ++ [e2] ++ extraMx p αI βI ca cb, ∃ y, Mem p I y ∧ gfun α β t ≤ y := by
    intro hcase
    have hle := gfun_le_ends (ha0.trans ha'1) (hb'2.trans hbπ) hsa' hsb' ⟨ha'2.le, hb'1.le⟩ hcase
    rcases le_max_iff.1 hle with hle | hle
    · rcases hA with hA | ⟨I, hI, y, hy, hAy⟩
      · exact absurd hle (not_le.2 hA)
      · exact ⟨I, List.mem_append_left _ (List.mem_append_left _ hI), y, hy, hle.trans hAy⟩
    · rcases hB with hB | ⟨I, hI, y, hy, hBy⟩
      · exact absurd hle (not_le.2 hB)
      · exact ⟨I, List.mem_append_left _ (List.mem_append_right _ hI), y, hy, hle.trans hBy⟩
  have hsqrt : Mem p (neg (sqrtNN p (sub (mul p αI αI) (mul p βI βI)))) (-√(α ^ 2 - β ^ 2)) := by
    have := mem_neg (mem_sqrtNN (mem_sub (mem_mul hα hα) (mem_mul hβ hβ)))
    simpa only [sq] using this
  by_cases hneg : clt αI zero = true
  · have hα0 : α < 0 := lt_of_clt hα (mem_zeroI p) hneg
    by_cases hsq : α ^ 2 ≤ β ^ 2
    · exact hends (Or.inr (Or.inl hsq))
    push Not at hsq
    have hbound := gfun_le_neg_sqrt hα0 hsq.le hst
    by_cases hcin : critInNeg p αI βI ca cb = true
    · have hcle : cle (mul p αI αI) (mul p βI βI) = false := by
        by_contra hc
        have := le_of_cle (mem_mul hα hα) (mem_mul hβ hβ) (by simpa using hc)
        nlinarith
      by_cases hclt : clt (mul p βI βI) (mul p αI αI) = true
      · exact ⟨_, hmemX _ (by simp [extraMx, hneg, hclt, hcin]), _, hsqrt, hbound⟩
      · refine ⟨zero, hmemX _ (by simp [extraMx, hneg, hclt, hcin, hcle]), 0, mem_zeroI p, ?_⟩
        exact hbound.trans (neg_nonpos.2 (Real.sqrt_nonneg _))
    · have hr : Mem p (divPos p (neg βI) (neg αI)) (β / α) := by
        have := mem_divPos (neg_lo_pos_of_clt hneg) (mem_neg hβ) (mem_neg hα)
        rwa [neg_div_neg_eq] at this
      have hor : clt (divPos p (neg βI) (neg αI)) cb = true ∨ clt ca (divPos p (neg βI) (neg αI)) = true := by
        unfold critInNeg at hcin
        cases h1 : clt (divPos p (neg βI) (neg αI)) cb <;> cases h2 : clt ca (divPos p (neg βI) (neg αI)) <;> simp [h1, h2] at hcin ⊢
      rcases hor with hc | hc
      · exact hends (Or.inr (Or.inr (Or.inl ((lt_of_clt hr hcb hc).trans_le hcosb))))
      · exact hends (Or.inr (Or.inr (Or.inr (hcosa.trans_lt (lt_of_clt hca hr hc)))))
  · by_cases h0 : has0 αI = true
    · have hz : zero ∈ extraMx p αI βI ca cb := by simp [extraMx, hneg, h0]
      rcases le_or_gt 0 α with hα0 | hα0
      · exact hends (Or.inl hα0)
      rcases le_or_gt (α ^ 2) (β ^ 2) with hsq | hsq
      · exact hends (Or.inr (Or.inl hsq))
      refine ⟨zero, hmemX _ hz, 0, mem_zeroI p, ?_⟩
      exact (gfun_le_neg_sqrt hα0 hsq.le hst).trans (neg_nonpos.2 (Real.sqrt_nonneg _))
    · exact hends (Or.inl (hα.pos_of_lo_pos (lo_pos_of_not_clt_not_has0 hneg h0)).le)

theorem thrMin_sound {p : ℕ} {αI βI ca sa cb sb : DI} {α β a b : ℝ} (hα : Mem p αI α) (hβ : Mem p βI β)
    (hca : Mem p ca (cos a)) (hsa : Mem p sa (sin a)) (hcb : Mem p cb (cos b)) (hsb : Mem p sb (sin b))
    (ha0 : 0 ≤ a) (hab : a < b) (hbπ : b ≤ π) {M : DI} (h : thrMin p αI βI ca sa cb sb = some M) :
    ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo a b, M' ≤ gfun α β t := by
  obtain ⟨e1, e2, c, cs, h1, h2, hL, rfl⟩ := thrMin_some h
  have hsa0 : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  have hsb0 : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (by linarith) hbπ
  have hne : ∀ I ∈ [e1] ++ [e2] ++ extraMn p αI βI ca cb, I.lo ≤ I.hi := by
    intro I hI
    simp only [List.mem_append] at hI
    rcases hI with (hI | hI) | hI
    · exact oneMn_ne hα hβ hca hsa hsa0 h1 I hI
    · exact oneMn_ne hα hβ hcb hsb hsb0 h2 I hI
    · exact extraMn_ne hα hβ I hI
  refine exists_of_foldl_minI hL hne fun t ht => ?_
  have hmemX : ∀ I ∈ extraMn p αI βI ca cb, I ∈ [e1] ++ [e2] ++ extraMn p αI βI ca cb :=
    fun I hI => List.mem_append_right _ hI
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨a', ha'1, ha'2, hsa', hA⟩ := endL_min hα hβ hca hsa ha0 hbπ h1 ht
  obtain ⟨b', hb'1, hb'2, hsb', hB⟩ := endR_min hα hβ hcb hsb ha0 hbπ h2 ht
  have hcosa : cos a' ≤ cos a := cos_le_cos_of_nonneg_of_le_pi ha0 (by linarith [ht.2]) ha'1
  have hcosb : cos b ≤ cos b' := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) hbπ hb'2
  have hends : (α ≤ 0 ∨ α ^ 2 ≤ β ^ 2 ∨ β / α < cos b' ∨ cos a' < β / α) →
      ∃ I ∈ [e1] ++ [e2] ++ extraMn p αI βI ca cb, ∃ y, Mem p I y ∧ y ≤ gfun α β t := by
    intro hcase
    have hle := ends_le_gfun (ha0.trans ha'1) (hb'2.trans hbπ) hsa' hsb' ⟨ha'2.le, hb'1.le⟩ hcase
    rcases min_le_iff.1 hle with hle | hle
    · rcases hA with hA | ⟨I, hI, y, hy, hAy⟩
      · exact absurd hle (not_le.2 hA)
      · exact ⟨I, List.mem_append_left _ (List.mem_append_left _ hI), y, hy, hAy.trans hle⟩
    · rcases hB with hB | ⟨I, hI, y, hy, hBy⟩
      · exact absurd hle (not_le.2 hB)
      · exact ⟨I, List.mem_append_left _ (List.mem_append_right _ hI), y, hy, hBy.trans hle⟩
  have hsqrt : Mem p (sqrtNN p (sub (mul p αI αI) (mul p βI βI))) (√(α ^ 2 - β ^ 2)) := by
    have := mem_sqrtNN (mem_sub (mem_mul hα hα) (mem_mul hβ hβ))
    simpa only [sq] using this
  by_cases hpos : clt zero αI = true
  · have hα0 : 0 < α := lt_of_clt (mem_zeroI p) hα hpos
    by_cases hsq : α ^ 2 ≤ β ^ 2
    · exact hends (Or.inr (Or.inl hsq))
    push Not at hsq
    have hbound := sqrt_le_gfun hα0 hsq.le hst
    by_cases hcin : critInPos p αI βI ca cb = true
    · have hcle : cle (mul p αI αI) (mul p βI βI) = false := by
        by_contra hc
        have := le_of_cle (mem_mul hα hα) (mem_mul hβ hβ) (by simpa using hc)
        nlinarith
      by_cases hclt : clt (mul p βI βI) (mul p αI αI) = true
      · exact ⟨_, hmemX _ (by simp [extraMn, hpos, hclt, hcin]), _, hsqrt, hbound⟩
      · refine ⟨zero, hmemX _ (by simp [extraMn, hpos, hclt, hcin, hcle]), 0, mem_zeroI p, ?_⟩
        exact (Real.sqrt_nonneg _).trans hbound
    · have hr : Mem p (divPos p βI αI) (β / α) := mem_divPos (lo_pos_of_clt_zero hpos) hβ hα
      have hor : clt (divPos p βI αI) cb = true ∨ clt ca (divPos p βI αI) = true := by
        unfold critInPos at hcin
        cases h1 : clt (divPos p βI αI) cb <;> cases h2 : clt ca (divPos p βI αI) <;> simp [h1, h2] at hcin ⊢
      rcases hor with hc | hc
      · exact hends (Or.inr (Or.inr (Or.inl ((lt_of_clt hr hcb hc).trans_le hcosb))))
      · exact hends (Or.inr (Or.inr (Or.inr (hcosa.trans_lt (lt_of_clt hca hr hc)))))
  · by_cases h0 : has0 αI = true
    · have hz : zero ∈ extraMn p αI βI ca cb := by simp [extraMn, hpos, h0]
      rcases le_or_gt α 0 with hα0 | hα0
      · exact hends (Or.inl hα0)
      rcases le_or_gt (α ^ 2) (β ^ 2) with hsq | hsq
      · exact hends (Or.inr (Or.inl hsq))
      refine ⟨zero, hmemX _ hz, 0, mem_zeroI p, ?_⟩
      exact (Real.sqrt_nonneg _).trans (sqrt_le_gfun hα0 hsq.le hst)
    · -- neither certainly positive nor possibly `0`: certainly negative
      have hhi : αI.hi < 0 := by
        by_contra hc
        push Not at hc
        by_cases hlo : αI.lo ≤ 0
        · exact h0 (by simp [has0, (ile_iff _ _).2 hlo, (ile_iff _ _).2 hc])
        · exact hpos (by unfold clt; rw [ile_iff]; simp only [zero]; omega)
      have : α < 0 := hα.lt_of_hi_lt (mem_zeroI p) (by simp only [zero]; omega)
      exact hends (Or.inl this.le)

/-- A sound panel context for the box `b` and the node angle `x`: the four edge angles (sound, and equal
AS REAL ANGLES to the box's — the walk hands a parent's `Ang` to a child box whose `(n, D)` are doubled,
so the equality cannot be one of the integer fields), and the level-1 extrema bounding `T_i` on the open
`t`-interval. -/
structure CtxSound (p : ℕ) (T : Tgt) (fs : List (List Rat')) (x : ℝ) (b : Box) (c : Ctx) : Prop where
  ta : AngSound p c.ta
  tb : AngSound p c.tb
  ua : AngSound p c.ua
  ub : AngSound p c.ub
  ta_eq : angR c.ta.n c.ta.D = b.ta
  tb_eq : angR c.tb.n c.tb.D = b.tb
  ua_eq : angR c.ua.n c.ua.D = b.ua
  ub_eq : angR c.ub.n c.ub.D = b.ub
  Tmax : ∀ i < T.k, ∀ M, c.Tmax.getD i none = some M →
    ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo b.ta b.tb, T1R (fs.getD i []) x t ≤ M'
  Tmin : ∀ i < T.k, ∀ M, c.Tmin.getD i none = some M →
    ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo b.ta b.tb, M' ≤ T1R (fs.getD i []) x t

private theorem getD_map_range {γ δ : Type} (g : γ → Option δ) (f : ℕ → γ) {k i : ℕ} (hi : i < k) :
    (((List.range k).map f).map g).getD i none = g (f i) := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem angR_le_pi {n D : ℕ} (hD : 0 < D) (hn : n ≤ D) : angR n D ≤ π := by
  unfold angR
  rw [mul_div_assoc]
  have h1 : (n : ℝ) / D ≤ 1 := (div_le_one (by exact_mod_cast hD)).2 (by exact_mod_cast hn)
  have h0 : (0 : ℝ) ≤ (n : ℝ) / D := by positivity
  nlinarith [pi_pos]

private theorem angR_lt_succ {n D : ℕ} (hD : 0 < D) : angR n D < angR (n + 1) D := by
  unfold angR
  apply div_lt_div_of_pos_right _ (by exact_mod_cast hD)
  push_cast
  nlinarith [pi_pos]

/-- `level1` is sound on any `t`-interval with sound ends. -/
theorem level1_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs) {x : ℝ}
    {cosx : DI} (hx : Mem p cosx (cos x)) {ta tb : Ang} (hta : AngSound p ta) (htb : AngSound p tb)
    (hlt : angR ta.n ta.D < angR tb.n tb.D) :
    (∀ i < T.k, ∀ M, (level1 p T cosx ta tb).1.getD i none = some M →
      ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo (angR ta.n ta.D) (angR tb.n tb.D), T1R (fs.getD i []) x t ≤ M') ∧
    (∀ i < T.k, ∀ M, (level1 p T cosx ta tb).2.getD i none = some M →
      ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo (angR ta.n ta.D) (angR tb.n tb.D), M' ≤ T1R (fs.getD i []) x t) := by
  have ha0 : 0 ≤ angR ta.n ta.D := by unfold angR; positivity
  have hbπ : angR tb.n tb.D ≤ π := angR_le_pi htb.D_pos htb.n_le
  constructor
  · intro i hi M hM
    simp only [level1, getD_map_range (Prod.fst) _ hi] at hM
    exact thrMax_sound (mem_mul (hT.A i hi) hx) (hT.B1 i hi) hta.c hta.s htb.c htb.s ha0 hlt hbπ hM
  · intro i hi M hM
    simp only [level1, getD_map_range (Prod.snd) _ hi] at hM
    exact thrMin_sound (mem_mul (hT.A i hi) hx) (hT.B1 i hi) hta.c hta.s htb.c htb.s ha0 hlt hbπ hM

theorem ctxOf_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs)
    {x : ℝ} {cosx : DI} (hx : Mem p cosx (cos x)) {b : Box} (hq : b.q < b.dq) (hr : b.r < b.dr) :
    CtxSound p T fs x b (ctxOf p T cosx b) := by
  have hdq : 0 < b.dq := by omega
  have hdr : 0 < b.dr := by omega
  have hl1 := level1_sound hT hx (angOf_sound hdq hq.le) (angOf_sound hdq hq) (angR_lt_succ hdq)
  exact {
    ta := angOf_sound hdq hq.le
    tb := angOf_sound hdq hq
    ua := angOf_sound hdr hr.le
    ub := angOf_sound hdr hr
    ta_eq := rfl
    tb_eq := rfl
    ua_eq := rfl
    ub_eq := rfl
    Tmax := hl1.1
    Tmin := hl1.2 }

/-- `level2`: `τ⁺_i`/`τ⁻_i` bound the slice thresholds on the open panel. -/
theorem level2_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs) {x : ℝ} {b : Box}
    {c : Ctx} (hc : CtxSound p T fs x b c) (hq : b.q < b.dq) (hr : b.r < b.dr) :
    ∀ i < T.k, ∀ t ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub,
      (∀ τ, (level2 p T c.Tmax c.Tmin c.ua c.ub).1.getD i none = some τ →
        tauR (fs.getD i []) x t u ≤ (τ : ℝ) / 2 ^ p) ∧
      (∀ τ, (level2 p T c.Tmax c.Tmin c.ua c.ub).2.getD i none = some τ →
        (τ : ℝ) / 2 ^ p ≤ tauR (fs.getD i []) x t u) := by
  -- `b.q < b.dq` is not used: the `t`-bounds come from the context's level-1 extrema.
  have _ := hq
  intro i hi t ht u hu
  have hdr : 0 < b.dr := by omega
  have hua0 : 0 ≤ b.ua := by unfold Box.ua angR; positivity
  have huab : b.ua < b.ub := angR_lt_succ hdr
  have hubπ : b.ub ≤ π := angR_le_pi hdr hr
  have hsu : 0 < sin u :=
    sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, hu.1])
  have hN := hT.N2_pos i hi
  have hNlo : 0 < (getI T.N2 i).lo := by have := hT.N2_lo i hi; omega
  have huac := hc.ua.c
  have huas := hc.ua.s
  have hubc := hc.ub.c
  have hubs := hc.ub.s
  rw [hc.ua_eq] at huac huas
  rw [hc.ub_eq] at hubc hubs
  set f := fs.getD i []
  have htau : tauR f x t u = gfun (T1R f x t) (ratVal (f.getD 1 ratZero)) u / ‖ptW3 f‖ := by
    unfold tauR tauFun T1R gfun
    rw [div_div, mul_comm (sin u)]
  have hmono : ∀ {y z : ℝ}, y ≤ z →
      gfun y (ratVal (f.getD 1 ratZero)) u / ‖ptW3 f‖ ≤ gfun z (ratVal (f.getD 1 ratZero)) u / ‖ptW3 f‖ := by
    intro y z hyz
    unfold gfun
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hsu.le) hN.le
  constructor
  · intro τ hτ
    simp only [level2, getD_map_range (Prod.fst) _ hi] at hτ
    rcases htm : c.Tmax.getD i none with _ | tm
    · rw [htm] at hτ; exact absurd hτ (by simp)
    rw [htm] at hτ
    dsimp only at hτ
    rcases htp : thrMax p tm (getI T.B2 i) c.ua.c c.ua.s c.ub.c c.ub.s with _ | tp
    · rw [htp] at hτ; exact absurd hτ (by simp)
    rw [htp] at hτ
    dsimp only at hτ
    simp only [Option.some.injEq] at hτ
    subst hτ
    obtain ⟨M', hM', hT1⟩ := hc.Tmax i hi tm htm
    obtain ⟨M2, hM2, hg⟩ := thrMax_sound hM' (hT.B2 i hi) huac huas hubc hubs hua0 huab hubπ htp
    have hdiv := mem_divPos hNlo hM2 (hT.N2 i hi)
    rw [htau]
    calc _ ≤ gfun M' (ratVal (f.getD 1 ratZero)) u / ‖ptW3 f‖ := hmono (hT1 t ht)
      _ ≤ M2 / ‖ptW3 f‖ := div_le_div_of_nonneg_right (hg u hu) hN.le
      _ ≤ _ := hdiv.2
  · intro τ hτ
    simp only [level2, getD_map_range (Prod.snd) _ hi] at hτ
    rcases htm : c.Tmin.getD i none with _ | tm
    · rw [htm] at hτ; exact absurd hτ (by simp)
    rw [htm] at hτ
    dsimp only at hτ
    rcases htp : thrMin p tm (getI T.B2 i) c.ua.c c.ua.s c.ub.c c.ub.s with _ | tp
    · rw [htp] at hτ; exact absurd hτ (by simp)
    rw [htp] at hτ
    dsimp only at hτ
    simp only [Option.some.injEq] at hτ
    subst hτ
    obtain ⟨M', hM', hT1⟩ := hc.Tmin i hi tm htm
    obtain ⟨M2, hM2, hg⟩ := thrMin_sound hM' (hT.B2 i hi) huac huas hubc hubs hua0 huab hubπ htp
    have hdiv := mem_divPos hNlo hM2 (hT.N2 i hi)
    rw [htau]
    calc _ ≤ M2 / ‖ptW3 f‖ := hdiv.1
      _ ≤ gfun M' (ratVal (f.getD 1 ratZero)) u / ‖ptW3 f‖ := div_le_div_of_nonneg_right (hg u hu) hN.le
      _ ≤ _ := hmono (hT1 t ht)

/-- `capInt` encloses the closed-form panel integral of `τ_i` (`CapIntReal.capIntClosed`). -/
theorem capInt_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs)
    {x : ℝ} {cosx : DI} (hx : Mem p cosx (cos x)) {b : Box} {c : Ctx} (hc : CtxSound p T fs x b c)
    {w5 : DI} (hw5 : Mem p w5 (C5 b.tb - C5 b.ta)) {i : ℕ} (hi : i < T.k) :
    Mem p (capInt p T cosx c.ta c.tb c.ua c.ub w5 i)
      (capIntClosed (‖ptVec (fs.getD i [])‖ * cos x) (ratVal ((fs.getD i []).getD 0 ratZero))
        (ratVal ((fs.getD i []).getD 1 ratZero)) ‖ptW3 (fs.getD i [])‖ b.ta b.tb b.ua b.ub) := by
  have hta := hc.ta
  have htb := hc.tb
  have h4a := c4_sound hta
  have h4b := c4_sound htb
  have htas := hta.s
  have htbs := htb.s
  have huac := hc.ua.c
  have huas := hc.ua.s
  have hubc := hc.ub.c
  have hubs := hc.ub.s
  rw [hc.ta_eq] at h4a htas
  rw [hc.tb_eq] at h4b htbs
  rw [hc.ua_eq] at huac huas
  rw [hc.ub_eq] at hubc hubs
  have hpi := mem_piI p
  have hpilo : 0 < (piI p).lo := by have := one_le_piI_lo p; omega
  have h2pi : Mem p (twoPiI p) (π + π) := mem_add hpi hpi
  have h2pilo : 0 < (twoPiI p).lo := by unfold twoPiI add; dsimp only; omega
  have hNlo : 0 < (getI T.N2 i).lo := by have := hT.N2_lo i hi; omega
  have hα := mem_mul (hT.A i hi) hx
  have hdC4 := mem_sub h4b h4a
  have hs3 := mem_sub (mem_mul (mem_mul htbs htbs) htbs) (mem_mul (mem_mul htas htas) htas)
  have hdcp := mem_sub huac hubc
  have hds2 := mem_sub (mem_mul hubs hubs) (mem_mul huas huas)
  have hfirst := mem_mul hdcp (mem_sub (mem_mul (mem_ofRat p 3 (by norm_num : 0 < 4)) (mem_mul hα hdC4))
    (mem_divPos h2pilo (mem_mul (hT.B1 i hi) hs3) h2pi))
  have hsecond := mem_divPos hpilo (mem_mul (mem_mul (hT.B2 i hi) hw5) hds2) hpi
  have h := mem_divPos hNlo (mem_sub hfirst hsecond) (hT.N2 i hi)
  convert h using 1
  · rfl
  · unfold capIntClosed
    push_cast
    ring

/-! ### 4. The leaf

#### 4a. What the entries certify

A `Cap` entry stands for a set `S` (the cap at `τ⁺`, or the slice cap at one point of the panel): its
term `v` is consumed by the leaf, its `a.hi` bounds `μ(S)`, and when it carries a lens threshold `τ`,
`S ⊆ capT w τ` and `sn ∋ √(1 − τ²)`. A pair-table entry bounds an overlap and may certify it null; a
triple-table entry bounds a triple intersection from below. -/

/-- What a `Cap` entry certifies about the set `S` it stands for, with centre `w`. -/
structure CapSound (p : ℕ) (c : Cap) (w : E 3) (S : Set Sph) : Prop where
  w_unit : ‖w‖ = 1
  sub : ∀ t, c.tau = some t → S ⊆ capT w ((t : ℝ) / 2 ^ p)
  meas : (omega 3).real S ≤ (c.a.hi : ℝ) / 2 ^ p
  sn : ∀ t, c.tau = some t → Mem p c.sn (√(1 - ((t : ℝ) / 2 ^ p) ^ 2))

/-- A pair-table entry `(i, j, L, ov)` is sound for the sets `S`: `L/2^p` bounds `μ(S i ∩ S j)`, and
`ov = false` certifies a null overlap. -/
def PairESound (p : ℕ) (S : ℕ → Set Sph) (e : PairE) : Prop :=
  (omega 3).real (S e.1 ∩ S e.2.1) ≤ (e.2.2.1 : ℝ) / 2 ^ p ∧
    (e.2.2.2 = false → omega 3 (S e.1 ∩ S e.2.1) = 0)

/-- A triple-table entry `(i, j, k, v)` is sound for the sets `S`: `v/2^p ≤ μ(S i ∩ S j ∩ S k)`. -/
def TriESound (p : ℕ) (S : ℕ → Set Sph) (e : TriE) : Prop :=
  (e.2.2.2 : ℝ) / 2 ^ p ≤ (omega 3).real (S e.1 ∩ S e.2.1 ∩ S e.2.2.1)

/-- A verified shipped bracket encloses the `arccos`. -/
theorem acShip_sound {p : ℕ} {Z : DI} {z : ℝ} (hZ : Mem p Z z) {ylo yhi : Int} {Y : DI}
    (h : acShip p Z ylo yhi = some Y) : Mem p Y (arccos z) := by
  unfold acShip at h
  dsimp only at h
  split_ifs at h with hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨h0, h01⟩, h1π⟩, hclo⟩, hchi⟩ := hg
  simp only [Option.some.injEq] at h
  subst h
  have hc1 := (Fast.mem_sinCosPt p ylo).2
  have hc2 := (Fast.mem_sinCosPt p yhi).2
  have hB : z ≤ cos ((ylo : ℝ) / 2 ^ p) := hZ.le_of_hi_le hc1 ((ile_iff _ _).1 hclo)
  have hA : cos ((yhi : ℝ) / 2 ^ p) ≤ z := hc2.le_of_hi_le hZ ((ile_iff _ _).1 hchi)
  have hy0 : (0 : ℝ) ≤ (ylo : ℝ) / 2 ^ p := Fast.nonneg_of_ile h0
  have hyπ : (yhi : ℝ) / 2 ^ p ≤ π := Fast.le_pi_of_ile h1π
  have hlohi : (ylo : ℝ) / 2 ^ p ≤ (yhi : ℝ) / 2 ^ p :=
    div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 h01) (twoPow_cast_pos p).le
  exact Fast.arccos_mem_of_cos hy0 (hlohi.trans hyπ) (hy0.trans hlohi) hyπ hB hA

private theorem mem_oneI (p : ℕ) : Mem p (ofInt p 1) 1 := by
  simpa using mem_ofInt p 1

private theorem mem_m1I (p : ℕ) : Mem p ⟨isub 0 (twoPow p), isub 0 (twoPow p)⟩ (-1) := by
  have h := (twoPow_cast_pos p).ne'
  unfold Mem
  simp only [isub_eq, zero_sub, Int.cast_neg, twoPow_cast, neg_div, div_self h]
  exact ⟨le_rfl, le_rfl⟩

private theorem mem_halfI (p : ℕ) : Mem p (halfOf (twoPow p)) (1 / 2) := by
  have h2 : (0 : Int) < 2 := by norm_num
  have h1 := fdiv_le (n := twoPow p) h2
  have h3 := le_cdiv (n := twoPow p) h2
  simp only [twoPow_cast, Int.cast_ofNat] at h1 h3
  have hp := twoPow_cast_pos p
  unfold Mem halfOf
  constructor
  · rw [div_le_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]; linarith

private theorem twoPiI_lo_pos (p : ℕ) : 0 < (twoPiI p).lo := by
  have h := twoPow_pos p
  have h1 : (1 : Int) ≤ 314159265358979323846 * twoPow p / 10 ^ 20 := by
    rw [Int.le_ediv_iff_mul_le (by norm_num)]; omega
  unfold twoPiI add piI fdiv
  simp only
  omega

private theorem mem_twoPiI (p : ℕ) : Mem p (twoPiI p) (2 * π) := by
  rw [two_mul]; exact mem_add (mem_piI p) (mem_piI p)

/-- Both factors of a certainly positive product of square roots are positive. -/
private theorem sqrt_pos_of_mul {p : ℕ} {I : DI} {x y : ℝ} (hI : Mem p I (√x * √y)) (h : ile 1 I.lo = true) :
    0 < x ∧ 0 < y := by
  rw [ile_iff] at h
  have hpos := hI.pos_of_lo_pos (by omega)
  have hx : 0 < √x := by
    rcases (Real.sqrt_nonneg x).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
  have hy : 0 < √y := by
    rcases (Real.sqrt_nonneg y).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hpos; exact absurd hpos (lt_irrefl _)
  exact ⟨Real.sqrt_pos.1 hx, Real.sqrt_pos.1 hy⟩

private theorem mem_Ioo_of_sq {x : ℝ} (h : 0 < 1 - x ^ 2) : x ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by nlinarith, by nlinarith⟩

/-- What a pair result certifies (the two clauses of `pairLens_sound`, as one predicate on the result). -/
private def PRGood (p : ℕ) (A B : Cap) (wa wb : E 3) (Sa Sb : Set Sph) : PR → Prop
  | .lens L ov _ => (omega 3).real (Sa ∩ Sb) ≤ (L : ℝ) / 2 ^ p ∧ (ov = false → omega 3 (Sa ∩ Sb) = 0)
  | .cover _ => ∃ ta tb, A.tau = some ta ∧ B.tau = some tb ∧
      capT wa ((ta : ℝ) / 2 ^ p) ∪ capT wb ((tb : ℝ) / 2 ^ p) = univ
  | .fail => True

/-- **One pair is sound**: a `.lens` result bounds the overlap of the two sets (null when `ov = false`),
and a `.cover` result certifies that the two threshold caps cover `S²`. -/
theorem pairLens_sound {p : ℕ} {T : Tgt} {A B : Cap} {wa wb : E 3} {Sa Sb : Set Sph}
    (hA : CapSound p A wa Sa) (hB : CapSound p B wb Sb)
    (hg : Mem p (get2 T.cosd A.i B.i) ⟪wa, wb⟫)
    (hr : Mem p (get2 T.sind A.i B.i) (√(1 - ⟪wa, wb⟫ ^ 2))) (brs : List Br) :
    (∀ L ov rest, pairLens p T A B brs = .lens L ov rest →
      (omega 3).real (Sa ∩ Sb) ≤ (L : ℝ) / 2 ^ p ∧ (ov = false → omega 3 (Sa ∩ Sb) = 0)) ∧
    (∀ rest, pairLens p T A B brs = .cover rest →
      ∃ ta tb, A.tau = some ta ∧ B.tau = some tb ∧
        capT wa ((ta : ℝ) / 2 ^ p) ∪ capT wb ((tb : ℝ) / 2 ^ p) = univ) := by
  suffices H : PRGood p A B wa wb Sa Sb (pairLens p T A B brs) by
    refine ⟨fun L ov rest h => ?_, fun rest h => ?_⟩ <;> rw [h] at H <;> exact H
  have hSa : (omega 3).real (Sa ∩ Sb) ≤ (A.a.hi : ℝ) / 2 ^ p :=
    (measureReal_mono inter_subset_left).trans hA.meas
  have hSb : (omega 3).real (Sa ∩ Sb) ≤ (B.a.hi : ℝ) / 2 ^ p :=
    (measureReal_mono inter_subset_right).trans hB.meas
  have hfb : (omega 3).real (Sa ∩ Sb) ≤ ((imin A.a.hi B.a.hi : Int) : ℝ) / 2 ^ p := by
    rw [imin_eq, min_cast_div]; exact le_min hSa hSb
  have lensOK : ∀ (L : Int) rest, (omega 3).real (Sa ∩ Sb) ≤ (L : ℝ) / 2 ^ p →
      PRGood p A B wa wb Sa Sb (.lens L true rest) := fun L rest h => ⟨h, fun h' => by cases h'⟩
  unfold pairLens
  rcases hta : A.tau with _ | ta <;> rcases htb : B.tau with _ | tb
  · exact lensOK _ _ hfb
  · exact lensOK _ _ hSb
  · exact lensOK _ _ hSa
  have hsa := hA.sn ta hta
  have hsb := hB.sn tb htb
  have hdA := mem_mul hsa hr
  have hdB := mem_mul hsb hr
  have hdE := mem_mul hsa hsb
  have hnumA := mem_sub (mem_ptI p tb) (mem_mul (mem_ptI p ta) hg)
  have hnumB := mem_sub (mem_ptI p ta) (mem_mul (mem_ptI p tb) hg)
  have hnumE := mem_sub hg (mem_mul (mem_ptI p ta) (mem_ptI p tb))
  have hsub : (omega 3).real (Sa ∩ Sb) ≤
      (omega 3).real (capT wa ((ta : ℝ) / 2 ^ p) ∩ capT wb ((tb : ℝ) / 2 ^ p)) :=
    measureReal_mono (inter_subset_inter (hA.sub ta hta) (hB.sub tb htb))
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact lensOK _ _ hfb
    | exact lensOK _ _ hSa
    | exact lensOK _ _ hSb
    | skip
  all_goals
    simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at h1
    obtain ⟨hdA1, hdB1⟩ := h1
    obtain ⟨hτa, hg1⟩ := sqrt_pos_of_mul hdA hdA1
    obtain ⟨hτb, -⟩ := sqrt_pos_of_mul hdB hdB1
    rw [ile_iff] at hdA1 hdB1
    have hkA := mem_divPos (by omega) hnumA hdA
    have hkB := mem_divPos (by omega) hnumB hdB
  · -- both boundary circles miss the other cap: a null overlap
    rw [Bool.and_eq_true] at h2
    have hnull := omega_inter_eq_zero_of_miss_miss hA.w_unit hB.w_unit (mem_Ioo_of_sq hτa)
      (mem_Ioo_of_sq hτb) (mem_Ioo_of_sq hg1) (le_of_cle (mem_oneI p) hkA h2.1)
      (le_of_cle (mem_oneI p) hkB h2.2)
    have h0 : omega 3 (Sa ∩ Sb) = 0 :=
      measure_mono_null (inter_subset_inter (hA.sub ta hta) (hB.sub tb htb)) hnull
    refine ⟨?_, fun _ => h0⟩
    rw [measureReal_def, h0]
    simp
  · -- each boundary circle lies inside the other cap: the two caps cover `S²`
    rw [Bool.and_eq_true] at h5
    exact ⟨ta, tb, hta, htb, capT_union_eq_univ_of_inside_inside hA.w_unit hB.w_unit
      (mem_Ioo_of_sq hτa) (mem_Ioo_of_sq hτb) (mem_Ioo_of_sq hg1) (le_of_cle hkA (mem_m1I p) h5.1)
      (le_of_cle hkB (mem_m1I p) h5.2)⟩
  · -- crossing circles: the two-cap lens formula with the shipped `arccos` brackets
    simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at h6 h7 h8
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := h6
    rw [ile_iff] at h7
    have hke := mem_divPos (by omega) hnumE hdE
    have k1 : kab ⟪wa, wb⟫ ((tb : ℝ) / 2 ^ p) ((ta : ℝ) / 2 ^ p) ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_clt (mem_m1I p) hkA c1, lt_of_clt hkA (mem_oneI p) c2⟩
    have k2 : kba ⟪wa, wb⟫ ((tb : ℝ) / 2 ^ p) ((ta : ℝ) / 2 ^ p) ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_clt (mem_m1I p) hkB c3, lt_of_clt hkB (mem_oneI p) c4⟩
    have k3 : efun ⟪wa, wb⟫ ((tb : ℝ) / 2 ^ p) ((ta : ℝ) / 2 ^ p) ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_clt (mem_m1I p) hke h8.1, lt_of_clt hke (mem_oneI p) h8.2⟩
    have hlens := lens_eq_Phi hA.w_unit hB.w_unit (mem_Ioo_of_sq hτa) (mem_Ioo_of_sq hτb)
      (mem_Ioo_of_sq hg1) k1 k2 k3
    split
    · trivial
    · split_ifs
      · split
        · rename_i bA bB E hbA hbB hE
          have mA := acShip_sound hkA hbA
          have mB := acShip_sound hkB hbB
          have mE := acShip_sound hke hE
          have mt := mem_add (mem_add (mem_mul (mem_ptI p ta) mA) (mem_mul (mem_ptI p tb) mB)) mE
          have mL := mem_sub (mem_halfI p) (mem_divPos (twoPiI_lo_pos p) mt (mem_twoPiI p))
          refine lensOK _ _ ?_
          rw [imin_eq, imax_eq, min_cast_div, max_cast_div]
          refine le_min (hsub.trans ?_) ?_
          · rw [hlens]
            exact le_trans mL.2 (le_max_left _ _)
          · exact hfb
        · trivial
      · trivial

/-- **The pair table is sound**: for pairs each sound for the sets `S` with centres `w` (and the target's
`cos d`, `sin d` enclosing theirs), every entry of an `.inr` table is sound, and `.inl true` exhibits a
pair whose threshold caps cover `S²`. -/
theorem allLens_sound {p : ℕ} {T : Tgt} (coverOk : Bool) (w : ℕ → E 3)
    (S : ℕ → Set Sph) :
    ∀ (prs : List (Cap × Cap)) (brs : List Br) (acc : List PairE),
      (∀ pr ∈ prs, CapSound p pr.1 (w pr.1.i) (S pr.1.i) ∧ CapSound p pr.2 (w pr.2.i) (S pr.2.i) ∧
        Mem p (get2 T.cosd pr.1.i pr.2.i) ⟪w pr.1.i, w pr.2.i⟫ ∧
        Mem p (get2 T.sind pr.1.i pr.2.i) (√(1 - ⟪w pr.1.i, w pr.2.i⟫ ^ 2))) →
      (∀ e ∈ acc, PairESound p S e) →
      (∀ tbl, allLens p T coverOk prs brs acc = .inr tbl → ∀ e ∈ tbl, PairESound p S e) ∧
      (allLens p T coverOk prs brs acc = .inl true → ∃ pr ∈ prs, ∃ ta tb,
        pr.1.tau = some ta ∧ pr.2.tau = some tb ∧
        capT (w pr.1.i) ((ta : ℝ) / 2 ^ p) ∪ capT (w pr.2.i) ((tb : ℝ) / 2 ^ p) = univ) := by
  intro prs
  induction prs with
  | nil =>
    intro brs acc _ hacc
    rw [allLens]
    split_ifs
    · refine ⟨?_, ?_⟩
      · intro tbl h
        cases h
        exact hacc
      · intro h
        cases h
    · refine ⟨?_, ?_⟩
      · intro tbl h
        cases h
      · intro h
        cases h
  | cons pr rest ih =>
    intro brs acc hprs hacc
    obtain ⟨a, b⟩ := pr
    obtain ⟨hA, hB, hg, hr⟩ : CapSound p a (w a.i) (S a.i) ∧ CapSound p b (w b.i) (S b.i) ∧
        Mem p (get2 T.cosd a.i b.i) ⟪w a.i, w b.i⟫ ∧
        Mem p (get2 T.sind a.i b.i) (√(1 - ⟪w a.i, w b.i⟫ ^ 2)) := hprs (a, b) (by simp)
    have hrest := fun pr (h : pr ∈ rest) => hprs pr (List.mem_cons_of_mem _ h)
    have hP := pairLens_sound hA hB hg hr brs
    -- the recursive call with one more sound entry; a cover found later is a cover of this list
    have step : ∀ brs' e, PairESound p S e →
        (∀ tbl, allLens p T coverOk rest brs' (e :: acc) = .inr tbl → ∀ e ∈ tbl, PairESound p S e) ∧
        (allLens p T coverOk rest brs' (e :: acc) = .inl true → ∃ pr ∈ (a, b) :: rest, ∃ ta tb,
          pr.1.tau = some ta ∧ pr.2.tau = some tb ∧
          capT (w pr.1.i) ((ta : ℝ) / 2 ^ p) ∪ capT (w pr.2.i) ((tb : ℝ) / 2 ^ p) = univ) := by
      intro brs' e he
      have H := ih brs' (e :: acc) hrest (by
        intro e' he'
        rcases List.mem_cons.1 he' with rfl | h
        · exact he
        · exact hacc e' h)
      refine ⟨H.1, fun h => ?_⟩
      obtain ⟨pr, hpr, hcov⟩ := H.2 h
      exact ⟨pr, List.mem_cons_of_mem _ hpr, hcov⟩
    rw [allLens]
    rcases hpl : pairLens p T a b brs with ⟨L, ov, brs'⟩ | ⟨rest'⟩ | _
    · exact step brs' _ (hP.1 L ov brs' hpl)
    · cases coverOk
      · have hfb : (omega 3).real (S a.i ∩ S b.i) ≤ ((imin a.a.hi b.a.hi : Int) : ℝ) / 2 ^ p := by
          rw [imin_eq, min_cast_div]
          exact le_min ((measureReal_mono inter_subset_left).trans hA.meas)
            ((measureReal_mono inter_subset_right).trans hB.meas)
        exact step brs _ ⟨hfb, fun h => by cases h⟩
      · refine ⟨?_, ?_⟩
        · intro tbl h
          cases h
        · intro _
          exact ⟨(a, b), by simp, hP.2 rest' hpl⟩
    · refine ⟨?_, ?_⟩
      · intro tbl h
        cases h
      · intro h
        cases h

theorem lensOf_sound {p : ℕ} {S : ℕ → Set Sph} {tbl : List PairE} (h : ∀ e ∈ tbl, PairESound p S e)
    (i j : ℕ) : (omega 3).real (S i ∩ S j) ≤ (lensOf p tbl i j : ℝ) / 2 ^ p := by
  unfold lensOf
  rcases hf : findPair tbl i j with _ | e
  · rw [twoPow_cast, div_self (twoPow_cast_pos p).ne', omega_eq_omegaOf]
    exact measureReal_le_one
  · unfold findPair at hf
    have hmem := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]; exact (h e hmem).1
    · rw [← ha, ← hb, Set.inter_comm]; exact (h e hmem).1

theorem ovOf_sound {p : ℕ} {S : ℕ → Set Sph} {tbl : List PairE} (h : ∀ e ∈ tbl, PairESound p S e)
    (i j : ℕ) (hov : ovOf tbl i j = false) : omega 3 (S i ∩ S j) = 0 := by
  unfold ovOf at hov
  rcases hf : findPair tbl i j with _ | e
  · simp [hf] at hov
  · simp only [hf] at hov
    unfold findPair at hf
    have hmem := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]; exact (h e hmem).2 hov
    · rw [← ha, ← hb, Set.inter_comm]; exact (h e hmem).2 hov

theorem quadOf_sound {p : ℕ} {S : ℕ → Set Sph} {tbl : List PairE} (h : ∀ e ∈ tbl, PairESound p S e)
    (s r r' r'' : ℕ) :
    (omega 3).real (S s ∩ S r ∩ S r' ∩ S r'') ≤ (quadOf p tbl s r r' r'' : ℝ) / 2 ^ p := by
  have hpos := twoPow_cast_pos p
  have key : ∀ a b, S s ∩ S r ∩ S r' ∩ S r'' ⊆ S a ∩ S b →
      (omega 3).real (S s ∩ S r ∩ S r' ∩ S r'') * 2 ^ p ≤ (lensOf p tbl a b : ℝ) := fun a b hsub => by
    rw [← le_div_iff₀ hpos]
    exact (measureReal_mono hsub).trans (lensOf_sound h a b)
  unfold quadOf
  simp only [imin_eq, Int.cast_min]
  rw [le_div_iff₀ hpos]
  refine le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min ?_ ?_) <;> apply key <;>
    intro x hx <;> simp only [Set.mem_inter_iff] at hx ⊢ <;> tauto

/-- The triple intersection does not depend on the order of its indices (`sort3`). -/
theorem inter3_sort3 (S : ℕ → Set Sph) (s r r' : ℕ) :
    S s ∩ S r ∩ S r' = S (sort3 s r r').1 ∩ S (sort3 s r r').2.1 ∩ S (sort3 s r r').2.2 := by
  simp only [sort3]
  have h1 : min s (min r r') = s ∨ min s (min r r') = r ∨ min s (min r r') = r' := by omega
  have h2 : s + r + r' - min s (min r r') - max s (max r r') = s ∨
      s + r + r' - min s (min r r') - max s (max r r') = r ∨
      s + r + r' - min s (min r r') - max s (max r r') = r' := by omega
  have h3 : max s (max r r') = s ∨ max s (max r r') = r ∨ max s (max r r') = r' := by omega
  have hs : s = min s (min r r') ∨ s = s + r + r' - min s (min r r') - max s (max r r') ∨
      s = max s (max r r') := by omega
  have hr : r = min s (min r r') ∨ r = s + r + r' - min s (min r r') - max s (max r r') ∨
      r = max s (max r r') := by omega
  have hr' : r' = min s (min r r') ∨ r' = s + r + r' - min s (min r r') - max s (max r r') ∨
      r' = max s (max r r') := by omega
  ext x
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨xs, xr⟩, xr'⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases h1 with e | e | e <;> rw [e] <;> assumption
    · rcases h2 with e | e | e <;> rw [e] <;> assumption
    · rcases h3 with e | e | e <;> rw [e] <;> assumption
  · rintro ⟨⟨xa, xb⟩, xc⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases hs with e | e | e <;> rw [e] <;> assumption
    · rcases hr with e | e | e <;> rw [e] <;> assumption
    · rcases hr' with e | e | e <;> rw [e] <;> assumption

private theorem norm_unitW3_of_pos {g : List Rat'} (hg : 0 < ‖ptW3 g‖) : ‖unitW3 g‖ = 1 := by
  unfold unitW3
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg.ne']

/-- The inscribed cap's centre, padded to a point list: `ptW3 (0 :: 0 :: cs)` reads the three
rationals `cs`, and `unitW3` of it is the unit centre `ĉ`. -/
private theorem cap3_centre {cs : List Rat'} (hcs : cs.length = 3) (hcd : ∀ a ∈ cs, 0 < a.2) :
    (ratZero :: ratZero :: cs).length = 5 ∧ ∀ a ∈ ratZero :: ratZero :: cs, 0 < a.2 := by
  refine ⟨by simp [hcs], ?_⟩
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · simp [ratZero]
  rcases List.mem_cons.1 ha with rfl | ha
  · simp [ratZero]
  exact hcd a ha

private theorem mem_cap3_nc (p : ℕ) {cs : List Rat'} (hcs : cs.length = 3) (hcd : ∀ a ∈ cs, 0 < a.2) :
    Mem p (sqrtNN p (ratToDI p (ratDot cs cs))) ‖ptW3 (ratZero :: ratZero :: cs)‖ := by
  obtain ⟨hl, hd⟩ := cap3_centre hcs hcd
  rw [norm_ptW3 hl hd]
  exact mem_sqrtNN (mem_ratToDI p (ratDot_spec cs cs hcd hcd).1)

/-- One index `m` of an inscribed cap: the checker's two tests for `m` put the cap `capT ĉ (cos ρ)` inside
`S m`. -/
private theorem cap3_index_sub {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs)
    {tmax : List (Option Int)} {S : ℕ → Set Sph}
    (htmax : ∀ m t, tmax.getD m none = some t →
      m < T.k ∧ capT (unitW3 (fs.getD m [])) ((t : ℝ) / 2 ^ p) ⊆ S m)
    {cs : List Rat'} (hcs : cs.length = 3) (hcd : ∀ a ∈ cs, 0 < a.2) {rho : Int}
    (hρ0 : ile 0 rho = true) (hρπ : ile rho (piI p).lo = true) {m : ℕ} {t : Int}
    (ht : tmax.getD m none = some t) {nc cd : DI} (hnc : nc = sqrtNN p (ratToDI p (ratDot cs cs)))
    (hcdI : cd = divPos p (ratToDI p (ratDot cs (T.w3.getD m []))) (mul p nc (getI T.N2 m)))
    (hden : ile 1 (mul p nc (getI T.N2 m)).lo = true)
    (hsum : ile 0 (add cd (Fast.sinCosPt p rho).2).lo = true)
    (hcont : ile t (sub (mul p cd (Fast.sinCosPt p rho).2)
      (mul p (sqrtNN p (sub (ofInt p 1) (mul p cd cd))) (Fast.sinCosPt p rho).1)).lo = true) :
    capT (unitW3 (ratZero :: ratZero :: cs)) (cos ((rho : ℝ) / 2 ^ p)) ⊆ S m := by
  obtain ⟨hm, hS⟩ := htmax m t ht
  have hmf : m < fs.length := hT.k_eq ▸ hm
  have hfmem : fs.getD m [] ∈ fs := by
    rw [List.getD_eq_getElem _ _ hmf]; exact List.getElem_mem hmf
  obtain ⟨hfl, hfd⟩ := hT.wf _ hfmem
  have hw3 : T.w3.getD m [] = (fs.getD m []).drop 2 := by rw [hT.w3_eq, getD_map_lt _ hmf [] []]
  obtain ⟨hCl, hCd⟩ := cap3_centre hcs hcd
  have mnc : Mem p nc ‖ptW3 (ratZero :: ratZero :: cs)‖ := hnc ▸ mem_cap3_nc p hcs hcd
  have mden := mem_mul mnc (hT.N2 m hm)
  have hwd : ∀ a ∈ (fs.getD m []).drop 2, 0 < a.2 := fun a ha => hfd a (List.mem_of_mem_drop ha)
  have mdot : Mem p (ratToDI p (ratDot cs (T.w3.getD m [])))
      ⟪ptW3 (ratZero :: ratZero :: cs), ptW3 (fs.getD m [])⟫ := by
    rw [hw3, inner_ptW3 hCl hfl hCd hfd]
    exact mem_ratToDI p (ratDot_spec cs _ hcd hwd).1
  rw [ile_iff] at hden hsum hcont
  have mcd : Mem p cd ⟪unitW3 (ratZero :: ratZero :: cs), unitW3 (fs.getD m [])⟫ := by
    rw [hcdI, inner_unitW3]; exact mem_divPos (by omega) mdot mden
  have msd := mem_sqrt_one_sub mcd
  obtain ⟨msr, mcr⟩ := Fast.mem_sinCosPt p rho
  have hw0 := hT.N2_pos m hm
  have hpos := mden.pos_of_lo_pos (by omega)
  have hc0 : 0 < ‖ptW3 (ratZero :: ratZero :: cs)‖ := by
    rcases (norm_nonneg (ptW3 (ratZero :: ratZero :: cs))).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
  have h1 := (mem_add mcd mcr).nonneg_of_lo_nonneg hsum
  have h2 : (t : ℝ) / 2 ^ p ≤ ⟪unitW3 (ratZero :: ratZero :: cs), unitW3 (fs.getD m [])⟫ *
      cos ((rho : ℝ) / 2 ^ p) - √(1 - ⟪unitW3 (ratZero :: ratZero :: cs), unitW3 (fs.getD m [])⟫ ^ 2) *
      sin ((rho : ℝ) / 2 ^ p) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hcont) (twoPow_cast_pos p).le).trans
      (mem_sub (mem_mul mcd mcr) (mem_mul msd msr)).1
  exact (capT_cos_subset (norm_unitW3_of_pos hc0) (norm_unitW3_of_pos hw0) (Fast.nonneg_of_ile hρ0)
    (Fast.le_pi_of_ile hρπ) h1 h2).trans hS

/-- **An inscribed cap is sound**: with `S m ⊇ capT ŵ_m τ⁺_m` for every `m` carrying a threshold in
`tmax`, a verified entry bounds the triple intersection from below. -/
theorem cap3Verify_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')}
    (hT : TgtSound p T fs) {tmax : List (Option Int)} (S : ℕ → Set Sph)
    (htmax : ∀ m t, tmax.getD m none = some t →
      m < T.k ∧ capT (unitW3 (fs.getD m [])) ((t : ℝ) / 2 ^ p) ⊆ S m)
    {C : Cap3} {e : TriE} (h : cap3Verify p T tmax C = some e) : TriESound p S e := by
  unfold cap3Verify at h
  dsimp only at h
  split at h
  · cases h
  rename_i g0
  split at h
  · cases h
  rename_i g1
  split at h
  · cases h
  rename_i g2
  rw [Option.ite_some_none_eq_some] at h
  obtain ⟨g3, rfl⟩ := h
  simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at g0 g1 g2 g3
  obtain ⟨⟨hi, hj⟩, hk⟩ := g3
  have hcs : C.c.length = 3 := by simpa using g0.1
  have hcd : ∀ a ∈ C.c, 0 < a.2 := by
    have h' := g0.2
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h'
    exact fun a ha => Nat.pos_of_ne_zero (h' a ha)
  -- each of the three caps contains the inscribed cap `capT ĉ (cos ρ)`
  have si : capT (unitW3 (ratZero :: ratZero :: C.c))
      (cos ((isub C.rho (twoPow (p - RHO_MARGIN_LOG2)) : ℝ) / 2 ^ p)) ⊆ S C.i := by
    split at hi
    · exact absurd hi Bool.false_ne_true
    · rename_i t ht
      split_ifs at hi with q1 q2
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at q2 hi
      exact cap3_index_sub hT htmax hcs hcd g1.1 g1.2 ht rfl rfl q2 hi.1 hi.2
  have sj : capT (unitW3 (ratZero :: ratZero :: C.c))
      (cos ((isub C.rho (twoPow (p - RHO_MARGIN_LOG2)) : ℝ) / 2 ^ p)) ⊆ S C.j := by
    split at hj
    · exact absurd hj Bool.false_ne_true
    · rename_i t ht
      split_ifs at hj with q1 q2
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at q2 hj
      exact cap3_index_sub hT htmax hcs hcd g1.1 g1.2 ht rfl rfl q2 hj.1 hj.2
  have sk : capT (unitW3 (ratZero :: ratZero :: C.c))
      (cos ((isub C.rho (twoPow (p - RHO_MARGIN_LOG2)) : ℝ) / 2 ^ p)) ⊆ S C.k := by
    split at hk
    · exact absurd hk Bool.false_ne_true
    · rename_i t ht
      split_ifs at hk with q1 q2
      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at q2 hk
      exact cap3_index_sub hT htmax hcs hcd g1.1 g1.2 ht rfl rfl q2 hk.1 hk.2
  -- its area `(1 − cos ρ)/2` bounds the triple intersection from below
  obtain ⟨-, mcr⟩ := Fast.mem_sinCosPt p (isub C.rho (twoPow (p - RHO_MARGIN_LOG2)))
  rw [ile_iff] at g2
  have hc0 : 0 < ‖ptW3 (ratZero :: ratZero :: C.c)‖ :=
    (mem_cap3_nc p hcs hcd).pos_of_lo_pos (by omega)
  set ρ : ℝ := ((isub C.rho (twoPow (p - RHO_MARGIN_LOG2)) : Int) : ℝ) / 2 ^ p with hρ
  have hcap := omega_capT (norm_unitW3_of_pos hc0) (τ := cos ρ) ⟨neg_one_le_cos _, cos_le_one _⟩
  have hp2 := twoPow_cast_pos p
  have hf := fdiv_le (n := twoPow p - (Fast.sinCosPt p (isub C.rho (twoPow (p - RHO_MARGIN_LOG2)))).2.hi)
    (by norm_num : (0 : Int) < 2)
  push_cast [twoPow_cast] at hf
  have hcr := (le_div_iff₀ hp2).1 mcr.2
  unfold TriESound
  dsimp only
  rw [← inter3_sort3]
  calc _ ≤ (1 - cos ρ) / 2 := by
        rw [div_le_iff₀ hp2]
        linarith
    _ = (omega 3).real (capT (unitW3 (ratZero :: ratZero :: C.c)) (cos ρ)) := hcap.symm
    _ ≤ _ := measureReal_mono (subset_inter (subset_inter si sj) sk)

theorem cap3All_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')}
    (hT : TgtSound p T fs) {tmax : List (Option Int)} (S : ℕ → Set Sph)
    (htmax : ∀ m t, tmax.getD m none = some t →
      m < T.k ∧ capT (unitW3 (fs.getD m [])) ((t : ℝ) / 2 ^ p) ⊆ S m)
    {Cs : List Cap3} {trips : List TriE} (h : cap3All p T tmax Cs = some trips) :
    ∀ e ∈ trips, TriESound p S e := by
  induction Cs generalizing trips with
  | nil =>
    simp only [cap3All, Option.some.injEq] at h
    subst h
    simp
  | cons C Cs ih =>
    simp only [cap3All] at h
    split at h
    · rename_i e0 es h1 h2
      cases h
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact cap3Verify_sound hT S htmax h1
      · exact ih h2 e he
    · cases h

theorem triOf_sound {p : ℕ} {S : ℕ → Set Sph} {trips : List TriE} (h : ∀ e ∈ trips, TriESound p S e)
    (s r r' : ℕ) : (triOf trips s r r' : ℝ) / 2 ^ p ≤ (omega 3).real (S s ∩ S r ∩ S r') := by
  unfold triOf
  simp only
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hk := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    rw [inter3_sort3 S s r r', ← h1, ← h2, ← h3]
    exact h e hmem
  · rw [Int.cast_zero, zero_div]
    exact measureReal_nonneg

/-! #### 4b. The sequential sum: the checker's `seqGo` against `BonfReal.seqR` -/

/-- The terms of the sequential sum: each index with the indices before it. -/
def seqTerms : List ℕ → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | s :: rest, prev => (s, prev) :: seqTerms rest (s :: prev)

/-- `seqR` as a sum over its terms. -/
theorem seqR_eq_sum (a : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (tri : ℕ → ℕ → ℕ → ℝ) (quad : ℕ → ℕ → ℕ → ℕ → ℝ)
    (ov : ℕ → ℕ → Bool) (useTri : Bool) :
    ∀ (ord prev : List ℕ) (acc : ℝ), seqR a L tri quad ov useTri ord prev acc =
      acc + ((seqTerms ord prev).map fun e =>
        max (a e.1 - overlapR L tri quad useTri e.1 (e.2.filter (ov e.1))) 0).sum := by
  intro ord
  induction ord with
  | nil => intro prev acc; simp [seqR, seqTerms]
  | cons s rest ih =>
    intro prev acc
    rw [seqR, ih, seqTerms, List.map_cons, List.sum_cons, add_assoc]

/-- The overlap term is linear in its three tables. -/
theorem overlapR_smul (lam : ℝ) (L : ℕ → ℕ → ℝ) (tri : ℕ → ℕ → ℕ → ℝ) (quad : ℕ → ℕ → ℕ → ℕ → ℝ)
    (useTri : Bool) (s : ℕ) (prior : List ℕ) :
    overlapR (fun i j => lam * L i j) (fun i j k => lam * tri i j k) (fun i j k l => lam * quad i j k l)
      useTri s prior = lam * overlapR L tri quad useTri s prior := by
  unfold overlapR
  simp only [List.sum_map_mul_left]
  rcases prior with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> cases useTri <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] <;> ring

/-- A left fold of lens values, cast to `ℝ`, is the starting value plus the sum of the cast lenses. -/
private theorem foldl_lens_cast (p : ℕ) (tbl : List PairE) (s : ℕ) :
    ∀ (prior : List ℕ) (a : Int), ((prior.foldl (fun t r => t + lensOf p tbl s r) a : Int) : ℝ) =
      (a : ℝ) + (prior.map fun r => (lensOf p tbl s r : ℝ)).sum
  | [], a => by simp
  | r :: rs, a => by
    rw [List.foldl_cons, foldl_lens_cast p tbl s rs, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- The checker's overlap term, cast to `ℝ`, is `overlapR` of its tables. -/
theorem overlapTerm_cast (p : ℕ) (tbl : List PairE) (trips : List TriE) (tri : Bool) (s : ℕ)
    (prior : List ℕ) :
    (overlapTerm p tbl trips tri s prior : ℝ) / 2 ^ p =
      overlapR (fun i j => (lensOf p tbl i j : ℝ) / 2 ^ p) (fun i j k => (triOf trips i j k : ℝ) / 2 ^ p)
        (fun i j k l => (quadOf p tbl i j k l : ℝ) / 2 ^ p) tri s prior := by
  have hpos := twoPow_cast_pos p
  have hsum : ((prior.foldl (fun t r => t + lensOf p tbl s r) 0 : Int) : ℝ) / 2 ^ p =
      (prior.map fun r => (lensOf p tbl s r : ℝ) / 2 ^ p).sum := by
    rw [foldl_lens_cast, Int.cast_zero, zero_add]
    simp only [div_eq_mul_inv, List.sum_map_mul_right]
  unfold overlapTerm overlapR
  cases tri
  · simpa using hsum
  · rcases prior with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp
    · simp
    · simp only [ite_true]
      push_cast
      rw [sub_div, hsum]
    · simp only [ite_true]
      push_cast
      rw [add_div, sub_div, sub_div, sub_div, hsum]
    · simpa using hsum

/-- `(x)₊ / c = (x / c)₊` for `c > 0`. -/
private theorem max_zero_div {x c : ℝ} (hc : 0 < c) : max x 0 / c = max (x / c) 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_nonneg h hc.le)]

/-- The point leaf's sequential sum, cast to `ℝ`, is `seqR` of its caps' terms. -/
theorem seqGo_none_cast (p : ℕ) (tbl : List PairE) (trips : List TriE) (tri : Bool) (a : ℕ → ℝ) :
    ∀ (cs : List Cap) (prev : List ℕ) (acc : Int), (∀ c ∈ cs, a c.i = (c.v : ℝ) / 2 ^ p) →
      (seqGo p none tbl trips tri cs prev acc : ℝ) / 2 ^ p =
        seqR a (fun i j => (lensOf p tbl i j : ℝ) / 2 ^ p) (fun i j k => (triOf trips i j k : ℝ) / 2 ^ p)
          (fun i j k l => (quadOf p tbl i j k l : ℝ) / 2 ^ p) (ovOf tbl) tri (cs.map Cap.i) prev
          ((acc : ℝ) / 2 ^ p) := by
  have hpos := twoPow_cast_pos p
  intro cs
  induction cs with
  | nil => intro prev acc _; simp [seqGo, seqR]
  | cons c cs ih =>
    intro prev acc ha
    simp only [seqGo, List.map_cons, seqR]
    rw [ih (c.i :: prev) _ (fun c' hc' => ha c' (List.mem_cons_of_mem _ hc'))]
    congr 1
    rw [ha c List.mem_cons_self, ← overlapTerm_cast]
    push_cast [imax_eq]
    rw [add_div, max_zero_div hpos, sub_div]

/-- The integrated leaf's sequential sum (overlap terms scaled by the weight `W ∋ λ ≥ 0`, upper ends) is at
most `seqR` with the overlap tables scaled by `λ`. -/
theorem seqGo_some_le (p : ℕ) (tbl : List PairE) (trips : List TriE) (tri : Bool) {W : DI} {lam : ℝ}
    (hW : Mem p W lam) (a : ℕ → ℝ) :
    ∀ (cs : List Cap) (prev : List ℕ) (acc : Int), (∀ c ∈ cs, a c.i = (c.v : ℝ) / 2 ^ p) →
      (seqGo p (some W) tbl trips tri cs prev acc : ℝ) / 2 ^ p ≤
        seqR a (fun i j => lam * ((lensOf p tbl i j : ℝ) / 2 ^ p))
          (fun i j k => lam * ((triOf trips i j k : ℝ) / 2 ^ p))
          (fun i j k l => lam * ((quadOf p tbl i j k l : ℝ) / 2 ^ p)) (ovOf tbl) tri (cs.map Cap.i) prev
          ((acc : ℝ) / 2 ^ p) := by
  have hpos := twoPow_cast_pos p
  intro cs
  induction cs with
  | nil => intro prev acc _; simp [seqGo, seqR]
  | cons c cs ih =>
    intro prev acc ha
    simp only [seqGo, List.map_cons, seqR]
    refine (ih (c.i :: prev) _ (fun c' hc' => ha c' (List.mem_cons_of_mem _ hc'))).trans ?_
    rw [seqR_eq_sum, seqR_eq_sum]
    gcongr ?_ + _
    rw [ha c List.mem_cons_self, overlapR_smul, ← overlapTerm_cast]
    push_cast [imax_eq]
    rw [add_div, max_zero_div hpos, sub_div]
    gcongr _ + max (_ - ?_) 0
    exact (mem_mul hW (mem_point (p := p)
      (overlapTerm p tbl trips tri c.i (prev.filter fun r => ovOf tbl c.i r)))).2

/-- `capsOfOrder` returns the named caps in the shipped order, each from the active list. -/
theorem capsOfOrder_spec (caps : List Cap) :
    ∀ (ord : List ℕ) (cs : List Cap), capsOfOrder caps ord = some cs →
      cs.map Cap.i = ord ∧ ∀ c ∈ cs, c ∈ caps := by
  intro ord
  induction ord with
  | nil =>
    intro cs h
    simp only [capsOfOrder, Option.some.injEq] at h
    subst h
    simp
  | cons i is ih =>
    intro cs h
    rw [capsOfOrder] at h
    split_ifs at h
    rcases hc : caps.find? (fun c => c.i == i) with _ | c <;>
      rcases hcs : capsOfOrder caps is with _ | cs' <;> simp only [hc, hcs, reduceCtorEq] at h
    simp only [Option.some.injEq] at h
    subst h
    have hci := List.find?_some hc
    simp only [beq_iff_eq] at hci
    obtain ⟨h1, h2⟩ := ih cs' hcs
    refine ⟨by simp [hci, h1], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_of_find?_eq_some hc
    · exact h2 x hx

/-! #### 4c. The two leaves and the panel -/

/-- The angles of a nondegenerate box: `0 ≤ t_a ≤ t_b ≤ π`, `u_a ≤ u_b`. -/
private theorem box_angles {b : Box} (hq : b.q < b.dq) (hr : b.r < b.dr) :
    0 ≤ b.ta ∧ b.ta ≤ b.tb ∧ b.tb ≤ π ∧ b.ua ≤ b.ub :=
  ⟨by unfold Box.ta angR; positivity, (angR_lt_succ (by omega)).le, angR_le_pi (by omega) hq,
    (angR_lt_succ (by omega)).le⟩

/-- The `S²` centres of the target are unit vectors. -/
private theorem norm_unitW3 {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs) {i : ℕ}
    (hi : i < T.k) : ‖unitW3 (fs.getD i [])‖ = 1 := by
  unfold unitW3
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hT.N2_pos i hi).ne']

/-- An index carrying a `τ⁺` is an index of the target. -/
private theorem level2_fst_lt {p : ℕ} {T : Tgt} {Tm Tn : List (Option DI)} {ua ub : Ang} {i : ℕ} {t : Int}
    (h : (level2 p T Tm Tn ua ub).1.getD i none = some t) : i < T.k := by
  by_contra hi
  rw [List.getD_eq_default _ _ (by simp [level2]; omega)] at h
  simp at h

/-- An index carrying a `τ⁻` is an index of the target. -/
private theorem level2_snd_lt {p : ℕ} {T : Tgt} {Tm Tn : List (Option DI)} {ua ub : Ang} {i : ℕ} {t : Int}
    (h : (level2 p T Tm Tn ua ub).2.getD i none = some t) : i < T.k := by
  by_contra hi
  rw [List.getD_eq_default _ _ (by simp [level2]; omega)] at h
  simp at h

/-- `A = 1` where the slice caps cover `S²`. -/
private theorem unionAt_eq_one {fs : List (List Rat')} {x t u : ℝ}
    (h : (univ : Set Sph) ⊆ ⋃ i ∈ Finset.range fs.length, capAt fs x t u i) : unionAt fs x t u = 1 := by
  unfold unionAt
  rw [eq_univ_of_univ_subset h, omega_eq_omegaOf, probReal_univ]

private theorem mem_biUnion_range {fs : List (List Rat')} {x t u : ℝ} {i : ℕ} (hi : i < fs.length)
    {z : Sph} (hz : z ∈ capAt fs x t u i) : z ∈ ⋃ i ∈ Finset.range fs.length, capAt fs x t u i :=
  mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, hz⟩

/-- A constant `y ≤ A` on the open panel integrates to at least `λ y` for any `λ ≤ ΔC₅ ΔC₄`. -/
private theorem le_panelInt_of_const {fs : List (List Rat')} {x : ℝ} {b : Box} (hq : b.q < b.dq)
    (hr : b.r < b.dr) {lam y : ℝ} (hlamI : lam ≤ (C5 b.tb - C5 b.ta) * (C4 b.ub - C4 b.ua))
    (hy0 : 0 ≤ y) (hy : ∀ t ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub, y ≤ unionAt fs x t u) :
    lam * y ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
  obtain ⟨h0, h1, h2, h3⟩ := box_angles hq hr
  calc lam * y ≤ ((C5 b.tb - C5 b.ta) * (C4 b.ub - C4 b.ua)) * y := mul_le_mul_of_nonneg_right hlamI hy0
    _ = pint (fun _ _ => y) b.ta b.tb b.ua b.ub := by rw [pint_const]; ring
    _ ≤ pint (unionAt fs x) b.ta b.tb b.ua b.ub :=
      pint_mono h0 h1 h2 h3 (adm_const _ _ _ _ _) (adm_unionAt fs x _ _ _ _) hy
    _ = _ := rfl

/-- The cap of threshold `t/2^p < 1` has area at most the upper end of `capFrac`. -/
private theorem capArea_le_capFrac {p : ℕ} {t : Int} (ht : t < twoPow p) :
    capArea ((t : ℝ) / 2 ^ p) ≤ ((capFrac p t).hi : ℝ) / 2 ^ p := by
  have hp := twoPow_cast_pos p
  have h2 := le_cdiv (n := twoPow p - t) (by norm_num : (0 : Int) < 2)
  simp only [Int.cast_sub, twoPow_cast, Int.cast_ofNat] at h2
  have htr : (t : ℝ) < 2 ^ p := by
    have := (Int.cast_lt (R := ℝ)).2 ht; rwa [twoPow_cast] at this
  have he : (1 - (t : ℝ) / 2 ^ p) / 2 = ((2 ^ p - t) / 2) / 2 ^ p := by field_simp
  unfold capArea capFrac halfOf
  refine (min_le_right _ _).trans (max_le ?_ ?_)
  · exact div_nonneg (by linarith) hp.le
  · rw [he]; exact div_le_div_of_nonneg_right h2 hp.le

/-- The lower end of `capFrac` is at most `(1 − t/2^p)/2`. -/
private theorem capFrac_lo_le (p : ℕ) (t : Int) :
    ((capFrac p t).lo : ℝ) / 2 ^ p ≤ (1 - (t : ℝ) / 2 ^ p) / 2 := by
  have hp := twoPow_cast_pos p
  have h2 := fdiv_le (n := twoPow p - t) (by norm_num : (0 : Int) < 2)
  simp only [Int.cast_sub, twoPow_cast, Int.cast_ofNat] at h2
  have he : (1 - (t : ℝ) / 2 ^ p) / 2 = ((2 ^ p - t) / 2) / 2 ^ p := by field_simp
  unfold capFrac halfOf
  rw [he]; exact div_le_div_of_nonneg_right h2 hp.le

/-- The indices of a `filterMap` producing caps of their own index form a sublist. -/
private theorem filterMap_idx_sublist (f : ℕ → Option Cap) (hf : ∀ i c, f i = some c → c.i = i) :
    ∀ l : List ℕ, ((l.filterMap f).map Cap.i).Sublist l
  | [] => by simp
  | i :: l => by
    rw [List.filterMap_cons]
    rcases h : f i with _ | c
    · exact (filterMap_idx_sublist f hf l).cons i
    · rw [List.map_cons, hf i c h]
      exact (filterMap_idx_sublist f hf l).cons_cons i

/-- Pairs of a list with distinct indices are pairs of its members with distinct indices. -/
private theorem mem_pairsOf : ∀ (l : List Cap) {a b : Cap}, (a, b) ∈ pairsOf l → (l.map Cap.i).Nodup →
    a ∈ l ∧ b ∈ l ∧ a.i ≠ b.i
  | [], _, _, h, _ => by simp [pairsOf] at h
  | c :: rest, a, b, h, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [pairsOf, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b', hb', he⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb', fun he => hnd.1 ?_⟩
      rw [he]; exact List.mem_map_of_mem hb'
    · obtain ⟨h1, h2, h3⟩ := mem_pairsOf rest h hnd.2
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

/-- The active caps of the point leaf. -/
private theorem mem_actA {p : ℕ} {T : Tgt} {tmax : List (Option Int)} {c : Cap}
    (h : c ∈ actA p T tmax) :
    ∃ i t, i < T.k ∧ tmax.getD i none = some t ∧ t < twoPow p ∧
      c = ⟨i, (capFrac p t).lo, some t, capFrac p t, snOf p t⟩ := by
  unfold actA at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, hi, hc⟩ := h
  rw [List.mem_range] at hi
  rcases ht : tmax.getD i none with _ | t <;> simp only [ht] at hc
  · simp at hc
  · split_ifs at hc with hle
    simp only [Option.some.injEq] at hc
    rw [ile_iff] at hle
    exact ⟨i, t, hi, ht, by omega, hc.symm⟩

private theorem actA_nodup (p : ℕ) (T : Tgt) (tmax : List (Option Int)) :
    ((actA p T tmax).map Cap.i).Nodup := by
  refine (filterMap_idx_sublist _ ?_ _).nodup List.nodup_range
  intro i c h
  dsimp only at h
  split at h
  · simp at h
  · split_ifs at h
    simp only [Option.some.injEq] at h
    rw [← h]

/-- The point leaf at the thresholds `τ⁺` (a list of upper ends, `none` = the cap is dropped): its value,
divided by the weight, is at most the area of the union of the ACTIVE caps at `τ⁺`, which is at most
`A(t, u)` on the open panel. Stated directly against the panel integral. -/
theorem leafA_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs)
    {x : ℝ} {b : Box} {c : Ctx} (hc : CtxSound p T fs x b c) (hq : b.q < b.dq) (hr : b.r < b.dr)
    {W : DI} {lam : ℝ} (hW : Mem p W lam) (hlam : 0 ≤ lam)
    (hlamI : lam ≤ (C5 b.tb - C5 b.ta) * (C4 b.ub - C4 b.ua))
    {P : Pan} {v : Int}
    (h : leafA p T W (level2 p T c.Tmax c.Tmin c.ua c.ub).1 P = some v) :
    (v : ℝ) / 2 ^ p ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
  have _ := hlam
  have hp2 := twoPow_cast_pos p
  set tmax := (level2 p T c.Tmax c.Tmin c.ua c.ub).1 with htmax_def
  have hk : T.k = fs.length := hT.k_eq
  have hw : ∀ i < T.k, ‖unitW3 (fs.getD i [])‖ = 1 := fun i hi => norm_unitW3 hT hi
  -- on the open panel the cap at `τ⁺` lies in the slice cap
  have hup : ∀ i t, tmax.getD i none = some t → ∀ t' ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub,
      capT (unitW3 (fs.getD i [])) ((t : ℝ) / 2 ^ p) ⊆ capAt fs x t' u i := fun i t ht t' ht' u hu =>
    capT_anti ((level2_sound hT hc hq hr i (level2_fst_lt ht) t' ht' u hu).1 t ht)
  -- the caps at `τ⁺`
  set C : ℕ → Set Sph := fun i => match tmax.getD i none with
    | some t => capT (unitW3 (fs.getD i [])) ((t : ℝ) / 2 ^ p)
    | none => ∅ with hCdef
  have hCeq : ∀ i t, tmax.getD i none = some t →
      C i = capT (unitW3 (fs.getD i [])) ((t : ℝ) / 2 ^ p) := by
    intro i t ht; simp only [C, ht]
  have hCsub : ∀ i < T.k, ∀ t' ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub, C i ⊆ capAt fs x t' u i := by
    intro i _ t' ht' u hu
    rcases ht : tmax.getD i none with _ | t
    · simp only [C, ht]; exact empty_subset _
    · rw [hCeq i t ht]; exact hup i t ht t' ht' u hu
  have hcap : ∀ a ∈ actA p T tmax, CapSound p a (unitW3 (fs.getD a.i [])) (C a.i) := by
    intro a ha
    obtain ⟨i, t, hi, ht, hlt, rfl⟩ := mem_actA ha
    refine ⟨hw i hi, fun t' ht' => ?_, ?_, fun t' ht' => ?_⟩
    · cases ht'; rw [hCeq i t ht]
    · rw [hCeq i t ht, omega_capT_eq_capArea (hw i hi)]
      exact capArea_le_capFrac hlt
    · cases ht'; exact mem_sqrt_one_sub (mem_ptI p t)
  have hprs : ∀ pr ∈ pairsOf (actA p T tmax),
      CapSound p pr.1 ((fun i => unitW3 (fs.getD i [])) pr.1.i) (C pr.1.i) ∧
      CapSound p pr.2 ((fun i => unitW3 (fs.getD i [])) pr.2.i) (C pr.2.i) ∧
      Mem p (get2 T.cosd pr.1.i pr.2.i)
        ⟪(fun i => unitW3 (fs.getD i [])) pr.1.i, (fun i => unitW3 (fs.getD i [])) pr.2.i⟫ ∧
      Mem p (get2 T.sind pr.1.i pr.2.i)
        (√(1 - ⟪(fun i => unitW3 (fs.getD i [])) pr.1.i,
          (fun i => unitW3 (fs.getD i [])) pr.2.i⟫ ^ 2)) := by
    rintro ⟨a, b'⟩ hab
    obtain ⟨ha, hb, hne⟩ := mem_pairsOf _ hab (actA_nodup p T tmax)
    obtain ⟨i, t, hi, -, -, rfl⟩ := mem_actA ha
    obtain ⟨j, t', hj, -, -, rfl⟩ := mem_actA hb
    exact ⟨hcap _ ha, hcap _ hb, hT.cosd i hi j hj hne, hT.sind i hi j hj hne⟩
  have hAL := allLens_sound true (fun i => unitW3 (fs.getD i [])) C (pairsOf (actA p T tmax)) P.pairs []
    hprs (by simp)
  unfold leafA at h
  dsimp only at h
  rcases hal : allLens p T true (pairsOf (actA p T tmax)) P.pairs [] with hb | tbl
  · rw [hal] at h
    cases hb
    · simp at h
    -- a certified cover by two caps at `τ⁺`
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨⟨a, a'⟩, hpr, ta, tb, hta, htb, hcov⟩ := hAL.2 hal
    obtain ⟨ha, ha', -⟩ := mem_pairsOf _ hpr (actA_nodup p T tmax)
    obtain ⟨i, t, hi, ht, -, rfl⟩ := mem_actA ha
    obtain ⟨j, t', hj, ht', -, rfl⟩ := mem_actA ha'
    cases hta
    cases htb
    have h1 := le_panelInt_of_const (fs := fs) (x := x) hq hr hlamI zero_le_one (fun t1 ht1 u hu => by
      rw [unionAt_eq_one]
      intro z _
      have hz : z ∈ capT (unitW3 (fs.getD i [])) ((ta : ℝ) / 2 ^ p) ∪
          capT (unitW3 (fs.getD j [])) ((tb : ℝ) / 2 ^ p) := by rw [hcov]; trivial
      rcases hz with hz | hz
      · exact mem_biUnion_range (hk ▸ hi) (hup i ta ht t1 ht1 u hu hz)
      · exact mem_biUnion_range (hk ▸ hj) (hup j tb ht' t1 ht1 u hu hz))
    rw [mul_one] at h1
    exact hW.lo_le.trans h1
  rw [hal] at h
  dsimp only at h
  rcases hord : capsOfOrder (actA p T tmax) P.order with _ | ord
  · simp [hord] at h
  rcases htr : cap3All p T tmax P.caps3 with _ | trips
  · simp [hord, htr] at h
  simp only [hord, htr, Option.some.injEq] at h
  subst h
  set s := seqGo p none tbl trips P.tri ord [] 0 with hs
  have hv : ((mul p W (pt (imax 0 (imin s (twoPow p))))).lo : ℝ) / 2 ^ p ≤
      lam * max 0 (min ((s : ℝ) / 2 ^ p) 1) := by
    have h1 := (mem_mul hW (mem_ptI p (imax 0 (imin s (twoPow p))))).lo_le
    have he : ((imax 0 (imin s (twoPow p)) : Int) : ℝ) / 2 ^ p = max 0 (min ((s : ℝ) / 2 ^ p) 1) := by
      rw [imax_eq, imin_eq, max_cast_div, min_cast_div, Int.cast_zero, zero_div, twoPow_cast,
        div_self hp2.ne']
    rwa [he] at h1
  refine hv.trans (le_panelInt_of_const hq hr hlamI (le_max_left _ _) ?_)
  intro t1 ht1 u hu
  by_cases hfull : ∃ i t, tmax.getD i none = some t ∧ t ≤ -twoPow p
  · -- some cap at `τ⁺ ≤ −1` is all of `S²`
    obtain ⟨i, t, ht, hle⟩ := hfull
    have hi := level2_fst_lt ht
    rw [unionAt_eq_one]
    · exact max_le zero_le_one (min_le_right _ _)
    intro z _
    have hle' : (t : ℝ) / 2 ^ p ≤ -1 := by
      rw [div_le_iff₀ hp2]
      have := (Int.cast_le (R := ℝ)).2 hle
      simp only [Int.cast_neg, twoPow_cast] at this
      linarith
    have hz : z ∈ capT (unitW3 (fs.getD i [])) ((t : ℝ) / 2 ^ p) := by
      rw [capT_eq_univ (hw i hi) hle']; trivial
    exact mem_biUnion_range (hk ▸ hi) (hup i t ht t1 ht1 u hu hz)
  push Not at hfull
  -- the sequential Bonferroni bound on the caps at `τ⁺`
  set a : ℕ → ℝ := fun i => match tmax.getD i none with
    | some t => if ile (twoPow p) t then 0 else ((capFrac p t).lo : ℝ) / 2 ^ p
    | none => 0 with hadef
  have hC : ∀ i, MeasurableSet (C i) := by
    intro i
    rcases ht : tmax.getD i none with _ | t
    · simp only [C, ht]; exact MeasurableSet.empty
    · rw [hCeq i t ht]; exact measurableSet_capT _ _
  have ha : ∀ i, a i ≤ (omega 3).real (C i) := by
    intro i
    rcases ht : tmax.getD i none with _ | t
    · simp only [a, ht]; exact measureReal_nonneg
    · simp only [a, ht]
      split_ifs with hle
      · exact measureReal_nonneg
      have hi := level2_fst_lt ht
      have hgt := hfull i t ht
      rw [hCeq i t ht]
      refine (capFrac_lo_le p t).trans (omega_capT_le (hw i hi) ?_)
      rw [le_div_iff₀ hp2]
      have := (Int.cast_lt (R := ℝ)).2 hgt
      simp only [Int.cast_neg, twoPow_cast] at this
      linarith
  have hord' := capsOfOrder_spec _ _ _ hord
  have hav : ∀ c ∈ ord, a c.i = (c.v : ℝ) / 2 ^ p := by
    intro c' hc'
    obtain ⟨i, t, -, ht, hlt, rfl⟩ := mem_actA (hord'.2 c' hc')
    have hle : ile (twoPow p) t = false := by
      rw [Bool.eq_false_iff, ne_eq, ile_iff]; omega
    simp only [a, ht, hle]
    rfl
  have hseq := seqGo_none_cast p tbl trips P.tri a ord [] 0 hav
  rw [Int.cast_zero, zero_div] at hseq
  have hPE := hAL.1 tbl hal
  have hB := seqR_le_measure_biUnion (μ := omega 3) hC ha (lensOf_sound hPE) (ovOf_sound hPE)
    (triOf_sound (cap3All_sound hT C (fun m t ht => ⟨level2_fst_lt ht, (hCeq m t ht).ge⟩) htr))
    (quadOf_sound hPE) P.tri (ord.map Cap.i)
  rw [← hseq] at hB
  have hsub : (⋃ j ∈ ord.map Cap.i, C j) ⊆ ⋃ i ∈ Finset.range fs.length, capAt fs x t1 u i := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hj
    obtain ⟨i, t, hi, -, -, rfl⟩ := mem_actA (hord'.2 c' hc')
    exact mem_biUnion_range (hk ▸ hi) (hCsub i hi t1 ht1 u hu hz)
  exact max_le (unionAt_nonneg _ _ _ _)
    ((min_le_left _ _).trans (hB.trans (measureReal_mono hsub (measure_ne_top _ _))))

/-- `halfOf n` encloses `n/2` (at scale `p`). -/
private theorem mem_halfOf (p : ℕ) (n : Int) : Mem p (halfOf n) ((n : ℝ) / 2 ^ p / 2) := by
  have h2 : (0 : Int) < 2 := by norm_num
  have h1 := fdiv_le (n := n) h2
  have h3 := le_cdiv (n := n) h2
  simp only [Int.cast_ofNat] at h1 h3
  have hp := twoPow_cast_pos p
  unfold Mem halfOf
  rw [div_right_comm]
  exact ⟨div_le_div_of_nonneg_right h1 hp.le, div_le_div_of_nonneg_right h3 hp.le⟩

/-- Monotonicity of a sum over a list, termwise. -/
private theorem sum_map_le {ι : Type*} (l : List ι) {f g : ι → ℝ} (h : ∀ e ∈ l, f e ≤ g e) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h e List.mem_cons_self) (ih fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- The area of a slice cap is in `[0, 1]`. -/
private theorem abs_capAt_le (fs : List (List Rat')) (x : ℝ) (i : ℕ) (t u : ℝ) :
    |(omega 3).real (capAt fs x t u i)| ≤ 1 := by
  rw [abs_of_nonneg measureReal_nonneg, omega_eq_omegaOf]
  exact measureReal_le_one

/-- `(ω(C_i) − c)₊` is admissible on every panel. -/
private theorem adm_posCap (fs : List (List Rat')) (x : ℝ) (i : ℕ) (c ta tb ua ub : ℝ) :
    Adm (fun t u => max ((omega 3).real (capAt fs x t u i) - c) 0) ta tb ua ub := by
  refine adm_of_bounded (M := 1 + |c|) (((measurable_capAt fs x i).sub measurable_const).max
    measurable_const) (fun t u => ?_) ta tb ua ub
  have h1 := abs_le.1 (abs_capAt_le fs x i t u)
  have h2 := neg_abs_le c
  have h3 := le_abs_self c
  rw [abs_le]
  constructor
  · exact le_trans (by linarith [abs_nonneg c]) (le_max_right _ _)
  · exact max_le (by linarith) (by linarith [abs_nonneg c])

/-- What a cap entry of the integrated leaf is: its index, its lens threshold `τ⁻` (or none, with the
trivial fraction `1`), and its term (the constant, or the larger of the constant and the half-integral). -/
private theorem capB_spec {p : ℕ} {T : Tgt} {cosx : DI} {cc : Ctx} {W w5 : DI}
    {tmax tmin : List (Option Int)} {i : ℕ} {c : Cap} (h : capB p T cosx cc W w5 tmax tmin i = some c) :
    c.i = i ∧
    (c.tau = none ∧ c.a = ⟨twoPow p, twoPow p⟩ ∨
      ∃ t, c.tau = some t ∧ tmin.getD i none = some t ∧ t + 1 ≤ twoPow p ∧ c.a = capFrac p t ∧
        c.sn = snOf p t) ∧
    ∃ cst : Int, (cst = 0 ∨ ∃ t, tmax.getD i none = some t ∧
        cst = (mul p W (maxI (halfOf (isub (twoPow p) t)) zero)).lo) ∧
      (c.v = cst ∨ ∃ t, tmin.getD i none = some t ∧ -twoPow p ≤ t ∧
        c.v = imax cst (halve (sub W (capInt p T cosx cc.ta cc.tb cc.ua cc.ub w5 i)) 1).lo) := by
  unfold capB at h
  rcases hn : tmin.getD i none with _ | tn <;> rcases hx : tmax.getD i none with _ | tx <;>
    simp only [hn, hx] at h
  all_goals split_ifs at h with h1
  all_goals simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals
    refine ⟨rfl, ?_, ?_⟩
    · first
        | exact Or.inl ⟨rfl, rfl⟩
        | (right; refine ⟨_, rfl, rfl, ?_, rfl, rfl⟩; simpa [ile_iff] using h1)
    · first
        | exact ⟨0, Or.inl rfl, Or.inl rfl⟩
        | (refine ⟨0, Or.inl rfl, Or.inr ⟨_, rfl, ?_, rfl⟩⟩
           simpa [ile_iff, isub_eq] using ‹ile (isub 0 (twoPow p)) _ = true›)
        | exact ⟨_, Or.inr ⟨_, rfl, rfl⟩, Or.inl rfl⟩
        | (refine ⟨_, Or.inr ⟨_, rfl, rfl⟩, Or.inr ⟨_, rfl, ?_, rfl⟩⟩
           simpa [ile_iff, isub_eq] using ‹ile (isub 0 (twoPow p)) _ = true›)

/-- The active caps of the integrated leaf. -/
private theorem mem_actB {p : ℕ} {T : Tgt} {cosx : DI} {cc : Ctx} {W w5 : DI}
    {tmax tmin : List (Option Int)} {c : Cap} (h : c ∈ actB p T cosx cc W w5 tmax tmin) :
    c.i < T.k ∧ capB p T cosx cc W w5 tmax tmin c.i = some c := by
  unfold actB at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, hi, hc⟩ := h
  rw [(capB_spec hc).1]
  exact ⟨List.mem_range.1 hi, hc⟩

private theorem actB_nodup (p : ℕ) (T : Tgt) (cosx : DI) (cc : Ctx) (W w5 : DI)
    (tmax tmin : List (Option Int)) : ((actB p T cosx cc W w5 tmax tmin).map Cap.i).Nodup :=
  (filterMap_idx_sublist _ (fun _ _ h => (capB_spec h).1) _).nodup List.nodup_range

/-- Below a threshold `τ⁺ > −1`, the cap area is at least `((1 − τ⁺)/2)₊`. -/
private theorem le_capArea_of_le {τ τ' : ℝ} (h : τ ≤ τ') (h1 : -1 < τ') :
    max ((1 - τ') / 2) 0 ≤ capArea τ := by
  unfold capArea
  refine le_min (max_le (by linarith) zero_le_one) (max_le ?_ (le_max_left _ _))
  exact le_max_of_le_right (by linarith)

/-- Above `−1`, the cap area is at least `(1 − τ)/2`. -/
private theorem half_le_capArea {τ : ℝ} (h : -1 ≤ τ) : (1 - τ) / 2 ≤ capArea τ := by
  unfold capArea
  exact le_min (by linarith) (le_max_right _ _)

/-- The integrated leaf's value is at most the panel integral. The hypothesis `hfull` (no `τ⁺ ≤ −1`) is
the guard `panelVal` applies before calling `leafB`: without it a cap term `W(1 − τ⁺)/2` can exceed the
panel weight, and `leafB` has no clamp. -/
theorem leafB_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs)
    {x : ℝ} {cosx : DI} (hx : Mem p cosx (cos x)) {b : Box} {c : Ctx} (hc : CtxSound p T fs x b c)
    (hq : b.q < b.dq) (hr : b.r < b.dr)
    {W w5 : DI} {lam lam5 : ℝ} (hW : Mem p W lam) (hw5 : Mem p w5 lam5) (hlam : 0 ≤ lam)
    (hlam5 : lam5 = C5 b.tb - C5 b.ta) (hlamI : lam = lam5 * (C4 b.ub - C4 b.ua))
    (hfull : ∀ i < T.k, ∀ t, (level2 p T c.Tmax c.Tmin c.ua c.ub).1.getD i none = some t → -twoPow p < t)
    {P : Pan} {v : Int}
    (h : leafB p T cosx c W w5 (level2 p T c.Tmax c.Tmin c.ua c.ub).1
      (level2 p T c.Tmax c.Tmin c.ua c.ub).2 P = some v) :
    (v : ℝ) / 2 ^ p ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
  have _ := hlam
  have hp2 := twoPow_cast_pos p
  obtain ⟨h0, h1, h2, h3⟩ := box_angles hq hr
  set tmax := (level2 p T c.Tmax c.Tmin c.ua c.ub).1 with htmax_def
  set tmin := (level2 p T c.Tmax c.Tmin c.ua c.ub).2 with htmin_def
  have hk : T.k = fs.length := hT.k_eq
  have hw : ∀ i < T.k, ‖unitW3 (fs.getD i [])‖ = 1 := fun i hi => norm_unitW3 hT hi
  have hlamE : lam = (C5 b.tb - C5 b.ta) * (C4 b.ub - C4 b.ua) := by rw [hlamI, hlam5]
  have hw5' : Mem p w5 (C5 b.tb - C5 b.ta) := hlam5 ▸ hw5
  have hup : ∀ i t, tmax.getD i none = some t → ∀ t' ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub,
      capT (unitW3 (fs.getD i [])) ((t : ℝ) / 2 ^ p) ⊆ capAt fs x t' u i := fun i t ht t' ht' u hu =>
    capT_anti ((level2_sound hT hc hq hr i (level2_fst_lt ht) t' ht' u hu).1 t ht)
  set act := actB p T cosx c W w5 tmax tmin with hact
  -- the cap integrals `G_i = ∫∫_P ω(C_i)`
  set G : ℕ → ℝ := fun i =>
    pint (fun t u => (omega 3).real (capAt fs x t u i)) b.ta b.tb b.ua b.ub with hGdef
  have hadmG : ∀ i, Adm (fun t u => (omega 3).real (capAt fs x t u i)) b.ta b.tb b.ua b.ub := fun i =>
    adm_of_bounded (F := fun t u => (omega 3).real (capAt fs x t u i)) (measurable_capAt fs x i)
      (abs_capAt_le fs x i) _ _ _ _
  have hG0 : ∀ i, 0 ≤ G i := fun i =>
    pint_nonneg h0 h1 h2 h3 (hadmG i) fun _ _ _ _ => measureReal_nonneg
  -- the cap term of an entry is at most its cap integral
  have hterm : ∀ i c', capB p T cosx c W w5 tmax tmin i = some c' → (c'.v : ℝ) / 2 ^ p ≤ G i := by
    intro i c' hcb
    obtain ⟨-, -, cst, hcst, hv⟩ := capB_spec hcb
    have hcstG : (cst : ℝ) / 2 ^ p ≤ G i := by
      rcases hcst with rfl | ⟨t, ht, rfl⟩
      · rw [Int.cast_zero, zero_div]; exact hG0 i
      have hi := level2_fst_lt ht
      have hgt : (-1 : ℝ) < (t : ℝ) / 2 ^ p := by
        rw [lt_div_iff₀ hp2]
        have := (Int.cast_lt (R := ℝ)).2 (hfull i hi t ht)
        simp only [Int.cast_neg, twoPow_cast] at this
        linarith
      have hh : Mem p (halfOf (isub (twoPow p) t)) ((1 - (t : ℝ) / 2 ^ p) / 2) := by
        convert mem_halfOf p (isub (twoPow p) t) using 1
        rw [isub_eq, Int.cast_sub, twoPow_cast]
        field_simp
      have hm := (mem_mul hW (mem_maxI hh (mem_zeroI p))).lo_le
      refine hm.trans ?_
      rw [hlamE]
      calc _ = pint (fun _ _ => max ((1 - (t : ℝ) / 2 ^ p) / 2) 0) b.ta b.tb b.ua b.ub := by
            rw [pint_const]; ring
        _ ≤ G i := by
          refine pint_mono h0 h1 h2 h3 (adm_const _ _ _ _ _) (hadmG i) fun t' ht' u hu => ?_
          show _ ≤ (omega 3).real (capT _ _)
          rw [omega_capT_eq_capArea (hw i hi)]
          exact le_capArea_of_le ((level2_sound hT hc hq hr i hi t' ht' u hu).1 t ht) hgt
    rcases hv with hv | ⟨tn, hn, hle, hv⟩
    · rw [hv]; exact hcstG
    rw [hv, imax_eq, max_cast_div]
    refine max_le hcstG ?_
    have hi := level2_snd_lt hn
    have hge : (-1 : ℝ) ≤ (tn : ℝ) / 2 ^ p := by
      rw [le_div_iff₀ hp2]
      have := (Int.cast_le (R := ℝ)).2 hle
      simp only [Int.cast_neg, twoPow_cast] at this
      linarith
    have hK := capInt_sound hT hx hc hw5' hi
    have hh := (mem_halve 1 (mem_sub hW hK)).lo_le
    refine hh.trans ?_
    set f := fs.getD i []
    have hadm1 := adm_const (1 : ℝ) b.ta b.tb b.ua b.ub
    have hadmT := adm_tauFun (‖ptVec f‖ * cos x) (ratVal (f.getD 0 ratZero)) (ratVal (f.getD 1 ratZero))
      ‖ptW3 f‖ b.ta b.tb b.ua b.ub
    have hval : pint (fun t u => (1 / 2 : ℝ) * (1 - tauR f x t u)) b.ta b.tb b.ua b.ub =
        (lam - capIntClosed (‖ptVec f‖ * cos x) (ratVal (f.getD 0 ratZero)) (ratVal (f.getD 1 ratZero))
          ‖ptW3 f‖ b.ta b.tb b.ua b.ub) / 2 ^ 1 := by
      rw [pint_const_mul]
      unfold tauR
      rw [pint_sub hadm1 hadmT, pint_const, pint_tauFun, hlamE]
      ring
    rw [← hval]
    refine pint_mono h0 h1 h2 h3 (adm_const_mul _ (adm_sub hadm1 hadmT)) (hadmG i) fun t' ht' u hu => ?_
    show _ ≤ (omega 3).real (capT _ _)
    rw [omega_capT_eq_capArea (hw i hi)]
    have hlo := (level2_sound hT hc hq hr i hi t' ht' u hu).2 tn hn
    have := half_le_capArea (hge.trans hlo)
    linarith
  -- the checker's run
  unfold leafB at h
  dsimp only at h
  rw [← hact] at h
  rcases hal : allLens p T false (pairsOf act) P.pairs [] with hb | tbl
  · rw [hal] at h; simp at h
  rw [hal] at h
  dsimp only at h
  rcases hord : capsOfOrder act P.order with _ | ord
  · simp [hord] at h
  rcases htr : cap3All p T tmax P.caps3 with _ | trips
  · simp [hord, htr] at h
  simp only [hord, htr, Option.some.injEq] at h
  subst h
  have hord' := capsOfOrder_spec _ _ _ hord
  set terms := seqTerms (ord.map Cap.i) [] with hterms
  set Ub : ℕ × List ℕ → ℝ := fun e =>
    overlapR (fun i j => (lensOf p tbl i j : ℝ) / 2 ^ p) (fun i j k => (triOf trips i j k : ℝ) / 2 ^ p)
      (fun i j k l => (quadOf p tbl i j k l : ℝ) / 2 ^ p) P.tri e.1 (e.2.filter (ovOf tbl e.1)) with hUb
  -- pointwise on the open panel: the sequential bound for the slice caps themselves
  have hpt : ∀ t' ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub,
      (terms.map fun e => max ((omega 3).real (capAt fs x t' u e.1) - Ub e) 0).sum ≤ unionAt fs x t' u := by
    intro t' ht' u hu
    have hcap : ∀ a ∈ act, CapSound p a (unitW3 (fs.getD a.i [])) (capAt fs x t' u a.i) := by
      intro a ha
      obtain ⟨hai, hcb⟩ := mem_actB ha
      obtain ⟨-, htau, -⟩ := capB_spec hcb
      rcases htau with ⟨hτ, ha'⟩ | ⟨t, hτ, hn, ht1, ha', hsn⟩
      · refine ⟨hw _ hai, fun t h => ?_, ?_, fun t h => ?_⟩
        · rw [hτ] at h; cases h
        · rw [ha', twoPow_cast, div_self hp2.ne', omega_eq_omegaOf]
          exact measureReal_le_one
        · rw [hτ] at h; cases h
      · have hsub : capAt fs x t' u a.i ⊆ capT (unitW3 (fs.getD a.i [])) ((t : ℝ) / 2 ^ p) :=
          capT_anti ((level2_sound hT hc hq hr _ hai t' ht' u hu).2 t hn)
        refine ⟨hw _ hai, fun t'' h => ?_, ?_, fun t'' h => ?_⟩
        · rw [hτ] at h; cases h; exact hsub
        · refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
          rw [omega_capT_eq_capArea (hw _ hai), ha']
          exact capArea_le_capFrac (by omega)
        · rw [hτ] at h; cases h; rw [hsn]; exact mem_sqrt_one_sub (mem_ptI p t)
    have hprs : ∀ pr ∈ pairsOf act,
        CapSound p pr.1 ((fun i => unitW3 (fs.getD i [])) pr.1.i) (capAt fs x t' u pr.1.i) ∧
        CapSound p pr.2 ((fun i => unitW3 (fs.getD i [])) pr.2.i) (capAt fs x t' u pr.2.i) ∧
        Mem p (get2 T.cosd pr.1.i pr.2.i)
          ⟪(fun i => unitW3 (fs.getD i [])) pr.1.i, (fun i => unitW3 (fs.getD i [])) pr.2.i⟫ ∧
        Mem p (get2 T.sind pr.1.i pr.2.i)
          (√(1 - ⟪(fun i => unitW3 (fs.getD i [])) pr.1.i,
            (fun i => unitW3 (fs.getD i [])) pr.2.i⟫ ^ 2)) := by
      rintro ⟨a, a'⟩ hab
      obtain ⟨ha, ha', hne⟩ := mem_pairsOf _ hab (actB_nodup p T cosx c W w5 tmax tmin)
      exact ⟨hcap _ ha, hcap _ ha', hT.cosd _ (mem_actB ha).1 _ (mem_actB ha').1 hne,
        hT.sind _ (mem_actB ha).1 _ (mem_actB ha').1 hne⟩
    have hPE := (allLens_sound false (fun i => unitW3 (fs.getD i [])) (fun i => capAt fs x t' u i)
      (pairsOf act) P.pairs [] hprs (by simp)).1 tbl hal
    have hB := seqR_le_measure_biUnion (μ := omega 3) (C := fun i => capAt fs x t' u i)
      (a := fun i => (omega 3).real (capAt fs x t' u i)) (fun i => measurableSet_capT _ _)
      (fun i => le_rfl) (lensOf_sound hPE) (ovOf_sound hPE)
      (triOf_sound (cap3All_sound hT (fun i => capAt fs x t' u i)
        (fun m t ht => ⟨level2_fst_lt ht, hup m t ht t' ht' u hu⟩) htr))
      (quadOf_sound hPE) P.tri (ord.map Cap.i)
    rw [seqR_eq_sum, zero_add] at hB
    have hsub : (⋃ j ∈ ord.map Cap.i, capAt fs x t' u j) ⊆
        ⋃ i ∈ Finset.range fs.length, capAt fs x t' u i := by
      intro z hz
      obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hj
      exact mem_biUnion_range (hk ▸ (mem_actB (hord'.2 c' hc')).1) hz
    exact hB.trans (measureReal_mono hsub (measure_ne_top _ _))
  -- the checker's sum against the integrals of the pointwise terms
  set a : ℕ → ℝ := fun i => match capB p T cosx c W w5 tmax tmin i with
    | some c' => (c'.v : ℝ) / 2 ^ p
    | none => 0 with hadef
  have hav : ∀ c' ∈ ord, a c'.i = (c'.v : ℝ) / 2 ^ p := by
    intro c' hc'
    simp only [a, (mem_actB (hord'.2 c' hc')).2]
  have haG : ∀ i, a i ≤ G i := by
    intro i
    rcases hcb : capB p T cosx c W w5 tmax tmin i with _ | c'
    · simp only [a, hcb]; exact hG0 i
    · simp only [a, hcb]; exact hterm i c' hcb
  have hS := seqGo_some_le p tbl trips P.tri hW a ord [] 0 hav
  rw [Int.cast_zero, zero_div, seqR_eq_sum, zero_add] at hS
  have hFadm : ∀ e ∈ terms, Adm (fun t u => max ((omega 3).real (capAt fs x t u e.1) - Ub e) 0)
      b.ta b.tb b.ua b.ub := fun e _ => adm_posCap fs x e.1 (Ub e) _ _ _ _
  have hsum : (terms.map fun e => max (a e.1 - overlapR (fun i j => lam * ((lensOf p tbl i j : ℝ) / 2 ^ p))
      (fun i j k => lam * ((triOf trips i j k : ℝ) / 2 ^ p))
      (fun i j k l => lam * ((quadOf p tbl i j k l : ℝ) / 2 ^ p)) P.tri e.1
      (e.2.filter (ovOf tbl e.1))) 0).sum ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
    calc _ ≤ (terms.map fun e =>
          pint (fun t u => max ((omega 3).real (capAt fs x t u e.1) - Ub e) 0) b.ta b.tb b.ua b.ub).sum := by
          refine sum_map_le _ fun e _ => ?_
          rw [overlapR_smul]
          refine le_trans ?_ (pint_posPart_ge (F := fun t u => (omega 3).real (capAt fs x t u e.1)) (measurable_capAt fs x e.1) (abs_capAt_le fs x e.1)
            h0 h1 h2 h3 (Ub e))
          refine max_le_max ?_ le_rfl
          have := haG e.1
          rw [hlamE] at *
          show a e.1 - _ * Ub e ≤ G e.1 - Ub e * _
          nlinarith
      _ = pint (fun t u => (terms.map fun e =>
            max ((omega 3).real (capAt fs x t u e.1) - Ub e) 0).sum) b.ta b.tb b.ua b.ub :=
          (pint_sum terms (fun e t u => max ((omega 3).real (capAt fs x t u e.1) - Ub e) 0) hFadm).symm
      _ ≤ pint (unionAt fs x) b.ta b.tb b.ua b.ub :=
          pint_mono h0 h1 h2 h3 (adm_sum terms _ hFadm) (adm_unionAt fs x _ _ _ _) hpt
      _ = _ := rfl
  rw [imax_eq, max_cast_div, Int.cast_zero, zero_div]
  exact max_le (panelInt_nonneg fs x h0 h1 h2 h3) (hS.trans hsum)

/-! ### 5. The panel and the tree -/

/-- **A panel's value is a lower bound on its integral.** -/
theorem panelVal_sound {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs)
    {x : ℝ} {cosx : DI} (hx : Mem p cosx (cos x)) {b : Box} {c : Ctx} (hc : CtxSound p T fs x b c)
    (hq : b.q < b.dq) (hr : b.r < b.dr) {P : Pan} (hP : P.box = b) {v : Int}
    (h : panelVal p T cosx c P = some v) :
    (v : ℝ) / 2 ^ p ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
  have _ := hP
  have hp2 := twoPow_cast_pos p
  obtain ⟨h0, h1, h2, h3⟩ := box_angles hq hr
  have hk : T.k = fs.length := hT.k_eq
  have hw : ∀ i < T.k, ‖unitW3 (fs.getD i [])‖ = 1 := fun i hi => norm_unitW3 hT hi
  -- the panel weights
  have h5 : 0 ≤ C5 b.tb - C5 b.ta := by
    rw [← integral_weight5]
    exact intervalIntegral.integral_nonneg h1 fun t ht => mul_nonneg (by norm_num)
      (pow_nonneg (sin_nonneg_of_nonneg_of_le_pi (h0.trans ht.1) (ht.2.trans h2)) 3)
  have h4 : 0 ≤ C4 b.ub - C4 b.ua := by
    rw [← integral_weight4]
    exact intervalIntegral.integral_nonneg h3 fun u _ =>
      mul_nonneg (div_nonneg (by norm_num) pi_pos.le) (sq_nonneg _)
  have hw5 : Mem p (maxI (sub (c5 p c.tb) (c5 p c.ta)) zero) (C5 b.tb - C5 b.ta) := by
    have := mem_maxI (mem_sub (c5_sound hc.tb) (c5_sound hc.ta)) (mem_zeroI p)
    rwa [hc.tb_eq, hc.ta_eq, max_eq_left h5] at this
  have hw4 : Mem p (maxI (sub (c4 p c.ub) (c4 p c.ua)) zero) (C4 b.ub - C4 b.ua) := by
    have := mem_maxI (mem_sub (c4_sound hc.ub) (c4_sound hc.ua)) (mem_zeroI p)
    rwa [hc.ub_eq, hc.ua_eq, max_eq_left h4] at this
  have hW := mem_mul hw5 hw4
  have hlam : 0 ≤ (C5 b.tb - C5 b.ta) * (C4 b.ub - C4 b.ua) := mul_nonneg h5 h4
  set tmax := (level2 p T c.Tmax c.Tmin c.ua c.ub).1 with htmax_def
  have hup : ∀ i t, tmax.getD i none = some t → ∀ t' ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub,
      capT (unitW3 (fs.getD i [])) ((t : ℝ) / 2 ^ p) ⊆ capAt fs x t' u i := fun i t ht t' ht' u hu =>
    capT_anti ((level2_sound hT hc hq hr i (level2_fst_lt ht) t' ht' u hu).1 t ht)
  -- where the slice caps cover `S²` on the open panel, the value `W.lo` is sound
  have hcover : (∀ t' ∈ Ioo b.ta b.tb, ∀ u ∈ Ioo b.ua b.ub, unionAt fs x t' u = 1) →
      ((mul p (maxI (sub (c5 p c.tb) (c5 p c.ta)) zero)
        (maxI (sub (c4 p c.ub) (c4 p c.ua)) zero)).lo : ℝ) / 2 ^ p ≤
        panelInt fs x b.ta b.tb b.ua b.ub := fun hU => by
    have := le_panelInt_of_const hq hr le_rfl zero_le_one fun t' ht' u hu => (hU t' ht' u hu).ge
    rw [mul_one] at this
    exact hW.lo_le.trans this
  unfold panelVal at h
  dsimp only at h
  split_ifs at h with hA hk1 hk2 hk3 hcv hk0 hf0 hf1
  · -- some `τ⁺ ≤ −1`: that cap is all of `S²`
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨i, -, hi⟩ := List.any_eq_true.1 hA
    rcases ht : tmax.getD i none with _ | t
    · rw [ht] at hi; simp at hi
    rw [ht] at hi
    dsimp only at hi
    rw [ile_iff, isub_eq, zero_sub] at hi
    have hik := level2_fst_lt ht
    have hle' : (t : ℝ) / 2 ^ p ≤ -1 := by
      rw [div_le_iff₀ hp2]
      have := (Int.cast_le (R := ℝ)).2 hi
      simp only [Int.cast_neg, twoPow_cast] at this
      linarith
    refine hcover fun t' ht' u hu => unionAt_eq_one fun z _ => ?_
    have hz : z ∈ capT (unitW3 (fs.getD i [])) ((t : ℝ) / 2 ^ p) := by
      rw [capT_eq_univ (hw i hik) hle']; trivial
    exact mem_biUnion_range (hk ▸ hik) (hup i t ht t' ht' u hu hz)
  · -- the empty kind
    simp only [Option.some.injEq] at h
    subst h
    rw [Int.cast_zero, zero_div]
    exact panelInt_nonneg fs x h0 h1 h2 h3
  · -- the cover kind: one pair whose caps at `τ⁺` cover `S²`
    simp only [Option.some.injEq] at h
    subst h
    rw [Bool.and_eq_true] at hcv
    have hcc := hcv.2
    unfold coverChk at hcc
    rcases hpairs : P.pairs with _ | ⟨b', _ | ⟨b'', rest⟩⟩
    · simp [hpairs] at hcc
    rotate_left
    · simp [hpairs] at hcc
    simp only [hpairs] at hcc
    rw [← htmax_def] at hcc
    -- the pair must be two distinct caps (`coverChk` refuses `(i, i)`)
    have hij : b'.i ≠ b'.j := by
      intro heq
      simp [heq] at hcc
    rw [if_neg (by simpa using hij)] at hcc
    rcases hti : tmax.getD b'.i none with _ | ti
    · rw [List.getD_eq_getElem?_getD] at hti; simp [hti] at hcc
    rcases htj : tmax.getD b'.j none with _ | tj
    · rw [List.getD_eq_getElem?_getD] at hti htj; simp [hti, htj] at hcc
    simp only [hti, htj] at hcc
    split_ifs at hcc with hg1 hg2
    rw [Bool.and_eq_true] at hcc
    simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at hg2
    obtain ⟨hdA1, hdB1⟩ := hg2
    have hi := level2_fst_lt hti
    have hj := level2_fst_lt htj
    have hg := hT.cosd b'.i hi b'.j hj hij
    have hr := hT.sind b'.i hi b'.j hj hij
    have hsa : Mem p (snOf p ti) (√(1 - ((ti : ℝ) / 2 ^ p) ^ 2)) := mem_sqrt_one_sub (mem_ptI p ti)
    have hsb : Mem p (snOf p tj) (√(1 - ((tj : ℝ) / 2 ^ p) ^ 2)) := mem_sqrt_one_sub (mem_ptI p tj)
    have hdA := mem_mul hsa hr
    have hdB := mem_mul hsb hr
    obtain ⟨hτa, hgg⟩ := sqrt_pos_of_mul hdA hdA1
    obtain ⟨hτb, -⟩ := sqrt_pos_of_mul hdB hdB1
    rw [ile_iff] at hdA1 hdB1
    have hkA := mem_divPos (by omega) (mem_sub (mem_ptI p tj) (mem_mul (mem_ptI p ti) hg)) hdA
    have hkB := mem_divPos (by omega) (mem_sub (mem_ptI p ti) (mem_mul (mem_ptI p tj) hg)) hdB
    have hU := capT_union_eq_univ_of_inside_inside (hw _ hi) (hw _ hj) (mem_Ioo_of_sq hτa)
      (mem_Ioo_of_sq hτb) (mem_Ioo_of_sq hgg) (le_of_cle hkA (mem_m1I p) hcc.1)
      (le_of_cle hkB (mem_m1I p) hcc.2)
    refine hcover fun t' ht' u hu => unionAt_eq_one fun z _ => ?_
    have hz : z ∈ capT (unitW3 (fs.getD b'.i [])) ((ti : ℝ) / 2 ^ p) ∪
        capT (unitW3 (fs.getD b'.j [])) ((tj : ℝ) / 2 ^ p) := by rw [hU]; trivial
    rcases hz with hz | hz
    · exact mem_biUnion_range (hk ▸ hi) (hup _ ti hti t' ht' u hu hz)
    · exact mem_biUnion_range (hk ▸ hj) (hup _ tj htj t' ht' u hu hz)
  · -- the point leaf
    exact leafA_sound hT hc hq hr hW hlam le_rfl h
  · -- the integrated leaf, behind the failed full test
    have hfull : ∀ i < T.k, ∀ t, tmax.getD i none = some t → -twoPow p < t := by
      intro i hi t ht
      by_contra hle
      refine hA (List.any_eq_true.2 ⟨i, List.mem_range.2 hi, ?_⟩)
      rw [ht]
      dsimp only
      rw [ile_iff, isub_eq, zero_sub]
      omega
    exact leafB_sound hT hx hc hq hr hW hw5 hlam rfl rfl hfull h

/-- The halves of a `t`-cut: the child boxes' angles. -/
theorem Box.ta_lo (b : Box) : (Box.mk (2 * b.q) (2 * b.dq) b.r b.dr).ta = b.ta := by
  unfold Box.ta angR
  have hdq : (b.dq : ℝ) ≠ 0 ∨ (b.dq : ℝ) = 0 := by tauto
  rcases hdq with h | h
  · push_cast; field_simp
  · simp [h]

/-- The upper half of a `t`-cut ends where the box does. -/
private theorem Box.tb_hi (b : Box) : (Box.mk (2 * b.q + 1) (2 * b.dq) b.r b.dr).tb = b.tb := by
  unfold Box.tb angR
  rcases eq_or_ne (b.dq : ℝ) 0 with h | h
  · simp [h]
  · push_cast; field_simp; ring

/-- The lower half of a `u`-cut starts where the box does. -/
private theorem Box.ua_lo (b : Box) : (Box.mk b.q b.dq (2 * b.r) (2 * b.dr)).ua = b.ua := by
  unfold Box.ua angR
  rcases eq_or_ne (b.dr : ℝ) 0 with h | h
  · simp [h]
  · push_cast; field_simp

/-- The upper half of a `u`-cut ends where the box does. -/
private theorem Box.ub_hi (b : Box) : (Box.mk b.q b.dq (2 * b.r + 1) (2 * b.dr)).ub = b.ub := by
  unfold Box.ub angR
  rcases eq_or_ne (b.dr : ℝ) 0 with h | h
  · simp [h]
  · push_cast; field_simp; ring

/-- A box with `q < dq`, `r < dr` has `0 ≤ t_a ≤ t_b ≤ π` and `u_a ≤ u_b`. -/
private theorem Box.angles_ok {b : Box} (hq : b.q < b.dq) (hr : b.r < b.dr) :
    0 ≤ b.ta ∧ b.ta ≤ b.tb ∧ b.tb ≤ π ∧ b.ua ≤ b.ub :=
  ⟨by unfold Box.ta angR; positivity, (angR_lt_succ (by omega)).le, angR_le_pi (by omega) hq,
    (angR_lt_succ (by omega)).le⟩

/-- `level1` at two sound angles equal (as real angles) to a box's `t`-edges bounds `T_i` on the box's open
`t`-interval. -/
private theorem level1_box {p : ℕ} {T : Tgt} {fs : List (List Rat')} (hT : TgtSound p T fs) {x : ℝ}
    {cosx : DI} (hx : Mem p cosx (cos x)) {b : Box} (hq : b.q < b.dq) {ta tb : Ang}
    (hta : AngSound p ta) (htb : AngSound p tb) (ha : angR ta.n ta.D = b.ta) (hb : angR tb.n tb.D = b.tb) :
    (∀ i < T.k, ∀ M, (level1 p T cosx ta tb).1.getD i none = some M →
      ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo b.ta b.tb, T1R (fs.getD i []) x t ≤ M') ∧
    (∀ i < T.k, ∀ M, (level1 p T cosx ta tb).2.getD i none = some M →
      ∃ M' : ℝ, Mem p M M' ∧ ∀ t ∈ Ioo b.ta b.tb, M' ≤ T1R (fs.getD i []) x t) := by
  have h := level1_sound hT hx hta htb (by rw [ha, hb]; exact angR_lt_succ (by omega))
  rw [ha, hb] at h
  exact h

/-- Both halves of a split are sublists of the list split. -/
private theorem splitBy_subset {α : Type} (side : α → Option Bool) :
    ∀ (l lo hi : List α), splitBy side l = some (lo, hi) → (∀ z ∈ lo, z ∈ l) ∧ (∀ z ∈ hi, z ∈ l)
  | [], lo, hi, h => by
    simp only [splitBy, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | x :: xs, lo, hi, h => by
    simp only [splitBy] at h
    split at h
    · rename_i lo' hi' _ hrest
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := splitBy_subset side xs lo' hi' hrest
      exact ⟨fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h1 z hz),
        fun z hz => List.mem_cons_of_mem _ (h2 z hz)⟩
    · rename_i lo' hi' _ hrest
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := splitBy_subset side xs lo' hi' hrest
      exact ⟨fun z hz => List.mem_cons_of_mem _ (h1 z hz), fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h2 z hz)⟩
    · exact absurd h (by simp)

/-- **The walk is sound, at any value scale `sc`**: if every item's evaluation (in a sound context for its
box) times `sc` is a lower bound on its box's integral, the walk's sum times `sc` is a lower bound on
the root box's integral. The node walk sums chunk claims at the data scale `2^-pD` while its contexts
are computed at the working scale `p`, so the value scale is a separate parameter. -/
theorem boxWalk_sound_scale {α : Type} {p : ℕ} {T : Tgt} {fs : List (List Rat')}
    (hT : TgtSound p T fs) {x : ℝ} {cosx : DI} (hx : Mem p cosx (cos x))
    (keyOf : α → Box) (ev : Ctx → α → Option Int) (sc : ℝ) :
    ∀ (fuel : ℕ) (b : Box) (c : Ctx) (xs : List α) (v : Int), CtxSound p T fs x b c →
      b.q < b.dq → b.r < b.dr →
      (∀ a ∈ xs, ∀ (c : Ctx) (v : Int), CtxSound p T fs x (keyOf a) c → (keyOf a).q < (keyOf a).dq →
        (keyOf a).r < (keyOf a).dr → ev c a = some v →
        (v : ℝ) * sc ≤ panelInt fs x (keyOf a).ta (keyOf a).tb (keyOf a).ua (keyOf a).ub) →
      boxWalk p T cosx keyOf ev fuel b c xs = some v →
      (v : ℝ) * sc ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
  have hnil : ∀ (b : Box), b.q < b.dq → b.r < b.dr → ((0 : ℤ) : ℝ) * sc ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
    intro b hq hr
    obtain ⟨h1, h2, h3, h4⟩ := Box.angles_ok hq hr
    rw [Int.cast_zero, zero_mul]
    exact panelInt_nonneg fs x h1 h2 h3 h4
  intro fuel
  induction fuel with
  | zero =>
    intro b c xs v _ hq hr _ h
    cases xs with
    | nil =>
      simp only [boxWalk, Option.some.injEq] at h
      exact h ▸ hnil b hq hr
    | cons _ _ => simp [boxWalk] at h
  | succ fuel ih =>
    intro b c xs v hc hq hr hev h
    rcases xs with _ | ⟨y, ys⟩
    · simp only [boxWalk, Option.some.injEq] at h
      exact h ▸ hnil b hq hr
    -- The two cuts: each child box carries a sound context, and the halves' integrals add.
    have hcut : (if ((y :: ys).all fun x => decide (b.dq < (keyOf x).dq)) = true then
        match splitBy (fun x => sideT b (keyOf x)) (y :: ys) with
        | some (lo, hi) =>
          match
            boxWalk p T cosx keyOf ev fuel { q := 2 * b.q, dq := 2 * b.dq, r := b.r, dr := b.dr }
              { ta := c.ta, tb := angOf p (2 * b.q + 1) (2 * b.dq), ua := c.ua, ub := c.ub,
                Tmax := (level1 p T cosx c.ta (angOf p (2 * b.q + 1) (2 * b.dq))).1,
                Tmin := (level1 p T cosx c.ta (angOf p (2 * b.q + 1) (2 * b.dq))).2 }
              lo,
            boxWalk p T cosx keyOf ev fuel { q := 2 * b.q + 1, dq := 2 * b.dq, r := b.r, dr := b.dr }
              { ta := angOf p (2 * b.q + 1) (2 * b.dq), tb := c.tb, ua := c.ua, ub := c.ub,
                Tmax := (level1 p T cosx (angOf p (2 * b.q + 1) (2 * b.dq)) c.tb).1,
                Tmin := (level1 p T cosx (angOf p (2 * b.q + 1) (2 * b.dq)) c.tb).2 }
              hi with
          | some vl, some vh => some (vl + vh)
          | _, _ => none
        | none => none
      else
        if ((y :: ys).all fun x => decide (b.dr < (keyOf x).dr)) = true then
          match splitBy (fun x => sideU b (keyOf x)) (y :: ys) with
          | some (lo, hi) =>
            match
              boxWalk p T cosx keyOf ev fuel { q := b.q, dq := b.dq, r := 2 * b.r, dr := 2 * b.dr }
                { ta := c.ta, tb := c.tb, ua := c.ua, ub := angOf p (2 * b.r + 1) (2 * b.dr), Tmax := c.Tmax,
                  Tmin := c.Tmin }
                lo,
              boxWalk p T cosx keyOf ev fuel { q := b.q, dq := b.dq, r := 2 * b.r + 1, dr := 2 * b.dr }
                { ta := c.ta, tb := c.tb, ua := angOf p (2 * b.r + 1) (2 * b.dr), ub := c.ub, Tmax := c.Tmax,
                  Tmin := c.Tmin }
                hi with
            | some vl, some vh => some (vl + vh)
            | _, _ => none
          | none => none
        else none) = some v → (v : ℝ) * sc ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
      intro h
      split_ifs at h with ht hu
      · split at h
        · rename_i lo hi hsplit
          obtain ⟨hlo, hhi⟩ := splitBy_subset _ _ _ _ hsplit
          split at h
          · rename_i vl vh hl hh
            simp only [Option.some.injEq] at h
            subst h
            have hmid := angOf_sound (p := p) (show 0 < 2 * b.dq by omega) (show 2 * b.q + 1 ≤ 2 * b.dq by omega)
            have l1l := level1_box hT hx (b := ⟨2 * b.q, 2 * b.dq, b.r, b.dr⟩) (by simp only; omega)
              hc.ta hmid (hc.ta_eq.trans (Box.ta_lo b).symm) rfl
            have l1h := level1_box hT hx (b := ⟨2 * b.q + 1, 2 * b.dq, b.r, b.dr⟩) (by simp only; omega)
              hmid hc.tb rfl (hc.tb_eq.trans (Box.tb_hi b).symm)
            have hvl := ih ⟨2 * b.q, 2 * b.dq, b.r, b.dr⟩ _ lo vl
              (by
                exact ⟨hc.ta, hmid, hc.ua, hc.ub,
                  hc.ta_eq.trans (Box.ta_lo b).symm, rfl, hc.ua_eq, hc.ub_eq,
                  l1l.1, l1l.2⟩)
              (by show 2 * b.q < 2 * b.dq; omega) hr (fun a ha => hev a (hlo a ha)) hl
            have hvh := ih ⟨2 * b.q + 1, 2 * b.dq, b.r, b.dr⟩ _ hi vh
              (by
                exact ⟨hmid, hc.tb, hc.ua, hc.ub,
                  rfl, hc.tb_eq.trans (Box.tb_hi b).symm, hc.ua_eq, hc.ub_eq,
                  l1h.1, l1h.2⟩)
              (by show 2 * b.q + 1 < 2 * b.dq; omega) hr (fun a ha => hev a (hhi a ha)) hh
            rw [Box.ta_lo] at hvl
            rw [Box.tb_hi] at hvh
            rw [panelInt_split_t fs x b.ta (angR (2 * b.q + 1) (2 * b.dq)) b.tb, Int.cast_add, add_mul]
            exact add_le_add hvl hvh
          · simp at h
        · simp at h
      · split at h
        · rename_i lo hi hsplit
          obtain ⟨hlo, hhi⟩ := splitBy_subset _ _ _ _ hsplit
          split at h
          · rename_i vl vh hl hh
            simp only [Option.some.injEq] at h
            subst h
            have hmid := angOf_sound (p := p) (show 0 < 2 * b.dr by omega) (show 2 * b.r + 1 ≤ 2 * b.dr by omega)
            have hvl := ih ⟨b.q, b.dq, 2 * b.r, 2 * b.dr⟩ _ lo vl
              (by
                exact ⟨hc.ta, hc.tb, hc.ua, hmid,
                  hc.ta_eq, hc.tb_eq, hc.ua_eq.trans (Box.ua_lo b).symm, rfl,
                  hc.Tmax, hc.Tmin⟩)
              hq (by show 2 * b.r < 2 * b.dr; omega) (fun a ha => hev a (hlo a ha)) hl
            have hvh := ih ⟨b.q, b.dq, 2 * b.r + 1, 2 * b.dr⟩ _ hi vh
              (by
                exact ⟨hc.ta, hc.tb, hmid, hc.ub,
                  hc.ta_eq, hc.tb_eq, rfl, hc.ub_eq.trans (Box.ub_hi b).symm,
                  hc.Tmax, hc.Tmin⟩)
              hq (by show 2 * b.r + 1 < 2 * b.dr; omega) (fun a ha => hev a (hhi a ha)) hh
            rw [Box.ua_lo] at hvl
            rw [Box.ub_hi] at hvh
            rw [panelInt_split_u fs x b.ta b.tb b.ua (angR (2 * b.r + 1) (2 * b.dr)) b.ub, Int.cast_add,
              add_mul]
            exact add_le_add hvl hvh
          · simp at h
        · simp at h
    simp only [boxWalk] at h
    split at h
    · rename_i z heq
      by_cases hkey : keyOf z = b
      · simp only [hkey, ↓reduceIte] at h
        subst hkey
        exact hev z (by rw [heq]; exact List.mem_singleton_self z) c v hc hq hr h
      · simp only [hkey, ↓reduceIte] at h
        exact hcut h
    · exact hcut h

/-- **The walk is sound** at the working scale (`boxWalk_sound_scale` with `sc = 2^-p`). -/
theorem boxWalk_sound {α : Type} {p : ℕ} {T : Tgt} {fs : List (List Rat')}
    (hT : TgtSound p T fs) {x : ℝ} {cosx : DI} (hx : Mem p cosx (cos x))
    (keyOf : α → Box) (ev : Ctx → α → Option Int)
    (hev : ∀ (c : Ctx) (a : α) (v : Int), CtxSound p T fs x (keyOf a) c → (keyOf a).q < (keyOf a).dq →
      (keyOf a).r < (keyOf a).dr → ev c a = some v →
      (v : ℝ) / 2 ^ p ≤ panelInt fs x (keyOf a).ta (keyOf a).tb (keyOf a).ua (keyOf a).ub) :
    ∀ (fuel : ℕ) (b : Box) (c : Ctx) (xs : List α) (v : Int), CtxSound p T fs x b c →
      b.q < b.dq → b.r < b.dr → boxWalk p T cosx keyOf ev fuel b c xs = some v →
      (v : ℝ) / 2 ^ p ≤ panelInt fs x b.ta b.tb b.ua b.ub := by
  intro fuel b c xs v h1 h2 h3 h4
  rw [div_eq_mul_inv]
  exact boxWalk_sound_scale hT hx keyOf ev ((2 : ℝ) ^ p)⁻¹ fuel b c xs v h1 h2 h3
    (fun a _ c v h1 h2 h3 h4 => by rw [← div_eq_mul_inv]; exact hev c a v h1 h2 h3 h4) h4

/-! ### 6. The slicing: `G_F(x)` is the root panel's integral -/

/-- The first basis vector of `ℝ^{n+1}`, the pole of the coordinate slicing. -/
private def slcPole (n : ℕ) : E (n + 1) := EuclideanSpace.single 0 1

private theorem norm_slcPole (n : ℕ) : ‖slcPole n‖ = 1 := by
  simp [slcPole]

/-- The coordinates `1, …, n` of a vector of `ℝ^{n+1}`. -/
private def slcTail {n : ℕ} (v : E (n + 1)) : E n := WithLp.toLp 2 fun j => v j.succ

/-- `z ∈ ℝⁿ` placed in `ℝ^{n+1}` with coordinate `0` equal to `0`. -/
private def slcCons {n : ℕ} (z : E n) : E (n + 1) := WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp z))

private theorem slcCons_mem {n : ℕ} (z : E n) : slcCons z ∈ (ℝ ∙ slcPole n)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, slcPole,
    EuclideanSpace.inner_single_left]
  simp [slcCons]

private theorem slcCoord_zero_of_mem {n : ℕ} {v : E (n + 1)} (hv : v ∈ (ℝ ∙ slcPole n)ᗮ) : v 0 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, slcPole,
    EuclideanSpace.inner_single_left] at hv
  simpa using hv

/-- Dropping coordinate `0` identifies the hyperplane `e₀^⊥` of `ℝ^{n+1}` with `ℝⁿ`. -/
private def slcDrop (n : ℕ) : (ℝ ∙ slcPole n)ᗮ ≃ₗᵢ[ℝ] E n where
  toFun v := slcTail (v : E (n + 1))
  invFun z := ⟨slcCons z, slcCons_mem z⟩
  map_add' v w := by ext j; simp [slcTail]
  map_smul' c v := by ext j; simp [slcTail]
  left_inv v := by
    apply Subtype.ext
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [slcCons, slcCoord_zero_of_mem v.2]
    · simp [slcCons, slcTail]
  right_inv z := by ext j; simp [slcCons, slcTail]
  norm_map' v := by
    show ‖slcTail (v : E (n + 1))‖ = ‖v‖
    rw [← Submodule.norm_coe, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_succ (n := n)]
    simp [slcTail, slcCoord_zero_of_mem v.2]

private theorem norm_slcCons {n : ℕ} (z : E n) : ‖slcCons z‖ = ‖z‖ := by
  have h := (slcDrop n).symm.norm_map z
  rwa [← Submodule.norm_coe] at h

private theorem inner_slcPole_slcCons {n : ℕ} (z : E n) : ⟪slcPole n, slcCons z⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 (slcCons_mem z)

/-- The coordinate geodesic chart: `(z, t) ↦ cos t · e₀ + sin t · (0, z)` from `Sⁿ⁻¹` to `Sⁿ`. -/
private def slcMap (n : ℕ) (t : ℝ) (z : Metric.sphere (0 : E n) 1) : Metric.sphere (0 : E (n + 1)) 1 :=
  ⟨geod (slcPole n) (slcCons (z : E n)) t, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_geod (norm_slcPole n) (by rw [norm_slcCons]; exact norm_eq_of_mem_sphere z)
      (inner_slcPole_slcCons _) t⟩

private theorem continuous_slcMap (n : ℕ) (t : ℝ) : Continuous (slcMap n t) := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun z : E n => slcCons z :=
    continuous_subtype_val.comp (slcDrop n).symm.continuous
  unfold geod
  exact continuous_const.add ((hc.comp continuous_subtype_val).const_smul (sin t))

private theorem inner_slcMap {n : ℕ} (t : ℝ) (z : E n) (η : E (n + 1)) :
    ⟪geod (slcPole n) (slcCons z) t, η⟫ = cos t * η 0 + sin t * ⟪z, slcTail η⟫ := by
  simp only [geod, inner_add_left, real_inner_smul_left, slcPole, EuclideanSpace.inner_single_left]
  simp [PiLp.inner_apply, Fin.sum_univ_succ, slcCons, slcTail]

/-- `lem:slice` in coordinates: the slice formula about `e₀` with the equator `e₀^⊥` identified
with `ℝⁿ` by dropping coordinate `0`. -/
private theorem measureReal_slcMap {n : ℕ} (hn : 1 ≤ n) {A : Set (Metric.sphere (0 : E (n + 1)) 1)}
    (hA : MeasurableSet A) :
    (omega (n + 1)).real A =
      (∫ t in (0 : ℝ)..π, (omega n).real {z | slcMap n t z ∈ A} * sin t ^ (n + 1 - 2)) /
        ∫ t in (0 : ℝ)..π, sin t ^ (n + 1 - 2) := by
  rw [measureReal_geodPolar (d := n + 1) (by omega) (norm_slcPole n) hA]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  congr 1
  have hs : MeasurableSet {z | slcMap n t z ∈ A} := hA.preimage (continuous_slcMap n t).measurable
  rw [omega_eq_omegaOf, measureReal_def, measureReal_def,
    ← omegaOf_preimage_linearIsometryEquiv (slcDrop n) hs]
  congr 2
  ext w
  show _ ∈ A ↔ _ ∈ A
  have : geodPolar (slcPole n) (norm_slcPole n) (w, t) = slcMap n t ⟨slcDrop n w, by simp⟩ := by
    apply Subtype.ext
    rw [coe_geodPolar]
    show geod _ _ t = geod _ (((slcDrop n).symm (slcDrop n (w : (ℝ ∙ slcPole n)ᗮ)) :
      (ℝ ∙ slcPole n)ᗮ) : E (n + 1)) t
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [this]


/-- Off one point, almost everywhere. -/
private theorem slc_ae_ne (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
  rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton _

/-- A cap about `η ≠ 0` of radius `x ∈ [0, π]` in cosine form: `∠(u, η) ≤ x ↔ |η| cos x ≤ ⟨u, η⟩`. -/
private theorem slc_mem_cap_iff {d : ℕ} {η : E d} (hη : η ≠ 0) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π)
    (u : Metric.sphere (0 : E d) 1) : u ∈ cap η x ↔ ‖η‖ * cos x ≤ ⟪(u : E d), η⟫ := by
  show InnerProductGeometry.angle (u : E d) η ≤ x ↔ _
  have hηp : 0 < ‖η‖ := norm_pos_iff.2 hη
  rw [← (strictAntiOn_cos.le_iff_ge ⟨hx0, hxπ⟩ ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩), InnerProductGeometry.cos_angle,
    norm_eq_of_mem_sphere u, one_mul, le_div_iff₀ hηp, mul_comm]

/-- `f'' ≠ 0` forces `f ≠ 0`. -/
private theorem ptVec_ne_zero {f : List Rat'} (h : ptW3 f ≠ 0) : ptVec f ≠ 0 := by
  intro h0
  refine h ?_
  ext j
  have := congrArg (fun v : E 5 => v ⟨j.val + 2, by omega⟩) h0
  simpa [ptVec, ptW3] using this

/-- The coordinates `2, 3, 4` of `f`, read by dropping the first coordinate twice. -/
private theorem slcTail_slcTail_ptVec (f : List Rat') : slcTail (slcTail (ptVec f)) = ptW3 f := by
  ext j
  simp [slcTail, ptVec, ptW3]

/-- The union of the five-dimensional caps in cosine form. -/
private def slcTarget (fs : List (List Rat')) (x : ℝ) : Set (Metric.sphere (0 : E 5) 1) :=
  {u | ∃ f ∈ fs, ‖ptVec f‖ * cos x ≤ ⟪(u : E 5), ptVec f⟫}

private theorem sublevel_eq_slcTarget {fs : List (List Rat')} (hne : fs ≠ [])
    (hW3 : ∀ f ∈ fs, ptW3 f ≠ 0) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    {u : Metric.sphere (0 : E 5) 1 | alphaE (targetFinset fs) (u : E 5) ≤ x} = slcTarget fs x := by
  obtain ⟨f0, hf0⟩ := List.exists_mem_of_ne_nil fs hne
  have hTne : (targetFinset fs).Nonempty :=
    ⟨ptVec f0, List.mem_toFinset.2 (List.mem_map_of_mem hf0)⟩
  rw [sublevel_alphaE_eq_biUnion_cap _ hTne x]
  ext u
  simp only [mem_iUnion, targetFinset, List.mem_toFinset, List.mem_map, exists_prop, slcTarget,
    mem_ofPred_eq]
  constructor
  · rintro ⟨η, ⟨f, hf, rfl⟩, hu⟩
    exact ⟨f, hf, (slc_mem_cap_iff (ptVec_ne_zero (hW3 f hf)) hx0 hxπ u).1 hu⟩
  · rintro ⟨f, hf, hu⟩
    exact ⟨ptVec f, ⟨f, hf, rfl⟩, (slc_mem_cap_iff (ptVec_ne_zero (hW3 f hf)) hx0 hxπ u).2 hu⟩

private theorem measurableSet_slcTarget {fs : List (List Rat')} (hne : fs ≠ [])
    (hW3 : ∀ f ∈ fs, ptW3 f ≠ 0) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    MeasurableSet (slcTarget fs x) := by
  obtain ⟨f0, hf0⟩ := List.exists_mem_of_ne_nil fs hne
  have hTne : (targetFinset fs).Nonempty :=
    ⟨ptVec f0, List.mem_toFinset.2 (List.mem_map_of_mem hf0)⟩
  rw [← sublevel_eq_slcTarget hne hW3 hx0 hxπ, sublevel_alphaE_eq_biUnion_cap _ hTne x]
  exact Finset.measurableSet_biUnion _ fun η _ => (isClosed_cap η x).measurableSet

/-- The slice threshold inequality, cleared of denominators. -/
private theorem tauFun_le_iff {α B1 B2 N t u I : ℝ} (hst : 0 < sin t) (hsu : 0 < sin u) (hN : 0 < N) :
    tauFun α B1 B2 N t u ≤ I / N ↔ α ≤ cos t * B1 + sin t * (cos u * B2 + sin u * I) := by
  have e : I / N * (N * sin u) = sin u * I := by field_simp
  unfold tauFun
  rw [div_le_iff₀ (mul_pos hN hsu), e, sub_le_iff_le_add, div_le_iff₀ hst]
  constructor <;> intro h <;> linarith

/-- The double slice of the five-dimensional union at `(t, u) ∈ (0, π)²` is the union of the slice
caps of `S²` (`rem:union-general`). -/
private theorem slcTarget_slice {fs : List (List Rat')} (hW3 : ∀ f ∈ fs, ptW3 f ≠ 0) (x : ℝ)
    {t u : ℝ} (ht : t ∈ Ioo 0 π) (hu : u ∈ Ioo 0 π) :
    {z : Sph | slcMap 3 u z ∈ slcMap 4 t ⁻¹' slcTarget fs x} =
      ⋃ i ∈ Finset.range fs.length, capAt fs x t u i := by
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have key : ∀ f ∈ fs, ∀ z : Sph,
      (‖ptVec f‖ * cos x ≤ ⟪((slcMap 4 t (slcMap 3 u z) : Metric.sphere (0 : E 5) 1) : E 5), ptVec f⟫ ↔
        tauR f x t u ≤ ⟪(z : E 3), unitW3 f⟫) := by
    intro f hf z
    have hN : 0 < ‖ptW3 f‖ := norm_pos_iff.2 (hW3 f hf)
    have e1 : ⟪((slcMap 4 t (slcMap 3 u z) : Metric.sphere (0 : E 5) 1) : E 5), ptVec f⟫ =
        cos t * ratVal (f.getD 0 ratZero) + sin t * (cos u * ratVal (f.getD 1 ratZero) +
          sin u * ⟪(z : E 3), ptW3 f⟫) := by
      show ⟪geod (slcPole 4) (slcCons (geod (slcPole 3) (slcCons (z : E 3)) u)) t, ptVec f⟫ = _
      rw [inner_slcMap, inner_slcMap, slcTail_slcTail_ptVec]
      rfl
    have e2 : ⟪(z : E 3), unitW3 f⟫ = ⟪(z : E 3), ptW3 f⟫ / ‖ptW3 f‖ := by
      rw [unitW3, real_inner_smul_right, div_eq_inv_mul]
    rw [e1, e2, tauR, tauFun_le_iff hst hsu hN]
  ext z
  simp only [mem_ofPred_eq, mem_preimage, slcTarget, mem_iUnion, Finset.mem_range, capAt, capT, exists_prop]
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact (key _ hf z).1 h⟩
  · rintro ⟨i, hi, h⟩
    rw [List.getD_eq_getElem _ _ hi] at h
    exact ⟨fs[i], List.getElem_mem hi, (key _ (List.getElem_mem hi) z).2 h⟩

private theorem integral_sin_cube_zero_pi : ∫ t in (0 : ℝ)..π, sin t ^ 3 = 4 / 3 := by
  have h := integral_weight5 0 π
  rw [intervalIntegral.integral_const_mul] at h
  unfold C5 at h
  rw [cos_zero, cos_pi] at h
  linarith

private theorem integral_sin_sq_zero_pi : ∫ t in (0 : ℝ)..π, sin t ^ 2 = π / 2 := by
  have h := integral_weight4 0 π
  rw [intervalIntegral.integral_const_mul] at h
  unfold C4 at h
  rw [sin_zero, sin_pi] at h
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp at h
  linarith

/-- `lem:slice` twice: for points with `f_i'' ≠ 0` and `x ∈ [0, π]`,
`ω₅(⋃_i cap(f_i, x)) = ∫_0^π ∫_0^π A(t, u) dλ₄ dλ₅`. -/
theorem G_eq_panelInt_root {fs : List (List Rat')} (hne : fs ≠ [])
    (hW3 : ∀ f ∈ fs, ptW3 f ≠ 0) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    G (targetFinset fs) x = panelInt fs x 0 π 0 π := by
  have hA := measurableSet_slcTarget hne hW3 hx0 hxπ
  -- the inner slice: about `e₂`, the section at angle `t` is the `S²`-union `A(t, ·)`
  have hin : ∀ t ∈ Ioo 0 π, (omega 4).real {y | slcMap 4 t y ∈ slcTarget fs x} =
      ∫ u in (0 : ℝ)..π, unionAt fs x t u * ((2 / π) * sin u ^ 2) := by
    intro t ht
    refine (measureReal_slcMap (n := 3) (by norm_num)
      (hA.preimage (continuous_slcMap 4 t).measurable)).trans ?_
    rw [show (3 : ℕ) + 1 - 2 = 2 from rfl, integral_sin_sq_zero_pi, div_eq_mul_inv,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [slc_ae_ne π] with u hu huI
    rw [uIoc_of_le pi_pos.le] at huI
    rw [slcTarget_slice hW3 x ht ⟨huI.1, lt_of_le_of_ne huI.2 hu⟩]
    unfold unionAt
    field_simp
  -- the outer slice: about `e₁`
  rw [G, sublevel_eq_slcTarget hne hW3 hx0 hxπ]
  refine (measureReal_slcMap (n := 4) (by norm_num) hA).trans ?_
  rw [show (4 : ℕ) + 1 - 2 = 3 from rfl, integral_sin_cube_zero_pi, div_eq_mul_inv,
    ← intervalIntegral.integral_mul_const, panelInt]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [slc_ae_ne π] with t ht htI
  rw [uIoc_of_le pi_pos.le] at htI
  rw [hin t ⟨htI.1, lt_of_le_of_ne htI.2 ht⟩]
  ring

/-! ### 7. The chunk and the node -/

/-- `parsePoints k` returns `k` points. -/
private theorem parsePoints_length :
    ∀ (k : ℕ) (l : List Int) (fs : List (List Rat')), parsePoints k l = some fs → fs.length = k
  | 0, [], fs, h => by
    simp only [parsePoints, Option.some.injEq] at h
    subst h; rfl
  | 0, _ :: _, _, h => by simp [parsePoints] at h
  | k + 1, l, fs, h => by
    simp only [parsePoints] at h
    split at h
    · rename_i f rest _
      split at h
      · rename_i fs' hfs'
        simp only [Option.some.injEq] at h
        subst h
        simp [parsePoints_length k rest fs' hfs']
      · simp at h
    · simp at h

/-- A parsed target has at least one point (`tgtOf` refuses `k = 0`). -/
private theorem tgtOf_k_pos {p : ℕ} {pts : List Int} {T : Tgt} (h : tgtOf p pts = some T) : 1 ≤ T.k := by
  unfold tgtOf at h
  split at h
  · rename_i k rest
    split_ifs at h with hk
    split at h
    · rename_i pts' hpts'
      have hlen := parsePoints_length _ _ _ hpts'
      unfold tgtOfPoints at h
      dsimp only at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst h
      have hk' : (1 : Int) ≤ k := by simpa [ile_iff] using hk
      show 1 ≤ pts'.length
      rw [hlen]
      omega
    · simp at h
  · simp at h

/-- A passing chunk certifies its claim as a lower bound on its box's integral. -/
theorem chunkChk_sound {p pD : ℕ} (hpD : pD ≤ p) {pts : List Int} {m J : ℕ}
    (hJ : 0 < J) (hm : m ≤ J) {b : Box} (hq : b.q < b.dq) (hr : b.r < b.dr) {n : ℕ} {data : List Int}
    {claimed : Int} (h : chunkChk p pD pts m J b n data claimed = true) :
    ∃ fs, parsePoints (pts.headD 0).toNat pts.tail = some fs ∧
      (claimed : ℝ) / 2 ^ pD ≤ panelInt fs (angR m J) b.ta b.tb b.ua b.ub := by
  unfold chunkChk chunkVal at h
  rcases hTo : tgtOf p pts with _ | T
  · rw [hTo] at h; simp at h
  rcases hpans : parsePans (twoPow (p - pD)) n data with _ | pans
  · rw [hTo, hpans] at h; simp at h
  rw [hTo, hpans] at h
  dsimp only at h
  rcases hwalk : boxWalk p T (angOf p m J).c Pan.box (panelVal p T (angOf p m J).c) FUEL b
      (ctxOf p T (angOf p m J).c b) pans with _ | v
  · rw [hwalk] at h; simp at h
  rw [hwalk, ile_iff] at h
  obtain ⟨fs, hparse, hT⟩ := tgtOf_sound hTo
  refine ⟨fs, hparse, ?_⟩
  have hx : Mem p (angOf p m J).c (cos (angR m J)) := (angOf_sound hJ hm).c
  have hv := boxWalk_sound hT hx Pan.box (panelVal p T (angOf p m J).c)
    (fun c a v hc hq' hr' hev => panelVal_sound hT hx hc hq' hr' rfl hev) FUEL b _ pans v
    (ctxOf_sound hT hx hq hr) hq hr hwalk
  have h2 : ((claimed * twoPow (p - pD) : Int) : ℝ) / 2 ^ p = (claimed : ℝ) / 2 ^ pD := by
    push_cast
    rw [twoPow_cast, show (2 : ℝ) ^ p = 2 ^ pD * 2 ^ (p - pD) by
      rw [← pow_add, Nat.add_sub_cancel' hpD]]
    field_simp
  calc (claimed : ℝ) / 2 ^ pD = _ := h2.symm
    _ ≤ (v : ℝ) / 2 ^ p := div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ ≤ _ := hv

/-- **The node is sound**: a passing node check, with a passing chunk check behind each listed chunk,
certifies `G_lo / 2^{pG} ≤ G_F(x)`, the floor the census row semantics consume. -/
theorem nodeChk_sound {p pD pG : ℕ} (hpD : pD ≤ p) (hpG : pG ≤ pD) {pts : List Int}
    {m J : ℕ} (hJ : 0 < J) (hm : m ≤ J) {Glo : Int} {chunks : List (Box × Int)}
    (hnode : nodeChk p pD pts m J pG Glo chunks = true)
    (hchunks : ∀ c ∈ chunks, ∃ n data, chunkChk p pD pts m J c.1 n data c.2 = true) :
    ∃ fs, parsePoints (pts.headD 0).toNat pts.tail = some fs ∧ fs ≠ [] ∧
      (Glo : ℝ) / 2 ^ pG ≤ G (targetFinset fs) (angR m J) := by
  unfold nodeChk at hnode
  rcases hTo : tgtOf p pts with _ | T
  · rw [hTo] at hnode; simp at hnode
  rw [hTo] at hnode
  dsimp only at hnode
  rcases hwalk : boxWalk p T (angOf p m J).c Prod.fst (fun _ c => some c.2) FUEL rootBox
      (ctxOf p T (angOf p m J).c rootBox) chunks with _ | S
  · rw [hwalk] at hnode; simp at hnode
  rw [hwalk, ile_iff] at hnode
  obtain ⟨fs, hparse, hT⟩ := tgtOf_sound hTo
  have hne : fs ≠ [] := by
    intro hfs
    have := tgtOf_k_pos hTo
    rw [hT.k_eq, hfs] at this
    simp at this
  refine ⟨fs, hparse, hne, ?_⟩
  have hx : Mem p (angOf p m J).c (cos (angR m J)) := (angOf_sound hJ hm).c
  have hev : ∀ a ∈ chunks, ∀ (c : Ctx) (v : Int), CtxSound p T fs (angR m J) (Prod.fst a) c →
      a.1.q < a.1.dq → a.1.r < a.1.dr → (fun (_ : Ctx) (c : Box × Int) => some c.2) c a = some v →
      (v : ℝ) * ((2 : ℝ) ^ pD)⁻¹ ≤ panelInt fs (angR m J) a.1.ta a.1.tb a.1.ua a.1.ub := by
    intro a ha c v _ hq hr hv
    obtain ⟨n, data, hc⟩ := hchunks a ha
    obtain ⟨fs', hparse', hle⟩ := chunkChk_sound hpD hJ hm hq hr hc
    rw [hparse] at hparse'
    obtain rfl := Option.some.inj hparse'
    obtain rfl := Option.some.inj hv
    rw [← div_eq_mul_inv]
    exact hle
  have hS := boxWalk_sound_scale hT hx Prod.fst (fun _ c => some c.2) ((2 : ℝ) ^ pD)⁻¹ FUEL
    rootBox _ chunks S (ctxOf_sound hT hx (b := rootBox) (by decide) (by decide)) (by decide)
    (by decide) hev hwalk
  have hW3 : ∀ f ∈ fs, ptW3 f ≠ 0 := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
    have := hT.N2_pos i (hT.k_eq ▸ hi)
    rw [List.getD_eq_getElem _ _ hi] at this
    exact norm_pos_iff.1 this
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : 0 ≤ angR m J := by unfold angR; positivity
  have hxπ : angR m J ≤ π := by
    unfold angR
    rw [div_le_iff₀ hJ']
    have : (m : ℝ) ≤ J := by exact_mod_cast hm
    nlinarith [pi_pos]
  rw [G_eq_panelInt_root hne hW3 hx0 hxπ]
  have hroot : panelInt fs (angR m J) 0 π 0 π =
      panelInt fs (angR m J) rootBox.ta rootBox.tb rootBox.ua rootBox.ub := by
    simp [rootBox, Box.ta, Box.tb, Box.ua, Box.ub, angR]
  rw [hroot]
  calc (Glo : ℝ) / 2 ^ pG = ((Glo * twoPow (pD - pG) : Int) : ℝ) / 2 ^ pD := by
        push_cast
        rw [twoPow_cast, show (2 : ℝ) ^ pD = 2 ^ pG * 2 ^ (pD - pG) by
          rw [← pow_add, Nat.add_sub_cancel' hpG]]
        field_simp
    _ ≤ (S : ℝ) / 2 ^ pD := div_le_div_of_nonneg_right (by exact_mod_cast hnode) (by positivity)
    _ = (S : ℝ) * ((2 : ℝ) ^ pD)⁻¹ := div_eq_mul_inv _ _
    _ ≤ _ := hS

end Sausage.Census.BonfLeaf
