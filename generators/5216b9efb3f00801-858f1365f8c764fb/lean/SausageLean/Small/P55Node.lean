import SausageLean.Small.P55NodeDefs
import SausageLean.Small.K4LatSound
import SausageLean.Small.P55Slice

/-!
# The layer node evaluator is sound, and what the `𝔑` node checks certify

What `Small/P55NodeDefs.lean`'s evaluator and node checks mean.

* `regionLat3_eq_core`, `regionLayers_fst`: the first component and the bit of `regionLayers` are
  `regionL`'s (`Small/K4Lat.lean`), branch by branch, so `regionL_sound` encloses `S`.
* `RegionLayersSound p ev`: the interface a layer evaluator meets — for unit normals `n_k` with
  Gram in `G01, G02, G12` and radii `c_k ≥ 0` in `C0, C1, C2`, a `true` bit means its three
  enclosures contain `S = s{w : ⟨w, n_k⟩ ≤ c_k ∀ k}`,
  `A₂ = Σ_{k<l} s(C_k ∩ C_l) − 2 s(C₀ ∩ C₁ ∩ C₂)` and `A₃ = s(C₀ ∩ C₁ ∩ C₂)`, with the closed caps
  `C_k = capT n_k c_k` (`capLens`, `capTriple`).
* `regionLayers_sound`: `regionLayers` meets it. A cap with `c_k ≥ 1` is null
  (`capT n c ⊆ capT n 1`, of measure `0`); two caps give the lens as `cap + cap − union`
  (`union2_sound`); three caps give `A₃` from `S` and the lenses by inclusion–exclusion
  (`regionLat3_sound`, `pairOf_lens2_sound`).
* `nodeChkPsi_sound`: a passing node check encloses, at `t = τ(μ)`, the `k = 4` slice value
  `S_i(t)` (`sliceS`) and the layer areas `A₂^{(i)}(t)`, `A₃^{(i)}(t)` (`layerA`) of
  `Small/P55Slice.lean`, through `sliceS_eq_region3`, `layerA_four_two`, `layerA_four_three`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3 Sausage.Small.K4 Sausage.Small.K4Lat
  Sausage.Census.BonfLeaf.S2

/-! ## `S` is `regionL`'s value -/

/-- `regionLat3` is `lat3Core` after its precomputation. -/
theorem regionLat3_eq_core (p sl : ℕ) (g01 g02 g12 c0 c1 c2 : DI) :
    regionLat3 p sl g01 g02 g12 c0 c1 c2 =
      lat3Core p sl g01 g02 g12 c0 c1 c2 (pre p sl g01 g02 g12 c0 c1 c2)
        (lenses p (pre p sl g01 g02 g12 c0 c1 c2)) := rfl

/-- The first component and the bit of `lat3Layers` are `regionLat3`'s. -/
theorem lat3Layers_fst (p sl : ℕ) (g01 g02 g12 c0 c1 c2 : DI) :
    ((lat3Layers p sl g01 g02 g12 c0 c1 c2).1.1, (lat3Layers p sl g01 g02 g12 c0 c1 c2).2) =
      regionLat3 p sl g01 g02 g12 c0 c1 c2 := rfl

/-- The first component and the bit of `regionLayers` are `regionL`'s. -/
theorem regionLayers_fst (p sl : ℕ) (g01 g02 g12 c0 c1 c2 : DI) :
    ((regionLayers p sl g01 g02 g12 c0 c1 c2).1.1, (regionLayers p sl g01 g02 g12 c0 c1 c2).2) =
      regionL p sl g01 g02 g12 c0 c1 c2 := by
  unfold regionLayers regionL regionWith
  rcases Bool.eq_false_or_eq_true (ile (twoPow p) c0.lo) with h0 | h0 <;>
  rcases Bool.eq_false_or_eq_true (ile (twoPow p) c1.lo) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (ile (twoPow p) c2.lo) with h2 | h2 <;>
  simp only [h0, h1, h2]
  exact lat3Layers_fst p sl g01 g02 g12 c0 c1 c2

/-! ## The interface -/

/-- `Σ_{k<l} s(C_k ∩ C_l)` for the closed caps `C_k = capT n_k c_k`. -/
def capLens (n : Fin 3 → E 3) (c : Fin 3 → ℝ) : ℝ :=
  (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1)) +
    (omega 3).real (capT (n 0) (c 0) ∩ capT (n 2) (c 2)) +
    (omega 3).real (capT (n 1) (c 1) ∩ capT (n 2) (c 2))

/-- `s(C₀ ∩ C₁ ∩ C₂)` for the closed caps `C_k = capT n_k c_k`. -/
def capTriple (n : Fin 3 → E 3) (c : Fin 3 → ℝ) : ℝ :=
  (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1) ∩ capT (n 2) (c 2))

/-- **The interface of a layer node evaluator**: for unit `n_0, n_1, n_2 ∈ E 3` with Gram in
`G01, G02, G12` and radii `c_k ≥ 0` in `C0, C1, C2`, a `true` bit means the three enclosures contain
`S = s{w : ⟨w, n_k⟩ ≤ c_k ∀ k}`, `A₂ = capLens − 2 capTriple` and `A₃ = capTriple`. -/
def RegionLayersSound (p : ℕ) (ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool) :
    Prop :=
  ∀ (n : Fin 3 → E 3), (∀ k, ‖n k‖ = 1) → ∀ (G01 G02 G12 C0 C1 C2 : DI) (c : Fin 3 → ℝ),
    (Mem p G01 ⟪n 0, n 1⟫ ∧ Mem p G02 ⟪n 0, n 2⟫ ∧ Mem p G12 ⟪n 1, n 2⟫) →
    (Mem p C0 (c 0) ∧ Mem p C1 (c 1) ∧ Mem p C2 (c 2)) → (∀ k, 0 ≤ c k) →
    (ev G01 G02 G12 C0 C1 C2).2 = true →
    Mem p (ev G01 G02 G12 C0 C1 C2).1.1
        ((omega 3).real {w : sphere (0 : E 3) 1 | ∀ k, ⟪(w : E 3), n k⟫ ≤ c k}) ∧
      Mem p (ev G01 G02 G12 C0 C1 C2).1.2.1 (capLens n c - 2 * capTriple n c) ∧
      Mem p (ev G01 G02 G12 C0 C1 C2).1.2.2 (capTriple n c)

/-! ## Helpers (interval arithmetic and measure identities, as in `Small/K4LatSound.lean`) -/

/-- `ofInt p 1` encloses `1`. -/
private theorem mem_one' (p : ℕ) : Mem p (ofInt p 1) 1 := by
  have h := mem_ofInt p 1
  rwa [Int.cast_one] at h

/-- `π + π` encloses `2π`. -/
private theorem mem_twoPi' (p : ℕ) : Mem p (add (piI p) (piI p)) (2 * π) := by
  rw [two_mul]; exact mem_add (mem_piI p) (mem_piI p)

/-- `zI` encloses `0`. -/
private theorem mem_zI' (p : ℕ) : Mem p zI 0 := by simp [Mem, zI]

/-- `√(1 − X·X)` encloses `√(1 − x²)`. -/
private theorem mem_sqrt1 {p : ℕ} {X : DI} {x : ℝ} (hx : Mem p X x) :
    Mem p (sqrtNN p (sub (ofInt p 1) (mul p X X))) (√(1 - x ^ 2)) := by
  rw [sq]; exact mem_sqrtNN (mem_sub (mem_one' p) (mem_mul hx hx))

/-- An enclosure of `x` encloses every `y = x`. -/
private theorem mem_congr' {p : ℕ} {I : DI} {x y : ℝ} (h : Mem p I x) (e : x = y) :
    Mem p I y :=
  e ▸ h

/-- The divisor guard `ile 1 I.lo` gives `0 < I.lo`. -/
private theorem lo_pos_of_ile {I : DI} (h : ile 1 I.lo = true) : 0 < I.lo := by
  have := (ile_iff _ _).1 h; omega

/-- Integer order read at scale `p`. -/
private theorem cast_div_le {p : ℕ} {a b : Int} (h : a ≤ b) :
    (a : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (twoPow_cast_pos p).le

/-- The dyadic `2^p` is `1`. -/
private theorem one_div' {p : ℕ} {T : Int} (hT : T = twoPow p) : ((T : Int) : ℝ) / 2 ^ p = 1 := by
  subst hT; rw [twoPow_cast, div_self (twoPow_cast_pos p).ne']

/-- The κ-decision margin is non-negative. -/
private theorem eta_nonneg (p : ℕ) : 0 ≤ eta p := by
  unfold eta fdiv; exact Int.ediv_nonneg (twoPow_pos p).le (by norm_num)

/-- `0 < 1 − x²` gives `x ∈ (−1, 1)`. -/
private theorem Ioo_of_one_sub_sq_pos {x : ℝ} (h : 0 < 1 - x ^ 2) : x ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 (by linarith))

/-- `0 < √(1 − x²) √(1 − y²)` gives `x, y ∈ (−1, 1)`. -/
private theorem Ioo_of_sqrt_mul_pos {x y : ℝ} (h : 0 < √(1 - x ^ 2) * √(1 - y ^ 2)) :
    x ∈ Ioo (-1 : ℝ) 1 ∧ y ∈ Ioo (-1 : ℝ) 1 := by
  have hx : 0 < √(1 - x ^ 2) := by
    rcases (Real.sqrt_nonneg (1 - x ^ 2)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h; exact absurd h (lt_irrefl 0)
  have hy : 0 < √(1 - y ^ 2) := by
    rcases (Real.sqrt_nonneg (1 - y ^ 2)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h; exact absurd h (lt_irrefl 0)
  exact ⟨Ioo_of_one_sub_sq_pos (Real.sqrt_pos.1 hx), Ioo_of_one_sub_sq_pos (Real.sqrt_pos.1 hy)⟩

/-- The divisor guard of a pair certifies both thresholds in `(−1, 1)` (`s_a s_b > 0`). -/
private theorem pairOf_guard_Ioo {p sl : ℕ} {η : Int} {G CA CB SA SB R : DI} {ca cb : ℝ}
    (hSA : Mem p SA (√(1 - ca ^ 2))) (hSB : Mem p SB (√(1 - cb ^ 2)))
    (hg : (pairOf p sl η G CA CB SA SB R).guard = true) :
    ca ∈ Ioo (-1 : ℝ) 1 ∧ cb ∈ Ioo (-1 : ℝ) 1 := by
  have h' : (ile 1 (mul p SA R).lo && ile 1 (mul p SB R).lo && ile 1 (mul p SA SB).lo) = true :=
    hg
  simp only [Bool.and_eq_true] at h'
  exact Ioo_of_sqrt_mul_pos ((mem_mul hSA hSB).pos_of_lo_pos (lo_pos_of_ile h'.2))

/-- `ω` is a probability measure on `S²`. -/
private theorem omega3_real_univ : (omega 3).real (univ : Set Sph) = 1 := by
  rw [measureReal_def, omega_univ (by norm_num), ENNReal.toReal_one]

/-- A set squeezed between `Uᶜ` and `Uᶜ ∪ N` with `N` null has measure `1 − s(U)`. -/
private theorem real_eq_one_sub {S U N : Set Sph} (hU : MeasurableSet U) (h1 : Uᶜ ⊆ S)
    (h2 : S ⊆ Uᶜ ∪ N) (hN : omega 3 N = 0) : (omega 3).real S = 1 - (omega 3).real U := by
  have hc : (omega 3).real Uᶜ = 1 - (omega 3).real U := by
    rw [measureReal_compl hU, omega3_real_univ]
  have hN' : (omega 3).real N = 0 := by rw [measureReal_def, hN, ENNReal.toReal_zero]
  rw [← hc]
  refine le_antisymm ?_ (measureReal_mono h1)
  calc (omega 3).real S ≤ (omega 3).real (Uᶜ ∪ N) := measureReal_mono h2
    _ ≤ (omega 3).real Uᶜ + (omega 3).real N := measureReal_union_le _ _
    _ = (omega 3).real Uᶜ := by rw [hN', add_zero]

/-- A statement about the three indices of `Fin 3`. -/
private theorem fin3_forall {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h j => by
    match j with
    | ⟨0, _⟩ => exact h.1
    | ⟨1, _⟩ => exact h.2.1
    | ⟨2, _⟩ => exact h.2.2
    | ⟨k + 3, hk⟩ => exact absurd hk (by omega)⟩

/-- Three constraints: `s(S) = 1 − s(C₀ ∪ C₁ ∪ C₂)` (the three circles are null). -/
private theorem region3_eq {n : Fin 3 → E 3} (hn : ∀ j, ‖n j‖ = 1) (c : Fin 3 → ℝ) :
    (omega 3).real {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} =
      1 - (omega 3).real (capT (n 0) (c 0) ∪ capT (n 1) (c 1) ∪ capT (n 2) (c 2)) := by
  refine real_eq_one_sub (N := {u : Sph | ⟪(u : E 3), n 0⟫ = c 0} ∪
      {u : Sph | ⟪(u : E 3), n 1⟫ = c 1} ∪ {u : Sph | ⟪(u : E 3), n 2⟫ = c 2})
    (((measurableSet_capT _ _).union (measurableSet_capT _ _)).union (measurableSet_capT _ _))
    ?_ ?_ (measure_union_null (measure_union_null (omega_circle_null (hn 0) _)
      (omega_circle_null (hn 1) _)) (omega_circle_null (hn 2) _))
  · intro w hw
    simp only [mem_compl_iff, mem_union, not_or, capT, mem_ofPred_eq, not_le] at hw
    rw [mem_ofPred_eq]
    exact fin3_forall.2 ⟨hw.1.1.le, hw.1.2.le, hw.2.le⟩
  · intro w hw
    rw [mem_ofPred_eq] at hw
    have hw' := fin3_forall.1 hw
    by_cases hU : w ∈ capT (n 0) (c 0) ∪ capT (n 1) (c 1) ∪ capT (n 2) (c 2)
    · right
      simp only [mem_union, capT, mem_ofPred_eq] at hU ⊢
      rcases hU with (h | h) | h
      · exact Or.inl (Or.inl (le_antisymm hw'.1 h))
      · exact Or.inl (Or.inr (le_antisymm hw'.2.1 h))
      · exact Or.inr (le_antisymm hw'.2.2 h)
    · exact Or.inl hU

/-- Inclusion–exclusion for three sets. -/
private theorem real_union3 {A B C : Set Sph} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (omega 3).real (A ∪ B ∪ C) = (omega 3).real A + (omega 3).real B + (omega 3).real C
      - (omega 3).real (A ∩ B) - (omega 3).real (A ∩ C) - (omega 3).real (B ∩ C)
      + (omega 3).real (A ∩ B ∩ C) := by
  have e1 := measureReal_union_add_inter (μ := omega 3) (s := A ∪ B) hC
  have e2 := measureReal_union_add_inter (μ := omega 3) (s := A) hB
  have e3 := measureReal_union_add_inter (μ := omega 3) (s := A ∩ C) (hB.inter hC)
  rw [union_inter_distrib_right] at e1
  have h4 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext; simp only [mem_inter_iff]; tauto
  rw [h4] at e3
  linarith

/-- The bit of `regionLat3` certifies the three thresholds in `(−1, 1)`: its pair guards
`s_a s_b > 0`. -/
private theorem regionLat3_bit_Ioo {p sl : ℕ} {G01 G02 G12 C0 C1 C2 : DI} {c : Fin 3 → ℝ}
    (hC : Mem p C0 (c 0) ∧ Mem p C1 (c 1) ∧ Mem p C2 (c 2))
    (h : (regionLat3 p sl G01 G02 G12 C0 C1 C2).2 = true) : ∀ j, c j ∈ Ioo (-1 : ℝ) 1 := by
  unfold regionLat3 at h
  extract_lets +lift at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  have hq : (pre p sl G01 G02 G12 C0 C1 C2).guard = true := h.1.1.1.1.1.1.1.1.1.1.1
  have hq' : (_ && _ && _) = true := hq
  simp only [Bool.and_eq_true] at hq'
  have h01 := pairOf_guard_Ioo (mem_sqrt1 hC.1) (mem_sqrt1 hC.2.1) hq'.1.1
  have h02 := pairOf_guard_Ioo (mem_sqrt1 hC.1) (mem_sqrt1 hC.2.2) hq'.1.2
  exact fin3_forall.2 ⟨h01.1, h01.2, h02.2⟩

/-! ## Null caps, two caps, three caps -/

/-- A subset of a cap `capT a c` with `c ≥ 1` is null (`capT a c ⊆ capT a 1`, of measure `0`). -/
private theorem null_sub {a : E 3} (ha : ‖a‖ = 1) {ca : ℝ} (hc : 1 ≤ ca) {X : Set Sph}
    (hX : X ⊆ capT a ca) : (omega 3).real X = 0 := by
  have h1 : (omega 3).real (capT a 1) = 0 := by
    rw [omega_capT ha ⟨by norm_num, le_rfl⟩]; norm_num
  exact le_antisymm ((measureReal_mono (hX.trans (capT_anti hc))).trans h1.le) measureReal_nonneg

/-- `C₀` null: the lenses through it and the triple vanish. -/
private theorem null0 {n : Fin 3 → E 3} (hn : ∀ j, ‖n j‖ = 1) {c : Fin 3 → ℝ} (h : 1 ≤ c 0) :
    (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1)) = 0 ∧
      (omega 3).real (capT (n 0) (c 0) ∩ capT (n 2) (c 2)) = 0 ∧ capTriple n c = 0 :=
  ⟨null_sub (hn 0) h inter_subset_left, null_sub (hn 0) h inter_subset_left,
    null_sub (hn 0) h fun _ hw => hw.1.1⟩

/-- `C₁` null: the lenses through it and the triple vanish. -/
private theorem null1 {n : Fin 3 → E 3} (hn : ∀ j, ‖n j‖ = 1) {c : Fin 3 → ℝ} (h : 1 ≤ c 1) :
    (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1)) = 0 ∧
      (omega 3).real (capT (n 1) (c 1) ∩ capT (n 2) (c 2)) = 0 ∧ capTriple n c = 0 :=
  ⟨null_sub (hn 1) h inter_subset_right, null_sub (hn 1) h inter_subset_left,
    null_sub (hn 1) h fun _ hw => hw.1.2⟩

/-- `C₂` null: the lenses through it and the triple vanish. -/
private theorem null2 {n : Fin 3 → E 3} (hn : ∀ j, ‖n j‖ = 1) {c : Fin 3 → ℝ} (h : 1 ≤ c 2) :
    (omega 3).real (capT (n 0) (c 0) ∩ capT (n 2) (c 2)) = 0 ∧
      (omega 3).real (capT (n 1) (c 1) ∩ capT (n 2) (c 2)) = 0 ∧ capTriple n c = 0 :=
  ⟨null_sub (hn 2) h inter_subset_right, null_sub (hn 2) h inter_subset_right,
    null_sub (hn 2) h fun _ hw => hw.2⟩

/-- No lens and no triple: both layer enclosures `zI` are sound. -/
private theorem zero_layers {p : ℕ} {n : Fin 3 → E 3} {c : Fin 3 → ℝ}
    (h01 : (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1)) = 0)
    (h02 : (omega 3).real (capT (n 0) (c 0) ∩ capT (n 2) (c 2)) = 0)
    (h12 : (omega 3).real (capT (n 1) (c 1) ∩ capT (n 2) (c 2)) = 0) (ht : capTriple n c = 0) :
    Mem p zI (capLens n c - 2 * capTriple n c) ∧ Mem p zI (capTriple n c) :=
  ⟨mem_congr' (mem_zI' p) (by unfold capLens; rw [h01, h02, h12, ht]; ring),
    mem_congr' (mem_zI' p) ht.symm⟩

/-- **Two caps**: the lens is `cap + cap − union`, `(1 − c_a)/2 + (1 − c_b)/2 − s(C_a ∪ C_b)`. -/
private theorem two_sound {p sl : ℕ} {a b : E 3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {ca cb : ℝ}
    (hca : ca ∈ Icc (-1 : ℝ) 1) (hcb : cb ∈ Icc (-1 : ℝ) 1) {G CA CB : DI}
    (hG : Mem p G ⟪a, b⟫) (hCA : Mem p CA ca) (hCB : Mem p CB cb)
    (h : (union2 p sl G CA CB).2 = true) :
    Mem p (sub (add (halve (sub (ofInt p 1) CA) 1) (halve (sub (ofInt p 1) CB) 1))
      (union2 p sl G CA CB).1) ((omega 3).real (capT a ca ∩ capT b cb)) := by
  have hU := union2_sound ha hb hca hcb hG hCA hCB h
  have hone := mem_one' p
  refine mem_congr' (mem_sub (mem_add (mem_halve 1 (mem_sub hone hCA))
    (mem_halve 1 (mem_sub hone hCB))) hU) ?_
  have e := measureReal_union_add_inter (μ := omega 3) (s := capT a ca) (measurableSet_capT b cb)
  rw [omega_capT ha hca, omega_capT hb hcb] at e
  rw [pow_one]; linarith

/-- `A₃` by inclusion–exclusion: `(1 − S) − (Σ cap − Σ lens)/4π` is the triple. -/
private theorem a3_eq {S c0 c1 c2 l01 l02 l12 t : ℝ}
    (hS : S = 1 - ((1 - c0) / 2 + (1 - c1) / 2 + (1 - c2) / 2 - l01 - l02 - l12 + t)) :
    (1 - S) - (2 * π * (1 - c0) + 2 * π * (1 - c1) + 2 * π * (1 - c2) -
      (4 * π * l01 + 4 * π * l02 + 4 * π * l12)) / (2 * π + 2 * π) = t := by
  have hpos : (2 * π + 2 * π) ≠ 0 := by positivity
  have hd : (2 * π * (1 - c0) + 2 * π * (1 - c1) + 2 * π * (1 - c2) -
      (4 * π * l01 + 4 * π * l02 + 4 * π * l12)) / (2 * π + 2 * π) =
      (1 - c0) / 2 + (1 - c1) / 2 + (1 - c2) / 2 - (l01 + l02 + l12) := by
    rw [div_eq_iff hpos]; ring
  rw [hd, hS]; ring

/-- `A₂ = Σ lens/4π − 2 A₃`. -/
private theorem a2_eq (l01 l02 l12 t : ℝ) :
    (4 * π * l01 + 4 * π * l02 + 4 * π * l12) / (2 * π + 2 * π) - (t + t) =
      l01 + l02 + l12 - 2 * t := by
  have hpos : (2 * π + 2 * π) ≠ 0 := by positivity
  have hd : (4 * π * l01 + 4 * π * l02 + 4 * π * l12) / (2 * π + 2 * π) = l01 + l02 + l12 := by
    rw [div_eq_iff hpos]; ring
  rw [hd]; ring

/-- **Three caps**: `lat3Layers` is sound (thresholds `c_k ≥ 0`; the bit certifies `c_k < 1`). -/
private theorem lat3Layers_sound {p sl : ℕ} (n : Fin 3 → E 3) (hn : ∀ j, ‖n j‖ = 1)
    {G01 G02 G12 C0 C1 C2 : DI} {c : Fin 3 → ℝ}
    (hG : Mem p G01 ⟪n 0, n 1⟫ ∧ Mem p G02 ⟪n 0, n 2⟫ ∧ Mem p G12 ⟪n 1, n 2⟫)
    (hC : Mem p C0 (c 0) ∧ Mem p C1 (c 1) ∧ Mem p C2 (c 2)) (hc : ∀ j, 0 ≤ c j)
    (h : (lat3Layers p sl G01 G02 G12 C0 C1 C2).2 = true) :
    Mem p (lat3Layers p sl G01 G02 G12 C0 C1 C2).1.2.1 (capLens n c - 2 * capTriple n c) ∧
      Mem p (lat3Layers p sl G01 G02 G12 C0 C1 C2).1.2.2 (capTriple n c) := by
  have hbit : (regionLat3 p sl G01 G02 G12 C0 C1 C2).2 = true := h
  have hcI := regionLat3_bit_Ioo hC hbit
  have hS := regionLat3_sound n hn hG hC (fun j => ⟨hc j, (hcI j).2⟩) hbit
  obtain ⟨hG01, hG02, hG12⟩ := hG
  obtain ⟨hC0, hC1, hC2⟩ := hC
  obtain ⟨hc0I, hc1I, hc2I⟩ := fin3_forall.1 hcI
  have hc0 : c 0 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc0I
  have hc1 : c 1 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc1I
  have hc2 : c 2 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc2I
  have hone := mem_one' p
  have h2π := mem_twoPi' p
  unfold lat3Layers
  extract_lets +lift one twoPi fourPi q L R capSum lsum A3 A2
  dsimp only
  have hR : Mem p R.1 ((omega 3).real {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j}) :=
    hS
  -- the bits of `lat3Core` used here: the pair guards, the lens bits and `4π > 0`
  have hb : (lat3Core p sl G01 G02 G12 C0 C1 C2 q L).2 = true := h
  unfold lat3Core at hb
  extract_lets +lift at hb
  dsimp only at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hL1⟩, hL2⟩, hL3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hfp⟩, -⟩ := hb
  have hfp0 : 0 < fourPi.lo := lo_pos_of_ile hfp
  have hq' : (q.P01.guard && q.P02.guard && q.P12.guard) = true := hq
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨⟨hg01, hg02⟩, hg12⟩ := hq'
  -- the square roots, caps and lenses of `pre`
  have hs0 : Mem p (sqrtNN p (sub (ofInt p 1) (mul p C0 C0))) (√(1 - c 0 ^ 2)) := mem_sqrt1 hC0
  have hs1 : Mem p (sqrtNN p (sub (ofInt p 1) (mul p C1 C1))) (√(1 - c 1 ^ 2)) := mem_sqrt1 hC1
  have hs2 : Mem p (sqrtNN p (sub (ofInt p 1) (mul p C2 C2))) (√(1 - c 2 ^ 2)) := mem_sqrt1 hC2
  have hr01 : Mem p q.r01 (√(1 - ⟪n 0, n 1⟫ ^ 2)) := mem_sqrt1 hG01
  have hr02 : Mem p q.r02 (√(1 - ⟪n 0, n 2⟫ ^ 2)) := mem_sqrt1 hG02
  have hr12 : Mem p q.r12 (√(1 - ⟪n 1, n 2⟫ ^ 2)) := mem_sqrt1 hG12
  have hcap0 : Mem p q.cap0 (2 * π * (1 - c 0)) := mem_mul h2π (mem_sub hone hC0)
  have hcap1 : Mem p q.cap1 (2 * π * (1 - c 1)) := mem_mul h2π (mem_sub hone hC1)
  have hcap2 : Mem p q.cap2 (2 * π * (1 - c 2)) := mem_mul h2π (mem_sub hone hC2)
  have hη := eta_nonneg p
  have hL1m : Mem p L.1.1 (4 * π * (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1))) :=
    pairOf_lens2_sound hη (hn 0) (hn 1) hc0 hc1 hG01 hC0 hC1 hs0 hs1 hr01 hcap0 hcap1 h2π hg01 hL1
  have hL2m : Mem p L.2.1.1 (4 * π * (omega 3).real (capT (n 0) (c 0) ∩ capT (n 2) (c 2))) :=
    pairOf_lens2_sound hη (hn 0) (hn 2) hc0 hc2 hG02 hC0 hC2 hs0 hs2 hr02 hcap0 hcap2 h2π hg02 hL2
  have hL3m : Mem p L.2.2.1 (4 * π * (omega 3).real (capT (n 1) (c 1) ∩ capT (n 2) (c 2))) :=
    pairOf_lens2_sound hη (hn 1) (hn 2) hc1 hc2 hG12 hC1 hC2 hs1 hs2 hr12 hcap1 hcap2 h2π hg12 hL3
  have hlsum := mem_add (mem_add hL1m hL2m) hL3m
  have h4π := mem_add h2π h2π
  -- `S = 1 − Σ s(C_k) + Σ s(C_k ∩ C_l) − s(C₀ ∩ C₁ ∩ C₂)`
  have hSeq := region3_eq hn c
  rw [real_union3 (A := capT (n 0) (c 0)) (measurableSet_capT (n 1) (c 1))
    (measurableSet_capT (n 2) (c 2)), omega_capT (hn 0) hc0, omega_capT (hn 1) hc1,
    omega_capT (hn 2) hc2] at hSeq
  have hA3 : Mem p A3 (capTriple n c) :=
    mem_congr' (mem_sub (mem_sub hone hR) (mem_divPos hfp0
      (mem_sub (mem_add (mem_add hcap0 hcap1) hcap2) hlsum) h4π)) (a3_eq hSeq)
  exact ⟨mem_congr' (mem_sub (mem_divPos hfp0 hlsum h4π) (mem_add hA3 hA3)) (a2_eq _ _ _ _), hA3⟩

/-- **The production layer evaluator is sound.** -/
theorem regionLayers_sound (p sl : ℕ) : RegionLayersSound p (regionLayers p sl) := by
  intro n hn G01 G02 G12 C0 C1 C2 c hG hC hcnn h
  have hfst := regionLayers_fst p sl G01 G02 G12 C0 C1 C2
  have hf1 : (regionLayers p sl G01 G02 G12 C0 C1 C2).1.1 =
      (regionL p sl G01 G02 G12 C0 C1 C2).1 := congrArg Prod.fst hfst
  have hf2 : (regionLayers p sl G01 G02 G12 C0 C1 C2).2 =
      (regionL p sl G01 G02 G12 C0 C1 C2).2 := congrArg Prod.snd hfst
  have hS := regionL_sound n hn hG hC (by rw [← hf2]; exact h)
  rw [← hf1] at hS
  refine ⟨hS, ?_⟩
  obtain ⟨hC0, hC1, hC2⟩ := hC
  have hlat := lat3Layers_sound (sl := sl) n hn hG ⟨hC0, hC1, hC2⟩ hcnn
  unfold regionLayers at h ⊢
  extract_lets +lift T one e0 e1 e2 ok two
  extract_lets +lift at h
  have hT : T = twoPow p := rfl
  -- `c_k.lo ≥ 2^p`: `c_k ≥ 1`, and the cap `C_k` is null
  have hge : ∀ {X : DI} {x : ℝ}, Mem p X x → ile T X.lo = true → 1 ≤ x := fun hX he =>
    (one_div' hT).symm.le.trans ((cast_div_le ((ile_iff _ _).1 he)).trans hX.1)
  have hlt : ∀ {X : DI} {x : ℝ}, Mem p X x → ile T X.hi = false → x < 1 := by
    intro X x hX he
    have h1 : ¬ T ≤ X.hi := fun h' => Bool.eq_false_iff.1 he ((ile_iff _ _).2 h')
    calc x ≤ (X.hi : ℝ) / 2 ^ p := hX.2
      _ < (T : ℝ) / 2 ^ p :=
        div_lt_div_of_pos_right (by exact_mod_cast (not_le.1 h1)) (twoPow_cast_pos p)
      _ = 1 := one_div' hT
  -- what `ok` certifies: `c_k < 1` for every cap kept
  have hokd : ok = true → (e0 = false → c 0 < 1) ∧ (e1 = false → c 1 < 1) ∧
      (e2 = false → c 2 < 1) := by
    intro hok
    have h' : (ile 0 C0.lo && ile 0 C1.lo && ile 0 C2.lo && (e0 || !ile T C0.hi) &&
        (e1 || !ile T C1.hi) && (e2 || !ile T C2.hi)) = true := hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h'
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, h3⟩, h4⟩, h5⟩ := h'
    exact ⟨fun he => hlt hC0 (h3.resolve_left (by simp [he])),
      fun he => hlt hC1 (h4.resolve_left (by simp [he])),
      fun he => hlt hC2 (h5.resolve_left (by simp [he]))⟩
  have hI : ∀ k, c k < 1 → c k ∈ Icc (-1 : ℝ) 1 := fun k hk => ⟨by linarith [hcnn k], hk.le⟩
  rcases Bool.eq_false_or_eq_true e0 with he0 | he0 <;>
  rcases Bool.eq_false_or_eq_true e1 with he1 | he1 <;>
  rcases Bool.eq_false_or_eq_true e2 with he2 | he2 <;>
  simp only [he0, he1, he2, two, Bool.and_eq_true] at h ⊢
  · -- no cap
    obtain ⟨h01, h02, ht⟩ := null0 hn (hge hC0 he0)
    exact zero_layers h01 h02 (null1 hn (hge hC1 he1)).2.1 ht
  · -- the cap `C₂` alone
    obtain ⟨h01, h02, ht⟩ := null0 hn (hge hC0 he0)
    exact zero_layers h01 h02 (null1 hn (hge hC1 he1)).2.1 ht
  · -- the cap `C₁` alone
    obtain ⟨h01, h02, ht⟩ := null0 hn (hge hC0 he0)
    exact zero_layers h01 h02 (null2 hn (hge hC2 he2)).2.1 ht
  · -- the caps `C₁, C₂`
    obtain ⟨hu, hok⟩ := h
    obtain ⟨-, h1lt, h2lt⟩ := hokd hok
    obtain ⟨h01, h02, ht⟩ := null0 hn (hge hC0 he0)
    refine ⟨mem_congr' (two_sound (hn 1) (hn 2) (hI 1 (h1lt he1)) (hI 2 (h2lt he2)) hG.2.2 hC1
      hC2 hu) ?_, mem_congr' (mem_zI' p) ht.symm⟩
    unfold capLens; rw [h01, h02, ht]; ring
  · -- the cap `C₀` alone
    obtain ⟨h01, h12, ht⟩ := null1 hn (hge hC1 he1)
    exact zero_layers h01 (null2 hn (hge hC2 he2)).1 h12 ht
  · -- the caps `C₀, C₂`
    obtain ⟨hu, hok⟩ := h
    obtain ⟨h0lt, -, h2lt⟩ := hokd hok
    obtain ⟨h01, h12, ht⟩ := null1 hn (hge hC1 he1)
    refine ⟨mem_congr' (two_sound (hn 0) (hn 2) (hI 0 (h0lt he0)) (hI 2 (h2lt he2)) hG.2.1 hC0
      hC2 hu) ?_, mem_congr' (mem_zI' p) ht.symm⟩
    unfold capLens; rw [h01, h12, ht]; ring
  · -- the caps `C₀, C₁`
    obtain ⟨hu, hok⟩ := h
    obtain ⟨h0lt, h1lt, -⟩ := hokd hok
    obtain ⟨h02, h12, ht⟩ := null2 hn (hge hC2 he2)
    refine ⟨mem_congr' (two_sound (hn 0) (hn 1) (hI 0 (h0lt he0)) (hI 1 (h1lt he1)) hG.1 hC0
      hC1 hu) ?_, mem_congr' (mem_zI' p) ht.symm⟩
    unfold capLens; rw [h02, h12, ht]; ring
  · -- three caps
    exact hlat h

/-! ## The node checks -/

section Nodes

variable {ev : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool} {p : ℕ} {G : Six DI}
  {i : Fin 4} {mus : List Int} {cS c2 c3 : List (Int × Int)}

/-- **One node check**: the pair cosines of cell `i` lie in `(−1, 1)`, `μ ≥ 0`, and the claims
enclose `S_i(τ(μ))`, `A₂^{(i)}(τ(μ))` and `A₃^{(i)}(τ(μ))`. -/
theorem nodeChkPsi_sound (hev : RegionLayersSound p ev) {e : Fin 4 → E 4} (he : ∀ i, ‖e i‖ = 1)
    (hG : ∀ q, Mem p (G.get q) ⟪e (pairI q), e (pairJ q)⟫) {m : Int} {xS x2 x3 : Int × Int}
    (h : nodeChkPsi ev p G i m xS x2 x3 = true) :
    (∀ k, ⟪e i, e (i.succAbove k)⟫ ∈ Ioo (-1 : ℝ) 1) ∧ 0 ≤ m ∧
      ((xS.1 : ℝ) / 2 ^ p ≤ sliceS e i (tauOf p m) ∧ sliceS e i (tauOf p m) ≤ (xS.2 : ℝ) / 2 ^ p) ∧
      ((x2.1 : ℝ) / 2 ^ p ≤ layerA e i 2 (tauOf p m) ∧
        layerA e i 2 (tauOf p m) ≤ (x2.2 : ℝ) / 2 ^ p) ∧
      ((x3.1 : ℝ) / 2 ^ p ≤ layerA e i 3 (tauOf p m) ∧
        layerA e i 3 (tauOf p m) ≤ (x3.2 : ℝ) / 2 ^ p) := by
  unfold nodeChkPsi at h
  simp only [inClaim, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm0, hok⟩, hbit⟩, hS1, hS2⟩, h21, h22⟩, h31, h32⟩ := h
  rw [ile_iff] at hm0 hS1 hS2 h21 h22 h31 h32
  obtain ⟨hg, mn01, mn02, mn12, mb0, mb1, mb2⟩ := mem_cellData he hG i hok
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  set μ : ℝ := (m : ℝ) / 2 ^ p with hμdef
  have hμ : 0 ≤ μ := div_nonneg (by exact_mod_cast hm0) h2p.le
  obtain ⟨hrS, hr2, hr3⟩ := hev (cellNormals he i) (norm_cellNormals_of_Ioo he i hg) _ _ _ _ _ _
    (fun k => μ * wallB e i (i.succAbove k))
    ⟨by rw [inner_cellNormals]; exact mn01, by rw [inner_cellNormals]; exact mn02,
      by rw [inner_cellNormals]; exact mn12⟩
    ⟨mem_mul (mem_pt p m) mb0, mem_mul (mem_pt p m) mb1, mem_mul (mem_pt p m) mb2⟩
    (fun k => mul_nonneg hμ (wallB_nonneg (hg k))) hbit
  rw [← sliceS_eq_region3 he i hg hμ] at hrS
  have hr2' := mem_congr' hr2 (layerA_four_two he i hg hμ).symm
  have hr3' := mem_congr' hr3 (layerA_four_three he i hg hμ).symm
  have hτ : tauOf p m = μ / √(1 + μ ^ 2) := rfl
  rw [hτ]
  exact ⟨hg, hm0, ⟨(cast_div_le hS1).trans hrS.1, hrS.2.trans (cast_div_le hS2)⟩,
    ⟨(cast_div_le h21).trans hr2'.1, hr2'.2.trans (cast_div_le h22)⟩,
    ⟨(cast_div_le h31).trans hr3'.1, hr3'.2.trans (cast_div_le h32)⟩⟩

/-- What a node at index `a` certifies (`K4.nodeAt_sound` with three claim lists). -/
theorem nodeAtPsi_sound {a : ℕ} (h : nodeAtPsi ev p G i mus cS c2 c3 a = true) :
    ∃ m xS x2 x3, mus[a]? = some m ∧ cS[a]? = some xS ∧ c2[a]? = some x2 ∧ c3[a]? = some x3 ∧
      (a = 0 → m = 0) ∧ (∀ m', mus[a + 1]? = some m' → m ≤ m') ∧
      nodeChkPsi ev p G i m xS x2 x3 = true := by
  unfold nodeAtPsi at h
  rcases hm : mus[a]? with _ | m <;> rcases hx : cS[a]? with _ | xS <;>
    rcases hy : c2[a]? with _ | x2 <;> rcases hz : c3[a]? with _ | x3 <;>
    rw [hm, hx, hy, hz] at h <;> try cases h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, hs⟩, hn⟩ := h
  refine ⟨m, xS, x2, x3, rfl, rfl, rfl, rfl, fun ha => ?_, fun m' hm' => ?_, hn⟩
  · subst ha
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, ile_iff] at h0
    omega
  · rw [hm'] at hs
    exact (ile_iff _ _).1 hs

/-- A run of `k` nodes from `a` is the conjunction of its nodes and the length conditions. -/
theorem nodeRunPsi_iff (a k : ℕ) :
    nodeRunPsi ev p G i mus cS c2 c3 a k = true ↔
      (mus.length = cS.length ∧ mus.length = c2.length ∧ mus.length = c3.length) ∧
        ∀ b < k, nodeAtPsi ev p G i mus cS c2 c3 (a + b) = true := by
  induction k generalizing a with
  | zero => simp [nodeRunPsi, and_assoc]
  | succ k ih =>
    simp only [nodeRunPsi, Bool.and_eq_true, ih]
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

end Nodes

end Sausage.Small.P55
