import SausageLean.Small.K4LatBands
import SausageLean.Small.K4LatSlice
import SausageLean.Small.K4LatVertex

/-!
# The (L′) node evaluator is sound: `regionLat3_sound`, `regionL_sound`

STATUS: LIVE — lane `k4fin`, 2026-10-12 (helper `k4f-sound`). The node (`sliceS_eq_region`):
`S = {w ∈ S² : ⟨w, n_j⟩ ≤ c_j, j = 0, 1, 2}`. Up to the three null circles `{⟨w, n_j⟩ = c_j}`
(`omega_circle_null`), `S` is the complement of `C₀ ∪ C₁ ∪ C₂` (`C_j = capT n_j c_j`), so
`s(S) = 1 − Σ s(C_j) + Σ s(C_j ∩ C_k) − s(C₀ ∩ C₁ ∩ C₂)` (inclusion–exclusion for three sets, as in
`Cert1D/TripleBridge.lean`), with `s(C_j) = (1 − c_j)/2` (`omega_capT`), the lenses enclosed by
`pairOf_lens2_sound`, and `s(C₀ ∩ C₁ ∩ C₂) = s(C₁ ∩ C₂) − s(C₁ ∩ C₂ ∩ C₀ᶜ)` with the last term
`(1/4π) ∫_{−1}^{c₀} ov dz` (`tb_eq_integral`) enclosed by `sumBands_sound`. The hypotheses of
`sumBands_sound` are discharged here: the `Side` records from `pre`/`lenses` (`SideGood`), the breakpoint
enclosures from the dyadic arithmetic (`BPGood`: the tangency heights are `sPlus`/`sMinus` of the Gram and
threshold enclosures), the clusters from `exists_cluster_of_mem`/`mem_of_mem_clusterize`, and the coverage
of every breakpoint height in `[−1, c₀]`: a tangency height is enclosed by its candidate, a vertex height by
one of the two vertex candidates (`vertex_height`; `apart` excludes a vertex altogether), and a candidate is
dropped only when certified outside `[−1, c₀]`. `regionL_sound` adds the empty-cap dispatch of
`regionWith`: a cap with `c_j ≥ 1` is null and its constraint holds everywhere, two caps go through
`union2_sound`, one cap is `(1 + c_j)/2`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace
open Sausage.Census.BonfLeaf.S2
open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3

noncomputable section

namespace Sausage.Small.K4Lat

/-! ### Interval-arithmetic helpers -/

/-- `ofInt p 1` encloses `1`. -/
private theorem mem_one' (p : ℕ) : Mem p (ofInt p 1) 1 := by
  have h := mem_ofInt p 1
  rwa [Int.cast_one] at h

/-- `π + π` encloses `2π`. -/
private theorem mem_twoPi' (p : ℕ) : Mem p (add (piI p) (piI p)) (2 * π) := by
  rw [two_mul]; exact mem_add (mem_piI p) (mem_piI p)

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

/-- The converse of `cast_div_le`. -/
private theorem le_of_cast_div_le {p : ℕ} {a b : Int} (h : (a : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p) :
    a ≤ b := by
  have := (div_le_div_iff_of_pos_right (twoPow_cast_pos p)).1 h
  exact_mod_cast this

/-- The dyadic `−2^p` is `−1`. -/
private theorem neg_one_div {p : ℕ} {T : Int} (hT : T = twoPow p) :
    ((isub 0 T : Int) : ℝ) / 2 ^ p = -1 := by
  subst hT
  rw [isub_eq, Int.cast_sub, Int.cast_zero, twoPow_cast, zero_sub, neg_div,
    div_self (twoPow_cast_pos p).ne']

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

/-! ### Breakpoint records of each kind -/

/-- The end `−1` (kind `0`). -/
private theorem bpGood_k0 {p : ℕ} {n₀ n₁ n₂ : E 3} {c₀ c₁ c₂ : ℝ} {z : DI}
    (hz : Mem p z (-1)) : BPGood p n₀ n₁ n₂ c₀ c₁ c₂ ⟨z, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact hz | simp at h

/-- The end `c₀` (kind `1`). -/
private theorem bpGood_k1 {p : ℕ} {n₀ n₁ n₂ : E 3} {c₀ c₁ c₂ : ℝ} {z : DI}
    (hz : Mem p z c₀) : BPGood p n₀ n₁ n₂ c₀ c₁ c₂ ⟨z, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact hz | simp at h

/-- The upper tangency of circle 1 (kind `2`). -/
private theorem bpGood_k2 {p : ℕ} {n₀ n₁ n₂ : E 3} {c₀ c₁ c₂ : ℝ} {z : DI}
    (hz : Mem p z (sPlus ⟪n₀, n₁⟫ c₁)) : BPGood p n₀ n₁ n₂ c₀ c₁ c₂ ⟨z, 2⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact hz | simp at h

/-- The lower tangency of circle 1 (kind `3`). -/
private theorem bpGood_k3 {p : ℕ} {n₀ n₁ n₂ : E 3} {c₀ c₁ c₂ : ℝ} {z : DI}
    (hz : Mem p z (sMinus ⟪n₀, n₁⟫ c₁)) : BPGood p n₀ n₁ n₂ c₀ c₁ c₂ ⟨z, 3⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact hz | simp at h

/-- The upper tangency of circle 2 (kind `4`). -/
private theorem bpGood_k4 {p : ℕ} {n₀ n₁ n₂ : E 3} {c₀ c₁ c₂ : ℝ} {z : DI}
    (hz : Mem p z (sPlus ⟪n₀, n₂⟫ c₂)) : BPGood p n₀ n₁ n₂ c₀ c₁ c₂ ⟨z, 4⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact hz | simp at h

/-- The lower tangency of circle 2 (kind `5`). -/
private theorem bpGood_k5 {p : ℕ} {n₀ n₁ n₂ : E 3} {c₀ c₁ c₂ : ℝ} {z : DI}
    (hz : Mem p z (sMinus ⟪n₀, n₂⟫ c₂)) : BPGood p n₀ n₁ n₂ c₀ c₁ c₂ ⟨z, 5⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> first | exact hz | simp at h

/-- A vertex (kind `6`): nothing is demanded. -/
private theorem bpGood_k6 {p : ℕ} {n₀ n₁ n₂ : E 3} {c₀ c₁ c₂ : ℝ} {b : BP} (hk : b.k = 6) :
    BPGood p n₀ n₁ n₂ c₀ c₁ c₂ b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega

/-! ### Measure helpers -/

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

/-- One constraint: `s{⟨w, a⟩ ≤ c} = 1 − s(capT a c)` (the circle `{⟨w, a⟩ = c}` is null). -/
private theorem region1_eq {a : E 3} (ha : ‖a‖ = 1) (ca : ℝ) :
    (omega 3).real {w : sphere (0 : E 3) 1 | ⟪(w : E 3), a⟫ ≤ ca} =
      1 - (omega 3).real (capT a ca) := by
  refine real_eq_one_sub (N := {u : Sph | ⟪(u : E 3), a⟫ = ca}) (measurableSet_capT a ca) ?_ ?_
    (omega_circle_null ha ca)
  · intro w hw
    simp only [mem_compl_iff, capT, mem_ofPred_eq, not_le] at hw ⊢
    exact hw.le
  · intro w hw
    simp only [mem_ofPred_eq] at hw
    by_cases hU : w ∈ capT a ca
    · exact Or.inr (le_antisymm hw hU)
    · exact Or.inl hU

/-- Two constraints: `s{⟨w, a⟩ ≤ c_a, ⟨w, b⟩ ≤ c_b} = 1 − s(capT a c_a ∪ capT b c_b)`. -/
private theorem region2_eq {a b : E 3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ca cb : ℝ) :
    (omega 3).real {w : sphere (0 : E 3) 1 | ⟪(w : E 3), a⟫ ≤ ca ∧ ⟪(w : E 3), b⟫ ≤ cb} =
      1 - (omega 3).real (capT a ca ∪ capT b cb) := by
  refine real_eq_one_sub (N := {u : Sph | ⟪(u : E 3), a⟫ = ca} ∪ {u : Sph | ⟪(u : E 3), b⟫ = cb})
    ((measurableSet_capT a ca).union (measurableSet_capT b cb)) ?_ ?_
    (measure_union_null (omega_circle_null ha ca) (omega_circle_null hb cb))
  · intro w hw
    simp only [mem_compl_iff, mem_union, not_or, capT, mem_ofPred_eq, not_le] at hw ⊢
    exact ⟨hw.1.le, hw.2.le⟩
  · intro w hw
    simp only [mem_ofPred_eq] at hw
    by_cases hU : w ∈ capT a ca ∪ capT b cb
    · right
      simp only [mem_union, capT, mem_ofPred_eq] at hU ⊢
      rcases hU with h | h
      · exact Or.inl (le_antisymm hw.1 h)
      · exact Or.inr (le_antisymm hw.2 h)
    · exact Or.inl hU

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

/-- Inclusion–exclusion for three sets (as in `Cert1D/TripleBridge.lean`). -/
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

/-! ### Two caps -/

/-- **Two caps**: `union2` encloses the normalised area of the union. -/
theorem union2_sound {p sl : ℕ} {wa wb : E 3} (hwa : ‖wa‖ = 1) (hwb : ‖wb‖ = 1) {ca cb : ℝ}
    (hca : ca ∈ Icc (-1 : ℝ) 1) (hcb : cb ∈ Icc (-1 : ℝ) 1) {G CA CB : DI}
    (hG : Mem p G ⟪wa, wb⟫) (hCA : Mem p CA ca) (hCB : Mem p CB cb)
    (h : (union2 p sl G CA CB).2 = true) :
    Mem p (union2 p sl G CA CB).1 ((omega 3).real (capT wa ca ∪ capT wb cb)) := by
  have hone := mem_one' p
  have h2π := mem_twoPi' p
  unfold union2 at h ⊢
  extract_lets +lift one twoPi s0 s1 r P capA capB l fourPi
  extract_lets +lift at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hl, hP⟩, hfp⟩ := h
  have hcapA : Mem p capA (2 * π * (1 - ca)) := mem_mul h2π (mem_sub hone hCA)
  have hcapB : Mem p capB (2 * π * (1 - cb)) := mem_mul h2π (mem_sub hone hCB)
  have hl' : Mem p l.1 (4 * π * (omega 3).real (capT wa ca ∩ capT wb cb)) :=
    pairOf_lens2_sound (eta_nonneg p) hwa hwb hca hcb hG hCA hCB (mem_sqrt1 hCA) (mem_sqrt1 hCB)
      (mem_sqrt1 hG) hcapA hcapB h2π hP hl
  have e := measureReal_union_add_inter (μ := omega 3) (s := capT wa ca)
    (measurableSet_capT wb cb)
  rw [omega_capT hwa hca, omega_capT hwb hcb] at e
  have hpos : (0 : ℝ) < 2 * π + 2 * π := by positivity
  refine mem_congr' (mem_divPos (lo_pos_of_ile hfp) (mem_sub (mem_add hcapA hcapB) hl')
    (mem_add h2π h2π)) ?_
  have hs : (omega 3).real (capT wa ca ∪ capT wb cb) =
      (1 - ca) / 2 + (1 - cb) / 2 - (omega 3).real (capT wa ca ∩ capT wb cb) := by linarith
  rw [div_eq_iff hpos.ne', hs]
  ring

/-! ### Three caps -/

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

/-- The three-cap evaluator is sound for thresholds in `(−1, 1)`. -/
private theorem regionLat3_sound' {p sl : ℕ} (n : Fin 3 → E 3) (hn : ∀ j, ‖n j‖ = 1)
    {G01 G02 G12 C0 C1 C2 : DI} {c : Fin 3 → ℝ}
    (hG : Mem p G01 ⟪n 0, n 1⟫ ∧ Mem p G02 ⟪n 0, n 2⟫ ∧ Mem p G12 ⟪n 1, n 2⟫)
    (hC : Mem p C0 (c 0) ∧ Mem p C1 (c 1) ∧ Mem p C2 (c 2)) (hcI : ∀ j, c j ∈ Ioo (-1 : ℝ) 1)
    (h : (regionLat3 p sl G01 G02 G12 C0 C1 C2).2 = true) :
    Mem p (regionLat3 p sl G01 G02 G12 C0 C1 C2).1
      ((omega 3).real {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j}) := by
  obtain ⟨hG01, hG02, hG12⟩ := hG
  obtain ⟨hC0, hC1, hC2⟩ := hC
  have hone := mem_one' p
  have h2π := mem_twoPi' p
  unfold regionLat3 at h ⊢
  extract_lets +lift T one twoPi fourPi q L s1 s2 S1 S2 dden dlA dl tp tm den al be gam2 t3 dG
    meet apart zc off verts cand kept bps cls ends ov Tr tmin Tc capSum lsum u
  extract_lets +lift at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hL1⟩, hL2⟩, hL3⟩, hdlA⟩, hdden⟩, hden⟩, hma⟩, hends⟩, hov⟩, hfp⟩, -⟩ := h
  have hT : T = twoPow p := rfl
  -- the square roots of `pre`
  have hs0 : Mem p (sqrtNN p (sub (ofInt p 1) (mul p C0 C0))) (√(1 - c 0 ^ 2)) := mem_sqrt1 hC0
  have hs1 : Mem p s1 (√(1 - c 1 ^ 2)) := mem_sqrt1 hC1
  have hs2 : Mem p s2 (√(1 - c 2 ^ 2)) := mem_sqrt1 hC2
  have hr01 : Mem p q.r01 (√(1 - ⟪n 0, n 1⟫ ^ 2)) := mem_sqrt1 hG01
  have hr02 : Mem p q.r02 (√(1 - ⟪n 0, n 2⟫ ^ 2)) := mem_sqrt1 hG02
  have hr12 : Mem p q.r12 (√(1 - ⟪n 1, n 2⟫ ^ 2)) := mem_sqrt1 hG12
  -- the pair guards, and the Gram cosines in `(−1, 1)`
  have hq' : (q.P01.guard && q.P02.guard && q.P12.guard) = true := hq
  simp only [Bool.and_eq_true] at hq'
  obtain ⟨⟨hg01, hg02⟩, hg12⟩ := hq'
  obtain ⟨hc0I, hc1I, hc2I⟩ := fin3_forall.1 hcI
  have hc0 : c 0 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc0I
  have hc1 : c 1 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc1I
  have hc2 : c 2 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hc2I
  have hddenM : Mem p dden (√(1 - ⟪n 0, n 1⟫ ^ 2) * √(1 - ⟪n 0, n 2⟫ ^ 2)) := mem_mul hr01 hr02
  have hdden0 : 0 < dden.lo := lo_pos_of_ile hdden
  obtain ⟨hh1, hh2⟩ := Ioo_of_sqrt_mul_pos (hddenM.pos_of_lo_pos hdden0)
  have hdenM : Mem p den (1 - ⟪n 1, n 2⟫ ^ 2) := by
    rw [sq]; exact mem_sub hone (mem_mul hG12 hG12)
  have hden0 : 0 < den.lo := lo_pos_of_ile hden
  have hgI : ⟪n 1, n 2⟫ ∈ Ioo (-1 : ℝ) 1 :=
    Ioo_of_one_sub_sq_pos (hdenM.pos_of_lo_pos hden0)
  -- caps and lenses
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
  -- the two sides and the arc-centre angle
  have hdl : Mem p dl (arccos (cosDelta (n 0) (n 1) (n 2))) :=
    Fast.mem_acosFastPt (mem_divPos hdden0 (mem_sub hG12 (mem_mul hG01 hG02)) hddenM) hdlA
  have hS1 : SideGood p (n 0) (n 1) (c 0) (c 1) 2 3 S1 :=
    ⟨hG01, hr01, hC1, hs1, hcap1, fun _ => hL1m, rfl, rfl⟩
  have hS2 : SideGood p (n 0) (n 2) (c 0) (c 2) 4 5 S2 :=
    ⟨hG02, hr02, hC2, hs2, hcap2, fun _ => hL2m, rfl, rfl⟩
  -- the tangency candidates
  have htp1 : Mem p (tp S1) (sPlus ⟪n 0, n 1⟫ (c 1)) :=
    mem_add (mem_mul hC1 hG01) (mem_mul hr01 hs1)
  have htm1 : Mem p (tm S1) (sMinus ⟪n 0, n 1⟫ (c 1)) :=
    mem_sub (mem_mul hC1 hG01) (mem_mul hr01 hs1)
  have htp2 : Mem p (tp S2) (sPlus ⟪n 0, n 2⟫ (c 2)) :=
    mem_add (mem_mul hC2 hG02) (mem_mul hr02 hs2)
  have htm2 : Mem p (tm S2) (sMinus ⟪n 0, n 2⟫ (c 2)) :=
    mem_sub (mem_mul hC2 hG02) (mem_mul hr02 hs2)
  have hm1 : Mem p ⟨isub 0 T, isub 0 T⟩ (-1) := by
    show ((isub 0 T : Int) : ℝ) / 2 ^ p ≤ -1 ∧ -1 ≤ ((isub 0 T : Int) : ℝ) / 2 ^ p
    rw [neg_one_div hT]; exact ⟨le_rfl, le_rfl⟩
  -- every clustered breakpoint is good
  have hvk : ∀ b ∈ verts, b.k = 6 := by
    intro b hb
    simp only [verts] at hb
    split_ifs at hb
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl <;> rfl
    · simp at hb
  have hgood : ∀ b ∈ bps, BPGood p (n 0) (n 1) (n 2) (c 0) (c 1) (c 2) b := by
    intro b hb
    rcases List.mem_append.1 ((mem_sortBP b _).1 hb) with hb | hb
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl
      · exact bpGood_k0 hm1
      · exact bpGood_k1 hC0
    · rcases List.mem_append.1 (List.mem_filter.1 hb).1 with hb' | hb'
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb'
        rcases hb' with rfl | rfl | rfl | rfl
        · exact bpGood_k2 htp1
        · exact bpGood_k3 htm1
        · exact bpGood_k4 htp2
        · exact bpGood_k5 htm2
      · exact bpGood_k6 (hvk b hb')
  have hcls : ∀ C ∈ cls, ClGood p (n 0) (n 1) (n 2) (c 0) (c 1) (c 2) C := by
    intro C hC b hb
    obtain ⟨hb', h1, h2⟩ := mem_of_mem_clusterize hC hb
    exact ⟨hgood b hb', h1, h2⟩
  -- a candidate enclosing a height of `[−1, c₀]` is kept, hence clustered
  have cover : ∀ b ∈ cand, ∀ z, Mem p b.z z → z ∈ Icc (-1 : ℝ) (c 0) →
      ∃ C ∈ cls, (C.lo : ℝ) / 2 ^ p ≤ z ∧ z ≤ (C.hi : ℝ) / 2 ^ p := by
    intro b hb z hm hz
    have hA : ile (b.z.hi + 1) (isub 0 T) = false := by
      rw [Bool.eq_false_iff]
      intro h'
      have h1 := (ile_iff _ _).1 h'
      have h2 : isub 0 T ≤ b.z.hi :=
        le_of_cast_div_le (p := p) (by rw [neg_one_div hT]; exact hz.1.trans hm.2)
      omega
    have hB : ile (C0.hi + 1) b.z.lo = false := by
      rw [Bool.eq_false_iff]
      intro h'
      have h1 := (ile_iff _ _).1 h'
      have h2 : b.z.lo ≤ C0.hi := le_of_cast_div_le (p := p) (hm.1.trans (hz.2.trans hC0.2))
      omega
    have hkept : b ∈ kept := List.mem_filter.2 ⟨hb, by simp [hA, hB]⟩
    have hbps : b ∈ bps := (mem_sortBP b _).2 (List.mem_append_right _ hkept)
    obtain ⟨C, hC, -, h1, h2⟩ := exists_cluster_of_mem hbps
    exact ⟨C, hC, (cast_div_le h1).trans hm.1, hm.2.trans (cast_div_le h2)⟩
  have hk2 : (⟨tp S1, 2⟩ : BP) ∈ cand := List.mem_append_left _ (by simp)
  have hk3 : (⟨tm S1, 3⟩ : BP) ∈ cand := List.mem_append_left _ (by simp)
  have hk4 : (⟨tp S2, 4⟩ : BP) ∈ cand := List.mem_append_left _ (by simp)
  have hk5 : (⟨tm S2, 5⟩ : BP) ∈ cand := List.mem_append_left _ (by simp)
  have hbp : ∀ z, IsBreak (n 0) (n 1) (n 2) (c 1) (c 2) z → z ∈ Icc (-1 : ℝ) (c 0) →
      ∃ C ∈ cls, (C.lo : ℝ) / 2 ^ p ≤ z ∧ z ≤ (C.hi : ℝ) / 2 ^ p := by
    intro z hz hzI
    unfold IsBreak at hz
    rcases hz with rfl | rfl | rfl | rfl | ⟨w, hw, hw1, hw2, hw0⟩
    · exact cover _ hk2 _ htp1 hzI
    · exact cover _ hk3 _ htm1 hzI
    · exact cover _ hk4 _ htp2 hzI
    · exact cover _ hk5 _ htm2 hzI
    · obtain ⟨hg2, -, hz'⟩ := vertex_height (hn 0) (hn 1) (hn 2) hw hgI hw1 hw2
      have hal : Mem p al (vAlpha ⟪n 1, n 2⟫ (c 1) (c 2)) :=
        mem_divPos hden0 (mem_sub hC1 (mem_mul hG12 hC2)) hdenM
      have hbe : Mem p be (vBeta ⟪n 1, n 2⟫ (c 1) (c 2)) :=
        mem_divPos hden0 (mem_sub hC2 (mem_mul hG12 hC1)) hdenM
      have hgam : Mem p gam2 (vGam2 ⟪n 1, n 2⟫ (c 1) (c 2)) :=
        mem_sub (mem_sub hone (mem_mul hal hC1)) (mem_mul hbe hC2)
      have hmeet : meet = true := by
        by_contra hm
        have hap : apart = true := by simpa [hm] using hma
        have h1 : gam2.hi ≤ -1 := (ile_iff _ _).1 hap
        have h2 : ((gam2.hi : Int) : ℝ) / 2 ^ p < 0 :=
          div_neg_of_neg_of_pos (by exact_mod_cast (by omega : gam2.hi < 0)) (twoPow_cast_pos p)
        linarith [hgam.2]
      have hzc : Mem p zc (vZc ⟪n 0, n 1⟫ ⟪n 0, n 2⟫ ⟪n 1, n 2⟫ (c 1) (c 2)) :=
        mem_add (mem_mul hal hG01) (mem_mul hbe hG02)
      have ht3 : Mem p t3 (⟪n 0, n 1⟫ * ⟪n 0, n 2⟫ * ⟪n 1, n 2⟫) :=
        mem_mul (mem_mul hG01 hG02) hG12
      have hdG : Mem p dG (detG ⟪n 0, n 1⟫ ⟪n 0, n 2⟫ ⟪n 1, n 2⟫) :=
        mem_congr' (mem_sub (mem_sub (mem_sub (mem_add hone (mem_add ht3 ht3))
          (mem_mul hG01 hG01)) (mem_mul hG02 hG02)) (mem_mul hG12 hG12)) (by unfold detG; ring)
      have hoff : Mem p off (vOff ⟪n 0, n 1⟫ ⟪n 0, n 2⟫ ⟪n 1, n 2⟫ (c 1) (c 2)) :=
        mem_mul (mem_sqrtNN hgam) (mem_sqrtNN (mem_divPos hden0 hdG hdenM))
      have hverts : verts = [⟨add zc off, 6⟩, ⟨sub zc off, 6⟩] := by
        show (if meet = true then [(⟨add zc off, 6⟩ : BP), ⟨sub zc off, 6⟩] else []) = _
        rw [hmeet]; rfl
      have hv1 : (⟨add zc off, 6⟩ : BP) ∈ cand :=
        List.mem_append_right _ (by rw [hverts]; simp)
      have hv2 : (⟨sub zc off, 6⟩ : BP) ∈ cand :=
        List.mem_append_right _ (by rw [hverts]; simp)
      rcases hz' with hz' | hz'
      · exact cover _ hv1 z (mem_congr' (mem_add hzc hoff) (hz'.symm.trans hw0)) hzI
      · exact cover _ hv2 z (mem_congr' (mem_sub hzc hoff) (hz'.symm.trans hw0)) hzI
  -- the cluster chain is nonempty and reaches both ends
  have he0 : (⟨⟨isub 0 T, isub 0 T⟩, 0⟩ : BP) ∈ bps := (mem_sortBP _ _).2 (by simp)
  obtain ⟨C, hCm, -⟩ := exists_cluster_of_mem he0
  have hne : cls ≠ [] := List.ne_nil_of_mem hCm
  have hE : ∀ A Z, cls.head? = some A → cls.getLast? = some Z →
      A.lo ≤ isub 0 T ∧ isub 0 T ≤ A.hi ∧ Z.lo ≤ C0.lo ∧ C0.hi ≤ Z.hi := by
    intro A Z hA hZ
    have h' := hends
    simp only [ends, hA, hZ, Bool.and_eq_true, ile_iff] at h'
    exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
  have hlo : ∀ A, cls.head? = some A → (A.lo : ℝ) / 2 ^ p ≤ -1 ∧ -1 ≤ (A.hi : ℝ) / 2 ^ p := by
    intro A hA
    obtain ⟨h1, h2, -, -⟩ := hE A _ hA (List.getLast?_eq_some_getLast hne)
    rw [← neg_one_div hT]
    exact ⟨cast_div_le h1, cast_div_le h2⟩
  have hhi : ∀ Z, cls.getLast? = some Z →
      (Z.lo : ℝ) / 2 ^ p ≤ c 0 ∧ c 0 ≤ (Z.hi : ℝ) / 2 ^ p := by
    intro Z hZ
    obtain ⟨-, -, h1, h2⟩ := hE _ Z (List.head?_eq_some_head hne) hZ
    exact ⟨(cast_div_le h1).trans hC0.1, hC0.2.trans (cast_div_le h2)⟩
  -- the band sum encloses `4π s(C₁ ∩ C₂ ∩ C₀ᶜ)`
  have hovm : Mem p ov.1 (∫ z in (-1 : ℝ)..c 0, bandF (n 0) (n 1) (n 2) (c 1) (c 2) z) :=
    sumBands_sound (hn 0) (hn 1) (hn 2) hh1 hh2 hc0 hc1I hc2I h2π hone hdl
      (by rw [neg_one_div hT]) hC0.1 hS1 hS2 hne hcls hbp le_rfl le_rfl hc0.1 hlo hhi hov
  have htb := tb_eq_integral (hn 0) (hn 1) (hn 2) hh1 hh2 (c 1) (c 2) hc0
  -- the triple
  have hTr : Mem p Tr
      (4 * π * (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1) ∩ capT (n 2) (c 2))) := by
    refine mem_congr' (mem_sub hL3m hovm) ?_
    rw [← htb]
    have e := measureReal_inter_add_sdiff (μ := omega 3)
      (s := capT (n 1) (c 1) ∩ capT (n 2) (c 2)) (measurableSet_capT (n 0) (c 0))
    rw [Set.sdiff_eq] at e
    have hset : capT (n 1) (c 1) ∩ capT (n 2) (c 2) ∩ capT (n 0) (c 0) =
        capT (n 0) (c 0) ∩ capT (n 1) (c 1) ∩ capT (n 2) (c 2) := by
      ext w; simp only [mem_inter_iff]; tauto
    rw [hset] at e
    rw [← e]; ring
  have hnn : 0 ≤ 4 * π * (omega 3).real
      (capT (n 0) (c 0) ∩ capT (n 1) (c 1) ∩ capT (n 2) (c 2)) :=
    mul_nonneg (by positivity) measureReal_nonneg
  have h4π : (0 : ℝ) ≤ 4 * π := by positivity
  have hsub02 : capT (n 0) (c 0) ∩ capT (n 1) (c 1) ∩ capT (n 2) (c 2) ⊆
      capT (n 0) (c 0) ∩ capT (n 2) (c 2) := fun w hw => ⟨hw.1.1, hw.2⟩
  have hsub12 : capT (n 0) (c 0) ∩ capT (n 1) (c 1) ∩ capT (n 2) (c 2) ⊆
      capT (n 1) (c 1) ∩ capT (n 2) (c 2) := fun w hw => ⟨hw.1.2, hw.2⟩
  have hTc : Mem p Tc
      (4 * π * (omega 3).real (capT (n 0) (c 0) ∩ capT (n 1) (c 1) ∩ capT (n 2) (c 2))) := by
    show ((imax Tr.lo 0 : Int) : ℝ) / 2 ^ p ≤ _ ∧
      _ ≤ ((imin Tr.hi (imin (imin L.1.1.hi L.2.1.1.hi) L.2.2.1.hi) : Int) : ℝ) / 2 ^ p
    simp only [imax_eq, imin_eq, max_cast_div, min_cast_div]
    refine ⟨max_le hTr.1 (by simpa using hnn), le_min hTr.2 (le_min (le_min ?_ ?_) ?_)⟩
    · exact (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) h4π).trans hL1m.2
    · exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub02) h4π).trans
        hL2m.2
    · exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub12) h4π).trans
        hL3m.2
  -- assemble
  have hu := mem_add (mem_sub (mem_add (mem_add hcap0 hcap1) hcap2)
    (mem_add (mem_add hL1m hL2m) hL3m)) hTc
  refine mem_congr' (mem_sub hone (mem_divPos (lo_pos_of_ile hfp) hu (mem_add h2π h2π))) ?_
  rw [region3_eq hn c, real_union3 (A := capT (n 0) (c 0)) (measurableSet_capT (n 1) (c 1))
    (measurableSet_capT (n 2) (c 2)), omega_capT (hn 0) hc0, omega_capT (hn 1) hc1,
    omega_capT (hn 2) hc2]
  have hpos : (2 * π + 2 * π) ≠ 0 := by positivity
  congr 1
  rw [div_eq_iff hpos]
  ring

/-- **The three-cap evaluator is sound** (the k = 4 node check's interface): for unit `n_j`, thresholds
`c_j ∈ [0, 1)`, Gram and threshold enclosures, the bit of `regionLat3` certifies that its value encloses the
normalised measure of `{w : ∀ j, ⟨w, n_j⟩ ≤ c_j}`. -/
theorem regionLat3_sound {p sl : ℕ} (n : Fin 3 → E 3) (hn : ∀ j, ‖n j‖ = 1)
    {G01 G02 G12 C0 C1 C2 : DI} {c : Fin 3 → ℝ}
    (hG : Mem p G01 ⟪n 0, n 1⟫ ∧ Mem p G02 ⟪n 0, n 2⟫ ∧ Mem p G12 ⟪n 1, n 2⟫)
    (hC : Mem p C0 (c 0) ∧ Mem p C1 (c 1) ∧ Mem p C2 (c 2)) (hc : ∀ j, 0 ≤ c j ∧ c j < 1)
    (h : (regionLat3 p sl G01 G02 G12 C0 C1 C2).2 = true) :
    Mem p (regionLat3 p sl G01 G02 G12 C0 C1 C2).1
      ((omega 3).real {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j}) := by
  exact regionLat3_sound' n hn hG hC (fun j => ⟨by linarith [(hc j).1], (hc j).2⟩) h

/-- **The node evaluator is sound**: `regionL` with the empty-cap dispatch (no sign condition on the
`c_j`: the bit checks `c_j ≥ 0`, and a cap with `c_j ≥ 1` drops out). This is the interface the k = 4 node
check consumes. -/
theorem regionL_sound {p sl : ℕ} (n : Fin 3 → E 3) (hn : ∀ j, ‖n j‖ = 1)
    {G01 G02 G12 C0 C1 C2 : DI} {c : Fin 3 → ℝ}
    (hG : Mem p G01 ⟪n 0, n 1⟫ ∧ Mem p G02 ⟪n 0, n 2⟫ ∧ Mem p G12 ⟪n 1, n 2⟫)
    (hC : Mem p C0 (c 0) ∧ Mem p C1 (c 1) ∧ Mem p C2 (c 2))
    (h : (regionL p sl G01 G02 G12 C0 C1 C2).2 = true) :
    Mem p (regionL p sl G01 G02 G12 C0 C1 C2).1
      ((omega 3).real {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j}) := by
  have hC0 := hC.1
  have hC1 := hC.2.1
  have hC2 := hC.2.2
  have hone := mem_one' p
  unfold regionL regionWith at h ⊢
  extract_lets +lift T one e0 e1 e2 ok comp
  extract_lets +lift at h
  have hT : T = twoPow p := rfl
  -- `c_j.lo ≥ 2^p`: `c_j ≥ 1`, and the constraint `⟨w, n_j⟩ ≤ c_j` holds everywhere
  have hge : ∀ {X : DI} {x : ℝ}, Mem p X x → ile T X.lo = true → 1 ≤ x := fun hX he =>
    (one_div' hT).symm.le.trans ((cast_div_le ((ile_iff _ _).1 he)).trans hX.1)
  have hlt : ∀ {X : DI} {x : ℝ}, Mem p X x → ile T X.hi = false → x < 1 := by
    intro X x hX he
    have h1 : ¬ T ≤ X.hi := fun h' => Bool.eq_false_iff.1 he ((ile_iff _ _).2 h')
    calc x ≤ (X.hi : ℝ) / 2 ^ p := hX.2
      _ < (T : ℝ) / 2 ^ p :=
        div_lt_div_of_pos_right (by exact_mod_cast (not_le.1 h1)) (twoPow_cast_pos p)
      _ = 1 := one_div' hT
  have hvac : ∀ j, 1 ≤ c j → ∀ w : sphere (0 : E 3) 1, ⟪(w : E 3), n j⟫ ≤ c j := fun j hj w =>
    (inner_mem_Icc_of_unit (norm_eq_of_mem_sphere w) (hn j)).2.trans hj
  -- what `ok` certifies: `c_j ≥ 0`, and `c_j < 1` for every cap kept
  have hokd : ok = true → (0 ≤ c 0 ∧ 0 ≤ c 1 ∧ 0 ≤ c 2) ∧ (e0 = false → c 0 < 1) ∧
      (e1 = false → c 1 < 1) ∧ (e2 = false → c 2 < 1) := by
    intro hok
    have h' : (ile 0 C0.lo && ile 0 C1.lo && ile 0 C2.lo && (e0 || !ile T C0.hi) &&
        (e1 || !ile T C1.hi) && (e2 || !ile T C2.hi)) = true := hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h'
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h'
    refine ⟨⟨hC0.nonneg_of_lo_nonneg ((ile_iff _ _).1 h0),
      hC1.nonneg_of_lo_nonneg ((ile_iff _ _).1 h1), hC2.nonneg_of_lo_nonneg ((ile_iff _ _).1 h2)⟩,
      fun he => hlt hC0 (h3.resolve_left (by simp [he])),
      fun he => hlt hC1 (h4.resolve_left (by simp [he])),
      fun he => hlt hC2 (h5.resolve_left (by simp [he]))⟩
  rcases Bool.eq_false_or_eq_true e0 with he0 | he0 <;>
  rcases Bool.eq_false_or_eq_true e1 with he1 | he1 <;>
  rcases Bool.eq_false_or_eq_true e2 with he2 | he2 <;>
  simp only [he0, he1, he2, comp, Bool.and_eq_true] at h ⊢
  · -- no cap: the whole sphere
    have hR : {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} = univ :=
      eq_univ_of_forall fun w => by
        rw [mem_ofPred_eq]
        exact fin3_forall.2 ⟨hvac 0 (hge hC0 he0) w, hvac 1 (hge hC1 he1) w,
          hvac 2 (hge hC2 he2) w⟩
    rw [hR, omega3_real_univ]; exact hone
  · -- the cap `C₂` alone
    obtain ⟨⟨-, -, h2nn⟩, -, -, h2lt⟩ := hokd h
    have hR : {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} =
        {w : sphere (0 : E 3) 1 | ⟪(w : E 3), n 2⟫ ≤ c 2} := by
      refine Set.ext fun w => ?_; simp only [mem_ofPred_eq]
      exact ⟨fun hw => hw 2, fun hw => fin3_forall.2 ⟨hvac 0 (hge hC0 he0) w,
        hvac 1 (hge hC1 he1) w, hw⟩⟩
    rw [hR, region1_eq (hn 2), omega_capT (hn 2) ⟨by linarith, (h2lt he2).le⟩]
    exact mem_congr' (mem_halve 1 (mem_add hone hC2)) (by ring)
  · -- the cap `C₁` alone
    obtain ⟨⟨-, h1nn, -⟩, -, h1lt, -⟩ := hokd h
    have hR : {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} =
        {w : sphere (0 : E 3) 1 | ⟪(w : E 3), n 1⟫ ≤ c 1} := by
      refine Set.ext fun w => ?_; simp only [mem_ofPred_eq]
      exact ⟨fun hw => hw 1, fun hw => fin3_forall.2 ⟨hvac 0 (hge hC0 he0) w, hw,
        hvac 2 (hge hC2 he2) w⟩⟩
    rw [hR, region1_eq (hn 1), omega_capT (hn 1) ⟨by linarith, (h1lt he1).le⟩]
    exact mem_congr' (mem_halve 1 (mem_add hone hC1)) (by ring)
  · -- the caps `C₁, C₂`
    obtain ⟨hu, hok⟩ := h
    obtain ⟨⟨-, h1nn, h2nn⟩, -, h1lt, h2lt⟩ := hokd hok
    have hR : {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} =
        {w : sphere (0 : E 3) 1 | ⟪(w : E 3), n 1⟫ ≤ c 1 ∧ ⟪(w : E 3), n 2⟫ ≤ c 2} := by
      refine Set.ext fun w => ?_; simp only [mem_ofPred_eq]
      exact ⟨fun hw => ⟨hw 1, hw 2⟩, fun hw => fin3_forall.2 ⟨hvac 0 (hge hC0 he0) w, hw.1,
        hw.2⟩⟩
    rw [hR, region2_eq (hn 1) (hn 2)]
    exact mem_sub hone (union2_sound (hn 1) (hn 2) ⟨by linarith, (h1lt he1).le⟩
      ⟨by linarith, (h2lt he2).le⟩ hG.2.2 hC1 hC2 hu)
  · -- the cap `C₀` alone
    obtain ⟨⟨h0nn, -, -⟩, h0lt, -, -⟩ := hokd h
    have hR : {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} =
        {w : sphere (0 : E 3) 1 | ⟪(w : E 3), n 0⟫ ≤ c 0} := by
      refine Set.ext fun w => ?_; simp only [mem_ofPred_eq]
      exact ⟨fun hw => hw 0, fun hw => fin3_forall.2 ⟨hw, hvac 1 (hge hC1 he1) w,
        hvac 2 (hge hC2 he2) w⟩⟩
    rw [hR, region1_eq (hn 0), omega_capT (hn 0) ⟨by linarith, (h0lt he0).le⟩]
    exact mem_congr' (mem_halve 1 (mem_add hone hC0)) (by ring)
  · -- the caps `C₀, C₂`
    obtain ⟨hu, hok⟩ := h
    obtain ⟨⟨h0nn, -, h2nn⟩, h0lt, -, h2lt⟩ := hokd hok
    have hR : {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} =
        {w : sphere (0 : E 3) 1 | ⟪(w : E 3), n 0⟫ ≤ c 0 ∧ ⟪(w : E 3), n 2⟫ ≤ c 2} := by
      refine Set.ext fun w => ?_; simp only [mem_ofPred_eq]
      exact ⟨fun hw => ⟨hw 0, hw 2⟩, fun hw => fin3_forall.2 ⟨hw.1, hvac 1 (hge hC1 he1) w,
        hw.2⟩⟩
    rw [hR, region2_eq (hn 0) (hn 2)]
    exact mem_sub hone (union2_sound (hn 0) (hn 2) ⟨by linarith, (h0lt he0).le⟩
      ⟨by linarith, (h2lt he2).le⟩ hG.2.1 hC0 hC2 hu)
  · -- the caps `C₀, C₁`
    obtain ⟨hu, hok⟩ := h
    obtain ⟨⟨h0nn, h1nn, -⟩, h0lt, h1lt, -⟩ := hokd hok
    have hR : {w : sphere (0 : E 3) 1 | ∀ j, ⟪(w : E 3), n j⟫ ≤ c j} =
        {w : sphere (0 : E 3) 1 | ⟪(w : E 3), n 0⟫ ≤ c 0 ∧ ⟪(w : E 3), n 1⟫ ≤ c 1} := by
      refine Set.ext fun w => ?_; simp only [mem_ofPred_eq]
      exact ⟨fun hw => ⟨hw 0, hw 1⟩, fun hw => fin3_forall.2 ⟨hw.1, hw.2,
        hvac 2 (hge hC2 he2) w⟩⟩
    rw [hR, region2_eq (hn 0) (hn 1)]
    exact mem_sub hone (union2_sound (hn 0) (hn 1) ⟨by linarith, (h0lt he0).le⟩
      ⟨by linarith, (h1lt he1).le⟩ hG.1 hC0 hC1 hu)
  · -- three caps
    exact regionLat3_sound' n hn hG hC (regionLat3_bit_Ioo hC h) h

end Sausage.Small.K4Lat
