import SausageLean.Small.K4Lat
import SausageLean.Small.K4LatLens
import SausageLean.Small.K4LatBand
import SausageLean.Small.K4LatBranch

/-!
# The band sum of the (L′) evaluator encloses `∫ ov dz`

STATUS: LIVE — lane `k4fin`, 2026-10-12 (helper `k4f-bands`). The interval-arithmetic glue from one band
to the whole cluster chain: `sumBands_sound`. Its inputs are what `regionLat3` has established about the
two side circles (`SideGood`), about every breakpoint enclosure it clustered (`BPGood`, `ClGood`), and the
one fact about the breakpoint sort that matters — every breakpoint height inside `[−1, c₀]` lies in some
cluster hull (`hbp`); the chain structure itself (proper hulls, proper bands inside `[zlo, zhi]`) is certified
by the evaluator's own guards and read off the bit.

Per band `(A.hi, B.lo)`: no breakpoint height lies inside it (every hull is on one side of it, by the chain),
so the arc statuses are constant (`kap_const_of_no_tangency`) and so are the signs of the four branch forms
(`forms_ne_zero`, `sign_const_of_ne_zero`); the midpoint decision therefore holds on the whole band, `ov` is
a fixed linear form in `(β₁, β₂, δ, π)` there, and `∫ β_j = 2π ΔL_j` (`integral_beta_eq`) with the lens
ends enclosed by `lensEnd` (`pairOf_lens2_sound`, or a closed form `latLens_sPlus`/`latLens_sMinus`/
`latLens_of_le_neg_one` widened by `latLens_sub_le`). Per cluster: `0 ≤ ov ≤ 2π`.
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace
open Sausage.Census.BonfLeaf.S2
open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Union3

noncomputable section

namespace Sausage.Small.K4Lat

/-- What a `Side` record must enclose for the circle `j` (`n_j`, threshold `c_j`) against the axis `n₀`
with the apex cap threshold `c₀`, and the breakpoint kinds it owns. -/
structure SideGood (p : ℕ) (n₀ nj : E 3) (c₀ cj : ℝ) (kp km : ℕ) (S : Side) : Prop where
  h : Mem p S.h ⟪n₀, nj⟫
  rho : Mem p S.rho (√(1 - ⟪n₀, nj⟫ ^ 2))
  c : Mem p S.c cj
  s : Mem p S.s (√(1 - cj ^ 2))
  cap : Mem p S.cap (2 * π * (1 - cj))
  L0 : S.L0.2 = true → Mem p S.L0.1 (4 * π * latLens n₀ nj cj c₀)
  kp : S.kp = kp
  km : S.km = km

/-- What a breakpoint of each kind encloses: `0` the end `−1`, `1` the end `c₀`, `2`/`3` the upper/lower
tangency height of circle 1, `4`/`5` of circle 2. Kind `6` (a vertex) is never read in closed form. -/
def BPGood (p : ℕ) (n₀ n₁ n₂ : E 3) (c₀ c₁ c₂ : ℝ) (b : BP) : Prop :=
  (b.k = 0 → Mem p b.z (-1)) ∧ (b.k = 1 → Mem p b.z c₀) ∧
  (b.k = 2 → Mem p b.z (sPlus ⟪n₀, n₁⟫ c₁)) ∧ (b.k = 3 → Mem p b.z (sMinus ⟪n₀, n₁⟫ c₁)) ∧
  (b.k = 4 → Mem p b.z (sPlus ⟪n₀, n₂⟫ c₂)) ∧ (b.k = 5 → Mem p b.z (sMinus ⟪n₀, n₂⟫ c₂))

/-- A cluster whose members are all good and lie inside its hull. -/
def ClGood (p : ℕ) (n₀ n₁ n₂ : E 3) (c₀ c₁ c₂ : ℝ) (C : Cl) : Prop :=
  ∀ b ∈ C.ks, BPGood p n₀ n₁ n₂ c₀ c₁ c₂ b ∧ C.lo ≤ b.z.lo ∧ b.z.hi ≤ C.hi

/-- `insBP` inserts exactly its argument. -/
private theorem mem_insBP {x b : BP} {l : List BP} : x ∈ insBP b l ↔ x = b ∨ x ∈ l := by
  induction l with
  | nil => simp [insBP]
  | cons c cs ih =>
    unfold insBP
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

/-- `sortBP` is a permutation: it keeps exactly the input members. -/
theorem mem_sortBP (b : BP) (l : List BP) : b ∈ sortBP l ↔ b ∈ l := by
  induction l with
  | nil => simp [sortBP]
  | cons c cs ih => simp only [sortBP, mem_insBP, ih, List.mem_cons]

/-- Every input breakpoint is a member of some cluster of `clusterize`, inside that cluster's hull. -/
theorem exists_cluster_of_mem {b : BP} {l : List BP} (hb : b ∈ l) :
    ∃ C ∈ clusterize l, b ∈ C.ks ∧ C.lo ≤ b.z.lo ∧ b.z.hi ≤ C.hi := by
  induction l with
  | nil => simp at hb
  | cons b' bs ih =>
    rw [clusterize]
    rcases List.mem_cons.1 hb with rfl | hb'
    · rcases clusterize bs with _ | ⟨c, cs⟩
      · exact ⟨_, List.mem_singleton_self _, List.mem_singleton_self _, le_rfl, le_rfl⟩
      · dsimp only
        split_ifs
        · refine ⟨_, List.mem_cons.2 (Or.inl rfl), List.mem_cons.2 (Or.inl rfl), ?_, ?_⟩
          · simp only [imin_eq]; exact min_le_left _ _
          · simp only [imax_eq]; exact le_max_left _ _
        · exact ⟨_, List.mem_cons.2 (Or.inl rfl), List.mem_singleton_self _, le_rfl, le_rfl⟩
    · obtain ⟨C, hC, hbC, hlo, hhi⟩ := ih hb'
      rcases h : clusterize bs with _ | ⟨c, cs⟩
      · rw [h] at hC; simp at hC
      · rw [h] at hC
        dsimp only
        split_ifs with hm
        · rcases List.mem_cons.1 hC with rfl | hC'
          · refine ⟨_, List.mem_cons.2 (Or.inl rfl), List.mem_cons_of_mem _ hbC, ?_, ?_⟩
            · simp only [imin_eq]; exact min_le_of_right_le hlo
            · simp only [imax_eq]; exact le_max_of_le_right hhi
          · exact ⟨C, List.mem_cons_of_mem _ hC', hbC, hlo, hhi⟩
        · exact ⟨C, List.mem_cons_of_mem _ hC, hbC, hlo, hhi⟩

/-- Every member of a cluster of `clusterize l` is an input breakpoint lying inside the hull. -/
theorem mem_of_mem_clusterize {C : Cl} {l : List BP} (hC : C ∈ clusterize l) {b : BP}
    (hb : b ∈ C.ks) : b ∈ l ∧ C.lo ≤ b.z.lo ∧ b.z.hi ≤ C.hi := by
  induction l generalizing C with
  | nil => simp [clusterize] at hC
  | cons b' bs ih =>
    rw [clusterize] at hC
    rcases h : clusterize bs with _ | ⟨c, cs⟩
    · rw [h] at hC
      simp only [List.mem_singleton] at hC
      subst hC
      simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨by simp, le_rfl, le_rfl⟩
    · rw [h] at hC
      dsimp only at hC
      split_ifs at hC with hm
      · rcases List.mem_cons.1 hC with rfl | hC'
        · rcases List.mem_cons.1 hb with rfl | hb'
          · refine ⟨by simp, ?_, ?_⟩
            · simp only [imin_eq]; exact min_le_left _ _
            · simp only [imax_eq]; exact le_max_left _ _
          · have := ih (C := c) (by rw [h]; simp) hb'
            refine ⟨List.mem_cons_of_mem _ this.1, ?_, ?_⟩
            · simp only [imin_eq]; exact min_le_of_right_le this.2.1
            · simp only [imax_eq]; exact le_max_of_le_right this.2.2
        · have := ih (by rw [h]; simp [hC']) hb
          exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
      · rcases List.mem_cons.1 hC with rfl | hC'
        · simp only [List.mem_singleton] at hb
          subst hb
          exact ⟨by simp, le_rfl, le_rfl⟩
        · have := ih (by rw [h]; exact hC') hb
          exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-! ## The integrand -/

/-- The arc half-width lies in `[0, π]` (the range of `arccos`). -/
private theorem beta_mem (h c z : ℝ) : beta h c z ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩

/-- `ov ≥ 0`. -/
private theorem ovR_nonneg (x y d : ℝ) : 0 ≤ ovR x y d :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

/-- `ov ≤ 2π` for half-widths and centre angle in `[0, π]`. -/
private theorem ovR_le {x y d : ℝ} (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) (hd : d ∈ Icc 0 π) :
    ovR x y d ≤ 2 * π := by
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy; obtain ⟨hd0, hd1⟩ := hd
  simp only [ovR, max_def, min_def]
  split_ifs <;> linarith

/-- An empty first arc has no overlap. -/
private theorem ovR_zero_left {y d : ℝ} (hy : y ∈ Icc 0 π) (hd : d ∈ Icc 0 π) :
    ovR 0 y d = 0 := by
  obtain ⟨hy0, hy1⟩ := hy; obtain ⟨hd0, hd1⟩ := hd
  simp only [ovR, max_def, min_def]
  split_ifs <;> linarith

/-- An empty second arc has no overlap. -/
private theorem ovR_zero_right {x d : ℝ} (hx : x ∈ Icc 0 π) (hd : d ∈ Icc 0 π) :
    ovR x 0 d = 0 := by
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hd0, hd1⟩ := hd
  simp only [ovR, max_def, min_def]
  split_ifs <;> linarith

/-- Two full circles overlap in the whole circle, `2π`. -/
private theorem ovR_pi_pi {d : ℝ} (hd : d ∈ Icc 0 π) : ovR π π d = 2 * π := by
  obtain ⟨hd0, hd1⟩ := hd
  simp only [ovR, max_def, min_def]
  split_ifs <;> linarith [pi_pos]

/-- A full first circle overlaps the second arc in its length `2 b₂`. -/
private theorem ovR_pi_left {y d : ℝ} (hy : y ∈ Icc 0 π) (hd : d ∈ Icc 0 π) :
    ovR π y d = 2 * y := by
  obtain ⟨hy0, hy1⟩ := hy; obtain ⟨hd0, hd1⟩ := hd
  simp only [ovR, max_def, min_def]
  split_ifs <;> linarith

/-- A full second circle overlaps the first arc in its length `2 b₁`. -/
private theorem ovR_pi_right {x d : ℝ} (hx : x ∈ Icc 0 π) (hd : d ∈ Icc 0 π) :
    ovR x π d = 2 * x := by
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hd0, hd1⟩ := hd
  simp only [ovR, max_def, min_def]
  split_ifs <;> linarith

/-- `κ_j` is measurable. -/
private theorem measurable_kap (h c : ℝ) : Measurable (kap h c) := by
  unfold kap Sausage.Census.BonfLeaf.LensDeriv.kab
  fun_prop

/-- `β_j = arccos ∘ κ_j` is measurable. -/
private theorem measurable_beta (h c : ℝ) : Measurable (beta h c) :=
  measurable_arccos.comp (measurable_kap h c)

/-- The band integrand is measurable. -/
private theorem measurable_bandF (n₀ n₁ n₂ : E 3) (c₁ c₂ : ℝ) :
    Measurable (bandF n₀ n₁ n₂ c₁ c₂) := by
  have h1 := measurable_beta ⟪n₀, n₁⟫ c₁
  have h2 := measurable_beta ⟪n₀, n₂⟫ c₂
  unfold bandF ovR
  fun_prop

/-- A bounded measurable function is integrable on every interval. -/
private theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hM z)

/-- `β_j` is integrable on every interval. -/
private theorem ii_beta (h c a b : ℝ) : IntervalIntegrable (beta h c) volume a b :=
  intervalIntegrable_of_bdd (measurable_beta h c) (M := π)
    (fun z => abs_le.2 ⟨by linarith [(beta_mem h c z).1, pi_pos], (beta_mem h c z).2⟩) a b

/-- `0 ≤ ov(β₁(z), β₂(z), δ) ≤ 2π` at every height. -/
private theorem bandF_mem (n₀ n₁ n₂ : E 3) (c₁ c₂ z : ℝ) :
    bandF n₀ n₁ n₂ c₁ c₂ z ∈ Icc 0 (2 * π) :=
  ⟨ovR_nonneg _ _ _, ovR_le (beta_mem _ _ _) (beta_mem _ _ _) ⟨arccos_nonneg _, arccos_le_pi _⟩⟩

/-- The band integrand is integrable on every interval. -/
private theorem ii_bandF (n₀ n₁ n₂ : E 3) (c₁ c₂ a b : ℝ) :
    IntervalIntegrable (bandF n₀ n₁ n₂ c₁ c₂) volume a b := by
  refine intervalIntegrable_of_bdd (measurable_bandF n₀ n₁ n₂ c₁ c₂) (M := 2 * π) (fun z => ?_) a b
  have hm := bandF_mem n₀ n₁ n₂ c₁ c₂ z
  have := pi_pos
  exact abs_le.2 ⟨by linarith [hm.1], hm.2⟩

/-- Two integrands agreeing on the open interval have the same integral. -/
private theorem integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z ∈ Ioo a b, f z = g z) : ∫ z in a..b, f z = ∫ z in a..b, g z := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun z hz => h z hz

/-- `0 ≤ ∫_s^t ov ≤ 2π (t − s)`. -/
private theorem integral_bandF_bounds (n₀ n₁ n₂ : E 3) (c₁ c₂ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ ∫ z in s..t, bandF n₀ n₁ n₂ c₁ c₂ z ∧
      ∫ z in s..t, bandF n₀ n₁ n₂ c₁ c₂ z ≤ 2 * π * (t - s) := by
  refine ⟨intervalIntegral.integral_nonneg hst fun u _ => (bandF_mem n₀ n₁ n₂ c₁ c₂ u).1, ?_⟩
  have := intervalIntegral.integral_mono_on hst (ii_bandF n₀ n₁ n₂ c₁ c₂ s t)
    (intervalIntegrable_const (c := 2 * π))
    (fun z _ => (bandF_mem n₀ n₁ n₂ c₁ c₂ z).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-! ## Interval helpers -/

/-- A point interval encloses its value. -/
private theorem mem_pt (p : ℕ) (e : Int) : Mem p ⟨e, e⟩ ((e : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

/-- `zI` encloses `0`. -/
private theorem mem_zI' (p : ℕ) : Mem p zI 0 := by simp [Mem, zI]

/-- The width interval `⟨y − x, y − x⟩` encloses `y/2^p − x/2^p`. -/
private theorem mem_wd (p : ℕ) (x y : Int) :
    Mem p ⟨isub y x, isub y x⟩ ((y : ℝ) / 2 ^ p - (x : ℝ) / 2 ^ p) := by
  have : ((isub y x : Int) : ℝ) / 2 ^ p = (y : ℝ) / 2 ^ p - (x : ℝ) / 2 ^ p := by
    rw [isub_eq]; push_cast; ring
  exact ⟨this.le, this.ge⟩

/-- `scaleI k` encloses `k · x` (two cases on the sign of `k`). -/
private theorem mem_scaleI {p : ℕ} {I : DI} {x : ℝ} (k : Int) (hx : Mem p I x) :
    Mem p (scaleI k I) (k * x) := by
  obtain ⟨h1, h2⟩ := hx
  unfold scaleI
  split_ifs with hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast (ile_iff 0 k).1 hk
    constructor <;> push_cast <;> rw [mul_div_assoc]
    · exact mul_le_mul_of_nonneg_left h1 hk'
    · exact mul_le_mul_of_nonneg_left h2 hk'
  · have hk' : (k : ℝ) ≤ 0 := by
      have : ¬ (0 : Int) ≤ k := fun h => hk ((ile_iff 0 k).2 h)
      exact_mod_cast (not_le.1 this).le
    constructor <;> push_cast <;> rw [mul_div_assoc]
    · exact mul_le_mul_of_nonpos_left h2 hk'
    · exact mul_le_mul_of_nonpos_left h1 hk'

/-- A certified lower end bounds the enclosed value below. -/
private theorem lo_bnd {p : ℕ} {I : DI} {x : ℝ} (hx : Mem p I x) {a : Int}
    (h : ile a I.lo = true) : (a : ℝ) / 2 ^ p ≤ x :=
  le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 h) (by positivity)) hx.1

/-- A certified upper end bounds the enclosed value above. -/
private theorem hi_bnd {p : ℕ} {I : DI} {x : ℝ} (hx : Mem p I x) {b : Int}
    (h : ile I.hi b = true) : x ≤ (b : ℝ) / 2 ^ p :=
  le_trans hx.2 (div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 h) (by positivity))

/-- `ile 1 I.lo` certifies the enclosed value positive. -/
private theorem pos_of_ile {p : ℕ} {I : DI} {x : ℝ} (hx : Mem p I x) (h : ile 1 I.lo = true) :
    0 < x := lt_of_lt_of_le (by positivity) (lo_bnd hx h)

/-- `ile I.hi (−1)` certifies the enclosed value negative. -/
private theorem neg_of_ile {p : ℕ} {I : DI} {x : ℝ} (hx : Mem p I x) (h : ile I.hi (-1) = true) :
    x < 0 := by
  have := hi_bnd hx h
  have h2 : ((-1 : Int) : ℝ) / 2 ^ p < 0 := by
    push_cast; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

/-! ## `κ_j` at the midpoint -/

/-- `kapAt` at a point height `m`: unless undecided, its interval encloses `κ_j(m)` and its status
code is right (`0`: `κ ≥ 1`, `1`: `κ ≤ −1`, `2`: `κ ∈ (−1, 1)`). -/
private theorem kapAt_sound {p : ℕ} {n₀ nj : E 3} {c₀ cj : ℝ} {kp km : ℕ} {S : Side}
    (hS : SideGood p n₀ nj c₀ cj kp km S) {one : DI} (hone : Mem p one 1) (m0 : Int)
    (h3 : (kapAt p one S ⟨m0, m0⟩).2 ≠ 3) :
    Mem p (kapAt p one S ⟨m0, m0⟩).1 (kap ⟪n₀, nj⟫ cj ((m0 : ℝ) / 2 ^ p)) ∧
    ((kapAt p one S ⟨m0, m0⟩).2 = 0 ∧ 1 ≤ kap ⟪n₀, nj⟫ cj ((m0 : ℝ) / 2 ^ p) ∨
     (kapAt p one S ⟨m0, m0⟩).2 = 1 ∧ kap ⟪n₀, nj⟫ cj ((m0 : ℝ) / 2 ^ p) ≤ -1 ∨
     (kapAt p one S ⟨m0, m0⟩).2 = 2 ∧ kap ⟪n₀, nj⟫ cj ((m0 : ℝ) / 2 ^ p) ∈ Ioo (-1 : ℝ) 1) := by
  have hm := mem_pt p m0
  have hden := mem_mul hS.rho (mem_sqrtNN (mem_sub hone (mem_mul hm hm)))
  have hnum := mem_sub hS.c (mem_mul hm hS.h)
  unfold kapAt at h3 ⊢
  dsimp only at h3 ⊢
  generalize mul p S.rho (sqrtNN p (sub one (mul p ⟨m0, m0⟩ ⟨m0, m0⟩))) = den at hden h3 ⊢
  have h2p := twoPow_cast_pos p
  by_cases hd : ile 1 den.lo = true
  · have hk := mem_divPos (by have := (ile_iff _ _).1 hd; omega) hnum hden
    have hkap : kap ⟪n₀, nj⟫ cj ((m0 : ℝ) / 2 ^ p) = (cj - (m0 : ℝ) / 2 ^ p * ⟪n₀, nj⟫) /
        (√(1 - ⟪n₀, nj⟫ ^ 2) * √(1 - (m0 : ℝ) / 2 ^ p * ((m0 : ℝ) / 2 ^ p))) := by
      rw [kap_def, mul_comm (√(1 - ⟪n₀, nj⟫ ^ 2)), sq]
    rw [← hkap] at hk
    generalize divPos p (sub S.c (mul p ⟨m0, m0⟩ S.h)) den = k at hk h3 ⊢
    refine ⟨hk, ?_⟩
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
    have eT : ((twoPow p : Int) : ℝ) / 2 ^ p = 1 := by rw [twoPow_cast, div_self h2p.ne']
    have eN : ((isub 0 (twoPow p) : Int) : ℝ) / 2 ^ p = -1 := by
      rw [isub_eq, Int.cast_sub, twoPow_cast, Int.cast_zero, zero_sub, neg_div, div_self h2p.ne']
    split_ifs at h3 ⊢ with c1 c2 c3
    · left; refine ⟨rfl, ?_⟩
      have := lo_bnd hk c1; rwa [eT] at this
    · right; left; refine ⟨rfl, ?_⟩
      have := hi_bnd hk c2; rwa [eN] at this
    · right; right; refine ⟨rfl, ?_, ?_⟩
      · simp only [Bool.and_eq_true] at c3
        have := lo_bnd hk c3.1
        have h' : (-1 : ℝ) < (((isub 0 (twoPow p) + 1 : Int) : ℝ)) / 2 ^ p := by
          rw [Int.cast_add, add_div, eN]; push_cast
          have : (0 : ℝ) < 1 / 2 ^ p := by positivity
          linarith
        linarith
      · simp only [Bool.and_eq_true] at c3
        have hh := (ile_iff _ _).1 c3.2
        have hh' : ((k.hi : Int) : ℝ) + 1 ≤ ((twoPow p : Int) : ℝ) := by exact_mod_cast hh
        have h' : ((k.hi : Int) : ℝ) / 2 ^ p < 1 := by
          rw [← eT]; exact div_lt_div_of_pos_right (by linarith) h2p
        linarith [hk.2]
    · exact absurd rfl h3
  · simp [hd] at h3

/-! ## The lens at a cluster end -/

/-- `ile I.hi J.lo` certifies `x ≤ y`. -/
private theorem le_of_ile {p : ℕ} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y)
    (h : ile I.hi J.lo = true) : x ≤ y :=
  le_trans (hi_bnd hx h) hy.1

/-- `ile (I.hi + 1) J.lo` certifies `x < y`. -/
private theorem lt_of_ile {p : ℕ} {I J : DI} {x y : ℝ} (hx : Mem p I x) (hy : Mem p J y)
    (h : ile (I.hi + 1) J.lo = true) : x < y := by
  have h1 := lo_bnd hy h
  have h2 : (I.hi : ℝ) / 2 ^ p < ((I.hi + 1 : Int) : ℝ) / 2 ^ p :=
    div_lt_div_of_pos_right (by push_cast; linarith) (by positivity)
  linarith [hx.2]

/-- `firstKnown` returns the closed form of one of the members. -/
private theorem firstKnown_some {p : ℕ} {twoPi one : DI} {S : Side} {l : List BP}
    {v : DI × Bool} (h : firstKnown p twoPi one S l = some v) :
    ∃ b ∈ l, knownLens p twoPi one S b = some v := by
  induction l with
  | nil => simp [firstKnown] at h
  | cons b bs ih =>
    unfold firstKnown at h
    rcases hk : knownLens p twoPi one S b with _ | w
    · rw [hk] at h
      obtain ⟨b', hb', h'⟩ := ih h
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩
    · rw [hk] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨b, List.mem_cons.2 (Or.inl rfl), hk⟩

/-- What a member's kind says about its height, for the side circle `j` with tangency kinds
`kp`, `km`. -/
private def KindGood (p : ℕ) (n₀ nj : E 3) (c₀ cj : ℝ) (kp km : ℕ) (b : BP) : Prop :=
  (b.k = 0 → Mem p b.z (-1)) ∧ (b.k = 1 → Mem p b.z c₀) ∧
    (b.k = kp → Mem p b.z (sPlus ⟪n₀, nj⟫ cj)) ∧ (b.k = km → Mem p b.z (sMinus ⟪n₀, nj⟫ cj))

/-- A member's closed form (`knownLens`) encloses `4π L_j` at the member's true height. -/
private theorem knownLens_sound {p : ℕ} {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1)
    (hh : ⟪n₀, nj⟫ ∈ Ioo (-1 : ℝ) 1) {c₀ cj : ℝ} (hcj : cj ∈ Ioo (-1 : ℝ) 1) {kp km : ℕ}
    {S : Side} (hS : SideGood p n₀ nj c₀ cj kp km S) {twoPi one : DI}
    (h2π : Mem p twoPi (2 * π)) (hone : Mem p one 1) {b : BP}
    (hb : KindGood p n₀ nj c₀ cj kp km b) {v : DI × Bool}
    (hv : knownLens p twoPi one S b = some v) (hv2 : v.2 = true) :
    ∃ t, Mem p b.z t ∧ Mem p v.1 (4 * π * latLens n₀ nj cj t) := by
  obtain ⟨hb0, hb1, hbp, hbm⟩ := hb
  unfold knownLens at hv
  split_ifs at hv with k0 k1 kq c1 c2 kn c3 c4 <;> simp only [Option.some.injEq] at hv <;>
    subst hv
  · refine ⟨-1, hb0 (beq_iff_eq.1 k0), ?_⟩
    rw [latLens_of_le_neg_one h0 hj cj le_rfl, omega_capT hj ⟨hcj.1.le, hcj.2.le⟩]
    show Mem p S.cap _
    convert hS.cap using 1; ring
  · exact ⟨c₀, hb1 (beq_iff_eq.1 k1), hS.L0 hv2⟩
  · refine ⟨_, hbp ((beq_iff_eq.1 kq).trans hS.kp), ?_⟩
    rw [(latLens_sPlus h0 hj hcj hh).1 (le_of_ile hS.h hS.c c1), mul_zero]
    exact mem_zI' p
  · have ht := hbp ((beq_iff_eq.1 kq).trans hS.kp)
    refine ⟨_, ht, ?_⟩
    rw [(latLens_sPlus h0 hj hcj hh).2 (lt_of_ile hS.c hS.h c2)]
    show Mem p (mul p twoPi (sub one b.z)) _
    convert mem_mul h2π (mem_sub hone ht) using 1; ring
  · simp at hv2
  · refine ⟨_, hbm ((beq_iff_eq.1 kn).trans hS.km), ?_⟩
    rw [(latLens_sMinus h0 hj hcj hh).1 (le_of_ile (mem_neg hS.c) hS.h c3)]
    show Mem p S.cap _
    convert hS.cap using 1; ring
  · have ht := hbm ((beq_iff_eq.1 kn).trans hS.km)
    refine ⟨_, ht, ?_⟩
    rw [(latLens_sMinus h0 hj hcj hh).2 (lt_of_ile hS.h (mem_neg hS.c) c4)]
    show Mem p (neg (mul p twoPi (add b.z S.c))) _
    convert mem_neg (mem_mul h2π (mem_add ht hS.c)) using 1; ring
  · simp at hv2

/-- **`lensEnd` is sound**: it encloses `4π L_j(e)` at the cluster end `e` (`C.hi/2^p` when `up`,
else `C.lo/2^p`), `e ∈ [−1, 1]`. A member's closed form at its true height `t` in the hull is
widened by the Lipschitz bound `0 ≤ L_j(z) − L_j(z') ≤ (z' − z)/2` over the hull. -/
private theorem lensEnd_sound {p sl : ℕ} {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1)
    (hh : ⟪n₀, nj⟫ ∈ Ioo (-1 : ℝ) 1) {c₀ cj : ℝ} (hcj : cj ∈ Ioo (-1 : ℝ) 1) {kp km : ℕ}
    {S : Side} (hS : SideGood p n₀ nj c₀ cj kp km S) {twoPi one : DI}
    (h2π : Mem p twoPi (2 * π)) (hone : Mem p one 1) {C : Cl}
    (hC : ∀ b ∈ C.ks, KindGood p n₀ nj c₀ cj kp km b ∧ C.lo ≤ b.z.lo ∧ b.z.hi ≤ C.hi)
    (up : Bool) {e : Int} (hE : e = if up then C.hi else C.lo)
    (he : (e : ℝ) / 2 ^ p ∈ Icc (-1 : ℝ) 1) (hbit : (lensEnd p sl twoPi one S C up).2 = true) :
    Mem p (lensEnd p sl twoPi one S C up).1 (4 * π * latLens n₀ nj cj ((e : ℝ) / 2 ^ p)) := by
  have h2p := twoPow_cast_pos p
  have hpi := pi_pos
  unfold lensEnd at hbit ⊢
  dsimp only at hbit ⊢
  rcases hf : firstKnown p twoPi one S C.ks with _ | v
  · try rw [hf] at hbit
    dsimp only at hbit ⊢
    rw [← hE] at hbit ⊢
    simp only [Bool.and_eq_true] at hbit
    have hz := mem_pt p e
    have hsa := mem_sqrtNN (mem_sub hone (mem_mul hz hz))
    rw [← sq] at hsa
    exact pairOf_lens2_sound (Int.ediv_nonneg (twoPow_pos p).le (by norm_num)) h0 hj he
      ⟨hcj.1.le, hcj.2.le⟩ hS.h hz hS.c hsa hS.s hS.rho (mem_mul h2π (mem_sub hone hz)) hS.cap
      h2π hbit.2 hbit.1
  · try rw [hf] at hbit
    dsimp only at hbit ⊢
    obtain ⟨b, hbC, hkb⟩ := firstKnown_some hf
    obtain ⟨hkind, hlo, hhi⟩ := hC b hbC
    have hw := mem_mul h2π (mem_wd p C.lo C.hi)
    have hb2 : v.2 = true := by cases up <;> simpa using hbit
    have hv' := knownLens_sound h0 hj hh hcj hS h2π hone hkind hkb hb2
    obtain ⟨t, ht, hv⟩ := hv'
    have hte : (C.lo : ℝ) / 2 ^ p ≤ t :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) h2p.le) ht.1
    have htC : t ≤ (C.hi : ℝ) / 2 ^ p :=
      le_trans ht.2 (div_le_div_of_nonneg_right (by exact_mod_cast hhi) h2p.le)
    have h4 : (0 : ℝ) ≤ 4 * π := by positivity
    have q1 := mul_le_mul_of_nonneg_left hte (by positivity : (0 : ℝ) ≤ 2 * π)
    have q2 := mul_le_mul_of_nonneg_left htC (by positivity : (0 : ℝ) ≤ 2 * π)
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbit ⊢ hE
      subst hE
      obtain ⟨l1, l2⟩ := latLens_sub_le (nj := nj) h0 cj hte
      have m1 := mul_le_mul_of_nonneg_left l1 h4
      have m2 := mul_le_mul_of_nonneg_left l2 h4
      constructor
      · exact le_trans hv.1 (by linarith)
      · push_cast
        rw [add_div]
        linarith [hv.2, hw.2]
    · simp only [↓reduceIte] at hbit ⊢ hE
      subst hE
      obtain ⟨l1, l2⟩ := latLens_sub_le (nj := nj) h0 cj htC
      have m1 := mul_le_mul_of_nonneg_left l1 h4
      have m2 := mul_le_mul_of_nonneg_left l2 h4
      constructor
      · rw [isub_eq]; push_cast
        rw [sub_div]
        linarith [hv.1, hw.2]
      · exact le_trans (by linarith) hv.2

/-- `intBeta` for a proper arc: `(ℓ_j(a) − ℓ_j(b))/2` encloses `∫_a^b β_j = 2π (L_j(a) − L_j(b))`
(`integral_beta_eq`; steradians `ℓ = 4π L`). -/
private theorem intBeta_two_sound {p sl : ℕ} {n₀ nj : E 3} (h0 : ‖n₀‖ = 1) (hj : ‖nj‖ = 1)
    (hh : ⟪n₀, nj⟫ ∈ Ioo (-1 : ℝ) 1) {c₀ cj : ℝ} (hcj : cj ∈ Ioo (-1 : ℝ) 1) {kp km : ℕ}
    {S : Side} (hS : SideGood p n₀ nj c₀ cj kp km S) {twoPi one wd : DI}
    (h2π : Mem p twoPi (2 * π)) (hone : Mem p one 1) {A B : Cl}
    (hA : ∀ b ∈ A.ks, KindGood p n₀ nj c₀ cj kp km b ∧ A.lo ≤ b.z.lo ∧ b.z.hi ≤ A.hi)
    (hB : ∀ b ∈ B.ks, KindGood p n₀ nj c₀ cj kp km b ∧ B.lo ≤ b.z.lo ∧ b.z.hi ≤ B.hi)
    (ha : -1 ≤ (A.hi : ℝ) / 2 ^ p) (hab : (A.hi : ℝ) / 2 ^ p ≤ (B.lo : ℝ) / 2 ^ p)
    (hb : (B.lo : ℝ) / 2 ^ p ≤ 1) (hbit : (intBeta p sl twoPi one wd S 2 A B).2 = true) :
    Mem p (intBeta p sl twoPi one wd S 2 A B).1
      (∫ z in (A.hi : ℝ) / 2 ^ p..(B.lo : ℝ) / 2 ^ p, beta ⟪n₀, nj⟫ cj z) := by
  rw [integral_beta_eq h0 hj hh cj ha hab hb]
  unfold intBeta at hbit ⊢
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbit ⊢
  have la := lensEnd_sound (e := A.hi) h0 hj hh hcj hS h2π hone hA true rfl
    ⟨ha, hab.trans hb⟩ hbit.1
  have lb := lensEnd_sound (e := B.lo) h0 hj hh hcj hS h2π hone hB false rfl
    ⟨ha.trans hab, hb⟩ hbit.2
  convert mem_halve 1 (mem_sub la lb) using 1; ring

/-! ## The linear branch of `ov` -/

/-- **`ovBranch` is sound on a band.** Its decisions, read off enclosures of `(β₁, β₂, δ)` at a
point, give the linear form of `ov` at every point where the four branch forms
`β₁ − β₂ − δ`, `β₁ − β₂ + δ`, `β₁ + β₂ − δ`, `β₁ + β₂ + δ − 2π` have the same signs. -/
private theorem ovBranch_eq {p : ℕ} {twoPi B1 B2 D : DI} {x0 y0 x y d : ℝ}
    (hx0 : Mem p B1 x0) (hy0 : Mem p B2 y0) (hd0 : Mem p D d) (h2π : Mem p twoPi (2 * π))
    (hbit : (ovBranch twoPi B1 B2 D).2 = true)
    (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) (hd : d ∈ Icc 0 π)
    (hP : (0 < x0 - y0 - d → 0 < x - y - d) ∧ (x0 - y0 - d < 0 → x - y - d < 0))
    (hQ : (0 < x0 - y0 + d → 0 < x - y + d) ∧ (x0 - y0 + d < 0 → x - y + d < 0))
    (hR : (0 < x0 + y0 - d → 0 < x + y - d) ∧ (x0 + y0 - d < 0 → x + y - d < 0))
    (hW : (0 < x0 + y0 + d - 2 * π → 0 < x + y + d - 2 * π) ∧
      (x0 + y0 + d - 2 * π < 0 → x + y + d - 2 * π < 0)) :
    ovR x y d = ((ovBranch twoPi B1 B2 D).1.1 : ℝ) * x +
      ((ovBranch twoPi B1 B2 D).1.2.1 : ℝ) * y +
      (((ovBranch twoPi B1 B2 D).1.2.2.1 : ℝ) * d +
        ((ovBranch twoPi B1 B2 D).1.2.2.2 : ℝ) * π) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy; obtain ⟨hd1, hd2⟩ := hd
  have mP := mem_sub (mem_sub hx0 hy0) hd0
  have mQ := mem_add (mem_sub hx0 hy0) hd0
  have mR := mem_sub (mem_add hx0 hy0) hd0
  have mW := mem_sub (mem_add (mem_add hx0 hy0) hd0) h2π
  unfold ovBranch at hbit ⊢
  dsimp only at hbit ⊢
  generalize sub (sub B1 B2) D = P at hbit mP ⊢
  generalize add (sub B1 B2) D = Q at hbit mQ ⊢
  generalize sub (add B1 B2) D = R at hbit mR ⊢
  generalize sub (add (add B1 B2) D) twoPi = W at hbit mW ⊢
  have fPp : ile 1 P.lo = true → 0 < x - y - d := fun h => hP.1 (pos_of_ile mP h)
  have fPn : ile P.hi (-1) = true → x - y - d < 0 := fun h => hP.2 (neg_of_ile mP h)
  have fQp : ile 1 Q.lo = true → 0 < x - y + d := fun h => hQ.1 (pos_of_ile mQ h)
  have fQn : ile Q.hi (-1) = true → x - y + d < 0 := fun h => hQ.2 (neg_of_ile mQ h)
  have fRp : ile 1 R.lo = true → 0 < x + y - d := fun h => hR.1 (pos_of_ile mR h)
  have fRn : ile R.hi (-1) = true → x + y - d < 0 := fun h => hR.2 (neg_of_ile mR h)
  have fWp : ile 1 W.lo = true → 0 < x + y + d - 2 * π := fun h => hW.1 (pos_of_ile mW h)
  have fWn : ile W.hi (-1) = true → x + y + d - 2 * π < 0 := fun h => hW.2 (neg_of_ile mW h)
  clear hP hQ hR hW mP mQ mR mW
  have hpi := pi_pos
  -- the wrap-around term
  have hwrap : (ile 1 W.lo = true ∧ 0 < x + y + d - 2 * π) ∨
      (¬ ile 1 W.lo = true ∧ x + y + d - 2 * π < 0) := by
    by_cases cW : ile 1 W.lo = true
    · exact Or.inl ⟨cW, fWp cW⟩
    · refine Or.inr ⟨cW, fWn ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hbit
      exact hbit.2.resolve_left cW
  by_cases cR : ile R.hi (-1) = true
  · have hr := fRn cR
    rcases hwrap with ⟨cW, hw⟩ | ⟨cW, hw⟩ <;>
    · simp only [cR, cW, ↓reduceIte, Bool.false_eq_true]
      push_cast
      simp only [ovR, max_def, min_def]
      split_ifs <;> linarith
  · by_cases cR' : ile 1 R.lo = true
    · have hr := fRp cR'
      simp only [cR, cR', ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hbit
      have hPs : (ile P.hi (-1) = true ∧ x - y - d < 0) ∨
          (¬ ile P.hi (-1) = true ∧ 0 < x - y - d) := by
        by_cases cP : ile P.hi (-1) = true
        · exact Or.inl ⟨cP, fPn cP⟩
        · exact Or.inr ⟨cP, fPp (hbit.1.1.resolve_right cP)⟩
      have hQs : (ile 1 Q.lo = true ∧ 0 < x - y + d) ∨
          (¬ ile 1 Q.lo = true ∧ x - y + d < 0) := by
        by_cases cQ : ile 1 Q.lo = true
        · exact Or.inl ⟨cQ, fQp cQ⟩
        · exact Or.inr ⟨cQ, fQn (hbit.1.2.resolve_left cQ)⟩
      rcases hwrap with ⟨cW, hw⟩ | ⟨cW, hw⟩ <;> rcases hPs with ⟨cP, hp⟩ | ⟨cP, hp⟩ <;>
        rcases hQs with ⟨cQ, hq⟩ | ⟨cQ, hq⟩ <;>
      · simp only [cR, cR', cW, cP, cQ, ↓reduceIte, Bool.false_eq_true]
        push_cast
        simp only [ovR, max_def, min_def]
        split_ifs <;> linarith
    · simp [cR, cR'] at hbit

/-! ## One band -/

/-- The guards of `bandOv` that every branch's bit contains: the dyadic midpoint lies strictly
inside the band, the band inside `[zlo, zhi]`, and both arc statuses are decided. -/
private theorem bandOv_ok {p sl : ℕ} {twoPi one dl : DI} {zlo zhi : Int} {S1 S2 : Side}
    {A B : Cl} (h : (bandOv p sl twoPi one dl zlo zhi S1 S2 A B).2 = true) :
    A.hi + 1 ≤ fdiv (A.hi + B.lo) 2 ∧ fdiv (A.hi + B.lo) 2 + 1 ≤ B.lo ∧ zlo ≤ A.hi ∧
      B.lo ≤ zhi ∧ (kapAt p one S1 ⟨fdiv (A.hi + B.lo) 2, fdiv (A.hi + B.lo) 2⟩).2 ≠ 3 ∧
      (kapAt p one S2 ⟨fdiv (A.hi + B.lo) 2, fdiv (A.hi + B.lo) 2⟩).2 ≠ 3 := by
  unfold bandOv at h
  dsimp only at h
  split_ifs at h <;> simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ile_iff] at h <;> tauto

/-- `κ ≥ 1`: the arc is empty, `β = 0`. -/
private theorem beta_eq_zero {h c z : ℝ} (hk : 1 ≤ kap h c z) : beta h c z = 0 :=
  arccos_eq_zero.2 hk

/-- `κ ≤ −1`: the arc is the whole circle, `β = π`. -/
private theorem beta_eq_pi {h c z : ℝ} (hk : kap h c z ≤ -1) : beta h c z = π :=
  arccos_eq_pi.2 hk

/-- **One band is sound.** On a band `(a, b) = (A.hi/2^p, B.lo/2^p)` containing no breakpoint
height, the bit of `bandOv` certifies that its value encloses `∫_a^b ov(β₁, β₂, δ) dz`. -/
private theorem bandOv_sound {p sl : ℕ} {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1)
    (h2 : ‖n₂‖ = 1) (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1)
    {c₀ c₁ c₂ : ℝ} (hc0 : c₀ ∈ Icc (-1 : ℝ) 1) (hc1 : c₁ ∈ Ioo (-1 : ℝ) 1)
    (hc2 : c₂ ∈ Ioo (-1 : ℝ) 1)
    {twoPi one dl : DI} (h2π : Mem p twoPi (2 * π)) (hone : Mem p one 1)
    (hdl : Mem p dl (arccos (cosDelta n₀ n₁ n₂)))
    {zlo zhi : Int} (hzlo : -1 ≤ (zlo : ℝ) / 2 ^ p) (hzhi : (zhi : ℝ) / 2 ^ p ≤ c₀)
    {S1 S2 : Side} (hS1 : SideGood p n₀ n₁ c₀ c₁ 2 3 S1) (hS2 : SideGood p n₀ n₂ c₀ c₂ 4 5 S2)
    {A B : Cl} (hA : ClGood p n₀ n₁ n₂ c₀ c₁ c₂ A) (hB : ClGood p n₀ n₁ n₂ c₀ c₁ c₂ B)
    (hnb : ∀ z, IsBreak n₀ n₁ n₂ c₁ c₂ z → z ∉ Ioo ((A.hi : ℝ) / 2 ^ p) ((B.lo : ℝ) / 2 ^ p))
    (h : (bandOv p sl twoPi one dl zlo zhi S1 S2 A B).2 = true) :
    Mem p (bandOv p sl twoPi one dl zlo zhi S1 S2 A B).1
      (∫ z in (A.hi : ℝ) / 2 ^ p..(B.lo : ℝ) / 2 ^ p, bandF n₀ n₁ n₂ c₁ c₂ z) := by
  have hok := bandOv_ok h
  unfold bandOv at h ⊢
  dsimp only at h ⊢
  generalize fdiv (A.hi + B.lo) 2 = m0 at hok h ⊢
  obtain ⟨hm1, hm2, hzA, hzB, h31, h32⟩ := hok
  have h2p := twoPow_cast_pos p
  have ham : (A.hi : ℝ) / 2 ^ p < (m0 : ℝ) / 2 ^ p :=
    div_lt_div_of_pos_right (by exact_mod_cast (by omega : A.hi < m0)) h2p
  have hmb : (m0 : ℝ) / 2 ^ p < (B.lo : ℝ) / 2 ^ p :=
    div_lt_div_of_pos_right (by exact_mod_cast (by omega : m0 < B.lo)) h2p
  have hab := ham.trans hmb
  have ha1 : -1 ≤ (A.hi : ℝ) / 2 ^ p :=
    hzlo.trans (div_le_div_of_nonneg_right (by exact_mod_cast hzA) h2p.le)
  have hbc : (B.lo : ℝ) / 2 ^ p ≤ c₀ :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hzB) h2p.le).trans hzhi
  have hb1 : (B.lo : ℝ) / 2 ^ p ≤ 1 := hbc.trans hc0.2
  have hmI : (m0 : ℝ) / 2 ^ p ∈ Ioo ((A.hi : ℝ) / 2 ^ p) ((B.lo : ℝ) / 2 ^ p) := ⟨ham, hmb⟩
  have hsub : Ioo ((A.hi : ℝ) / 2 ^ p) ((B.lo : ℝ) / 2 ^ p) ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Ioo ha1 hb1
  obtain ⟨hk1, hs1⟩ := kapAt_sound hS1 hone m0 h31
  obtain ⟨hk2, hs2⟩ := kapAt_sound hS2 hone m0 h32
  have hc1' := kap_const_of_no_tangency hh1 hc1 hab ha1 hb1 (hnb _ (Or.inl rfl))
    (hnb _ (Or.inr (Or.inl rfl))) hmI
  have hc2' := kap_const_of_no_tangency hh2 hc2 hab ha1 hb1 (hnb _ (Or.inr (Or.inr (Or.inl rfl))))
    (hnb _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hmI
  have hδ : arccos (cosDelta n₀ n₁ n₂) ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have hwd := mem_wd p A.hi B.lo
  have hA1 : ∀ b ∈ A.ks, KindGood p n₀ n₁ c₀ c₁ 2 3 b ∧ A.lo ≤ b.z.lo ∧ b.z.hi ≤ A.hi :=
    fun b hb => ⟨⟨(hA b hb).1.1, (hA b hb).1.2.1, (hA b hb).1.2.2.1, (hA b hb).1.2.2.2.1⟩,
      (hA b hb).2⟩
  have hB1 : ∀ b ∈ B.ks, KindGood p n₀ n₁ c₀ c₁ 2 3 b ∧ B.lo ≤ b.z.lo ∧ b.z.hi ≤ B.hi :=
    fun b hb => ⟨⟨(hB b hb).1.1, (hB b hb).1.2.1, (hB b hb).1.2.2.1, (hB b hb).1.2.2.2.1⟩,
      (hB b hb).2⟩
  have hA2 : ∀ b ∈ A.ks, KindGood p n₀ n₂ c₀ c₂ 4 5 b ∧ A.lo ≤ b.z.lo ∧ b.z.hi ≤ A.hi :=
    fun b hb => ⟨⟨(hA b hb).1.1, (hA b hb).1.2.1, (hA b hb).1.2.2.2.2.1,
      (hA b hb).1.2.2.2.2.2⟩, (hA b hb).2⟩
  have hB2 : ∀ b ∈ B.ks, KindGood p n₀ n₂ c₀ c₂ 4 5 b ∧ B.lo ≤ b.z.lo ∧ b.z.hi ≤ B.hi :=
    fun b hb => ⟨⟨(hB b hb).1.1, (hB b hb).1.2.1, (hB b hb).1.2.2.2.2.1,
      (hB b hb).1.2.2.2.2.2⟩, (hB b hb).2⟩
  -- an empty arc on either side: the integrand vanishes on the band
  have hzero : (∀ z ∈ Ioo ((A.hi : ℝ) / 2 ^ p) ((B.lo : ℝ) / 2 ^ p),
      1 ≤ kap ⟪n₀, n₁⟫ c₁ z ∨ 1 ≤ kap ⟪n₀, n₂⟫ c₂ z) →
      Mem p zI (∫ z in (A.hi : ℝ) / 2 ^ p..(B.lo : ℝ) / 2 ^ p, bandF n₀ n₁ n₂ c₁ c₂ z) := by
    intro hz
    rw [integral_congr_Ioo hab.le (g := fun _ => 0) fun z hz' => ?_,
      intervalIntegral.integral_zero]
    · exact mem_zI' p
    · rcases hz z hz' with hk | hk
      · rw [bandF, beta_eq_zero hk]; exact ovR_zero_left (beta_mem _ _ _) hδ
      · rw [bandF, beta_eq_zero hk]; exact ovR_zero_right (beta_mem _ _ _) hδ
  rcases hs1 with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨e1, k1⟩ <;>
    rcases hs2 with ⟨e2, k2⟩ | ⟨e2, k2⟩ | ⟨e2, k2⟩ <;>
    simp only [e1, e2, Nat.reduceBEq, Bool.or_true, Bool.or_false, Bool.and_true,
      Bool.and_false, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · exact hzero fun z hz => Or.inl (hc1'.2.1 k1 z hz)
  · exact hzero fun z hz => Or.inl (hc1'.2.1 k1 z hz)
  · exact hzero fun z hz => Or.inl (hc1'.2.1 k1 z hz)
  · exact hzero fun z hz => Or.inr (hc2'.2.1 k2 z hz)
  · rw [integral_congr_Ioo hab.le (g := fun _ => 2 * π) fun z hz => ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · convert mem_mul h2π hwd using 1; ring
    · rw [bandF, beta_eq_pi (hc1'.2.2 k1 z hz), beta_eq_pi (hc2'.2.2 k2 z hz)]
      exact ovR_pi_pi hδ
  · have hi2 := intBeta_two_sound (wd := ⟨isub B.lo A.hi, isub B.lo A.hi⟩) h0 h2 hh2 hc2 hS2
      h2π hone hA2 hB2 ha1 hab.le hb1 (by simp only [Bool.and_eq_true] at h; tauto)
    rw [integral_congr_Ioo hab.le (g := fun z => 2 * beta ⟪n₀, n₂⟫ c₂ z) fun z hz => ?_,
      intervalIntegral.integral_const_mul, two_mul]
    · exact mem_add hi2 hi2
    · rw [bandF, beta_eq_pi (hc1'.2.2 k1 z hz)]; exact ovR_pi_left (beta_mem _ _ _) hδ
  · exact hzero fun z hz => Or.inr (hc2'.2.1 k2 z hz)
  · have hi1 := intBeta_two_sound (wd := ⟨isub B.lo A.hi, isub B.lo A.hi⟩) h0 h1 hh1 hc1 hS1
      h2π hone hA1 hB1 ha1 hab.le hb1 (by simp only [Bool.and_eq_true] at h; tauto)
    rw [integral_congr_Ioo hab.le (g := fun z => 2 * beta ⟪n₀, n₁⟫ c₁ z) fun z hz => ?_,
      intervalIntegral.integral_const_mul, two_mul]
    · exact mem_add hi1 hi1
    · rw [bandF, beta_eq_pi (hc2'.2.2 k2 z hz)]; exact ovR_pi_right (beta_mem _ _ _) hδ
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, hb1b⟩, hb2b⟩, hbr⟩, hi1b⟩, hi2b⟩ := h
    have mb1 := Fast.mem_acosFastPt hk1 hb1b
    have mb2 := Fast.mem_acosFastPt hk2 hb2b
    have hi1 := intBeta_two_sound (wd := ⟨isub B.lo A.hi, isub B.lo A.hi⟩) h0 h1 hh1 hc1 hS1
      h2π hone hA1 hB1 ha1 hab.le hb1 hi1b
    have hi2 := intBeta_two_sound (wd := ⟨isub B.lo A.hi, isub B.lo A.hi⟩) h0 h2 hh2 hc2 hS2
      h2π hone hA2 hB2 ha1 hab.le hb1 hi2b
    generalize Fast.acosFastPt p sl (kapAt p one S1 ⟨m0, m0⟩).1 = B1 at hbr mb1 ⊢
    generalize Fast.acosFastPt p sl (kapAt p one S2 ⟨m0, m0⟩).1 = B2 at hbr mb2 ⊢
    -- the four branch forms keep their midpoint signs on the band
    have hform : ∀ z ∈ Ioo ((A.hi : ℝ) / 2 ^ p) ((B.lo : ℝ) / 2 ^ p), _ := fun z hz =>
      forms_ne_zero h0 h1 h2 hh1 hh2 (hsub hz) (Ioo_subset_Icc_self (hc1'.1 k1 z hz))
        (Ioo_subset_Icc_self (hc2'.1 k2 z hz))
        (fun w hw hw1 hw2 hwz => hnb z (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hw, hw1, hw2, hwz⟩))))
          hz)
    have cb1 := (continuousOn_beta ⟪n₀, n₁⟫ c₁).mono hsub
    have cb2 := (continuousOn_beta ⟪n₀, n₂⟫ c₂).mono hsub
    have sP := sign_const_of_ne_zero ((cb1.sub cb2).sub continuousOn_const)
      (fun z hz => (hform z hz).1) hmI
    have sQ := sign_const_of_ne_zero ((cb1.sub cb2).add continuousOn_const)
      (fun z hz => (hform z hz).2.1) hmI
    have sR := sign_const_of_ne_zero ((cb1.add cb2).sub continuousOn_const)
      (fun z hz => (hform z hz).2.2.1) hmI
    have sW := sign_const_of_ne_zero (((cb1.add cb2).add continuousOn_const).sub continuousOn_const)
      (fun z hz => (hform z hz).2.2.2) hmI
    have hlin : ∀ z ∈ Ioo ((A.hi : ℝ) / 2 ^ p) ((B.lo : ℝ) / 2 ^ p),
        bandF n₀ n₁ n₂ c₁ c₂ z =
          ((ovBranch twoPi B1.1 B2.1 dl).1.1 : ℝ) * beta ⟪n₀, n₁⟫ c₁ z +
          ((ovBranch twoPi B1.1 B2.1 dl).1.2.1 : ℝ) * beta ⟪n₀, n₂⟫ c₂ z +
          (((ovBranch twoPi B1.1 B2.1 dl).1.2.2.1 : ℝ) * arccos (cosDelta n₀ n₁ n₂) +
            ((ovBranch twoPi B1.1 B2.1 dl).1.2.2.2 : ℝ) * π) := fun z hz =>
      ovBranch_eq mb1 mb2 hdl h2π hbr (beta_mem _ _ _) (beta_mem _ _ _) hδ
        ⟨fun h => sP.1 h z hz, fun h => sP.2 h z hz⟩ ⟨fun h => sQ.1 h z hz, fun h => sQ.2 h z hz⟩
        ⟨fun h => sR.1 h z hz, fun h => sR.2 h z hz⟩ ⟨fun h => sW.1 h z hz, fun h => sW.2 h z hz⟩
    generalize (ovBranch twoPi B1.1 B2.1 dl).1 = c at hlin ⊢
    rw [integral_congr_Ioo hab.le hlin,
      intervalIntegral.integral_add (((ii_beta _ _ _ _).const_mul _).add
        ((ii_beta _ _ _ _).const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add ((ii_beta _ _ _ _).const_mul _)
        ((ii_beta _ _ _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    convert mem_add (mem_add (mem_scaleI c.1 hi1) (mem_scaleI c.2.1 hi2))
      (mem_mul (mem_add (mem_scaleI c.2.2.1 hdl) (mem_scaleI c.2.2.2 (mem_piI p))) hwd) using 1
    ring

/-! ## The chain of clusters -/

/-- Under the bit of `sumBands`, every hull is a proper interval and the clusters come in order:
the first lower end is the least (each band `(A.hi, B.lo)` is proper). -/
private theorem sumBands_chain {p sl : ℕ} {twoPi one dl : DI} {zlo zhi : Int} {S1 S2 : Side} :
    ∀ (A : Cl) (rest : List Cl), (sumBands p sl twoPi one dl zlo zhi S1 S2 (A :: rest)).2 = true →
      (∀ C ∈ A :: rest, A.lo ≤ C.lo) ∧ ∀ C ∈ A :: rest, C.lo ≤ C.hi
  | A, [] => by
    intro h
    simp only [sumBands, clusterOv, ile_iff] at h
    simp only [List.mem_singleton, forall_eq]
    exact ⟨le_rfl, h⟩
  | A, B :: rest => by
    intro h
    simp only [sumBands, Bool.and_eq_true] at h
    obtain ⟨⟨hx, hA⟩, hr⟩ := h
    obtain ⟨hB1, hB2⟩ := sumBands_chain B rest hr
    obtain ⟨hm1, hm2, -⟩ := bandOv_ok hx
    have hAA : A.lo ≤ A.hi := (ile_iff _ _).1 hA
    constructor
    · intro C hC
      rcases List.mem_cons.1 hC with rfl | hC
      · exact le_rfl
      · have := hB1 C hC; omega
    · intro C hC
      rcases List.mem_cons.1 hC with rfl | hC
      · exact hAA
      · exact hB2 C hC

/-- Inside one hull: `[0, 2π·|hull|]` encloses `∫_s^t ov` for `s ≤ t` in the hull. -/
private theorem clusterOv_mem {p : ℕ} {twoPi : DI} (h2π : Mem p twoPi (2 * π)) (n₀ n₁ n₂ : E 3)
    (c₁ c₂ : ℝ) {A : Cl} {s t : ℝ} (hst : s ≤ t) (hs : (A.lo : ℝ) / 2 ^ p ≤ s)
    (ht : t ≤ (A.hi : ℝ) / 2 ^ p) :
    Mem p (clusterOv p twoPi A).1 (∫ z in s..t, bandF n₀ n₁ n₂ c₁ c₂ z) := by
  obtain ⟨i0, i1⟩ := integral_bandF_bounds n₀ n₁ n₂ c₁ c₂ hst
  have hw := (mem_mul h2π (mem_wd p A.lo A.hi)).2
  have := mul_le_mul_of_nonneg_left
    (show t - s ≤ (A.hi : ℝ) / 2 ^ p - (A.lo : ℝ) / 2 ^ p by linarith)
    (by positivity : (0 : ℝ) ≤ 2 * π)
  unfold clusterOv
  constructor
  · simpa using i0
  · dsimp only; linarith

/-- `sumBands_sound` with the lower end `lo'` free and the breakpoint coverage required only at
heights `≥ lo'`, which is what the recursion along the chain needs. -/
private theorem sumBands_aux {p sl : ℕ} {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1)
    (h2 : ‖n₂‖ = 1) (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1)
    {c₀ c₁ c₂ : ℝ} (hc0 : c₀ ∈ Icc (-1 : ℝ) 1) (hc1 : c₁ ∈ Ioo (-1 : ℝ) 1)
    (hc2 : c₂ ∈ Ioo (-1 : ℝ) 1)
    {twoPi one dl : DI} (h2π : Mem p twoPi (2 * π)) (hone : Mem p one 1)
    (hdl : Mem p dl (arccos (cosDelta n₀ n₁ n₂)))
    {zlo zhi : Int} (hzlo : -1 ≤ (zlo : ℝ) / 2 ^ p) (hzhi : (zhi : ℝ) / 2 ^ p ≤ c₀)
    {S1 S2 : Side} (hS1 : SideGood p n₀ n₁ c₀ c₁ 2 3 S1) (hS2 : SideGood p n₀ n₂ c₀ c₂ 4 5 S2)
    {hi' : ℝ} (hhi' : hi' ≤ c₀) :
    ∀ (A : Cl) (rest : List Cl) (lo' : ℝ), (∀ C ∈ A :: rest, ClGood p n₀ n₁ n₂ c₀ c₁ c₂ C) →
      (∀ z, IsBreak n₀ n₁ n₂ c₁ c₂ z → z ∈ Icc (-1 : ℝ) c₀ → lo' ≤ z →
        ∃ C ∈ A :: rest, (C.lo : ℝ) / 2 ^ p ≤ z ∧ z ≤ (C.hi : ℝ) / 2 ^ p) →
      -1 ≤ lo' → lo' ≤ hi' → (A.lo : ℝ) / 2 ^ p ≤ lo' → lo' ≤ (A.hi : ℝ) / 2 ^ p →
      (∀ Z, (A :: rest).getLast? = some Z →
        (Z.lo : ℝ) / 2 ^ p ≤ hi' ∧ hi' ≤ (Z.hi : ℝ) / 2 ^ p) →
      (sumBands p sl twoPi one dl zlo zhi S1 S2 (A :: rest)).2 = true →
      Mem p (sumBands p sl twoPi one dl zlo zhi S1 S2 (A :: rest)).1
        (∫ z in lo'..hi', bandF n₀ n₁ n₂ c₁ c₂ z)
  | A, [], lo', _, _, _, hlh, hAlo, _, hhi, _ => by
    obtain ⟨-, hZ⟩ := hhi A rfl
    simp only [sumBands]
    exact clusterOv_mem h2π n₀ n₁ n₂ c₁ c₂ hlh hAlo hZ
  | A, B :: rest, lo', hcls, hbp, hlo', hlh, hAlo, hAhi, hhi, h => by
    have h' := h
    simp only [sumBands, Bool.and_eq_true] at h' ⊢
    obtain ⟨⟨hx, -⟩, hr⟩ := h'
    obtain ⟨hB1, hB2⟩ := sumBands_chain B rest hr
    obtain ⟨hm1, hm2, hzA, hzB, -⟩ := bandOv_ok hx
    have h2p := twoPow_cast_pos p
    have hab : (A.hi : ℝ) / 2 ^ p < (B.lo : ℝ) / 2 ^ p :=
      div_lt_div_of_pos_right (by exact_mod_cast (by omega : A.hi < B.lo)) h2p
    -- the band ends below `hi'`: `hi'` lies in the last hull, which is above `B.lo`
    have hZ := List.getLast?_eq_some_getLast (List.cons_ne_nil B rest)
    have hZmem := List.mem_of_getLast? hZ
    obtain ⟨hZlo, -⟩ := hhi _ (by rw [List.getLast?_cons_cons]; exact hZ)
    have hbhi : (B.lo : ℝ) / 2 ^ p ≤ hi' :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hB1 _ hZmem) h2p.le) hZlo
    -- no breakpoint inside the band: every hull lies on one side of it
    have hnb : ∀ z, IsBreak n₀ n₁ n₂ c₁ c₂ z →
        z ∉ Ioo ((A.hi : ℝ) / 2 ^ p) ((B.lo : ℝ) / 2 ^ p) := by
      intro z hz hzI
      obtain ⟨C, hC, hCl, hCh⟩ :=
        hbp z hz ⟨by linarith [hzI.1], by linarith [hzI.2, hhi']⟩ (by linarith [hzI.1])
      rcases List.mem_cons.1 hC with rfl | hC
      · linarith [hzI.1]
      · have := div_le_div_of_nonneg_right
          (by exact_mod_cast hB1 C hC : (B.lo : ℝ) ≤ C.lo) h2p.le
        linarith [hzI.2]
    have hband := bandOv_sound h0 h1 h2 hh1 hh2 hc0 hc1 hc2 h2π hone hdl hzlo hzhi hS1 hS2
      (hcls A (by simp)) (hcls B (by simp)) hnb hx
    have hin := clusterOv_mem h2π n₀ n₁ n₂ c₁ c₂ hAhi hAlo le_rfl
    have hBB : (B.lo : ℝ) / 2 ^ p ≤ (B.hi : ℝ) / 2 ^ p :=
      div_le_div_of_nonneg_right (by exact_mod_cast hB2 B (by simp)) h2p.le
    have hrest := sumBands_aux h0 h1 h2 hh1 hh2 hc0 hc1 hc2 h2π hone hdl hzlo hzhi hS1 hS2 hhi'
      B rest
      ((B.lo : ℝ) / 2 ^ p) (fun C hC => hcls C (List.mem_cons_of_mem _ hC))
      (fun z hz hzI hBz => by
        obtain ⟨C, hC, hCl, hCh⟩ := hbp z hz hzI (by linarith)
        rcases List.mem_cons.1 hC with rfl | hC
        · exact absurd hCh (by linarith)
        · exact ⟨C, hC, hCl, hCh⟩)
      (by linarith) hbhi le_rfl hBB
      (fun Z' hZ' => hhi Z' (by rw [List.getLast?_cons_cons]; exact hZ')) hr
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii_bandF _ _ _ _ _ _ _)
        (ii_bandF _ _ _ _ _ _ _) (a := lo') (b := (A.hi : ℝ) / 2 ^ p) (c := hi'),
      ← intervalIntegral.integral_add_adjacent_intervals (ii_bandF _ _ _ _ _ _ _)
        (ii_bandF _ _ _ _ _ _ _) (a := (A.hi : ℝ) / 2 ^ p) (b := (B.lo : ℝ) / 2 ^ p) (c := hi')]
    convert mem_add (mem_add hband hin) hrest using 1
    ring

/-- **The band sum is sound.** With the two sides good, every cluster good, every breakpoint height in
`[−1, c₀]` inside some hull, and `lo' ≤ hi'` lying in the first and last hulls (`−1 ≤ lo'`, `hi' ≤ c₀`),
the bit of `sumBands` certifies that its value encloses `∫_{lo'}^{hi'} ov(β₁(z), β₂(z), δ) dz`. -/
theorem sumBands_sound {p sl : ℕ} {n₀ n₁ n₂ : E 3} (h0 : ‖n₀‖ = 1) (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1)
    (hh1 : ⟪n₀, n₁⟫ ∈ Ioo (-1 : ℝ) 1) (hh2 : ⟪n₀, n₂⟫ ∈ Ioo (-1 : ℝ) 1)
    {c₀ c₁ c₂ : ℝ} (hc0 : c₀ ∈ Icc (-1 : ℝ) 1) (hc1 : c₁ ∈ Ioo (-1 : ℝ) 1)
    (hc2 : c₂ ∈ Ioo (-1 : ℝ) 1)
    {twoPi one dl : DI} (h2π : Mem p twoPi (2 * π)) (hone : Mem p one 1)
    (hdl : Mem p dl (arccos (cosDelta n₀ n₁ n₂)))
    {zlo zhi : Int} (hzlo : -1 ≤ (zlo : ℝ) / 2 ^ p) (hzhi : (zhi : ℝ) / 2 ^ p ≤ c₀)
    {S1 S2 : Side} (hS1 : SideGood p n₀ n₁ c₀ c₁ 2 3 S1) (hS2 : SideGood p n₀ n₂ c₀ c₂ 4 5 S2)
    {cls : List Cl} (hne : cls ≠ []) (hcls : ∀ C ∈ cls, ClGood p n₀ n₁ n₂ c₀ c₁ c₂ C)
    (hbp : ∀ z, IsBreak n₀ n₁ n₂ c₁ c₂ z → z ∈ Icc (-1 : ℝ) c₀ →
      ∃ C ∈ cls, (C.lo : ℝ) / 2 ^ p ≤ z ∧ z ≤ (C.hi : ℝ) / 2 ^ p)
    {lo' hi' : ℝ} (hlo' : -1 ≤ lo') (hhi' : hi' ≤ c₀) (hlh : lo' ≤ hi')
    (hlo : ∀ A, cls.head? = some A → (A.lo : ℝ) / 2 ^ p ≤ lo' ∧ lo' ≤ (A.hi : ℝ) / 2 ^ p)
    (hhi : ∀ Z, cls.getLast? = some Z → (Z.lo : ℝ) / 2 ^ p ≤ hi' ∧ hi' ≤ (Z.hi : ℝ) / 2 ^ p)
    (h : (sumBands p sl twoPi one dl zlo zhi S1 S2 cls).2 = true) :
    Mem p (sumBands p sl twoPi one dl zlo zhi S1 S2 cls).1
      (∫ z in lo'..hi', bandF n₀ n₁ n₂ c₁ c₂ z) := by
  obtain ⟨A, rest, rfl⟩ : ∃ A rest, cls = A :: rest := by
    cases cls with
    | nil => exact absurd rfl hne
    | cons A rest => exact ⟨A, rest, rfl⟩
  obtain ⟨hAlo, hAhi⟩ := hlo A rfl
  exact sumBands_aux h0 h1 h2 hh1 hh2 hc0 hc1 hc2 h2π hone hdl hzlo hzhi hS1 hS2 hhi' A rest lo'
    hcls
    (fun z hz hzI _ => hbp z hz hzI) hlo' hlh hAlo hAhi hhi h

end Sausage.Small.K4Lat
