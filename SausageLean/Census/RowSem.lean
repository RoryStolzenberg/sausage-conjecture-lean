import SausageLean.Census.RowGlue
import SausageLean.Census.ChkCoreSound
import SausageLean.Census.NormKernel
import SausageLean.Small.DPRowData
import SausageLean.Small.DPRowBar
import SausageLean.Simplex.Bracket

/-!
# Soundness of the census row check: `rowSemChk` ⟹ `lem:dp-sound`'s hypotheses on the census class

For a census row literal `R` (`Census/RowChk.lean`) with `rowSemChk R = true`, `censusRowData R` is
the `DPData` of `lem:dp-sound` for the kernel `φ = Kern_μ` of `prop:norm-kernel` (c) on the class
`censusClass` of `lem:norm-classes`, and it is `Valid` once the floors (the thresholds
`C̄[m_i + a_i].hi` at the nodes) are valid on the class. With the certificate's walk
(`dpCheckBar`) this gives `target / 2⁴⁰ ≤ ∫ φ(α_E) dω` for every code of the class
(`census_row_bound`), and with `prop:norm-kernel` (c) the list form
`(1 + 5·10⁻⁵) T₅ ≤ ∫ w_Q dω` (`census_list_bound`).

The kernel of every census row is a `KernParams` with `R ∈ {1, 2}` rungs and `τ = 1`; the plain
kernel `w_{L₁}` of `lem:norm-classes` is the case `R = 1`, `μ₁ = 0`, `L₀ = L₁`.
-/

open MeasureTheory Set Real
open scoped RealInnerProductSpace
open Sausage.Cert Sausage.Cert.DI Sausage.Census.Chk Sausage.Small.DP

noncomputable section

namespace Sausage.Census.RowChk

namespace CRow

variable (R : CRow)

/-! ### The real data -/

/-- `h = π/J`. -/
def h : ℝ := π / R.J

/-- `x_i = m_i h` (junk off the range). -/
def x (i : ℕ) : ℝ := ((R.nodes.getD i R.J : ℕ) : ℝ) * R.h

/-- `L₁` as a real. -/
def L1 : ℝ := (R.blk.n1 : ℝ) / R.blk.d1

/-- `c₁ = L₁/2`. -/
def c1R : ℝ := (R.blk.n1 : ℝ) / ((2 * R.blk.d1 : ℕ) : ℝ)

/-- `c = L₀/2`. -/
def cR : ℝ := (R.L0n : ℝ) / ((2 * R.L0d : ℕ) : ℝ)

/-- The rung angles: `a_0 = 0`, `a_r = (r-th rung) h`. -/
def aR (r : ℕ) : ℝ := if r = 0 then 0 else ((R.rungs.getD (r - 1) 0 : ℕ) : ℝ) * R.h

/-- `μ_r` for `1 ≤ r ≤ R`, `0` otherwise. -/
def muR (r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ R.rungs.length then
    ((R.mu.getD (r - 1) (0, 1)).1 : ℝ) / ((R.mu.getD (r - 1) (0, 1)).2 : ℝ)
  else 0

/-- **The kernel parameters** of the row (`τ = 1`). -/
def kp : KernParams := ⟨R.c1R, R.cR, R.rungs.length, R.aR, R.muR, fun _ => 1⟩

/-- The class counts as a function on `Fin 3`. -/
def cntF : Fin 3 → ℕ := ![R.c0, R.c1, R.c2]

/-- The census class of the row. -/
def cls : Set (Finset (E 5)) := censusClass R.blk.toBlock R.cntF

/-- The cosine bound of the pair type of least separation. -/
def qmax : ℝ := sepCos (R.blk.rad R.ga).val (R.blk.rad R.gb).val

/-- The class separation `γ = arccos qmax`. -/
def gam : ℝ := Real.arccos R.qmax

/-- The threshold at node `i` (`0` at `i = 0`, at `i ≥ n` and where `a_i = 0`). -/
def thr (i : ℕ) : ℝ :=
  if i = 0 ∨ R.n ≤ i ∨ R.aL.getD i 0 = 0 then 0
  else ((R.Cbar.getD (R.aL.getD i 0 + R.nodes.getD i R.J) (0, 0)).2 : ℝ) / 2 ^ 40

/-- The row kernel, clamped to `t ≥ 0`. -/
def phiR (t : ℝ) : ℝ := R.kp.phi 5 (max t 0)

/-- **The `DPData` of the row.** -/
def dpData : DPData where
  k := R.k
  γ := R.gam
  θ0 := Real.arccos (tHole R.L1)
  φ := R.phiR
  n := R.n
  x := R.x
  J := R.J
  b := fun i => ((R.bL.getD i 0 : Int) : ℝ) / 2 ^ 40
  s := (R.sL : ℝ) / 2 ^ 40
  Ct := capMeasure 5
  ε := 0
  chat := fun i => if i < R.n then ((R.cL.getD i 0 : ℕ) : ℝ) * R.h else π
  D := (Finset.Icc 1 R.n).filter fun i => i = R.n ∨ R.inDL.getD i false = true
  f := R.thr
  js := R.js
  ubar0 := ((R.js : ℝ) + 2) * R.h

end CRow

/-! ### Scale helpers -/

theorem twoPow_pos48 : (0 : ℝ) < 2 ^ 48 := by positivity

/-- A literal at `2^40`, compared at `2^48` against a lower end. -/
theorem le_of_ile_lo {a : Int} {I : DI} {v : ℝ} (h : ile (a * twoPow 8) I.lo = true)
    (hI : Mem 48 I v) : (a : ℝ) / 2 ^ 40 ≤ v := by
  have h1 : ((a * twoPow 8 : Int) : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast (ile_iff _ _).1 h
  push_cast at h1
  rw [twoPow_cast] at h1
  have := hI.lo_le
  calc (a : ℝ) / 2 ^ 40 = (a : ℝ) * 2 ^ 8 / 2 ^ 48 := by
        rw [show (2 : ℝ) ^ 48 = 2 ^ 40 * 2 ^ 8 by norm_num]; field_simp
    _ ≤ (I.lo : ℝ) / 2 ^ 48 := div_le_div_of_nonneg_right h1 twoPow_pos48.le
    _ ≤ v := this

/-- A literal at `2^40`, compared at `2^48` against an upper end. -/
theorem le_of_ile_hi {a : Int} {I : DI} {v : ℝ} (h : ile I.hi (a * twoPow 8) = true)
    (hI : Mem 48 I v) : v ≤ (a : ℝ) / 2 ^ 40 := by
  have h1 : (I.hi : ℝ) ≤ ((a * twoPow 8 : Int) : ℝ) := by exact_mod_cast (ile_iff _ _).1 h
  push_cast at h1
  rw [twoPow_cast] at h1
  have := hI.le_hi
  calc v ≤ (I.hi : ℝ) / 2 ^ 48 := this
    _ ≤ (a : ℝ) * 2 ^ 8 / 2 ^ 48 := div_le_div_of_nonneg_right h1 twoPow_pos48.le
    _ = (a : ℝ) / 2 ^ 40 := by
        rw [show (2 : ℝ) ^ 48 = 2 ^ 40 * 2 ^ 8 by norm_num]; field_simp

theorem ilt_iff (a b : Int) : ilt a b = true ↔ a < b := by
  unfold ilt; rw [ile_iff]; omega

theorem lo_pos_of_ilt {I : DI} (h : ilt 0 I.lo = true) : 0 < I.lo := (ilt_iff _ _).1 h

theorem optB_eq_true {α : Type} {o : Option α} {f : α → Bool} (h : optB o f = true) :
    ∃ v, o = some v ∧ f v = true := by
  unfold optB at h
  cases o with
  | none => simp at h
  | some v => exact ⟨v, rfl, h⟩

theorem allIdxB_sound {f : ℕ → Bool} {n : ℕ} (h : allIdxB f n = true) : ∀ i < n, f i = true := by
  intro i hi
  unfold allIdxB at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.2 hi)

theorem sortedLtB_adj : ∀ (l : List ℕ), sortedLtB l = true →
    ∀ i (hi : i + 1 < l.length), l[i] < l[i + 1]
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: t, h, i, hi => by
    simp only [sortedLtB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases i with _ | i
    · simpa using h.1
    · have := sortedLtB_adj (b :: t) h.2 i (by simp at hi ⊢; omega)
      simpa using this

namespace CRow

variable {R : CRow}

/-! ### Reading the gate -/

theorem parts (h : R.rowSemChk = true) :
    R.shapeOk = true ∧ R.kernParamOk = true ∧ R.gammaOk = true ∧ R.x0Ok = true ∧
    R.tOk = true ∧ R.thetaOk = true ∧ (∀ i < R.n, R.bandCheckAt i = true) ∧
    R.deltaOk = true ∧ R.startOk = true ∧ R.sOk = true ∧ R.chargeOk = true ∧
    targetBase ≤ R.target - R.charge := by
  unfold rowSemChk headOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩, h11⟩, h12⟩, h7⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, allIdxB_sound h7, h8, h9, h10, h11, (ile_iff _ _).1 h12⟩

structure Shape (R : CRow) : Prop where
  n_pos : 1 ≤ R.n
  len : R.nodes.length = R.n + 1
  adj : ∀ i, i < R.n → R.nodes.getD i R.J < R.nodes.getD (i + 1) R.J
  last : R.nodes.getD R.n R.J = R.J
  J4 : R.J % 4 = 0
  J_ge : 4 ≤ R.J
  Cbar_len : R.Cbar.length = R.J + 1
  bL_len : R.bL.length = R.n
  aL_len : R.aL.length = R.n
  cL_len : R.cL.length = R.n
  inDL_len : R.inDL.length = R.n
  gL_len : R.gL.length = R.n + 1
  k_pos : 1 ≤ R.k
  qth_le : R.qth ≤ R.J
  lastInD : R.lastInD = true

theorem shape_of (h : R.shapeOk = true) : R.Shape := by
  unfold shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hs⟩, hl⟩, h4⟩, hJ⟩, hC⟩, hb⟩, ha⟩, hc⟩, hd⟩, hg⟩, hk⟩, hq⟩, hD⟩ := h
  have hlen : R.nodes.length = R.n + 1 := by
    unfold n
    rcases hnl : R.nodes with _ | ⟨a, t⟩
    · rw [hnl] at hl; simp at hl
    · simp
  refine ⟨hn, hlen, ?_, ?_, h4, hJ, hC, hb, ha, hc, hd, hg, hk, hq, hD⟩
  · intro i hi
    have := sortedLtB_adj R.nodes hs i (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact this
  · rw [List.getLast?_eq_getElem?] at hl
    rw [List.getD_eq_getElem?_getD, show R.n = R.nodes.length - 1 by omega, hl]
    rfl

variable (hS : R.Shape)
include hS

theorem nodes_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.n) :
    R.nodes.getD i R.J ≤ R.nodes.getD j R.J := by
  induction j with
  | zero => have : i = 0 := by omega
            rw [this]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (hS.adj j (by omega)).le

theorem nodes_le_J {i : ℕ} (hi : i ≤ R.n) : R.nodes.getD i R.J ≤ R.J := by
  have := nodes_mono hS hi le_rfl
  rwa [hS.last] at this

theorem nodes_some {i : ℕ} (hi : i ≤ R.n) : R.nodes[i]? = some (R.nodes.getD i R.J) := by
  rw [List.getD_eq_getElem _ _ (by rw [hS.len]; omega), List.getElem?_eq_getElem]

theorem J_pos : 0 < R.J := by have := hS.J_ge; omega

theorem h_pos : 0 < R.h := div_pos Real.pi_pos (by exact_mod_cast J_pos hS)

theorem J_mul_h : (R.J : ℝ) * R.h = π := by
  unfold h; field_simp [(by exact_mod_cast (J_pos hS).ne' : (R.J : ℝ) ≠ 0)]

theorem grid_le_pi {q : ℕ} (hq : q ≤ R.J) : (q : ℝ) * R.h ≤ π := by
  rw [← J_mul_h hS]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (h_pos hS).le

omit hS in
theorem grid_eq (q : ℕ) : (q : ℝ) * π / R.J = q * R.h := by unfold h; ring

theorem x_nonneg (i : ℕ) : 0 ≤ R.x i := by
  unfold x; exact mul_nonneg (Nat.cast_nonneg _) (h_pos hS).le

theorem x_le_pi {i : ℕ} (hi : i ≤ R.n) : R.x i ≤ π := grid_le_pi hS (nodes_le_J hS hi)

theorem x_n : R.x R.n = π := by unfold x; rw [hS.last, J_mul_h hS]

theorem x_mono {i : ℕ} (hi : i < R.n) : R.x i < R.x (i + 1) := by
  unfold x
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hS.adj i hi) (h_pos hS)

theorem x_le_x {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R.n) : R.x i ≤ R.x j := by
  unfold x
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nodes_mono hS hij hj) (h_pos hS).le

/-- The quarter and the half grid points. -/
theorem quarter : ((R.J / 4 : ℕ) : ℝ) * R.h = π / 4 := by
  rw [← J_mul_h hS]
  have h4 : ((R.J / 4 : ℕ) : ℝ) = R.J / 4 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hS.J4)
  rw [h4]; ring

theorem half : ((R.J / 2 : ℕ) : ℝ) * R.h = π / 2 := by
  rw [← J_mul_h hS]
  have h2 : ((R.J / 2 : ℕ) : ℝ) = R.J / 2 := by
    rw [eq_div_iff (by norm_num)]
    have h4 := hS.J4
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by omega : R.J % 2 = 0))
  rw [h2]; ring

/-- Grid comparisons with `π/4` and `π/2`. -/
theorem grid_le_quarter_iff (q : ℕ) : (q : ℝ) * R.h ≤ π / 4 ↔ 4 * q ≤ R.J := by
  rw [← quarter hS, mul_le_mul_iff_of_pos_right (h_pos hS), Nat.cast_le]
  have := hS.J4; omega

theorem grid_lt_half_iff (q : ℕ) : (q : ℝ) * R.h < π / 2 ↔ 2 * q < R.J := by
  rw [← half hS, mul_lt_mul_iff_of_pos_right (h_pos hS), Nat.cast_lt]
  have := hS.J4; omega

theorem mem_sc (q : ℕ) :
    Mem PK (R.scAt q).1 (Real.sin ((q : ℝ) * R.h)) ∧
      Mem PK (R.scAt q).2 (Real.cos ((q : ℝ) * R.h)) := by
  have hX := mem_gridXc PK (J_pos hS) q
  rw [grid_eq] at hX
  exact Fast.mem_sinCosTab hX 2

end CRow


theorem le_of_ile_mem {p : Nat} {I J : DI} {u v : ℝ} (h : ile I.hi J.lo = true) (hI : Mem p I u)
    (hJ : Mem p J v) : u ≤ v := by
  have h1 : (I.hi : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast (ile_iff _ _).1 h
  have := div_le_div_of_nonneg_right h1 (twoPow_cast_pos p).le
  linarith [hI.le_hi, hJ.lo_le]

theorem lt_of_ilt_mem {p : Nat} {I J : DI} {u v : ℝ} (h : ilt I.hi J.lo = true) (hI : Mem p I u)
    (hJ : Mem p J v) : u < v := by
  have h1 : (I.hi : ℝ) < (J.lo : ℝ) := by exact_mod_cast (ilt_iff _ _).1 h
  have := div_lt_div_of_pos_right h1 (twoPow_cast_pos p)
  linarith [hI.le_hi, hJ.lo_le]

theorem getLastD_eq_getD {l : List ℕ} (_h : l ≠ []) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

namespace CRow

variable {R : CRow}

/-! ### The kernel parameters -/

/-- The unpacked `kernParamOk`. -/
structure KP (R : CRow) : Prop where
  len : R.rungs.length = 1 ∨ R.rungs.length = 2
  mu_len : R.mu.length = R.rungs.length
  d1 : 1 ≤ R.blk.d1
  d2 : 1 ≤ R.blk.d2
  d3 : 1 ≤ R.blk.d3
  L0d : 1 ≤ R.L0d
  L1_ge : 2 * (R.blk.d1 : Int) ≤ R.blk.n1
  L1_le : R.blk.n1 * R.L0d ≤ R.L0n * R.blk.d1
  L0_sq : R.L0n * R.L0n ≤ 8 * (R.L0d : Int) * R.L0d
  sorted : sortedLtB (0 :: R.rungs) = true
  aR_lt : 2 * R.rungs.getLastD 0 < R.J
  ath : ile (mul PK R.cI (R.scAt (R.rungs.getLastD 0)).2).hi (R.scAt (R.rungs.getLastD 0)).1.lo = true
  sec : R.secOk = true
  den : ∀ m ∈ R.mu, 1 ≤ m.2
  mus : (match R.mu with
    | [m1] => ile 0 m1.1
    | [m1, m2] => ile (m2.1 * m1.2) (m1.1 * m2.2) && ile 0 m2.1
    | _ => false) = true

theorem kp_of (h : R.kernParamOk = true) : R.KP := by
  unfold kernParamOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, (ile_iff _ _).1 h7, (ile_iff _ _).1 h8, (ile_iff _ _).1 h9, h10,
    h11, h12, h13, ?_, h15⟩
  rw [List.all_eq_true] at h14
  intro m hm
  simpa using h14 m hm

theorem L0d_pos' (hK : R.KP) : (0 : ℝ) < ((2 * R.L0d : ℕ) : ℝ) := by
  have := hK.L0d; positivity

theorem d1_pos' (hK : R.KP) : (0 : ℝ) < ((2 * R.blk.d1 : ℕ) : ℝ) := by
  have := hK.d1; positivity

theorem mem_cI (hK : R.KP) : Mem PK R.cI R.cR := by
  unfold cI cR; exact mem_ofRat PK R.L0n (by have := hK.L0d; omega)

theorem mem_c1I (hK : R.KP) : Mem PK R.c1I R.c1R := by
  unfold c1I c1R; exact mem_ofRat PK R.blk.n1 (by have := hK.d1; omega)

theorem one_le_c1R (hK : R.KP) : 1 ≤ R.c1R := by
  unfold c1R
  rw [le_div_iff₀ (d1_pos' hK)]
  have := hK.L1_ge
  push_cast
  have h' : ((2 * (R.blk.d1 : Int) : Int) : ℝ) ≤ (R.blk.n1 : ℝ) := by exact_mod_cast this
  push_cast at h'
  linarith

theorem c1R_le_cR (hK : R.KP) : R.c1R ≤ R.cR := by
  unfold c1R cR
  rw [div_le_div_iff₀ (d1_pos' hK) (L0d_pos' hK)]
  have h' : ((R.blk.n1 * R.L0d : Int) : ℝ) ≤ ((R.L0n * R.blk.d1 : Int) : ℝ) := by
    exact_mod_cast hK.L1_le
  push_cast at h' ⊢
  nlinarith

theorem cR_pos (hK : R.KP) : 0 < R.cR := lt_of_lt_of_le one_pos ((one_le_c1R hK).trans (c1R_le_cR hK))

theorem cR_le (hK : R.KP) : R.cR ≤ Real.sqrt 2 := by
  apply Real.le_sqrt_of_sq_le
  unfold cR
  have hd := L0d_pos' hK
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h' : ((R.L0n * R.L0n : Int) : ℝ) ≤ ((8 * (R.L0d : Int) * R.L0d : Int) : ℝ) := by
    exact_mod_cast hK.L0_sq
  push_cast at h' ⊢
  nlinarith

theorem mu_cases (hK : R.KP) :
    (R.rungs.length = 1 ∧ ∃ m1, R.mu = [m1] ∧ 0 ≤ m1.1) ∨
      (R.rungs.length = 2 ∧ ∃ m1 m2, R.mu = [m1, m2] ∧ m2.1 * m1.2 ≤ m1.1 * m2.2 ∧ 0 ≤ m2.1) := by
  have hm := hK.mus
  have hl := hK.mu_len
  rcases hmu : R.mu with _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, t⟩⟩⟩ <;> rw [hmu] at hm hl <;>
    simp only [Bool.and_eq_true, ile_iff, List.length_cons, List.length_nil] at hm hl
  · exact absurd hm (by simp)
  · left; exact ⟨by omega, m1, rfl, hm⟩
  · right; exact ⟨by omega, m1, m2, rfl, hm.1, hm.2⟩
  · exact absurd hm (by simp)

/-- `a_r = ((0 :: rungs)[r]) h`. -/
theorem aR_eq (r : ℕ) : R.aR r = (((0 :: R.rungs).getD r 0 : ℕ) : ℝ) * R.h := by
  unfold aR
  rcases r with _ | r
  · simp
  · simp

variable (hS : R.Shape)
include hS

theorem kpValid (hK : R.KP) : R.kp.Valid := by
  have hh := h_pos hS
  have hlen := hK.len
  have hadj := sortedLtB_adj _ hK.sorted
  refine ⟨one_le_c1R hK, c1R_le_cR hK, cR_le hK, by simp [kp, aR], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [kp] at hr ⊢
    rw [aR_eq, aR_eq]
    apply mul_lt_mul_of_pos_right _ hh
    have := hadj r (by simp; omega)
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    exact_mod_cast this
  · simp only [kp]
    rw [aR_eq]
    have hq := hK.aR_lt
    rw [getLastD_eq_getD (by rcases hlen with h | h <;> intro he <;> simp [he] at h)] at hq
    have : (0 :: R.rungs).getD R.rungs.length 0 = R.rungs.getD (R.rungs.length - 1) 0 := by
      rcases hlen with h | h <;> rw [h] <;> simp
    rw [this]
    exact (grid_lt_half_iff hS _).2 hq
  · simp only [kp]
    have hne : R.rungs ≠ [] := by rcases hlen with h | h <;> intro he <;> simp [he] at h
    have hq := hK.ath
    rw [getLastD_eq_getD hne] at hq
    have e : R.aR R.rungs.length = ((R.rungs.getD (R.rungs.length - 1) 0 : ℕ) : ℝ) * R.h := by
      rw [aR_eq]; rcases hlen with h | h <;> rw [h] <;> simp
    rw [e]
    have hsc := mem_sc hS (R.rungs.getD (R.rungs.length - 1) 0)
    exact le_of_ile_mem hq (mem_mul (mem_cI hK) hsc.2) hsc.1
  · intro r hr
    simp only [kp, KernParams.rungs, Finset.mem_Icc] at hr ⊢
    rcases mu_cases hK with ⟨hl, m1, hm, h0⟩ | ⟨hl, m1, m2, hm, h12, h0⟩
    · have hr1 : r = 1 := by omega
      subst hr1
      have hd := hK.den m1 (by simp [hm])
      simp only [muR, hl, hm]
      norm_num
      exact div_nonneg (by exact_mod_cast h0) (by positivity)
    · have hd1 := hK.den m1 (by simp [hm])
      have hd2 := hK.den m2 (by simp [hm])
      rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
      · simp only [muR, hl, hm]
        norm_num
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast h12
      · simp only [muR, hl, hm]
        norm_num
        exact div_nonneg (by exact_mod_cast h0) (by positivity)
  · simp [kp, muR]
  · intro r _
    simp [kp]

end CRow


/-! ### The kernel and its enclosures -/

theorem cscCap_quarter {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ π / 4) : cscCap x = Real.sqrt 2 := by
  unfold cscCap
  split_ifs with hs
  · rfl
  · have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hsin : 0 < Real.sin x := lt_of_le_of_ne hsin0 (Ne.symm hs)
    have h1 : Real.sin x ≤ Real.sin (π / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h
    rw [Real.sin_pi_div_four] at h1
    apply min_eq_right
    rw [le_div_iff₀ hsin]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]

theorem wRad_quarter {L x : ℝ} (h0 : 0 ≤ x) (h : x ≤ π / 4) :
    wRad L x = min (L / 2 / Real.cos x) (Real.sqrt 2) := by
  have hx : x < π / 2 := by linarith [Real.pi_pos]
  simp only [wRad, hx, ite_true, cscCap_quarter h0 h, min_assoc, min_self]

theorem wRad_mid {L x : ℝ} (hx : x < π / 2) (hs : 0 < Real.sin x) :
    wRad L x = min (min (L / 2 / Real.cos x) (Real.sqrt 2)) (min (1 / Real.sin x) (Real.sqrt 2)) := by
  simp [wRad, hx, cscCap, hs.ne']

theorem mem_sqrt2I : Mem PK sqrt2I (Real.sqrt 2) := by
  have := mem_sqrtNN (Small.DP.mem_ofNat PK 2)
  unfold sqrt2I; simpa using this

theorem mem_oneI : Mem PK oneI 1 := by
  have := Small.DP.mem_ofNat PK 1
  unfold oneI; simpa using this

namespace CRow

variable {R : CRow}

theorem nu_zero : R.kp.nu = 0 := by simp [KernParams.nu, kp]

theorem phi_eq (t : ℝ) : R.kp.phi 5 t = R.kp.kern 5 t := by
  simp [KernParams.phi, nu_zero]

/-- `Kern = 1` from `π/2` on. -/
theorem kern_eq_one (hP : R.kp.Valid) {x : ℝ} (hx : π / 2 ≤ x) : R.kp.kern 5 x = 1 := by
  apply le_antisymm
  · have := KernParams.kern_le_phiL (P := R.kp) 5 x
    rwa [wRad_of_half_pi_le hx, one_pow] at this
  · unfold KernParams.kern
    rw [Finset.le_fold_min]
    refine ⟨by rw [wRad_of_half_pi_le hx, one_pow], fun r hr => ?_⟩
    have hK1 : 1 ≤ R.kp.Kr r x := by
      unfold KernParams.Kr
      rw [wRad_of_half_pi_le hx]
      exact le_max_left _ _
    have := one_le_pow₀ (n := 5) hK1
    linarith [hP.mu_nonneg r hr]

/-- `0 ≤ Kern ≤ √2^5` everywhere on `[0, ∞)`. -/
theorem kern_bounds (hP : R.kp.Valid) {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ R.kp.kern 5 x ∧ R.kp.kern 5 x ≤ Real.sqrt 2 ^ 5 := by
  by_cases hxπ : x ≤ π
  · exact KernParams.kern_mem hP 5 hx0 hxπ
  · push Not at hxπ
    rw [kern_eq_one hP (by linarith [Real.pi_pos])]
    refine ⟨zero_le_one, ?_⟩
    exact one_le_pow₀ Real.one_lt_sqrt_two.le

variable (hS : R.Shape)
include hS

theorem mem_wRadI {cc : DI} {ccv : ℝ} (hcc : Mem PK cc ccv) {q : ℕ} (h2q : 2 * q < R.J)
    (hC : 0 < (R.scAt q).2.lo) (hS4 : 4 * q ≤ R.J ∨ 0 < (R.scAt q).1.lo) :
    Mem PK (R.wRadI cc q (R.scAt q).1 (R.scAt q).2) (wRad (2 * ccv) ((q : ℝ) * R.h)) := by
  have hsc := mem_sc hS q
  have hx0 : 0 ≤ (q : ℝ) * R.h := mul_nonneg (Nat.cast_nonneg _) (h_pos hS).le
  have hxh : (q : ℝ) * R.h < π / 2 := (grid_lt_half_iff hS q).2 h2q
  have e2 : 2 * ccv / 2 = ccv := by ring
  have hd := mem_divPos hC hcc hsc.2
  unfold wRadI
  split_ifs with h4
  · rw [wRad_quarter hx0 ((grid_le_quarter_iff hS q).2 h4), e2]
    exact mem_minI hd mem_sqrt2I
  · have hSpos : 0 < (R.scAt q).1.lo := by rcases hS4 with h | h; exact absurd h h4; exact h
    have hsin := hsc.1.pos_of_lo_pos hSpos
    rw [wRad_mid hxh hsin, e2]
    have h1 := mem_divPos hSpos mem_oneI hsc.1
    exact mem_minI (mem_minI hd mem_sqrt2I) (mem_minI h1 mem_sqrt2I)

omit hS in
theorem mem_muI (hK : R.KP) {r : ℕ} (hr : r < R.rungs.length) : Mem PK (R.muI r) (R.muR (r + 1)) := by
  have hl := hK.mu_len
  have hr' : r < R.mu.length := by omega
  unfold muI muR
  rw [List.getElem?_eq_getElem hr', if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hr']
  exact mem_ofRat PK _ (by have := hK.den _ (List.getElem_mem hr'); omega)

omit hS in
theorem mem_secI0 : Mem PK (R.secI 0) (1 / Real.cos (R.aR 0)) := by
  have e1 : R.secI 0 = oneI := by simp [secI]
  have e2 : R.aR 0 = 0 := by simp [aR]
  rw [e1, e2, Real.cos_zero, div_one]
  exact mem_oneI

theorem mem_secI1 (hK : R.KP) (h2 : R.rungs.length = 2) :
    Mem PK (R.secI 1) (1 / Real.cos (R.aR 1)) := by
  have hsec := hK.sec
  unfold secOk at hsec
  rw [h2] at hsec
  simp only [decide_eq_true_eq, Bool.false_or, show (2 : ℕ) ≠ 1 by norm_num, decide_false] at hsec
  have hpos := lo_pos_of_ilt hsec
  have hsc := mem_sc hS (R.rungs.getD 0 0)
  simp only [secI, show (1 : ℕ) ≠ 0 by norm_num, ite_false, aR, Nat.sub_self]
  exact mem_divPos hpos mem_oneI hsc.2

omit hS in
theorem mem_pow5 {I : DI} {x : ℝ} (h : Mem PK I x) : Mem PK (pow5 I) (x ^ 5) := by
  have h2 := mem_mul h h
  have h5 := mem_mul (mem_mul h2 h2) h
  unfold pow5
  convert h5 using 1
  ring

omit hS in
theorem mem_cap5P (p : Nat) {C : DI} {t : ℝ} (hC : Mem p C (Real.cos t)) :
    Mem p (cap5P p C) (capMeasure 5 t) := by
  rw [Small.DP.capMeasure_five]
  have h3 : Mem p ⟨3 * C.lo, 3 * C.hi⟩ (3 * Real.cos t) := by
    unfold Mem at hC ⊢
    have h2p : (0 : ℝ) < 2 ^ p := by positivity
    push_cast
    constructor
    · rw [mul_div_assoc]; linarith [hC.1]
    · rw [mul_div_assoc]; linarith [hC.2]
  have := mem_divNat (p := p) (n := 4) (by norm_num)
    (mem_add (mem_sub (Small.DP.mem_ofNat p 2) h3) (mem_mul hC (mem_mul hC hC)))
  unfold cap5P
  push_cast at this
  convert this using 2
  ring

/-- **`Kern` from the two radii**, enclosed by `kernOf`. -/
theorem mem_kernOf (hK : R.KP) {pL p2 : DI} {x : ℝ} (hL : Mem PK pL (wRad (2 * R.cR) x))
    (h2 : Mem PK p2 (wRad (2 * R.c1R) x)) : Mem PK (R.kernOf pL p2) (R.kp.kern 5 x) := by
  have hmono : Monotone (fun a : ℝ => a ^ 5) := (Odd.strictMono_pow (by decide)).monotone
  have eK : ∀ s : ℝ, (max (wRad (2 * R.c1R) x) (min s (wRad (2 * R.cR) x))) ^ 5 =
      max (wRad (2 * R.c1R) x ^ 5) (min (s ^ 5) (wRad (2 * R.cR) x ^ 5)) := fun s => by
    rw [hmono.map_max, hmono.map_min]
  have hL5 := mem_pow5 hL
  have h25 := mem_pow5 h2
  have hf1 := mem_add (mem_maxI h25 (mem_minI (mem_pow5 (mem_secI0 (R := R))) hL5))
    (mem_muI hK (r := 0) (by rcases hK.len with h | h <;> omega))
  rw [← eK] at hf1
  have hv1 := mem_minI hL5 hf1
  simp only [kernOf]
  unfold KernParams.kern
  rcases hK.len with hl | hl
  · rw [if_pos hl]
    have hset : R.kp.rungs = {1} := by
      simp only [KernParams.rungs, kp, hl]; rfl
    rw [hset, Finset.fold_singleton, min_comm]
    exact hv1
  · rw [if_neg (by omega)]
    have hset : R.kp.rungs = {1, 2} := by
      simp only [KernParams.rungs, kp, hl]; decide
    rw [hset, Finset.fold_insert (by simp), Finset.fold_singleton]
    have hf2 := mem_add (mem_maxI h25 (mem_minI (mem_pow5 (mem_secI1 hS hK hl)) hL5))
      (mem_muI hK (r := 1) (by omega))
    rw [← eK] at hf2
    have e : ∀ a b c : ℝ, min (min a b) c = min b (min c a) := by
      intro a b c; rw [min_comm a b, min_assoc, min_comm a c]
    have := mem_minI hv1 hf2
    rw [e] at this
    exact this

/-- **`Kern` at a grid point**, enclosed by `kernI`. -/
theorem mem_kernI (hK : R.KP) {q : ℕ} (hok : R.kernOk q = true) :
    Mem PK (R.kernI q) (R.kp.kern 5 ((q : ℝ) * R.h)) := by
  have hP := kpValid hS hK
  unfold kernOk at hok
  by_cases hJq : R.J ≤ 2 * q
  · have hx : π / 2 ≤ (q : ℝ) * R.h := by
      by_contra hlt; push Not at hlt
      exact absurd ((grid_lt_half_iff hS q).1 hlt) (by omega)
    rw [kern_eq_one hP hx]
    simp only [kernI, if_pos hJq]
    exact mem_oneI
  · simp only [decide_eq_true_eq, hJq, decide_false, Bool.false_or, Bool.and_eq_true,
      Bool.or_eq_true] at hok
    obtain ⟨hC, h4⟩ := hok
    have hCpos := lo_pos_of_ilt hC
    have h4' : 4 * q ≤ R.J ∨ 0 < (R.scAt q).1.lo := by
      rcases h4 with h | h
      · exact Or.inl h
      · exact Or.inr (lo_pos_of_ilt h)
    have h2q : 2 * q < R.J := by omega
    have hL := mem_wRadI hS (mem_cI hK) h2q hCpos h4'
    have h2 := mem_wRadI hS (mem_c1I hK) h2q hCpos h4'
    simp only [kernI, if_neg hJq]
    exact mem_kernOf hS hK hL h2

end CRow


namespace CRow

variable {R : CRow}

/-! ### The class separation -/

theorem rad_ok (hK : R.KP) (a : ℕ) : (R.blk.rad a).ok :=
  BlockLit.rad_ok R.blk (by have := hK.d2; omega) (by have := hK.d3; omega) a

theorem mem_qI (hK : R.KP) {a b : ℕ} (hg : R.qGuard a b = true) :
    Mem PK (R.qI a b) (sepCos (R.blk.rad a).val (R.blk.rad b).val) :=
  mem_sepCosI PK (mem_radI PK (rad_ok hK a)) (mem_radI PK (rad_ok hK b)) hg

theorem sepCos_comm (r r' : ℝ) : sepCos r r' = sepCos r' r := by unfold sepCos; ring

theorem present_iff {a b : ℕ} : R.present a b = true ↔
    a ≤ b ∧ b ≤ 2 ∧ 1 ≤ R.cnt a ∧ 1 ≤ R.cnt b ∧ (a ≠ b ∨ 2 ≤ R.cnt a) := by
  unfold present
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

structure GammaFacts (R : CRow) : Prop where
  q_gt : -1 < R.qmax
  q_lt : R.qmax < 1
  le_q : ∀ a b, R.present a b = true → sepCos (R.blk.rad a).val (R.blk.rad b).val ≤ R.qmax
  guard : R.qGuard R.ga R.gb = true
  pres : R.present R.ga R.gb = true

theorem gamma_of (hK : R.KP) (hG : R.gammaOk = true) : R.GammaFacts := by
  unfold gammaOk at hG
  simp only [Bool.and_eq_true] at hG
  obtain ⟨⟨⟨hp, hg⟩, hq⟩, hall⟩ := hG
  have hQ := mem_qI hK hg
  obtain ⟨h1, h2⟩ := qOk_bounds hQ hq
  refine ⟨h1, h2, fun a b hab => ?_, hg, hp⟩
  obtain ⟨hab', hb2, -⟩ := present_iff.1 hab
  rw [List.all_eq_true] at hall
  have := hall a (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at this
  have h := this b (List.mem_range.2 (by omega))
  simp only [hab, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨hgab, hle⟩
  · exact le_rfl
  · exact le_of_ile_mem hle (mem_qI hK hgab) hQ

theorem cntF_eq (a : Fin 3) : R.cntF a = R.cnt a.val := by
  fin_cases a <;> simp [cntF, cnt]

/-- **The census class is separated at the class separation `γ`.** -/
theorem separated_of_class (hK : R.KP) (hGF : R.GammaFacts) {Ecode : Finset (E 5)}
    (hE : Ecode ∈ R.cls) : Separated Ecode R.gam := by
  classical
  obtain ⟨hunit, τ, hcnt, hpair, -⟩ := hE
  intro η hη η' hη' hne
  have hin := hpair η hη η' hη' hne
  rw [← BlockLit.rad_val, ← BlockLit.rad_val] at hin
  set s := τ η
  set t := τ η'
  have hcs : 1 ≤ R.cnt s.val := by
    rw [← cntF_eq, ← hcnt s]
    exact Finset.card_pos.2 ⟨η, by simp [hη, s]⟩
  have hct : 1 ≤ R.cnt t.val := by
    rw [← cntF_eq, ← hcnt t]
    exact Finset.card_pos.2 ⟨η', by simp [hη', t]⟩
  have hst2 : s = t → 2 ≤ R.cnt s.val := by
    intro hst
    rw [← cntF_eq, ← hcnt s]
    have h2 : ({η, η'} : Finset (E 5)) ⊆ Ecode.filter fun e => τ e = s := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp [hη, s]
      · simp [hη', hst, t]
    have := Finset.card_le_card h2
    rwa [Finset.card_pair hne] at this
  have hq : ⟪η, η'⟫ ≤ R.qmax := by
    rcases le_total s.val t.val with hle | hle
    · refine hin.trans (hGF.le_q _ _ (present_iff.2 ⟨hle, by omega, hcs, hct, ?_⟩))
      by_cases h : s.val = t.val
      · exact Or.inr (hst2 (Fin.ext h))
      · exact Or.inl h
    · rw [sepCos_comm] at hin
      refine hin.trans (hGF.le_q _ _ (present_iff.2 ⟨hle, by omega, hct, hcs, ?_⟩))
      by_cases h : t.val = s.val
      · have := hst2 (Fin.ext h).symm
        rw [show t = s from Fin.ext h] at *
        exact Or.inr this
      · exact Or.inl h
  unfold gam InnerProductGeometry.angle
  rw [hunit η hη, hunit η' hη', mul_one, div_one]
  exact Real.arccos_le_arccos hq

theorem gam_pos (hGF : R.GammaFacts) : 0 < R.gam := Real.arccos_pos.2 hGF.q_lt

theorem gam_lt (hGF : R.GammaFacts) : R.gam < π := Real.arccos_lt_pi.2 hGF.q_gt

end CRow


namespace CRow

variable (R : CRow)

/-! ### Per-band accessors -/

/-- The node `m_i`. -/
def m (i : ℕ) : ℕ := R.nodes.getD i R.J
/-- `b_i`. -/
def bi (i : ℕ) : Int := R.bL.getD i 0
/-- `a_i`. -/
def ai (i : ℕ) : ℕ := R.aL.getD i 0
/-- `c_i`. -/
def ci (i : ℕ) : ℕ := R.cL.getD i 0
/-- `[i ∈ 𝒟]`. -/
def di (i : ℕ) : Bool := R.inDL.getD i false
/-- `g_i`. -/
def gi (i : ℕ) : Int := R.gL.getD i 0
/-- `C̄[q]`. -/
def cb (q : ℕ) : Int × Int := R.Cbar.getD q (0, 0)

/-- **The grid table encloses `C₅`** (from the family check). -/
def CbarOk : Prop :=
  ∀ (q : ℕ) (g : Int × Int), R.Cbar[q]? = some g → Mem 40 ⟨g.1, g.2⟩ (capMeasure 5 ((q : ℝ) * R.h))

variable {R}

theorem some_of_lt {α : Type} {l : List α} {i : ℕ} {d : α} (h : i < l.length) :
    l[i]? = some (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ h, List.getElem?_eq_getElem h]

variable (hS : R.Shape)
include hS

theorem cb_some {q : ℕ} (hq : q ≤ R.J) : R.Cbar[q]? = some (R.cb q) :=
  some_of_lt (by rw [hS.Cbar_len]; omega)

theorem mem_cb (hC : R.CbarOk) {q : ℕ} (hq : q ≤ R.J) :
    Mem 40 ⟨(R.cb q).1, (R.cb q).2⟩ (capMeasure 5 ((q : ℝ) * R.h)) := by
  unfold CbarOk at hC; exact hC q _ (cb_some hS hq)

/-- The band check, unpacked. -/
theorem band_unpack {i : ℕ} (hi : i < R.n) (h : R.bandCheckAt i = true) :
    R.bandOk (R.m i) (R.m (i + 1)) (R.bi i) = true ∧ R.ai i + R.m i ≤ R.J ∧
    (R.ai i = 0 ∨ (0 ≤ (R.cb (R.ai i + R.m i)).2 ∧ (R.cb (R.ai i + R.m i)).2 ≤ twoPow 40)) ∧
    (R.J ≤ R.ci i + R.m i ∨
      (R.m i + R.ci i ≤ R.J ∧ (R.k : Int) * (R.cb (R.m i)).2 < twoPow 40 ∧
        (R.k : Int) * (R.cb (R.m i)).2 ≤ (R.cb (R.m i + R.ci i)).1) ∨
      (R.belowTheta (R.m i) = true ∧ R.J ≤ R.ci i + R.qth)) ∧
    (i = 0 ∨ R.di i = true ∨ (R.k : Int) * (R.cb (R.m i)).2 < twoPow 40 ∨
      R.belowTheta (R.m i) = true) ∧
    (if i = 0 then R.gOk (min (R.m i + R.js + 2) (R.J / 2)) 2 (R.gi i) = true
      else if R.J ≤ 2 * R.m i then R.gOk (R.m i) 1 (R.gi i) = true
      else R.gOk (min (R.m i + R.ci i) (R.J / 2)) 1 (R.gi i) = true) := by
  unfold bandCheckAt at h
  simp only [bget_eq] at h
  rw [nodes_some hS hi.le, nodes_some hS (by omega : i + 1 ≤ R.n),
    some_of_lt (d := 0) (by rw [hS.bL_len]; exact hi), some_of_lt (d := 0) (by rw [hS.aL_len]; exact hi),
    some_of_lt (d := 0) (by rw [hS.cL_len]; exact hi),
    some_of_lt (d := false) (by rw [hS.inDL_len]; exact hi),
    some_of_lt (d := 0) (by rw [hS.gL_len]; omega)] at h
  simp only [optB] at h
  rw [cb_some hS (nodes_le_J hS hi.le)] at h
  simp only [optB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, haJ⟩, hthr⟩, hc⟩, hD⟩, hg⟩ := h
  refine ⟨hb, haJ, ?_, ?_, ?_, ?_⟩
  · rcases hthr with h0 | h1
    · exact Or.inl h0
    · right
      rw [cb_some hS haJ] at h1
      simp only [optB, Bool.and_eq_true, ile_iff] at h1
      exact h1
  · rcases hc with (h1 | ⟨⟨h2, h3⟩, h4⟩) | ⟨h5, h6⟩
    · exact Or.inl h1
    · right; left
      rw [cb_some hS (by omega)] at h4
      simp only [optB, ile_iff] at h4
      exact ⟨h2, (ilt_iff _ _).1 h3, h4⟩
    · exact Or.inr (Or.inr ⟨h5, h6⟩)
  · rcases hD with ((h1 | h2) | h3) | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ((ilt_iff _ _).1 h3)))
    · exact Or.inr (Or.inr (Or.inr h4))
  · simpa [m, ci, gi] using hg

end CRow


theorem tHole_mem' {L : ℝ} (hL : 2 ≤ L) : 0 ≤ tHole L ∧ tHole L ≤ 1 := by
  unfold tHole
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3' : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by linarith
  constructor
  · apply div_nonneg _ (by linarith)
    rw [sub_nonneg, le_div_iff₀ hpos]; linarith
  · rw [div_le_one (by linarith)]
    have : 2 / Real.sqrt 3 ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    linarith

namespace CRow

variable {R : CRow}

/-! ### The hole, the start, `x₀` -/

theorem two_le_L1 (hK : R.KP) : 2 ≤ R.L1 := by
  have := one_le_c1R hK
  unfold c1R at this; unfold L1
  have hd : (0 : ℝ) < R.blk.d1 := by have := hK.d1; positivity
  rw [le_div_iff₀ (d1_pos' hK)] at this
  rw [le_div_iff₀ hd]
  push_cast at this
  linarith

theorem mem_tI (hK : R.KP) (ht : R.tOk = true) : Mem PK R.tI (tHole R.L1) := by
  unfold tOk at ht
  simp only [Bool.and_eq_true] at ht
  have h3 := lo_pos_of_ilt ht.1
  have hL := lo_pos_of_ilt ht.2
  unfold tI tHole L1
  have := mem_divPos hL (mem_sub (mem_divPos h3 (Small.DP.mem_ofNat PK 2)
    (mem_sqrtNN (Small.DP.mem_ofNat PK 3))) (Small.DP.mem_ofNat PK 1))
    (mem_ofRat PK R.blk.n1 (by have := hK.d1; omega))
  push_cast at this
  exact this

variable (hS : R.Shape)
include hS

theorem theta_le (hK : R.KP) (ht : R.tOk = true) (hth : R.thetaOk = true) :
    (R.qth : ℝ) * R.h ≤ Real.arccos (tHole R.L1) := by
  have htI := mem_tI hK ht
  have hsc := mem_sc hS R.qth
  unfold thetaOk at hth
  have hle := le_of_ile_mem hth htI hsc.2
  have hb := tHole_mem' (two_le_L1 hK)
  have hq0 : 0 ≤ (R.qth : ℝ) * R.h := mul_nonneg (Nat.cast_nonneg _) (h_pos hS).le
  by_contra hlt; push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (grid_le_pi hS hS.qth_le) hlt
  rw [Real.cos_arccos (by linarith [hb.1]) hb.2] at this
  linarith

theorem below_lt (hK : R.KP) (ht : R.tOk = true) {q : ℕ} (hq : q ≤ R.J)
    (hb : R.belowTheta q = true) : (q : ℝ) * R.h < Real.arccos (tHole R.L1) := by
  have htI := mem_tI hK ht
  have hsc := mem_sc hS q
  unfold belowTheta at hb
  have hlt := lt_of_ilt_mem hb htI hsc.2
  have hbd := tHole_mem' (two_le_L1 hK)
  by_contra hle; push Not at hle
  have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (grid_le_pi hS hq) hle
  rw [Real.cos_arccos (by linarith [hbd.1]) hbd.2] at this
  linarith

theorem x0_facts (hK : R.KP) (hGF : R.GammaFacts) (hx : R.x0Ok = true) :
    1 ≤ R.m 0 ∧ 4 * R.m 0 ≤ R.J ∧ R.x 0 ≤ R.gam / 2 ∧
      (R.k : ℝ) * capMeasure 5 (R.gam / 2) < 1 := by
  unfold x0Ok at hx
  rw [nodes_some hS (Nat.zero_le _)] at hx
  simp only [optB, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨h1, h4⟩, hcos⟩, hsmall⟩ := hx
  have hQ := mem_qI hK hGF.guard
  have hcH := mem_cosHalfI PK hQ hGF.q_gt.le hGF.q_lt.le
  rw [← qmax, ← gam] at hcH
  refine ⟨h1, h4, ?_, ?_⟩
  · have hsc := mem_sc hS (R.nodes.getD 0 R.J)
    have hle := le_of_ile_mem hcos hcH hsc.2
    have hg0 := (gam_pos hGF).le
    have hgπ := gam_lt hGF
    unfold x
    by_contra hlt; push Not at hlt
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith)
      (grid_le_pi hS (nodes_le_J hS (Nat.zero_le _))) hlt
    linarith
  · have hm := mem_mul (Small.DP.mem_ofNat PK R.k) (mem_cap5Encl PK hcH)
    have h1' : ((mul PK (ofInt PK R.k) (cap5Encl PK (cosHalfI PK (R.qI R.ga R.gb)))).hi : ℝ) <
        ((twoPow PK : Int) : ℝ) := by exact_mod_cast (ilt_iff _ _).1 hsmall
    rw [twoPow_cast] at h1'
    have := hm.le_hi
    have h2 := div_lt_div_of_pos_right h1' (twoPow_cast_pos PK)
    rw [div_self (twoPow_cast_pos PK).ne'] at h2
    linarith

end CRow


namespace CRow

variable {R : CRow}

theorem x_eq_m (i : ℕ) : R.x i = (R.m i : ℝ) * R.h := rfl

theorem phiR_eq {t : ℝ} (ht : 0 ≤ t) : R.phiR t = R.kp.kern 5 t := by
  unfold phiR; rw [max_eq_left ht, phi_eq]

variable (hS : R.Shape)
include hS

theorem grid_min (a b : ℕ) : ((min a b : ℕ) : ℝ) * R.h = min ((a : ℝ) * R.h) ((b : ℝ) * R.h) := by
  rw [Nat.cast_min, min_mul_of_nonneg _ _ (h_pos hS).le]

theorem grid_max (a b : ℕ) : ((max a b : ℕ) : ℝ) * R.h = max ((a : ℝ) * R.h) ((b : ℝ) * R.h) := by
  rw [Nat.cast_max, max_mul_of_nonneg _ _ (h_pos hS).le]

/-- **`b_i ≤ φ` on band `i`** (`rem:kern-bands`). -/
theorem b_le (hK : R.KP) {i : ℕ} (hi : i < R.n)
    (hb : R.bandOk (R.m i) (R.m (i + 1)) (R.bi i) = true) {t : ℝ}
    (ht : t ∈ Icc (R.x i) (R.x (i + 1))) : (R.bi i : ℝ) / 2 ^ 40 ≤ R.phiR t := by
  have hP := kpValid hS hK
  have hh := h_pos hS
  have ht0 : 0 ≤ t := (x_nonneg hS i).trans ht.1
  have htπ : t ≤ π := ht.2.trans (x_le_pi hS (by omega))
  rw [phiR_eq ht0]
  have hmi1 : R.m (i + 1) ≤ R.J := nodes_le_J hS (by omega)
  have hmi : R.m i < R.m (i + 1) := hS.adj i hi
  unfold bandOk at hb
  by_cases hJ : R.J ≤ 2 * R.m i
  · rw [if_pos hJ] at hb
    have hx : π / 2 ≤ t := by
      refine le_trans ?_ ht.1
      rw [x_eq_m]; by_contra hlt; push Not at hlt
      exact absurd ((grid_lt_half_iff hS _).1 hlt) (by omega)
    rw [kern_eq_one hP hx]
    have := Small.DP.div_le_div_int ((ile_iff _ _).1 hb)
    rw [show Small.DP.PP = 40 from rfl, twoPow_cast, div_self (by positivity)] at this
    exact this
  · rw [if_neg hJ] at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hb
    obtain ⟨h1, h2⟩ := hb
    by_cases hc : 4 * R.m i < R.J ∧ t ≤ π / 4
    · rcases h1 with h1 | ⟨⟨hok1, hok2⟩, hle⟩
      · exact absurd hc.1 h1
      have hA := mem_kernI hS hK hok1
      have hB := mem_kernI hS hK hok2
      have hbv := le_of_ile_lo hle (mem_minI hA hB)
      have hband := KernParams.phi_band_lower hP 5 (A := (R.m i : ℝ) * R.h)
        (B := ((min (R.m (i + 1)) (R.J / 4) : ℕ) : ℝ) * R.h) (t := t)
        (mul_nonneg (Nat.cast_nonneg _) hh.le) ht.1
        (by rw [grid_min hS, quarter hS]; exact le_min ht.2 hc.2)
        (grid_le_pi hS (by omega))
        (Or.inl (by rw [grid_min hS, quarter hS]; exact min_le_right _ _))
      rw [nu_zero, phi_eq] at hband
      simp only [ite_self, sub_zero] at hband
      exact hbv.trans hband
    · have hJ4 := hS.J4
      have hlt4 : ∀ q : ℕ, (q : ℝ) * R.h < π / 4 → 4 * q < R.J := by
        intro q hq
        by_contra h4; push Not at h4
        have : ((R.J / 4 : ℕ) : ℝ) * R.h ≤ (q : ℝ) * R.h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : R.J / 4 ≤ q)) hh.le
        rw [quarter hS] at this
        linarith
      have hq : π / 4 ≤ t := by
        by_contra hlt; push Not at hlt
        exact hc ⟨hlt4 _ (lt_of_le_of_lt ht.1 hlt), hlt.le⟩
      have h4i1 : R.J < 4 * R.m (i + 1) := by
        by_contra h4; push Not at h4
        have hx1 := (grid_le_quarter_iff hS _).2 h4
        refine hc ⟨by omega, ?_⟩
        exact ht.2.trans hx1
      rcases h2 with h2 | ⟨⟨hok1, hok2⟩, hle⟩
      · exact absurd h4i1 h2
      have hA := mem_kernI hS hK hok1
      have hB := mem_kernI hS hK hok2
      have hbv := le_of_ile_lo hle (mem_minI hA hB)
      have hA' : ((max (R.m i) (R.J / 4) : ℕ) : ℝ) * R.h ≤ t := by
        rw [grid_max hS, quarter hS]; exact max_le ht.1 hq
      by_cases htB : t ≤ ((min (R.m (i + 1)) (R.J / 2) : ℕ) : ℝ) * R.h
      · have hband := KernParams.phi_band_lower hP 5 (A := ((max (R.m i) (R.J / 4) : ℕ) : ℝ) * R.h)
          (B := ((min (R.m (i + 1)) (R.J / 2) : ℕ) : ℝ) * R.h) (t := t)
          (mul_nonneg (Nat.cast_nonneg _) hh.le) hA' htB (grid_le_pi hS (by omega))
          (Or.inr (by rw [grid_max hS, quarter hS]; exact le_max_right _ _))
        rw [nu_zero, phi_eq] at hband
        simp only [ite_self, sub_zero] at hband
        exact hbv.trans hband
      · push Not at htB
        rw [grid_min hS, half hS] at htB
        have hx1 : (R.m (i + 1) : ℝ) * R.h ≥ t := ht.2
        have hπ2 : π / 2 < t := by
          rcases min_choice ((R.m (i + 1) : ℝ) * R.h) (π / 2) with h | h <;> rw [h] at htB
          · linarith
          · exact htB
        have hB2 : ((min (R.m (i + 1)) (R.J / 2) : ℕ) : ℝ) * R.h = π / 2 := by
          rw [grid_min hS, half hS]
          exact min_eq_right (by linarith)
        rw [kern_eq_one hP hπ2.le]
        rw [hB2, kern_eq_one hP le_rfl] at hbv
        exact hbv.trans (min_le_right _ _)

end CRow


theorem sqrt2_pow5_le : Real.sqrt 2 ^ 5 ≤ 8 := by
  have h1 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h0 := Real.sqrt_nonneg 2
  calc Real.sqrt 2 ^ 5 ≤ (3 / 2) ^ 5 := pow_le_pow_left₀ h0 h1 5
    _ ≤ 8 := by norm_num

namespace CRow

variable {R : CRow}

/-! ### The segment `s` -/

/-- The panel point `t_j = j x₀/4096` (with `x₀ = m₀ h`). -/
def tpt (R : CRow) (m0 j : ℕ) : ℝ := ((m0 * j : ℕ) : ℝ) * π / ((4096 * R.J : ℕ) : ℝ)

theorem measurable_phiR : Measurable R.phiR :=
  (KernParams.measurable_phi 5).comp (measurable_id.max measurable_const)

variable (hS : R.Shape)
include hS

theorem tpt_nonneg (m0 j : ℕ) : 0 ≤ R.tpt m0 j := by
  unfold tpt; have := J_pos hS; positivity

theorem tpt_le (m0 : ℕ) {j : ℕ} (hj : j ≤ 4096) : R.tpt m0 j ≤ (m0 : ℝ) * R.h := by
  unfold tpt h
  have hJ : (0 : ℝ) < R.J := by exact_mod_cast J_pos hS
  have hJ' : (0 : ℝ) < ((4096 * R.J : ℕ) : ℝ) := by
    exact_mod_cast (by have := J_pos hS; omega : 0 < 4096 * R.J)
  rw [div_le_iff₀ hJ']
  push_cast
  have : (m0 : ℝ) * j ≤ m0 * 4096 := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
  have hπ := Real.pi_pos
  calc (m0 : ℝ) * j * π ≤ m0 * 4096 * π := mul_le_mul_of_nonneg_right this hπ.le
    _ = m0 * (π / R.J) * (4096 * R.J) := by field_simp

theorem tpt_mono (m0 : ℕ) {j l : ℕ} (hjl : j ≤ l) : R.tpt m0 j ≤ R.tpt m0 l := by
  unfold tpt
  have := J_pos hS
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left m0 hjl) Real.pi_pos.le

theorem mem_tptP (p m0 j : ℕ) : Mem p (gridXc p (4096 * R.J) (m0 * j)) (R.tpt m0 j) :=
  mem_gridXc p (J := 4096 * R.J) (by have := J_pos hS; omega) (m0 * j)

theorem mem_scP (m0 j : ℕ) :
    Mem PR (R.scP m0 j).1 (Real.sin (R.tpt m0 j)) ∧ Mem PR (R.scP m0 j).2 (Real.cos (R.tpt m0 j)) :=
  Fast.mem_sinCosTab (mem_tptP hS PR m0 j) 2

omit hS in
theorem tpt_succ (m0 j : ℕ) : R.tpt m0 (j + 1) = R.tpt m0 j + R.tpt m0 1 := by
  unfold tpt
  push_cast
  ring

omit hS in
theorem mem_rot {a v : DI × DI} {u w : ℝ} (ha : Mem PR a.1 (Real.sin u) ∧ Mem PR a.2 (Real.cos u))
    (hv : Mem PR v.1 (Real.sin w) ∧ Mem PR v.2 (Real.cos w)) :
    Mem PR (rot a v).1 (Real.sin (u + w)) ∧ Mem PR (rot a v).2 (Real.cos (u + w)) := by
  rw [Real.sin_add, Real.cos_add]
  exact ⟨mem_add (mem_mul ha.1 hv.2) (mem_mul ha.2 hv.1),
    mem_sub (mem_mul ha.2 hv.2) (mem_mul ha.1 hv.1)⟩

omit hS in
theorem mem_halve16 {C : DI} {x : ℝ} (h : Mem PR C x) : Mem PK (halve C 16) x :=
  Small.DP.mem_halve_scale (p := PK) (k := 16) h

/-- **`Kern` at a panel point**, enclosed by `kernC`. -/
theorem mem_kernC (hK : R.KP) {C : DI} {t : ℝ} (ht0 : 0 ≤ t) (ht4 : t ≤ π / 4)
    (hC : Mem PR C (Real.cos t)) (hpos : 0 < (halve C 16).lo) :
    Mem PK (R.kernC C) (R.kp.kern 5 t) := by
  have hC' := mem_halve16 hC
  have e2 : ∀ c : ℝ, 2 * c / 2 = c := fun c => by ring
  have hL : Mem PK (minI (divPos PK R.cI (halve C 16)) sqrt2I) (wRad (2 * R.cR) t) := by
    rw [wRad_quarter ht0 ht4, e2]
    exact mem_minI (mem_divPos hpos (mem_cI hK) hC') mem_sqrt2I
  have h2 : Mem PK (minI (divPos PK R.c1I (halve C 16)) sqrt2I) (wRad (2 * R.c1R) t) := by
    rw [wRad_quarter ht0 ht4, e2]
    exact mem_minI (mem_divPos hpos (mem_c1I hK) hC') mem_sqrt2I
  exact mem_kernOf hS hK hL h2

/-- The panel term. -/
def pterm (R : CRow) (m0 l : ℕ) : ℝ :=
  min (R.kp.kern 5 (R.tpt m0 l)) (R.kp.kern 5 (R.tpt m0 (l + 1))) *
    (capMeasure 5 (R.tpt m0 (l + 1)) - capMeasure 5 (R.tpt m0 l))

theorem panelWalk_mem (hK : R.KP) {m0 : ℕ} (hm0 : 4 * m0 ≤ R.J) :
    ∀ (fuel j : ℕ) (sc : DI × DI) (k c5 acc : DI) (S : ℝ) (tot : DI), j + fuel ≤ 4096 →
      R.panelWalk m0 fuel sc k c5 acc = some tot →
      (Mem PR sc.1 (Real.sin (R.tpt m0 j)) ∧ Mem PR sc.2 (Real.cos (R.tpt m0 j))) →
      Mem PK k (R.kp.kern 5 (R.tpt m0 j)) → Mem PR c5 (capMeasure 5 (R.tpt m0 j)) →
      Mem PK acc S → Mem PK tot (S + ∑ l ∈ Finset.range fuel, R.pterm m0 (j + l)) := by
  have hx4 : (m0 : ℝ) * R.h ≤ π / 4 := (grid_le_quarter_iff hS m0).2 hm0
  intro fuel
  induction fuel with
  | zero =>
    intro j sc k c5 acc S tot _ hw _ _ _ hacc
    simp only [panelWalk] at hw
    obtain rfl := Option.some.inj hw
    simpa using hacc
  | succ fuel ih =>
    intro j sc k c5 acc S tot hj hw hsc hk hc5 hacc
    simp only [panelWalk] at hw
    split_ifs at hw with hc
    have hcpos := lo_pos_of_ilt hc
    have hsc' := mem_rot hsc (mem_scP hS m0 1)
    rw [← tpt_succ] at hsc'
    have ht4 : R.tpt m0 (j + 1) ≤ π / 4 := (tpt_le hS m0 (by omega)).trans hx4
    have hn1 := mem_kernC hS hK (tpt_nonneg hS m0 (j + 1)) ht4 hsc'.2 hcpos
    have hn2 := mem_cap5P PR hsc'.2
    have hterm := mem_mul (mem_minI hk hn1) (mem_halve16 (mem_sub hn2 hc5))
    have := ih (j + 1) _ _ _ _ _ tot (by omega) hw hsc' hn1 hn2 (mem_add hacc hterm)
    rw [Finset.sum_range_succ']
    have hs : ∑ l ∈ Finset.range fuel, R.pterm m0 (j + (l + 1)) =
        ∑ l ∈ Finset.range fuel, R.pterm m0 (j + 1 + l) :=
      Finset.sum_congr rfl fun l _ => by rw [show j + (l + 1) = j + 1 + l by omega]
    rw [hs, Nat.add_zero]
    convert this using 1
    unfold pterm
    ring

theorem segChunk_mem (hK : R.KP) {m0 B w : ℕ} (hm0 : 4 * m0 ≤ R.J) (hB : w * B + B ≤ 4096)
    {acc tot : DI} {S : ℝ} (hc : R.segChunk m0 B w acc = some tot) (hacc : Mem PK acc S) :
    Mem PK tot (S + ∑ l ∈ Finset.range B, R.pterm m0 (w * B + l)) := by
  have hx4 : (m0 : ℝ) * R.h ≤ π / 4 := (grid_le_quarter_iff hS m0).2 hm0
  unfold segChunk at hc
  split_ifs at hc with hg
  have hsc := mem_scP hS m0 (w * B)
  have ht4 : R.tpt m0 (w * B) ≤ π / 4 := (tpt_le hS m0 (by omega)).trans hx4
  exact panelWalk_mem hS hK hm0 B (w * B) _ _ _ acc S tot hB hc hsc
    (mem_kernC hS hK (tpt_nonneg hS m0 _) ht4 hsc.2 (lo_pos_of_ilt hg)) (mem_cap5P PR hsc.2) hacc

theorem segGo_mem (hK : R.KP) {m0 B : ℕ} (hm0 : 4 * m0 ≤ R.J) :
    ∀ (cnt w : ℕ) (acc tot : DI) (S : ℝ), (w + cnt) * B ≤ 4096 →
      R.segGo m0 B cnt w acc = some tot → Mem PK acc S →
      Mem PK tot (S + ∑ l ∈ Finset.range (cnt * B), R.pterm m0 (w * B + l)) := by
  intro cnt
  induction cnt with
  | zero =>
    intro w acc tot S _ hg hacc
    simp only [segGo] at hg
    obtain rfl := Option.some.inj hg
    simpa using hacc
  | succ cnt ih =>
    intro w acc tot S hle hg hacc
    simp only [segGo] at hg
    obtain ⟨a, ha, hg'⟩ := Option.bind_eq_some_iff.1 hg
    have hA := segChunk_mem hS hK hm0 (by nlinarith) ha hacc
    have := ih (w + 1) a tot _ (by nlinarith) hg' hA
    rw [show (cnt + 1) * B = B + cnt * B by ring, Finset.sum_range_add, ← add_assoc]
    convert this using 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show w * B + (B + l) = (w + 1) * B + l by ring]

/-- **`s ≤ k ∫_0^{x₀} φ dC₅`** (`rem:dp-x0`). -/
theorem s_le (hK : R.KP) (hm0 : 4 * R.m 0 ≤ R.J) (hs : R.sOk = true) :
    (R.sL : ℝ) / 2 ^ 40 ≤ R.k * ∫ t in (0 : ℝ)..R.x 0, R.phiR t * capDensity 5 t := by
  have hP := kpValid hS hK
  have hx4 : (R.m 0 : ℝ) * R.h ≤ π / 4 := (grid_le_quarter_iff hS _).2 hm0
  unfold sOk at hs
  rw [nodes_some hS (Nat.zero_le _)] at hs
  obtain ⟨m0', hm0', hw⟩ := optB_eq_true hs
  obtain rfl := Option.some.inj hm0'
  obtain ⟨tot, htot, hle⟩ := optB_eq_true hw
  have hacc : Mem PK (⟨0, 0⟩ : DI) 0 := by unfold Mem; simp
  have hT := segGo_mem hS hK hm0 8 0 _ tot 0 (by norm_num) htot hacc
  simp only [zero_add, zero_mul, show 8 * 512 = 4096 by norm_num] at hT
  have hkT := mem_mul (Small.DP.mem_ofNat PK R.k) hT
  have h1 := le_of_ile_lo hle hkT
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  -- the lower sum is below the integral (`lem:simplex-rec`'s bracket, applied to `φ/8`)
  have hx4096 : R.tpt (R.m 0) 4096 = R.x 0 := by
    unfold tpt x h
    have hJ : (R.J : ℝ) ≠ 0 := by exact_mod_cast (J_pos hS).ne'
    push_cast
    field_simp
    rfl
  have hb := Simplex.integral_bracket (n := 5) (Φ := fun t => R.phiR t / 8)
    (measurable_phiR.div_const 8) (fun t => by
      have hm := kern_bounds hP (x := max t 0) (le_max_right _ _)
      have h8 := sqrt2_pow5_le
      show |R.phiR t / 8| ≤ 1
      unfold phiR
      rw [phi_eq, abs_le]
      constructor <;> linarith)
    (x := R.tpt (R.m 0)) 4096 (by simp [tpt]) (fun l _ => tpt_mono hS _ (by omega))
    ((tpt_le hS _ le_rfl).trans (grid_le_pi hS (nodes_le_J hS (Nat.zero_le _))))
    (l := fun l => min (R.kp.kern 5 (R.tpt (R.m 0) l)) (R.kp.kern 5 (R.tpt (R.m 0) (l + 1))) / 8)
    (u := fun _ => 1) ?_ ?_
  · rw [hx4096] at hb
    have e : ∫ y in (0 : ℝ)..R.x 0, R.phiR y / 8 * capDensity 5 y =
        (∫ y in (0 : ℝ)..R.x 0, R.phiR y * capDensity 5 y) / 8 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun y _ => ?_
      ring
    rw [e] at hb
    have hsum : ∑ l ∈ Finset.range 4096, R.pterm (R.m 0) l =
        8 * ∑ l ∈ Finset.range 4096,
          min (R.kp.kern 5 (R.tpt (R.m 0) l)) (R.kp.kern 5 (R.tpt (R.m 0) (l + 1))) / 8 *
            (capMeasure 5 (R.tpt (R.m 0) (l + 1)) - capMeasure 5 (R.tpt (R.m 0) l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold pterm; ring
    rw [hsum]
    linarith [hb.1]
  · intro l hl y hy
    have hy0 : 0 ≤ y := (tpt_nonneg hS _ _).trans hy.1.le
    have hB4 : R.tpt (R.m 0) (l + 1) ≤ π / 4 := (tpt_le hS _ (by omega)).trans hx4
    have hband := KernParams.phi_band_lower hP 5 (tpt_nonneg hS _ l) hy.1.le hy.2.le
      (by linarith [Real.pi_pos]) (Or.inl hB4)
    rw [nu_zero] at hband
    simp only [ite_self, sub_zero] at hband
    show _ / 8 ≤ R.phiR y / 8
    unfold phiR
    rw [max_eq_left hy0]
    linarith
  · intro l _ y _
    have hm := kern_bounds hP (x := max y 0) (le_max_right _ _)
    have h8 := sqrt2_pow5_le
    show R.phiR y / 8 ≤ 1
    unfold phiR
    rw [phi_eq]
    linarith

end CRow


theorem capDensity_five (t : ℝ) : capDensity 5 t = 3 / 4 * Real.sin t ^ 3 := by
  unfold capDensity
  rw [Small.DP.Z_five]
  ring

/-- `sup_{[a, b]} C₅′ ≤ C₅′(a)` on `[π/2, π]`, where `sin` decreases. -/
theorem sSup_capDensity_le_left {a b : ℝ} (ha : π / 2 ≤ a) (hab : a ≤ b) (hbπ : b ≤ π) :
    sSup (capDensity 5 '' Icc a b) ≤ capDensity 5 a := by
  refine csSup_le ⟨capDensity 5 a, a, ⟨le_rfl, hab⟩, rfl⟩ fun y hy => ?_
  obtain ⟨t, ⟨hat, htb⟩, rfl⟩ := hy
  rw [capDensity_five, capDensity_five]
  have hs : Real.sin t ≤ Real.sin a := by
    rw [← Real.sin_pi_sub, ← Real.sin_pi_sub a]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
  have hs0 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
  have := pow_le_pow_left₀ hs0 hs 3
  linarith

theorem mem_clampLo {p : Nat} {I : DI} {v : ℝ} (h : Mem p I v) (hv : 0 ≤ v) :
    Mem p ⟨max I.lo 0, I.hi⟩ v := by
  unfold Mem at h ⊢
  refine ⟨?_, h.2⟩
  rcases le_total I.lo 0 with hl | hl
  · simp only [max_eq_right hl, Int.cast_zero, zero_div]; exact hv
  · simp only [max_eq_left hl]; exact h.1

namespace CRow

variable {R : CRow}
variable (hS : R.Shape)
include hS

theorem gOk_sound {top mult : ℕ} {g : Int} (hg : R.gOk top mult g = true) (htop : top ≤ R.J) :
    (mult : ℝ) * R.h * capDensity 5 ((top : ℝ) * R.h) ≤ (g : ℝ) / 2 ^ 40 := by
  have hsc := (mem_sc hS top).1
  have hs0 : 0 ≤ Real.sin ((top : ℝ) * R.h) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg _) (h_pos hS).le)
      (grid_le_pi hS htop)
  have hm := mem_mul (mem_mul (mem_ofRat PK (3 * mult : ℤ) (den := 4) (by norm_num))
    (mem_divNat (p := PK) (J_pos hS) (mem_piI PK))) (DI.mem_pow (mem_clampLo hsc hs0) 3)
  unfold gOk at hg
  have := le_of_ile_hi hg hm
  rw [capDensity_five]
  push_cast at this
  rw [show π / (R.J : ℝ) = R.h from rfl] at this
  linarith

end CRow


namespace CRow

variable {R : CRow}
variable (hS : R.Shape)
include hS

theorem start_facts (hC : R.CbarOk) (hst : R.startOk = true) :
    R.m 0 + R.js + 2 ≤ R.J ∧
    capMeasure 5 (((R.m 0 + R.js : ℕ) : ℝ) * R.h) ≤ R.k * capMeasure 5 (R.x 0) ∧
    R.k * capMeasure 5 (R.x 0) ≤ capMeasure 5 (((R.m 0 + R.js + 2 : ℕ) : ℝ) * R.h) := by
  unfold startOk at hst
  rw [nodes_some hS (Nat.zero_le _)] at hst
  simp only [optB, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨hJ, hst⟩ := hst
  have hm0J := nodes_le_J hS (Nat.zero_le R.n)
  rw [cb_some hS hm0J, cb_some hS (by omega : R.nodes.getD 0 R.J + R.js ≤ R.J),
    cb_some hS hJ] at hst
  simp only [optB, Bool.and_eq_true, ile_iff] at hst
  obtain ⟨hjs, hub⟩ := hst
  have hm0 := mem_cb hS hC hm0J
  have hmj := mem_cb hS hC (by omega : R.nodes.getD 0 R.J + R.js ≤ R.J)
  have hmj2 := mem_cb hS hC hJ
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  refine ⟨hJ, ?_, ?_⟩
  · calc capMeasure 5 _ ≤ _ := hmj.le_hi
      _ ≤ (((R.k : Int) * (R.cb (R.m 0)).1 : Int) : ℝ) / 2 ^ Small.DP.PP := Small.DP.div_le_div_int hjs
      _ = R.k * (((R.cb (R.m 0)).1 : ℝ) / 2 ^ 40) := by push_cast; rw [show Small.DP.PP = 40 from rfl]; ring
      _ ≤ R.k * capMeasure 5 (R.x 0) := mul_le_mul_of_nonneg_left hm0.lo_le hk0
  · calc (R.k : ℝ) * capMeasure 5 (R.x 0) ≤ R.k * (((R.cb (R.m 0)).2 : ℝ) / 2 ^ 40) :=
          mul_le_mul_of_nonneg_left hm0.le_hi hk0
      _ = (((R.k : Int) * (R.cb (R.m 0)).2 : Int) : ℝ) / 2 ^ Small.DP.PP := by
          push_cast; rw [show Small.DP.PP = 40 from rfl]; ring
      _ ≤ _ := Small.DP.div_le_div_int hub
      _ ≤ _ := hmj2.lo_le

end CRow


namespace CRow

variable {R : CRow}
variable (hS : R.Shape)
include hS

theorem dp_h : R.dpData.h = R.h := rfl

theorem g0_le (hC : R.CbarOk) (hst : R.startOk = true) (hg : R.gOk (min (R.m 0 + R.js + 2) (R.J / 2)) 2 (R.gi 0) = true) :
    R.dpData.g 5 0 ≤ (R.gi 0 : ℝ) / 2 ^ 40 := by
  obtain ⟨hJ, -, -⟩ := start_facts hS hC hst
  have hh := h_pos hS
  have hsup := sSup_capDensity_le (d := 5) (a := R.x 0)
    (b := ((R.m 0 + R.js + 2 : ℕ) : ℝ) * R.h) (x_nonneg hS 0)
    (by rw [x_eq_m]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega :
      R.m 0 ≤ R.m 0 + R.js + 2)) hh.le) (grid_le_pi hS hJ)
  rw [← half hS, ← grid_min hS] at hsup
  have hgs := gOk_sound hS hg (by omega)
  have e : R.dpData.g 5 0 = 2 * R.h * sSup (capDensity 5 '' Icc (R.x 0)
      (((R.m 0 + R.js + 2 : ℕ) : ℝ) * R.h)) := by
    unfold DPData.g DPData.U DPData.h
    rw [if_pos rfl]
    show (0 : ℝ) + (((R.js : ℝ) + 2) * R.h - (R.js : ℝ) * (π / R.J)) *
      sSup (capDensity 5 '' Icc (R.x 0) (R.x 0 + ((R.js : ℝ) + 2) * R.h)) = _
    rw [show π / (R.J : ℝ) = R.h from rfl,
      show R.x 0 + ((R.js : ℝ) + 2) * R.h = ((R.m 0 + R.js + 2 : ℕ) : ℝ) * R.h by
      rw [x_eq_m]; push_cast; ring]
    ring
  rw [e]
  rw [Nat.cast_ofNat] at hgs
  calc 2 * R.h * sSup _ ≤ 2 * R.h * capDensity 5 (((min (R.m 0 + R.js + 2) (R.J / 2) : ℕ) : ℝ) * R.h) :=
        mul_le_mul_of_nonneg_left hsup (by positivity)
    _ ≤ _ := hgs

theorem gi_le {i : ℕ} (hi1 : 1 ≤ i) (hi : i < R.n)
    (hg : if R.J ≤ 2 * R.m i then R.gOk (R.m i) 1 (R.gi i) = true
      else R.gOk (min (R.m i + R.ci i) (R.J / 2)) 1 (R.gi i) = true) :
    R.dpData.g 5 i ≤ (R.gi i : ℝ) / 2 ^ 40 := by
  have hh := h_pos hS
  have hmi := nodes_le_J hS hi.le
  have e : R.dpData.g 5 i = R.h * sSup (capDensity 5 '' Icc (R.x i)
      (min π (R.x i + (R.ci i : ℝ) * R.h))) := by
    unfold DPData.g
    rw [if_neg (by omega)]
    simp only [dpData, dp_h hS, if_pos hi, zero_add]
    rfl
  rw [e]
  have hci : (0 : ℝ) ≤ (R.ci i : ℝ) * R.h := by positivity
  have hab : R.x i ≤ min π (R.x i + (R.ci i : ℝ) * R.h) :=
    le_min (x_le_pi hS hi.le) (by linarith)
  split_ifs at hg with hJ
  · have hx2 : π / 2 ≤ R.x i := by
      rw [x_eq_m]; by_contra hlt; push Not at hlt
      exact absurd ((grid_lt_half_iff hS _).1 hlt) (by omega)
    have hsup := sSup_capDensity_le_left hx2 hab (min_le_left _ _)
    have hgs := gOk_sound hS hg hmi
    rw [Nat.cast_one] at hgs
    rw [x_eq_m] at hsup ⊢
    calc R.h * sSup _ ≤ R.h * capDensity 5 ((R.m i : ℝ) * R.h) := mul_le_mul_of_nonneg_left hsup hh.le
      _ ≤ _ := by linarith
  · have hsup := sSup_capDensity_le (d := 5) (x_nonneg hS i) hab (min_le_left _ _)
    have hmin : min (min π (R.x i + (R.ci i : ℝ) * R.h)) (π / 2) =
        ((min (R.m i + R.ci i) (R.J / 2) : ℕ) : ℝ) * R.h := by
      rw [grid_min hS, half hS, x_eq_m, min_comm π, min_assoc,
        min_eq_right (by linarith [Real.pi_pos] : π / 2 ≤ π)]
      push_cast; ring_nf
    rw [hmin] at hsup
    have hgs := gOk_sound hS hg (by omega)
    rw [Nat.cast_one] at hgs
    calc R.h * sSup _ ≤ R.h * capDensity 5 (((min (R.m i + R.ci i) (R.J / 2) : ℕ) : ℝ) * R.h) :=
          mul_le_mul_of_nonneg_left hsup hh.le
      _ ≤ _ := by linarith

omit hS in
theorem tvSum_eq (bL gL : List Int) (k : ℕ) :
    tvSum bL gL k =
      ∑ i ∈ Finset.range k, |bL.getD i 0 - bL.getD (i + 1) 0| * gL.getD (i + 1) 0 := by
  induction k with
  | zero => simp [tvSum]
  | succ k ih => rw [tvSum, ih, Finset.sum_range_succ]

/-- **`Δ ≤ deltaHi / 2⁴⁰`.** -/
theorem delta_le (hδ : R.deltaOk = true) (hg0 : R.dpData.g 5 0 ≤ (R.gi 0 : ℝ) / 2 ^ 40)
    (hg : ∀ i, 1 ≤ i → i < R.n → R.dpData.g 5 i ≤ (R.gi i : ℝ) / 2 ^ 40) :
    R.dpData.Delta 5 ≤ (R.deltaHi : ℝ) / 2 ^ 40 := by
  unfold deltaOk at hδ
  rw [tvGo_eq _ _ (by rw [hS.bL_len, hS.gL_len]; omega), hS.bL_len] at hδ
  have hΔ : ((|R.bL.getD 0 0| * R.gL.getD 0 0 + tvSum R.bL R.gL (R.n - 1) : Int) : ℝ) ≤
      ((R.deltaHi * twoPow 40 : Int) : ℝ) := by exact_mod_cast (ile_iff _ _).1 hδ
  rw [tvSum_eq] at hΔ
  push_cast at hΔ
  rw [twoPow_cast] at hΔ
  have h2 : (0 : ℝ) < 2 ^ 40 := by positivity
  unfold DPData.Delta
  have hb : ∀ j, R.dpData.b j = ((R.bL.getD j 0 : Int) : ℝ) / 2 ^ 40 := fun j => rfl
  have h1 : |R.dpData.b 0| * R.dpData.g 5 0 ≤
      |((R.bL.getD 0 0 : Int) : ℝ)| / 2 ^ 40 * ((R.gi 0 : ℝ) / 2 ^ 40) := by
    rw [hb, abs_div, abs_of_pos h2]
    exact mul_le_mul_of_nonneg_left hg0 (by positivity)
  have h3 : ∑ i ∈ Finset.Ico 1 R.dpData.n, |R.dpData.b (i - 1) - R.dpData.b i| * R.dpData.g 5 i ≤
      ∑ i ∈ Finset.Ico 1 R.n, |((R.bL.getD (i - 1) 0 : Int) : ℝ) - R.bL.getD i 0| / 2 ^ 40 *
        ((R.gi i : ℝ) / 2 ^ 40) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [hb, hb, show ((R.bL.getD (i - 1) 0 : Int) : ℝ) / 2 ^ 40 - ((R.bL.getD i 0 : Int) : ℝ) / 2 ^ 40 =
      (((R.bL.getD (i - 1) 0 : Int) : ℝ) - R.bL.getD i 0) / 2 ^ 40 by ring, abs_div, abs_of_pos h2]
    exact mul_le_mul_of_nonneg_left (hg i hi.1 hi.2) (by positivity)
  have hsum : ∑ i ∈ Finset.Ico 1 R.n, |((R.bL.getD (i - 1) 0 : Int) : ℝ) - R.bL.getD i 0| / 2 ^ 40 *
      ((R.gi i : ℝ) / 2 ^ 40) =
      (∑ i ∈ Finset.range (R.n - 1), |((R.bL.getD i 0 : Int) : ℝ) - R.bL.getD (i + 1) 0| *
        (R.gL.getD (i + 1) 0 : ℝ)) / 2 ^ 40 / 2 ^ 40 := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by omega]
    unfold gi
    ring
  calc |R.dpData.b 0| * R.dpData.g 5 0 +
        ∑ i ∈ Finset.Ico 1 R.dpData.n, |R.dpData.b (i - 1) - R.dpData.b i| * R.dpData.g 5 i
      ≤ |((R.bL.getD 0 0 : Int) : ℝ)| / 2 ^ 40 * ((R.gi 0 : ℝ) / 2 ^ 40) +
        (∑ i ∈ Finset.range (R.n - 1), |((R.bL.getD i 0 : Int) : ℝ) - R.bL.getD (i + 1) 0| *
          (R.gL.getD (i + 1) 0 : ℝ)) / 2 ^ 40 / 2 ^ 40 := by
        rw [← hsum]; exact add_le_add h1 h3
    _ = (|((R.bL.getD 0 0 : Int) : ℝ)| * (R.gL.getD 0 0 : ℝ) +
        ∑ i ∈ Finset.range (R.n - 1), |((R.bL.getD i 0 : Int) : ℝ) - R.bL.getD (i + 1) 0| *
          (R.gL.getD (i + 1) 0 : ℝ)) / 2 ^ 40 / 2 ^ 40 := by unfold gi; field_simp
    _ ≤ (R.deltaHi : ℝ) * 2 ^ 40 / 2 ^ 40 / 2 ^ 40 := by gcongr
    _ = (R.deltaHi : ℝ) / 2 ^ 40 := by field_simp

end CRow


namespace CRow

variable {R : CRow}

/-- The floor hypothesis: the thresholds are valid on the class. -/
def FloorsOk (R : CRow) : Prop :=
  ∀ i, 1 ≤ i → i < R.n → R.ai i ≠ 0 → ∀ Ecode ∈ R.cls,
    ((R.cb (R.ai i + R.m i)).2 : ℝ) / 2 ^ 40 ≤ G Ecode (R.x i)

theorem thr_eq {i : ℕ} (h1 : 1 ≤ i) (hi : i < R.n) (ha : R.ai i ≠ 0) :
    R.thr i = ((R.cb (R.ai i + R.m i)).2 : ℝ) / 2 ^ 40 := by
  unfold thr
  rw [if_neg (by unfold ai at ha; omega)]
  rfl

theorem thr_zero {i : ℕ} (h : i = 0 ∨ R.n ≤ i ∨ R.ai i = 0) : R.thr i = 0 := by
  unfold thr; rw [if_pos (by unfold ai at h; exact h)]

theorem cls_card {Ecode : Finset (E 5)} (hE : Ecode ∈ R.cls) : Ecode.card = R.k := by
  rw [card_of_mem_censusClass hE]
  simp [cntF, k]

/-- **`dpData` is `Valid` on the census class**, given the floors. -/
theorem dpData_valid (h : R.rowSemChk = true) (hC : R.CbarOk) (hfl : R.FloorsOk) :
    R.dpData.Valid 5 R.cls := by
  obtain ⟨hsh, hkp, hgm, hx0, ht, hth, hbands, hδ, hst, hs, -, -⟩ := parts h
  have hS := shape_of hsh
  have hK := kp_of hkp
  have hGF := gamma_of hK hgm
  have hP := kpValid hS hK
  have hh := h_pos hS
  have hπ := Real.pi_pos
  obtain ⟨hm01, hm04, hx0γ, hsmall⟩ := x0_facts hS hK hGF hx0
  obtain ⟨hJs, hjs, hub⟩ := start_facts hS hC hst
  have hk0 : (0 : ℝ) ≤ R.k := by positivity
  have htb := tHole_mem' (two_le_L1 hK)
  refine
    { k_pos := hS.k_pos
      γ_pos := gam_pos hGF
      γ_lt := gam_lt hGF
      small := hsmall
      θ0_mem := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      class_code := fun Ecode hE => ⟨cls_card hE, hE.1, separated_of_class hK hGF hE⟩
      class_hole := ?_
      φ_meas := measurable_phiR
      φ_bdd := ⟨Real.sqrt 2 ^ 5, fun t => by
        have hm := kern_bounds hP (x := max t 0) (le_max_right _ _)
        show |R.phiR t| ≤ _
        unfold phiR; rw [phi_eq, abs_le]; constructor <;> linarith [hm.1, hm.2]⟩
      n_pos := hS.n_pos
      x0_pos := by show 0 < R.x 0; rw [x_eq_m]; exact mul_pos (by exact_mod_cast hm01) hh
      x0 := hx0γ
      xn := x_n hS
      x_mono := fun i hi => x_mono hS hi
      J_pos := J_pos hS
      b_le := fun i hi t ht' => b_le hS hK hi (band_unpack hS hi (hbands i hi)).1 ht'
      s_le := s_le hS hK hm04 hs
      Ct_mem := fun t ht' => ⟨capMeasure_nonneg' (by norm_num) ht'.1 ht'.2,
        capMeasure_le_one' (by norm_num) ht'.1 ht'.2⟩
      Ct_pi := capMeasure_pi (by norm_num)
      Ct_close := fun t _ => by
        change |capMeasure 5 t - capMeasure 5 t| ≤ 0
        simp
      chat_ge := ?_
      D_sup := ?_
      D_range := fun i hi => by
        change i ∈ (Finset.Icc 1 R.n).filter _ at hi
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        exact hi.1
      f_mem := fun i hi => by
        change R.thr i ∈ Icc (0 : ℝ) 1
        by_cases hc : 1 ≤ i ∧ i < R.n ∧ R.ai i ≠ 0
        · rw [thr_eq hc.1 hc.2.1 hc.2.2]
          obtain ⟨-, -, hthr, -⟩ := band_unpack hS hc.2.1 (hbands i hc.2.1)
          rcases hthr with h0 | ⟨h0, h1⟩
          · exact absurd h0 hc.2.2
          · constructor
            · exact div_nonneg (by exact_mod_cast h0) (by positivity)
            · rw [div_le_one (by positivity)]
              have : (((R.cb (R.ai i + R.m i)).2 : Int) : ℝ) ≤ ((twoPow 40 : Int) : ℝ) := by
                exact_mod_cast h1
              rwa [twoPow_cast] at this
        · rw [thr_zero (by omega)]; exact ⟨le_rfl, zero_le_one⟩
      f_le := fun i hi Ecode hE => by
        change R.thr i ≤ G Ecode (R.x i)
        by_cases hc : 1 ≤ i ∧ i < R.n ∧ R.ai i ≠ 0
        · rw [thr_eq hc.1 hc.2.1 hc.2.2]; exact hfl i hc.1 hc.2.1 hc.2.2 Ecode hE
        · rw [thr_zero (by omega)]; exact G_nonneg Ecode _
      js_ge := ?_
      js_le := ?_
      ubar0_ge := ?_ }
  · intro Ecode hE
    have hcard := cls_card hE
    obtain ⟨hunit, τ, -, -, hζ⟩ := hE
    have hL1 : ((R.blk.toBlock.L1 : ℚ) : ℝ) = R.L1 := by
      simp [BlockLit.toBlock, L1]
    rw [hL1] at hζ
    rw [zeta_le_iff (by norm_num) Ecode (by linarith [htb.1])] at hζ
    obtain ⟨u, hu1, hu⟩ := hζ
    refine ⟨⟨u, by simpa using hu1⟩, ?_⟩
    have hne : Ecode.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hS.k_pos)
    exact arccos_le_alphaE hne hunit hu1 hu
  · -- `ĉ_i`
    intro i hi
    change i ≤ R.n at hi
    show π - R.x i ≤ R.dpData.chat i ∨ (R.k * capMeasure 5 (R.x i) < 1 ∧
      capInv 5 (R.k * capMeasure 5 (R.x i)) - R.x i ≤ R.dpData.chat i) ∨
      (R.x i < Real.arccos (tHole R.L1) ∧ π - Real.arccos (tHole R.L1) ≤ R.dpData.chat i)
    by_cases hin : i < R.n
    · obtain ⟨-, -, -, hc, -, -⟩ := band_unpack hS hin (hbands i hin)
      have hchat : R.dpData.chat i = (R.ci i : ℝ) * R.h := by
        show (if i < R.n then ((R.cL.getD i 0 : ℕ) : ℝ) * R.h else π) = _
        rw [if_pos hin]; rfl
      rw [hchat]
      have hmJ := nodes_le_J hS hi
      rcases hc with h1 | ⟨hmc, hkc, hkle⟩ | ⟨hbt, hq⟩
      · left
        rw [x_eq_m, ← J_mul_h hS, ← sub_mul]
        apply mul_le_mul_of_nonneg_right _ hh.le
        have : (R.J : ℝ) ≤ R.ci i + R.m i := by exact_mod_cast h1
        linarith
      · right; left
        have hmi := mem_cb hS hC hmJ
        have hmc' := mem_cb hS hC hmc
        have hkC : (R.k : ℝ) * capMeasure 5 (R.x i) ≤
            (((R.k : Int) * (R.cb (R.m i)).2 : Int) : ℝ) / 2 ^ 40 := by
          push_cast; rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hmi.le_hi hk0
        constructor
        · have := Small.DP.div_lt_div_int hkc
          rw [show Small.DP.PP = 40 from rfl, twoPow_cast, div_self (by positivity)] at this
          linarith
        · have hle : (R.k : ℝ) * capMeasure 5 (R.x i) ≤ capMeasure 5 (((R.m i + R.ci i : ℕ) : ℝ) * R.h) := by
            refine hkC.trans ((?_ : _ ≤ ((R.cb (R.m i + R.ci i)).1 : ℝ) / 2 ^ 40).trans hmc'.lo_le)
            have := Small.DP.div_le_div_int hkle
            rwa [show Small.DP.PP = 40 from rfl] at this
          have := capInv_le_of_le_capMeasure (d := 5) (by norm_num)
            (mul_nonneg hk0 (capMeasure_nonneg' (by norm_num) (x_nonneg hS i) (x_le_pi hS hi)))
            (by positivity) (grid_le_pi hS hmc) hle
          push_cast at this; rw [add_mul] at this
          have hx := x_eq_m (R := R) i; linarith
      · right; right
        refine ⟨below_lt hS hK ht hmJ hbt, ?_⟩
        have hθ := theta_le hS hK ht hth
        have : (R.J : ℝ) ≤ R.ci i + R.qth := by exact_mod_cast hq
        rw [← J_mul_h hS]
        nlinarith
    · have hin' : i = R.n := by omega
      left
      show π - R.x i ≤ (if i < R.n then ((R.cL.getD i 0 : ℕ) : ℝ) * R.h else π)
      rw [if_neg hin]; linarith [x_nonneg hS i]
  · -- `𝒟`
    intro i hi1 hin hkC hθ
    change i ≤ R.n at hin
    change i ∈ (Finset.Icc 1 R.n).filter _
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hi1, hin⟩, ?_⟩
    by_cases hn : i = R.n
    · exact Or.inl hn
    · have hi' : i < R.n := by omega
      obtain ⟨-, -, -, -, hD, -⟩ := band_unpack hS hi' (hbands i hi')
      rcases hD with h0 | hd | hk | hb
      · omega
      · exact Or.inr hd
      · exfalso
        have hmi := mem_cb hS hC (nodes_le_J hS hin)
        have h1 : (R.k : ℝ) * capMeasure 5 (R.x i) ≤
            (((R.k : Int) * (R.cb (R.m i)).2 : Int) : ℝ) / 2 ^ 40 := by
          push_cast; rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hmi.le_hi hk0
        have := Small.DP.div_lt_div_int hk
        rw [show Small.DP.PP = 40 from rfl, twoPow_cast, div_self (by positivity)] at this
        change 1 ≤ (R.k : ℝ) * capMeasure 5 (R.x i) at hkC
        linarith
      · exfalso
        have := below_lt hS hK ht (nodes_le_J hS hin) hb
        change Real.arccos (tHole R.L1) ≤ R.x i at hθ
        rw [x_eq_m] at hθ
        simp only [m] at hθ
        linarith
  · -- `a₀ ≤ j_s`
    show ⌊(capInv 5 (R.thr 0) - R.x 0) / R.h⌋₊ ≤ R.js
    rw [thr_zero (Or.inl rfl), Small.DP.capInv_zero' (by norm_num), zero_sub,
      Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [x_nonneg hS 0]) hh.le)]
    exact Nat.zero_le _
  · -- `j_s h ≤ u₀`
    show (R.js : ℝ) ≤ (capInv 5 (R.k * capMeasure 5 (R.x 0)) - R.x 0) / R.h
    rw [le_div_iff₀ hh]
    have := le_capInv_of_capMeasure_le (d := 5) (by positivity) (grid_le_pi hS (by omega)) hjs
    push_cast at this; rw [add_mul] at this
    have hx := x_eq_m (R := R) 0; linarith
  · -- `u₀ ≤ ū₀`
    show capInv 5 (R.k * capMeasure 5 (R.x 0)) - R.x 0 ≤ ((R.js : ℝ) + 2) * R.h
    have := capInv_le_of_le_capMeasure (d := 5) (by norm_num)
      (mul_nonneg hk0 (capMeasure_nonneg' (by norm_num) (x_nonneg hS 0) (x_le_pi hS (Nat.zero_le _))))
      (by positivity) (grid_le_pi hS hJs) hub
    push_cast at this; rw [add_mul, add_mul] at this
    have hx := x_eq_m (R := R) 0; linarith

end CRow


namespace CRow

variable {R : CRow}

theorem match_facts {C : DPCertBar} (hB : R.censusBandsMatch C = true) :
    C.p = 40 ∧ C.J = R.J ∧ C.js = R.js ∧ C.s = R.sL ∧ C.deltaHi = R.deltaHi ∧
    C.target = R.target ∧ C.lastInD = R.lastInD ∧ C.bands.length = R.n ∧
    ∀ i < R.n, ∃ B, C.bands[i]? = some B ∧ R.nodes[i]? = some B.m ∧ R.bL[i]? = some B.b ∧
      R.aL[i]? = some B.a ∧ R.cL[i]? = some B.c ∧ R.inDL[i]? = some B.inD := by
  unfold censusBandsMatch at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hB
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i hi => ?_⟩
  exact matchGo_facts _ _ _ _ _ _ h9 i (by rw [h8]; exact hi)

/-- **The census row bound**: a census row whose semantic gate, grid table and floors hold, and
whose certificate walk passes, gives `target / 2⁴⁰ ≤ ∫ Kern_μ(α_E) dω` on its class
(`lem:dp-sound` for the kernel of `prop:norm-kernel` (c), with `τ = 1`). -/
theorem census_row_bound (h : R.rowSemChk = true) (hC : R.CbarOk) (hfl : R.FloorsOk)
    {C : DPCertBar} (hB : R.censusBandsMatch C = true) (hCb : C.Cbar = R.Cbar)
    (hcert : dpCheckBar C = true) :
    ∀ Ecode ∈ R.cls, (C.target : ℝ) / 2 ^ 40 ≤
      ∫ u, R.kp.phi 5 (alphaE Ecode (u : E 5)) ∂(omega 5) := by
  obtain ⟨hsh, -⟩ := parts h
  have hS := shape_of hsh
  have hh := h_pos hS
  obtain ⟨hp, hJ, hjs, hsC, hΔ, htgt, hlast, hlen, hall⟩ := match_facts hB
  have hV := dpData_valid h hC hfl
  obtain ⟨-, hkp, -, -, -, -, hbands, hδ, hst, -, -, -⟩ := parts h
  have hK := kp_of hkp
  have hband : ∀ i (B : Band), C.toCert.bands[i]? = some B → ∃ Bb, C.bands[i]? = some Bb ∧
      B = Bb.toBand C.Cbar ∧ i < R.n := by
    intro i B hi
    simp only [DPCertBar.toCert, List.getElem?_map] at hi
    rcases hb : C.bands[i]? with _ | Bb
    · rw [hb] at hi; simp at hi
    · rw [hb] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      refine ⟨Bb, rfl, hi.symm, ?_⟩
      have := (List.getElem?_eq_some_iff.1 hb).1
      omega
  -- the band literals agree with the certificate
  have hlit : ∀ i Bb, C.bands[i]? = some Bb → i < R.n → Bb.b = R.bi i ∧ Bb.m = R.m i ∧
      Bb.a = R.ai i ∧ Bb.c = R.ci i ∧ Bb.inD = R.di i := by
    intro i Bb hBb hi
    obtain ⟨B, hB', hm, hb, ha, hc, hd⟩ := hall i hi
    rw [hBb] at hB'
    obtain rfl := Option.some.inj hB'
    rw [nodes_some hS hi.le] at hm
    rw [some_of_lt (d := 0) (by rw [hS.bL_len]; exact hi)] at hb
    rw [some_of_lt (d := 0) (by rw [hS.aL_len]; exact hi)] at ha
    rw [some_of_lt (d := 0) (by rw [hS.cL_len]; exact hi)] at hc
    rw [some_of_lt (d := false) (by rw [hS.inDL_len]; exact hi)] at hd
    exact ⟨(Option.some.inj hb).symm, (Option.some.inj hm).symm, (Option.some.inj ha).symm,
      (Option.some.inj hc).symm, (Option.some.inj hd).symm⟩
  intro Ecode hE
  have hcongr : ∫ u, R.kp.phi 5 (alphaE Ecode (u : E 5)) ∂(omega 5) =
      ∫ u, R.dpData.φ (alphaE Ecode (u : E 5)) ∂(omega 5) := by
    apply integral_congr_ae
    filter_upwards with u
    show R.kp.phi 5 (alphaE Ecode (u : E 5)) = R.phiR (alphaE Ecode (u : E 5))
    unfold phiR; rw [max_eq_left (alphaE_nonneg _ _)]
  rw [hcongr]
  have hp' : C.toCert.p = 40 := hp
  have ht' : C.toCert.target = C.target := rfl
  rw [← ht', ← hp']
  refine dp_row_sound (by norm_num) C.toCert (RowLit.dpCheck_toCert hcert) R.dpData _ hV
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Ecode hE
  · show R.n = (C.bands.map (BandBar.toBand C.Cbar)).length
    rw [List.length_map, hlen]
  · exact hJ.symm
  · exact hjs.symm
  · intro i B hi
    obtain ⟨Bb, hBb, rfl, hin⟩ := hband i B hi
    obtain ⟨hb, -⟩ := hlit i Bb hBb hin
    show ((R.bL.getD i 0 : Int) : ℝ) / 2 ^ 40 = (Bb.b : ℝ) / 2 ^ C.toCert.p
    rw [hp', hb]; rfl
  · intro i j B g hi hg
    obtain ⟨Bb, hBb, rfl, hin⟩ := hband i B hi
    obtain ⟨-, hm, -⟩ := hlit i Bb hBb hin
    change (bandG C.Cbar Bb.m)[j]? = some g at hg
    rw [hCb, hm] at hg
    have hCl := hS.Cbar_len
    have hjJ : j < R.Cbar.length := by
      by_contra hlt
      push Not at hlt
      rw [List.getElem?_eq_none_iff.2 (by rw [bandG_length]; exact hlt)] at hg
      exact absurd hg (by simp)
    rw [bandG_getElem? _ _ _ hjJ, hCl, Nat.add_sub_cancel] at hg
    have hmem : Mem 40 ⟨g.1, g.2⟩ (capMeasure 5 (((min (j + R.m i) R.J : ℕ) : ℝ) * R.h)) := by
      unfold CbarOk at hC; exact hC _ g hg
    have hGhat : R.dpData.Ghat i j = capMeasure 5 (((min (j + R.m i) R.J : ℕ) : ℝ) * R.h) := by
      change capMeasure 5 (min ((j : ℝ) * (π / R.J) + R.x i) π) = _
      congr 1
      rw [show π / (R.J : ℝ) = R.h from rfl, x_eq_m, grid_min hS, ← J_mul_h hS]
      push_cast; ring_nf
    rw [hGhat, hp']
    exact ⟨hmem.lo_le, hmem.le_hi⟩
  · intro i B hi1 hi
    obtain ⟨Bb, hBb, rfl, hin⟩ := hband i B hi
    obtain ⟨-, -, ha, -⟩ := hlit i Bb hBb hin
    show Bb.a ≤ ⌊(capInv 5 (R.thr i) - R.x i) / R.h⌋₊
    rw [ha]
    by_cases ha0 : R.ai i = 0
    · rw [ha0]; exact Nat.zero_le _
    · rw [thr_eq hi1 hin ha0]
      obtain ⟨-, haJ, -⟩ := band_unpack hS hin (hbands i hin)
      have hmem := mem_cb hS hC haJ
      apply Nat.le_floor
      rw [le_div_iff₀ hh]
      have := le_capInv_of_capMeasure_le (d := 5) (by positivity) (grid_le_pi hS haJ) hmem.le_hi
      push_cast at this; rw [add_mul] at this
      have hx := x_eq_m (R := R) i
      linarith
  · intro i B hi1 hi
    obtain ⟨Bb, hBb, rfl, hin⟩ := hband i B hi
    obtain ⟨-, -, -, hc, -⟩ := hlit i Bb hBb hin
    show min R.J ⌈(if i < R.n then ((R.cL.getD i 0 : ℕ) : ℝ) * R.h else π) / R.h⌉₊ ≤ Bb.c
    rw [if_pos hin, mul_div_assoc, div_self hh.ne', mul_one, Nat.ceil_natCast, hc]
    exact min_le_right _ _
  · intro i B hi1 hi hD
    obtain ⟨Bb, hBb, rfl, hin⟩ := hband i B hi
    obtain ⟨-, -, -, -, hd⟩ := hlit i Bb hBb hin
    change i ∈ (Finset.Icc 1 R.n).filter _ at hD
    rw [Finset.mem_filter] at hD
    show Bb.inD = true
    rw [hd]
    rcases hD.2 with h1 | h1
    · omega
    · exact h1
  · intro _
    show C.lastInD = true
    rw [hlast]; exact hS.lastInD
  · show (C.s : ℝ) / 2 ^ C.toCert.p ≤ (R.sL : ℝ) / 2 ^ 40
    rw [hsC, hp']
  · show R.dpData.Delta 5 ≤ (C.deltaHi : ℝ) / 2 ^ C.toCert.p
    rw [hΔ, hp']
    obtain ⟨hJs, -⟩ := start_facts hS hC hst
    refine delta_le hS hδ ?_ ?_
    · obtain ⟨-, -, -, -, -, hg⟩ := band_unpack hS (hS.n_pos) (hbands 0 hS.n_pos)
      rw [if_pos rfl] at hg
      exact g0_le hS hC hst hg
    · intro i hi1 hi
      obtain ⟨-, -, -, -, -, hg⟩ := band_unpack hS hi (hbands i hi)
      rw [if_neg (by omega)] at hg
      exact gi_le hS hi1 hi hg

end CRow


namespace CRow

variable {R : CRow}

/-- The charge is monotone in `k^<`. -/
theorem charge_mono (hP : R.kp.Valid) {k k' : ℕ} (hkk : k ≤ k') :
    R.kp.charge 5 k ≤ R.kp.charge 5 k' := by
  unfold KernParams.charge
  apply Finset.sum_le_sum
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (hP.tau_term_nonneg hr)
  apply min_le_min_left
  have ha := hP.a_nonneg r (Finset.mem_Icc.1 hr).2
  have hb := hP.a_lt_half_pi (Finset.mem_Icc.1 hr).2
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hkk)
  exact capMeasure_nonneg' (by norm_num) ha (by linarith [Real.pi_pos])

variable (hS : R.Shape)
include hS

/-- **The charge is below its literal.** -/
theorem charge_le (hK : R.KP) (hC : R.CbarOk) (hch : R.chargeOk = true) :
    R.kp.charge 5 R.kless ≤ (R.charge : ℝ) / 2 ^ 40 := by
  have hP := kpValid hS hK
  have hkl : (0 : ℝ) ≤ R.kless := Nat.cast_nonneg _
  have h40 : (0 : ℝ) < 2 ^ 40 := by positivity
  have hmin : ∀ (q : ℕ), q ≤ R.J → min 1 ((R.kless : ℝ) * capMeasure 5 ((q : ℝ) * R.h)) ≤
      min ((2 : ℝ) ^ 40) ((R.kless : ℝ) * ((R.cb q).2 : ℝ)) / 2 ^ 40 := by
    intro q hq
    have hm := mem_cb hS hC hq
    rw [← min_div_div_right h40.le, div_self h40.ne', mul_div_assoc]
    exact min_le_min_left _ (mul_le_mul_of_nonneg_left hm.le_hi hkl)
  have hlast := hK.aR_lt
  have hsort := sortedLtB_adj _ hK.sorted
  have hmu : ∀ r, 1 ≤ r → r ≤ R.rungs.length →
      R.kp.mu r = ((R.mu.getD (r - 1) (0, 1)).1 : ℝ) / ((R.mu.getD (r - 1) (0, 1)).2 : ℝ) := by
    intro r h1 h2; show R.muR r = _; unfold muR; rw [if_pos ⟨h1, h2⟩]
  have hmu0 : R.kp.mu (R.rungs.length + 1) = 0 := hP.mu_last
  have haR : ∀ r, 1 ≤ r → R.kp.a r = ((R.rungs.getD (r - 1) 0 : ℕ) : ℝ) * R.h := by
    intro r h1; show R.aR r = _; unfold aR; rw [if_neg (by omega)]
  unfold chargeOk at hch
  unfold KernParams.charge
  rcases mu_cases hK with ⟨hl, m1, hm, h0⟩ | ⟨hl, m1, m2, hm, h12, h0⟩
  · obtain ⟨q1, hr⟩ : ∃ q1, R.rungs = [q1] := by
      rcases hr : R.rungs with _ | ⟨q1, _ | ⟨q2, t⟩⟩ <;> rw [hr] at hl <;> simp at hl
      exact ⟨q1, rfl⟩
    rw [hr, hm] at hch
    rw [hr] at hlast
    simp only [List.getLastD_cons, List.getLastD_nil] at hlast
    simp only at hch
    rw [cb_some hS (q := q1) (by omega)] at hch
    simp only [optB, ile_iff] at hch
    have hd := hK.den m1 (by simp [hm])
    have hset : R.kp.rungs = {1} := by
      simp only [KernParams.rungs, kp, hr, List.length_cons, List.length_nil]; rfl
    rw [hset, Finset.sum_singleton, hmu 1 le_rfl (by omega), haR 1 le_rfl]
    rw [show R.kp.mu (1 + 1) = 0 by rw [hl] at hmu0; exact hmu0]
    simp only [hm, hr, Nat.sub_self, List.getD_cons_zero, sub_zero]
    show 1 * ((m1.1 : ℝ) / m1.2) * _ ≤ _
    have hq := hmin q1 (by omega)
    have hd' : (0 : ℝ) < m1.2 := by exact_mod_cast hd
    have hm0 : (0 : ℝ) ≤ (m1.1 : ℝ) / m1.2 := div_nonneg (by exact_mod_cast h0) hd'.le
    have hc : ((m1.1 * min (twoPow 40) ((R.kless : Int) * (R.cb q1).2) : Int) : ℝ) ≤
        ((R.charge * m1.2 : Int) : ℝ) := by exact_mod_cast hch
    push_cast at hc
    rw [twoPow_cast] at hc
    rw [one_mul]
    calc (m1.1 : ℝ) / m1.2 * min 1 ((R.kless : ℝ) * capMeasure 5 ((q1 : ℝ) * R.h))
        ≤ (m1.1 : ℝ) / m1.2 * (min ((2 : ℝ) ^ 40) ((R.kless : ℝ) * ((R.cb q1).2 : ℝ)) / 2 ^ 40) :=
          mul_le_mul_of_nonneg_left hq hm0
      _ = (m1.1 * min ((2 : ℝ) ^ 40) ((R.kless : ℝ) * ((R.cb q1).2 : ℝ))) / (m1.2 * 2 ^ 40) := by
          field_simp
      _ ≤ (R.charge : ℝ) / 2 ^ 40 := by
          rw [div_le_div_iff₀ (by positivity) h40]
          nlinarith
  · obtain ⟨q1, q2, hr⟩ : ∃ q1 q2, R.rungs = [q1, q2] := by
      rcases hr : R.rungs with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, t⟩⟩⟩ <;> rw [hr] at hl <;> simp at hl
      exact ⟨q1, q2, rfl⟩
    have hq12 : q1 < q2 := by
      have := hsort 1 (by simp [hr])
      simpa [hr] using this
    rw [hr, hm] at hch
    rw [hr] at hlast
    simp only [List.getLastD_cons, List.getLastD_nil] at hlast
    simp only at hch
    rw [cb_some hS (q := q1) (by omega)] at hch
    simp only [optB] at hch
    rw [cb_some hS (q := q2) (by omega)] at hch
    simp only [optB, ile_iff] at hch
    have hd1 := hK.den m1 (by simp [hm])
    have hd2 := hK.den m2 (by simp [hm])
    have hset : R.kp.rungs = {1, 2} := by
      simp only [KernParams.rungs, kp, hr, List.length_cons, List.length_nil]; decide
    rw [hset, Finset.sum_pair (by norm_num), hmu 1 le_rfl (by omega), hmu 2 (by norm_num) (by omega),
      haR 1 le_rfl, haR 2 (by norm_num)]
    rw [show R.kp.mu (2 + 1) = 0 by rw [hl] at hmu0; exact hmu0]
    simp only [hm, hr, show (2 : ℕ) - 1 = 1 from rfl, Nat.sub_self, List.getD_cons_zero,
      List.getD_cons_succ, sub_zero]
    show 1 * ((m1.1 : ℝ) / m1.2 - (m2.1 : ℝ) / m2.2) * _ + 1 * ((m2.1 : ℝ) / m2.2) * _ ≤ _
    rw [one_mul, one_mul]
    have hq1 := hmin q1 (by omega)
    have hq2 := hmin q2 (by omega)
    set M1 := min ((2 : ℝ) ^ 40) ((R.kless : ℝ) * ((R.cb q1).2 : ℝ))
    set M2 := min ((2 : ℝ) ^ 40) ((R.kless : ℝ) * ((R.cb q2).2 : ℝ))
    have hd1' : (0 : ℝ) < m1.2 := by exact_mod_cast hd1
    have hd2' : (0 : ℝ) < m2.2 := by exact_mod_cast hd2
    have hdm : (0 : ℝ) ≤ (m1.1 : ℝ) / m1.2 - (m2.1 : ℝ) / m2.2 := by
      rw [sub_nonneg, div_le_div_iff₀ hd2' hd1']; exact_mod_cast h12
    have hm2 : (0 : ℝ) ≤ (m2.1 : ℝ) / m2.2 := div_nonneg (by exact_mod_cast h0) hd2'.le
    have hc : (((m1.1 * m2.2 - m2.1 * m1.2) * min (twoPow 40) ((R.kless : Int) * (R.cb q1).2) +
        m2.1 * m1.2 * min (twoPow 40) ((R.kless : Int) * (R.cb q2).2) : Int) : ℝ) ≤
        ((R.charge * m1.2 * m2.2 : Int) : ℝ) := by exact_mod_cast hch
    push_cast at hc
    rw [twoPow_cast] at hc
    have e1 : ((m1.1 : ℝ) / m1.2 - (m2.1 : ℝ) / m2.2) * (M1 / 2 ^ 40) + (m2.1 : ℝ) / m2.2 * (M2 / 2 ^ 40) =
        ((m1.1 * m2.2 - m2.1 * m1.2) * M1 + m2.1 * m1.2 * M2) / (m1.2 * m2.2 * 2 ^ 40) := by
      field_simp
    calc ((m1.1 : ℝ) / m1.2 - (m2.1 : ℝ) / m2.2) * min 1 ((R.kless : ℝ) * capMeasure 5 ((q1 : ℝ) * R.h)) +
          (m2.1 : ℝ) / m2.2 * min 1 ((R.kless : ℝ) * capMeasure 5 ((q2 : ℝ) * R.h))
        ≤ ((m1.1 : ℝ) / m1.2 - (m2.1 : ℝ) / m2.2) * (M1 / 2 ^ 40) + (m2.1 : ℝ) / m2.2 * (M2 / 2 ^ 40) :=
          add_le_add (mul_le_mul_of_nonneg_left hq1 hdm) (mul_le_mul_of_nonneg_left hq2 hm2)
      _ ≤ (R.charge : ℝ) / 2 ^ 40 := by
          rw [e1, div_le_div_iff₀ (by positivity) h40]
          nlinarith

end CRow


namespace CRow

variable {R : CRow}

/-- **The list bound** (`prop:norm-kernel` (c) + the row): for an admissible-shaped list `Q`
about `c` whose direction code is in the row's class, whose norms are at least `L₁`, and with at
most `k^<` points of norm below `L₀`, `(1 + 5·10⁻⁵) T₅ ≤ ∫ w_Q dω`. -/
theorem census_list_bound (h : R.rowSemChk = true) (hC : R.CbarOk) (hfl : R.FloorsOk)
    {C : DPCertBar} (hB : R.censusBandsMatch C = true) (hCb : C.Cbar = R.Cbar)
    (hcert : dpCheckBar C = true) (c : E 5) (Q : Finset (E 5)) (hQc : ∀ b ∈ Q, b ≠ c)
    (hcls : dirs c Q ∈ R.cls) (hL1 : ∀ b ∈ Q, R.L1 ≤ dist b c)
    (hk : (Q.filter fun b => dist b c < 2 * R.cR).card ≤ R.kless) :
    (1 + 5 / 100000) * T 5 ≤ ∫ u, wList c Q (u : E 5) ∂(omega 5) := by
  obtain ⟨hsh, hkp, -, -, -, -, -, -, -, -, hch, htb⟩ := parts h
  have hS := shape_of hsh
  have hK := kp_of hkp
  have hP := kpValid hS hK
  have hrow := census_row_bound h hC hfl hB hCb hcert _ hcls
  have h2c : ∀ b ∈ Q, 2 * R.kp.c1 ≤ dist b c := by
    intro b hb
    have := hL1 b hb
    have e : 2 * R.c1R = R.L1 := by
      unfold c1R L1
      have hd : (R.blk.d1 : ℝ) ≠ 0 := by have := hK.d1; positivity
      push_cast; field_simp
    show 2 * R.c1R ≤ _
    rw [e]; exact this
  have hnk := KernParams.integral_wList_ge hP (by norm_num) c Q hQc h2c
  have hch' := charge_le hS hK hC hch
  have hmono := charge_mono hP hk
  have htgt := (match_facts hB).2.2.2.2.2.1
  rw [htgt] at hrow
  have hbase : (1 + 5 / 100000) * T 5 ≤ ((targetBase : Int) : ℝ) / 2 ^ 40 := by
    rw [T_five, targetBase]; norm_num
  have htb' : ((targetBase : Int) : ℝ) ≤ (R.target : ℝ) - R.charge := by exact_mod_cast htb
  have hnl : (KernParams.nearList c Q R.kp.c) = Q.filter fun b => dist b c < 2 * R.cR := rfl
  rw [hnl] at hnk
  have : ((targetBase : Int) : ℝ) / 2 ^ 40 ≤ (R.target : ℝ) / 2 ^ 40 - (R.charge : ℝ) / 2 ^ 40 := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right htb' (by positivity)
  linarith

end CRow

/-! ### The grid table -/

theorem clamp01c_mem {I : DI} {v : ℝ} (h : Mem 40 I v) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Mem 40 (clamp01c I) v := by
  unfold clamp01c Mem
  have h2p := twoPow_cast_pos 40
  constructor
  · simp only
    rcases le_total I.lo 0 with hl | hl
    · rw [max_eq_right hl]; simpa using h0
    · rw [max_eq_left hl]; exact h.1
  · simp only
    rcases le_total I.hi (twoPow 40) with hl | hl
    · rw [min_eq_left hl]; exact h.2
    · rw [min_eq_right hl, twoPow_cast, div_self h2p.ne']; exact h1

/-- **The grid-table check from `m₀` is sound**: every checked entry encloses `C₅(qπ/J)`. -/
theorem famGridChkFrom_sound {J : Nat} (hJ : 0 < J) :
    ∀ (m₀ : Nat) (gs : List (Int × Int)), famGridChkFrom J m₀ gs = true → m₀ + gs.length ≤ J + 1 →
      ∀ i g, gs[i]? = some g → Mem 40 ⟨g.1, g.2⟩ (capMeasure 5 (((i + m₀ : ℕ) : ℝ) * π / J)) := by
  intro m₀ gs
  induction gs generalizing m₀ with
  | nil => intro _ _ i g hi; simp at hi
  | cons g gs ih =>
    intro h hlen i g' hi
    simp only [famGridChkFrom, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, hrest⟩ := h
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have hX := mem_gridXc 48 hJ m₀
      have hSC := Fast.mem_sinCosTab hX 2
      have hE := mem_cap5Encl 48 hSC.2
      have hm₀J : m₀ ≤ J := by simp at hlen; omega
      have hr0 : (0 : ℝ) ≤ (m₀ : ℝ) * π / J := by positivity
      have hrπ : (m₀ : ℝ) * π / J ≤ π := by
        rw [div_le_iff₀ (by exact_mod_cast hJ)]
        nlinarith [Real.pi_pos, (by exact_mod_cast hm₀J : (m₀ : ℝ) ≤ J)]
      have hE' := clamp01c_mem (Small.DP.mem_halve_scale (p := 40) (k := 8) hE)
        (capMeasure_nonneg' (by norm_num) hr0 hrπ) (capMeasure_le_one' (by norm_num) hr0 hrπ)
      simpa using Small.DP.mem_of_ile hE' h1 h2
    · simp only [List.getElem?_cons_succ] at hi
      have := ih (m₀ + 1) hrest (by simp at hlen ⊢; omega) i g' hi
      rwa [show i + (m₀ + 1) = i + 1 + m₀ by omega] at this

end Sausage.Census.RowChk

namespace Sausage.Census.RowChk.CRow

variable {R : CRow}

/-- `CbarOk` from one grid-table check of the whole table. -/
theorem cbarOk_of_chk (hS : R.Shape) (h : famGridChkFrom R.J 0 R.Cbar = true) : R.CbarOk := by
  intro q g hq
  have := famGridChkFrom_sound (J_pos hS) 0 R.Cbar h (by rw [hS.Cbar_len]; omega) q g hq
  rw [Nat.add_zero, grid_eq] at this
  exact this

/-- The facts a row's assembly module proves (its `bundle`): the semantic gate, the grid table, the
match with the certificate, the shared grid table, and the certificate walk. -/
def Bundle (R : CRow) (C : DPCertBar) : Prop :=
  R.rowSemChk = true ∧ famGridChkFrom R.J 0 R.Cbar = true ∧ R.censusBandsMatch C = true ∧
    C.Cbar = R.Cbar ∧ dpCheckBar C = true

/-- **The census row bound from the row's bundle**: only the floors remain as a hypothesis. -/
theorem census_list_bound_of_bundle {C : DPCertBar} (hb : R.Bundle C) (hfl : R.FloorsOk)
    (c : E 5) (Q : Finset (E 5)) (hQc : ∀ b ∈ Q, b ≠ c) (hcls : dirs c Q ∈ R.cls)
    (hL1 : ∀ b ∈ Q, R.L1 ≤ dist b c) (hk : (Q.filter fun b => dist b c < 2 * R.cR).card ≤ R.kless) :
    (1 + 5 / 100000) * T 5 ≤ ∫ u, wList c Q (u : E 5) ∂(omega 5) := by
  obtain ⟨h, hfam, hB, hCb, hcert⟩ := hb
  obtain ⟨hsh, -⟩ := parts h
  exact census_list_bound h (cbarOk_of_chk (shape_of hsh) hfam) hfl hB hCb hcert c Q hQc hcls hL1 hk

end Sausage.Census.RowChk.CRow

