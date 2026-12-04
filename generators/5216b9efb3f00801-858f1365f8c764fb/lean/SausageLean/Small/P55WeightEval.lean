import SausageLean.Small.P55WeightInt
import SausageLean.Small.K4WeightSound

/-!
# Interval evaluators of `ψ̃₊` and of its weight's antiderivative `uPrim`

Dyadic interval evaluators (scale `2^p`) of the closed forms of `Small/P55WeightDefs.lean`
(`psipC`) and `Small/P55WeightInt.lean` (`uPrim`), and their soundness, in the style of
`Small/K4WeightCheck.lean` / `Small/K4WeightSound.lean`:

* `cMI`: an enclosure `[a, a + 1]/2^p` of `c = (8/15)^{1/5}`, `a` from a bisection of fixed depth
  (untrusted), CHECKED by exact fifth powers `15 a⁵ ≤ 8·2^{5p} ≤ 15 (a + 1)⁵` (no shipped trust);
  `σ = 1 − c²` and `s₋ = √σ` follow by interval arithmetic (`sigDI`, `sqrtNN`);
* `psipDI`: `psipC` on an interval `T`, branch by branch (`psipLow`, `psipMid`, `psipHigh`), and
  the hull of the two adjacent branches on an interval that straddles `s₋` or `c` (each formula is
  a real function of `t` on all of `ℝ`, so each branch's evaluation encloses its own formula at
  every real point of its interval once its divisor guards pass); an interval that straddles both
  is refused. The branch tests are strict where the next branch begins (`s₋ < t`, `c < t`), so
  no agreement of two formulas at `s₋` or `c` is needed;
* `uPrimDI`: `uPrim` at a (point or small) interval `U`, branch by branch, refusing an interval
  that straddles `s₋` or `c`; `arcsin t` by `K4WeightCheck.asinDI`, and each `arcsin z` of the
  four arguments `A₁, A₂, B₁, B₂` of `uGmid`, `uGone` by `asinYDI` from an enclosure of `z` AND an
  enclosure of `y = √(1 − z²)` computed without cancellation from `r = √(1 − t²)` and
  `q = √(t² − κ)` (`κ = σ` or `c²`): `1 − z²` factors as `4(1 − t²)(t² − κ)/(1 − κ)²` (`A₁`,
  `B₁`), resp. `4κ(1 − t²)(t² − κ)/((1 − κ)² t⁴)` (`A₂`, `B₂`). `asinYDI` takes `arccos y` when
  `z ≥ y`, `−arccos y` when `−z ≥ y`, else `π/2 − arccos z` (`Fast.acosFastPt`), so `arccos` is
  well conditioned at the range ends `t = s₋, c, 1`, where `z = ±1` and the enclosure of `z` may
  poke out of `[−1, 1]` (harmless: `arccos` is clamped, and the `y`-branch is taken there).
-/

open Real

noncomputable section

namespace Sausage.Small.P55

open Sausage.Cert Sausage.Cert.DI Sausage.Cert.Fast Sausage.Small.K4

/-! ## The constants -/

/-- Bisection for `⌊2^p c⌋` (untrusted; `cMI` re-checks the result): from `15 a⁵ ≤ N < 15 b⁵`,
`N = 8·2^{5p}`, halve `[a, b]` `fuel` times. -/
def cMBis (N : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b =>
    let m := (a + b) / 2
    if Nat.ble (15 * m ^ 5) N then cMBis N f m b else cMBis N f a m

/-- An enclosure of `cM = (8/15)^{1/5}` at scale `2^p`, with its bit. -/
def cMI (p : Nat) : DI × Bool :=
  let N := 8 * 2 ^ (5 * p)
  let a := cMBis N (p + 2) 0 (2 ^ p)
  (⟨(a : Int), ((a + 1 : Nat) : Int)⟩, Nat.ble (15 * a ^ 5) N && Nat.ble N (15 * (a + 1) ^ 5))

/-- `σ = 1 − c²` from an enclosure `C` of `c`. -/
def sigDI (p : Nat) (C : DI) : DI := sub (ofInt p 1) (sqI p C)

/-- `q₂ = √(t² − σ)`. -/
def q2DI (p : Nat) (C T : DI) : DI := sqrtNN p (sub (sqI p T) (sigDI p C))

/-- `q₁ = √(t² − c²)`. -/
def q1DI (p : Nat) (C T : DI) : DI := sqrtNN p (sub (sqI p T) (sqI p C))

/-! ## `ψ̃₊` -/

/-- `psipLow = 2 − K/(1 − t²)²`, guarded on a positive divisor. -/
def psipLowDI (p : Nat) (T : DI) : DI × Bool :=
  let D := DI.pow p (sub (ofInt p 1) (sqI p T)) 2
  (sub (ofInt p 2) (divPos p (ofRat p 16 15) D), ile 1 D.lo)

/-- `B = 2 − 3σ + σ/t²`. -/
def bMidDI (p : Nat) (C T : DI) : DI :=
  add (sub (ofInt p 2) (mul p (ofInt p 3) (sigDI p C))) (divPos p (sigDI p C) (sqI p T))

/-- The numerator `σ³(1/t² − (4 − 3/σ))` of `psipMid`'s last term. -/
def nMidDI (p : Nat) (C T : DI) : DI :=
  mul p (DI.pow p (sigDI p C) 3)
    (sub (divPos p (ofInt p 1) (sqI p T)) (sub (ofInt p 4) (divPos p (ofInt p 3) (sigDI p C))))

/-- The denominator `3t⁴c³(2c³ + u₂B)` of `psipMid`'s last term. -/
def dMidDI (p : Nat) (C T : DI) : DI :=
  mul p (mul p (mul p (ofInt p 3) (DI.pow p T 4)) (DI.pow p C 3))
    (add (mul p (ofInt p 2) (DI.pow p C 3)) (mul p (divPos p (q2DI p C T) T) (bMidDI p C T)))

/-- `psipMid` on `T`, guarded on its divisors (`t`, `t²`, `σ` and the cancellation-free
denominator). -/
def psipMidDI (p : Nat) (C T : DI) : DI × Bool :=
  let U := divPos p (q2DI p C T) T
  (sub (add (sub (ofInt p 2) (mul p (ofInt p 3) U)) (DI.pow p U 3))
      (mul p (ofRat p 8 5) (divPos p (nMidDI p C T) (dMidDI p C T))),
    ile 1 T.lo && ile 1 (sqI p T).lo && ile 1 (sigDI p C).lo && ile 1 (dMidDI p C T).lo)

/-- `psipHigh = psipMid + 3u₁ − u₁³ − 3c⁴u₁/t⁴` on `T`. -/
def psipHighDI (p : Nat) (C T : DI) : DI × Bool :=
  let m := psipMidDI p C T
  let U := divPos p (q1DI p C T) T
  let T4 := DI.pow p T 4
  (sub (sub (add m.1 (mul p (ofInt p 3) U)) (DI.pow p U 3))
      (divPos p (mul p (mul p (ofInt p 3) (DI.pow p C 4)) U) T4),
    m.2 && ile 1 T.lo && ile 1 T4.lo)

/-- The branch selection of `psipDI`, from enclosures `C ∋ c` and `S ∋ s₋`. -/
def psipSel (p : Nat) (C S T : DI) : DI × Bool :=
  if ile T.hi S.lo then psipLowDI p T
  else if ile T.hi C.lo then
    if ile (S.hi + 1) T.lo then psipMidDI p C T
    else
      let a := psipLowDI p ⟨T.lo, S.hi⟩
      let b := psipMidDI p C ⟨S.lo, T.hi⟩
      (hull a.1 b.1, a.2 && b.2)
  else if ile (C.hi + 1) T.lo then psipHighDI p C T
  else if ile (S.hi + 1) T.lo then
    let a := psipMidDI p C ⟨T.lo, C.hi⟩
    let b := psipHighDI p C ⟨C.lo, T.hi⟩
    (hull a.1 b.1, a.2 && b.2)
  else (⟨0, 0⟩, false)

/-- `ψ̃₊ = psipC` on an interval `T` (scale `2^p`). -/
def psipDI (p : Nat) (T : DI) : DI × Bool :=
  let c := cMI p
  let r := psipSel p c.1 (sqrtNN p (sigDI p c.1)) T
  (r.1, c.2 && r.2)

/-! ## `uPrim` -/

/-- `arcsin z` from enclosures `A ∋ z` and `Y ∋ √(1 − z²)`: `arccos y` when `z ≥ y`, `−arccos y`
when `−z ≥ y`, else `π/2 − arccos z`; `arccos` is well conditioned in each. -/
def asinYDI (p sl : Nat) (A Y : DI) : DI × Bool :=
  if ile 0 A.lo && ile Y.hi A.lo then acosFastPt p sl Y
  else if ile A.hi 0 && ile Y.hi (isub 0 A.hi) then
    let a := acosFastPt p sl Y
    (neg a.1, a.2)
  else
    let a := acosFastPt p sl A
    (sub (halfPi p) a.1, a.2)

/-- `uPrimLow = (2/π)(t r + arcsin t − K t/r)` at `U`. -/
def uPrimLowDI (p sl : Nat) (U : DI) : DI × Bool :=
  let R := rootR p U
  let a := asinDI p sl U
  (mul p (twoPiInv p) (sub (add (mul p U R) a.1) (mul p (ofRat p 16 15) (divPos p U R))),
    a.2 && ile 1 R.lo && ile 1 (piI p).lo)

/-- The numerator `−σc² r L(t²)` of `uDterm`. -/
def dNumDI (p : Nat) (C U : DI) : DI :=
  let Sg := sigDI p C
  let L := add (sub (mul p (add (sub (ofInt p 24) (mul p (ofInt p 39) Sg))
      (mul p (ofInt p 16) (DI.pow p Sg 2))) (DI.pow p U 4))
      (mul p (mul p Sg (sub (ofInt p 9) (mul p (ofInt p 7) Sg))) (sqI p U))) (DI.pow p Sg 2)
  neg (mul p (mul p (mul p Sg (DI.pow p C 2)) (rootR p U)) L)

/-- The denominator `2t²(q₂((4 − 3σ)t² − σ) + 4c³t³)` of `uDterm`. -/
def dDenDI (p : Nat) (C U : DI) : DI :=
  let Sg := sigDI p C
  mul p (mul p (ofInt p 2) (sqI p U))
    (add (mul p (q2DI p C U) (sub (mul p (sub (ofInt p 4) (mul p (ofInt p 3) Sg)) (sqI p U)) Sg))
      (mul p (mul p (ofInt p 4) (DI.pow p C 3)) (DI.pow p U 3)))

/-- `G = uGmid` at `U` (without the factor `2/π`), guarded on its divisors and `arccos`. -/
def uGmidDI (p sl : Nat) (C U : DI) : DI × Bool :=
  let X := sqI p U
  let Sg := sigDI p C
  let R := rootR p U
  let Q := q2DI p C U
  let as := asinDI p sl U
  let X2 := mul p (ofInt p 2) X
  let E := divPos p (mul p (mul p Q R) (sub X2 Sg)) X2
  let D := divPos p (dNumDI p C U) (dDenDI p C U)
  let Om := sub (ofInt p 1) Sg
  let A1 := divPos p (sub (sub X2 (ofInt p 1)) Sg) Om
  let Y1 := divPos p (mul p (mul p (ofInt p 2) R) Q) Om
  let a1 := asinYDI p sl A1 Y1
  let OX := mul p Om X
  let A2 := divPos p (sub (mul p (add (ofInt p 1) Sg) X) (mul p (ofInt p 2) Sg)) OX
  let Y2 := divPos p (mul p (mul p (mul p (ofInt p 2) (sqrtNN p Sg)) R) Q) OX
  let a2 := asinYDI p sl A2 Y2
  let k := divNat (mul p (mul p Sg (sqrtNN p Sg)) (sub (ofInt p 5) (mul p (ofInt p 3) Sg))) 4
  (add (sub (add (sub (add (mul p U R) as.1) E) D) (divNat (add a1.1 (halfPi p)) 2))
      (mul p k (add a2.1 (halfPi p))),
    ile 1 X2.lo && ile 1 (dDenDI p C U).lo && ile 1 Om.lo && ile 1 OX.lo && as.2 && a1.2 && a2.2)

/-- `G₁ = uGone` at `U`, guarded on its divisors and `arccos`. -/
def uGoneDI (p sl : Nat) (C U : DI) : DI × Bool :=
  let X := sqI p U
  let C2 := sqI p C
  let Sg := sigDI p C
  let R := rootR p U
  let Q := q1DI p C U
  let U4 := mul p (ofInt p 8) (DI.pow p U 4)
  let P := add (sub (mul p (ofInt p 8) (DI.pow p U 4))
      (mul p (add (mul p (ofInt p 7) C2) (mul p (ofInt p 3) (DI.pow p C 4))) X))
      (mul p (ofInt p 6) (DI.pow p C 4))
  let E := divPos p (mul p (mul p Q R) P) U4
  let Om := sub (ofInt p 1) C2
  let B1 := divPos p (sub (sub (mul p (ofInt p 2) X) (ofInt p 1)) C2) Om
  let Z1 := divPos p (mul p (mul p (ofInt p 2) R) Q) Om
  let b1 := asinYDI p sl B1 Z1
  let SX := mul p Sg X
  let B2 := divPos p (sub (mul p (add (ofInt p 1) C2) X) (mul p (ofInt p 2) C2)) SX
  let Z2 := divPos p (mul p (mul p (mul p (ofInt p 2) C) R) Q) SX
  let b2 := asinYDI p sl B2 Z2
  let k := divNat (mul p C (add (add (ofInt p 8) (mul p (ofInt p 4) Sg))
      (mul p (ofInt p 3) (DI.pow p Sg 2)))) 16
  (sub (add E (divNat (add b1.1 (halfPi p)) 2)) (mul p k (add b2.1 (halfPi p))),
    ile 1 U4.lo && ile 1 Om.lo && ile 1 SX.lo && b1.2 && b2.2)

/-- The branch selection of `uPrimDI`, from enclosures `C ∋ c` and `S ∋ s₋`; `false` on an
interval that meets `S` or `C` (the generator puts no node or cut there). -/
def uPrimSel (p sl : Nat) (C S U : DI) : DI × Bool :=
  if ile U.hi S.lo then uPrimLowDI p sl U
  else if ile (S.hi + 1) U.lo && ile U.hi C.lo then
    let g := uGmidDI p sl C U
    (mul p (twoPiInv p) g.1, g.2 && ile 1 U.lo && ile 1 (piI p).lo)
  else if ile (C.hi + 1) U.lo then
    let g := uGmidDI p sl C U
    let g1 := uGoneDI p sl C U
    (mul p (twoPiInv p) (add g.1 g1.1), g.2 && g1.2 && ile 1 U.lo && ile 1 (piI p).lo)
  else (⟨0, 0⟩, false)

/-- `uPrim` at an interval `U` (scale `2^p`, `arccos` slack `sl`). -/
def uPrimDI (p sl : Nat) (U : DI) : DI × Bool :=
  let c := cMI p
  let r := uPrimSel p sl c.1 (sqrtNN p (sigDI p c.1)) U
  (r.1, c.2 && r.2)

/-! ## Soundness: the constants -/

variable {p : ℕ}

private theorem aux_p5we_eq {I : DI} {x y : ℝ} (h : Mem p I x) (e : x = y) : Mem p I y :=
  e ▸ h

private theorem aux_p5we_pos {I : DI} (h : ile 1 I.lo = true) : 0 < I.lo := by
  have := (ile_iff _ _).1 h; omega

private theorem aux_p5we_lt {a b : Int} (h : ile (a + 1) b = true) : a < b := by
  have := (ile_iff _ _).1 h; omega

private lemma aux_p5we_c5 : cM ^ 5 = 8 / 15 := by
  unfold cM
  rw [show (1 : ℝ) / 5 = ((5 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

private lemma aux_p5we_c0 : 0 < cM := by unfold cM; positivity

private lemma aux_p5we_c1 : cM < 1 := by
  by_contra h
  have := pow_le_pow_left₀ zero_le_one (not_lt.1 h) 5
  rw [one_pow, aux_p5we_c5] at this
  norm_num at this

/-- `c² > 1/2`: otherwise `c⁵ ≤ 1/4 < 8/15`. -/
private lemma aux_p5we_c_sq : 1 / 2 < cM ^ 2 := by
  have h0 := aux_p5we_c0
  by_contra h
  replace h := not_lt.1 h
  have h4 : cM ^ 4 ≤ 1 / 4 := by nlinarith
  have hc1 : cM ≤ 1 := aux_p5we_c1.le
  have : cM ^ 5 ≤ 1 / 4 := by
    calc cM ^ 5 = cM * cM ^ 4 := by ring
      _ ≤ 1 * (1 / 4) := mul_le_mul hc1 h4 (by positivity) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [aux_p5we_c5]

private lemma aux_p5we_sig : sigM = 1 - cM ^ 2 := rfl

private lemma aux_p5we_sig0 : 0 < sigM := by
  rw [aux_p5we_sig]; nlinarith [aux_p5we_c0, aux_p5we_c1]

private lemma aux_p5we_sig1 : sigM < 1 := by
  rw [aux_p5we_sig]; nlinarith [aux_p5we_c0]

/-- `s₋ < c`, from `σ < 1/2 < c²`. -/
private lemma aux_p5we_s_lt_c : √sigM < cM :=
  calc √sigM < √(cM ^ 2) :=
        Real.sqrt_lt_sqrt aux_p5we_sig0.le (by rw [aux_p5we_sig]; linarith [aux_p5we_c_sq])
    _ = cM := Real.sqrt_sq aux_p5we_c0.le

/-- `t > s₋ ≥ 0` gives `σ < t²`. -/
private lemma aux_p5we_sig_lt_sq {t : ℝ} (ht : √sigM < t) : sigM < t ^ 2 := by
  have := pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) two_ne_zero
  rwa [Real.sq_sqrt aux_p5we_sig0.le] at this

theorem mem_cMI {p : ℕ} (h : (cMI p).2 = true) : Mem p (cMI p).1 cM := by
  unfold cMI at h ⊢
  dsimp only at h ⊢
  generalize cMBis (8 * 2 ^ (5 * p)) (p + 2) 0 (2 ^ p) = a at h ⊢
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h2p := twoPow_cast_pos p
  have hc0 := aux_p5we_c0
  have hc5 := aux_p5we_c5
  have e5 : ((2 : ℝ) ^ p) ^ 5 = (2 : ℝ) ^ (5 * p) := by rw [← pow_mul, mul_comm]
  have r1 : (15 : ℝ) * (a : ℝ) ^ 5 ≤ 8 * (2 : ℝ) ^ (5 * p) := by exact_mod_cast h1
  have r2 : 8 * (2 : ℝ) ^ (5 * p) ≤ 15 * ((a : ℝ) + 1) ^ 5 := by exact_mod_cast h2
  unfold Mem
  push_cast
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / 2 ^ p := by positivity
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hc0.le ?_
    rw [hc5, div_pow, e5, div_le_iff₀ (by positivity)]
    linarith
  · refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [hc5, div_pow, e5, le_div_iff₀ (by positivity)]
    linarith

theorem mem_sigDI {C : DI} (hC : Mem p C cM) : Mem p (sigDI p C) sigM :=
  aux_p5we_eq (mem_sub (mem_ofInt p 1) (mem_sqI hC)) (by rw [aux_p5we_sig]; push_cast; ring)

theorem mem_q2DI {C T : DI} {t : ℝ} (hC : Mem p C cM) (hT : Mem p T t) :
    Mem p (q2DI p C T) (√(t ^ 2 - sigM)) :=
  mem_sqrtNN (mem_sub (mem_sqI hT) (mem_sigDI hC))

theorem mem_q1DI {C T : DI} {t : ℝ} (hC : Mem p C cM) (hT : Mem p T t) :
    Mem p (q1DI p C T) (√(t ^ 2 - cM ^ 2)) :=
  mem_sqrtNN (mem_sub (mem_sqI hT) (mem_sqI hC))

/-! ## Soundness: `ψ̃₊` -/

theorem mem_psipLowDI {T : DI} {t : ℝ} (hT : Mem p T t) (hg : (psipLowDI p T).2 = true) :
    Mem p (psipLowDI p T).1 (psipLow t) := by
  simp only [psipLowDI] at hg ⊢
  refine aux_p5we_eq (mem_sub (mem_ofInt p 2) (mem_divPos (aux_p5we_pos hg)
    (mem_ofRat p 16 (den := 15) (by norm_num))
    (mem_pow (mem_sub (mem_ofInt p 1) (mem_sqI hT)) 2))) ?_
  simp only [psipLow]
  push_cast
  ring

/-- `psipMidDI` encloses `psipMid t` at every real `t ∈ T`. -/
theorem mem_psipMidDI {C T : DI} {t : ℝ} (hC : Mem p C cM) (hT : Mem p T t)
    (hg : (psipMidDI p C T).2 = true) : Mem p (psipMidDI p C T).1 (psipMid t) := by
  simp only [psipMidDI, Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
  have hS := mem_sigDI hC
  have hX := mem_sqI hT
  have hU : Mem p (divPos p (q2DI p C T) T) (√(t ^ 2 - sigM) / t) :=
    mem_divPos (aux_p5we_pos g1) (mem_q2DI hC hT) hT
  have hB : Mem p (bMidDI p C T) (2 - 3 * sigM + sigM / t ^ 2) :=
    aux_p5we_eq (mem_add (mem_sub (mem_ofInt p 2) (mem_mul (mem_ofInt p 3) hS))
      (mem_divPos (aux_p5we_pos g2) hS hX)) (by push_cast; ring)
  have hN : Mem p (nMidDI p C T) (sigM ^ 3 * (1 / t ^ 2 - (4 - 3 / sigM))) :=
    aux_p5we_eq (mem_mul (mem_pow hS 3) (mem_sub (mem_divPos (aux_p5we_pos g2) (mem_ofInt p 1) hX)
      (mem_sub (mem_ofInt p 4) (mem_divPos (aux_p5we_pos g3) (mem_ofInt p 3) hS))))
      (by push_cast; ring)
  have hD : Mem p (dMidDI p C T) (3 * t ^ 4 * cM ^ 3 * (2 * cM ^ 3 +
      √(t ^ 2 - sigM) / t * (2 - 3 * sigM + sigM / t ^ 2))) :=
    aux_p5we_eq (mem_mul (mem_mul (mem_mul (mem_ofInt p 3) (mem_pow hT 4)) (mem_pow hC 3))
      (mem_add (mem_mul (mem_ofInt p 2) (mem_pow hC 3)) (mem_mul hU hB))) (by push_cast; ring)
  refine aux_p5we_eq (mem_sub (mem_add (mem_sub (mem_ofInt p 2) (mem_mul (mem_ofInt p 3) hU))
    (mem_pow hU 3)) (mem_mul (mem_ofRat p 8 (den := 5) (by norm_num))
      (mem_divPos (aux_p5we_pos g4) hN hD))) ?_
  simp only [psipMid]
  push_cast
  ring

/-- `psipHighDI` encloses `psipHigh t` at every real `t ∈ T`. -/
theorem mem_psipHighDI {C T : DI} {t : ℝ} (hC : Mem p C cM) (hT : Mem p T t)
    (hg : (psipHighDI p C T).2 = true) : Mem p (psipHighDI p C T).1 (psipHigh t) := by
  simp only [psipHighDI, Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨g1, g2⟩, g3⟩ := hg
  have hU : Mem p (divPos p (q1DI p C T) T) (√(t ^ 2 - cM ^ 2) / t) :=
    mem_divPos (aux_p5we_pos g2) (mem_q1DI hC hT) hT
  refine aux_p5we_eq (mem_sub (mem_sub (mem_add (mem_psipMidDI hC hT g1)
    (mem_mul (mem_ofInt p 3) hU)) (mem_pow hU 3)) (mem_divPos (aux_p5we_pos g3)
      (mem_mul (mem_mul (mem_ofInt p 3) (mem_pow hC 4)) hU) (mem_pow hT 4))) ?_
  simp only [psipHigh]
  push_cast
  ring

private lemma aux_p5we_psipC_low {t : ℝ} (h : t ≤ √sigM) : psipC t = psipLow t :=
  ite_eq_left h

private lemma aux_p5we_psipC_mid {t : ℝ} (h1 : √sigM < t) (h2 : t ≤ cM) :
    psipC t = psipMid t :=
  (ite_eq_right (not_le.2 h1)).trans (ite_eq_left h2)

private lemma aux_p5we_psipC_high {t : ℝ} (h : cM < t) : psipC t = psipHigh t :=
  (ite_eq_right (not_le.2 (aux_p5we_s_lt_c.trans h))).trans (ite_eq_right (not_le.2 h))

theorem mem_psipSel {C S T : DI} {t : ℝ} (hC : Mem p C cM) (hS : Mem p S (√sigM))
    (hT : Mem p T t) (h : (psipSel p C S T).2 = true) : Mem p (psipSel p C S T).1 (psipC t) := by
  unfold psipSel at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4 h5
  · rw [aux_p5we_psipC_low (hT.le_of_hi_le hS ((ile_iff _ _).1 h1))]
    exact mem_psipLowDI hT h
  · rw [aux_p5we_psipC_mid (hS.lt_of_hi_lt hT (aux_p5we_lt h3))
      (hT.le_of_hi_le hC ((ile_iff _ _).1 h2))]
    exact mem_psipMidDI hC hT h
  · dsimp only at h ⊢
    rw [Bool.and_eq_true] at h
    rcases le_or_gt t (√sigM) with ht | ht
    · rw [aux_p5we_psipC_low ht]
      exact mem_hull_left (mem_psipLowDI ⟨hT.1, ht.trans hS.2⟩ h.1)
    · rw [aux_p5we_psipC_mid ht (hT.le_of_hi_le hC ((ile_iff _ _).1 h2))]
      exact mem_hull_right (mem_psipMidDI hC ⟨hS.1.trans ht.le, hT.2⟩ h.2)
  · rw [aux_p5we_psipC_high (hC.lt_of_hi_lt hT (aux_p5we_lt h4))]
    exact mem_psipHighDI hC hT h
  · dsimp only at h ⊢
    rw [Bool.and_eq_true] at h
    have hs : √sigM < t := hS.lt_of_hi_lt hT (aux_p5we_lt h5)
    rcases le_or_gt t cM with ht | ht
    · rw [aux_p5we_psipC_mid hs ht]
      exact mem_hull_left (mem_psipMidDI hC ⟨hT.1, ht.trans hC.2⟩ h.1)
    · rw [aux_p5we_psipC_high ht]
      exact mem_hull_right (mem_psipHighDI hC ⟨hC.1.trans ht.le, hT.2⟩ h.2)

theorem mem_psipDI {p : ℕ} {T : DI} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hT : Mem p T t)
    (h : (psipDI p T).2 = true) : Mem p (psipDI p T).1 (psipC t) := by
  -- the enclosure holds at every real `t ∈ T`; the range `[0, 1]` is not needed
  have _ := ht0
  have _ := ht1
  simp only [psipDI, Bool.and_eq_true] at h ⊢
  have hC := mem_cMI h.1
  exact mem_psipSel hC (mem_sqrtNN (mem_sigDI hC)) hT h.2

/-! ## Soundness: `uPrim` -/

/-- `asinYDI` encloses `arcsin z` when `Y` encloses some `y ≥ 0` with `y² + z² = 1`. -/
theorem mem_asinYDI {sl : ℕ} {A Y : DI} {z y : ℝ} (hA : Mem p A z) (hY : Mem p Y y)
    (hy0 : 0 ≤ y) (hy : y ^ 2 + z ^ 2 = 1) (hg : (asinYDI p sl A Y).2 = true) :
    Mem p (asinYDI p sl A Y).1 (Real.arcsin z) := by
  have hyz : √(1 - z ^ 2) = y := by
    rw [show 1 - z ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy0]
  unfold asinYDI at hg ⊢
  split_ifs at hg ⊢ with h1 h2
  · rw [Bool.and_eq_true] at h1
    have hz0 : 0 ≤ z := hA.nonneg_of_lo_nonneg ((ile_iff _ _).1 h1.1)
    rw [Real.arcsin_eq_arccos hz0, hyz]
    exact mem_acosFastPt hY hg
  · rw [Bool.and_eq_true] at h2
    dsimp only at hg ⊢
    have hz0 : z ≤ 0 := by
      have := hA.2
      have h0 : ((A.hi : ℤ) : ℝ) / 2 ^ p ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (ile_iff _ _).1 h2.1) (by positivity)
      linarith
    have e : Real.arcsin z = -Real.arccos y := by
      rw [← neg_neg z, Real.arcsin_neg, Real.arcsin_eq_arccos (neg_nonneg.2 hz0), neg_sq, hyz]
    rw [e]
    exact mem_neg (mem_acosFastPt hY hg)
  · dsimp only at hg ⊢
    exact aux_p5we_eq (mem_sub (mem_halfPi p) (mem_acosFastPt hA hg))
      (Real.arcsin_eq_pi_div_two_sub_arccos _).symm

/-- The first kind of `arcsin` argument: `z = (2v − 1 − κ)/(1 − κ)`, `y = 2rq/(1 − κ)`. -/
private lemma aux_p5we_yA {κ v r q : ℝ} (hκ : κ < 1) (hr : r ^ 2 = 1 - v) (hq : q ^ 2 = v - κ) :
    (2 * r * q / (1 - κ)) ^ 2 + ((2 * v - 1 - κ) / (1 - κ)) ^ 2 = 1 := by
  have h : 1 - κ ≠ 0 := by linarith
  simp only [div_pow, mul_pow, hr, hq]
  field_simp
  ring

/-- The second kind: `z = ((1 + κ)v − 2κ)/((1 − κ)v)`, `y = 2krq/((1 − κ)v)`, `k² = κ`. -/
private lemma aux_p5we_yB {κ k v r q : ℝ} (hκ : κ < 1) (hv : v ≠ 0) (hk : k ^ 2 = κ)
    (hr : r ^ 2 = 1 - v) (hq : q ^ 2 = v - κ) :
    (2 * k * r * q / ((1 - κ) * v)) ^ 2 + (((1 + κ) * v - 2 * κ) / ((1 - κ) * v)) ^ 2 = 1 := by
  have h : 1 - κ ≠ 0 := by linarith
  simp only [div_pow, mul_pow, hk, hr, hq]
  field_simp
  ring

theorem mem_uPrimLowDI {sl : ℕ} {U : DI} {t : ℝ} (hU : Mem p U t)
    (hg : (uPrimLowDI p sl U).2 = true) : Mem p (uPrimLowDI p sl U).1 (uPrimLow t) := by
  simp only [uPrimLowDI, Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨g1, g2⟩, g3⟩ := hg
  have hR := mem_rootR hU
  refine aux_p5we_eq (mem_mul (mem_twoPiInv g3) (mem_sub (mem_add (mem_mul hU hR)
    (mem_asinDI hU g1)) (mem_mul (mem_ofRat p 16 (den := 15) (by norm_num))
      (mem_divPos (aux_p5we_pos g2) hU hR)))) ?_
  simp only [uPrimLow]
  push_cast
  ring

theorem mem_dTermDI {C U : DI} {t : ℝ} (hC : Mem p C cM) (hU : Mem p U t)
    (hg : ile 1 (dDenDI p C U).lo = true) :
    Mem p (divPos p (dNumDI p C U) (dDenDI p C U)) (uDterm t) := by
  have hS := mem_sigDI hC
  have hX := mem_sqI hU
  have hN := mem_neg (mem_mul (mem_mul (mem_mul hS (mem_pow hC 2)) (mem_rootR hU))
    (mem_add (mem_sub (mem_mul (mem_add (mem_sub (mem_ofInt p 24) (mem_mul (mem_ofInt p 39) hS))
      (mem_mul (mem_ofInt p 16) (mem_pow hS 2))) (mem_pow hU 4))
      (mem_mul (mem_mul hS (mem_sub (mem_ofInt p 9) (mem_mul (mem_ofInt p 7) hS))) hX))
      (mem_pow hS 2)))
  have hD := mem_mul (mem_mul (mem_ofInt p 2) hX)
    (mem_add (mem_mul (mem_q2DI hC hU) (mem_sub (mem_mul (mem_sub (mem_ofInt p 4)
      (mem_mul (mem_ofInt p 3) hS)) hX) hS))
      (mem_mul (mem_mul (mem_ofInt p 4) (mem_pow hC 3)) (mem_pow hU 3)))
  refine aux_p5we_eq (mem_divPos (aux_p5we_pos hg) hN hD) ?_
  simp only [uDterm]
  push_cast
  ring

/-- `uGmidDI` encloses `uGmid t` for `σ ≤ t² ≤ 1` (the guards give `t > 0`). -/
theorem mem_uGmidDI {sl : ℕ} {C U : DI} {t : ℝ} (hC : Mem p C cM) (hU : Mem p U t)
    (ht : sigM ≤ t ^ 2) (ht1 : t ^ 2 ≤ 1) (hu : ile 1 U.lo = true)
    (hg : (uGmidDI p sl C U).2 = true) : Mem p (uGmidDI p sl C U).1 (uGmid t) := by
  simp only [uGmidDI, Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, gas⟩, ga1⟩, ga2⟩ := hg
  have ht0 : 0 < t := hU.pos_of_lo_pos (aux_p5we_pos hu)
  have hS := mem_sigDI hC
  have hX := mem_sqI hU
  have hR := mem_rootR hU
  have hQ := mem_q2DI hC hU
  have hr2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hq2 : √(t ^ 2 - sigM) ^ 2 = t ^ 2 - sigM := Real.sq_sqrt (by linarith)
  have hX2 : Mem p (mul p (ofInt p 2) (sqI p U)) (2 * t ^ 2) :=
    aux_p5we_eq (mem_mul (mem_ofInt p 2) hX) (by push_cast; ring)
  have hOm : Mem p (sub (ofInt p 1) (sigDI p C)) (1 - sigM) :=
    aux_p5we_eq (mem_sub (mem_ofInt p 1) hS) (by push_cast; ring)
  have hOX : Mem p (mul p (sub (ofInt p 1) (sigDI p C)) (sqI p U)) ((1 - sigM) * t ^ 2) :=
    mem_mul hOm hX
  have hE := mem_divPos (aux_p5we_pos g1) (mem_mul (mem_mul hQ hR) (mem_sub hX2 hS)) hX2
  have hA1 : Mem p (divPos p (sub (sub (mul p (ofInt p 2) (sqI p U)) (ofInt p 1)) (sigDI p C))
      (sub (ofInt p 1) (sigDI p C))) ((2 * t ^ 2 - 1 - sigM) / (1 - sigM)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g3) (mem_sub (mem_sub hX2 (mem_ofInt p 1)) hS) hOm)
      (by push_cast; ring)
  have hY1 : Mem p (divPos p (mul p (mul p (ofInt p 2) (rootR p U)) (q2DI p C U))
      (sub (ofInt p 1) (sigDI p C))) (2 * √(1 - t ^ 2) * √(t ^ 2 - sigM) / (1 - sigM)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g3) (mem_mul (mem_mul (mem_ofInt p 2) hR) hQ) hOm)
      (by push_cast; ring)
  have hA2 : Mem p (divPos p (sub (mul p (add (ofInt p 1) (sigDI p C)) (sqI p U))
      (mul p (ofInt p 2) (sigDI p C))) (mul p (sub (ofInt p 1) (sigDI p C)) (sqI p U)))
      (((1 + sigM) * t ^ 2 - 2 * sigM) / ((1 - sigM) * t ^ 2)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g4) (mem_sub (mem_mul (mem_add (mem_ofInt p 1) hS) hX)
      (mem_mul (mem_ofInt p 2) hS)) hOX) (by push_cast; ring)
  have hY2 : Mem p (divPos p (mul p (mul p (mul p (ofInt p 2) (sqrtNN p (sigDI p C))) (rootR p U))
      (q2DI p C U)) (mul p (sub (ofInt p 1) (sigDI p C)) (sqI p U)))
      (2 * √sigM * √(1 - t ^ 2) * √(t ^ 2 - sigM) / ((1 - sigM) * t ^ 2)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g4) (mem_mul (mem_mul (mem_mul (mem_ofInt p 2)
      (mem_sqrtNN hS)) hR) hQ) hOX) (by push_cast; ring)
  have hσ1 := aux_p5we_sig1
  have hσ0 := aux_p5we_sig0
  have ha1 := mem_asinYDI hA1 hY1 (div_nonneg (by positivity) (by linarith))
    (aux_p5we_yA hσ1 hr2 hq2) ga1
  have ha2 := mem_asinYDI hA2 hY2
    (div_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg t)))
    (aux_p5we_yB hσ1 (pow_ne_zero 2 ht0.ne') (Real.sq_sqrt hσ0.le) hr2 hq2) ga2
  have hk := mem_divNat (n := 4) (by norm_num) (mem_mul (mem_mul hS (mem_sqrtNN hS))
    (mem_sub (mem_ofInt p 5) (mem_mul (mem_ofInt p 3) hS)))
  refine aux_p5we_eq (mem_add (mem_sub (mem_add (mem_sub (mem_add (mem_mul hU hR)
    (mem_asinDI hU gas)) hE) (mem_dTermDI hC hU g2))
    (mem_divNat (n := 2) (by norm_num) (mem_add ha1 (mem_halfPi p))))
    (mem_mul hk (mem_add ha2 (mem_halfPi p)))) ?_
  simp only [uGmid]
  push_cast
  ring

/-- `uGoneDI` encloses `uGone t` for `c² ≤ t² ≤ 1` (the guards give `t > 0`). -/
theorem mem_uGoneDI {sl : ℕ} {C U : DI} {t : ℝ} (hC : Mem p C cM) (hU : Mem p U t)
    (ht : cM ^ 2 ≤ t ^ 2) (ht1 : t ^ 2 ≤ 1) (hu : ile 1 U.lo = true)
    (hg : (uGoneDI p sl C U).2 = true) : Mem p (uGoneDI p sl C U).1 (uGone t) := by
  simp only [uGoneDI, Bool.and_eq_true] at hg ⊢
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, gb1⟩, gb2⟩ := hg
  have ht0 : 0 < t := hU.pos_of_lo_pos (aux_p5we_pos hu)
  have hS := mem_sigDI hC
  have hX := mem_sqI hU
  have hC2 := mem_sqI hC
  have hR := mem_rootR hU
  have hQ := mem_q1DI hC hU
  have hr2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hq2 : √(t ^ 2 - cM ^ 2) ^ 2 = t ^ 2 - cM ^ 2 := Real.sq_sqrt (by linarith)
  have hOm : Mem p (sub (ofInt p 1) (sqI p C)) (1 - cM ^ 2) :=
    aux_p5we_eq (mem_sub (mem_ofInt p 1) hC2) (by push_cast; ring)
  have hSX : Mem p (mul p (sigDI p C) (sqI p U)) (sigM * t ^ 2) := mem_mul hS hX
  have hE := mem_divPos (aux_p5we_pos g1) (mem_mul (mem_mul hQ hR)
    (mem_add (mem_sub (mem_mul (mem_ofInt p 8) (mem_pow hU 4))
      (mem_mul (mem_add (mem_mul (mem_ofInt p 7) hC2) (mem_mul (mem_ofInt p 3) (mem_pow hC 4)))
        hX)) (mem_mul (mem_ofInt p 6) (mem_pow hC 4))))
    (mem_mul (mem_ofInt p 8) (mem_pow hU 4))
  have hB1 : Mem p (divPos p (sub (sub (mul p (ofInt p 2) (sqI p U)) (ofInt p 1)) (sqI p C))
      (sub (ofInt p 1) (sqI p C))) ((2 * t ^ 2 - 1 - cM ^ 2) / (1 - cM ^ 2)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g2) (mem_sub (mem_sub (mem_mul (mem_ofInt p 2) hX)
      (mem_ofInt p 1)) hC2) hOm) (by push_cast; ring)
  have hZ1 : Mem p (divPos p (mul p (mul p (ofInt p 2) (rootR p U)) (q1DI p C U))
      (sub (ofInt p 1) (sqI p C))) (2 * √(1 - t ^ 2) * √(t ^ 2 - cM ^ 2) / (1 - cM ^ 2)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g2) (mem_mul (mem_mul (mem_ofInt p 2) hR) hQ) hOm)
      (by push_cast; ring)
  have hB2 : Mem p (divPos p (sub (mul p (add (ofInt p 1) (sqI p C)) (sqI p U))
      (mul p (ofInt p 2) (sqI p C))) (mul p (sigDI p C) (sqI p U)))
      (((1 + cM ^ 2) * t ^ 2 - 2 * cM ^ 2) / (sigM * t ^ 2)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g3) (mem_sub (mem_mul (mem_add (mem_ofInt p 1) hC2) hX)
      (mem_mul (mem_ofInt p 2) hC2)) hSX) (by push_cast; ring)
  have hZ2 : Mem p (divPos p (mul p (mul p (mul p (ofInt p 2) C) (rootR p U)) (q1DI p C U))
      (mul p (sigDI p C) (sqI p U)))
      (2 * cM * √(1 - t ^ 2) * √(t ^ 2 - cM ^ 2) / (sigM * t ^ 2)) :=
    aux_p5we_eq (mem_divPos (aux_p5we_pos g3) (mem_mul (mem_mul (mem_mul (mem_ofInt p 2) hC) hR)
      hQ) hSX) (by push_cast; ring)
  have hc0 := aux_p5we_c0
  have hc1 : cM ^ 2 < 1 := by nlinarith [aux_p5we_c1]
  have hσ0 := aux_p5we_sig0
  have hb1 := mem_asinYDI hB1 hZ1 (div_nonneg (by positivity) (by linarith))
    (aux_p5we_yA hc1 hr2 hq2) gb1
  have hyB := aux_p5we_yB hc1 (pow_ne_zero 2 ht0.ne') rfl hr2 hq2
  rw [← aux_p5we_sig] at hyB
  have hb2 := mem_asinYDI hB2 hZ2 (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    hc0.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (mul_nonneg hσ0.le (sq_nonneg t))) hyB gb2
  have hk := mem_divNat (n := 16) (by norm_num) (mem_mul hC (mem_add (mem_add (mem_ofInt p 8)
    (mem_mul (mem_ofInt p 4) hS)) (mem_mul (mem_ofInt p 3) (mem_pow hS 2))))
  refine aux_p5we_eq (mem_sub (mem_add hE
    (mem_divNat (n := 2) (by norm_num) (mem_add hb1 (mem_halfPi p))))
    (mem_mul hk (mem_add hb2 (mem_halfPi p)))) ?_
  simp only [uGone]
  push_cast
  ring

private lemma aux_p5we_uPrim_low {t : ℝ} (h : t ≤ √sigM) : uPrim t = uPrimLow t :=
  ite_eq_left h

private lemma aux_p5we_uPrim_mid {t : ℝ} (h1 : √sigM < t) (h2 : t ≤ cM) :
    uPrim t = uPrimMid t :=
  (ite_eq_right (not_le.2 h1)).trans (ite_eq_left h2)

private lemma aux_p5we_uPrim_high {t : ℝ} (h : cM < t) : uPrim t = uPrimHigh t :=
  (ite_eq_right (not_le.2 (aux_p5we_s_lt_c.trans h))).trans (ite_eq_right (not_le.2 h))

theorem mem_uPrimSel {sl : ℕ} {C S U : DI} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hC : Mem p C cM) (hS : Mem p S (√sigM)) (hU : Mem p U x)
    (h : (uPrimSel p sl C S U).2 = true) : Mem p (uPrimSel p sl C S U).1 (uPrim x) := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  unfold uPrimSel at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · rw [aux_p5we_uPrim_low (hU.le_of_hi_le hS ((ile_iff _ _).1 h1))]
    exact mem_uPrimLowDI hU h
  · dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h h2
    obtain ⟨⟨g, gu⟩, gπ⟩ := h
    have hs : √sigM < x := hS.lt_of_hi_lt hU (aux_p5we_lt h2.1)
    rw [aux_p5we_uPrim_mid hs (hU.le_of_hi_le hC ((ile_iff _ _).1 h2.2))]
    exact mem_mul (mem_twoPiInv gπ) (mem_uGmidDI hC hU (aux_p5we_sig_lt_sq hs).le hx2 gu g)
  · dsimp only at h ⊢
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨g, g1⟩, gu⟩, gπ⟩ := h
    have hc : cM < x := hC.lt_of_hi_lt hU (aux_p5we_lt h3)
    have hs : √sigM < x := aux_p5we_s_lt_c.trans hc
    rw [aux_p5we_uPrim_high hc]
    exact mem_mul (mem_twoPiInv gπ) (mem_add
      (mem_uGmidDI hC hU (aux_p5we_sig_lt_sq hs).le hx2 gu g)
      (mem_uGoneDI hC hU (pow_le_pow_left₀ aux_p5we_c0.le hc.le 2) hx2 gu g1))

theorem mem_uPrimDI {p sl : ℕ} {U : DI} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hU : Mem p U x)
    (h : (uPrimDI p sl U).2 = true) : Mem p (uPrimDI p sl U).1 (uPrim x) := by
  simp only [uPrimDI, Bool.and_eq_true] at h ⊢
  have hC := mem_cMI h.1
  exact mem_uPrimSel hx0 hx1 hC (mem_sqrtNN (mem_sigDI hC)) hU h.2

end Sausage.Small.P55
