import SausageLean.Cert.Dyadic
import SausageLean.Cert.TrkDyadic

/-!
# The Mathlib-free copies ARE the originals (lane `leandeep`; DEEP-PLAN §2.6)

`Cert/TrkDyadic.lean` repeats the DEFINITIONS of `Cert/Dyadic.lean` verbatim so that the kernel
run imports no Mathlib. This file (which imports both) is where the semantics return: every copy
is DEFINITIONALLY the original (`rfl`), and the originals' `mem_*` lemmas transfer by rewriting.
The first consumer is the soundness chain of DEEP-PLAN §2.1 item 9 (`TrkLeaf`'s arithmetic
encloses the real quantities), which is NOT written yet; this file is the bridge it will stand on.
-/

namespace Sausage.Cert.Trk

theorem twoPow_eq : Trk.twoPow = Sausage.Cert.twoPow := rfl
theorem fdiv_eq : Trk.fdiv = Sausage.Cert.fdiv := rfl
theorem cdiv_eq : Trk.cdiv = Sausage.Cert.cdiv := rfl
theorem isub_eq : Trk.isub = Sausage.Cert.isub := by
  funext a b; cases a <;> cases b <;> rfl
theorem ile_eq : Trk.ile = Sausage.Cert.ile := by
  funext a b; cases a <;> cases b <;> rfl
theorem imin_eq : Trk.imin = Sausage.Cert.imin := by
  funext a b; simp only [Trk.imin, Sausage.Cert.imin, ile_eq]
theorem imax_eq : Trk.imax = Sausage.Cert.imax := by
  funext a b; simp only [Trk.imax, Sausage.Cert.imax, ile_eq]
theorem sqrtIter_eq : Trk.sqrtIter = Sausage.Cert.DI.sqrtIter := by
  funext n f
  induction f with
  | zero => funext x; rfl
  | succ f ih => funext x; simp only [Trk.sqrtIter, Sausage.Cert.DI.sqrtIter, ih]
theorem sqrtStart_eq : Trk.sqrtStart = Sausage.Cert.DI.sqrtStart := rfl
theorem sqrtLo_eq : Trk.sqrtLo = Sausage.Cert.DI.sqrtLo := by
  funext n; simp only [Trk.sqrtLo, Sausage.Cert.DI.sqrtLo, sqrtIter_eq, sqrtStart_eq]
theorem sqrtHi_eq : Trk.sqrtHi = Sausage.Cert.DI.sqrtHi := by
  funext n; simp only [Trk.sqrtHi, Sausage.Cert.DI.sqrtHi, sqrtIter_eq, sqrtStart_eq]

/-- The copied interval type, as the original. -/
def DI.toOrig (I : Trk.DI) : Sausage.Cert.DI := ⟨I.lo, I.hi⟩

/-- Membership for the copy: through the original's `Mem`. -/
def DI.Mem (p : Nat) (I : Trk.DI) (x : ℝ) : Prop := Sausage.Cert.DI.Mem p I.toOrig x

theorem toOrig_add (I J : Trk.DI) :
    (Trk.DI.add I J).toOrig = Sausage.Cert.DI.add I.toOrig J.toOrig := rfl
theorem toOrig_sub (I J : Trk.DI) :
    (Trk.DI.sub I J).toOrig = Sausage.Cert.DI.sub I.toOrig J.toOrig := by
  simp only [Trk.DI.sub, Sausage.Cert.DI.sub, DI.toOrig, isub_eq]
theorem toOrig_minI (I J : Trk.DI) :
    (Trk.DI.minI I J).toOrig = Sausage.Cert.DI.minI I.toOrig J.toOrig := by
  simp only [Trk.DI.minI, Sausage.Cert.DI.minI, DI.toOrig, imin_eq]
theorem toOrig_maxI (I J : Trk.DI) :
    (Trk.DI.maxI I J).toOrig = Sausage.Cert.DI.maxI I.toOrig J.toOrig := by
  simp only [Trk.DI.maxI, Sausage.Cert.DI.maxI, DI.toOrig, imax_eq]
theorem toOrig_mul (p : Nat) (I J : Trk.DI) :
    (Trk.DI.mul p I J).toOrig = Sausage.Cert.DI.mul p I.toOrig J.toOrig := by
  simp only [Trk.DI.mul, Sausage.Cert.DI.mul, DI.toOrig, imin_eq, imax_eq, fdiv_eq, cdiv_eq,
    twoPow_eq]
theorem toOrig_divPos (p : Nat) (I J : Trk.DI) :
    (Trk.DI.divPos p I J).toOrig = Sausage.Cert.DI.divPos p I.toOrig J.toOrig := by
  simp only [Trk.DI.divPos, Sausage.Cert.DI.divPos, DI.toOrig, imin_eq, imax_eq, fdiv_eq,
    cdiv_eq, twoPow_eq]
theorem toOrig_divNat (I : Trk.DI) (n : Nat) :
    (Trk.DI.divNat I n).toOrig = Sausage.Cert.DI.divNat I.toOrig n := rfl
theorem toOrig_sqrtNN (p : Nat) (I : Trk.DI) :
    (Trk.DI.sqrtNN p I).toOrig = Sausage.Cert.DI.sqrtNN p I.toOrig := by
  simp only [Trk.DI.sqrtNN, Sausage.Cert.DI.sqrtNN, DI.toOrig, imax_eq, sqrtLo_eq, sqrtHi_eq]
theorem toOrig_ofInt (p : Nat) (n : Int) : (Trk.DI.ofInt p n).toOrig = Sausage.Cert.DI.ofInt p n :=
  rfl
theorem toOrig_ofRat (p : Nat) (num : Int) (den : Nat) :
    (Trk.DI.ofRat p num den).toOrig = Sausage.Cert.DI.ofRat p num den := rfl

/-! The transferred soundness lemmas, in the copy's vocabulary. -/

theorem mem_add {p : Nat} {I J : Trk.DI} {x y : ℝ} (hx : DI.Mem p I x) (hy : DI.Mem p J y) :
    DI.Mem p (Trk.DI.add I J) (x + y) := by
  unfold DI.Mem; rw [toOrig_add]; exact Sausage.Cert.DI.mem_add hx hy
theorem mem_sub {p : Nat} {I J : Trk.DI} {x y : ℝ} (hx : DI.Mem p I x) (hy : DI.Mem p J y) :
    DI.Mem p (Trk.DI.sub I J) (x - y) := by
  unfold DI.Mem; rw [toOrig_sub]; exact Sausage.Cert.DI.mem_sub hx hy
theorem mem_minI {p : Nat} {I J : Trk.DI} {x y : ℝ} (hx : DI.Mem p I x) (hy : DI.Mem p J y) :
    DI.Mem p (Trk.DI.minI I J) (min x y) := by
  unfold DI.Mem; rw [toOrig_minI]; exact Sausage.Cert.DI.mem_minI hx hy
theorem mem_maxI {p : Nat} {I J : Trk.DI} {x y : ℝ} (hx : DI.Mem p I x) (hy : DI.Mem p J y) :
    DI.Mem p (Trk.DI.maxI I J) (max x y) := by
  unfold DI.Mem; rw [toOrig_maxI]; exact Sausage.Cert.DI.mem_maxI hx hy
theorem mem_mul {p : Nat} {I J : Trk.DI} {x y : ℝ} (hx : DI.Mem p I x) (hy : DI.Mem p J y) :
    DI.Mem p (Trk.DI.mul p I J) (x * y) := by
  unfold DI.Mem; rw [toOrig_mul]; exact Sausage.Cert.DI.mem_mul hx hy
theorem mem_divPos {p : Nat} {I J : Trk.DI} {x y : ℝ} (hJ : 0 < J.lo) (hx : DI.Mem p I x)
    (hy : DI.Mem p J y) : DI.Mem p (Trk.DI.divPos p I J) (x / y) := by
  unfold DI.Mem; rw [toOrig_divPos]; exact Sausage.Cert.DI.mem_divPos hJ hx hy
theorem mem_divNat {p : Nat} {I : Trk.DI} {x : ℝ} {n : Nat} (hn : 0 < n) (hx : DI.Mem p I x) :
    DI.Mem p (Trk.DI.divNat I n) (x / n) := by
  unfold DI.Mem; rw [toOrig_divNat]; exact Sausage.Cert.DI.mem_divNat hn hx
theorem mem_sqrtNN {p : Nat} {I : Trk.DI} {x : ℝ} (hx : DI.Mem p I x) :
    DI.Mem p (Trk.DI.sqrtNN p I) (Real.sqrt x) := by
  unfold DI.Mem; rw [toOrig_sqrtNN]; exact Sausage.Cert.DI.mem_sqrtNN hx
theorem mem_ofInt (p : Nat) (n : Int) : DI.Mem p (Trk.DI.ofInt p n) n := by
  unfold DI.Mem; rw [toOrig_ofInt]; exact Sausage.Cert.DI.mem_ofInt p n
theorem mem_ofRat (p : Nat) (num : Int) {den : Nat} (hden : 0 < den) :
    DI.Mem p (Trk.DI.ofRat p num den) ((num : ℝ) / den) := by
  unfold DI.Mem; rw [toOrig_ofRat]; exact Sausage.Cert.DI.mem_ofRat p num hden

end Sausage.Cert.Trk
