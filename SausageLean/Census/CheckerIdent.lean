import SausageLean.Census.FWChk
import SausageLean.Census.RowChk
import SausageLean.Census.ChkCoreSound

/-!
# The census checkers' duplicate definitions agree

The kernel-evaluated checkers of `lem:five-norms` define three objects twice, once for the FW
piece families (`Census/FWChk.lean`, `Census/ChkCore.lean`) and once for the row semantics
(`Census/RowChk.lean`, `Census/ChkCoreSound.lean`):

* `natStrictMono` and `RowChk.sortedLtB`: a strictly increasing list of naturals, on adjacent
  pairs. The same recursion; equal as functions.
* `radOkB` and `RadLit.ok`: a well-formed radius literal (positive denominator). The Boolean
  check decides the proposition.
* `Chk.cap5Encl` and `RowChk.CRow.cap5P`: the enclosure of `C₅(t) = (2 − 3c + c³)/4` from an
  enclosure `C ∋ c = cos t`. `cap5Encl` forms `3c` and `c³` with the generic interval product
  and power, `cap5P` with the exact `⟨3 lo, 3 hi⟩` and `c·c²`; on every well-formed interval
  (`lo ≤ hi`, which every `C` with a member is) the two return the same interval.

Neither definition is replaced: thousands of generated certificate modules import each, and a
change would rebuild them. This module only proves that the duplicates are the same function, and
nothing imports it.
-/

namespace Sausage.Census.CheckerIdent

open Sausage.Cert Sausage.Cert.DI Sausage.Census Sausage.Census.Chk

/-- `natStrictMono` (FW families) is `RowChk.sortedLtB` (row semantics). -/
theorem natStrictMono_eq_sortedLtB : ∀ l : List Nat, natStrictMono l = RowChk.sortedLtB l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [natStrictMono, RowChk.sortedLtB, natStrictMono_eq_sortedLtB (b :: l)]

theorem natStrictMono_eq_sortedLtB' : natStrictMono = RowChk.sortedLtB :=
  funext natStrictMono_eq_sortedLtB

/-- `radOkB` (FW families) decides `RadLit.ok` (row semantics). -/
theorem radOkB_iff (r : RadLit) : radOkB r = true ↔ r.ok := by
  cases r <;> simp [radOkB, RadLit.ok]

/-- The interval product is symmetric: it takes the extremes of the same four corner products. -/
theorem mul_comm' (p : Nat) (I J : DI) : mul p I J = mul p J I := by
  unfold mul
  simp only [imin_eq, imax_eq, Int.mul_comm J.lo, Int.mul_comm J.hi]
  rw [min_min_min_comm, max_max_max_comm]

/-- The product with a nonnegative integer `n` (scale `2^p`) is exact on a well-formed interval. -/
theorem mul_ofInt (p : Nat) {n : Int} (hn : 0 ≤ n) {C : DI} (hC : C.lo ≤ C.hi) :
    mul p (ofInt p n) C = ⟨n * C.lo, n * C.hi⟩ := by
  have ht := twoPow_pos p
  have hab : n * twoPow p * C.lo ≤ n * twoPow p * C.hi :=
    Int.mul_le_mul_of_nonneg_left hC (Int.mul_nonneg hn ht.le)
  unfold mul ofInt
  simp only [imin_eq, imax_eq, min_self, max_self, min_eq_left hab, max_eq_right hab, fdiv, cdiv]
  congr 1
  · rw [show n * twoPow p * C.lo = n * C.lo * twoPow p by ring]
    exact Int.mul_ediv_cancel _ ht.ne'
  · rw [show n * twoPow p * C.hi + twoPow p - 1 = (twoPow p - 1) + n * C.hi * twoPow p by ring,
      Int.add_mul_ediv_right _ _ ht.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- **`cap5Encl = cap5P`** on every well-formed interval. -/
theorem cap5Encl_eq_cap5P (p : Nat) {C : DI} (hC : C.lo ≤ C.hi) :
    cap5Encl p C = RowChk.CRow.cap5P p C := by
  have h1 : mul p (ofInt p 1) C = C := by
    rw [mul_ofInt p (by norm_num) hC]; simp
  have hpow : pow p C 3 = mul p C (mul p C C) := by
    simp only [pow, h1]; exact mul_comm' p _ _
  unfold cap5Encl RowChk.CRow.cap5P
  rw [mul_ofInt p (by norm_num) hC, hpow]

/-- Every interval with a member is well formed, so the identity holds wherever either
enclosure is used. -/
theorem cap5Encl_eq_cap5P_of_mem (p : Nat) {C : DI} {x : ℝ} (hx : Mem p C x) :
    cap5Encl p C = RowChk.CRow.cap5P p C := by
  apply cap5Encl_eq_cap5P
  have h := hx.1.trans hx.2
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_le_div_iff_of_pos_right h2p] at h
  exact_mod_cast h

end Sausage.Census.CheckerIdent
