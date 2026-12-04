import SausageLean.Census.ChkCore
import SausageLean.Census.ClassDefs
import SausageLean.Small.DPRow

/-!
# Enclosure lemmas for the census checker primitives

Each primitive of `Census/ChkCore.lean` encloses its real quantity: the grid point, `C₅`, the
class radii, the pair cosine bound `sepCos` of `lem:ds` (c), and `tan(γ/2)`, `cos(γ/2)` for
`γ = arccos q`.
-/

open Real Set
open Sausage.Cert Sausage.Cert.DI

noncomputable section

namespace Sausage.Census.Chk

theorem mem_gridXc (p : Nat) {J : Nat} (hJ : 0 < J) (m : Nat) :
    Mem p (gridXc p J m) ((m : ℝ) * π / J) := by
  unfold gridXc
  have := mem_divNat (p := p) hJ (mem_mul (Small.DP.mem_ofNat p m) (mem_piI p))
  exact this

theorem mem_cap5Encl (p : Nat) {C : DI} {t : ℝ} (hC : Mem p C (cos t)) :
    Mem p (cap5Encl p C) (capMeasure 5 t) := by
  rw [Small.DP.capMeasure_five]
  unfold cap5Encl
  have := mem_divNat (p := p) (n := 4) (by norm_num)
    (mem_add (mem_sub (Small.DP.mem_ofNat p 2) (mem_mul (Small.DP.mem_ofNat p 3) hC))
      (mem_pow hC 3))
  push_cast at this
  exact this

/-- The value of a class radius. -/
def RadLit.val : RadLit → ℝ
  | .rat num den => (num : ℝ) / den
  | .twoSqrt2 => 2 * Real.sqrt 2

/-- A radius literal is well formed when its denominator is positive. -/
def RadLit.ok : RadLit → Prop
  | .rat _ den => 0 < den
  | .twoSqrt2 => True

theorem mem_radI (p : Nat) {r : RadLit} (hr : r.ok) : Mem p (radI p r) r.val := by
  cases r with
  | rat num den => exact mem_ofRat p num hr
  | twoSqrt2 =>
    have h := mem_sqrtNN (Small.DP.mem_ofNat p 8)
    have e : Real.sqrt ((8 : ℕ) : ℝ) = 2 * Real.sqrt 2 := by
      rw [show ((8 : ℕ) : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [e] at h
    exact h

/-- The `Block` a literal names. -/
def BlockLit.toBlock (B : BlockLit) : Block :=
  ⟨(B.n1 : ℚ) / B.d1, (B.n2 : ℚ) / B.d2, (B.n3 : ℚ) / B.d3⟩

theorem BlockLit.rad_val (B : BlockLit) (a : Fin 3) : (B.rad a.val).val = B.toBlock.rho a := by
  fin_cases a <;> simp [BlockLit.rad, RadLit.val, BlockLit.toBlock, Block.rho]

theorem BlockLit.rad_ok (B : BlockLit) (h2 : 0 < B.d2) (h3 : 0 < B.d3) (a : Nat) :
    (B.rad a).ok := by
  unfold BlockLit.rad
  split_ifs <;> simp [RadLit.ok, h2, h3]

theorem mem_sepCosI (p : Nat) {A B : DI} {r r' : ℝ} (hA : Mem p A r) (hB : Mem p B r')
    (hok : sepCosOk p A B = true) : Mem p (sepCosI p A B) (sepCos r r') := by
  unfold sepCosOk at hok
  have hpos : 0 < (mul p (ofInt p 2) (mul p A B)).lo := by
    have := (ile_iff _ _).1 hok; omega
  unfold sepCosI sepCos
  have hnum := mem_sub (mem_add (mem_mul hA hA) (mem_mul hB hB)) (Small.DP.mem_ofNat p 4)
  have hden := mem_mul (Small.DP.mem_ofNat p 2) (mem_mul hA hB)
  have := mem_divPos hpos hnum hden
  push_cast at this
  convert this using 2 <;> ring

theorem qOk_bounds {p : Nat} {Q : DI} {q : ℝ} (hQ : Mem p Q q) (hok : qOk p Q = true) :
    -1 < q ∧ q < 1 := by
  unfold qOk at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := hok
  have hp1 : 0 < (add (ofInt p 1) Q).lo := by have := (ile_iff _ _).1 h1; omega
  have hp2 : 0 < (sub (ofInt p 1) Q).lo := by have := (ile_iff _ _).1 h2; omega
  have a := (mem_add (Small.DP.mem_ofNat p 1) hQ).pos_of_lo_pos hp1
  have b := (mem_sub (Small.DP.mem_ofNat p 1) hQ).pos_of_lo_pos hp2
  push_cast at a b
  constructor <;> linarith

theorem tan_half_arccos {q : ℝ} (h1 : -1 < q) (h2 : q < 1) :
    Real.tan (Real.arccos q / 2) = Real.sqrt ((1 - q) / (1 + q)) := by
  have hθ0 := Real.arccos_nonneg q
  have hθπ := Real.arccos_le_pi q
  have hc : Real.cos (Real.arccos q) = q := Real.cos_arccos h1.le h2.le
  rw [Real.tan_eq_sin_div_cos, Real.sin_half_eq_sqrt hθ0 (by linarith [Real.pi_pos]),
    Real.cos_half (by linarith [Real.pi_pos]) hθπ, hc, ← Real.sqrt_div' _ (by linarith)]
  congr 1
  field_simp

theorem mem_tanHalfI (p : Nat) {Q : DI} {q : ℝ} (hQ : Mem p Q q) (hok : qOk p Q = true) :
    Mem p (tanHalfI p Q) (Real.tan (Real.arccos q / 2)) := by
  obtain ⟨h1, h2⟩ := qOk_bounds hQ hok
  rw [tan_half_arccos h1 h2]
  unfold qOk at hok
  rw [Bool.and_eq_true] at hok
  have hp1 : 0 < (add (ofInt p 1) Q).lo := by have := (ile_iff _ _).1 hok.1; omega
  unfold tanHalfI
  have := mem_sqrtNN (mem_divPos hp1 (mem_sub (Small.DP.mem_ofNat p 1) hQ)
    (mem_add (Small.DP.mem_ofNat p 1) hQ))
  push_cast at this
  exact this

theorem mem_cosHalfI (p : Nat) {Q : DI} {q : ℝ} (hQ : Mem p Q q) (h1 : -1 ≤ q) (h2 : q ≤ 1) :
    Mem p (cosHalfI p Q) (Real.cos (Real.arccos q / 2)) := by
  have hθ0 := Real.arccos_nonneg q
  have hθπ := Real.arccos_le_pi q
  rw [Real.cos_half (by linarith [Real.pi_pos]) hθπ, Real.cos_arccos h1 h2]
  unfold cosHalfI
  have := mem_sqrtNN (mem_divNat (p := p) (n := 2) (by norm_num)
    (mem_add (Small.DP.mem_ofNat p 1) hQ))
  push_cast at this
  exact this

end Sausage.Census.Chk
