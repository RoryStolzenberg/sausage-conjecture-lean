import SausageLean.Cert.Psi1
import SausageLean.Cert1D.Psi1GenDefs

/-!
# `K_d` at `d = 5, 6, 7` as dyadic intervals, and the numeric facts the certificates need
(lane `leancert1d`)

STATUS: LIVE — lane `leancert1d`, 2026-10-07. Shared by the `Ψ₁` and `Γ₂` certificate files.
`K 5 = 16/15` (`Sausage.K_five`), `K 6 = 5π/16` (`K_six`), `K 7 = 32/35` (`K_seven`).
-/

open Real Sausage.Cert Sausage.Cert.DI

namespace Sausage.Cert1D

/-- `K 5 = 16/15` at scale `p`. -/
def KfiveDI (p : Nat) : DI := ofRat p 16 15
/-- `K 6 = 5π/16` at scale `p`. -/
def KsixDI (p : Nat) : DI := mul p (piI p) (ofRat p 5 16)
/-- `K 7 = 32/35` at scale `p`. -/
def KsevenDI (p : Nat) : DI := ofRat p 32 35

theorem mem_KfiveDI (p : Nat) : Mem p (KfiveDI p) (Sausage.K 5) := by
  unfold KfiveDI
  rw [Sausage.K_five]
  have := mem_ofRat p 16 (den := 15) (by norm_num)
  simpa using this

theorem mem_KsixDI (p : Nat) : Mem p (KsixDI p) (Sausage.K 6) := by
  unfold KsixDI
  rw [K_six]
  have := mem_mul (mem_piI p) (mem_ofRat p 5 (den := 16) (by norm_num))
  convert this using 1
  push_cast
  ring

theorem mem_KsevenDI (p : Nat) : Mem p (KsevenDI p) (Sausage.K 7) := by
  unfold KsevenDI
  rw [K_seven]
  have := mem_ofRat p 32 (den := 35) (by norm_num)
  simpa using this

theorem K_five_ge : 9 / 10 ≤ Sausage.K 5 := by
  rw [Sausage.K_five]; norm_num

theorem K_six_ge : 9 / 10 ≤ Sausage.K 6 := by
  rw [K_six]; linarith [Real.pi_gt_three]

theorem K_seven_ge : 9 / 10 ≤ Sausage.K 7 := by
  rw [K_seven]; norm_num

theorem K_five_sqrt2 : 2 ≤ Sausage.K 5 * √2 ^ 5 := by
  rw [Sausage.K_five]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : √2 ^ 5 = 4 * √2 := by
    calc √2 ^ 5 = (√2 ^ 2) ^ 2 * √2 := by ring
      _ = 4 * √2 := by rw [h2]; norm_num
  rw [h5]; nlinarith [Real.one_lt_sqrt_two]

theorem K_six_sqrt2 : 2 ≤ Sausage.K 6 * √2 ^ 6 := by
  rw [K_six]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : √2 ^ 6 = 8 := by
    calc √2 ^ 6 = (√2 ^ 2) ^ 3 := by ring
      _ = 8 := by rw [h2]; norm_num
  rw [h6]; linarith [Real.pi_gt_three]

theorem K_seven_sqrt2 : 2 ≤ Sausage.K 7 * √2 ^ 7 := by
  rw [K_seven]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h7 : √2 ^ 7 = 8 * √2 := by
    calc √2 ^ 7 = (√2 ^ 2) ^ 3 * √2 := by ring
      _ = 8 * √2 := by rw [h2]; norm_num
  rw [h7]; nlinarith [Real.one_lt_sqrt_two]

end Sausage.Cert1D
