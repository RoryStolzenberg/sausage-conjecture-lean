import SausageLean.Cert.Psi1Cert
import SausageLean.Cert1D.Psi1Cert6
import SausageLean.Cert1D.Psi1Cert7
import SausageLean.Cert1D.Gamma2Cert5
import SausageLean.Cert1D.Gamma2Cert6
import SausageLean.Cert1D.Gamma2Cert7
import SausageLean.Cert1D.PhiCert5
import SausageLean.Cert1D.PhiCert6
import SausageLean.Cert1D.PhiCert7

/-!
# The per-`d` certificates assembled over `d ∈ [5, 7]` (lane `leancert1d`)

STATUS: LIVE — lane `leancert1d`, 2026-10-07. Each theorem below is a statement of
`Sausage.AllD` restricted to `d ≤ 7`, proved by `interval_cases d` from the three per-`d`
theorems. `pair_rung_cert_pos_le_seven` is on Theorem I's path (`AllD.pair_rung_cert`); the
others are rulers beside the proofs Theorem I uses.
-/

open Real Sausage InnerProductGeometry

namespace Sausage.Cert1D

/-- `AllD.Psi1_pos` on `d ∈ [5, 7]`. -/
theorem Psi1_pos_le_seven {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 7) :
    ∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Psi1 d x := by
  interval_cases d
  · exact Sausage.Cert.Psi1_pos_five
  · exact Psi1_pos_six
  · exact Psi1_pos_seven

/-- `AllD.Psi1_nonneg` on `d ∈ [5, 7]`. -/
theorem Psi1_nonneg_le_seven {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 7) :
    ∀ x ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x := by
  interval_cases d
  · exact Sausage.Cert.Psi1_nonneg_five
  · exact Psi1_nonneg_six
  · exact Psi1_nonneg_seven

/-- `lem:gamma2-cert` on `d ∈ [5, 7]`, strict. -/
theorem pair_rung_cert_pos_le_seven {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 7) {η η' : E d}
    (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η') (h1 : gamma0 ≤ angle η η')
    (h2 : angle η η' ≤ π / 2) : 0 < Mnear d {η, η'} 2 := by
  interval_cases d
  · exact pair_rung_cert_pos_five hη hη' hne h1 h2
  · exact pair_rung_cert_pos_six hη hη' hne h1 h2
  · exact pair_rung_cert_pos_seven hη hη' hne h1 h2

/-- `lem:gamma2-cert` on `d ∈ [5, 7]`, non-strict. -/
theorem pair_rung_cert_le_seven {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 7) {η η' : E d}
    (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η') (h1 : gamma0 ≤ angle η η')
    (h2 : angle η η' ≤ π / 2) : 0 ≤ Mnear d {η, η'} 2 :=
  (pair_rung_cert_pos_le_seven hd hd' hη hη' hne h1 h2).le

/-- `AllD.Phi_cert_low` on `d ∈ [5, 7]`. -/
theorem Phi_pos_le_seven {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 7) {R : ℝ}
    (h1 : Real.arccos (tHole 2) ≤ R) (h2 : R ≤ Rmax d (mstar d) gamma0) : 0 < Phi d R := by
  interval_cases d
  · exact Phi_pos_five h1 h2
  · exact Phi_pos_six h1 h2
  · exact Phi_pos_seven h1 h2

/-- info: 'Sausage.Cert1D.Psi1_pos_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_pos_le_seven

/-- info: 'Sausage.Cert1D.Psi1_nonneg_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_nonneg_le_seven

/-- info: 'Sausage.Cert1D.pair_rung_cert_pos_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_pos_le_seven

/-- info: 'Sausage.Cert1D.pair_rung_cert_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_le_seven

/-- info: 'Sausage.Cert1D.Phi_pos_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_pos_le_seven

end Sausage.Cert1D
