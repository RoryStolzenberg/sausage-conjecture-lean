import SausageLean.Cert.Psi1

/-!
# The kernel-checked certificate: `Ψ₁ > 0` at `d = 5` (lane `leanm3`, CERT-PLAN §2)

Parameters: scale `p = 48` (dyadic `2^-48`), `m = 2` term pairs (`S₄ ≤ sin ≤ S₅` on `[0, 1]`
after one halving for `sin`, two for `cos`), panel width `wPanel = 2^41` at scale `2^48`, i.e.
`2^-7 rad ≈ 0.45°`, `N = 197` panels covering `[0, 197/128] ⊇ [0, π/2 − 1/30]`; the tail
`[π/2 − 1/30, π/2)` is `Psi1_tail_pos`. The 197 panels are checked in four declarations (the
kernel retains its evaluation state per declaration; one declaration for all 197 took 10 GB).

Rulers: the interval values of `Psi1cf` at an independent record's grid points
(d = 5: `0.95°: 0.20043`, `40.95°: 0.24529`,
`88.95°: 0.030872`, …) were compared when this file was written: every record value
lies inside its enclosure (`[0.200430, 0.200430]`, `[0.245286, 0.245288]`,
`[0.030551, 0.031164]`).

Deliverables, in the shape of `AllD.Psi1_pos` / `AllD.Psi1_nonneg` at `d = 5`:
`Psi1_pos_five`, `Psi1_nonneg_five`. `lem:psi` itself is proved by hand for every `d ≥ 3`
(`AllD.Psi1_pos`); this certificate is a ruler for that proof at `d = 5`.
-/

open Real Sausage.Cert Sausage.Cert.DI

namespace Sausage.Cert

set_option maxHeartbeats 0

/-- The panel width at scale `2^48`: `2^41 = 2199023255552`, i.e. `2^-7` rad. A literal, not
`2 ^ 41`: an `Int` power in a statement makes the elaborator unify by unfolding `Int.pow`
(unary recursion), which overflows. -/
def wPanel : Int := 2199023255552

theorem psi1_guards : coverGuards 48 wPanel 197 = true := by decide +kernel

theorem psi1_part1 : checkRange 48 2 wPanel 64 0 50 = true := by decide +kernel
theorem psi1_part2 : checkRange 48 2 wPanel 64 50 100 = true := by decide +kernel
theorem psi1_part3 : checkRange 48 2 wPanel 64 100 150 = true := by decide +kernel
theorem psi1_part4 : checkRange 48 2 wPanel 64 150 197 = true := by decide +kernel

theorem psi1_panels : ∀ i : ℕ, i < 197 →
    checkPanel 48 2 (i * wPanel) ((i + 1) * wPanel) = true := by
  intro i hi
  rcases Nat.lt_or_ge i 50 with h | h
  · exact checkRange_sound 64 0 50 psi1_part1 i (by omega) h
  rcases Nat.lt_or_ge i 100 with h' | h'
  · exact checkRange_sound 64 50 100 psi1_part2 i h h'
  rcases Nat.lt_or_ge i 150 with h'' | h''
  · exact checkRange_sound 64 100 150 psi1_part3 i h' h''
  · exact checkRange_sound 64 150 197 psi1_part4 i h'' hi

/-- **`lem:psi` at `d = 5`, strict** (`AllD.Psi1_pos` with `d := 5`): `Ψ₁ > 0` on `[0, π/2)`. -/
theorem Psi1_pos_five : ∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Sausage.Psi1 5 x :=
  fun x hx => cover_sound psi1_guards psi1_panels x hx.1 hx.2

/-- **`lem:psi` at `d = 5`, non-strict** (`AllD.Psi1_nonneg` with `d := 5`): `Ψ₁ ≥ 0` on `[0, π/2]`
(`Psi1_half_pi` at the endpoint). -/
theorem Psi1_nonneg_five : ∀ x ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ Sausage.Psi1 5 x := by
  intro x hx
  rcases hx.2.lt_or_eq with h | h
  · exact (Psi1_pos_five x ⟨hx.1, h⟩).le
  · rw [h, Sausage.Psi1_half_pi]

/-- Shape identity with `AllD.Psi1_nonneg` and `AllD.Psi1_pos` at `d = 5` (the binder `hd` instantiated). -/
example : (∀ x ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ Sausage.Psi1 5 x) := Psi1_nonneg_five
example : (∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Sausage.Psi1 5 x) := Psi1_pos_five

/-- info: 'Sausage.Cert.Psi1_nonneg_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_nonneg_five

/-- info: 'Sausage.Cert.Psi1_pos_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_pos_five

end Sausage.Cert
