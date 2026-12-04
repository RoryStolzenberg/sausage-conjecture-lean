import SausageLean.Cert1D.Psi1Gen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Ψ₁ > 0` at `d = 5` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_psi1_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `b1f141a6d15d8ffe`
(sha256 of `gen_psi1_cert.py`, 16-hex prefix; it imports no project module).
A re-derivation of `Cert/Psi1Cert.lean`'s `Psi1_pos_five` by the generic evaluator (rule 7: the generic pipeline is checked at the dimension where an independent kernel certificate exists). The deliverable at `d = 5` remains leanm3's. `lem:psi` itself is proved by hand for every `d ≥ 3`
(`AllD.Psi1_pos`); this certificate is a ruler for that proof at `d = 5`.

Parameters (as leanm3's `d = 5` pilot, `Cert/Psi1Cert.lean`): scale `p = 48`, `m = 2` term
pairs, panel width `wPanel1D = 2^41` at scale `2^48` (`2^-7` rad), `N = 197` panels covering
`[0, 197/128] ⊇ [0, π/2 − 1/30]`; the tail `[π/2 − 1/30, π/2)` is `Psi1_tail_pos_gen` with
`K 5 = 16/15` (`Sausage.K_five`; the interval `KfiveDI` and the numeric facts: `Cert1D/KConst.lean`). The panels are checked in four declarations.

Cross-check: an independent record's grid values at `d = 5`
(`0.95°: 0.20043`, `40.95°: 0.24529`, `88.95°: 0.030872`) against the kernel evaluator's enclosures
of `Psi1cfG 5` at the same points:
`[0.200430, 0.200430]`, `[0.245286, 0.245288]`, `[0.030551, 0.031164]` — identical to leanm3's `Cert/Psi1Cert.lean` enclosures (same arithmetic, so a consistency check of the generic evaluator against the `d = 5` one, not a kind-different ruler; the record is); every record value lies inside its enclosure.

Deliverables, in the shape of `AllD.Psi1_pos` / `AllD.Psi1_nonneg` at `d = 5`:
`Psi1_pos_five_gen`, `Psi1_nonneg_five_gen`.
-/

open Real Sausage.Cert Sausage.Cert.DI

namespace Sausage.Cert1D

-- `decide +kernel` on a panel tree runs well past the default heartbeat budget.
set_option maxHeartbeats 0 in
theorem psi1five_part1 : checkRangeG 48 2 5 (KfiveDI 48) wPanel1D 64 0 50 = true := by
  decide +kernel
-- `decide +kernel` on a panel tree runs well past the default heartbeat budget.
set_option maxHeartbeats 0 in
theorem psi1five_part2 : checkRangeG 48 2 5 (KfiveDI 48) wPanel1D 64 50 100 = true := by
  decide +kernel
-- `decide +kernel` on a panel tree runs well past the default heartbeat budget.
set_option maxHeartbeats 0 in
theorem psi1five_part3 : checkRangeG 48 2 5 (KfiveDI 48) wPanel1D 64 100 150 = true := by
  decide +kernel
-- `decide +kernel` on a panel tree runs well past the default heartbeat budget.
set_option maxHeartbeats 0 in
theorem psi1five_part4 : checkRangeG 48 2 5 (KfiveDI 48) wPanel1D 64 150 197 = true := by
  decide +kernel

theorem psi1five_panels : ∀ i : ℕ, i < 197 →
    checkPanelG 48 2 5 (KfiveDI 48) (i * wPanel1D) ((i + 1) * wPanel1D) = true := by
  intro i hi
  rcases Nat.lt_or_ge i 50 with h0 | h0
  · exact checkRangeG_sound 64 0 50 psi1five_part1 i (by omega) h0
  rcases Nat.lt_or_ge i 100 with h1 | h1
  · exact checkRangeG_sound 64 50 100 psi1five_part2 i h0 h1
  rcases Nat.lt_or_ge i 150 with h2 | h2
  · exact checkRangeG_sound 64 100 150 psi1five_part3 i h1 h2
  · exact checkRangeG_sound 64 150 197 psi1five_part4 i h2 hi

/-- **`lem:psi` at `d = 5`, strict** (`AllD.Psi1_pos` with `d := 5`): `Ψ₁ > 0` on `[0, π/2)`. -/
theorem Psi1_pos_five_gen : ∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Sausage.Psi1 5 x :=
  fun x hx => cover_sound_gen (by norm_num) K_five_ge K_five_sqrt2 (mem_KfiveDI 48)
    psi1gen_guards psi1five_panels x hx.1 hx.2

/-- **`lem:psi` at `d = 5`, non-strict** (`AllD.Psi1_nonneg` with `d := 5`): `Ψ₁ ≥ 0` on `[0, π/2]`
(`Psi1_half_pi` at the endpoint). -/
theorem Psi1_nonneg_five_gen : ∀ x ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ Sausage.Psi1 5 x := by
  intro x hx
  rcases hx.2.lt_or_eq with h | h
  · exact (Psi1_pos_five_gen x ⟨hx.1, h⟩).le
  · rw [h, Sausage.Psi1_half_pi]

/-- Shape identity with `AllD.Psi1_nonneg` and `AllD.Psi1_pos` at `d = 5` (the binder `hd` instantiated). -/
example : (∀ x ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ Sausage.Psi1 5 x) := Psi1_nonneg_five_gen
example : (∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Sausage.Psi1 5 x) := Psi1_pos_five_gen

/-- info: 'Sausage.Cert1D.Psi1_nonneg_five_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_nonneg_five_gen

/-- info: 'Sausage.Cert1D.Psi1_pos_five_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_pos_five_gen

end Sausage.Cert1D
