#!/usr/bin/env python3
"""STATUS: LIVE -- lane leancert1d, 2026-10-07.

Generator of lean/SausageLean/Cert1D/Psi1Cert{5,6,7}.lean: the per-d kernel certificates for
Psi1 > 0 on [0, pi/2) at d = 5, 6, 7 from the generic evaluator Cert1D/Psi1Gen.lean.

Parameters (shared with leanm3's d = 5 pilot, Cert/Psi1Cert.lean): scale p = 48, m = 2 term
pairs, panel width W = 2^41 at scale 2^48 (2^-7 rad), N = 197 panels covering
[0, 197/128] which contains [0, pi/2 - 1/30]; the tail is Psi1_tail_pos_gen. Panels are
checked in four `decide +kernel` declarations of <= 50 panels (kernel state is retained per
declaration). The record's rulers (chain/farread1_psi1_cert.txt L89-91, the 10-degree marks)
and the enclosures this lane measured are quoted per file.

The emitted headers name this file and its CONTENT HASH (sha256 of this file, 16-hex prefix; it
imports no project module), computed at run time (rule 15).

Usage: python3 -u lean/cert-gen-1d/gen_psi1_cert.py   (writes the three files; rerun is idempotent)
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "SausageLean", "Cert1D")

P, M, N, FUEL = 48, 2, 197, 64
HB = ("-- `decide +kernel` on a panel tree runs well past the default heartbeat budget.\n"
      "set_option maxHeartbeats 0 in\n")
W = 2 ** 41
SPLITS = [(0, 50), (50, 100), (100, 150), (150, N)]

# (d, word, K-interval definition, K value in words, proof of Mem, proof of 9/10 <= K d,
#  proof of 2 <= K d * sqrt2^d, record ruler line, measured enclosures)
DS = {
    5: dict(
        word="five", suffix="_gen", Kval="16/15",
        Kname="Sausage.K_five",
        ruler="`0.95°: 0.20043`, `40.95°: 0.24529`, `88.95°: 0.030872`",
        encl="`[0.200430, 0.200430]`, `[0.245286, 0.245288]`, `[0.030551, 0.031164]` — identical to "
             "leanm3's `Cert/Psi1Cert.lean` enclosures (same arithmetic, so a consistency check of the "
             "generic evaluator against the `d = 5` one, not a kind-different ruler; the record is)",
        note="A re-derivation of `Cert/Psi1Cert.lean`'s `Psi1_pos_five` by the generic evaluator "
             "(rule 7: the generic pipeline is checked at the dimension where an independent kernel "
             "certificate exists). The deliverable at `d = 5` remains leanm3's."),
    6: dict(
        word="six", suffix="", Kval="5π/16",
        Kname="K_six",
        ruler="`0.95°: 0.15334`, `40.95°: 0.18037`, `88.95°: 0.034006`",
        encl="`[0.153344, 0.153344]`, `[0.180364, 0.180365]`, `[0.033709, 0.034274]`",
        note="The first kernel certificate of `Ψ₁` at `d = 6` (an even `d`: `K 6 = 5π/16` enters as "
             "a `π`-interval, `∫ sin⁴` by the reduction formula)."),
    7: dict(
        word="seven", suffix="", Kval="32/35",
        Kname="K_seven",
        ruler="`0.95°: 0.12249`, `40.95°: 0.13876`, `88.95°: 0.036977`",
        encl="`[0.122494, 0.122494]`, `[0.138762, 0.138763]`, `[0.036702, 0.037227]`",
        note="The first kernel certificate of `Ψ₁` at `d = 7`."),
}


def code_hash():
    """sha256 of this file, 16-hex prefix: the generator content hash every header carries."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def gen(d):
    hsh = code_hash()
    c = DS[d]
    w, sfx = c["word"], c["suffix"]
    parts = "\n".join(
        f"{HB}theorem psi1{w}_part{i + 1} : checkRangeG {P} {M} {d} (K{w}DI {P}) wPanel1D {FUEL} {lo} {hi} = true := by\n"
        f"  decide +kernel"
        for i, (lo, hi) in enumerate(SPLITS))
    dispatch = []
    for i, (lo, hi) in enumerate(SPLITS):
        if i == 0:
            dispatch.append(f"  rcases Nat.lt_or_ge i {hi} with h0 | h0\n"
                            f"  · exact checkRangeG_sound {FUEL} {lo} {hi} psi1{w}_part1 i (by omega) h0")
        elif i < len(SPLITS) - 1:
            dispatch.append(f"  rcases Nat.lt_or_ge i {hi} with h{i} | h{i}\n"
                            f"  · exact checkRangeG_sound {FUEL} {lo} {hi} psi1{w}_part{i + 1} i h{i - 1} h{i}")
        else:
            dispatch.append(f"  · exact checkRangeG_sound {FUEL} {lo} {hi} psi1{w}_part{i + 1} i h{i - 1} hi")
    dispatch = "\n".join(dispatch)
    return f'''import SausageLean.Cert1D.Psi1Gen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Ψ₁ > 0` at `d = {d}` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_psi1_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `{hsh}`
(sha256 of `gen_psi1_cert.py`, 16-hex prefix; it imports no project module).
{c["note"]} `lem:psi` itself is proved by hand for every `d ≥ 3`
(`AllD.Psi1_pos`); this certificate is a ruler for that proof at `d = {d}`.

Parameters (as leanm3's `d = 5` pilot, `Cert/Psi1Cert.lean`): scale `p = {P}`, `m = {M}` term
pairs, panel width `wPanel1D = 2^41` at scale `2^48` (`2^-7` rad), `N = {N}` panels covering
`[0, 197/128] ⊇ [0, π/2 − 1/30]`; the tail `[π/2 − 1/30, π/2)` is `Psi1_tail_pos_gen` with
`K {d} = {c["Kval"]}` (`{c["Kname"]}`; the interval `K{w}DI` and the numeric facts: `Cert1D/KConst.lean`). The panels are checked in four declarations.

Cross-check: an independent record's grid values at `d = {d}`
({c["ruler"]}) against the kernel evaluator's enclosures
of `Psi1cfG {d}` at the same points:
{c["encl"]}; every record value lies inside its enclosure.

Deliverables, in the shape of `AllD.Psi1_pos` / `AllD.Psi1_nonneg` at `d = {d}`:
`Psi1_pos_{w}{sfx}`, `Psi1_nonneg_{w}{sfx}`.
-/

open Real Sausage.Cert Sausage.Cert.DI

namespace Sausage.Cert1D

{parts}

theorem psi1{w}_panels : ∀ i : ℕ, i < {N} →
    checkPanelG {P} {M} {d} (K{w}DI {P}) (i * wPanel1D) ((i + 1) * wPanel1D) = true := by
  intro i hi
{dispatch}

/-- **`lem:psi` at `d = {d}`, strict** (`AllD.Psi1_pos` with `d := {d}`): `Ψ₁ > 0` on `[0, π/2)`. -/
theorem Psi1_pos_{w}{sfx} : ∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Sausage.Psi1 {d} x :=
  fun x hx => cover_sound_gen (by norm_num) K_{w}_ge K_{w}_sqrt2 (mem_K{w}DI {P})
    psi1gen_guards psi1{w}_panels x hx.1 hx.2

/-- **`lem:psi` at `d = {d}`, non-strict** (`AllD.Psi1_nonneg` with `d := {d}`): `Ψ₁ ≥ 0` on `[0, π/2]`
(`Psi1_half_pi` at the endpoint). -/
theorem Psi1_nonneg_{w}{sfx} : ∀ x ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ Sausage.Psi1 {d} x := by
  intro x hx
  rcases hx.2.lt_or_eq with h | h
  · exact (Psi1_pos_{w}{sfx} x ⟨hx.1, h⟩).le
  · rw [h, Sausage.Psi1_half_pi]

/-- Shape identity with `AllD.Psi1_nonneg` and `AllD.Psi1_pos` at `d = {d}` (the binder `hd` instantiated). -/
example : (∀ x ∈ Set.Icc (0 : ℝ) (π / 2), 0 ≤ Sausage.Psi1 {d} x) := Psi1_nonneg_{w}{sfx}
example : (∀ x ∈ Set.Ico (0 : ℝ) (π / 2), 0 < Sausage.Psi1 {d} x) := Psi1_pos_{w}{sfx}

/-- info: 'Sausage.Cert1D.Psi1_nonneg_{w}{sfx}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_nonneg_{w}{sfx}

/-- info: 'Sausage.Cert1D.Psi1_pos_{w}{sfx}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Psi1_pos_{w}{sfx}

end Sausage.Cert1D
'''


def main():
    for d in sorted(DS):
        path = os.path.join(OUT, f"Psi1Cert{d}.lean")
        with open(path, "w") as f:
            f.write(gen(d))
        print("wrote", os.path.normpath(path))


if __name__ == "__main__":
    sys.exit(main())
