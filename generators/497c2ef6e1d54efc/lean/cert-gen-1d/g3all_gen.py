#!/usr/bin/env python3
"""STATUS: LIVE -- lane g3all, 2026-10-12.

Generator of lean/SausageLean/Gamma3All/D<d>.lean, d = 8 .. 41: the kernel certificate that
F_d > 0 on [gamma0, pi] (Fgam d), the per-pair stage-1 bound of lem:gamma3-cert, by the checker of
Cert1D/Gamma3Gen.lean (gamma3Guards, walk3, checkObtRange; consumed by gamma3_cover_sound) on the
d = 7 certificate's grid, unchanged: scale p = 48, m = 2; acute boxes of 2^-9 rad, N = 109 panels
of P = 2 boxes from 2*185/512 <= gamma0 to 2*403/512 >= pi/2; obtuse panels of 2^-8 rad on
[403, 805]/256.

K_d enters as a LITERAL interval Klit, the value of Gamma3All.KgenDI 48 d (the Wallis enclosure of
Gamma3All/KWallis.lean) computed here in exact integer arithmetic; each file proves
inclDI (KgenDI 48 d) Klit = true by decide +kernel, so a wrong literal fails the build. The literal
is computed by mirroring Cert/Dyadic.lean's ofRat, piI and mul exactly (integer floor/ceiling
division); the mirror is checked against a native Lean evaluation of KgenDI before writing
(--check-k FILE, the output of lean/research/g3all/g3all_probe.lean).

The assembly (triple_rung_cert at every d in [5, 41]) is the hand-written Gamma3All/Assemble.lean.

The emitted headers name this file and its CONTENT HASH (sha256 of this file, 16-hex prefix; it
imports no project module), computed at run time (rule 15).

Usage: python3 -u lean/cert-gen-1d/g3all_gen.py [--check-k PROBE_OUT] [d ...]
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "SausageLean", "Gamma3All")

P = 48
H = 2 ** 39
N0, PP, N = 185, 2, 109
WO, OLO, OHI = 2 ** 40, 403, 805
DS = range(8, 42)


def k_wallis(d):
    if d == 0:
        return (1, 1)
    if d == 1:
        return (2, 1)
    if d == 2:
        return (1, 2)
    a, b = k_wallis(d - 2)
    n = d - 3
    return (a * (n + 2), b * (n + 3))


def fdiv(n, q):
    return n // q


def cdiv(n, q):
    return (n + q - 1) // q


def of_rat(p, num, den):
    t = 2 ** p
    return (fdiv(num * t, den), cdiv(num * t, den))


def k_gen(p, d):
    num, den = k_wallis(d)
    q = of_rat(p, num, den)
    if d % 2 == 1:
        return q
    return None  # even d: the pi product is taken from the native evaluation (--check-k)


def code_hash():
    """sha256 of this file, 16-hex prefix: the generator content hash every header carries."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def gen(d, klo, khi):
    hsh = code_hash()
    return f'''import SausageLean.Cert1D.Gamma3Gen
import SausageLean.Gamma3All.KWallis

/-!
# The kernel-checked certificate: `F_{d} > 0` on `[γ₀, π]` (`lem:gamma3-cert` at `d = {d}`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/g3all_gen.py`, do not
edit) — lane `g3all`, 2026-10-12. Generator content hash `{hsh}`
(sha256 of `g3all_gen.py`, 16-hex prefix; it imports no project module).
By the bridge identity of `lem:gamma3-exact`,
`𝔐(E, 2) ≥ Σ_{{i<j}} F_d(γ_ij)` for three unit vectors (`Cert1D.Mnear_triple_ge`), so `F_d > 0` on
`[γ₀, π]` gives `lem:gamma3-cert` at `d = {d}` in the consumed form `𝔐(E, 2) > 0`
(`Gamma3All.triple_rung_cert`). `F_d > 0` is `Cert1D.gamma3_cover_sound` applied to three kernel
checks: the guards, the acute walk and the obtuse range.

Grid (the `d = 7` certificate's, unchanged): scale `2^48`, `m = 2`; acute boxes of `2^-9` rad,
`{N}` panels of `{PP}` boxes from `2·{N0}/512 ≤ γ₀` to `2·{N0 + N * PP}/512 ≥ π/2`; obtuse panels
of `2^-8` rad on `[{OLO}, {OHI}]/256 ⊇ (π/2, π]`. `K_{d}` enters as the literal `Klit`, checked to
contain the Wallis enclosure `KgenDI 48 {d}`.
-/

open Real Sausage Sausage.Cert Sausage.Cert.DI Sausage.Cert1D Sausage.Gamma3All

namespace Sausage.Gamma3All.D{d}

/-- A literal enclosure of `K_{d}` at scale `2^48`. -/
def Klit : DI := ⟨{klo}, {khi}⟩

theorem Klit_incl : inclDI (KgenDI 48 {d}) Klit = true := by
  decide +kernel

theorem mem_Klit : Mem 48 Klit (Sausage.K {d}) :=
  mem_of_inclDI (mem_KgenDI 48 (by norm_num)) Klit_incl

set_option maxHeartbeats 0 in
theorem guards : gamma3Guards {P} 2 Klit {H} {N0} {PP} {N} {WO} {OLO} {OHI} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem walk : (walk3 {P} 2 {d} Klit {H} {N0} {PP} 64 0 ({N0} + ({N} - 1) * {PP} + 1) 0).2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem obtuse : checkObtRange {P} 2 Klit {WO} 64 {OLO} {OHI} = true := by
  decide +kernel

/-- `0 < F_{d}` on `[γ₀, π]`. -/
theorem F_pos : ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Fgam {d} γ :=
  gamma3_cover_sound (by norm_num) mem_Klit guards walk obtuse

end Sausage.Gamma3All.D{d}
'''


def read_probe(path):
    ks = {}
    for line in open(path):
        m = re.match(r"d=(\d+) K=\[(-?\d+),(-?\d+)\]", line)
        if m:
            ks[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
    return ks


def main(argv):
    probe = None
    if "--check-k" in argv:
        k = argv.index("--check-k")
        probe = read_probe(argv[k + 1])
        del argv[k:k + 2]
    ds = [int(x) for x in argv] or list(DS)
    if probe is None:
        print("refusing: --check-k PROBE_OUT is required (the even-d K literals come from it)")
        return 2
    for d in ds:
        if d not in probe:
            print(f"refusing: d = {d} missing from the probe output")
            return 2
        mine = k_gen(P, d)
        if mine is not None and mine != probe[d]:
            print(f"refusing: d = {d}: python ofRat mirror {mine} != native KgenDI {probe[d]}")
            return 2
        klo, khi = probe[d]
        path = os.path.join(OUT, f"D{d}.lean")
        with open(path, "w") as f:
            f.write(gen(d, klo, khi))
        print("wrote", os.path.normpath(path), "K", (klo, khi),
              "mirror", "agrees" if mine is not None else "n/a (even d)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
