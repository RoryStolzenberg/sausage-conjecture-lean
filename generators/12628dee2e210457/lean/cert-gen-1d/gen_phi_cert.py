#!/usr/bin/env python3
"""STATUS: LIVE -- lane leancert1d, 2026-10-07.

Generator of lean/SausageLean/Cert1D/PhiCert{5,6,7}.lean: the per-d kernel certificates for
lem:phi-cert (a) in its consumed form (Phi_pos: 0 < Phi_d R on [R_*, R_max(m*_d, gamma0)], R_* = arccos t(2),
the lemma's own interval) from the generic checker
Cert1D/PhiGen.lean.

Grid: scale p = 48, m = 2 term pairs, sin with two halvings. Three blocks of panels per d, of
widths 2^-8, 2^-11, 2^-14 rad (the margin of Phi_d is ~ 6e-4 at R_max and > 0.05 below 140 deg;
the panel loss is A'(R) * width with A' <= 4): block 1 from R_s = 382/256 = 1.49219 <= arccos t(2)
= 1.49337 to R_max - 12 deg, block 2 to R_max - 2 deg, block 3 to past R_e, where R_e is a dyadic
upper bound of R_max certified through Rmax_le_of_bounds with gamma0 in [glo, ghi]/2^48 (two cos
checks). The parameters below were computed by lean/cert-gen-1d/phi_params.py-style arithmetic
(python float bisection of C_d^{-1}; recorded in the lane log phiparams.txt) and VERIFIED natively
by the same checkers before the kernel run (scratch phiruler.lean).

The emitted headers name this file and its CONTENT HASH (sha256 of this file, 16-hex prefix; it
imports no project module), computed at run time (rule 15).

Usage: python3 -u lean/cert-gen-1d/gen_phi_cert.py   (writes the three files; idempotent)
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "SausageLean", "Cert1D")

P = 48
GLO = 203431605309130          # floor((gamma0 - 2^-30) 2^48), gamma0 = arccos(3/4) = 0.72273424781
GHI = 203431605833419          # ceil((gamma0 + 2^-30) 2^48)
RS8 = 382                      # R_s = 382 / 2^8 = 1.4921875 <= arccos t(2) = 1.4933687
W1, W2, W3 = 2 ** 40, 2 ** 37, 2 ** 34   # 2^-8, 2^-11, 2^-14 rad at scale 2^48

# d -> (word, mstar, Re (scale 2^48), e1 (2^-8 units), e2 (2^-11 units), e3 (2^-14 units))
DS = {
    5: dict(word="five", mstar=36, Re=720521921208981, e1=601, e2=5170, e3=41940,
            Rmax="2.559800456 (146.6658°)"),
    6: dict(word="six", mstar=39, Re=764208499115342, e1=641, e2=5488, e3=44483,
            Rmax="2.715006359 (155.5584°)"),
    7: dict(word="seven", mstar=39, Re=791801862361824, e1=666, e2=5689, e3=46089,
            Rmax="2.813037678 (161.1752°)"),
}

FUEL = 64


def split(lo, hi, maxn):
    """Consecutive [a, b) pieces of at most maxn panels."""
    out = []
    a = lo
    while a < hi:
        b = min(a + maxn, hi)
        out.append((a, b))
        a = b
    return out


def code_hash():
    """sha256 of this file, 16-hex prefix: the generator content hash every header carries."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def gen(d):
    hsh = code_hash()
    c = DS[d]
    w = c["word"]
    blocks = [(1, W1, RS8, c["e1"]), (2, W2, c["e1"] * 8, c["e2"]), (3, W3, c["e2"] * 8, c["e3"])]
    decls = []
    dispatch = []
    for (b, W, lo, hi) in blocks:
        pieces = split(lo, hi, 120)
        names = []
        for j, (a, bb) in enumerate(pieces):
            name = f"phi{w}_b{b}_{j + 1}"
            names.append((name, a, bb))
            decls.append(
                f"set_option maxHeartbeats 0 in\n"
                f"theorem {name} : checkPhiRange {P} 2 {d} (K{w}DI {P}) {W} {FUEL} {a} {bb} = true := by\n"
                f"  decide +kernel")
        # the block's panel facts, dispatched by index
        lines = [f"theorem phi{w}_block{b} : ∀ i : ℕ, {lo} ≤ i → i < {hi} →",
                 f"    checkPhiPanel {P} 2 {d} (K{w}DI {P}) (i * {W}) ((i + 1) * {W}) = true := by",
                 "  intro i h1 h2"]
        for j, (name, a, bb) in enumerate(names):
            if j < len(names) - 1:
                lines.append(f"  rcases Nat.lt_or_ge i {bb} with h | h")
                lines.append(f"  · exact checkPhiRange_sound {FUEL} {a} {bb} {name} i (by omega) h")
            else:
                lines.append(f"  · exact checkPhiRange_sound {FUEL} {a} {bb} {name} i (by omega) h2")
        dispatch.append("\n".join(lines))
    body = "\n\n".join(decls) + "\n\n" + "\n\n".join(dispatch)
    e1, e2, e3 = c["e1"], c["e2"], c["e3"]
    return f'''import SausageLean.Cert1D.PhiGen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Φ_{d} > 0` on `[arccos t(2), R_max(m*_{d}, γ₀)]` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_phi_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `{hsh}`
(sha256 of `gen_phi_cert.py`, 16-hex prefix; it imports no project module).
`lem:phi-cert` (a) at `d = {d}` on the lemma's interval `[R_*, R_max(m*, γ₀)]`, `R_* = arccos t(2)`, in the
form `AllD.Phi_cert_low` consumes, `Φ_{d} > 0` (the lemma's bound `Φ_d ≥ 0.00024` is not stated here);
`m*_{d} = {c["mstar"]}` (`mstar`), through `Φ_d = A − I` with both terms monotone in `R` and in closed
form (`PhiClosed.lean`: `capMeasure_eq_Jsin`, `phi_integral_eq`).

Grid (scale `2^48`, `m = 2`, `sin` with two halvings): `R_s = 382/256 ≤ arccos t(2)`
(`phiStartGuard`); block 1 panels of `2^-8` rad on `[382, {e1}]/2^8`, block 2 of `2^-11` on
`[{e1 * 8}, {e2}]/2^11`, block 3 of `2^-14` on `[{e2 * 8}, {e3}]/2^14 ∋ R_e`; `R_max = {c["Rmax"]}`
and `R_e = {c["Re"]}/2^48` with `R_max ≤ R_e` by `phiEndGuards` (`γ₀ ∈ [{GLO}, {GHI}]/2^48`).
Each `checkPhiRange` declaration covers ≤ 120 panels (kernel state is retained per declaration).

Deliverable, in the shape of `AllD.Phi_cert_low` at `d = {d}`: `Phi_pos_{w}`.
-/

open Real Sausage.Cert Sausage.Cert.DI Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards and on each ≤ 120-panel tree runs well past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem phi{w}_start : phiStartGuard {P} 2 {RS8 * W1} = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem phi{w}_end : phiEndGuards {P} 2 {d} {c["mstar"]} {GLO} {GHI} {c["Re"]} = true := by
  decide +kernel

theorem T_{w}_le : T {d} ≤ √2 ^ {d} := by
  unfold T
  rw [div_le_iff₀ (K_pos {d})]
  linarith [K_{w}_sqrt2, mul_comm (Sausage.K {d}) (√2 ^ {d})]

{body}

/-- **`lem:phi-cert` (a) at `d = {d}`**, consumed form `Φ_{d} > 0` (`AllD.Phi_cert_low` at `d = {d}`). -/
theorem Phi_pos_{w} {{R : ℝ}} (h1 : Real.arccos (tHole 2) ≤ R)
    (h2 : R ≤ Rmax {d} (mstar {d}) gamma0) : 0 < Phi {d} R := by
  have hd : (3 : ℕ) ≤ {d} := by norm_num
  have hm : mstar {d} = {c["mstar"]} := by decide
  rw [hm] at h2
  have hs := phiStartGuard_sound phi{w}_start
  have he := phiEndGuards_sound (by norm_num) phi{w}_end
  have hR1 : (({RS8} : ℕ) : ℝ) * (({W1} : Int) : ℝ) / 2 ^ {P} ≤ R := by
    refine le_trans (le_of_eq ?_) (hs.trans h1)
    norm_num
  have hR2 : R ≤ (({e3} : ℕ) : ℝ) * (({W3} : Int) : ℝ) / 2 ^ {P} := by
    refine (h2.trans he).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  have hb1 : (({e1} : ℕ) : ℝ) * (({W1} : Int) : ℝ) / 2 ^ {P} =
      (({e1 * 8} : ℕ) : ℝ) * (({W2} : Int) : ℝ) / 2 ^ {P} := by norm_num
  have hb2 : (({e2} : ℕ) : ℝ) * (({W2} : Int) : ℝ) / 2 ^ {P} =
      (({e2 * 8} : ℕ) : ℝ) * (({W3} : Int) : ℝ) / 2 ^ {P} := by norm_num
  rcases le_or_gt R ((({e1} : ℕ) : ℝ) * (({W1} : Int) : ℝ) / 2 ^ {P}) with hc1 | hc1
  · exact phi_block_sound hd (mem_K{w}DI {P}) T_{w}_le (by norm_num) (by norm_num)
      phi{w}_block1 R hR1 hc1
  rcases le_or_gt R ((({e2} : ℕ) : ℝ) * (({W2} : Int) : ℝ) / 2 ^ {P}) with hc2 | hc2
  · exact phi_block_sound hd (mem_K{w}DI {P}) T_{w}_le (by norm_num) (by norm_num)
      phi{w}_block2 R (by rw [← hb1]; exact hc1.le) hc2
  · exact phi_block_sound hd (mem_K{w}DI {P}) T_{w}_le (by norm_num) (by norm_num)
      phi{w}_block3 R (by rw [← hb2]; exact hc2.le) hR2

/-- Shape identity with `AllD.Phi_cert_low` at `d = {d}` (the binders `hd`, `hd'` instantiated). -/
example : ∀ {{R : ℝ}} (_ : Real.arccos (tHole 2) ≤ R) (_ : R ≤ Rmax {d} (mstar {d}) gamma0),
    0 < Phi {d} R := @Phi_pos_{w}

/-- info: 'Sausage.Cert1D.Phi_pos_{w}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Phi_pos_{w}

end Sausage.Cert1D
'''


def main():
    for d in sorted(DS):
        path = os.path.join(OUT, f"PhiCert{d}.lean")
        with open(path, "w") as f:
            f.write(gen(d))
        print("wrote", os.path.normpath(path))


if __name__ == "__main__":
    sys.exit(main())
