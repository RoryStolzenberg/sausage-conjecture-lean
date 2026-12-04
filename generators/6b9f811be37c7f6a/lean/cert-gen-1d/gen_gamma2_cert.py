#!/usr/bin/env python3
"""STATUS: LIVE -- lane leancert1d, 2026-10-07.

Generator of lean/SausageLean/Cert1D/Gamma2Cert{5,6,7}.lean: the per-d kernel certificates for
lem:gamma2-cert in its consumed form (pair_rung_cert, pair_rung_cert_pos: 0 < M({eta, eta'}, 2) for pairs at
angle gamma in [gamma0, 90 deg]) from the generic checker Cert1D/Gamma2Gen.lean.

Grid (Cert1D/Gamma2Gen.lean: g2h, g2n0, g2P, g2N): scale p = 48, m = 2 term pairs, boxes of
h = 2^-9 rad on [0, 402/512] for the Riemann lower sum of Ghat, 28 gamma-panels of 2^-5 rad
(1.79 deg) from 370/512 = 0.72266 <= gamma0 to 818/512 = 1.598 >= pi/2. One `decide +kernel`
for the guards and one for the walk (402 boxes) per d.

The emitted headers name this file and its CONTENT HASH (sha256 of this file, 16-hex prefix; it
imports no project module), computed at run time (rule 15).

Usage: python3 -u lean/cert-gen-1d/gen_gamma2_cert.py   (writes the three files; idempotent)
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "SausageLean", "Cert1D")

DS = {
    5: dict(word="five", Kval="16/15",
            ruler="the record's panel `[88°, 90°]`: `G ∈ [0.14682, 0.17318]`; "
                  "this certificate's lower bound on `[87.96°, 89.75°]` is `0.12773`, below the "
                  "record's upper bound (a lower bound above a certified upper bound would be the "
                  "unsound sign); at `[60°, 62°]` the record has `[0.10481, 0.13378]`, this "
                  "certificate `0.08589` on `[59.31°, 61.10°]`",
            lb0="0.05108", lb90="0.12856", paper="0.0671"),
    6: dict(word="six", Kval="5π/16",
            ruler="the record (same layout) is the comparand; this "
                  "certificate's lower bounds run from `0.07547` at `[41.41°, 43.20°]` to "
                  "`0.15178` at `[89.75°, 91.54°]`",
            lb0="0.07547", lb90="0.15178", paper="0.1015"),
    7: dict(word="seven", Kval="32/35",
            ruler="the record (same layout) is the comparand; this "
                  "certificate's lower bounds run from `0.09706` at `[41.41°, 43.20°]` to "
                  "`0.16998` at `[89.75°, 91.54°]`",
            lb0="0.09706", lb90="0.16998", paper="0.1199"),
}


def code_hash():
    """sha256 of this file, 16-hex prefix: the generator content hash every header carries."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def gen(d):
    hsh = code_hash()
    c = DS[d]
    w = c["word"]
    return f'''import SausageLean.Cert1D.Gamma2Gen
import SausageLean.Cert1D.KConst

/-!
# The kernel-checked certificate: `Γ₂ > 0` on `[γ₀, 90°]` at `d = {d}` (lane `leancert1d`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-1d/gen_gamma2_cert.py`,
do not edit) — lane `leancert1d`, 2026-10-07. Generator content hash `{hsh}`
(sha256 of `gen_gamma2_cert.py`, 16-hex prefix; it imports no project module).
`lem:gamma2-cert` at `d = {d}` in the form `AllD.pair_rung_cert` consumes, `Γ₂ > 0` (the lemma's bound
`Γ₂ ≥ {c["paper"]}` is not stated here), through the rank-2 reduction
`𝔐({{η, η′}}, 2) = (K_{d}/π) ∫_0^{{γ/2}} Ĝ − γ/π` (`PairAcute.lean`) and the closed form of `Ĝ`
below `45°` (`GhatClosed.lean`); `K {d} = {c["Kval"]}` (`Cert1D/KConst.lean`).

Grid (`Gamma2Gen.lean`): scale `p = 48`, `m = 2`, boxes of `2^-9` rad, `28` panels of `2^-5` rad
from `0.72266 ≤ γ₀` to `1.598 ≥ π/2`; one `decide +kernel` for the guards, one for the walk.

Cross-check against an independent record of `Γ₂` on 2° panels: {c["ruler"]}.
The certified lower bounds of `𝔐` per panel (native evaluation of the same walk) run from
`{c["lb0"]}` on the first panel to `{c["lb90"]}` on the last.

Deliverables at `d = {d}`, in the shape `AllD.pair_rung_cert` consumes (`≥ 0`, and
strict): `pair_rung_cert_{w}`, `pair_rung_cert_pos_{w}`.
-/

open Real Sausage.Cert Sausage.Cert.DI InnerProductGeometry Sausage

namespace Sausage.Cert1D

-- `decide +kernel` on the guards and on the 402-box walk runs well past the default
-- heartbeat budget.
set_option maxHeartbeats 0 in
theorem gamma2{w}_guards : gamma2Guards 48 2 (K{w}DI 48) g2h g2n0 g2P g2N = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem gamma2{w}_walk :
    (walk 48 2 {d} (K{w}DI 48) g2h g2n0 g2P 64 0 (g2n0 + (g2N - 1) * g2P + 1) 0).2 = true := by
  decide +kernel

/-- **`lem:gamma2-cert` at `d = {d}`, strict** (the consumed form `Γ₂ > 0`). -/
theorem pair_rung_cert_pos_{w} {{η η' : E {d}}} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η')
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) : 0 < Mnear {d} {{η, η'}} 2 :=
  gamma2_cover_sound (by norm_num) (mem_K{w}DI 48) gamma2{w}_guards gamma2{w}_walk hη hη' hne h1 h2

/-- **`lem:gamma2-cert` at `d = {d}`, non-strict** (`Γ₂ ≥ 0`). -/
theorem pair_rung_cert_{w} {{η η' : E {d}}} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) (hne : η ≠ η')
    (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) : 0 ≤ Mnear {d} {{η, η'}} 2 :=
  (pair_rung_cert_pos_{w} hη hη' hne h1 h2).le

/-- Shape identity with `Cert1D.pair_rung_cert_le_seven` and `Cert1D.pair_rung_cert_pos_le_seven` at `d = {d}`
(the binders `hd`, `hd'` instantiated). -/
example : ∀ {{η η' : E {d}}} (_ : ‖η‖ = 1) (_ : ‖η'‖ = 1) (_ : η ≠ η') (_ : gamma0 ≤ angle η η')
    (_ : angle η η' ≤ π / 2), 0 ≤ Mnear {d} {{η, η'}} 2 := @pair_rung_cert_{w}
example : ∀ {{η η' : E {d}}} (_ : ‖η‖ = 1) (_ : ‖η'‖ = 1) (_ : η ≠ η') (_ : gamma0 ≤ angle η η')
    (_ : angle η η' ≤ π / 2), 0 < Mnear {d} {{η, η'}} 2 := @pair_rung_cert_pos_{w}

/-- info: 'Sausage.Cert1D.pair_rung_cert_{w}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_{w}

/-- info: 'Sausage.Cert1D.pair_rung_cert_pos_{w}' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_rung_cert_pos_{w}

end Sausage.Cert1D
'''


def main():
    for d in sorted(DS):
        path = os.path.join(OUT, f"Gamma2Cert{d}.lean")
        with open(path, "w") as f:
            f.write(gen(d))
        print("wrote", os.path.normpath(path))


if __name__ == "__main__":
    sys.exit(main())
