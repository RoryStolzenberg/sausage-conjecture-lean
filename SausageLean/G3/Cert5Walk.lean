import SausageLean.G3.Cert5Data

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 5` — the guards, the walk, the obtuse range and the final bookkeeping (lane `leang3`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-g3/gen_g3_cert.py 5
<native-output>`, do not edit) — lane `leang3`, 2026-10-07. Generator content hash `424b022007529367`
(sha256 of `gen_g3_cert.py`, 16-hex prefix; it imports no project module); `cert-gen-g3/g3_repro.py`
re-emits the tree from the literals of `Cert5Data.lean`. `lem:gamma3-cert` at `d = 5`, in the
consumed form `𝔐(E, 2) > 0` (`Gamma3All.triple_rung_cert`, the proof of `AllD.triple_rung_cert`,
applies `Mnear_pos_of_cert` to these facts), through the stage-2 bridge `G3/Bridge.lean` and the sweep `G3/Sweep.lean`.

Grid: scale `2^48`, `m = 2`; the `Ĝ` walk on boxes of `2^-9` rad, `109` panels of `2^-7` rad from
`2·185/512 ≤ γ₀` to `≥ π/2`, obtuse panels of `2^-8` rad on `[403, 805]/256`; boxes of `Q = 4`
panels (`2^-5` rad = `1.79°`), `nc = 19` boxes to `γ_c = 674/512 = 75.4°`; cells of `3·2^-6` rad
(`2.69°`), `33` rows on `[0, 1.547]` in `11` chunks of `3`, `133` columns on `[0, 6.234]`.
-/

open Sausage.Cert Sausage.Cert.DI Sausage.G3 Sausage.Cert1D

namespace Sausage.G3.Cert5

-- `decide +kernel` on the walk, the obtuse range and the sweep's bookkeeping runs past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem guards_ok : g3Guards 48 2 (KfiveDI 48) 549755813888 185 2 109 1099511627776 403 805 4 19 13194139533312 13194139533312
    133 3 11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem walk_ok : (walkV 48 2 5 (KfiveDI 48) 549755813888 185 2 Ls 64 0 (185 + (109 - 1) * 2 + 1) 0).2 =
    true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem obt_ok : obtCheck 48 2 (KfiveDI 48) 1099511627776 403 805 ObtL = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem final_ok : finalOK 48 (KfiveDI 48) 109 4 19 Ls ObtL Done 11 = true := by
  decide +kernel

end Sausage.G3.Cert5
