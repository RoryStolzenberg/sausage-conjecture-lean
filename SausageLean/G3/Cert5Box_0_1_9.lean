import SausageLean.G3.Cert5Data

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 5` — the stage-2 box triple `(0, 1, 9)`, 11 chunks (lane `leang3`)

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

namespace Sausage.G3.Cert5Box_0_1_9

-- each chunk is `399` cells of interval arithmetic under `decide +kernel`, past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem c0 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 0 (24970839152391) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 1 (55604605941257) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 2 (66962521570546) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 3 (68299460576029) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 4 (67931093819474) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 5 (59648515330222) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 6 (39566815160534) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 7 (23078484558290) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 8 (11408480716300) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 9 (4076487339855) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9) 10 (560625469118) = true := by
  decide +kernel

/-- All `11` chunks of the box triple `(0, 1, 9)`. -/
theorem box_all : ChunkAll 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 9)
    (listS [24970839152391, 55604605941257, 66962521570546, 68299460576029, 67931093819474, 59648515330222, 39566815160534, 23078484558290, 11408480716300, 4076487339855, 560625469118]) 11 :=
  chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_zero _ _ _ _ _ _ _ _ _ _ _ _ _) c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10

end Sausage.G3.Cert5Box_0_1_9
