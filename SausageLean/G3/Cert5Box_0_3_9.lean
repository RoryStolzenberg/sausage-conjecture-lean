import SausageLean.G3.Cert5Data

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 5` — the stage-2 box triple `(0, 3, 9)`, 11 chunks (lane `leang3`)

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

namespace Sausage.G3.Cert5Box_0_3_9

-- each chunk is `399` cells of interval arithmetic under `decide +kernel`, past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem c0 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 0 (21222106127707) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 1 (50460432370520) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 2 (62356325115206) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 3 (64905783888750) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 4 (66430990476189) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 5 (60088931383220) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 6 (40361723940223) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 7 (23696439203616) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 8 (11775945223713) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 9 (4227933864561) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9) 10 (585455780977) = true := by
  decide +kernel

/-- All `11` chunks of the box triple `(0, 3, 9)`. -/
theorem box_all : ChunkAll 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 3, 9)
    (listS [21222106127707, 50460432370520, 62356325115206, 64905783888750, 66430990476189, 60088931383220, 40361723940223, 23696439203616, 11775945223713, 4227933864561, 585455780977]) 11 :=
  chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_zero _ _ _ _ _ _ _ _ _ _ _ _ _) c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10

end Sausage.G3.Cert5Box_0_3_9
