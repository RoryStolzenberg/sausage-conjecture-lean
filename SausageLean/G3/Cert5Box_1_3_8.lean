import SausageLean.G3.Cert5Data

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 5` — the stage-2 box triple `(1, 3, 8)`, 11 chunks (lane `leang3`)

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

namespace Sausage.G3.Cert5Box_1_3_8

-- each chunk is `399` cells of interval arithmetic under `decide +kernel`, past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem c0 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 0 (20635574413919) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 1 (48696286907111) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 2 (60709550853846) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 3 (64051348070132) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 4 (67170323956615) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 5 (61864429883423) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 6 (41733038617635) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 7 (24547751356142) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 8 (12211035971324) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 9 (4380767432179) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8) 10 (602234652305) = true := by
  decide +kernel

/-- All `11` chunks of the box triple `(1, 3, 8)`. -/
theorem box_all : ChunkAll 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 8)
    (listS [20635574413919, 48696286907111, 60709550853846, 64051348070132, 67170323956615, 61864429883423, 41733038617635, 24547751356142, 12211035971324, 4380767432179, 602234652305]) 11 :=
  chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_zero _ _ _ _ _ _ _ _ _ _ _ _ _) c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10

end Sausage.G3.Cert5Box_1_3_8
