import SausageLean.G3.Cert5Data

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 5` — the stage-2 box triple `(1, 3, 6)`, 11 chunks (lane `leang3`)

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

namespace Sausage.G3.Cert5Box_1_3_6

-- each chunk is `399` cells of interval arithmetic under `decide +kernel`, past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem c0 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 0 (20742977591615) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 1 (49378370750892) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 2 (62000004266524) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 3 (66381944804080) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 4 (71265447376829) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 5 (66098060050865) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 6 (44338056874119) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 7 (25952949870446) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 8 (12846204913810) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 9 (4584663160479) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6) 10 (633046349721) = true := by
  decide +kernel

/-- All `11` chunks of the box triple `(1, 3, 6)`. -/
theorem box_all : ChunkAll 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (1, 3, 6)
    (listS [20742977591615, 49378370750892, 62000004266524, 66381944804080, 71265447376829, 66098060050865, 44338056874119, 25952949870446, 12846204913810, 4584663160479, 633046349721]) 11 :=
  chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_zero _ _ _ _ _ _ _ _ _ _ _ _ _) c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10

end Sausage.G3.Cert5Box_1_3_6
