import SausageLean.G3.Cert5Data

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 5` — the stage-2 box triple `(3, 3, 4)`, 11 chunks (lane `leang3`)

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

namespace Sausage.G3.Cert5Box_3_3_4

-- each chunk is `399` cells of interval arithmetic under `decide +kernel`, past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem c0 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 0 (19054959589591) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 1 (45848009671106) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 2 (58990062205217) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 3 (64856527178502) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 4 (72492910696140) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 5 (69126796238814) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 6 (46549860828757) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 7 (27262786658777) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 8 (13606303051321) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 9 (4908910429779) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : chunkOK 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4) 10 (681866430463) = true := by
  decide +kernel

/-- All `11` chunks of the box triple `(3, 3, 4)`. -/
theorem box_all : ChunkAll 48 2 5 549755813888 185 2 4 13194139533312 13194139533312 133 3 (3, 3, 4)
    (listS [19054959589591, 45848009671106, 58990062205217, 64856527178502, 72492910696140, 69126796238814, 46549860828757, 27262786658777, 13606303051321, 4908910429779, 681866430463]) 11 :=
  chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_zero _ _ _ _ _ _ _ _ _ _ _ _ _) c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10

end Sausage.G3.Cert5Box_3_3_4
