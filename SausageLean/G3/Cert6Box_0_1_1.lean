import SausageLean.G3.Cert6Data

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 6` — the stage-2 box triple `(0, 1, 1)`, 11 chunks (lane `leang3`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-g3/gen_g3_cert.py 6
<native-output>`, do not edit) — lane `leang3`, 2026-10-07. Generator content hash `424b022007529367`
(sha256 of `gen_g3_cert.py`, 16-hex prefix; it imports no project module); `cert-gen-g3/g3_repro.py`
re-emits the tree from the literals of `Cert6Data.lean`. `lem:gamma3-cert` at `d = 6`, in the
consumed form `𝔐(E, 2) > 0` (`Gamma3All.triple_rung_cert`, the proof of `AllD.triple_rung_cert`,
applies `Mnear_pos_of_cert` to these facts), through the stage-2 bridge `G3/Bridge.lean` and the sweep `G3/Sweep.lean`.

Grid: scale `2^48`, `m = 2`; the `Ĝ` walk on boxes of `2^-9` rad, `109` panels of `2^-7` rad from
`2·185/512 ≤ γ₀` to `≥ π/2`, obtuse panels of `2^-8` rad on `[403, 805]/256`; boxes of `Q = 4`
panels (`2^-5` rad = `1.79°`), `nc = 19` boxes to `γ_c = 674/512 = 75.4°`; cells of `3·2^-6` rad
(`2.69°`), `33` rows on `[0, 1.547]` in `11` chunks of `3`, `133` columns on `[0, 6.234]`.
-/

open Sausage.Cert Sausage.Cert.DI Sausage.G3 Sausage.Cert1D

namespace Sausage.G3.Cert6Box_0_1_1

-- each chunk is `399` cells of interval arithmetic under `decide +kernel`, past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem c0 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 0 (26149780586046) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c1 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 1 (61856378749455) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c2 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 2 (79142367208236) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c3 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 3 (88611256139043) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c4 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 4 (93785145647673) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c5 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 5 (78704809633402) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c6 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 6 (50579962470442) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c7 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 7 (29112216362859) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c8 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 8 (14321209344639) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 9 (5098874228144) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem c10 : chunkOK 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1) 10 (700161473056) = true := by
  decide +kernel

/-- All `11` chunks of the box triple `(0, 1, 1)`. -/
theorem box_all : ChunkAll 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 (0, 1, 1)
    (listS [26149780586046, 61856378749455, 79142367208236, 88611256139043, 93785145647673, 78704809633402, 50579962470442, 29112216362859, 14321209344639, 5098874228144, 700161473056]) 11 :=
  chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_succ (chunkAll_zero _ _ _ _ _ _ _ _ _ _ _ _ _) c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10

end Sausage.G3.Cert6Box_0_1_1
