import SausageLean.G3.Cert6Walk
import SausageLean.G3.Cert6Box_0_0_0
import SausageLean.G3.Cert6Box_0_0_1
import SausageLean.G3.Cert6Box_0_0_2
import SausageLean.G3.Cert6Box_0_1_1

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = 6` — the assembly of the box certificates (lane `leang3`)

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

open Sausage.Cert Sausage.Cert.DI Sausage.G3 Sausage.Cert1D InnerProductGeometry Sausage

namespace Sausage.G3.Cert6

/-- Every `Done` triple's chunks are certified (`Cert6Box_*`). -/
theorem done_all : ∀ e ∈ Done, ChunkAll 48 2 6 549755813888 185 2 4 13194139533312 13194139533312 133 3 e.1
    (listS e.2) 11 := by
  unfold Done
  exact List.forall_mem_cons.2 ⟨Cert6Box_0_0_0.box_all, List.forall_mem_cons.2 ⟨Cert6Box_0_0_1.box_all, List.forall_mem_cons.2 ⟨Cert6Box_0_0_2.box_all, List.forall_mem_cons.2 ⟨Cert6Box_0_1_1.box_all, List.forall_mem_nil _⟩⟩⟩⟩

end Sausage.G3.Cert6
