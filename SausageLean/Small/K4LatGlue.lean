import SausageLean.Small.K4LatSound
import SausageLean.Small.K4Glue

/-!
# The (L′) node evaluator meets the k = 4 glue's interface

STATUS: LIVE — lane `k4fin`, 2026-10-12. `RegionSound p (regionL p sl)`: the glue's hypothesis on a
three-cap evaluator (`Small/K4Glue.lean`), discharged by `regionL_sound`. The glue asks for the enclosure
under `0 ≤ c_k`; `regionL_sound` needs no sign condition, so the hypothesis is dropped. This is the one
declaration the certificate glue cites for the node evaluator (`boxChkL_sound_of_nodeRuns`'s `hev`).
-/

open Sausage.Cert Sausage.Cert.DI

namespace Sausage.Small.K4Lat

/-- **The production evaluator is `RegionSound`**, for every scale `p` and `arccos` table depth `sl`. -/
theorem regionSound_regionL (p sl : ℕ) : K4.RegionSound p (regionL p sl) :=
  fun n hn G01 G02 G12 C0 C1 C2 c hG hC _ h => regionL_sound n hn hG hC h

end Sausage.Small.K4Lat
