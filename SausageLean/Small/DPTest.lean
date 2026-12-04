import SausageLean.Small.DP

/-!
# Smoke tests for `dpCheck` (rule 19: a check that cannot fail is no check)

A two-band row at scale `2^0` whose value `V_0(0) = 1` is computed by hand in the docstring of
`tiny`; the passing certificate at `target = 1`, and three FAILING ones: the target raised to `2`,
the potential `P_0(0)` raised above the true value (fails (B)), and a list of the wrong length.
-/

namespace Sausage.Small.DP

/-- `b_0 = 2`, `b_1 = 1`, `Ĝ_0 = Ĝ_1 = (0, 1)`, `a_1 = 0`, `c_1 = 1`, `1, 2 ∈ 𝒟`. Paths: `q = 0`
costs `2`; `q = 1` with `j_1 = 0` costs `0 + 1 = 1`, with `j_1 = 1` costs `2 + 0 = 2`. So
`V_0(0) = 1`; `P_1 = (1, 0)`, `S_0 = (1, 2)`, `P_0 = (1, 0)`. -/
def tiny (target : Int) (p00 : Int) : DPCert where
  p := 0
  J := 1
  js := 0
  s := 0
  deltaHi := 0
  target := target
  bands := [
    { b := 2, G := [(0, 0), (1, 1)], P := [p00, 0], S := [1, 2], a := 0, c := 0, inD := true },
    { b := 1, G := [(0, 0), (1, 1)], P := [1, 0], S := [], a := 0, c := 1, inD := true }]
  lastInD := true

example : dpCheck (tiny 1 1) = true := by decide
example : dpCheck (tiny 2 1) = false := by decide
example : dpCheck (tiny 2 2) = false := by decide

/-- The same row with a short `S_0`: fails the lockstep. -/
def tinyShort : DPCert :=
  { tiny 1 1 with bands := [
    { b := 2, G := [(0, 0), (1, 1)], P := [1, 0], S := [1], a := 0, c := 0, inD := true },
    { b := 1, G := [(0, 0), (1, 1)], P := [1, 0], S := [], a := 0, c := 1, inD := true }] }

example : dpCheck tinyShort = false := by decide

/-- With `2 ∉ 𝒟` the only path is `q = 0`, cost `2`: `P_0(0) = 1` is still a valid potential
(it is only a lower bound), so the check passes at target `1`, and a certificate claiming `2`
must raise `P_0(0)` to `2`, which (B) rejects (`S_0(0) = 1`) — unless `S_0` is also raised: with
`S_0 = (3, 3)` the (S1) check at the admissible cell `j = 0` of band `1` rejects
(`3 ≤ 2·0 + 1` is false). -/
def tinyNoEnd : DPCert := { tiny 1 1 with lastInD := false }

example : dpCheck tinyNoEnd = true := by decide
example : dpCheck { tinyNoEnd with target := 2 } = false := by decide

def tinyRaised : DPCert :=
  { tiny 2 2 with bands := [
    { b := 2, G := [(0, 0), (1, 1)], P := [2, 0], S := [3, 3], a := 0, c := 0, inD := true },
    { b := 1, G := [(0, 0), (1, 1)], P := [1, 0], S := [], a := 0, c := 1, inD := true }] }

example : dpCheck tinyRaised = false := by decide

end Sausage.Small.DP
