import SausageLean.Kernel

/-!
# `lem:dp-bounds` (a) at `8 ≤ d ≤ 41`: the pair set and the uniform floor

The two definitions that `lem:dp-bounds` (a) at `8 ≤ d ≤ 41` is stated with: the pairs
`(d, k) ∈ 𝒫` with `8 ≤ d ≤ 41`, and the uniform floor `2.6·10⁻⁴` that replaces `ε_{d,k}`. The
statement itself, `AllD.dp_bounds_mid`, is in `AllD/Statements.lean`, which imports this file.

The certificate rows of that lemma (and of the uniform-floor statements at `d ≤ 7`,
`AllD/DPSmall.lean`) state their bounds with these definitions and import this file, NOT
`Statements`: a change to a statement there, or a swap of one of its `sorry`s for a proof, then
leaves every built certificate row valid. Nothing here is a `sorry`.
-/

noncomputable section

namespace Sausage.AllD

/-- The pairs `(d, k) ∈ 𝒫` with `8 ≤ d ≤ 41`: `𝒫` (`ssec:dp-bounds`) is "the set of pairs `(d, k)`
with `5 ≤ d ≤ 41` and `4 ≤ k ≤ m* − 1`", excluding only pairs at `d ≤ 7`. -/
def dpPairMid (d k : ℕ) : Prop := 8 ≤ d ∧ d ≤ 41 ∧ 4 ≤ k ∧ k ≤ mstar d - 1

/-- The uniform floor of `lem:dp-bounds` at `c38664d8`: "Here `ε_{d,k} ≥ 2.6·10⁻⁴` for every
pair". `tab:dp-bounds` only reports the least computed value per group, and the proof of
`prop:key` uses only `ε > 0`. -/
def epsDPfloor : ℝ := 2.6e-4

theorem epsDPfloor_pos : 0 < epsDPfloor := by
  unfold epsDPfloor; norm_num

end Sausage.AllD
