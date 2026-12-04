import SausageLean.Assembly
import SausageLean.CollinearMargins
import cover.Top

/-!
# The local inequality (`thm:local`) for every packing

`thm:local`: let `d ≥ 5` and let `C` be the centre set of a packing of `n` unit balls in `ℝ^d`.
Then (a) `μ_i ≥ 0` for every `i`; (b) if moreover `c_i` is a vertex of `conv C` and its Voronoi
cell has at least two facets, then `μ_i > 0`.

* `mu_nonneg` is (a) for every packing, by cases on collinearity: a collinear packing by the
  margins of `lem:collinear` (`mu_nonneg_of_collinear`, every `d ≥ 1`), any other by the case
  analysis of `sec:proof` (`mu_nonneg_of_not_collinear`).
* `local_inequality` is (a) and (b) together. In (b), "`c_i` is a vertex of `conv C`" is read as
  `θ_i > 0` (`lem:neighbours` (c)) and "its Voronoi cell has at least two facets" as
  `m_i ≥ 2` facet neighbours; (b) is `vertex_rigid`.

The paper's proof of (a) does not split off collinear packings: their cells are covered by
`cor:far` and `lem:k01`. Here they go through `lem:collinear`, which computes every margin of a
collinear packing exactly.
-/

namespace Sausage

/-- **`thm:local` (a)**: every cell of a packing in `ℝ^d`, `d ≥ 5`, has `μ_i ≥ 0`. -/
theorem mu_nonneg {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) : 0 ≤ mu C c := by
  by_cases hcol : Collinear ℝ (C : Set (E d))
  · exact mu_nonneg_of_collinear (by omega) hC hcol hc
  · exact mu_nonneg_of_not_collinear @Trk.near_part_nonneg_five_proof hd hC hcol hc

/-- **`thm:local`**, both parts, `d ≥ 5`: (a) `μ_i ≥ 0`; (b) a vertex cell (`θ_i > 0`) with at
least two facet neighbours has `μ_i > 0`. -/
theorem local_inequality {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    0 ≤ mu C c ∧ (0 < theta C c → 2 ≤ numClaimants C c → 0 < mu C c) :=
  ⟨mu_nonneg hd hC hc, fun hθ hm =>
    vertex_rigid @Trk.near_part_nonneg_five_proof hd hC hc hθ hm⟩

end Sausage
