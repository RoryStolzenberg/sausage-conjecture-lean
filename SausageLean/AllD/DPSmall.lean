import SausageLean.AllD.DPSmallFloor
import SimplexRow.Dispatch

/-!
# `lem:dp-bounds` at `d ≤ 7` with the uniform floor `2.6·10⁻⁴`

`lem:dp-bounds` claims one bound for every pair. At `c38664d8` it said so in words ("Here
`ε_{d,k} ≥ 2.6·10⁻⁴` for every pair. The least value of `ε_{d,k}` computed in each group of pairs
is listed in `tab:dp-bounds`"); since pass 8 its displays carry the floor itself,
`(1 + 2.6·10⁻⁴) T_d`, and `ε_{d,k}` is defined only in `tab:dp-bounds`, as the computed group
minimum. This file states the lemma's two items at `d ≤ 7` with that floor (`AllD.epsDPfloor`), as
`dp_bounds_mid` does at `8 ≤ d ≤ 41`:

* `AllD.dp_bounds_main` — item (a) on `𝒫 ∩ {d ≤ 7}` (`dpPair`);
* `AllD.dp_bounds_five` — item (b), `d = 5`, `6 ≤ k ≤ 11`, at `L₀(k)` (`L0five`).

Both are PROVED (Supplement S.6, one kernel-checked row per pair): by the DP rows `DPRow.*` (the
Theorem FW floor) and the rows with the regular-simplex floor of `lem:sub` `SimplexRow.*`, assembled
in `DPRow.Dispatch` (item (b), and item (a) where a DPRow row exists) and `SimplexRow.Dispatch`
(item (a)). A row may state its `dp_row` theorem against the group value of `tab:dp-bounds`
(`epsDP`, `Small/Frozen.lean`); `dp_floor_of_group` (`AllD/DPSmallFloor.lean`) turns any such row
into an instance of the statements here.

The only consumer, `ladder_rung_list_small`, needs `ε > 0` and nothing else (`ssec:keyprop-proof`:
`𝔐(E, L₀) ≥ 2ε + (2 − K) θ(E) > 0`).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.AllD

/-- **`lem:dp-bounds` (a) on `𝒫 ∩ {d ≤ 7}`**, as restated in pass 8 (PER-D CERTIFICATE,
Supplement S.6, one row per `(d, k)`): "For every `(d, k) ∈ 𝒫` and every `k`-code `E ⊂ S^{d−1}` at
separation `γ₀` with `ζ(E) ≤ t(2)`, `∫ w₂(α_E) dω ≥ (1 + 2.6·10⁻⁴) T_d`". `𝒫` is "the set of
pairs `(d, k)` with `5 ≤ d ≤ 41` and `4 ≤ k ≤ m* − 1` …, excluding `(5,4)`, `(5,5)`, `(6,4)`,
`(7,4)` and the pairs `(5,k)` with `6 ≤ k ≤ 11`"; at `d ≤ 7` that is `dpPair`: `(5, 12…35)`,
`(6, 5…38)`, `(7, 5…38)`.
The rows at `8 ≤ d ≤ 41` are `AllD.dp_bounds_mid`. -/
theorem dp_bounds_main {d k : ℕ} (hdk : dpPair d k) (Ecode : Finset (E d))
    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)
    (hζ : zeta Ecode ≤ tHole 2) :
    (1 + epsDPfloor) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) :=
  Simplex.Dispatch.dp_bounds_main_proof hdk Ecode hcard hE hsep hζ

/-- **`lem:dp-bounds` (b)**, as restated in pass 8 (PER-D CERTIFICATE, Supplement S.6): "For
`d = 5`, `6 ≤ k ≤ 11`, and `L₀ = 2.04` if `k ∈ {10, 11}`, `L₀ = 2.10` if `7 ≤ k ≤ 9`, `L₀ = 2.2`
if `k = 6`: for every `k`-code `E ⊂ S⁴` at separation `γ₀` with `ζ(E) ≤ t(L₀)`,
`∫ w_{L₀}(α_E) dω ≥ (1 + 2.6·10⁻⁴) T_5`". -/
theorem dp_bounds_five {k : ℕ} (hk : 6 ≤ k) (hk' : k ≤ 11) (Ecode : Finset (E 5))
    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)
    (hζ : zeta Ecode ≤ tHole (L0five k)) :
    (1 + epsDPfloor) * T 5 ≤ ∫ u, wKernel 5 (L0five k) (alphaE Ecode (u : E 5)) ∂(omega 5) :=
  Small.DP.Dispatch.dp_bounds_five_proof hk hk' Ecode hcard hE hsep hζ

end Sausage.AllD
