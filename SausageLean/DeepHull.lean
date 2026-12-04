import SausageLean.Kernel
import SausageLean.Analytic
import SausageLean.NearFar
import SausageLean.NearPart
import SausageLean.Deep.NearSixSeven

/-!
# Deep-hull cells (Paper I §5: Prop. 5.1, Lemmas 5.2–5.5, Theorem 5.6) and the far kernel `χ`

The reduction (A-d), re-derived with every step's hypotheses stated, with the `ζ = 0` gap
closed by the BOX truncation of afread §2.5 / pendread §2.5 (hazard Z6; OUTLINE Lemma 8.1):

* **The far kernel** `χ_{h,d}(β) := (min(√2, max(csc β, h))^d − T_d)·1[β > 45°]`, `csc := 1` from
  `90°` on (afread §2.2; polkproof §2.0; hazard Z7) — `chi`.
* **The near integral of a facet claimant `b`**: in wall coordinates `x = f_b + p`, `p ⊥ ŷ_b`,
  `I_b := ∫_{F_b ∩ {|p| ≤ 1}} (1 − T_d (ℓ_b² + |p|²)^{−d/2}) dA(p)` (afread §2.2) — `nearIntegral`,
  the `(d−1)`-dimensional Lebesgue integral over the subspace `ŷ_b^⊥`.
* **Prop. 5.1 ∘ Lemma 8.1 (near/far split)** `nearfar_split` [L7, L12]:
  `κ_d (E[ρ_i^d] − T_d) ≥ Σ_b (ℓ_b/d) I_b + κ_d E_u[χ_{h_i,d}(α_{𝒴_i}(u))]`, `X = 𝒴_i`, for EVERY
  cell of a packing (bounded: Prop. 5.1 verbatim; unbounded: through the cube `[−R, R]^d`,
  `R ≥ 2 + diam(conv C)`, whose artificial facets have `ℓ = R > τ_d` and contribute a
  non-negative near integral that is dropped — afread §2.5, pendread §2.5). PROVED in
  `NearFar.lean` (lane `leanowed`, 2026-10-06) by a volume route that needs no cube: the far
  directions are the complement of the near ones and the exit argument never uses boundedness.
* **Lemma 5.2** `chi_nonneg_of_deep` [L8]: `h ≥ τ_d ⟹ χ_{h,d} ≥ 0` pointwise (proved).
* **Lemma 5.3** [L9] (`d ≥ 8`): `I_b ≥ 0` — Lemma N + (DISC-d); its `d`-inequality
  `(4/3)^{(d−2)/2} ≥ T_d` is `T_le_four_thirds_pow` (`Analytic.lean`); PROVED in `NearPart.lean`.
  **Lemma 5.4** [L10] (`d = 6, 7`, Rogers simplices, (TRI-d)) is PROVED in
  `Deep/NearSixSeven.lean`. **Lemma 5.5** [L11] (`d = 5`) is the proposition `NearPartFive`, a
  hypothesis here: its proof is the `d = 5` certificate (`lem:d5-cert`), whose modules import
  this one.
* **Theorem 5.6** `deephull_nonneg`: `h_i ≥ τ_d ⟹ μ_i ≥ 0`, any far set, any arity, given
  `NearPartFive`.

Sources: OUTLINE §5, §8 (Lemma 8.1). Milestone M2 (lane `leanm2`, 2026-10-06).
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage

/-! ### The far kernel `χ`, the wall foot and the near integral `I_b`: `NearFar.lean` -/

/-- **Prop. 5.1 (near/far split) ∘ Lemma 8.1 (cube truncation)** [L7, L12] (afread §2.2 (2.2),
§2.5 box truncation; OUTLINE §5, §8): for every cell of a packing in `d ≥ 2`,
`κ_d (E[ρ_i^d] − T_d) ≥ Σ_{b ∈ 𝒴_i} (ℓ_b/d) I_b + κ_d ∫ χ_{h_i,d}(α_{𝒴_i}(u)) dω(u)`.
The code is `X = 𝒴_i` exactly (levyread §2.1: a proper subset is NOT allowed; a superset would
be, and is not needed). Proved as `nearfar_split_aux` (`NearFar.lean`).
Paper: `prop:facet-decomp`, `prop:facet-general`. -/
theorem nearfar_split {d : ℕ} (hd : 2 ≤ d) {C : Finset (E d)} (hC : IsPacking C) {c : E d}
    (hc : c ∈ C) :
    (∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b) +
      kappa d * (∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d))
      ≤ kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) :=
  nearfar_split_aux hd hC hc

/-! ### The near part is non-negative -/

/-- **Lemma 5.3 (near part, `d ≥ 8`)** [L9] (afread §2.3 Lemma N + (DISC-d)): `I_b ≥ 0` for every
facet of every cell. The facet contains the foot-disc of radius `ρ₂(ℓ) = √(4/3 − ℓ²)` when it
contains its foot (R2: a point on two walls is at distance `≥ 2/√3`), the radial profile `N_d`
is decreasing-then-increasing, and `N_d(ρ₂(ℓ); ℓ) ≥ 0` for `ℓ ∈ [1, τ_d]` once
`(4/3)^{(d−2)/2} ≥ T_d` (`T_le_four_thirds_pow`); the trivial case `ℓ ≥ τ_d` (N3) is pointwise.
Proved as `near_part_nonneg_of_eight_aux` (`NearPart.lean`, lane `leanowed`, 2026-10-06).
Paper: `lem:facet-d8`. -/
theorem near_part_nonneg_of_eight {d : ℕ} (hd : 8 ≤ d) {C : Finset (E d)} (hC : IsPacking C)
    {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) : 0 ≤ nearIntegral d C c b :=
  near_part_nonneg_of_eight_aux hd hC hc hb

/-- **Lemma 5.4 (near part, `d = 6, 7`)** [L10] (afread §2.4 Lemma S + (TRI-6), (TRI-7), per Rogers
simplex; closed by `√6 > 35/16` and `16/9 > T_6 · 329/384`): `I_b ≥ 0`. PROVED 2026-10-07 (lane
`leandeep`, `Deep/NearSixSeven.lean`; Rogers' flag dissection, hazard Z9).
Paper: `lem:facet-d67`. -/
theorem near_part_nonneg_six_seven {d : ℕ} (hd : 6 ≤ d) (hd' : d ≤ 7) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) :
    0 ≤ nearIntegral d C c b :=
  Deep.near_part_nonneg_six_seven_proof hd hd' hC hc hb

/-- **The near part at `d = 5`**, as a proposition: `I_b ≥ 0` for every facet claimant of every
cell of every packing in `ℝ⁵`. The paper has no label for it. It is the `d = 5` case of
`thm:ball`'s proof at `c38664d8` ("for `d = 5`, the decomposition of `ssec:rogers` with
`lem:innermost`, `lem:cap`, `lem:d5-cert`"), which `prop:facet-general`'s proof extends to every
cell; so it bundles hand lemmas (the Rogers decomposition, `lem:innermost`, `lem:cap`) with the
certificate `lem:d5-cert` (Supplement S.1). It is proved as `Trk.near_part_nonneg_five_proof`
from the `d = 5` certificate run, through `Trk.near_part_nonneg_five_of_certs` (Rogers' flag
dissection and a per-simplex bound, a route different from `lem:innermost` + `lem:cap`). The
certificate's modules import this one, so the theorems below take it as the hypothesis
`h5 : NearPartFive`, and Theorem I supplies it once (`Statement.lean`). -/
abbrev NearPartFive : Prop :=
  ∀ {C : Finset (E 5)}, IsPacking C → ∀ {c : E 5}, c ∈ C → ∀ {b : E 5}, b ∈ claimants C c →
    0 ≤ nearIntegral 5 C c b

/-- The near part is non-negative at every `d ≥ 5` (dispatch over Lemmas 5.3–5.5), with the
`d = 5` case the hypothesis `h5`. -/
theorem near_part_nonneg (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) {b : E d} (hb : b ∈ claimants C c) :
    0 ≤ nearIntegral d C c b := by
  rcases Nat.lt_or_ge d 8 with h8 | h8
  · rcases Nat.lt_or_ge d 6 with h6 | h6
    · obtain rfl : d = 5 := by omega
      exact h5 hC hc hb
    · exact near_part_nonneg_six_seven h6 (by omega) hC hc hb
  · exact near_part_nonneg_of_eight h8 hC hc hb

/-! ### Theorem 5.6 -/

/-- A deep-hull cell is bounded (`h_i ≥ τ_d > 1` forces `ζ_i > 0`; Lemma 2.4). -/
theorem isBounded_of_deepHull {d : ℕ} (hd : 2 ≤ d) (C : Finset (E d)) {c : E d} (hc : c ∈ C)
    (h : DeepHull C c) : Bornology.IsBounded (voronoiCell C c) := by
  by_contra hnb
  have hζ := zetaCell_nonpos_of_not_isBounded (by omega) C hc hnb
  have hτ := one_lt_tau hd
  unfold DeepHull hDepth at h
  have hL : 0 ≤ Lmin C c := Lmin_nonneg C c
  nlinarith [mul_nonneg hL (neg_nonneg.2 hζ)]

/-- **Theorem 5.6**: `h_i ≥ τ_d ⟹ μ_i ≥ 0`, any far set, any arity, with the near part at `d = 5`
the hypothesis `h5`. Proof: Prop. 5.1 with the near parts `≥ 0` (Lemmas 5.3–5.5) and the far
kernel `≥ 0` pointwise (Lemma 5.2), so `E[ρ_i^d] ≥ T_d`, then Prop. 2.2's last clause. -/
theorem deephull_nonneg (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (h : DeepHull C c) : 0 ≤ mu C c := by
  have hsplit := nearfar_split (by omega) hC hc
  have hnear : 0 ≤ ∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b :=
    Finset.sum_nonneg fun b hb =>
      mul_nonneg (by positivity) (near_part_nonneg h5 hd hC hc hb)
  have hfar : 0 ≤ ∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) :=
    integral_nonneg fun u => chi_nonneg_of_deep (by omega) h _
  have hκ := kappa_pos d
  have : 0 ≤ kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) := by
    nlinarith [mul_nonneg hκ.le hfar]
  exact mu_nonneg_of_integral_ge (by omega) C hc (by nlinarith)

end Sausage
