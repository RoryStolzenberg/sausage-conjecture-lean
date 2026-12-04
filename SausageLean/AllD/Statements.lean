import SausageLean.HighArity
import SausageLean.FW
import SausageLean.Peel
import SausageLean.Small.List
import SausageLean.AllD.PairAcuteClosed
import SausageLean.AllD.PhiLeft
import SausageLean.AllD.Psi
import SausageLean.AllD.PhiRight
import SausageLean.AllD.DPDefs
import SausageLean.AllD.FWOnly
import SausageLean.AllD.FWLarge
import SausageLean.AllD.FWCert
import PhiLow.Assemble
import PhiHigh.Assemble
import SausageLean.Gamma3All.Assemble
import MidRow.Dispatch

/-!
# Theorem I at every `d ≥ 5`: the threshold `m*_d`, the constants, and the named inputs

The paper proves Theorem I at every `d ≥ 5` by itself (`sec:proof`: "Let `d ≥ 5` and fix `i`";
`ssec:deduction` proves `thm:main` for every `d ≥ 5`). This file states, in namespace
`Sausage.AllD`, the inputs of that proof by paper label. Each is a theorem whose docstring quotes
the label and its range, proved by a call to the proof in its own module (each was once a named
`sorry`, a hand proof OWED or a PER-D CERTIFICATE):

* **by hand or by kernel-checked computation on the stated range**:
  `pair_rung_acute_of_eight` (`lem:gamma2-closed`, `d ≥ 8`; `AllD/PairAcuteClosed.lean`),
  `Phi_pos_left` (`lem:phi-left`; `AllD/PhiLeft.lean`), `Psi1_pos` (`lem:psi`;
  `AllD/Psi.lean`, with `AllD/PsiLow.lean` and `AllD/PsiHigh.lean`), `Phi_pos_right_of`
  (`lem:phi-right`, parametric in its constants; `AllD/PhiRight.lean`) and `PhiRChecks_paper`
  (the scalar checks of `lem:phi-right`'s proof at `d = 130`; `AllD/PhiRChecks.lean`), `fw_only`
  (`lem:fw-only`; `AllD/FWOnly.lean`), `fw_large` (`lem:fw-large`; `AllD/FWLarge.lean`) and
  `fw_check` (`lem:fw-check`, one fact at `d = 100`; `AllD/FWCheckCore.lean`, `AllD/FWCheck.lean`),
  and `fw_cert` (`lem:fw-cert`, `d ∈ [42, 99]`; kernel-checked tables `FWCert.D<d>`, checker
  `AllD/FWCertCore.lean`, soundness `AllD/FWCertSound.lean`, dispatch `AllD/FWCert.lean`), and
  `Phi_cert_low` (`lem:phi-cert` (a), `d ∈ [5, 41]`; kernel-checked tables `PhiLow.D<d>` and
  `Cert1D`, glue `AllD/PhiCertK.lean`, dispatch `PhiLow.Assemble`), and `Phi_cert_high`
  (`lem:phi-cert` (b), `d ∈ [42, 129]`; kernel-checked tables `PhiHigh.D<d>`, glue
  `AllD/PhiCertK.lean`, dispatch `PhiHigh.Assemble`), and `dp_bounds_mid` (`lem:dp-bounds` (a),
  `8 ≤ d ≤ 41`; kernel-checked rows `MidRow.R_D<d>_J<J>_K<k>`, dispatch `MidRow.Dispatch`);
* **by kernel-checked certificates on a FINITE range of `d`**: `triple_rung_cert`
  (`lem:gamma3-cert`, `d ∈ [5, 41]`; dispatch `Gamma3All.triple_rung_cert`).

The definitions these statements use live where their proofs can import them without importing
this file: `dpPairMid` and `epsDPfloor` in `AllD/DPDefs.lean` (the certificate rows of
`lem:dp-bounds` import that file, not this one), `PhiRChecks`, `Dphi`, `x0phi`, `Xphi`, `qphi`
in `AllD/PhiRChecks.lean`, and `Bfw`, `Zint`, `shat`, `Ssum`, `Lam` in `AllD/FWDefs.lean`.

`lem:gamma2-cert` (`d ∈ {5, 6, 7}`) is not stated here: `Dispatch` uses the kernel-checked
certificate `Sausage.Cert1D.pair_rung_cert_pos_le_seven`.

The dispatch theorems that assemble these into the paper's statements are in
`SausageLean/AllD/Dispatch.lean`. The threshold `m*_d` is `Sausage.mstar` (`Kernel.lean`,
`tab:mstar`). Namespace `Sausage` once held `d ≤ 29` forms of several names here (`Psi1_pos`,
`pair_rung`, `triple_rung`, `Phi_pos`, `high_arity`, …); they have been deleted. References
written `AllD.<name>` date from when both existed, and are kept as harmless qualification.

Paper text: labels are cited at `c38664d8`, the frozen paper; where a later text pass restated a
label's range, the docstring quotes the restated text. Against the earlier freeze
`0e516a05`, that text has `lem:phi-right` at `d ≥ 130`, `x₀ = 1.335`; `lem:dp-bounds` claiming the
uniform floor `ε_{d,k} ≥ 2.6·10⁻⁴`; and `lem:phi-cert` (b) restated for `d ∈ [42, 129]`. The
paper's pass 8 (`6eb32f98`) restated four computer lemmas without their records of the
computation, and the docstrings below quote that text: `lem:gamma3-cert` (b) and `lem:small` lose
only the record; `lem:dp-bounds` states the floor `2.6·10⁻⁴` in its displays, with no `ε_{d,k}`;
`lem:phi-cert` (a) is stated on `[R_*, R_max(m*, γ₀)]`, the interval Lean always used.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.AllD

/-! ### `Ψ_d` (`lem:psi`) -/

/-- **`lem:psi`** (PROVED, hand proof, every `d ≥ 3`): "Let `d ≥ 3`. Then `Ψ_d(x₁) > 0` for
`0 ≤ x₁ < π/2`, and `Ψ_d(0) ≥ (√2 − 1)K_d/(d − 1)`". Stated here is the first clause, the one
`thm:far` consumes; the second is `AllD.Psi1_zero_ge` (`AllD/PsiLow.lean`, every `d ≥ 2`). At
`d = 5, 6, 7` it is also kernel-checked as a certificate (`Sausage.Cert.Psi1_pos_five`,
`Sausage.Cert1D.Psi1_pos_six`, `Sausage.Cert1D.Psi1_pos_seven`), which served as rulers for the
hand proof. -/
theorem Psi1_pos {d : ℕ} (hd : 3 ≤ d) : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < Psi1 d x :=
  Psi1_pos_aux hd

/-! ### `k = 2`: `Γ₂` on `[γ₀, π/2]` at `d ≥ 8` (`lem:gamma2-closed`) -/

/-- **`lem:gamma2-closed`, the `d ≥ 8` clause** (PROVED, hand proof): "if `d ≥ 8`, then `Γ₂ > 0`
on `[γ₀, π)`", here on `[γ₀, π/2]`. The closed-form half on `[π/2, π]` is `pair_rung_closed`. -/
theorem pair_rung_acute_of_eight {d : ℕ} (hd : 8 ≤ d) {η η' : E d} (hη : ‖η‖ = 1)
    (hη' : ‖η'‖ = 1) (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) :
    0 < Mnear d {η, η'} 2 :=
  pair_rung_acute_of_eight_aux hd hη hη' h1 h2

/-! ### `k = 3` (`lem:gamma3-cert`, `cor:k3`) -/

/-- **`lem:gamma3-cert`** (PROVED, kernel-checked certificates, integer `d ∈ [5, 41]`), in the
consumed form
`𝔐(E, 2) > 0` for three unit vectors with pairwise angles `≥ γ₀`. `cor:k3` reads: "If
`5 ≤ d ≤ 41` and `k = 3`, then `𝔐(Q) > 0`". The Lean certificate rests on the bridge identity of
`lem:gamma3-exact` (which holds at `d ≥ 2`) at every `d`: per pair at `d ∈ [7, 41]` (`F_d > 0` on
`[γ₀, π]`, then `Sausage.Cert1D.triple_rung_of_F`; `d = 7` by `Sausage.Cert1D.F_pos_seven`), and
by boxes of angle triples with 2-D cells at `d ∈ {5, 6}` (`Sausage.G3.Mnear_pos_of_cert`), rather
than the triple boxes of `lem:gamma3-cert`. That is a documented route difference with the same
conclusion; the dispatch is `Sausage.Gamma3All.triple_rung_cert`. At `d ≤ 11` the paper's item
(`it:g3-low`) reads "If `d ≤ 11` and `E ⊂ S^{d−1}` has three points with these pairwise angles,
then `𝔐(E, 2) ≥ 0.00024`"; `> 0` is what `cor:k3` uses. -/
theorem triple_rung_cert {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 41) (Ecode : Finset (E d))
    (hcard : Ecode.card = 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0) :
    0 < Mnear d Ecode 2 := by
  exact Sausage.Gamma3All.triple_rung_cert hd hd' Ecode hcard hE hsep

/-! ### `ssec:fw-only`: the bound from the Voronoi regions alone -/

/-- **`lem:fw-only`**, first claim (PROVED, hand proof; `AllD/FWOnly.lean`), at `d ≥ 3` as the
paper states it: "Let `d ≥ 3` and `k ≥ 1`, and let `E` be a `k`-code at separation `γ₀`. Then
`∫ w₂(α_E) dω ≥ B(d, k)`". At `d = 3` the cap measure `capMeasure (d − 1)` inside `wFW` is arc
measure on `S¹`; `d = 2` is excluded because it would need the cap measure on `S⁰`, which
`capMeasure` (exponent `d − 2`, in ℕ) does not model. Only `d ≥ 42` is consumed (`cor:fw-high`).
The second claim (`𝔐(E, 2) ≥ K_d (B(d, k) − T_d) + (2 − K_d) θ(E)`) follows from `K_d T_d = 2`. -/
theorem fw_only {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (Ecode : Finset (E d))
    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0) :
    Bfw d k ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) :=
  fw_only_aux hd hk Ecode hcard hE hsep

/-- **`lem:fw-cert`** (PROVED, Supplement S.4, by one kernel-checked table per `d`;
`AllD/FWCert.lean`): "For every integer `d ∈ [42, 99]` and every integer `k ∈ [3, d]`,
`B(d, k) ≥ 1.1421 T_d`". -/
theorem fw_cert {d k : ℕ} (hd : 42 ≤ d) (hd' : d ≤ 99) (hk : 3 ≤ k) (hk' : k ≤ d) :
    1.1421 * T d ≤ Bfw d k :=
  fw_cert_aux hd hd' hk hk'

/-- **`lem:fw-check`** (PROVED, one fact at `d = 100`, Supplement S.5: a kernel-evaluated integer
computation, `AllD/FWCheckCore.lean`, with its soundness in `AllD/FWCheck.lean`): "With
`a = 3/4` and `K₀ = 11`: `S_k(100) > 1.0364·200/99` for `3 ≤ k ≤ 10`, `Λ(100) > 1.0460·200/99`,
and `1 − 99 ŝ₁₀₀(3/4) > 0.768`". It is consumed by the proof of `fw_large`, not by Theorem I
directly. -/
theorem fw_check :
    (∀ k : ℕ, 3 ≤ k → k ≤ 10 → 1.0364 * (200 / 99) < Ssum 100 k 400) ∧
      1.0460 * (200 / 99) < Lam 100 (3 / 4) 11 ∧ 0.768 < 1 - 99 * shat 100 (3 / 4) :=
  fw_check_aux

/-- **`lem:fw-large`** (PROVED, hand proof from `lem:fw-check`; `AllD/FWLarge.lean`): "For every
`d ≥ 100` and every integer `k ∈ [3, d]`, `B(d, k) > T_d`". -/
theorem fw_large {d k : ℕ} (hd : 100 ≤ d) (hk : 3 ≤ k) (hk' : k ≤ d) : T d < Bfw d k :=
  fw_large_aux hd hk hk'

/-! ### `4 ≤ k ≤ m*_d − 1` at `8 ≤ d ≤ 41` (`lem:dp-bounds` (a)) -/

/-- **`lem:dp-bounds` (a) at `8 ≤ d ≤ 41`** (PROVED, Supplement S.6: one kernel-checked row per
`(d, k)`, `MidRow.R_D<d>_J<J>_K<k>`, assembled in `MidRow.Dispatch`), as restated in pass 8:
"For every `(d, k) ∈ 𝒫` and every `k`-code `E ⊂ S^{d−1}` at separation `γ₀` with
`ζ(E) ≤ t(2)`, `∫ w₂(α_E) dω ≥ (1 + 2.6·10⁻⁴) T_d`". The floor is
`epsDPfloor`; it and the pair set `dpPairMid` are in `AllD/DPDefs.lean`. The rows at `d ≤ 7` are
`AllD.dp_bounds_main` (`AllD/DPSmall.lean`). -/
theorem dp_bounds_mid {d k : ℕ} (hdk : dpPairMid d k) (Ecode : Finset (E d))
    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)
    (hζ : zeta Ecode ≤ tHole 2) :
    (1 + epsDPfloor) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) :=
  DPMid.Disp.dp_bounds_mid_proof hdk Ecode hcard hE hsep hζ

/-! ### `Φ_d` on `[R_*, R_max(m*_d, γ₀)]` (`prop:phi`) -/

/-- **`lem:phi-cert` (a)**, as restated in pass 8 (PROVED, Supplement S.10, by one kernel-checked
table per integer `d ∈ [5, 41]`; `PhiLow.Assemble`): "For every integer `d ∈ [5, 41]` and every
`R ∈ [R_*, R_max(m*, γ₀)]`, `Φ_d(R) ≥ 0.00024`", in the consumed form `Φ_d > 0` on the same
interval, `R_* = arccos t(2)` (`prop:phi`: "For `d ≤ 41` the claim is `lem:phi-cert` (a)"). At
`c38664d8` the paper stated the bound on the longer interval `[R_*, R_max(m'_d, γ₀)]`
(`m'_d = m*_d` for `d ≤ 22`, `24` for `23 ≤ d ≤ 30`, `23` for `31 ≤ d ≤ 41`).
`d = 5, 6, 7` come from `Cert1D`, `d ∈ [8, 41]` from the tables `PhiLow.D<d>`. The route differs
from the paper's on one stretch: at `d ≥ 10`, `[R_*, 2π/3]` is proved by hand (`lem:phi-left` on
`(π/4, π/2]`, regime (i) of `lem:phi-right`'s proof on `[π/2, 2π/3]`), and the tables start at
`2π/3`. -/
theorem Phi_cert_low {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 41) {R : ℝ}
    (h1 : Real.arccos (tHole 2) ≤ R) (h2 : R ≤ Rmax d (mstar d) gamma0) : 0 < Phi d R :=
  PhiCert.Phi_cert_low_aux hd hd' h1 h2

/-- **`lem:phi-left`** (PROVED, hand proof): "For every `d ≥ 4`, `Φ_d > 0` on `(π/4, π/2]`". -/
theorem Phi_pos_left {d : ℕ} (hd : 4 ≤ d) {R : ℝ} (h1 : π / 4 < R) (h2 : R ≤ π / 2) :
    0 < Phi d R :=
  Phi_pos_left_aux hd h1 h2

/-- **`lem:phi-cert` (b)** at `c38664d8` (PROVED, Supplement S.10, by one kernel-checked table per
integer `d ∈ [42, 129]`; `PhiHigh.Assemble`): "For every integer `d ∈ [42, 129]` and every
`R ∈ [π/2, R_max(d+1, γ₀)]`, `Φ_d(R) ≥ 0.0083`", in the consumed form `> 0` (`prop:phi`:
"`lem:phi-cert` (b) for `d ≤ 129` and `lem:phi-right` for `d ≥ 130`"; `Dphi = 130`). -/
theorem Phi_cert_high {d : ℕ} (hd : 42 ≤ d) (hd' : d < Dphi) {R : ℝ} (h1 : π / 2 ≤ R)
    (h2 : R ≤ Rmax d (d + 1) gamma0) : 0 < Phi d R :=
  PhiCert.Phi_cert_high_aux hd hd' h1 h2

/-- **`lem:phi-right` at `c38664d8`, parametric** (PROVED, hand proof; `AllD/PhiRight.lean`):
the paper's proof run at a general threshold `D` and constant `x₀`. Given the scalar checks
`PhiRChecks D x₀`, for every `d ≥ D`, "`Φ_d(R) > 0` for all `R ∈ [π/2, R_max(d+1, γ₀)]`". The
paper's statement is the instance `(D, x₀) = (130, 1.335)` (`Phi_pos_right`, in `Dispatch`).

A statement review re-derived the proof at a general `(D, x₀)` and found that the seven checks
plus `100 ≤ D` suffice. Two facts the proof uses are not checks themselves; the proof derives
them (`x0_bounds_of_checks`):
* `x₀ > 0.6875`, from (iii)'s first check: `(D − 1)(1 − 2x₀/D) < D` forces `1 + 2x₀ > 2.375`;
* an upper bound on `x₀` from (iv) (`x₀ e^{√7 x₀} ≤ D/(2√2)`), which gives `x₀/d ≤ 1/4` and
  `x₀/d < π/2 − γ₀/2` for every `d ≥ D`, as regimes (iii) and (iv) need. -/
theorem Phi_pos_right_of {D : ℕ} {x₀ : ℝ} (hD : 100 ≤ D) (hc : PhiRChecks D x₀) {d : ℕ}
    (hd : D ≤ d) {R : ℝ} (h1 : π / 2 ≤ R) (h2 : R ≤ Rmax d (d + 1) gamma0) : 0 < Phi d R :=
  Phi_pos_right_of_aux hD hc hd h1 h2

/-- **The scalar checks of `lem:phi-right` at the paper's constants** (PROVED at `d = 130`,
`x₀ = 1.335`, by rational bounds; `AllD/PhiRChecks.lean`). See `PhiRChecks` for the values.
For the proof only (iii)'s positivity (0.32 %) and (iv) (0.68 %) are tight; (i) and (ii) enter it
only as `X_d < 1/6` and `> 0`. -/
theorem PhiRChecks_paper : PhiRChecks Dphi x0phi :=
  PhiRChecks_paper_aux

end Sausage.AllD
