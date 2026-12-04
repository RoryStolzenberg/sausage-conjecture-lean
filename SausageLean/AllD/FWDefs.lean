import SausageLean.FW
import SausageLean.KeyProp

/-!
# The objects of `ssec:fw-only`: `B(d, k)`, `Z_n`, `ŝ_d`, `S_k(d)`, `Λ(d)`

The quantities the paper defines in `ssec:fw-only` and uses in `lem:fw-only`, `lem:fw-cert`,
`lem:fw-check` and `lem:fw-large`, in a module of their own so that the hand proofs of those
lemmas (`AllD/FWOnly.lean`, `AllD/FWCheck.lean`, `AllD/FWLarge.lean`) can state them. The
statements themselves are collected in `AllD/Statements.lean`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.AllD

/-- **`B(d, k)`** of `ssec:fw-only`: `B(d, k) = 1 + ∫_0^{π/2} (w₂(x) − 1) φ_{d,k}(x) dx`, with
`φ_{d,k} = wFW d k γ₀` (Theorem FW's floor). At `x ≤ γ₀/2` the arccos argument of `wFW` is
`≥ 1`, so `C_{d−1}(β(x)) = 0` and `φ_{d,k}(x) = k C_d'(x)`, as the paper's first case says. -/
def Bfw (d k : ℕ) : ℝ :=
  1 + ∫ x in (0 : ℝ)..(π / 2), (wKernel d 2 x - 1) * wFW d k gamma0 x

/-- `Z_n = ∫_0^π sin^{n−2}` (`lem:constants`). -/
def Zint (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..π, Real.sin x ^ (n - 2)

/-- `ŝ_d(t) = √7 (1 − t²/7)^{(d−2)/2} / ((d − 2) t Z_{d−1})` (`ssec:fw-only`). -/
def shat (d : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 7 * (1 - t ^ 2 / 7) ^ (((d : ℝ) - 2) / 2) / (((d : ℝ) - 2) * t * Zint (d - 1))

/-- `S_k(d) = (k/M) Σ_{i=1}^{M−1} (1 − (1 + a_i²)^{−d/2}) [1 − (k − 1) ŝ_d(a_i)]₊`, `a_i = i/M`
(`ssec:fw-only`; the paper takes `M = 400`). -/
def Ssum (d k M : ℕ) : ℝ :=
  (k : ℝ) / M * ∑ i ∈ Finset.Ico 1 M,
    (1 - (1 + ((i : ℝ) / M) ^ 2) ^ (-(d : ℝ) / 2)) * max 0 (1 - ((k : ℝ) - 1) * shat d (i / M))

/-- `Λ(d) = K₀ (1 − a) (1 − (1 + a²)^{−d/2}) (1 − (d − 1) ŝ_d(a))` (`ssec:fw-only`). -/
def Lam (d : ℕ) (a : ℝ) (K₀ : ℕ) : ℝ :=
  K₀ * (1 - a) * (1 - (1 + a ^ 2) ^ (-(d : ℝ) / 2)) * (1 - ((d : ℝ) - 1) * shat d a)

end Sausage.AllD
