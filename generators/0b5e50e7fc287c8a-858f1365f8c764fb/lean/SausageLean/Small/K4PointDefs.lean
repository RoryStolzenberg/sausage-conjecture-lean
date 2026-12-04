import SausageLean.Kernel
import SausageLean.FW
import SausageLean.PlanePolar
import SausageLean.Small.K4Rate

/-!
# The k = 4 point value of `𝔐(F, 2)` as a sum of Voronoi-slice integrals: the objects

For a 4-code `F` the point value `𝔐(F, 2)` (`Mnear d F 2`, the paper's `eq:Mfun` at `L = 2`) is an
integral of a function of the nearest angle `α_F` (`psiTwo`). Projecting onto the 4-space of `F`
(`lem:R1-lift`; in Lean `integral_starProjection`) turns it into an integral over `S³` of the lifted
kernel `liftPsi d` of `max_i ⟨v, f_i⟩`, and the Voronoi cells of `S³` sliced by `t = ⟨v, f_i⟩` turn that
into `Σ_i ∫_0^1 w_d(t) S_i(t) dt` with the universal weight `wK4 d` and the slice values `sliceS`
(`Ω_{f_i}(arccos t)` of Theorem FW's notation: the normalised measure of the part of the latitude sphere
at height `t` about `f_i` that lies in the Voronoi cell of `f_i`).
-/

open MeasureTheory Metric Set InnerProductGeometry Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.K4

/-- `ψ_d(x) = K_d w₂(x) + (2 − K_d)·[x ≥ π/2] − 2`, the integrand of `𝔐(·, 2)` in the nearest angle
(`Mnear` with `θ(E)` written as the integral of the indicator of `α_E ≥ π/2`). It vanishes for
`x ≥ π/2`. -/
def psiTwo (d : ℕ) (x : ℝ) : ℝ :=
  K d * wKernel d 2 x + (2 - K d) * (if π / 2 ≤ x then 1 else 0) - 2

/-- The lifted kernel `Φ̃_d(s) = ∫_0^{π/2} ψ_d(arccos(s cos φ)) cos³φ sin^{d−5}φ dφ / B_{4,d}`: the
average of `ψ_d` over the polar angle `φ` of the projection onto a 4-space (`lem:R1-lift` with
`k = 4`, the weight of `integral_starProjection`). -/
def liftPsi (d : ℕ) (s : ℝ) : ℝ :=
  (∫ φ in (0 : ℝ)..(π / 2), psiTwo d (arccos (cos φ * s)) *
    (cos φ ^ (4 - 1) * sin φ ^ (d - 4 - 1))) / projConst 4 d

/-- The k = 4 slice weight `w_d(t) = Φ̃_d(t) · (2/π) √(1 − t²)`: the lifted kernel times the density of
`t = ⟨v, f⟩` for `v` uniform on `S³`. -/
def wK4 (d : ℕ) (t : ℝ) : ℝ := liftPsi d t * (2 / π * √(1 - t ^ 2))

/-- The Voronoi-slice value `S_i(t) = Ω_{e_i}(arccos t)` of a 4-tuple `e` in `E 4`. -/
def sliceS (e : Fin 4 → E 4) (i : Fin 4) (t : ℝ) : ℝ :=
  Omega (Finset.univ.image e) (e i) (arccos t)

theorem psiTwo_of_half_pi_le {d : ℕ} {x : ℝ} (hx : π / 2 ≤ x) : psiTwo d x = 0 := by
  simp [psiTwo, wKernel, wRad_of_half_pi_le hx, hx]

theorem measurable_psiTwo (d : ℕ) : Measurable (psiTwo d) := by
  unfold psiTwo wKernel
  exact ((measurable_const.mul ((measurable_wRad 2).pow_const d)).add
    (measurable_const.mul (Measurable.ite measurableSet_Ici measurable_const measurable_const))).sub
    measurable_const

theorem wRad_two_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ wRad 2 x := by
  unfold wRad
  split_ifs with h
  · have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
    refine le_min (le_min (by positivity) (sqrt_nonneg 2)) ?_
    unfold cscCap
    split_ifs
    · exact sqrt_nonneg 2
    · exact le_min (by positivity) (sqrt_nonneg 2)
  · exact zero_le_one

/-- `|ψ_d| ≤ 2·√2^d + 4` on `[0, ∞)`. -/
theorem abs_psiTwo_le {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    |psiTwo d x| ≤ 2 * √2 ^ d + 4 := by
  obtain ⟨hK0, hK2⟩ := K_mem_Icc hd
  have hw0 : 0 ≤ wKernel d 2 x := pow_nonneg (wRad_two_nonneg hx) _
  have hw1 : wKernel d 2 x ≤ √2 ^ d := pow_le_pow_left₀ (wRad_two_nonneg hx) (wRad_le_sqrt_two hx) _
  have hi0 : (0 : ℝ) ≤ (if π / 2 ≤ x then 1 else 0) := by split_ifs <;> norm_num
  have hi1 : (if π / 2 ≤ x then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h1 : K d * wKernel d 2 x ≤ 2 * √2 ^ d := mul_le_mul hK2 hw1 hw0 (by norm_num)
  have h2 : 0 ≤ K d * wKernel d 2 x := mul_nonneg hK0 hw0
  have h3 : (2 - K d) * (if π / 2 ≤ x then 1 else 0) ≤ 2 := by nlinarith
  have h4 : 0 ≤ (2 - K d) * (if π / 2 ≤ x then 1 else 0) := mul_nonneg (by linarith) hi0
  unfold psiTwo
  rw [abs_le]
  constructor <;> nlinarith [pow_nonneg (sqrt_nonneg 2) d]

end Sausage.Small.K4
