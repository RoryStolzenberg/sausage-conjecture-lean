import SausageLean.Small.K4Weight5
import SausageLean.Small.K4Weight6
import SausageLean.Small.K4Weight7
import SausageLean.Small.K4WeightSound
import SausageLean.Small.K4Glue

/-!
# The k = 4 master cell weights, certified (d = 5, 6, 7)

The kernel checks `weights_five_ok`, `weights_six_ok`, `weights_seven_ok` (generated data, one
`decide +kernel` each) and `weightChk_sound` give, for the 130 cells `[τ_a, τ_{a+1}]` of the master
grid `musMaster` (`τ = tauGrid 48 musMaster`: `τ_a = μ_a/√(1 + μ_a²)`, `τ_130 = 1`), enclosures of
`∫ max(w_d, 0)` (`Wp`) and of `∫ min(w_d, 0)` (`Wm`) for `w_d = wK4 d`. The `hWp`/`hWm` forms are
the hypotheses of `pointLower_of_slices` and `pointLower_of_nodeRuns` on the master grid; a box
that uses a coarser grid of merged master cells adds these lower ends (`le_integral_of_cells`).
-/

open MeasureTheory Real

noncomputable section

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI

/-- `tauGrid` on a node list is the grid `weightChk_sound` takes. -/
theorem tauGrid_spec (p : ℕ) (mus : List Int) :
    (∀ (a : ℕ) (ha : a < mus.length),
      tauGrid p mus a = ((mus[a] : Int) : ℝ) / 2 ^ p / √(1 + (((mus[a] : Int) : ℝ) / 2 ^ p) ^ 2)) ∧
    tauGrid p mus mus.length = 1 := by
  refine ⟨fun a ha => ?_, ?_⟩
  · simp [tauGrid, tauOf, List.getElem?_eq_getElem ha]
  · simp [tauGrid]

/-- **The master weights at `d = 5`**: every enclosure, the grid order, the lengths. -/
theorem masterWeights_five :
    Wpfive.length = musMaster.length ∧ Wmfive.length = musMaster.length ∧
    (∀ a, a < musMaster.length → 0 ≤ tauGrid 48 musMaster a ∧
      tauGrid 48 musMaster a ≤ tauGrid 48 musMaster (a + 1) ∧ tauGrid 48 musMaster (a + 1) ≤ 1) ∧
    (∀ (a : ℕ) (c : Int × Int), Wpfive[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
        max (wK4 5 t) 0 ∧
      ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1), max (wK4 5 t) 0 ≤
        (c.2 : ℝ) / 2 ^ 48) ∧
    (∀ (a : ℕ) (c : Int × Int), Wmfive[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
        min (wK4 5 t) 0 ∧
      ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1), min (wK4 5 t) 0 ≤
        (c.2 : ℝ) / 2 ^ 48) :=
  (weightChk_sound weights_five_ok _ (tauGrid_spec 48 musMaster).1 (tauGrid_spec 48 musMaster).2).2

/-- **The master weights at `d = 6`**. -/
theorem masterWeights_six :
    Wpsix.length = musMaster.length ∧ Wmsix.length = musMaster.length ∧
    (∀ a, a < musMaster.length → 0 ≤ tauGrid 48 musMaster a ∧
      tauGrid 48 musMaster a ≤ tauGrid 48 musMaster (a + 1) ∧ tauGrid 48 musMaster (a + 1) ≤ 1) ∧
    (∀ (a : ℕ) (c : Int × Int), Wpsix[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
        max (wK4 6 t) 0 ∧
      ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1), max (wK4 6 t) 0 ≤
        (c.2 : ℝ) / 2 ^ 48) ∧
    (∀ (a : ℕ) (c : Int × Int), Wmsix[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
        min (wK4 6 t) 0 ∧
      ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1), min (wK4 6 t) 0 ≤
        (c.2 : ℝ) / 2 ^ 48) :=
  (weightChk_sound weights_six_ok _ (tauGrid_spec 48 musMaster).1 (tauGrid_spec 48 musMaster).2).2

/-- **The master weights at `d = 7`**. -/
theorem masterWeights_seven :
    Wpseven.length = musMaster.length ∧ Wmseven.length = musMaster.length ∧
    (∀ a, a < musMaster.length → 0 ≤ tauGrid 48 musMaster a ∧
      tauGrid 48 musMaster a ≤ tauGrid 48 musMaster (a + 1) ∧ tauGrid 48 musMaster (a + 1) ≤ 1) ∧
    (∀ (a : ℕ) (c : Int × Int), Wpseven[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
        max (wK4 7 t) 0 ∧
      ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1), max (wK4 7 t) 0 ≤
        (c.2 : ℝ) / 2 ^ 48) ∧
    (∀ (a : ℕ) (c : Int × Int), Wmseven[a]? = some c →
      (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
        min (wK4 7 t) 0 ∧
      ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1), min (wK4 7 t) 0 ≤
        (c.2 : ℝ) / 2 ^ 48) :=
  (weightChk_sound weights_seven_ok _ (tauGrid_spec 48 musMaster).1 (tauGrid_spec 48 musMaster).2).2

/-- `pointLower_of_nodeRuns`'s `hWp` on the master grid, `d = 5`. -/
theorem masterWeights_five_hWp : ∀ (a : ℕ) (c : Int × Int), Wpfive[a]? = some c →
    (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
      max (wK4 5 t) 0 :=
  fun a c h => (masterWeights_five.2.2.2.1 a c h).1

/-- `pointLower_of_nodeRuns`'s `hWm` on the master grid, `d = 5`. -/
theorem masterWeights_five_hWm : ∀ (a : ℕ) (c : Int × Int), Wmfive[a]? = some c →
    (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
      min (wK4 5 t) 0 :=
  fun a c h => (masterWeights_five.2.2.2.2 a c h).1

/-- `hWp` on the master grid, `d = 6`. -/
theorem masterWeights_six_hWp : ∀ (a : ℕ) (c : Int × Int), Wpsix[a]? = some c →
    (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
      max (wK4 6 t) 0 :=
  fun a c h => (masterWeights_six.2.2.2.1 a c h).1

/-- `hWm` on the master grid, `d = 6`. -/
theorem masterWeights_six_hWm : ∀ (a : ℕ) (c : Int × Int), Wmsix[a]? = some c →
    (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
      min (wK4 6 t) 0 :=
  fun a c h => (masterWeights_six.2.2.2.2 a c h).1

/-- `hWp` on the master grid, `d = 7`. -/
theorem masterWeights_seven_hWp : ∀ (a : ℕ) (c : Int × Int), Wpseven[a]? = some c →
    (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
      max (wK4 7 t) 0 :=
  fun a c h => (masterWeights_seven.2.2.2.1 a c h).1

/-- `hWm` on the master grid, `d = 7`. -/
theorem masterWeights_seven_hWm : ∀ (a : ℕ) (c : Int × Int), Wmseven[a]? = some c →
    (c.1 : ℝ) / 2 ^ 48 ≤ ∫ t in tauGrid 48 musMaster a..tauGrid 48 musMaster (a + 1),
      min (wK4 7 t) 0 :=
  fun a c h => (masterWeights_seven.2.2.2.2 a c h).1

end Sausage.Small.K4

#print axioms Sausage.Small.K4.masterWeights_five
#print axioms Sausage.Small.K4.masterWeights_six
#print axioms Sausage.Small.K4.masterWeights_seven
#print axioms Sausage.Small.K4.masterWeights_five_hWp
#print axioms Sausage.Small.K4.masterWeights_seven_hWm
