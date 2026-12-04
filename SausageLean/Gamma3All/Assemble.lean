import SausageLean.Cert1D.Gamma3Cert7
import SausageLean.G3.Cert5
import SausageLean.G3.Cert6
import SausageLean.Gamma3All.D8
import SausageLean.Gamma3All.D9
import SausageLean.Gamma3All.D10
import SausageLean.Gamma3All.D11
import SausageLean.Gamma3All.D12
import SausageLean.Gamma3All.D13
import SausageLean.Gamma3All.D14
import SausageLean.Gamma3All.D15
import SausageLean.Gamma3All.D16
import SausageLean.Gamma3All.D17
import SausageLean.Gamma3All.D18
import SausageLean.Gamma3All.D19
import SausageLean.Gamma3All.D20
import SausageLean.Gamma3All.D21
import SausageLean.Gamma3All.D22
import SausageLean.Gamma3All.D23
import SausageLean.Gamma3All.D24
import SausageLean.Gamma3All.D25
import SausageLean.Gamma3All.D26
import SausageLean.Gamma3All.D27
import SausageLean.Gamma3All.D28
import SausageLean.Gamma3All.D29
import SausageLean.Gamma3All.D30
import SausageLean.Gamma3All.D31
import SausageLean.Gamma3All.D32
import SausageLean.Gamma3All.D33
import SausageLean.Gamma3All.D34
import SausageLean.Gamma3All.D35
import SausageLean.Gamma3All.D36
import SausageLean.Gamma3All.D37
import SausageLean.Gamma3All.D38
import SausageLean.Gamma3All.D39
import SausageLean.Gamma3All.D40
import SausageLean.Gamma3All.D41

/-!
# `lem:gamma3-cert` at every `d ∈ [5, 41]`, in the consumed form `𝔐(E, 2) > 0` (lane `g3all`)

STATUS: LIVE — lane `g3all`, 2026-10-12. `triple_rung_cert` below has the statement of
`Sausage.AllD.triple_rung_cert` verbatim; it dispatches on `d`:

* `d = 5, 6`: the stage-2 certificates (`G3.Mnear_pos_of_cert` with the `G3.Cert5`, `G3.Cert6`
  checks): per box of sorted angle triples, the stage-1 sum `Σ F_lo` plus a 2-D cell lower sum of
  `K_d (R(E) − θ(E))` on the triple's 2-sphere, both from the bridge identity of
  `lem:gamma3-exact`;
* `d ∈ [7, 41]`: `F_d > 0` on `[γ₀, π]` (`Cert1D.F_pos_seven` at `d = 7`, `Gamma3All.D<d>.F_pos`
  at `d ≥ 8`, all on one grid), then `Cert1D.triple_rung_of_F`: `𝔐(E, 2) ≥ Σ_{i<j} F_d(γ_ij)` by
  the same identity and `R(E) ≥ θ(E)`.

The paper's `lem:gamma3-cert` certifies `Σ ψ_d(γ_ij)` on triple boxes at `d ≥ 12` and `𝔐(E, 2) ≥ η_d`
at `d ≤ 11`; `cor:k3` consumes only `𝔐(E, 2) > 0`, which is what is proved here. The hypotheses are
those of `cor:k3`'s use: three unit vectors with pairwise angles `≥ γ₀`.
-/

open Real Sausage InnerProductGeometry

namespace Sausage.Gamma3All

/-- `0 < F_d` on `[γ₀, π]` at every `d ∈ [7, 41]`. -/
theorem F_pos_of {d : ℕ} (hd : 7 ≤ d) (hd' : d ≤ 41) :
    ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π → 0 < Cert1D.Fgam d γ := by
  interval_cases d
  · exact Cert1D.F_pos_seven
  · exact D8.F_pos
  · exact D9.F_pos
  · exact D10.F_pos
  · exact D11.F_pos
  · exact D12.F_pos
  · exact D13.F_pos
  · exact D14.F_pos
  · exact D15.F_pos
  · exact D16.F_pos
  · exact D17.F_pos
  · exact D18.F_pos
  · exact D19.F_pos
  · exact D20.F_pos
  · exact D21.F_pos
  · exact D22.F_pos
  · exact D23.F_pos
  · exact D24.F_pos
  · exact D25.F_pos
  · exact D26.F_pos
  · exact D27.F_pos
  · exact D28.F_pos
  · exact D29.F_pos
  · exact D30.F_pos
  · exact D31.F_pos
  · exact D32.F_pos
  · exact D33.F_pos
  · exact D34.F_pos
  · exact D35.F_pos
  · exact D36.F_pos
  · exact D37.F_pos
  · exact D38.F_pos
  · exact D39.F_pos
  · exact D40.F_pos
  · exact D41.F_pos

/-- **`lem:gamma3-cert`** (integer `d ∈ [5, 41]`), in the consumed form of `cor:k3`: three unit
vectors with pairwise angles `≥ γ₀` have `𝔐(E, 2) > 0`. -/
theorem triple_rung_cert {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 41) (Ecode : Finset (E d))
    (hcard : Ecode.card = 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0) :
    0 < Mnear d Ecode 2 := by
  obtain rfl | rfl | h7 : d = 5 ∨ d = 6 ∨ 7 ≤ d := by omega
  · exact G3.Mnear_pos_of_cert (Or.inl rfl) (Cert1D.mem_KfiveDI 48) G3.Cert5.guards_ok
      G3.Cert5.walk_ok G3.Cert5.obt_ok G3.Cert5.final_ok G3.Cert5.done_all Ecode hcard hE hsep
  · exact G3.Mnear_pos_of_cert (Or.inr rfl) (Cert1D.mem_KsixDI 48) G3.Cert6.guards_ok
      G3.Cert6.walk_ok G3.Cert6.obt_ok G3.Cert6.final_ok G3.Cert6.done_all Ecode hcard hE hsep
  · exact Cert1D.triple_rung_of_F (by omega) (F_pos_of h7 hd') Ecode hcard hE hsep

/-- info: 'Sausage.Gamma3All.triple_rung_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triple_rung_cert

end Sausage.Gamma3All
