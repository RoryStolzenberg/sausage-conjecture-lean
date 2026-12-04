import SausageLean.Small.P55PartsTau
import SausageLean.Small.P55Sound

/-!
# `rate3Chk` is a sound 3-code rate checker: `Rate3Sound p (rate3Chk p)`

The region leaf of the `(5,5)` certificate (`Small/P55Sound.lean`) takes the soundness of its
3-code rate checker as the hypothesis `Rate3Sound p rchk`: a passing check of the claim `r` on pair
`q` and the Gram box `G` gives `r/2^p ≤ R^Ξ_q(X)` (`eq:layer-rate`) at every unit
(H3) 3-code `X` of `E 5` whose Gram cosines lie in `G`. This file discharges it for `rate3Chk`
(`Small/P55PartsDefs.lean`), with no hypothesis:

* the pair's cosine `g` and the two cosines `a, b` of its points with the third lie in the box's
  entries `q`, `triA q`, `triB q` (`inner_triA`, `inner_triB`);
* (H3) on the triple gives `1 + g > 0`, `1 − g > 0` and `c² > 0` (`gp3_facts`), so the `τ`
  enclosure exists and holds `τ = wallTau` (`tauSub_sound`); the box is then not one the checker
  passes as empty;
* `rateLo` is a lower end of `R^Ξ` at `(g, τ)` (`rateLo_le`), and `R^Ξ_q(X) = rateParXi g τ` by
  definition (`rate3Sound_rate3ChkOne`);
* a box bisected `j` times: every 3-code of the box lies in one of the `8^j` boxes
  (`mem_halfP`, `rate3Sound_rate3ChkSub`).
-/

open Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI

/-- Pair `triA q` joins the first point of pair `q` to the third. -/
theorem inner_triA (X : Fin 3 → E 5) (q : Fin 3) :
    ⟪X (tri1 (triA q)), X (tri2 (triA q))⟫ = ⟪X (tri1 q), X (tri3 q)⟫ := by
  fin_cases q <;> simp [triA, tri1, tri2, tri3, real_inner_comm]

/-- Pair `triB q` joins the second point of pair `q` to the third. -/
theorem inner_triB (X : Fin 3 → E 5) (q : Fin 3) :
    ⟪X (tri1 (triB q)), X (tri2 (triB q))⟫ = ⟪X (tri2 q), X (tri3 q)⟫ := by
  fin_cases q <;> simp [triB, tri1, tri2, tri3, real_inner_comm]

/-- (H3) on a 3-code, read in the order of pair `q`: `X (tri1 q), X (tri2 q), X (tri3 q)` are
linearly independent. -/
theorem gp3_pair {X : Fin 3 → E 5} (h : GP3 X) (q : Fin 3) :
    LinearIndependent ℝ ![X (tri1 q), X (tri2 q), X (tri3 q)] := by
  have h012 := h 0 1 2 (by decide) (by decide)
  fin_cases q
  · simpa [tri1, tri2, tri3] using h012
  · have := h012.comp ![0, 2, 1] (by decide)
    convert this using 1
    funext i; fin_cases i <;> simp [tri1, tri2, tri3]
  · have := h012.comp ![1, 2, 0] (by decide)
    convert this using 1
    funext i; fin_cases i <;> simp [tri1, tri2, tri3]

/-- **The check on one box is sound** (`lem:layer-box` `it:lb-box`'s rate hypothesis,
`eq:layer-rate`). -/
theorem rate3Sound_rate3ChkOne (p : ℕ) : Rate3Sound p (rate3ChkOne p) := by
  intro G q r cert h X hX hGP hbox
  rcases cert with _ | ⟨k, grid⟩
  · simp [rate3ChkOne] at h
  have hg : Mem p (ofPair (G.get q)) ⟪X (tri1 q), X (tri2 q)⟫ := hbox q
  have ha : Mem p (ofPair (G.get (triA q))) ⟪X (tri1 q), X (tri3 q)⟫ := by
    have := hbox (triA q); rw [inner_triA] at this; exact this
  have hb : Mem p (ofPair (G.get (triB q))) ⟪X (tri2 q), X (tri3 q)⟫ := by
    have := hbox (triB q); rw [inner_triB] at this; exact this
  obtain ⟨h1, h2, hc⟩ := gp3_facts (hX _) (hX _) (hX _) (gp3_pair hGP q)
  obtain ⟨te, hte, hmem⟩ := tauSub_sound k.toNat hg ha hb h1 h2 hc
  simp only [rate3ChkOne, hte] at h
  rcases hR : rateLo p (ofPair (G.get q)) te grid with _ | R
  · simp [hR] at h
  simp only [hR, ile_iff] at h
  have hle := rateLo_le hg h1 hmem hR
  have h2p := twoPow_cast_pos p
  calc (r : ℝ) / 2 ^ p ≤ (R : ℝ) / 2 ^ p :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) h2p.le
    _ ≤ rateXi X q := hle

/-- A cosine in an `(lo, hi)` pair lies in one of its halves. -/
theorem mem_halfP {p : ℕ} {x : Int × Int} {y : ℝ}
    (h : (x.1 : ℝ) / 2 ^ p ≤ y ∧ y ≤ (x.2 : ℝ) / 2 ^ p) :
    ∃ u : Bool, ((halfP x u).1 : ℝ) / 2 ^ p ≤ y ∧ y ≤ ((halfP x u).2 : ℝ) / 2 ^ p := by
  rcases le_total y (((fdiv (x.1 + x.2) 2 : Int) : ℝ) / 2 ^ p) with hy | hy
  · exact ⟨false, by simpa [halfP] using h.1, by simpa [halfP] using hy⟩
  · exact ⟨true, by simpa [halfP] using hy, by simpa [halfP] using h.2⟩

/-- **The check on the `8^j` boxes of `j` bisections is sound.** -/
theorem rate3Sound_rate3ChkSub (p j : ℕ) : Rate3Sound p (rate3ChkSub p j) := by
  induction j with
  | zero => exact rate3Sound_rate3ChkOne p
  | succ j ih =>
    intro G q r cert h X hX hGP hbox
    obtain ⟨u, hu⟩ := mem_halfP (hbox 0)
    obtain ⟨v, hv⟩ := mem_halfP (hbox 1)
    obtain ⟨w, hw⟩ := mem_halfP (hbox 2)
    have hchild :
        rate3ChkSub p j ⟨halfP G.v0 u, halfP G.v1 v, halfP G.v2 w⟩ q r cert = true := by
      simp only [rate3ChkSub, Bool.and_eq_true] at h
      cases u <;> cases v <;> cases w <;> tauto
    refine ih _ q r cert hchild X hX hGP fun k => ?_
    fin_cases k
    · exact hu
    · exact hv
    · exact hw

/-- **`rate3Chk` is sound** (`lem:layer-box` `it:lb-box`'s rate hypothesis, `eq:layer-rate`):
the statement `Rate3Sound p (rate3Chk p)` that the region leaf's soundness `rl55Chk_sound` and
the root assembly `p55Root_of_floor` take as a hypothesis. -/
theorem rate3Sound_rate3Chk (p : ℕ) : Rate3Sound p (rate3Chk p) := by
  intro G q r cert h
  rcases cert with _ | ⟨j, rest⟩
  · simp [rate3Chk] at h
  exact rate3Sound_rate3ChkSub p j.toNat G q r rest h

end Sausage.Small.P55
