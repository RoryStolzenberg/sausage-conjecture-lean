import SausageLean.Small.DPRowData
import SausageLean.Small.DPCertBarDefs

/-!
# A generated row in the `DPCertBar` form (lane `leansmall5`, 2026-10-09)

The `J = 4800` rows ship their certificate as a `DPCertBar` (one grid table + per-band offsets,
`Small/DPCertBarDefs.lean`), with the bands checked in pieces (`Small/DPChunk.lean`). Their
semantic side is `row_bound` of `Small/DPRowData.lean` applied to the expanded certificate
`C.toCert`: `bandsMatchBar` compares the OFFSETS with the family's nodes (instead of comparing
`J + 1` enclosures per band), and `bandsMatch_toCert` turns it, with `C.Cbar = F.Cbar`, into
`bandsMatch` of the expanded certificate. No new soundness argument.
-/

namespace Sausage.Small.DP

namespace RowLit

variable {F : FamLit} {R : RowLit}

/-- Band `i < n` of a `DPCertBar` against the data: `b_i`, the offset `m_i` (the node), `a_i`,
`c_i ≥ M_i − m_i`, `[i ∈ 𝒟]`. -/
def bandsMatchBarAt (F : FamLit) (R : RowLit) (C : DPCertBar) (i : ℕ) : Bool :=
  opt C.bands[i]? fun B => opt F.nodes[i]? fun m => opt F.bL[i]? fun b => opt R.aL[i]? fun a =>
  opt R.ML[i]? fun M =>
    decide (B.b = b) && decide (B.m = m) && decide (B.a = a) && decide (M - m ≤ B.c) &&
      decide (B.inD = decide (F.itheta ≤ i))

/-- `bandsMatch` for a `DPCertBar`. -/
def bandsMatchBar (F : FamLit) (R : RowLit) (C : DPCertBar) : Bool :=
  decide (C.p = PP) && decide (C.J = F.J) && decide (C.js = R.js) &&
  decide (C.s = R.k * F.sInt) && decide (C.deltaHi = R.deltaHi) && decide (C.target = R.target) &&
  decide (C.lastInD = decide (F.itheta ≤ F.n)) && decide (C.bands.length = F.n) &&
  allIdx (bandsMatchBarAt F R C) F.n

theorem bandsMatch_toCert {C : DPCertBar} (hB : bandsMatchBar F R C = true)
    (hCbar : C.Cbar = F.Cbar) : R.bandsMatch F C.toCert = true := by
  unfold bandsMatchBar at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hB
  unfold bandsMatch
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, by simp [DPCertBar.toCert, h8]⟩, ?_⟩
  unfold allIdx at h9 ⊢
  rw [List.all_eq_true] at h9 ⊢
  intro i hi
  have h := h9 i hi
  unfold bandsMatchBarAt at h
  obtain ⟨B, hBi, h⟩ := opt_eq_true h
  obtain ⟨m, hm, h⟩ := opt_eq_true h
  obtain ⟨b, hb, h⟩ := opt_eq_true h
  obtain ⟨a, ha, h⟩ := opt_eq_true h
  obtain ⟨M, hM, h⟩ := opt_eq_true h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hbb, hmm⟩, haa⟩, hcc⟩, hinD⟩ := h
  have hCi : C.toCert.bands[i]? = some (B.toBand C.Cbar) := by
    simp [DPCertBar.toCert, hBi]
  unfold bandsMatchAt
  rw [hCi]
  simp only [opt, hm, hb, ha, hM, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hbb, ?_⟩, haa⟩, hcc⟩, hinD⟩
  show bandG C.Cbar B.m = bandG F.Cbar m
  rw [hCbar, hmm]

theorem dpCheck_toCert {C : DPCertBar} (hC : dpCheckBar C = true) : dpCheck C.toCert = true := by
  unfold dpCheckBar at hC
  rw [Bool.and_eq_true] at hC
  exact hC.2

/-- **The row's bound, `DPCertBar` form**: `row_bound` on the expanded certificate. -/
theorem row_bound_bar (hF : F.famCheck = true) (hR : R.rowCheck F = true) {C : DPCertBar}
    (hB : R.bandsMatchBar F C = true) (hCbar : C.Cbar = F.Cbar) (hC : dpCheckBar C = true)
    (hf : ∀ i ≤ F.n, ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.fL.getD i 0 : ℝ) / 2 ^ PP ≤ G Ecode (F.x i)) :
    ∀ Ecode ∈ rowClass F.d R.k F.L,
      (R.target : ℝ) / 2 ^ PP ≤ ∫ u, wKernel F.d F.L (alphaE Ecode (u : E F.d)) ∂(omega F.d) :=
  row_bound hF hR (bandsMatch_toCert hB hCbar) (dpCheck_toCert hC) hf

end RowLit

end Sausage.Small.DP
