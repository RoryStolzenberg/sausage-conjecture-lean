import SausageLean.Census.FloorAsm
import SausageLean.Census.GenFloor

/-!
# The general-node entries of the floor assembly

The floor assembly (`Census/FloorAsm.lean`) takes the general-node floors of a census row as the
hypothesis `GenFacts`. This file discharges it from the leaf facts of each general entry: the
admission of its target (`admitChk`), its slicing certificate (`nodeChk`, `chunkChk`,
`rem:union-general`), and `gen_floor_census` (`lem:contraction-bound` (b) with
`thm:csikos-union`).
-/

open MeasureTheory Set Real

noncomputable section

namespace Sausage.Census.FloorAsm

open Sausage.Cert Sausage.Census.FloorChk Sausage.Census.Chk

variable {F : FRow}

/-- The leaf facts of a general entry: an admitted target and a passing slicing certificate at
the entry's node with the entry's leaf bound. -/
def LeafOk (F : FRow) (e : AuxE) : Prop :=
  ∃ (pts : List Int) (chunks : List (BonfLeaf.Box × Int)),
    AdmitChk.admitChk F.blk (e.ty.map Fin.val) pts = true ∧
    BonfLeaf.nodeChk 64 48 pts e.m F.J 40 e.Glo chunks = true ∧
    ∀ c ∈ chunks, ∃ n data, BonfLeaf.chunkChk 64 48 pts e.m F.J c.1 n data c.2 = true

theorem auxGo_m :
    ∀ (es : List AuxE) (lo i : Nat) (l : List (Int × Int)) (Ts : List (List (Nat × Int × LensWit))),
      auxGo F lo i l Ts es = true → ∀ e ∈ es, 2 * e.m ≤ F.J
  | [], _, _, _, _, _ => by simp
  | e :: es, lo, i, l, Ts, h => by
    unfold auxGo at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h2m⟩, h⟩ := h
    split at h
    · next g i' l' vs Ts' _ _ =>
      rw [Bool.and_eq_true] at h
      intro e0 he0
      rcases List.mem_cons.1 he0 with rfl | he0
      · exact h2m
      · exact auxGo_m es _ _ _ _ h.2 e0 he0
    · simp at h

theorem auxChk_m {lt : List (List (Nat × Int × LensWit))} {aux : List AuxE}
    (h : auxChk F lt aux = true) : ∀ e ∈ aux, 2 * e.m ≤ F.J := by
  unfold auxChk at h
  rw [Bool.and_eq_true] at h
  exact auxGo_m aux 0 0 F.Cbar lt h.2

/-- **The general-node hypothesis of the floor assembly**, from the leaf facts of the general
entries. -/
theorem genFacts_of (hB2 : 0 < F.blk.d2) (hB3 : 0 < F.blk.d3) (hJ : 0 < F.J)
    {lt : List (List (Nat × Int × LensWit))} {aux : List AuxE} (haux : auxChk F lt aux = true)
    (hleaf : ∀ e ∈ aux, e.kind = 2 → LeafOk F e) : GenFacts F aux := by
  intro e he hk hcnt hlen clo lh hclo hlh Ecode hE
  obtain ⟨pts, chunks, hadm, hnode, hchunks⟩ := hleaf e he hk
  have := gen_floor_census hB2 hB3 hcnt hlen hadm hJ (auxChk_m haux e he) hnode hchunks hclo hlh
    Ecode hE
  rw [show (two40 : Int) = 2 ^ 40 by norm_num [two40]]
  exact this

/-- The leaf facts of the general entries from a covering leaf list (`genCovChk`) and the slicing
certificates of the leaves. -/
theorem leafOk_of_list {aux : List AuxE} {genL : List (Nat × Int × List Int)}
    (hcov : genCovChk F aux genL = true)
    (hleaf : ∀ g ∈ genL, ∃ chunks : List (BonfLeaf.Box × Int),
      BonfLeaf.nodeChk 64 48 g.2.2 g.1 F.J 40 g.2.1 chunks = true ∧
        ∀ c ∈ chunks, ∃ n data, BonfLeaf.chunkChk 64 48 g.2.2 g.1 F.J c.1 n data c.2 = true) :
    ∀ e ∈ aux, e.kind = 2 → LeafOk F e := by
  intro e he hk
  unfold genCovChk at hcov
  rw [List.all_eq_true] at hcov
  have h := hcov e he
  simp only [hk, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨g, hg, ⟨hm, hG⟩, hadm⟩ := h
  obtain ⟨chunks, hn, hc⟩ := hleaf g hg
  refine ⟨g.2.2, chunks, hadm, ?_, ?_⟩
  · rw [← hm, ← hG]; exact hn
  · rw [← hm]; exact hc

end Sausage.Census.FloorAsm
