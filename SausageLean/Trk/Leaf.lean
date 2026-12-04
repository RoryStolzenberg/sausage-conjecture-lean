import SausageLean.Trk.HoldsDef
import SausageLean.Cert.TrkSound
import SausageLean.Trk.Grid
import SausageLean.Trk.Family

/-!
# Leaf certificates: what the run's generated files prove, as a hypothesis
(`lem:d5-cert`)

`LeafCert` packages one leaf of `lean/cert-gen-trk/`'s run: the box, the status (`1`: `G > 0`,
`3`: Gram-infeasible), the Freudenthal size `n`, the cap route, and the proposed chunk sums
`Ss`, `Qs`. `LeafCert.Holds L` is EXACTLY the conjunction of the statements the run's files prove
for that leaf (`chunkCheck … = true` per chunk of `128` cells, as `TrkGen.chunksOf`, and
`leafFinal … = true`; or `gramInfeasible … = true`), together with `leafSane L = true` — a cheap
decidable non-degeneracy check (the box's `ℓ` is `≥ 1`, the radius enclosure is `≥ 2⁻²⁴` and the
chunk minima `Qb ≥ 2⁻²⁴`) that the soundness proof needs because the checker's `DI.divPos` by an
interval whose `lo` is `0` returns a junk `⟨0, 0⟩` (Lean's `Int` division by zero) rather than
refusing; on the run's leaves every such quantity is `≳ 0.04`, so the check is a formality the
assembly discharges by `decide`.

`Box.Mem b ℓ g` is real membership at scale `2⁴⁸` (`Cert/TrkSound.lean`'s `DI.Mem`); the Gram
entries `g` are in `Box.g`'s pair order `(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`, the order of
`Family.gOf`. `leafCaps L` are the leaf's caps as reals (from the checker's own `caps` on the
box's radius enclosure). Lane `leantrk`, 2026-10-07.
-/

namespace Sausage.Trk

open Sausage.Cert.Trk

/-- Real membership in a box: `ℓ` in the `ℓ`-interval and each Gram entry in its interval. -/
def _root_.Sausage.Cert.Trk.Box.Mem (b : Box) (ℓ : ℝ) (g : Fin 6 → ℝ) : Prop :=
  DI.Mem 48 b.l ℓ ∧ ∀ k : Fin 6, DI.Mem 48 (b.g.getD k ⟨0, 0⟩) (g k)

/-- The caps of the checker's `caps` list, as reals. -/
noncomputable def capsR (τs : List (Option Int)) : Fin 4 → Option ℝ :=
  fun k => (τs.getD k none).map fun c => (c : ℝ) / 2 ^ 48

/-- The leaf's caps as reals (all `none` if the radius enclosure refuses). -/
noncomputable def leafCaps (L : LeafCert) : Fin 4 → Option ℝ :=
  match radii 48 L.box (DI.mul 48 L.box.l L.box.l) with
  | none => fun _ => none
  | some ts => capsR (caps 48 L.route ts)

/-- The index of the entry `(i, j)` in the checker's 10-entry `M` lists (`quad_coefs` order:
the four diagonal entries, then the six pairs). -/
def midx (i j : Fin 4) : ℕ := if i = j then i else 4 + pidxF i j

theorem numChunks_four : numChunks 4 = 1 := by decide
theorem numChunks_eight : numChunks 8 = 4 := by decide
theorem numChunks_sixteen : numChunks 16 = 32 := by decide

/-- The chunks together are all the cells, in order. -/
theorem chunkCells_flatten {n : ℕ} (hn : n = 4 ∨ n = 8 ∨ n = 16) :
    (List.range (numChunks n)).flatMap (chunkCells n) = cellsOf n := by
  have key : ∀ (k : ℕ) (l : List (List ℕ)), l.length ≤ k * 128 →
      (List.range k).flatMap (fun i => (l.drop (i * 128)).take 128) = l := by
    intro k
    induction k with
    | zero => intro l hl; simp at hl; simp [hl]
    | succ k ih =>
      intro l hl
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h := ih (l.drop 128) (by simp; omega)
      simp only [Nat.zero_mul, List.drop_zero]
      have h2 : (fun i => (l.drop ((i + 1) * 128)).take 128) =
          (fun i => ((l.drop 128).drop (i * 128)).take 128) := by
        funext i; rw [List.drop_drop]; congr 2; ring
      simp only [Nat.succ_eq_add_one] at *
      rw [h2, h, List.take_append_drop]
  have hlen := length_cellsOf hn
  have hfun : chunkCells n = fun i => ((cellsOf n).drop (i * 128)).take 128 := by
    funext i
    unfold chunkCells
    rw [← hlen]
    rcases le_total 128 ((cellsOf n).length - i * 128) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.take_of_length_le (by simp),
        List.take_of_length_le (by simp; omega)]
  rw [hfun]
  apply key
  rw [hlen]
  rcases hn with rfl | rfl | rfl <;>
    simp [numChunks_four, numChunks_eight, numChunks_sixteen]

/-- `CertOK` with the cap-positivity clause: what a certified leaf gives (`Enclosure4.leaf_certOK'`)
and what the per-simplex theorem consumes (`Simplex.simplex_integral_nonneg`). Without the clause
`CertOK` is vacuous (`Simplex.aux_sx_certOK_negCap`: `τ ≡ some (−2)` witnesses it everywhere). -/
def CertOK' (ℓ : ℝ) (g : Fin 6 → ℝ) : Prop :=
  (∃ i j k : Fin 4, i < j ∧ j < k ∧ minor3 g i j k < 0) ∨
  ∃ τ : Fin 4 → Option ℝ, (∀ k c, τ k = some c → 0 < c) ∧ 0 < GR ℓ (Mfam ℓ g τ) ∧
    ∀ β ∈ Δ4, rho0sq ℓ ≤ qR (Mfam ℓ g τ) β

end Sausage.Trk
