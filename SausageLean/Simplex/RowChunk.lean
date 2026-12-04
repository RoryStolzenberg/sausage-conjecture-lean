import SausageLean.Small.DPChunk

/-!
# One band's cell walk from literal chunks (Mathlib-free)

`cellsFull_split` (`Small/DPChunk.lean`) cuts a band's walk into pieces of `w` cells. In the pieces
of the J4800 rows, the `c`-th piece's lists are `take w (drop w (… (drop w L)))`, so the kernel walks
`c·w` list cells, one at a time, in every piece. Measured 2026-10-10 on the `(6,5)` row at
`J = 19200`: one piece costs 2.5 s at `c = 0`, 7.3 s at `c = 10` and 14.6 s at `c = 18`. The same
1 000 cells with literal chunk arguments cost 1.0 s.

Here the band's lists are right-nested appends of literal chunks, `g₀ ++ (g₁ ++ (… ++ g_{K−1}))`. A
piece is stated on the chunks themselves, and the chunks are reassembled by the two lemmas below,
with no list walked in the kernel except one `length` per piece. The lengths of the other four lists
follow from the piece check itself (`cellsPart_lengths`): its pattern match fails on unequal lengths.
-/

namespace Sausage.Simplex.RowChunk

open Sausage.Small.DP

/-- A passing piece has five lists of one length. -/
theorem cellsPart_lengths {tp b : Int} {a c : Nat} {inD : Bool} {nx : Option Int} :
    ∀ {j : Nat} {g : List (Int × Int)} {p s : List Int} {g' : List (Int × Int)} {p' : List Int},
      cellsPart tp b a c inD nx j g p s g' p' = true →
      g.length = p.length ∧ s.length = p.length ∧ g'.length = p.length ∧ p'.length = p.length := by
  intro j g p
  induction p generalizing j g with
  | nil =>
    intro s g' p' h
    rcases g with _ | ⟨_, _⟩ <;> rcases s with _ | ⟨_, _⟩ <;> rcases g' with _ | ⟨_, _⟩ <;>
      rcases p' with _ | ⟨_, _⟩ <;> simp_all [cellsPart]
  | cons pj ps ih =>
    intro s g' p' h
    rcases g with _ | ⟨g0, gs⟩ <;> rcases s with _ | ⟨s0, ss⟩ <;> rcases g' with _ | ⟨g0', gs'⟩ <;>
      rcases p' with _ | ⟨p0', ps'⟩ <;> simp only [cellsPart, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := ih h.2
    simp [h1, h2, h3, h4]

/-- **Chunk step of a band's walk**: a piece on the first chunks and the walk on the rest give the walk
on the appended lists. -/
theorem cellsFull_chunk {tp b : Int} {a c : Nat} {inD : Bool} {j : Nat}
    {g G : List (Int × Int)} {p P s S : List Int} {g' G' : List (Int × Int)} {p' P' : List Int}
    (h1 : cellsPart tp b a c inD S.head? j g p s g' p' = true)
    (h2 : cellsFull tp b a c inD (j + p.length) G P S G' P' = true) :
    cellsFull tp b a c inD j (g ++ G) (p ++ P) (s ++ S) (g' ++ G') (p' ++ P') = true := by
  obtain ⟨hg, hs, hg', hp'⟩ := cellsPart_lengths h1
  refine cellsFull_split p.length ?_ ?_
  · rw [List.drop_left' hs, List.take_left' hg, List.take_left' rfl, List.take_left' hs,
      List.take_left' hg', List.take_left' hp']
    exact h1
  · rw [List.drop_left' hg, List.drop_left' rfl, List.drop_left' hs, List.drop_left' hg',
      List.drop_left' hp']
    exact h2

/-- The last band's walk (`cellsEnd`) is a conjunction over its cells, so it splits at any chunk. -/
theorem cellsEnd_chunk {tp b : Int} {inD : Bool} {g G : List (Int × Int)} {p P : List Int}
    (hl : g.length = p.length) (h1 : cellsEnd tp b inD g p = true)
    (h2 : cellsEnd tp b inD G P = true) : cellsEnd tp b inD (g ++ G) (p ++ P) = true := by
  refine cellsEnd_split p.length ?_ ?_
  · rw [List.take_left' hl, List.take_left' rfl]; exact h1
  · rw [List.drop_left' hl, List.drop_left' rfl]; exact h2

end Sausage.Simplex.RowChunk
