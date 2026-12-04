import SausageLean.Census.FWChk

/-!
# The FW row check in chunks

`fwRowCheck` (`Census/FWChk.lean`) walks the whole row recursion of the Theorem FW floor in one
pass. At the large grids that single kernel evaluation is too big for one declaration (about
1.6·10⁵ pieces at `J = 9600`). This module splits it: `rowGoS` runs the same recursion over a
first part of the lists and returns the state `(acc, prev)` it reaches, and `rowGo_append` re-assembles
`rowGo` from a prefix run and the run of the rest from that state. A generated floor module proves
one `rowGoS … = some st` per chunk and the last part as `rowGo … = true`, then `fwRowCheck_of_parts`
gives `fwRowCheck F k fL = true`, the form its consumer reads. Only definitions and Boolean
assembly lemmas live here; certificate modules import it.
-/

namespace Sausage.Census

open Sausage.Cert Sausage.Cert.DI

/-- `rowGo` over lists that end together, returning the state reached: per band the accumulator
grows by the band's sum and the node floor must be at most `min(acc, 2^40)`; after the last band
the node floor must be at most the previous value. `none` on a failed check or unequal lengths. -/
def rowGoS (k : Nat) : Int → Int → List Nat → List Int → List Int → List (List Int) →
    List (List Int) → Option (Int × Int)
  | acc, _, _ :: ms, f :: fs, w :: ws, a :: as, b :: bs =>
      let acc' := acc + bandSum k w a b
      let v := imin acc' (twoPow 40)
      match ile f v with
      | true => rowGoS k acc' v ms fs ws as bs
      | false => none
  | acc, prev, _ :: ms, f :: fs, [], [], [] =>
      match ile f prev with
      | true => rowGoS k acc prev ms fs [] [] []
      | false => none
  | acc, prev, [], [], [], [], [] => some (acc, prev)
  | _, _, _, _, _, _, _ => none

/-- **Splitting the row recursion**: a run of `rowGoS` over a first part of every list that holds
as many bands as nodes, followed by a run of `rowGo` over the rest from the state it reached, is a
run of `rowGo` over the concatenations. -/
theorem rowGo_append (k : Nat) :
    ∀ (acc prev : Int) (ms₁ : List Nat) (fs₁ ws₁ : List Int) (as₁ bs₁ : List (List Int))
      (ms₂ : List Nat) (fs₂ ws₂ : List Int) (as₂ bs₂ : List (List Int)) (st : Int × Int),
      ws₁.length = ms₁.length →
      rowGoS k acc prev ms₁ fs₁ ws₁ as₁ bs₁ = some st →
      rowGo k st.1 st.2 ms₂ fs₂ ws₂ as₂ bs₂ = true →
      rowGo k acc prev (ms₁ ++ ms₂) (fs₁ ++ fs₂) (ws₁ ++ ws₂) (as₁ ++ as₂) (bs₁ ++ bs₂) = true := by
  intro acc prev ms₁
  induction ms₁ generalizing acc prev with
  | nil =>
    intro fs₁ ws₁ as₁ bs₁ ms₂ fs₂ ws₂ as₂ bs₂ st _ h1 h2
    rcases fs₁ with _ | _ <;> rcases ws₁ with _ | _ <;> rcases as₁ with _ | _ <;>
      rcases bs₁ with _ | _ <;> simp only [rowGoS, reduceCtorEq] at h1
    obtain rfl := Option.some.inj h1
    simpa using h2
  | cons m ms ih =>
    intro fs₁ ws₁ as₁ bs₁ ms₂ fs₂ ws₂ as₂ bs₂ st hlen h1 h2
    rcases ws₁ with _ | ⟨w, ws⟩
    · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rcases fs₁ with _ | ⟨f, fs⟩ <;> rcases as₁ with _ | ⟨a, as⟩ <;>
      rcases bs₁ with _ | ⟨b, bs⟩ <;> simp only [rowGoS, reduceCtorEq] at h1
    cases hf : ile f (imin (acc + bandSum k w a b) (twoPow 40))
    · simp [hf] at h1
    · simp only [hf] at h1
      have := ih _ _ fs ws as bs ms₂ fs₂ ws₂ as₂ bs₂ st hlen h1 h2
      simp only [List.cons_append]
      rw [rowGo, hf, Bool.true_and]
      exact this

/-- **The row check from its parts**: the first node's check, then the recursion from
`(k·cg2, k·c0)`. -/
theorem fwRowCheck_of_parts {F : FwFam} {k : Nat} {fL : List Int} {m0 : Nat} {ms : List Nat}
    {f0 : Int} {fs : List Int} (hn : F.nodes = m0 :: ms) (hf : fL = f0 :: fs)
    (h0 : ile f0 ((k : Int) * F.c0) = true)
    (hrest : rowGo k ((k : Int) * F.cg2) ((k : Int) * F.c0) ms fs F.W F.A F.B = true) :
    fwRowCheck F k fL = true := by
  unfold fwRowCheck
  rw [hn, hf]
  simp only [h0, hrest, Bool.and_self]

end Sausage.Census
