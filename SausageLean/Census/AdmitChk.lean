import SausageLean.Census.ChkCore
import SausageLean.Census.BonfLeaf

/-!
# Admission of a census target: the kernel checker

A general census node bounds `G_E(x)` from below through a target `F = (f₁, …, f_p)` of rational
vectors in `ℝ⁵` with class labels `t_i`: `thm:csikos-union` compares the union of the caps about
the directions `f̂_i = f_i/‖f_i‖` with the union of the caps about `p` points of the code, and its
hypothesis is the pairwise inequality `⟨η_i, η_j⟩ ≤ ⟨f̂_i, f̂_j⟩`. On the code side `lem:ds` (iii)
gives `⟨η_i, η_j⟩ ≤ sepCos(ρ_{t_i}, ρ_{t_j})`, so the target is ADMITTED when, for every pair
`i < j`,

* `⟨f_i, f_j⟩ ≥ sepCos(ρ_{t_i}, ρ_{t_j}) ‖f_i‖ ‖f_j‖`, and
* `⟨f_i, f_j⟩ < ‖f_i‖ ‖f_j‖` (the directions are distinct, which the injectivity hypothesis of
  `thm:csikos-union` needs),

and every `‖f_i‖` is positive. `admitChk` decides this with outward-rounded dyadic intervals at
scale `2^64`: the exact rational inner products are enclosed by `ratToDI`, the norms by `sqrtNN`,
and the bound `sepCos` by `Chk.sepCosI` on the enclosures of the class radii. The point data are
the leaf certificate's: the count `p`, then `(num, den)` for each of the five coordinates of each
point. The soundness lemma is in `Census/GenFloor.lean`.
-/

namespace Sausage.Census.AdmitChk

open Sausage.Cert Sausage.Cert.DI Sausage.Census.BonfLeaf Sausage.Census.Chk

/-- The enclosure of `‖f‖` for a point of rationals. -/
def normI (p : Nat) (f : List Rat') : DI := sqrtNN p (ratToDI p (ratDot f f))

/-- One pair of target points with class labels `ti`, `tj`: the guard of `sepCosI`, then
`sepCos(ρ_ti, ρ_tj)‖f_i‖‖f_j‖ ≤ ⟨f_i, f_j⟩ < ‖f_i‖‖f_j‖`, both certified. -/
def pairOk (p : Nat) (B : BlockLit) (ti tj : Nat) (fi fj : List Rat') : Bool :=
  let R := radI p (B.rad ti)
  let R' := radI p (B.rad tj)
  let I := ratToDI p (ratDot fi fj)
  let NN := mul p (normI p fi) (normI p fj)
  sepCosOk p R R' && ile (mul p (sepCosI p R R') NN).hi I.lo && ile (I.hi + 1) NN.lo

/-- The admission check at scale `p`: the points parse, there is one class label per point, every
norm is certainly positive, and every pair `i < j` passes `pairOk`. -/
def admitChkAt (p : Nat) (B : BlockLit) (types : List Nat) (pts : List Int) : Bool :=
  match parsePoints (pts.headD 0).toNat pts.tail with
  | some fs =>
    fs.length == types.length &&
      fs.all (fun f => ile 1 (normI p f).lo) &&
      (List.range fs.length).all fun i => (List.range fs.length).all fun j =>
        !(Nat.blt i j) || pairOk p B (types.getD i 0) (types.getD j 0) (fs.getD i []) (fs.getD j [])
  | none => false

/-- **The admission check of a census target**, at scale `2^64`. -/
def admitChk (B : BlockLit) (types : List Nat) (pts : List Int) : Bool := admitChkAt 64 B types pts

end Sausage.Census.AdmitChk
