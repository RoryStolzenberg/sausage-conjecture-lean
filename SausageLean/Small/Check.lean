import SausageLean.Statement
import SausageLean.LocalInequality
import SausageLean.Vertex

/-!
# Dependency-path check: only the three standard axioms on the top statements' path; banned names

The top statements are Theorem I (`sausage_inequality`, `sausage_equality_iff`, `Statement.lean`)
and `thm:local` (`mu_nonneg`, `local_inequality`, `LocalInequality.lean`). The walk also starts
from `local_inequality_vertex` (`Vertex.lean`), `thm:local` (b) with "vertex of `conv C`" as the
paper words it; it is a corollary of `local_inequality`, and the pinned message below still names
the four statements. Theorem I is assembled
at every `d ≥ 5` from the dispatch theorems of namespace `Sausage.AllD` (`SausageLean/AllD/`),
with the threshold `mstar` of `tab:mstar` (`Kernel.lean`).

The check walks the constant closure of the four statements in one pass
(`NameSet.transitivelyUsedConstants`, `ImportGraph`) and FAILS the build unless every axiom in it is
one of `propext`, `Classical.choice`, `Quot.sound`. So no declaration on the path uses `sorryAx` (a
`sorry`), the axiom `native_decide` adds for each use, or any other axiom. On failure the error
names the axioms outside that set and every declaration that uses `sorryAx` directly. The axiom set
found is also the pinned message (`#guard_msgs`), so a change in it either way fails the build.

`#print axioms` (`collectAxioms`, `Axioms.lean`) does not walk an imported declaration's body: it
reads the axiom list each module stored when it was compiled. The walk here reads the bodies
themselves, so it is a check of a different kind, and the build also FAILS unless the two give the
same set for the four statements. `ConstantInfo.getUsedConstantsAsSet` reads the value of an
`opaque` declaration too, so such a value cannot hide a `sorry` from the walk.

Before the walk, both tests are run on planted inputs and must reject them, so neither can pass
by construction. The axiom filter must reject `sorryAx` beside the three allowed axioms. The walk
must cross definition boundaries: three theorems are added to a scratch copy of the environment
(discarded afterwards, never exported), the first using `sorryAx` directly and each later one using
the one before; the walk from the third must find `sorryAx`, two declarations away, and name the
first as its only direct user. The `banned` test gets the same plant: with `banned := [plant₀]`,
the walk from the third must flag `plant₀`, so the test can fire while the real list is empty.
Those plants live in one module, so the walk's reading of IMPORTED proof bodies has its own
control: `Sausage.Trk.near_part_nonneg_five_proof`, a theorem of another module, occurs in the
proofs of the top statements and in none of their types, so the walk reaches it only through an
imported body; the build FAILS unless it is on the walk (and unless it is in no root's type).

It also FAILS the build if a name in `banned` is in that closure, or is not a declaration at all
(so that a misspelt entry cannot pass silently). `banned` holds declarations that must exist but
stay off the path. It is empty: no declaration in the library holds a `sorry`. Add a name to it
whenever a declaration must exist but stay off the path.

`lem:small` enters the path as the statements it is certified by: at the three `k = 4` cells the
certificate roots `k4_root_five`, `k4_root_six`, `k4_root_seven` (the `k = 4` box tree), and at
`(5,5)` the root `p55_root_five` (the `(5,5)` box tree), all in `SausageLean.Small.SmallCells`.
-/

open Lean in
/--
info: axioms on the path of the four top statements: [Classical.choice, Quot.sound, propext]
-/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM do
  let roots : List Name := [`Sausage.sausage_inequality, `Sausage.sausage_equality_iff,
    `Sausage.mu_nonneg, `Sausage.local_inequality, `Sausage.local_inequality_vertex]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let banned : List Name := []
  let env ← getEnv
  for n in roots ++ banned do
    unless env.contains n do
      throwError m!"guard entry {n} is not a declaration (misspelt guard entry?)"
  let isAxiom (e : Environment) (n : Name) : Bool :=
    match e.find? n with
    | some (.axiomInfo _) => true
    | _ => false
  let sortNames (l : List Name) : List Name :=
    (l.toArray.qsort (fun a b => a.toString < b.toString)).toList
  -- the axioms of a list of constants that are not in `allowed`
  let badAxioms (e : Environment) (l : List Name) : List Name :=
    l.filter fun n => isAxiom e n && !allowed.contains n
  -- the declarations of a list of constants whose value or type uses `sorryAx` directly
  let sorryUsers (e : Environment) (l : List Name) : List Name := l.filter fun n =>
    match e.find? n with
    | some ci => ci.getUsedConstantsAsSet.contains ``sorryAx
    | none => false
  -- planted inputs: each test must reject its plant
  unless badAxioms env (allowed ++ [``sorryAx]) == [``sorryAx] do
    throwError m!"plant not rejected: the axiom filter passed sorryAx"
  -- the walk plant: `plant₀ := sorryAx False`, `plant₁ := plant₀`, `plant₂ := plant₁`, in a scratch
  -- copy of the environment
  let p₀ := `Sausage.Check.plant₀
  let p₁ := `Sausage.Check.plant₁
  let p₂ := `Sausage.Check.plant₂
  let (plantBad, plantUsers, plantSize, plantBanned) ← withoutModifyingEnv do
    let thm (n : Name) (v : Expr) : Declaration :=
      .thmDecl { name := n, levelParams := [], type := mkConst ``False, value := v }
    -- `warn.sorry` off: the planted use of `sorryAx` is deliberate, and its warning would be a
    -- second message under `#guard_msgs`
    withOptions (·.setBool `warn.sorry false) do
      addDecl (thm p₀ (mkApp2 (mkConst ``sorryAx [Level.zero]) (mkConst ``False) (toExpr false)))
      addDecl (thm p₁ (mkConst p₀))
      addDecl (thm p₂ (mkConst p₁))
    let walkSet ← NameSet.transitivelyUsedConstants (({} : NameSet).insert p₂)
    let walk := walkSet.toList
    let e ← getEnv
    -- the `banned` test as below, on the planted list `[p₀]`
    pure (badAxioms e walk, sorryUsers e walk, walk.length, [p₀].filter walkSet.contains)
  unless plantBad == [``sorryAx] && plantUsers == [p₀] do
    throwError m!"plant not rejected: the walk from {p₂} ({plantSize} constants) gives axioms \
      outside the allowed set {plantBad} and direct sorryAx users {plantUsers}"
  unless plantBanned == [p₀] do
    throwError m!"plant not rejected: the banned test with banned = [{p₀}] flags {plantBanned} on \
      the walk from {p₂}"
  if (← getEnv).contains p₀ then
    throwError m!"the walk plant {p₀} leaked into the environment"
  -- the axiom lists stored in each module at export (`collectAxioms`, what `#print axioms` prints)
  let mut stored : NameSet := {}
  for r in roots do
    for a in ← collectAxioms r do
      stored := stored.insert a
  let storedList := sortNames stored.toList
  -- the walk
  let all ← NameSet.transitivelyUsedConstants (roots.foldl (fun s n => s.insert n) {})
  -- the walk reads IMPORTED proof bodies: `bodyOnly` is in no root's type, so only a body can
  -- bring it onto the walk
  let bodyOnly := ``Sausage.Trk.near_part_nonneg_five_proof
  for r in roots do
    if let some ci := env.find? r then
      if ci.type.getUsedConstants.contains bodyOnly then
        throwError m!"body-read control MIS-SPECIFIED: {bodyOnly} occurs in the type of {r}"
  unless all.contains bodyOnly do
    throwError m!"the walk does not read imported proof bodies: {bodyOnly} is not on it"
  let onPath := banned.filter all.contains
  unless onPath.isEmpty do
    throwError m!"superseded or MIS-SPECIFIED declarations on the path of the top statements: \
      {onPath}"
  let allList := all.toList
  let axioms := sortNames (allList.filter (isAxiom env))
  let bad := badAxioms env axioms
  unless bad.isEmpty do
    throwError m!"axioms outside {allowed} on the path of the four top statements: {bad}; \
      declarations using sorryAx directly: {sortNames (sorryUsers env allList)}"
  unless storedList == axioms do
    throwError m!"the walk's axioms {axioms} differ from the stored axiom lists' {storedList}"
  logInfo m!"axioms on the path of the four top statements: {axioms}"
