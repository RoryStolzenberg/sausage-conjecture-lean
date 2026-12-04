import Lean

/-!
# Check: the standalone statements against the compiled theorems

`lake env lean --run Check.lean` (with the compiled `Statement.Identity` on `LEAN_PATH`) imports
`Statement.Identity` (Mathlib, `Statement.Standalone`, and the formalization's definitions
modules `SausageLean.Basic`, `.Cells`, `.Claimants`). It reads the compiled `.olean` of each
module holding a top theorem (`SausageLean.Statement`, `SausageLean.LocalInequality`) with
`readModuleData`, which maps that one file and imports none of its closure. For each of the four
theorems it checks:

* `real`: the compiled constant is a `theorem` with no universe parameters, and every constant
  in its type exists in the imported environment;
* `bridge`: `StatementIdentity.<name>_same` has type `T_std = T_ours`, where `T_std` is
  `Expr.equal` to the type of `Standalone.Challenge.<name>`;
* `ours`: `T_ours` is `Expr.equal` to the compiled theorem's type (syntactic equality, binder
  names and binder annotations included);
* `kernel`: the kernel accepts a new theorem of type `T_std = T_real` (`T_real` the compiled
  type, as read from the `.olean`) whose proof is `<name>_same`;
* `axioms`: `<name>_same`'s constant closure uses no axiom outside `propext`,
  `Classical.choice`, `Quot.sound`. The closure of `Standalone.Challenge.<name>` must contain
  `sorryAx` (the challenge is a `sorry`; this is the axiom walk's own positive control).

Orientation plant: the same `kernel` and `ours` checks with the pairing rotated by one
(standalone statement `i` against compiled theorem `i + 1`). Every rotated pair must be REJECTED;
the run fails otherwise.

Import walk: the compiled modules' `SausageLean.*` imports must reach all three definitions
modules, so the constants their types name are the ones imported here (an environment holds one
constant per name). The walk stops at `walkBudget` modules (a work budget).

Exit code 0 iff every check passes and every plant is rejected.
-/

open Lean

/-- (module of the compiled theorem, theorem name) -/
def targets : List (Name × Name) :=
  [(`SausageLean.Statement, `Sausage.sausage_inequality),
   (`SausageLean.Statement, `Sausage.sausage_equality_iff),
   (`SausageLean.LocalInequality, `Sausage.mu_nonneg),
   (`SausageLean.LocalInequality, `Sausage.local_inequality)]

def defsModules : List Name :=
  [`SausageLean.Basic, `SausageLean.Cells, `SausageLean.Claimants]

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def walkBudget : Nat := 3000

/-- Breadth-first walk of `SausageLean.*` imports from `roots`, until every `goal` is seen or the
budget is spent. Returns the goals reached and the number of modules read. -/
partial def walk (roots goals : List Name) : IO (List Name × Nat) := do
  let mut queue := roots.toArray
  let mut seen : NameSet := roots.foldl (·.insert ·) {}
  let mut reached : List Name := []
  let mut i := 0
  while i < queue.size && i < walkBudget && reached.length < goals.length do
    let m := queue[i]!
    i := i + 1
    if goals.contains m && !reached.contains m then reached := m :: reached
    let (md, _) ← readModuleData (← findOLean m)
    for imp in md.imports do
      let n := imp.module
      if (`SausageLean).isPrefixOf n && !seen.contains n then
        seen := seen.insert n
        queue := queue.push n
  return (reached, i)

/-- The axioms in the constant closure of `n` (types and values), in `env`. -/
partial def axiomsOf (env : Environment) (n : Name) : Array Name := Id.run do
  let mut stack := #[n]
  let mut seen : NameSet := {}
  let mut axs := #[]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | some (.axiomInfo _) => axs := axs.push c
    | some ci =>
      for u in ci.type.getUsedConstants do stack := stack.push u
      if let some v := ci.value? (allowOpaque := true) then
        for u in v.getUsedConstants do stack := stack.push u
    | none => axs := axs.push (`MISSING ++ c)
  return axs

/-- Ask the kernel to accept `theorem <name> : lhs = rhs := proof`. -/
def kernelAccepts (env : Environment) (name : Name) (lhs rhs proof : Expr) : Bool :=
  let ty := mkApp3 (.const ``Eq [1]) (.sort 0) lhs rhs
  let decl := Declaration.thmDecl { name, levelParams := [], type := ty, value := proof }
  match env.addDeclCore 0 10000 decl none with
  | .ok _ => true
  | .error _ => false

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Statement.Identity }] {} (loadExts := false)
  IO.println "test: real=theorem, no universe params, type's constants all imported; bridge=type of _same is (standalone type = T_ours); ours=Expr.equal(T_ours, compiled type); kernel accepts (standalone type = compiled type) by _same; axioms of _same within {propext, Classical.choice, Quot.sound}; challenge closure contains sorryAx"
  let mut bad := 0
  -- (compiled type, standalone type, `_same` proof) per target, for the rotation plant
  let mut rows : Array (Expr × Expr × Expr × Expr) := #[]
  for (mod, n) in targets do
    let short := n.componentsRev.head!
    let sameN := (`StatementIdentity).str (short.toString ++ "_same")
    let stdN := `Standalone.Challenge ++ short
    let (md, _) ← readModuleData (← findOLean mod)
    let some sol := md.constants.find? (·.name == n)
      | do IO.println s!"MISSING   {n} not in {mod}"; bad := bad + 1; continue
    let (some same, some std) := (env.find? sameN, env.find? stdN)
      | do IO.println s!"MISSING   {sameN} or {stdN}"; bad := bad + 1; continue
    let (bridgeOk, oursT) := match same.type.eq? with
      | some (.sort 0, l, r) => (Expr.equal l std.type, r)
      | _ => (false, .sort 0)
    let realOk := (sol matches .thmInfo _) && sol.levelParams.isEmpty &&
      (sol.type.getUsedConstants.all env.contains)
    let oursOk := Expr.equal oursT sol.type
    let kernOk := kernelAccepts env `StatementIdentity.kernelCheck std.type sol.type
      (.const sameN [])
    let axSame := axiomsOf env sameN
    let axOk := axSame.all allowedAxioms.contains
    let axStd := axiomsOf env stdN
    let sorryCtl := axStd.contains ``sorryAx
    let ok := realOk && oursOk && bridgeOk && kernOk && axOk && sorryCtl
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "MATCH    " else "MISMATCH "} {n} [{mod}] real={realOk} bridge={bridgeOk} ours={oursOk} kernel={kernOk} axioms_same={axSame.toList} challenge_has_sorryAx={sorryCtl}"
    rows := rows.push (sol.type, std.type, .const sameN [], oursT)
  -- orientation plant: rotate the pairing by one; every rotated pair must be rejected
  let k := rows.size
  let mut caught := 0
  for i in [0:k] do
    let (_, stdT, proof, oursV) := rows[i]!
    let (realT, _, _, _) := rows[(i + 1) % k]!
    let kern := kernelAccepts env `StatementIdentity.kernelPlant stdT realT proof
    let eq := Expr.equal oursV realT
    let rejected := !kern && !eq
    if rejected then caught := caught + 1
    IO.println s!"PLANT     standalone {targets[i]!.2} vs compiled {targets[(i + 1) % k]!.2}: kernel_accepts={kern} ours_equal={eq} {if rejected then "REJECTED" else "ACCEPTED (BAD)"}"
  unless caught == k && k == targets.length do bad := bad + 1
  IO.println s!"plant: {caught}/{k} rotated pairs rejected (expected {targets.length}/{targets.length})"
  let roots := (targets.map (·.1)).eraseDups
  let (reached, nread) ← walk roots defsModules
  let missing := defsModules.filter (!reached.contains ·)
  IO.println s!"import walk: from {roots} over SausageLean.* imports, read {nread} modules (budget {walkBudget}); definitions modules reached {reached.reverse}; not reached {missing}"
  unless missing.isEmpty do bad := bad + 1
  IO.println s!"VERDICT {if bad == 0 then "ALL-MATCH" else s!"FAIL ({bad})"}"
  return if bad == 0 then 0 else 1
