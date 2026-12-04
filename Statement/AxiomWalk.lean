import Lean

/-!
# AxiomWalk: the axioms of the four theorems, read from the compiled files without importing them

`lake env lean --run AxiomWalk.lean [MODULE NAME... -- CONTROL]`

Reads the compiled `.olean` of `MODULE` (default `Statement.Solution`) and of every module it
imports, directly, with `readModuleData` (for a module of Lean's module system, such as Mathlib's,
all three parts, whose last holds the full declarations): each file is mapped, and no environment
is built. It
indexes every declaration by name, then follows, from the named theorems (default the four
`StatementSolution.*` theorems), every constant used in a type or a value, across modules, and
collects the axioms reached. The verdict passes only if every axiom reached is `propext`,
`Classical.choice` or `Quot.sound`, no constant is missing, and the control (default
`Standalone.Challenge.sausage_inequality`, a statement whose proof is `sorry`), walked the same
way, reaches `sorryAx`.

This reads the same compiled files as `import`; it does not re-check any proof.
-/

open Lean

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Constants reachable from `roots` (types and values), and the axioms among them. -/
def walk (mods : Array ModuleData) (idx : Std.HashMap Name (Nat × Nat)) (roots : List Name) :
    Nat × Array Name × Array Name := Id.run do
  let mut stack : Array Name := roots.toArray
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  let mut missing : Array Name := #[]
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match idx.get? c with
    | none => missing := missing.push c
    | some (j, k) =>
      let ci := mods[j]!.constants[k]!
      match ci with
      | .axiomInfo _ => axs := axs.push c
      | _ =>
        for u in ci.type.getUsedConstants do
          unless seen.contains u do stack := stack.push u
        if let some v := ci.value? (allowOpaque := true) then
          for u in v.getUsedConstants do
            unless seen.contains u do stack := stack.push u
  return (seen.size, axs, missing)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (pre, post) := args.span (· != "--")
  let root := (pre.head?.map String.toName).getD `Statement.Solution
  let names := match pre.drop 1 with
    | [] => [`StatementSolution.sausage_inequality, `StatementSolution.sausage_equality_iff,
             `StatementSolution.mu_nonneg, `StatementSolution.local_inequality]
    | ns => ns.map String.toName
  let control := ((post.drop 1).head?.map String.toName).getD `Standalone.Challenge.sausage_inequality
  -- 1. the import closure of `root`, read module by module
  let mut mods : Array ModuleData := #[]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue : Array Name := #[root]
  let mut i := 0
  while h : i < queue.size do
    let m := queue[i]
    i := i + 1
    let f ← findOLean m
    let (md0, _) ← readModuleData f
    -- a module of Lean's module system keeps its proofs in the `.olean.private` part, which holds
    -- the full declarations; the `.olean` alone shows its theorems without their values
    let md ← if md0.isModule then do
        let ps ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
          OLeanLevel.private.adjustFileName f]
        match ps[2]? with
        | some p => pure p.1
        | none => throw (IO.userError s!"{m}: no private part")
      else pure md0
    mods := mods.push md
    for imp in md.imports do
      unless seen.contains imp.module do
        seen := seen.insert imp.module
        queue := queue.push imp.module
  -- 2. every declaration, by name
  let mut idx : Std.HashMap Name (Nat × Nat) := {}
  let mut ndecl := 0
  for h : j in [0:mods.size] do
    let md := mods[j]
    for h2 : k in [0:md.constants.size] do
      idx := idx.insert md.constants[k].name (j, k)
      ndecl := ndecl + 1
  IO.println s!"read {mods.size} modules (the import closure of {root}), {ndecl} declarations"
  -- 3. the walks
  let (n, axs, miss) := walk mods idx names
  IO.println s!"walk from {names}: {n} constants reached; axioms reached {axs.toList}; missing {miss.size}"
  let (nc, axc, missc) := walk mods idx [control]
  IO.println s!"control walk from {control}: {nc} constants reached; axioms reached {axc.toList}; missing {missc.size}"
  let okMain := axs.all allowed.contains && miss.isEmpty && names.all idx.contains
  let okCtl := axc.contains ``sorryAx && missc.isEmpty
  IO.println s!"tested: every axiom reached from the theorems is one of {allowed}, none missing: {okMain}; the control reaches sorryAx: {okCtl}"
  IO.println s!"VERDICT {if okMain && okCtl then "AXIOMS-OK" else "FAIL"}"
  return if okMain && okCtl then 0 else 1
