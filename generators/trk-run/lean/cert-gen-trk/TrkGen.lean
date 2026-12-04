import SausageLean.Cert.TrkLeaf

/-!
# The trkcert certificate generator (lane `leandeep`; DEEP-PLAN §2.2)

Run with `lake env lean --run lean/cert-gen-trk/TrkGen.lean <leaves.txt> <outdir> <pre>
<cellsPerFile>` (the Lean INTERPRETER, untrusted): reads the leaf lines of `trk_leaves.py`'s
output, converts every endpoint to scale `2^48` (lower ends rounded down, upper ends up — a
superset box, sound), and for every leaf PROPOSES the certificate the kernel then CHECKS:

* status 1: the chunk sums `(S, Q)` of `chunkSum` over chunks of the leaf's cells (one chunk per
  `≤ chunkCells` cells), written as `theorem … : chunkCheck … Sb Qb = true := by decide +kernel`
  with `Sb = S`, `Qb = Q` (exact, so the kernel recomputes the same values), and the leaf verdict
  `theorem … : leafFinal … [S…] [Q…] = true := by decide +kernel`;
* status 3: `theorem … : gramInfeasible 48 box = true := by decide +kernel`.

Every theorem is one declaration; files hold about `cellsPerFile` cells so that one
`lake env lean` run is minutes, not hours. Nothing here is trusted: the proposals are re-evaluated
by the kernel, and a wrong proposal fails its theorem.
-/

open Sausage.Cert.Trk

namespace TrkGen

/-- `num:k` → the integer at scale `2^p`, rounded down (`up = false`) or up. -/
def toScale (tok : String) (p : Nat) (up : Bool) : Int :=
  match tok.splitOn ":" with
  | [a, b] =>
    let num := a.toInt!
    let k := b.toNat!
    if k ≤ p then num * (2 ^ (p - k) : Nat)
    else
      let d : Int := (2 ^ (k - p) : Nat)
      if up then cdiv num d else fdiv num d
  | _ => 0

structure Leaf where
  root : Nat
  st : Nat
  n : Nat
  route : Nat
  box : Box
  line : String

def parseLeaf (p : Nat) (line : String) : Option Leaf :=
  let t := (line.splitOn " ").filter (· ≠ "")
  if t.length < 21 || t.getD 0 "" ≠ "L" then none else
  let ends := (List.range 7).map fun m =>
    (toScale (t.getD (7 + 2 * m) "0:0") p false, toScale (t.getD (8 + 2 * m) "0:0") p true)
  let l := ends.getD 0 (0, 0)
  let gs := (ends.drop 1).map fun e => (⟨e.1, e.2⟩ : DI)
  some ⟨(t.getD 1 "0").toNat!, (t.getD 2 "0").toNat!, (t.getD 3 "0").toNat!, (t.getD 4 "0").toNat!,
    ⟨⟨l.1, l.2⟩, gs⟩, line⟩

def boxLit (b : Box) : String :=
  s!"⟨⟨{b.l.lo}, {b.l.hi}⟩, [" ++ ", ".intercalate (b.g.map fun g => s!"⟨{g.lo}, {g.hi}⟩") ++ "]⟩"

def gridOf (n : Nat) : List (List Nat) × List (List Nat) :=
  match n with
  | 1 => (verts1, cells1)
  | 2 => (verts2, cells2)
  | 4 => (verts4, cells4)
  | 8 => (verts8, cells8)
  | _ => (verts16, cells16)

def chunksOf (n chunkCells : Nat) : List (Nat × Nat) :=
  let C := n * n * n
  let k := (C + chunkCells - 1) / chunkCells
  (List.range k).map fun i => (i * chunkCells, min chunkCells (C - i * chunkCells))

/-- The Lean text for one leaf (and the number of cells it costs); `none` if the proposal fails
(the leaf is then listed in the FAIL file and NOT certified). -/
def leafText (p : Nat) (idx : Nat) (L : Leaf) (chunkCells : Nat) : Option (String × Nat) :=
  let name := s!"r{L.root}_i{idx}"
  if L.st = 3 then
    if gramInfeasible p L.box then
      some (s!"/-- {L.line} -/\ntheorem {name}_gram : gramInfeasible {p} {boxLit L.box} = true := by decide +kernel\n", 1)
    else none
  else
    let (verts, cells) := gridOf L.n
    let vname := s!"verts{L.n}"
    let cname := s!"cells{L.n}"
    let route := if L.route = 1 then "true" else "false"
    let chunks := chunksOf L.n chunkCells
    let sums := chunks.map fun (st, len) =>
      chunkSum p L.n verts ((cells.drop st).take len) L.box (L.route = 1) (Tv p)
    if sums.any Option.isNone then none else
    let sq := sums.map fun o => o.getD (0, 0)
    let Ss := sq.map (·.1)
    let Qs := sq.map (·.2)
    if !(leafFinal p cells.length verts L.box (L.route = 1) (Tv p) Ss Qs) then none else
    let thms := (List.range chunks.length).map fun ci =>
      let (st, len) := chunks.getD ci (0, 0)
      let (S, Q) := sq.getD ci (0, 0)
      s!"theorem {name}_c{ci} : chunkCheck {p} {L.n} {vname} (({cname}.drop {st}).take {len}) {name}_box {route} (Tv {p}) ({S}) ({Q}) = true := by decide +kernel\n"
    let fin := s!"theorem {name}_final : leafFinal {p} {cells.length} {vname} {name}_box {route} (Tv {p}) [{", ".intercalate (Ss.map toString)}] [{", ".intercalate (Qs.map toString)}] = true := by decide +kernel\n"
    some (s!"/-- {L.line} -/\ndef {name}_box : Box := {boxLit L.box}\n" ++ String.join thms ++ fin, cells.length)

def header : String :=
  "import SausageLean.Cert.TrkLeaf\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen Sausage.Cert.Trk\nnamespace Sausage.Cert.Trk.Run\n"

def main (args : List String) : IO Unit := do
  let p := 48
  let [inFile, outDir, pre, cpf] := args | throw (IO.userError "usage: TrkGen <leaves.txt> <outdir> <pre> <cellsPerFile>")
  let cellsPerFile := cpf.toNat!
  let chunkCells := 128
  let text ← IO.FS.readFile inFile
  let lines := text.splitOn "\n"
  IO.FS.createDirAll outDir
  let failFile := s!"{outDir}/{pre}_FAIL.txt"
  let mut buf := header
  let mut cellsInFile := 0
  let mut fileNo := 0
  let mut nLeaves := 0
  let mut nFail := 0
  let mut idx := 0
  let mut nCells := 0
  let mut nFiles := 0
  let mut manifest := ""
  for line in lines do
    match parseLeaf p line with
    | none => pure ()
    | some L =>
      match leafText p idx L chunkCells with
      | none =>
        nFail := nFail + 1
        IO.FS.withFile failFile .append fun h => h.putStrLn line
      | some (txt, cells) =>
        buf := buf ++ txt
        cellsInFile := cellsInFile + cells
        nCells := nCells + cells
        nLeaves := nLeaves + 1
        manifest := manifest ++ s!"{pre}_{fileNo} {L.root} {idx} {L.st} {L.n} {L.route} {cells}\n"
        if cellsInFile ≥ cellsPerFile then
          IO.FS.writeFile s!"{outDir}/{pre}_{fileNo}.lean" (buf ++ "end Sausage.Cert.Trk.Run\n")
          nFiles := nFiles + 1
          fileNo := fileNo + 1
          buf := header
          cellsInFile := 0
      idx := idx + 1
  if cellsInFile > 0 then
    IO.FS.writeFile s!"{outDir}/{pre}_{fileNo}.lean" (buf ++ "end Sausage.Cert.Trk.Run\n")
    nFiles := nFiles + 1
  IO.FS.writeFile s!"{outDir}/{pre}_MANIFEST.txt" manifest
  IO.println s!"{pre}: leaves {nLeaves} certified-by-proposal, {nFail} proposal FAILS, {nCells} cells, {nFiles} files"

end TrkGen

def main (args : List String) : IO Unit := TrkGen.main args
