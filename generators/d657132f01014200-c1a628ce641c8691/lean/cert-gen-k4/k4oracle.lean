import SausageLean.Small.K4Lat
import SausageLean.Small.K4GlueDefs
import SausageLean.Small.K4WeightMergeDefs

/-!
# The k = 4 generator's oracle: the certificate checkers, evaluated by the Lean interpreter

NOT a certificate and not a module of any `lean_lib`: an untrusted helper of `k4gen.py`, run as
`K4_ORACLE_IN=<jobs> K4_ORACLE_OUT=<results> lake env lean cert-gen-k4/k4oracle.lean`.

The generator ships data whose checks the kernel later decides by `decide +kernel`. This file
evaluates the SAME checker definitions (`Small/K4Check.lean`, `Small/K4GlueDefs.lean`,
`Small/K4Lat.lean`, `Small/K4WeightMergeDefs.lean`) on the same integers, about 100 times faster
than the kernel, so the generator can (a) read the node evaluator's own enclosures and ship them as
the claims, (b) read the exact charge and lower end of every box and choose its grid from them, and
(c) refuse to emit any check that would come out `false`. Nothing here is trusted: a wrong answer
can only make a kernel check fail, never pass.

**Input**: one job per line, a command word and integers (lists length-prefixed; pair lists are
prefixed by their number of pairs). **Output**: one line per job, in order, then `# ORACLE-DONE`.
`ERR` marks a malformed job; `N` an absent (`none`) result.

Fixed: scale `p = 48`, `arccos` table depth `sl = 24` (the evaluator `regionL 48 24`).
-/

namespace Sausage.Small.K4.Oracle

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

def P : Nat := 48
def SL : Nat := 24

/-- The production three-cap evaluator at the fixed precision. -/
def ev : DI → DI → DI → DI → DI → DI → DI × Bool := Sausage.Small.K4Lat.regionL P SL

def b2s (b : Bool) : String := if b then "1" else "0"

def pairsOf : List Int → List (Int × Int)
  | a :: b :: r => (a, b) :: pairsOf r
  | _ => []

/-- A length-prefixed list. -/
def lp (l : List Int) : Option (List Int × List Int) := takeLen l

/-- A pair list prefixed by its number of pairs. -/
def lpp : List Int → Option (List (Int × Int) × List Int)
  | m :: rest => (takeExact (2 * m.toNat) rest).map fun r => (pairsOf r.1, r.2)
  | [] => none

/-- `n` length-prefixed lists. -/
def lps : Nat → List Int → Option (List (List Int) × List Int)
  | 0, l => some ([], l)
  | n + 1, l => do
    let (x, r) ← lp l
    let (xs, r') ← lps n r
    pure (x :: xs, r')

def one (l : List Int) : Option (Int × List Int) :=
  match l with
  | a :: r => some (a, r)
  | [] => none

def six (l : List Int) : Option (Six Int × List Int) := take6 l

def sixDI (l : List Int) : Option (Six DI × List Int) := takeDI6 l

def fin4 (i : Int) : Option (Fin 4) := if h : i.toNat < 4 then some ⟨i.toNat, h⟩ else none

def showDI6 (G : Six DI) : String :=
  " ".intercalate ([G.v01, G.v02, G.v03, G.v12, G.v13, G.v23].map fun g => s!"{g.lo} {g.hi}")

/-- One job. -/
def handle (cmd : String) (xs : List Int) : String :=
  match cmd with
  | "SYMM" => (do
      let (b, _) ← takeExact 12 xs
      let B ← Box.ofList b
      pure (b2s (symmChk B))).getD "ERR"
  | "EMPTY" => (do
      let (b, r) ← takeExact 12 xs
      let B ← Box.ofList b
      let (v, _) ← take4 r
      pure (b2s (emptyChk P B v))).getD "ERR"
  | "COSUP" => (do
      let (lo, _) ← six xs
      pure (" ".intercalate ([lo.v01, lo.v02, lo.v03, lo.v12, lo.v13, lo.v23].map
        fun l => s!"{cosUp P l}"))).getD "ERR"
  | "GRAM" => (do
      let (x0, r) ← take4 xs
      let (x1, r) ← take4 r
      let (x2, r) ← take4 r
      let (x3, _) ← take4 r
      match gramOfVecs P ⟨x0, x1, x2, x3⟩ with
      | some G => pure (showDI6 G)
      | none => pure "N").getD "ERR"
  | "CORNER" => (do
      let (eta, r) ← one xs
      let (G, r) ← sixDI r
      let (lo, _) ← six r
      pure (b2s (cornerChk P eta G lo))).getD "ERR"
  | "ANGLB" => (do
      let (G, r) ← sixDI xs
      let (a, _) ← six r
      pure (b2s (angLBChk P G a))).getD "ERR"
  | "LOSS" => (do
      let (d, r) ← one xs
      let (hi, r) ← six r
      let (a, r) ← six r
      let (q0, r) ← lp r
      let (q1, r) ← lp r
      let (q2, r) ← lp r
      let (q3, r) ← lp r
      let (q4, r) ← lp r
      let (q5, _) ← lp r
      match Kd P d.toNat with
      | none => pure "N"
      | some K =>
        match lossAll P d.toNat K a hi ⟨q0, q1, q2, q3, q4, q5⟩ with
        | some L => pure s!"{L}"
        | none => pure "N").getD "ERR"
  | "NODES" => (do
      let (i, r) ← one xs
      let fi ← fin4 i
      let (G, r) ← sixDI r
      let (mus, _) ← lp r
      let cd := cellData P G fi
      let outs := mus.map fun mu =>
        let m : DI := ⟨mu, mu⟩
        let rr := ev cd.n01 cd.n02 cd.n12 (mul P m cd.b0) (mul P m cd.b1) (mul P m cd.b2)
        s!"{rr.1.lo} {rr.1.hi} {b2s (ile 0 mu && cd.ok && rr.2)}"
      pure (" ".intercalate outs)).getD "ERR"
  | "LOWER" => (do
      let (c0, r) ← lpp xs
      let (c1, r) ← lpp r
      let (c2, r) ← lpp r
      let (c3, r) ← lpp r
      let (wp, r) ← lpp r
      let (wm, _) ← lpp r
      match lowerOf P ⟨c0, c1, c2, c3⟩ wp wm with
      | some v => pure s!"{v}"
      | none => pure "N").getD "ERR"
  | "GRAMINSIDEL" => (do
      let (geo, _) ← lp xs
      pure (b2s (gramInsideL P geo))).getD "ERR"
  | "BOXCHKL" => (do
      let (d, r) ← one xs
      let (eta, r) ← one r
      let (box, r) ← lp r
      let (geo, r) ← lp r
      let (c0, r) ← lpp r
      let (c1, r) ← lpp r
      let (c2, r) ← lpp r
      let (c3, r) ← lpp r
      let (wp, r) ← lpp r
      let (wm, r) ← lpp r
      let (fl, _) ← one r
      pure (b2s (boxChkL P d.toNat eta box geo c0 c1 c2 c3 wp wm fl))).getD "ERR"
  | "NODERUNL" => (do
      let (geo, r) ← lp xs
      let (i, r) ← one r
      let fi ← fin4 i
      let (mus, r) ← lp r
      let (cl, r) ← lpp r
      let (a, r) ← one r
      let (k, _) ← one r
      pure (b2s (nodeRunL ev P geo fi mus cl a.toNat k.toNat))).getD "ERR"
  | "COVER" => (do
      let (tree, r) ← lp xs
      let (root, r) ← lp r
      let (n, r) ← one r
      let (ks, _) ← lps n.toNat r
      pure (b2s (k4CoverOkL P tree root ks))).getD "ERR"
  | "MERGEGRID" => (do
      let (M, r) ← lp xs
      let (mus, r) ← lp r
      let (idx, _) ← lp r
      pure (b2s (mergeGridOk M mus (idx.map Int.toNat)))).getD "ERR"
  | "MERGELO" => (do
      let (WM, r) ← lpp xs
      let (W, r) ← lpp r
      let (idx, _) ← lp r
      pure (b2s (mergeLoOk WM W (idx.map Int.toNat)))).getD "ERR"
  | _ => "ERR"

def main : IO Unit := do
  match (← IO.getEnv "K4_ORACLE_IN"), (← IO.getEnv "K4_ORACLE_OUT") with
  | some i, some o =>
    let s ← IO.FS.readFile i
    let h ← IO.FS.Handle.mk o .write
    for line in s.splitOn "\n" do
      if line.isEmpty then continue
      let ws := (line.splitOn " ").filter (· ≠ "")
      let res := match (ws.drop 1).mapM String.toInt? with
        | some xs => handle (ws.headD "") xs
        | none => "ERR"
      h.putStrLn res
    h.putStrLn "# ORACLE-DONE"
    h.flush
  | _, _ => IO.println "k4oracle: set K4_ORACLE_IN and K4_ORACLE_OUT"

#eval main

end Sausage.Small.K4.Oracle
