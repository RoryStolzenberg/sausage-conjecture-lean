import SausageLean.Small.P55Check
import SausageLean.Small.P55PartsDefs
import SausageLean.Small.P55WeightFam
import SausageLean.Small.P55XiWeightFam
import SausageLean.Small.P55LamTable
import SausageLean.Small.K4WeightMergeDefs
import SausageLean.Small.K4WeightCheck

/-!
# The (5,5) generator's oracle: the certificate checkers, evaluated by the Lean interpreter

NOT a certificate and not a module of any `lean_lib`: an untrusted helper of `p55gen.py`, run as
`P55_ORACLE_IN=<jobs> P55_ORACLE_OUT=<results> lake env lean cert-gen-p55/p55oracle.lean`.

The generator ships data whose checks the kernel later decides by `decide +kernel`. This file
evaluates the SAME checker definitions (`Small/P55Check.lean`, `P55NodeDefs`, `P55XiDefs`,
`P55PartsDefs`, `P55WeightCheck` with the families of `P55WeightFam`/`P55XiWeightFam`,
`P55LamTable`, and `K4Check`, `K4GlueDefs`, `K4WeightCheck`, `K4WeightMergeDefs` for the reused
`k = 4` parts) on the same integers, so the generator can (a) read the evaluators' own enclosures
and ship them as the claims, (b) read exact lower ends and charges and choose each box's grid from
them, and (c) refuse to emit any check that would come out `false`. Nothing here is trusted: a wrong
answer can only make a kernel check fail, never pass.

**Input**: one job per line, a command word and integers (lists length-prefixed; pair lists are
prefixed by their number of pairs). `SETTAB` and `SETLAM` set the rate table and the `λ` table that
later jobs read. **Output**: one line per job, in order, then `# ORACLE-DONE`. `ERR` marks a
malformed job; `N` an absent (`none`) result.

Fixed: scale `p = 48`, node `arccos` depth `sl = 24` (`regionLayers 48 24`, `arcLayers 48 24`),
weight and `λ` depth `40`.
-/

namespace Sausage.Small.P55.Oracle

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4 Sausage.Small.P55

def P : Nat := 48
def SL : Nat := 24

def evPsi : DI → DI → DI → DI → DI → DI → (DI × DI × DI) × Bool := regionLayers P SL
def evXi : DI → DI → DI → (DI × DI) × Bool := arcLayers P SL

def b2s (b : Bool) : String := if b then "1" else "0"

def pairsOf : List Int → List (Int × Int)
  | a :: b :: r => (a, b) :: pairsOf r
  | _ => []

def lp (l : List Int) : Option (List Int × List Int) := takeLen l

def lpp : List Int → Option (List (Int × Int) × List Int)
  | m :: rest => (takeExact (2 * m.toNat) rest).map fun r => (pairsOf r.1, r.2)
  | [] => none

def one (l : List Int) : Option (Int × List Int) :=
  match l with
  | a :: r => some (a, r)
  | [] => none

def fin4 (i : Int) : Option (Fin 4) := if h : i.toNat < 4 then some ⟨i.toNat, h⟩ else none
def fin3 (i : Int) : Option (Fin 3) := if h : i.toNat < 3 then some ⟨i.toNat, h⟩ else none

def four {α : Type} (f : List Int → Option (α × List Int)) (l : List Int) :
    Option (Four α × List Int) := do
  let (a, r) ← f l
  let (b, r) ← f r
  let (c, r) ← f r
  let (d, r) ← f r
  pure (⟨a, b, c, d⟩, r)

def tri {α : Type} (f : List Int → Option (α × List Int)) (l : List Int) :
    Option (Tri α × List Int) := do
  let (a, r) ← f l
  let (b, r) ← f r
  let (c, r) ← f r
  pure (⟨a, b, c⟩, r)

def showDI6 (G : Six DI) : String :=
  " ".intercalate ([G.v01, G.v02, G.v03, G.v12, G.v13, G.v23].map fun g => s!"{g.lo} {g.hi}")

def showDI3 (G : Tri DI) : String :=
  " ".intercalate ([G.v0, G.v1, G.v2].map fun g => s!"{g.lo} {g.hi}")

def showOpt (o : Option Int) : String :=
  match o with
  | some v => s!"{v}"
  | none => "N"

def nUnit (n : Nat) : List Unit := List.replicate n ()

/-- The minimum over the `8^j` sub-boxes of `rate3ChkOne`'s lower end `R` (`none` if any sub-box
refuses; an empty sub-box contributes nothing; `some none` if every sub-box is empty). -/
def rateMin (p : Nat) : Nat → Tri (Int × Int) → Fin 3 → Nat → List Int → Option (Option Int)
  | 0, G, q, k, grid =>
    match tauSub p k (ofPair (G.get q)) (ofPair (G.get (triA q))) (ofPair (G.get (triB q))) with
    | none => some none
    | some te =>
      match rateLo p (ofPair (G.get q)) te grid with
      | some R => some (some R)
      | none => none
  | j + 1, G, q, k, grid => do
    let mut acc : Option Int := none
    for u in [false, true] do
      for v in [false, true] do
        for w in [false, true] do
          let r ← rateMin p j ⟨halfP G.v0 u, halfP G.v1 v, halfP G.v2 w⟩ q k grid
          acc := match acc, r with
            | some a, some b => some (imin a b)
            | none, b => b
            | a, none => a
    pure acc

/-- One job. -/
def handle (tab : List Int) (lam : List (Int × Int)) (cmd : String) (xs : List Int) : String :=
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
  | "GRAM" => (do
      let (X, _) ← four take4 xs
      match gramOfVecs P X with
      | some G => pure (showDI6 G)
      | none => pure "N").getD "ERR"
  | "PVCORNER" => (do
      -- box (12), X (16), GF (12), a (6): cornerChk (η = 1), angLBChk, gminChk, h3Chk
      let (b, r) ← takeExact 12 xs
      let B ← Box.ofList b
      let (X, r) ← four take4 r
      let (G, r) ← takeDI6 r
      let (a, _) ← take6 r
      pure s!"{b2s (cornerChk P 1 G B.lo)} {b2s (angLBChk P G a)} {b2s (gminChk X)} {b2s (h3Chk X)}").getD "ERR"
  | "PVNODES" => (do
      let (i, r) ← one xs
      let fi ← fin4 i
      let (G, r) ← takeDI6 r
      let (mus, _) ← lp r
      let cd := cellData P G fi
      let outs := mus.map fun mu =>
        let m : DI := ⟨mu, mu⟩
        let rr := evPsi cd.n01 cd.n02 cd.n12 (mul P m cd.b0) (mul P m cd.b1) (mul P m cd.b2)
        s!"{rr.1.1.lo} {rr.1.1.hi} {rr.1.2.1.lo} {rr.1.2.1.hi} {rr.1.2.2.lo} {rr.1.2.2.hi} {b2s (ile 0 mu && cd.ok && rr.2)}"
      pure (" ".intercalate outs)).getD "ERR"
  | "LOWERPSI" => (do
      let (cS, r) ← four lpp xs
      let (c2, r) ← four lpp r
      let (c3, r) ← four lpp r
      let (wp, r) ← lpp r
      let (wm, r) ← lpp r
      let (w2p, r) ← lpp r
      let (w2m, r) ← lpp r
      let (w3p, r) ← lpp r
      let (w3m, _) ← lpp r
      pure (showOpt (lowerOfPsi P cS c2 c3 wp wm w2p w2m w3p w3m))).getD "ERR"
  | "CHARGE" => (do
      let (a, r) ← take6 xs
      let (hi, _) ← take6 r
      pure (showOpt (chargeAll P tab a hi))).getD "ERR"
  | "GRAMINSIDEL" => (do
      let (geo, _) ← lp xs
      pure (b2s (gramInsideL P geo))).getD "ERR"
  | "PVCHK" => (do
      let (box, r) ← lp xs
      let (geo, r) ← lp r
      let (cS, r) ← four lpp r
      let (c2, r) ← four lpp r
      let (c3, r) ← four lpp r
      let (wp, r) ← lpp r
      let (wm, r) ← lpp r
      let (w2p, r) ← lpp r
      let (w2m, r) ← lpp r
      let (w3p, r) ← lpp r
      let (w3m, r) ← lpp r
      let (tau, _) ← one r
      pure (b2s (pv55ChkL P tab box geo cS c2 c3 wp wm w2p w2m w3p w3m tau))).getD "ERR"
  | "NRUN" => (do
      let (geo, r) ← lp xs
      let (i, r) ← one r
      let fi ← fin4 i
      let (mus, r) ← lp r
      let (cS, r) ← lpp r
      let (c2, r) ← lpp r
      let (c3, r) ← lpp r
      let (a, r) ← one r
      let (k, _) ← one r
      pure (b2s (nodeRunPsiXL (fun _ : Unit => evPsi) P geo fi mus (nUnit mus.length) cS c2 c3
        a.toNat k.toNat))).getD "ERR"
  | "GRAM3" => (do
      let (X, _) ← tri take3 xs
      match gramOfVecs3 P X with
      | some G => pure (showDI3 G)
      | none => pure "N").getD "ERR"
  | "H3THREE" => (do
      let (X, _) ← tri take3 xs
      pure (b2s (h3Chk3 X))).getD "ERR"
  | "XINODES" => (do
      let (i, r) ← one xs
      let fi ← fin3 i
      let (geo, r) ← lp r
      let (mus, _) ← lp r
      let C ← decodeGeo3 geo
      let cd := cellData3 P C.GF fi
      let outs := mus.map fun mu =>
        let m : DI := ⟨mu, mu⟩
        let rr := evXi cd.u01 (mul P m cd.b0) (mul P m cd.b1)
        s!"{rr.1.1.lo} {rr.1.1.hi} {rr.1.2.lo} {rr.1.2.hi} {b2s (ile 0 mu && cd.ok && rr.2)}"
      pure (" ".intercalate outs)).getD "ERR"
  | "LOWERXI" => (do
      let (c1, r) ← tri lpp xs
      let (c2, r) ← tri lpp r
      let (w1p, r) ← lpp r
      let (w1m, r) ← lpp r
      let (w2p, r) ← lpp r
      let (w2m, _) ← lpp r
      pure (showOpt (lowerOfXi P c1 c2 w1p w1m w2p w2m))).getD "ERR"
  | "XITRI" => (do
      let (geo, r) ← lp xs
      let (mus, r) ← lp r
      let (c1, r) ← tri lpp r
      let (c2, _) ← tri lpp r
      pure (b2s (xiTriChk evXi P geo mus c1 c2))).getD "ERR"
  | "RATEMIN" => (do
      -- the Gram box (6: lo hi per pair), q, j, k, grid: the least lower end over the 8^j sub-boxes
      let (g, r) ← takeExact 6 xs
      let (q, r) ← one r
      let fq ← fin3 q
      let (j, r) ← one r
      let (k, r) ← one r
      let (grid, _) ← lp r
      let G : Tri (Int × Int) := match g with
        | [a, b, c, d, e, f] => ⟨(a, b), (c, d), (e, f)⟩
        | _ => ⟨(0, 0), (0, 0), (0, 0)⟩
      match rateMin P j.toNat G fq k.toNat grid with
      | none => pure "N"
      | some none => pure "E"
      | some (some R) => pure s!"{R}").getD "ERR"
  | "RATECHK" => (do
      let (g, r) ← takeExact 6 xs
      let (q, r) ← one r
      let fq ← fin3 q
      let (rr, r) ← one r
      let (cert, _) ← lp r
      let G : Tri (Int × Int) := match g with
        | [a, b, c, d, e, f] => ⟨(a, b), (c, d), (e, f)⟩
        | _ => ⟨(0, 0), (0, 0), (0, 0)⟩
      pure (b2s (rate3Chk P G fq rr cert))).getD "ERR"
  | "COSDN" => (do
      let (h, _) ← one xs
      pure s!"{cosDn P h}").getD "ERR"
  | "COSUP" => (do
      let (l, _) ← one xs
      pure s!"{cosUp P l}").getD "ERR"
  | "COSPT" => (do
      let (a, _) ← one xs
      let c := cosPtD P a
      pure s!"{c.lo} {c.hi}").getD "ERR"
  | "LAMUP" => (do
      let (lo, _) ← one xs
      pure (showOpt (lamLookup lam lo))).getD "ERR"
  | "RLCHK" => (do
      let (box, r) ← lp xs
      let (geo, r) ← four lp r
      let (ar, r) ← four lp r
      let (rc, r) ← four (tri lp) r
      let (c1, r) ← four (tri lpp) r
      let (c2, r) ← four (tri lpp) r
      let (w1p, r) ← lpp r
      let (w1m, r) ← lpp r
      let (w2p, r) ← lpp r
      let (w2m, r) ← lpp r
      let (tau, _) ← one r
      pure (b2s (rl55ChkL P (rate3Chk P) box geo ar rc c1 c2 w1p w1m w2p w2m lam tau))).getD "ERR"
  | "COVER" => (do
      let (tree, r) ← lp xs
      let (root, r) ← lp r
      let (n, r) ← one r
      let rec go : Nat → List Int → Option (List (List Int) × List Int)
        | 0, l => some ([], l)
        | m + 1, l => do
          let (x, r) ← lp l
          let (xs, r') ← go m r
          pure (x :: xs, r')
      let (ks, _) ← go n.toNat r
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
  | "FAMW" => (do
      -- family code (2: w2, 3: w3, 11: xi1, 12: xi2), mus, plans, Wp, Wm
      let (f, r) ← one xs
      let (mus, r) ← lp r
      let (plans, r) ← lp r
      let (wp, r) ← lpp r
      let (wm, _) ← lpp r
      let F ← match f with
        | 2 => some (w2Fam P 40)
        | 3 => some (w3Fam P 40)
        | 11 => some (xi1Fam P)
        | 12 => some (xi2Fam P)
        | _ => none
      pure (b2s (famWeightChk P F mus plans wp wm))).getD "ERR"
  | "WCHK" => (do
      -- k = 4's weightChk 48 40 5 (the wK4 5 cell weights certified on the grid itself)
      let (mus, r) ← lp xs
      let (plans, r) ← lp r
      let (wp, r) ← lpp r
      let (wm, _) ← lpp r
      pure (b2s (weightChk P 40 5 mus plans wp wm))).getD "ERR"
  | "LAMCHK" => (do
      let (n, _) ← one xs
      pure (b2s (lamTableChk P 40 n.toNat lam))).getD "ERR"
  | _ => "ERR"

def main : IO Unit := do
  match (← IO.getEnv "P55_ORACLE_IN"), (← IO.getEnv "P55_ORACLE_OUT") with
  | some i, some o =>
    let s ← IO.FS.readFile i
    let h ← IO.FS.Handle.mk o .write
    let tab ← IO.mkRef ([] : List Int)
    let lam ← IO.mkRef ([] : List (Int × Int))
    for line in s.splitOn "\n" do
      if line.isEmpty then continue
      let ws := (line.splitOn " ").filter (· ≠ "")
      match (ws.drop 1).mapM String.toInt? with
      | none => h.putStrLn "ERR"
      | some xs =>
        match ws.headD "" with
        | "SETTAB" =>
          match lp xs with
          | some (t, _) => tab.set t; h.putStrLn "1"
          | none => h.putStrLn "ERR"
        | "SETLAM" =>
          match lpp xs with
          | some (t, _) => lam.set t; h.putStrLn "1"
          | none => h.putStrLn "ERR"
        | cmd => h.putStrLn (handle (← tab.get) (← lam.get) cmd xs)
    h.putStrLn "# ORACLE-DONE"
    h.flush
  | _, _ => IO.println "p55oracle: set P55_ORACLE_IN and P55_ORACLE_OUT"

#eval main

end Sausage.Small.P55.Oracle
