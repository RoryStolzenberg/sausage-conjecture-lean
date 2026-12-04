#!/usr/bin/env python3
"""p5e_wcert.py -- lane p55eval, helper p5e-wcert: cell-weight certificates of the four (5,5) layer-weight
families on the point-value probe grids, for the checker `famWeightChk` (Small/P55WeightCheck.lean).

STATUS: LIVE -- research generator (2026-10-12); not a build target, not an authority.

usage (from math/lean):
  python3 -u research/p55eval/p5e_wcert.py plan FAM GRID     FAM in w2 w3 xi1 xi2, GRID in P48 P128 R32 R96
      1. skeleton (Python, mpmath): per cell the pieces and cuts -- one kind-0/1 piece per sign interval, a kind-2
         piece [r - 2^-36, r + 2^-36] (dyadic ends, floor/ceil at 2^-48) around each root r of the weight;
      2. planner gen/WC_FAM_GRID_plan.lean, run through p5e_lean.sh: a Lean #eval that calls the checker's OWN
         evaluators -- `famSignOk` on candidate sub-intervals, bisecting until it passes (so the kernel passes
         too); the kind-2 bound M = max(-val.lo, val.hi) + 1 from the family's `val` on the piece; then
         `famCellGo` for the cell's enclosures (aP, aM), which are SHIPPED as is (pass by construction);
      3. ruler (kind-different): mpmath quadrature of the closed forms (p5e_gen.w2/w3, p5e_wforms.wXi1/wXi2,
         split at roots and kinks by p5e_gen.parts_cell) against the shipped pairs: max |true - mid| and
         containment, per cell;
      4. writes gen/WC_FAM_GRID.lean (data, `ok` by decide +kernel, plants `plant_lo`, `plant_sign`) and
         records/wcert_FAM_GRID.txt (statistics + ruler).
  python3 -u research/p55eval/p5e_wcert.py run FAM GRID      time the kernel file through p5e_lean.sh (LOADED,
      /usr/bin/time "%U %S %e %M", load1 recorded) -> records/wcert_FAM_GRID_kernel.txt
  python3 -u research/p55eval/p5e_wcert.py base FAMSET       FAMSET in psi xi: imports-only baseline timing
  python3 -u research/p55eval/p5e_wcert.py report            records/wcert_report.txt from the records

Held settings (printed in every record): p = 48, sl = 40 (w2/w3 arccos slack), ROOTW = 36, bisection fuel 60.
"""
import sys, os, re, json, hashlib, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mpmath as mp
import p5e_gen as G
import p5e_wforms as WF

mp.mp.dps = 40
GEN = os.path.join(HERE, "gen")
REC = os.path.join(HERE, "records")
RUN = os.path.join(HERE, "p5e_lean.sh")
P = 48
SL = 40
T = 1 << P
ROOTW = 36
FUEL = 60
PLANT_ULPS = 10 ** 6

GRIDS = {"P48": "PB_i1_P48.lean", "P128": "PB_i1_P128.lean", "R32": "XI_z3_R32.lean", "R96": "XI_z3_R96.lean"}
FAMS = {
    "w2": dict(lean="w2Fam 48 40", f=G.w2, roots=["0.53801998247052618", "0.95985917173769992"], grids=("P48", "P128"),
               imp="SausageLean.Small.P55WeightFam", obj="wPsiB 5 2", hW="w2_hW"),
    "w3": dict(lean="w3Fam 48 40", f=G.w3, roots=[], grids=("P48", "P128"),
               imp="SausageLean.Small.P55WeightFam", obj="wPsiB 5 3", hW="w3_hW"),
    "xi1": dict(lean="xi1Fam 48", f=WF.wXi1, roots=["0.58510122786164786"], grids=("R32", "R96"),
                imp="SausageLean.Small.P55XiWeightFam", obj="wXi 5 1", hW="xi1_hW"),
    "xi2": dict(lean="xi2Fam 48", f=WF.wXi2, roots=[], grids=("R32", "R96"),
                imp="SausageLean.Small.P55XiWeightFam", obj="wXi 5 2", hW="xi2_hW"),
}
KINKS = [G.SM, mp.sqrt(2) / 2, G.CM]


def code_hash():
    h = hashlib.sha256()
    for f in ("p5e_wcert.py", "p5e_gen.py", "p5e_float.py", "psp_s2.py", "p5e_wforms.py"):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def read_mus(grid):
    s = open(os.path.join(GEN, GRIDS[grid])).read()
    m = re.search(r'int_list_def mus := "([^"]*)"', s)
    return [int(x) for x in m.group(1).split()]


def taus(mus):
    out = []
    for m in mus:
        mu = mp.mpf(m) / T
        out.append(mu / mp.sqrt(1 + mu * mu))
    return out + [mp.mpf(1)]


def roots_of(fam):
    f = FAMS[fam]["f"]
    out = []
    for r0 in FAMS[fam]["roots"]:
        r0 = mp.mpf(r0)
        r = mp.findroot(f, (r0 - mp.mpf(10) ** -6, r0 + mp.mpf(10) ** -6), solver="anderson")
        assert abs(r - mp.mpf(r0)) < mp.mpf(10) ** -15, (fam, r, r0)
        out.append(r)
    return out


def skeleton(fam, mus):
    """per cell: (kinds, cuts); the cuts are dyadic at 2^-48."""
    f = FAMS[fam]["f"]
    tt = taus(mus)
    rts = roots_of(fam)
    eps = mp.mpf(2) ** -ROOTW
    cells = []
    for a in range(len(mus)):
        ta, tb = tt[a], tt[a + 1]
        cuts = []
        for r in rts:
            if ta < r < tb:
                c1 = int(mp.floor((r - eps) * T)); c2 = int(mp.ceil((r + eps) * T))
                assert ta + mp.mpf(10) ** -9 < mp.mpf(c1) / T and mp.mpf(c2) / T < tb - mp.mpf(10) ** -9, \
                    f"root {r} too close to a node of cell {a}"
                cuts += [c1, c2]
        for c in cuts:  # no cut near a branch point of the evaluators
            for k in KINKS:
                assert abs(mp.mpf(c) / T - k) > mp.mpf(2) ** -30, f"cut {c} near kink {k}"
        pts = [ta] + [mp.mpf(c) / T for c in cuts] + [tb]
        kinds = []
        for j in range(len(pts) - 1):
            if j % 2 == 1:
                kinds.append(2)
            else:
                v = f((pts[j] + pts[j + 1]) / 2)
                kinds.append(1 if v > 0 else 0)
        cells.append((kinds, cuts))
    for t in tt:  # a node near a kink would make the point evaluators refuse; report it early
        for k in KINKS:
            if abs(t - k) < mp.mpf(2) ** -40:
                print(f"WARNING node {t} within 2^-40 of kink {k}")
    return cells, rts


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def planner_src(fam, mus, cells):
    F = FAMS[fam]
    sk = ", ".join(f"({lean_list(k)}, {lean_list(c)})" for k, c in cells)
    return f"""import {F['imp']}

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4 Sausage.Small.P55

def Fm : WFamDI := {F['lean']}
def mus : List Int := {lean_list(mus)}
def skel : List (List Nat × List Int) := [{sk}]

def bis (pc : WPiece) : Nat → Int → Int → Option (List Int)
  | 0, _, _ => none
  | f + 1, lo, hi =>
    if famSignOk Fm pc ⟨lo, hi⟩ then some []
    else if hi - lo < 2 then none
    else
      let m := (lo + hi) / 2
      match bis pc f lo m, bis pc f m hi with
      | some a, some b => some (a ++ m :: b)
      | _, _ => none

def pieceBound (k : Nat) (lo hi : Int) : Int :=
  if k == 2 then
    let v := Fm.val ⟨lo, hi⟩
    if v.2 then max (0 - v.1.lo) v.1.hi + 1 else -1
  else 0

def planCell (Ta Tb : DI) (kinds : List Nat) (cuts : List Int) : Option (List WPiece) :=
  let ends : List DI := Ta :: (cuts.map fun c => (⟨c, c⟩ : DI)) ++ [Tb]
  let rec go : List Nat → List DI → Option (List WPiece)
    | k :: ks, A :: B :: rest =>
      let M := pieceBound k A.lo B.hi
      if M < 0 then none else
      match bis ⟨k, M, []⟩ {FUEL} A.lo B.hi, go ks (B :: rest) with
      | some ss, some r => some (⟨k, M, ss⟩ :: r)
      | _, _ => none
    | [], [_] => some []
    | _, _ => none
  go kinds ends

def flat (pcs : List WPiece) (cuts : List Int) : List Int :=
  [(pcs.length : Int)] ++ (pcs.flatMap fun pc => [(pc.kind : Int), pc.bound, (pc.subs.length : Int)] ++ pc.subs)
    ++ cuts

def out : IO Unit := do
  let n := mus.length
  for a in List.range n do
    let μ := mus[a]!
    let A := tauDI 48 μ
    let B : DI × Bool := if a + 1 < n then tauDI 48 mus[a + 1]! else (ofInt 48 1, true)
    let (kinds, cuts) := skel[a]!
    if !(A.2 && B.2) then IO.println s!"CELL {{a}} FAIL tau"
    else
      let Pa := Fm.prim A.1
      let Pb := Fm.prim B.1
      if !(Pa.2 && Pb.2) then IO.println s!"CELL {{a}} FAIL prim-ends {{Pa.2}} {{Pb.2}}"
      else
        match planCell A.1 B.1 kinds cuts with
        | none => IO.println s!"CELL {{a}} FAIL plan"
        | some pcs =>
          match famCellGo 48 Fm B.1 Pb.1 A.1 Pa.1 pcs cuts with
          | none => IO.println s!"CELL {{a}} FAIL cellgo"
          | some (aP, aM) =>
            let ok := famCellChk 48 Fm A.1 B.1 (pcs, cuts) (aP.lo, aP.hi) (aM.lo, aM.hi)
            IO.println s!"CELL {{a}} OK {{ok}} {{aP.lo}} {{aP.hi}} {{aM.lo}} {{aM.hi}} : {{flat pcs cuts}}"
#eval out
"""


def run_lean(path):
    r = subprocess.run([RUN, path], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def parse_plan(out, n):
    cells = {}
    for line in out.splitlines():
        if not line.startswith("CELL "):
            continue
        tok = line.split()
        a = int(tok[1])
        if tok[2] != "OK":
            raise SystemExit("planner: " + line)
        assert tok[3] == "true", line
        aP = (int(tok[4]), int(tok[5])); aM = (int(tok[6]), int(tok[7]))
        flat = [int(x) for x in line.split(":", 1)[1].strip().strip("[]").split(",")]
        cells[a] = dict(aP=aP, aM=aM, flat=flat)
    assert sorted(cells) == list(range(n)), "planner output incomplete"
    return [cells[a] for a in range(n)]


def decode(flat):
    """the cell's pieces [(kind, M, subs)] and cuts, from its flat run."""
    m = flat[0]; i = 1; pcs = []
    for _ in range(m):
        k, M, ns = flat[i], flat[i + 1], flat[i + 2]
        pcs.append((k, M, flat[i + 3:i + 3 + ns])); i += 3 + ns
    cuts = flat[i:i + m - 1]
    assert i + m - 1 == len(flat)
    return pcs, cuts


def ruler(fam, mus, cells, rts):
    f = FAMS[fam]["f"]
    tt = taus(mus)
    mx = mp.mpf(0); bad = 0; rows = []
    for a, c in enumerate(cells):
        pos, neg = G.parts_cell(f, rts, tt[a], tt[a + 1])
        dP = abs(pos - mp.mpf(c["aP"][0] + c["aP"][1]) / (2 * T))
        dM = abs(neg - mp.mpf(c["aM"][0] + c["aM"][1]) / (2 * T))
        inP = mp.mpf(c["aP"][0]) / T <= pos <= mp.mpf(c["aP"][1]) / T
        inM = mp.mpf(c["aM"][0]) / T <= neg <= mp.mpf(c["aM"][1]) / T
        if not (inP and inM):
            bad += 1
        mx = max(mx, dP, dM)
        rows.append((a, pos, neg, dP, dM, inP, inM))
    return mx, bad, rows


def lean_name(fam, grid):
    return f"WC_{fam}_{grid}"


def kernel_src(fam, grid, mus, cells, stats, hsh):
    F = FAMS[fam]
    plans = [x for c in cells for x in c["flat"]]
    Wp = [c["aP"] for c in cells]; Wm = [c["aM"] for c in cells]
    # plant (a): the first cell with a kind-1 piece (a nonzero max part), Wp.lo raised by PLANT_ULPS
    a_lo = next(a for a, c in enumerate(cells) if any(k == 1 for k, _, _ in decode(c["flat"])[0]))
    WpPl = list(Wp); WpPl[a_lo] = (Wp[a_lo][0] + PLANT_ULPS, Wp[a_lo][1])
    # plant (b): cell 0's first piece (kind 0 or 1) with the opposite sign label; the flat run of cell 0 starts
    # m, kind, ... so the kind sits at index 1
    k0 = plans[1]; assert k0 in (0, 1)
    plansPl = list(plans); plansPl[1] = 1 - k0
    name = lean_name(fam, grid)
    pairs = lambda xs: " ".join(f"{a} {b}" for a, b in xs)
    chk = f"famWeightChk 48 ({F['lean']}) mus"
    s = f"""import {F['imp']}
import SausageLean.Small.IntLit

/-!
# Cell weights of `{F['obj']}` on the probe grid {grid}: a kernel certificate

STATUS: GENERATED-ARTIFACT (regenerate, do not edit). Generator `p5e_wcert` (content hash
`{hsh}`, sha256 16-hex prefix of the generator and the project modules it imports),
2026-10-12. Research only, not a build target.

{len(mus)} cells `[τ_a, τ_(a+1)]` (`τ = μ/√(1 + μ²)`, `μ` at scale `2^48`, the last cell to `1`);
{stats['pieces']} pieces, {stats['subs']} sign-check sub-points. `Wp[a]`, `Wm[a]` enclose
`∫ max(w, 0)` and `∫ min(w, 0)` over cell `a` for `w = {F['obj']}` (`famWeightChk_sound`,
consumer `{F['hW']}`). The shipped pairs are the checker's own enclosures. Settings: `p = 48`,
arccos slack `2^-{SL}` (where used), root pieces of half-width `2^-{ROOTW}`.

TESTED INEQUALITY, IN WORDS: a cell passes when the kernel's enclosure of each of its two
integrals lies INSIDE the shipped pair. `plant_lo` raises cell {a_lo}'s `Wp` lower end by
`{PLANT_ULPS}` ulps above the computed lower end; `plant_sign` relabels cell 0's first piece from
kind {k0} to kind {1 - k0}; both must be refused.
-/

namespace Sausage.Small.P55.WCert.{fam.upper()}{grid}

open Sausage.Cert Sausage.Cert.DI Sausage.Small.K4 Sausage.Small.P55

int_list_def mus := "{' '.join(str(m) for m in mus)}"

int_list_def plans := "{' '.join(str(x) for x in plans)}"

int_pair_list_def Wp := "{pairs(Wp)}"

int_pair_list_def Wm := "{pairs(Wm)}"

int_pair_list_def WpPlant := "{pairs(WpPl)}"

int_list_def plansPlant := "{' '.join(str(x) for x in plansPl)}"

set_option maxHeartbeats 0 in
theorem ok : {chk} plans Wp Wm = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem plant_lo : {chk} plans WpPlant Wm = false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem plant_sign : {chk} plansPlant Wp Wm = false := by
  decide +kernel

end Sausage.Small.P55.WCert.{fam.upper()}{grid}
"""
    return s, a_lo, k0


def cmd_plan(fam, grid):
    assert grid in FAMS[fam]["grids"]
    hsh = code_hash()
    mus = read_mus(grid)
    sk, rts = skeleton(fam, mus)
    name = lean_name(fam, grid)
    pl = os.path.join(GEN, name + "_plan.lean")
    open(pl, "w").write(planner_src(fam, mus, sk))
    rc, out = run_lean(pl)
    open(os.path.join(REC, f"wcert_{fam}_{grid}_plan.txt"), "w").write(out)
    if rc != 0:
        raise SystemExit(f"planner failed rc={rc}:\n" + out[-3000:])
    cells = parse_plan(out, len(mus))
    npieces = sum(c["flat"][0] for c in cells)
    nsubs = sum(len(s) for c in cells for _, _, s in decode(c["flat"])[0])
    width = sum((c["aP"][1] - c["aP"][0]) + (c["aM"][1] - c["aM"][0]) for c in cells)
    stats = dict(cells=len(cells), pieces=npieces, subs=nsubs, width=width)
    mx, bad, rows = ruler(fam, mus, cells, rts)
    src, a_lo, k0 = kernel_src(fam, grid, mus, cells, stats, hsh)
    open(os.path.join(GEN, name + ".lean"), "w").write(src)
    lines = [f"# p5e_wcert {hsh} plan {fam} {grid}: p={P} sl={SL} ROOTW={ROOTW} fuel={FUEL} plant_ulps={PLANT_ULPS}",
             f"roots {[mp.nstr(r, 17) for r in rts]}",
             f"cells={stats['cells']} pieces={npieces} subs={nsubs} width_ulps={width} width={mp.nstr(mp.mpf(width) / T, 6)}",
             f"ruler (mpmath quad of closed forms, split at roots+kinks): max|true-mid|={mp.nstr(mx, 4)} "
             f"cells_not_contained={bad}",
             f"plant_lo cell={a_lo} plant_sign cell0 kind {k0}->{1 - k0}"]
    for a, pos, neg, dP, dM, inP, inM in rows:
        lines.append(f"cell {a} pos={mp.nstr(pos, 15)} neg={mp.nstr(neg, 15)} dP={mp.nstr(dP, 3)} dM={mp.nstr(dM, 3)} "
                     f"in={inP and inM}")
    open(os.path.join(REC, f"wcert_{fam}_{grid}.txt"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines[:5]))


def timed(path, rec):
    l1 = open("/proc/loadavg").read().split()[0]
    tf = rec + ".time"
    r = subprocess.run(["/usr/bin/time", "-f", "%U %S %e %M", "-o", tf, RUN, path], capture_output=True, text=True)
    u, s, w, m = open(tf).read().strip().splitlines()[-1].split()
    out = r.stdout + r.stderr
    errs = sum(1 for ln in out.splitlines() if "error" in ln)
    return dict(rc=r.returncode, user=u, sys=s, wall=w, rss=m, load1=l1, errors=errs, out=out)


def cmd_run(fam, grid):
    name = lean_name(fam, grid)
    rec = os.path.join(REC, f"wcert_{fam}_{grid}_kernel.txt")
    d = timed(os.path.join(GEN, name + ".lean"), rec)
    line = (f"{name} user={d['user']} sys={d['sys']} wall={d['wall']} maxrss_kb={d['rss']} exit={d['rc']} "
            f"errors={d['errors']} load1={d['load1']} (LOADED)")
    open(rec, "w").write(f"# p5e_wcert {code_hash()} run\n{line}\n--- lean output ---\n{d['out']}")
    print(line)


def cmd_base(fs):
    imp = FAMS["w2" if fs == "psi" else "xi1"]["imp"]
    path = os.path.join(GEN, f"WC_base_{fs}.lean")
    open(path, "w").write(f"import {imp}\nimport SausageLean.Small.IntLit\n")
    rec = os.path.join(REC, f"wcert_base_{fs}.txt")
    d = timed(path, rec)
    line = (f"WC_base_{fs} user={d['user']} sys={d['sys']} wall={d['wall']} maxrss_kb={d['rss']} exit={d['rc']} "
            f"load1={d['load1']} (LOADED, imports only)")
    open(rec, "w").write(line + "\n")
    print(line)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["plan"]:
        cmd_plan(a[1], a[2])
    elif a[:1] == ["run"]:
        cmd_run(a[1], a[2])
    elif a[:1] == ["base"]:
        cmd_base(a[1])
    else:
        raise SystemExit(__doc__)
