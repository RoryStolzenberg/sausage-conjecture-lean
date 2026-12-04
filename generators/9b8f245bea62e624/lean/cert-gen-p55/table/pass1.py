#!/usr/bin/env python3
"""pass1.py -- lane p55tab, stage 2: the kernel's own rate4Lo on every leaf of plan.json, by #eval.

Writes lean/research/p55tab/gen/Pass1_<i>.lean per cell (one #eval printing `cell i leaf j R`), runs `lake env lean` on
each (one process at a time unless -j given), and writes pass1.json {cell: [R or null per leaf]}.
The values ARE the kernel function's (same definition, compiled evaluation); the certificate's
claim per cell is their minimum.  Usage: python3 -u pass1.py plan.json pass1.json [cells...]
"""
import json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.abspath(os.path.join(HERE, "..", ".."))


def opt(v):
    return "none" if v is None else f"(some ({v}))"


def box(B):
    return f"⟨{opt(B[0])}, {opt(B[1])}, {opt(B[2])}, {opt(B[3])}, ({B[4]}), ({B[5]})⟩"


def lean_file(plan, i):
    c = plan["cells"][i]
    p, sl = plan["p"], plan["sl"]
    lines = ["import SausageLean.Small.P55TableDefs", "", "open Sausage.Small.P55 Sausage.Cert", "",
             f"def grid : List Int := {plan['grid']}",
             f"def leaves : List Box4 := [{', '.join(box(B) for B in c['leaves'])}]",
             "",
             "#eval show IO Unit from do",
             f"  let G := cellG {p} ({c['l']}) ({c['h']})",
             "  let mut j := 0",
             "  for B in leaves do",
             f"    match rate4Lo {p} {sl} G B.tk B.tl B.cLo B.cHi grid with",
             f"    | some R => IO.println s!\"cell {i} leaf {{j}} {{R}}\"",
             f"    | none => IO.println s!\"cell {i} leaf {{j}} none\"",
             "    j := j + 1"]
    return "\n".join(lines) + "\n"


def main():
    plan = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    cells = [int(x) for x in sys.argv[3:]] or list(range(len(plan["cells"])))
    res = json.load(open(out)) if os.path.exists(out) else {}
    os.makedirs(os.path.join(HERE, "..", "..", "research", "p55tab", "gen"), exist_ok=True)
    for i in cells:
        fn = os.path.join(HERE, "..", "..", "research", "p55tab", "gen", f"Pass1_{i}.lean")
        open(fn, "w").write(lean_file(plan, i))
        r = subprocess.run(["lake", "env", "lean", fn], cwd=LEAN, capture_output=True, text=True)
        vals = [None] * len(plan["cells"][i]["leaves"])
        for ln in r.stdout.splitlines():
            t = ln.split()
            if len(t) == 5 and t[0] == "cell":
                vals[int(t[3])] = None if t[4] == "none" else int(t[4])
        if r.returncode != 0:
            print(r.stdout[-2000:], r.stderr[-2000:])
        res[str(i)] = vals
        ok = [v for v in vals if v is not None]
        print(f"cell {i}: {len(ok)}/{len(vals)} evaluated; min {min(ok) / 2 ** plan['p'] if ok else None}", flush=True)
        json.dump(res, open(out, "w"))
    print("# TERMINAL RECORD: done")


if __name__ == "__main__":
    main()
