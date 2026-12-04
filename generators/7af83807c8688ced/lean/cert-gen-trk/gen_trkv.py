#!/usr/bin/env python3
"""gen_trkv.py -- lane leanperf (2026-10-09). Writes lean/SausageLean/Cert/LeanperfTrkV.lean, the
vertex-form trkcert chunk checker `chunkCheckV` and its kernel bridge to `chunkCheck`
(design and measurements: lean/research/leanperf-AUDIT.md, R1 and the commission-2 addendum;
this docstring is Python, not shipped Lean, so it may cite them).

The module = a fixed header + trkv_template.lean.in (the checker, the function equalities
dotU_eq / sqrtStartF_eq / hFunV_eq / cellCoreX_eq / cellBound_core, and the general bridge
chunkCheckV_eq) + one generated section per chunk position (n, k) of TrkGrid:
  cv<n>_<k>        the chunk's cells as vertex vectors (a literal, so the kernel never walks verts<n>)
  cv<n>_<k>_eq     cv<n>_<k> = ((cells<n>.drop K).take C).map (·.map (verts<n>.getD · []))   [decide]
  shape<n>_<k>     chunkShape verts<n> ((cells<n>.drop K).take C) = true                     [decide]
  bridge<n>_<k>    chunkCheckV p n cv<n>_<k> b r T Sb Qb = chunkCheck p n verts<n> ((cells<n>.drop K).take C) b r T Sb Qb
  dec<n>_<k>       a priority-high Decidable instance for the RIGHT side, via decidable_of_iff
                   through bridge<n>_<k>: `by decide +kernel` on a run file's unchanged chunk
                   theorem then evaluates chunkCheckV.
K = 128 k, C = min 128 (n^3 - K): exactly the text the run files carry (trk2_parse.py RE_CHUNK).
Usage: python3 -u gen_trkv.py [--out PATH] [--only n:k,n:k,...]
"""
import ast, hashlib, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
GRID = os.path.join(LEAN, "SausageLean/Cert/TrkGrid.lean")
TEMPLATE = os.path.join(HERE, "trkv_template.lean.in")


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), TEMPLATE, GRID):
        h.update(open(f, "rb").read())
    return h.hexdigest()[:16]


def grid():
    src = open(GRID).read()
    defs = {}
    for m in re.finditer(r"^def (\w+) : List \(List (?:Nat|Int)\) := (\[.*\])$", src, re.M):
        defs[m.group(1)] = ast.literal_eval(m.group(2))
    out = {}
    for n in (4, 8, 16):
        cells, k = [], 0
        while "cells%d_%d" % (n, k) in defs:
            cells += defs["cells%d_%d" % (n, k)]; k += 1
        assert len(cells) == n ** 3, (n, len(cells))
        out[n] = (defs["verts%d" % n], cells)
    return out


def section(n, k, verts, cells):
    K = 128 * k; C = min(128, n ** 3 - K)
    chunk = cells[K:K + C]
    lit = "[" + ",\n  ".join("[" + ", ".join("[%s]" % ", ".join(map(str, verts[i])) for i in c) + "]"
                             for c in chunk) + "]"
    sel = "((cells%d.drop %d).take %d)" % (n, K, C)
    t = "%d_%d" % (n, k)
    return f"""
/-- Chunk {k} of the `n = {n}` grid (cells {K}..{K + C - 1}) as vertex vectors. -/
def cv{t} : List (List (List Nat)) :=
 {lit}

theorem cv{t}_eq : cv{t} = {sel}.map fun cell => cell.map (verts{n}.getD · []) := by
  decide +kernel

theorem shape{t} : chunkShape verts{n} {sel} = true := by decide +kernel

theorem bridge{t} (p : Nat) (b : Box) (r : Bool) (T : DI) (Sb Qb : Int) :
    chunkCheckV p {n} cv{t} b r T Sb Qb = chunkCheck p {n} verts{n} {sel} b r T Sb Qb := by
  rw [cv{t}_eq]; exact chunkCheckV_eq p {n} verts{n} _ b r T Sb Qb shape{t}

instance (priority := high) dec{t} (p : Nat) (b : Box) (r : Bool) (T : DI) (Sb Qb : Int) :
    Decidable (chunkCheck p {n} verts{n} {sel} b r T Sb Qb = true) :=
  decidable_of_iff (chunkCheckV p {n} cv{t} b r T Sb Qb = true) (by rw [bridge{t}])
"""


def main():
    out = os.path.join(LEAN, "SausageLean/Cert/LeanperfTrkV.lean")
    only = None
    a = sys.argv[1:]
    while a:
        if a[0] == "--out": out = a[1]; a = a[2:]
        elif a[0] == "--only": only = {tuple(map(int, x.split(":"))) for x in a[1].split(",")}; a = a[2:]
        else: sys.exit("usage: gen_trkv.py [--out PATH] [--only n:k,...]")
    g = grid()
    h = content_hash()
    hdr = f"""-- GENERATED-ARTIFACT (regenerate, do not edit), 2026-10-09
-- generator: gen_trkv (the trkcert generators)  CONTENT-HASH sha256[:16] = {h} (generator + its template + TrkGrid)
import SausageLean.Cert.TrkLeaf

/-!
# The vertex-form trkcert chunk checker `chunkCheckV` and its kernel bridge to `chunkCheck`

`chunkCheckV` computes exactly `chunkCheck` (`Cert/TrkLeaf.lean`, untouched) with three changes
of evaluation order and none of arithmetic:
(V) a chunk's cells are given as their four vertex VECTORS, so the kernel never walks the
969-entry `verts16` (nor `qv`) by index; (D) the 10-term quadratic form is written out
(`dotU`); (S) the Newton start reads `log2` off a comparison ladder (`sqrtStartF`), since the
kernel has no fast path for `Nat.log2`.

Everything is proved EQUAL, not merely sound: `dotU_eq`, `sqrtStartF_eq`, `hFunV_eq`,
`cellCoreX_eq`, `cellBound_core` (`rfl`: `cellCore` is `cellBound`'s text after its lookups),
`chunkCheckV_eq` (any chunk of in-range 4-index cells), and per chunk position `bridge<n>_<k>`.

**How the run files use it.** A run file that imports this module is otherwise byte-identical to
the old form: its chunk theorems still read
`chunkCheck 48 n vertsN ((cellsN.drop K).take C) box route (Tv 48) Sb Qb = true := by decide +kernel`.
The priority-high instances `dec<n>_<k>` below make `decide` choose the decision procedure
`decidable_of_iff (chunkCheckV … = true) (bridge…)`, so the kernel evaluates `chunkCheckV`. The
STATEMENT is unchanged, so the glue (`LeafCert.Holds`), `chunkCheck_sound` and the cover consume
new-form and old-form files alike. Mathlib-free.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

"""
    body = open(TEMPLATE).read().rstrip("\n")
    assert body.startswith("namespace Sausage.Cert.Trk.LP")
    secs = []
    for n in (4, 8, 16):
        verts, cells = g[n]
        for k in range((n ** 3 + 127) // 128):
            if only is None or (n, k) in only:
                secs.append(section(n, k, verts, cells))
    text = hdr + body + "\n\n/-! ### Per chunk position: the literal, its equality, the bridge, the instance -/\n" \
        + "".join(secs) + "\nend Sausage.Cert.Trk.LP\n"
    tmp = out + ".tmp"
    open(tmp, "w").write(text); os.replace(tmp, out)
    print("wrote %s (%d chunk sections, hash %s)" % (out, len(secs), h))


main()
