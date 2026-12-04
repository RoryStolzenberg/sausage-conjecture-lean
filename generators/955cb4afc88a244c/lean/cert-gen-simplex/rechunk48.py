#!/usr/bin/env python3
r"""rechunk48.py -- lane leansimplex2 (2026-10-10). STATUS: LIVE.

Re-emits the UNBUILT J = 4800 (step 2) DP rows in the chunk form of rowbig.py (literal chunks per piece,
`Simplex/RowChunk.lean`). That form removes the positional re-walk per piece, which measured
3.4 ms/cell at J4800 against about 1 ms/cell of arithmetic (lean/research/leanperf-AUDIT.md, item 11).
Two families of rows, each recomputed by its own generator (imported read-only) exactly as it was emitted:

  * dpgen48 rows under lean/cert-gen-small/rows/DPRow (lane leansmall5's, now this lane's):
    Family48(d, L, 4800, 2), FW ON, the GROUP target; L = L0five(k) for the five rows (L != 2);
  * simplexgen row48 rows under lean/cert-gen-simplex/rows/SimplexRow: Family(d, 2, 4800, 2), FW OFF,
    f = the regular-simplex floor of Tables(d, min(k, d), 48000) capped at Boole's ceiling, f_0 = 0.

Rewritten per row: the data parts `_d<q>`, the check groups `_p<q>` (parts and groups both PART bands),
`_data` and the assembly. The semantic module `_sem` and the family modules are NOT touched: the
band theorems, `cert` and `dpCheck_ok` keep their statements. Before anything is written, the row's
recomputed scalars (js, sL, deltaHi, target) are compared with the existing `_data.lean`; a mismatch
REFUSES that row. A module whose `.olean` exists is never rewritten: the row is skipped and reported.

Usage: python3 -u rechunk48.py [--part 40] [--dry] [ROW ...]   (default: every J4800 row found)
"""
import argparse, glob, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rowbig as RB      # noqa: E402  (read-only: emit_chunk_rowmods, emit_cbar_chunks)
import simplexgen as SG  # noqa: E402
import dpgen as DG       # noqa: E402
import dpgen48 as D48    # noqa: E402

LEAN = os.path.dirname(HERE)
SMALLROWS = os.path.join(SG.SMALL, "rows", "DPRow")
SIMPROWS = os.path.join(SG.OUT, "SimplexRow")
OLEAN = os.path.join(LEAN, ".lake", "build", "lib", "lean")


def scalars(path):
    with open(path) as f:
        src = f.read()
    return {k: int(re.search(r"^def %s : (?:Nat|Int) := (-?\d+)$" % k, src, re.M).group(1))
            for k in ("js", "sL", "deltaHi", "target")}


def recompute(kind, d, tag, k):
    if kind == "DPRow":
        L = 2 if tag == "2p00" else DG.L0five(k)
        fam = D48.Family48(d, L, 4800, 2)
        r = fam.row(k, fw=True)
    else:
        fam = DG.Family(d, 2, 4800, 2)
        r = fam.row(k, fw=False)
        tb = SG.Tables(d, min(k, d), 48000, verbose=False)
        fsub = tb.floors(fam.m, fam.J)
        cap = [fam.Cbar[min(fam.m[i] + r["c"][i], fam.J)][1] for i in range(fam.n + 1)]
        f = [min(cap[i], max(0, fsub[i])) for i in range(fam.n + 1)]
        f[0] = 0
        r["f"], r["a"] = f, SG.a_from_f(fam, f)
    Pt, St = fam.dp(r)
    ok, why = DG.check_cert(fam, r, Pt, St)
    if not ok:
        raise SystemExit("REFUSED %s d=%d %s k=%d: %s" % (kind, d, tag, k, why))
    v = r["s"] + int(Pt[0][r["js"]]) - r["deltaHi"]
    bad, _ = DG.check_cert(fam, r, Pt, St, target=v + 1)
    assert not bad, "orientation gate did not fire"
    return fam, r, Pt, St


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("rows", nargs="*")
    ap.add_argument("--part", type=int, default=40)
    ap.add_argument("--dry", action="store_true")
    ap.add_argument("--force", nargs="*", default=[], help="rows whose built modules are STALE (priced by rerun_cost --stale)")
    a = ap.parse_args()
    found = []
    for kind, dirn in (("DPRow", SMALLROWS), ("SimplexRow", SIMPROWS)):
        for p in sorted(glob.glob(os.path.join(dirn, "R_D*_J4800_S2_L*_K*_data.lean"))):
            name = os.path.basename(p)[:-len("_data.lean")]
            if not a.rows or name in a.rows:
                found.append((kind, name))
    print("# rechunk48.py CONTENT-HASH %s  rows %d  HELD: PART=%d CHUNK=%d, generators as emitted"
          % (RB.content_hash(), len(found), a.part, RB.CHUNK))
    for kind, name in found:
        m = re.match(r"R_D(\d)_J4800_S2_L(\w+)_K(\d+)$", name)
        d, tag, k = int(m.group(1)), m.group(2), int(m.group(3))
        dirn = SMALLROWS if kind == "DPRow" else SIMPROWS
        built = [os.path.basename(o) for o in glob.glob(os.path.join(OLEAN, kind, name + "*.olean"))]
        built = [b for b in built if not b.endswith("_sem.olean")]
        if built and name not in a.force:
            print("SKIPPED %s.%s: built modules %s" % (kind, name, built))
            continue
        fam, r, Pt, St = recompute(kind, d, tag, k)
        old = scalars(os.path.join(dirn, name + "_data.lean"))
        new = {"js": r["js"], "sL": r["s"], "deltaHi": r["deltaHi"], "target": r["target"]}
        if old != new:
            print("REFUSED %s.%s: recomputed scalars %s differ from the emitted %s" % (kind, name, new, old))
            continue
        print("%s.%s: n=%d bands, scalars match the emitted row (%s)" % (kind, name, fam.n, new))
        if a.dry:
            continue
        RB.emit_cbar_chunks(fam)
        ns = "Sausage.Small.DP.Row" if kind == "DPRow" else "Sausage.Simplex.Row"
        hdrf = lambda what: ("/-! Generated by lean/cert-gen-simplex/rechunk48.py (CONTENT-HASH %s), chunk form of "
                             "row `%s` (d = %d, k = %d, family `%s`): %s. Do not edit. -/\n"
                             % (RB.content_hash(), name, d, k, fam.name, what))
        paths, np_ = RB.emit_chunk_rowmods(fam, r, Pt, St, name, kind, ns, "DPFam.%s" % fam.name, dirn, a.part, hdrf)
        big = max(paths, key=os.path.getsize)
        print("  wrote %d modules, %d parts/groups; largest %d bytes" % (len(paths), np_, os.path.getsize(big)))
    print("RECHUNK48-DONE")


if __name__ == "__main__":
    main()
