#!/usr/bin/env python3
r"""rowfw.py -- lane leansimplex2 (2026-10-10). STATUS: LIVE.

One DP row of `lem:dp-bounds` (a) with the Theorem FW floor (no simplex floor) at any grid (J, step),
stated against the uniform floor 2.6e-4 (FLOOR form). It exists for (5,12), which clears that floor with
FW alone at J = 9600, step 4 (+0.00051 T, 925 bands; lean/plans/simplex.md section 9).

Everything is lean/cert-gen-small/dpgen48.py's, imported READ-ONLY: the family with the padded FW table
(`Family48`), the DP, `check_cert`, and the six emitters (family, family gate, FW tables, row data/parts/
checks/assembly, row semantics). What this script changes:

  * the grid (J, step) is a parameter (dpgen48 fixes J = 4800, step 2 in its `main` only; its emitters
    read `fam.J`); PART and GROUP are rebound so that every emitted file stays <= 50 MB;
  * the target is (1 + 2.6e-4) T_d (`AllD.epsDPfloor`), set before the DP is re-checked;
  * the modules are written to a scratch directory and RE-HOMED under SimplexRow (this lane's lake
    library): `DPFam.<fam>…` -> `SimplexRow.Fam_<fam>…`, `DPRow.<row>…` -> `SimplexRow.<row>…`; the Lean
    namespaces are unchanged; every module sets maxRecDepth 10^6 (lists of J + 1 entries);
  * the semantic module's `target_ge` and `dp_row` are rewritten from `epsDP d k` to `AllD.epsDPfloor`
    (each rewrite asserted to hit exactly the expected number of times).

Usage: python3 -u rowfw.py <d> <k> --J <J> --step <s> [--part 100] [--group 58]
"""
import argparse, glob, hashlib, os, sys, tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import simplexgen as SG  # noqa: E402  (read-only; for `write` and the SMALL path)
import dpgen48 as D48    # noqa: E402  (read-only; module globals rebound in THIS process only)
import dpgen as DG       # noqa: E402
from rowbig import split_shape  # noqa: E402  (the linear family shape gate; Simplex/FamShape.lean)
import mpmath as mp      # noqa: E402

EPS_FLOOR = Fraction(26, 100000)
RECDEPTH = "set_option maxRecDepth 1000000\n"


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(SG.SMALL, "dpgen48.py"), os.path.join(SG.SMALL, "dpgen.py")):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def rehome(text, fam, row, d, k, is_sem):
    text = text.replace("import DPFam.%s" % fam, "import SimplexRow.Fam_%s" % fam)
    text = text.replace("import DPRow.%s" % row, "import SimplexRow.%s" % row)
    assert "import DPFam." not in text and "import DPRow." not in text, "unmapped import"
    i = text.find("\nnamespace ")
    assert i >= 0
    text = text[:i] + "\n" + RECDEPTH + text[i:]
    if is_sem:
        old = "(1 + epsDP %d %d) * T %d" % (d, k, d)
        assert text.count(old) == 2, "expected target_ge and dp_row in group form"
        text = text.replace(old, "(1 + AllD.epsDPfloor) * T %d" % d)
        assert text.count("norm_num [epsDP,") == 1
        text = text.replace("norm_num [epsDP,", "norm_num [AllD.epsDPfloor,")
        text = "import SausageLean.AllD.Statements\n" + text
    return ("-- Re-homed under SimplexRow by lean/cert-gen-simplex/rowfw.py (CONTENT-HASH %s); the body is "
            "dpgen48.py's%s.\n" % (content_hash(), ", stated against the uniform floor" if is_sem else "")) + text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("d", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--J", type=int, required=True)
    ap.add_argument("--step", type=int, required=True)
    ap.add_argument("--part", type=int, default=100)
    ap.add_argument("--group", type=int, default=58)
    a = ap.parse_args()
    d, k = a.d, a.k
    D48.PART, D48.GROUP = a.part, a.group
    print("# rowfw.py CONTENT-HASH %s  d=%d k=%d J=%d step=%d eps=%s (floor)  HELD: dpgen48 CHUNK=%d PART=%d GROUP=%d "
          "GROUP_FW=%d GRID_W=%d BAND_W=%d B_PAD=%d, dpgen P=%d ULP=%d NSUB=%d, L=2, FW ON, no simplex floor"
          % (content_hash(), d, k, a.J, a.step, EPS_FLOOR, D48.CHUNK, D48.PART, D48.GROUP, D48.GROUP_FW, D48.GRID_W,
             D48.BAND_W, D48.B_PAD, DG.P, DG.ULP, DG.NSUB))
    fam = D48.Family48(d, 2, a.J, a.step)
    r = fam.row(k, fw=True)
    tgt = (1 + mp.mpf(EPS_FLOOR.numerator) / EPS_FLOOR.denominator) * DG.T_d_hi(d)
    r["target"] = int(mp.ceil(tgt * DG.TWO_P)) + 1
    Pt, St = fam.dp(r)
    ok, why = DG.check_cert(fam, r, Pt, St)
    value = r["s"] + int(Pt[0][r["js"]]) - r["deltaHi"]
    T = float(DG.T_d(d))
    print("row d=%d k=%d J=%d step=%d n=%d bands: value %.6f T_d, target %.6f T_d, margin %+.5f T (TESTED 'value >= "
          "target = (1 + eps) T_d', CLEARS iff >= 0)" % (d, k, a.J, a.step, fam.n, value / DG.TWO_P / T,
                                                         r["target"] / DG.TWO_P / T, (value - r["target"]) / DG.TWO_P / T))
    if not ok:
        raise SystemExit("REFUSED d = %d k = %d: %s" % (d, k, why))
    bad, _ = DG.check_cert(fam, r, Pt, St, target=value + 1)
    good, _ = DG.check_cert(fam, r, Pt, St, target=value)
    assert (not bad) and good, "orientation gate did not fire"
    print("orientation gate: planted target value+1 FAILED as required; value itself PASSED")
    with tempfile.TemporaryDirectory() as tmp:
        D48.OUT = tmp
        D48.emit_family(fam)
        D48.emit_fam_sem(fam)
        _, nfw, nfg = D48.emit_fw(fam)
        name, _, ng = D48.emit_row(fam, r, Pt, St)
        D48.emit_row_sem(fam, r, name)
        out = []
        for src in sorted(glob.glob(os.path.join(tmp, "DPFam", "*.lean")) + glob.glob(os.path.join(tmp, "DPRow", "*.lean"))):
            base = os.path.basename(src)[:-5]
            mod = ("Fam_" + base) if "/DPFam/" in src else base
            with open(src) as f:
                text = rehome(f.read(), fam.name, name, d, k, base == name + "_sem")
            if mod == "Fam_%s_sem" % fam.name:
                text = split_shape(text)
            out.append(SG.write(os.path.join(SG.OUT, "SimplexRow", mod + ".lean"), text))
    for p in out:
        print("wrote", p)
    big = max(out, key=os.path.getsize)
    print("modules %d (fw piece groups %d, nfw %d, row groups %d); largest %d bytes: %s"
          % (len(out), nfg, nfw, ng, os.path.getsize(big), big))
    print("ROWFW-DONE %s" % name)


if __name__ == "__main__":
    main()
