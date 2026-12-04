#!/usr/bin/env python3
r"""dispatch_simplex_v3.py -- emit `rows/SimplexRow/Dispatch.lean`: `lem:dp-bounds` (a) at d <= 7
assembled from BOTH row families, the small-arity DP rows (`DPRow.*`, assembled by
lean/cert-gen-small/dispatch_v3.py into `DPRow.Dispatch`) and the rows of this tree (`SimplexRow.*`).
Lane dpclean, 2026-10-13: version 3; dispatch_simplex_v2.py (lane dpdisp) and dispatch_simplex.py (lane
leansimplex2) stay as they were.

What changed from dispatch_simplex_v2.py, and why:

  * A SimplexRow row's lower bound on the cap-union measure (the f_i of `lem:dp-sound`) is NOT always the
    regular-simplex floor of `lem:sub`: the (5, 12) row is dpgen48.py's DPRow body re-homed by rowfw.py,
    with the Theorem FW floor `eq:fw-pointwise`. Version 2 labelled every SimplexRow row a regular-simplex
    row. Each row's floor is now read from its semantic module (`floors_sub` or `RowLit.floors_of_fw`;
    anything else is REFUSED) and printed per pair in the module header.
  * A form (GROUP or FLOOR) with no row gets no definition and no theorem, here and in `DPRow.Dispatch`
    (dispatch_v3.py); `cover` unfolds exactly the definitions that exist.

What changed from dispatch_simplex.py to dispatch_simplex_v2.py, and why:

  * `dp_bounds_main_proof` RESTATES `Sausage.AllD.dp_bounds_main` verbatim instead of `type_of% @…`,
    and the module reaches the group-to-floor lemma through `DPRow.Dispatch`, which imports
    `AllD/DPSmallFloor.lean`, not `AllD/DPSmall.lean`. So `AllD/DPSmall.lean` can import this module
    and replace its `sorry` by the proof here without an import cycle.
  * SORRY-FREE form. When every pair of `dpPair` is cleared by one of the two families, the module
    proves `cover` (`dpPair d k -> mainCleared d k \/ simplexCleared d k`, decided) and emits NO
    narrowed sorry. Otherwise it keeps dispatch_simplex.py's narrowed sorry `dp_bounds_main_open`.
  * The form reader `row_form` and the content hash come from dispatch_v2.py (dispatch_v3.py in
    version 3).

The generated module IMPORTS `DPRow.Dispatch` and stacks on it:

  dp_bounds_main_simplex_group / _floor -- case analysis over the SimplexRow rows of each `dp_row`
                                           form (GROUP `(1 + epsDP d k) * T d <= ...` or FLOOR
                                           `(1 + AllD.epsDPfloor) * T d <= ...`; any other form is
                                           REFUSED by `row_form`);
  dp_bounds_main_simplex                -- the floor statement on every simplex-cleared pair;
  cover / dp_bounds_main_open           -- see above;
  dp_bounds_main_proof                  -- the statement of `Sausage.AllD.dp_bounds_main`: DPRow
                                           first, then SimplexRow.

A pair cleared by a DPRow row is not listed again here (DPRow wins the case split). The DPRow cleared
set is READ from the generated `DPRow/Dispatch.lean`, so regenerate this module after every
dispatch_v2.py run. A row counts when its semantic olean is newer than its sources (`--all`: every
SimplexRow row present; building this module then builds them). Of two rows of one pair, the smaller
`J` is taken, ties by name order. Deterministic; prints the cleared and open pairs and the form.

Usage: python3 -u dispatch_simplex_v2.py [--all]
"""
import argparse, glob, hashlib, importlib.util, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS = os.path.join(HERE, "rows")
BUILD = os.path.join(HERE, "..", ".lake", "build", "lib", "lean", "SimplexRow")
SMALL = os.path.join(HERE, "..", "cert-gen-small")
DPDISPATCH = os.path.join(SMALL, "rows", "DPRow", "Dispatch.lean")

# dispatch.py's form reader, imported read-only (one definition of GROUP / FLOOR for both dispatches)
_spec = importlib.util.spec_from_file_location("dpdispatch", os.path.join(SMALL, "dispatch_v3.py"))
_dp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_dp)
row_form = _dp.row_form


def content_hash():
    h = hashlib.sha256()
    for f in (os.path.abspath(__file__), os.path.join(SMALL, "dispatch_v3.py")):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def built(name):
    """The semantic olean exists and is newer than its source and the row's assembly source."""
    ol = os.path.join(BUILD, name + "_sem.olean")
    src = [os.path.join(ROWS, "SimplexRow", name + "_sem.lean"), os.path.join(ROWS, "SimplexRow", name + ".lean")]
    return os.path.exists(ol) and all(os.path.getmtime(ol) >= os.path.getmtime(s) for s in src)


def sem_namespace(path):
    """The namespace of a row's semantic module (`Sausage.Simplex.Row.<row>` for simplexgen/rowbig rows,
    `Sausage.Small.DP.Row.<row>` for the dpgen48 rows re-homed by rowfw.py); exactly one is required."""
    with open(path, encoding="utf-8") as f:
        ns = re.findall(r"^namespace (\S+)$", f.read(), re.M)
    if len(ns) != 1:
        raise SystemExit("REFUSED: %s opens %d namespaces" % (path, len(ns)))
    return ns[0]


def dprow_cleared(path=DPDISPATCH):
    """The (a) pairs DPRow.Dispatch clears, read from its generated `def mainCleared{Group,Floor}`, and
    the names of those definitions that exist (dispatch_v3.py omits an empty form)."""
    if not os.path.exists(path):
        raise SystemExit("REFUSED: %s absent; run cert-gen-small/dispatch_v3.py first" % path)
    with open(path, encoding="utf-8") as f:
        src = f.read()
    out, defs = set(), []
    for which in ("Group", "Floor"):
        m = re.search(r"def mainCleared%s \(d k : ℕ\) : Prop :=\n  (.*)\n" % which, src)
        if not m:
            continue
        defs.append("mainCleared" + which)
        body = m.group(1).strip()
        if body == "False":
            continue
        ps = re.findall(r"\(d = (\d+) ∧ k = (\d+)\)", body)
        if " ∨ ".join("(d = %s ∧ k = %s)" % p for p in ps) != body:
            raise SystemExit("REFUSED: unparsed mainCleared%s body in %s" % (which, path))
        out |= {(int(a), int(b)) for a, b in ps}
    if not defs:
        raise SystemExit("REFUSED: neither `def mainClearedGroup` nor `def mainClearedFloor` in %s" % path)
    return out, defs


def floor_kind(path):
    """The lower bound f_i a row's semantic module feeds `lem:dp-sound`: `floors_sub` (the regular-simplex
    floor of `lem:sub`) or `RowLit.floors_of_fw` (the Theorem FW floor `eq:fw-pointwise`); exactly one."""
    with open(path, encoding="utf-8") as f:
        src = f.read()
    hits = [k for k, pat in (("SUB", "  floors_sub F famCheck_ok"), ("FW", "  RowLit.floors_of_fw famCheck_ok"))
            if pat in src]
    if len(hits) != 1:
        raise SystemExit("REFUSED: %s uses %s of the two floors" % (path, "neither" if not hits else "both"))
    return hits[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true", help="import every SimplexRow row present, built or not")
    ap.add_argument("--out", default=os.path.join(ROWS, "SimplexRow", "Dispatch.lean"))
    ap.add_argument("--dprow", default=DPDISPATCH, help="the generated DPRow/Dispatch.lean to read")
    args = ap.parse_args()
    dp_done, dp_defs = dprow_cleared(args.dprow)
    rows = {}
    for p in sorted(glob.glob(os.path.join(ROWS, "SimplexRow", "R_*_sem.lean"))):
        name = os.path.basename(p)[:-len("_sem.lean")]
        m = re.match(r"R_D(\d)_J(\d+)_S(\d+)_L(\w+)_K(\d+)$", name)
        if not m:
            raise SystemExit("REFUSED: unexpected row name %s" % name)
        d, J, k = int(m.group(1)), int(m.group(2)), int(m.group(5))
        if m.group(4) != "2p00":
            raise SystemExit("REFUSED: %s is not an item (a) row (L = 2)" % name)
        if (d, k) in dp_done or not (args.all or built(name)):
            continue
        if (d, k) not in rows or J < rows[(d, k)][1]:
            rows[(d, k)] = (name, J, row_form(p, d, k), sem_namespace(p), floor_kind(p))
    text, open_main = render(rows, dp_done, dp_defs)
    path = args.out
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        f.write(text)
    os.replace(tmp, path)
    print("# dispatch_simplex_v3.py CONTENT-HASH %s" % content_hash())
    print("dispatch:", path, "sha256=%s" % hashlib.sha256(text.encode()).hexdigest())
    print("floor per SimplexRow row:", ", ".join("(%d, %d) %s" % (p + (v[4],)) for p, v in sorted(rows.items())))
    print("cleared by DPRow.Dispatch:", len(dp_done), sorted(dp_done))
    print("cleared here: group", sorted(p for p, v in rows.items() if v[2] == "group"),
          "floor", sorted(p for p, v in rows.items() if v[2] == "floor"))
    print("open (a):", len(open_main), open_main)
    print("form:", "SORRY-FREE" if not open_main else "narrowed")


FLOOR_TEXT = {"SUB": "regular-simplex floor of `lem:sub`", "FW": "Theorem FW floor `eq:fw-pointwise`"}


def render(rows, dp_done, dp_defs):
    """The module text and the open (a) pairs, for `rows` = {(d, k): (row name, J, form, namespace, floor)}
    and the cleared-set definitions `dp_defs` that `DPRow.Dispatch` defines."""
    group = sorted(p for p, v in rows.items() if v[2] == "group")
    floor = sorted(p for p, v in rows.items() if v[2] == "floor")
    allmain = [(5, k) for k in range(12, 36)] + [(d, k) for d in (6, 7) for k in range(5, 39)]
    open_main = [p for p in allmain if p not in dp_done and p not in rows]
    lab = lambda ps: ", ".join("(%d, %d) %s" % (d, k, FLOOR_TEXT[rows[(d, k)][4]]) for d, k in ps) or "none"
    out = ["import DPRow.Dispatch"]
    for (d, k), v in sorted(rows.items()):
        out.append("import SimplexRow.%s_sem" % v[0])
    out.append("")
    out.append("/-! Generated by lean/cert-gen-simplex/dispatch_simplex_v3.py (CONTENT-HASH %s): `lem:dp-bounds` (a)"
               " at d <= 7 from the\nDPRow rows (`DPRow.Dispatch`) and the SimplexRow rows, against"
               " `Sausage.AllD.dp_bounds_main` (uniform floor 2.6e-4).\nA SimplexRow row's lower bound f_i of"
               " `lem:dp-sound` is the regular-simplex floor of `lem:sub`, or the Theorem FW floor\n"
               "`eq:fw-pointwise` for a row re-homed from the DPRow family; it is named per pair below.\n\n"
               "Cleared by DPRow.Dispatch (read from its generated module): %s\n"
               "Cleared here, rows stated against the group value of tab:dp-bounds: %s\n"
               "Cleared here, rows stated against the uniform floor 2.6e-4: %s\n"
               "OPEN (a): %s\n-/"
               % (content_hash(), sorted(dp_done) or "none", lab(group), lab(floor), open_main or "none"))
    out.append("")
    out.append("namespace Sausage.Simplex.Dispatch\n\nopen Sausage\n")
    disj = lambda xs: " ∨ ".join(xs) if xs else "False"
    pairs = lambda ps: disj(["(d = %d ∧ k = %d)" % p for p in ps])
    used = []
    for form, ps, doc in (("Group", group, "with a SimplexRow row stated against the group value of `tab:dp-bounds`"),
                          ("Floor", floor, "with a SimplexRow row stated against the uniform floor `2.6e-4`")):
        if ps:
            out.append("/-- The `lem:dp-bounds` (a) pairs %s. -/" % doc)
            out.append("def simplexCleared%s (d k : ℕ) : Prop :=\n  %s\n" % (form, pairs(ps)))
            used.append("simplexCleared" + form)
    out.append("/-- The `lem:dp-bounds` (a) pairs whose SimplexRow row is kernel-checked in this module. -/")
    out.append("def simplexCleared (d k : ℕ) : Prop :=\n  %s\n" % (" ∨ ".join(u + " d k" for u in used) or "False"))
    head = ("{d k : ℕ} (h : %s d k) (Ecode : Finset (E d))\n"
            "    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)\n"
            "    (hζ : zeta Ecode ≤ tHole 2) :\n"
            "    (1 + %s) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by")
    for fm, ps, cl, eps in (("group", group, "simplexClearedGroup", "epsDP d k"),
                            ("floor", floor, "simplexClearedFloor", "AllD.epsDPfloor")):
        if not ps:
            continue
        out.append("theorem dp_bounds_main_simplex_%s %s" % (fm, head % (cl, eps)))
        out.append("  rcases h with %s" % " | ".join(["⟨rfl, rfl⟩"] * len(ps)))
        for (d, k) in ps:
            out.append("  · exact %s.dp_row Ecode hcard hE hsep hζ" % rows[(d, k)][3])
        out.append("")
    sig = ("{d k : ℕ} (hdk : dpPair d k) %s\n"
           "    (Ecode : Finset (E d)) (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)\n"
           "    (hsep : Separated Ecode gamma0) (hζ : zeta Ecode ≤ tHole 2) :\n"
           "    (1 + AllD.epsDPfloor) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by\n")
    g_t = ("AllD.dp_floor_of_group (Or.inl hdk)\n"
           "      (dp_bounds_main_simplex_group h Ecode hcard hE hsep hζ)")
    f_t = "dp_bounds_main_simplex_floor h Ecode hcard hE hsep hζ"
    out.append("/-- Every simplex-cleared pair, against the floor: the group rows through the one monotonicity\n"
               "lemma `AllD.dp_floor_of_group`. -/")
    out.append("theorem dp_bounds_main_simplex " + sig % "(h : simplexCleared d k)" + _dp.cases_body(group, floor, g_t, f_t))
    proof = ("/-- **`lem:dp-bounds` (a) on `𝒫 ∩ {d ≤ 7}`**, the statement of `Sausage.AllD.dp_bounds_main`. -/\n"
             "theorem dp_bounds_main_proof " + (sig % "").replace("dpPair d k) \n", "dpPair d k)\n"))
    if not open_main:
        unfolds = (["dpPair", "Small.DP.Dispatch.mainCleared"] + ["Small.DP.Dispatch." + x for x in dp_defs] +
                   ["simplexCleared"] + used)
        line, lines = "  unfold", []
        for u in unfolds:
            if len(line) + 1 + len(u) > 100:
                lines.append(line)
                line = "   "
            line += " " + u
        lines.append(line)
        # The `Decidable` instance of a ~90-fold `Or` exceeds the default `synthInstance.maxSize`
        # ("failed to synthesize Decidable", measured on the 92 cleared pairs), so it is raised here.
        out.append("set_option synthInstance.maxSize 1000000 in\n"
                   "set_option synthInstance.maxHeartbeats 0 in\n"
                   "/-- Every pair of `dpPair` is cleared by a DPRow row or a SimplexRow row. -/\n"
                   "theorem cover : ∀ d < 8, ∀ k < 39, dpPair d k →\n"
                   "    Small.DP.Dispatch.mainCleared d k ∨ simplexCleared d k := by\n"
                   + "\n".join(lines) + "\n  decide\n")
        out.append(proof +
                   "  have hd : d < 8 := by unfold dpPair at hdk; omega\n"
                   "  have hk : k < 39 := by unfold dpPair at hdk; omega\n"
                   "  rcases cover d hd k hk hdk with h | h\n"
                   "  · exact Small.DP.Dispatch.dp_bounds_main_cleared hdk h Ecode hcard hE hsep hζ\n"
                   "  · exact dp_bounds_main_simplex hdk h Ecode hcard hE hsep hζ\n")
    else:
        out.append("/-- **NARROWED sorry**: `lem:dp-bounds` (a) on the pairs cleared by NEITHER dispatch. -/")
        out.append("theorem dp_bounds_main_open " +
                   sig % "(hn : ¬ Small.DP.Dispatch.mainCleared d k)\n    (hs : ¬ simplexCleared d k)" +
                   "  sorry\n")
        out.append(proof +
                   "  by_cases h : Small.DP.Dispatch.mainCleared d k\n"
                   "  · exact Small.DP.Dispatch.dp_bounds_main_cleared hdk h Ecode hcard hE hsep hζ\n"
                   "  by_cases hs : simplexCleared d k\n"
                   "  · exact dp_bounds_main_simplex hdk hs Ecode hcard hE hsep hζ\n"
                   "  · exact dp_bounds_main_open hdk h hs Ecode hcard hE hsep hζ\n")
    out.append("end Sausage.Simplex.Dispatch\n")
    return "\n".join(out), open_main


if __name__ == "__main__":
    main()
