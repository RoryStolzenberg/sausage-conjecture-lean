#!/usr/bin/env python3
r"""dispatch_v3.py -- emit `rows/DPRow/Dispatch.lean`, the d <= 7 DP rows assembled into
`lem:dp-bounds` (lane dpclean, 2026-10-13: version 3; dispatch_v2.py, lane dpdisp, and dispatch.py, lane
leansmall5, stay as they were; lean/plans/dpmid.md, section 10).

What changed from dispatch_v2.py, and why: a form (GROUP or FLOOR, below) with no row gets NO
definition and no theorem. Version 2 emitted `def mainClearedFloor (d k : ℕ) : Prop := False` and
`fiveClearedFloor := False` with theorems closed by `h.elim`: generator scaffolding that no proof can
take. `mainCleared` / `fiveCleared` is now the disjunction of the non-empty forms only (one form: that
form; none: `False`). cert-gen-simplex/dispatch_simplex_v3.py reads which forms this module defines.

What changed from dispatch.py to dispatch_v2.py, and why:

  * The module imports `SausageLean.AllD.DPSmallFloor` (the group-to-floor lemma
    `AllD.dp_floor_of_group`, moved there verbatim from `AllD/DPSmall.lean`), NOT `AllD/DPSmall.lean`,
    and RESTATES the two statements verbatim instead of `type_of% @…`. So `AllD/DPSmall.lean` can import
    this module (through `SimplexRow.Dispatch`) and replace its two `sorry`s by the proofs here,
    without an import cycle (the same design as dispatch_mid.py's `dp_bounds_mid_proof`).
  * SORRY-FREE forms. When every arity 6 <= k <= 11 of item (b) has a row, `dp_bounds_five_proof` is
    proved by `cover_five` (every arity is cleared, decided) and NO narrowed sorry is emitted. Item (a)
    is never complete here (its small-k pairs are SimplexRow rows), so this module emits only the
    cleared half of (a) (`mainCleared`, `dp_bounds_main_cleared`); the dispatch of `dp_bounds_main`,
    narrowed or sorry-free, is `SimplexRow.Dispatch` (cert-gen-simplex/dispatch_simplex_v2.py), which
    stacks both row families. If an arity of (b) is open, (b) keeps dispatch.py's narrowed sorry.

Each generated row module `DPRow.R_<fam>_K<k>_sem` proves `dp_row`, the row's instance of
`lem:dp-bounds` (a) (pairs of `dpPair`, kernel w_2, hole t(2)) or (b) (d = 5, 6 <= k <= 11,
kernel w_{L0(k)}), in one of two FORMS, read from the row's `dp_row` statement:

  GROUP: `(1 + epsDP d k) * T d <= ...`   -- the group value of tab:dp-bounds;
  FLOOR: `(1 + AllD.epsDPfloor) * T d <= ...` -- the uniform floor 2.6e-4 that lem:dp-bounds claims.

A row in neither form is REFUSED (the script raises). A GROUP row reaches the floor statements through
ONE monotonicity lemma, `AllD.dp_floor_of_group`, applied once per item, not per row. The module
imports the rows whose semantic module is built (`--all`: every row module present, built or not).
Deterministic; prints the cleared and open pairs and the form of each item.
"""
import argparse, glob, hashlib, os, re

# `dp_row`'s bound, in each accepted form (d, k, d) -- see the module docstring
FORMS = {
    "group": "(1 + epsDP %d %d) * T %d ≤",
    "floor": "(1 + AllD.epsDPfloor) * T %d ≤",
}


def row_form(path, d, k):
    """The form of the row's `dp_row` statement; raise on neither or both."""
    with open(path, encoding="utf-8") as f:
        src = f.read()
    i = src.find("theorem dp_row")
    if i < 0:
        raise SystemExit("REFUSED: no `theorem dp_row` in %s" % path)
    stmt = src[i:src.find(":= by", i)]
    hits = [t for t, pat in (("group", FORMS["group"] % (d, k, d)), ("floor", FORMS["floor"] % d))
            if pat in stmt]
    if len(hits) != 1:
        raise SystemExit("REFUSED: dp_row of %s is in %s of the accepted forms %s"
                         % (path, "none" if not hits else "both", sorted(FORMS)))
    return hits[0]

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS = os.path.join(HERE, "rows")
BUILD = os.path.join(HERE, "..", ".lake", "build", "lib", "lean", "DPRow")


def content_hash():
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def cleared_defs(name, args, call, forms, doc_all):
    """The cleared-set definitions: `def <name><Form>` for each NON-EMPTY form, and `def <name>`, the
    disjunction of those (the one form alone; `False` when every form is empty).
    `forms` = [(Form, docstring, body or None)]; `call` = the arguments applied, e.g. "d k"."""
    out, used = [], []
    for form, doc, body in forms:
        if body is None:
            continue
        out.append("/-- %s -/" % doc)
        out.append("def %s%s %s : Prop :=\n  %s\n" % (name, form, args, body))
        used.append("%s%s %s" % (name, form, call))
    out.append("/-- %s -/" % doc_all)
    out.append("def %s %s : Prop :=\n  %s\n" % (name, args, " ∨ ".join(used) if used else "False"))
    return out


def cases_body(g, f, g_term, f_term):
    """The proof of `dp_bounds_{main,five}_cleared` from `h : <set>Cleared ...`, by the non-empty forms."""
    if g and f:
        return "  rcases h with h | h\n  · exact %s\n  · exact %s\n" % (g_term, f_term)
    if g:
        return "  exact %s\n" % g_term
    if f:
        return "  exact %s\n" % f_term
    return "  exact h.elim\n"


def built(name):
    """The semantic olean exists and is newer than its source and its base row's source."""
    ol = os.path.join(BUILD, name + "_sem.olean")
    src = [os.path.join(ROWS, "DPRow", name + "_sem.lean"), os.path.join(ROWS, "DPRow", name + ".lean")]
    return os.path.exists(ol) and all(os.path.getmtime(ol) >= os.path.getmtime(s) for s in src)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true", help="import every row present, built or not")
    ap.add_argument("--out", default=os.path.join(ROWS, "DPRow", "Dispatch.lean"))
    args = ap.parse_args()
    rows = {}
    for p in sorted(glob.glob(os.path.join(ROWS, "DPRow", "R_*_sem.lean"))):
        name = os.path.basename(p)[:-len("_sem.lean")]
        m = re.match(r"R_D(\d)_J(\d+)_S(\d+)_L(\w+)_K(\d+)$", name)
        d, k = int(m.group(1)), int(m.group(5))
        if not (args.all or built(name)):
            continue
        five = d == 5 and 6 <= k <= 11
        key = ("five" if five else "main", d, k)
        # one row per pair: prefer the coarsest grid (first in sorted order is J1200 < J600
        # lexicographically, so sort by J numerically)
        J = int(m.group(2))
        if key not in rows or J < rows[key][1]:
            rows[key] = (name, J, row_form(p, d, k))
    main_pairs = sorted((d, k) for (t, d, k) in rows if t == "main")
    five_ks = sorted(k for (t, d, k) in rows if t == "five")
    form = lambda t, d, k: rows[(t, d, k)][2]
    main_g = [p for p in main_pairs if form("main", *p) == "group"]
    main_f = [p for p in main_pairs if form("main", *p) == "floor"]
    five_g = [k for k in five_ks if form("five", 5, k) == "group"]
    five_f = [k for k in five_ks if form("five", 5, k) == "floor"]
    allmain = [(5, k) for k in range(12, 36)] + [(d, k) for d in (6, 7) for k in range(5, 39)]
    open_main = [p for p in allmain if p not in main_pairs]
    open_five = [k for k in range(6, 12) if k not in five_ks]
    out = []
    out.append("import SausageLean.AllD.DPSmallFloor")
    for (t, d, k), (name, J, fm) in sorted(rows.items()):
        out.append("import DPRow.%s_sem" % name)
    out.append("")
    out.append("/-! Generated by lean/cert-gen-small/dispatch_v3.py (CONTENT-HASH %s): `lem:dp-bounds` at d <= 7"
               " assembled from the\nkernel-checked DP rows, against the uniform-floor statements"
               " `Sausage.AllD.dp_bounds_main` / `dp_bounds_five`.\n\n"
               "Cleared (a), rows in GROUP form: %s\nCleared (a), rows in FLOOR form: %s\n"
               "Cleared (b), d = 5 at L0(k), GROUP form: k = %s\nCleared (b), FLOOR form: k = %s\n"
               "NOT cleared here (a) (`SimplexRow.Dispatch` dispatches `dp_bounds_main`): %s\n"
               "OPEN (b), carried by `dp_bounds_five_open`: k = %s\n-/"
               % (content_hash(), main_g or "none", main_f or "none", five_g or "none", five_f or "none",
                  open_main or "none", open_five or "none"))
    out.append("")
    out.append("namespace Sausage.Small.DP.Dispatch\n\nopen Sausage\n")
    disj = lambda xs: " ∨ ".join(xs) if xs else "False"
    pairs = lambda ps: disj(["(d = %d ∧ k = %d)" % p for p in ps])
    out += cleared_defs("mainCleared", "(d k : ℕ)", "d k", [
        ("Group", "The `lem:dp-bounds` (a) pairs whose row is kernel-checked here against the group value.",
         pairs(main_g) if main_g else None),
        ("Floor", "The `lem:dp-bounds` (a) pairs whose row is kernel-checked here against the floor.",
         pairs(main_f) if main_f else None)],
        "The `lem:dp-bounds` (a) pairs whose row is kernel-checked in this module.")
    out += cleared_defs("fiveCleared", "(k : ℕ)", "k", [
        ("Group", "The `lem:dp-bounds` (b) arities (d = 5, at L0(k)) with a group-value row here.",
         disj(["k = %d" % k for k in five_g]) if five_g else None),
        ("Floor", "The `lem:dp-bounds` (b) arities (d = 5, at L0(k)) with a floor row here.",
         disj(["k = %d" % k for k in five_f]) if five_f else None)],
        "The `lem:dp-bounds` (b) arities (d = 5, at L0(k)) whose row is kernel-checked here.")
    # (a)
    head_a = ("{d k : ℕ} (h : %s d k) (Ecode : Finset (E d))\n"
              "    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)\n"
              "    (hζ : zeta Ecode ≤ tHole 2) :\n"
              "    (1 + %s) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by")
    for fm, ps, cl, eps in (("group", main_g, "mainClearedGroup", "epsDP d k"),
                            ("floor", main_f, "mainClearedFloor", "AllD.epsDPfloor")):
        if not ps:
            continue
        out.append("theorem dp_bounds_main_cleared_%s %s" % (fm, head_a % (cl, eps)))
        out.append("  rcases h with %s" % " | ".join(["⟨rfl, rfl⟩"] * len(ps)))
        for (d, k) in ps:
            out.append("  · exact Row.%s.dp_row Ecode hcard hE hsep hζ" % rows[("main", d, k)][0])
        out.append("")
    # the floor statement on a cleared pair: a group row through `AllD.dp_floor_of_group`, a floor row as is
    g_a = ("AllD.dp_floor_of_group (Or.inl hdk)\n"
           "      (dp_bounds_main_cleared_group h Ecode hcard hE hsep hζ)")
    f_a = "dp_bounds_main_cleared_floor h Ecode hcard hE hsep hζ"
    out.append("/-- Every cleared pair, against the floor: the group rows through the one monotonicity\n"
               "lemma `AllD.dp_floor_of_group`. -/")
    out.append("theorem dp_bounds_main_cleared {d k : ℕ} (hdk : dpPair d k) (h : mainCleared d k)\n"
               "    (Ecode : Finset (E d)) (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)\n"
               "    (hsep : Separated Ecode gamma0) (hζ : zeta Ecode ≤ tHole 2) :\n"
               "    (1 + AllD.epsDPfloor) * T d ≤ ∫ u, wKernel d 2 (alphaE Ecode (u : E d)) ∂(omega d) := by\n"
               + cases_body(main_g, main_f, g_a, f_a))
    # (b)
    head_b = ("{k : ℕ} (h : %s k) (Ecode : Finset (E 5))\n"
              "    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)\n"
              "    (hζ : zeta Ecode ≤ tHole (L0five k)) :\n"
              "    (1 + %s) * T 5 ≤ ∫ u, wKernel 5 (L0five k) (alphaE Ecode (u : E 5)) ∂(omega 5) := by")
    for fm, ks, cl, eps in (("group", five_g, "fiveClearedGroup", "epsDP 5 k"),
                            ("floor", five_f, "fiveClearedFloor", "AllD.epsDPfloor")):
        if not ks:
            continue
        out.append("theorem dp_bounds_five_cleared_%s %s" % (fm, head_b % (cl, eps)))
        out.append("  rcases h with %s" % " | ".join(["rfl"] * len(ks)))
        for k in ks:
            out.append("  · exact Row.%s.dp_row Ecode hcard hE hsep hζ" % rows[("five", 5, k)][0])
        out.append("")
    g_b = ("AllD.dp_floor_of_group (Or.inr ⟨rfl, hk, hk'⟩)\n"
           "      (dp_bounds_five_cleared_group h Ecode hcard hE hsep hζ)")
    f_b = "dp_bounds_five_cleared_floor h Ecode hcard hE hsep hζ"
    out.append("/-- Every cleared arity, against the floor: the group rows through the one monotonicity\n"
               "lemma `AllD.dp_floor_of_group`. -/")
    out.append("theorem dp_bounds_five_cleared {k : ℕ} (hk : 6 ≤ k) (hk' : k ≤ 11) (h : fiveCleared k)\n"
               "    (Ecode : Finset (E 5)) (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)\n"
               "    (hsep : Separated Ecode gamma0) (hζ : zeta Ecode ≤ tHole (L0five k)) :\n"
               "    (1 + AllD.epsDPfloor) * T 5 ≤ ∫ u, wKernel 5 (L0five k) (alphaE Ecode (u : E 5)) ∂(omega 5) := by\n"
               + cases_body(five_g, five_f, g_b, f_b))
    stmt_b = ("(Ecode : Finset (E 5))\n"
              "    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)\n"
              "    (hζ : zeta Ecode ≤ tHole (L0five k)) :\n"
              "    (1 + AllD.epsDPfloor) * T 5 ≤ ∫ u, wKernel 5 (L0five k) (alphaE Ecode (u : E 5)) ∂(omega 5) := by\n")
    proof_b = ("/-- **`lem:dp-bounds` (b)**, the statement of `Sausage.AllD.dp_bounds_five`. -/\n"
               "theorem dp_bounds_five_proof {k : ℕ} (hk : 6 ≤ k) (hk' : k ≤ 11) " + stmt_b)
    if not open_five:
        out.append("/-- Every arity `6 ≤ k ≤ 11` of `lem:dp-bounds` (b) is cleared here. -/")
        out.append("theorem cover_five : ∀ k < 12, 6 ≤ k → fiveCleared k := by\n"
                   "  unfold %s; decide\n"
                   % " ".join(["fiveCleared"] + ["fiveCleared" + f for f, ks in (("Group", five_g), ("Floor", five_f))
                                                 if ks]))
        out.append(proof_b +
                   "  exact dp_bounds_five_cleared hk hk' (cover_five k (by omega) hk) Ecode hcard hE hsep hζ\n")
    else:
        out.append("/-- **NARROWED sorry**: `lem:dp-bounds` (b) on the arities NOT cleared above. -/")
        out.append("theorem dp_bounds_five_open {k : ℕ} (hk : 6 ≤ k) (hk' : k ≤ 11) (hn : ¬ fiveCleared k)\n    "
                   + stmt_b + "  sorry\n")
        out.append(proof_b +
                   "  by_cases h : fiveCleared k\n"
                   "  · exact dp_bounds_five_cleared hk hk' h Ecode hcard hE hsep hζ\n"
                   "  · exact dp_bounds_five_open hk hk' h Ecode hcard hE hsep hζ\n")
    out.append("end Sausage.Small.DP.Dispatch\n")
    path, text = args.out, "\n".join(out)
    with open(path + ".tmp", "w") as f:
        f.write(text)
    os.replace(path + ".tmp", path)
    print("# dispatch_v3.py CONTENT-HASH %s" % content_hash())
    print("dispatch:", path, "sha256=%s" % hashlib.sha256(text.encode()).hexdigest())
    print("cleared (a):", len(main_pairs), "group", main_g, "floor", main_f)
    print("cleared (b): group", five_g, "floor", five_f)
    print("open (a):", len(open_main), open_main)
    print("open (b):", open_five)
    print("form (b):", "SORRY-FREE" if not open_five else "narrowed")
    print("form (a): cleared half only (dp_bounds_main is dispatched by SimplexRow.Dispatch)")


if __name__ == "__main__":
    main()
