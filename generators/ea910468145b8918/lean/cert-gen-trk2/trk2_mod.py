#!/usr/bin/env python3
"""trk2_mod.py -- lane leantrk2. MODULE MODE of the trkcert assembly: generated Lean modules whose
.oleans make `near_part_nonneg_five` hypothesis-free (lib `TrkPass`, srcDir cert-gen-trk2/mod).

  glue <shard> <file>   mod/glue/<shard>/<file>.lean = module glue.<shard>.<file>: imports the run
                        module <shard>.<file>; per leaf `<id>_leaf : LeafCert`, `<id>_sane`
                        (`leafSane`, by decide +kernel), `<id>_holds` (LeafCert.Holds from the run's
                        own theorems, by name); `<file>_leaves` and `<file>_holds : ∀ L ∈ …, Holds`.
  parts <shard>         mod/cover/<shard>/p<j>.lean = module cover.<shard>.p<j>: for each root of
                        the shard, the root's leaves are split along `coverCheckNB`'s own tree from
                        the root's hull into nodes of <= MAXPART leaves; a part is (X = node box,
                        l = the leaves of ALL run files holding a leaf of that root), and proves
                        `PartOK X l` (every leaf of l holds; `coverCheckL 64 X` of l's boxes inside X).
  top                   mod/cover/Top.lean = module cover.Top: `parts`, `parts_ok`, `cover_top`
                        (the part boxes cover domainBox) and the hypothesis-free theorem.

Every literal comes from the run's generated files as TEXT (trk2_parse.py). Before a parts/top
file is written the Python mirror of coverCheckNB runs the very check the file states (MIRROR
ok/FAIL, printed) -- completeness is tested, the kernel is the check. Work-budgeted, no wall clock.
"""
import hashlib, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from trk2_parse import parse_file
import trk2_gen as G

OUT = os.path.join(HERE, "mod")
MAXPART = 1024
FUEL = 64
PRE = ("set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen Sausage.Cert.Trk\n"
       "namespace Sausage.Cert.Trk.Run\n")


def content_hash():
    h = hashlib.sha256()
    for f in ("trk2_mod.py", "trk2_gen.py", "trk2_parse.py", "trk2_glue.py"):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def header(what, sources):
    return ("-- GENERATED-ARTIFACT (regenerate, do not edit) -- %s (lane leantrk2)\n"
            "-- generator: lean/cert-gen-trk2/trk2_mod.py  CONTENT-HASH sha256[:16] = %s "
            "(trk2_mod.py + trk2_gen.py + trk2_parse.py + trk2_glue.py)\n-- sources: %s\n"
            % (what, content_hash(), sources))


def fname(f):
    return f[:-5] if f.endswith(".lean") else f


def forall_lt(names):
    """Term for `∀ i < k, P i` from proofs of P 0 .. P (k-1) (HoldsDef.forall_lt_succ)."""
    t = "Sausage.Trk.forall_lt_zero"
    for nm in names:
        t = "(Sausage.Trk.forall_lt_succ %s %s)" % (t, nm)
    return t


def gen_glue(shard, f):
    f = fname(f)
    leaves = parse_file(os.path.join(G.RUN, shard, f + ".lean"))
    body = []
    for L in leaves:
        lid = L["id"]
        if L["st"] == 3:
            body.append("noncomputable def %s_gbox : Box := %s" % (lid, L["box"]))
            body.append("noncomputable def %s_leaf : Sausage.Trk.LeafCert := ⟨%s_gbox, 3, 0, false, [], []⟩" % (lid, lid))
            body.append("theorem %s_holds : Sausage.Trk.LeafCert.Holds %s_leaf := Or.inl ⟨rfl, %s_gram⟩"
                        % (lid, lid, lid))
            continue
        n = L["n"]; k = (n ** 3 + 127) // 128
        nsel = {4: "Or.inl rfl", 8: "Or.inr (Or.inl rfl)", 16: "Or.inr (Or.inr rfl)"}[n]
        body.append("noncomputable def %s_leaf : Sausage.Trk.LeafCert := ⟨%s_box, 1, %d, %s, [%s], [%s]⟩"
                    % (lid, lid, n, L["route"], ", ".join(L["Ss"]), ", ".join(L["Qs"])))
        body.append("theorem %s_sane : Sausage.Trk.leafSane %s_leaf = true := by decide +kernel" % (lid, lid))
        body.append("theorem %s_holds : Sausage.Trk.LeafCert.Holds %s_leaf :=\n  Or.inr ⟨rfl, %s, rfl, rfl, %s_sane,\n    %s,\n    %s_final⟩"
                    % (lid, lid, nsel, lid, forall_lt(["%s_c%d" % (lid, c) for c in range(k)]), lid))
    ids = [L["id"] for L in leaves]
    body.append("noncomputable def %s_leaves : List Sausage.Trk.LeafCert := [%s]" % (f, ", ".join(i + "_leaf" for i in ids)))
    t = "Sausage.Trk.holds_nil"
    for i in reversed(ids):
        t = "(Sausage.Trk.holds_cons %s_holds %s)" % (i, t)
    body.append("theorem %s_holds : ∀ L ∈ %s_leaves, Sausage.Trk.LeafCert.Holds L :=\n  %s" % (f, f, t))
    text = (header("glue for run file %s/%s: %d leaves" % (shard, f, len(ids)),
                   "lean/cert-gen-trk/run/%s/%s.lean" % (shard, f))
            + "import %s.%s\nimport SausageLean.Trk.HoldsDef\n" % (shard, f) + PRE
            + "\n".join(body) + "\nend Sausage.Cert.Trk.Run\n")
    G.write_atomic(os.path.join(OUT, "glue", shard, f + ".lean"), text)
    print("glue %s/%s: %d leaves" % (shard, f, len(ids)))


def shard_leaves(shard):
    """[(file, [(box ints, box text, root)])] in run order."""
    out = []
    for f in G.run_files(shard):
        rows = []
        for L in parse_file(os.path.join(G.RUN, shard, f)):
            rows.append((G.box_ints(L["box"]), int(L["id"].split("_")[0][1:])))
        out.append((fname(f), rows))
    return out


def split_tree(fuel, X, S, parts):
    """`coverCheckNB`'s own tree from X; emit nodes with |S| <= MAXPART (or X inside a leaf)."""
    if fuel == 0:
        raise RuntimeError("split_tree: fuel exhausted")
    if len(S) <= MAXPART or any(G.subset(X, L) for L in S):
        parts.append(X); return
    for d in range(7):
        sp = G.split(X, S, d)
        if sp:
            split_tree(fuel - 1, sp[0], sp[1], parts); split_tree(fuel - 1, sp[2], sp[3], parts); return
    raise RuntimeError("split_tree: no admissible split (|S| = %d)" % len(S))


def shard_parts(shard):
    """[(part name, X, [files])] for the shard, with the mirror run on each part's exact check."""
    files = shard_leaves(shard)
    roots = sorted({r for _, rows in files for _, r in rows})
    out, nfail = [], 0
    for r in roots:
        rfiles = [f for f, rows in files if any(rr == r for _, rr in rows)]
        mine = [B for _, rows in files for B, rr in rows if rr == r]
        allb = [B for f, rows in files if f in rfiles for B, _ in rows]
        X0 = tuple((min(B[d][0] for B in mine), max(B[d][1] for B in mine)) for d in range(7))
        xs = []
        split_tree(FUEL, X0, mine, xs)
        for X in xs:
            S = [B for B in allb if G.subset(B, X)]
            ok = G.cover_check(FUEL, X, S)
            nfail += not ok
            out.append(("p%d" % len(out), X, rfiles, ok, len(S), r))
    return out, nfail


def gen_parts(shard):
    parts, nfail = shard_parts(shard)
    lines = []
    for name, X, rfiles, ok, nS, r in parts:
        print("parts %s %s: root %d, %d run files, %d boxes inside X, MIRROR %s"
              % (shard, name, r, len(rfiles), nS, "ok" if ok else "FAIL"))
        # right-nested, matching the holds_append chain (`++` is left-associative in Lean)
        app = "%s_leaves" % rfiles[-1]
        for f in reversed(rfiles[:-1]):
            app = "%s_leaves ++ (%s)" % (f, app)
        holds = "%s_holds" % rfiles[-1]
        for f in reversed(rfiles[:-1]):
            holds = "(Sausage.Trk.holds_append %s_holds %s)" % (f, holds)
        text = (header("cover part %s/%s: root %d, %d boxes inside the part box" % (shard, name, r, nS),
                       "the glue modules of lean/cert-gen-trk/run/%s/{%s}" % (shard, ",".join(rfiles)))
                + "".join("import glue.%s.%s\n" % (shard, f) for f in rfiles)
                + "import SausageLean.Trk.PartDef\n" + PRE
                + "noncomputable def %s_%s_box : Box := %s\n" % (shard, name, G.lean_box(X))
                + "noncomputable def %s_%s_leaves : List Sausage.Trk.LeafCert := %s\n" % (shard, name, app)
                + "theorem %s_%s_ok : Sausage.Trk.PartOK %s_%s_box %s_%s_leaves :=\n  ⟨%s, by decide +kernel⟩\n"
                  % (shard, name, shard, name, shard, name, holds)
                + "end Sausage.Cert.Trk.Run\n")
        G.write_atomic(os.path.join(OUT, "cover", shard, name + ".lean"), text)
        lines.append("%s %s %s %d %d %s\n" % (shard, name, G.lean_box(X), r, nS, "ok" if ok else "FAIL"))
    G.write_atomic(os.path.join(OUT, "cover", shard, "PARTS.txt"), "".join(lines))
    print("parts %s: %d parts, mirror failures %d" % (shard, len(parts), nfail))


def gen_top():
    allp = []
    for k in range(8):
        for ln in open(os.path.join(OUT, "cover", "s%d" % k, "PARTS.txt"), encoding="utf-8"):
            sh, name = ln.split()[:2]
            allp.append((sh, name, ln))
    Xs = [G.box_ints(ln[ln.index("⟨"):ln.rindex("⟩") + 1]) for _, _, ln in allp]
    ok = G.cover_check(FUEL, G.DOMAIN, Xs)
    print("top: %d part boxes, MIRROR %s" % (len(Xs), "ok" if ok else "FAIL"))
    pl = ", ".join("(%s_%s_box, %s_%s_leaves)" % (s, n, s, n) for s, n, _ in allp)
    chain = "Sausage.Trk.parts_nil"
    for s, n, _ in reversed(allp):
        chain = "(Sausage.Trk.parts_cons %s_%s_ok %s)" % (s, n, chain)
    text = (header("cover top + the hypothesis-free Lemma 5.5 (d = 5): %d parts" % len(allp),
                   "the cover part modules of all 8 shards")
            + "".join("import cover.%s.%s\n" % (s, n) for s, n, _ in allp)
            + "import SausageLean.Trk.Main\n" + PRE
            + "noncomputable def parts : List (Box × List Sausage.Trk.LeafCert) := [%s]\n" % pl
            + "theorem parts_ok : ∀ p ∈ parts, Sausage.Trk.PartOK p.1 p.2 :=\n  %s\n" % chain
            + "theorem cover_top : Sausage.Trk.coverCheckL %d Sausage.Trk.domainBox (parts.map Prod.fst) = true"
              " := by decide +kernel\n" % FUEL
            + "end Sausage.Cert.Trk.Run\n\nnamespace Sausage.Trk\nopen Sausage.Cert.Trk.Run in\n"
            + "/-- **Lemma 5.5 (`d = 5`), no hypotheses**: `near_part_nonneg_five_of_certs` on the run's leaves. -/\n"
            + "theorem near_part_nonneg_five_proof {C : Finset (E 5)} (hC : IsPacking C) {c : E 5} (hc : c ∈ C)\n"
            + "    {b : E 5} (hb : b ∈ claimants C c) : 0 ≤ nearIntegral 5 C c b :=\n"
            + "  near_part_nonneg_five_of_certs _ (hcover_of_parts cover_top parts_ok) (hall_of_parts parts_ok) hC hc hb\n"
            + "\n/-- info: 'Sausage.Trk.near_part_nonneg_five_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
            + "#guard_msgs in\n#print axioms near_part_nonneg_five_proof\n\nend Sausage.Trk\n")
    G.write_atomic(os.path.join(OUT, "cover", "Top.lean"), text)


def gen_top_partial(shard):
    """Measurement module for the top's memory: imports ONE shard's parts + Trk.Main and lists them
    (cover.TopPart_<shard>); and cover.TopBase, importing only Trk.Main (the baseline)."""
    allp = [ln.split()[:2] for ln in open(os.path.join(OUT, "cover", shard, "PARTS.txt"), encoding="utf-8")]
    chain = "Sausage.Trk.parts_nil"
    for s, n in reversed(allp):
        chain = "(Sausage.Trk.parts_cons %s_%s_ok %s)" % (s, n, chain)
    pl = ", ".join("(%s_%s_box, %s_%s_leaves)" % (s, n, s, n) for s, n in allp)
    text = (header("MEASUREMENT: the top's memory on one shard (%s, %d parts)" % (shard, len(allp)),
                   "the cover part modules of %s" % shard)
            + "".join("import cover.%s.%s\n" % (s, n) for s, n in allp)
            + "import SausageLean.Trk.Main\n" + PRE
            + "noncomputable def parts_%s : List (Box × List Sausage.Trk.LeafCert) := [%s]\n" % (shard, pl)
            + "theorem parts_ok_%s : ∀ p ∈ parts_%s, Sausage.Trk.PartOK p.1 p.2 :=\n  %s\n" % (shard, shard, chain)
            + "end Sausage.Cert.Trk.Run\n")
    G.write_atomic(os.path.join(OUT, "cover", "TopPart_%s.lean" % shard), text)
    G.write_atomic(os.path.join(OUT, "cover", "TopBase.lean"),
                   header("MEASUREMENT: baseline, Trk.Main only", "-") + "import SausageLean.Trk.Main\n")


if __name__ == "__main__":
    if sys.argv[1] == "glue":
        gen_glue(sys.argv[2], sys.argv[3])
    elif sys.argv[1] == "parts":
        gen_parts(sys.argv[2])
    elif sys.argv[1] == "top":
        gen_top()
    elif sys.argv[1] == "toppartial":
        gen_top_partial(sys.argv[2])
    else:
        raise SystemExit("usage: trk2_mod.py glue <shard> <file> | parts <shard> | top")
