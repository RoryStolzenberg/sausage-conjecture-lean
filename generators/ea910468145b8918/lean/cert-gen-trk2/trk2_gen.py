#!/usr/bin/env python3
"""trk2_gen.py -- lane leantrk2. The two kernel passes `near_part_nonneg_five_of_certs` needs and
the trkcert run (lean/cert-gen-trk/run/, FROZEN, read only) does not produce:

  sane <shard>      `leafSane L = true` for every G > 0 leaf of the shard (LeafCert.Holds's fifth
                    conjunct), one theorem per leaf, batched GROUP run files per output file:
                    run/sane/<shard>/<shard>_g<j>.lean
  cover <r> <R>     the leaf boxes cover `domainBox`, as `coverCheckL` (Trk/Cover.lean) in two
                    levels (`hcover_of_two_level`): parts (X_j, S_j) = the nodes of the checker's
                    own tree where |S_j| first drops to <= MAXPART; part files run/cover/p<j>.lean for j = r mod R,
                    and (r = 0) the top file run/cover/top.lean over the part boxes X_j.

Every literal (box, route, n, chunk sums) is copied as TEXT from the run's generated files
(trk2_parse.py), so the statements are about exactly the leaves the run kernel-checks. The cover
partition is computed by a Python mirror of `coverCheck` (same integer arithmetic, same
first-admissible split coordinate, no backtracking: `coverCheckNB`); before a cover file is written the mirror runs the
file's own check and the result is printed (MIRROR ok/FAIL) -- a test of completeness only, the
kernel is the check. Budget is by work (files, leaves), no wall clock (rule 5).
"""
import hashlib, os, re, sys
sys.setrecursionlimit(10000)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from trk2_parse import parse_file

RUN = os.path.join(HERE, "..", "cert-gen-trk", "run")
OUT = os.path.join(HERE, "run")
GROUP = 16          # run files per sane file
MAXPART = 1024      # leaves per cover part (a 1582-leaf part measured 3.7 GB RSS, 36 s)
FUEL = 64
P48 = 1 << 48
DOMAIN = ((P48, (1134 * P48 + 1000 - 1) // 1000),) + ((0, P48),) * 6   # Cover.lean's domainBox


def content_hash():
    h = hashlib.sha256()
    for f in ("trk2_gen.py", "trk2_parse.py", "trk2_glue.py"):
        h.update(open(os.path.join(HERE, f), "rb").read())
    return h.hexdigest()[:16]


def header(what, sources):
    return ("-- GENERATED-ARTIFACT (regenerate, do not edit) -- %s (lane leantrk2)\n"
            "-- generator: lean/cert-gen-trk2/trk2_gen.py  CONTENT-HASH sha256[:16] = %s "
            "(trk2_gen.py + trk2_parse.py + trk2_glue.py)\n-- sources: %s\n"
            % (what, content_hash(), sources))


def vkey(name):
    return [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", name)]


def run_files(shard):
    d = os.path.join(RUN, shard)
    return sorted((f for f in os.listdir(d) if f.endswith(".lean")), key=vkey)


def write_atomic(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    open(tmp, "w", encoding="utf-8").write(text)
    os.replace(tmp, path)


def lit_inline(L):
    return "(⟨%s, 1, %d, %s, [%s], [%s]⟩ : Sausage.Trk.LeafCert)" % (
        L["box"], L["n"], L["route"], ", ".join(L["Ss"]), ", ".join(L["Qs"]))


def sane_stmt(L):
    return "Sausage.Trk.leafSane %s = true" % lit_inline(L)


PRE = ("set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nopen Sausage.Cert.Trk\n"
       "namespace Sausage.Cert.Trk.Run\n")


def gen_sane(shard, only=None):
    files = run_files(shard)
    man = []
    for j in range(0, len(files), GROUP):
        if only is not None and j // GROUP != only:
            continue
        batch = files[j:j + GROUP]
        name = "%s_g%d" % (shard, j // GROUP)
        body, nleaf = [], 0
        for f in batch:
            for L in parse_file(os.path.join(RUN, shard, f)):
                if L["st"] != 1:
                    continue
                body.append("theorem %s_sane : %s := by decide +kernel" % (L["id"], sane_stmt(L)))
                man.append("%s %s %s" % (name, f[:-5], L["id"]))
                nleaf += 1
        text = (header("leafSane pass, %d G>0 leaves" % nleaf,
                       "lean/cert-gen-trk/run/%s/{%s}" % (shard, ",".join(b[:-5] for b in batch)))
                + "import SausageLean.Trk.LeafDef\n" + PRE + "\n".join(body)
                + "\nend Sausage.Cert.Trk.Run\n")
        write_atomic(os.path.join(OUT, "sane", shard, name + ".lean"), text)
    if only is not None:
        print("sane %s: group %d only, %d G>0 leaves (no manifest written)" % (shard, only, len(man)))
        return
    write_atomic(os.path.join(OUT, "sane", shard, shard + "_MANIFEST.txt"), "\n".join(man) + "\n")
    print("sane %s: %d run files -> %d files, %d G>0 leaves" %
          (shard, len(files), (len(files) + GROUP - 1) // GROUP, len(man)))


# ---- coverCheck mirror (Trk/Cover.lean), boxes as 7-tuples of (lo, hi) ----
def box_ints(text):
    v = [int(x) for x in re.findall(r"-?\d+", text)]
    assert len(v) == 14, text
    return tuple((v[2 * i], v[2 * i + 1]) for i in range(7))


def subset(X, L):
    return all(L[d][0] <= X[d][0] and X[d][1] <= L[d][1] for d in range(7))


def split(X, S, d):
    """The checker's split of S at coordinate d, or None where coverCheck returns false."""
    lo, hi = X[d]
    m = (lo + hi) // 2           # all coordinates are >= 0: floor = Lean's Int division
    if any(L[d][1] > m + 2 and L[d][0] < m - 2 for L in S):
        return None
    Sl = [L for L in S if L[d][1] <= m + 2]
    Sr = [L for L in S if m - 2 <= L[d][0]]
    if not Sl or not Sr:
        return None
    hs = max(L[d][1] for L in Sl); ls = min(L[d][0] for L in Sr)
    if not (ls <= hs and hs > lo and hi > hs and ls > lo and hi > ls):
        return None
    Xl = X[:d] + ((lo, hs),) + X[d + 1:]
    Xr = X[:d] + ((ls, hi),) + X[d + 1:]
    return Xl, Sl, Xr, Sr


def cover_check(fuel, X, S):
    """Mirror of `coverCheckNB`: the first admissible split, no backtracking."""
    if fuel == 0:
        return False
    if any(subset(X, L) for L in S):
        return True
    for d in range(7):
        sp = split(X, S, d)
        if sp:
            return cover_check(fuel - 1, sp[0], sp[1]) and cover_check(fuel - 1, sp[2], sp[3])
    return False


def partition(fuel, X, S, roots, parts):
    """Top-down along `coverCheckNB`'s own tree: emit (X, S) once |S| <= MAXPART (or X is inside a
    leaf); else split
    at the first coordinate with a valid split. Completeness of each emitted part and of the top
    level is then TESTED by cover_check, never assumed."""
    if fuel == 0:
        raise RuntimeError("partition: fuel exhausted")
    if len(S) <= MAXPART or any(subset(X, L) for L in S):
        parts.append((X, S)); return
    for d in range(7):
        sp = split(X, S, d)
        if sp:
            partition(fuel - 1, sp[0], sp[1], roots, parts)
            partition(fuel - 1, sp[2], sp[3], roots, parts)
            return
    raise RuntimeError("partition: no valid split at %s (|S| = %d)" % (X, len(S)))


def lean_box(B):
    return "⟨⟨%d, %d⟩, [%s]⟩" % (B[0][0], B[0][1], ", ".join("⟨%d, %d⟩" % I for I in B[1:]))


def gen_cover(r, R):
    texts, roots, order = {}, {}, []
    for k in range(8):
        sh = "s%d" % k
        for f in run_files(sh):
            for L in parse_file(os.path.join(RUN, sh, f)):
                B = box_ints(L["box"])
                if B in texts:
                    # a duplicated box is one box for coverage; keep the first occurrence
                    continue
                texts[B] = L["box"]; roots[B] = int(L["id"].split("_")[0][1:]); order.append(B)
    print("cover: %d distinct leaf boxes, %d roots" % (len(order), len(set(roots.values()))))
    parts = []
    partition(FUEL, DOMAIN, order, roots, parts)
    seen = sum(len(S) for _, S in parts)
    print("cover: %d parts, %d leaf slots (max part %d)" %
          (len(parts), seen, max(len(S) for _, S in parts)))
    src = "lean/cert-gen-trk/run/s0..s7 (all generated run files, box literals as text)"
    if r == 0:
        top = [X for X, _ in parts]
        ok = cover_check(FUEL, DOMAIN, top)
        print("cover top: MIRROR %s (%d part boxes)" % ("ok" if ok else "FAIL", len(top)))
        text = (header("cover pass, top level: the %d part boxes cover domainBox" % len(top), src)
                + "import SausageLean.Trk.CoverDef\n" + PRE
                + "theorem cover_top : Sausage.Trk.coverCheckL %d Sausage.Trk.domainBox [%s] = true"
                  " := by decide +kernel\n" % (FUEL, ", ".join(lean_box(X) for X in top))
                + "end Sausage.Cert.Trk.Run\n")
        write_atomic(os.path.join(OUT, "cover", "top.lean"), text)
        write_atomic(os.path.join(OUT, "cover", "PARTS.txt"), "".join(
            "p%d %s %d\n" % (j, lean_box(X), len(S)) for j, (X, S) in enumerate(parts)))
    nfail = 0
    for j, (X, S) in enumerate(parts):
        if j % R != r:
            continue
        ok = cover_check(FUEL, X, S)
        nfail += not ok
        print("cover p%d: MIRROR %s (%d leaves, root %s)" %
              (j, "ok" if ok else "FAIL", len(S), sorted({roots[L] for L in S})))
        text = (header("cover pass, part p%d: %d leaf boxes cover the part box" % (j, len(S)), src)
                + "import SausageLean.Trk.CoverDef\n" + PRE
                + "theorem cover_p%d : Sausage.Trk.coverCheckL %d %s [%s] = true := by decide +kernel\n"
                  % (j, FUEL, lean_box(X), ", ".join(texts[L] for L in S))
                + "end Sausage.Cert.Trk.Run\n")
        write_atomic(os.path.join(OUT, "cover", "p%d.lean" % j), text)
    print("cover row %d/%d: mirror failures %d" % (r, R, nfail))


def test_root(shard, root):
    """Test mode: one root's leaves against their bounding box (mirror + a Lean file under
    run/test/), to measure a part file's kernel cost before the rows are launched."""
    S, texts = [], {}
    for f in run_files(shard):
        for L in parse_file(os.path.join(RUN, shard, f)):
            if int(L["id"].split("_")[0][1:]) == root:
                B = box_ints(L["box"]); S.append(B); texts[B] = L["box"]
    X = tuple((min(B[d][0] for B in S), max(B[d][1] for B in S)) for d in range(7))
    ok = cover_check(FUEL, X, S)
    print("test root %d: %d leaves, MIRROR %s" % (root, len(S), "ok" if ok else "FAIL"))
    text = (header("cover TEST, root %d against its hull" % root, "lean/cert-gen-trk/run/" + shard)
            + "import SausageLean.Trk.CoverDef\n" + PRE
            + "theorem cover_root%d : Sausage.Trk.coverCheckL %d %s [%s] = true := by decide +kernel\n"
              % (root, FUEL, lean_box(X), ", ".join(texts[B] for B in S))
            + "end Sausage.Cert.Trk.Run\n")
    write_atomic(os.path.join(OUT, "test", "root%d.lean" % root), text)


if __name__ == "__main__":
    if sys.argv[1] == "sane":
        gen_sane(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else None)
    elif sys.argv[1] == "testroot":
        test_root(sys.argv[2], int(sys.argv[3]))
    elif sys.argv[1] == "cover":
        gen_cover(int(sys.argv[2]), int(sys.argv[3]))
    else:
        raise SystemExit("usage: trk2_gen.py sane <shard> | cover <r> <R>")
