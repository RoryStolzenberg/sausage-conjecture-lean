#!/usr/bin/env python3
"""STATUS: LIVE -- lane gamfl, 2026-10-15.  Replays levels 0..9 of the S.8 manifest builds and
logs the MARGIN of every box that a manifest build CLEARED (the build drops cleared boxes and
prints no slack: chain/gamflq_READ.md sec 4, sec 7).

For each cell the engine is the version that wrote (or reproduces) the committed manifest,
extracted from git into scratch and imported from there (never edited):
  (5,5), (6,4), (7,4): pointfix2_pltree.py at commit 48323852a (CONTENT-HASH a074f5833c61ccd6, the
      manifests' own header hash), capped roots at 59, 58, 54 degrees;
  (5,4): pointfix3_pltree.py at commit 7eb1a3504 (CONTENT-HASH e38d5205c249f619; the manifest's
      header hash 42589e4c36a4fb06 is not in git), cell root (some pair <= 60 deg).
The engine's own _replay is re-executed from its source with three logging hooks at its three
clearing branches and one at its emptiness filter; nothing else changes.  OBJECT IDENTITY: the
replayed depth-9 live set, sorted by the engine's canon_key, must equal the committed manifest's
rows bit for bit (%.17g), else the cell is reported DIFFER and its minima are not used.

Margins logged per cleared box, in the units the engines compare (absolute I units, T-relative
printed beside): credit-free  val - (T_hi - 1);  U-prime  theta_lo - theta_A;  pointed
val - (1 - theta_lo)(T_hi - 1).  Budget by work: four cells, depth 9.  Output: stdout (redirect
to chain/gamfl_mbreplay.txt), generator content hash on line 1 (rule 15).

usage: gamfl_mbreplay.py CELL ...   with CELL in d5m5 d5m4 d6m4 d7m4"""
import hashlib
import importlib
import inspect
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CELLS = {"d5m5": (5, 5, 59.0, "mb_48323852", "pointfix2_pltree", "pointfix2_manifest_d5m5_L200_k9.txt"),
         "d6m4": (6, 4, 58.0, "mb_48323852", "pointfix2_pltree", "pointfix2_manifest_d6m4_L200_k9.txt"),
         "d7m4": (7, 4, 54.0, "mb_48323852", "pointfix2_pltree", "pointfix2_manifest_d7m4_L200_k9.txt"),
         "d5m4": (5, 4, None, "mb_7eb1a3504", "pointfix3_pltree", "pointfix3_manifest_d5m4_L200_k9.txt")}
HOOKS = [("            if val >= Tm1:\n                continue\n",
          "            if val >= Tm1:\n                _GLOG.append(('cf', depth, val - Tm1, bx))\n"
          "                continue\n"),
         ("            if theta_A is not None and th >= theta_A:\n                continue\n",
          "            if theta_A is not None and th >= theta_A:\n"
          "                _GLOG.append(('up', depth, th - theta_A, bx))\n                continue\n"),
         ("            if val >= (1.0 - th) * Tm1:\n                continue\n",
          "            if val >= (1.0 - th) * Tm1:\n"
          "                _GLOG.append(('pt', depth, val - (1.0 - th) * Tm1, bx))\n                continue\n"),
         ("            live = [b for b in live if not box_empty(m, b[0], b[1])[0]]\n",
          "            _n0 = len(live)\n"
          "            live = [b for b in live if not box_empty(m, b[0], b[1])[0]]\n"
          "            _GLOG.append(('empty', depth, _n0 - len(live), None))\n")]


def dirhash(d):
    h = hashlib.sha256()
    for x in sorted(os.listdir(d)):
        if x.endswith(".py"):
            h.update(open(os.path.join(d, x), "rb").read())
    return h.hexdigest()[:16]


def chash():
    return hashlib.sha256(open(__file__, "rb").read()).hexdigest()[:16]


def manifest_rows(path):
    rows = []
    for ln in open(os.path.join(HERE, path)):
        if ln.startswith("#") or not ln.strip():
            continue
        f = ln.rstrip("\n").split("\t")
        rows.append((f[1], f[2]))
    return rows


def run(cell):
    d, m, cap, sub, modname, man = CELLS[cell]
    edir = os.path.join(ROOT, "scratch", "gamfl", sub)
    sys.path.insert(0, edir)
    for k in list(sys.modules):
        if k in ("smalldesign2_lcds", "smalldesign3_lcds2", "thetacert1_theta_cert_v2", "smalldesign1_probe",
                 "smalldesign1_ds", "soakstock6_remsearch_v2", "pointfix2_pltree", "pointfix3_pltree"):
            del sys.modules[k]
    P = importlib.import_module(modname)
    sys.path.pop(0)
    src = inspect.getsource(P._replay)
    for a, b in HOOKS:
        if src.count(a) != 1:
            print(f"# {cell}: ABORT -- hook anchor found {src.count(a)} times: {a.strip()[:50]}")
            return
        src = src.replace(a, b)
    src = src.replace("def _replay(", "def _replay_logged(", 1)
    P.__dict__["_GLOG"] = []
    exec(compile(src, f"<{modname}._replay+gamfl hooks>", "exec"), P.__dict__)
    sd2 = P.sd2
    tb = sd2.Tables(d, NB=16, NS=1024, NPSI=16000, NR=1201)
    thA = sd2.theta_A(tb, m, 2.0, sd2.dp_table())
    kw = dict(lip=P.LIP_FAMILIES, lift=True, cellroot=True, exact=True, capgamma=cap,
              lip_mode="both", empty=True)
    if "theta_tree" in inspect.signature(P._replay).parameters:
        kw["theta_tree"] = "full"
    live = P._replay_logged(tb, m, 2.0, thA, 9, 0.002, True, **kw)
    live = sorted(live, key=lambda b: P.canon_key(m, b[0], b[1]))
    got = [(",".join(f"{x:.17g}" for x in b[0]), ",".join(f"{x:.17g}" for x in b[1])) for b in live]
    want = manifest_rows(man)
    repro = "MATCH" if got == want else f"DIFFER (replayed {len(got)} vs manifest {len(want)})"
    G = P.__dict__["_GLOG"]
    T, Tm1 = tb.T_hi, tb.T_hi - 1.0
    print(f"# {cell}: engine {modname} from scratch/gamfl/{sub} CONTENT-HASH {dirhash(edir)} = "
          f"{P.content_hash()}; capgamma={cap}; T_hi={T!r}; theta_A={thA!r}; manifest {man}: {repro}")
    for kind, name in (("cf", "credit-free  val-(T-1)"), ("up", "U-prime  theta_lo-theta_A"),
                       ("pt", "pointed  val-(1-theta_lo)(T-1)")):
        xs = [g for g in G if g[0] == kind]
        if xs:
            w = min(xs, key=lambda g: g[2])
            unit = "" if kind == "up" else f" = {w[2] / T:.4e} T"
            print(f"{cell}\t{name}\tleaves={len(xs)}\tmin={w[2]:.6e}{unit}\tat depth {w[1]}\t"
                  f"neg={sum(g[2] < 0 for g in xs)}")
        else:
            print(f"{cell}\t{name}\tleaves=0")
    print(f"{cell}\temptied per depth: {[g[2] for g in G if g[0] == 'empty']}\tdepth-9 live={len(live)}")
    sys.stdout.flush()


def main():
    print(f"# chain/gamfl_mbreplay.py CONTENT-HASH {chash()} (this file; the engines are hashed per "
          f"cell below)  HELD: L_min=2.00 k=9 NB=16 NS=1024 NPSI=16000 NR=1201 theta_tol=0.002 "
          f"filter=on lift=on cellroot=on exact=on empty=on lipmode=both theta_tree=full")
    print("# tested, in words: 'every box a manifest build cleared has margin >= 0 in the comparison "
          "that cleared it'; the minima are what Lemma LF / gamflp Lemma B(vi) need to exceed 1.3e-9 "
          "(first criterion), 0 + 1.3e-9 (credit-free) and 2.5e-10 (U-prime, theta units)")
    for c in sys.argv[1:]:
        run(c)
    print("# DONE")


if __name__ == "__main__":
    main()
