#!/usr/bin/env python3
"""unpack_sidecars.py [--verify-only] [--force] [--want PATHS.txt] -- lane githyg (2026-10-24). STATUS: LIVE.

Restores the census sidecar JSONs that this repository cannot track (each over the 50 MB cap) from their xz parts,
which the certificate data repository holds under lean/cert-gen-census/sidecars/ (lean/CERTS.md). The table
lean/cert-gen-census/SIDECARS-xz.tsv (lean/research/githyg/sidecars_pack.py, extended to the census v2 sidecars
by lean/research/sidecarpin/sidecars_pack_v2.py) names, per sidecar, its target path,
size and sha256 (its pin) and its parts in order, each with size and sha256. A target's pin is its sidecar_sha256
in lean/cert-gen-census/MANIFEST.tsv (the chain/gen5_out/rows sidecars) or, for a census v2 sidecar under
lean/cert-gen-census/v2_bulk/sidecars/, its sha256 and size in lean/tools/regen_inputs.sha256 (lane sidecarpin,
2026-12-04); a path pinned differently in both is refused.
  1. the table must be well formed (each file row followed by its parts k = 0..n-1), and each target's sha256 must
     be its pin (and a v2 target's size its pinned size);
  2. with --want (one path per line: the paths the data repository's manifests list), every part must be listed
     there and every listed path under lean/cert-gen-census/sidecars/ must be a part of the table;
  3. a target already on disk must hash to its sha256 (refused otherwise; --force rebuilds it);
  4. a missing target is rebuilt: its parts must hash to the table, are concatenated in order through `xz -dc`
     into <target>.tmp, and the result replaces nothing unless it hashes to sha256. --verify-only rebuilds nothing,
     and a missing target is then a failure.
Called by lean/tools/fetch_certs.sh after its own checks (with --want, and with its --verify-only / --force).
Run from anywhere. Exit 0 and `UNPACK-SIDECARS OK ...` only if every step passed; otherwise
`UNPACK-SIDECARS REFUSED <reason>` and exit 1.
"""
import argparse
import hashlib
import os
import subprocess
import sys

MATH = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TABLE = "lean/cert-gen-census/SIDECARS-xz.tsv"
TREE = "lean/cert-gen-census/sidecars/"
PINS = "lean/cert-gen-census/MANIFEST.tsv"
PINS_V2 = "lean/tools/regen_inputs.sha256"   # sha256 <TAB> bytes <TAB> path; only paths under V2 are read
V2 = "lean/cert-gen-census/v2_bulk/sidecars/"


def refuse(msg):
    print(f"UNPACK-SIDECARS REFUSED {msg}", flush=True)
    sys.exit(1)


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


def load():
    files = []
    with open(TABLE) as f:
        for ln, line in enumerate(f, 1):
            if line.startswith("#") or not line.strip():
                continue
            r = line.rstrip("\n").split("\t")
            if r[0] == "file" and len(r) == 5:
                files.append(dict(target=r[1], bytes=int(r[2]), sha=r[3], n=int(r[4]), parts=[]))
            elif r[0] == "part" and len(r) == 5 and files and int(r[1]) == len(files[-1]["parts"]):
                files[-1]["parts"].append(dict(path=r[2], bytes=int(r[3]), sha=r[4]))
            else:
                refuse(f"{TABLE} line {ln} is malformed")
    for t in files:
        if len(t["parts"]) != t["n"] or t["n"] == 0:
            refuse(f"{TABLE}: {t['target']} names {t['n']} parts, lists {len(t['parts'])}")
    if not files:
        refuse(f"{TABLE} lists no file")
    with open(PINS) as f:
        rows = [l.rstrip("\n").split("\t") for l in f if l.strip() and not l.startswith("#")]
    i, j = rows[0].index("sidecar"), rows[0].index("sidecar_sha256")
    pin = {r[i]: r[j] for r in rows[1:]}
    size = {}
    if not os.path.isfile(PINS_V2):
        refuse(f"no {PINS_V2}")
    with open(PINS_V2) as f:
        for l in f:
            if l.startswith("#") or not l.strip():
                continue
            h, n, p = l.rstrip("\n").split("\t")
            if not p.startswith(V2):
                continue
            if pin.get(p, h) != h:
                refuse(f"{p} is pinned differently in {PINS} and {PINS_V2}")
            pin[p], size[p] = h, int(n)
    off = [t["target"] for t in files if pin.get(t["target"]) != t["sha"]
           or size.get(t["target"], t["bytes"]) != t["bytes"]]
    if off:
        refuse(f"{len(off)} target(s) whose sha256 is not their pin in {PINS} / {PINS_V2}, e.g. {off[0]}")
    return files


def rebuild(t):
    for q in t["parts"]:
        if not os.path.isfile(q["path"]):
            return f"part {q['path']} missing"
        if os.path.getsize(q["path"]) != q["bytes"] or sha_file(q["path"]) != q["sha"]:
            return f"part {q['path']} differs from the table"
    os.makedirs(os.path.dirname(t["target"]) or ".", exist_ok=True)
    tmp = t["target"] + ".tmp"
    cat = subprocess.Popen(["cat"] + [q["path"] for q in t["parts"]], stdout=subprocess.PIPE)
    xz = subprocess.Popen(["nice", "-n", "10", "xz", "-dc"], stdin=cat.stdout, stdout=subprocess.PIPE)
    cat.stdout.close()
    h, n = hashlib.sha256(), 0
    with open(tmp, "wb") as fo:
        for b in iter(lambda: xz.stdout.read(1 << 22), b""):
            h.update(b)
            n += len(b)
            fo.write(b)
    ok = xz.wait() == 0 and cat.wait() == 0 and n == t["bytes"] and h.hexdigest() == t["sha"]
    if not ok:
        os.remove(tmp)
        return f"{t['target']}: its parts do not decompress to the pinned bytes"
    os.replace(tmp, t["target"])
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify-only", action="store_true")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--want", default=None)
    a = ap.parse_args()
    want = None
    if a.want:
        with open(a.want) as f:
            want = {l.rstrip("\n") for l in f if l.strip()}
    os.chdir(MATH)
    if not os.path.isfile(TABLE):
        refuse(f"no {TABLE}")
    files = load()
    parts = {q["path"] for t in files for q in t["parts"]}
    if want is not None:
        miss = sorted(parts - want)
        extra = sorted(p for p in want if p.startswith(TREE) and p not in parts)
        if miss or extra:
            refuse(f"table and manifests disagree: {len(miss)} parts not in the manifests {miss[:2]}, "
                   f"{len(extra)} manifest paths not in the table {extra[:2]}")
    bad, restored, present = [], 0, 0
    for t in files:
        if os.path.exists(t["target"]):
            if os.path.getsize(t["target"]) == t["bytes"] and sha_file(t["target"]) == t["sha"]:
                present += 1
                continue
            if not a.force or a.verify_only:
                bad.append(f"{t['target']} on disk differs from {TABLE}" + ("" if a.verify_only else
                                                                              " (--force rebuilds it)"))
                continue
        elif a.verify_only:
            bad.append(f"{t['target']} missing")
            continue
        why = rebuild(t)
        if why:
            bad.append(why)
        else:
            restored += 1
    for b in bad[:5]:
        print(b, flush=True)
    if bad:
        refuse(f"{len(bad)} of {len(files)} sidecar(s) failed")
    print(f"UNPACK-SIDECARS OK files={len(files)} restored={restored} present={present} parts={len(parts)}"
          + (" verify-only" if a.verify_only else ""), flush=True)


if __name__ == "__main__":
    main()
