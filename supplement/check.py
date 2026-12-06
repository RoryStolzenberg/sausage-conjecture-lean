#!/usr/bin/env python3
"""Fast check of the Supplement, items S.1-S.12. Standard library only.

    python3 check.py                 every item
    python3 check.py S.6 S.8         some items
    python3 check.py --tree-only     only the files stored in this directory (no release attachment)

For each item three checks are made.

  files  The SHA-256 of every file MANIFEST.tsv lists for the item equals the listed value. A file that is
         absent is a failure, never a skip.
  ties   For every row of TIES.tsv: the programs that wrote a set of records compute, when they start, the
         SHA-256 of their own source (and of the modules they list) and print its first 16 hexadecimal
         digits in every record. The check recomputes that value from the files in files/, in the order the
         program hashes them, requires it to equal the value in TIES.tsv, and requires every record of the
         row to print it. With the files check, this shows that each record is the listed file and prints the
         source hash of the listed program. A row whose files list begins with "named:" (S.11, S.12) is hashed
         as those programs hash themselves: the files sorted by name, each as its name, a NUL byte, its bytes.
  cover  Every record of the item is covered by a row of TIES.tsv, or is listed in UNTIED.tsv with a reason.

Each comparison is first run against a deliberately wrong value and the check stops unless the wrong value is
rejected. Exit status 0 when every check passes, 1 otherwise.
"""
import fnmatch
import glob
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = os.path.join(HERE, "files")
ITEMS = ["S.%d" % i for i in range(1, 13)]


def table(name):
    lines = [ln.rstrip("\n").split("\t") for ln in open(os.path.join(HERE, name), encoding="utf-8")
             if not ln.startswith("#")]
    return [dict(zip(lines[0], r)) for r in lines[1:]]


def sha256(path):
    full = os.path.join(FILES, path)
    if not os.path.isfile(full):
        return None
    h = hashlib.sha256()
    with open(full, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def concat16(paths):
    h = hashlib.sha256()
    for p in paths:
        full = os.path.join(FILES, p)
        if not os.path.isfile(full):
            return None
        with open(full, "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def named16(paths):
    """The S.11/S.12 programs' own source hash: files sorted by name; each contributes name, NUL, bytes."""
    h = hashlib.sha256()
    for p in sorted(paths, key=lambda q: os.path.basename(q)):
        full = os.path.join(FILES, p)
        if not os.path.isfile(full):
            return None
        with open(full, "rb") as f:
            h.update(os.path.basename(p).encode() + b"\0" + f.read())
    return h.hexdigest()[:16]


def tie_hash(files):
    """(files, hash) of a TIES files list: the "named:" scheme or plain concatenation."""
    if files and files[0] == "named:":
        return files[1:], named16(files[1:])
    return files, concat16(files)


def wrong(x):
    return x[:-1] + ("0" if x[-1] != "0" else "1")


def same(got, want):
    """The one comparison every verdict uses: accepted only if present and equal."""
    return got is not None and got == want


def prints(path, h):
    """Does the record print h in its first or last 64 KiB (where the programs write it)?"""
    full = os.path.join(FILES, path)
    if not os.path.isfile(full):
        return False
    size = os.path.getsize(full)
    with open(full, "rb") as f:
        head = f.read(1 << 16)
        if size > (1 << 17):
            f.seek(size - (1 << 16))
        tail = f.read(1 << 16)
    return h.encode() in head + tail


def check_files(item, rows, tree_only):
    rows = [r for r in rows if item in r["items"].split(",")]
    skipped = [r for r in rows if tree_only and r["place"] != "tree"]
    rows = [r for r in rows if r not in skipped]
    if not rows:
        print("%s files: REFUSED, no rows" % item)
        return False
    first = sha256(rows[0]["file"])
    if first is None or same(first, wrong(rows[0]["sha256"])):
        print("%s files: STOP, the planted wrong checksum was not rejected" % item)
        return False
    ok = bad = absent = 0
    for r in rows:
        got = sha256(r["file"])
        if got is None:
            absent += 1
            print("  ABSENT    %s" % r["file"])
        elif same(got, r["sha256"]):
            ok += 1
        else:
            bad += 1
            print("  MISMATCH  %s" % r["file"])
    note = "; %d in the release attachment NOT CHECKED" % len(skipped) if skipped else ""
    print("%s files: %d listed, %d match, %d mismatch, %d absent%s"
          % (item, len(rows), ok, bad, absent, note))
    return bad == absent == 0


def check_ties(item, ties, manifest, tree_only):
    ties = [t for t in ties if t["item"] == item]
    if not ties:
        print("%s ties: REFUSED, no rows" % item)
        return False
    place = {r["file"]: r["place"] for r in manifest}
    good = nbad = 0
    unchecked = 0
    for t in ties:
        files, got = tie_hash(t["files"].split())
        want = t["hash"]
        if got is None or same(got, wrong(want)):
            print("%s ties: STOP at %s, a file is absent or the planted wrong hash was not rejected" % (item, files[0]))
            return False
        recs = []
        for g in t["records"].split():
            hits = sorted(os.path.relpath(p, FILES) for p in glob.glob(os.path.join(FILES, g)))
            recs += hits if glob.has_magic(g) else [g]
        recs = sorted(set(recs))
        if tree_only:
            recs = [r for r in recs if place.get(r) == "tree"]
            unchecked += sum(1 for g in t["records"].split() for p in manifest
                             if p["place"] != "tree" and fnmatch.fnmatch(p["file"], g))
        if recs and prints(recs[0], wrong(want)):
            print("%s ties: STOP at %s, a planted wrong hash is reported as printed" % (item, recs[0]))
            return False
        missing = [r for r in recs if not prints(r, want)]
        ok = same(got, want) and not missing and (bool(recs) or tree_only)
        if ok:
            good += 1
        else:
            nbad += 1
            print("  FAIL      tie %s (%s): source hash %s; records %d, printing it %d"
                  % (want, files[0], got, len(recs), len(recs) - len(missing)))
            for r in missing[:5]:
                absent = not os.path.isfile(os.path.join(FILES, r))
                print("            %s: %s" % ("ABSENT" if absent else "does not print it", r))
    note = "; %d records in the release attachment NOT CHECKED" % unchecked if unchecked else ""
    print("%s ties: %d, ok %d, fail %d%s" % (item, len(ties), good, nbad, note))
    return nbad == 0


def check_cover(item, ties, manifest):
    """Every record of the item is covered by a tie, or listed in UNTIED.tsv with a reason."""
    untied = {r["file"] for r in table("UNTIED.tsv")}
    globs = [g for t in ties for g in t["records"].split()]
    recs = [r["file"] for r in manifest if item in r["items"].split(",") and "record" in r["role"].split(",")]
    loose = [r for r in recs if r not in untied and not any(fnmatch.fnmatch(r, g) for g in globs)]
    listed = [r for r in recs if r in untied]
    for r in loose[:10]:
        print("  UNTIED    %s (no tie, and not in UNTIED.tsv)" % r)
    print("%s cover: %d records, %d tied, %d untied with a reason in UNTIED.tsv, %d untied without one"
          % (item, len(recs), len(recs) - len(listed) - len(loose), len(listed), len(loose)))
    return not loose


def main(argv):
    tree_only = "--tree-only" in argv
    items = [a for a in argv if not a.startswith("--")] or ITEMS
    for a in items:
        if a not in ITEMS:
            sys.exit("unknown item %s (expected S.1 ... S.12)" % a)
    manifest, ties = table("MANIFEST.tsv"), table("TIES.tsv")
    print("tested: the SHA-256 of each file EQUALS its MANIFEST.tsv value; the hash of each program's source "
          "EQUALS the value its records print")
    fails = []
    for it in items:
        a = check_files(it, manifest, tree_only)
        b = check_ties(it, ties, manifest, tree_only)
        c = check_cover(it, ties, manifest)
        if not (a and b and c):
            fails.append(it)
    scope = "files in this directory only" if tree_only else "all files"
    print("RESULT (%s, %d items): %s" % (scope, len(items), "PASS" if not fails else "FAIL " + " ".join(fails)))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
