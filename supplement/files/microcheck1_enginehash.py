#!/usr/bin/env python3
"""microcheck1: rule-15 content hash for a generator plus its project-local
imports.

Rule 15's provenance clause asks a generated result file to carry a sha256
(16-hex prefix) over the generator AND every project-local module it imports.
The engines microcheck1 runs (`soak4_generic.py`, `eth14_bandiv.py`) predate
that clause and do not compute it themselves; they are reviewed artifacts and
rule 1 forbids editing them to add it.  So the hash is computed here, from
outside, over exactly the same file set the clause names, and prepended to the
result file by the runner.

Project-local means: importable from the same directory as the generator.
Third-party modules (numpy, mpmath) are deliberately excluded -- they are
environment, and rule 5 keeps environment out of hashed results.

Usage:  python3 -u microcheck1_enginehash.py <generator.py> [more.py ...]
Prints one `sha256(...)` line per file and the combined 16-hex prefix.
"""
import ast
import hashlib
import os
import sys


def local_imports(path, root, seen):
    """Transitively collect project-local modules imported by `path`."""
    if path in seen:
        return
    seen.add(path)
    with open(path, "rb") as fh:
        src = fh.read()
    for node in ast.walk(ast.parse(src)):
        names = []
        if isinstance(node, ast.Import):
            names = [a.name for a in node.names]
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            names = [node.module]
        for nm in names:
            cand = os.path.join(root, nm.split(".")[0] + ".py")
            if os.path.isfile(cand):
                local_imports(cand, root, seen)


def main():
    if len(sys.argv) < 2:
        raise SystemExit("usage: microcheck1_enginehash.py <generator.py> ...")
    seen = set()
    for gen in sys.argv[1:]:
        gen = os.path.abspath(gen)
        local_imports(gen, os.path.dirname(gen), seen)
    files = sorted(seen)
    combined = hashlib.sha256()
    for f in files:
        with open(f, "rb") as fh:
            data = fh.read()
        h = hashlib.sha256(data).hexdigest()
        combined.update(h.encode())
        print("###   %s  %s" % (h[:16], os.path.basename(f)))
    print("### ENGINE-HASH %s  (%d files: generator + project-local imports, "
          "sorted by path)" % (combined.hexdigest()[:16], len(files)))


if __name__ == "__main__":
    main()
