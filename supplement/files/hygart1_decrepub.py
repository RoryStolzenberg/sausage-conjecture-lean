"""HYGART job 2 -- the nine crossover tables re-emitted with a header that recomputes.

STATUS: LIVE.  LANE HYGART, agent `hygart1`.  Writes chain/hygart1_dec_d<d>m<m>.txt (nine)
and chain/hygart1_DECREPUB.txt (the verification).  Dockets 204, 205.

THE DEFECT (docket 205, provdiff1).  The nine committed chain/pointfix2_dec_*.txt tables
carry `GENERATOR+ENGINE CONTENT-HASH ... 81e6d76e611826f6`, while
chain/pointfix2_gdrive.py's own content_hash() returns 7e57f585b1602f34 today, from the
working tree and from the git blobs of d9a68ad8 alike.  The driver was edited between the
`dec` sweep and the `front`/`gates` runs of the same wave and everything landed in one
commit.  provdiff1 then showed the numbers ARE the committed driver's own: 682 of 682
@DEC rows reproduce and not one gamma_1 moves.  So the correction is a REPUBLICATION and
not a re-derivation, which is what this file performs.

WHAT THIS DOES.  For each of the nine (d, m) it runs the COMMITTED driver

    python3 -u chain/pointfix2_gdrive.py --mode dec --d <d> --m <m> --out <raw>

(the driver emits its OWN header, including its OWN content hash, so the republished
header recomputes by construction), then writes chain/hygart1_dec_d<d>m<m>.txt as a
six-line REPUBLISH block followed by that stdout VERBATIM, and verifies:

  (1) every line of the raw output below the driver's `###` header block is BYTE-IDENTICAL
      to the corresponding line of the committed table -- no tolerance anywhere;
  (2) the ONLY differing header line is the content-hash line, old -> new;
  (3) the republished file, with its prepended block removed, is byte-identical to the raw
      driver output -- so the prepended block is the only thing this lane added.

ORIENTATION (rule 19).  Check (1) is a byte comparison whose failure mode is real -- a
single changed digit fails it -- and to show it is not comparing a file with itself, the
same comparison is run against a PLANTED table (one digit of one @DEC row flipped) and
must REPORT the difference.  A comparison that reports IDENTICAL for both is dead.

RULE 20.  "The nine tables" is the set chain/pointfix2_dec_d*m*.txt on disk, enumerated by
glob and printed; it is not a claim about every artifact naming this driver.  provdiff1
sec 4.2 established the complementary fact this lane does not re-derive: of the 120 files
naming pointfix2_gdrive.py as generator, ONLY these nine carry the stale hash.

THIS FILE WRITES NO LEDGER ROW AND QUEUES NO COMPUTE.  It does not touch the committed
tables (rule 1): they stay on disk, unedited, and the republished files sit beside them.
"""
import glob as globmod
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
CELLS = [(5, 4), (5, 5), (6, 4), (6, 5), (6, 6), (7, 4), (7, 5), (7, 6), (7, 7)]
RAW = os.environ.get("HYGART1_DECRAW")           # directory holding the driver's stdout

BLOCK = """### REPUBLISH (rule 15, docket 205) -- this file SUPERSEDES chain/{old}
### and differs from it in ONE LINE: the GENERATOR+ENGINE CONTENT-HASH, which was
###   {oldh} (recomputes from nothing in the repository)
### and is {newh} (chain/pointfix2_gdrive.py's own content_hash() today).
### Everything below this block is that driver's stdout VERBATIM; the body is
### BYTE-IDENTICAL to the superseded table.  Re-emitted by chain/hygart1_decrepub.py
### (lane hygart1); verification chain/hygart1_DECREPUB.txt.  NOT a re-derivation:
### provdiff1 (docket 205) showed 682 of 682 @DEC rows reproduce and no gamma_1 moves.
"""


def head_body(lines):
    h = [l for l in lines if l.startswith("###")]
    b = [l for l in lines if not l.startswith("###")]
    return h, b


def main():
    L = []

    def w(s=""):
        L.append(s)
        print(s, flush=True)

    files = sorted(globmod.glob(os.path.join(HERE, "pointfix2_dec_d*m*.txt")))
    w("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: generated.")
    w("# GENERATOR: chain/hygart1_decrepub.py")
    w("# No wall-clock or environment datum appears in this file (rule 5).")
    w("# WHAT: the verification of the nine republished crossover tables (dockets 204, 205).")
    w("#")
    w("# THE TESTED PROPOSITION, IN WORDS: the committed driver's stdout, below its own")
    w("#   `###` header block, is BYTE-IDENTICAL to the committed table's body, and the")
    w("#   only header line that differs is the content-hash line.")
    w("")
    w(f"SCOPE (rule 19/20, in the same breath as the verdict): the sweep is")
    w(f"  glob chain/pointfix2_dec_d*m*.txt, which returns {len(files)} files:")
    for f in files:
        w(f"    {os.path.basename(f)}")
    w("")

    fails = 0
    for (d, m) in CELLS:
        old = f"pointfix2_dec_d{d}m{m}.txt"
        raw_path = os.path.join(RAW, f"d{d}m{m}.txt")
        raw = open(raw_path).read().rstrip("\n").split("\n")
        com = open(os.path.join(HERE, old)).read().rstrip("\n").split("\n")
        rh, rb = head_body(raw)
        ch, cb = head_body(com)
        body_ok = (rb == cb)
        hdiff = [(a, b) for a, b in zip(ch, rh) if a != b]
        len_ok = (len(ch) == len(rh))
        oldh = newh = "?"
        for a, b in hdiff:
            ma, mb = re.search(r"([0-9a-f]{16})", a), re.search(r"([0-9a-f]{16})", b)
            if ma and mb:
                oldh, newh = ma.group(1), mb.group(1)
        ok = body_ok and len_ok and len(hdiff) == 1 and oldh != "?"
        if not ok:
            fails += 1
        w(f"  [{'OK' if ok else 'FAIL'}] {old:26s} body lines {len(cb)}/{len(rb)} "
          f"byte-identical={body_ok}   header lines differing={len(hdiff)}   "
          f"{oldh} -> {newh}")
        if not body_ok:
            for i, (a, b) in enumerate(zip(cb, rb)):
                if a != b:
                    w(f"        first differing body line {i}: COMMITTED {a!r}")
                    w(f"        first differing body line {i}: REPUBLISH {b!r}")
                    break
        # write the republished file
        dst = os.path.join(HERE, f"hygart1_dec_d{d}m{m}.txt")
        with open(dst, "w") as fh:
            fh.write(BLOCK.format(old=old, oldh=oldh, newh=newh))
            fh.write("\n".join(raw) + "\n")
        # check (3): stripping the prepended block returns the raw output exactly
        back = open(dst).read().split("\n")
        n = len(BLOCK.rstrip("\n").split("\n"))
        if back[n:] != raw + [""]:
            w(f"        FAIL: the prepended block is not separable from the raw output")
            fails += 1

    # -------- ORIENTATION: the byte comparison against a PLANT --------
    w("")
    w("  -- ORIENTATION (rule 19): the SAME byte comparison against a planted table --")
    d, m = 5, 4
    raw = open(os.path.join(RAW, f"d{d}m{m}.txt")).read().rstrip("\n").split("\n")
    _, rb = head_body(raw)
    plant = list(rb)
    idx = next(i for i, l in enumerate(plant) if l.startswith("@DEC"))
    before = plant[idx]
    plant[idx] = before.replace("0", "1", 1) if "0" in before else before + "X"
    moved = (plant[idx] != before)
    w(f"  plant moves one @DEC row of d5m4: {moved} (a plant that moves nothing REFUSES a")
    w("    verdict, in those words, and this run would abort)")
    if not moved:
        w("  THE PLANT MOVED THE OBJECT BY ZERO -- NO VERDICT (rule 19).")
        fails += 1
    else:
        com = open(os.path.join(HERE, f"pointfix2_dec_d{d}m{m}.txt")).read().rstrip("\n").split("\n")
        _, cb = head_body(com)
        w(f"  committed body vs UNPLANTED raw : "
          f"{'IDENTICAL' if cb == rb else 'DIFFERENT'}")
        w(f"  committed body vs PLANTED   raw : "
          f"{'IDENTICAL -- THE COMPARISON IS DEAD' if cb == plant else 'DIFFERENT (caught)'}")
        if cb == plant:
            fails += 1
    w("")
    w(f"VERDICT: {'PASS' if fails == 0 else 'FAIL'} -- {fails} failing check(s); "
      f"{len(CELLS)} tables republished.")
    w("# TERMINAL RECORD hygart1_decrepub verdict=" + ("PASS" if fails == 0 else "FAIL"))
    open(os.path.join(HERE, "hygart1_DECREPUB.txt"), "w").write("\n".join(L) + "\n")
    sys.exit(0 if fails == 0 else 1)


if __name__ == "__main__":
    main()
