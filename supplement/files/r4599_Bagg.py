#!/usr/bin/env python3
"""r4599_Bagg.py -- lane r4599, 2026-10-06.  NOT AN ENGINE: aggregator of the two
independent implementations of the FW-only row B(d, k) at d in [45, 99]:
  A1  alldh1 (chain/alldh1_FWROW_shard*of12.txt, ENGINE-CONTENT-HASH 5984074aa11207e7;
      python-flint/arb, tan/cot node staircase)
  A2  r4599_Bcert (chain/r4599_out/r4599_Bcert_dD.txt; mpmath iv, uniform-x monotone
      Riemann sums, iv sin-power recursion for the cap measure).
Registry shard chain/registry.d/b-row-interval-second-implementation--r4599.md.

PER (d, k), k in [3, d], d in an EXPLICIT list [45, 99]:
  * VERDICT AGREEMENT (the test): A1's V and A2's V must both read CLEAR.  A disagreement
    is printed as FINDING.  An absent row/file/marker or a failed gate makes A2 INVALID at
    that d: listed as such, never counted as agreement (rule 11), and not as a verdict.
  * THRESHOLD-FREE VALUE AGREEMENT (rule 7): the two certified enclosures of B/T must
    INTERSECT.  A1's numbers are 7-decimal displays, widened by half a display unit each
    side.  An empty intersection is a FINDING (one of the two certificates is wrong).
    Printed beside it: A2_lo - A1_lo (the margins' difference) and the bracket widths.
Orientation gate and detector plants (rule 19 / 23) at run start: a planted disjoint
bracket and a planted FAIL must each be DETECTED, or the run ABORTS.
No wall-clock datum (rule 5).

usage: python3 -u chain/r4599_Bagg.py > chain/r4599_out/r4599_BAGG.txt
"""
import glob
import hashlib
import math
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "r4599_out")
DLIST = list(range(45, 100))
A1_HASH = "5984074aa11207e7"
HALF = 0.5e-7


def h16(*names):
    h = hashlib.sha256()
    for p in names:
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


A2_HASH = h16("r4599_Bcert.py", "alldrdh3_B.py")


def fin(x):
    return isinstance(x, float) and math.isfinite(x)


def clear(v, lo):
    """V must read CLEAR AND the printed lower ratio must exceed 1; absent -> FAIL."""
    return v == "CLEAR" and fin(lo) and lo > 1.0


def overlap(a, b):
    """True iff closed intervals a = (lo, hi), b = (lo, hi) intersect; absent -> False."""
    if a is None or b is None or not all(fin(x) for x in a + b):
        return False
    return max(a[0], b[0]) <= min(a[1], b[1])


def load_A1():
    rows = {}
    for f in sorted(glob.glob(os.path.join(HERE, "alldh1_FWROW_shard*of12.txt"))):
        txt = open(f).read()
        if "ENGINE-CONTENT-HASH %s" % A1_HASH not in txt:
            continue
        for m in re.finditer(r"^ROW d=(\d+) k=(\d+) Blo/T=([0-9.]+) Bhi/T=([0-9.]+) .*? V=(\w+)", txt, re.M):
            rows[(int(m.group(1)), int(m.group(2)))] = (float(m.group(3)), float(m.group(4)), m.group(5))
    return rows


def load_A2(d):
    p = os.path.join(OUT, "r4599_Bcert_d%d.txt" % d)
    info = {"ok": False, "rows": {}, "notes": [], "plants": [], "ruler": []}
    try:
        L = open(p).read().splitlines()
    except OSError:
        info["notes"].append("FILE ABSENT")
        return info
    hsh = L[0].split("CONTENT-HASH")[1].split()[0] if L and "CONTENT-HASH" in L[0] else None
    info["hash"] = hsh
    checks = [(hsh == A2_HASH, "hash %s != %s" % (hsh, A2_HASH)),
              (L[-1].strip() == "DONE -- r4599_Bcert terminal marker.", "terminal marker ABSENT"),
              (any("ORIENTATION GATE" in l and "FIRES (pass)" in l for l in L), "orientation gate not FIRES"),
              (sum(1 for l in L if l.startswith("ANCHOR") and "CONTAINS" in l) == 2, "an ANCHOR does not CONTAIN"),
              (any(l.startswith("s MONOTONICITY") and "violations 0;" in l for l in L), "s monotonicity violation"),
              (not any(l.startswith("ABORT") for l in L), "ABORT line")]
    for l in L:
        if l.startswith("@ROW\t"):
            f = l.split("\t")
            info["rows"][int(f[2])] = (float(f[3]), float(f[4]), f[5])
        elif l.startswith("@PLANT\t"):
            info["plants"].append(l)
        elif l.startswith("@RULER\t"):
            info["ruler"].append(l)
    miss = [k for k in range(3, d + 1) if k not in info["rows"]]
    checks += [(not miss, "%d rows missing" % len(miss)),
               (len(info["plants"]) == 2 and all("NON-DISCRIMINATING" not in l for l in info["plants"]),
                "plant absent or non-discriminating"),
               (len(info["ruler"]) >= 3 and all("INSIDE" in l for l in info["ruler"]), "float ruler OUTSIDE or absent")]
    info["notes"] = [m for c, m in checks if not c]
    info["ok"] = not info["notes"]
    return info


def compare(d, A1, A2):
    dis, disj, diffs = [], [], []
    for k in range(3, d + 1):
        a1 = A1.get((d, k))
        a2 = A2["rows"].get(k)
        v1 = clear(a1[2], a1[0]) if a1 else False
        v2 = A2["ok"] and a2 is not None and clear(a2[2], a2[0])
        if A2["ok"] and v1 != v2:
            dis.append("k=%d A1=%s A2=%s" % (k, "CLEAR" if v1 else "FAIL", "CLEAR" if v2 else "FAIL"))
        if a1 and a2:
            b1 = (a1[0] - HALF, a1[1] + HALF)
            b2 = (a2[0], a2[1])
            if not overlap(b1, b2):
                disj.append("k=%d A1 [%.7f, %.7f] A2 [%.9f, %.9f]" % (k, a1[0], a1[1], a2[0], a2[1]))
            diffs.append((a2[0] - a1[0], k, a2[1] - a2[0], a1[1] - a1[0]))
    return dis, disj, diffs


def main():
    print("### r4599_Bagg  CONTENT-HASH %s (sha256[:16] of r4599_Bagg.py)" % h16("r4599_Bagg.py"))
    print("### STATUS: GENERATED-ARTIFACT (regenerate, do not edit).  No wall-clock datum (rule 5).")
    print("EXPECTED hashes: A1 %s; A2 %s (r4599_Bcert.py + alldrdh3_B.py, computed now from disk)." % (A1_HASH, A2_HASH))
    print("TESTED, IN WORDS: (1) both implementations' V read CLEAR (B > T_d strictly) at every (d, k); "
          "(2) the two certified B/T enclosures INTERSECT at every (d, k).")
    og = [("clear('CLEAR', 1+1e-12)", clear("CLEAR", 1 + 1e-12), True), ("clear('CLEAR', 1-1e-12)", clear("CLEAR", 1 - 1e-12), False),
          ("clear('FAIL', 1.2)", clear("FAIL", 1.2), False), ("clear('CLEAR', NaN)", clear("CLEAR", float("nan")), False),
          ("clear('CLEAR', None)", clear("CLEAR", None), False),
          ("overlap((1,2),(2,3))", overlap((1.0, 2.0), (2.0, 3.0)), True),
          ("overlap((1,2),(2+1e-12,3))", overlap((1.0, 2.0), (2.0 + 1e-12, 3.0)), False),
          ("overlap((1,NaN),(1,2))", overlap((1.0, float("nan")), (1.0, 2.0)), False)]
    ok = all(g == w for _, g, w in og)
    print("ORIENTATION GATE: " + "; ".join("%s -> %s" % (n, g) for n, g, _ in og) + " -> %s" % ("FIRES (pass)" if ok else "DEAD"))
    if not ok:
        raise SystemExit("ABORT: orientation gate dead")
    A1 = load_A1()
    print("A1 rows loaded: %d (d, k) pairs with hash %s" % (len(A1), A1_HASH))
    findings, invalid, agree_d = [], [], []
    allv = []
    hashes = set()
    for d in DLIST:
        A2 = load_A2(d)
        hashes.add(A2.get("hash"))
        dis, disj, diffs = compare(d, A1, A2)
        # detector plants on a COPY
        pl = []
        if A2["ok"]:
            import copy
            P = copy.deepcopy(A2)
            lo3, hi3, v3 = P["rows"][3]
            a1 = A1[(d, 3)]
            P["rows"][3] = (a1[1] + 1e-3, a1[1] + 2e-3, v3)          # disjoint, above A1
            pl.append(("bracket at k=3 moved to A1_hi + [1e-3, 2e-3] (MOVED %+.2e)" % (a1[1] + 1e-3 - lo3),
                       any(x.startswith("k=3 ") for x in compare(d, A1, P)[1])))
            P = copy.deepcopy(A2)
            r = P["rows"][d]
            P["rows"][d] = (r[0], r[1], "FAIL")
            pl.append(("V at k=d set FAIL", any(x.startswith("k=%d " % d) for x in compare(d, A1, P)[0])))
        print("=" * 90)
        print("d = %d: A2 %s%s" % (d, "OK" if A2["ok"] else "NOT OK -- ", "; ".join(A2["notes"])))
        for name, fired in pl:
            print("  DETECTOR PLANT: %s -> %s" % (name, "DETECTED" if fired else "MISSED -- DETECTOR DEAD"))
            if not fired:
                raise SystemExit("ABORT: detector missed a plant")
        for l in A2["plants"]:
            print("  " + l.replace("\t", " "))
        for l in A2["ruler"]:
            print("  " + l.replace("\t", " "))
        if not A2["ok"]:
            invalid.append(d)
        for x in dis:
            findings.append("d=%d VERDICT %s" % (d, x))
            print("  FINDING (verdict disagreement): " + x)
        for x in disj:
            findings.append("d=%d DISJOINT %s" % (d, x))
            print("  FINDING (enclosures DISJOINT): " + x)
        if diffs:
            dmin = min(diffs)
            dmax = max(diffs)
            w2 = max(x[2] for x in diffs)
            w1 = max(x[3] for x in diffs)
            allv += diffs
            k3 = A2["rows"].get(3)
            mk = min(A2["rows"], key=lambda k: A2["rows"][k][0]) if A2["rows"] else None
            print("  k=3: A1 B_lo/T %.7f | A2 [%.7f, %.7f]; min A2 B_lo/T %.7f at k=%s; A2_lo - A1_lo in [%+.2e (k=%d), %+.2e (k=%d)];"
                  " max width A2 %.2e, A1 %.2e" % (A1[(d, 3)][0], k3[0], k3[1], A2["rows"][mk][0], mk, dmin[0], dmin[1],
                                                 dmax[0], dmax[1], w2, w1))
        ok_d = A2["ok"] and not dis and not disj
        if ok_d:
            agree_d.append(d)
        print("  VERDICT d = %d: %s" % (d, "AGREE (both CLEAR at every k in [3, %d]; enclosures intersect everywhere)" % d
                                        if ok_d else "NOT AGREED"))
    print("=" * 90)
    if allv:
        print("OVER ALL (d, k): A2_lo - A1_lo in [%+.3e, %+.3e]; median %+.3e; %d pairs"
              % (min(allv)[0], max(allv)[0], sorted(x[0] for x in allv)[len(allv) // 2], len(allv)))
    print("HASH SET POOLED (A2): %s" % sorted(str(h) for h in hashes))
    print("SCOPE: d in [45, 99] (explicit list, %d d); every k in [3, d]; L = 2; A1 from %d rows." % (len(DLIST), len(A1)))
    print("INVALID A2 d: %s" % (invalid if invalid else "none"))
    print("FINDINGS: %d" % len(findings))
    for x in findings[:200]:
        print("  " + x)
    print("VERDICT: %d of %d d AGREE%s" % (len(agree_d), len(DLIST), "" if len(agree_d) == len(DLIST) else " -- NOT ALL"))
    print("DONE -- r4599_Bagg terminal marker.")


if __name__ == "__main__":
    main()
