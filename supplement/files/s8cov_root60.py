#!/usr/bin/env python3
"""s8cov_root60.py -- lane s8cov (2026-10-16).  A DRIVER, not an engine (registry shard
chain/registry.d/s8-root60-d5m4--s8cov.md).

Runs S.8's engine chain/mcleanh2_pf2tree_slack2.py (imported READ-ONLY, rule 2; the
slack-logging copy of pointfix2_pltree.py that produced the cited (6,4), (7,4) S.8 records)
at (d, k) = (5, 4), L_min = 2.00, with the subtree root replaced by the single box

    [fl(radians 60), fl(pi)]^6,   fl(radians 60) = pi/3 - 1.15e-16 < 60 deg,

i.e. every list whose six angles are all at least 60 degrees.  Nothing else is changed: the
bound, the split rule, the emptiness tests, the orbit filter, the theta routes and the plants
are the engine's, with the settings of the (6,4)/(7,4) records' ARGV (capgamma and cellroot
dropped, since the root is given).  Budget by WORK (--maxbox); --maxsec is only a safety cap.

Usage: nice -n 10 python3 -u chain/s8cov_root60.py > chain/s8cov_logs/root60_d5m4_L200.log
"""
import hashlib
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mcleanh2_pf2tree_slack2 as P  # noqa: E402  (READ-ONLY)

G60 = math.radians(60.0)
ROOT = (tuple([G60] * 6), tuple([math.pi] * 6))


def driver_hash():
    h = hashlib.sha256()
    for fn in ("s8cov_root60.py", "mcleanh2_pf2tree_slack2.py"):
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


_orig = P.read_manifest


def _root_only(path):
    hdr, _boxes = _orig(path)
    return hdr, [ROOT]


P.read_manifest = _root_only
ARGV = ["mcleanh2_pf2tree_slack2.py", "--cells", "5:4", "--lmins", "2.00", "--subtree", "9:0",
        "--exact", "on", "--empty", "on", "--lipmode", "both", "--filter", "on",
        "--maxdepth", "60", "--maxbox", "3000000", "--probe-every", "4", "--slop-every", "8",
        "--stall", "on", "--nbox", "60", "--skip-parent-battery", "--maxsec", "3600",
        "--tag", "s8cov_root60_d5m4_L200"]
print(f"# GENERATOR chain/s8cov_root60.py  DRIVER+ENGINE CONTENT-HASH {driver_hash()}")
print("# ROOT OVERRIDE: the engine's '--subtree 9:0' box is REPLACED by the single box "
      f"lo = {ROOT[0]}, hi = {ROOT[1]}; the MANIFEST READ line below names the file whose "
      "header was read, not the box that ran.  fl(radians 60) - pi/3 = -1.148e-16.")
print("# ENGINE ARGV " + " ".join(ARGV))
sys.argv = ARGV
P.main()
