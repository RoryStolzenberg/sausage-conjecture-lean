#!/usr/bin/env python3
r"""r1m4_queue.py -- LANE R1M4.  Build the soak rows of the certified S^2 sweep (r1m4_bnb.py) and its manifest.

Shards PARTITION y in [YLO, 55] deg into slabs of width DY and, inside each slab, a in [gamma, 2 Y1]
into NA equal parts (the engine clips a exactly so; r1m4_agg.py re-checks the partition).  One row
per shard, independent (no lock, no continuation), each with a box BUDGET so that no row can run
past ~2 core-hours: a row that exhausts its budget ends VERDICT INCOMPLETE and is re-sharded (the
engine's optional (b, c, e, f) sub-box), never extended.
Writes: the row lines to stdout (append them to chain/soak_jobs.tsv by ATOMIC REPLACE) and the
manifest of record paths to MANIFEST (the aggregator's input).
Usage: python3 r1m4_queue.py YLO DY NA BUDGET MANIFEST [ONLY_Y0 ...]
"""
import sys, math

CH = "<work>"
GAMD = math.degrees(math.acos(0.75))


def main():
    ylo, dy, na, budget, man = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
    ys = []
    y = ylo
    while y < 55.0 - 1e-9:
        y1 = min(55.0, round(y + dy, 6))
        ys.append((y, y1)); y = y1
    rows, recs = [], []
    for (y0, y1) in ys:
        amax = min(2 * y1, 180.0)
        edges = [GAMD + (amax - GAMD) * k / na for k in range(na + 1)]
        edges[0] = 0.0          # the engine clips a to [gamma, ...]; 0 keeps the first shard's lower edge exact
        edges[-1] = 180.0       # ... and to min(2 Y1, pi); 180 keeps the last shard's upper edge exact
        for k in range(na):
            a0, a1 = edges[k], edges[k + 1]
            tag = "y%.3f-%.3f_a%d" % (y0, y1, k)
            rec = "r1m4_logs/bnb_%s.txt" % tag
            cmd = ("export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMBA_NUM_THREADS=1; cd %s && "
                   "python3 -u r1m4_bnb.py %.6f %.6f %.9f %.9f 60 %s > %s.part 2>&1 && mv %s.part %s"
                   % (CH, y0, y1, a0, a1, budget, rec, rec, rec))
            rows.append("r1m4_bnb_%s\t%s" % (tag, cmd))
            recs.append(rec)
    with open(man, "w") as f:
        f.write("# r1m4 sweep manifest: YLO=%s DY=%s NA=%d BUDGET=%s, %d shards\n" % (ylo, dy, na, budget, len(recs)))
        f.write("\n".join(recs) + "\n")
    print("\n".join(rows))


if __name__ == "__main__":
    main()
