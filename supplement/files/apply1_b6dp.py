#!/usr/bin/env python3
"""STATUS: LIVE -- apply1_b6dp.py, LANE APPLY1 (agent apply1, Fable 5.1, 2026-09-18).

A rule-7 DUPLICATE of crown1_b6dp.py: max(F_c, B6-step floor) through the committed DP and the
three-instrument cover at nU = 2400 and 38400, at (5,6)@41.4096 deg, censuses (1,1,4) and
(2,0,4) -- with the FLOOR SOURCE selectable, so the same code path runs

  crown1            crown1_rank.txt part C's B6 values (float, n=4e6 MC) -- must reproduce
                    crown1_b6dp_*.txt's four rows digit for digit before anything else is read;
  shift:<delta>     crown1's floor minus delta at every decade: the CERTIFICATION BUDGET -- how much
                    floor a certified evaluation may lose before the verdict flips (rule 10's
                    ablation of the margin);
  json:<file>:<key> the per-decade value <key> from an apply1_sigma_*.json (a certified or
                    measured lower bound on the SAME targets' unions), same step construction;
  grid:<file>:<key> a full-grid floor array <key> (length nx) from an apply1_sigma_*.json: every
                    target evaluated at every grid x, since a dominating target is a valid Csikos
                    target at every radius.

The floor construction is crown1_b6dp.py's, line for line: B6 sampled at decades -> the largest
sample at or below each grid node (a non-decreasing step) -> max with the committed F_c ->
flattened beyond 90 deg -> made non-decreasing.  REFUSED decades contribute nothing (rule 11).

Run:  python3 -u chain/apply1_b6dp.py <kT,kM,kF> <mode> [label]
"""
import sys, os, re, json, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import apply1_lib as A
import crown1_lib as K              # READ-ONLY: orientation_gate, verdict
import crown1_b6dp as CB            # READ-ONLY: parse_b6
import cover5a_floor as C5          # READ-ONLY
import extremal2_lib as X           # READ-ONLY

T_WORDS = ("the certified DP optimum minus its certified slop, with the pointwise floor "
           "max(committed F_c, the step floor), is GREATER THAN OR EQUAL TO T(5)")


def floor_rows(c, mode):
    """Returns (rows [(x_deg, value)], refused [x_deg], grid_override or None, description)."""
    rows, refused = CB.parse_b6(c)
    if mode == "crown1":
        return rows, refused, None, "crown1_rank.txt part C B6 (grade: float, n=4e6 MC)"
    if mode.startswith("shift:"):
        dl = float(mode.split(":", 1)[1])
        return [(x, v - dl) for (x, v) in rows], refused, None, \
            "crown1's B6 minus %.2e at every decade (certification-budget ablation)" % dl
    kind, path, key = mode.split(":", 2)
    with open(os.path.join(HERE, path)) as fh:
        J = json.load(fh)
    if kind == "json":
        out, ref = [], []
        for k, rec in sorted(J["decades"].items(), key=lambda kv: float(kv[0])):
            if rec.get("status") != "OK" or rec.get(key) is None:
                ref.append(float(k)); continue
            out.append((float(k), float(rec[key])))
        return out, ref, None, "per-decade '%s' from %s (grade: %s)" % (key, path, J.get("grades", {}).get(key, "UNSTATED"))
    if kind == "grid":
        arr = np.asarray(J["grid"][key], dtype=float)
        return [], [], arr, "full-grid '%s' from %s (grade: %s)" % (key, path, J.get("grades", {}).get(key, "UNSTATED"))
    raise ValueError(mode)


def main():
    c = tuple(int(v) for v in sys.argv[1].split(","))
    mode = sys.argv[2]
    label = sys.argv[3] if len(sys.argv) > 3 else re.sub(r"[^A-Za-z0-9]+", "_", mode).strip("_")
    tag = A.tag_of(c)
    fh = open(os.path.join(HERE, "apply1_b6dp_%s_%s.txt" % (tag, label)), "w")

    def out(s=""):
        fh.write(s + "\n"); fh.flush(); print(s, flush=True)

    for ln in A.header_lines("apply1_b6dp.py",
                             "RULE-7 DUPLICATE of crown1_b6dp.py at (%d,%d)@%.4f deg census %s, floor source '%s'."
                             % (A.D, A.M, A.GD, str(c), mode)):
        out(ln)
    cell = C5.Cell(A.D, A.M, A.GD, c)
    fc = X.species_floor_cos(cell)
    pc = X.Pieces(cell, fc)
    T = cell.T
    out()
    K.orientation_gate(cell, T, out)
    out()
    rows, refused, grid, desc = floor_rows(c, mode)
    out("FLOOR SOURCE: %s" % desc)
    if grid is None:
        out("  parsed %d samples at x = %s deg; REFUSED and contributing NOTHING: %s (rule 11)."
            % (len(rows), ", ".join("%.0f" % r[0] for r in rows),
               ", ".join("%.0f deg" % v for v in refused) if refused else "none"))
        if not rows:
            out("NOT RUN -- no samples.  No verdict (rule 19).")
            out("DONE -- apply1_b6dp terminal marker.")
            return
        b6 = np.zeros(len(cell.xg))
        for (xd, v) in sorted(rows):
            i = cell.at(xd)
            b6[i:] = np.maximum(b6[i:], v)
    else:
        if len(grid) != len(cell.xg):
            raise RuntimeError("grid floor length %d != nx %d" % (len(grid), len(cell.xg)))
        b6 = np.array(grid, dtype=float)
    F = np.maximum.accumulate(np.maximum(cell.Fc, pc.flat_beyond_90(np.clip(b6, 0.0, 1.0 - 1e-15))))
    out()
    out("  x(deg) | committed F_c | step/grid | floor used | cost vs crown1's float B6 step (rule 13)")
    cr, _ = CB.parse_b6(c)
    b6c = np.zeros(len(cell.xg))
    for (xd, v) in sorted(cr):
        i = cell.at(xd)
        b6c[i:] = np.maximum(b6c[i:], v)
    for xd in (25, 30, 35, 40, 45, 50, 55, 60, 70, 80, 89):
        i = cell.at(xd)
        out("  %6.1f | %13.6f | %9.6f | %10.6f | %+.6f" % (xd, cell.Fc[i], b6[i], F[i], b6[i] - b6c[i]))
    out()
    out("HELD: kernel L=2.00 one-species, far cap NONE, obtuse 'true', hole t(2.00), mode cert, "
        "nx=%d, FW ON nsub 64, lever a OFF, lever b ON, species thresholds (2.04, 2.20), n_lens=20000, "
        "ext_floor UNUSED (floors enter as keyed ds_floor arrays), Rmax=2 in every cover call; the "
        "floor is max(committed F_c, the step/grid floor) made non-decreasing and flattened beyond 90 "
        "deg.  Cell d=%d m=%d gamma=%.4f census=(%d,%d,%d).  VARIED: nU in [2400, 38400]; the floor "
        "source '%s'." % (C5.NX, A.D, A.M, A.GD, c[0], c[1], c[2], mode))
    out("TESTED INEQUALITY, IN WORDS: %s = %.9f; 'CLOSES' means it HOLDS." % (T_WORDS, T))
    for nU in (2400, 38400):
        t0 = time.time()
        fa = cell.dp_value(nU, F, "apply1-%s-%d" % (label, nU))
        cv, wh = cell.full_cover(nU, F, "apply1-%s-cover-%d" % (label, nU), Rmax=2)
        ok, marg = K.verdict(cv, T)
        out("  nU=%6d  floor-alone %.6f T | COVER %.6f T -> %s by '%s'  [%.0fs]"
            % (nU, fa / T, cv / T,
               "CLOSES (margin %+.6f T)" % marg if ok else "DOES NOT CLOSE (%+.6f T)" % marg,
               wh, time.time() - t0))
    out()
    out("DONE -- apply1_b6dp terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
