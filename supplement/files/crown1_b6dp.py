#!/usr/bin/env python3
"""STATUS: LIVE -- crown1_b6dp.py, LANE CROWN1 (agent crown1, Opus 5, 2026-09-17).

WOULD A SIX-POINT CONTRACTION FLOOR CLOSE THE TWO BLOCKING CENSUSES?  The payoff question.

crown1_rank.py part C computes B6(x), the largest union any rank-5 target DOMINATING the
all-floors Gram can carry -- the best floor the six-point contraction route could ever deliver,
granted the path argument it does not yet have (crown1_path.py).  This file puts max(F_c, B6)
through the committed DP and the three-instrument cover and reports whether it clears T.

DIRECTION, and it is not symmetric.  B6 is computed by a DESCENT, so the printed values are a
LOWER bound on the true maximum, and the DP is monotone in its floor.  Therefore:
  * CLOSES here  -> the six-point route WOULD close this census if the path argument is supplied.
                    A sound positive signal.
  * DOES NOT CLOSE -> NOT a kill: the true B6 may be higher than the descent found.  It bounds
                    the route from BELOW only, and is reported as such.

B6 is sampled at ten decades; G and every target union are non-decreasing in x, so at a grid node
the largest sampled B6 at or BELOW that node is a valid lower bound there.  Nodes below the first
sample, and censuses' REFUSED rows, contribute NOTHING -- a refusal is never turned into a number
(rule 11).

Run:  python3 -u chain/crown1_b6dp.py <kT,kM,kF>
"""
import sys, os, re, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import crown1_lib as K
import cover5a_floor as C5          # READ-ONLY
import extremal2_lib as X           # READ-ONLY

D, M_, GD = 5, 6, 41.4096


def parse_b6(census):
    """Parse crown1_rank.txt part C.  REFUSED rows are dropped, never defaulted; the parse prints
    what it took and what it skipped, so 'no consumers' and 'I did not look' cannot render alike."""
    txt = open(os.path.join(HERE, "crown1_rank.txt")).read()
    blocks = txt.split("   census ")
    want = str(tuple(census))
    for b in blocks:
        if not b.startswith(want):
            continue
        if "B6(x)" not in b and "x(deg) |  committed F_c |      B6(x)" not in b:
            continue
        rows, refused = [], []
        for line in b.splitlines():
            m = re.match(r"\s+([0-9.]+) \|\s+([0-9.]+) \|\s+([0-9.]+) \|", line)
            if m:
                rows.append((float(m.group(1)), float(m.group(3))))
                continue
            m2 = re.match(r"\s+([0-9.]+) \|\s+([0-9.]+) \|\s+REFUSED", line)
            if m2:
                refused.append(float(m2.group(1)))
        if rows:
            return rows, refused
    return [], []


def main():
    c = tuple(int(v) for v in sys.argv[1].split(","))
    tag = "d%d_m%d_g%s_c%d%d%d" % (D, M_, ("%.4f" % GD).replace(".", "p"), c[0], c[1], c[2])
    fh = open(os.path.join(HERE, "crown1_b6dp_%s.txt" % tag), "w")

    def out(s=""):
        fh.write(s + "\n"); fh.flush(); print(s, flush=True)

    K.header(out, "crown1_b6dp.py",
             "WOULD THE SIX-POINT CONTRACTION ROUTE CLOSE (%d,%d)@%.4f deg census %s?  The committed "
             "DP and cover at max(F_c, B6), where B6 is crown1_rank.py part C's best dominating "
             "rank-5 target union." % (D, M_, GD, str(c)))
    cell = C5.Cell(D, M_, GD, c)
    fc = X.species_floor_cos(cell)
    pc = X.Pieces(cell, fc)
    T = cell.T
    out()
    K.orientation_gate(cell, T, out)
    out()
    rows, refused = parse_b6(c)
    out("SOURCE: chain/crown1_rank.txt part C, census %s.  Parsed %d B6 samples at x = %s deg."
        % (str(c), len(rows), ", ".join("%.0f" % r[0] for r in rows)))
    out("        REFUSED and therefore CONTRIBUTING NOTHING: %s (rule 11)."
        % (", ".join("%.0f deg" % v for v in refused) if refused else "none"))
    if not rows:
        out("NOT RUN -- no B6 samples parsed.  No verdict (rule 19).")
        out("DONE -- crown1_b6dp terminal marker.")
        return
    # non-decreasing step floor from the samples
    b6 = np.zeros(len(cell.xg))
    for (xd, v) in sorted(rows):
        i = cell.at(xd)
        b6[i:] = np.maximum(b6[i:], v)
    F = np.maximum.accumulate(np.maximum(cell.Fc, pc.flat_beyond_90(np.clip(b6, 0.0, 1.0 - 1e-15))))
    out()
    out("  x(deg) | committed F_c |   B6 step | floor used | (B6 below F_c contributes nothing)")
    for xd in (25, 30, 35, 40, 45, 50, 55, 60, 70, 80, 89):
        i = cell.at(xd)
        out("  %6.1f | %13.6f | %9.6f | %10.6f |" % (xd, cell.Fc[i], b6[i], F[i]))
    out()
    out("HELD: kernel L=2.00 one-species, far cap NONE, obtuse 'true', hole t(2.00), mode cert, "
        "nx=%d, FW ON nsub 64, lever a OFF, lever b ON, species thresholds (2.04, 2.20), n_lens=20000, "
        "ext_floor UNUSED (floors enter as keyed ds_floor arrays), Rmax=2 in every cover call; the "
        "floor is max(committed F_c, B6 step) made non-decreasing and flattened beyond 90 deg.  NO "
        "sampling band applies here: B6 is a MAXIMUM over targets from crown1_rank.py part C (each "
        "target's union measured at n=4e6 there), not an envelope over members, so there is no "
        "min-over-K multiple-comparison exposure to guard.  B6 samples used: %d at %s deg; REFUSED "
        "and contributing nothing: %s.  Cell d=%d m=%d gamma=%.4f census=(%d,%d,%d).  VARIED: nU in "
        "[2400, 38400]."
        % (C5.NX, len(rows), "/".join("%.0f" % r[0] for r in rows),
           ("/".join("%.0f" % v for v in refused) if refused else "none"),
           D, M_, GD, c[0], c[1], c[2]))
    out("TESTED INEQUALITY, IN WORDS: the certified DP optimum minus its certified slop, with the")
    out("  pointwise floor max(committed F_c, B6 step), is GREATER THAN OR EQUAL TO T(5) = %.9f." % T)
    for nU in (2400, 38400):
        t0 = time.time()
        fa = cell.dp_value(nU, F, "crown1-b6-%d" % nU)
        cv, wh = cell.full_cover(nU, F, "crown1-b6-cover-%d" % nU, Rmax=2)
        ok, marg = K.verdict(cv, T)
        out("  nU=%6d  B6 floor-alone %.6f T | B6 COVER %.6f T -> %s by '%s'  [%.0fs]"
            % (nU, fa / T, cv / T,
               "CLOSES (margin %+.6f T)" % marg if ok else "DOES NOT CLOSE (%+.6f T)" % marg,
               wh, time.time() - t0))
    out()
    out("  READING, with its direction: B6 comes from a DESCENT, so these are LOWER bounds on what")
    out("  the six-point contraction route could deliver.  A CLOSES verdict is therefore a sound")
    out("  positive signal -- the route would suffice, and what is owed is the PATH argument of")
    out("  crown1_path.py section 2.4.  A DOES NOT CLOSE verdict is NOT a kill of the route.")
    out()
    out("DONE -- crown1_b6dp terminal marker.")
    fh.close()


if __name__ == "__main__":
    main()
