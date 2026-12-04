#!/usr/bin/env python3
r"""subm1_dprows.py -- LANE SUBM1.  The DP rows: Lemma SUB-m's certified floor fed to the
residue's OWN instrument, at the residue's OWN configuration, beside the ceiling.

NOT AN ENGINE.  A DRIVER over the READ-ONLY, FROZEN certified engine chain/mcfloor1e_dp_v2.py
(rule 2: imported byte-identical, neither edited nor copied), mirroring gapfill18_drive.raw()'s
EXACT call shape -- the shape that produced the two no-grade rows' residue -- so that the
no-floor row here MUST reproduce gapfill18_G23_d<d>.txt's nC1 column to the printed digits
(RULER R7; same engine, different driver: a REPRODUCTION ruler, stated as such).  It builds no
bound; every number is the engine's own certified Z*_lo and its own slop_cert, and this file's
only arithmetic is (Z*_lo - slop_cert)/T(d) and the difference columns.

THE OBJECT-IDENTITY ANSWER TO spread1_SPREAD.md sec 3.4's GATING QUESTION, which decides what
this file is.  The residue m in [4, r(d)], d in [5, 13], L_min <= 2.10 is the coverage boundary
of mcfloor1e_dp_v2.dp (front1_FRONT.md sec 1.2; gapfill18_GAPFILL.md sec 1), whose signature
carries `ext_floor` ("an extra pointwise floor on G, maxed with F_FW") and whose FW clause IS
a pointwise floor consumed through fw_floor_idx.  prover1_g2prime.g2prime_dp (the SUBSPACE arm
front1 priced route (2) on) has no floor parameter -- its `oracle` is a CEILING clamp -- but it
is not the instrument whose boundary the residue is.  So the floor IS consumable, by the
successor pattern subcert1_consumer.py established (rule 2: the hook is the frozen engine's
plant; a certified verdict needs the floor as a clause of a successor, with fw_floor_idx's
shadow-feasibility argument re-run -- subcert1 SUBCERT sec 4 re-ran it for Lemma SUB-d and the
argument is IDENTICAL for SUB-m: steps (1)+(2) are 'every gamma-code of arity m has
G_E >= G_{Q_m} >= Glo', which is Lemma SUB-m at m <= d plus this lane's enclosure).

THE ROWS, per residue record (d, m, L_min, far cap) at nU = 2400 (and a 4800 rung):
   A  no floor, lever a OFF   -- gapfill18's own number (RULER R7), and the RULE-10 ABLATION
   B  Glo floor, lever a OFF  -- Lemma SUB-m, valid on BOTH rows (it holds on C_ALL); on the
                                POINTED W1 row this is ALSO the lower edge of the CEILING on
                                every pointwise-floor instrument, because on C_ALL the pointwise
                                class infimum is G_{Q_m} EXACTLY (Q_m is a member)
   C  Ghi floor, lever a OFF  -- the ceiling's UPPER edge; C - B is the enclosure's whole cost
   D  no floor, lever a ON    -- the (H1) row's own free lever (G(90deg) = 1 from 0 in conv);
                                UNSOUND on the pointed row and never quoted for it
   E  Glo floor, lever a ON   -- Lemma SUB-m on the (H1) row
   B4/E4/A4 -- the same at nU = 4800 (the grid rung; gapfill18 sec 3(iii) measured the ladder)
   P2 -- a PLANTED FALSE floor Glo + 0.05 in G, once per d: must MOVE row B, and by how much.

TESTED INEQUALITY, IN WORDS, on every verdict: the certified DP optimum Z*_lo MINUS its
certified slop, divided by T(d), IS GREATER THAN OR EQUAL TO 1 -> CLEARS; otherwise FAILS.
For the W1 row the CEILING verdict is on row C: if C < 1 then no pointwise floor closes the
cell AT THIS GRID (nx = 1200, the stated nU) -- a one-sided kill of the whole family there.

RULE 11: the floor is an EXACT node lookup that RAISES off-grid; absence is a refusal, never a
number.  RULE 13: every reduction's cost printed beside the reduced quantity at every record.
RULE 19: every HELD setting printed on every block; the orientation gate before any row.
"""
import hashlib
import math
import os
import re
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import mcfloor1e_dp_v2 as E                        # READ-ONLY, FROZEN (rule 2)

NX, NSUB, MODE, OBTUSE, LEVER_B = 1200, 64, "cert", "true", True
# gapfill18_drive.raw()'s exact gamma float (radians(degrees(GAMMA_STRUCT))); the floor npz
# carries the same float and the driver REFUSES a mismatch (the grids would differ).
GAM = math.radians(math.degrees(E.GAMMA_STRUCT))
GAM_DEG = math.degrees(GAM)
LS = (2.00, 2.04, 2.10)
CAPS = (False, True)
RESIDUE = {5: (4, 5), 6: (4, 5, 6), 7: (4, 5, 6, 7), 8: (4, 5, 6), 9: (4, 5, 6),
           10: (4, 5), 11: (4,), 12: (4,), 13: (4,)}
PAIRS = [(d, m) for d in sorted(RESIDUE) for m in RESIDUE[d]]
NPZ = os.path.join(HERE, "subm1_qmfloor.npz")
KEEP = []      # every ext_floor closure stays alive: the engine memoises on id(ext_floor)


def content_hash():
    """sha256[:16] over this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    for fn in ("subm1_dprows.py", "mcfloor1e_dp_v2.py"):
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def npz_generator_line():
    """The floor npz is DATA, not a module: its generator's content hash is quoted from the
    generator's own artifact header so the provenance chain is explicit."""
    p = os.path.join(HERE, "subm1_qmcert.txt")
    if not os.path.exists(p):
        return "subm1_qmcert.txt ABSENT"
    with open(p) as f:
        return f.readline().strip()


def say(f, s=""):
    print(s, flush=True)
    f.write(s + "\n")
    f.flush()


def exact_floor(xg, F, name):
    """An ext_floor that is an EXACT NODE LOOKUP and REFUSES any other argument (rule 11)."""
    tab = {float(x): float(v) for x, v in zip(xg, F)}
    assert len(tab) == len(xg), "duplicate x node"

    def ef(x):
        v = tab.get(float(x))
        if v is None:
            raise KeyError("%s: ext_floor called off its grid at x = %r" % (name, x))
        return v
    ef.__name__ = name
    KEEP.append(ef)
    return ef


def shard_rows(d):
    """gapfill18_G23_d<d>.txt's @ROW lines -> {(m, L, cap, nU): nC1}.  Columns from that
    file's own header: @ROW band d m L cap nU tC0 tC1 nC0 nC1 +C +H +b zT sT EX FWb cf clears."""
    p = os.path.join(HERE, "gapfill18_G23_d%02d.txt" % d)
    out = {}
    with open(p) as f:
        for line in f:
            if not line.startswith("@ROW\tG23\t"):
                continue
            c = line.rstrip("\n").split("\t")
            m, L, cap, nU = int(c[3]), float(c[4]), bool(int(c[5])), int(c[6])
            out[(m, L, cap, nU)] = float(c[10])
    return out


_NPZ = None


def floor_arrays():
    global _NPZ
    if _NPZ is None:
        _NPZ = dict(np.load(NPZ))
        if float(_NPZ["gam"]) != GAM:
            raise ValueError("floor npz was tabulated at gamma = %r, this driver runs the DP at "
                             "%r: the x-grids differ; REFUSING (rule 11)" % (float(_NPZ["gam"]), GAM))
    return _NPZ


def raw(d, m, L, cap, nU, la, floor, plant=0.0):
    """The engine's own certified row at the residue's call shape: hole NONE via dp(t=None)
    -- the ONLY entry point to that object (gapfill18_drive.raw) -- lever b ON, FW ON,
    obtuse c = 1, mode cert, nx = 1200."""
    z = floor_arrays()
    xg = z["xg"]
    ef = None
    if floor in ("glo", "ghi"):
        F = z["%s_d%d_m%d" % (floor, d, m)]
        if plant:
            F = np.clip(F + plant, 0.0, 1.0)
        ef = exact_floor(xg, F, "%s_d%d_m%d%s" % (floor, d, m, "+plant" if plant else ""))
    ker = E.Kernel(d, L, cap, OBTUSE)
    r = E.dp(d, m, GAM, None, ker, E.tabof(d), mode=MODE, nx=NX, nU=nU, lever_a=la,
             lever_b=LEVER_B, fw=True, fw_nsub=NSUB, ext_floor=ef)
    r["margin"] = (r["z"] - r["slop_cert"]) / float(E.T_of(d))
    return r


def job(args):
    d, m, L, cap, nU, la, floor, plant = args
    t0 = time.time()
    r = raw(d, m, L, cap, nU, la, floor, plant)
    return (args, r["margin"], r["z"], r["slop_cert"], r["fw_conflict"], r["fw_floormax"],
            time.time() - t0)


def clears(value, target=1.0):
    """IN WORDS: (Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL TO the target -> CLEARS."""
    return value >= target


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--nproc", type=int, default=10)
    ap.add_argument("--out", type=str, default="subm1_dprows.txt")
    ap.add_argument("--no4800", action="store_true")
    ap.add_argument("--ds", type=str, default="", help="restrict to these d (smoke runs)")
    a = ap.parse_args()
    residue = {d: RESIDUE[d] for d in RESIDUE if not a.ds or str(d) in a.ds.split(",")}
    pairs = [(d, m) for d in sorted(residue) for m in residue[d]]
    CH = content_hash()
    f = open(os.path.join(HERE, a.out), "w")
    HELD = ("HELD at every row (rule 19): gamma = %.4f deg (arccos 3/4), obtuse c = 1 "
            "('true'), hole NONE via dp(t=None), lever b ON, FW clause ON, fw_nsub = %d, "
            "mode = cert, nx = %d; VARIED: d, m, L_min in %s, far cap in {none, sqrt2}, "
            "nU in {2400, 4800}, lever a in {OFF, ON}, floor in {none, Glo, Ghi}.  Lever a "
            "is SOUND only on the (H1) row (0 in conv => G(90 deg) = 1) and is never quoted "
            "for the pointed W1 row." % (GAM_DEG, NSUB, NX, LS))
    say(f, "# generator chain/subm1_dprows.py   CONTENT-HASH %s   (sha256[:16] over "
           "subm1_dprows.py + mcfloor1e_dp_v2.py, this file plus every project-local module "
           "it imports, computed at run start)" % CH)
    say(f, "# floor data: chain/subm1_qmfloor.npz, whose generator's own header reads: %s"
        % npz_generator_line())
    say(f, "# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- lifecycle class: "
           "generated.  Dossier: chain/subm1_SUBM.md.")
    say(f, "# NOT AN ENGINE: no bound is built here.  Every number is mcfloor1e_dp_v2's own "
           "certified DP optimum and its own certified slop.  The Glo/Ghi floors enter through "
           "the frozen engine's ext_floor hook, which its docstring calls a plant: a "
           "[certified] verdict on a Glo row rests on subcert1_consumer.py's successor "
           "argument (SUBCERT sec 4), which is identical for SUB-m at m <= d.")
    say(f, "# " + HELD)
    say(f, "# No wall-clock or environment datum in this file (rule 5); runtimes in "
           "chain/subm1_logs/.")
    say(f, "")

    say(f, "== GATE P1 (orientation, rule 19), on the EXACT comparison every verdict uses ==")
    say(f, "   tested inequality, IN WORDS: '(Z*_lo - slop_cert)/T(d) is GREATER THAN OR EQUAL "
           "TO 1' -> CLEARS; otherwise FAILS.")
    g1, g2 = clears(1.0, -1e9), clears(1.0, +1e9)
    say(f, "   value 1.0 vs planted target -1e9 -> %s (want CLEARS); vs +1e9 -> %s (want FAILS)"
        % ("CLEARS" if g1 else "FAILS", "CLEARS" if g2 else "FAILS"))
    if not (g1 and not g2):
        sys.exit("  ABORT: the orientation gate did not fire in both directions.")
    say(f, "   the plant MOVED the verdict across in both directions -> PASS.")
    say(f, "")

    # ----------------------------------------------------------------- the jobs
    shard = {d: shard_rows(d) for d in residue}
    records = [(d, m, L, cap) for d, m in pairs for L in LS for cap in CAPS]
    jobs = []
    for d, m, L, cap in records:
        for la, fl in ((False, "none"), (False, "glo"), (False, "ghi"),
                       (True, "none"), (True, "glo")):
            jobs.append((d, m, L, cap, 2400, la, fl, 0.0))
        if not a.no4800:
            for la, fl in ((False, "none"), (False, "glo"), (True, "glo")):
                jobs.append((d, m, L, cap, 4800, la, fl, 0.0))
    for d in sorted(residue):
        m = residue[d][0]
        jobs.append((d, m, 2.00, False, 2400, False, "glo", 0.05))       # PLANT P2
    say(f, "== %d DP calls over %d residue records x {A,B,C,D,E} at nU = 2400 %s, plus one "
           "planted-floor row per d ==" % (len(jobs), len(records),
                                           "" if a.no4800 else "and {A4,B4,E4} at nU = 4800"))
    with Pool(a.nproc) as pool:
        res = pool.map(job, jobs, chunksize=1)
    R = {}
    for args, margin, z, slop, cf, fmax, secs in res:
        R[args] = dict(margin=margin, z=z, slop=slop, cf=cf, fmax=fmax)
    say(f, "")

    # ------------------------------------------------------------ R7: the ruler
    say(f, "== RULER R7 (RAN): the no-floor row against gapfill18_G23_d<d>.txt's nC1 column at "
           "every residue record, nU = 2400 and (where the shard has the row) 4800.  SAME "
           "ENGINE, DIFFERENT DRIVER -- a reproduction of the call shape, not an independent "
           "value; it can fail on any mis-mirrored setting.  Want: |diff| <= 5e-7 (the "
           "shard prints 6 decimals). ==")
    worst, n_ok, n_abs = 0.0, 0, 0
    for d, m, L, cap in records:
        for nU in (2400, 4800):
            key = (d, m, L, cap, nU, False, "none", 0.0)
            if key not in R:
                continue
            ref = shard[d].get((m, L, cap, nU))
            if ref is None:
                n_abs += 1
                continue
            diff = R[key]["margin"] - ref
            worst = max(worst, abs(diff))
            n_ok += 1
            if abs(diff) > 5e-7:
                say(f, "   MISMATCH d=%d m=%d L=%.2f cap=%d nU=%d: here %.6f shard %.6f diff %+.2e"
                    % (d, m, L, int(cap), nU, R[key]["margin"], ref, diff))
    say(f, "   %d records compared, worst |diff| = %.2e -> %s; %d (record, nU) pairs have no "
           "shard row (the shard runs 4800 only at its probe arities) and are ABSENT from this "
           "ruler, not counted as agreeing."
        % (n_ok, worst, "MATCH at every record" if worst <= 5e-7 else "MISMATCH -- STOP", n_abs))
    if worst > 5e-7:
        sys.exit("  ABORT: R7 -- this driver does not reproduce gapfill18's rows.")
    say(f, "")

    # ------------------------------------------------------------ P2: the plant
    say(f, "== PLANT P2: a FALSE floor Glo + 0.05 in G (clipped to 1), once per d at (m, L, cap) "
           "= (first residue arity, 2.00, none), nU = 2400, lever a OFF.  What it MOVED, in T. ==")
    for d in sorted(residue):
        m = residue[d][0]
        kb = (d, m, 2.00, False, 2400, False, "glo", 0.0)
        kp = (d, m, 2.00, False, 2400, False, "glo", 0.05)
        mv = R[kp]["margin"] - R[kb]["margin"]
        say(f, "   d=%2d m=%d: row B %.6f -> planted %.6f, MOVED %+.6f T -> %s"
            % (d, m, R[kb]["margin"], R[kp]["margin"], mv,
               "the floor is a live coordinate" if mv > 1e-6 else
               "NON-DISCRIMINATING -- the floor did not move the DP; REFUSE a verdict at this d"))
        if mv <= 1e-6:
            sys.exit("  ABORT: P2 did not move the object at d = %d." % d)
    say(f, "")

    # --------------------------------------------- rule 13: the max(F_FW, .) step
    say(f, "== RULE 13, the max(F_FW, .) step, per (d, m): nodes where Glo EXCEEDS the engine's "
           "own certified F_FW (the engine's max takes F_FW elsewhere), and the extreme "
           "differences in G.  Also the engine's fw_conflict (floor above ceiling -- with a "
           "true floor it cannot happen) and fw_floormax on row B at (2.00, none). ==")
    z = floor_arrays()
    xg = z["xg"]
    for d, m in pairs:
        F = E.fw_floor_G(d, m, GAM, NX, NSUB, E.tabof(d), lever_a=False)
        glo = z["glo_d%d_m%d" % (d, m)]
        dif = glo - F
        kb = (d, m, 2.00, False, 2400, False, "glo", 0.0)
        say(f, "   d=%2d m=%d: Glo > F_FW at %4d / 1200 nodes; max(Glo - F_FW) = %+.6f at x = "
               "%6.2f deg; min = %+.6f at x = %6.2f deg; fw_conflict = %d, fw_floormax = %d"
            % (d, m, int((dif > 0).sum()), dif.max(), math.degrees(xg[int(dif.argmax())]),
               dif.min(), math.degrees(xg[int(dif.argmin())]), R[kb]["cf"], R[kb]["fmax"]))
    say(f, "")

    # ----------------------------------------------------------------- the tables
    say(f, "== THE ROWS.  %s ==" % HELD)
    say(f, "   Columns: A = no floor, a OFF (gapfill18's number; the RULE-10 ABLATION of B);  "
           "B = Glo, a OFF (Lemma SUB-m; on the W1 row ALSO the ceiling's lower edge);  "
           "C = Ghi, a OFF (the ceiling's upper edge);  D = no floor, a ON;  E = Glo, a ON;  "
           "then the 4800 rung.  Costs: 'SUB-m' = B - A (the clause's worth), 'encl' = C - B "
           "(the enclosure's whole price), 'a' = E - B (lever a's worth on top of SUB-m), "
           "'nU' = B4 - B.  Verdicts: W1-CEIL on C (C < 1 => NO pointwise floor closes the "
           "pointed cell at this grid); H1-SUBm on E.")
    hdr = ("   %2s %2s %5s %5s | %9s %9s %9s %9s %9s | %8s %8s %8s | %9s %9s %9s %8s | %-9s %-9s"
           % ("d", "m", "L", "cap", "A", "B", "C", "D", "E", "SUB-m", "encl", "a",
              "A4", "B4", "E4", "nU", "W1-CEIL", "H1-SUBm"))
    summary = {}
    for d in sorted(residue):
        say(f, "")
        say(f, "--- d = %d ---" % d)
        say(f, hdr)
        for m in residue[d]:
            for L in LS:
                for cap in CAPS:
                    g = lambda nU, la, fl: R.get((d, m, L, cap, nU, la, fl, 0.0), {}).get("margin", float("nan"))
                    A, B, C, D, Ev = g(2400, False, "none"), g(2400, False, "glo"), g(2400, False, "ghi"), g(2400, True, "none"), g(2400, True, "glo")
                    A4, B4, E4 = g(4800, False, "none"), g(4800, False, "glo"), g(4800, True, "glo")
                    in_res = (shard[d].get((m, L, cap, 2400), 1.0) < 1.0)
                    w1 = "DEAD" if C < 1.0 else "alive"
                    h1 = "CLEARS" if clears(Ev) else "FAILS"
                    say(f, "   %2d %2d %5.2f %5s | %9.6f %9.6f %9.6f %9.6f %9.6f | %+8.6f %+8.6f %+8.6f | %9.6f %9.6f %9.6f %+8.6f | %-9s %-9s%s"
                        % (d, m, L, "sqrt2" if cap else "none", A, B, C, D, Ev, B - A, C - B, Ev - B,
                           A4, B4, E4, B4 - B, w1, h1, "" if in_res else "   (not in residue: A clears)"))
                    say(f, "@SUBM\t%d\t%d\t%.2f\t%d\t%d\t%.6f\t%.6f\t%.6f\t%.6f\t%.6f\t%.6f\t%.6f\t%.6f\t%d\t%s\t%s"
                        % (d, m, L, int(cap), 2400, A, B, C, D, Ev, A4, B4, E4, int(in_res), w1, h1))
                    if in_res:
                        s = summary.setdefault((d, m), dict(Cmax=-1.0, Emax=-1.0, Bmin=9.0, Emin=9.0, n=0, w1dead=0, h1clear=0))
                        s["n"] += 1
                        s["Cmax"] = max(s["Cmax"], C)
                        s["Emax"] = max(s["Emax"], Ev)
                        s["Bmin"] = min(s["Bmin"], B)
                        s["Emin"] = min(s["Emin"], Ev)
                        s["w1dead"] += int(C < 1.0)
                        s["h1clear"] += int(clears(Ev))
    say(f, "")
    say(f, "== SUMMARY over the RESIDUE records of each (d, m) (those where gapfill18's nC1 < 1 "
           "at nU = 2400): how many of the record's configurations the W1 ceiling is DEAD at "
           "(C < 1) and how many the (H1) SUB-m+a row CLEARS at.  A (d, m) closes on a row "
           "only if it clears at EVERY residue configuration of that row. ==")
    say(f, "   %2s %2s %4s | %-32s | %-32s" % ("d", "m", "recs", "W1 row: ceiling C (max over recs), DEAD at", "H1 row: E (min over recs), CLEARS at"))
    for (d, m), s in sorted(summary.items()):
        say(f, "   %2d %2d %4d | C_max = %.6f, DEAD at %d/%d          | E_min = %.6f, CLEARS at %d/%d"
            % (d, m, s["n"], s["Cmax"], s["w1dead"], s["n"], s["Emin"], s["h1clear"], s["n"]))
    say(f, "")
    say(f, "== RULE 23: THE RULERS AND PLANTS THAT RAN ==")
    say(f, "   RULER R7 (gapfill18's nC1 at every residue record) ....... RAN, %d records" % n_ok)
    say(f, "   PLANT P1 (orientation) .................................. RAN")
    say(f, "   PLANT P2 (false floor +0.05, once per d) ................ RAN, %d rows" % len(residue))
    say(f, "   ABLATION (rule 10): column A beside every B ............. RAN, every record")
    say(f, "   ABSENT: no independent DP implementation exists in this campaign; the DP value "
           "carries no cross-lane ruler beyond R7's reproduction.  Stated, not omitted.")
    say(f, "")
    say(f, "SCOPE: gamma = %.4f deg; %d (d, m) pairs; L_min in %s; both far caps; hole NONE; "
           "nU in {2400%s}; nx = 1200; lever b ON; obtuse c = 1; FW ON; nothing else."
        % (GAM_DEG, len(pairs), LS, "" if a.no4800 else ", 4800"))
    f.close()


if __name__ == "__main__":
    main()
