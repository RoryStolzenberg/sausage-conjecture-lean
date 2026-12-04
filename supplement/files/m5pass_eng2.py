#!/usr/bin/env python3
r"""m5pass_eng2.py -- LANE M5PASS.  The pass engine's ROW mode with a CORRECTED orientation gate; everything else is
chain/m5pass_eng.py (content hash e79aebe70fd9aa82), imported READ-ONLY and unchanged: the same walk_pass, the same
leaf certification, the same tables, the same record line.

STATUS: LIVE -- row runner for the rows whose v1 gate aborted (chain/m5pass_PASS.md sec 4).

WHY.  m5pass_eng.tight_gate set its false reference at W' = B - (W - B)/2 with B the bound of the FIRST level of
bound_at_target that cleared the TRUE W (N = 64 cells).  Against W' the engine legitimately refines to N = 256, whose bound
can lie below W' -- a correct discharge, read by the gate as a failed plant.  It fired on 6 of 163 rows (d = 5 x0 = 35.5,
42.5; d = 6 x0 = 42.5), every one before any box was walked (rc 4, no PASS line).  The corrected gate keeps lowering the
false reference below the engine's own latest bound until the engine refuses (at most once per refinement level), and
fails if it never refuses: the comparison under test is then exercised against the engine's FINEST bound.
"""
import os, sys, math, hashlib, resource
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
import m5pass_eng as P
import m5pass_ivk as K
import r1m5b_cert3 as C
import r1m5b_eng as E

ENGINE = "m5pass_eng2"


def content_hash():
    h = hashlib.sha256()
    for fn in ("m5pass_eng2.py",) + P._OWN + C._HASHED + C._DATA:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def tight_gate2(d, x, LTI, X0, X1, XG, WI, cache, SMPN, SMP):
    """returns (ok, code, B, W, steps, Wf_last, B_last): discharged against the TRUE W, then a false reference
    W' = B - (W - B)/2 placed below the engine's latest bound, lowered again each time the engine (legitimately,
    by refining) still discharges; ok iff the engine finally refuses with W' >= 0, within NTRI levels + 1 steps."""
    lo, hi = P.tight_box(x)
    W = C.wq_lo(XG, WI, x)
    cnt = np.zeros(2, dtype=np.int64); res = np.zeros(2)
    cd = np.empty(10); cu = np.empty(10); K.cos_bounds(lo, hi, cd, cu)
    pd = K.certify_pd_iv(E.gram_cos(cu), K.DELTA)

    def run(Wt):
        for which in (6, 8, 7):
            if which == 6 and not pd:
                continue
            if K.b234_iv(lo, hi, cd, cu, LTI, X0, X1, Wt, d, which, cache["X"], cache["C"], cache["MLO"], cache["MUP"], cache["NXT"],
                         cnt, SMPN, SMP, res):
                return which, res[0]
        return 0, res[0]
    code, B = run(W)
    if not code:
        return False, 0, B, W, [], W, B
    steps = []; Bl = B
    for _ in range(K.NTRI.shape[0] + 1):
        Wf = Bl - 0.5 * (W - Bl)
        c2, B2 = run(Wf)
        steps.append((Wf, c2, B2))
        if not c2:
            return Wf >= 0.0, code, B, W, steps, Wf, B2          # B2: the bound of the refused run (its finest level)
        Bl = B2
    return False, code, B, W, steps, Wf, Bl


def mode_row(d, x0, start, count):
    log = lambda s: print(s, flush=True)
    eh = content_hash(); eh1 = P.content_hash()
    fp, fz = P.load_frontier(d, x0)
    X0 = float(fz["X0"]); X1 = float(fz["X1"]); box = int(fz["box"])
    tp = P.lens_table_path(d, x0)
    log("# generator chain/m5pass_eng2.py (row)   CONTENT-HASH %s   (sha256[:16] over m5pass_eng2.py + %s + data %s; WALK-ENGINE "
        "m5pass_eng %s)   FRONTIER %s sha %s   d=%d x0=%.1f   seed %d start %d count %d   LENS-TABLE %s sha %s"
        % (eh, " + ".join(P._OWN + C._HASHED), " + ".join(C._DATA), eh1, os.path.relpath(fp, HERE), P.sha_file(fp), d, x0, P.SEED,
           start, count, os.path.relpath(tp, HERE), P.sha_file(tp)))
    log("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- record of the m = 5 interval pass, chain/m5pass_PASS.md; the walk and "
        "leaf certification are m5pass_eng's, unchanged; only the orientation gate differs (module docstring)")
    log("# TESTED INEQUALITY, IN WORDS: as m5pass_eng: the interval UPPER bound of W_E over the root-extended box is BELOW the certified "
        "LOWER bound of W_{Q_4}(x_lo) (B2/B234), or the box provably holds no code of case (c)")
    log("# HELD (rule 19): as m5pass_eng %s (walk depth %d, node cap %d, seed %d, NTRI %s, DELTA %g, ETA_A %g, ETA_R %g, repair %d levels / "
        "%d nodes, root faces outward, x faces not moved)" % (eh1, P.MAXDEPTH, P.NODECAP, P.SEED, tuple(int(v) for v in K.NTRI), K.DELTA,
                                                              K.ETA_A, K.ETA_R, P.REP_DEPTH, P.REP_NODES))
    if C.content_hash() != P.CERT3_HASH:
        log("REFUSED: r1m5b_cert3 on disk is %s" % C.content_hash()); sys.exit(3)
    zt = np.load(tp)
    if str(zt["engine_hash"]) != eh1:
        log("REFUSED: lens table built by %s, the walk engine is %s" % (zt["engine_hash"], eh1)); sys.exit(3)
    LTI = zt["LTI"]
    LT, XG, WLO, how = P.float_tables(d, X0, X1)
    XGi, WI = K.w_table_iv(d)
    if not np.array_equal(XGi, XG) or LTI.shape != LT.shape:
        log("REFUSED: interval tables do not match cert3's grids"); sys.exit(3)
    rec = P.cert3_lines(d, x0)
    nf = fz["FL"].shape[0]
    perm = np.random.default_rng(P.SEED).permutation(nf)
    cache = K.new_lift_cache()
    SMPN = np.zeros(256, dtype=np.int64); SMP = np.zeros((256, K.NSMP, 8))
    P._seed_numba(start + 7919 * int(round(10 * x0)) + 1000003 * d)
    ok, code, B, W, steps, Wf, Bl = tight_gate2(d, X1, LTI, X0, X1, XG, WI, cache, SMPN, SMP)
    log("# ORIENTATION GATE (S7 i, v2): tight family at x = %.6f deg (slab top), angle faces exact gamma / pi inside the box: interval B234 "
        "code %d (must be 6/7/8) with B_hi %.9f < W_lo %.9f (margin %.3e); false references below the engine's latest bound: %s; final W' "
        "%.9f = the refused run's own (finest-level) bound %.9f - %.3e, REFUSED -> %s"
        % (math.degrees(X1), code, B, W, W - B, "; ".join("W' %.9f -> code %d (B %.9f)" % s for s in steps), Wf, Bl, Bl - Wf,
           "PASS" if ok else "FAIL"))
    if not ok:
        log("GATE FAIL"); sys.exit(4)
    tot = np.zeros(P.NPV, dtype=np.int64); nmis = 0; nnorec = 0; nunrep = 0
    t0 = P.cpu()
    for pos in range(start, min(start + count, nf)):
        i = int(perm[pos])
        out = np.zeros(17); stats = np.zeros(8, dtype=np.int64); pv = np.zeros(P.NPV, dtype=np.int64)
        FAILB = np.zeros((P.NFAIL, 23))
        nfail = P.walk_pass(fz["FL"][i].copy(), fz["FH"][i].copy(), LT, LTI, X0, X1, XG, WLO, WI, d, box, P.MAXDEPTH, P.NODECAP, out, stats, pv,
                            cache["X"], cache["C"], cache["MLO"], cache["MUP"], cache["NXT"], SMPN, SMP, FAILB)
        lv = [int(out[c]) for c in range(1, 10)]
        r3 = rec.get(i)
        if r3 is None:
            tree = "NOREC"; nnorec += 1
        else:
            tree = "MATCH" if (r3[0] == int(out[0]) and r3[1] == lv and r3[2] == int(out[12]) and r3[3] == int(out[16]) and r3[4] == 0
                               and int(out[10]) == 0 and int(out[14]) == 0) else "MISMATCH"
            if tree == "MISMATCH":
                nmis += 1
        nl = sum(lv)
        verdict = "OK" if (pv[P.PV_UNREP] == 0 and pv[P.PV_DIRECT] + pv[P.PV_ALT] + pv[P.PV_REP] == nl and int(out[10]) == 0 and int(out[14]) == 0
                           and tree != "MISMATCH") else "FAIL"
        nunrep += int(pv[P.PV_UNREP])
        log("PASS pos %d idx %d nodes %d leaves %s attempts %d calls %d undischarged %d capped %d | cert3 %s | tree %s | leaves certified "
            "direct %d alt %d repaired %d repnodes %d UNREPAIRED %d face %d evals %d fallbacks %d ownfail %s | %s"
            % (pos, i, out[0], " ".join("%d" % v for v in lv), out[12], out[16], out[10], out[14],
               ("nodes %d leaves %s attempts %d calls %d" % (r3[0], " ".join("%d" % v for v in r3[1]), r3[2], r3[3])) if r3 else "none",
               tree, pv[P.PV_DIRECT], pv[P.PV_ALT], pv[P.PV_REP], pv[P.PV_REPNODES], pv[P.PV_UNREP], pv[P.PV_FACE], pv[P.PV_EVAL], pv[P.PV_FB],
               ",".join("%d:%d" % (c, pv[P.PV_FAILC + c]) for c in range(1, 10) if pv[P.PV_FAILC + c]) or "-", verdict))
        for s in P.fmt_fail(FAILB, nfail):
            log(s)
        tot += pv
    sm = os.path.join(P.LOGS, "smp", "row_d%d_x%.1f_%07d.npz" % (d, x0, start)); os.makedirs(os.path.dirname(sm), exist_ok=True)
    np.savez(sm, SMPN=SMPN, SMP=SMP)
    sys.stderr.write("cpu %.1f s; maxrss %.0f MB\n" % (P.cpu() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024))
    log("# TERMINAL RECORD: ROW COMPLETE positions [%d, %d): tree mismatches %d, no cert3 record %d, UNREPAIRED leaves %d; leaves "
        "direct %d alt %d repaired %d; face %d; kernel evaluations %d fallbacks %d"
        % (start, min(start + count, nf), nmis, nnorec, nunrep, tot[P.PV_DIRECT], tot[P.PV_ALT], tot[P.PV_REP], tot[P.PV_FACE], tot[P.PV_EVAL],
           tot[P.PV_FB]))


if __name__ == "__main__":
    if sys.argv[1] != "row":
        raise SystemExit("m5pass_eng2 has only the row mode")
    mode_row(int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
