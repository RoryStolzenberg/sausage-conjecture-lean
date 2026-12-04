#!/usr/bin/env python3
r"""m5pass_eng.py -- LANE M5PASS.  The INTERVAL PASS over the v3 certified m = 5 run (r1m5b_cert3, hash 227431e632f9b52b,
[guard-float]) on the scope the consumer needs: R1 at m = 5, case (c), cell d5-29.h1-nonspanning.m3-d.

STATUS: LIVE -- the pass engine of chain/m5pass_PASS.md (registry shard
chain/registry.d/r1-m5-interval-pass-engine--m5pass.md; spec chain/m5ival_PLAN.md sec 5, S1-S11).

WHAT IT DOES.  For each frontier box (same frontier file, same index, same seed-5 permutation position as its cert3
record line) it re-runs cert3's own float DFS (r1m5b_cert3.test_cert and r1m5b_eng.split_dim, imported READ-ONLY): the
float decisions only SHAPE the tree.  Every leaf is then RE-CERTIFIED in directed-rounding interval arithmetic
(chain/m5pass_ivk.py) on the leaf box with its ROOT FACES PUSHED OUTWARD -- an angle bound equal to fl(acos 3/4) is
replaced by GAMMA_LO <= acos(3/4), an angle bound equal to fl(pi) by PI_HI > pi (S2; the v3 root box excludes exact
gamma and exact pi, #m15).  Per code: 1 CLOSE / 2 NOTC / 9 GAUGE the exact box-bound comparisons; 5 B2 the INTERVAL lens
table (built by mode `slab`, S5) summed upward; 3 NOCONV the integer corner floor(2^10 x certified cos minimum) + the
exact integer routine; 4 NONPSD the float candidates, each bounded in intervals; 6 CORNER / 8 DOM / 7 MIXED the target
built from the CERTIFIED corner (interval cos maxima), PD certified by an enclosed residual, S_2 / S_3 / S_4 by interval
brackets, B_hi < W_lo (W = 4 siglo - ghi, subtraction rounded down).  A leaf that fails its own test is tried against
the whole interval chain; if that fails it is REPAIRED by interval-only splitting (counted); if the repair fails it is
an UNREPAIRED FAILURE, printed with its box (the brief's STOP condition).
TREE IDENTITY (S6): the re-walk must reproduce cert3's record line (nodes, the nine leaf counts, B234 attempts, kernel
calls) exactly; a mismatch is a STOP.  No selection (S4): every leaf of every box.

Modes (python3 -u m5pass_eng.py MODE ...):
  plan                     -> chain/m5pass_logs/plan.txt: rows over the 97 in-scope slabs, sized by RECORDED nodes
  slab   D X0              -> the slab job: build the interval lens table (saved, sha printed), compare it with cert3's
                              float table (diagnostic), re-build the frontier from the root with every leaf above depth K
                              re-certified, and require the rebuilt frontier to EQUAL the frontier file box by box
  row    D X0 START COUNT  -> one row: seed-5 positions [START, START+COUNT); record on stdout
  gates  D                 -> S7 (iv) the interval W table vs the engine's own float evaluator (+ plant), and S7 (v) the
                              tight-family anchor at every scope slab top (+ the W - 0.02 orientation plant)
  check                    -> coverage verdict over every in-scope slab (slab records + row records)
"""
import os, sys, re, glob, math, time, hashlib, resource
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from numba import njit
import r1m5b_cert3 as C
import r1m5b_eng as E
import m5pass_ivk as K
from r1m4read_iv import PI_HI, up, dn

ENGINE = "m5pass_eng"
_OWN = ("m5pass_eng.py", "m5pass_ivk.py", "r1m4read_iv.py")
CERT3_HASH = "227431e632f9b52b"
SEED = 5
LOGS = os.path.join(HERE, "m5pass_logs")
TABLES = os.path.join(HERE, "m5pass_tables")
REC3 = os.path.join(HERE, "r1m5b_rows3_logs")
FR3 = os.path.join(HERE, "r1m5b_cert_logs")
# the consumed scope (coordJ, following chain/m5free_M5FREE.md): slabs x0 = 30.0 .. TOP[d] at d = 5, 6, 7
TOP = {5: 45.5, 6: 45.5, 7: 46.0}
MAXDEPTH = 100          # cert3 rows' walk depth
NODECAP = 2000000       # cert3 rows' node cap (no in-scope box reached it: 0 RESPLIT in scope)
REP_DEPTH = 14          # repair: extra levels below a failed leaf (WORK budget, rule 5)
REP_NODES = 40000       # repair: nodes per failed leaf (WORK budget)
NFAIL = 64              # unrepaired leaves stored per box
GAMF = C.GAM            # fl(acos 3/4): the float root face
PIF = math.pi           # fl(pi): the float root face


def content_hash():
    h = hashlib.sha256()
    for fn in _OWN + C._HASHED + C._DATA:
        with open(os.path.join(HERE, fn), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()[:16]


def cpu():
    r = resource.getrusage(resource.RUSAGE_SELF)
    return r.ru_utime + r.ru_stime


def slabs(d):
    out = []; x = 30.0
    while x <= TOP[d] + 1e-9:
        out.append(round(x, 1)); x += 0.5
    return out


# ------------------------------------------------------------------------------------------ leaf certification
@njit(cache=True)
def extend(lo, hi, lo_e, hi_e):
    """the box with its ROOT faces pushed outward; returns 1 if a face moved."""
    f = 0
    for k in range(11):
        lo_e[k] = lo[k]; hi_e[k] = hi[k]
    for k in range(10):
        if lo[k] == GAMF:
            lo_e[k] = K.GAMMA_LO; f = 1
        if hi[k] == PIF:
            hi_e[k] = PI_HI; f = 1
    return f


@njit(cache=True)
def leaf_iv(lo, hi, code, LTI, X0, X1, W, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
    """re-certify a leaf discharged by cert3 with `code`, by the SAME test in interval arithmetic."""
    if code == 1 or code == 2 or code == 9:
        return E.geom_tests(lo, hi, 1) > 0
    if code == 5:
        return K.b2_iv(lo, hi, LTI, X0, X1, W)
    cd = np.empty(10); cu = np.empty(10)
    K.cos_bounds(lo, hi, cd, cu)
    if code == 3:
        return K.noconv_iv(cd)
    if code == 4:
        return K.nonpsd_iv(lo, hi, cd, cu)
    return K.b234_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, code, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res)


@njit(cache=True)
def test_iv(lo, hi, LTI, X0, X1, W, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
    """the WHOLE interval chain on a box (cert3's order): geometry, B2, NOCONV, NONPSD, then (width <= WMAX, W >= 0)
    CORNER (if the certified corner is certified PD), DOM, MIXED.  Returns the discharging code or 0."""
    c = E.geom_tests(lo, hi, 1)
    if c:
        return c
    if K.b2_iv(lo, hi, LTI, X0, X1, W):
        return 5
    cd = np.empty(10); cu = np.empty(10)
    K.cos_bounds(lo, hi, cd, cu)
    if K.noconv_iv(cd):
        return 3
    if K.nonpsd_iv(lo, hi, cd, cu):
        return 4
    wm = 0.0
    for k in range(10):
        wm = max(wm, hi[k] - lo[k])
    if wm > K.WMAX or not (W >= 0.0):
        return 0
    if K.certify_pd_iv(E.gram_cos(cu), K.DELTA):
        if K.b234_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, 6, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
            return 6
    if K.b234_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, 8, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
        return 8
    if K.b234_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, 7, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
        return 7
    return 0


@njit(cache=True)
def repair(lo0, hi0, LTI, X0, X1, XG, WI, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res, rout):
    """interval-only DFS below a failed leaf (its children only: the leaf itself already failed the chain), split by
    r1m5b_eng.split_dim at the midpoint, at most REP_DEPTH levels and REP_NODES nodes.  True iff every leaf of the repair
    tree is certified.  rout[0] += nodes."""
    stk_lo = np.empty((REP_DEPTH + 2, 11)); stk_hi = np.empty((REP_DEPTH + 2, 11)); stk_d = np.empty(REP_DEPTH + 2, dtype=np.int64)
    kb = E.split_dim(lo0, hi0); mid = 0.5 * (lo0[kb] + hi0[kb])
    sp = 0
    stk_lo[sp] = lo0; stk_hi[sp] = hi0; stk_hi[sp, kb] = mid; stk_d[sp] = 1; sp += 1
    stk_lo[sp] = lo0; stk_hi[sp] = hi0; stk_lo[sp, kb] = mid; stk_d[sp] = 1; sp += 1
    n = 0
    while sp > 0:
        sp -= 1
        lo = stk_lo[sp].copy(); hi = stk_hi[sp].copy(); dd = stk_d[sp]
        n += 1
        if n > REP_NODES:
            rout[0] += n
            return False
        W = C.wq_lo(XG, WI, lo[10])
        if test_iv(lo, hi, LTI, X0, X1, W, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res) > 0:
            continue
        if dd >= REP_DEPTH:
            rout[0] += n
            return False
        kb = E.split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_hi[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_lo[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
    rout[0] += n
    return True


# pv counters (per box / per slab)
PV_DIRECT, PV_ALT, PV_REP, PV_REPNODES, PV_UNREP, PV_FACE, PV_EVAL, PV_FB = 0, 1, 2, 3, 4, 5, 6, 7
PV_FAILC = 10          # PV_FAILC + code: leaves whose OWN interval test failed, by code (then alt / repair)
NPV = 20


@njit(cache=True)
def cert_leaf(lo, hi, code, LTI, X0, X1, XG, WI, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res, pv, FAILB, nfail):
    """certify one cert3 leaf (float box lo, hi, discharge code) on its root-extended box; updates pv; stores an
    unrepaired leaf in FAILB.  Returns the new nfail."""
    lo_e = np.empty(11); hi_e = np.empty(11)
    pv[PV_FACE] += extend(lo, hi, lo_e, hi_e)
    W = C.wq_lo(XG, WI, lo_e[10])
    if leaf_iv(lo_e, hi_e, code, LTI, X0, X1, W, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res):
        pv[PV_DIRECT] += 1
        return nfail
    pv[PV_FAILC + code] += 1
    if test_iv(lo_e, hi_e, LTI, X0, X1, W, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res) > 0:
        pv[PV_ALT] += 1
        return nfail
    rout = np.zeros(1, dtype=np.int64)
    ok = repair(lo_e, hi_e, LTI, X0, X1, XG, WI, d, CX, CC, CMLO, CMUP, CNXT, cnt, SMPN, SMP, res, rout)
    pv[PV_REPNODES] += rout[0]
    if ok:
        pv[PV_REP] += 1
        return nfail
    pv[PV_UNREP] += 1
    if nfail < FAILB.shape[0]:
        FAILB[nfail, :11] = lo_e; FAILB[nfail, 11:22] = hi_e; FAILB[nfail, 22] = code
    return nfail + 1


@njit(cache=True)
def walk_pass(lo0, hi0, LT, LTI, X0, X1, XG, WLO, WI, d, box, maxdepth, maxnodes, out, stats, pv,
              CX, CC, CMLO, CMUP, CNXT, SMPN, SMP, FAILB):
    """r1m5b_cert3.walk_cert's DFS, decision for decision (its float test_cert on its float tables shapes the tree), with
    every leaf re-certified in intervals (cert_leaf).  out[] is walk_cert's out[] exactly; returns the number of
    unrepaired leaves stored."""
    cnt = np.zeros(6, dtype=np.int64)
    kcnt = np.zeros(2, dtype=np.int64)
    res = np.zeros(2)
    nfail = 0
    stk_lo = np.empty((maxdepth + 2, 11)); stk_hi = np.empty((maxdepth + 2, 11)); stk_d = np.empty(maxdepth + 2, dtype=np.int64)
    stk_lo[0] = lo0; stk_hi[0] = hi0; stk_d[0] = 0; sp = 1
    while sp > 0:
        if out[0] >= maxnodes:
            out[14] = 1
            break
        sp -= 1
        lo = stk_lo[sp].copy(); hi = stk_hi[sp].copy(); dd = stk_d[sp]
        out[0] += 1
        if dd > out[11]:
            out[11] = dd
        c = C.test_cert(lo, hi, LT, X0, X1, XG, WLO, d, box, 0, cnt, stats)
        if c > 0:
            out[c] += 1
            nfail = cert_leaf(lo, hi, c, LTI, X0, X1, XG, WI, d, CX, CC, CMLO, CMUP, CNXT, kcnt, SMPN, SMP, res, pv, FAILB, nfail)
            continue
        if dd >= maxdepth:
            out[10] += 1
            continue
        kb = E.split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_hi[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_lo[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
    out[12] += cnt[0]; out[13] += cnt[1]; out[15] += cnt[4]; out[16] += cnt[5]
    pv[PV_EVAL] += kcnt[0]; pv[PV_FB] += kcnt[1]
    return nfail


@njit(cache=True)
def frontier_pass(lo0, hi0, LT, LTI, X0, X1, XG, WLO, WI, d, box, Kd, FL, FH, above, stats, pv,
                  CX, CC, CMLO, CMUP, CNXT, SMPN, SMP, FAILB):
    """r1m5b_cert3.frontier_cert's DFS, decision for decision, with every leaf above depth Kd re-certified in
    intervals.  Returns (number of frontier boxes, unrepaired leaves stored)."""
    cnt = np.zeros(6, dtype=np.int64)
    kcnt = np.zeros(2, dtype=np.int64)
    res = np.zeros(2)
    nfail = 0
    stk_lo = np.empty((Kd + 2, 11)); stk_hi = np.empty((Kd + 2, 11)); stk_d = np.empty(Kd + 2, dtype=np.int64)
    stk_lo[0] = lo0; stk_hi[0] = hi0; stk_d[0] = 0; sp = 1; nf = 0
    while sp > 0:
        sp -= 1
        lo = stk_lo[sp].copy(); hi = stk_hi[sp].copy(); dd = stk_d[sp]
        if dd == Kd:
            if nf >= FL.shape[0]:
                return -1, nfail
            FL[nf] = lo; FH[nf] = hi; nf += 1
            continue
        above[0] += 1
        c = C.test_cert(lo, hi, LT, X0, X1, XG, WLO, d, box, 0, cnt, stats)
        if c > 0:
            above[c] += 1
            nfail = cert_leaf(lo, hi, c, LTI, X0, X1, XG, WI, d, CX, CC, CMLO, CMUP, CNXT, kcnt, SMPN, SMP, res, pv, FAILB, nfail)
            continue
        kb = E.split_dim(lo, hi); mid = 0.5 * (lo[kb] + hi[kb])
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_hi[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
        stk_lo[sp] = lo; stk_hi[sp] = hi; stk_lo[sp, kb] = mid; stk_d[sp] = dd + 1; sp += 1
    above[10] += cnt[0]; above[11] += cnt[1]
    pv[PV_EVAL] += kcnt[0]; pv[PV_FB] += kcnt[1]
    return nf, nfail


# ------------------------------------------------------------------------------------------ inputs
def frontier_path(d, x0):
    return os.path.join(FR3, "fr3_d%d" % d, "x%.1f.npz" % x0)


def load_frontier(d, x0):
    p = frontier_path(d, x0)
    fz = np.load(p)
    if str(fz["hash"]) != CERT3_HASH or str(fz["engine"]) != "r1m5b_cert3":
        raise SystemExit("REFUSED: frontier %s built by %s / %s" % (p, fz["engine"], fz["hash"]))
    return p, fz


def float_tables(d, X0, X1):
    """cert3's float lens table + its W table: the run's own cache (keyed by cert3's hash), else rebuilt by cert3."""
    key = "%s_d%d_%.6f_%.6f" % (C.content_hash(), d, X0, X1)
    p = os.path.join(FR3, "tables", key + ".npz")
    if os.path.exists(p):
        z = np.load(p)
        return z["LT"], z["XG"], z["WLO"], "cert3 cache " + os.path.basename(p)
    LT, XG, WLO = C.setup(d, X0, X1)
    return LT, XG, WLO, "rebuilt by r1m5b_cert3.setup"


def lens_table_path(d, x0):
    return os.path.join(TABLES, "lens_d%d_x%.1f.npz" % (d, x0))


BOX_RE3 = re.compile(r"^BOX pos (\d+) idx (\d+) nodes (\d+) undischarged (\d+) maxdepth (-?\d+) leaves ((?:\d+ ){8}\d+) "
                     r"attempts (\d+) refusals (\d+) fallbacks (\d+) calls (\d+)$")


def cert3_lines(d, x0):
    """idx -> (nodes, leaves[9], attempts, calls, undischarged) from every cert3 row record of the slab (BOX lines of
    records naming cert3's hash).  An index appearing twice is an error."""
    out = {}
    for p in sorted(glob.glob(os.path.join(REC3, "d%d_x%.1f" % (d, x0), "row_*.txt"))):
        L = open(p).read().splitlines()
        if not L or ("ENGINE-HASH %s" % CERT3_HASH) not in L[0]:
            continue
        for l in L[1:]:
            m = BOX_RE3.match(l)
            if not m:
                continue
            i = int(m.group(2))
            if i in out:
                raise SystemExit("cert3 records of d=%d x0=%.1f carry index %d twice" % (d, x0, i))
            out[i] = (int(m.group(3)), [int(v) for v in m.group(6).split()], int(m.group(7)), int(m.group(10)), int(m.group(4)))
    return out


def tight_box(x):
    """the tight family Q_3 u {-q_1} u {eta_5} (r1m5b_eng.TIGHT) in the full gauge as a CLOSED box around the TRUE angles
    (fl(gamma) -> [GAMMA_LO, fl(gamma)], fl(pi) -> [fl(pi), PI_HI], others +-1e-15), at the point x."""
    a = E.canon(np.array(E.TIGHT))
    lo = np.empty(11); hi = np.empty(11)
    for k in range(10):
        lo[k] = a[k] - 1e-15; hi[k] = a[k] + 1e-15
        if a[k] == GAMF:
            lo[k] = K.GAMMA_LO; hi[k] = GAMF
        if a[k] == PIF:
            lo[k] = PIF; hi[k] = PI_HI
    lo[10] = x; hi[10] = x
    return lo, hi


def tight_gate(d, x, LTI, X0, X1, XG, WI, cache, SMPN, SMP):
    """the tight-family box at x discharged by the interval B234 chain against the TRUE W, and NOT against the FALSE
    reference W' = B_hi - (W - B_hi)/2, i.e. W moved down by 1.5 x the measured margin (a fixed shift such as cert3's
    -0.02 would push W below 0 at d = 7, x = 30 deg, where W = 7e-4, and be refused by the W >= 0 guard instead of by
    the comparison under test).  Returns (ok, code, B_hi, W, false_hit, W')."""
    lo, hi = tight_box(x)
    W = C.wq_lo(XG, WI, x)
    cnt = np.zeros(2, dtype=np.int64); res = np.zeros(2)
    cd = np.empty(10); cu = np.empty(10); K.cos_bounds(lo, hi, cd, cu)
    code = 0; B = math.inf
    for which in (6, 8, 7):
        if which == 6 and not K.certify_pd_iv(E.gram_cos(cu), K.DELTA):
            continue
        if K.b234_iv(lo, hi, cd, cu, LTI, X0, X1, W, d, which, cache["X"], cache["C"], cache["MLO"], cache["MUP"], cache["NXT"],
                     cnt, SMPN, SMP, res):
            code = which; B = res[0]; break
        B = min(B, res[0])
    false_hit = 0
    Wf = B - 0.5 * (W - B) if code else W
    for which in (6, 8, 7):
        if which == 6 and not K.certify_pd_iv(E.gram_cos(cu), K.DELTA):
            continue
        if K.b234_iv(lo, hi, cd, cu, LTI, X0, X1, Wf, d, which, cache["X"], cache["C"], cache["MLO"], cache["MUP"], cache["NXT"],
                     cnt, SMPN, SMP, res):
            false_hit = which; break
    return (code in (6, 7, 8) and false_hit == 0 and Wf >= 0.0), code, B, W, false_hit, Wf


def header(log, mode, extra=""):
    log("# generator chain/m5pass_eng.py (%s)   CONTENT-HASH %s   (sha256[:16] over %s + data %s)%s"
        % (mode, content_hash(), " + ".join(_OWN + C._HASHED), " + ".join(C._DATA), extra))
    log("# STATUS: GENERATED-ARTIFACT (regenerate, do not edit) -- record of the m = 5 interval pass, chain/m5pass_PASS.md")
    log("# TESTED INEQUALITY, IN WORDS: a leaf is re-certified when its discharge holds with every rounding OUTWARD on the box with "
        "its root faces pushed outward -- for B2/B234 the interval UPPER bound of W_E over the box is BELOW the certified LOWER "
        "bound of W_{Q_4}(x_lo); for CLOSE/NOTC/GAUGE/NOCONV/NONPSD the box provably holds no code of case (c)")
    log("# HELD (rule 19): float tree = r1m5b_cert3 %s decisions (walk depth %d, node cap %d, seed %d permutation); NTRI %s; "
        "DELTA %g; interval kernel margins ETA_A %g ETA_R %g; lens table cert3's nodes (dtheta %.3f deg, %d x nodes, %d cells); "
        "repair depth %d, repair nodes %d per leaf; root faces fl(acos 3/4) -> GAMMA_LO = %.17g, fl(pi) -> PI_HI = %.17g; "
        "x faces NOT moved (the DP consumes R1 only at grid nodes strictly inside the slabs: chain/m5tfrd_READ.md sec 6)"
        % (CERT3_HASH, MAXDEPTH, NODECAP, SEED, tuple(int(v) for v in K.NTRI), K.DELTA, K.ETA_A, K.ETA_R, math.degrees(C.LT_H), C.LT_NX, C.LT_N,
           REP_DEPTH, REP_NODES, K.GAMMA_LO, PI_HI))


def fmt_fail(FAILB, n):
    s = []
    for i in range(min(n, FAILB.shape[0])):
        s.append("FAILED-LEAF code %d lo %s hi %s" % (int(FAILB[i, 22]), " ".join("%.17g" % v for v in FAILB[i, :11]),
                                                      " ".join("%.17g" % v for v in FAILB[i, 11:22])))
    return s


# ------------------------------------------------------------------------------------------ modes
def mode_slab(d, x0):
    os.makedirs(LOGS, exist_ok=True); os.makedirs(TABLES, exist_ok=True)
    log = lambda s: print(s, flush=True)
    eh = content_hash()
    fp, fz = load_frontier(d, x0)
    X0 = float(fz["X0"]); X1 = float(fz["X1"]); box = int(fz["box"]); Kd = int(fz["K"])
    header(log, "slab", "   FRONTIER %s sha %s   d=%d x0=%.1f" % (os.path.relpath(fp, HERE), sha_file(fp), d, x0))
    if C.content_hash() != CERT3_HASH:
        log("REFUSED: r1m5b_cert3 on disk is %s, not %s" % (C.content_hash(), CERT3_HASH)); sys.exit(3)
    LT, XG, WLO, how = float_tables(d, X0, X1)
    XGi, WI = K.w_table_iv(d)
    if not np.array_equal(XGi, XG):
        log("REFUSED: interval W grid differs from cert3's"); sys.exit(3)
    t0 = cpu()
    LTI = np.zeros(LT.shape)
    K.build_lens_table_iv(d, X0, X1, LT.shape[0], C.LT_NX, C.LT_N, C.LT_H, LTI)
    tt = cpu() - t0
    tp = lens_table_path(d, x0); tmp = tp + ".tmp.npz"
    np.savez(tmp, LTI=LTI, d=d, X0=X0, X1=X1, engine_hash=eh)
    os.replace(tmp, tp)
    nz = LT > 0
    above_f = int(np.sum(LTI > LT)); slack = float(np.min((LT - LTI)[nz])) if nz.any() else math.nan
    log("TABLE %s sha %s: shape %s, built in intervals (S5); float table (%s) vs interval: entries where interval > float %d "
        "(each could cost a B2 repair; diagnostic, not a gate), least slack float - interval %.3e; W table: %d nodes, interval "
        "vs cert3 float W max |diff| %.2e"
        % (os.path.relpath(tp, HERE), sha_file(tp), LT.shape, how, above_f, slack, len(WI), float(np.max(np.abs(WI - WLO)))))
    sys.stderr.write("table %.1f cpu-s\n" % tt)
    # the frontier, re-built from the root with every leaf above depth K re-certified
    cache = K.new_lift_cache()
    SMPN = np.zeros(256, dtype=np.int64); SMP = np.zeros((256, K.NSMP, 8))
    FAILB = np.zeros((NFAIL, 23))
    cap = fz["FL"].shape[0] + 10
    FL = np.empty((cap, 11)); FH = np.empty((cap, 11)); above = np.zeros(13); stats = np.zeros(8, dtype=np.int64)
    pv = np.zeros(NPV, dtype=np.int64)
    lo0 = np.r_[np.full(10, GAMF), X0]; hi0 = np.r_[np.full(10, PIF), X1]
    t0 = cpu()
    nf, nfail = frontier_pass(lo0, hi0, LT, LTI, X0, X1, XG, WLO, WI, d, box, Kd, FL, FH, above, stats, pv,
                              cache["X"], cache["C"], cache["MLO"], cache["MUP"], cache["NXT"], SMPN, SMP, FAILB)
    sys.stderr.write("frontier %.1f cpu-s\n" % (cpu() - t0))
    same = nf == fz["FL"].shape[0] and np.array_equal(FL[:nf], fz["FL"]) and np.array_equal(FH[:nf], fz["FH"]) and np.array_equal(above, fz["above"])
    leaves = int(above[1:10].sum())
    log("FRONTIER K=%d rebuilt: %d boxes vs file %d; boxes EQUAL %s; above-K counts EQUAL %s; above-K leaves %d: certified "
        "directly %d, by another interval test %d, repaired %d (repair nodes %d), UNREPAIRED %d; own-test failures by code %s; "
        "root-face leaves %d; kernel evaluations %d (fallbacks %d)"
        % (Kd, nf, fz["FL"].shape[0], same, np.array_equal(above, fz["above"]), leaves, pv[PV_DIRECT], pv[PV_ALT], pv[PV_REP],
           pv[PV_REPNODES], pv[PV_UNREP], {c: int(pv[PV_FAILC + c]) for c in range(1, 10) if pv[PV_FAILC + c]}, pv[PV_FACE],
           pv[PV_EVAL], pv[PV_FB]))
    for s in fmt_fail(FAILB, nfail):
        log(s)
    sm = os.path.join(LOGS, "smp", "slab_d%d_x%.1f.npz" % (d, x0)); os.makedirs(os.path.dirname(sm), exist_ok=True)
    np.savez(sm, SMPN=SMPN, SMP=SMP)
    ok = same and pv[PV_UNREP] == 0 and pv[PV_DIRECT] + pv[PV_ALT] + pv[PV_REP] == leaves
    log("# TERMINAL RECORD: SLAB %s d=%d x0=%.1f (table sha %s)" % ("PASS" if ok else "FAIL", d, x0, sha_file(tp)))


def mode_row(d, x0, start, count):
    log = lambda s: print(s, flush=True)
    eh = content_hash()
    fp, fz = load_frontier(d, x0)
    X0 = float(fz["X0"]); X1 = float(fz["X1"]); box = int(fz["box"])
    tp = lens_table_path(d, x0)
    header(log, "row", "   FRONTIER %s sha %s   d=%d x0=%.1f   seed %d start %d count %d   LENS-TABLE %s sha %s"
           % (os.path.relpath(fp, HERE), sha_file(fp), d, x0, SEED, start, count, os.path.relpath(tp, HERE), sha_file(tp)))
    if C.content_hash() != CERT3_HASH:
        log("REFUSED: r1m5b_cert3 on disk is %s, not %s" % (C.content_hash(), CERT3_HASH)); sys.exit(3)
    zt = np.load(tp)
    if str(zt["engine_hash"]) != eh:
        log("REFUSED: lens table built by %s, this engine is %s" % (zt["engine_hash"], eh)); sys.exit(3)
    LTI = zt["LTI"]
    LT, XG, WLO, how = float_tables(d, X0, X1)
    XGi, WI = K.w_table_iv(d)
    if not np.array_equal(XGi, XG) or LTI.shape != LT.shape:
        log("REFUSED: interval tables do not match cert3's grids"); sys.exit(3)
    rec = cert3_lines(d, x0)
    nf = fz["FL"].shape[0]
    perm = np.random.default_rng(SEED).permutation(nf)
    cache = K.new_lift_cache()
    SMPN = np.zeros(256, dtype=np.int64); SMP = np.zeros((256, K.NSMP, 8))
    np.random.seed(start + 7919 * int(round(10 * x0)) + 1000003 * d)
    _seed_numba(start + 7919 * int(round(10 * x0)) + 1000003 * d)
    ok, code, B, W, fh, Wf = tight_gate(d, X1, LTI, X0, X1, XG, WI, cache, SMPN, SMP)
    log("# ORIENTATION GATE (S7 i): tight family at x = %.6f deg (slab top), angle faces exact gamma / pi inside the box: interval B234 "
        "code %d (must be 6/7/8) with B_hi %.9f < W_lo %.9f (margin %.3e); vs FALSE W' = %.9f (W moved by %.3e = -1.5 x the margin, "
        "W' >= 0 so the comparison itself is exercised): discharged by code %d (must be 0) -> %s"
        % (math.degrees(X1), code, B, W, W - B, Wf, Wf - W, fh, "PASS" if ok else "FAIL"))
    if not ok:
        log("GATE FAIL"); sys.exit(4)
    tot = np.zeros(NPV, dtype=np.int64); nmis = 0; nnorec = 0; nunrep = 0
    t0 = cpu()
    for pos in range(start, min(start + count, nf)):
        i = int(perm[pos])
        out = np.zeros(17); stats = np.zeros(8, dtype=np.int64); pv = np.zeros(NPV, dtype=np.int64)
        FAILB = np.zeros((NFAIL, 23))
        nfail = walk_pass(fz["FL"][i].copy(), fz["FH"][i].copy(), LT, LTI, X0, X1, XG, WLO, WI, d, box, MAXDEPTH, NODECAP, out, stats, pv,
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
        verdict = "OK" if (pv[PV_UNREP] == 0 and pv[PV_DIRECT] + pv[PV_ALT] + pv[PV_REP] == nl and int(out[10]) == 0 and int(out[14]) == 0
                           and tree != "MISMATCH") else "FAIL"
        nunrep += int(pv[PV_UNREP])
        log("PASS pos %d idx %d nodes %d leaves %s attempts %d calls %d undischarged %d capped %d | cert3 %s | tree %s | leaves certified "
            "direct %d alt %d repaired %d repnodes %d UNREPAIRED %d face %d evals %d fallbacks %d ownfail %s | %s"
            % (pos, i, out[0], " ".join("%d" % v for v in lv), out[12], out[16], out[10], out[14],
               ("nodes %d leaves %s attempts %d calls %d" % (r3[0], " ".join("%d" % v for v in r3[1]), r3[2], r3[3])) if r3 else "none",
               tree, pv[PV_DIRECT], pv[PV_ALT], pv[PV_REP], pv[PV_REPNODES], pv[PV_UNREP], pv[PV_FACE], pv[PV_EVAL], pv[PV_FB],
               ",".join("%d:%d" % (c, pv[PV_FAILC + c]) for c in range(1, 10) if pv[PV_FAILC + c]) or "-", verdict))
        for s in fmt_fail(FAILB, nfail):
            log(s)
        tot += pv
    sm = os.path.join(LOGS, "smp", "row_d%d_x%.1f_%07d.npz" % (d, x0, start)); os.makedirs(os.path.dirname(sm), exist_ok=True)
    np.savez(sm, SMPN=SMPN, SMP=SMP)
    sys.stderr.write("cpu %.1f s; maxrss %.0f MB\n" % (cpu() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024))
    log("# TERMINAL RECORD: ROW COMPLETE positions [%d, %d): tree mismatches %d, no cert3 record %d, UNREPAIRED leaves %d; leaves "
        "direct %d alt %d repaired %d; face %d; kernel evaluations %d fallbacks %d"
        % (start, min(start + count, nf), nmis, nnorec, nunrep, tot[PV_DIRECT], tot[PV_ALT], tot[PV_REP], tot[PV_FACE], tot[PV_EVAL], tot[PV_FB]))


@njit(cache=True)
def _seed_numba(s):
    np.random.seed(s)


def mode_plan(target):
    os.makedirs(LOGS, exist_ok=True)
    lines = []
    tot_nodes = 0; tot_boxes = 0
    for d in (5, 6, 7):
        for x0 in slabs(d):
            fp, fz = load_frontier(d, x0)
            nf = fz["FL"].shape[0]
            rec = cert3_lines(d, x0)
            perm = np.random.default_rng(SEED).permutation(nf)
            miss = [int(i) for i in perm if int(i) not in rec]
            nodes = np.array([rec[int(i)][0] if int(i) in rec else 1000 for i in perm], dtype=np.int64)
            st = 0; acc = 0
            for pos in range(nf):
                acc += int(nodes[pos])
                if acc >= target or pos == nf - 1:
                    lines.append("row %d %.1f %d %d %d" % (d, x0, st, pos + 1 - st, acc))
                    st = pos + 1; acc = 0
            tot_nodes += int(nodes.sum()); tot_boxes += nf
            print("slab d=%d x0=%.1f: %d boxes, %d recorded nodes, %d without a cert3 record" % (d, x0, nf, int(nodes.sum()), len(miss)), flush=True)
    p = os.path.join(LOGS, "plan.txt")
    with open(p + ".tmp", "w") as f:
        f.write("# generator chain/m5pass_eng.py (plan)   CONTENT-HASH %s   rows sized by RECORDED cert3 nodes, target %d per row\n"
                % (content_hash(), target))
        f.write("# STATUS: GENERATED-ARTIFACT; columns: row D X0 START COUNT RECORDED-NODES\n")
        for l in lines:
            f.write(l + "\n")
    os.replace(p + ".tmp", p)
    print("PLAN %d rows over %d boxes, %d recorded nodes -> %s" % (len(lines), tot_boxes, tot_nodes, p))


def main():
    m = sys.argv[1]
    if m == "slab":
        mode_slab(int(sys.argv[2]), float(sys.argv[3]))
    elif m == "row":
        mode_row(int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
    elif m == "plan":
        mode_plan(int(float(sys.argv[2])))
    else:
        raise SystemExit("unknown mode " + m)


if __name__ == "__main__":
    main()
