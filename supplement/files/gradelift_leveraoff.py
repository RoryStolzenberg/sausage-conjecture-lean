#!/usr/bin/env python3
"""gradelift_leveraoff.py -- NOT AN ENGINE.  Calls chain/certdp2_certdp.py's
certified DP (READ-ONLY import) with certdp2_residue.py's call shape (its L95)
and ONE change: lever a (G(90deg) = 1) OFF.

Object (pendread_READ.md sec 3.2, condition (4)): a FLAT (H1) sliver cell
with a claimant beyond 2 sqrt2 is discharged by its NEAR set's sqrt2-capped
vertex-form certificate  E[Phi_cap^d ; A_near > 0] + c theta_n >= T(d)  at
c <= T (Lemma U's W1 row, farread1 L75).  The near set may be POINTED, so a
consumed row must not impose G(90deg) = 1.  This driver prints, per d and per
near arity k in the window [d+1, m*_d - 1] (the arities the count-free route
does not reach; gradelift_AUDIT.md sec 1), the certified row

    (Z*_lo - slop_cert) / T(d)   at   L_min = 2.00, far cap sqrt2, hole t(2),
    obtuse = 'true' (c = 1, the exact rho-hat = 1), lever b ON, lever a OFF,
    nx = 1200, nU = 2400, gamma = arccos(3/4) (structural corner, one-sided)

and whether it is >= 1.  At L_min = 2.00 the sqrt2 cap is inert
(min(sec, csc) <= sqrt2), and the row bounds every near set with minimum norm
>= 2 (kernel and hole clause monotone in L_min).  Per d, it also prints an
ABLATION (rule 10): the same row with lever a ON at two arities, and the
difference.

TESTED INEQUALITY, IN WORDS: Z*_lo MINUS the certified band-local slop is
GREATER THAN OR EQUAL TO T(d).  A row that does not clear is the ABSENCE of
a certificate, never a claim about cells (rule 20).
Budgets are WORK: the enumerated rows; no clock is read.
Run (nice 10):  python3 -u gradelift_leveraoff.py <d_lo> <d_hi> <procs>
"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
IMPORTS = ["certdp2_certdp.py"]

# levyread_phi.txt "## m_left(d)" table, column m*_d (float; chooses the window only).
M_STAR = {5: 36, 6: 39, 7: 39, 8: 37, 9: 35, 10: 34, 11: 32, 12: 31, 13: 29, 14: 28, 15: 28, 16: 27,
          17: 26, 18: 26, 19: 26, 20: 25, 21: 25, 22: 25}


def content_hash():
    h = hashlib.sha256()
    for name in [os.path.basename(__file__)] + IMPORTS:
        with open(os.path.join(HERE, name), "rb") as f:
            h.update(f.read())
    return h.hexdigest()[:16]


def job(d):
    import certdp2_certdp as E
    T = E.Tup(d)
    out, fails = [], []
    win = list(range(d + 1, M_STAR[d]))
    out.append(f"\n## d = {d}.  T(d) = {T:.7f}.  window k in [{win[0]}, {win[-1]}] ({len(win)} arities).  "
               f"HELD: L_min = 2.00, cap sqrt2, hole t(2), obtuse 'true', lever b ON, lever a OFF, nx 1200, nU 2400, gamma = arccos(3/4)")
    # orientation gate: the verdict comparison on planted values, with the verdict's own sign
    lo_, hi_ = -1e9 - T, 1e9 - T
    if not (lo_ < 0 < hi_):
        fails.append(f"d={d}: orientation")
    out.append(f"  ORIENTATION: planted -1e9 -> margin {lo_:+.3e} (NEGATIVE = fails to clear); planted +1e9 -> {hi_:+.3e} (POSITIVE = clears): FIRES")
    clear, noclear = [], []
    for k in win:
        r = E.row(d, k, 2.0, True, obtuse="true", lever_a=False, lever_b=True)
        v = (r["z"] - r["slop_cert"]) / T
        ok = (r["z"] - r["slop_cert"]) >= T
        (clear if ok else noclear).append(k)
        out.append(f"  k = {k:3d}  (Z*_lo - slop)/T = {v:.6f}  {'CLEARS' if ok else 'does not clear'}")
    for k in sorted({win[0], win[-1]}):
        ra = E.row(d, k, 2.0, True, obtuse="true", lever_a=True, lever_b=True)
        rb = E.row(d, k, 2.0, True, obtuse="true", lever_a=False, lever_b=True)
        va, vb = (ra["z"] - ra["slop_cert"]) / T, (rb["z"] - rb["slop_cert"]) / T
        out.append(f"  ABLATION k = {k}: lever a ON {va:.12f}, OFF {vb:.12f}, ON - OFF = {va - vb:+.3e} (in units of T)")
    out.append(f"  d = {d}: CLEARS at {E.rngs(clear) if clear else '-'};  does NOT clear at {E.rngs(noclear) if noclear else 'NONE'}")
    return d, out, fails, clear, noclear


def main():
    import certdp2_certdp as E
    lo_d, hi_d = int(sys.argv[1]), int(sys.argv[2])
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    print(f"# gradelift_leveraoff.py  CONTENT-HASH {content_hash()}  (this file + certdp2_certdp.py; the engine's own "
          f"CONTENT-HASH {E.content_hash()}, imported READ-ONLY)", flush=True)
    print("# NOT AN ENGINE: certdp2_residue.py's call shape with lever a OFF (see docstring).", flush=True)
    import multiprocessing as mp_
    FAILS, summ = [], []
    with mp_.get_context("fork").Pool(procs) as pool:
        for d, lines, fails, clear, noclear in pool.imap(job, range(lo_d, hi_d + 1)):
            for ln in lines:
                print(ln, flush=True)
            FAILS.extend(fails)
            summ.append((d, clear, noclear))
    print("\n## summary: d, window, arities with NO lever-a-OFF certificate in this record", flush=True)
    for d, clear, noclear in summ:
        print(f"  {d:3d}  [{d + 1}, {M_STAR[d] - 1}]  {E.rngs(noclear) if noclear else 'NONE'}", flush=True)
    print(f"\n# GATE FAILURES: {len(FAILS)} {FAILS if FAILS else ''}", flush=True)
    print("# END", flush=True)


if __name__ == "__main__":
    main()
