#!/usr/bin/env python3
r"""price_subm.py -- lane leansimplex2 (2026-10-09). STATUS: LIVE.

Float pricing of the 11 SUB-m rows of `lem:dp-bounds` (a) at d in [8, 13] (lean/plans/alld.md P3:
(8, 4-6), (9, 4-6), (10, 4-5), (11, 4), (12, 4), (13, 4)) with the regular-simplex floor of
`lem:sub` (simplexgen.Tables at p = min(k, d)) added to Theorem FW's floor, node by node by max.
The DP is lane leandpmid's (lean/cert-gen-mid/dpmid.py, imported READ-ONLY: FamilyMid, install,
the dyadic FW table at piece width 2^-LOGDELTA), against its target (1 + 2.6e-4) T_d at its scale
2^P (P = 48). The SUB floor is read at that scale: f = (2^64 - U_0[Q]) >> (64 - P), Q = m M / J.

Usage: python3 -u price_subm.py <d> <k> --J 600,1200,2400 --M 96000 [--logdelta 14]
Prints one PRICE line per J with the margins FW only / SUB only / FW+SUB, in units of T_d, against
(1 + 2.6e-4) T_d (CLEARS iff >= 0), and the orientation gate of every DP it ran.
"""
import argparse, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "cert-gen-mid"))
import simplexgen as SG  # noqa: E402  (read-only)
import dpmid             # noqa: E402  (read-only; install() rebinds dpgen's globals in THIS process)
import dpgen             # noqa: E402

P = 48


def sub_floors(tb, nodes, J, PP):
    """fSub[i] at scale 2^PP, fSub * 2^(64 - PP) <= 2^64 - U_0[Q_i], Q_i = floor(m_i M / J)."""
    assert tb.M % J == 0
    return [(SG.TWO_P - tb.U[0][m * tb.M // J]) >> (SG.P - PP) for m in nodes]


def run(d, k, J, tb, logdelta):
    dpmid.install(P, 64)
    fam = dpmid.FamilyMid(d, 2, J, 1)
    fam.logdelta = logdelta
    TP = dpgen.TWO_P
    r = fam.row(k, fw=True)
    f_fw = list(r["f"])
    fsub = sub_floors(tb, fam.m, J, P)
    cap = [fam.Cbar[min(fam.m[i] + r["c"][i], J)][1] for i in range(fam.n + 1)]
    out, gates = {}, []
    for mode in ("FW only", "SUB only", "FW+SUB"):
        if mode == "FW only":
            f = f_fw
        elif mode == "SUB only":
            f = [min(cap[i], max(0, fsub[i])) for i in range(fam.n + 1)]
            f[0] = 0
        else:
            f = [min(cap[i], max(f_fw[i], fsub[i])) for i in range(fam.n + 1)]
            f[0] = 0
        r2 = dict(r)
        r2["f"] = f
        r2["a"] = SG.a_from_f(fam, f)
        Pt, St = fam.dp(r2)
        ok, why = dpgen.check_cert(fam, r2, Pt, St)
        v = r2["s"] + Pt[0][r2["js"]] - r2["deltaHi"]
        g1, _ = dpgen.check_cert(fam, r2, Pt, St, target=v + 1)
        g2, _ = dpgen.check_cert(fam, r2, Pt, St, target=v)
        gates.append((not g1) and g2)
        out[mode] = float((v - r2["target"]) / TP / dpmid.T_d(d))
    nmax = max(range(fam.n + 1), key=lambda i: fsub[i] - f_fw[i])
    print("PRICE d=%d k=%d p=%d J=%d step=1 (n=%d bands) M=%d P=%d logdelta=%d: TESTED 'margin = (value - target)/T_d, "
          "target = (1 + 2.6e-4) T_d, CLEARS iff >= 0': FW only %+.5f | SUB only %+.5f | FW+SUB %+.5f; orientation "
          "gate (value+1 FAILS, value PASSES) %s; largest SUB - FW gain %.5f at node %d"
          % (d, k, min(k, d), J, fam.n, tb.M, P, logdelta, out["FW only"], out["SUB only"], out["FW+SUB"],
             "FIRES" if all(gates) else "DID NOT FIRE", (fsub[nmax] - f_fw[nmax]) / TP, nmax))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("d", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--J", default="600,1200,2400")
    ap.add_argument("--M", type=int, default=96000)
    ap.add_argument("--logdelta", type=int, default=14)
    args = ap.parse_args()
    d, k = args.d, args.k
    print("# price_subm.py d=%d k=%d M=%d HELD: step 1, L = 2, P = %d, NSUB 64 (unused by the dyadic FW), simplexgen "
          "P=%d (tables), rho_0 = 3/4, Boole cap, f_0 = 0" % (d, k, args.M, P, SG.P))
    tb = SG.Tables(d, min(k, d), args.M)
    for line in SG.self_check(tb):
        print("  " + line)
    for J in (int(x) for x in args.J.split(",")):
        run(d, k, J, tb, args.logdelta)


if __name__ == "__main__":
    main()
