"""d29 -- price the F-rung residue at d = 29 (STRAT-REVIEW SS3.1).

Driver over eth26_capbnd / eth24_frung, read-only imports, families
unchanged from the d = 5 map so the rows are comparable.  The one input the
d = 5 engine lacks at d = 29 is the Rogers ratio K(d)/(2 sigma_d):
eth26_capbnd.ROGERS stops at d = 12.  It is supplied here (in memory; their
file is not edited) from d29_sigma.py's Plackett-chain value.

NOTE on the ROGERS provenance: eth26's table entries trace to literature
sigma values (sigma_5 = 0.5252); the project's certified sigma_5 = 0.52570
is LARGER, so those ratios are ~0.2-2.6 % flattering.  d29_sigma agrees with
the certified sigma_5/sigma_6 intervals exactly and is what is used here.

Coverage discipline (ENGINE-REGISTRY failure class): at d = 29 a greedy
"saturated" shell is far sparser relative to the true kissing number than
the same construction at d = 5, so the dense end of this map is even less
enumerative than the d = 5 one -- read the `true F` and vol columns as
"where the sampled mass is", never as a floor.  The honest dense anchor is
the D29 lattice row (exact configuration), plus (L3-K)'s certification,
which already covers every equal-length cell at d = 29.
"""

import argparse
import math

import numpy as np

import eth24_frung as fr                   # read-only import
import eth26_capbnd as cb                  # read-only import


def dn_minimal(d):
    """The minimal-vector shell of D_d, scaled to minimal distance 2: all
    (+-1, +-1, 0, ..) pairs, 2d(d-1) vectors (1624 at d = 29).

    eth24_frung.dn_lattice enumerates itertools.product over Z^d, which is
    7^d points -- fine at d = 5 (its 370-point cell includes the norm^2 4, 6
    shells), unusable at d = 29 (3e24 iterations; found hung, killed).  At
    d = 29 the outer shells are also astronomically many (norm^2 = 6 alone
    is ~1.5e7 vectors), so the honest exact-configuration dense anchor here
    is the kissing shell itself.  Equal-length L = 2, hence inside (L3-K)'s
    certified scope already -- this row is measurement, not obligation.
    """
    rows = []
    for i in range(d):
        for j in range(i + 1, d):
            for si in (1.0, -1.0):
                for sj in (1.0, -1.0):
                    v = np.zeros(d)
                    v[i], v[j] = si, sj
                    rows.append(v)
    return math.sqrt(2.0) * np.array(rows)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, default=29)
    ap.add_argument("--n", type=int, default=400_000)
    ap.add_argument("--seed", type=int, default=26290803)
    ap.add_argument("--rogers", type=float, default=None,
                    help="K(d)/(2 sigma_d); from d29_sigma.py")
    ap.add_argument("--quick", action="store_true",
                    help="skip the slow cluster/shell families")
    ap.add_argument("--sections", default="eq,sparse,dense,shell,cluster",
                    help="comma list: eq,sparse,dense,shell,cluster")
    ap.add_argument("--psis", type=float, nargs="+",
                    default=[30.0, 60.0, 90.0, 120.0, 150.0])
    ap.add_argument("--lfars", type=float, nargs="+", default=[2.5, 3.0, 5.0])
    ap.add_argument("--shellLs", type=float, nargs="+",
                    default=[2.0, 2.2, 2.5, 3.0, 4.0, 6.0])
    a = ap.parse_args()
    sec = set(a.sections.split(","))
    d = a.d
    if a.rogers is not None:
        cb.ROGERS[d] = a.rogers

    T = fr.target(d)
    print("d=%d  target 2/K(d) = %.6f  Rogers ratio = %s  "
          "cap-threshold arccot(d/(d-1)) = %.2f deg"
          % (d, T, cb.ROGERS.get(d), math.degrees(math.atan((d - 1) / d))))
    print("  CAP/CAP+ [proof-modulo-capform] and Rog-LOSS are lower bounds "
          "on true F; >= 1 closes.")

    if "eq" in sec:
        print("-- equality case and neighbourhood --")
        cb.report("chain L=2 (equality)", d, fr.chain(d), a.n, a.seed)
        cb.report("chain L=3", d, fr.chain(d, 3.0), a.n, a.seed)
        for al in (90.0, 75.0, 60.0):
            for L3 in (2.0, 3.0):
                if L3 < 4 * abs(math.cos(math.radians(al))) - 1e-9:
                    continue
                cb.report("chain+1 alpha=%g L3=%g" % (al, L3), d,
                          fr.chain_plus(d, al, L3, 1), a.n, a.seed)

    if "sparse" in sec:
        print("-- sparse end --")
        for R in (2.0, 3.0, 6.0, 20.0):
            cb.report("cross-polytope R=%g" % R, d, cb.cross(d, R),
                      a.n, a.seed)
        for R in (4.0, 40.0):
            cb.report("eth23 60deg R=%g" % R, d, fr.eth23_family(d, 60.0, R),
                      a.n, a.seed)

    if "dense" in sec:
        print("-- dense/buried end (exact configuration) --")
        Y = dn_minimal(d) if d > 8 else fr.dn_lattice(d)
        cb.report("D%d minimal shell" % d, d, Y, a.n, a.seed)

    if a.quick:
        return

    if "shell" in sec:
        print("-- shell sweep, common length --")
        for L in a.shellLs:
            cb.report("shell L=%g" % L, d, cb.shell_code(d, L, 1), a.n, a.seed)

    if "cluster" in sec:
        print("-- intermediate regime: L=2 cluster in a cap + far shell --")
        for psi in a.psis:
            for Lfar in a.lfars:
                cb.report("cluster psi=%g + shell @%g" % (psi, Lfar), d,
                          cb.cluster_far(d, psi, Lfar), a.n, a.seed)


if __name__ == "__main__":
    main()
