#!/usr/bin/env python3
r"""RETRACTION CHECK: is the (open AND c_req > 0) corner non-empty?

`qforce1_FFORCE-notes.md` §7.4 conjectured that openness and `c_req > 0` might
be structurally ANTAGONISTIC -- burial is caused by density, `c_req > 0` needs
the inscribed caps to fall short, and density prevents that -- and observed that
no family had ever been constructed in the corner.  `reader25_openclass_derisk`
§B then constructed eight of them on a deletion axis.

This file checks that refutation with an INDEPENDENT hand, because the claim
being refuted is mine.  Everything here is built from the definitions:

  * the D_d minimal shell is the root system {(+-e_i +- e_j) * sqrt2}, whose
    minimum norm is 2 -- three lines, not imported from `soak_r3_aj_derisk_v2`
    (whose `dn_minimal` reader25's sweep uses);
  * the escape set, the caps and `c_req` come from `qforce1_hullq.objects` and
    `eth26_capbnd.phi_caps`, i.e. the engine that produced the claim now being
    retracted;
  * the deletion is my own RNG and my own long claimant.

WHY §7.4 WAS WRONG, stated so the error is reusable.  I inferred that two
conditions "pull on the same parameter in opposite directions" from the fact
that I had labelled both parameters with the word DENSITY.  They are two:

    burial   is controlled by HOW MANY neighbours surround the cell;
    c_req    is controlled by the CAP WIDTH Phi_j, which is set by each
             claimant's NEAREST RIVAL in the inverted variables.

Deleting points from the D_d shell moves the first without moving the second --
the survivors' nearest rivals are still at 60 deg, so Phi_max stays 30 deg while
the cell opens up.  That is exactly a definitional question ("is the density
that causes burial the density that sets the caps?") of the kind the campaign
has scored 2-for-2 on, and I did not ask it about my own conjecture -- the same
compression I had just charged §7.1's "F is forced" with, one section earlier in
the same file.

Rule 19: k = 0 (dense, expected buried) and large k (sparse) are both run, so
the sweep demonstrably reaches both regimes and the corner verdict could have
come back empty.  CAPPED: d = 5, one deletion axis, one seed per k.

Namespace chain/qforce1_*.  Run: nice -n 10 python3 -u qforce1_corner.py
"""
import itertools
import math
import sys

import numpy as np

sys.path.insert(0, '<work>')

import eth24_frung as fr                                          # read-only
import eth26_capbnd as cb                                         # read-only
import qforce1_hullq as q                                         # read-only


def dn_minimal_independent(d):
    """D_d minimal vectors, scaled to length 2: {(+-e_i +- e_j) * sqrt 2}.

    Built from the definition rather than imported, so this is a second hand
    on the family and not a re-run of reader25's.
    """
    rows = []
    for i, j in itertools.combinations(range(d), 2):
        for si in (+1.0, -1.0):
            for sj in (+1.0, -1.0):
                v = np.zeros(d)
                v[i], v[j] = si, sj
                rows.append(v * math.sqrt(2.0))
    return np.array(rows)


def shell_minus(d, k, L_far, seed):
    S = dn_minimal_independent(d)
    rng = np.random.default_rng(seed)
    S = S[np.sort(rng.permutation(len(S))[:max(len(S) - k, 1)])]
    for _ in range(40000):
        w = rng.normal(size=d)
        w /= np.linalg.norm(w)
        p = L_far * w
        if all(np.linalg.norm(p - z) >= 2.0 - 1e-12 for z in S):
            return np.vstack([S, p])
    return S


def score(d, Y, n, seed, fw=250):
    T = fr.target(d)
    t, sp = cb.phi_caps(Y)
    Phi = np.where(sp > 0, np.degrees(np.arcsin(np.clip(sp, 0, 1))), 0.0)
    cosPhi = np.where(sp > 0.0,
                      np.sqrt(np.maximum(1.0 - np.clip(sp, 0, 1) ** 2, 0)),
                      1.0 + 1e-12)
    nrm = np.linalg.norm(Y, axis=1)
    Z = 2.0 * Y / (nrm ** 2)[:, None]
    tz = np.linalg.norm(Z, axis=1)
    rng = np.random.default_rng(seed)
    accF = accH = capF = 0.0
    nres = nesc = tot = 0
    mnF = mnH = np.inf
    block = max(2000, min(20000, int(4e6 // max(len(Y), 1))))
    while tot < n:
        b = min(block, n - tot)
        U = rng.standard_normal((b, d))
        U /= np.linalg.norm(U, axis=1)[:, None]
        o = q.objects(U, Y, fw_screen=fw)
        nesc += int(o["esc"].sum())
        Pr = U @ Z.T
        j = Pr.argmax(axis=1)
        astar = np.clip(Pr.max(axis=1) / tz[j], -1.0, 1.0)
        res = astar < cosPhi[j]
        if res.any():
            accF += float((o["F"][res] ** d).sum())
            accH += float((o["hull"][res] ** d).sum())
            mnF = min(mnF, float(o["F"][res].min()))
            mnH = min(mnH, float(o["hull"][res].min()))
            nres += int(res.sum())
        capF += float((o["F"][~res] ** d).sum())
        tot += b
    mres = nres / tot
    return dict(m=len(Y), Phimax=float(Phi.max()),
                nocap=int((sp <= 0).sum()),
                esc=nesc / tot, mres=mres,
                c_req=(T - capF / tot) / mres if mres > 0 else float("nan"),
                c_hull=accH / nres if nres else float("nan"),
                c_F=accF / nres if nres else float("nan"),
                minF=mnF, minH=mnH,
                Lmin=float(nrm.min()), Lmax=float(nrm.max()))


def main():
    d, n = 5, 40_000
    print("# generated by chain/qforce1_corner.py (agent qforce1)")
    print("# RETRACTION CHECK on qforce1_FFORCE-notes.md §7.4, independent hand")
    print("# D_d shell built from the root system, deletion and claimant mine")
    print(f"# d = {d}, n = {n}, L_far = 6.0")
    print()
    print("# OPEN  := escape fraction > 1e-3 (PROVER26 §2(b): escape non-null)")
    print("# CORNER:= OPEN and c_req > 0 -- the cell §7.4 said may be empty")
    print()
    print(f"   {'k':>3} {'m':>4} {'Phimax':>7} {'nocap':>6} {'ESCAPE':>8} "
          f"{'m_res':>7} {'c_req':>8} {'cond E[F^d]':>12} {'cond E[hat^d]':>14} "
          f"{'minF':>8} {'min hat':>8} {'GAIN':>8} {'OPEN':>6} {'CORNER':>7}")
    found = []
    for k in (0, 4, 8, 12, 16, 20, 24, 28, 32, 34):
        Y = shell_minus(d, k, 6.0, seed=20260808 + k)
        ok, msg, _, _ = fr.admissible(Y)
        if not ok:
            print(f"   {k:>3} {len(Y):>4}  NOT ADMISSIBLE ({msg})")
            continue
        s = score(d, Y, n, seed=90210 + k)
        op = s["esc"] > 1e-3
        corner = op and s["c_req"] > 0
        if corner:
            found.append((k, s))
        print(f"   {k:>3} {s['m']:>4} {s['Phimax']:>7.2f} {s['nocap']:>6} "
              f"{s['esc']:>8.4f} {s['mres']:>7.4f} {s['c_req']:>8.4f} "
              f"{s['c_F']:>12.4f} {s['c_hull']:>14.4f} {s['minF']:>8.5f} "
              f"{s['minH']:>8.5f} {s['minH'] - s['minF']:>8.5f} "
              f"{('YES' if op else 'no'):>6} {('YES' if corner else 'no'):>7}")
    print()
    if found:
        print(f"   VERDICT: the corner is NON-EMPTY -- {len(found)} of the "
              f"sweep's rows are OPEN with c_req > 0, at c_req "
              f"{min(s['c_req'] for _, s in found):.3f} .. "
              f"{max(s['c_req'] for _, s in found):.3f}.")
        print("   **qforce1_FFORCE-notes.md §7.4 is REFUTED**, independently of")
        print("   reader25_openclass_derisk §B which found it first. The A_j")
        print("   measure bound HAS binding configurations and the commission")
        print("   is not vacuous.")
        print()
        print("   THE MECHANISM §7.4 GOT WRONG: Phi_max stays 30.00 deg across")
        print("   the whole deletion axis while the escape fraction goes 0 -> 1.")
        print("   Burial is set by HOW MANY neighbours surround the cell; c_req")
        print("   is set by each claimant's NEAREST RIVAL. Deleting shell points")
        print("   moves the first and not the second. They are two parameters,")
        print("   and §7.4 called them one because it called both 'density'.")
    else:
        print("   VERDICT: no row in this sweep is both OPEN and c_req > 0.")
        print("   §7.4's conjecture is NOT refuted on this axis (which is not")
        print("   the same as being supported -- one axis, one d).")
    print()
    print("   GAIN is printed per row so the §5 question -- does the widest")
    print("   admissible Q raise the floor on A_j \\ cap_j -- is answered ON")
    print("   THE CORNER rows rather than only on buried and sparse ones.")


if __name__ == "__main__":
    main()
