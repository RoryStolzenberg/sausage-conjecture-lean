"""STATUS: LIVE -- the REPAIRED `localise` bisection, LANE SOAKBANK26.

WHAT IS WRONG WITH THE COMMITTED ONE.  `chain/htpg1_drive.py`'s `localise`
bisects `B` on `[0.0, 0.05]` for 14 rounds and then prints

    B* = hi_b  (bracketed [lo_b, hi_b])

WITHOUT EVER TESTING WHETHER `B = 0.05` CLOSES ANYTHING.  If no bump in the
range closes the census, every probed `mid` fails, `lo_b` climbs to within
0.05/2**14 of the top and `hi_b` stays at exactly 0.05 -- and the function
prints `B* = 0.05000` as though it were a measurement.  That is rule 11's
sentinel clause in its numeric form: `0.05` is a number standing for "no value
exists in the range I looked at", it is admitted by every gate that only
compares numbers, and it is admitted on the FLATTERING side -- a censored cell
reports a SMALLER target than the truth, so a successor instrument sized
against it would be declared sufficient when it is not.  Absence is `None`,
`NaN`, or a raised refusal -- never a number.

WHAT THIS FILE IS.  A version-suffixed namespace COPY under rule 2; the
committed generator is NOT edited and NOT superseded, and every `B*` already
published by `stk31_HT` stands.  This is what the NEXT consumer should call.

HOW IT DIFFERS, EXACTLY, AND WHY THE REPRODUCTION IS EXACT.  One added test and
one raised refusal, both BEFORE the loop.  The bisection loop itself is
character-for-character the committed one, entered with the same `(lo_b, hi_b)`
and running the same 14 rounds, so on any input where the added test PASSES the
sequence of probed `mid` values is identical and the returned `B*` is identical
by construction, not merely by measurement.  Where the added test FAILS the
function raises `BStarOutOfBracket` and returns nothing at all.

The bracket ceiling is a PARAMETER here (`hi0`), not a literal, which is what
lets the refusal be exercised at a cell whose `B*` is known: shrink the ceiling
below the known value and the repaired function must refuse where the committed
one returns the ceiling.

CAPPED AND HELD SETTINGS, printed in every line this file emits (rule 19's
held-parameter clause): the window `[25, 35) deg`, the 14 bisection rounds,
`NX`, `THR`, `HOLE_L` and the `dp_value` keyword set are all inherited from
`chain/htpg1_drive.py` UNCHANGED and are not varied by anything here; `nU`,
`gamma`, the census, `d`, `m` and `hi0` are the varied ones.
"""
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import htpg1_drive as HD          # READ-ONLY: imported, never edited, never copied
S = HD.S


class BStarOutOfBracket(Exception):
    """Raised when the largest bump in the bracket does not close the census.

    Carries no numeric answer, on purpose: there is no B* in the range, and a
    caller that wants one must widen the bracket and pay for it.
    """


def localise_v2(out, nU, gd, c=(1, 1, 5), hi0=0.05, rounds=14):
    """The committed `localise`'s bisection with its bracket ADMISSION repaired.

    Returns `B*` -- the smallest uniform bump on [25, 35) deg that closes this
    census on the certified coverage floor alone -- or raises
    `BStarOutOfBracket` if no bump in `[0, hi0]` closes it.  Never returns a
    bracket endpoint that was not shown to close something.
    """
    D, M = HD.D, HD.M
    T = float(S.T_of(D))
    g = math.radians(gd)
    key, Fds, info = S.ds_floor_G(D, M, g, HD.NX, S.tabof(D), c, HD.THR,
                                  n_lens=20000)
    xg = S.xgrid(g / 2.0, HD.NX, False)
    base = HD.dp_value(D, M, g, nU, False, Fds, key, Fds)

    def value_at(B):
        arr = Fds.copy()
        arr[(xg >= math.radians(25)) & (xg < math.radians(35))] += B
        arr = np.maximum.accumulate(arr)
        return HD.dp_value(D, M, g, nU, False, Fds, key,
                           np.minimum(arr, 1 - 1e-15))

    out("  HELD, not varied by this call: window [25, 35) deg, %d bisection "
        "rounds, NX = %d, THR = %s, HOLE_L = %s, floor n_lens = 20000, the "
        "dp_value keyword set from htpg1_drive.  VARIED: d = %d, m = %d, "
        "gamma = %.4f deg, census %s, nU = %d, bracket top hi0 = %.5f."
        % (rounds, HD.NX, str(HD.THR), HD.HOLE_L, D, M, gd, str(c), nU, hi0))
    out("  base (the coverage floor alone, no ladder): %.6f T" % (base / T))

    # ---- THE REPAIR.  Admission before measurement (rule 11). ---------------
    v_top = value_at(hi0)
    out("  BRACKET ADMISSION TEST, in words: 'the LARGEST bump the bracket "
        "allows, B = %.5f, closes this census on the floor alone', i.e. "
        "value(%.5f) = %.6f T >= 1.000000 T -> %s"
        % (hi0, hi0, v_top / T, "ADMITTED" if v_top >= T else "REFUSED"))
    if not (v_top >= T):
        out("  REFUSED IN WORDS, AND NO NUMBER IS RETURNED: no uniform bump in "
            "[0.00000, %.5f] closes this census, so B* does NOT LIE IN THIS "
            "BRACKET and %.5f is the top of the range I looked at, not a "
            "measurement of anything.  The committed htpg1_drive.localise "
            "would have printed 'B* = %.5f' here (rule 11: absence is a raised "
            "refusal, never a number)." % (hi0, hi0, hi0))
        raise BStarOutOfBracket(
            "no bump in [0, %.5f] closes d=%d m=%d gamma=%.4f census=%s "
            "nU=%d; the largest bump in the bracket reaches only %.6f T"
            % (hi0, D, M, gd, str(c), nU, v_top / T))
    if base >= T:
        out("  NOTE: the floor ALONE already closes this census, so B* = 0 "
            "exactly and no bisection is needed.  (This branch is reported "
            "rather than gated: no cell of stk31_HT reaches it -- all 24 owe a "
            "deficit on the floor-alone instrument -- so it is UNEXERCISED and "
            "this file does not claim it as a tested path, rule 19.)")
        return 0.0
    # ---- END OF THE REPAIR.  Below is the committed loop, unchanged. --------

    lo_b, hi_b = 0.0, hi0
    for _ in range(rounds):
        mid = 0.5 * (lo_b + hi_b)
        arr = Fds.copy()
        arr[(xg >= math.radians(25)) & (xg < math.radians(35))] += mid
        arr = np.maximum.accumulate(arr)
        v = HD.dp_value(D, M, g, nU, False, Fds, key,
                        np.minimum(arr, 1 - 1e-15))
        if v >= T:
            hi_b = mid
        else:
            lo_b = mid
    out("  BISECTION: the SMALLEST uniform bump on [25, 35) deg that closes "
        "this census on the floor alone is B* = %.5f (bracketed [%.5f, %.5f]) "
        "-- that is the target any successor coverage instrument must beat, in "
        "units of the measure G." % (hi_b, lo_b, hi_b))
    return hi_b


def localise_committed_bisection(out, nU, gd, c, hi0=0.05, rounds=14):
    """The COMMITTED behaviour, reproduced here at a PARAMETERISED ceiling, so
    that the two can be run side by side at the same arguments.  This is the
    defect, kept runnable on purpose: it returns `hi_b` with no admission test
    and is what the gate below shows returning a bracket endpoint."""
    D, M = HD.D, HD.M
    T = float(S.T_of(D))
    g = math.radians(gd)
    key, Fds, info = S.ds_floor_G(D, M, g, HD.NX, S.tabof(D), c, HD.THR,
                                  n_lens=20000)
    xg = S.xgrid(g / 2.0, HD.NX, False)
    lo_b, hi_b = 0.0, hi0
    for _ in range(rounds):
        mid = 0.5 * (lo_b + hi_b)
        arr = Fds.copy()
        arr[(xg >= math.radians(25)) & (xg < math.radians(35))] += mid
        arr = np.maximum.accumulate(arr)
        v = HD.dp_value(D, M, g, nU, False, Fds, key,
                        np.minimum(arr, 1 - 1e-15))
        if v >= T:
            hi_b = mid
        else:
            lo_b = mid
    return hi_b, lo_b
