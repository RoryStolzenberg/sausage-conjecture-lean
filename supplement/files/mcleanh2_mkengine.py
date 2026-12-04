#!/usr/bin/env python3
"""STATUS: LIVE -- helper mcleanh2 (lane mclean) generator, 2026-10-06.  Writes namespace copies of eqclose's
LEAF-SLACK engines at the v2 level (EXACT rational pointed-leaf slack), for the k = 4 tree records that
Supplement S.9 consumes (strictness of the pointed-list certificates at (5,4), (6,4)(B), (7,4)(B)).

Every substitution is eqclose's own (chain/eqclose_mkengine.py, imported READ-ONLY: ACC, TREE_OLD/NEW, the shim
text, EXACT_FNS, patch).  The in-memory pipeline below is checked against eqclose's committed outputs before
anything is written (REFUSES on a mismatch):

  ptinst_t6tree_r1.py  --tree_v1-->  == eqclose_t6tree_slack.py   (byte-identical)
                       --v2------->  == eqclose_t6tree_slack2.py  (byte-identical)

Outputs (regenerate, do not edit):
  mcleanh2_t6tree_slack2.py   byte copy of eqclose_t6tree_slack2.py (route-1, parent fda15d40f905bf68)
  mcleanh2_v4e1tree_slack2.py tree_v1 + v2 applied to v4e1_t6tree_v4e.py (d9e377a828deaaa6, derive1's engine)
  mcleanh2_pf2tree_slack2.py  v2 applied to eqclose_pf2tree_slack.py (parent pointfix2_pltree.py 590796384122b9ee)
  mcleanh2_w1tree_slack2.py   v2 applied to eqclose_w1tree_slack.py (parent r1x55_w1tree_r1.py)

Nothing in a bound, split, theta evaluator, emptiness test or verdict comparison changes: the hunks only
accumulate and print.  The reproduction ruler (each re-run's depth and box count against the banked record) is
the check that the tree is the parent's.
"""
import hashlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import eqclose_mkengine as E  # noqa: E402  READ-ONLY: constants and patch() only; nothing of it is called that writes

SHIM_DEF = ("\ndef _eqclose_ratio(x):\n"
            "    \"\"\"eqclose COMPAT SHIM: the exact rational value of a finite mpf, as\n"
            "    mpf.as_integer_ratio() returned it under the mpmath this engine was certified at.\"\"\"\n"
            "    _s, _m, _e, _bc = x._mpf_\n"
            "    if _m == 0 and _e != 0:\n"
            "        raise ValueError('eqclose shim: non-finite mpf')\n"
            "    _v = Fraction(int(_m)) * (Fraction(2) ** int(_e))\n"
            "    return -_v if _s else _v\n\n"
            "\ndef _fe_ivprec():")


def tree_v1(src, hdr):
    """eqclose_mkengine.make_tree's substitutions, in memory, on any parent of the ptinst / v4e1 shape."""
    p = E.patch
    src = hdr + src
    src = p(src, 'UPRIME = {                            # width1 hunk U',
            E.ACC + '\nUPRIME = {                            # width1 hunk U', "accumulator")
    for ab in ("a", "b"):
        src = p(src, f"Fraction(*_mp.mpf(c.{ab}).as_integer_ratio())",
                f"_eqclose_ratio(_mp.mpf(c.{ab}))", f"compat shim {ab}")
    src = p(src, "\ndef _fe_ivprec():", SHIM_DEF, "compat shim def")
    src = p(src, "    n_empty_tot = 0\n    inlevel_stop = False\n",
            "    n_empty_tot = 0\n    inlevel_stop = False\n    _eqslack_reset()\n", "reset")
    src = p(src, E.TREE_OLD, E.TREE_NEW, "verdict loop")
    src = p(src, '''    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "resumed_from": resumed_from,''',
            '''    out(_eqslack_line(tag, plant, tb.T_lo, theta_A) +           # eqclose hunk 3
        f" | resumed_from={resumed_from!r} (a resumed segment's slack covers ONLY this segment)")
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "resumed_from": resumed_from,''', "summary")
    return src


def v2(src):
    """eqclose_mkengine.make_v2's substitutions, in memory."""
    src = src.replace("# eqclose LEAF-SLACK copy", "# eqclose LEAF-SLACK v2 (EXACT certified slack) copy", 1)
    src = E.patch(src, '"p_thpos_min": None, "p_lt_1e3": 0, "p_neg": 0})',
                  '"p_thpos_min": None, "p_lt_1e3": 0, "p_neg": 0, "p_exact": None,\n'
                  '                    "p_exact_rec": None})', "v2 reset")
    src = E.patch(src, "\n\ndef _eqslack_line(", E.EXACT_FNS + "\n\ndef _eqslack_line(", "v2 fns")
    new, n = re.subn(r'(\n(\s+)EQSLACK\["p_n"\] \+= 1\n)', r'\1\2_eqslack_exact(val, th, Tm1, plant)\n', src)
    if n != 1:
        raise SystemExit(f"REFUSED: v2 hunk matched {n} times")
    new, n = re.subn(r"out\(_eqslack_line\(tag, plant, tb\.T_lo, theta_A\)",
                     "out(_eqslack_line(tag, plant, tb.T_lo, theta_A) + _eqslack_exact_line(tb.T_lo)", new)
    if n != 1:
        raise SystemExit(f"REFUSED: v2 summary matched {n} times")
    return new


def rd(name):
    with open(os.path.join(HERE, name)) as fh:
        return fh.read()


def wr(name, src):
    path = os.path.join(HERE, name)
    tmp = path + f".tmp.{os.getpid()}"
    with open(tmp, "w") as fh:
        fh.write(src)
    os.replace(tmp, path)
    print("wrote", name, "sha256[:16] of file =", hashlib.sha256(src.encode()).hexdigest()[:16])


EQ_TREE_HDR = ("# eqclose LEAF-SLACK copy of chain/ptinst_t6tree_r1.py (route-1, content hash "
               "fda15d40f905bf68), generated by chain/eqclose_mkengine.py -- regenerate, do not edit.  "
               "STATUS: GENERATED-ARTIFACT.  ONE accumulating hunk in the verdict loop and ONE summary "
               "line; bound, split, theta and verdict untouched.\n")


def main():
    # (0) the pipeline reproduces eqclose's committed outputs, byte for byte (object identity, rule 19)
    t1 = tree_v1(rd("ptinst_t6tree_r1.py"), EQ_TREE_HDR)
    if t1 != rd("eqclose_t6tree_slack.py"):
        raise SystemExit("REFUSED: tree_v1(ptinst) != eqclose_t6tree_slack.py")
    t2 = v2(t1)
    if t2 != rd("eqclose_t6tree_slack2.py"):
        raise SystemExit("REFUSED: v2(tree_v1(ptinst)) != eqclose_t6tree_slack2.py")
    print("CHECK PASS: in-memory pipeline reproduces eqclose_t6tree_slack.py and eqclose_t6tree_slack2.py "
          "byte-identically")
    # (1) route-1 tree: byte copy
    wr("mcleanh2_t6tree_slack2.py", t2)
    # (2) derive1's own engine (v4e1, pre-keyfix1 lift_SS), same hunks
    hdr = ("# mcleanh2 LEAF-SLACK v2 (EXACT certified slack) copy of chain/v4e1_t6tree_v4e.py (content hash d9e377a828deaaa6, the derive1 "
           "records' engine), generated by chain/mcleanh2_mkengine.py with eqclose_mkengine.py's substitutions -- "
           "regenerate, do not edit.  STATUS: GENERATED-ARTIFACT.  A CROSS-CHECK copy: v4e1's lift_SS exact "
           "branch is the pre-keyfix1 (band-sum argmax) one; the sound instrument is the route-1 copy.\n")
    s = v2(tree_v1(rd("v4e1_t6tree_v4e.py"), hdr))   # v2's header rename finds no eqclose header: a no-op
    wr("mcleanh2_v4e1tree_slack2.py", s)
    # (3) pointfix2 SPLIT (B) tree
    s = v2(rd("eqclose_pf2tree_slack.py"))
    s = E.patch(s, 'print(f"# chain/eqclose_pf2tree_slack.py (eqclose leaf-slack copy of',
                'print(f"# chain/mcleanh2_pf2tree_slack2.py (mcleanh2 v2 of eqclose_pf2tree_slack.py, eqclose '
                'leaf-slack copy of', "pf2 header name")
    wr("mcleanh2_pf2tree_slack2.py", s)
    # (4) width1 K = 8 tree
    wr("mcleanh2_w1tree_slack2.py", v2(rd("eqclose_w1tree_slack.py")))


if __name__ == "__main__":
    main()
