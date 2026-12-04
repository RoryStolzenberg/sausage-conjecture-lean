#!/usr/bin/env python3
"""STATUS: LIVE -- lane eqclose generator, 2026-10-02.  Writes the two LEAF-SLACK engines:

  chain/eqclose_t6tree_slack.py  <- chain/ptinst_t6tree_r1.py  (route-1 tree, fda15d40f905bf68)
  chain/eqclose_cplbox_slack.py  <- chain/cplbox_pltree.py     (coupled cplbox tree, 4d0a41f1d9c554fb)

Each is a namespace COPY of its parent plus ONE accumulating hunk in the per-box verdict loop and ONE
summary print at the end of run_tree.  Nothing in the bound, the split, the theta evaluator, the
emptiness tests or the verdict comparison changes: every `continue` the parent takes is taken at
the same box, so the tree (and its depth and box count, the reproduction ruler) is the parent's.

WHY (item E1 of chain/eqproof_THEOREM.md sec 2.6): the parents certify each leaf with the comparator
`val >= tgt` and log no leaf slack, so the records say `margin >= 0`, not `> 0`.  The hunk records,
per branch, the minimum over the CLEARED leaves of

  credit-free  val - (T-1)            (strict anyway: margin >= B*theta > 0)
  Lemma U'     theta_lo - theta_A
  pointed      val - (1 - theta_lo)(T-1)   <- the slack E1 needs

and prints them on one `# EQCLOSE-SLACK` line, with an orientation gate (rule 19) that feeds the
slack routine a deliberately false target and must see a NEGATIVE value.

Regenerate, do not edit the outputs.  Every substitution asserts exactly one match in the parent.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

ACC = '''
# ---- eqclose hunk 1: THE LEAF-SLACK ACCUMULATOR (one per run_tree call; reset at its top).
EQSLACK = {}


def _eqslack_reset():
    EQSLACK.clear()
    EQSLACK.update({"cf_n": 0, "cf_min": None, "up_n": 0, "up_min": None,
                    "p_n": 0, "p_min": None, "p_min_rec": None, "p_th0_n": 0,
                    "p_thpos_min": None, "p_lt_1e3": 0, "p_neg": 0})


def _eqslack_fn(val, tgt):
    """THE slack routine: the pointed comparison's own two numbers, val - tgt."""
    return val - tgt


def _eqslack_min(key, x):
    if EQSLACK[key] is None or x < EQSLACK[key]:
        EQSLACK[key] = x
        return True
    return False


def _eqslack_line(tag, plant, T_lo, theta_A):
    E = EQSLACK
    f = (lambda x: "NONE" if x is None else format(x / T_lo, "+.6e") + "T")
    gate = "NOT-RUN(no pointed leaf)"
    if E["p_min_rec"] is not None:
        v, t = E["p_min_rec"][0], E["p_min_rec"][1]
        s = _eqslack_fn(v, t)
        bad = _eqslack_fn(v, t + 2.0 * abs(s) + 1e-12)
        gate = ("PASS" if bad < 0.0 else "FAIL") + \\
            f"(false target tgt+2|s|+1e-12 gives {bad:+.3e}, must be NEGATIVE)"
    rec = E["p_min_rec"]
    where = "NONE" if rec is None else (
        f"val={rec[0]:.12f} tgt={rec[1]:.12f} theta_lo={rec[2]:.9f} "
        f"glo_deg=[{', '.join(format(__import__('math').degrees(g), '.6f') for g in rec[3][0])}] "
        f"ghi_deg=[{', '.join(format(__import__('math').degrees(g), '.6f') for g in rec[3][1])}]")
    return (f"# EQCLOSE-SLACK tag={tag} plant={plant!r} theta_A={theta_A!r} | "
            f"credit-free leaves={E['cf_n']} min(val-(T-1))={f(E['cf_min'])} | "
            f"U-prime leaves={E['up_n']} min(theta_lo-theta_A)="
            f"{'NONE' if E['up_min'] is None else format(E['up_min'], '+.6e')} | "
            f"POINTED leaves={E['p_n']} MIN SLACK min(val-tgt)={f(E['p_min'])} "
            f"of which theta_lo==0: {E['p_th0_n']}; min slack over theta_lo>0 leaves="
            f"{f(E['p_thpos_min'])}; leaves with slack < 1e-3*tgt: {E['p_lt_1e3']}; "
            f"leaves with NEGATIVE computed slack (must be 0): {E['p_neg']} | "
            f"ORIENT-GATE {gate} | argmin leaf: {where} | "
            f"tested inequality, in words: 'every pointed leaf the tree cleared has val - "
            f"(1 - theta_lo)(T - 1) > 0'; slack in units of T_lo={T_lo!r}")
'''


TREE_OLD = '''              if val >= Tm1 * plant:             # cleared credit-free, no polar-cone credit
                  continue                       # (P2) the plant reaches this comparison too
              if theta_A is not None and th >= theta_A:
                  UPRIME["n"] += 1               # width1 hunk U: the discharge is counted
                  continue                       # Lemma U' + the committed DP row
              tgt = (1.0 - th) * Tm1 * plant       # plant = 1.0 except in the orientation gate
              if val >= tgt:
                  continue
'''

TREE_NEW = '''              if val >= Tm1 * plant:             # cleared credit-free, no polar-cone credit
                  EQSLACK["cf_n"] += 1           # eqclose hunk 2
                  _eqslack_min("cf_min", val - Tm1 * plant)
                  continue                       # (P2) the plant reaches this comparison too
              if theta_A is not None and th >= theta_A:
                  UPRIME["n"] += 1               # width1 hunk U: the discharge is counted
                  EQSLACK["up_n"] += 1           # eqclose hunk 2
                  _eqslack_min("up_min", th - theta_A)
                  continue                       # Lemma U' + the committed DP row
              tgt = (1.0 - th) * Tm1 * plant       # plant = 1.0 except in the orientation gate
              if val >= tgt:
                  _s = _eqslack_fn(val, tgt)     # eqclose hunk 2: THE E1 SLACK
                  EQSLACK["p_n"] += 1
                  if _eqslack_min("p_min", _s):
                      EQSLACK["p_min_rec"] = (val, tgt, th, bx)
                  if th == 0.0:
                      EQSLACK["p_th0_n"] += 1
                  else:
                      _eqslack_min("p_thpos_min", _s)
                  if _s < 1e-3 * tgt:
                      EQSLACK["p_lt_1e3"] += 1
                  if _s < 0.0:
                      EQSLACK["p_neg"] += 1
                  continue
'''


CPL_OLD = '''            if val >= Tm1:                     # cleared credit-free, no polar-cone credit used
                continue
            if theta_A is not None and th >= theta_A:
                continue                       # Lemma U' + the committed DP row
            tgt = (1.0 - th) * Tm1 * plant       # plant = 1.0 except in the orientation gate
            if val >= tgt:
                continue
'''

CPL_NEW = '''            if val >= Tm1:                     # cleared credit-free, no polar-cone credit used
                EQSLACK["cf_n"] += 1           # eqclose hunk 2
                _eqslack_min("cf_min", val - Tm1)
                continue
            if theta_A is not None and th >= theta_A:
                EQSLACK["up_n"] += 1           # eqclose hunk 2
                _eqslack_min("up_min", th - theta_A)
                continue                       # Lemma U' + the committed DP row
            tgt = (1.0 - th) * Tm1 * plant       # plant = 1.0 except in the orientation gate
            if val >= tgt:
                _s = _eqslack_fn(val, tgt)     # eqclose hunk 2: THE E1 SLACK
                EQSLACK["p_n"] += 1
                if _eqslack_min("p_min", _s):
                    EQSLACK["p_min_rec"] = (val, tgt, th, bx)
                if th == 0.0:
                    EQSLACK["p_th0_n"] += 1
                else:
                    _eqslack_min("p_thpos_min", _s)
                if _s < 1e-3 * tgt:
                    EQSLACK["p_lt_1e3"] += 1
                if _s < 0.0:
                    EQSLACK["p_neg"] += 1
                continue
'''


def patch(src, old, new, what):
    n = src.count(old)
    if n != 1:
        raise SystemExit(f"REFUSED: {what}: expected exactly one match, found {n}")
    return src.replace(old, new)


def make_tree():
    parent = os.path.join(HERE, "ptinst_t6tree_r1.py")
    src = open(parent).read()
    hdr = ("# eqclose LEAF-SLACK copy of chain/ptinst_t6tree_r1.py (route-1, content hash "
           "fda15d40f905bf68), generated by chain/eqclose_mkengine.py -- regenerate, do not edit.  "
           "STATUS: GENERATED-ARTIFACT.  ONE accumulating hunk in the verdict loop and ONE summary "
           "line; bound, split, theta and verdict untouched.\n")
    src = hdr + src
    src = patch(src, 'UPRIME = {                            # width1 hunk U',
                ACC + '\nUPRIME = {                            # width1 hunk U', "accumulator")
    # COMPAT SHIM (the one non-slack change, exact): the default python3 now carries mpmath 1.3.0
    # (installed 2026-09-30 17:29 with sympy 1.14.0), whose mpf has no as_integer_ratio(); the parent
    # dies at its header line.  _mpf_ = (sign, man, exp, bc) gives the same EXACT dyadic rational (-1)^sign * man * 2^exp (a first version read man_exp, which DROPS THE SIGN; the reproduction ruler caught it at (5,5)@2.00 9:10), so the
    # emptiness pass's exact floor/ceiling are unchanged -- the reproduction ruler checks it.
    for ab in ("a", "b"):
        src = patch(src, f"Fraction(*_mp.mpf(c.{ab}).as_integer_ratio())",
                    f"_eqclose_ratio(_mp.mpf(c.{ab}))", f"compat shim {ab}")
    src = patch(src, "\ndef _fe_ivprec():",
                "\ndef _eqclose_ratio(x):\n"
                "    \"\"\"eqclose COMPAT SHIM: the exact rational value of a finite mpf, as\n"
                "    mpf.as_integer_ratio() returned it under the mpmath this engine was certified at.\"\"\"\n"
                "    _s, _m, _e, _bc = x._mpf_\n"
                "    if _m == 0 and _e != 0:\n"
                "        raise ValueError('eqclose shim: non-finite mpf')\n"
                "    _v = Fraction(int(_m)) * (Fraction(2) ** int(_e))\n"
                "    return -_v if _s else _v\n\n"
                "\ndef _fe_ivprec():", "compat shim def")
    src = patch(src, "    n_empty_tot = 0\n    inlevel_stop = False\n",
                "    n_empty_tot = 0\n    inlevel_stop = False\n    _eqslack_reset()\n", "reset")
    old, new = TREE_OLD, TREE_NEW
    src = patch(src, old, new, "verdict loop")
    src = patch(src, '''    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "resumed_from": resumed_from,''',
                '''    out(_eqslack_line(tag, plant, tb.T_lo, theta_A) +           # eqclose hunk 3
        f" | resumed_from={resumed_from!r} (a resumed segment's slack covers ONLY this segment)")
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "resumed_from": resumed_from,''', "summary")
    out = os.path.join(HERE, "eqclose_t6tree_slack.py")
    with open(out, "w") as fh:
        fh.write(src)
    print("wrote", out)


def make_cplbox():
    parent = os.path.join(HERE, "cplbox_pltree.py")
    src = open(parent).read()
    hdr = ("# eqclose LEAF-SLACK copy of chain/cplbox_pltree.py (content hash 4d0a41f1d9c554fb), "
           "generated by chain/eqclose_mkengine.py -- regenerate, do not edit.  STATUS: "
           "GENERATED-ARTIFACT.  ONE accumulating hunk in the verdict loop and ONE summary line; "
           "bound, split, theta, coupled reading (GHI included, see cplread_READ.md sec 1.4) and "
           "verdict untouched.\n")
    src = hdr + src
    anchor = "\nTERMINAL = \"# TERMINAL RECORD\"\n"
    src = patch(src, anchor, "\n" + ACC + anchor, "accumulator")
    old, new = CPL_OLD, CPL_NEW
    src = patch(src, old, new, "verdict loop")
    src = patch(src, 'print(f"# chain/cplbox_pltree.py  CONTENT-HASH',
                'print(f"# chain/eqclose_cplbox_slack.py (eqclose leaf-slack copy of chain/cplbox_pltree.py '
                '4d0a41f1d9c554fb)  CONTENT-HASH', "header name")
    src = patch(src, "    depth = 0\n    n_empty_tot = 0\n    for depth in range(CPL_DEPTH0, maxdepth + 1):\n",
                "    depth = 0\n    n_empty_tot = 0\n    _eqslack_reset()\n"
                "    for depth in range(CPL_DEPTH0, maxdepth + 1):\n", "reset")
    src = patch(src, '''    if verdict == "CERTIFIED":
        reason = "live set empty"
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "boxes": sum(s[1] for s in stats),''',
                '''    if verdict == "CERTIFIED":
        reason = "live set empty"
    out(_eqslack_line(tag, plant, tb.T_lo, theta_A) +           # eqclose hunk 3
        f" | CPL_DEPTH0={CPL_DEPTH0!r} (a chain shard's slack covers ONLY its own depths)")
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "boxes": sum(s[1] for s in stats),''', "summary")
    out = os.path.join(HERE, "eqclose_cplbox_slack.py")
    with open(out, "w") as fh:
        fh.write(src)
    print("wrote", out)
    return out


def make_w1():
    """(5,4)@2.00 [0]: the width1 K = 8 tree at its route-1 copy chain/r1x55_w1tree_r1.py (the engine of
    r1x55's r1w re-derivation, enginehash b04b222d8913bb27), which DISCHARGES boxes by Lemma U' (9 in the
    r1w log) at a cell whose theta_A sits on the unsound side of its certified value (eqclose_dpsweep.txt).
    Same three hunks; the U' minimum theta_lo - theta_A is the number this run exists to print."""
    parent = os.path.join(HERE, "r1x55_w1tree_r1.py")
    src = open(parent).read()
    hdr = ("# eqclose LEAF-SLACK copy of chain/r1x55_w1tree_r1.py (route-1 width1 tree), generated by "
           "chain/eqclose_mkengine.py -- regenerate, do not edit.  STATUS: GENERATED-ARTIFACT.  ONE accumulating "
           "hunk in the verdict loop and ONE summary line; bound, split, theta and verdict untouched.\n")
    src = hdr + src
    src = patch(src, 'UPRIME = {                            # width1 hunk U',
                ACC + '\nUPRIME = {                            # width1 hunk U', "accumulator")
    src = patch(src, "    n_empty_tot = 0\n    inlevel_stop = False\n",
                "    n_empty_tot = 0\n    inlevel_stop = False\n    _eqslack_reset()\n", "reset")
    src = patch(src, TREE_OLD, TREE_NEW, "verdict loop")
    src = patch(src, '''    if verdict == "CERTIFIED":
        reason = "live set empty"
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "boxes": sum(s[1] for s in stats),''',
                '''    if verdict == "CERTIFIED":
        reason = "live set empty"
    out(_eqslack_line(tag, plant, tb.T_lo, theta_A))           # eqclose hunk 3
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "boxes": sum(s[1] for s in stats),''', "summary")
    out = os.path.join(HERE, "eqclose_w1tree_slack.py")
    with open(out, "w") as fh:
        fh.write(src)
    print("wrote", out)


def make_pf2():
    """The Lemma SPLIT half-(B) trees at (5,4)@2.10 and (6,4)@2.00 (chain/pointfix2_pltree.py, 590796384122b9ee):
    two of the four w1.m4-d tree closures at a cell whose theta_A sits on the unsound side of its certified
    value (eqclose_dpsweep.txt).  Same hunks as make_cplbox; the U' minimum is the number the run exists for."""
    parent = os.path.join(HERE, "pointfix2_pltree.py")
    src = open(parent).read()
    hdr = ("# eqclose LEAF-SLACK copy of chain/pointfix2_pltree.py (content hash 590796384122b9ee), generated by "
           "chain/eqclose_mkengine.py -- regenerate, do not edit.  STATUS: GENERATED-ARTIFACT.  ONE accumulating hunk "
           "in the verdict loop and ONE summary line; bound, split, theta and verdict untouched.\n")
    src = hdr + src
    anchor = "\nTERMINAL = \"# TERMINAL RECORD\"\n"
    src = patch(src, anchor, "\n" + ACC + anchor, "accumulator")
    src = patch(src, CPL_OLD, CPL_NEW, "verdict loop")
    src = patch(src, 'print(f"# chain/pointfix2_pltree.py  CONTENT-HASH',
                'print(f"# chain/eqclose_pf2tree_slack.py (eqclose leaf-slack copy of chain/pointfix2_pltree.py '
                '590796384122b9ee)  CONTENT-HASH', "header name")
    src = patch(src, "    depth = 0\n    n_empty_tot = 0\n    for depth in range(maxdepth + 1):\n",
                "    depth = 0\n    n_empty_tot = 0\n    _eqslack_reset()\n"
                "    for depth in range(maxdepth + 1):\n", "reset")
    src = patch(src, '''    if verdict == "CERTIFIED":
        reason = "live set empty"
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "boxes": sum(s[1] for s in stats),''',
                '''    if verdict == "CERTIFIED":
        reason = "live set empty"
    out(_eqslack_line(tag, plant, tb.T_lo, theta_A))           # eqclose hunk 3
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "boxes": sum(s[1] for s in stats),''', "summary")
    out = os.path.join(HERE, "eqclose_pf2tree_slack.py")
    with open(out, "w") as fh:
        fh.write(src)
    print("wrote", out)


if __name__ == "__main__":
    which = sys.argv[1:] or ["tree"]
    if "tree" in which:
        make_tree()
    if "cplbox" in which:
        make_cplbox()
    if "w1" in which:
        make_w1()
    if "pf2" in which:
        make_pf2()


# ---------------------------------------------------------------- v2: the CERTIFIED (exact) slack
EXACT_FNS = '''

def _eqslack_exact(val, th, Tm1, plant):
    """eqclose v2: the pointed leaf's slack val - (1 - th)(T_hi - 1) IN EXACT RATIONALS from the engine's own
    float values (val a certified lower bound on I over the box, th a certified lower bound on theta, Tm1 =
    T_hi - 1 with T_hi a certified upper bound on T) -- no float rounding enters the comparison, so the minimum
    is a certified lower bound on margin/K over every configuration in every such leaf."""
    from fractions import Fraction as _F
    x = _F(val) - (1 - _F(th)) * _F(Tm1) * _F(plant)
    if EQSLACK.get("p_exact") is None or x < EQSLACK["p_exact"]:
        EQSLACK["p_exact"] = x
        EQSLACK["p_exact_rec"] = (float(val).hex(), float(th).hex(), float(Tm1).hex())


def _eqslack_exact_line(T_lo):
    x = EQSLACK.get("p_exact")
    if x is None:
        return " | EXACT SLACK: NONE (no pointed leaf)"
    import math as _m
    f = float(x)
    from fractions import Fraction as _F
    if _F(f) > x:
        f = _m.nextafter(f, -_m.inf)
    tl = _F(T_lo)
    g = float(x / tl)
    if _F(g) > x / tl:
        g = _m.nextafter(g, -_m.inf)
    return (f" | EXACT SLACK (certified lower bound, rational arithmetic on the engine's own floats): "
            f"min over pointed leaves of val - (1 - theta_lo)(T_hi - 1) >= {f!r} = {g!r} T_lo "
            f"(rounded DOWN); argmin (val, theta_lo, T_hi - 1) as float.hex = {EQSLACK['p_exact_rec']}")
'''


def make_v2(src_name, out_name):
    import re as _re
    src = open(os.path.join(HERE, src_name)).read()
    src = src.replace("# eqclose LEAF-SLACK copy", "# eqclose LEAF-SLACK v2 (EXACT certified slack) copy", 1)
    src = patch(src, '"p_thpos_min": None, "p_lt_1e3": 0, "p_neg": 0})',
                '"p_thpos_min": None, "p_lt_1e3": 0, "p_neg": 0, "p_exact": None,\n'
                '                    "p_exact_rec": None})', "v2 reset")
    src = patch(src, "\n\ndef _eqslack_line(", EXACT_FNS + "\n\ndef _eqslack_line(", "v2 fns")
    new, n = _re.subn(r'(\n(\s+)EQSLACK\["p_n"\] \+= 1\n)', r'\1\2_eqslack_exact(val, th, Tm1, plant)\n', src)
    if n != 1:
        raise SystemExit(f"REFUSED: v2 hunk matched {n} times")
    src = new
    new, n = _re.subn(r"out\(_eqslack_line\(tag, plant, tb\.T_lo, theta_A\)",
                      "out(_eqslack_line(tag, plant, tb.T_lo, theta_A) + _eqslack_exact_line(tb.T_lo)", src)
    if n != 1:
        raise SystemExit(f"REFUSED: v2 summary matched {n} times")
    with open(os.path.join(HERE, out_name), "w") as fh:
        fh.write(new)
    print("wrote", out_name)


if __name__ == "__main__" and "v2" in sys.argv[1:]:
    make_v2("eqclose_t6tree_slack.py", "eqclose_t6tree_slack2.py")
    make_v2("eqclose_cplbox_slack.py", "eqclose_cplbox_slack2.py")
    # The (5,5)@2.00 [0] chain re-run resumes the COMMITTED level frontiers, written by the parent engine
    # 4d0a41f1d9c554fb.  This copy differs from the parent only by logging hunks (bound, split, theta and verdict
    # untouched), so it accepts the parent's frontiers BY NAME -- and only that one other hash; any other refuses.
    _p = os.path.join(HERE, "eqclose_cplbox_slack2.py")
    _s = open(_p).read()
    _s = patch(_s, "    if eng != content_hash():\n",
               "    if eng not in (content_hash(), \"4d0a41f1d9c554fb\"):   # eqclose v2: the parent's frontiers\n",
               "v2 frontier acceptance")
    open(_p, "w").write(_s)
    print("patched eqclose_cplbox_slack2.py: accepts frontiers of 4d0a41f1d9c554fb")
