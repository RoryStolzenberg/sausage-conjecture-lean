#!/usr/bin/env python3
"""STATUS: LIVE -- crown1_lib.py, LANE CROWN1 (agent crown1, Opus 5, 2026-09-17).

Shared helpers for the class coverage CEILING at the two censuses that block (5,6)@41.4096 deg:
(1,1,4) and (2,0,4).  Registered in chain/registry.d/six-point-ceiling-d5-binding-censuses--crown1.md
BEFORE any code (rule 12).

THE INSTRUMENT, and its asymmetry stated in words because a null result here is NOT the mirror
of a positive one.  A sound class-uniform pointwise floor F satisfies F(x) <= G_E(x) at every x
for every member E of the census class; hence F <= min_E G_E pointwise, and since the DP is
monotone in its pointwise floor, DP(F) <= DP(min_E G_E) for every sound F.  So the "member
ceiling" -- the DP at the pointwise minimum over members, with the sampling band added on the
KILL-SAFE side -- is an upper bound on what ANY pointwise floor on G can ever deliver, certified
or hypothetical.  Adding a member can only LOWER it.  Therefore:

  * a ceiling BELOW T is a KILL of the whole pointwise-floor family at that census, and it is
    as strong as the members are admissible;
  * a ceiling ABOVE T is a fact about the members BUILT, never about the class (rule 20).  The
    surviving margin must be quoted with the search's scope beside it, and this module's
    envelope carries a `scope` record for exactly that purpose.

THE BAND (rule 11 and extremal2 sec 3.4's lesson).  min over K members at N nodes of (G + z s.e.)
falls below the true envelope as soon as ONE of the K*N estimates is more than z s.e. low, so the
3 s.e. band that is right for a single member is wrong for an envelope: at K = 200, N = 1200 a
3 s.e. band expects ~310 downward violations.  The band here is chosen from the comparison COUNT
and printed with it; the 3 s.e. envelope is printed alongside as the diagnostic, so the band's
COST is visible in the same table (rule 13).

Imports cover5a_floor, extremal1_lib, extremal2_lib, species1_dp_v3 READ-ONLY (rule 2).
"""
import os, sys, math, hashlib, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cover5a_floor as C5          # READ-ONLY
import extremal1_lib as L1          # READ-ONLY
import extremal2_lib as X           # READ-ONLY
import species1_dp_v3 as S          # READ-ONLY

# Modules whose CONTENT is hashed into every result this lane writes (rule 15).  A code hash is
# deterministic provenance, not environment data, so rule 5 does not apply to it.
_HASHED = ("crown1_lib.py", "extremal2_lib.py", "extremal1_lib.py", "cover5a_floor.py",
           "species1_dp_v3.py", "htpg1_drive.py", "htpg1_ht.py", "soakbank26_localise_v2.py")


def content_hash(extra=()):
    h = hashlib.sha256()
    for p in tuple(_HASHED) + tuple(extra):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def header(out, script, what, extra=()):
    out("### %s  CONTENT-HASH %s  (sha256[:16] of this file plus %s -- rule 15; the tree may be "
        "dirty, so this hash and not git HEAD is the load-bearing line)"
        % (script, content_hash(extra + (script,) if script not in _HASHED else extra),
           ", ".join(p for p in _HASHED if p != script)))
    out("### GENERATOR: chain/%s.  ENGINE: chain/species1_dp_v3.py (ENGINE-HASH %s) through "
        "chain/cover5a_floor.py (read-only).  LANE CROWN1, agent crown1." % (script, _engine_hash()))
    out("### %s" % what)
    out("### No wall-clock or environment datum in this file (rule 5); runtimes go to the log.")


def _engine_hash():
    h = hashlib.sha256()
    with open(os.path.join(HERE, "species1_dp_v3.py"), "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()[:16]


# --------------------------------------------------------------------- the cell
def cell_of(d, m, gd, c):
    return C5.Cell(d, m, gd, c)


def held_line(cell, nU_list, n_mem, zband, n_members, n_nodes):
    """Rule 19 (b): a driver PRINTS every setting it did not vary, in every line it emits."""
    kT, kM, kF = cell.c
    return ("HELD: kernel L=2.00 one-species, far cap NONE, obtuse 'true', hole t(2.00), mode cert, "
            "nx=%d, FW ON nsub 64, lever a OFF, lever b ON, species thresholds (2.04, 2.20), "
            "n_lens=20000, ext_floor UNUSED (floors enter as keyed ds_floor arrays), Rmax=2 in every "
            "cover call, member MC n=%d, envelope band z=%.2f s.e. over %d members x %d nodes, "
            "floor = max(committed F_c, envelope) then flattened beyond 90 deg and made non-decreasing; "
            "cell d=%d m=%d gamma=%.4f census=(%d,%d,%d).  VARIED: nU in %s, the member set."
            % (C5.NX, n_mem, zband, n_members, n_nodes, cell.d, cell.m, cell.gd, kT, kM, kF, nU_list))


# --------------------------------------------------------------------- members
def _dedupe_key(E):
    """Two configurations are the SAME member iff their Gram spectra and sorted off-diagonal
    cosines agree -- both are SO(d)-invariant and together separate the vertex types we build."""
    Gm = E @ E.T
    ev = np.sort(np.linalg.eigvalsh(Gm))
    od = np.sort(Gm[np.triu_indices(len(E), 1)])
    return tuple(np.round(np.concatenate([ev, od]), 6))


def build_members(cell, seed, n_greedy, n_random, descend_x, descend_from, log=None):
    """The member search this lane adds to extremal2's.  Three families, each named in the output:

      greedy<i>   -- SLSQP minimising the total pair slack from a random start (extremal2's
                     greedy_contract): the 14-active VERTEX configurations of the census class.
                     extremal2 ran 3-4 of these per census; the vertex types at THESE censuses
                     have three distinct floor values (T-M, T-F, M-F, F-F), not the two of
                     (1,0,5), so the type count is larger and a handful of starts samples it thinly.
      random<i>   -- a repaired random code (extremal2 ran 3).
      <seed>@<x>  -- a smoothed-SLSQP descent of G(x) from that seed.  extremal2 descended at
                     40 deg and 60 deg only; the DP reads the whole grid, and the member that
                     minimises G at 30 deg is not the one that minimises it at 70 deg, so the
                     ENVELOPE wants a descent at every decade.

    Every member is ADMITTED by cell.admit before it is returned; a REFUSED one is recorded with
    its excess and never used (rule 11: a refusal is a refusal, not a number to compare).
    """
    rng = np.random.default_rng(seed)
    raw, order = {}, []

    def add(nm, E):
        if E is None:
            raw[nm] = None
            order.append(nm)
            return
        raw[nm] = E
        order.append(nm)

    for i in range(n_random):
        E0 = rng.normal(size=(cell.m, cell.d))
        add("random%d" % i, cell.repair(E0 / np.linalg.norm(E0, axis=1, keepdims=True)))
    greedy = {}
    for i in range(n_greedy):
        E0 = rng.normal(size=(cell.m, cell.d))
        try:
            E = X.greedy_contract(cell, E0)
            greedy["greedy%d" % i] = E
            add("greedy%d" % i, E)
        except Exception as ex:
            add("greedy%d:FAILED" % i, None)
    # descents: from the distinct greedy vertex types (cheapest informative seeds) and from a
    # few random ones, at every x in descend_x.
    seeds = []
    seen = set()
    for nm, E in greedy.items():
        k = _dedupe_key(E)
        if k in seen:
            continue
        seen.add(k)
        seeds.append((nm, E))
    seeds = seeds[:descend_from]
    for nm, E0 in seeds:
        for xd in descend_x:
            try:
                add("%s@%.0f" % (nm, xd), X.descend_G(cell, E0, xd, rng))
            except Exception as ex:
                add("%s@%.0f:FAILED" % (nm, xd), None)
            if log:
                log("    descended %s at %.0f deg" % (nm, xd))
    # admission
    out = {}
    for nm in order:
        E = raw[nm]
        if E is None:
            out[nm] = (None, False, None, "builder raised")
            continue
        ok, w, pr = cell.admit(E, tol=1e-9)
        out[nm] = (E, bool(ok), float(w), "ADMITTED" if ok else "REFUSED (worst cos excess %+.3e at pair %s)" % (w, pr))
    return out


def measure(members, cell, n_mc, seed):
    """G and s.e. at every grid node for every ADMITTED member, one rng stream per member so the
    measurement does not depend on iteration order."""
    res = {}
    for i, (nm, (E, ok, w, st)) in enumerate(sorted(members.items())):
        if E is None or not ok:
            continue
        rng = np.random.default_rng(seed + 1009 * (i + 1))
        G, se = L1.G_mc(E, cell.xg, rng, n_mc)
        res[nm] = (G, se, E)
    return res


def envelope(meas, cell, pc, zband):
    """min over members of G + z s.e., raised to the committed floor, flattened beyond 90 deg,
    made non-decreasing.  Returns (Fceil, attaining-member-per-node, n_members)."""
    names = sorted(meas)
    if not names:
        raise RuntimeError("envelope: no admitted members -- refusing a verdict (rule 19)")
    M = np.vstack([meas[nm][0] + zband * meas[nm][1] for nm in names])
    who = np.argmin(M, axis=0)
    env = M.min(axis=0)
    F = np.maximum.accumulate(np.maximum(cell.Fc, pc.flat_beyond_90(np.clip(env, 0.0, 1.0 - 1e-15))))
    return F, [names[i] for i in who], len(names)


# --------------------------------------------------------------------- rule 19 gates
class OrientationFailure(RuntimeError):
    pass


def orientation_gate(cell, T, out):
    """Rule 19's ORIENTATION GATE.  The verdict this lane reports is a bound comparison --
    'the certified DP optimum minus its certified slop, with the pointwise floor, is >= T(d)'.
    A sweep reporting 'does not close' cannot otherwise be told from an INVERTED comparison:
    both produce a clean table.  So each run feeds the verdict routine a deliberately FALSE
    bound and ABORTS unless the violation is caught with the sign the verdict uses.
    """
    out("GATE G-ORIENT (rule 19).  TESTED INEQUALITY, IN WORDS: the certified DP optimum minus its")
    out("  certified slop, with the pointwise floor in force, is GREATER THAN OR EQUAL TO T(d);")
    out("  'CLOSES' means that inequality HOLDS.  T(%d) = %.9f." % (cell.d, T))
    checks = []
    # (a) the verdict routine itself, on planted values with known sign.
    for v, want in ((0.5 * T, False), (1.5 * T, True), (T, True), (T * (1 - 1e-12), False)):
        got = bool(verdict(v, T)[0])
        checks.append(("verdict(%.6f T) -> %s" % (v / T, "CLOSES" if got else "DOES NOT CLOSE"), got == want))
    # (b) the floor path is a live wire in BOTH directions: an all-ones floor must CLEAR and an
    #     all-zeros floor must not.  A dead wire reads identically for every floor.
    one = np.ones(len(cell.xg))
    zer = np.zeros(len(cell.xg))
    v1 = cell.dp_value(2400, one, "crown1-orient-ones")
    v0 = cell.dp_value(2400, zer, "crown1-orient-zeros")
    checks.append(("floor=1.0 everywhere -> %.6f T, must CLEAR" % (v1 / T), v1 >= T))
    checks.append(("floor=0.0 everywhere -> %.6f T, must NOT clear" % (v0 / T), v0 < T))
    checks.append(("the floor MOVES the DP: 1.0 minus 0.0 = %+.6f T, must be > 0" % ((v1 - v0) / T), (v1 - v0) > 0))
    ok = True
    for txt, good in checks:
        out("  %-72s %s" % (txt, "PASS" if good else "*** FAIL ***"))
        ok = ok and good
    if not ok:
        raise OrientationFailure("G-ORIENT failed -- the verdict's sign or the floor wire is not what the report claims")
    out("  G-ORIENT: PASS (%d checks, every one printed above; a check absent here did not run)" % len(checks))
    return v1, v0


def verdict(value, T):
    return (value >= T, (value - T) / T)


def lens_identity_gate(cell, pc, out, n_mc=8000000, seed=4242):
    """Rule 7, a ruler differing in KIND: below the circumradius of the tight far cluster there is
    no triple overlap, and the union is 6*sigma_cap - sum over pairs of the two-cap lens.  The
    lens comes from species1's CERTIFIED monotone Riemann sum (lens_hi), not from a refinement of
    the sampler, so the two objects are an identity and an estimate rather than two estimates.

    The probe PRINTS how far the object moved, and REFUSES a verdict when a planted error does
    not move it (rule 19).
    """
    out("GATE G-IDENT (rule 7, a ruler differing in KIND: certified lens vs the sampler).")
    kT, kM, kF = cell.c
    # the tight far cluster: kF far claimants pairwise at the F-F floor, realisable while kF <= d
    k = kF
    if k < 2 or k > cell.d:
        out("  NOT RUN: the tight far cluster needs 2 <= k_F <= d; k_F = %d.  (Rule 19: a check that" % k)
        out("  did not run is reported as NOT RUN, never as PASS.)")
        return None
    cff = float(cell.LIM[cell.m - 1, cell.m - 2])
    E = L1.gram_points(k, cff, cell.d)
    rng = np.random.default_rng(seed)
    G, se = L1.G_mc(E, cell.xg, rng, n_mc)
    # regime: x below half the pair angle -> disjoint; between that and the circumradius -> pairs only
    gam = math.acos(cff)
    # circumradius of k unit vectors with pairwise cosine c: cos R = sqrt((1 + (k-1) c) / k)
    cosR = math.sqrt((1.0 + (k - 1) * cff) / k)
    Rc = math.acos(cosR)
    rows, worst = [], 0.0
    for frac in (0.40, 0.60, 0.80, 0.90, 0.97):
        x = gam / 2.0 + frac * (Rc - gam / 2.0)
        i = int(np.searchsorted(cell.xg, x))
        if not (0 < i < len(cell.xg)):
            continue
        xi = cell.xg[i]
        npair = k * (k - 1) // 2
        exact = k * float(cell.tab.sigma_lo(min(xi, math.pi / 2))) - npair * float(
            S.lens_hi(cell.d, np.array([min(xi, math.pi / 2)]), gam, n=20000)[0][0])
        z = (G[i] - exact) / max(se[i], 1e-15)
        worst = max(worst, abs(z))
        rows.append((math.degrees(xi), G[i], exact, se[i], z))
    for (xd, g, e, s, z) in rows:
        out("  x=%7.3f deg  sampler %.6f  certified identity %.6f  s.e. %.2e  z = %+6.2f" % (xd, g, e, s, z))
    # the plant: a 2 % inflation of the sampler must be caught
    zp = max(abs((1.02 * g - e) / max(s, 1e-15)) for (_, g, e, s, _) in rows)
    out("  PLANT: a 2 %% inflation of the sampler reads z = %+.1f (must exceed 4.5); worst true |z| = %.2f"
        % (zp, worst))
    out("  MOVEMENT: the plant moved the object by %.3e in G (must be non-zero, rule 19)" % (0.02 * rows[-1][1]))
    if zp <= 4.5:
        raise OrientationFailure("G-IDENT: the plant did not move the probe -- refusing a verdict")
    out("  G-IDENT: %s (%d nodes, circumradius %.3f deg, pair angle %.4f deg)"
        % ("PASS" if worst <= 4.5 else "*** FAIL ***", len(rows), math.degrees(Rc), math.degrees(gam)))
    return worst
