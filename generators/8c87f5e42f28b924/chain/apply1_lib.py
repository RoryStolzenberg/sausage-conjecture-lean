#!/usr/bin/env python3
"""STATUS: LIVE -- apply1_lib.py, LANE APPLY1 (agent apply1, Fable 5.1, 2026-09-18).

Shared helpers for lane apply1: the content hash every result file carries (rule 15), the
target-file conventions, and the small geometric utilities parts B and C share.  Imports
crown1_lib / crown1_rank / crown1_b6dp / cover5a_floor / extremal1_lib / extremal2_lib /
species1_dp_v3 READ-ONLY (rule 2); nothing here edits a committed file.
"""
import os, sys, math, hashlib, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

D, M, GD = 5, 6, 41.4096
BLOCKERS = [(1, 1, 4), (2, 0, 4)]
XS = (25.0, 30.0, 35.0, 40.0, 45.0, 50.0, 55.0, 60.0, 70.0, 80.0)

# Every project-local module a lane script can import, hashed into its result header (rule 15).
_HASHED = ("apply1_lib.py", "crown1_lib.py", "crown1_rank.py", "crown1_b6dp.py",
           "extremal2_lib.py", "extremal1_lib.py", "extremal1_g5cert.py", "extremal1_floor.py",
           "cover5a_floor.py", "species1_dp_v3.py", "htpg1_drive.py", "htpg1_ht.py",
           "soakbank26_localise_v2.py")


def content_hash(script):
    h = hashlib.sha256()
    for p in (script,) + tuple(x for x in _HASHED if x != script):
        with open(os.path.join(HERE, p), "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


def header_lines(script, what):
    return ["### %s  CONTENT-HASH %s  (sha256[:16] of this file plus %s -- rule 15; the tree may "
            "be dirty, so this hash and not git HEAD is the load-bearing line)"
            % (script, content_hash(script), ", ".join(p for p in _HASHED if p != script)),
            "### GENERATOR: chain/%s.  LANE APPLY1, agent apply1." % script,
            "### %s" % what,
            "### No wall-clock or environment datum in this file (rule 5); runtimes go to the log."]


def tag_of(c):
    return "d%d_m%d_g%s_c%d%d%d" % (D, M, ("%.4f" % GD).replace(".", "p"), c[0], c[1], c[2])


def targets_path(c):
    return os.path.join(HERE, "apply1_targets_%s.json" % tag_of(c))


def load_targets(c):
    with open(targets_path(c)) as fh:
        return json.load(fh)


def gram(E):
    E = np.asarray(E, dtype=float)
    return E @ E.T


def min_slack(E, LIM):
    """min over pairs of (<L_i,L_j> - LIM_ij): the domination margin (>= 0 means L dominates)."""
    G = gram(E)
    iu = np.triu_indices(len(E), 1)
    return float(np.min((G - LIM)[iu]))


def snap_target(E, LIM, slack=1e-9, max_iter=200):
    """Contract a target toward its centroid direction until every pairwise cosine exceeds its
    floor by at least `slack` (EXACT feasibility; crown1 admitted targets down to -1e-6, which
    is a real violation of Theorem 6's hypothesis for the pair concerned).  Moving every point
    toward a common unit vector raises every pairwise cosine for a cluster inside a hemisphere;
    the routine VERIFIES the slack after each step rather than assuming it.  Returns
    (E_snapped, eps_used, min_slack_after)."""
    E = np.asarray(E, dtype=float)
    s0 = min_slack(E, LIM)
    if s0 >= slack:
        return E, 0.0, s0
    cen = E.mean(axis=0)
    cen /= np.linalg.norm(cen)
    eps = 1e-8
    for _ in range(max_iter):
        F = (1.0 - eps) * E + eps * cen
        F /= np.linalg.norm(F, axis=1, keepdims=True)
        s = min_slack(F, LIM)
        if s >= slack:
            return F, eps, s
        eps *= 1.5
    raise RuntimeError("snap_target: could not reach slack %.1e (last %.3e)" % (slack, s))


def members_of(c, names=None, n_random=3, seed=7):
    """Members from crown1_members_<tag>.json (READ-ONLY): the 'reach' members that attain the
    envelope plus n_random others chosen by a seeded draw.  Returns [(name, E)]."""
    tag = tag_of(c)
    with open(os.path.join(HERE, "crown1_members_%s.json" % tag)) as fh:
        J = json.load(fh)
    mem = J["members"]
    pick = list(J.get("reach", [])) if names is None else list(names)
    rng = np.random.default_rng(seed)
    others = [k for k in sorted(mem) if k not in pick]
    for k in rng.choice(others, size=min(n_random, len(others)), replace=False):
        pick.append(str(k))
    return [(k, np.asarray(mem[k], dtype=float)) for k in pick], J
