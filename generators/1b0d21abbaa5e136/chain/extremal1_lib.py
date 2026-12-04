#!/usr/bin/env python3
"""STATUS: LIVE -- extremal1_lib.py, LANE EXTREMAL (agent extremal1, Fable, 2026-09-12).

Shared pieces for the extremal1_* scripts: the cell (pair floors from the engine via
cover5a_floor.Cell, READ-ONLY), the structured class members (cover5a's four plus the
vertex types this lane adds), the Monte-Carlo coverage with its standard error, the
inradius zeta and the positive-spanning test, the far-claimant COMPLETION of a near set to
a full mixnorm1 sec 1.1 configuration, and the content hash (rule 15) over this file and
everything it imports, transitively, from the project.

THE CLASS (species1 sec 1.1, cover5a sec 1.1): m unit vectors in R^d -- the claimant
DIRECTIONS -- with pairwise cosines at or below the census pair floors LIM[i, j]
(gamma_min_pair at the norm-box upper corners, raised to the cell's own gamma).  For
census (1, 0, m-1) at (5, 6, 41.4096 deg): cos(T, F_i) <= 0.707245430 (44.98876 deg),
cos(F_i, F_j) <= 0.75 (41.40962 deg).  G_E(x) = sigma(U_j cap(eta_j, x)).

THE VERTEX TYPES.  Six points in R^5 have 14 degrees of freedom modulo SO(5) and 15 pair
constraints, and the all-floors Gram matrix has rank 6 (Schur complement 0.375 > 0), so no
member has every pair at its floor; a VERTEX of the feasible region has 14 active pairs and
the Gram rank obstruction supplies the last equation.  Up to symmetry there are exactly two
vertex types, one per kind of loose pair:
  * the CROWN (cover5a's): the loose pair is far-far; T at the T-F floor from all five F,
    nine F-F pairs at the floor, the tenth at 67.97 deg (w_5 is the reflection of w_4
    through span(w_1, w_2, w_3) on T's 44.99 deg circle -- the intersection of three
    azimuthal-cosine equations with S^3 is two points, so the crown is unique);
  * the T-4 (this lane's): the loose pair is touching-far; the five F form the tight
    regular simplex (pairwise cos 0.75, Gram rank 5, spans R^5), T = sum a_i F_i with
    <T, F_i> = cTF for i = 1..4 and the fifth cosine fixed by |T| = 1 -- the quadratic has
    roots 0.3089 (72.00 deg, feasible) and 0.9968 (infeasible).
Between them runs the 13-active FAMILY (T at floor from F_1..F_4, F_1..F_4 tight, F_5 at
the floor from F_1..F_3; free: the (T, F_5) and (F_4, F_5) cosines, linked by rank 5).
"""
import os, sys, math, hashlib
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cover5a_floor as C5            # READ-ONLY (rule 2): Cell, dp_value, full_cover, admit
import species1_dp_v3 as S            # READ-ONLY: the engine (through C5)

IMPORTS = ("extremal1_lib.py", "cover5a_floor.py", "species1_dp_v3.py", "htpg1_drive.py",
           "htpg1_ht.py", "soakbank26_localise_v2.py")


def content_hash(extra=()):
    """sha256[:16] over this library, every project module it imports (transitively), and
    the caller's own file(s) in `extra` (rule 15's generator content hash)."""
    h = hashlib.sha256()
    for p in tuple(extra) + IMPORTS:
        h.update(open(os.path.join(HERE, p), "rb").read())
    return h.hexdigest()[:16]


def header(out, script, what):
    out("### %s  CONTENT-HASH %s  (sha256[:16] of this file plus extremal1_lib.py, cover5a_floor.py, "
        "species1_dp_v3.py, htpg1_drive.py, htpg1_ht.py, soakbank26_localise_v2.py -- rule 15; the tree "
        "may be dirty, so this hash and not git HEAD is the load-bearing line)" % (script, content_hash((script,))))
    out("### GENERATOR: chain/%s.  ENGINE: chain/species1_dp_v3.py (ENGINE-HASH %s) through chain/cover5a_floor.py "
        "(read-only).  LANE EXTREMAL, agent extremal1.  No wall-clock or environment datum in this file (rule 5)."
        % (script, S.content_hash()))
    out("### %s" % what)


# ------------------------------------------------------------------ geometry
def gram_points(k, cth, dim):
    """k unit vectors in R^dim with every pairwise cosine EXACTLY cth (the Gram matrix
    (1 - cth) I + cth J factored through its top-`dim` eigenvectors; exact when the Gram's
    rank is <= dim, i.e. cth > -1/(k-1) needs dim >= k and cth = -1/(k-1) needs dim >= k-1)."""
    Gm = (1 - cth) * np.eye(k) + cth * np.ones((k, k))
    w, V = np.linalg.eigh(Gm)
    idx = np.argsort(w)[::-1][:dim]
    P = V[:, idx] * np.sqrt(np.maximum(w[idx], 0))
    E = np.zeros((k, dim))
    E[:, :P.shape[1]] = P
    return E / np.linalg.norm(E, axis=1, keepdims=True)


def t4_member(cTF, cFF, d=5):
    """The T-4 vertex: tight far simplex + T at cosine cTF from F_1..F_4; the fifth cosine
    solves a^T G a = 1 with G a = (c, c, c, c, c5).  Returns (E, c5)."""
    F = gram_points(d, cFF, d)
    G = F @ F.T

    def resid(c5):
        a = np.linalg.solve(G, np.array([cTF] * (d - 1) + [c5]))
        return a @ G @ a - 1.0
    # the residual is a quadratic in c5 with one root below cTF; bracket it on [-1, cTF]
    grid = np.linspace(-1.0, cTF, 4001)
    vals = np.array([resid(c) for c in grid])
    sgn = np.sign(vals)
    k = np.nonzero(sgn[:-1] * sgn[1:] <= 0)[0]
    assert len(k) >= 1, "no feasible T-4 root"
    lo, hi = grid[k[0]], grid[k[0] + 1]
    flo = resid(lo)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        fm = resid(mid)
        if fm * flo <= 0:
            hi = mid
        else:
            lo, flo = mid, fm
    c5 = 0.5 * (lo + hi)
    a = np.linalg.solve(G, np.array([cTF] * (d - 1) + [c5]))
    T = a @ F
    T /= np.linalg.norm(T)
    return np.vstack([T[None, :], F]), c5


def crown_member(cTF, cFF, d=5, w5="reflect"):
    """cover5a's crown, rebuilt here from its definition (T = e_1; F_i = cos g e_1 + sin g w_i,
    w_i on S^{d-2} pairwise at the azimuthal cosine that puts F-F at the floor; w_5 the
    reflection of w_4 through span(w_1..w_3), or -centroid for crown-b, or the regular
    simplex on S^{d-2} for the SPREAD crown)."""
    g = math.acos(cTF)
    ca, sa = math.cos(g), math.sin(g)
    cphi = (cFF - ca * ca) / (sa * sa)
    if w5 == "spread":
        W = gram_points(d, -1.0 / (d - 1), d - 1)
    else:
        W = gram_points(d - 1, cphi, d - 1)
        if w5 == "reflect":
            A = W[:d - 2]
            Q, _ = np.linalg.qr(A.T)
            w = W[d - 2]
            wn = 2 * (Q @ (Q.T @ w)) - w
        elif w5 == "centroid":
            wn = -W.mean(axis=0)
            wn /= np.linalg.norm(wn)
        else:
            raise ValueError(w5)
        W = np.vstack([W, wn[None, :]])
    F = np.hstack([ca * np.ones((d, 1)), sa * W])
    return np.vstack([np.eye(1, d), F])


def family13(cTF, cFF, s, d=5):
    """The 13-active family between the crown (s = 0) and the T-4 (s = 1): F_1..F_4 tight
    (pairwise cFF), T at cTF from F_1..F_4, F_5 at cFF from F_1..F_3; the (F_4, F_5) cosine
    is c45 = (1 - s) * c45_crown + s * cFF and the (T, F_5) cosine is then the feasible root of
    the rank-5 condition (det of the 6x6 Gram = 0).  Built by Gram completion: the 6x6 Gram is
    fixed except M[0,5] = M[5,0] = c05; solve det M(c05) = 0 (a quadratic in c05), take the
    root <= cTF, factor.  Returns (E, c45, c05) or None if no root is feasible."""
    # index 0 = T, 1..4 = F_1..F_4, 5 = F_5
    Mfix = np.eye(6)
    for i in range(1, 6):
        for j in range(1, 6):
            if i != j:
                Mfix[i, j] = cFF
    for i in range(1, 5):
        Mfix[0, i] = Mfix[i, 0] = cTF
    # crown's (F_4, F_5) cosine, from its construction
    Ec = crown_member(cTF, cFF, d)
    c45_crown = float(Ec[4] @ Ec[5])
    c45 = (1 - s) * c45_crown + s * cFF
    Mfix[4, 5] = Mfix[5, 4] = c45

    def det_of(c05):
        M = Mfix.copy()
        M[0, 5] = M[5, 0] = c05
        return np.linalg.det(M)
    grid = np.linspace(-1.0, cTF, 4001)
    vals = np.array([det_of(c) for c in grid])
    sgn = np.sign(vals)
    ks = np.nonzero(sgn[:-1] * sgn[1:] <= 0)[0]
    best = None
    for k in ks:
        lo, hi = grid[k], grid[k + 1]
        flo = det_of(lo)
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            fm = det_of(mid)
            if fm * flo <= 0:
                hi = mid
            else:
                lo, flo = mid, fm
        c05 = 0.5 * (lo + hi)
        M = Mfix.copy()
        M[0, 5] = M[5, 0] = c05
        w, V = np.linalg.eigh(M)
        if w.min() < -1e-9:
            continue                       # not PSD: the other root
        idx = np.argsort(w)[::-1][:d]
        E = V[:, idx] * np.sqrt(np.maximum(w[idx], 0))
        E /= np.linalg.norm(E, axis=1, keepdims=True)
        if best is None or c05 > best[2]:
            best = (E, c45, c05)
    return best


def structured_members(cell):
    """cover5a's four (from its own code, read-only) plus this lane's."""
    cTF, cFF = float(cell.LIM[0, 1]), float(cell.LIM[1, 2])
    out = dict(cell.structured_members())
    E4, c5 = t4_member(cTF, cFF, cell.d)
    out["T-4"] = E4
    out["spread crown"] = crown_member(cTF, cFF, cell.d, "spread")
    return out


# ------------------------------------------------------------------ measures
def G_mc(E, xg, rng, n, chunk=400000):
    """sigma{u : max_j <u, eta_j> >= cos x} at every x in xg by direct sampling, one rng
    stream, all grid values from one pass (cover5a's sampler, re-implemented)."""
    m, d = E.shape
    cnt = np.zeros(len(xg))
    tot = 0
    cx = np.cos(np.asarray(xg, dtype=float))
    while tot < n:
        k = min(chunk, n - tot)
        U = rng.normal(size=(k, d))
        U /= np.linalg.norm(U, axis=1, keepdims=True)
        mx = np.sort((U @ E.T).max(axis=1))
        cnt += (k - np.searchsorted(mx, cx, side="left"))
        tot += k
    G = cnt / tot
    se = np.sqrt(np.maximum(G * (1 - G), 0) / tot)
    return G, se


def G_fixed(E, cx_sorted_targets, U):
    """G at cosine thresholds from a FIXED sample U (common random numbers)."""
    mx = np.sort((U @ E.T).max(axis=1))
    return (len(U) - np.searchsorted(mx, cx_sorted_targets, side="left")) / len(U)


def zeta_inradius(E):
    """zeta = min over unit u of max_j <u, eta_j>.  If 0 is not in conv{eta_j} this is
    -dist(0, conv) (minimax duality over the unit ball, attained on the sphere); if 0 is in
    conv it is the inradius of conv{eta_j} about 0 = min over facets of the facet offset.
    Returns (zeta, positively_spans)."""
    from scipy.optimize import linprog
    from scipy.spatial import ConvexHull
    m, d = E.shape
    # positive spanning: max t s.t. E^T lam = 0, sum lam = 1, lam_j >= t
    c = np.zeros(m + 1)
    c[-1] = -1
    A_eq = np.zeros((d + 1, m + 1))
    A_eq[:d, :m] = E.T
    A_eq[d, :m] = 1
    b_eq = np.zeros(d + 1)
    b_eq[d] = 1
    A_ub = np.hstack([-np.eye(m), np.ones((m, 1))])
    r = linprog(c, A_ub=A_ub, b_ub=np.zeros(m), A_eq=A_eq, b_eq=b_eq,
                bounds=[(0, None)] * m + [(None, None)], method="highs")
    spans = bool(r.status == 0 and -r.fun > 1e-10)
    if spans:
        hull = ConvexHull(E)
        # facet equations a.x + b = 0 with a outward unit normal: offset of 0 is -b
        return float(np.min(-hull.equations[:, -1])), True
    # dist(0, conv): min |E^T lam| over the simplex -- a small QP; solve by projected
    # gradient (exact enough: the value is reported to 1e-6 and only its sign is load-bearing)
    lam = np.ones(m) / m
    for it in range(20000):
        g = E @ (E.T @ lam)
        lam2 = lam - 0.5 * g
        # project onto the simplex
        u = np.sort(lam2)[::-1]
        css = np.cumsum(u)
        rho = np.nonzero(u * np.arange(1, m + 1) > (css - 1))[0][-1]
        th = (css[rho] - 1) / (rho + 1.0)
        lam2 = np.maximum(lam2 - th, 0)
        if np.linalg.norm(lam2 - lam) < 1e-14:
            lam = lam2
            break
        lam = lam2
    return -float(np.linalg.norm(E.T @ lam)), False


def zeta_direction(E):
    """The minimising direction u* of max_j <u, eta_j> (by dense sampling + local LP polish);
    used only to BUILD the completion, whose properties are then checked directly."""
    from scipy.optimize import linprog
    m, d = E.shape
    rng = np.random.default_rng(7)
    U = rng.normal(size=(100000, d))
    U /= np.linalg.norm(U, axis=1, keepdims=True)
    vals = (U @ E.T).max(axis=1)
    i = int(np.argmin(vals))
    best, u = vals[i], U[i]
    for _ in range(300):
        c = np.zeros(d + 1)
        c[-1] = 1
        A = np.hstack([E, -np.ones((m, 1))])
        r = linprog(c, A_ub=A, b_ub=-(E @ u), bounds=[(-0.02, 0.02)] * d + [(None, None)], method="highs")
        u2 = u + r.x[:d]
        u2 /= np.linalg.norm(u2)
        v2 = (E @ u2).max()
        if v2 < best - 1e-13:
            best, u = v2, u2
        else:
            break
    return u


def completion(E, r_near, R_far=4.0, a=None, t_thr=None):
    """Complete the near set E (rows = directions, norms r_near) to a full claimant
    configuration Y with far claimants at norm R_far > 2 sqrt 2 so that every clause of
    mixnorm1_SLIVER-SCOPE.md sec 1.1 that is a constraint on the CLAIMANT SET holds:
    packing (|y| >= 2, |y_i - y_j| >= 2), non-vertex (0 in int conv of directions), sliver
    (zeta_total < t_thr = (2/sqrt3 - 1)/L_min), mixed norms.  Construction: u* = the near
    set's zeta direction; b_1..b_{d-1} an orthonormal basis of u*^perp; far directions
    {+-b_k} and f_+ = a u* + sqrt(1-a^2) c with c = normalised sum of the b_k (60 deg from
    each b_k in R^4).  Returns (Y, report dict) -- every property is CHECKED, not assumed."""
    m, d = E.shape
    r_near = np.asarray(r_near, dtype=float)
    Lmin = float(r_near.min())
    if t_thr is None:
        t_thr = (2.0 / math.sqrt(3.0) - 1.0) / Lmin
    if a is None:
        a = 0.5 * t_thr
    u = zeta_direction(E)
    # orthonormal basis of u^perp
    Q, _ = np.linalg.qr(np.hstack([u[:, None], np.eye(d)]))
    B = Q[:, 1:d].T                       # (d-1) x d rows orthonormal, all perp to u
    cvec = B.sum(axis=0)
    cvec /= np.linalg.norm(cvec)
    fplus = a * u + math.sqrt(1 - a * a) * cvec
    far_dirs = np.vstack([B, -B, fplus[None, :]])
    Ynear = E * r_near[:, None]
    Yfar = far_dirs * R_far
    Y = np.vstack([Ynear, Yfar])
    dirs = Y / np.linalg.norm(Y, axis=1, keepdims=True)
    # checks
    D = np.linalg.norm(Y[:, None, :] - Y[None, :, :], axis=2)
    np.fill_diagonal(D, np.inf)
    zt, spans = zeta_inradius(dirs)
    norms = np.linalg.norm(Y, axis=1)
    rep = dict(n_total=len(Y), n_far=len(Yfar), R_far=R_far, a=a, L_min=Lmin, t_thr=t_thr,
               min_norm=float(norms.min()), min_pair_dist=float(D.min()),
               packing_ok=bool(norms.min() >= 2.0 - 1e-12 and D.min() >= 2.0 - 1e-12),
               pos_span=spans, zeta_total=zt, sliver_ok=bool(spans and 0 < zt < t_thr),
               mixed=bool(norms.max() - norms.min() > 1e-9),
               near_in_scope=bool(r_near.max() <= 2 * math.sqrt(2) + 1e-12),
               far_dropped_by_prop41=bool(R_far > 2 * math.sqrt(2)))
    return Y, rep
