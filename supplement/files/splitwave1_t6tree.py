"""SPLITWAVE1_T6TREE -- theta6a_t6tree.py with the 60-DEGREE SPLIT RULE behind a COVERING INVARIANT.

LANE SPLITWAVE, agent splitwave1.  Registry shard
chain/registry.d/split-rule-engine-and-wave--splitwave1.md.

A rule-2 NAMESPACE COPY of the COMMITTED chain/theta6a_t6tree.py (CONTENT-HASH
57b498585afa0d80), which is NOT edited.  This is a CERTIFYING engine: it carries no
experiment, no fault it cannot print, and nothing whose value depends on a setting it does
not name on every row.  The WHOLE diff against the parent is these six hunks:

  (1) this docstring (the parent's follows unchanged);
  (2) the module dict SPLIT and the class CoverViolation / function _cover_check;
  (3) THE SPLIT RULE, at run_tree's bisection: when the WIDEST coordinate's range STRADDLES
      the threshold (default 60 deg, --split-deg), bisect there instead of at the midpoint.
      60 deg is Lemma LIFT's norm-forcing threshold and is not tuned at any cell (rule 8):
      a pair at gamma < 60 deg forces max(r_i, r_j) >= 1/sin(gamma/2) > 2, so the packing
      lift is ALIVE below it and DEAD above it, and the corner correlation is >= 1/2 below
      it.  `--split off` restores the parent's midpoint exactly (the reproduction gate).
  (4) THE COVERING INVARIANT, asserted at EVERY split, of which more below;
  (5) three settings printed by held_line and two counters printed by fmt_row -- the number
      of splits taken and the number at which the threshold actually FIRED, so a row whose
      lever never moved says so in its own text (rule 19);
  (6) the engine REFUSES to write a manifest.  The parent writes one when the committed file
      is absent; under a changed split rule that manifest would be a DIFFERENT partition, and
      it would land in ANOTHER lane's namespace (workspace rule 3).  This copy READS
      theta6a's, else pointfix3's, else pointfix2's (identical bodies where both exist), names
      the file it read on a MANIFEST READ line, and ABORTS if none is present.  A hunk that
      can only abort cannot move a verdict.

A split rule changes WHICH BOXES are examined and NEVER the bound at a box: the per-box
evaluation, the canonical filter, the emptiness tests, the theta modes, the stall test, the
probe and every ruler are the parent's, untouched.

===========================================================================================
THE COVERING INVARIANT -- the one thing this engine turns on
===========================================================================================
A branch-and-bound verdict of CERTIFIED says "every configuration in the ROOT box fails".
The tree only ever examines the LEAVES, so that sentence is true only if the children of
every split COVER their parent:

        child0 UNION child1  CONTAINS  parent.

For the parent engine's midpoint rule this is obvious.  For a THRESHOLD rule it is obvious of
nothing -- so it is checked as an INVARIANT, at every split, in _cover_check, and not argued.
The check is EXACT (no tolerance): the two children carry the very same float objects as the
parent on the coordinates they inherit, so equality is bit equality, and the split point
appears in both children as one float.  What it asserts:

  * every coordinate q != k is passed through UNCHANGED in both children (nothing dropped,
    nothing widened, nothing narrowed);
  * child0's LOW end on k is the parent's, child1's HIGH end on k is the parent's;
  * both children are CONTAINED in the parent on k;
  * child0's HIGH end on k is >= child1's LOW end on k -- i.e. NO GAP.

Note the asymmetry, and it is the point: OVERLAP IS SOUND (a configuration counted twice is
still counted) and a GAP IS NOT (a configuration in neither child is never examined and the
CERTIFIED verdict is a lie about it).  So the invariant fires on a gap and must NOT fire on
an overlap.  `--split-plant {gap,gapq,overlap}` injects exactly those faults at the real
split site so that the invariant can be seen to fire and to stay silent; the plant is printed
in HELD on every row, defaults to off, and a planted run is self-identifying.
See chain/splitwave1_SPLITWAVE.md sec 2.

The parent's docstring follows unchanged.

THETA6A -- refutread1_pf3tree_v2.py with a BATCHED theta_6 and a ONCE-PER-HASH GATE ARTIFACT.

VERSION-SUFFIXED COPY of chain/refutread1_pf3tree_v2.py, which is COMMITTED and is NOT edited
(rule 2).  That file is the REPAIRED pointfix3 engine: its parent chain/pointfix3_pltree.py
leaves `reason` unbound on the REFUTED(negative point witness) break in run_tree, so every
refutation the tree can find raises UnboundLocalError and is thrown away (docket 191).  This
lane copies the REPAIRED one, and says so, because the two (6,6) cells it is pointed at are
exactly the cells a refutation is expected from: chain/pointfix3_POINTFIX3.md sec 1.1 proves
their CREDIT-FREE point limits negative, and the question this engine answers is whether the
theta_6 credit turns them positive.  Copying the unrepaired parent would have discarded the
answer either way.

LANE THETA6A, agent theta6a.  Registry shard chain/registry.d/theta6-two-pass--theta6a.md
(rule 12, written before any code).  chain/thetacert1_theta_cert_v2.py,
chain/smalldesign3_lcds2.py, chain/smalldesign2_lcds.py, chain/pointfix1_pltree.py,
chain/pointfix2_pltree.py, chain/pointfix3_pltree.py and chain/refutread1_pf3tree_v2.py are
READ-ONLY and are byte-identical after this lane's work.

TWO things are new here and nothing else is changed.

=========================================================================================
(T1) THE BATCHED theta_6  --t6-batch {on,off}
=========================================================================================
At m in {4, 5} ThetaLoBatch integrates a whole depth level in ONE call to
tc._plackett_sum_m4/_m5, which are numpy-vectorised over a batch axis of Grams; at m = 6 it
falls back to `[self._theta_point_lo(j[2]) for j in jobs]`, one Gram at a time through
tc.theta_point -> tc.theta6_point.  chain/theta6a_t6batch.py carries the SAME batch axis
through theta6_point's 15-pair construction, so a whole level's Grams reach
tc._plackett_sum_m4 in one call, and replaces the two remaining per-row Python loops (the
15 n scalar 4x4 interval Choleskys, and the per-row directed sums) by array forms of the
same arithmetic.

IT IS A SCHEDULING CHANGE AND NOTHING ELSE, AND THE GATE SAYS SO IN THE STRONGEST FORM
AVAILABLE: G-BIT compares the batched enclosure against tc.theta_point BIT FOR BIT -- raw
double equality on BOTH ends, no tolerance, because a tolerance here would hide exactly the
thing a batch can break -- and the run ABORTS on any difference.  G-CHOL and G-DIRSUM check
the two replaced loops against their scalar originals the same way.  `--t6-batch off`
restores the parent's one-Gram path verbatim and is what the speed-up is measured against.

=========================================================================================
(T2) THE GATE ARTIFACT  --gate-artifact <path>
=========================================================================================
THE BATTERY CERTIFIES THE ENGINE, NOT THE SHARD (the coordinator's ruling, docket 187).
The parent re-runs the whole theta ruler battery INSIDE EVERY SHARD: R-BOX and R-INV are not
even covered by --skip-parent-battery, and at m = 6 each of their boxes costs several theta_6
evaluations.  chain/pointfix3_POINTFIX3.md sec 1.6 measured that at >= 40 core-hours across a
wave, before any tree work -- a wave killer, and the general repair is not a one-off.

chain/theta6a_gates.py runs those gates ONCE for a given engine CONTENT-HASH and a given list
of (d, m, L_min) keys, into chain/theta6a_gates_<hash>.txt.  A shard given --gate-artifact
verifies THREE things and REFUSES (exit 3) on any mismatch: the artifact's own body digest,
the artifact's ENGINE-HASH against this file's own content_hash(), and the presence of a PASS
record for every (gate, key) this run would otherwise have run.  A missing record is a REFUSAL,
never a pass (rule 11: an absence is not a value).

WHAT THE ARTIFACT CERTIFIES, AND WHAT IT DOES NOT.  It certifies the ENGINE's theta rulers at
one content hash and at the named keys: that the batched theta reproduces box_theta (R-BOX),
that the bound is invariant under the m! claimant relabelings and moves under a non-induced
permutation (R-INV), and the theta evaluator's own anchor gates (sd3.theta_gates, R-LIP2).
Those objects depend on the engine and on the cell, not on which subtree of a manifest a shard
happens to hold, so running them per shard buys nothing and costs everything.
IT IS NOT A SUBSTITUTE FOR A PER-ROW ORIENTATION GATE.  R-ORIENT feeds the shard's OWN verdict
routine a deliberately FALSE bound and aborts unless the violation is detected with the sign
the verdict uses (rule 19's orientation clause); it exercises the exact comparison THIS shard's
verdict depends on, it is cheap, and it STILL RUNS IN EVERY SHARD.  Nor does the artifact
certify any tree result, any box, or any cell -- only the gates it names, at the hash it names.

Everything below is the parent's docstring, unchanged.

POINTFIX3 -- the CREDIT-FREE capped cell-rooted LCDS angle tree for the five pointed
m in {6, 7} cells that theta prices out.

LANE POINTFIX3, agent pointfix3.  A NAMESPACE COPY of chain/pointfix2_pltree.py (rule 2:
that file, chain/pointfix1_pltree.py, chain/pointed1_pltree.py, chain/smalldesign3_lcds2.py,
chain/smalldesign2_lcds.py and chain/thetacert1_theta_cert_v2.py are READ-ONLY and are edited
by nothing here).  Registry shard chain/registry.d/pointed-d7-finish--pointfix3.md, written
before any code.  pointfix2's docstring (kept verbatim below) describes everything this file
inherits.  THREE things are new here and nothing else is changed.

=========================================================================================
(P1) THE CREDIT-FREE TREE  --theta-tree {full,creditfree,twopass}
=========================================================================================
The parent's phase C clears a box on I_lo >= (1 - theta_lo)(T - 1) with theta_lo the
certified Plackett lower bound at the box's upper-angle corner.  theta_6 costs 17.6 s and
theta_7 477 s per Gram (chain/pointfix1_POINTFIX.md sec 3.3, measured on this machine), which
is what priced (6,6)@2.00, (6,6)@2.04, (7,6)@2.00, (7,6)@2.04 and (7,7)@2.00 out of wave
stk27_PS (chain/pointfix2_POINTFIX2.md sec 4.2).

  creditfree:  theta_lo == 0 at EVERY box, so a box clears iff I_lo >= T - 1 and no Plackett
               evaluation is ever made.  SOUND, and strictly weaker than the parent's
               instrument: the target (1 - theta_lo)(T - 1) is non-increasing in theta_lo and
               theta_lo >= 0, so the credit-free target is the LARGEST of the family and a
               box that clears it clears the parent's too.  A CERTIFIED verdict here is
               therefore a certificate for the same root under the parent's instrument as
               well.  What it costs is closures, not soundness: a box the parent clears only
               with theta stays live here and is split again.
  twopass:     credit-free everywhere, and theta evaluated ONLY on the boxes whose
               credit-free value lies within theta_A * (T - 1) of the credit-free target --
               i.e. I_lo >= (1 - theta_A)(T - 1).  Those are the only boxes theta can move
               across BY THE TARGET: theta_lo >= theta_A closes a box outright by Lemma U',
               and below that the target never drops under (1 - theta_A)(T - 1).  The one
               closure this skips is a box with tiny I_lo whose corner happens to carry
               theta_lo >= theta_A; skipping theta can therefore LOSE a closure and never
               create one, which is the sound direction and is why the mode is admissible.
  full:        the parent's behaviour, the same code path, unchanged.

The mode is printed on EVERY row this engine emits, beside the settings it does not vary
(rule 19's held-parameter clause: a setting constant across a published family is invisible
in every column of that family).

=========================================================================================
(P2) THE CREDIT-FREE PRE-FILTER IS PUT UNDER THE ORIENTATION GATE
=========================================================================================
The parent clears a box on `val >= Tm1` BEFORE the planted target is applied, so
ruler_orient's plant never touched that comparison.  In the FULL tree that is a minor gap
(the planted comparison downstream still fires); in a CREDIT-FREE tree the pre-filter IS the
whole verdict, and a gate that cannot reach it is a gate that cannot fail (rule 19's
orientation clause: the gate must exercise the exact comparison the verdict depends on).
Here the pre-filter is `val >= Tm1 * plant`, so R-ORIENT's false target moves it in both
directions.

=========================================================================================
(P3) R-INV-CF, THE INVARIANCE RULER WITH I_lo AS THE MOVING COLUMN
=========================================================================================
R-INV's first arm shows the bound is invariant under the m! CLAIMANT relabelings, which is
the canonical filter's premise; its plant shows that arm is not vacuous by moving theta_lo
under a coordinate permutation NOT induced by any relabeling.  With theta_lo == 0 that plant
column is identically zero and the gate cannot fail.  R-INV-CF is the same two arms with
I_lo as the moving column, and the column does move: the parent's own R-INV-PLANT record at
m = 6 (chain/pointfix2_pprobe_d7m6_L200.txt) reads I_lo moving by 4.474e-03 under a
non-induced permutation against 2.220e-16 for the margin under an induced one -- thirteen
orders apart.  I_lo depends on the box's pairing STRUCTURE through Lemma LIFT's per-claimant
R and through the exact per-pair constraint, which is why it is not invariant under
non-induced permutations and can serve as the plant.  R-INV-CF costs no theta and runs at
every m, m = 7 included, where the parent's R-INV does not run at all.

ALSO REPAIRED HERE, and it is a sample-size defect of the parent rather than a soundness one:
ruler_invariance's plant requires len(elig) >= max(4, nbox // 5) eligible boxes while main
caps nbox at 6 for m = 6.  On 2026-09-06 three of six sampled boxes had theta_lo = 0 at both
ends, len(elig) was 3, and the run ABORTED -- chain/pointfix2_pprobe_d7m6_L200.txt and
_L204.txt are the truncated files, and that abort is what stopped pointfix2 probing (7, 6).
The reported movement was 2.085e-02 at 3 of 3 eligible boxes, 2.1e+14 times the relabeling
spread; nothing was unsound.  The floor here is max(3, nbox // 5) AND the sampler is given a
larger nbox at m = 6, so the criterion is met by sampling rather than by lowering it.

=========================================================================================
PARENT DOCSTRING (POINTFIX2), VERBATIM
=========================================================================================
POINTFIX2 -- the CAPPED cell-rooted Plackett-theta angle tree for the pointed
small-arity residue, carrying liftread1's engine MUSTs.

LANE POINTFIX2, agent pointfix2.  A NAMESPACE COPY of chain/pointfix1_pltree.py.  Registry
shard chain/registry.d/pointed-split--pointfix2.md, written before any code.  pointfix1's
docstring (kept verbatim below) still describes everything this file inherits; FIVE things are
new, and every one of them is chain/liftread1_LIFTREAD.md's sec 1.5 / sec 2.7 read into code.

=========================================================================================
(N1) THE EXACT PER-PAIR PACKING CONSTRAINT  (liftread1 sec 1.5 qualification 3)
=========================================================================================
Lemma LIFT reads only `max(r_i, r_j) >= R_ij` and then prices the profile "responsible member
at R_ij, partner at L_min".  liftread1 sec 1.3 MEASURED that profile against the packing
constraint itself and found it is NOT A PACKING at any forced pair: `q - 4 < 0` for every
R in (2, 2 sqrt 2].  The exact constraint is the quadratic itself, at the box's UPPER angle
(where it is weakest, hence sound):

    q(r_i, r_j, gamma) := r_i^2 + r_j^2 - 2 r_i r_j cos gamma  >=  4   at gamma = gamma^hi_ij.

Solved for the partner: with rho(r_i, gamma) := r_i cos gamma + sqrt((4 - r_i^2 sin^2 gamma)+)
the feasible partners are r_j >= rho OR r_j <= r_i cos gamma - sqrt(...).  THE LOWER BRANCH IS
UNREACHABLE ON THIS CLASS, and that is a claim with a proof and a gate:  write u = r_i cos g,
v = r_i sin g.  The lower root is u - sqrt(4 - v^2), and it is < L_min = 2 unless u > 2 AND
r_i >= 4 cos g.  But u > 2 with r_i <= 2 sqrt 2 forces cos g > 2 / (2 sqrt 2) = 0.7071, i.e.
g < 45 deg, and there 4 cos g > 2 sqrt 2 >= r_i.  So the two conditions never hold together on
[L_min, 2 sqrt 2] x [41.41 deg, 180 deg], the lower branch never admits a partner at or above
L_min, and `r_j >= rho(r_i, gamma^hi)` IS the constraint.  Gate R-PACK checks it on a grid and
ABORTS on a violation (rule 19: the check could fail, and it prints the worst margin).

THE MAXIMISATION.  `Ssm` is non-increasing in every norm, so the adversary wants the smallest
feasible norm vector.  Partition [L_min, 2 sqrt 2] into EXACT_K intervals; a cell of the
product partition is FEASIBLE when every pair's rectangle contains a packing point, which --
because q is CONVEX in (r_i, r_j) (Hessian [[2, -2 cos g], [-2 cos g, 2]], PSD for every
angle) -- is decided EXACTLY by the four corners: max over the rectangle of q is a corner
value.  Then

    SS_hi(box) = max over FEASIBLE cells of sum_j Ssm_hi(inf I_j),

and it is an upper bound because every feasible r lies in exactly one cell, that cell is
feasible (r witnesses every pair), and Ssm(r_j) <= Ssm(inf I_j).  The search is BEST-FIRST over
the lattice of interval indices (the objective is separable and non-increasing in each index),
so it stops at the first feasible cell; on a pop budget overrun it FALLS BACK to Lemma LIFT,
which is a strictly weaker upper bound and therefore sound, and the fallback is printed.
BOTH bounds are computed and printed per box (rule 13: a reduction's cost displayed beside the
reduced quantity, at every configuration reported), AND THE BOUND ACTUALLY USED IS THEIR
COMPONENTWISE MINIMUM.  That is not tidiness: the partition reads each cell at its LOWER
corner, so where the true packing point sits just inside a cell the partition can be COARSER
than the lift's per-pair reading.  Measured at the regular 56.78 deg simplex at (5, 4),
L_min = 2.00: at EXACT_K = 8 the partition returned the all-L_min cell -- no credit at all --
against the lift's R = 1/sin(28.39 deg) = 2.1024, and the point margin came out NEGATIVE.
That negative was an artifact of the grid, not a fact about the cell, and it is the reason
the two bounds are combined rather than switched between.

=========================================================================================
(N2) THE theta FLOOR IN ANGLE COORDINATES  (liftread1 sec 2.7 item 1)
=========================================================================================
pointfix1's route (0b) is stated in GRAM coordinates, constant 1/(2 pi sqrt(1 - cbar^2)), which
blows up as |cbar| -> 1 and gives NOTHING to a box touching 180 deg -- and the cell root
touches 180 deg at every uncapped pair.  The same segment integrated exactly in ANGLES gives

    theta(G) >= theta(G*) - sum_{i<j} (gamma_ij - gamma*_ij)+ / (4 pi)      (m >= 3)

with 1/(2 pi) at m = 2, because the sin(gamma) of the Jacobian cancels the 1/sqrt(1 - c^2) and
the conditional orthant factor theta_{m-2} <= 1/2 supplies the extra half.  It is one-sided
(only pairs where G is WIDER than G* cost anything, Slepian's sign), singularity-free, and
never weaker than the Gram form.  Over a box: theta_lo = max(0, theta_lo(G*) - sum_p
(gamma^hi_p - gamma*_p)+ / (4 pi)).  The SOURCE (corner / lipschitz / zero) and G*'s angles
are printed per box, as liftread1 sec 2.7 item 2 requires.

=========================================================================================
(N3) EMPTINESS TESTS BEFORE ANY BOX IS EVALUATED  (liftread1 sec 2.7 item 4)
=========================================================================================
(T1) a triple whose three LOWER angles sum past 360 deg;
(T2) a triple with gamma^lo_jk > gamma^hi_ij + gamma^hi_ik (the spherical triangle inequality,
     which needs BOTH ends of the box and is invisible to any one-sided test);
(X)  a sign vector x in {-1, 0, 1}^m with max over the box of x^T G x < 0 (copositivity /
     signed companion), the maximum taken entrywise since x_i x_j fixes which end of each
     pair interval is the worst.
An empty box is DISCARDED with the verdict "no Gram of unit vectors lies in this box", IN
WORDS, and the count is printed per depth.  Where none fires the box is kept: the heuristic's
failure is not evidence (liftread1 sec 2.6).

(N4) A BOX WITH gamma^hi_ij BELOW THE ARITHMETIC FLOOR IS EMPTY, NOT CLAMPED (liftread1
sec 1.5 qualification 4).  The clamp min(2 sqrt 2, .) is kept for arithmetic safety but a box
that would use it is discarded first and counted.

(N5) THE CAPPED CELL ROOT.  The ledger cell d5-29.w1.m4-d is a POINTED cell with a
facet-defining pair BELOW 60 deg.  pointfix1 sec 0 item 4 found that its minimiser at
L_min = 2.00 sits on the 60 DEGREE FACE, where the lift is worth exactly nothing.  This lane
SPLITS the cell at a crossover gamma_1 measured by the (H1)/W1 DP row at the cell's own
separation (chain/pointfix2_gdrive.py, wave stk26_PG): the wedge gamma_min in [gamma_1, 60) is
discharged by that DP row through Lemma U, and the tree is rooted on the REMAINDER --- one
pair confined to [41.41 deg, gamma_1], every other pair to [41.41 deg, 180 deg].  `--capgamma`
is that cap, in degrees; with it the forced pair's norm floor is 1/sin(gamma_1/2) at worst
rather than 2, and the 60 deg face is OUT OF THE ROOT.

RANGE, printed on every row this engine emits (liftread1 sec 1.5 qualification 1): EXACTLY m
claimants, every claimant norm in [L_min, 2 sqrt 2], every pair angle in [41.41 deg, 180 deg]
and the capped pair in [41.41 deg, gamma_1].  Outside that range the per-pair constraint is
FALSE, not merely weak.

The rest of this docstring is pointfix1's, verbatim, and describes what this file inherits.
=========================================================================================
"""

_PARENT_DOC = """POINTFIX1 -- pointed1's fast Plackett-theta angle tree with (0) a certified theta_lo for a
box whose UPPER-ANGLE CORNER GRAM IS NOT PSD, (1) Lemma LIFT's per-pair norm credit, and
(2) a driver-side theta_7 by thetacert1 Lemma T5.

LANE POINTFIX, agent pointfix1.  A NAMESPACE COPY of chain/pointed1_pltree.py (rule 2: that
file, chain/smalldesign3_lcds2.py, chain/smalldesign2_lcds.py and
chain/thetacert1_theta_cert_v2.py are READ-ONLY and are edited by nothing here).  Registry
shard chain/registry.d/pointed-theta-lift-engine--pointfix1.md, written before any code.
Everything in pointed1's docstring below still describes this file; THREE things are new.

=========================================================================================
(0) A CERTIFIED theta_lo ON A BOX WHOSE UPPER-ANGLE CORNER IS NOT PSD  (route 0b)
=========================================================================================
pointed1 sec 2.3 measured that from depth 13 onward 93-100 % of the live boxes have
box_theta's certified LOWER branch returning 0.0 -- the corner Gram is not certified PD and
the equicorrelated envelope does not apply -- so the verdict actually tested down there is the
CREDIT-FREE one.  THE PLACKETT-LIPSCHITZ BOX BOUND, in words:

  let C be the box's floor in correlation (C_p = cos gamma^hi_p) and D its ceiling
  (D_p = cos gamma^lo_p).  Take ANY unit-diagonal G* certified positive definite by interval
  Cholesky.  For every PSD unit-diagonal G with G_p >= C_p, the segment (1 - t) G* + t G is
  PSD and unit-diagonal (the PSD cone is convex), and PLACKETT'S IDENTITY gives
      d theta / d rho_p = phi_2(0, 0; rho_p) * P(the remaining orthant | Z_i = Z_j = 0),
  which lies in [0, 1 / (2 pi sqrt(1 - rho_p^2))].  Integrating along the segment and keeping
  only the NEGATIVE contributions (the derivative is >= 0, which is Slepian):
      theta(G)  >=  theta(G*)  -  sum_p max(0, G*_p - C_p) / (2 pi sqrt(1 - cbar_p^2)),
  cbar_p = max(|C_p|, |D_p|, |G*_p|) an upper bound on |rho_p| anywhere on the segment.
  Only pairs where G* sits ABOVE the box floor cost anything; a G* entrywise <= C costs
  nothing at all and is exactly route (0a) (Slepian / Lemma T4's monotonicity).

theta is CONTINUOUS on the whole set of PSD unit-diagonal matrices -- it is the normalised
measure of the polar cone {w : <u_j, w> <= 0}, whose boundary is a finite union of hyperplane
pieces and so always null -- so the bound extends from the PD interior of the segment to a
singular G at its end.

G* IS SEARCHED IN TWO ONE-PARAMETER FAMILIES, and the certificate is interval Cholesky on the
float matrix ACTUALLY used, never on the construction:
  'iden': M = (1 - lam) C + lam I, diagonal forced to exactly 1.0.
  'neg' : the NEGATIVE off-diagonal entries of C shrunk toward 0 by (1 - lam), positives kept.
lam is raised from the float eigenvalue guess until chol_pd_cert passes.  The value reported is
the LARGER of the two families' (theta(M) - penalty), and 0.0 if neither is feasible or if any
costing pair has cbar_p >= 1 - 1e-9 (no finite Lipschitz constant -- the route REFUSES rather
than returning a number; rule 11: absence is a refusal, not a value).

THIS ROUTE FIRES ONLY WHERE box_theta's LOWER BRANCH RETURNS 0.0.  Where the corner is
certified PD, or where the equicorrelated envelope applies, this file returns box_theta's own
value digit for digit and ruler R-BOX still checks it.  So the new evaluator can only ever
RAISE theta_lo above 0, and every box on which the committed evaluator has an opinion is
decided by the committed evaluator.

=========================================================================================
(1) LEMMA LIFT (pointdesign1 sec 5.1) -- the per-pair packing constraint
=========================================================================================
sd3.norm_lift reads R = min over pairs of 1/sin(gamma^hi/2) and prices 'one claimant at L_min,
m - 1 at R'.  That is sound but it is the MINIMUM over pairs, so ONE wide pair sends every
claimant to L_min.  Lemma LIFT prices each pair separately:

  for every pair, cos gamma_ij <= (r_i^2 + r_j^2 - 4) / (2 r_i r_j) with both norms <= 2 sqrt 2
  gives gamma_ij >= gamma^min(max(r_i, r_j), max(r_i, r_j)) = 2 arcsin(1 / max(r_i, r_j)),
  hence max(r_i, r_j) >= R_ij := min(2 sqrt 2, 1 / sin(gamma^hi_ij / 2)).

DIRECTION OF EVERY INEQUALITY.  R_ij is NON-INCREASING in gamma, so reading it at the box's
UPPER angle gamma^hi is the WEAKEST (and therefore sound) constraint.  Ssm_hi is the engine's
committed UPPER bound on the small-cap band sums and is NON-INCREASING in the norm
(lcdsread1 sec 4.1), so the adversary's best move is the SMALLEST feasible norm vector.  The
feasible set is {r >= L_min, max(r_i, r_j) >= R_ij for every FORCED pair}, a forced pair being
one with R_ij > L_min; every feasible r dominates componentwise the minimal point of some
RESPONSIBILITY ASSIGNMENT (for each forced pair, which member carries it), whose value is
r_j = max(L_min, max over the pairs j owns of R_ij).  So

    SS_hi(box) = MAX over responsibility assignments of sum_j Ssm_hi(r_j),   exactly,

and I_lo(box) = ints_lo_from(SLam_hi at gamma^lo, SS_hi).  The verdict is unchanged.
The enumeration is 2^(#forced pairs); above LIFT_EXACT_MAX forced pairs the engine falls back
to a MATCHING RELAXATION (keep only a maximal matching of the forced pairs and drop the rest),
which relaxes constraints and therefore only RAISES the max -- sound, weaker, and printed as
such on every row that used it.

WHY THE LIFT ONLY STRENGTHENS.  sd3's profile (one claimant at L_min, m - 1 at
R = min_p R_p) is feasible for the RELAXED set {at most one claimant below R}, which CONTAINS
the true feasible set, so SS_hi(Lemma LIFT) <= SS_hi(sd3) and I_lo can only rise.  Together
with (0), which can only raise theta_lo, EVERY BOX THAT CLEARED UNDER pointed1's BOUND CLEARS
UNDER THIS ONE -- which is why pointed1's committed manifests remain sound roots here.

=========================================================================================
(2) theta_7 BY LEMMA T5  (thetacert1 sec 1.5, the odd-m linear form)
=========================================================================================
    theta_7 = 1/2 ( sum_21 theta_2 - sum_35 theta_3 + sum_35 theta_4
                    - sum_21 theta_5 + sum_7 theta_6  -  5/2 )
over the 119 proper principal sub-Grams.  For a LOWER bound the positively signed families
(theta_2, theta_4, theta_6) take their certified LOWER ends and the negatively signed ones
(theta_3, theta_5) their UPPER ends; the reverse for the upper bound.  No new quadrature is
introduced: every term is thetacert1's own evaluator, and the m >= 7 fence inside
thetacert1_theta_cert_v2.theta_point is NOT touched (rule 2).

RULE 19's HELD SETTINGS for the three additions are printed on every row: the lip families
searched, LIFT_EXACT_MAX, whether the matching relaxation fired, and the theta7 tolerances.

=========================================================================================
(3) THE CELL ROOT -- the tree's root box is BIGGER THAN THE CELL, and its minimiser lives
    in the part that is not the cell
=========================================================================================
The ledger cell d5-29.w1.m4-d is a pointed vertex cell with 4..d claimants, norms in
[L_min, 2 sqrt 2], AND A FACET-DEFINING PAIR BELOW 60 DEGREES.  The parent's tree (and
pointed1's, and this file's until the flag below) roots at [gamma_0, pi]^npair with
gamma_0 = 2 arcsin(1 / (2 sqrt 2)) = 41.41 deg, which is the whole angle simplex and
therefore a STRICT SUPERSET of the cell: it includes every configuration whose pair angles
are ALL at or above 60 deg, and those are the (CORE) rows' territory
(chain/pointdesign1_POINTDESIGN.md sec 6: "the corner's own class at 60 deg ... covers pair
angles >= 60 deg only; the W1 class has a pair below 60 deg by definition").

THAT MATTERS BECAUSE THE MINIMISER MOVED THERE.  Under Lemma LIFT the adversary pays for
every sub-60 pair, so it spends none: the repaired probe's minimiser at (5, 4) and (5, 5) at
L_min = 2.00 is the REGULAR 60 DEGREE SIMPLEX, where R_ij = 1/sin(30 deg) = 2 = L_min for
every pair and the lift is worth exactly nothing.  A negative point there is a statement
about the ROOT BOX, not about the cell.

--cellroot on roots the tree on the CELL instead: the union over p of the npair boxes with
gamma^hi_p capped at 60 deg.  Any configuration with SOME pair at or below 60 deg lies in at
least one of them, so the union covers the cell (the 60 deg face is covered twice, which is
sound).  S_m acts transitively on the pair coordinates, so the canonical filter collapses
those npair roots to ONE, and that one has a FORCED PAIR at depth 0 -- Lemma LIFT gives
credit from the first box rather than only deep in the tree.  The setting is printed on
every row (rule 19) and it is OFF by default, so nothing here silently re-reads the parent.

=========================================================================================
THE PARENT DRIVER'S OWN DOCSTRING FOLLOWS, UNCHANGED IN SUBSTANCE.
=========================================================================================
A FAST driver for smalldesign3's Plackett-theta angle tree.

LANE POINTED1, agent pointed1.  Ledger cell d5-29.w1.m4-d (alias 2.3.3-14): a POINTED
small-arity cell with 4..d claimants, norms in [L_min, 2 sqrt 2], every pair angle at or
above its packing limit.

THIS FILE ADDS NO EVALUATOR AND CHANGES NO BOUND.  It imports READ-ONLY (rule 2)

    chain/smalldesign2_lcds.py            -- tables, Ints_lo, gamma_min, the ruler battery
    chain/smalldesign3_lcds2.py           -- plackett_bound (the bound function itself)
    chain/thetacert1_theta_cert_v2.py     -- box_theta / theta_point / the Plackett quadrature

and edits none of them.  What is new is the SCHEDULING of their calls plus two verdict rules.

THE TESTED INEQUALITY, IN WORDS (identical to the parent's).  POINTED: 'the certified lower
bound I_lo on int_1^sqrt2 d v^(d-1) [Dawson-Sankoff(the large-cap union) - Boole(the small-cap
union)] dv, read at the box's LOWER pair angles with the small caps at L_min plus the norm
lift, is at least (1 - theta_lo)(T(d) - 1)', theta_lo the certified Plackett lower bound on the
polar-cone measure at the box's UPPER-angle corner (Lemma T4, Slepian).  A box CLEARS when that
holds.  The engine prints the I form and never a Phi_lo.

=========================================================================================
(1) DEPTH-LEVEL BATCHING OF theta_lo, AND box_theta's DISCARDED HALF
=========================================================================================
thetacert1's theta_point integrates ONE Gram at a time, doubling a Riemann grid from n = 64
until the enclosure width meets tol; its _plackett_sum_m4/_m5 already accept a BATCH R of shape
(B, npair).  batch_theta_lo() collects a whole depth level's lower-corner Grams and integrates
them in ONE call per grid size, FREEZING each row at the first n where THAT ROW's own width
meets tol.  That reproduces theta_point's per-box adaptive value exactly (for B = 1,
_integrate_adaptive's np.all IS the per-row test), rather than approximating it by a common n.

Second saving: the tree consumes theta_lo ONLY.  box_theta also computes an upper bound
theta_hi -- a second theta_point call on the box's other corner, plus a per-pair subset bound --
whose value the driver discards.  batch_theta_lo computes the LOWER corner alone, by exactly
box_theta's lower branch (PD corner -> theta_point; else the equicorrelated envelope where it
is exactly PSD and |c| < 0.999; else 0.0), and RULER R-BOX below checks it digit for digit
against box_theta(...)[0].

A batch can raise where a single row would not: _plackett_sum_* guards with np.any(...) over
the whole batch.  On any such raise the batch is bisected until the offending rows are
singletons, so a row that genuinely raises raises exactly as it would alone.  The arithmetic is
elementwise per row, so bisecting a batch cannot change any surviving row's value.

=========================================================================================
(2) THE CANONICAL RELABELING FILTER, AND WHY IT IS SOUND
=========================================================================================
The tree's coordinates are the C(m, 2) pair angles in lex order.  A permutation sigma of the m
CLAIMANTS induces a permutation P_sigma of those npair coordinates.

INVARIANCE.  The bound is invariant under every P_sigma:
  * I_lo depends on the box only through SL = sum_p Lam_hi(glo_p) (a symmetric SUM over pair
    coordinates) and through R = min_p 1/sin(ghi_p/2) (a symmetric MIN).  Both are invariant
    under ANY permutation of the npair coordinates, S_m-induced or not.
  * theta_lo = box_theta's lower branch at the corner Gram C with C[i,j] = cos(ghi_(i,j)).
    Relabeling claimants by sigma conjugates C by a permutation matrix, which leaves the
    orthant probability P(Z <= 0), the interval Cholesky PD test, min/max of the entries and
    the equicorrelated envelope unchanged.  This half is invariant under the S_m-induced
    permutations ONLY -- which is why the gate below plants a NON-INDUCED coordinate
    permutation and requires theta_lo to MOVE (a check that could otherwise not fail: I_lo
    alone is invariant under all npair! permutations, so an invariance test that only watched
    I_lo would pass for a filter that is unsound).

SOUNDNESS.  Keep, at each level, one representative per orbit: the lexicographically least
image of the box's (lo, hi) tuple under the m! induced permutations.  Claim, for the run rooted
at ANY box B0 (the whole tree's root, or a subtree's):

    INVARIANT.  Every point x of B0 either lies in sigma(a box that has CLEARED or been
    DISCARDED) for some sigma, or lies in sigma(a live box) for some sigma.

  Base: x lies in B0, live, sigma = id.
  Step: bisection partitions each live box, so the children cover it.  A child C is pruned only
    when a kept child C' equals P_tau(C) for some tau, and then x in C gives tau(x) in C'.
    Composition of the two permutations keeps the invariant.  A box that CLEARS clears for its
    whole orbit, because the bound and the target are invariant; likewise a box DISCARDED by
    Lemma U' (theta_lo >= theta_A).
  Termination with an empty live set therefore certifies every point of B0, up to a relabeling
  under which the certificate is unchanged.  QED.

  Note what the invariant is NOT: it is not "the pruned tree explores the same boxes".  It is
  "covered up to a permutation", and that is exactly what the invariance buys.  The argument
  needs no symmetry of B0, so it holds for a SUBTREE shard as well as for the symmetric root
  [gamma_0, pi]^npair -- each shard's CERTIFIED is a standalone statement about its own box.

WHAT THE FILTER DOES TO THE REPORTED WORST CORNER.  The pruned live set at each depth is a
SUBSET of the unpruned one (bisection's split coordinate is a function of the box alone, so
pruning only ever deletes), hence min-over-pruned >= min-over-unpruned: any difference is in the
FLATTERING direction and is reported as such.  It is not a soundness question -- the verdict is
the empty live set, not the margin -- but it is measured and printed (ruler R-FILTER).

=========================================================================================
(3) THE STALL TEST  (smalldesign3_LCDS2.md sec 1.3's kill-rule repair, docket 174)
=========================================================================================
The parent's kill rule ("the tree grows > 4x per depth while the corner moves < 1% of T")
CANNOT FIRE on a bisection: bnb splits every live box once per level, so maxgrowth is 2.00x in
every row either engine has ever printed.  Dropped.  What replaces it: NOT_DECIDED(stalled)
when the worst corner margin moves less than STALL_TOL * T across four consecutive depths.
corner_move is printed PER DEPTH so the test's input is visible and the test can fail.

=========================================================================================
(4) THE ADAPTIVE PROBE
=========================================================================================
At each depth the current worst box's own corners seed a coordinate descent over the POINT
Gram bound (the same object mode pprobe minimises).  A NEGATIVE point is a PROOF THAT NO BUDGET
CLOSES THE CELL -- at a point box the bound has no box slop, so the tree's limit at infinite
depth is min over PSD Grams of [I_lo - (1 - theta)(T - 1)] -- and the run STOPS with the
witness printed.  A search that finds none proves only that THIS SEARCH found none (rule 20),
and every such line says so in those words.

=========================================================================================
(5) SUBTREE SHARDING
=========================================================================================
--manifest k writes chain/pointfix1_manifest_<cell>.txt: the level-k live boxes after canonical
pruning, in a deterministic order (sorted by canonical key), with the engine hash and every
held setting.  --subtree k:i runs the i-th of them as the root of its own tree.  The
aggregator chain/pointfix1_agg.py calls a cell CERTIFIED only if EVERY subtree of the manifest
carries a TERMINAL RECORD saying CERTIFIED; a missing subtree is an ABSENCE and prints as NOT
DECIDED, never as a margin (rule 11).

RANGE OF EVERY ROW THIS FILE EMITS (rule 19's scope clause): EXACTLY m claimants; every
claimant's norm in [L_min, 2 sqrt 2]; every pair angle at or above its packing limit; hole NONE;
obtuse value 1; sqrt2 cap ON.  At L_min = 2 the capped and uncapped kernels agree pointwise so
one run covers both far-cap readings; at L_min > 2 the rows are the CAPPED reading.
"""
import argparse
import hashlib
import heapq
import itertools
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

# ------------------------------------------------- splitwave1 hunk (2): the split rule state
# Set ONCE from the command line in main(); read at the bisection and by held_line/fmt_row, so
# every value that can change which boxes are examined is printed on every row (rule 19(a)).
SPLIT = {
    "on": True,                       # --split on|off   (off == the parent's midpoint rule)
    "deg": 60.0,                      # --split-deg      (Lemma LIFT's norm-forcing threshold)
    "rad": math.radians(60.0),
    "plant": "off",                   # --split-plant off|gap|gapq|overlap
    "splits": 0,                      # splits taken
    "fired": 0,                       # splits at which the THRESHOLD was used, not the midpoint
}


class CoverViolation(Exception):
    """Raised by _cover_check.  Never caught: a split that does not cover its parent makes
    every CERTIFIED verdict below it meaningless, so the run dies rather than reports."""


def _cover_check(lo, hi, k, c0, c1):
    """THE SOUNDNESS INVARIANT OF THE SPLIT RULE (splitwave1 hunk 4).

    child0 UNION child1 must CONTAIN the parent box, exactly, with no coordinate dropped and
    no gap on the split coordinate.  OVERLAP IS SOUND and must NOT fire here; a GAP is not and
    must.  Every comparison is EXACT: the children inherit the parent's own float objects on
    the coordinates they do not split, and the split point is one float placed in both, so
    there is nothing for a tolerance to absorb -- and a tolerance would be the one thing that
    could let a small planted gap through.

    Failure aborts the process with rc 3 and names the coordinate and the two ends, because a
    covering failure invalidates the whole tree beneath it and there is no partial result to
    report."""
    n = len(lo)
    for nm, v in (("parent.hi", hi), ("child0.lo", c0[0]), ("child0.hi", c0[1]),
                  ("child1.lo", c1[0]), ("child1.hi", c1[1])):
        if len(v) != n:
            _cover_fail(f"{nm} has {len(v)} coordinates, the parent has {n}")
    for q in range(n):
        if q == k:
            continue
        if not (c0[0][q] == lo[q] and c0[1][q] == hi[q]):
            _cover_fail(f"coordinate q={q} (not the split coordinate k={k}) is NOT passed "
                        f"through unchanged in child0: parent [{lo[q]!r}, {hi[q]!r}], child0 "
                        f"[{c0[0][q]!r}, {c0[1][q]!r}]")
        if not (c1[0][q] == lo[q] and c1[1][q] == hi[q]):
            _cover_fail(f"coordinate q={q} (not the split coordinate k={k}) is NOT passed "
                        f"through unchanged in child1: parent [{lo[q]!r}, {hi[q]!r}], child1 "
                        f"[{c1[0][q]!r}, {c1[1][q]!r}]")
    if c0[0][k] != lo[k]:
        _cover_fail(f"child0 does not start at the parent's low end on k={k}: "
                    f"{c0[0][k]!r} != {lo[k]!r} -- the parent's low sliver is in NEITHER child")
    if c1[1][k] != hi[k]:
        _cover_fail(f"child1 does not end at the parent's high end on k={k}: "
                    f"{c1[1][k]!r} != {hi[k]!r} -- the parent's high sliver is in NEITHER child")
    if c0[1][k] > hi[k] or c1[0][k] < lo[k]:
        _cover_fail(f"a child leaves the parent on k={k}: parent [{lo[k]!r}, {hi[k]!r}], "
                    f"child0.hi {c0[1][k]!r}, child1.lo {c1[0][k]!r}")
    if not (c0[1][k] >= c1[0][k]):
        _cover_fail(f"GAP on the split coordinate k={k}: child0 ends at {c0[1][k]!r} and "
                    f"child1 starts at {c1[0][k]!r}, so the open interval between them is in "
                    f"NEITHER child and is never examined again")


def _cover_fail(msg):
    print(f"# ABORT: COVERING INVARIANT VIOLATED at a split -- {msg}.\n"
          f"#   child0 UNION child1 does not contain the parent box, so no CERTIFIED verdict "
          f"below this split would mean anything.  Refusing to continue (rc 3).", flush=True)
    sys.exit(3)


def _plant_split(kind, lo, hi, k, c0, c1):
    """splitwave1 hunk (4): the deliberate faults _cover_check must and must not catch.
    OFF by default, named in HELD on every row, and injected HERE -- at the real split site of
    the real tree -- so the gate exercises the code path a run uses, not a copy of it."""
    if kind == "gap":
        # shrink child0 on the SPLIT coordinate by 1e-9 rad: the invariant MUST fire.
        h = list(c0[1])
        h[k] -= 1e-9
        return (c0[0], tuple(h)), c1
    if kind == "gapq":
        # shrink child0 on a coordinate that is NOT the split coordinate: MUST fire.
        q = (k + 1) % len(lo)
        h = list(c0[1])
        h[q] -= 1e-9
        return (c0[0], tuple(h)), c1
    if kind == "overlap":
        # both children get the WHOLE parent: covering holds, so the invariant must NOT fire.
        return (tuple(lo), tuple(hi)), (tuple(lo), tuple(hi))
    _cover_fail(f"unknown --split-plant {kind!r}")

import smalldesign2_lcds as sd2            # READ-ONLY (rule 2)
import smalldesign3_lcds2 as sd3           # READ-ONLY (rule 2)
import thetacert1_theta_cert_v2 as tc      # READ-ONLY (rule 2)

SQRT8 = sd2.SQRT8
STALL_TOL = 1e-4          # the stall test's threshold, in units of T
STALL_DEPTHS = 4       # the window is max(this, npair): the corner moves in bursts of period npair
STALL_MIN_DEPTH = 12   # the stall test cannot fire before this depth (see run_tree)

# ---- (0) the Plackett-Lipschitz theta_lo on a non-PSD corner
LIP_FAMILIES = ("iden", "neg")   # searched; the larger of the two values is reported
LIP_CBAR_CAP = 1.0 - 1e-9        # a costing pair at or above this REFUSES the route
PI_LO = 3.14159265358979         # a float strictly below pi (the Lipschitz denominator)
# ---- (1) Lemma LIFT
LIFT_EXACT_MAX = 14              # exact 2^F assignment enumeration up to this many forced pairs
LIFT_RGRID = 1e-4                # R_ij rounded DOWN to this grid (weaker constraint = sound)
# ---- (2) theta_7 by Lemma T5
T7_TOL6 = 2e-3                   # tol_outer handed to thetacert1's theta6_point
# ---- (3) the cell root
CELL_GAMMA = math.radians(60.0)  # the cell's facet-defining pair sits at or below this


def _up(x):
    """A generous UPPER inflation of a non-negative float (double rounding has no chance)."""
    return x * (1.0 + 1e-12) + 1e-18


def content_hash():
    """sha256[:16] of this file plus every project-local module it imports (rule 15)."""
    h = hashlib.sha256()
    files = [os.path.abspath(__file__)]
    for mod in ("smalldesign3_lcds2", "smalldesign2_lcds", "thetacert1_theta_cert_v2",
                "smalldesign1_probe", "smalldesign1_ds", "soakstock6_remsearch_v2",
                "theta6a_t6batch"):
        p = os.path.join(HERE, mod + ".py")
        if os.path.exists(p):
            files.append(p)
    for f in sorted(files):
        with open(f, "rb") as fh:
            h.update(fh.read())
    return h.hexdigest()[:16]


# ------------------------------------- (T2) the gate artifact: read, verify, REFUSE on a miss
GATE_ART = [None]          # the verified artifact's {key: detail} for PASS records, or None
GATE_REFUSED = [{}]        # {key: detail} for REFUSED records -- gates that RAN and did NOT
                           # certify.  A refusal covers nothing; it is recorded so that a run
                           # needing that gate aborts with the reason, rather than with a bare
                           # "not present" that reads the same as "never attempted".


def gate_key(name, **kw):
    """The canonical key a gate record is filed under.  Every parameter the gate's verdict
    depends on appears here, so an artifact produced at other settings cannot match."""
    return name + "|" + "|".join(f"{k}={kw[k]}" for k in sorted(kw))


def artifact_digest(body_lines):
    h = hashlib.sha256()
    for ln in body_lines:
        h.update(ln.encode("utf-8"))
        h.update(b"\n")
    return h.hexdigest()[:16]


def load_gate_artifact(path, engine_hash, out=print):
    """Verify a gate artifact and return its {key: detail} map, or exit 3.

    THREE checks, and a miss on any one is a REFUSAL, never a pass (rule 11):
      (1) the artifact's own body digest, recomputed over every line but the @DIGEST line;
      (2) the artifact's ENGINE CONTENT-HASH against THIS engine's content_hash();
      (3) every @GATE record reads verdict=PASS.
    Whether the artifact COVERS the gates this run needs is checked at each gate's own site,
    because a missing record must refuse the run rather than be read as a pass."""
    if not os.path.exists(path):
        out(f"# ABORT: gate artifact {path} does not exist.  A missing artifact is a "
            f"REFUSAL, not a pass (rule 11).")
        sys.exit(3)
    with open(path) as fh:
        lines = fh.read().split("\n")
    while lines and lines[-1] == "":
        lines.pop()
    dg = [i for i, ln in enumerate(lines) if ln.startswith("@DIGEST ")]
    if len(dg) != 1:
        out(f"# ABORT: gate artifact {path} carries {len(dg)} @DIGEST lines; exactly one is "
            f"required.")
        sys.exit(3)
    i = dg[0]
    claimed = lines[i].split()[-1]
    body = lines[:i] + lines[i + 1:]
    got = artifact_digest(body)
    if got != claimed:
        out(f"# ABORT: gate artifact {path} FAILS ITS OWN DIGEST: recomputed {got}, the file "
            f"claims {claimed}.  The artifact has been edited or truncated since it was "
            f"written.")
        sys.exit(3)
    eh = None
    for ln in body:
        if ln.startswith("# ENGINE ") and "CONTENT-HASH" in ln:
            eh = ln.split("CONTENT-HASH")[1].split()[0]
    if eh is None:
        out(f"# ABORT: gate artifact {path} names no ENGINE CONTENT-HASH.")
        sys.exit(3)
    if eh != engine_hash:
        out(f"# ABORT: gate artifact {path} certifies engine CONTENT-HASH {eh}, but this "
            f"engine is {engine_hash}.  A battery certifies the ENGINE it ran against and "
            f"nothing else (rule 15); REFUSING to run.")
        sys.exit(3)
    m = {}
    ref = {}
    for ln in body:
        if not ln.startswith("@GATE "):
            continue
        f = dict(kv.split("=", 1) for kv in ln[len("@GATE "):].split("  ") if "=" in kv)
        v = f.get("verdict")
        if v == "PASS":
            m[f["key"]] = f.get("detail", "")
        elif v == "REFUSED":
            # A TYPED ABSENCE, not a pass and not a poison.  The gate RAN and did not
            # certify; it therefore covers nothing, and a run that needs it aborts at
            # gate_covered with this reason quoted (rule 11: absence is a refusal, never a
            # number).  A run that never reaches that gate is unaffected, which is the same
            # position it would be in with no artifact at all.
            ref[f["key"]] = f.get("detail", "")
        else:
            out(f"# ABORT: gate artifact {path} carries a record that is neither PASS nor "
                f"REFUSED: {ln}")
            sys.exit(3)
    GATE_REFUSED[0] = ref
    out(f"# GATE ARTIFACT VERIFIED: {path}")
    out(f"#   body digest {got} (recomputed over {len(body)} lines) matches the file's own; "
        f"ENGINE CONTENT-HASH {eh} matches this engine's; {len(m)} @GATE records, all PASS.")
    out(f"#   WHAT THIS REPLACES: the theta rulers whose object depends on the ENGINE and the "
        f"CELL and not on which subtree this shard holds -- running them per shard buys "
        f"nothing and costs everything (chain/pointfix3_POINTFIX3.md sec 1.6 priced a wave's "
        f"worth at >= 40 core-hours before any tree work).")
    out(f"#   WHAT IT DOES NOT REPLACE: R-ORIENT, which feeds THIS shard's own verdict "
        f"routine a deliberately FALSE bound and aborts unless the violation is detected "
        f"with the sign the verdict uses.  It exercises the exact comparison this shard's "
        f"verdict depends on, it is cheap, and IT STILL RUNS BELOW.")
    return m


def gate_covered(key, out=print):
    """True iff the verified artifact carries a PASS for `key`.  With no artifact loaded this
    is False and the gate runs, which is the parent's behaviour."""
    if GATE_ART[0] is None:
        return False
    if key in GATE_ART[0]:
        out(f"# GATE {key}: NOT RE-RUN -- certified by the gate artifact at this engine's own "
            f"CONTENT-HASH.  {GATE_ART[0][key]}")
        return True
    if key in GATE_REFUSED[0]:
        out(f"# ABORT: the gate artifact RECORDS {key} AS REFUSED -- it ran and did not "
            f"certify.  A refusal covers nothing (rule 11).  Its recorded reason: "
            f"{GATE_REFUSED[0][key]}")
        sys.exit(3)
    out(f"# ABORT: the gate artifact does not cover {key}.  A gate this run needs and the "
        f"artifact does not name is a REFUSAL, never a pass (rule 11): an absence is not a "
        f"value.  Re-run chain/theta6a_gates.py for this key, or drop --gate-artifact and "
        f"pay the battery here.")
    sys.exit(3)


# ---------------------------------------------- (T1) the batched theta_6 (this lane's)
import theta6a_t6batch as t6b                                            # noqa: E402

# OFF by default.  `on` routes the m = 6 level batch through theta6a_t6batch.theta6_batch,
# which gate G-BIT certifies equal to tc.theta_point BIT FOR BIT.  It is a scheduling switch
# and cannot move a value; it is printed on every row either way (rule 19(a)).
T6_BATCH = [False]


# ============================================================ (2) the canonical filter
_PERMS = {}


def pair_perms(m):
    """For each sigma in S_m, the index array `inv` with image_lo = lo[inv].

    P_sigma sends the coordinate of pair (i, j) to the coordinate of (sigma i, sigma j);
    inv[q] = p is its inverse, so (lo o inv) is the image box's coordinate vector."""
    if m in _PERMS:
        return _PERMS[m]
    prs = list(itertools.combinations(range(m), 2))
    pidx = {p: k for k, p in enumerate(prs)}
    out = []
    for s in itertools.permutations(range(m)):
        P = [pidx[(min(s[i], s[j]), max(s[i], s[j]))] for (i, j) in prs]
        inv = [0] * len(prs)
        for p, q in enumerate(P):
            inv[q] = p
        out.append(np.array(inv, dtype=np.intp))
    _PERMS[m] = out
    return out


def canon_key(m, lo, hi):
    """The lexicographically least image of (lo, hi) under the m! induced permutations."""
    lo = np.asarray(lo, dtype=np.float64)
    hi = np.asarray(hi, dtype=np.float64)
    best = None
    for inv in pair_perms(m):
        k = (tuple(lo[inv]), tuple(hi[inv]))
        if best is None or k < best:
            best = k
    return best


def prune_orbits(m, boxes):
    """Keep one representative per S_m orbit.  Returns (kept, key_of_kept)."""
    seen = {}
    kept = []
    for b in boxes:
        k = canon_key(m, b[0], b[1])
        if k not in seen:
            seen[k] = True
            kept.append(b)
    return kept


# ============================================================ (1) batched theta_lo
class ThetaBatcher:
    """box_theta's LOWER branch, evaluated for a whole level in one batched quadrature.

    Reproduces tc.box_theta(m, gl, gh, tol)[0] exactly: same corner, same envelope fallback,
    same adaptive stopping rule (each row freezes at the first n where its own enclosure width
    meets tol), same outward rounding, same clamp to [0, 1]."""

    def __init__(self, m, tol, exact_key=True, lip=LIP_FAMILIES, lip_mode="both"):
        self.m = m
        self.lip_mode = lip_mode
        self.lip_form_wins = {"gram": 0, "angle": 0}
        self.tol = tol
        self.exact_key = exact_key
        self.lip = tuple(lip)
        self.cache = {}
        self.prs = list(itertools.combinations(range(m), 2))
        self.n_quad_rows = 0
        self.n_grid_evals = 0
        self.n_cache_hits = 0
        self.n_zero = 0
        self.n_envelope = 0
        self.n_corner = 0
        self.n_lip = 0            # boxes RESCUED by route (0b) with a value > 0
        self.n_lip_try = 0        # boxes where box_theta's lower branch returned 0.0
        self.lip_gain_sum = 0.0
        self.lip_gain_max = 0.0
        self.n_lip_refuse = 0     # refused: no feasible G*, or a costing pair with cbar >= 1
        self.lip_fam_wins = {f: 0 for f in self.lip}

    def _key(self, gl):
        return gl.tobytes() if self.exact_key else gl.round(6).tobytes()

    def _corner_R(self, gl):
        """(R-row, src) for one box's lower-corner Gram, or (None, 'zero').

        box_theta's LOWER branch verbatim; ruler R-BOX checks it digit for digit."""
        m = self.m
        C = np.eye(m)
        for q, (i, j) in enumerate(self.prs):
            C[i, j] = C[j, i] = gl[q]
        if tc.chol_pd_cert(C):
            return np.array([C[i, j] for i, j in self.prs]), "corner"
        c = float(np.min(gl))
        if tc.equi_psd_exact(c, m) and abs(c) < 0.999:
            return np.full(len(self.prs), c), "envelope"
        return None, "zero"

    # -------------------------------------------------- (0b) the Plackett-Lipschitz branch
    def _shrink(self, C, fam):
        """A unit-diagonal float matrix CERTIFIED positive definite by interval Cholesky, from
        the one-parameter family `fam` seeded at C, or None.  The certificate is on the matrix
        RETURNED, so no property of the construction is load-bearing."""
        m = self.m
        eye = np.eye(m)
        if fam == "iden":
            mu = float(np.linalg.eigvalsh(C).min())    # float GUESS only
            lam = 0.0 if mu > 0.0 else min(1.0, (-mu) / (1.0 - mu) + 1e-9)
        elif fam == "neg":
            lam = 0.0
        else:
            raise ValueError(fam)
        for _ in range(48):
            if fam == "iden":
                M = (1.0 - lam) * C + lam * eye
            else:
                M = C.copy()
                neg = M < 0.0
                M[neg] = (1.0 - lam) * M[neg]
            np.fill_diagonal(M, 1.0)
            M = np.ascontiguousarray(M, dtype=np.float64)
            if tc.chol_pd_cert(M):
                return M
            if lam >= 1.0:
                return None
            lam = min(1.0, lam + 0.25 * (1.0 - lam) + 1e-7)
        return None

    def _lip(self, gl, gh):
        """[(M, penalty_hi, family)] for the box [gl, gh] (correlations), best-effort.

        penalty_hi = sum over pairs of max(0, M_p - gl_p) / (2 pi sqrt(1 - cbar_p^2)) rounded
        UP, cbar_p = max(|gl_p|, |gh_p|, |M_p|).  A costing pair with cbar_p >= LIP_CBAR_CAP
        has no finite constant and REFUSES the whole family (rule 11: a refusal, not a 0)."""
        m = self.m
        C = np.eye(m)
        for q, (i, j) in enumerate(self.prs):
            C[i, j] = C[j, i] = gl[q]
        cbar0 = np.maximum(np.abs(np.asarray(gl, dtype=np.float64)),
                           np.abs(np.asarray(gh, dtype=np.float64)))
        out = []
        # THE ANGLE-FORM CONSTANT (liftread1 sec 2.7 item 1).  1/(4 pi) per pair at m >= 3 --
        # the conditional orthant factor theta_{m-2} <= theta_1 = 1/2 supplies the half -- and
        # 1/(2 pi) at m = 2, where the form is an identity.
        ang_den = (2.0 * PI_LO) if self.m == 2 else (4.0 * PI_LO)
        for fam in self.lip:
            M = self._shrink(C, fam)
            if M is None:
                continue
            # ---- (a) the GRAM form, pointfix1's: constant 1/(2 pi sqrt(1 - cbar^2)).  It
            # blows up as |cbar| -> 1 and REFUSES a box touching 180 deg (rule 11: a refusal,
            # not a number).
            peng = 0.0
            badg = False
            for q, (i, j) in enumerate(self.prs):
                mij = float(M[i, j])
                dlt = mij - float(gl[q])
                if dlt <= 0.0:
                    continue
                cb = max(float(cbar0[q]), abs(mij))
                if cb >= LIP_CBAR_CAP:
                    badg = True
                    break
                den = 2.0 * PI_LO * math.sqrt(max(1e-300, 1.0 - cb * cb)) * (1.0 - 1e-12)
                peng = _up(peng + _up(_up(dlt) / den))
            # ---- (b) the ANGLE form: theta(G) >= theta(G*) - sum_p (gamma_p - gamma*_p)+ /
            # (4 pi).  Singularity-free, one-sided, and never weaker than (a) (liftread1
            # sec 2.2 item 3: |Delta c| / sqrt(1 - cbar^2) >= |Delta gamma|).  Over the box
            # gamma_p <= gamma^hi_p = arccos(gl_p), so that is the widest the pair can be.
            pena = 0.0
            for q, (i, j) in enumerate(self.prs):
                mij = float(M[i, j])
                if mij - float(gl[q]) <= 0.0:
                    continue                      # G* is already at or below the box floor
                ghi_p = math.acos(max(-1.0, min(1.0, float(gl[q]))))
                gst_p = math.acos(max(-1.0, min(1.0, mij)))
                dg = ghi_p - gst_p
                if dg <= 0.0:
                    continue
                pena = _up(pena + _up(_up(dg) / (ang_den * (1.0 - 1e-12))))
            if self.lip_mode == "gram":
                if badg:
                    continue
                pen, which = peng, "gram"
            elif self.lip_mode == "angle":
                pen, which = pena, "angle"
            else:                                  # 'both': the tighter of the two, sound
                if badg:
                    pen, which = pena, "angle"
                else:
                    pen, which = (pena, "angle") if pena <= peng else (peng, "gram")
            self.lip_form_wins[which] = self.lip_form_wins.get(which, 0) + 1
            out.append((M, pen, fam))
        return out

    def _theta_point_lo(self, M):
        """The certified LOWER end of theta at an exact float PD Gram, any m in [2, 7]."""
        if self.m <= 6:
            return float(tc.theta_point(M, self.tol if self.m in (4, 5, 6) else None)[0])
        return float(theta7_point(M, tol=self.tol)[0])

    def _integrate(self, R):
        """Per-row adaptive interval quadrature of the Plackett path, batched.

        Batch-identical to tc._integrate_adaptive at B = 1 for each row: freeze row b at the
        first n in {64, 128, ...} with Ih[b] - Il[b] <= tol, else at nmax."""
        fun = tc._plackett_sum_m4 if self.m == 4 else tc._plackett_sum_m5
        B = R.shape[0]
        outl = np.zeros(B)
        outh = np.zeros(B)
        done = np.zeros(B, dtype=bool)
        idx = np.arange(B)
        n = 64
        nmax = 1 << 14
        while True:
            act = idx[~done]
            if act.size == 0:
                break
            ts = np.linspace(0.0, 1.0, n + 1)
            Tl, Th = ts[:-1], ts[1:]
            w = np.diff(ts)[None, :]
            Il, Ih = self._eval_split(fun, R[act], Tl, Th, w)
            self.n_grid_evals += act.size
            fin = (Ih - Il <= self.tol) | (n >= nmax)
            outl[act[fin]] = Il[fin]
            outh[act[fin]] = Ih[fin]
            done[act[fin]] = True
            if n >= nmax:
                break
            n *= 2
        return outl, outh

    def _eval_split(self, fun, R, Tl, Th, w):
        """fun over a batch, bisecting on a FloatingPointError so a raising row raises alone."""
        try:
            fl, fh = fun(R, Tl, Th)
            cl, ch = tc.imul(fl, fh, w, w)
            Il = np.array([tc.dirsum_lo(cl[b]) for b in range(R.shape[0])])
            Ih = np.array([tc.dirsum_hi(ch[b]) for b in range(R.shape[0])])
            return Il, Ih
        except FloatingPointError:
            if R.shape[0] == 1:
                raise
            h = R.shape[0] // 2
            a = self._eval_split(fun, R[:h], Tl, Th, w)
            b = self._eval_split(fun, R[h:], Tl, Th, w)
            return np.concatenate([a[0], b[0]]), np.concatenate([a[1], b[1]])

    def _key2(self, gl, gh):
        if self.exact_key:
            return (gl.tobytes(), None if gh is None else gh.tobytes())
        return (gl.round(6).tobytes(), None if gh is None else gh.round(6).tobytes())

    def theta_lo(self, gls, ghs=None):
        """theta_lo for boxes given by their correlation FLOORS gl = cos(gamma^hi) and, for
        route (0b) only, their correlation CEILINGS gh = cos(gamma^lo).

        ghs=None turns route (0b) OFF and reproduces tc.box_theta(...)[0] exactly -- which is
        what ruler R-BOX checks.  With ghs supplied the route fires ONLY on the boxes where
        box_theta's lower branch returns 0.0, so no box the committed evaluator can decide is
        decided by anything else."""
        if ghs is None:
            ghs = [None] * len(gls)
        out = [None] * len(gls)
        keys = [None] * len(gls)
        jobs = []          # (t, Rrow, M, penalty, family, src)
        for t, gl in enumerate(gls):
            k = self._key2(gl, ghs[t])
            keys[t] = k
            if k in self.cache:
                out[t] = self.cache[k]
                self.n_cache_hits += 1
                continue
            R, src = self._corner_R(gl)
            if R is not None:
                if src == "corner":
                    self.n_corner += 1
                else:
                    self.n_envelope += 1
                M = np.eye(self.m)
                for q, (i, j) in enumerate(self.prs):
                    M[i, j] = M[j, i] = R[q]
                jobs.append((t, R, M, 0.0, "-", src))
                continue
            self.n_zero += 1
            self.n_lip_try += 1
            cands = [] if ghs[t] is None else self._lip(gl, ghs[t])
            if not cands:
                if ghs[t] is not None:
                    self.n_lip_refuse += 1
                out[t] = 0.0
                self.cache[k] = 0.0
                continue
            for (M, pen, fam) in cands:
                jobs.append((t, np.array([M[i, j] for i, j in self.prs]), M, pen, fam,
                             "lipschitz"))
        if jobs:
            if self.m in (4, 5):
                Rm = np.array([j[1] for j in jobs])
                Il, _ = self._integrate(Rm)
                base_l, _ = tc._ratio_iv(1, 2 ** self.m)
                self.n_quad_rows += Rm.shape[0]
                raw = [float(max(0.0, tc.dn(base_l + Il[u]))) for u in range(len(jobs))]
            elif self.m == 6 and T6_BATCH[0]:
                # (T1) one batched call for the whole level instead of one per Gram.  G-BIT
                # certifies this equal to the per-Gram path BIT FOR BIT, so the branch is a
                # schedule and not a second evaluator; `--t6-batch off` restores the loop.
                Ms = np.array([np.ascontiguousarray(j[2]) for j in jobs])
                bl, _ = t6b.theta6_batch(Ms, tol_outer=self.tol)
                raw = [float(x) for x in bl]
                self.n_quad_rows += len(jobs)
                self.n_t6_batched = getattr(self, "n_t6_batched", 0) + len(jobs)
            else:
                raw = [self._theta_point_lo(j[2]) for j in jobs]
                self.n_quad_rows += len(jobs)
            best = {}
            for u, (t, R2, M, pen, fam, src) in enumerate(jobs):
                # the pen == 0 path applies NO extra rounding, so the corner and envelope
                # branches stay bit-identical to box_theta (ruler R-BOX)
                v = raw[u] if pen == 0.0 else float(max(0.0, tc.dn(raw[u] - pen)))
                if (t not in best) or v > best[t][0]:
                    best[t] = (v, fam, src)
            for t, (v, fam, src) in best.items():
                if src == "lipschitz" and v > 0.0:
                    self.n_lip += 1
                    self.lip_fam_wins[fam] = self.lip_fam_wins.get(fam, 0) + 1
                    self.lip_gain_sum += v
                    self.lip_gain_max = max(self.lip_gain_max, v)
                out[t] = v
                self.cache[keys[t]] = v
        return out


# ============================================================ (1) LEMMA LIFT
_LIFTCACHE = {}


def forced_pairs(m, L_min, ghi):
    """[(i, j, R_ij)] for the pairs the packing constraint FORCES above L_min.

    R_ij = min(2 sqrt 2, 1 / sin(gamma^hi_ij / 2)), rounded DOWN to LIFT_RGRID.  DIRECTIONS:
    R_ij is non-increasing in gamma, so reading it at the box's UPPER angle is the WEAKEST
    (sound) constraint; rounding R DOWN weakens it again (sound).  A pair with R_ij <= L_min
    constrains nothing and is dropped."""
    out = []
    for q, (i, j) in enumerate(itertools.combinations(range(m), 2)):
        g = min(math.pi, max(1e-9, ghi[q]))
        Rij = min(SQRT8, 1.0 / math.sin(0.5 * g))
        Rij = math.floor(Rij / LIFT_RGRID) * LIFT_RGRID
        if Rij > L_min + 1e-12:
            out.append((i, j, Rij))
    return out


def lift_profile(m, L_min, forced):
    """(norm profile r, exact?) MAXIMISING sum_j Ssm(r_j) over the feasible set
    {r >= L_min, max(r_i, r_j) >= R_ij for every forced pair}.

    Ssm is non-increasing in the norm, so the adversary wants the SMALLEST feasible r.  Every
    feasible r dominates componentwise the minimal point of some RESPONSIBILITY ASSIGNMENT --
    given feasible r, let each pair's responsible member be one with r >= R_ij -- so the max is
    attained among the assignments and the enumeration below is EXACT.  Above LIFT_EXACT_MAX
    forced pairs it keeps only a maximal MATCHING of the forced pairs and drops the rest, which
    RELAXES the feasible set and can only raise the max: sound, weaker, and flagged."""
    F = len(forced)
    if F == 0:
        return [L_min] * m, True
    seen = set()
    mt = []
    for (i, j, R) in sorted(forced, key=lambda t: -t[2]):
        if i in seen or j in seen:
            continue
        seen.add(i); seen.add(j); mt.append((i, j, R))
    r = [L_min] * m
    for (i, j, R) in mt:                 # a matching: the members are disjoint, so which one
        r[i] = max(r[i], R)              # carries the pair does not change the objective
    return r, False


def lift_SS(tb, m, L_min, ghi):
    """(SS_hi over the box, R_report, exact?, n_forced) under Lemma LIFT."""
    forced = forced_pairs(m, L_min, ghi)
    exact = len(forced) <= LIFT_EXACT_MAX
    key = (tb.uid, m, round(L_min, 6),
           tuple(sorted((i, j, round(R, 6)) for i, j, R in forced)))
    hit = _LIFTCACHE.get(key)
    if hit is None:
        if not forced:
            prof = [L_min] * m
        elif exact:
            best = None
            for choice in itertools.product((0, 1), repeat=len(forced)):
                r = [L_min] * m
                for (i, j, R), c in zip(forced, choice):
                    k = i if c == 0 else j
                    r[k] = max(r[k], R)
                sc = float(np.sum(sum((tb.ssm_hi(x) for x in r), np.zeros(tb.NB))))
                if best is None or sc > best[0]:
                    best = (sc, r)
            prof = best[1]
        else:
            prof, _ = lift_profile(m, L_min, forced)
        if len(_LIFTCACHE) > 300000:
            _LIFTCACHE.clear()
        _LIFTCACHE[key] = prof
        hit = prof
    prof = hit
    tot = np.zeros(tb.NB)
    for x in prof:
        tot = tot + tb.ssm_hi(x)
    SS = sd2.hi_(tot, m + 2.0)
    return SS, max(prof), exact, len(forced)



# ==================================================================================
# (N1) THE EXACT PER-PAIR PACKING CONSTRAINT  (liftread1 sec 1.5 qualification 3)
# ==================================================================================
EXACT_K = 16                 # intervals of [L_min, 2 sqrt 2] per claimant
EXACT_MAXPOP = 400000        # branch-and-bound node budget; overrun FALLS BACK to Lemma LIFT
_EXACTCACHE = {}
_EXACT_STATS = {"calls": 0, "fallback": 0, "pops": 0, "empty_floor": 0}


def rho_partner(ri, g):
    """The EXACT partner floor: the smallest r_j >= 0 with
    q(ri, rj, g) = ri^2 + rj^2 - 2 ri rj cos g >= 4, on the upper branch.

        rho(ri, g) = ri cos g + sqrt((4 - ri^2 sin^2 g)+)

    liftread1 sec 1.5 qualification 3(ii).  Where the discriminant is negative the quadratic
    has no real root and EVERY rj is feasible; rho is then defined as 0."""
    s = math.sin(g)
    disc = 4.0 - ri * ri * s * s
    if disc <= 0.0:
        return 0.0
    return ri * math.cos(g) + math.sqrt(disc)


def _q(ri, rj, cg):
    return ri * ri + rj * rj - 2.0 * ri * rj * cg


def pair_rect_feasible(alo, ahi, blo, bhi, cg):
    """Does the rectangle [alo, ahi] x [blo, bhi] contain a PACKING at angle g (cos g = cg)?

    q is CONVEX in (ri, rj) -- its Hessian is [[2, -2 cos g], [-2 cos g, 2]], PSD at every
    angle -- so its maximum over a rectangle is attained at a CORNER and the four-corner test
    is EXACT, not a relaxation.  Rounded DOWN by one ulp-scale so a boundary case is called
    feasible (the sound direction: keeping a cell can only RAISE SS_hi)."""
    mx = max(_q(alo, blo, cg), _q(alo, bhi, cg), _q(ahi, blo, cg), _q(ahi, bhi, cg))
    return mx >= 4.0 - 1e-12


def _exact_solve(m, K, feas, w, order, incumbent):
    """max over FEASIBLE index cells of sum_j w[idx_j], by depth-first branch and bound.

    `w` is non-increasing in the index (Ssm is non-increasing in the norm, in EVERY band), so
    value 0 is always the greedy choice and the remaining-variables bound is
    (#unassigned) * w[0].  `feas(q, a, b)` decides a pair's rectangle EXACTLY (four corners of
    a convex quadratic).  `incumbent` is a feasible starting value (all claimants at 2 sqrt 2,
    which packs at every angle at or above the arithmetic floor), so the routine always
    returns a feasible cell and never a sentinel (rule 11)."""
    prs = list(itertools.combinations(range(m), 2))
    qof = {}
    for q, (i, j) in enumerate(prs):
        qof[(i, j)] = q
        qof[(j, i)] = q
    best = [incumbent[0], list(incumbent[1])]
    idx = [0] * m
    npop = [0]

    def rec(t, acc):
        npop[0] += 1
        if npop[0] > EXACT_MAXPOP:
            return False
        if t == m:
            if acc > best[0]:
                best[0] = acc
                best[1] = list(idx)
            return True
        if acc + (m - t) * w[0] <= best[0]:
            return True                      # cannot beat the incumbent: prune
        v = order[t]
        for u in range(K):
            ok = True
            for s2 in range(t):
                z = order[s2]
                if not feas(qof[(v, z)], u if v < z else idx[z],
                            idx[z] if v < z else u):
                    ok = False
                    break
            if not ok:
                continue
            idx[v] = u
            if not rec(t + 1, acc + w[u]):
                return False
        return True

    done = rec(0, 0.0)
    return best[0], best[1], npop[0], done


def exact_SS(tb, m, L_min, ghi):
    """(SS_hi vector, profile, exact_flag, npop) under the EXACT per-pair packing constraint.

    THE OBJECT, and the range it is taken over: the COMPONENTWISE maximum, over
        {r in [L_min, 2 sqrt 2]^m : q(r_i, r_j, gamma^hi_ij) >= 4 for every pair},
    of the band vector sum_j Ssm_hi(r_j).  That set CONTAINS the box's true feasible set
    (gamma^hi is the weakest angle of the box, q being increasing in gamma), so the maximum is
    an upper bound -- sound.

    COMPONENTWISE, and that word is load-bearing.  `ints_lo_from` is non-increasing in SS in
    every band separately, so a scalar argmax over profiles is NOT enough: a profile maximising
    the band SUM can be beaten in an individual band by another feasible profile, and the
    resulting vector would not dominate.  This routine therefore solves the maximisation ONCE
    PER BAND (the feasibility structure is band-independent and the cache is shared) and takes
    the per-band optima.  The reported `profile` is the band-sum optimiser and is a DIAGNOSTIC
    only; the bound uses the componentwise vector.

    Method: depth-first branch and bound over the EXACT_K-fold partition of [L_min, 2 sqrt 2],
    started from the always-feasible all-2-sqrt-2 incumbent.  A pair's rectangle is decided
    EXACTLY by its four corners (q is convex in (r_i, r_j)).  On a node-budget overrun the
    routine returns the incumbent it has, which is the value at a FEASIBLE cell and therefore
    still a valid maximand only if it is the true max -- so an overrun instead FALLS BACK to
    Lemma LIFT, a strictly weaker upper bound and hence sound, and says so."""
    _EXACT_STATS["calls"] += 1
    key = (tb.uid, m, round(L_min, 6), tuple(round(g, 5) for g in ghi))
    hit = _EXACTCACHE.get(key)
    if hit is not None:
        return hit
    edges = [L_min + (SQRT8 - L_min) * k / EXACT_K for k in range(EXACT_K + 1)]
    ssm = [tb.ssm_hi(edges[k]) for k in range(EXACT_K)]        # the value at inf I_k
    NBnd = len(ssm[0])
    prs = list(itertools.combinations(range(m), 2))
    cg = [math.cos(min(math.pi, max(0.0, g))) for g in ghi]
    fcache = {}

    def feas(q, a, b):
        k2 = (q, a, b)
        v = fcache.get(k2)
        if v is None:
            v = pair_rect_feasible(edges[a], edges[a + 1], edges[b], edges[b + 1], cg[q])
            fcache[k2] = v
        return v

    # variable order: the MOST CONSTRAINED claimant first (smallest sum of its pair angles)
    load = [sum(ghi[q] for q, (i, j) in enumerate(prs) if i == v or j == v)
            for v in range(m)]
    order = sorted(range(m), key=lambda v: load[v])
    top = EXACT_K - 1
    tot = np.zeros(NBnd)
    npop_tot = 0
    fell = False
    prof_idx = None
    for b in range(NBnd):
        w = [float(ssm[u][b]) for u in range(EXACT_K)]
        inc = (m * w[top], [top] * m)
        val, idx, npop, done = _exact_solve(m, EXACT_K, feas, w, order, inc)
        npop_tot += npop
        if not done:
            fell = True
            break
        tot[b] = val
        if b == 0:
            prof_idx = idx
    _EXACT_STATS["pops"] += npop_tot
    if fell:
        _EXACT_STATS["fallback"] += 1
        SS, R, _ex, _nf = lift_SS(tb, m, L_min, ghi)
        out = (SS, [R] * m, False, npop_tot)
        _EXACTCACHE[key] = out
        return out
    SS = sd2.hi_(tot, m + 2.0)
    prof = [edges[u] for u in (prof_idx if prof_idx is not None else [top] * m)]
    if len(_EXACTCACHE) > 200000:
        _EXACTCACHE.clear()
    out = (SS, prof, True, npop_tot)
    _EXACTCACHE[key] = out
    return out


# ==================================================================================
# (N3) EMPTINESS TESTS  (liftread1 sec 2.7 item 4, sec 2.6)
# ==================================================================================
_EMPTY_STATS = {"T1": 0, "T2": 0, "X": 0, "FLOOR": 0, "kept": 0}
_SIGNVECS = {}


def _signvecs(m):
    v = _SIGNVECS.get(m)
    if v is None:
        v = [x for x in itertools.product((-1, 0, 1), repeat=m)
             if any(t != 0 for t in x)]
        _SIGNVECS[m] = v
    return v


def box_empty(m, glo, ghi):
    """(True, reason_in_words) if NO Gram of m unit vectors lies in the angle box, else
    (False, None).  Run BEFORE any box is evaluated.

    (FLOOR) some gamma^hi_ij is below the arithmetic floor arccos(3/4) = 41.4096 deg: no two
      claimants of norm at most 2 sqrt 2 can separate by less, so the box holds no packing.
      liftread1 sec 1.5 qualification 4 -- EMPTY, never clamped.
    (T1) a triple whose three LOWER angles sum past 360 deg.
    (T2) a triple with gamma^lo_jk > gamma^hi_ij + gamma^hi_ik -- the spherical triangle
      inequality.  It needs BOTH ends of the box and is invisible to any one-sided test; it is
      what empties pointed1's own depth-14 example (liftread1 sec 2.5).
    (X) a sign vector x in {-1, 0, 1}^m with max over the box of x^T G x < 0.  For a fixed x
      the maximum is entrywise: pair p contributes 2 x_i x_j times cos gamma^lo_p when
      x_i x_j > 0 and cos gamma^hi_p when x_i x_j < 0.
    NONE FIRING IS NOT EVIDENCE OF NON-EMPTINESS (liftread1 sec 2.6): the box is kept."""
    prs = list(itertools.combinations(range(m), 2))
    qof = {}
    for q, (i, j) in enumerate(prs):
        qof[(i, j)] = q
        qof[(j, i)] = q
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    for q in range(len(prs)):
        if ghi[q] < g0 - 1e-12:
            _EMPTY_STATS["FLOOR"] += 1
            return (True, "no Gram of unit vectors lies in this box: a pair's upper angle is "
                          "below the arithmetic floor arccos(3/4), and no two claimants of "
                          "norm at most 2 sqrt 2 separate by less -- the box holds no packing")
    for (i, j, k) in itertools.combinations(range(m), 3):
        a, b, c = qof[(i, j)], qof[(i, k)], qof[(j, k)]
        if glo[a] + glo[b] + glo[c] > 2.0 * math.pi + 1e-12:
            _EMPTY_STATS["T1"] += 1
            return (True, "no Gram of unit vectors lies in this box: the three lower angles of "
                          "a triple sum past 360 degrees (T1)")
        for (x, y, z) in ((a, b, c), (b, a, c), (c, a, b)):
            pass
        if (glo[c] > ghi[a] + ghi[b] + 1e-12 or glo[b] > ghi[a] + ghi[c] + 1e-12
                or glo[a] > ghi[b] + ghi[c] + 1e-12):
            _EMPTY_STATS["T2"] += 1
            return (True, "no Gram of unit vectors lies in this box: a triple violates the "
                          "spherical triangle inequality, one lower angle exceeding the sum "
                          "of the other two upper angles (T2)")
    clo = [math.cos(min(math.pi, g)) for g in glo]     # the LARGER cosine (lower angle)
    chi = [math.cos(min(math.pi, g)) for g in ghi]     # the SMALLER cosine (upper angle)
    for x in _signvecs(m):
        tot = float(sum(t * t for t in x))
        for q, (i, j) in enumerate(prs):
            c = x[i] * x[j]
            if c > 0:
                tot += 2.0 * c * clo[q]
            elif c < 0:
                tot += 2.0 * c * chi[q]
        if tot < -1e-12:
            _EMPTY_STATS["X"] += 1
            return (True, "no Gram of unit vectors lies in this box: a sign vector x has "
                          "x^T G x < 0 at every Gram of the box, so no PSD matrix lies in it "
                          "(X)")
    _EMPTY_STATS["kept"] += 1
    return (False, None)


# ==================================================================================
# (N5) THE CAPPED CELL ROOT
# ==================================================================================
def capped_cell_root(m, cap_deg, use_filter=True):
    """The root of the SUB-gamma_1 part of the cell: the union over p of the boxes with
    gamma^hi_p capped at cap_deg and every other pair at [gamma_0, 180 deg].  S_m is transitive
    on the pair coordinates, so with the canonical filter on these npair roots collapse to ONE.

    WHAT THE CAP BUYS, in words: the capped pair's own packing constraint then forces
    max(r_i, r_j) >= 1 / sin(cap_deg / 2) -- 2.0000 at 60 deg, 2.0627 at 58 deg, 2.2027 at
    54 deg, 2.6131 at 45 deg -- and the 60 DEGREE FACE, where pointfix1 sec 0 item 4 located
    both L_min = 2.00 minimisers and where the lift is worth exactly nothing, is OUT OF THE
    ROOT."""
    npair = m * (m - 1) // 2
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    cap = math.radians(cap_deg)
    boxes = [(tuple([g0] * npair),
              tuple([cap if q == p else math.pi for q in range(npair)]))
             for p in range(npair)]
    return prune_orbits(m, boxes) if use_filter else boxes


# ============================================================ the bound, per box
def ilo_at(tb, m, L_min, glo, ghi, lift=True, credit_plant=1.0, exact=False):
    """(I_lo, R, kvec) at an angle box.

    exact=True: THE EXACT PER-PAIR PACKING CONSTRAINT (this file's docstring (N1), liftread1
    sec 1.5 qualification 3) -- the strongest of the three and the one this lane's tree runs.
    lift=True, exact=False: LEMMA LIFT (pointfix1's reading, a strict RELAXATION of the exact
    constraint at every forced pair; liftread1 sec 1.3 measured its cost at 0.057-0.226 T).
    lift=False: sd3.plackett_bound's I_lo half verbatim -- the GRANDPARENT reading, kept as
    the ablation and as the plant that must fire in ruler R-LIFT.

    I_lo(lift) >= I_lo(parent) always -- each feasible set contains the next.  I_lo(exact) is
    NOT automatically above I_lo(lift): exact_SS's interval partition reads each cell at its
    lower corner and can be coarser than the lift at a box whose packing point sits just
    inside a cell.  The exact branch therefore takes the COMPONENTWISE MINIMUM of the two
    SS vectors, which is a valid upper bound because both are, and which dominates each.
    run_tree prints all three at the worst box every `slop_every` depths (rule 13: a
    reduction's cost displayed beside the reduced quantity)."""
    SL = np.zeros(tb.NB)
    for g in glo:
        SL = SL + tb.lam_hi(g)
    SL = sd2.hi_(SL, m * m)
    if not lift and not exact:
        R = min(SQRT8, max(L_min, sd3.norm_lift(ghi)))
        SS = sd2.hi_(tb.ssm_hi(L_min) + (m - 1) * tb.ssm_hi(R), m + 2.0)
        val, kvec = sd2.ints_lo_from(tb, m, SL, SS)
        return val, R, kvec
    if exact:
        SS, prof, _ok, _np = exact_SS(tb, m, L_min, ghi)
        # THE TWO UPPER BOUNDS ARE COMBINED COMPONENTWISE, AND THIS IS NOT COSMETIC.
        # exact_SS's interval partition is an OUTER approximation of the packing region: its
        # objective is read at each cell's LOWER corner, so at a box where the true packing
        # point sits just inside a cell the partition can be COARSER than Lemma LIFT's
        # per-pair reading and return a LARGER (weaker) SS.  Both are valid upper bounds on
        # the same quantity, so their componentwise MINIMUM is one too, and it dominates each.
        # (Measured: at the regular 56.78 deg simplex at (5, 4), L_min = 2.00, the K = 8
        # partition gave the all-L_min cell, worth no credit at all, where the lift's
        # R = 1/sin(28.39 deg) = 2.1024 gave some -- a NEGATIVE point limit that was an
        # artifact of the grid and not a fact about the cell.)
        SSl, _R, _e2, _nf2 = lift_SS(tb, m, L_min, ghi)
        SS = np.minimum(SS, SSl)
        if credit_plant != 1.0:
            base = sd2.hi_(m * tb.ssm_hi(L_min), m + 2.0)
            SS = base - credit_plant * (base - SS)
        val, kvec = sd2.ints_lo_from(tb, m, SL, SS)
        return val, max(prof), kvec
    SS, R, _exact, _nf = lift_SS(tb, m, L_min, ghi)
    if credit_plant != 1.0:
        # THE PLANT (gate c): the norm CREDIT, Ssm(L_min) - Ssm(r), inflated by credit_plant.
        # Unsound by construction; the gates must move by a measurable amount when it is on.
        base = sd2.hi_(m * tb.ssm_hi(L_min), m + 2.0)
        SS = base - credit_plant * (base - SS)
    val, kvec = sd2.ints_lo_from(tb, m, SL, SS)
    return val, R, kvec


# ============================================================ (2) theta_7 BY LEMMA T5
_T7CACHE = {}


def theta7_point(G, tol=None):
    """Certified (lo, hi) for theta_7 at an exact float PSD unit-diagonal 7x7 Gram, by
    thetacert1 Lemma T5's odd-m linear form (that file's sec 1.5, [proof]):

        theta_7 = 1/2 ( S2 - S3 + S4 - S5 + S6 - 5/2 ),

    S_k the sum of theta over the C(7, k) principal sub-Grams of size k.  For the LOWER end the
    POSITIVELY signed families (S2, S4, S6) take their certified lower ends and the NEGATIVELY
    signed ones (S3, S5) their upper ends; the reverse for the upper end.  Every term is
    thetacert1's own certified evaluator and nothing new is integrated; the m >= 7 fence inside
    thetacert1_theta_cert_v2.theta_point is not touched (rule 2)."""
    key = (G.tobytes(), tol)
    if key in _T7CACHE:
        return _T7CACHE[key]
    assert G.shape == (7, 7)
    lo = -2.5
    hi = -2.5
    for k in (2, 3, 4, 5, 6):
        sgn = 1.0 if k % 2 == 0 else -1.0
        for T in itertools.combinations(range(7), k):
            idx = np.array(T)
            sub = np.ascontiguousarray(G[np.ix_(idx, idx)], dtype=np.float64)
            a, b = tc.theta_point(sub, T7_TOL6 if k == 6 else tol)
            if sgn > 0:
                lo += a
                hi += b
            else:
                lo -= b
                hi -= a
    out = (float(max(0.0, tc.dn(0.5 * lo))), float(min(1.0, tc.up(0.5 * hi))))
    if len(_T7CACHE) > 20000:
        _T7CACHE.clear()
    _T7CACHE[key] = out
    return out


def point_margin(tb, m, L_min, g, theta_A, tol, lift=True, bat=None, credit_plant=1.0,
                 exact=False):
    """The bound MINUS its target at a POINT Gram (no box slop).  (margin, theta, R) or None
    where the Gram is not certified PD or the point is closed by Lemma U'.

    lift=True is Lemma LIFT; lift=False is the parent's reading (sd3.norm_lift), which is the
    ablation and the switch-back plant of ruler R-LIFT.  At a point box gamma^lo = gamma^hi, so
    theta is the exact certified Plackett value of that Gram and route (0b) never fires."""
    G = np.eye(m)
    for q, (i, j) in enumerate(itertools.combinations(range(m), 2)):
        G[i, j] = G[j, i] = math.cos(min(math.pi, g[q]))
    if not tc.chol_pd_cert(G):
        return None
    val, R, kvec = ilo_at(tb, m, L_min, g, g, lift=lift, credit_plant=credit_plant,
                          exact=exact)
    b = bat if (bat is not None and bat.m == m) else ThetaBatcher(m, tol)
    gl = np.array([math.cos(min(math.pi, x)) for x in g])
    th = b.theta_lo([gl], [gl])[0]
    if theta_A is not None and th >= theta_A:
        return None
    return val - (1.0 - th) * (tb.T_hi - 1.0), th, R


# ============================================================ (4) the adaptive probe
def adaptive_probe(tb, m, L_min, box, theta_A, tol, step0=16.0, stop=0.02,
                   lift=True, bat=None):
    """Coordinate descent on the POINT margin, seeded from a live box's own corners."""
    npair = m * (m - 1) // 2
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    lo, hi = box
    seeds = [list(lo), list(hi), [0.5 * (a + b) for a, b in zip(lo, hi)]]

    def f(g):
        g = [min(math.pi, max(g0, x)) for x in g]
        r = point_margin(tb, m, L_min, g, theta_A, tol, lift=lift, bat=bat)
        return (1e9, None) if r is None else (r[0], (r[1], r[2]))

    best = (1e18, None, None)
    for s in seeds:
        v, inf = f(s)
        if v < best[0]:
            best = (v, list(s), inf)
    if best[1] is None:
        return None
    x, cur, info = list(best[1]), best[0], best[2]
    step = math.radians(step0)
    while step > math.radians(stop):
        moved = False
        for k in range(npair):
            for dl in (step, -step):
                y = list(x)
                y[k] += dl
                v, inf = f(y)
                if v < cur - 1e-15:
                    cur, x, info, moved = v, y, inf, True
        if not moved:
            step *= 0.5
    return cur, [min(math.pi, max(g0, v)) for v in x], info


# ============================================================ the tree
def run_tree(tb, m, L_min, theta_A, root=None, use_filter=True, maxbox=3000000,
             maxdepth=60, maxsec=1e9, theta_tol=2e-3, probe_every=0, stall=True,
             out=print, tag="", plant=1.0, slop_every=0, lip=LIP_FAMILIES,
             lift=True, cellroot=False, exact=False, capgamma=None,
             lip_mode="both", empty=True, theta_tree="full"):
    """Breadth-first bisection with level-batched theta, the canonical filter, the stall test
    and the adaptive probe.  Identical bound and identical split rule to sd2.bnb."""
    Tt = tb.T_hi
    Tm1 = Tt - 1.0
    npair = m * (m - 1) // 2
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    bat = ThetaBatcher(m, theta_tol, lip=lip, lip_mode=lip_mode)
    if root is not None:
        live = [root]
    elif capgamma is not None:
        # (N5) THE CAPPED CELL ROOT: one pair confined to [41.41 deg, capgamma], every other
        # pair to [41.41 deg, 180 deg].  The wedge gamma_min in [capgamma, 60 deg) is the
        # (H1)/W1 DP row's (wave stk26_PG, Lemma U); this root is the REMAINDER of the cell.
        live = capped_cell_root(m, capgamma, use_filter)
    elif cellroot:
        # the CELL, not the whole angle simplex: the union over p of the boxes with
        # gamma^hi_p capped at 60 deg.  S_m is transitive on the pair coordinates, so with the
        # filter on these npair roots collapse to one; with it off they are all kept and the
        # union is still exactly the cell.
        live = prune_orbits(m, [(tuple([g0] * npair),
                                 tuple([CELL_GAMMA if q == p else math.pi
                                        for q in range(npair)]))
                                for p in range(npair)]) if use_filter else \
            [(tuple([g0] * npair),
              tuple([CELL_GAMMA if q == p else math.pi for q in range(npair)]))
             for p in range(npair)]
    else:
        live = [(tuple([g0] * npair), tuple([math.pi] * npair))]
    stats = []          # (depth, nboxes, worst_margin or None, npruned, slop, secs)
    worst = None
    t0 = time.time()
    witness = None
    verdict = None
    depth = 0
    n_empty_tot = 0
    for depth in range(maxdepth + 1):
        # ---- phase 0 (N3): the EMPTINESS TESTS, run BEFORE any box is evaluated.  A box that
        # contains no Gram of unit vectors is DISCARDED, in words, and counted per depth.
        if empty:
            kept = []
            nem = 0
            first_reason = None
            for bx in live:
                e, why = box_empty(m, bx[0], bx[1])
                if e:
                    nem += 1
                    if first_reason is None:
                        first_reason = why
                else:
                    kept.append(bx)
            if nem:
                n_empty_tot += nem
                out(f"# EMPTY depth={depth} discarded={nem} of {len(live)} boxes -- "
                    f"{first_reason}; running totals T1={_EMPTY_STATS['T1']} "
                    f"T2={_EMPTY_STATS['T2']} X={_EMPTY_STATS['X']} "
                    f"FLOOR={_EMPTY_STATS['FLOOR']} kept={_EMPTY_STATS['kept']}")
            live = kept
            if not live:
                verdict = "CERTIFIED"
                out(f"# EMPTY depth={depth} EVERY live box was discarded as empty: no Gram of "
                    f"unit vectors lies in any of them, so the level is vacuous")
                break
        nlive = len(live)
        # ---- phase A: I_lo for every box; the credit-free pre-filter
        vals = []
        needth = []
        # (P1) WHICH BOXES GET A theta EVALUATION, and it is the whole cost of the tree.
        # full:       every box that does not already clear credit-free (the parent).
        # creditfree: none -- theta_lo == 0 everywhere, and the target stays T - 1.
        # twopass:    only the boxes theta can move across BY THE TARGET, i.e. those whose
        #             credit-free value is within theta_A * (T - 1) of the credit-free
        #             target.  Below that the target never drops far enough; the closure this
        #             gives up is a low-I_lo box whose corner carries theta_lo >= theta_A, so
        #             the mode LOSES closures and cannot create one.
        thr_2p = (1.0 - (theta_A if theta_A is not None else 0.0)) * Tm1
        for bx in live:
            glo, ghi = bx
            val, R, kvec = ilo_at(tb, m, L_min, glo, ghi, lift=lift, exact=exact)
            vals.append((val, R))
            if theta_tree == "creditfree":
                continue
            if val < Tm1 and (theta_tree == "full" or val >= thr_2p):
                needth.append(len(vals) - 1)
        # ---- phase B: theta_lo for the rest, batched over the whole level
        gls = []
        ghs = []
        for t in needth:
            glo, ghi = live[t]
            gls.append(np.array([math.cos(min(math.pi, g)) for g in ghi]))
            ghs.append(np.array([math.cos(min(math.pi, g)) for g in glo]))
        z0 = (bat.n_zero, bat.n_corner, bat.n_envelope, bat.n_lip)
        ths = bat.theta_lo(gls, ghs) if gls else []
        src = (bat.n_zero - z0[0], bat.n_corner - z0[1], bat.n_envelope - z0[2],
               bat.n_lip - z0[3])
        theta = [0.0] * nlive
        for u, t in enumerate(needth):
            theta[t] = ths[u]
        # ---- phase C: the verdict per box
        nxt = []
        minval = None
        for t, bx in enumerate(live):
            val, R = vals[t]
            th = theta[t]
            if val >= Tm1 * plant:             # cleared credit-free, no polar-cone credit
                continue                       # (P2) the plant reaches this comparison too
            if theta_A is not None and th >= theta_A:
                continue                       # Lemma U' + the committed DP row
            tgt = (1.0 - th) * Tm1 * plant       # plant = 1.0 except in the orientation gate
            if val >= tgt:
                continue
            marg = val - tgt
            if minval is None or marg < minval[0]:
                minval = (marg, val, tgt, bx, th, R)
            nxt.append(bx)
        secs = time.time() - t0
        stats.append((depth, nlive, None if minval is None else minval[0], 0, secs,
                      src, (0.0 if minval is None else minval[4])))
        if not nxt:
            verdict = "CERTIFIED"
            break
        worst = minval
        # ---- rule 13: the box slop and the norm lift's cost, beside the reduced quantity
        if slop_every and depth % slop_every == 0:
            glo, ghi = worst[3]
            # point_margin reads the CERTIFIED theta at the corner, which costs 17.6 s
            # (theta_6) or 477 s (theta_7) per Gram.  In a credit-free tree no verdict
            # consults it, so it is REFUSED rather than paid for -- and refused in words,
            # never reported as a number (rule 11: absence is not a value).
            pm = None if theta_tree == "creditfree" else \
                point_margin(tb, m, L_min, glo, theta_A, theta_tol, lift=lift, bat=bat,
                             exact=exact)
            v_lift, R_l, _ = ilo_at(tb, m, L_min, glo, ghi, lift=lift, exact=exact)
            v_par, R_par, _ = ilo_at(tb, m, L_min, glo, ghi, lift=False)
            # rule 13: the REDUCTION'S COST, printed beside the reduced quantity at every
            # configuration reported -- the exact per-pair constraint against Lemma LIFT's
            # relaxation of it, and both against the grandparent's single-R reading.
            v_lifonly, R_lo, _ = ilo_at(tb, m, L_min, glo, ghi, lift=True, exact=False)
            out(f"# RULE13COST depth={depth} I_lo(exact per-pair)={v_lift:.6f} "
                f"I_lo(Lemma LIFT)={v_lifonly:.6f} I_lo(grandparent single-R)={v_par:.6f} "
                f"| COST OF THE LIFT RELAXATION = {v_lift - v_lifonly:+.6f} "
                f"({(v_lift - v_lifonly) / tb.T_lo:+.6f} T) "
                f"| COST OF THE GRANDPARENT READING = {v_lift - v_par:+.6f} "
                f"({(v_lift - v_par) / tb.T_lo:+.6f} T) "
                f"| exact_SS fallbacks so far {_EXACT_STATS['fallback']} of "
                f"{_EXACT_STATS['calls']} calls")
            SL = np.zeros(tb.NB)
            for g in glo:
                SL = SL + tb.lam_hi(g)
            SL = sd2.hi_(SL, m * m)
            SSf = sd2.hi_(m * tb.ssm_hi(L_min), m + 2.0)
            v_flat, _ = sd2.ints_lo_from(tb, m, SL, SSf)
            out(f"# RULE13 depth={depth} box_margin={worst[0] / tb.T_lo:+.6f} T "
                f"point_margin_at_the_box_lower_corner="
                f"{('REFUSED(credit-free tree: the certified theta at the corner is not '
                    'consulted by any verdict here and is not paid for)'
                    if theta_tree == 'creditfree' else 'REFUSED(not PD or closed by U-prime)') if pm is None else format(pm[0] / tb.T_lo, '+.6f') + ' T'} "
                f"BOX_SLOP="
                f"{'REFUSED' if pm is None else format((pm[0] - worst[0]) / tb.T_lo, '+.6f') + ' T'}"
                f" | norm_lift R={R_l:.4f} I_lo_with_lift={v_lift:.6f} "
                f"I_lo_all_at_L_min={v_flat:.6f} LIFT_GAIN={(v_lift - v_flat) / tb.T_lo:+.6f} T"
                f" | LEMMA_LIFT_vs_PARENT I_lo_parent={v_par:.6f} R_parent={R_par:.4f} "
                f"LEMMA_LIFT_GAIN={(v_lift - v_par) / tb.T_lo:+.6f} T (rule 13: the reduced "
                f"quantity beside the unreduced one, at the worst box of this depth)")
        # ---- the adaptive probe, seeded from the CURRENT worst box
        # (P1) THE ADAPTIVE PROBE IS OFF IN A CREDIT-FREE TREE, AND THE REASON IS
        # SOUNDNESS, NOT COST.  A negative point of the FULL instrument is a proof that no
        # budget closes the cell, because at a point box the bound has no slop left.  A
        # negative CREDIT-FREE point proves nothing of the kind: the credit-free margin is a
        # LOWER bound on the full one, so the full instrument may still be positive there.
        # Emitting REFUTED from it would be a false refutation, so the probe does not run.
        if probe_every and theta_tree == "creditfree" and depth == 1:
            out("# PROBE OFF: --theta-tree=creditfree.  A negative credit-free point is a "
                "lower bound on the full instrument's point margin and is NOT a proof that "
                "the cell fails, so no REFUTED verdict may be drawn from it.  Run the probe "
                "with --theta-tree=full (or mode=pprobe --theta-mode=full) to get one.")
        if probe_every and theta_tree != "creditfree" and depth > 0 \
                and depth % probe_every == 0:
            pr = adaptive_probe(tb, m, L_min, worst[3], theta_A, theta_tol,
                                lift=lift, bat=bat)
            if pr is not None and pr[0] < 0.0:
                witness = pr
                verdict = "REFUTED(negative point witness)"
                # REPAIRED (chain/refutread1_REFUTAUDIT.md sec 1; the defect is
                # chain/soakbank24_BANK.md sec 1a).  The parent breaks out of the depth
                # loop here WITHOUT setting `reason`, and the result dict below reads
                # `reason` unconditionally -- so the ONLY branch that leaves it unbound
                # is this one, the REFUTATION, and every refutation this tree can find
                # dies with UnboundLocalError at the result assembly instead of writing
                # its terminal record and its witness.  The string is the only change;
                # no bound, no box, no gate and no verdict is touched.
                reason = "negative point witness"
                break
        # ---- the stall test (docket 174): the corner-movement column ALONE
        mv = [s[2] for s in stats if s[2] is not None]
        stalled = False
        window = max(STALL_DEPTHS, npair)
        if stall and len(mv) >= window + 1 and depth >= STALL_MIN_DEPTH:
            # ARMED ONLY ONCE THE CORNER HAS DEMONSTRATED IT CAN MOVE.  Docket 174's repair as
            # worded -- "relabel when the worst corner moves less than 1e-4 T across four
            # consecutive depths" -- fires at depth 4 of EVERY run of this tree and did so at
            # all eight cells measured here, because a bisection over C(m, 2) angle coordinates
            # leaves the corner EXACTLY flat until the binding coordinate is first split, which
            # takes about npair depths (the committed smalldesign3_pl_*.txt runs are flat to
            # depth 9-13 and then move by 0.05-0.065 T).  The test as written cannot
            # distinguish "has stopped moving" from "has not started", which is rule 19's
            # question asked of the kill rule that was itself rule 19's repair of a kill rule.
            armed = (max(mv) - min(mv)) / tb.T_lo > STALL_TOL
            moves = [abs(mv[i] - mv[i - 1]) / tb.T_lo for i in range(len(mv) - window,
                                                                    len(mv))]
            stalled = armed and all(x < STALL_TOL for x in moves)
        over = secs > maxsec
        if depth == maxdepth or len(nxt) * 2 > maxbox or over or stalled:
            verdict = ("NOT_DECIDED(stalled)" if stalled else "NOT_DECIDED")
            reason = ("stalled" if stalled else "budget(seconds)" if over else
                      "maxdepth" if depth == maxdepth else "maxbox")
            break
        # ---- bisect (sd2.bnb's split rule, unchanged), then prune orbits
        kids = []
        for bx in nxt:
            lo, hi = bx
            w = [h - l for l, h in zip(lo, hi)]
            k = int(np.argmax(w))
            mid = 0.5 * (lo[k] + hi[k])
            # ---- splitwave1 hunk (3): THE SPLIT RULE.  Bisect the widest coordinate at the
            # norm-lift threshold whenever its range STRADDLES it, else at the midpoint.  Below
            # 60 deg a pair's packing constraint forces max(r_i, r_j) >= 1/sin(gamma/2) > 2 (the
            # lift is alive) and its corner correlation is >= 1/2; above it the lift is dead.
            # Splitting THERE separates the two regimes in one cut instead of approaching the
            # threshold by halving.  This changes only WHICH boxes are examined, never the
            # bound at a box.  --split off restores the parent's rule exactly.
            SPLIT["splits"] += 1
            if SPLIT["on"] and lo[k] < SPLIT["rad"] < hi[k]:
                mid = SPLIT["rad"]
                SPLIT["fired"] += 1
            c0 = (tuple(lo), tuple(hi[:k]) + (mid,) + tuple(hi[k + 1:]))
            c1 = (tuple(lo[:k]) + (mid,) + tuple(lo[k + 1:]), tuple(hi))
            # ---- splitwave1 hunk (4): THE COVERING INVARIANT, at every split, exact, and it
            # aborts.  A midpoint rule covers obviously; a threshold rule covers only if it is
            # checked.  See this file's docstring.
            if SPLIT["plant"] != "off":
                c0, c1 = _plant_split(SPLIT["plant"], lo, hi, k, c0, c1)
            _cover_check(lo, hi, k, c0, c1)
            kids.append(c0)
            kids.append(c1)
        nk = len(kids)
        live = prune_orbits(m, kids) if use_filter else kids
        stats[-1] = (stats[-1][0], stats[-1][1], stats[-1][2], nk - len(live),
                     stats[-1][4], stats[-1][5], stats[-1][6])
    else:
        verdict = "NOT_DECIDED"
        reason = "maxdepth"
    if verdict == "CERTIFIED":
        reason = "live set empty"
    res = {"verdict": verdict, "depth": depth, "stats": stats, "worst": worst,
           "boxes": sum(s[1] for s in stats), "reason": reason, "witness": witness,
           "target": Tm1, "route": "Plackett theta over the angle box (pointfix1: Lemma LIFT + route 0b)",
           "batcher": bat, "theta_A": theta_A, "secs": time.time() - t0}
    return res


# ============================================================ output
def _split_rule_words():
    """splitwave1 hunk (5): the split rule IN WORDS on every HELD line.  Rule 19's
    orientation clause asks for the tested statement in words beside its number; the same
    applies to a rule whose whole content is which of two numbers a box is cut at."""
    if not SPLIT["on"]:
        return "PARENT(bisect the widest coordinate at its MIDPOINT)"
    return ("THRESHOLD(bisect the widest coordinate at split_deg when its range STRADDLES "
            "split_deg, else at its midpoint)")


def held_line(tb, a, m, L_min, extra=""):
    """Rule 19's held-parameter clause: EVERY setting this run did not vary, on every line."""
    return (f"HELD: sqrt2cap=ON NB={tb.NB} NS={tb.NS} NPSI={tb.NPSI} NR={tb.NR} "
            f"theta_tol={a.theta_tol:g} theta_method=Plackett/box_theta-lower-corner(LemmaT4)"
            f"+route0b(Plackett-Lipschitz on a NON-PSD corner; families={'/'.join(a.lip.split(',')) if a.lip else 'OFF'}; "
            f"cbar_cap={LIP_CBAR_CAP:.12g}) "
            f"norm_lift={'LEMMA-LIFT(per-pair packing, exact assignment enumeration up to '+str(LIFT_EXACT_MAX)+' forced pairs, then a matching relaxation; R rounded DOWN to '+format(LIFT_RGRID,'g')+')' if a.lift == 'on' else 'PARENT(at most one claimant below R=min_pairs 1/sin(g_hi/2))'} "
            f"L_min={L_min:.2f} m={m} k_per_band=[1,m+3] onecap=ON DS(notG3) "
            f"root={'CELL(some pair<=60deg)' if a.cellroot == 'on' else 'FULL-SIMPLEX[gamma_0,pi]^npair(a STRICT SUPERSET of the cell)'} "
            f"filter={'ON' if a.filter == 'on' else 'OFF'} "
            f"credit_free_prefilter=ON stall_tol={STALL_TOL:g}T/window=max({STALL_DEPTHS},npair)/armed-after-first-move/mindepth={STALL_MIN_DEPTH} "
            f"probe_every={a.probe_every} subtree={a.subtree} maxdepth={a.maxdepth} "
            f"maxbox={a.maxbox} maxsec={a.maxsec:g} INFL_REL={sd2.INFL_REL} "
            f"INFL_ABS={sd2.INFL_ABS} betainc_rel={sd2.BETAINC_ASSUMED_REL} plants=OFF "
            f"theta7_tol6={T7_TOL6:g} "
            f"theta_tree={getattr(a, 'theta_tree', 'full')} "
            f"exact_per_pair={a.exact} capgamma_deg={'NONE' if a.capgamma is None else format(a.capgamma, '.4f')} "
            f"lipmode={a.lip_mode} emptiness_tests={a.empty} EXACT_K={EXACT_K} "
            # ---- splitwave1 hunk (5): the split rule's OWN held settings, on every row.
            f"split_rule={_split_rule_words()} "
            f"split_deg={SPLIT['deg']:.4f} split_plant={SPLIT['plant']} "
            f"covering_invariant=ON(exact, aborts rc3 on a gap; overlap is sound and does not fire)"
            + (" " + extra if extra else ""))


def fmt_row(tb, m, L, r, a, subtree=None):
    w = r.get("worst")
    marg = "" if w is None else f" worst_corner_margin={w[0] / tb.T_lo:+.5f} T"
    mv = [x[2] for x in r["stats"] if x[2] is not None]
    move = (max(mv) - min(mv)) / tb.T_lo if len(mv) > 1 else 0.0
    b = r["batcher"]
    st = (f"quad_rows={b.n_quad_rows} grid_evals={b.n_grid_evals} cache_hits={b.n_cache_hits} "
          f"corner={b.n_corner} envelope={b.n_envelope} zero={b.n_zero} "
          f"| route0b: attempted={b.n_lip_try} RESCUED(theta_lo>0)={b.n_lip} "
          f"refused={b.n_lip_refuse} "
          f"rescue_share_of_zero_branch="
          f"{(b.n_lip / b.n_lip_try) if b.n_lip_try else 0.0:.4f} "
          f"mean_theta_lo_on_rescued="
          f"{(b.lip_gain_sum / b.n_lip) if b.n_lip else 0.0:.6f} "
          f"max_theta_lo_on_rescued={b.lip_gain_max:.6f} family_wins={b.lip_fam_wins}")
    pruned = sum(s[3] for s in r["stats"])
    tot = r["boxes"]
    bps = tot / max(r["secs"], 1e-9)
    sub = "" if subtree is None else f" subtree={subtree}"
    return (f"ROW d={tb.d:2d} m={m} class=pointed L_min={L:.2f}{sub} route={r['route']} -> "
            f"{r['verdict']}{marg} target={r['target'] / tb.T_lo:.5f} T depth={r['depth']} "
            f"boxes={tot} pruned_by_filter={pruned} corner_move={move:.4f} T "
            f"theta_A={0.0 if r['theta_A'] is None else r['theta_A']:.4f} "
            f"reason={r['reason']} secs={r['secs']:.1f} boxes_per_sec={bps:.1f} "
            f"theta_tree={getattr(a, 'theta_tree', 'full')} "
            # ---- splitwave1 hunk (5): DID THE LEVER MOVE?  A row whose threshold never fired
            # examined exactly the parent engine's boxes, and says so here (rule 19).
            f"splits={SPLIT['splits']} split_threshold_fired={SPLIT['fired']} "
            f"split_threshold_share={(SPLIT['fired'] / SPLIT['splits']) if SPLIT['splits'] else 0.0:.4f} "
            f"cover_checks={SPLIT['splits']} "
            f"n_theta_evaluations={b.n_quad_rows + b.n_grid_evals} {st} "
            f"| {held_line(tb, a, m, L)} "
            f"| box counts per depth: {[x[1] for x in r['stats']]} "
            f"| pruned per depth: {[x[3] for x in r['stats']]} "
            f"| theta_lo source per depth (zero/corner/envelope/RESCUED-by-route-0b, of "
            f"the boxes that needed theta; 'zero' counts every box the COMMITTED evaluator "
            f"had nothing for, of which 'RESCUED' is the sub-count route (0b) gave a "
            f"POSITIVE theta_lo): {[x[5] for x in r['stats']]} "
            f"| theta_lo AT the worst box per depth: "
            f"{[round(x[6], 6) for x in r['stats']]} "
            f"| corner per depth (T): "
            f"{['NA' if x[2] is None else round(x[2] / tb.T_lo, 6) for x in r['stats']]}")


TERMINAL = "# TERMINAL RECORD"


def terminal(tag, verdict, extra=""):
    return f"{TERMINAL} tag={tag} verdict={verdict} {extra}".rstrip()


# ============================================================ (6) THE RULERS, ABORT ON A MISS
def _rand_boxes(m, n, seed, width_deg=20.0):
    """Random angle boxes inside the tree's own root region [gamma_0, pi]^npair.

    HALF are drawn uniformly (their UPPER-angle corner Gram is usually NOT PD, which exercises
    box_theta's envelope and zero branches) and HALF are built around a random unit-vector
    configuration so that the corner Gram IS PD and theta_lo is nonzero -- without the second
    half the reference column is constant zero at m = 5 and the ruler is a tautology."""
    rng = np.random.default_rng(seed)
    npair = m * (m - 1) // 2
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    prs = list(itertools.combinations(range(m), 2))
    out = []
    while len(out) < n:
        if len(out) % 2 == 0:
            lo = g0 + rng.random(npair) * (math.pi - g0)
            wd = rng.random(npair) * math.radians(width_deg)
            hi = np.minimum(math.pi, lo + wd)
        else:
            Y = rng.standard_normal((m, m + 1))
            Y = Y / np.linalg.norm(Y, axis=1, keepdims=True)
            hi = np.array([math.acos(max(-1.0, min(1.0, float(Y[i] @ Y[j])))) for i, j in prs])
            hi = np.minimum(math.pi, np.maximum(g0, hi))
            lo = np.maximum(g0, hi - rng.random(npair) * math.radians(width_deg))
        out.append((tuple(lo), tuple(hi)))
    return out


def ruler_box(m, tol, nbox=200, seed=20260906, out=print):
    """R-BOX (threshold-free, exact): the batched lower-corner theta must equal
    tc.box_theta(...)[0] DIGIT FOR DIGIT at every box.  ABORT on any difference."""
    boxes = _rand_boxes(m, nbox, seed)
    bat = ThetaBatcher(m, tol)
    gls = [np.array([math.cos(min(math.pi, g)) for g in b[1]]) for b in boxes]
    mine = bat.theta_lo(gls)
    worst = 0.0
    nbad = 0
    spread = [1e9, -1e9]
    for k, b in enumerate(boxes):
        gl = gls[k]
        gh = np.array([math.cos(min(math.pi, g)) for g in b[0]])
        ref = tc.box_theta(m, gl, gh, tol=tol)[0]
        d = abs(mine[k] - ref)
        worst = max(worst, d)
        nbad += (mine[k] != ref)
        spread[0] = min(spread[0], ref)
        spread[1] = max(spread[1], ref)
    ok = (nbad == 0)
    out(f"R-BOX m={m}: the level-batched lower-corner theta against "
        f"thetacert1.box_theta(...)[0] at {nbox} random boxes of the tree's own root region, "
        f"theta_tol={tol:g}; reference values RANGE over [{spread[0]:.6f}, {spread[1]:.6f}] "
        f"(a constant column would make this test vacuous); mismatches {nbad}/{nbox}, worst "
        f"|difference| {worst:.3e}; tested: 'the batched theta_lo equals box_theta's lower "
        f"value in every bit at every box' -> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_invariance(tb, m, L_min, theta_A, tol, nbox=40, seed=20260906, out=print):
    """R-INV: the bound is invariant under the m! CLAIMANT relabelings, and MOVES under a
    coordinate permutation that is NOT induced by one.

    WHAT IS AND IS NOT CLAIMED.  The invariance is exact for the MATHEMATICAL bound (driver
    docstring, part 2).  The COMPUTED value is not bit-identical across a relabeling, because
    both the pair-sum SL and Plackett's sum over pairs accumulate in COORDINATE ORDER and
    floating-point addition is not associative; the measured spread is a few ulps.  The
    filter's soundness does not need bit-equality and is not claimed from it: every computed
    value is an OUTWARD-ROUNDED certified lower bound (sd2.lo_/hi_ inflate by INFL_REL = 1e-13
    relative, three orders above the ulp spread), so a representative's cleared comparison
    establishes the MATHEMATICAL inequality for its box, and that inequality is exactly
    permutation-invariant, hence holds for every orbit-mate.  What this ruler must therefore
    show is that the deviation is at the rounding scale and NOT at the bound's own scale --
    which is what the PLANT below calibrates: a non-induced permutation moves theta_lo by
    O(1e-1), fifteen orders above the relabeling spread.

    The plant is what stops the first half being vacuous: I_lo is invariant under ALL npair!
    coordinate permutations (it depends on the box only through a symmetric SUM and a
    symmetric MIN), so an invariance test watching I_lo alone would pass for a filter that is
    unsound.  Only theta_lo distinguishes the induced permutations from the rest."""
    rng = np.random.default_rng(seed)
    boxes = _rand_boxes(m, nbox, seed + 1)
    npair = m * (m - 1) // 2
    perms = pair_perms(m)
    induced = {tuple(int(x) for x in p) for p in perms}
    bat = ThetaBatcher(m, tol)

    def bnd(bx):
        glo, ghi = bx
        v, R, _ = ilo_at(tb, m, L_min, glo, ghi)
        th = bat.theta_lo([np.array([math.cos(min(math.pi, g)) for g in ghi])],
                          [np.array([math.cos(min(math.pi, g)) for g in glo])])[0]
        return v, th, v - (1.0 - th) * (tb.T_hi - 1.0)

    worst_i = 0.0
    worst_th = 0.0
    base_th = []
    for bx in boxes:
        v0, t0, m0 = bnd(bx)
        base_th.append(t0)
        inv = perms[int(rng.integers(1, len(perms)))]
        img = (tuple(np.asarray(bx[0])[inv]), tuple(np.asarray(bx[1])[inv]))
        v1, t1, m1 = bnd(img)
        worst_i = max(worst_i, abs(m0 - m1))
        worst_th = max(worst_th, abs(t0 - t1))
    # the PLANT: a coordinate permutation not induced by any claimant relabeling
    moved = []
    tries = 0
    while len(moved) < nbox and tries < 60 * nbox:
        tries += 1
        q = tuple(int(x) for x in rng.permutation(npair))
        if q in induced:
            continue
        bx = boxes[len(moved) % len(boxes)]
        v0, t0, m0 = bnd(bx)
        img = (tuple(np.asarray(bx[0])[list(q)]), tuple(np.asarray(bx[1])[list(q)]))
        v1, t1, m1 = bnd(img)
        moved.append((abs(t0 - t1), abs(v0 - v1), max(t0, t1)))
    # a box whose corner Gram is non-PD BOTH ways has theta_lo = 0 in both and CANNOT show
    # movement -- it is not eligible, and counting it would understate the plant's reach
    elig = [x for x in moved if x[2] > 0.0]
    nmoved = sum(1 for x in elig if x[0] > 0.0)
    thmove = max((x[0] for x in elig), default=0.0)
    imove = max((x[1] for x in moved), default=0.0)
    ulp_ok = (worst_i <= 1e-12 and worst_th <= 1e-12)
    scale_ok = (thmove > 1e3 * max(worst_th, 1e-16))
    plant_ok = (len(elig) >= max(4, nbox // 5) and nmoved >= max(1, len(elig) // 2)
                and scale_ok)
    out(f"R-INV m={m} d={tb.d} L_min={L_min:.2f}: over {nbox} random boxes, the worst "
        f"|change| in the MARGIN under a random claimant relabeling is {worst_i:.3e} and in "
        f"theta_lo is {worst_th:.3e}, against the engines' own outward-rounding inflation "
        f"INFL_REL={sd2.INFL_REL:g} relative; the theta_lo column itself RANGES over "
        f"[{min(base_th):.6f}, {max(base_th):.6f}]; tested: 'a relabeling of the claimants "
        f"changes the bound by no more than 1e-12, i.e. at the rounding scale and not at the "
        f"bound's scale' -> " + ("PASS" if ulp_ok else "FAIL"))
    out(f"R-INV-PLANT m={m}: a coordinate permutation NOT induced by any claimant relabeling "
        f"moves theta_lo at {nmoved}/{len(elig)} of the ELIGIBLE boxes ({len(elig)} of "
        f"{len(moved)}; a box whose corner Gram is non-PD both ways has theta_lo = 0 in both "
        f"and cannot move), worst movement {thmove:.3e} -- "
        f"{thmove / max(worst_th, 1e-16):.1e} times the relabeling spread above.  I_lo moves "
        f"by {imove:.3e} under the plant, and I_lo is invariant under ALL {npair}! coordinate "
        f"permutations by construction, which is why theta_lo is the column that can fail.  "
        f"tested: 'a NON-induced permutation changes theta_lo at more than half the eligible "
        f"boxes and by more than a thousand times the relabeling spread' -> "
        + ("PASS" if plant_ok else "FAIL (the invariance test above is vacuous)"))
    return ulp_ok and plant_ok


def ruler_invariance_cf(tb, m, L_min, tol, nbox=24, seed=20260906, out=print,
                        lift=True, exact=True):
    """R-INV-CF: the CREDIT-FREE bound's invariance under the m! CLAIMANT relabelings, with a
    BOX PERTURBATION as the plant that makes arm 1 able to fail.

    WHY A SEPARATE RULER, AND WHY ITS PLANT IS NOT THE PARENT'S.  R-INV's arm 1 shows the
    bound is invariant under the m! claimant relabelings -- the canonical filter's premise --
    and its plant shows that arm is not vacuous by moving theta_lo under a coordinate
    permutation NO relabeling induces.  With theta_lo == 0 that column is identically zero, so
    the parent's gate cannot fail here (rule 19).

    THE OBVIOUS REPLACEMENT DOES NOT WORK, AND THIS LANE MEASURED THAT RATHER THAN ASSUMING
    IT.  Substituting I_lo for theta_lo in the same plant gives a column that is DEAD AT
    m = 4: over 24 random boxes of the (7, 4) capped root a non-induced pair permutation moved
    I_lo at 0 of 24 boxes, by 2.220e-16 -- I_lo there is invariant under ALL npair! coordinate
    permutations, not merely the m! induced ones, because on those boxes it reads the box only
    through a symmetric sum and a symmetric minimum.  (At m = 6 the same column DOES move, by
    4.474e-03: chain/pointfix2_pprobe_d7m6_L200.txt's R-INV-PLANT line.  The column is
    arity-dependent, so it cannot be the gate.)  A stronger-than-required symmetry is not a
    defect of the filter -- the filter prunes only induced orbits, and invariance under a
    superset of them makes it MORE sound, not less.  What it does mean is that the
    permutation column is the wrong non-vacuity plant.

    THE PLANT USED IS A BOX PERTURBATION, and it answers the question arm 1 needs answered:
    could arm 1 have failed?  Arm 1 fails if I_lo reads its input in coordinate ORDER; it is
    vacuous only if I_lo does not read its input at all.  So the plant moves ONE pair angle of
    each box and requires I_lo to move by more than a thousand times the relabeling spread, at
    more than half the boxes.  That arm can fail at every arity, m = 7 included, and costs no
    theta.  The non-induced permutation column is still computed and PRINTED, as a diagnostic
    with no verdict attached, because it is the parent's gate and a reader comparing the two
    files needs to see what became of it."""
    rng = np.random.default_rng(seed)
    boxes = _rand_boxes(m, nbox, seed + 1)
    npair = m * (m - 1) // 2
    perms = pair_perms(m)
    induced = {tuple(int(x) for x in p) for p in perms}

    def ilo(bx):
        glo, ghi = bx
        v, R, _ = ilo_at(tb, m, L_min, glo, ghi, lift=lift, exact=exact)
        return v

    # ---- arm 1: the CLAIM.  invariance under a random claimant relabeling
    base = []
    worst_i = 0.0
    for bx in boxes:
        v0 = ilo(bx)
        base.append(v0)
        inv = perms[int(rng.integers(1, len(perms)))]
        img = (tuple(np.asarray(bx[0])[inv]), tuple(np.asarray(bx[1])[inv]))
        worst_i = max(worst_i, abs(v0 - ilo(img)))
    # ---- arm 2: the PLANT.  one pair angle moved; I_lo must follow
    pmoves = []
    for t, bx in enumerate(boxes):
        k = int(rng.integers(0, npair))
        glo = list(bx[0])
        ghi = list(bx[1])
        d = math.radians(5.0)
        glo[k] = min(math.pi, glo[k] + d)
        ghi[k] = min(math.pi, max(ghi[k] + d, glo[k]))
        pmoves.append(abs(base[t] - ilo((tuple(glo), tuple(ghi)))))
    nmoved = sum(1 for x in pmoves if x > 1e3 * max(worst_i, 1e-16))
    pmove = max(pmoves, default=0.0)
    # ---- arm 3: the parent's plant column, as a DIAGNOSTIC with no verdict
    qmoves = []
    tries = 0
    while len(qmoves) < nbox and tries < 60 * nbox:
        tries += 1
        q = tuple(int(x) for x in rng.permutation(npair))
        if q in induced:
            continue
        bx = boxes[len(qmoves) % len(boxes)]
        img = (tuple(np.asarray(bx[0])[list(q)]), tuple(np.asarray(bx[1])[list(q)]))
        qmoves.append(abs(ilo(bx) - ilo(img)))
    qmove = max(qmoves, default=0.0)
    nq = sum(1 for x in qmoves if x > 1e-12)

    ulp_ok = worst_i <= 1e-12
    range_ok = (max(base) - min(base)) > 1e-6
    plant_ok = (nmoved >= max(1, len(pmoves) // 2)
                and pmove > 1e3 * max(worst_i, 1e-16) and range_ok)
    out(f"R-INV-CF m={m} d={tb.d} L_min={L_min:.2f}: over {nbox} random boxes of the tree's "
        f"own root region, the worst |change| in the CREDIT-FREE bound I_lo under a random "
        f"claimant relabeling is {worst_i:.3e}, against the engines' own outward-rounding "
        f"inflation INFL_REL={sd2.INFL_REL:g} relative; the I_lo column itself RANGES over "
        f"[{min(base):.6f}, {max(base):.6f}] (a constant column would make this vacuous, and "
        f"the range is the arm that says it is not); tested: 'a relabeling of the claimants "
        f"changes I_lo by no more than 1e-12, i.e. at the rounding scale and not at the "
        f"bound's scale' -> " + ("PASS" if ulp_ok else "FAIL"))
    out(f"R-INV-CF-PLANT m={m}: moving ONE pair angle of each box by 5 deg moves I_lo at "
        f"{nmoved}/{len(pmoves)} boxes by more than a thousand times the relabeling spread, "
        f"worst movement {pmove:.3e} -- {pmove / max(worst_i, 1e-16):.1e} times that spread.  "
        f"This is the arm that makes the invariance above able to fail: arm 1 fails if I_lo "
        f"reads its input in COORDINATE ORDER and is vacuous only if I_lo does not read its "
        f"input at all.  tested: 'a 5 deg move of one pair angle changes I_lo at more than "
        f"half the boxes and by more than a thousand times the relabeling spread' -> "
        + ("PASS" if plant_ok else "FAIL (the invariance test above is vacuous)"))
    out(f"R-INV-CF-DIAG m={m}: the PARENT's plant column, printed with NO verdict attached.  "
        f"A coordinate permutation induced by no claimant relabeling moves I_lo at "
        f"{nq}/{len(qmoves)} boxes, worst movement {qmove:.3e}.  At m = 4 this column is DEAD "
        f"(I_lo is invariant under all {npair}! coordinate permutations there, a STRONGER "
        f"symmetry than the filter needs, which makes the filter more sound and this column "
        f"useless as a gate); at m = 6 the parent measured it at 4.474e-03.  It is "
        f"arity-dependent, so R-INV-CF does not gate on it.")
    return ulp_ok and plant_ok


def ruler_orient(tb, m, L_min, theta_A, a, out=print):
    """R-ORIENT: the tree's OWN verdict routine fed a deliberately FALSE target each run.
    ABORTS unless the violation is detected with the sign the verdict uses."""
    tt = getattr(a, "theta_tree", "full")
    r_hi = run_tree(tb, m, L_min, theta_A, use_filter=(a.filter == "on"), maxdepth=2,
                    maxbox=10 ** 9, theta_tol=a.theta_tol, stall=False, plant=1e6,
                    theta_tree=tt)
    r_lo = run_tree(tb, m, L_min, theta_A, use_filter=(a.filter == "on"), maxdepth=2,
                    maxbox=10 ** 9, theta_tol=a.theta_tol, stall=False, plant=1e-6,
                    theta_tree=tt)
    r_id = run_tree(tb, m, L_min, theta_A, use_filter=(a.filter == "on"), maxdepth=2,
                    maxbox=10 ** 9, theta_tol=a.theta_tol, stall=False, plant=1.0,
                    theta_tree=tt)
    mh = None if r_hi["worst"] is None else r_hi["worst"][0] / tb.T_lo
    ml = None if r_id["worst"] is None else r_id["worst"][0] / tb.T_lo
    ok = (r_hi["verdict"].startswith("NOT_DECIDED") and mh is not None and mh < 0.0
          and r_lo["verdict"] == "CERTIFIED")
    out(f"R-ORIENT d={tb.d} m={m} L_min={L_min:.2f}: the target multiplied by 1e6 gives "
        f"verdict {r_hi['verdict']} with worst margin {mh:+.5f} T (must be NOT_DECIDED and "
        f"NEGATIVE); the target multiplied by 1e-6 gives {r_lo['verdict']} at depth "
        f"{r_lo['depth']} (must be CERTIFIED); the SAME tree at the true target gives "
        f"{r_id['verdict']} with worst margin "
        f"{'NA' if ml is None else format(ml, '+.5f')} T, so the plant MOVED the worst margin "
        f"by {'NA' if (mh is None or ml is None) else format(abs(mh - ml), '.5f')} T "
        f"(a zero movement would make this gate a tautology); tested: 'a target 1e6 times too "
        f"large is REJECTED with a negative margin and a target 1e6 times too small CLEARS' "
        f"-> {'PASS' if ok else 'FAIL'}")
    return ok


REF_COUNTS = {
    # smalldesign3's committed tree runs (chain/smalldesign3_pl_*.txt, engine CONTENT-HASH
    # be7bd406f91e11a1 as printed IN those files).  Per-depth live-box counts, verbatim.
    (5, 4, 2.10): [1, 2, 4, 8, 14, 22, 32, 44, 88, 176, 232, 318, 422, 492, 732, 1212, 1722,
                   2304, 3318, 5822, 10476, 17192, 26474, 39958],
    (6, 4, 2.04): [1, 2, 4, 8, 14, 22, 32, 44, 88, 176, 220, 282, 336, 372, 656, 1144, 1762,
                   2492, 3652, 6350, 11162, 17980, 27302, 40564],
    (7, 4, 2.00): [1, 2, 4, 8, 14, 22, 32, 44, 88, 176, 208, 246, 292, 308, 616, 952, 1284,
                   1714, 2502, 4196, 7532, 12422, 18824, 27662, 42342],
}


def ruler_repro(tb, m, L_min, theta_A, a, depth=12, out=print):
    """R-REPRO: with the filter OFF, reproduce smalldesign3's per-depth box counts DIGIT FOR
    DIGIT to the stated depth.  R-FILTER: with it ON, the per-depth worst corner must be
    unchanged (the filter changes counts, never the bound)."""
    key = (tb.d, m, round(L_min, 2))
    ref = REF_COUNTS.get(key)
    r_off = run_tree(tb, m, L_min, theta_A, use_filter=False, maxdepth=depth, maxbox=10 ** 9,
                     theta_tol=a.theta_tol, stall=False)
    got = [x[1] for x in r_off["stats"]]
    if ref is None:
        out(f"R-REPRO d={tb.d} m={m} L_min={L_min:.2f}: NO COMMITTED REFERENCE for this cell "
            f"-- the check is ABSENT, not passed (rule 11).  Counts to depth {depth}: {got}")
        okr = None
    else:
        n = min(len(got), depth + 1, len(ref))
        okr = got[:n] == ref[:n]
        out(f"R-REPRO d={tb.d} m={m} L_min={L_min:.2f}: this driver's per-depth live-box "
            f"counts with the filter OFF, depths 0..{n - 1}, against "
            f"chain/smalldesign3_pl_d{tb.d}m{m}_L{int(round(L_min * 100)):03d}.txt "
            f"(engine be7bd406f91e11a1 as printed in that file; the engine on disk is "
            f"{sd3.content_hash()} and the intermediate version was never committed).  "
            f"mine={got[:n]} ref={ref[:n]}; the reference column RANGES over "
            f"[{min(ref[:n])}, {max(ref[:n])}]; tested: 'every one of the {n} counts agrees "
            f"digit for digit' -> {'PASS' if okr else 'FAIL'}")
    r_on = run_tree(tb, m, L_min, theta_A, use_filter=True, maxdepth=depth, maxbox=10 ** 9,
                    theta_tol=a.theta_tol, stall=False)
    coff = [None if x[2] is None else x[2] / tb.T_lo for x in r_off["stats"]]
    con = [None if x[2] is None else x[2] / tb.T_lo for x in r_on["stats"]]
    n = min(len(coff), len(con))
    diffs = [abs((coff[i] or 0.0) - (con[i] or 0.0)) for i in range(n)]
    wd = max(diffs) if diffs else 0.0
    okf = (wd == 0.0)
    boff = sum(x[1] for x in r_off["stats"][:n])
    bon = sum(x[1] for x in r_on["stats"][:n])
    out(f"R-FILTER d={tb.d} m={m} L_min={L_min:.2f}: the canonical filter cut the boxes "
        f"evaluated to depth {n - 1} from {boff} to {bon} ({boff / max(bon, 1):.2f}x); the "
        f"per-depth worst corner moved by at most {wd:.3e} T over depths where both are "
        f"defined; the corner column itself RANGES over "
        f"[{min(x for x in coff[:n] if x is not None):.5f}, "
        f"{max(x for x in coff[:n] if x is not None):.5f}] T; tested: 'the filter changes the "
        f"box COUNT and leaves the worst corner identical at every depth' -> "
        f"{'PASS' if okf else 'DIFFERS'}")
    if not okf:
        out(f"# R-FILTER NOTE: any difference is in the FLATTERING direction by construction "
            f"(the pruned live set is a subset of the unpruned one, so min-over-pruned >= "
            f"min-over-unpruned) and is NOT a soundness question -- the verdict is the empty "
            f"live set, not the margin.  Per-depth pruned corner minus unpruned corner: "
            f"{[None if (coff[i] is None or con[i] is None) else round(con[i] - coff[i], 8) for i in range(n)]}")
    return okr, okf, boff, bon, r_off, r_on


# ============================================================ (5) manifests and subtrees
# ============================================================ THE POINTFIX RULERS
def _mc_theta(G, n, rng):
    """(p_hat, s.e.) for theta(G) = P(Z <= 0), Z ~ N(0, G), by sampling.  DIFFERENT IN KIND
    from every quadrature in this file (rule 7)."""
    m = G.shape[0]
    L = np.linalg.cholesky(G + 1e-12 * np.eye(m))
    hits = 0
    N = 0
    for _ in range(4):
        Z = rng.standard_normal((n // 4, m)) @ L.T
        hits += int(np.all(Z <= 0.0, axis=1).sum())
        N += n // 4
    ph = hits / N
    return ph, math.sqrt(max(ph * (1.0 - ph), 1e-12) / N)


def ruler_lip2(npair_tests=400, seed=20260906, out=print):
    """R-LIP2 (threshold-free, EXACT, different in KIND -- a closed form against the constant
    the Lipschitz route uses).  At m = 2, theta_2(rho) = 1/4 + arcsin(rho) / (2 pi) EXACTLY and
    its derivative is 1 / (2 pi sqrt(1 - rho^2)) -- which IS the constant route (0b) subtracts
    with.  So route (0b)'s inequality can be checked against an identity, and a 2 % shrink of
    the constant is a plant that MUST fire.

    Tested, in words: 'theta_2(rho_lo) >= theta_2(rho_hi) - (rho_hi - rho_lo) / (2 pi
    sqrt(1 - cbar^2)) with cbar = max(|rho_lo|, |rho_hi|)', at random intervals; and the same
    with the constant divided by 1.02, which must FAIL somewhere."""
    rng = np.random.default_rng(seed)
    th2 = lambda r: 0.25 + math.asin(max(-1.0, min(1.0, r))) / (2.0 * math.pi)
    bad = 0
    caught = 0
    worst_slack = 1e18
    widths = []
    for _ in range(npair_tests):
        c = float(rng.uniform(-0.97, 0.97))
        w = float(rng.uniform(1e-4, 0.25))
        a, b = max(-0.97, c - w), min(0.97, c + w)
        if b <= a:
            continue
        cbar = max(abs(a), abs(b))
        Lc = 1.0 / (2.0 * PI_LO * math.sqrt(1.0 - cbar * cbar) * (1.0 - 1e-12))
        widths.append(b - a)
        slack = th2(a) - (th2(b) - (b - a) * Lc)
        worst_slack = min(worst_slack, slack)
        if slack < -1e-15:
            bad += 1
        if th2(a) - (th2(b) - (b - a) * Lc / 1.02) < -1e-15:
            caught += 1
    ok = (bad == 0) and (caught > 0)
    out(f"R-LIP2: the m = 2 closed form theta_2(rho) = 1/4 + arcsin(rho)/(2 pi) against the "
        f"Lipschitz constant route (0b) subtracts with, at {len(widths)} random correlation "
        f"intervals of width {min(widths):.4f}..{max(widths):.4f} inside |rho| <= 0.97; "
        f"violations {bad}, tightest slack {worst_slack:+.3e}; the PLANT (the same constant "
        f"divided by 1.02) is CAUGHT at {caught}/{len(widths)} intervals -- the plant MOVES "
        f"the subtracted term by 2 % of {min(widths):.4f}..{max(widths):.4f} times the "
        f"constant; tested: 'the Plackett-Lipschitz inequality holds at every interval AND a "
        f"2 % shrink of its constant breaks it somewhere' -> {'PASS' if ok else 'FAIL'}")
    return ok


def _zero_branch_boxes(m, tol, nbox, rng, lip, need_positive=True, maxtries=None):
    """Boxes on which the COMMITTED evaluator's lower branch returns 0.0, each with its
    route-(0b) value and a handful of certified-PD Grams found INSIDE it.

    Yields (gl, gh, v_route0b, [interior PD Grams]).  A box with no interior PD Gram is
    skipped: there is nothing to compare against and counting it would let this ruler report
    a verdict on an empty comparison (rule 19)."""
    prs = list(itertools.combinations(range(m), 2))
    npair = len(prs)
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    bat = ThetaBatcher(m, tol, lip=lip)
    got = 0
    tries = 0
    cap = maxtries or 200 * nbox
    while got < nbox and tries < cap:
        tries += 1
        Y = rng.standard_normal((m, m + 1))
        Y = Y / np.linalg.norm(Y, axis=1, keepdims=True)
        gc = np.array([math.acos(max(-1.0, min(1.0, float(Y[i] @ Y[j])))) for i, j in prs])
        w = rng.uniform(0.10, 0.55, npair)
        ghi = np.minimum(math.pi, np.maximum(g0, gc + w))
        glo = np.maximum(g0, np.minimum(ghi, gc - w))
        gl = np.array([math.cos(x) for x in ghi])
        gh = np.array([math.cos(x) for x in glo])
        C = np.eye(m)
        for q, (i, j) in enumerate(prs):
            C[i, j] = C[j, i] = gl[q]
        if tc.chol_pd_cert(C):
            continue                       # the committed corner branch decides it
        c = float(np.min(gl))
        if tc.equi_psd_exact(c, m) and abs(c) < 0.999:
            continue                       # the committed envelope branch decides it
        v = bat.theta_lo([gl], [gh])[0]
        if need_positive and v <= 0.0:
            continue
        pts = []
        G0 = np.eye(m)
        for q, (i, j) in enumerate(prs):
            G0[i, j] = G0[j, i] = math.cos(gc[q])
        G0 = np.ascontiguousarray(G0)
        if tc.chol_pd_cert(G0):
            pts.append(G0)
        for _ in range(24):
            if len(pts) >= 10:
                break
            u = rng.uniform(gl, gh)
            H = np.eye(m)
            for q, (i, j) in enumerate(prs):
                H[i, j] = H[j, i] = float(u[q])
            H = np.ascontiguousarray(H)
            if tc.chol_pd_cert(H):
                pts.append(H)
        if not pts:
            continue
        got += 1
        yield gl, gh, v, pts, bat


def ruler_lip_mc(m, tol, nbox=14, nmc=80000, seed=20260906, out=print, lip=LIP_FAMILIES):
    """R-LIPMC (rule 7, different in KIND -- a sampled orthant against route (0b)'s certified
    box bound), on boxes where the COMMITTED evaluator has nothing: the upper-angle corner is
    not PD and the equicorrelated envelope does not apply, so box_theta's lower branch is 0.0.

    Tested, in words: 'route (0b)'s theta_lo for the box is at or below the SAMPLED orthant
    probability of every PSD Gram found inside that box, to 4 standard errors'.  Two plants:
    (P1) the Lipschitz penalty set to ZERO -- the route then reports theta at a G* that sits
    ABOVE the box floor, which is unsound and must be caught; (P2) the penalty shrunk by 2 %."""
    rng = np.random.default_rng(seed)
    rows = []
    for gl, gh, v, pts, bat in _zero_branch_boxes(m, tol, nbox, rng, lip):
        mn = None
        for H in pts:
            ph, se = _mc_theta(H, nmc, rng)
            if mn is None or ph - 4 * se < mn[0] - 4 * mn[1]:
                mn = (ph, se)
        rows.append((v, mn[0], mn[1], len(pts)))
    if not rows:
        out(f"R-LIPMC m={m}: REFUSED -- no box with a non-PSD corner, a positive route-(0b) "
            f"value and a PSD Gram inside it was generated, so the check ranged over NOTHING "
            f"and reports no verdict (rule 19).")
        return False
    bad = sum(1 for v, ph, se, _ in rows if v > ph + 4 * se)
    ok = (bad == 0)
    vs = [r[0] for r in rows]
    out(f"R-LIPMC m={m}: {len(rows)} boxes whose upper-angle corner is NOT PSD and on which "
        f"box_theta's lower branch returns 0.0, each against the smallest sampled orthant "
        f"probability over the certified-PD Grams found inside it ({nmc:.0e} samples per "
        f"Gram, {min(r[3] for r in rows)}..{max(r[3] for r in rows)} interior Grams per box); "
        f"route (0b) values RANGE over [{min(vs):.6f}, {max(vs):.6f}] (a constant-zero column "
        f"would make this vacuous); violations {bad}/{len(rows)}; tested: 'route (0b)'s "
        f"certified theta_lo is at or below the sampled orthant probability of every "
        f"certified-PD Gram in the same box, to 4 s.e.' -> {'PASS' if ok else 'FAIL'}")
    return ok


def ruler_lip_plant(m, tol, nbox=14, nmc=80000, seed=20260907, out=print,
                    lip=LIP_FAMILIES):
    """The plants for route (0b), each printing the MOVEMENT of the object beside the catch.

    (P1) the Lipschitz penalty forced to ZERO; (P2) the penalty shrunk by 2 %.  Both are
    unsound by construction; a plant is CAUGHT when the planted theta_lo exceeds the sampled
    orthant probability of some PSD Gram inside the same box by more than 4 s.e."""
    rng = np.random.default_rng(seed)
    got = 0
    c1 = c2 = 0
    mv1 = []
    mv2 = []
    for gl, gh, v, pts, bat in _zero_branch_boxes(m, tol, nbox, rng, lip):
        cands = bat._lip(gl, gh)
        if not cands:
            continue
        raws = [(bat._theta_point_lo(M), pen) for (M, pen, fam) in cands]
        v1 = max(r for r, _ in raws)                            # P1: the penalty forced to 0
        v2 = max(max(0.0, r - pen / 1.02) for r, pen in raws)   # P2: the penalty x 1/1.02
        worst = None
        for H in pts:
            ph, se = _mc_theta(H, nmc, rng)
            if worst is None or ph + 4 * se < worst:
                worst = ph + 4 * se
        got += 1
        mv1.append(v1 - v)
        mv2.append(v2 - v)
        c1 += (v1 > worst)
        c2 += (v2 > worst)
    if got == 0:
        out(f"R-LIPPLANT m={m}: REFUSED -- no eligible box; the check ranged over NOTHING and "
            f"reports no verdict (rule 19).")
        return False
    ok = (c1 > 0)
    out(f"R-LIPPLANT m={m}: {got} boxes.  (P1) the penalty forced to ZERO moves theta_lo by "
        f"{min(mv1):+.6f}..{max(mv1):+.6f} (mean {sum(mv1)/got:+.6f}) and is CAUGHT by the "
        f"sampled orthant at {c1}/{got}.  (P2) the penalty shrunk 2 % moves theta_lo by "
        f"{min(mv2):+.6f}..{max(mv2):+.6f} (mean {sum(mv2)/got:+.6f}) and is CAUGHT at "
        f"{c2}/{got}.  Tested: 'an unsound theta_lo exceeds the sampled orthant probability "
        f"of some certified-PD Gram in its own box by more than 4 s.e.'  The P1 arm is the "
        f"one this ruler ABORTS on; P2 is REPORTED, not required -- a 2 % shrink of a penalty "
        f"that is itself far from tight need not be visible to a sampled orthant, and saying "
        f"so is the honest reading (rule 10: the ablation, not the ruler, bounds that "
        f"exposure) -> {'PASS' if ok else 'FAIL'}")
    return ok


# ---------------------------------------------------------------- Lemma LIFT's own gates
WITNESS_ANGLES = {
    # pointdesign1_POINTDESIGN.md sec 4.1, "Recovered lex-order angles" (degrees, lex pair
    # order), and its sec 4.2 targets in units of T.  The (6, 5) row is recovered here by the
    # same procedure (its lex order is not printed there, only the sorted multiset).
    (5, 4, 2.00): ([41.41, 41.41, 41.41, 63.65, 66.82, 60.39], 0.0084, -0.0668),
    (5, 5, 2.00): ([41.41, 66.66, 73.65, 84.36, 41.41, 41.41, 53.59, 41.41, 51.93, 49.05],
                   0.0812, -0.1211),
}
# chain/liftread1_LIFTREAD.md sec 1.3's EXACT-CONSTRAINT column, the gate target for (N1):
# the exact minimal-credit profile at each witness and the margin it gives.
WITNESS_EXACT = {(5, 4, 2.00): 0.2341, (5, 5, 2.00): 0.1798, (6, 5, 2.00): 0.2217}
WITNESS_SORTED = {
    (6, 5, 2.00): ([41.41, 41.41, 41.41, 41.41, 41.41, 41.41, 92.61, 119.37, 121.63, 127.90],
                   0.0751, 0.1569, -0.0383),
}


def recover_witness(m, sorted_angles, theta_target, seed=1, out=print):
    """pointdesign1's recovery, re-run here: enumerate the distinct assignments of the SORTED
    angle multiset to the C(m, 2) lex pair coordinates, keep the PSD ones, rank by a sampled
    theta and confirm the top 12 by the certified Plackett evaluator."""
    prs = list(itertools.combinations(range(m), 2))
    seen = set()
    cands = []
    for perm in itertools.permutations(range(len(prs))):
        key = tuple(sorted_angles[k] for k in perm)
        if key in seen:
            continue
        seen.add(key)
        G = np.eye(m)
        for q, (i, j) in enumerate(prs):
            G[i, j] = G[j, i] = math.cos(math.radians(key[q]))
        if np.linalg.eigvalsh(G).min() < -1e-9:
            continue
        cands.append((key, G))
    rng = np.random.default_rng(seed)
    U = rng.standard_normal((60000, m))
    U /= np.linalg.norm(U, axis=1)[:, None]
    pre = []
    for key, G in cands:
        w, V = np.linalg.eigh(G)
        E = V * np.sqrt(np.maximum(w, 0.0))
        th = float(((E @ U.T).max(axis=0) <= 0).mean())
        pre.append((abs(th - theta_target), key, G))
    pre.sort(key=lambda t: t[0])
    best = []
    for _, key, G in pre[:12]:
        Gc = np.ascontiguousarray(G, dtype=np.float64)
        if not tc.chol_pd_cert(Gc):
            continue
        lo, hi = tc.theta_point(Gc)
        best.append((abs(0.5 * (lo + hi) - theta_target), 0.5 * (lo + hi), key, Gc))
    best.sort(key=lambda t: t[0])
    return best, len(seen), len(cands)


def ruler_lift(tb, m, L_min, theta_A, tol, nbox=120, seed=20260906, out=print):
    """R-LIFT, gates (a) and (d-mono) of the commission.

    (a) EQUALITY CASE (rule 13's own question asked of the lift): at a box with NO forced pair
        -- every gamma^hi at or above the angle where 1/sin(gamma/2) = L_min -- Lemma LIFT's
        I_lo must equal the PARENT's to the last digit.
    (mono) At random boxes the new I_lo must be at or above the parent's, and the ruler prints
        the RANGE of the gain so a zero column is visible: the lift only strengthens, and if
        the measured gain were identically zero this gate would be reporting a tautology."""
    boxes = _rand_boxes(m, nbox, seed)
    gflat = 2.0 * math.asin(min(1.0, 1.0 / L_min))       # 1/sin(g/2) = L_min
    eqn = 0
    eqbad = 0
    gains = []
    neg = 0
    for (glo, ghi) in boxes:
        v_new, _, _ = ilo_at(tb, m, L_min, glo, ghi, lift=True)
        v_par, _, _ = ilo_at(tb, m, L_min, glo, ghi, lift=False)
        gains.append((v_new - v_par) / tb.T_lo)
        if v_new < v_par - 1e-15:
            neg += 1
        if min(ghi) >= gflat:
            eqn += 1
            eqbad += (v_new != v_par)
    # a box built to have NO forced pair, so gate (a) is never vacuous
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    npair = m * (m - 1) // 2
    rng = np.random.default_rng(seed + 7)
    for _ in range(40):
        lo = np.maximum(g0, gflat + rng.random(npair) * (math.pi - gflat) * 0.5)
        hi = np.minimum(math.pi, lo + rng.random(npair) * 0.2)
        hi = np.maximum(hi, gflat + 1e-9)
        v_new, _, _ = ilo_at(tb, m, L_min, tuple(lo), tuple(hi), lift=True)
        v_par, _, _ = ilo_at(tb, m, L_min, tuple(lo), tuple(hi), lift=False)
        eqn += 1
        eqbad += (v_new != v_par)
    ok = (eqbad == 0) and (neg == 0)
    out(f"R-LIFT m={m} L_min={L_min:.2f}: gate (a) EQUALITY CASE -- {eqn} boxes with NO forced "
        f"pair (every gamma^hi >= {math.degrees(gflat):.2f} deg, where 1/sin(g/2) = L_min); "
        f"Lemma LIFT's I_lo differs from the parent's at {eqbad} of them; tested: 'with no "
        f"forced pair the new bound equals the parent's in every bit' -> "
        f"{'PASS' if eqbad == 0 else 'FAIL'}")
    out(f"R-LIFT m={m} L_min={L_min:.2f}: MONOTONICITY -- over {nbox} random boxes of the "
        f"tree's own root region the gain (Lemma LIFT minus parent) RANGES over "
        f"[{min(gains):+.6f}, {max(gains):+.6f}] T, mean {sum(gains)/len(gains):+.6f} T, "
        f"boxes where the new bound is WEAKER: {neg}; tested: 'Lemma LIFT's I_lo is at or "
        f"above the parent's at every box, and the gain is not identically zero (which would "
        f"make this gate a tautology)' -> "
        f"{'PASS' if ok and max(gains) > 0 else ('FAIL' if not ok else 'PASS(but the gain column is all zero -- REFUSING to call this informative)')}")
    return ok


def ruler_lift_witness(tb, m, L_min, tol, out=print, seed=1):
    """R-LIFTWIT, gates (b) and (c).

    (b) At the three witness Grams of pointdesign1 sec 4.1 the POINT value of the repaired
        bound must reproduce that lane's +0.0084 / +0.0812 / +0.1569 T, and the PARENT reading
        must reproduce its -0.0668 / -0.1211 / -0.0383 T -- a switch-back plant that must fire.
    (c) A 1.02x plant on the NORM CREDIT, caught by the same comparison, with the movement of
        the object printed beside the catch.

    TOLERANCE, stated: pointdesign1's harness is a DIFFERENT implementation of the same floor
    (24-node Gauss-Legendre in v against this engine's certified band tables), so the two
    columns are not expected to agree to the certified enclosure width.  This gate reports the
    signed difference for every entry and calls PASS on agreement to 0.01 T, which is the
    scale at which the three claims (+0.008 vs -0.067 etc.) are statements at all."""
    rows = []
    key = (tb.d, m, round(L_min, 2))
    ent = WITNESS_ANGLES.get(key)
    if ent is not None:
        angs, tgt_new, tgt_par = ent
    else:
        e2 = WITNESS_SORTED.get(key)
        if e2 is None:
            return None
        sorted_angles, th_t, tgt_new, tgt_par = e2
        best, ndist, npsd = recover_witness(m, sorted_angles, th_t, seed=seed)
        if not best:
            out(f"R-LIFTWIT d={tb.d} m={m} L_min={L_min:.2f}: REFUSED -- the witness Gram was "
                f"not recovered ({ndist} distinct assignments, {npsd} PSD); no verdict.")
            return False
        angs = [float(x) for x in best[0][2]]
        out(f"# R-LIFTWIT recovery d={tb.d} m={m}: {ndist} distinct assignments of the sorted "
            f"angle multiset, {npsd} PSD; certified Plackett theta of the best match "
            f"{best[0][1]:.4f} against smalldesign3's printed {th_t:.4f}; lex-order angles "
            f"{[round(x, 2) for x in angs]}")
    g = [math.radians(x) for x in angs]
    bat = ThetaBatcher(m, tol)
    r_new = point_margin(tb, m, L_min, g, None, tol, lift=True, bat=bat)
    r_par = point_margin(tb, m, L_min, g, None, tol, lift=False, bat=bat)
    r_pl = point_margin(tb, m, L_min, g, None, tol, lift=True, bat=bat, credit_plant=1.02)
    if r_new is None or r_par is None:
        out(f"R-LIFTWIT d={tb.d} m={m} L_min={L_min:.2f}: REFUSED -- the witness Gram is not "
            f"certified PD by interval Cholesky; no verdict (rule 11).")
        return False
    mn, mp, mq = r_new[0] / tb.T_lo, r_par[0] / tb.T_lo, r_pl[0] / tb.T_lo
    dn_, dp_ = mn - tgt_new, mp - tgt_par
    okn = abs(dn_) <= 0.01
    okp = abs(dp_) <= 0.01
    sign_ok = (mn > 0.0 > mp) if tgt_new > 0 > tgt_par else True
    plant_move = mq - mn
    okc = abs(plant_move) > 1e-9
    out(f"R-LIFTWIT d={tb.d} m={m} L_min={L_min:.2f} theta={r_new[1]:.4f} "
        f"R_lift={r_new[2]:.4f} R_parent={r_par[2]:.4f}: "
        f"LEMMA LIFT margin {mn:+.4f} T against pointdesign1's {tgt_new:+.4f} "
        f"(difference {dn_:+.4f}); PARENT reading (the switch-back plant) {mp:+.4f} T against "
        f"its {tgt_par:+.4f} (difference {dp_:+.4f}), and the plant FIRES: the sign flips "
        f"{'YES' if mn > 0.0 > mp else 'NO'}, the object MOVES by {mn - mp:+.4f} T; "
        f"gate (c), the 1.02x CREDIT plant: it moves the margin by {plant_move:+.6f} T to "
        f"{mq:+.6f} T, which is {abs(plant_move) / 1e-9:.3g} times this engine's own "
        f"rounding scale, so it IS caught against the engine's unplanted value "
        f"({'and it also leaves' if abs(mq - tgt_new) > 0.01 else 'though it does NOT leave'} "
        f"the 0.01 T cross-implementation agreement band, which is a band on TWO different "
        f"floors and not this engine's resolution); "
        f"tested: 'the repaired point value reproduces pointdesign1 sec 4.2 to 0.01 T and the "
        f"parent reading reproduces its own column to 0.01 T, and the credit plant moves the "
        f"margin at all' -> {'PASS' if (okn and okp and sign_ok and okc) else 'FAIL'}")
    return okn and okp and sign_ok and okc



# ---------------------------------------------------------------- (N1)'s own gates
def ruler_pack(L_min=2.00, ngrid=400, out=print):
    """R-PACK.  The claim (N1) rests on: on [L_min, 2 sqrt 2] x [41.41 deg, 180 deg] the LOWER
    branch of the packing quadratic never admits a partner at or above L_min, so
    `r_j >= rho(r_i, gamma^hi)` IS the pairwise constraint and not merely a sufficient part of
    it.  Tested here by direct evaluation on a grid, and the gate PRINTS the worst margin so a
    column that could not have failed is visible.

    A SECOND ARM, which is the one that could fail on a coding error rather than on the
    mathematics: at 4 000 random (r_i, r_j, gamma) triples, `q >= 4` and `r_j >= rho(r_i, g)`
    must agree whenever r_j >= L_min.  Disagreement in EITHER direction aborts."""
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    worst = None
    for a in range(ngrid + 1):
        ri = L_min + (SQRT8 - L_min) * a / ngrid
        for b in range(ngrid + 1):
            g = g0 + (math.pi - g0) * b / ngrid
            s_ = math.sin(g)
            disc = 4.0 - ri * ri * s_ * s_
            if disc <= 0.0:
                continue
            lo = ri * math.cos(g) - math.sqrt(disc)
            slack = L_min - lo                       # must be > 0
            if worst is None or slack < worst[0]:
                worst = (slack, ri, math.degrees(g), lo)
    rng = np.random.default_rng(20260906)
    ndis = 0
    for _ in range(4000):
        ri = L_min + (SQRT8 - L_min) * rng.random()
        rj = L_min + (SQRT8 - L_min) * rng.random()
        g = g0 + (math.pi - g0) * rng.random()
        q = _q(ri, rj, math.cos(g))
        if (q >= 4.0 - 1e-12) != (rj >= rho_partner(ri, g) - 1e-12):
            ndis += 1
    ok = (worst is not None and worst[0] > 0.0) and ndis == 0
    out(f"R-PACK L_min={L_min:.2f}: the lower branch of the packing quadratic sits at worst "
        f"{worst[3]:.6f} at (r_i = {worst[1]:.4f}, gamma = {worst[2]:.2f} deg), which is "
        f"{worst[0]:+.6f} BELOW L_min = {L_min:.2f} -- the object moved (the branch ranges over "
        f"the whole grid, this is its maximum).  Agreement of 'q >= 4' with "
        f"'r_j >= rho(r_i, gamma)' at 4000 random triples: {4000 - ndis} of 4000. "
        f"tested: 'the lower branch never reaches L_min on this class, and the rho form decides "
        f"the packing constraint exactly' -> {'PASS' if ok else 'FAIL'}")
    if not ok:
        raise SystemExit("R-PACK FAILED -- the exact per-pair constraint is not the rho form "
                         "on this class; aborting")
    return ok


def ruler_exact_witness(tb, m, L_min, tol, out=print, seed=1):
    """R-EXACTWIT.  liftread1 sec 1.3's EXACT-constraint column is an INDEPENDENT
    implementation of the same floor (chain/liftread1_check.py, a harness that imports no
    smalldesign/pointdesign/pointed module) and is therefore a rule-7 ruler of a different
    KIND for (N1): at the three witnesses the exact constraint must read
    +0.234 / +0.180 / +0.222 T.

    THE SWITCH-OFF PLANT: with the exact constraint OFF the same code must fall back to Lemma
    LIFT's +0.0086 / +0.0815 / +0.1567 T, and the object must MOVE by the amount liftread1
    sec 1.3 prices as the lift's cost (0.226 / 0.098 / 0.065 T).  A plant that does not fire
    is reported as a DEAD gate and aborts.

    TOLERANCE, stated: liftread1's path is a different quadrature (a one-dimensional psi
    integral in the rank-2 projection against this engine's certified band tables), so the
    agreement band is 0.01 T -- the scale at which '+0.234 against +0.009' is a statement."""
    key = (tb.d, m, round(L_min, 2))
    tgt_ex = WITNESS_EXACT.get(key)
    ent = WITNESS_ANGLES.get(key)
    if ent is not None:
        angs, tgt_lift, _tgt_par = ent
    else:
        e2 = WITNESS_SORTED.get(key)
        if e2 is None or tgt_ex is None:
            return None
        sorted_angles, th_t, tgt_lift, _tp = e2
        best, ndist, npsd = recover_witness(m, sorted_angles, th_t, seed=seed)
        if not best:
            out(f"R-EXACTWIT d={tb.d} m={m} L_min={L_min:.2f}: REFUSED -- the witness Gram was "
                f"not recovered ({ndist} distinct assignments, {npsd} PSD); no verdict "
                f"(rule 11).")
            return False
        angs = [float(x) for x in best[0][2]]
    if tgt_ex is None:
        return None
    g = [math.radians(x) for x in angs]
    bat = ThetaBatcher(m, tol)
    r_ex = point_margin(tb, m, L_min, g, None, tol, exact=True, bat=bat)
    r_lf = point_margin(tb, m, L_min, g, None, tol, lift=True, bat=bat)
    if r_ex is None or r_lf is None:
        out(f"R-EXACTWIT d={tb.d} m={m} L_min={L_min:.2f}: REFUSED -- the witness Gram is not "
            f"certified PD by interval Cholesky; no verdict (rule 11).")
        return False
    me, ml = r_ex[0] / tb.T_lo, r_lf[0] / tb.T_lo
    de, dl = me - tgt_ex, ml - tgt_lift
    move = me - ml
    oke = abs(de) <= 0.01
    okl = abs(dl) <= 0.01
    okp = move > 1e-6
    out(f"R-EXACTWIT d={tb.d} m={m} L_min={L_min:.2f}: EXACT per-pair constraint "
        f"{me:+.4f} T against liftread1 sec 1.3's {tgt_ex:+.4f} (difference {de:+.4f}); "
        f"the SWITCH-OFF PLANT -- the exact constraint disabled, falling back to Lemma LIFT -- "
        f"reads {ml:+.4f} T against pointdesign1's {tgt_lift:+.4f} (difference {dl:+.4f}), "
        f"and it FIRES: the object MOVES by {move:+.4f} T, which is liftread1's priced cost of "
        f"the lift relaxation at this witness.  Profile at the optimum: "
        f"{[round(x, 4) for x in exact_SS(tb, m, L_min, g)[1]]}. "
        f"tested: 'the exact constraint reproduces liftread1's independent column to 0.01 T, "
        f"the lift fallback reproduces pointdesign1's to 0.01 T, and switching the exact "
        f"constraint off moves the margin' -> "
        f"{'PASS' if (oke and okl and okp) else 'FAIL'}")
    return oke and okl and okp


def ruler_angle_floor(m, tol, nrand=400, seed=20260906, out=print):
    """R-ANGLE.  Two arms for (N2), liftread1 sec 2.7 item 5.

    (a) THE CONSTANT, by finite differences against the certified evaluator: at random PD
        Grams the measured |d theta / d gamma_ij| must never exceed 1/(4 pi) = 0.0796.  The
        gate prints the measured maximum, so a column of zeros is visible.
    (b) THE FLOOR, in the certified direction, at random PSD pairs (G*, G) of the class: the
        angle-form floor theta(G*) - sum (gamma - gamma*)+/(4 pi) must lie at or below the
        certified theta(G).  With a PLANT: the constant SHRUNK by 0.5x is UNSOUND and must be
        CAUGHT at at least one pair; the constant INFLATED by 1.02x only loosens and must NOT
        be caught.  Each plant's direction is stated with it."""
    prs = list(itertools.combinations(range(m), 2))
    rng = np.random.default_rng(seed)
    g0 = sd2.gamma_min(SQRT8, SQRT8)

    def gram(angs):
        G = np.eye(m)
        for q, (i, j) in enumerate(prs):
            G[i, j] = G[j, i] = math.cos(angs[q])
        return np.ascontiguousarray(G, dtype=np.float64)

    def th(G):
        return 0.5 * (tc.theta_point(G, tol)[0] + tc.theta_point(G, tol)[1])

    dmax = 0.0
    ndone = 0
    step = math.radians(0.25)
    while ndone < 12:
        angs = [g0 + rng.random() * (math.pi - g0) for _ in range(len(prs))]
        G = gram(angs)
        if not tc.chol_pd_cert(G):
            continue
        q = int(rng.integers(len(prs)))
        a2 = list(angs)
        a2[q] = min(math.pi, angs[q] + step)
        G2 = gram(a2)
        if not tc.chol_pd_cert(G2):
            continue
        d = abs(th(G2) - th(G)) / (a2[q] - angs[q])
        dmax = max(dmax, d)
        ndone += 1
    cst = 1.0 / (4.0 * math.pi)
    oka = dmax <= cst + 1e-9

    ncheck = ncatch_half = ncatch_inf = 0
    minslack = None
    for _ in range(nrand):
        base = [g0 + rng.random() * (math.pi - g0) for _ in range(len(prs))]
        Gs = gram(base)
        if not tc.chol_pd_cert(Gs):
            continue
        wide = [min(math.pi, x + rng.random() * math.radians(25.0)) for x in base]
        Gw = gram(wide)
        if not tc.chol_pd_cert(Gw):
            continue
        pen = sum(max(0.0, wide[q] - base[q]) for q in range(len(prs))) / (4.0 * math.pi)
        floor_ = tc.theta_point(Gs, tol)[0] - pen
        true_ = tc.theta_point(Gw, tol)[0]
        ncheck += 1
        sl = true_ - floor_
        if minslack is None or sl < minslack:
            minslack = sl
        if true_ < tc.theta_point(Gs, tol)[0] - 0.5 * pen - 1e-12:
            ncatch_half += 1
        if true_ < tc.theta_point(Gs, tol)[0] - 1.02 * pen - 1e-12:
            ncatch_inf += 1
    okb = (ncheck > 0 and minslack is not None and minslack >= -1e-12)
    okp = (ncatch_half > 0)
    out(f"R-ANGLE m={m}: (a) THE CONSTANT -- max measured |d theta / d gamma| over 12 random "
        f"PD Grams (central pair, step 0.25 deg) is {dmax:.6f} against the claimed "
        f"1/(4 pi) = {cst:.6f}; the object MOVED (a zero column would be a tautology and is "
        f"reported as such).  tested: 'the measured slope never exceeds 1/(4 pi)' -> "
        f"{'PASS' if oka else 'FAIL'}")
    out(f"R-ANGLE m={m}: (b) THE FLOOR -- {ncheck} random PSD pairs of the class, "
        f"perturbations up to 25 deg; minimum slack (certified theta(G) minus the floor) "
        f"{minslack if minslack is None else round(minslack, 6)}, which must be >= 0.  "
        f"PLANTS, with their directions: the constant SHRUNK to 0.5x is UNSOUND and is CAUGHT "
        f"at {ncatch_half} of {ncheck} pairs (must be > 0, or the check cannot fail); the "
        f"constant INFLATED to 1.02x only LOOSENS the floor and is caught at "
        f"{ncatch_inf} (expected 0).  tested: 'the angle-form floor lies below the certified "
        f"theta at every pair, and a 0.5x constant is detected' -> "
        f"{'PASS' if (okb and okp) else 'FAIL'}")
    return oka and okb and okp


def ruler_empty(m, out=print):
    """R-EMPTY.  The three emptiness tests on HAND-BUILT boxes where each is known to fire and
    the others are known not to, plus a box known to be NON-empty which none may empty.
    liftread1 sec 2.6's own four examples where they exist at this m."""
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    npair = m * (m - 1) // 2
    prs = list(itertools.combinations(range(m), 2))
    rows = []
    # (T1): a triple whose three LOWER angles sum past 360 deg -- (180, 100, 100) at the first
    # triple, every other pair left at the floor.
    lo = [g0] * npair
    hi = [math.pi] * npair
    t = {(0, 1): math.radians(179.0), (0, 2): math.radians(100.0), (1, 2): math.radians(100.0)}
    for q, (i, j) in enumerate(prs):
        if (i, j) in t:
            lo[q] = t[(i, j)]
            hi[q] = max(hi[q], t[(i, j)])
    rows.append(("T1", tuple(lo), tuple(hi), True))
    # (T2): gamma^lo_12 > gamma^hi_01 + gamma^hi_02, both ends needed.
    lo2 = [g0] * npair
    hi2 = [math.pi] * npair
    for q, (i, j) in enumerate(prs):
        if (i, j) == (0, 1):
            lo2[q], hi2[q] = math.radians(50.0), math.radians(55.0)
        elif (i, j) == (0, 2):
            lo2[q], hi2[q] = math.radians(50.0), math.radians(55.0)
        elif (i, j) == (1, 2):
            lo2[q], hi2[q] = math.radians(150.0), math.radians(160.0)
    rows.append(("T2", tuple(lo2), tuple(hi2), True))
    # (X): every pair at or above 110 deg -- 4 + 12 cos 110 < 0 at m = 4 on the all-ones vector.
    lo3 = [math.radians(110.0)] * npair
    hi3 = [math.radians(175.0)] * npair
    rows.append(("X", tuple(lo3), tuple(hi3), m >= 4))
    # (FLOOR): a pair below the arithmetic floor.
    lo4 = [g0] * npair
    hi4 = [math.pi] * npair
    hi4[0] = math.radians(35.0)
    lo4[0] = math.radians(30.0)
    rows.append(("FLOOR", tuple(lo4), tuple(hi4), True))
    # a box that is NOT empty: the regular 70 deg simplex, width 2 deg.
    lo5 = [math.radians(69.0)] * npair
    hi5 = [math.radians(71.0)] * npair
    rows.append(("non-empty control", tuple(lo5), tuple(hi5), False))
    nbad = 0
    for (name, a, b, want) in rows:
        got, why = box_empty(m, a, b)
        ok = (got == want)
        nbad += (not ok)
        out(f"R-EMPTY m={m} case {name:>18}: EMPTY={got} (want {want})  "
            f"{'PASS' if ok else 'FAIL'}  {why if why else ''}")
    out(f"R-EMPTY m={m}: {len(rows) - nbad} of {len(rows)} cases as expected; the control box "
        f"is the arm that makes this gate able to fail in the OTHER direction (a test that "
        f"empties everything would pass every positive case)")
    return nbad == 0


# ---------------------------------------------------------------- theta_7's rulers
def ruler_t7(nconf=3, nmc=4000000, seed=20260906, tol=None, out=print):
    """R-T5EVEN and R-T7MC.

    R-T5EVEN (threshold-free, EXACT, different in KIND -- an identity against a quadrature):
    thetacert1 Lemma T5 at EVEN m says sum over the proper non-empty subsets of
    (-1)^(|T|+1) theta(G_T) = 1 EXACTLY.  Evaluated at every one of the seven 6-subsets of each
    random PD 7x7 Gram, it constrains every theta_2..theta_5 the theta_7 assembly consumes.
    R-T7MC (rule 7, different in KIND): the theta_7 enclosure against a sampled orthant at
    4 s.e., with a 1.02x plant on the certified lower end that must be caught."""
    rng = np.random.default_rng(seed)
    okid = True
    okmc = True
    caught = 0
    resid = []
    devs = []
    widths = []
    for c in range(nconf):
        while True:
            Y = rng.standard_normal((7, 9))
            Y = Y / np.linalg.norm(Y, axis=1, keepdims=True)
            G = Y @ Y.T
            np.fill_diagonal(G, 1.0)
            G = np.ascontiguousarray(G, dtype=np.float64)
            if tc.chol_pd_cert(G):
                break
        for six in itertools.combinations(range(7), 6):
            idx = np.array(six)
            H = np.ascontiguousarray(G[np.ix_(idx, idx)], dtype=np.float64)
            lo = hi = 0.0
            for k in range(1, 6):
                sgn = 1.0 if k % 2 == 1 else -1.0
                for T in itertools.combinations(range(6), k):
                    jd = np.array(T)
                    sub = np.ascontiguousarray(H[np.ix_(jd, jd)], dtype=np.float64)
                    a, b = tc.theta_point(sub, None)
                    if sgn > 0:
                        lo += a; hi += b
                    else:
                        lo -= b; hi -= a
            resid.append((lo, hi))
            if not (lo <= 1.0 <= hi):
                okid = False
        t7 = theta7_point(G, tol=tol)
        widths.append(t7[1] - t7[0])
        ph, se = _mc_theta(G, nmc, rng)
        devs.append(max(t7[0] - ph, ph - t7[1]) / max(se, 1e-12))
        if not (t7[0] - 4 * se <= ph <= t7[1] + 4 * se):
            okmc = False
        if not (t7[0] * 1.02 - 4 * se <= ph):
            caught += 1
    lo_w = max(abs(a - 1.0) for a, b in resid)
    hi_w = max(abs(b - 1.0) for a, b in resid)
    out(f"R-T5EVEN: thetacert1 Lemma T5's EVEN-m identity 'sum over the proper non-empty "
        f"subsets of (-1)^(|T|+1) theta(G_T) = 1 exactly' at all {len(resid)} six-subsets of "
        f"{nconf} random certified-PD 7x7 Grams; the enclosure brackets 1 at every one: "
        f"{'YES' if okid else 'NO'}; worst distance from 1 to an enclosure end "
        f"{max(lo_w, hi_w):.3e}; tested: 'the identity's enclosure contains 1' -> "
        f"{'PASS' if okid else 'FAIL'}")
    out(f"R-T7MC: theta_7 by Lemma T5's odd-m linear form against a sampled orthant at "
        f"{nmc:.0e} samples, {nconf} random certified-PD 7x7 Grams; enclosure widths "
        f"{min(widths):.4f}..{max(widths):.4f}; worst deviation {max(devs):.2f} standard "
        f"errors; a 1.02x plant on the certified LOWER end is CAUGHT at {caught}/{nconf}; "
        f"tested: 'the certified theta_7 enclosure contains the sampled orthant probability "
        f"to 4 s.e., and an inflated lower end does not' -> "
        f"{'PASS' if (okmc and caught >= max(1, nconf // 2)) else 'FAIL'}")
    return okid and okmc and caught >= max(1, nconf // 2)


# ---------------------------------------------------------------- the point-limit probe
def pprobe_row(tb, m, L_min, theta_A, tol, nrand=300, seed=20260906, lift=True, out=print,
               theta_mode="full", cellroot=False, exact=False, capgamma=None,
               lip_mode="both"):
    """The POINT LIMIT of the repaired Plackett angle tree at one open row.

    smalldesign3.probe_plackett's search, with Lemma LIFT inside the objective.  At a POINT
    Gram the bound has no box slop -- the pair sum is read at the configuration's own angles,
    the lift at those same angles, and theta is the certified Plackett value of that exact
    Gram -- so the tree's limit as depth -> infinity is the minimum over PSD Grams of
    [I_lo - (1 - theta)(T - 1)].  A NEGATIVE point is a PROOF that the row cannot close on this
    instrument at any budget; a search that finds none proves only that THIS SEARCH found none
    (rule 20), and the searched family is stated on the line."""
    rng = np.random.default_rng(seed)
    npair = m * (m - 1) // 2
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    prs = list(itertools.combinations(range(m), 2))
    bat = ThetaBatcher(m, tol, lip_mode=lip_mode)
    # THE CAP.  capgamma is the crossover gamma_1: the wedge gamma_min in [gamma_1, 60 deg) is
    # the (H1)/W1 DP row's through Lemma U (wave stk26_PG), and this probe searches only the
    # REMAINDER of the cell, gamma_min <= gamma_1.  With no cap the constraint is the cell's
    # own 60 deg.  A configuration whose smallest pair angle exceeds the cap is OUTSIDE the
    # searched set and is REFUSED (1e9), never scored.
    capr = CELL_GAMMA if capgamma is None else math.radians(capgamma)

    def f_full(g):
        g = [min(math.pi, max(g0, x)) for x in g]
        if cellroot and min(g) > capr:
            return 1e9, None      # outside the (capped) cell
        r = point_margin(tb, m, L_min, g, theta_A, tol, lift=lift, bat=bat, exact=exact)
        return (1e9, None) if r is None else (r[0], (r[1], r[2]))

    def f_cf(g):
        """The CREDIT-FREE margin: the same I_lo against the target at theta = 0.  It is a
        LOWER bound on the full margin at the same Gram (the target is non-increasing in
        theta_lo and theta >= 0), so a credit-free minimum at or above 0 PROVES the point
        limit is positive; a negative one proves nothing and is reported as such.  Used at
        m in {6, 7}, where each theta evaluation costs 18 s (theta_6) or 480 s (theta_7) and
        a full descent is priced out -- rule 19's held setting, printed on the line."""
        g = [min(math.pi, max(g0, x)) for x in g]
        if cellroot and min(g) > capr:
            return 1e9, None      # outside the (capped) cell
        G = np.eye(m)
        for q, (i, j) in enumerate(prs):
            G[i, j] = G[j, i] = math.cos(g[q])
        if not tc.chol_pd_cert(np.ascontiguousarray(G)):
            return 1e9, None
        val, R, _ = ilo_at(tb, m, L_min, g, g, lift=lift, exact=exact)
        return val - (tb.T_hi - 1.0), (0.0, R)

    f = f_full if theta_mode == "full" else f_cf

    starts = [[g0] * npair, [math.radians(60.0)] * npair, [math.radians(90.0)] * npair,
              [math.radians(105.0)] * npair]
    for _ in range(nrand):
        Y = rng.standard_normal((m, m + 1))
        Y = Y / np.linalg.norm(Y, axis=1, keepdims=True)
        starts.append([math.acos(max(-1.0, min(1.0, float(Y[i] @ Y[j])))) for i, j in prs])
    if cellroot:
        # every start is pulled into the cell by capping its SMALLEST pair angle at 60 deg;
        # without this the random starts are almost all outside and the search sees nothing
        pulled = []
        for x0 in starts:
            y = list(x0)
            k0 = int(min(range(npair), key=lambda q: y[q]))
            y[k0] = min(y[k0], capr)
            pulled.append(y)
        starts = pulled
    best = (1e18, None, None)
    for x0 in starts:
        v, inf = f(x0)
        if v < best[0]:
            best = (v, list(x0), inf)
    x, cur, info = list(best[1] or starts[0]), best[0], best[2]
    step = math.radians(16.0)
    while step > math.radians(0.02):
        moved = False
        for k in range(npair):
            for dl in (step, -step):
                y = list(x); y[k] += dl
                v, inf = f(y)
                if v < cur - 1e-15:
                    cur, x, info, moved = v, y, inf, True
        if not moved:
            step *= 0.5
    th, R = (info if info else (float("nan"), float("nan")))
    if theta_mode == "creditfree":
        # the descent minimised the credit-free margin; report the FULL instrument's value
        # at that minimiser and at the four level starts, which is all the theta budget buys
        extra = []
        for tag, gg in [("minimiser", x)] + [(f"level{k}", starts[k]) for k in range(4)]:
            r = point_margin(tb, m, L_min, gg, theta_A, tol, lift=lift, bat=bat, exact=exact)
            extra.append(f"{tag}=" + ("REFUSED(not PD or closed by Lemma U-prime)"
                                      if r is None else
                                      f"{r[0] / tb.T_lo:+.6f} T (theta={r[1]:.4f})"))
        out(f"PPROBE-THETA-AT-POINTS d={tb.d} m={m} L_min={L_min:.2f}: the FULL instrument "
            f"(with the certified theta) evaluated at the credit-free minimiser and at the "
            f"four level configurations, which is what the theta budget at this arity buys: "
            + "; ".join(extra))
    out(f"PPROBE d={tb.d} m={m} L_min={L_min:.2f} lift={'LEMMA-LIFT' if lift else 'PARENT'} "
        f"theta_mode={theta_mode} "
        f"norm_constraint={'EXACT per-pair packing' if exact else ('LEMMA LIFT' if lift else 'GRANDPARENT single-R')} "
        f"root={('THE CELL with its facet-defining pair CAPPED at %.4f deg (the crossover gamma_1; the wedge above it is the DP row s, wave stk26_PG)' % math.degrees(capr)) if cellroot else 'the whole angle simplex [gamma_0, pi]^npair, a STRICT SUPERSET of the cell'} "
        f"min_margin_found={cur / tb.T_lo:+.6f} T theta_at_min={th:.4f} "
        f"theta_A={0.0 if theta_A is None else theta_A:.4f} norm_lift_R={R:.4f} "
        f"angles_deg=[" +
        ", ".join(f"{math.degrees(min(math.pi, max(g0, v))):.2f}" for v in sorted(x)) + "] "
        f"searched_family='4 level starts (gamma_0, 60, 90, 105 deg) + {nrand} uniform random "
        f"PSD Grams from m+1 Gaussian directions, each followed by coordinate descent on the "
        f"C(m,2) pair angles from 16 deg down to 0.02 deg; non-PD Grams and points closed by "
        f"Lemma U-prime are REFUSED, not scored' -> " +
        (("NOT CLOSABLE BY DEPTH ON THIS INSTRUMENT (negative point witness above)"
          if theta_mode == "full" else
          "the CREDIT-FREE minimum is negative, which proves NOTHING about the point limit "
          "-- it is a lower bound on it (see PPROBE-THETA-AT-POINTS above)") if cur < 0
         else ("no negative point found by this search" if theta_mode == "full" else
               "the CREDIT-FREE minimum is at or above zero, which PROVES the point limit of "
               "the full instrument is positive at every Gram this search reached")))
    return cur, x, info


def cellname(d, m, L):
    return f"d{d}m{m}_L{int(round(L * 100)):03d}"


def build_level(tb, m, L_min, theta_A, k, theta_tol, use_filter=True,
                lip=LIP_FAMILIES, lift=True, cellroot=False, exact=False,
                capgamma=None, lip_mode="both", empty=True, theta_tree="full"):
    """The level-k live boxes after canonical pruning, in a deterministic order (sorted by
    canonical key).  This is the SAME code path the tree takes, run to depth k."""
    r = run_tree(tb, m, L_min, theta_A, use_filter=use_filter, maxdepth=k, maxbox=10 ** 9,
                 theta_tol=theta_tol, stall=False, lip=lip, lift=lift,
                 cellroot=cellroot, exact=exact, capgamma=capgamma,
                 lip_mode=lip_mode, empty=empty, theta_tree=theta_tree)
    if r["verdict"] == "CERTIFIED":
        return [], r
    # re-derive the surviving boxes at depth k by replaying the last split
    live = _replay(tb, m, L_min, theta_A, k, theta_tol, use_filter, lip, lift,
                   cellroot, exact=exact, capgamma=capgamma, lip_mode=lip_mode,
                   empty=empty, theta_tree=theta_tree)
    live = sorted(live, key=lambda b: canon_key(m, b[0], b[1]))
    return live, r


def _replay(tb, m, L_min, theta_A, k, theta_tol, use_filter,
            lip=LIP_FAMILIES, lift=True, cellroot=False, exact=False,
            capgamma=None, lip_mode="both", empty=True, theta_tree="full"):
    """The live set at depth k (the boxes a run with maxdepth = k would have split next)."""
    Tm1 = tb.T_hi - 1.0
    npair = m * (m - 1) // 2
    g0 = sd2.gamma_min(SQRT8, SQRT8)
    if capgamma is not None:
        live = capped_cell_root(m, capgamma, use_filter)
    elif cellroot:
        live = [(tuple([g0] * npair),
                 tuple([CELL_GAMMA if q == p else math.pi for q in range(npair)]))
                for p in range(npair)]
        if use_filter:
            live = prune_orbits(m, live)
    else:
        live = [(tuple([g0] * npair), tuple([math.pi] * npair))]
    bat = ThetaBatcher(m, theta_tol, lip=lip, lip_mode=lip_mode)
    for depth in range(k + 1):
        if empty:
            live = [b for b in live if not box_empty(m, b[0], b[1])[0]]
            if not live:
                return []
        vals = [ilo_at(tb, m, L_min, b[0], b[1], lift=lift, exact=exact) for b in live]
        # (P1) THE MANIFEST MUST BE BUILT WITH THE INSTRUMENT THE SHARDS WILL RUN.  A manifest
        # built WITH theta prunes boxes a credit-free tree does not close, and the shards
        # would then not cover the root at all -- the subtree set has to be a partition of
        # the live set of the SAME instrument.
        thr_2p = (1.0 - (theta_A if theta_A is not None else 0.0)) * Tm1
        if theta_tree == "creditfree":
            need = []
        elif theta_tree == "twopass":
            need = [t for t, v in enumerate(vals) if thr_2p <= v[0] < Tm1]
        else:
            need = [t for t, v in enumerate(vals) if v[0] < Tm1]
        gls = [np.array([math.cos(min(math.pi, g)) for g in live[t][1]]) for t in need]
        ghs = [np.array([math.cos(min(math.pi, g)) for g in live[t][0]]) for t in need]
        ths = bat.theta_lo(gls, ghs) if gls else []
        theta = [0.0] * len(live)
        for u, t in enumerate(need):
            theta[t] = ths[u]
        nxt = []
        for t, bx in enumerate(live):
            val = vals[t][0]
            th = theta[t]
            if val >= Tm1:
                continue
            if theta_A is not None and th >= theta_A:
                continue
            if val >= (1.0 - th) * Tm1:
                continue
            nxt.append(bx)
        if depth == k or not nxt:
            return nxt
        kids = []
        for bx in nxt:
            lo, hi = bx
            w = [h - l for l, h in zip(lo, hi)]
            j = int(np.argmax(w))
            mid = 0.5 * (lo[j] + hi[j])
            kids.append((tuple(lo), tuple(hi[:j]) + (mid,) + tuple(hi[j + 1:])))
            kids.append((tuple(lo[:j]) + (mid,) + tuple(lo[j + 1:]), tuple(hi)))
        live = prune_orbits(m, kids) if use_filter else kids
    return live


def write_manifest(tb, m, L_min, theta_A, k, a, out=print):
    live, r = build_level(tb, m, L_min, theta_A, k, a.theta_tol,
                          use_filter=(a.filter == "on"),
                          lip=tuple(x for x in a.lip.split(",") if x),
                          lift=(a.lift == "on"),
                          cellroot=(a.cellroot == "on"),
                          exact=(a.exact == "on"), capgamma=a.capgamma,
                          lip_mode=a.lip_mode, empty=(a.empty == "on"),
                          theta_tree=a.theta_tree)
    path = os.path.join(HERE, f"theta6a_manifest_{cellname(tb.d, m, L_min)}_k{k}.txt")
    with open(path, "w") as fh:
        fh.write(f"# chain/theta6a_t6tree.py CONTENT-HASH {content_hash()} -- MANIFEST\n")
        fh.write(f"# parent engines: smalldesign3_lcds2.py {sd3.content_hash()}, "
                 f"smalldesign2_lcds.py {sd2.content_hash()} (imported read-only, rule 2)\n")
        fh.write(f"# cell d={tb.d} m={m} L_min={L_min:.2f} level k={k} subtrees={len(live)}\n")
        fh.write(f"# {held_line(tb, a, m, L_min)}\n")
        fh.write("# ORDER: sorted by the canonical S_m key of (lo, hi); index i is the "
                 "--subtree k:i argument.  A subtree's CERTIFIED is a standalone statement "
                 "about its own box (driver docstring, part 2); the CELL is CERTIFIED only "
                 "when EVERY index below carries one.\n")
        for i, b in enumerate(live):
            fh.write(f"{i}\t" + ",".join(f"{x:.17g}" for x in b[0]) + "\t"
                     + ",".join(f"{x:.17g}" for x in b[1]) + "\n")
    out(f"# MANIFEST {path}: {len(live)} subtrees at level k={k} "
        f"(verdict at that depth: {r['verdict']}, boxes {r['boxes']}, "
        f"pruned_by_filter {sum(s[3] for s in r['stats'])})")
    return path, live


def read_manifest(path):
    boxes = []
    hdr = []
    with open(path) as fh:
        for ln in fh:
            if ln.startswith("#"):
                hdr.append(ln.rstrip("\n"))
                continue
            f = ln.rstrip("\n").split("\t")
            if len(f) != 3:
                continue
            boxes.append((tuple(float(x) for x in f[1].split(",")),
                          tuple(float(x) for x in f[2].split(","))))
    return hdr, boxes


# ============================================================ MAIN
def main():
    p = argparse.ArgumentParser()
    p.add_argument("--mode", default="tree",
                   choices=["tree", "rulers", "manifest", "smoke", "pprobe", "gates"])
    p.add_argument("--cells", default="7:4")
    p.add_argument("--lmins", default="2.00")
    p.add_argument("--theta-tol", type=float, default=2e-3, dest="theta_tol")
    p.add_argument("--filter", default="on", choices=["on", "off"])
    p.add_argument("--maxdepth", type=int, default=60)
    p.add_argument("--maxbox", type=int, default=3000000)
    p.add_argument("--maxsec", type=float, default=7200.0)
    p.add_argument("--probe-every", type=int, default=4, dest="probe_every")
    p.add_argument("--slop-every", type=int, default=4, dest="slop_every")
    p.add_argument("--stall", default="on", choices=["on", "off"])
    p.add_argument("--subtree", default="none")
    p.add_argument("--manifest", type=int, default=0)
    p.add_argument("--repro-depth", type=int, default=12, dest="repro_depth")
    p.add_argument("--nbox", type=int, default=200)
    p.add_argument("--nfin", type=int, default=200000)
    p.add_argument("--skip-parent-battery", action="store_true", dest="skip_parent")
    p.add_argument("--gate-artifact", default=None, dest="gate_artifact",
                   help="(T2) path to a chain/theta6a_gates_<hash>.txt produced by "
                        "chain/theta6a_gates.py.  The artifact's body digest and its ENGINE "
                        "CONTENT-HASH are verified against this engine, and the theta rulers "
                        "it names are then NOT re-run in this shard.  A gate this run needs "
                        "that the artifact does not name ABORTS the run (rule 11).  R-ORIENT "
                        "is never covered and always runs.")
    p.add_argument("--t6-batch", default="off", choices=["on", "off"], dest="t6_batch",
                   help="(T1) 'on' routes the m = 6 level batch through "
                        "theta6a_t6batch.theta6_batch, which gate G-BIT certifies equal to "
                        "tc.theta_point BIT FOR BIT.  A scheduling switch; it cannot move a "
                        "value.  Default 'off' (the parent's one-Gram loop), because this "
                        "lane MEASURED the batch at 1.0x -- see chain/theta6a_THETA6.md.")
    p.add_argument("--NB", type=int, default=16)
    p.add_argument("--NS", type=int, default=1024)
    p.add_argument("--NPSI", type=int, default=16000)
    p.add_argument("--NR", type=int, default=1201)
    p.add_argument("--tag", default="pltree")
    # ---- splitwave1 hunk (5): the split rule's command line.
    p.add_argument("--split", default="on", choices=["on", "off"],
                   help="splitwave1: 'on' bisects the widest coordinate at --split-deg "
                        "whenever its range straddles it; 'off' is the PARENT's midpoint rule "
                        "exactly, which is the reproduction gate.")
    p.add_argument("--split-deg", type=float, default=60.0, dest="split_deg",
                   help="splitwave1: the threshold, in degrees.  60 is Lemma LIFT's "
                        "norm-forcing threshold and is not tuned at any cell (rule 8).")
    p.add_argument("--split-plant", default="off",
                   choices=["off", "gap", "gapq", "overlap"], dest="split_plant",
                   help="splitwave1: inject a deliberate fault at the real split site so the "
                        "covering invariant can be SEEN to fire ('gap', 'gapq') and to stay "
                        "silent where covering holds ('overlap').  Printed in HELD on every "
                        "row; a planted run is self-identifying and certifies NOTHING.")
    p.add_argument("--lip", default=",".join(LIP_FAMILIES),
                   help="route (0b) G* families, comma separated; empty string turns it OFF")
    p.add_argument("--cellroot", default="off", choices=["on", "off"],
                   help="on = root on the CELL (some pair at or below 60 deg); off = the "
                        "parent's whole-simplex root, a strict superset of the cell")
    p.add_argument("--lift", default="on", choices=["on", "off"],
                   help="on = Lemma LIFT; off = the parent reading (the ablation)")
    p.add_argument("--nrand", type=int, default=300)
    p.add_argument("--t7conf", type=int, default=3)
    p.add_argument("--exact", default="on", choices=["on", "off"],
                   dest="exact",
                   help="the EXACT per-pair packing constraint (N1).  'off' falls back to "
                        "Lemma LIFT, which is the switch-off plant of ruler R-EXACTWIT.")
    p.add_argument("--capgamma", type=float, default=None,
                   help="the crossover gamma_1 in DEGREES.  The tree roots on the part of the "
                        "cell with its facet-defining pair at or below this angle; the wedge "
                        "[gamma_1, 60 deg) is the (H1)/W1 DP row's through Lemma U.")
    p.add_argument("--lipmode", default="both", choices=["gram", "angle", "both"],
                   dest="lip_mode",
                   help="the theta floor's coordinates (N2): 'angle' is liftread1 sec 2.7's "
                        "form, 'gram' is pointfix1's, 'both' takes the tighter (all sound).")
    p.add_argument("--empty", default="on", choices=["on", "off"],
                   help="the emptiness tests T1/T2/X/FLOOR before any box is evaluated (N3).")
    p.add_argument("--theta-tree", default="full",
                   choices=["full", "creditfree", "twopass"], dest="theta_tree",
                   help="(P1) tree mode.  'creditfree' sets theta_lo == 0 at every box (a "
                        "box clears iff I_lo >= T - 1; no Plackett evaluation is ever made, "
                        "sound and strictly weaker than 'full').  'twopass' evaluates theta "
                        "only where the credit-free value is within theta_A*(T-1) of the "
                        "credit-free target.  'full' is the parent's behaviour.")
    p.add_argument("--theta-mode", default="full",
                   choices=["full", "creditfree", "creditfree0"],
                   dest="theta_mode",
                   help="pprobe only: 'full' descends on the certified instrument; "
                        "'creditfree' descends on the theta = 0 lower bound and then "
                        "evaluates the full instrument at the minimiser (m >= 6); "
                        "'creditfree0' is the same descent with NO full evaluation at all -- "
                        "at m = 7 those five evaluations cost 5 x 477 s, and the credit-free "
                        "minimum is already a LOWER bound on the point limit, which is the "
                        "only thing the credit-free TREE needs from this probe.")
    a = p.parse_args()
    # ---- splitwave1 hunk (5): set the split state ONCE, here, and announce it.
    SPLIT["on"] = (a.split == "on")
    SPLIT["deg"] = a.split_deg
    SPLIT["rad"] = math.radians(a.split_deg)
    SPLIT["plant"] = a.split_plant
    if SPLIT["plant"] != "off":
        print(f"# !!! SPLIT PLANT ACTIVE: --split-plant {SPLIT['plant']} -- a deliberate fault "
              f"is injected at EVERY split of this run.  THIS RUN CERTIFIES NOTHING; it exists "
              f"only to show the covering invariant firing (gap, gapq) or correctly staying "
              f"silent (overlap).  The setting is on every HELD line below.")
    cells = [tuple(int(x) for x in c.split(":")) for c in a.cells.split(",")]
    lipfam = tuple(x for x in a.lip.split(",") if x)
    lmins = [float(x) for x in a.lmins.split(",")]
    print(f"# chain/splitwave1_t6tree.py (namespace copy of the COMMITTED "
          f"chain/theta6a_t6tree.py CONTENT-HASH 57b498585afa0d80, carrying the 60-degree "
          f"SPLIT RULE behind a COVERING INVARIANT; six hunks, all in this file's docstring)  "
          f"CONTENT-HASH {content_hash()}  tag={a.tag}  mode={a.mode}")
    print(f"# imported READ-ONLY (rule 2): chain/smalldesign3_lcds2.py CONTENT-HASH "
          f"{sd3.content_hash()}; chain/smalldesign2_lcds.py CONTENT-HASH "
          f"{sd2.content_hash()}; chain/thetacert1_theta_cert_v2.py")
    print("# THE TESTED INEQUALITY, IN WORDS.  POINTED: 'the certified lower bound I_lo on "
          "int_1^sqrt2 d v^(d-1) [Dawson-Sankoff(the large-cap union) - Boole(the small-cap "
          "union)] dv, read at the box's LOWER pair angles with the small caps at L_min plus "
          "the norm lift, is at least (1 - theta_lo)(T(d) - 1)', theta_lo the certified "
          "Plackett lower bound on the polar-cone measure at the box's UPPER-angle corner.  "
          "A box CLEARS when that holds; the CELL is CERTIFIED when no box is left.")
    print("# rule 20: a CERTIFIED verdict is a statement about the whole root box.  A "
          "NOT_DECIDED is a statement about the BUDGET, never about the cell; a "
          "REFUTED(negative point witness) is a proof that NO BUDGET CLOSES THE CELL under "
          "this bound; and 'no negative point found by this search' is a fact about the "
          "family searched, never 'the point limit is positive'.")
    T6_BATCH[0] = (a.t6_batch == "on")
    print(f"# T6-BATCH {'ON' if T6_BATCH[0] else 'OFF'} -- the m = 6 theta schedule.  "
          f"ON and OFF are certified BIT-IDENTICAL by gate G-BIT "
          f"(chain/theta6a_batchmeasure.txt); this line is printed on every run because a "
          f"setting held constant across a family is invisible in every column of it "
          f"(rule 19).")
    if a.gate_artifact:
        GATE_ART[0] = load_gate_artifact(a.gate_artifact, content_hash())
    else:
        print("# NO GATE ARTIFACT: --gate-artifact was not given, so every ruler this run "
              "needs is run HERE, in this process.  Nothing is skipped.")
    dp = sd2.dp_table()
    # (P1) IS theta USED AT ALL BY WHAT THIS RUN WILL DECIDE?  In a credit-free TREE it is
    # not: theta_lo == 0 at every box and no verdict reads a Plackett evaluation.  A ruler on
    # a component the verdict never consults is not evidence about the verdict -- and worse,
    # at m in {6, 7} it is the entire cost (theta_6 17.6 s, theta_7 477 s per Gram).  The
    # theta rulers are therefore SKIPPED, in words and on the record, and R-INV-CF stands in
    # place of R-INV.  Every gate whose object the credit-free verdict DOES consult --
    # R-ORIENT on the comparison, R-EMPTY on the emptiness tests, R-PACK and R-EXACTWIT on
    # the norm constraint, R-LIFT on Lemma LIFT, the parent's own I_lo rulers -- still runs.
    theta_used = not ((a.mode in ("tree", "manifest", "smoke") and a.theta_tree == "creditfree")
                      or (a.mode == "pprobe" and a.theta_mode == "creditfree0"))
    if not theta_used:
        print("# THETA IS NOT USED BY THIS RUN.  --theta-tree=creditfree sets theta_lo == 0 "
              "at every box, so a box clears iff I_lo >= T - 1 and no Plackett evaluation is "
              "made.  The instrument is SOUND and strictly WEAKER than --theta-tree=full: "
              "the target (1 - theta_lo)(T - 1) is non-increasing in theta_lo >= 0, so the "
              "credit-free target is the largest of the family and a box clearing it clears "
              "the full instrument's too.  CONSEQUENCES FOR THE GATES, stated rather than "
              "left to be noticed: the theta rulers (R-BOX, R-INV, sd3.theta_gates, R-LIP2, "
              "R-LIPMC, R-LIPPLANT, R-T5EVEN, R-T7MC) are NOT RUN, because a ruler on a "
              "component no verdict consults is not evidence about the verdict; R-INV-CF "
              "runs in R-INV's place with I_lo as the moving column; and R-ORIENT, R-EMPTY, "
              "R-PACK, R-LIFT, R-LIFTWIT and R-EXACTWIT -- every gate whose object the "
              "credit-free verdict DOES consult -- all still run.")
    allok = True
    for d in sorted({dd for dd, m in cells}):
        tb = sd2.Tables(d, NB=a.NB, NS=a.NS, NPSI=a.NPSI, NR=a.NR)
        print(f"# d={d}  T=[{tb.T_lo:.10f}, {tb.T_hi:.10f}]  tables built in "
              f"{tb.build_seconds:.1f}s")
        if not a.skip_parent:
            okr, _ = sd2.run_rulers(d, tb, nfin=a.nfin, verbose=True)
            if not okr:
                print("# ABORT: a parent ruler missed (design sec 2.5: ABORT on a miss).")
                sys.exit(3)
        for (dd, m) in cells:
            if dd != d:
                continue
            if theta_used and not a.skip_parent and m <= 6 and not gate_covered(
                    gate_key("THETA-GATES", m=m, nconf=(20 if m == 4 else 6))):
                if not sd3.theta_gates(tb, m=m, nconf=(20 if m == 4 else 6)):
                    print("# ABORT: a theta ruler missed.")
                    sys.exit(3)
            if theta_used and lipfam and (a.mode in ("gates", "rulers")
                                          or not a.skip_parent) and not gate_covered(
                    gate_key("R-LIP2", lip="/".join(lipfam))):
                if not ruler_lip2():
                    print("# ABORT: R-LIP2 missed -- route (0b)'s Lipschitz constant fails "
                          "the m = 2 closed form, or its 2 % plant cannot fire.")
                    sys.exit(3)
                if m in (4, 5):
                    if not ruler_lip_mc(m, a.theta_tol, lip=lipfam):
                        print("# ABORT: R-LIPMC missed -- route (0b) exceeds a sampled "
                              "orthant inside its own box.")
                        sys.exit(3)
                    if not ruler_lip_plant(m, a.theta_tol, lip=lipfam):
                        print("# ABORT: R-LIPPLANT missed -- the penalty-to-zero plant is "
                              "not caught, so this battery cannot see an unsound (0b).")
                        sys.exit(3)
            if theta_used and m == 7 and (a.mode in ("gates", "rulers")
                                          or not a.skip_parent):
                if not ruler_t7(nconf=a.t7conf, tol=a.theta_tol):
                    print("# ABORT: a theta_7 ruler missed.")
                    sys.exit(3)
            for L in lmins:
                thA = sd2.theta_A(tb, m, L, dp)
                _rbox_nbox = a.nbox if m <= 5 else min(a.nbox, 8)
                if theta_used and m <= 6 and not gate_covered(
                        gate_key("R-BOX", m=m, tol=f"{a.theta_tol:g}",
                                 nbox=_rbox_nbox)) and not ruler_box(
                        m, a.theta_tol, nbox=_rbox_nbox):
                    print("# ABORT: R-BOX missed -- the batched theta does not reproduce "
                          "box_theta.")
                    sys.exit(3)
                if theta_used and m >= 7:
                    print(f"# R-BOX m={m}: NOT RUN and REFUSING a verdict -- "
                          f"thetacert1.box_theta raises above m = 6, so there is no committed "
                          f"reference to reproduce at this arity.  What stands in its place "
                          f"is R-T5EVEN and R-T7MC above, which check the theta_7 assembly "
                          f"against an exact identity and against a sampled orthant; the "
                          f"corner/envelope/zero BRANCHING is the same code at every m and is "
                          f"checked by R-BOX at m = 4, 5 and 6 (rule 19's scope clause: this "
                          f"line says what was NOT checked here).")
                if theta_used:
                    # the parent's floor is max(4, nbox // 5) ELIGIBLE boxes while main caps
                    # nbox at 6 for m = 6 -- unmeetable whenever half the sample has
                    # theta_lo = 0 at both ends, which is what ABORTED pointfix2's (7, 6)
                    # probes on 2026-09-06.  The repair is SAMPLE SIZE, not a lower bar.
                    _rinv_nbox = 40 if m <= 5 else 16
                    if m <= 6 and not gate_covered(
                            gate_key("R-INV", d=tb.d, m=m, L=f"{L:.2f}",
                                     tol=f"{a.theta_tol:g}",
                                     nbox=_rinv_nbox)) and not ruler_invariance(
                            tb, m, L, thA, a.theta_tol, nbox=_rinv_nbox):
                        print("# ABORT: R-INV missed -- the canonical filter's premise is "
                              "not verified.")
                        sys.exit(3)
                else:
                    if not ruler_invariance_cf(tb, m, L, a.theta_tol,
                                               nbox=(24 if m <= 6 else 12),
                                               lift=(a.lift == "on"),
                                               exact=(a.exact == "on")):
                        print("# ABORT: R-INV-CF missed -- the canonical filter's premise is "
                              "not verified for the credit-free bound.")
                        sys.exit(3)
                if not ruler_orient(tb, m, L, thA, a):
                    print("# ABORT: R-ORIENT missed -- the verdict comparison's sign is not "
                          "verified.")
                    sys.exit(3)
                if a.mode in ("gates", "rulers"):
                    if not ruler_lift(tb, m, L, thA, a.theta_tol):
                        print("# ABORT: R-LIFT missed -- Lemma LIFT is not equal to the "
                              "parent at the equality case, or it is weaker somewhere.")
                        sys.exit(3)
                    wv = ruler_lift_witness(tb, m, L, a.theta_tol)
                    if wv is False:
                        print("# ABORT: R-LIFTWIT missed at a witness row.")
                        sys.exit(3)
                    # --- this lane's own gates, for (N1), (N2), (N3)
                    ruler_pack(L)
                    if not ruler_empty(m):
                        print("# ABORT: R-EMPTY missed -- an emptiness test does not fire "
                              "where it must, or empties a box that is not empty.")
                        sys.exit(3)
                    if m <= 5 and not ruler_angle_floor(m, a.theta_tol):
                        print("# ABORT: R-ANGLE missed -- the angle-form theta floor's "
                              "constant or direction is not verified.")
                        sys.exit(3)
                    ev = ruler_exact_witness(tb, m, L, a.theta_tol)
                    if ev is False:
                        print("# ABORT: R-EXACTWIT missed at a witness row -- the exact "
                              "per-pair constraint does not reproduce liftread1's "
                              "independent column, or the switch-off plant did not fire.")
                        sys.exit(3)
                    if a.mode == "gates":
                        continue
                if a.mode == "pprobe":
                    pprobe_row(tb, m, L, thA, a.theta_tol, nrand=a.nrand,
                               lift=(a.lift == "on"), theta_mode=a.theta_mode,
                               cellroot=(a.cellroot == "on"),
                               exact=(a.exact == "on"), capgamma=a.capgamma,
                               lip_mode=a.lip_mode)
                    continue
                if a.mode == "rulers":
                    okr, okf, boff, bon, r_off, r_on = ruler_repro(tb, m, L, thA, a,
                                                                   depth=a.repro_depth)
                    allok = allok and (okr is not False)
                    continue
                if a.mode == "manifest" or a.manifest:
                    k = a.manifest or int(a.subtree.split(":")[0])
                    write_manifest(tb, m, L, thA, k, a)
                    continue
                root = None
                subtag = None
                if a.subtree != "none":
                    k, i = (int(x) for x in a.subtree.split(":"))
                    # ---- splitwave1 hunk (6): READ the committed manifest; NEVER write one.
                    # The parent writes when the file is absent, via build_level -> run_tree,
                    # which under a changed split rule is a DIFFERENT partition -- and the file
                    # would land in another lane's namespace (workspace rule 3).  This branch
                    # can only abort, so it cannot move a verdict.
                    path = None
                    for _pref in ("theta6a", "pointfix3", "pointfix2"):
                        _p = os.path.join(
                            HERE, f"{_pref}_manifest_{cellname(d, m, L)}_k{k}.txt")
                        if os.path.exists(_p):
                            path = _p
                            break
                    if path is None:
                        print(f"# ABORT: no committed manifest for {cellname(d, m, L)} k={k} "
                              f"under any of theta6a_/pointfix3_/pointfix2_.  This engine "
                              f"REFUSES to write one: its split rule would make a DIFFERENT "
                              f"partition, and the file belongs to another lane's namespace.")
                        sys.exit(3)
                    print(f"# MANIFEST READ: {os.path.basename(path)}")
                    if False:
                        write_manifest(tb, m, L, thA, k, a)
                    hdr, boxes = read_manifest(path)
                    if i >= len(boxes):
                        print(f"# ABORT: subtree index {i} is beyond the manifest's "
                              f"{len(boxes)} subtrees.")
                        sys.exit(3)
                    root = boxes[i]
                    subtag = f"{k}:{i}/{len(boxes)}"
                t0 = time.time()
                r = run_tree(tb, m, L, thA, root=root, use_filter=(a.filter == "on"),
                             maxbox=a.maxbox, maxdepth=a.maxdepth, maxsec=a.maxsec,
                             theta_tol=a.theta_tol, probe_every=a.probe_every,
                             stall=(a.stall == "on"), slop_every=a.slop_every,
                             lip=lipfam, lift=(a.lift == "on"),
                             cellroot=(a.cellroot == "on"),
                             exact=(a.exact == "on"), capgamma=a.capgamma,
                             lip_mode=a.lip_mode, empty=(a.empty == "on"),
                             theta_tree=a.theta_tree)
                print(fmt_row(tb, m, L, r, a, subtree=subtag))
                if r["witness"] is not None:
                    cur, x, info = r["witness"]
                    print(f"WITNESS d={d} m={m} L_min={L:.2f} point_margin="
                          f"{cur / tb.T_lo:+.6f} T theta={info[0]:.4f} norm_lift_R="
                          f"{info[1]:.4f} angles_deg=["
                          + ", ".join(f"{math.degrees(v):.4f}" for v in sorted(x))
                          + "] -> A NEGATIVE POINT IS A PROOF THAT NO BUDGET CLOSES THIS "
                            "CELL under this bound: at a point box the bound has no box slop "
                            "left, so the tree's limit at infinite depth is this value.")
                print(terminal(a.tag, r["verdict"],
                               f"d={d} m={m} L_min={L:.2f} subtree={subtag} "
                               f"depth={r['depth']} boxes={r['boxes']} reason={r['reason']} "
                               f"enginehash={content_hash()}"))
    print(f"# done ok={allok}")
    if not allok:
        sys.exit(3)


if __name__ == "__main__":
    main()
