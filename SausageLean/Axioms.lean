import SausageLean.Analytic
import SausageLean.Assembly
import SausageLean.Basic
import SausageLean.Caps
import SausageLean.Capsule
import SausageLean.Cells
import SausageLean.Circle
import SausageLean.Claimants
import SausageLean.CollinearMargins
import SausageLean.ConeVolume
import SausageLean.DeepHull
import SausageLean.EndCell
import SausageLean.FW
import SausageLean.FarRay
import SausageLean.Floors
import SausageLean.GeodesicPolar
import SausageLean.HighArity
import SausageLean.Kernel
import SausageLean.KeyProp
import SausageLean.Levy
import SausageLean.LevyDefs
import SausageLean.LocalInequality
import SausageLean.NearFar
import SausageLean.NearPart
import SausageLean.PairClosed
import SausageLean.PairKernel
import SausageLean.Peel
import SausageLean.PlanePolar
import SausageLean.Polar
import SausageLean.SpherePolar
import SausageLean.Statement
import SausageLean.Vertex
import SausageLean.AllD.Constants
import SausageLean.AllD.DPDefs
import SausageLean.AllD.DPSmall
import SausageLean.AllD.DPSmallFloor
import SausageLean.AllD.Dispatch
import SausageLean.AllD.FWCert
import SausageLean.AllD.FWCertCore
import SausageLean.AllD.FWCertSound
import SausageLean.AllD.FWCheck
import SausageLean.AllD.FWCheckCore
import SausageLean.AllD.FWDefs
import SausageLean.AllD.FWLarge
import SausageLean.AllD.FWOnly
import SausageLean.AllD.PairAcuteClosed
import SausageLean.AllD.PhiCertK
import SausageLean.AllD.PhiLeft
import SausageLean.AllD.PhiRChecks
import SausageLean.AllD.PhiRight
import SausageLean.AllD.Psi
import SausageLean.AllD.PsiHigh
import SausageLean.AllD.PsiLow
import SausageLean.AllD.Statements

/-!
# Axiom audit

One `#guard_msgs`-checked `#print axioms` per theorem this blueprint claims PROVED (no `sorryAx`,
no `Lean.ofReduceBool`, no project axiom): the brief's bar is kernel-only, Mathlib's three axioms.
A theorem whose proof still rests on a `sorry` anywhere below it prints `sorryAx` and is NOT
listed here; closing a `sorry` means regenerating this file with
`bash lean/tools/check_axioms.sh --write`, which is how it was produced. GENERATED FILE: regenerate,
do not edit by hand.
-/

/-- info: 'Sausage.kappa_mul_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kappa_mul_add_two_le

/-- info: 'Sausage.K_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_succ_le

/-- info: 'Sausage.K_mul_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_mul_succ

/-- info: 'Sausage.K_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_antitone

/-- info: 'Sausage.kappa_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kappa_two

/-- info: 'Sausage.kappa_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kappa_three

/-- info: 'Sausage.K_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_two

/-- info: 'Sausage.K_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_three

/-- info: 'Sausage.K_le_four_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_le_four_thirds

/-- info: 'Sausage.K_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_lt_two

/-- info: 'Sausage.one_lt_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.one_lt_T

/-- info: 'Sausage.one_lt_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.one_lt_tau

/-- info: 'Sausage.T_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.T_sq_le

/-- info: 'Sausage.T_lt_sqrt_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.T_lt_sqrt_two_pow

/-- info: 'Sausage.tau_lt_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.tau_lt_sqrt_two

/-- info: 'Sausage.T_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.T_succ_le

/-- info: 'Sausage.T_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.T_eight

/-- info: 'Sausage.T_le_four_thirds_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.T_le_four_thirds_pow

/-- info: 'Sausage.gamma2Closed_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gamma2Closed_nonneg

/-- info: 'Sausage.gamma2Closed_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gamma2Closed_pos

/-- info: 'Sausage.gamma2Closed_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gamma2Closed_pi

/-- info: 'Sausage.collinear_of_numClaimants_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.collinear_of_numClaimants_le_one

/-- info: 'Sausage.collinear_of_nearArity_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.collinear_of_nearArity_le_one

/-- info: 'Sausage.hDepth_lt_of_theta_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.hDepth_lt_of_theta_pos

/-- info: 'Sausage.numClaimants_eq_nearArity_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.numClaimants_eq_nearArity_add

/-- info: 'Sausage.exists_theta_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.exists_theta_pos

/-- info: 'Sausage.mu_nonneg_of_not_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_nonneg_of_not_collinear

/-- info: 'Sausage.vertex_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.vertex_rigid

/-- info: 'Sausage.sausage_inequality_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sausage_inequality_aux

/-- info: 'Sausage.sausage_equality_iff_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sausage_equality_iff_aux

/-- info: 'Sausage.kappa_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kappa_pos

/-- info: 'Sausage.kappa_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kappa_zero

/-- info: 'Sausage.volume_closedBall_eq_kappa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_closedBall_eq_kappa

/-- info: 'Sausage.K_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_pos

/-- info: 'Sausage.T_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.T_pos

/-- info: 'Sausage.K_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_le_two

/-- info: 'Sausage.tau_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.tau_pos

/-- info: 'Sausage.kappa_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kappa_add_two

/-- info: 'Sausage.kappa_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kappa_one

/-- info: 'Sausage.K_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_five

/-- info: 'Sausage.T_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.T_five

/-- info: 'Sausage.tau_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.tau_pow

/-- info: 'Sausage.tau_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.tau_sub_one_le

/-- info: 'Sausage.two_div_sqrt_three_sub_one_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.two_div_sqrt_three_sub_one_gt

/-- info: 'Sausage.isCompact_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isCompact_convexHull

/-- info: 'Sausage.hullBody_eq_cthickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.hullBody_eq_cthickening

/-- info: 'Sausage.isCompact_hullBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isCompact_hullBody

/-- info: 'Sausage.convex_hullBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.convex_hullBody

/-- info: 'Sausage.mem_hullBody_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_hullBody_iff

/-- info: 'Sausage.volume_hullBody_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_hullBody_lt_top

/-- info: 'Sausage.volume_hullBody_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_hullBody_singleton

/-- info: 'Sausage.aux_caps_lintegral_fun_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_caps_lintegral_fun_norm

/-- info: 'Sausage.omega_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_cap

/-- info: 'Sausage.capMeasure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capMeasure_zero

/-- info: 'Sausage.capMeasure_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capMeasure_pi

/-- info: 'Sausage.capMeasure_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capMeasure_mono

/-- info: 'Sausage.isClosed_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isClosed_cap

/-- info: 'Sausage.aux_zeta_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_zeta_le_iff

/-- info: 'Sausage.aux_zeta_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_zeta_mono

/-- info: 'Sausage.aux_zeta_le_iff_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_zeta_le_iff_counterexample

/-- info: 'Sausage.aux_zeta_mono_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_zeta_mono_counterexample

/-- info: 'Sausage.sublevel_alphaE_eq_biUnion_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sublevel_alphaE_eq_biUnion_cap

/-- info: 'Sausage.alphaE_le_alphaE_add_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.alphaE_le_alphaE_add_angle

/-- info: 'Sausage.isClosed_sublevel_alphaE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isClosed_sublevel_alphaE

/-- info: 'Sausage.thetaCode_add_G_half_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_add_G_half_pi

/-- info: 'Sausage.zeta_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.zeta_le_iff

/-- info: 'Sausage.zeta_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.zeta_mono

/-- info: 'Sausage.thetaCode_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_anti

/-- info: 'Sausage.G_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.G_mono

/-- info: 'Sausage.G_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.G_pi

/-- info: 'Sausage.volume_segment_add_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_segment_add_closedBall

/-- info: 'Sausage.convexHull_eq_segment_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.convexHull_eq_segment_of_collinear

/-- info: 'Sausage.volume_hullBody_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_hullBody_of_collinear

/-- info: 'Sausage.two_mul_card_sub_one_le_diam_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.two_mul_card_sub_one_le_diam_of_collinear

/-- info: 'Sausage.diam_eq_iff_isSausage_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.diam_eq_iff_isSausage_of_collinear

/-- info: 'Sausage.isSausage_collinear_diam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isSausage_collinear_diam

/-- info: 'Sausage.volume_hullBody_of_isSausage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_hullBody_of_isSausage

/-- info: 'Sausage.sausage_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sausage_of_collinear

/-- info: 'Sausage.normalCone_eq_of_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.normalCone_eq_of_generators

/-- info: 'Sausage.mem_voronoiCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_voronoiCell_iff

/-- info: 'Sausage.convex_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.convex_voronoiCell

/-- info: 'Sausage.isClosed_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isClosed_voronoiCell

/-- info: 'Sausage.mem_voronoiCell_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_voronoiCell_self

/-- info: 'Sausage.convex_cellPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.convex_cellPiece

/-- info: 'Sausage.isCompact_cellPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isCompact_cellPiece

/-- info: 'Sausage.mem_cellPiece_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_cellPiece_self

/-- info: 'Sausage.closedBall_subset_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.closedBall_subset_voronoiCell

/-- info: 'Sausage.closedBall_subset_cellPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.closedBall_subset_cellPiece

/-- info: 'Sausage.omega_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_univ

/-- info: 'Sausage.omega_isFiniteMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_isFiniteMeasure

/-- info: 'Sausage.omega_map_linearIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_map_linearIsometryEquiv

/-- info: 'Sausage.omega_hyperplane_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_hyperplane_null

/-- info: 'Sausage.omega_pos_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_pos_of_isOpen

/-- info: 'Sausage.volume_voronoiCell_inter_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_voronoiCell_inter_null

/-- info: 'Sausage.iUnion_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.iUnion_voronoiCell

/-- info: 'Sausage.sum_volume_cellPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sum_volume_cellPiece

/-- info: 'Sausage.omega_normalCone_inter_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_normalCone_inter_null

/-- info: 'Sausage.exists_mem_normalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.exists_mem_normalCone

/-- info: 'Sausage.sum_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sum_theta

/-- info: 'Sausage.cell_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.cell_identity

/-- info: 'Sausage.sausage_inequality_of_mu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sausage_inequality_of_mu_nonneg

/-- info: 'Sausage.equality_iff_mu_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.equality_iff_mu_eq_zero

/-- info: 'Sausage.mem_plane2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_plane2_iff

/-- info: 'Sausage.finrank_plane2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.finrank_plane2

/-- info: 'Sausage.inner_starProjection_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.inner_starProjection_left

/-- info: 'Sausage.norm_cos_smul_add_sin_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.norm_cos_smul_add_sin_smul

/-- info: 'Sausage.coe_circlePt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.coe_circlePt

/-- info: 'Sausage.continuous_circlePt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.continuous_circlePt

/-- info: 'Sausage.integral_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_circle

/-- info: 'Sausage.norm_dir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.norm_dir

/-- info: 'Sausage.claimants_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.claimants_subset

/-- info: 'Sausage.nearClaimants_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearClaimants_subset

/-- info: 'Sausage.farClaimants_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.farClaimants_subset

/-- info: 'Sausage.nearClaimants_disjUnion_farClaimants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearClaimants_disjUnion_farClaimants

/-- info: 'Sausage.nearCode_subset_claimantDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearCode_subset_claimantDirs

/-- info: 'Sausage.norm_claimantDirs_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.norm_claimantDirs_eq_one

/-- info: 'Sausage.norm_claimantDirs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.norm_claimantDirs_le_one

/-- info: 'Sausage.two_le_Lmin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.two_le_Lmin

/-- info: 'Sausage.voronoiCell_eq_claimants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.voronoiCell_eq_claimants

/-- info: 'Sausage.numClaimants_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.numClaimants_eq_zero_iff

/-- info: 'Sausage.collinear_ray_of_numClaimants_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.collinear_ray_of_numClaimants_eq_one

/-- info: 'Sausage.normalCone_eq_claimants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.normalCone_eq_claimants

/-- info: 'Sausage.theta_eq_thetaCode_claimantDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.theta_eq_thetaCode_claimantDirs

/-- info: 'Sausage.theta_le_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.theta_le_half

/-- info: 'Sausage.theta_eq_half_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.theta_eq_half_iff

/-- info: 'Sausage.recCone_voronoiCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.recCone_voronoiCell

/-- info: 'Sausage.isBounded_voronoiCell_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isBounded_voronoiCell_iff

/-- info: 'Sausage.theta_eq_zero_iff_claimants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.theta_eq_zero_iff_claimants

/-- info: 'Sausage.theta_eq_zero_iff_centres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.theta_eq_zero_iff_centres

/-- info: 'Sausage.near_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.near_separation

/-- info: 'Sausage.near_separation_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.near_separation_strict

/-- info: 'Sausage.isFacetClaimant_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isFacetClaimant_of_near

/-- info: 'Sausage.nearClaimants_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearClaimants_eq

/-- info: 'Sausage.circumradius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.circumradius_bound

/-- info: 'Sausage.sub_mem_claimantSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sub_mem_claimantSpan

/-- info: 'Sausage.voronoiCell_add_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.voronoiCell_add_orthogonal

/-- info: 'Sausage.mem_cellPiece_add_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_cellPiece_add_orthogonal

/-- info: 'Sausage.mu_eq_of_collinear_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_eq_of_collinear_interior

/-- info: 'Sausage.mu_eq_of_collinear_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_eq_of_collinear_end

/-- info: 'Sausage.collinear_margins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.collinear_margins

/-- info: 'Sausage.mu_nonneg_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_nonneg_of_collinear

/-- info: 'Sausage.forall_mu_eq_zero_iff_isSausage_of_collinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.forall_mu_eq_zero_iff_isSausage_of_collinear

/-- info: 'Sausage.ne_zero_of_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.ne_zero_of_norm_eq_one

/-- info: 'Sausage.measurePreserving_splitEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurePreserving_splitEquiv

/-- info: 'Sausage.finrank_orthogonal_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.finrank_orthogonal_singleton

/-- info: 'Sausage.coneSet_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.coneSet_mono

/-- info: 'Sausage.measurableSet_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurableSet_coneSet

/-- info: 'Sausage.volume_coneSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_coneSet

/-- info: 'Sausage.measurableSet_starSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurableSet_starSet

/-- info: 'Sausage.mem_starSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_starSet_iff

/-- info: 'Sausage.volume_starSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_starSet

/-- info: 'Sausage.nearfar_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearfar_split

/-- info: 'Sausage.near_part_nonneg_of_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.near_part_nonneg_of_eight

/-- info: 'Sausage.near_part_nonneg_six_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.near_part_nonneg_six_seven

/-- info: 'Sausage.near_part_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.near_part_nonneg

/-- info: 'Sausage.isBounded_of_deepHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.isBounded_of_deepHull

/-- info: 'Sausage.deephull_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.deephull_nonneg

/-- info: 'Sausage.K_eq_integral_sin_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.K_eq_integral_sin_pow

/-- info: 'Sausage.alphaE_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.alphaE_singleton

/-- info: 'Sausage.thetaCode_singleton_eq_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_singleton_eq_half

/-- info: 'Sausage.wRad_two_eq_sec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wRad_two_eq_sec

/-- info: 'Sausage.wRad_two_eq_csc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wRad_two_eq_csc

/-- info: 'Sausage.integral_wRad_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_wRad_two_pow

/-- info: 'Sausage.Mnear_singleton_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mnear_singleton_two

/-- info: 'Sausage.Mnear_singleton_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mnear_singleton_nonneg

/-- info: 'Sausage.half_pi_le_alphaE_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.half_pi_le_alphaE_iff_forall

/-- info: 'Sausage.thetaCode_pair_eq_zero_of_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_pair_eq_zero_of_antipodal

/-- info: 'Sausage.Psi1_half_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Psi1_half_pi

/-- info: 'Sausage.Mcap_eq_integral_capIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mcap_eq_integral_capIntegrand

/-- info: 'Sausage.measurable_capIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_capIntegrand

/-- info: 'Sausage.abs_capIntegrand_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.abs_capIntegrand_le

/-- info: 'Sausage.alphaE_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.alphaE_insert

/-- info: 'Sausage.maxCos_insert_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.maxCos_insert_pos_iff

/-- info: 'Sausage.half_pi_le_alphaE_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.half_pi_le_alphaE_iff

/-- info: 'Sausage.wallRad_insert_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wallRad_insert_far

/-- info: 'Sausage.wallRad_eq_sqrt_two_of_half_pi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wallRad_eq_sqrt_two_of_half_pi_le

/-- info: 'Sausage.secCap_le_wallRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.secCap_le_wallRad

/-- info: 'Sausage.routeRad_insert_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.routeRad_insert_far

/-- info: 'Sausage.cscCap_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.cscCap_antitoneOn

/-- info: 'Sausage.fcap_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.fcap_antitoneOn

/-- info: 'Sausage.fcap_pos_of_le_pi_div_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.fcap_pos_of_le_pi_div_four

/-- info: 'Sausage.fcap_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.fcap_strictAntiOn

/-- info: 'Sausage.hRad_eq_min_secCap_cscCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.hRad_eq_min_secCap_cscCap

/-- info: 'Sausage.gcap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gcap_nonneg

/-- info: 'Sausage.gcap_mono_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gcap_mono_p

/-- info: 'Sausage.min_pow_sub_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.min_pow_sub_mono

/-- info: 'Sausage.aux_ray_continuous_rayAngle_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_ray_continuous_rayAngle_counterexample

/-- info: 'Sausage.continuous_rayAngle_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.continuous_rayAngle_of_unit

/-- info: 'Sausage.continuous_rayAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.continuous_rayAngle

/-- info: 'Sausage.rayAngle_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rayAngle_le_add

/-- info: 'Sausage.measurableSet_rayCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurableSet_rayCut

/-- info: 'Sausage.rayCut_ordConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rayCut_ordConnected

/-- info: 'Sausage.csInf_mem_rayCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.csInf_mem_rayCut

/-- info: 'Sausage.rayDelta_eq_zero_of_half_pi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rayDelta_eq_zero_of_half_pi_le

/-- info: 'Sausage.rayDelta_eq_fcap_of_mem_rayCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rayDelta_eq_fcap_of_mem_rayCut

/-- info: 'Sausage.rayDelta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rayDelta_nonneg

/-- info: 'Sausage.gcap_le_rayDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gcap_le_rayDelta

/-- info: 'Sausage.measurable_rayDelta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_rayDelta

/-- info: 'Sausage.abs_rayDelta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.abs_rayDelta_le

/-- info: 'Sausage.capsule_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capsule_floor

/-- info: 'Sausage.radial_cellPiece_ge_capsule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.radial_cellPiece_ge_capsule

/-- info: 'Sausage.closedBall_subset_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.closedBall_subset_convexHull

/-- info: 'Sausage.inscribed_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.inscribed_floor

/-- info: 'Sausage.mem_bisector_iff_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_bisector_iff_wall

/-- info: 'Sausage.wall_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wall_floor

/-- info: 'Sausage.wall_floor_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wall_floor_near

/-- info: 'Sausage.rho_eq_one_of_maxCos_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rho_eq_one_of_maxCos_nonpos

/-- info: 'Sausage.union_route_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.union_route_floor

/-- info: 'Sausage.mu_frame_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_frame_le

/-- info: 'Sausage.mu_frameOf_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_frameOf_mono

/-- info: 'Sausage.zeta_nearCode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.zeta_nearCode_le

/-- info: 'Sausage.thetaCode_nearCode_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_nearCode_pos

/-- info: 'Sausage.zetaCell_lt_zetaK_of_hDepth_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.zetaCell_lt_zetaK_of_hDepth_lt

/-- info: 'Sausage.zetaK_lt_tHole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.zetaK_lt_tHole

/-- info: 'Sausage.hole_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.hole_chain

/-- info: 'Sausage.zetaCell_nonpos_of_not_isBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.zetaCell_nonpos_of_not_isBounded

/-- info: 'Sausage.aux_card_le_two_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_card_le_two_counterexample

/-- info: 'Sausage.aux_card_eq_one_or_ray_of_nearArity_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_card_eq_one_or_ray_of_nearArity_le_one

/-- info: 'Sausage.card_eq_one_or_ray_of_nearArity_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.card_eq_one_or_ray_of_nearArity_le_one

/-- info: 'Sausage.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.split

/-- info: 'Sausage.rung_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rung_disjoint

/-- info: 'Sausage.angle_le_angle_iff_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.angle_le_angle_iff_inner

/-- info: 'Sausage.mem_sphVoronoi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_sphVoronoi_iff

/-- info: 'Sausage.measurableSet_sphVoronoiS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurableSet_sphVoronoiS

/-- info: 'Sausage.Omega_eq_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Omega_eq_section

/-- info: 'Sausage.measurable_Omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_Omega

/-- info: 'Sausage.Omega_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Omega_nonneg

/-- info: 'Sausage.Omega_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Omega_le_one

/-- info: 'Sausage.sublevel_alphaE_eq_biUnion_voronoi_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sublevel_alphaE_eq_biUnion_voronoi_cap

/-- info: 'Sausage.omega_sphVoronoiS_inter_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_sphVoronoiS_inter_null

/-- info: 'Sausage.G_eq_sum_voronoi_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.G_eq_sum_voronoi_cap

/-- info: 'Sausage.measureReal_voronoi_cap_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measureReal_voronoi_cap_eq_integral

/-- info: 'Sausage.Omega_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Omega_antitoneOn

/-- info: 'Sausage.exists_mem_orthogonal_of_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.exists_mem_orthogonal_of_angle

/-- info: 'Sausage.removed_set_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.removed_set_eq

/-- info: 'Sausage.aux_fw_removed_set_eq_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_fw_removed_set_eq_counterexample

/-- info: 'Sausage.omegaOf_preimage_linearIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omegaOf_preimage_linearIsometryEquiv

/-- info: 'Sausage.omegaOf_cap_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omegaOf_cap_orthogonal

/-- info: 'Sausage.measureReal_removed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measureReal_removed_le

/-- info: 'Sausage.cap_subset_sphVoronoiS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.cap_subset_sphVoronoiS

/-- info: 'Sausage.capMeasure_arccos_tan_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capMeasure_arccos_tan_anti

/-- info: 'Sausage.aux_fw_density_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_fw_density_counterexample

/-- info: 'Sausage.fw_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.fw_density

/-- info: 'Sausage.fw_cap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.fw_cap_bound

/-- info: 'Sausage.aux_fw_floor_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_fw_floor_counterexample

/-- info: 'Sausage.fw_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.fw_floor

/-- info: 'Sausage.omega_eq_omegaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_eq_omegaOf

/-- info: 'Sausage.omegaOf_isFiniteMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omegaOf_isFiniteMeasure

/-- info: 'Sausage.omegaOf_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omegaOf_univ

/-- info: 'Sausage.omegaOf_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omegaOf_isProbabilityMeasure

/-- info: 'Sausage.lintegral_omegaOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.lintegral_omegaOf

/-- info: 'Sausage.lintegral_eq_lintegral_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.lintegral_eq_lintegral_toSphere

/-- info: 'Sausage.splitEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.splitEquiv_apply

/-- info: 'Sausage.exists_map_splitEquiv_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.exists_map_splitEquiv_eq_smul

/-- info: 'Sausage.lintegral_halfplane_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.lintegral_halfplane_polar

/-- info: 'Sausage.inner_geod_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.inner_geod_left

/-- info: 'Sausage.inner_geod_geod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.inner_geod_geod

/-- info: 'Sausage.norm_geod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.norm_geod

/-- info: 'Sausage.angle_geod_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.angle_geod_left

/-- info: 'Sausage.angle_geod_geod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.angle_geod_geod

/-- info: 'Sausage.continuous_geod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.continuous_geod

/-- info: 'Sausage.inner_orthogonal_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.inner_orthogonal_singleton

/-- info: 'Sausage.norm_geod_of_mem_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.norm_geod_of_mem_sphere

/-- info: 'Sausage.coe_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.coe_geodPolar

/-- info: 'Sausage.continuous_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.continuous_geodPolar

/-- info: 'Sausage.measurable_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_geodPolar

/-- info: 'Sausage.angleLaw_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.angleLaw_univ

/-- info: 'Sausage.angleLaw_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.angleLaw_isProbabilityMeasure

/-- info: 'Sausage.lintegral_angleLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.lintegral_angleLaw

/-- info: 'Sausage.measurable_sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_sphereProj

/-- info: 'Sausage.sphereProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sphereProj_smul

/-- info: 'Sausage.coe_sphereProj_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.coe_sphereProj_of_ne_zero

/-- info: 'Sausage.coe_sphereProj_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.coe_sphereProj_zero

/-- info: 'Sausage.smul_sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.smul_sphereProj

/-- info: 'Sausage.lintegral_omega_eq_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.lintegral_omega_eq_geodPolar

/-- info: 'Sausage.omega_eq_map_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_eq_map_geodPolar

/-- info: 'Sausage.lintegral_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.lintegral_geodPolar

/-- info: 'Sausage.integrable_comp_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integrable_comp_geodPolar

/-- info: 'Sausage.integral_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_geodPolar

/-- info: 'Sausage.integral_geodPolar'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_geodPolar'

/-- info: 'Sausage.integral_angleLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_angleLaw

/-- info: 'Sausage.integrable_integral_angleLaw_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integrable_integral_angleLaw_geodPolar

/-- info: 'Sausage.measureReal_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measureReal_geodPolar

/-- info: 'Sausage.measurable_section_geodPolar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_section_geodPolar

/-- info: 'Sausage.integral_geodPolar_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_geodPolar_angle

/-- info: 'Sausage.integrable_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integrable_chi

/-- info: 'Sausage.kernel_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.kernel_by_parts

/-- info: 'Sausage.levy_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.levy_comparison

/-- info: 'Sausage.capInv_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capInv_mono

/-- info: 'Sausage.Rlevy_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Rlevy_anti

/-- info: 'Sausage.aux_highar_Rlevy_le_Rmax_repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_highar_Rlevy_le_Rmax_repaired

/-- info: 'Sausage.aux_highar_Rlevy_le_Rmax_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_highar_Rlevy_le_Rmax_counterexample

/-- info: 'Sausage.aux_highar_Rlevy_le_Rmax_hexagon_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_highar_Rlevy_le_Rmax_hexagon_counterexample

/-- info: 'Sausage.Rlevy_le_Rmax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Rlevy_le_Rmax

/-- info: 'Sausage.Rmax_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Rmax_anti

/-- info: 'Sausage.Rlevy_ge_of_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Rlevy_ge_of_hole

/-- info: 'Sausage.Rlevy_ge_half_pi_of_pointed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Rlevy_ge_half_pi_of_pointed

/-- info: 'Sausage.arccos_tHole_two_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.arccos_tHole_two_gt

/-- info: 'Sausage.five_le_mstar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.five_le_mstar

/-- info: 'Sausage.mstar_of_twentythree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sausage.mstar_of_twentythree

/-- info: 'Sausage.aux_kernel_one_le_cscCap_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_kernel_one_le_cscCap_counterexample

/-- info: 'Sausage.one_le_cscCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.one_le_cscCap

/-- info: 'Sausage.cscCap_le_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.cscCap_le_sqrt_two

/-- info: 'Sausage.cscCap_mul_sin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.cscCap_mul_sin_le

/-- info: 'Sausage.wRad_of_half_pi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wRad_of_half_pi_le

/-- info: 'Sausage.one_le_wRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.one_le_wRad

/-- info: 'Sausage.wRad_le_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wRad_le_sqrt_two

/-- info: 'Sausage.wRad_mono_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wRad_mono_L

/-- info: 'Sausage.wRad_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wRad_conditions

/-- info: 'Sausage.measurable_wRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_wRad

/-- info: 'Sausage.measurable_cscCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_cscCap

/-- info: 'Sausage.measurable_alphaE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_alphaE

/-- info: 'Sausage.alphaE_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.alphaE_nonneg

/-- info: 'Sausage.alphaE_le_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.alphaE_le_pi

/-- info: 'Sausage.integrable_wKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integrable_wKernel

/-- info: 'Sausage.measurable_routeRad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_routeRad

/-- info: 'Sausage.routeRad_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.routeRad_nonneg

/-- info: 'Sausage.routeRad_le_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.routeRad_le_sqrt_two

/-- info: 'Sausage.measurableSet_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurableSet_served

/-- info: 'Sausage.Mnear_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mnear_empty

/-- info: 'Sausage.Mnear_mono_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mnear_mono_L

/-- info: 'Sausage.tHole_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.tHole_anti

/-- info: 'Sausage.Lmin_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Lmin_nonneg

/-- info: 'Sausage.Mcap_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mcap_empty

/-- info: 'Sausage.aux_kernel_Mnear_mono_L_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_kernel_Mnear_mono_L_counterexample

/-- info: 'Sausage.aux_kernel_integrable_wKernel_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_kernel_integrable_wKernel_counterexample

/-- info: 'Sausage.gamma0_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gamma0_pos

/-- info: 'Sausage.gamma0_le_half_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.gamma0_le_half_pi

/-- info: 'Sausage.pair_rung_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.pair_rung_closed

/-- info: 'Sausage.collinear_of_antipodal_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.collinear_of_antipodal_pair

/-- info: 'Sausage.thick_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thick_cap

/-- info: 'Sausage.thick_sublevel_alphaE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thick_sublevel_alphaE

/-- info: 'Sausage.levy_isoperimetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.levy_isoperimetric

/-- info: 'Sausage.levy_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.levy_code

/-- info: 'Sausage.mu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_nonneg

/-- info: 'Sausage.local_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.local_inequality

/-- info: 'Sausage.chi_nonneg_of_deep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.chi_nonneg_of_deep

/-- info: 'Sausage.chi_one_le_chi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.chi_one_le_chi

/-- info: 'Sausage.nearIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearIntegral_eq

/-- info: 'Sausage.measurableSet_nearBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurableSet_nearBase

/-- info: 'Sausage.closedBall_inter_nearCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.closedBall_inter_nearCone

/-- info: 'Sausage.one_le_wallDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.one_le_wallDist

/-- info: 'Sausage.volume_nearCone_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_nearCone_sub

/-- info: 'Sausage.nearCone_subset_cellPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearCone_subset_cellPiece

/-- info: 'Sausage.volume_nearCone_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_nearCone_inter

/-- info: 'Sausage.mem_nearDirs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_nearDirs_iff

/-- info: 'Sausage.measurableSet_nearDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurableSet_nearDirs

/-- info: 'Sausage.segment_subset_nearCone_of_mem_nearDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.segment_subset_nearCone_of_mem_nearDirs

/-- info: 'Sausage.chi_eq_zero_of_mem_nearDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.chi_eq_zero_of_mem_nearDirs

/-- info: 'Sausage.mem_voronoiCell_of_not_mem_nearDirs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_voronoiCell_of_not_mem_nearDirs

/-- info: 'Sausage.measurable_farFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_farFloor

/-- info: 'Sausage.farFloor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.farFloor_nonneg

/-- info: 'Sausage.farFloor_le_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.farFloor_le_sqrt_two

/-- info: 'Sausage.mem_cellPiece_of_le_farFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_cellPiece_of_le_farFloor

/-- info: 'Sausage.aux_nf_chi_le_farFloor_pow_sub_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aux_nf_chi_le_farFloor_pow_sub_counterexample

/-- info: 'Sausage.chi_le_farFloor_pow_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.chi_le_farFloor_pow_sub

/-- info: 'Sausage.volume_biUnion_nearCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_biUnion_nearCone

/-- info: 'Sausage.volume_closedBall_inter_biUnion_nearCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_closedBall_inter_biUnion_nearCone

/-- info: 'Sausage.starSet_farFloor_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.starSet_farFloor_subset

/-- info: 'Sausage.closedBall_diff_subset_starSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.closedBall_diff_subset_starSet

/-- info: 'Sausage.nearfar_split_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearfar_split_aux

/-- info: 'Sausage.wallFoot_add_mem_bisector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.wallFoot_add_mem_bisector

/-- info: 'Sausage.dist_le_iff_inner_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.dist_le_iff_inner_le

/-- info: 'Sausage.two_div_sqrt_three_le_of_two_walls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.two_div_sqrt_three_le_of_two_walls

/-- info: 'Sausage.tau_sq_le_four_thirds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.tau_sq_le_four_thirds

/-- info: 'Sausage.rho2_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rho2_lt_one

/-- info: 'Sausage.near_integrand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.near_integrand_nonneg

/-- info: 'Sausage.nearIntegral_nonneg_of_tau_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.nearIntegral_nonneg_of_tau_le

/-- info: 'Sausage.rho2_le_norm_of_wallFoot_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rho2_le_norm_of_wallFoot_not_mem

/-- info: 'Sausage.ball_subset_nearBase_of_wallFoot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.ball_subset_nearBase_of_wallFoot_mem

/-- info: 'Sausage.hand_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.hand_bound

/-- info: 'Sausage.Nprofile_rho2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Nprofile_rho2_nonneg

/-- info: 'Sausage.integral_closedBall_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_closedBall_radial

/-- info: 'Sausage.integral_closedBall_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_closedBall_near

/-- info: 'Sausage.near_part_nonneg_of_eight_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.near_part_nonneg_of_eight_aux

/-- info: 'Sausage.Mnear_pair_antipodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mnear_pair_antipodal

/-- info: 'Sausage.exists_symmetric_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.exists_symmetric_frame

/-- info: 'Sausage.maxCos_pair_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.maxCos_pair_circle

/-- info: 'Sausage.integral_Ghat_abs_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_Ghat_abs_sub

/-- info: 'Sausage.integral_wKernel_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_wKernel_pair

/-- info: 'Sausage.thetaCode_pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_pair_eq

/-- info: 'Sausage.pair_rung_closed_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.pair_rung_closed_aux

/-- info: 'Sausage.projConst_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.projConst_two

/-- info: 'Sausage.Ghat_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Ghat_neg

/-- info: 'Sausage.continuous_Ghat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.continuous_Ghat

/-- info: 'Sausage.Ghat_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Ghat_nonneg

/-- info: 'Sausage.Ghat_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Ghat_le

/-- info: 'Sausage.Ghat_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Ghat_eq_one

/-- info: 'Sausage.beta_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.beta_integral

/-- info: 'Sausage.Ghat_eq_csc_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Ghat_eq_csc_sq

/-- info: 'Sausage.integral_starProjection_plane2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_starProjection_plane2

/-- info: 'Sausage.alphaE_eq_arccos_maxCos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.alphaE_eq_arccos_maxCos

/-- info: 'Sausage.integral_wKernel_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_wKernel_singleton

/-- info: 'Sausage.integral_Ghat_half_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_Ghat_half_pi

/-- info: 'Sausage.ray_gain_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.ray_gain_nonneg

/-- info: 'Sausage.ray_gain_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.ray_gain_pos

/-- info: 'Sausage.Mcap_insert_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mcap_insert_sub_eq

/-- info: 'Sausage.omegaOf_rayCut_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omegaOf_rayCut_pos

/-- info: 'Sausage.far_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.far_monotone

/-- info: 'Sausage.far_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.far_strict

/-- info: 'Sausage.Mcap_mono_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mcap_mono_far

/-- info: 'Sausage.mu_ge_Mcap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_ge_Mcap

/-- info: 'Sausage.Mcap_near_ge_Mnear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mcap_near_ge_Mnear

/-- info: 'Sausage.mu_ge_near_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_ge_near_kernel

/-- info: 'Sausage.dir_injOn_claimants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.dir_injOn_claimants

/-- info: 'Sausage.card_nearCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.card_nearCode

/-- info: 'Sausage.norm_nearCode_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.norm_nearCode_eq_one

/-- info: 'Sausage.separated_nearCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.separated_nearCode

/-- info: 'Sausage.Lmin_lt_of_nearArity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Lmin_lt_of_nearArity_pos

/-- info: 'Sausage.thetaCode_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_empty

/-- info: 'Sausage.thetaCode_singleton_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_singleton_pos

/-- info: 'Sausage.thetaCode_singleton_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_singleton_lt_one

/-- info: 'Sausage.thetaCode_insert_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.thetaCode_insert_lt

/-- info: 'Sausage.reduction_to_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.reduction_to_near

/-- info: 'Sausage.mu_ge_Mnear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_ge_Mnear

/-- info: 'Sausage.mu_pos_of_nearArity_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_pos_of_nearArity_zero

/-- info: 'Sausage.mu_pos_of_nearArity_one_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_pos_of_nearArity_one_far

/-- info: 'Sausage.aConst_eq_inv_integral_sin_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.aConst_eq_inv_integral_sin_pow

/-- info: 'Sausage.routeRad_singleton_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.routeRad_singleton_far

/-- info: 'Sausage.Mcap_singleton_far_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mcap_singleton_far_eq_integral

/-- info: 'Sausage.Mcap_single_far_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Mcap_single_far_eq

/-- info: 'Sausage.splitEquivK_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.splitEquivK_apply

/-- info: 'Sausage.measurePreserving_splitEquivK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurePreserving_splitEquivK

/-- info: 'Sausage.finrank_orthogonal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.finrank_orthogonal_eq

/-- info: 'Sausage.starProjection_add_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.starProjection_add_of_mem

/-- info: 'Sausage.lintegral_quadrant_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.lintegral_quadrant_polar

/-- info: 'Sausage.projConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.projConst_pos

/-- info: 'Sausage.projAngleLaw_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.projAngleLaw_univ

/-- info: 'Sausage.projAngleLaw_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.projAngleLaw_isProbabilityMeasure

/-- info: 'Sausage.integral_projAngleLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_projAngleLaw

/-- info: 'Sausage.measurable_projChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_projChart

/-- info: 'Sausage.map_starProjection_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.map_starProjection_omega

/-- info: 'Sausage.integral_starProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_starProjection

/-- info: 'Sausage.radial_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.radial_nonneg

/-- info: 'Sausage.measurable_radial_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.measurable_radial_of_isCompact

/-- info: 'Sausage.mem_of_le_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mem_of_le_radial

/-- info: 'Sausage.volume_eq_kappa_mul_integral_radial_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.volume_eq_kappa_mul_integral_radial_pow

/-- info: 'Sausage.starConvex_cellPiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.starConvex_cellPiece

/-- info: 'Sausage.one_le_rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.one_le_rho

/-- info: 'Sausage.rho_eq_one_of_mem_normalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.rho_eq_one_of_mem_normalCone

/-- info: 'Sausage.mu_eq_radial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_eq_radial

/-- info: 'Sausage.mu_eq_integral_off_normalCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_eq_integral_off_normalCone

/-- info: 'Sausage.mu_eq_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_eq_conditional

/-- info: 'Sausage.mu_nonneg_of_integral_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.mu_nonneg_of_integral_ge

/-- info: 'Sausage.integral_sin_pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_sin_pow_pos

/-- info: 'Sausage.integral_angle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.integral_angle_eq

/-- info: 'Sausage.omega_hemisphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.omega_hemisphere

/-- info: 'Sausage.capMeasure_pi_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capMeasure_pi_sub

/-- info: 'Sausage.capMeasure_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capMeasure_strictMonoOn

/-- info: 'Sausage.capMeasure_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.capMeasure_continuous

/-- info: 'Sausage.sausage_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sausage_inequality

/-- info: 'Sausage.sausage_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.sausage_equality_iff

/-- info: 'Sausage.theta_eq_zero_iff_mem_convexHull_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.theta_eq_zero_iff_mem_convexHull_sdiff

/-- info: 'Sausage.theta_pos_iff_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.theta_pos_iff_vertex

/-- info: 'Sausage.local_inequality_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.local_inequality_vertex

/-- info: 'Sausage.AllD.mul_K_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.mul_K_sq_le

/-- info: 'Sausage.AllD.two_pi_le_mul_K_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.two_pi_le_mul_K_sq

/-- info: 'Sausage.AllD.four_lt_add_two_mul_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.four_lt_add_two_mul_K

/-- info: 'Sausage.AllD.K_le_two_mul_pred_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.K_le_two_mul_pred_div

/-- info: 'Sausage.AllD.integral_sin_pow_mul_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.integral_sin_pow_mul_cos

/-- info: 'Sausage.AllD.J2_quarter_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.J2_quarter_half

/-- info: 'Sausage.AllD.Psi1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_nonneg

/-- info: 'Sausage.AllD.pair_rung_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.pair_rung_cert

/-- info: 'Sausage.AllD.pair_rung' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.pair_rung

/-- info: 'Sausage.AllD.pair_rung_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.pair_rung_pos

/-- info: 'Sausage.AllD.Mnear_two_pos_of_Bfw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Mnear_two_pos_of_Bfw

/-- info: 'Sausage.AllD.T_lt_Bfw_of_fortytwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.T_lt_Bfw_of_fortytwo

/-- info: 'Sausage.AllD.triple_rung' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.triple_rung

/-- info: 'Sausage.AllD.key_proposition_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.key_proposition_le_three

/-- info: 'Sausage.AllD.key_proposition_pos_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.key_proposition_pos_le_three

/-- info: 'Sausage.AllD.Phi_pos_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_pos_right

/-- info: 'Sausage.AllD.Phi_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_pos

/-- info: 'Sausage.AllD.high_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.high_arity

/-- info: 'Sausage.AllD.high_arity_mu_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.high_arity_mu_pos

/-- info: 'Sausage.AllD.high_arity_mu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.high_arity_mu_nonneg

/-- info: 'Sausage.AllD.Mcap_pos_of_Mnear_two_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Mcap_pos_of_Mnear_two_pos

/-- info: 'Sausage.AllD.ladder_rung_of_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.ladder_rung_of_eight

/-- info: 'Sausage.AllD.ladder_rung_of_fortytwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.ladder_rung_of_fortytwo

/-- info: 'Sausage.AllD.ladder_rung_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.ladder_rung_list

/-- info: 'Sausage.AllD.cor_k3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.cor_k3

/-- info: 'Sausage.AllD.epsDPfloor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.epsDPfloor_pos

/-- info: 'Sausage.AllD.epsDPfloor_le_epsDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.epsDPfloor_le_epsDP

/-- info: 'Sausage.AllD.floor_bound_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.floor_bound_of_ge

/-- info: 'Sausage.AllD.dp_floor_of_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.dp_floor_of_group

/-- info: 'Sausage.AllD.dp_bounds_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.dp_bounds_main

/-- info: 'Sausage.AllD.dp_bounds_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.dp_bounds_five

/-- info: 'Sausage.AllD.FWCert.FwcG.allBlk_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.allBlk_cons

/-- info: 'Sausage.AllD.fw_cert_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_cert_aux

/-- info: 'Sausage.AllD.FWCert.Zint_mul_integrand_eq_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.Zint_mul_integrand_eq_low

/-- info: 'Sausage.AllD.FWCert.integral_sec_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.integral_sec_sq

/-- info: 'Sausage.AllD.FWCert.integral_csc_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.integral_csc_sq

/-- info: 'Sausage.AllD.FWCert.cot_arctan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.cot_arctan

/-- info: 'Sausage.AllD.FWCert.sin_arctan_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.sin_arctan_inv

/-- info: 'Sausage.AllD.FWCert.bracket_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.bracket_mono

/-- info: 'Sausage.AllD.FWCert.piece_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.piece_t

/-- info: 'Sausage.AllD.FWCert.piece_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.piece_s

/-- info: 'Sausage.AllD.FWCert.F_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.F_intervalIntegrable

/-- info: 'Sausage.AllD.FWCert.F_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.F_add

/-- info: 'Sausage.AllD.FWCert.term_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.term_eq

/-- info: 'Sausage.AllD.FWCert.FwcG.mem_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.mem_pt

/-- info: 'Sausage.AllD.FWCert.FwcG.firstPos_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.firstPos_iff

/-- info: 'Sausage.AllD.FWCert.FwcG.head_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.head_facts

/-- info: 'Sausage.AllD.FWCert.FwcG.mem_invOnePlusSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.mem_invOnePlusSq

/-- info: 'Sausage.AllD.FWCert.FwcG.weight_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.weight_mem

/-- info: 'Sausage.AllD.FWCert.FwcG.mem_capEnc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.mem_capEnc

/-- info: 'Sausage.AllD.FWCert.FwcG.cap_le_u' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.cap_le_u

/-- info: 'Sausage.AllD.FWCert.FwcG.w_le_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.w_le_weight

/-- info: 'Sausage.AllD.FWCert.FwcG.mem_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.mem_gap

/-- info: 'Sausage.AllD.FWCert.FwcG.pt_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.pt_le_one

/-- info: 'Sausage.AllD.FWCert.FwcG.pt_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.pt_pos

/-- info: 'Sausage.AllD.FWCert.FwcG.pt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.pt_le

/-- info: 'Sausage.AllD.FWCert.FwcG.p2Ok_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.p2Ok_sound

/-- info: 'Sausage.AllD.FWCert.FwcG.p1Ok_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.p1Ok_sound

/-- info: 'Sausage.AllD.FWCert.sumK_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.sumK_append

/-- info: 'Sausage.AllD.FWCert.sumB_flatten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.sumB_flatten

/-- info: 'Sausage.AllD.FWCert.walk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.walk_sound

/-- info: 'Sausage.AllD.FWCert.allBlk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.allBlk_sound

/-- info: 'Sausage.AllD.FWCert.FwcG.fw_cert_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.FWCert.FwcG.fw_cert_of_check

/-- info: 'Sausage.AllD.prodEven_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.prodEven_pos

/-- info: 'Sausage.AllD.prodOdd_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.prodOdd_pos

/-- info: 'Sausage.AllD.k97Num_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.k97Num_pos

/-- info: 'Sausage.AllD.k97Den_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.k97Den_pos

/-- info: 'Sausage.AllD.lADen_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.lADen_pos

/-- info: 'Sausage.AllD.uSDen_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.uSDen_pos

/-- info: 'Sausage.AllD.fwScale_mul_uSNum_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fwScale_mul_uSNum_lt

/-- info: 'Sausage.AllD.fw_check_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_check_aux

/-- info: 'Sausage.AllD.Zint_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Zint_eq_K

/-- info: 'Sausage.AllD.Zint_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Zint_pos

/-- info: 'Sausage.AllD.Zint_mul_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Zint_mul_T

/-- info: 'Sausage.AllD.sub_two_mul_Zint_pred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.sub_two_mul_Zint_pred_le

/-- info: 'Sausage.AllD.shat_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.shat_nonneg

/-- info: 'Sausage.AllD.shat_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.shat_succ_le

/-- info: 'Sausage.AllD.shat_antitone_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.shat_antitone_of_le

/-- info: 'Sausage.AllD.tan_gamma0_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.tan_gamma0_half

/-- info: 'Sausage.AllD.capMeasure_arccos_le_shat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.capMeasure_arccos_le_shat

/-- info: 'Sausage.AllD.Zint_mul_integrand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Zint_mul_integrand_eq

/-- info: 'Sausage.AllD.fwIntegrand_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fwIntegrand_bounds

/-- info: 'Sausage.AllD.intervalIntegrable_fwIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.intervalIntegrable_fwIntegrand

/-- info: 'Sausage.AllD.interval_le_Zint_mul_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.interval_le_Zint_mul_integral

/-- info: 'Sausage.AllD.Ssum_le_Zint_mul_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Ssum_le_Zint_mul_integral

/-- info: 'Sausage.AllD.Zint_mul_integral_le_Zint_mul_Bfw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Zint_mul_integral_le_Zint_mul_Bfw

/-- info: 'Sausage.AllD.Ssum_le_Zint_mul_Bfw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Ssum_le_Zint_mul_Bfw

/-- info: 'Sausage.AllD.Lam_le_Zint_mul_Bfw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Lam_le_Zint_mul_Bfw

/-- info: 'Sausage.AllD.fw_large_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_large_aux

/-- info: 'Sausage.AllD.fw_only_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_only_aux

/-- info: 'Sausage.AllD.Ghat_le_csc_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Ghat_le_csc_sq

/-- info: 'Sausage.AllD.integral_Ghat_le_cot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.integral_Ghat_le_cot

/-- info: 'Sausage.AllD.gamma2Closed_le_Mnear_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.gamma2Closed_le_Mnear_pair

/-- info: 'Sausage.AllD.gamma2Closed_pos_acute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.gamma2Closed_pos_acute

/-- info: 'Sausage.AllD.pair_rung_acute_of_eight_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.pair_rung_acute_of_eight_aux

/-- info: 'Sausage.AllD.pair_rung_pos_of_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.pair_rung_pos_of_eight

/-- info: 'Sausage.AllD.PhiCert.kWallis_den_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.kWallis_den_pos

/-- info: 'Sausage.AllD.PhiCert.K_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.K_one

/-- info: 'Sausage.AllD.PhiCert.K_add_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.K_add_three

/-- info: 'Sausage.AllD.PhiCert.K_eq_kWallis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.K_eq_kWallis

/-- info: 'Sausage.AllD.PhiCert.mem_KgenDI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.mem_KgenDI

/-- info: 'Sausage.AllD.PhiCert.mem_of_inclDI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.mem_of_inclDI

/-- info: 'Sausage.AllD.PhiCert.Xphi_ten_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.Xphi_ten_lt

/-- info: 'Sausage.AllD.PhiCert.Xphi_lt_of_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.Xphi_lt_of_ten

/-- info: 'Sausage.AllD.PhiCert.quarter_pi_lt_Rstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.quarter_pi_lt_Rstar

/-- info: 'Sausage.AllD.PhiCert.Phi_pos_head_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.Phi_pos_head_low

/-- info: 'Sausage.AllD.PhiCert.Phi_pos_head_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.Phi_pos_head_high

/-- info: 'Sausage.AllD.PhiCert.twoThirdsGuard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.twoThirdsGuard_sound

/-- info: 'Sausage.AllD.PhiCert.endGuard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.endGuard_sound

/-- info: 'Sausage.AllD.PhiCert.phi_block_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.phi_block_int

/-- info: 'Sausage.AllD.PhiCert.phi_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiCert.phi_join

/-- info: 'Sausage.AllD.integral_sin_pow_le_div_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.integral_sin_pow_le_div_cos

/-- info: 'Sausage.AllD.Phi_pos_left_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_pos_left_aux

/-- info: 'Sausage.AllD.Xphi_paper_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Xphi_paper_lt

/-- info: 'Sausage.AllD.qphi_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.qphi_ge

/-- info: 'Sausage.AllD.PhiRChecks_paper_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiRChecks_paper_aux

/-- info: 'Sausage.AllD.pred_mul_Z_mul_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.pred_mul_Z_mul_T

/-- info: 'Sausage.AllD.Phi_closed_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_closed_right

/-- info: 'Sausage.AllD.Xphi_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Xphi_anti

/-- info: 'Sausage.AllD.Phi_pos_regime_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_pos_regime_one

/-- info: 'Sausage.AllD.Phi_closed_right_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_closed_right_lower

/-- info: 'Sausage.AllD.qphi_le_sin_add_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.qphi_le_sin_add_cos

/-- info: 'Sausage.AllD.qphi_pow_sub_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.qphi_pow_sub_pos

/-- info: 'Sausage.AllD.le_log_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.le_log_one_add

/-- info: 'Sausage.AllD.one_add_lt_pow_regime_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.one_add_lt_pow_regime_three

/-- info: 'Sausage.AllD.Rmax_le_regime_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Rmax_le_regime_four

/-- info: 'Sausage.AllD.x0_bounds_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.x0_bounds_of_checks

/-- info: 'Sausage.AllD.checks_three_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.checks_three_of

/-- info: 'Sausage.AllD.regime_two_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.regime_two_pos

/-- info: 'Sausage.AllD.regime_three_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.regime_three_pos

/-- info: 'Sausage.AllD.Phi_pos_right_of_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_pos_right_of_aux

/-- info: 'Sausage.AllD.psiR_eq_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.psiR_eq_quot

/-- info: 'Sausage.AllD.J3n_eq_psiR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.J3n_eq_psiR

/-- info: 'Sausage.AllD.Psi1_eq_psiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_eq_psiG

/-- info: 'Sausage.AllD.psiG_half_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.psiG_half_pi

/-- info: 'Sausage.AllD.continuous_psiR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.continuous_psiR

/-- info: 'Sausage.AllD.continuous_psiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.continuous_psiG

/-- info: 'Sausage.AllD.hasDerivAt_psiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.hasDerivAt_psiG

/-- info: 'Sausage.AllD.psiQ_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.psiQ_mono

/-- info: 'Sausage.AllD.psiG_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.psiG_pos

/-- info: 'Sausage.AllD.Psi1_pos_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_pos_aux

/-- info: 'Sausage.AllD.two_mul_integral_sin_pow_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.two_mul_integral_sin_pow_half

/-- info: 'Sausage.AllD.Psi1_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_zero_eq

/-- info: 'Sausage.AllD.Psi1_zero_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_zero_ge

/-- info: 'Sausage.AllD.Psi1_eq_psiF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_eq_psiF

/-- info: 'Sausage.AllD.hasDerivAt_psiF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.hasDerivAt_psiF

/-- info: 'Sausage.AllD.Psi1_zero_le_of_le_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_zero_le_of_le_quarter

/-- info: 'Sausage.AllD.Psi1_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Psi1_pos

/-- info: 'Sausage.AllD.pair_rung_acute_of_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.pair_rung_acute_of_eight

/-- info: 'Sausage.AllD.triple_rung_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.triple_rung_cert

/-- info: 'Sausage.AllD.fw_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_only

/-- info: 'Sausage.AllD.fw_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_cert

/-- info: 'Sausage.AllD.fw_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_check

/-- info: 'Sausage.AllD.fw_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.fw_large

/-- info: 'Sausage.AllD.dp_bounds_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.dp_bounds_mid

/-- info: 'Sausage.AllD.Phi_cert_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_cert_low

/-- info: 'Sausage.AllD.Phi_pos_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_pos_left

/-- info: 'Sausage.AllD.Phi_cert_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_cert_high

/-- info: 'Sausage.AllD.Phi_pos_right_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.Phi_pos_right_of

/-- info: 'Sausage.AllD.PhiRChecks_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.AllD.PhiRChecks_paper

