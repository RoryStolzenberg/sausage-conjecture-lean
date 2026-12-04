import SausageLean.AllD.Statements
import SausageLean.Small.ListKey
import SausageLean.Cert1D.Assemble
import SausageLean.DeepHull

/-!
# Theorem I at every `d ≥ 5`: the dispatch theorems

Every theorem here is PROVED from the statements of `SausageLean/AllD/Statements.lean` (each now
a theorem) and the kernel-checked certificate
`Sausage.Cert1D.pair_rung_cert_pos_le_seven` (`lem:gamma2-cert`, `d ∈ {5, 6, 7}`), by dispatch
over `d` as the paper's proofs dispatch:

* `Psi1_nonneg` (`lem:psi` plus `Ψ_d(π/2) = 0`), every `d ≥ 3`: the hypothesis on `Ψ_d` under
  which `thm:far` and `cor:far` are proved (`far_monotone`, `far_strict`, `reduction_to_near`);
* `pair_rung_cert`, `pair_rung`, `pair_rung_pos` (`lem:gamma2-closed`, `lem:gamma2-cert`,
  `cor:k2`): `d ≤ 7` by the certificate, `d ≥ 8` by the hand clause, `[π/2, π]` closed form;
* `triple_rung` (`cor:k3` for `d ≤ 41`, `cor:fw-high` for `d ≥ 42`), STRICT;
* `key_proposition_le_three`, `key_proposition_pos_le_three` (the rungs `k ≤ 3` of `prop:key`);
* `Phi_pos` (`prop:phi`): `lem:phi-cert` (a) for `d ≤ 41`; for `d ≥ 42`, `lem:phi-left` on
  `[R_*, π/2]` and, on `[π/2, R_max(d+1, γ₀)]`, `lem:phi-cert` (b) for `d ≤ 129` and
  `lem:phi-right` for `d ≥ 130`;
* `high_arity`, `high_arity_mu_pos`, `high_arity_mu_nonneg` (`thm:many`), with the threshold
  `mstar` of `tab:mstar` and the near part at `d = 5` the hypothesis `h5 : NearPartFive`;
* `ladder_rung_of_eight` (`lem:dp-bounds` (a), `8 ≤ d ≤ 41`), `ladder_rung_of_fortytwo`
  (`cor:fw-high`, `d ≥ 42`), `ladder_rung_list` (`prop:key` on `4 ≤ k ≤ m*_d − 1`, every
  `d ≥ 5`);
* `cor_k3` (`cor:k3` verbatim).

References written `AllD.<name>` date from when namespace `Sausage` held superseded `d ≤ 29`
forms of the same names (now deleted). Paper labels are cited at `c38664d8`, the frozen paper;
where a later text pass restated a label's range, the docstring quotes the restated text.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.AllD

/-! ### `Ψ_d ≥ 0` (`lem:psi`) -/

/-- `Ψ_d ≥ 0` on `[0, π/2]` for every `d ≥ 3`: `lem:psi` on `[0, π/2)` and `Ψ_d(π/2) = 0`. With it,
`far_monotone` is `thm:far`'s inequality at the paper's range `d ≥ 3`. -/
theorem Psi1_nonneg {d : ℕ} (hd : 3 ≤ d) : ∀ x ∈ Icc (0 : ℝ) (π / 2), 0 ≤ Psi1 d x := by
  intro x hx
  rcases hx.2.lt_or_eq with h | h
  · exact (AllD.Psi1_pos hd x ⟨hx.1, h⟩).le
  · rw [h, Psi1_half_pi]

/-! ### `k = 2` -/

/-- `Γ₂ > 0` on `[γ₀, π/2]` for every `d ≥ 5`: `lem:gamma2-cert` at `d ≤ 7` (kernel-checked,
`Cert1D.pair_rung_cert_pos_le_seven`), `lem:gamma2-closed` at `d ≥ 8`. -/
theorem pair_rung_cert {d : ℕ} (hd : 5 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hne : η ≠ η') (h1 : gamma0 ≤ angle η η') (h2 : angle η η' ≤ π / 2) :
    0 < Mnear d {η, η'} 2 := by
  rcases le_or_gt d 7 with h7 | h8
  · exact Cert1D.pair_rung_cert_pos_le_seven hd h7 hη hη' hne h1 h2
  · exact pair_rung_acute_of_eight (by omega) hη hη' h1 h2

/-- The `k = 2` rung: `𝔐({η, η'}, L) ≥ 0` for `L ≥ 2` and `γ ∈ [γ₀, π]` (`lem:gamma2-closed`,
`lem:gamma2-cert`, eq:M-compare).
Paper: `cor:k2`. -/
theorem pair_rung {d : ℕ} (hd : 5 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hne : η ≠ η') (h1 : gamma0 ≤ angle η η') {L : ℝ} (hL : 2 ≤ L) :
    0 ≤ Mnear d {η, η'} L := by
  refine le_trans ?_ (Mnear_mono_L _ (by norm_num) hL)
  rcases le_or_gt (angle η η') (π / 2) with h2 | h2
  · exact (AllD.pair_rung_cert hd hη hη' hne h1 h2).le
  · rw [pair_rung_closed (by omega) hη hη' h2.le]
    exact gamma2Closed_nonneg (by omega) h2.le (angle_le_pi _ _)

/-- The `k = 2` rung, STRICT at a pointed pair (`θ > 0` excludes `γ = π`). Paper: `cor:k2`. -/
theorem pair_rung_pos {d : ℕ} (hd : 5 ≤ d) {η η' : E d} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1)
    (hne : η ≠ η') (h1 : gamma0 ≤ angle η η') {L : ℝ} (hL : 2 ≤ L)
    (hθ : 0 < thetaCode {η, η'}) : 0 < Mnear d {η, η'} L := by
  refine lt_of_lt_of_le ?_ (Mnear_mono_L _ (by norm_num) hL)
  rcases le_or_gt (angle η η') (π / 2) with h2 | h2
  · exact AllD.pair_rung_cert hd hη hη' hne h1 h2
  · have hlt : angle η η' < π := by
      rcases (angle_le_pi η η').lt_or_eq with h | h
      · exact h
      · rw [thetaCode_pair_eq_zero_of_antipodal hη hη' h] at hθ
        exact absurd hθ (lt_irrefl _)
    rw [pair_rung_closed (by omega) hη hη' h2.le]
    exact gamma2Closed_pos (by omega) h2.le hlt

/-! ### `cor:fw-high`: `B(d, k) > T_d` gives `𝔐(E, 2) > 0` -/

/-- `lem:fw-only`'s last step: if `B(d, k) > T_d`, then every `k`-code at separation `γ₀` has
`𝔐(E, 2) > 0` (`𝔐(E, 2) ≥ K_d (B − T_d) + (2 − K_d) θ(E)`, with `ε = B/T_d − 1`). -/
theorem Mnear_two_pos_of_Bfw {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (Ecode : Finset (E d))
    (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)
    (hB : T d < Bfw d k) : 0 < Mnear d Ecode 2 := by
  have hT := T_pos d
  refine Mnear_pos_of_integral_ge Ecode (ε := Bfw d k / T d - 1) ?_ ?_
  · rw [sub_pos, one_lt_div hT]
    exact hB
  · rw [show (1 + (Bfw d k / T d - 1)) * T d = Bfw d k by field_simp; ring]
    exact fw_only hd hk Ecode hcard hE hsep

/-- `B(d, k) > T_d` for `d ≥ 42` and `3 ≤ k ≤ d`: `lem:fw-cert` for `d ≤ 99`, `lem:fw-large`
for `d ≥ 100` (`cor:fw-high`'s proof). -/
theorem T_lt_Bfw_of_fortytwo {d k : ℕ} (hd : 42 ≤ d) (hk : 3 ≤ k) (hk' : k ≤ d) :
    T d < Bfw d k := by
  rcases le_or_gt d 99 with h | h
  · have hc := fw_cert hd h hk hk'
    have hT := T_pos d
    linarith
  · exact fw_large (by omega) hk hk'

/-! ### `k = 3` -/

/-- **The `k = 3` rung**, STRICT, every `d ≥ 5`: `𝔐(E, 2) > 0` for three unit vectors with
pairwise angles `≥ γ₀`. `lem:gamma3-cert` for `d ≤ 41` (as `cor:k3` uses it), `cor:fw-high` at
`k = 3` for `d ≥ 42`. -/
theorem triple_rung {d : ℕ} (hd : 5 ≤ d) (Ecode : Finset (E d)) (hcard : Ecode.card = 3)
    (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0) : 0 < Mnear d Ecode 2 := by
  rcases le_or_gt d 41 with h | h
  · exact triple_rung_cert hd h Ecode hcard hE hsep
  · exact Mnear_two_pos_of_Bfw (by omega) (by norm_num) Ecode hcard hE hsep
      (T_lt_Bfw_of_fortytwo (by omega) le_rfl (by omega))

/-! ### The rungs `k ≤ 3` of `prop:key` -/

/-- The Key Proposition's rungs `k ≤ 3` on codes: `k = 0` (`Mnear_empty`), `k = 1`
(`lem:k01`), `k = 2` (`AllD.pair_rung`), `k = 3` (`AllD.triple_rung` and eq:M-compare).
Paper: `prop:key`. -/
theorem key_proposition_le_three {d : ℕ} (hd : 5 ≤ d) (Ecode : Finset (E d))
    (hk : Ecode.card ≤ 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode gamma0)
    {L : ℝ} (hL : 2 ≤ L) : 0 ≤ Mnear d Ecode L := by
  interval_cases hc : Ecode.card
  · rw [Finset.card_eq_zero.1 hc]; exact (Mnear_empty (by omega) L).ge
  · obtain ⟨η, rfl⟩ := Finset.card_eq_one.1 hc
    exact Mnear_singleton_nonneg (by omega) (hE η (Finset.mem_singleton_self _)) hL
  · obtain ⟨η, η', hne, rfl⟩ := Finset.card_eq_two.1 hc
    exact AllD.pair_rung hd (hE η (by simp)) (hE η' (by simp)) hne
      (hsep η (by simp) η' (by simp) hne) hL
  · exact (AllD.triple_rung hd Ecode hc hE hsep).le.trans (Mnear_mono_L _ (by norm_num) hL)

/-- The pointed strict clause on the rungs `k ∈ {2, 3}` (the `k = 3` rung is strict outright).
Paper: `prop:key`. -/
theorem key_proposition_pos_le_three {d : ℕ} (hd : 5 ≤ d) (Ecode : Finset (E d))
    (hk2 : 2 ≤ Ecode.card) (hk : Ecode.card ≤ 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    (hsep : Separated Ecode gamma0) {L : ℝ} (hL : 2 ≤ L) (hθ : 0 < thetaCode Ecode) :
    0 < Mnear d Ecode L := by
  interval_cases hc : Ecode.card
  · obtain ⟨η, η', hne, rfl⟩ := Finset.card_eq_two.1 hc
    exact AllD.pair_rung_pos hd (hE η (by simp)) (hE η' (by simp)) hne
      (hsep η (by simp) η' (by simp) hne) hL hθ
  · exact (AllD.triple_rung hd Ecode hc hE hsep).trans_le (Mnear_mono_L _ (by norm_num) hL)

/-! ### `Φ_d > 0` (`prop:phi`) -/

/-- **`lem:phi-right`** at the paper's constants: "For every `d ≥ 130`, `Φ_d(R) > 0` for all
`R ∈ [π/2, R_max(d+1, γ₀)]`" (`Phi_pos_right_of` at `(Dphi, x0phi) = (130, 1.335)`). -/
theorem Phi_pos_right {d : ℕ} (hd : Dphi ≤ d) {R : ℝ} (h1 : π / 2 ≤ R)
    (h2 : R ≤ Rmax d (d + 1) gamma0) : 0 < Phi d R :=
  Phi_pos_right_of (by decide) PhiRChecks_paper hd h1 h2

/-- **`prop:phi`**: "Let `d ≥ 5`. Then `Φ_d(R) > 0` for every `R` with
`R_* ≤ R ≤ R_max(m*, γ₀)`", by the paper's dispatch. -/
theorem Phi_pos {d : ℕ} (hd : 5 ≤ d) {R : ℝ} (h1 : Real.arccos (tHole 2) ≤ R)
    (h2 : R ≤ Rmax d (mstar d) gamma0) : 0 < Phi d R := by
  rcases le_or_gt d 41 with h41 | h42
  · exact Phi_cert_low hd h41 h1 h2
  rw [mstar_of_twentythree (by omega)] at h2
  rcases le_or_gt R (π / 2) with hR | hR
  · exact Phi_pos_left (by omega) (arccos_tHole_two_gt.trans_le h1) hR
  rcases lt_or_ge d Dphi with hD | hD
  · exact Phi_cert_high h42 hD hR.le h2
  · exact Phi_pos_right hD hR.le h2

/-! ### `thm:many` -/

/-- **`thm:many`** (high arity): a cell with `h_i < τ_d` and `k ≥ m*_d` near claimants
(`m*_d` of `tab:mstar`), `X = 𝒴_i`: `Φ_d(R(X)) > 0` and `E[ρ_i^d] ≥ T_d + Φ_d(R(X))`.
`prop:phi` (`AllD.Phi_pos`) on `[R_*, R_max(m*_d, γ₀)]`, where the hole puts `R(X) ≥ R_*` and the
near code caps `R(X) ≤ R_max(k, γ₀) ≤ R_max(m*_d, γ₀)`; then the near/far split and Lévy.
The near part at `d = 5` is the hypothesis `h5`. -/
theorem high_arity (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hh : hDepth C c < tau d)
    (hk : mstar d ≤ nearArity C c) :
    0 < Phi d (Rlevy d (claimantDirs C c)) ∧
      T d + Phi d (Rlevy d (claimantDirs C c)) ≤ ∫ u, rho C c (u : E d) ^ d ∂(omega d) := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  -- the near code has `k ≥ m*_d ≥ 5` points, so there are claimants and `L_min ≥ 2`
  have hkpos : 0 < nearArity C c :=
    lt_of_lt_of_le (by have := five_le_mstar d; omega) hk
  have hnear_ne : (nearClaimants C c).Nonempty := Finset.card_pos.1 hkpos
  have hne : (claimants C c).Nonempty := hnear_ne.mono (nearClaimants_subset C c)
  have hL2 : 2 ≤ Lmin C c := two_le_Lmin hC hc hne
  have hL : 0 < Lmin C c := by linarith
  -- the hole: `ζ_i < t(L_min) ≤ t(2)`, so some unit `u` is at angle `≥ arccos t(2)` from `X`
  obtain ⟨-, hz1, hz2⟩ := hole_chain hd C c hL hh
  have hζ : zetaCell C c ≤ tHole 2 := (hz1.trans hz2).le.trans (tHole_anti two_pos hL2)
  have ht0 : 0 ≤ tHole 2 := by
    unfold tHole; have := two_div_sqrt_three_sub_one_gt; positivity
  obtain ⟨u, hu, hut⟩ := (zeta_le_iff hd1 (claimantDirs C c) (by linarith)).1 hζ
  have hhole : ∀ η ∈ claimantDirs C c, Real.arccos (tHole 2) ≤ angle u η := by
    intro η hη
    rw [angle, hu, norm_claimantDirs_eq_one C c η hη, mul_one, div_one]
    exact Real.arccos_le_arccos (hut η hη)
  have hRlo : Real.arccos (tHole 2) ≤ Rlevy d (claimantDirs C c) :=
    Rlevy_ge_of_hole hd2 _ hu arccos_tHole_two_gt.le (Real.arccos_le_pi _) hhole
  -- the arity cap through the near subset
  have hRhi : Rlevy d (claimantDirs C c) ≤ Rmax d (mstar d) gamma0 := by
    have hanti := Rlevy_anti (d := d) (nearCode_subset_claimantDirs C c)
    have hEne : (nearCode C c).Nonempty := Finset.card_pos.1 (by rw [card_nearCode]; exact hkpos)
    refine hanti.trans ?_
    refine (aux_highar_Rlevy_le_Rmax_repaired hd2 (nearCode C c) hEne (norm_nearCode_eq_one C c)
      gamma0_pos gamma0_le_half_pi (separated_nearCode hC hc)
      (arccos_tHole_two_gt.trans_le (hRlo.trans hanti))).trans ?_
    rw [card_nearCode]
    exact Rmax_anti d hk gamma0_pos.le
  have hΦ := AllD.Phi_pos hd hRlo hRhi
  refine ⟨hΦ, ?_⟩
  -- the near/far split, the near part `≥ 0`, `χ_{h_i} ≥ χ_1`, then Lévy
  have hsplit := nearfar_split hd2 hC hc
  have hnear : 0 ≤ ∑ b ∈ claimants C c, (dist b c / 2 / d) * nearIntegral d C c b :=
    Finset.sum_nonneg fun b hb =>
      mul_nonneg (by positivity) (near_part_nonneg h5 hd hC hc hb)
  have hchi : ∫ u, chi d 1 (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) ≤
      ∫ u, chi d (hDepth C c) (alphaE (claimantDirs C c) (u : E d)) ∂(omega d) :=
    integral_mono (integrable_chi 1 _) (integrable_chi _ _) fun u => chi_one_le_chi d _ _
  have hXne : (claimantDirs C c).Nonempty := hnear_ne.mono (nearClaimants_subset C c) |>.image _
  have hlevy := levy_comparison hd2 (claimantDirs C c) hXne (norm_claimantDirs_eq_one C c)
  have hκ := kappa_pos d
  have key : kappa d * Phi d (Rlevy d (claimantDirs C c)) ≤
      kappa d * ((∫ u, rho C c (u : E d) ^ d ∂(omega d)) - T d) := by
    nlinarith [mul_le_mul_of_nonneg_left (hlevy.trans hchi) hκ.le]
  have := le_of_mul_le_mul_left key hκ
  linarith

/-- `thm:many`'s margin clause: `μ_i ≥ K_d Φ_d(R(X)) + (2 − K_d) θ_i > 0`. -/
theorem high_arity_mu_pos (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hh : hDepth C c < tau d)
    (hk : mstar d ≤ nearArity C c) :
    0 < mu C c := by
  obtain ⟨hΦ, hint⟩ := AllD.high_arity h5 hd hC hc hh hk
  rw [mu_eq_radial (by omega) C hc]
  have hK := K_pos d
  have hK2 := K_le_two d
  have hθ : 0 ≤ theta C c := measureReal_nonneg
  have hT : K d * T d = 2 := by unfold T; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hint hK.le, mul_pos hK hΦ,
    mul_nonneg (sub_nonneg.2 hK2) hθ]

/-- `thm:many`, the inequality: `μ_i ≥ 0` on the top rung. -/
theorem high_arity_mu_nonneg (h5 : NearPartFive) {d : ℕ} (hd : 5 ≤ d) {C : Finset (E d)}
    (hC : IsPacking C) {c : E d} (hc : c ∈ C) (hh : hDepth C c < tau d)
    (hk : mstar d ≤ nearArity C c) :
    0 ≤ mu C c :=
  (AllD.high_arity_mu_pos h5 hd hC hc hh hk).le

/-! ### `prop:key` on `4 ≤ k ≤ m*_d − 1`, list form -/

/-- eq:M-compare at `L = 2`: `𝔐(E_Q, 2) ≤ 𝔐(Q)` for an admissible list, since every norm is
`≥ L_Q ≥ 2`. -/
theorem Mcap_pos_of_Mnear_two_pos {d : ℕ} (hd : 1 ≤ d) {c : E d} {Q : Finset (E d)}
    (hQ : IsAdmissibleList c Q) (hne : Q.Nonempty) (h : 0 < Mnear d (dirs c Q) 2) :
    0 < Mcap d c Q :=
  h.trans_le (Mnear_le_Mcap_of_le hd c Q (fun b hb => hQ.ne_center hb) (by norm_num)
    fun b hb => (hQ.two_le_listL hne).trans (listL_le hb))

/-- **`prop:key` on `4 ≤ k ≤ m*_d − 1` at `8 ≤ d ≤ 41`**, list form, strict: `(d, k) ∈ 𝒫`,
eq:M-compare at `L = 2` and `lem:dp-bounds` (a) (`ζ(E_Q) ≤ t(L_Q) ≤ t(2)`), as
`ssec:keyprop-proof` proves it. -/
theorem ladder_rung_of_eight {d : ℕ} (hd : 8 ≤ d) (hd' : d ≤ 41) (c : E d) (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hk : 4 ≤ Q.card) (hk' : Q.card ≤ mstar d - 1) :
    0 < Mcap d c Q := by
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hL2 := hQ.two_le_listL hne
  exact Mcap_pos_of_Mnear_two_pos (by omega) hQ hne
    (Mnear_pos_of_integral_ge _ epsDPfloor_pos
      (dp_bounds_mid ⟨hd, hd', hk, hk'⟩ _ (card_dirs_of_admissible hQ)
        (norm_dir_of_admissible hQ) (separated_dirs_of_admissible hQ)
        ((hQ.hole_of_nonempty hne).trans (tHole_anti two_pos hL2))))

/-- **`prop:key` on `4 ≤ k ≤ d` at `d ≥ 42`** (`ssec:keyprop-proof`: "If `d ≥ 42`, then
`m* − 1 = d`, and for `3 ≤ k ≤ d` `cor:fw-high` gives `𝔐(Q) > 0`"). -/
theorem ladder_rung_of_fortytwo {d : ℕ} (hd : 42 ≤ d) (c : E d) (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hk : 4 ≤ Q.card) (hk' : Q.card ≤ d) : 0 < Mcap d c Q := by
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  exact Mcap_pos_of_Mnear_two_pos (by omega) hQ hne
    (Mnear_two_pos_of_Bfw (by omega) (by omega) _ (card_dirs_of_admissible hQ)
      (norm_dir_of_admissible hQ) (separated_dirs_of_admissible hQ)
      (T_lt_Bfw_of_fortytwo hd (by omega) hk'))

/-- **`prop:key` on `4 ≤ k ≤ m*_d − 1`, every `d ≥ 5`**, list form, strict: `d ≤ 7` from the
frozen lemmas (`ladder_rung_list_small`), `8 ≤ d ≤ 41` from `lem:dp-bounds` (a), `d ≥ 42` from
`cor:fw-high`. -/
theorem ladder_rung_list {d : ℕ} (hd : 5 ≤ d) (c : E d) (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hk : 4 ≤ Q.card) (hk' : Q.card ≤ mstar d - 1) :
    0 < Mcap d c Q := by
  rcases le_or_gt d 7 with h7 | h8
  · exact ladder_rung_list_small hd h7 c Q hQ hk hk'
  rcases le_or_gt d 41 with h41 | h42
  · exact AllD.ladder_rung_of_eight (by omega) h41 c Q hQ hk hk'
  · rw [mstar_of_twentythree (by omega)] at hk'
    exact AllD.ladder_rung_of_fortytwo h42 c Q hQ hk (by omega)

/-! ### `cor:k3` -/

/-- **`cor:k3`** verbatim: "If `5 ≤ d ≤ 41` and `k = 3`, then `𝔐(Q) > 0`", from `lem:gamma3-cert`
by eq:M-compare at `L = 2`. The directions of an admissible list are pairwise `≥ γ₀` apart. The
paper has `> γ₀` from `lem:near`, so the hypothesis here is the weaker one. -/
theorem cor_k3 {d : ℕ} (hd : 5 ≤ d) (hd' : d ≤ 41) (c : E d) (Q : Finset (E d))
    (hQ : IsAdmissibleList c Q) (hk : Q.card = 3) : 0 < Mcap d c Q := by
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  exact Mcap_pos_of_Mnear_two_pos (by omega) hQ hne
    (triple_rung_cert hd hd' _ ((card_dirs_of_admissible hQ).trans hk)
      (norm_dir_of_admissible hQ) (separated_dirs_of_admissible hQ))

end Sausage.AllD
