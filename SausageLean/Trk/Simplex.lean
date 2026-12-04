import SausageLean.Trk.LemmaC
import SausageLean.Trk.ScaleFree
import SausageLean.Trk.Enclosure2
import SausageLean.Trk.Leaf

/-!
# Per simplex: (VI) + (R) + the certificate give a non-negative truncated integral
(`ssec:d5`)

For `v : Fin 4 → W` (`dim W = 4`) with (VI) `‖v i‖² ≤ ⟪v i, v j⟫` (`i < j`), (R)
`rk2 k ≤ ℓ² + ‖v k‖²`, `ℓ ∈ [1, τ₅)`, and `CertOK' ℓ g` for every `g ∈ (0, 1]⁶`:
`0 ≤ ∫_{conv{0, v} ∩ B(0,1)} f₅(ℓ, ‖p‖)`. Route:
* `t k := ‖v k‖ > 0` (`rk2 k − ℓ² ≥ 4/3 − τ₅² > 0`), unit directions `u k := t k⁻¹ • v k`,
  `g := gram6 u`, `gOf g i j = ⟪u i, u j⟫` (`gOf_gram6`), in `(0, 1]` for `i ≠ j`: `≤ 1` by
  Cauchy–Schwarz, `> 0` because `⟪u i, u j⟫ = ⟪v i, v j⟫/(t i t j) ≥ t i / t j` (VI).
* `CertOK' ℓ g`: the minor alternative contradicts `minor3_gram6_nonneg`; so `∃ τ` with
  positive caps, `0 < GR ℓ M'`, `∀ β ∈ Δ4, ρ₀² ≤ qR M' β` with `M' = Mfam ℓ g τ`.
* `tmin ℓ g ≤ t` componentwise (induction: `aR ℓ k ≤ t k` by (R); `tmin i / gOf g i k ≤ t i / gOf g i k ≤ t k`
  since `t i ≤ t k · gOf g i k = ⟪v i, v k⟫ / t i` by (VI)); `t' := tcap τ (tmin ℓ g) ≤ tmin ≤ t`;
  `t' k > 0` needs the caps positive: the clearance at `e_k` gives only `t'_k² ≥ ρ₀²`, and
  without a cap-positivity clause `CertOK` is vacuous (`aux_sx_certOK_negCap`: `τ ≡ some (-2)`
  witnesses it at every `g ≥ 0`). So the proof is `aux_sx_simplex_integral_nonneg'`, whose
  certificate hypothesis carries `∀ k c, τ k = some c → 0 < c` — that is `CertOK'`
  (`Leaf.lean`), which `simplex_integral_nonneg` takes.
* `s k := t' k / t k ∈ (0, 1]`, `w' k := s k • v k = t' k • u k`, `gramOf w' = M'`, so the
  clearance is `lemmaC`'s hypothesis (`norm_sum_smul_sq`): `∫_{Δ' ∩ B} ≤ ∫_{Δ ∩ B}`.
* `integral_cone_eq` for `w'` (its `hw` from the clearance): `∫_{Δ' ∩ B} = c · ∫_{T3} h_ℓ(qR M' (bary x))
  = c · GR ℓ M' / 6 ≥ 0`.
Lane `leantrk`, 2026-10-07. Helper: `leantrk-simplex`.
-/

open Set MeasureTheory Metric

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

private lemma aux_sx_rho0sq_pos {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (hℓτ : ℓ < tau 5) : 0 < rho0sq ℓ := by
  unfold rho0sq; nlinarith

private lemma aux_sx_pairOf_ne : ∀ p : Fin 6, (pairOf p).1 ≠ (pairOf p).2 := by decide

/-- **Per simplex**, under a certificate whose caps are positive (`hcert'`). This is the form
`simplex_integral_nonneg` reduces to once `CertOK` carries the cap-positivity clause. -/
theorem aux_sx_simplex_integral_nonneg' (hfr : Module.finrank ℝ W = 4) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hℓτ : ℓ < tau 5) {v : Fin 4 → W} (hVI : ∀ i j, i < j → ‖v i‖ ^ 2 ≤ ⟪v i, v j⟫)
    (hR : ∀ k, rk2 k ≤ ℓ ^ 2 + ‖v k‖ ^ 2)
    (hcert' : ∀ g : Fin 6 → ℝ, (∀ k, 0 < g k ∧ g k ≤ 1) →
      (∃ i j k : Fin 4, i < j ∧ j < k ∧ minor3 g i j k < 0) ∨
      ∃ τ : Fin 4 → Option ℝ, (∀ k c, τ k = some c → 0 < c) ∧ 0 < GR ℓ (Mfam ℓ g τ) ∧
        ∀ β ∈ Δ4, rho0sq ℓ ≤ qR (Mfam ℓ g τ) β) :
    0 ≤ ∫ p in convexHull ℝ (insert 0 (range v)) ∩ closedBall 0 1, f5 ℓ ‖p‖ := by
  have hℓ0 : 0 < ℓ := by linarith
  have hρ : 0 < rho0sq ℓ := aux_sx_rho0sq_pos hℓ hℓτ
  have hℓ2 : ℓ ^ 2 < 4 / 3 := by
    have := tau_five_sq_lt_four_thirds
    nlinarith
  have hgap : ∀ k, 0 < rk2 k - ℓ ^ 2 := fun k => by
    have := four_thirds_le_rk2 k; linarith
  -- (1) radii and unit directions
  obtain ⟨t, ht_def⟩ : ∃ t : Fin 4 → ℝ, t = fun k => ‖v k‖ := ⟨_, rfl⟩
  have htk : ∀ k, t k = ‖v k‖ := fun k => by rw [ht_def]
  have ht : ∀ k, 0 < t k := by
    intro k
    have h1 : 0 < ‖v k‖ ^ 2 := by have := hR k; have := hgap k; linarith
    rw [htk]
    by_contra h
    push Not at h
    have h0 : ‖v k‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0] at h1; norm_num at h1
  have haR_le : ∀ k, aR ℓ k ≤ t k := by
    intro k
    unfold aR
    rw [htk, ← Real.sqrt_sq (norm_nonneg (v k))]
    exact Real.sqrt_le_sqrt (by linarith [hR k])
  have haR_pos : ∀ k, 0 < aR ℓ k := fun k => Real.sqrt_pos.2 (hgap k)
  obtain ⟨u, hu_def⟩ : ∃ u : Fin 4 → W, u = fun k => (t k)⁻¹ • v k := ⟨_, rfl⟩
  have huk : ∀ k, u k = (t k)⁻¹ • v k := fun k => by rw [hu_def]
  have hu : ∀ k, ‖u k‖ = 1 := by
    intro k
    rw [huk, norm_smul, norm_inv, Real.norm_of_nonneg (ht k).le, ← htk, inv_mul_cancel₀ (ht k).ne']
  have hinner : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫ / (t i * t j) := by
    intro i j
    rw [huk, huk, real_inner_smul_left, real_inner_smul_right]
    field_simp
  -- (VI) in the form `t i ≤ t j · ⟪u i, u j⟫`
  have hA : ∀ i j, i < j → t i ≤ t j * ⟪u i, u j⟫ := by
    intro i j hij
    rw [hinner, show t j * (⟪v i, v j⟫ / (t i * t j)) = ⟪v i, v j⟫ / t i by
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (ht i).ne' (ht j).ne') (ht i).ne']
      ring, le_div_iff₀ (ht i)]
    have := hVI i j hij
    rw [← htk] at this
    nlinarith
  have hpos_lt : ∀ i j, i < j → 0 < ⟪u i, u j⟫ := by
    intro i j hij
    have h := hA i j hij
    have hi := ht i
    have hj := ht j
    by_contra hneg
    push Not at hneg
    nlinarith
  have hpos : ∀ i j, i ≠ j → 0 < ⟪u i, u j⟫ := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpos_lt i j h
    · rw [real_inner_comm]; exact hpos_lt j i h
  have hle1 : ∀ i j, ⟪u i, u j⟫ ≤ 1 := by
    intro i j
    have := real_inner_le_norm (u i) (u j)
    rwa [hu, hu, one_mul] at this
  obtain ⟨g, hg_def⟩ : ∃ g : Fin 6 → ℝ, g = gram6 u := ⟨_, rfl⟩
  have hgu : ∀ i j, gOf g i j = ⟪u i, u j⟫ := fun i j => by rw [hg_def]; exact gOf_gram6 hu i j
  have hg : ∀ p, 0 < g p ∧ g p ≤ 1 := by
    intro p
    have hgp : g p = ⟪u (pairOf p).1, u (pairOf p).2⟫ := by rw [hg_def]; rfl
    rw [hgp]
    exact ⟨hpos _ _ (aux_sx_pairOf_ne p), hle1 _ _⟩
  -- (2) the certificate
  obtain ⟨τ, hτpos, hG, hcl⟩ : ∃ τ : Fin 4 → Option ℝ, (∀ k c, τ k = some c → 0 < c) ∧
      0 < GR ℓ (Mfam ℓ g τ) ∧ ∀ β ∈ Δ4, rho0sq ℓ ≤ qR (Mfam ℓ g τ) β := by
    rcases hcert' g hg with ⟨i, j, k, -, -, hneg⟩ | h
    · exact absurd hneg (not_lt.2 (hg_def ▸ minor3_gram6_nonneg hu i j k))
    · exact h
  -- (3) `tmin ℓ g ≤ t`
  have hstep : ∀ i k, i < k → ∀ x, x ≤ t i → x / gOf g i k ≤ t k := by
    intro i k hik x hx
    rw [hgu, div_le_iff₀ (hpos_lt i k hik)]
    exact hx.trans (hA i k hik)
  have h0 : tmin0 ℓ ≤ t 0 := haR_le 0
  have h1 : tmin1 ℓ g ≤ t 1 := max_le (haR_le 1) (hstep 0 1 (by decide) _ h0)
  have h2 : tmin2 ℓ g ≤ t 2 :=
    max_le (haR_le 2) (max_le (hstep 0 2 (by decide) _ h0) (hstep 1 2 (by decide) _ h1))
  have h3 : tmin3 ℓ g ≤ t 3 :=
    max_le (haR_le 3) (max_le (hstep 0 3 (by decide) _ h0)
      (max_le (hstep 1 3 (by decide) _ h1) (hstep 2 3 (by decide) _ h2)))
  have htmin_le : ∀ k, tmin ℓ g k ≤ t k := by
    intro k; fin_cases k
    exacts [h0, h1, h2, h3]
  have htmin_pos : ∀ k, 0 < tmin ℓ g k := by
    intro k; fin_cases k
    · exact haR_pos 0
    · exact (haR_pos 1).trans_le (le_max_left _ _)
    · exact (haR_pos 2).trans_le (le_max_left _ _)
    · exact (haR_pos 3).trans_le (le_max_left _ _)
  -- (4) the capped radii
  obtain ⟨t', ht'_def⟩ : ∃ t' : Fin 4 → ℝ, t' = tcap τ (tmin ℓ g) := ⟨_, rfl⟩
  have ht'pos : ∀ k, 0 < t' k := by
    intro k
    rw [ht'_def]
    unfold tcap
    rcases h : τ k with _ | c
    · exact htmin_pos k
    · exact lt_min (htmin_pos k) (hτpos k c h)
  have ht'le : ∀ k, t' k ≤ t k := fun k => by
    rw [ht'_def]; exact (tcap_le _ _ k).trans (htmin_le k)
  -- (5) the shrunk simplex `w' k = s k • v k = t' k • u k`
  obtain ⟨s, hs_def⟩ : ∃ s : Fin 4 → ℝ, s = fun k => t' k / t k := ⟨_, rfl⟩
  have hsk : ∀ k, s k = t' k / t k := fun k => by rw [hs_def]
  have hs0 : ∀ k, 0 < s k := fun k => by rw [hsk]; exact div_pos (ht'pos k) (ht k)
  have hs1 : ∀ k, s k ≤ 1 := fun k => by rw [hsk]; exact (div_le_one (ht k)).2 (ht'le k)
  have hsw : ∀ k, s k • v k = t' k • u k := by
    intro k
    rw [huk, smul_smul, hsk, div_eq_mul_inv]
  have hgram : gramOf (fun k => s k • v k) = Mfam ℓ g τ := by
    funext i j
    simp only [gramOf, Mfam]
    rw [hsw i, hsw j, real_inner_smul_left, real_inner_smul_right, hgu, ← ht'_def]
    ring
  have hfun : ∀ β : Fin 4 → ℝ, ‖∑ k, β k • (s k • v k)‖ ^ 2 = qR (Mfam ℓ g τ) β := by
    intro β
    rw [← hgram]
    exact norm_sum_smul_sq (fun k => s k • v k) β
  have hcl' : ∀ β ∈ Δ4, rho0sq ℓ ≤ ‖∑ k, β k • (s k • v k)‖ ^ 2 := by
    intro β hβ
    rw [hfun]
    exact hcl β hβ
  -- (6) Lemma C and the scale-free form
  have hLC := lemmaC hfr hℓ hℓτ hs0 hs1 hcl'
  have hw : ∀ x ∈ T3, 0 < ‖∑ k, bary x k • (fun k => s k • v k) k‖ := by
    intro x hx
    have h := hρ.trans_le (hcl' _ (bary_mem_Δ4 hx))
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at h
    norm_num at h
  obtain ⟨c, hc, heq⟩ := integral_cone_eq hfr hℓ0 hw
  have hint : (∫ x in T3, hK ℓ (‖∑ k, bary x k • (fun k => s k • v k) k‖ ^ 2)) =
      GR ℓ (Mfam ℓ g τ) / 6 := by
    simp only [hfun]
    unfold GR
    ring
  calc (0 : ℝ) ≤ c * (GR ℓ (Mfam ℓ g τ) / 6) := mul_nonneg hc (by linarith)
    _ = ∫ p in convexHull ℝ (insert 0 (range fun k => s k • v k)) ∩ closedBall 0 1,
          f5 ℓ ‖p‖ := by rw [heq, hint]
    _ ≤ _ := hLC

/-- **`CertOK` without cap positivity is vacuous.** For `ℓ ≥ 1` and every `g ≥ 0`, the constant
negative cap `τ ≡ some (-2)` is a witness: every capped radius is `min (tmin k) (-2) = -2`
(`tmin ≥ 0`), so `Mfam = 4 · gOf g`, `qR ≥ 4 Σ β_k² ≥ (Σ β_k)² = 1 > ρ₀²` on `Δ4`, and the
integrand of `GR` is `h_ℓ(q) = N₅(1; ℓ)/q² > 0` on `T3`. Hence `simplex_integral_nonneg`'s
`hcert` holds for every `ℓ ∈ [1, τ₅)` and carries no certificate content. -/
theorem aux_sx_certOK_negCap {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {g : Fin 6 → ℝ} (hg : ∀ k, 0 ≤ g k) :
    CertOK ℓ g := by
  have hℓ0 : 0 < ℓ := by linarith
  have htmin : ∀ k, 0 ≤ tmin ℓ g k := by
    intro k; fin_cases k
    · exact Real.sqrt_nonneg _
    · exact (Real.sqrt_nonneg _).trans (le_max_left _ _)
    · exact (Real.sqrt_nonneg _).trans (le_max_left _ _)
    · exact (Real.sqrt_nonneg _).trans (le_max_left _ _)
  set τ : Fin 4 → Option ℝ := fun _ => some (-2) with hτ
  have hcap : ∀ k, tcap τ (tmin ℓ g) k = -2 := by
    intro k
    unfold tcap
    exact min_eq_right (by linarith [htmin k])
  have hM : ∀ i j, Mfam ℓ g τ i j = 4 * gOf g i j := by
    intro i j; unfold Mfam; rw [hcap, hcap]; ring
  have hq : ∀ β ∈ Δ4, 1 ≤ qR (Mfam ℓ g τ) β := by
    rintro β ⟨hβ0, hβ1⟩
    have hterm : ∀ i j, (if i = j then 4 * β i ^ 2 else 0) ≤ β i * β j * Mfam ℓ g τ i j := by
      intro i j
      rw [hM]
      split_ifs with h
      · subst h; rw [gOf_self]; nlinarith
      · refine mul_nonneg (mul_nonneg (hβ0 i) (hβ0 j)) ?_
        unfold gOf; simp only [h, ↓reduceIte]; linarith [hg (pidxF i j)]
    calc (1 : ℝ) ≤ ∑ i, 4 * β i ^ 2 := by
          rw [Fin.sum_univ_four] at hβ1 ⊢
          nlinarith [sq_nonneg (β 0 - β 1), sq_nonneg (β 0 - β 2), sq_nonneg (β 0 - β 3),
            sq_nonneg (β 1 - β 2), sq_nonneg (β 1 - β 3), sq_nonneg (β 2 - β 3)]
      _ = ∑ i, ∑ j, (if i = j then 4 * β i ^ 2 else 0) := by simp
      _ ≤ qR (Mfam ℓ g τ) β :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  right
  refine ⟨τ, ?_, fun β hβ => (rho0sq_lt_one hℓ).le.trans (hq β hβ)⟩
  set M := Mfam ℓ g τ with hMdef
  have hqT : ∀ x ∈ T3, 1 ≤ qR M (bary x) := fun x hx => hq _ (bary_mem_Δ4 hx)
  have hfpos : ∀ x ∈ T3, 0 < hK ℓ (qR M (bary x)) := by
    intro x hx
    rw [hK_eq_of_one_le (hqT x hx)]
    have := hqT x hx
    exact div_pos (Nprofile_five_one_pos hℓ) (by positivity)
  have hcont : Continuous fun x : Fin 3 → ℝ => qR M (bary x) := by
    unfold qR
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((((continuous_apply i).comp aux_sf_continuous_bary).mul
        ((continuous_apply j).comp aux_sf_continuous_bary)).mul continuous_const)
  have hint : IntegrableOn (fun x => hK ℓ (qR M (bary x))) T3 :=
    ((continuousOn_hK hℓ0).comp hcont.continuousOn fun x hx =>
      (show (0 : ℝ) < qR M (bary x) by linarith [hqT x hx])).integrableOn_compact
      aux_sf_isCompact_T3
  have hnn : 0 ≤ᵐ[volume.restrict T3] fun x => hK ℓ (qR M (bary x)) :=
    ae_restrict_of_forall_mem aux_sf_measurableSet_T3 fun x hx => (hfpos x hx).le
  set O : Set (Fin 3 → ℝ) := {x | 0 < x 2} ∩ {x | x 2 < x 1} ∩ {x | x 1 < x 0} ∩ {x | x 0 < 1}
    with hO
  have hOopen : IsOpen O :=
    (((isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) (continuous_apply 1))).inter
      (isOpen_lt (continuous_apply 1) (continuous_apply 0))).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  have hOne : O.Nonempty := ⟨![3 / 4, 1 / 2, 1 / 4], by simp [hO]; norm_num⟩
  have hOsub : O ⊆ Function.support (fun x => hK ℓ (qR M (bary x))) ∩ T3 := by
    rintro x ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    have hx : x ∈ T3 := ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2, le_of_lt h3⟩
    exact ⟨(hfpos x hx).ne', hx⟩
  have hpos : 0 < ∫ x in T3, hK ℓ (qR M (bary x)) :=
    (setIntegral_pos_iff_support_of_nonneg_ae hnn hint).2
      ((hOopen.measure_pos volume hOne).trans_le (measure_mono hOsub))
  unfold GR
  positivity

/-- **Per simplex.** The certificate hypothesis is `CertOK'` (with cap positivity): with the
bare `CertOK` (`Family.lean`) it would carry no information, since the constant negative cap
`τ ≡ some (-2)` witnesses `CertOK` at every `g ≥ 0` (`aux_sx_certOK_negCap`). -/
theorem simplex_integral_nonneg (hfr : Module.finrank ℝ W = 4) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hℓτ : ℓ < tau 5) {v : Fin 4 → W} (hVI : ∀ i j, i < j → ‖v i‖ ^ 2 ≤ ⟪v i, v j⟫)
    (hR : ∀ k, rk2 k ≤ ℓ ^ 2 + ‖v k‖ ^ 2)
    (hcert : ∀ g : Fin 6 → ℝ, (∀ k, 0 < g k ∧ g k ≤ 1) → CertOK' ℓ g) :
    0 ≤ ∫ p in convexHull ℝ (insert 0 (range v)) ∩ closedBall 0 1, f5 ℓ ‖p‖ :=
  aux_sx_simplex_integral_nonneg' hfr hℓ hℓτ hVI hR hcert

/-! ### Axiom audit -/

/--
info: 'Sausage.Trk.aux_sx_simplex_integral_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms aux_sx_simplex_integral_nonneg'

/-- info: 'Sausage.Trk.aux_sx_certOK_negCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms aux_sx_certOK_negCap

end Sausage.Trk
