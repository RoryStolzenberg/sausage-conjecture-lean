import SausageLean.Trk.DissectSum
import SausageLean.Trk.Simplex
import SausageLean.Trk.Enclosure4
import SausageLean.Trk.Cover
import SausageLean.DeepHull

/-!
# The near part at `d = 5` from the certificate: `near_part_nonneg_five_of_certs`

The `d = 5` case of `thm:ball`'s proof, which the paper does not label separately: `I_b ≥ 0` for
every facet of every cell (`prop:facet-general`), from the certificate `lem:d5-cert`
(Supplement S.1, the branch-and-bound of `ssec:bnb`), by a route different from the paper's
`lem:innermost` + `lem:cap`. Cases (a) `ℓ ≥ τ₅` and (b) foot `∉ H` are
`NearPart.lean`'s. Case (c): the facet rows of
`Deep/Bridge.lean` plus eight artificial rows `⟨p, ±e_j⟩ ≤ 1` (`e_j` the standard orthonormal basis
of the wall `W`) form a BOUNDED row system `rows'` with `rows' ∩ B(0,1) = nearBase`; the
dissection sum (`integral_rows_nonneg`) reduces `I_b ≥ 0` to the simplex of each flag (the
Rogers flags of `ssec:rogers`); a flag that is
not live or affinely dependent contributes `0`; a live affinely independent flag has `c₁ = 0`
(`vert_zero_of_mem`), (VI) (`eq:VI`) along the flag (`inner_vert_nonneg`), and (R) (`eq:R`,
`lem:circum`) from `Circum.tight_bound`
(`k + 1` distinct claimant rows tight at `c_{k+2}`) or from an artificial row (`‖p‖ ≥ 1`); then
`simplex_integral_nonneg` with `CertOK'` from the covering leaf (`leaf_certOK'`).
Lane `leantrk`, 2026-10-07.
-/

open Set MeasureTheory Metric

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

open Sausage.Deep

section Truncation

variable {d : ℕ} (c b : E d)

/-- The artificial row index: a basis vector of the wall and a sign. -/
abbrev ArtIdx (c b : E d) := Fin (Module.finrank ℝ (ℝ ∙ dir c b)ᗮ) × Bool

/-- The artificial row normals `±e_j`. -/
def artM (j : ArtIdx c b) : (ℝ ∙ dir c b)ᗮ :=
  (if j.2 then (1 : ℝ) else -1) • stdOrthonormalBasis ℝ (ℝ ∙ dir c b)ᗮ j.1

/-- The truncated row normals: the claimant rows, then the artificial ones. -/
def rowM' : E d ⊕ ArtIdx c b → (ℝ ∙ dir c b)ᗮ := Sum.elim (rowM c b) (artM c b)

/-- The truncated row bounds. -/
def rowH' : E d ⊕ ArtIdx c b → ℝ := Sum.elim (rowH c b) fun _ => 1

/-- The truncated row indices. -/
def rowIdx' (C : Finset (E d)) : Finset (E d ⊕ ArtIdx c b) :=
  (rowIdx C c b).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

variable {c b}

theorem norm_artM (j : ArtIdx c b) : ‖artM c b j‖ = 1 := by
  unfold artM
  rw [norm_smul, (stdOrthonormalBasis ℝ _).orthonormal.1 j.1]
  split_ifs <;> simp

theorem mem_rowIdx'_iff {C : Finset (E d)} {i : E d ⊕ ArtIdx c b} :
    i ∈ rowIdx' c b C ↔ (∃ b' ∈ rowIdx C c b, i = Sum.inl b') ∨ ∃ j, i = Sum.inr j := by
  simp [rowIdx', Finset.mem_map, eq_comm]

/-- A point tight for an artificial row has `‖p‖ ≥ 1`. -/
theorem one_le_norm_of_tight_art {j : ArtIdx c b} {p : (ℝ ∙ dir c b)ᗮ}
    (h : tight (rowM' c b) (rowH' c b) (Sum.inr j) p) : 1 ≤ ‖p‖ := by
  unfold tight rowM' rowH' at h
  simp only [Sum.elim_inr] at h
  have := abs_real_inner_le_norm p (artM c b j)
  rw [norm_artM, mul_one, h] at this
  simpa using this

/-- The truncated rows are bounded: `‖p‖² = Σ_j ⟨p, e_j⟩² ≤ finrank W`. -/
theorem isBounded_rows' (C : Finset (E d)) :
    Bornology.IsBounded (rows (rowIdx' c b C) (rowM' c b) (rowH' c b)) := by
  set W := (ℝ ∙ dir c b)ᗮ
  set e := stdOrthonormalBasis ℝ W
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨Real.sqrt (Module.finrank ℝ W), fun p hp => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hcoord : ∀ j, |⟪p, e j⟫| ≤ 1 := by
    intro j
    have h1 := hp (Sum.inr (j, true)) (mem_rowIdx'_iff.2 (Or.inr ⟨_, rfl⟩))
    have h2 := hp (Sum.inr (j, false)) (mem_rowIdx'_iff.2 (Or.inr ⟨_, rfl⟩))
    simp only [rowM', rowH', Sum.elim_inr, artM, Bool.false_eq_true, ↓reduceIte, one_smul,
      inner_smul_right, one_mul, neg_mul] at h1 h2
    have h1' : ⟪p, e j⟫ ≤ 1 := h1
    have h2' : -⟪p, e j⟫ ≤ 1 := h2
    exact abs_le.2 ⟨by linarith, h1'⟩
  have hsq : ‖p‖ ^ 2 = ∑ j, ⟪p, e j⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner p p]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (e j) p, sq]
  have : ‖p‖ ^ 2 ≤ Module.finrank ℝ W := by
    rw [hsq]
    calc ∑ j, ⟪p, e j⟫ ^ 2 ≤ ∑ _j : Fin (Module.finrank ℝ W), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := hcoord j
          nlinarith [abs_nonneg ⟪p, e j⟫, sq_abs ⟪p, e j⟫]
      _ = Module.finrank ℝ W := by simp
  rw [← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt this

/-- The truncated rows within the unit ball are the near base. -/
theorem rows'_inter_ball (C : Finset (E d)) (hc : c ∈ C) :
    rows (rowIdx' c b C) (rowM' c b) (rowH' c b) ∩ closedBall 0 1 = nearBase C c b := by
  rw [nearBase_eq_base C hc b]
  ext p
  simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_base_iff, mem_rows_iff]
  constructor
  · rintro ⟨hrows, hp1⟩
    refine ⟨hp1, fun b' hb' => ?_⟩
    have := hrows (Sum.inl b') (mem_rowIdx'_iff.2 (Or.inl ⟨b', hb', rfl⟩))
    simpa [rowM', rowH'] using this
  · rintro ⟨hp1, hrows⟩
    refine ⟨fun i hi => ?_, hp1⟩
    rcases mem_rowIdx'_iff.1 hi with ⟨b', hb', rfl⟩ | ⟨j, rfl⟩
    · simpa [rowM', rowH'] using hrows b' hb'
    · simp only [rowM', rowH', Sum.elim_inr]
      have := abs_real_inner_le_norm p (artM c b j)
      rw [norm_artM, mul_one] at this
      exact (le_abs_self _).trans (this.trans hp1)

theorem zero_mem_rows' {C : Finset (E d)} (hc : c ∈ C) (hf : wallFoot c b ∈ voronoiCell C c) :
    (0 : (ℝ ∙ dir c b)ᗮ) ∈ rows (rowIdx' c b C) (rowM' c b) (rowH' c b) := by
  have h0 : (0 : (ℝ ∙ dir c b)ᗮ) ∈ rows (rowIdx C c b) (rowM c b) (rowH c b) :=
    (wallFoot_add_mem_voronoiCell_iff C hc b 0).1 (by simpa using hf)
  intro i hi
  rcases mem_rowIdx'_iff.1 hi with ⟨b', hb', rfl⟩ | ⟨j, rfl⟩
  · exact h0 b' hb'
  · simp [rowM', rowH']

end Truncation

/-- The first vertex and the rest: `range (vertF L) = insert (vert L 0) (range fun k : Fin 4 => vert L (k + 1))`. -/
theorem range_vertF_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (m : ι → W) (h : ι → ℝ) (L : Fin 4 → ι) :
    range (vertF s m h L) = insert (vert s m h L 0) (range fun k : Fin 4 => vert s m h L (k + 1)) := by
  ext x
  simp only [mem_range, mem_insert_iff, vertF]
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, by simp⟩) k
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k.succ, by simp⟩

/-- **The near part at `d = 5` from the certificate** (`thm:ball` at `d = 5`, `lem:d5-cert`).
Paper: `lem:d5-cert`. -/
theorem near_part_nonneg_five_of_certs (leaves : List LeafCert)
    (hcover : ∀ (ℓ : ℝ) (g : Fin 6 → ℝ), 1 ≤ ℓ → ℓ ≤ 1134 / 1000 → (∀ k, 0 ≤ g k ∧ g k ≤ 1) →
      ∃ L ∈ leaves, L.box.Mem ℓ g)
    (hall : ∀ L ∈ leaves, L.Holds) {C : Finset (E 5)} (hC : IsPacking C) {c : E 5} (hc : c ∈ C)
    {b : E 5} (hb : b ∈ claimants C c) : 0 ≤ nearIntegral 5 C c b := by
  classical
  have hbc : b ≠ c := (Finset.mem_filter.1 hb).2.2.1
  have hℓ1 := one_le_wallDist hC hc hb
  have hℓ0 : 0 < wallDist c b := by linarith
  rcases le_or_gt (tau 5) (wallDist c b) with hτ | hτ
  · exact nearIntegral_nonneg_of_tau_le (by norm_num) C c b hτ
  have hτ2 := tau_five_sq_lt_four_thirds
  have hℓ2 : wallDist c b ^ 2 < tau 5 ^ 2 := pow_lt_pow_left₀ hτ hℓ0.le two_ne_zero
  -- the integrand is `f5`
  have hint : ∀ p : (ℝ ∙ dir c b)ᗮ,
      (1 - T 5 * ((dist b c / 2) ^ 2 + ‖p‖ ^ 2) ^ (-(5 : ℕ) / 2 : ℝ)) = f5 (wallDist c b) ‖p‖ := by
    intro p; simp [f5, wallDist]
  by_cases hf : wallFoot c b ∈ voronoiCell C c
  swap
  · rw [nearIntegral_eq]
    refine setIntegral_nonneg (measurableSet_nearBase C c b) fun p hp => ?_
    have hp2 := rho2_le_norm_of_wallFoot_not_mem hC hc hb hf hp.2
    have : rho2 (wallDist c b) ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp2 2
    have hρ : wallDist c b ^ 2 + rho2 (wallDist c b) ^ 2 = 4 / 3 := by
      unfold rho2; rw [Real.sq_sqrt (by linarith)]; ring
    exact near_integrand_nonneg (ℓ := wallDist c b) (by norm_num) (by nlinarith)
  -- case (c): the truncated rows
  set ℓ := wallDist c b with hℓdef
  set W := (ℝ ∙ dir c b)ᗮ
  set s := rowIdx' c b C
  set m := rowM' c b
  set h := rowH' c b
  have hfr : Module.finrank ℝ W = 4 :=
    finrank_orthogonal_singleton (by norm_num) (ne_zero_of_norm_eq_one (norm_dir hbc))
  have hb' : Bornology.IsBounded (rows s m h) := isBounded_rows' C
  have h0 : (0 : W) ∈ rows s m h := zero_mem_rows' hc hf
  have hfcont : Continuous fun p : W => f5 ℓ ‖p‖ := by
    unfold f5
    exact continuous_const.sub (continuous_const.mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun p =>
        Or.inl (add_pos_of_pos_of_nonneg (pow_pos hℓ0 2) (sq_nonneg _)).ne'))
  have hfint : IntegrableOn (fun p : W => f5 ℓ ‖p‖) (rows s m h) :=
    hfcont.continuousOn.integrableOn_compact
      ((Metric.isCompact_iff_isClosed_bounded).2 ⟨by rw [← face_empty]; exact isClosed_face _ _ _ _, hb'⟩)
  rw [nearIntegral_eq, ← rows'_inter_ball C hc]
  simp_rw [hint]
  refine integral_rows_nonneg hfr hb' measurableSet_closedBall hfint fun L hL => ?_
  -- per flag
  by_cases hlive : Live s m h L
  swap
  · rw [simplex_eq_empty_of_not_live hlive]; simp
  by_cases hind : AffineIndependent ℝ (vertF s m h L)
  swap
  · have hnull := volume_simplex_eq_zero_of_not_affineIndependent hfr hind
    rw [setIntegral_measure_zero _ (measure_mono_null inter_subset_left hnull)]
  -- a live affinely independent flag
  have hinj : Function.Injective L := injective_of_affineIndependent hlive hind
  set v : Fin 4 → W := fun k => vert s m h L (k + 1) with hvdef
  have hv0 : vert s m h L 0 = 0 := vert_zero_of_mem L h0
  have hsimp : simplex s m h L = convexHull ℝ (insert 0 (range v)) := by
    rw [simplex_eq_of_live hlive, range_vertF_eq, hv0]
  rw [hsimp]
  -- (VI)
  have hVI : ∀ i j : Fin 4, i < j → ‖v i‖ ^ 2 ≤ ⟪v i, v j⟫ := by
    intro i j hij
    have := inner_vert_nonneg hlive (k := (i : ℕ) + 1) (j := (j : ℕ) + 1) (by omega) (by omega)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at this
    simp only [hvdef]
    linarith
  -- (R)
  have hR : ∀ k : Fin 4, rk2 k ≤ ℓ ^ 2 + ‖v k‖ ^ 2 := by
    intro k
    have hcard : (pref L ((k : ℕ) + 1)).card = (k : ℕ) + 1 :=
      card_pref_of_injective hinj (by omega)
    have htight : ∀ i ∈ pref L ((k : ℕ) + 1), tight m h i (v k) :=
      fun i hi => tight_vert hlive (by omega) hi
    have hsub : pref L ((k : ℕ) + 1) ⊆ s := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := (mem_pref_iff L).1 hi
      exact mem_flags_iff.1 hL j
    by_cases hart : ∃ j, Sum.inr j ∈ pref L ((k : ℕ) + 1)
    · obtain ⟨j, hj⟩ := hart
      have h1 := one_le_norm_of_tight_art (htight _ hj)
      have := rk2_le k
      nlinarith
    · push Not at hart
      -- every row of the prefix is a claimant row: `k + 1` distinct claimants, (R_{k+1})
      set B : Finset (E 5) :=
        (pref L ((k : ℕ) + 1)).preimage Sum.inl Sum.inl_injective.injOn with hBdef
      have hmemB : ∀ b', b' ∈ B ↔ Sum.inl b' ∈ pref L ((k : ℕ) + 1) := fun b' =>
        Finset.mem_preimage
      have hBcard : B.card = (k : ℕ) + 1 := by
        rw [← hcard, hBdef, Finset.card_preimage]
        congr 1
        apply Finset.filter_true_of_mem
        intro i hi
        rcases i with b' | j
        · exact ⟨b', rfl⟩
        · exact absurd hi (hart j)
      have hBsub : B ⊆ rowIdx C c b := by
        intro b' hb'
        have hi := hsub ((hmemB b').1 hb')
        rcases mem_rowIdx'_iff.1 hi with ⟨b'', hb'', he⟩ | ⟨j, he⟩
        · obtain rfl := Sum.inl_injective he
          exact hb''
        · exact absurd he (by simp)
      have hp : ∀ b' ∈ B, tight (rowM c b) (rowH c b) b' (v k) := by
        intro b' hb'
        have := htight _ ((hmemB b').1 hb')
        simpa [tight, m, h, rowM', rowH'] using this
      have hbd := tight_bound hC hc hb hBsub hp
      rw [hBcard] at hbd
      rw [rk2_eq]
      push_cast at hbd ⊢
      convert hbd using 2 <;> ring

  -- the certificate
  have hcert : ∀ g : Fin 6 → ℝ, (∀ k, 0 < g k ∧ g k ≤ 1) → CertOK' ℓ g := by
    intro g hg
    have hℓ1134 : ℓ ≤ 1134 / 1000 := hτ.le.trans tau_five_le
    obtain ⟨L', hL', hmem⟩ := hcover ℓ g hℓ1 hℓ1134 fun k => ⟨(hg k).1.le, (hg k).2⟩
    exact leaf_certOK' L' (hall L' hL') hmem hℓ1 hτ hg
  exact simplex_integral_nonneg hfr hℓ1 hτ hVI hR hcert

/-! ### Axiom audit -/

/-- info: 'Sausage.Trk.near_part_nonneg_five_of_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms near_part_nonneg_five_of_certs

end Sausage.Trk
