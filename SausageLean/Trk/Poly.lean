import SausageLean.Deep.Model

/-!
# Polytopes given by rows: faces, nearest points, ray exits, affine dimension, flags
(`ssec:rogers`)

The objects of Rogers' dissection, re-cast so that no face lattice is needed:

* `face s m h E` — the rows `⟨p, m i⟩ ≤ h i` (`i ∈ s`) with equality on `E`;
* `np K` — the point of `K` nearest the origin (exists for `K` nonempty and closed in a
  finite-dimensional space; unique for `K` convex, with the variational inequality
  `⟪np K, w − np K⟫ ≥ 0` — (VI));
* `exists_exit` — from a point `c` of a bounded face, the ray through another point `y` of the
  face leaves it at a point `c + t(y − c)`, `t ≥ 1`, tight for a row of POSITIVE slope
  `⟪y − c, m i⟫ > 0` (so `⟪c, m i⟫ < h i`);
* `adim K` — the dimension of the affine span; it DROPS when a convex set is cut by a hyperplane
  not containing one of its points (`adim_inter_lt`), and a set of `adim < dim W` is null;
* flags `L : Fin n → ι`, prefixes `pref L k`, vertices `vert L k = np (face (pref L k))`,
  `simplex L` (empty unless every face is nonempty: `Live`), `flags n s = s^n`.

The dissection theorems themselves are `Trk/DissectCover.lean` (every point of `rows` is in some
`simplex L`), `Trk/DissectDisjoint.lean` (distinct simplices meet in a null set) and
`Trk/DissectSum.lean` (the integral over `rows ∩ B` is the sum over the distinct simplices).
Lane `leantrk`, 2026-10-07. Helper: `leantrk-poly` (everything marked `sorry` here).
-/

open Set MeasureTheory

open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Trk

open Sausage.Deep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {ι : Type*}

/-! ### Faces -/

/-- The face of the rows `s` cut by the equality rows `E`. -/
def face (s : Finset ι) (m : ι → W) (h : ι → ℝ) (E : Finset ι) : Set W :=
  {p | p ∈ rows s m h ∧ ∀ i ∈ E, tight m h i p}

theorem mem_face_iff {s : Finset ι} {m : ι → W} {h : ι → ℝ} {E : Finset ι} {p : W} :
    p ∈ face s m h E ↔ p ∈ rows s m h ∧ ∀ i ∈ E, tight m h i p := Iff.rfl

theorem face_empty (s : Finset ι) (m : ι → W) (h : ι → ℝ) : face s m h ∅ = rows s m h := by
  ext p; simp [face]

theorem face_subset_rows (s : Finset ι) (m : ι → W) (h : ι → ℝ) (E : Finset ι) :
    face s m h E ⊆ rows s m h := fun _ hp => hp.1

theorem face_anti (s : Finset ι) (m : ι → W) (h : ι → ℝ) {E E' : Finset ι} (hE : E ⊆ E') :
    face s m h E' ⊆ face s m h E :=
  fun _ hp => ⟨hp.1, fun i hi => hp.2 i (hE hi)⟩

theorem face_insert [DecidableEq ι] (s : Finset ι) (m : ι → W) (h : ι → ℝ) (E : Finset ι)
    (i : ι) : face s m h (insert i E) = face s m h E ∩ {p | tight m h i p} := by
  ext p; simp only [face, mem_setOf_eq, mem_inter_iff, Finset.mem_insert, forall_eq_or_imp]
  tauto

theorem convex_face (s : Finset ι) (m : ι → W) (h : ι → ℝ) (E : Finset ι) :
    Convex ℝ (face s m h E) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 : ⟪p, m i⟫ ≤ h i := hp.1 i hi
    have h2 : ⟪q, m i⟫ ≤ h i := hq.1 i hi
    show ⟪a • p + b • q, m i⟫ ≤ h i
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc a * ⟪p, m i⟫ + b * ⟪q, m i⟫ ≤ a * h i + b * h i :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = h i := by rw [← add_mul, hab, one_mul]
  · have h1 : ⟪p, m i⟫ = h i := hp.2 i hi
    have h2 : ⟪q, m i⟫ = h i := hq.2 i hi
    show ⟪a • p + b • q, m i⟫ = h i
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
    linear_combination (h i) * hab

theorem isClosed_face (s : Finset ι) (m : ι → W) (h : ι → ℝ) (E : Finset ι) :
    IsClosed (face s m h E) := by
  have hrw : face s m h E =
      (⋂ i ∈ s, {p : W | ⟪p, m i⟫ ≤ h i}) ∩ ⋂ i ∈ E, {p : W | ⟪p, m i⟫ = h i} := by
    ext p; simp [face, rows, tight, Set.mem_iInter]
  rw [hrw]
  refine (isClosed_biInter fun i _ => ?_).inter (isClosed_biInter fun i _ => ?_)
  · exact isClosed_le (continuous_id.inner continuous_const) continuous_const
  · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

/-! ### The nearest point -/

/-- The point of `K` nearest the origin, when one exists; `0` otherwise. -/
def np (K : Set W) : W := by
  classical exact if hK : ∃ v ∈ K, ∀ w ∈ K, ‖v‖ ≤ ‖w‖ then Classical.choose hK else 0

section np

variable [FiniteDimensional ℝ W] {K : Set W}

/-- A nonempty closed set of a finite-dimensional space has a point nearest the origin. -/
theorem exists_norm_min (hne : K.Nonempty) (hcl : IsClosed K) : ∃ v ∈ K, ∀ w ∈ K, ‖v‖ ≤ ‖w‖ := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hc : IsCompact (K ∩ Metric.closedBall 0 ‖k₀‖) :=
    (isCompact_closedBall (0 : W) _).inter_left hcl
  obtain ⟨v, hv, hmin⟩ :=
    hc.exists_isMinOn ⟨k₀, hk₀, mem_closedBall_zero_iff.2 le_rfl⟩ continuous_norm.continuousOn
  have hmin' := isMinOn_iff.1 hmin
  refine ⟨v, hv.1, fun w hw => ?_⟩
  by_cases hwb : ‖w‖ ≤ ‖k₀‖
  · exact hmin' w ⟨hw, mem_closedBall_zero_iff.2 hwb⟩
  · have := hmin' k₀ ⟨hk₀, mem_closedBall_zero_iff.2 le_rfl⟩
    linarith

theorem np_mem (hne : K.Nonempty) (hcl : IsClosed K) : np K ∈ K := by
  have hK := exists_norm_min hne hcl
  unfold np; split_ifs
  exact (Classical.choose_spec hK).1

theorem norm_np_le (hne : K.Nonempty) (hcl : IsClosed K) {w : W} (hw : w ∈ K) : ‖np K‖ ≤ ‖w‖ := by
  have hK := exists_norm_min hne hcl
  unfold np; split_ifs
  exact (Classical.choose_spec hK).2 w hw

omit [FiniteDimensional ℝ W] in
/-- The variational inequality at any norm minimiser of a convex set. -/
private lemma aux_pl_vi (hcv : Convex ℝ K) {v : W} (hv : v ∈ K) (hmin : ∀ w ∈ K, ‖v‖ ≤ ‖w‖)
    {w : W} (hw : w ∈ K) : 0 ≤ ⟪v, w - v⟫ := by
  have : Nonempty K := ⟨⟨v, hv⟩⟩
  have hbdd : BddBelow (range fun w : K => ‖(0 : W) - w‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have heq : ‖(0 : W) - v‖ = ⨅ w : K, ‖(0 : W) - w‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => by simpa using hmin w.1 w.2
    · exact ciInf_le hbdd ⟨v, hv⟩
  have := (norm_eq_iInf_iff_real_inner_le_zero hcv hv).1 heq w hw
  rw [zero_sub, inner_neg_left] at this
  linarith

/-- **(VI)**: `⟪np K, w − np K⟫ ≥ 0` for every `w` of a nonempty closed convex `K`
(`norm_eq_iInf_iff_real_inner_le_zero`). -/
theorem inner_np_nonneg (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K) {w : W}
    (hw : w ∈ K) : 0 ≤ ⟪np K, w - np K⟫ :=
  aux_pl_vi hcv (np_mem hne hcl) (fun _ hw' => norm_np_le hne hcl hw') hw

/-- The nearest point of a convex set is unique. -/
theorem eq_np_of_forall_norm_le (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K) {v : W}
    (hv : v ∈ K) (hmin : ∀ w ∈ K, ‖v‖ ≤ ‖w‖) : v = np K := by
  have h1 := inner_np_nonneg hne hcl hcv hv
  have h2 := aux_pl_vi hcv hv hmin (np_mem hne hcl)
  have h3 : ⟪v - np K, v - np K⟫ = -(⟪np K, v - np K⟫ + ⟪v, np K - v⟫) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  have h4 : ⟪v - np K, v - np K⟫ ≤ 0 := by linarith
  exact sub_eq_zero.1 (real_inner_self_nonpos.1 h4)

theorem np_eq_zero_of_mem (h0 : (0 : W) ∈ K) : np K = 0 := by
  unfold np
  split_ifs with hK
  · have := (Classical.choose_spec hK).2 0 h0
    simpa using this
  · rfl

/-- If the nearest point of `K` lies in a closed convex subset `K'`, it is the nearest point of
`K'` too. -/
theorem np_eq_of_subset (hne : K.Nonempty) (hcl : IsClosed K) {K' : Set W} (hK' : K' ⊆ K)
    (hcl' : IsClosed K') (hcv' : Convex ℝ K') (hmem : np K ∈ K') : np K' = np K :=
  (eq_np_of_forall_norm_le ⟨_, hmem⟩ hcl' hcv' hmem
    (fun _ hw => norm_np_le hne hcl (hK' hw))).symm

end np

/-! ### The ray exit -/

/-- **The exit lemma.** From a point `c` of a bounded face, the ray through another point `y`
of the face leaves it at `c + t(y − c)`, `t ≥ 1`, and some row `i ∈ s` is tight there with
positive slope `⟪y − c, m i⟫ > 0`. (The set `{t ≥ 0 : c + t(y − c) ∈ face}` is a compact
interval `[0, t*]` with `t* ≥ 1`; if every tight row at `t*` had slope `≤ 0`, points slightly
beyond `t*` would satisfy every row.) -/
theorem exists_exit {s : Finset ι} {m : ι → W} {h : ι → ℝ} {E : Finset ι}
    (hb : Bornology.IsBounded (face s m h E)) {c y : W} (hc : c ∈ face s m h E)
    (hy : y ∈ face s m h E) (hne : y ≠ c) :
    ∃ t : ℝ, 1 ≤ t ∧ c + t • (y - c) ∈ face s m h E ∧
      ∃ i ∈ s, tight m h i (c + t • (y - c)) ∧ 0 < ⟪y - c, m i⟫ := by
  set F := face s m h E with hF
  set d := y - c with hd
  have hcl : IsClosed F := isClosed_face s m h E
  set A : Set ℝ := Ici 0 ∩ (fun t : ℝ => c + t • d) ⁻¹' F with hA
  have hAcl : IsClosed A :=
    isClosed_Ici.inter (hcl.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hAsub : A ⊆ Icc 0 ((R + ‖c‖) / ‖d‖) := by
    rintro t ⟨ht0, ht⟩
    refine ⟨ht0, ?_⟩
    rw [le_div_iff₀ hdpos]
    have h1 : ‖c + t • d‖ ≤ R := hR _ ht
    have h2 : ‖t • d‖ ≤ ‖c + t • d‖ + ‖c‖ := by
      have := norm_sub_le (c + t • d) c
      simpa using this
    rw [norm_smul, Real.norm_of_nonneg (mem_Ici.1 ht0)] at h2
    linarith
  have hAc : IsCompact A :=
    Metric.isCompact_of_isClosed_isBounded hAcl (Metric.isBounded_Icc _ _ |>.subset hAsub)
  have h1A : (1 : ℝ) ∈ A := ⟨mem_Ici.2 zero_le_one, by simpa [hd] using hy⟩
  have hts := hAc.sSup_mem ⟨1, h1A⟩
  set ts := sSup A with hts_def
  have hle1 : 1 ≤ ts := le_csSup hAc.bddAbove h1A
  have hz : c + ts • d ∈ F := hts.2
  refine ⟨ts, hle1, hz, ?_⟩
  by_contra hno
  push Not at hno
  set z := c + ts • d with hz_def
  have hev : ∀ i ∈ s, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ⟪z + ε • d, m i⟫ ≤ h i := by
    intro i hi
    have hzi : ⟪z, m i⟫ ≤ h i := hz.1 i hi
    by_cases hpos : 0 < ⟪d, m i⟫
    · have hlt : ⟪z, m i⟫ < h i :=
        lt_of_le_of_ne hzi (fun heq => (not_lt.2 (hno i hi heq)) hpos)
      have hcont : Continuous fun ε : ℝ => ⟪z + ε • d, m i⟫ :=
        (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
      have ht : Filter.Tendsto (fun ε : ℝ => ⟪z + ε • d, m i⟫) (nhdsWithin (0 : ℝ) (Ioi 0))
          (nhds ⟪z, m i⟫) := by
        have := hcont.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (ht.eventually (gt_mem_nhds hlt)).mono fun ε hε => hε.le
    · push Not at hpos
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_left, real_inner_smul_left]
      nlinarith
  have hall := (Filter.eventually_all_finset s).2 hev
  obtain ⟨ε, hε, hεpos⟩ := (hall.and self_mem_nhdsWithin).exists
  have hεpos' : 0 < ε := hεpos
  have hmemε : ts + ε ∈ A := by
    refine ⟨mem_Ici.2 (by linarith), ?_⟩
    show c + (ts + ε) • d ∈ F
    have heq : c + (ts + ε) • d = z + ε • d := by rw [add_smul, hz_def, add_assoc]
    rw [heq]
    refine ⟨fun i hi => hε i hi, fun i hi => ?_⟩
    have hci : ⟪c, m i⟫ = h i := hc.2 i hi
    have hyi : ⟪y, m i⟫ = h i := hy.2 i hi
    have hzi : ⟪z, m i⟫ = h i := hz.2 i hi
    show ⟪z + ε • d, m i⟫ = h i
    rw [inner_add_left, real_inner_smul_left, hd, inner_sub_left, hci, hyi, hzi]
    ring
  have := le_csSup hAc.bddAbove hmemε
  linarith

/-- A row tight at `c + t(y − c)` with positive slope `⟪y − c, m i⟫ > 0` and `t > 0` is strict at
`c`: `⟪c, m i⟫ < h i`. -/
theorem inner_lt_of_tight_of_pos {m : ι → W} {h : ι → ℝ} {i : ι} {c y : W} {t : ℝ} (ht : 0 < t)
    (htight : tight m h i (c + t • (y - c))) (hpos : 0 < ⟪y - c, m i⟫) : ⟪c, m i⟫ < h i := by
  unfold tight at htight
  rw [inner_add_left, inner_smul_left] at htight
  simp only [RCLike.conj_to_real] at htight
  nlinarith

/-! ### Affine dimension -/

/-- The dimension of the affine span of a set. -/
def adim (K : Set W) : ℕ := Module.finrank ℝ (affineSpan ℝ K).direction

section adim

variable [FiniteDimensional ℝ W]

theorem adim_mono {K K' : Set W} (h : K ⊆ K') : adim K ≤ adim K' :=
  Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ h))

theorem adim_le_finrank (K : Set W) : adim K ≤ Module.finrank ℝ W :=
  Submodule.finrank_le _

/-- Cutting a set by a hyperplane `{⟨p, v⟩ = a}` that misses one of its points drops the affine
dimension (when the cut is nonempty). -/
theorem adim_inter_lt {K : Set W} {v : W} {a : ℝ} {c : W} (hc : c ∈ K) (hcv : ⟪c, v⟫ ≠ a)
    (hne : (K ∩ {p | ⟪p, v⟫ = a}).Nonempty) : adim (K ∩ {p | ⟪p, v⟫ = a}) < adim K := by
  set P : Set W := {p | ⟪p, v⟫ = a} with hP
  have hle : (affineSpan ℝ (K ∩ P)).direction ≤ (affineSpan ℝ K).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ inter_subset_left)
  have horth : ∀ u ∈ (affineSpan ℝ (K ∩ P)).direction, ⟪u, v⟫ = 0 := by
    intro u hu
    rw [direction_affineSpan, vectorSpan_def] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hx
      have hp2 : ⟪p, v⟫ = a := hp.2
      have hq2 : ⟪q, v⟫ = a := hq.2
      show ⟪p - q, v⟫ = 0
      rw [inner_sub_left, hp2, hq2, sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  obtain ⟨x, hxK, hxP⟩ := hne
  have hmem : x - c ∈ (affineSpan ℝ K).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hxK hc
  have hnot : x - c ∉ (affineSpan ℝ (K ∩ P)).direction := by
    intro h'
    have h1 := horth _ h'
    have h2 : ⟪x, v⟫ = a := hxP
    rw [inner_sub_left, h2] at h1
    exact hcv (by linarith)
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle (fun heq => hnot (heq ▸ hmem)))

theorem subsingleton_of_adim_eq_zero {K : Set W} (h : adim K = 0) : K.Subsingleton := by
  intro p hp q hq
  have hd : (affineSpan ℝ K).direction = ⊥ := Submodule.finrank_eq_zero.1 h
  have hpq : p -ᵥ q ∈ (affineSpan ℝ K).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ K hp) (subset_affineSpan ℝ K hq)
  rw [hd, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hpq
  exact hpq

/-- `k + 1` affinely independent points of `K` force `adim K ≥ k`. -/
theorem le_adim_of_affineIndependent {K : Set W} {k : ℕ} {f : Fin (k + 1) → W}
    (hf : AffineIndependent ℝ f) (hK : ∀ i, f i ∈ K) : k ≤ adim K := by
  have h1 := hf.finrank_vectorSpan (by simp : Fintype.card (Fin (k + 1)) = k + 1)
  rw [← h1]
  unfold adim
  rw [direction_affineSpan]
  exact Submodule.finrank_mono (vectorSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact hK i))

/-- A subset of equal (or larger) affine dimension has the same affine span. -/
theorem affineSpan_eq_of_subset_of_adim_le {K K' : Set W} (h : K ⊆ K') (hd : adim K' ≤ adim K)
    (hne : K.Nonempty) : affineSpan ℝ K = affineSpan ℝ K' := by
  have hle := affineSpan_mono ℝ h
  have hD := Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle) hd
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hD
    (hne.mono (subset_affineSpan ℝ K)) hle

theorem adim_convexHull (K : Set W) : adim (convexHull ℝ K) = adim K := by
  unfold adim; rw [affineSpan_convexHull]

/-- A set of affine dimension `< dim W` is Lebesgue-null (`addHaar_affineSubspace`). -/
theorem volume_eq_zero_of_adim_lt [MeasurableSpace W] [BorelSpace W] {K : Set W}
    (h : adim K < Module.finrank ℝ W) : volume K = 0 := by
  have hne : affineSpan ℝ K ≠ ⊤ := by
    intro htop
    unfold adim at h
    rw [htop, AffineSubspace.direction_top, finrank_top] at h
    exact lt_irrefl _ h
  exact measure_mono_null (subset_affineSpan ℝ K) (Measure.addHaar_affineSubspace volume _ hne)

/-- The convex hull of `n + 1` affinely DEPENDENT points of an `n`-dimensional space is null. -/
theorem volume_convexHull_eq_zero_of_not_affineIndependent [MeasurableSpace W] [BorelSpace W]
    {n : ℕ} (hfr : Module.finrank ℝ W = n) {f : Fin (n + 1) → W}
    (hf : ¬ AffineIndependent ℝ f) : volume (convexHull ℝ (range f)) = 0 := by
  apply volume_eq_zero_of_adim_lt
  rw [adim_convexHull, hfr]
  unfold adim
  rw [direction_affineSpan]
  have hc : Fintype.card (Fin (n + 1)) = n + 1 := by simp
  have hle := finrank_vectorSpan_range_le (k := ℝ) f hc
  have hne : Module.finrank ℝ (vectorSpan ℝ (range f)) ≠ n := fun heq =>
    hf ((affineIndependent_iff_finrank_vectorSpan_eq (k := ℝ) f hc).2 heq)
  omega

/-- Affinely independent `f : Fin (n+1) → W` in an `n`-dimensional `W`: the convex hull of all
but one point is null (it lies in a hyperplane). -/
theorem volume_convexHull_erase_eq_zero [MeasurableSpace W] [BorelSpace W] {n : ℕ}
    (hfr : Module.finrank ℝ W = n) {f : Fin (n + 1) → W} (j : Fin (n + 1)) :
    volume (convexHull ℝ (f '' {i | i ≠ j})) = 0 := by
  classical
  rcases n with _ | n
  · have hemp : {i : Fin 1 | i ≠ j} = ∅ := by
      ext i; simp [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [hemp]
  · apply volume_eq_zero_of_adim_lt
    rw [adim_convexHull, hfr]
    unfold adim
    rw [direction_affineSpan]
    have himg : f '' {i | i ≠ j} = ((Finset.univ.erase j).image f : Set W) := by
      ext x; simp
    rw [himg]
    have hle := finrank_vectorSpan_image_finset_le (k := ℝ) f (Finset.univ.erase j) (n := n)
      (by simp [Finset.card_erase_of_mem])
    omega

end adim

/-! ### Flags, vertices, simplices -/

section flags

variable [DecidableEq ι] (s : Finset ι) (m : ι → W) (h : ι → ℝ) {n : ℕ}

/-- `pref L k = {L 0, …, L (k−1)}`, the first `k` rows of the flag. -/
def pref (L : Fin n → ι) (k : ℕ) : Finset ι :=
  (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).image L

/-- The `k`-th vertex of the flag: the point of the `k`-th face nearest the origin
(`c_{k+1}` of Rogers; `k = 0..n`). -/
def vert (L : Fin n → ι) (k : ℕ) : W := np (face s m h (pref L k))

/-- The `n + 1` vertices of the flag's simplex. -/
def vertF (L : Fin n → ι) : Fin (n + 1) → W := fun k => vert s m h L k

/-- A flag is live when every one of its faces is nonempty. -/
def Live (L : Fin n → ι) : Prop := ∀ k ≤ n, (face s m h (pref L k)).Nonempty

/-- The simplex of a flag (`∅` for a flag with an empty face). -/
def simplex (L : Fin n → ι) : Set W := by
  classical exact if Live s m h L then convexHull ℝ (range (vertF s m h L)) else ∅

/-- All flags of length `n` on the rows `s`. -/
def flags (n : ℕ) (s : Finset ι) : Finset (Fin n → ι) := Fintype.piFinset fun _ => s

variable {s m h}

omit [DecidableEq ι] in
theorem mem_flags_iff {L : Fin n → ι} : L ∈ flags n s ↔ ∀ i, L i ∈ s := by
  simp [flags, Fintype.mem_piFinset]

theorem pref_zero (L : Fin n → ι) : pref L 0 = ∅ := by
  simp [pref]

theorem pref_mono (L : Fin n → ι) {k k' : ℕ} (hk : k ≤ k') : pref L k ⊆ pref L k' := by
  intro i hi
  simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨j, hj, rfl⟩ := hi
  exact ⟨j, by omega, rfl⟩

theorem pref_succ (L : Fin n → ι) {k : ℕ} (hk : k < n) :
    pref L (k + 1) = insert (L ⟨k, hk⟩) (pref L k) := by
  ext i
  simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
    · exact Or.inr ⟨j, hlt, rfl⟩
    · left; congr 1; exact Fin.ext heq
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · exact ⟨j, by omega, rfl⟩

theorem pref_of_le (L : Fin n → ι) {k : ℕ} (hk : n ≤ k) : pref L k = Finset.univ.image L := by
  ext i
  simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, _, hj⟩; exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩; exact ⟨j, lt_of_lt_of_le j.2 hk, hj⟩

theorem mem_pref_iff (L : Fin n → ι) {k : ℕ} {i : ι} :
    i ∈ pref L k ↔ ∃ j : Fin n, (j : ℕ) < k ∧ L j = i := by
  simp [pref]

/-- Two flags agreeing below `k` have the same `k`-th prefix. -/
theorem pref_eq_of_eqOn {L L' : Fin n → ι} {k : ℕ} (hL : ∀ j : Fin n, (j : ℕ) < k → L j = L' j) :
    pref L k = pref L' k := by
  ext i
  simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hL j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hL j hj⟩

theorem simplex_eq_of_live {L : Fin n → ι} (hL : Live s m h L) :
    simplex s m h L = convexHull ℝ (range (vertF s m h L)) := by
  simp [simplex, hL]

theorem simplex_eq_empty_of_not_live {L : Fin n → ι} (hL : ¬ Live s m h L) :
    simplex s m h L = ∅ := by
  simp [simplex, hL]

variable [FiniteDimensional ℝ W]

theorem vert_mem {L : Fin n → ι} (hL : Live s m h L) {k : ℕ} (hk : k ≤ n) :
    vert s m h L k ∈ face s m h (pref L k) :=
  np_mem (hL k hk) (isClosed_face _ _ _ _)

theorem vert_mem_face_of_le {L : Fin n → ι} (hL : Live s m h L) {k j : ℕ} (hkj : k ≤ j)
    (hj : j ≤ n) : vert s m h L j ∈ face s m h (pref L k) :=
  face_anti s m h (pref_mono L hkj) (vert_mem hL hj)

/-- **(VI)** along a flag: `⟪c_k, c_j − c_k⟫ ≥ 0` for `k ≤ j`. -/
theorem inner_vert_nonneg {L : Fin n → ι} (hL : Live s m h L) {k j : ℕ} (hkj : k ≤ j)
    (hj : j ≤ n) : 0 ≤ ⟪vert s m h L k, vert s m h L j - vert s m h L k⟫ :=
  inner_np_nonneg (hL k (hkj.trans hj)) (isClosed_face _ _ _ _) (convex_face _ _ _ _)
    (vert_mem_face_of_le hL hkj hj)

theorem vert_zero_of_mem (L : Fin n → ι) (h0 : (0 : W) ∈ rows s m h) : vert s m h L 0 = 0 := by
  unfold vert; rw [pref_zero, face_empty]; exact np_eq_zero_of_mem h0

theorem tight_vert {L : Fin n → ι} (hL : Live s m h L) {k : ℕ} (hk : k ≤ n) {i : ι}
    (hi : i ∈ pref L k) : tight m h i (vert s m h L k) :=
  (vert_mem hL hk).2 i hi

theorem simplex_subset_rows (L : Fin n → ι) : simplex s m h L ⊆ rows s m h := by
  by_cases hL : Live s m h L
  · rw [simplex_eq_of_live hL]
    have hcv := convex_face s m h ∅
    rw [face_empty] at hcv
    refine convexHull_min ?_ hcv
    rintro _ ⟨k, rfl⟩
    exact face_subset_rows _ _ _ _ (vert_mem hL (Nat.lt_succ_iff.1 k.2))
  · rw [simplex_eq_empty_of_not_live hL]; exact empty_subset _

/-- An affinely independent live flag has pairwise distinct rows. -/
theorem injective_of_affineIndependent {L : Fin n → ι} (hL : Live s m h L)
    (hind : AffineIndependent ℝ (vertF s m h L)) : Function.Injective L := by
  have hinj := hind.injective
  have key : ∀ i j : Fin n, i < j → L i = L j → False := by
    intro i j hlt hij
    have hjn : (j : ℕ) < n := j.2
    have hpref : pref L ((j : ℕ) + 1) = pref L j := by
      rw [pref_succ L hjn]
      apply Finset.insert_eq_of_mem
      rw [mem_pref_iff]
      exact ⟨i, hlt, hij⟩
    have hv : vertF s m h L ⟨(j : ℕ) + 1, by omega⟩ = vertF s m h L ⟨j, by omega⟩ := by
      simp only [vertF, vert]; rw [hpref]
    have := hinj hv
    simp [Fin.ext_iff] at this
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (key i j hlt hij).elim
  · exact heq
  · exact (key j i hgt hij.symm).elim

theorem card_pref_of_injective {L : Fin n → ι} (hL : Function.Injective L) {k : ℕ} (hk : k ≤ n) :
    (pref L k).card = k := by
  unfold pref
  rw [Finset.card_image_of_injective _ hL, Fin.card_filter_val_lt]
  exact min_eq_right hk

theorem isCompact_simplex (L : Fin n → ι) : IsCompact (simplex s m h L) := by
  by_cases hL : Live s m h L
  · rw [simplex_eq_of_live hL]; exact (Set.finite_range _).isCompact_convexHull ℝ
  · rw [simplex_eq_empty_of_not_live hL]; exact isCompact_empty

theorem measurableSet_simplex [MeasurableSpace W] [BorelSpace W] (L : Fin n → ι) :
    MeasurableSet (simplex s m h L) :=
  (isCompact_simplex L).isClosed.measurableSet

/-- A flag whose vertices are affinely dependent has a null simplex. -/
theorem volume_simplex_eq_zero_of_not_affineIndependent [MeasurableSpace W] [BorelSpace W]
    (hfr : Module.finrank ℝ W = n) {L : Fin n → ι} (hind : ¬ AffineIndependent ℝ (vertF s m h L)) :
    volume (simplex s m h L) = 0 := by
  by_cases hL : Live s m h L
  · rw [simplex_eq_of_live hL]
    exact volume_convexHull_eq_zero_of_not_affineIndependent hfr hind
  · rw [simplex_eq_empty_of_not_live hL]; simp

end flags

end Sausage.Trk

/-- info: 'Sausage.Trk.exists_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Trk.exists_exit

/-- info: 'Sausage.Trk.adim_inter_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Trk.adim_inter_lt

/-- info: 'Sausage.Trk.volume_eq_zero_of_adim_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Trk.volume_eq_zero_of_adim_lt

/-- info: 'Sausage.Trk.injective_of_affineIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sausage.Trk.injective_of_affineIndependent
