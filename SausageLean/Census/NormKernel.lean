import SausageLean.Small.Layer
import SausageLean.Small.DPShadow

/-!
# `prop:norm-kernel` (c), generalised to norms `≥ L₁` (the d = 5 census kernel)

A list `Q` of centres about `c` with every norm `≥ L₁ ≥ 2`; `L₀ = 2c` with `L₁/2 ≤ c ≤ √2`;
`Q^< = {y ∈ Q : ‖y‖ < L₀}`, `k^< = |Q^<|`, `α^<` the angle to the nearest point of `E_{Q^<}`
(`α^< ≡ π` if `Q^< = ∅`). Rungs `0 = a₀ < a₁ < … < a_R < π/2` with `tan a_R ≥ c` (so
`a_R ≥ x_th = arctan c`), weights `μ₁ ≥ … ≥ μ_R ≥ μ_{R+1} = 0` and `τ_r ∈ [0, 1]`. With
`φ_L = wRad (2c)`, `φ₂ = wRad (2c₁)` (`c₁ = L₁/2`),
`K_r = max{φ₂, min{sec a_{r−1}, φ_L}}` and `Kern_μ = min{φ_L^d, min_r (K_r^d + μ_r)}`,
`ν = Σ_r (1 − τ_r)(μ_r − μ_{r+1})`:

  `∫ w_Q dω ≥ ∫ (Kern_μ − ν 1_{[0, π/4)})(α_E) dω − Σ_r τ_r (μ_r − μ_{r+1}) min{1, k^< C_d(a_r)}`.

The paper's statement is for norms `≥ L₁ ∈ [2, L₀)`; its proof needs only that every wall term
of a point of `Q^<` is at least `(L₁/2) sec α^< ≥ sec α^<`, which holds for `L₁ ≥ 2`.

The proof here is the pointwise inequality (`wList_ge_kernPhi_sub`)
`w_Q(u) ≥ Kern_μ(α) − ν 1_{α < π/4} − Σ_r τ_r(μ_r − μ_{r+1}) 1_{α^< < a_r}`,
by cases: `α ≥ π/2` (both sides at most `1`); `π/4 ≤ α < π/2` (`φ_L = φ₂ = csc` there);
`α < π/4` with `α^< ≥ a_R` (every wall of `Q^<` is `≥ sec a_R ≥ √(1 + c²) ≥ min{c sec α, csc α}`);
`α < π/4` with `a_{r−1} ≤ α^< < a_r` (the wall bound gives `K_r`, and the rung weights
telescope to `μ_r`). Then `{α^< < a_r}` lies in the union of the `k^<` caps of radius `a_r`.
-/

open MeasureTheory Metric Set InnerProductGeometry
open scoped RealInnerProductSpace Real

noncomputable section

namespace Sausage.Census

/-- The data of a census kernel: `c₁ = L₁/2`, `c = L₀/2`, the rungs `a r` (`a 0 = 0`), the
weights `μ r` and `τ r`, for `r = 1, …, R`. -/
structure KernParams where
  c1 : ℝ
  c : ℝ
  R : ℕ
  a : ℕ → ℝ
  mu : ℕ → ℝ
  tau : ℕ → ℝ

namespace KernParams

variable (P : KernParams)

/-- The rung indices `1, …, R`. -/
abbrev rungs : Finset ℕ := Finset.Icc 1 P.R

/-- `K_r(x) = max{φ₂(x), min{sec a_{r−1}, φ_L(x)}}`. -/
def Kr (r : ℕ) (x : ℝ) : ℝ := max (wRad (2 * P.c1) x) (min (1 / Real.cos (P.a (r - 1))) (wRad (2 * P.c) x))

/-- `Kern_μ(x) = min{φ_L(x)^d, min_r (K_r(x)^d + μ_r)}`. -/
def kern (d : ℕ) (x : ℝ) : ℝ := P.rungs.fold min (wRad (2 * P.c) x ^ d) (fun r => P.Kr r x ^ d + P.mu r)

/-- `ν = Σ_r (1 − τ_r)(μ_r − μ_{r+1})`. -/
def nu : ℝ := ∑ r ∈ P.rungs, (1 - P.tau r) * (P.mu r - P.mu (r + 1))

/-- The integrand of (iii): `φ = Kern_μ − ν 1_{[0, π/4)}`. -/
def phi (d : ℕ) (x : ℝ) : ℝ := P.kern d x - if x < π / 4 then P.nu else 0

/-- The charge `Σ_r τ_r (μ_r − μ_{r+1}) min{1, k^< C_d(a_r)}`. -/
def charge (d k : ℕ) : ℝ := ∑ r ∈ P.rungs, P.tau r * (P.mu r - P.mu (r + 1)) * min 1 (k * capMeasure d (P.a r))

/-- The hypotheses of `prop:norm-kernel` on the data. -/
structure Valid : Prop where
  one_le_c1 : 1 ≤ P.c1
  c1_le_c : P.c1 ≤ P.c
  c_le : P.c ≤ Real.sqrt 2
  a_zero : P.a 0 = 0
  a_mono : ∀ r, r < P.R → P.a r < P.a (r + 1)
  a_lt : P.a P.R < π / 2
  a_th : P.c * Real.cos (P.a P.R) ≤ Real.sin (P.a P.R)
  mu_anti : ∀ r ∈ P.rungs, P.mu (r + 1) ≤ P.mu r
  mu_last : P.mu (P.R + 1) = 0
  tau_mem : ∀ r ∈ P.rungs, P.tau r ∈ Icc (0 : ℝ) 1

variable {P}

theorem Valid.a_nonneg (hP : P.Valid) : ∀ r, r ≤ P.R → 0 ≤ P.a r := by
  intro r
  induction r with
  | zero => intro _; rw [hP.a_zero]
  | succ r ih => intro h; exact (ih (by omega)).trans (hP.a_mono r (by omega)).le

theorem Valid.a_le_add (hP : P.Valid) : ∀ m r, r + m ≤ P.R → P.a r ≤ P.a (r + m) := by
  intro m
  induction m with
  | zero => intro r _; exact le_rfl
  | succ m ih =>
    intro r h
    exact (ih r (by omega)).trans (hP.a_mono (r + m) (by omega)).le

theorem Valid.a_le_of_le (hP : P.Valid) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ P.R) : P.a r ≤ P.a s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrs
  exact hP.a_le_add m r hs

theorem Valid.a_le_aR (hP : P.Valid) (r : ℕ) (hr : r ≤ P.R) : P.a r ≤ P.a P.R :=
  hP.a_le_of_le hr le_rfl

theorem Valid.a_lt_half_pi (hP : P.Valid) {r : ℕ} (hr : r ≤ P.R) : P.a r < π / 2 :=
  (hP.a_le_aR r hr).trans_lt hP.a_lt

theorem Valid.mu_nonneg (hP : P.Valid) : ∀ r ∈ P.rungs, 0 ≤ P.mu r := by
  intro r hr
  have hr' := Finset.mem_Icc.1 hr
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr'.2
  clear hr
  induction m generalizing r with
  | zero => subst hm; have := hP.mu_anti P.R (Finset.mem_Icc.2 ⟨hr'.1, le_rfl⟩); linarith [hP.mu_last]
  | succ m ih =>
    have h1 := hP.mu_anti r (Finset.mem_Icc.2 hr')
    have h2 := ih (r + 1) ⟨by omega, by omega⟩ (by omega)
    linarith

/-- The rung terms `τ_r (μ_r − μ_{r+1})` and `(1 − τ_r)(μ_r − μ_{r+1})` are non-negative. -/
theorem Valid.dmu_nonneg (hP : P.Valid) {r : ℕ} (hr : r ∈ P.rungs) : 0 ≤ P.mu r - P.mu (r + 1) := by
  linarith [hP.mu_anti r hr]

theorem Valid.tau_term_nonneg (hP : P.Valid) {r : ℕ} (hr : r ∈ P.rungs) :
    0 ≤ P.tau r * (P.mu r - P.mu (r + 1)) :=
  mul_nonneg (hP.tau_mem r hr).1 (hP.dmu_nonneg hr)

theorem Valid.nu_term_nonneg (hP : P.Valid) {r : ℕ} (hr : r ∈ P.rungs) :
    0 ≤ (1 - P.tau r) * (P.mu r - P.mu (r + 1)) :=
  mul_nonneg (by linarith [(hP.tau_mem r hr).2]) (hP.dmu_nonneg hr)

/-! ### Elementary facts about the radii -/

theorem cos_pos_of {x : ℝ} (hx0 : 0 ≤ x) (hx : x < π / 2) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩

/-- On `[π/4, π/2)`, for `1 ≤ L/2`: `wRad L x = cscCap x`. -/
theorem wRad_eq_cscCap_of_quarter {L x : ℝ} (hL : 2 ≤ L) (hx : π / 4 ≤ x) (hx' : x < π / 2) :
    wRad L x = cscCap x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
  have hcos : 0 < Real.cos x := cos_pos_of hx0.le hx'
  have hcs : Real.cos x ≤ Real.sin x := by
    rw [← Real.sin_pi_div_two_sub]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]
  have hcsc : cscCap x = min (1 / Real.sin x) (Real.sqrt 2) := by
    simp [cscCap, hsin.ne']
  -- `sin x ≥ 1/√2`, so `1/sin x ≤ √2`
  have hs2 : 1 / Real.sin x ≤ Real.sqrt 2 := by
    have h1 : Real.sin (π / 4) ≤ Real.sin x :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx'.le hx
    rw [Real.sin_pi_div_four] at h1
    rw [div_le_iff₀ hsin]
    have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsec : 1 / Real.sin x ≤ L / 2 / Real.cos x := by
    rw [div_le_div_iff₀ hsin hcos]
    nlinarith
  simp only [wRad, hx', ite_true]
  rw [hcsc, min_eq_left hs2]
  exact min_eq_right (le_min hsec hs2)

/-- `min{c sec x, csc x} ≤ √(1 + c²)` on `[0, π/2)` (the value at `x_th = arctan c`). -/
theorem min_sec_csc_le {c x : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx : x < π / 2) :
    min (c / Real.cos x) (cscCap x) ≤ Real.sqrt (1 + c ^ 2) := by
  have hcos : 0 < Real.cos x := cos_pos_of hx0 hx
  by_cases hcx : c / Real.cos x ≤ Real.sqrt (1 + c ^ 2)
  · exact (min_le_left _ _).trans hcx
  · push Not at hcx
    have hsq : 1 + c ^ 2 < (c / Real.cos x) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (1 + c ^ 2) := Real.sqrt_nonneg _
      calc 1 + c ^ 2 = Real.sqrt (1 + c ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (c / Real.cos x) ^ 2 := by nlinarith
    have hsin2 : 1 / (1 + c ^ 2) < Real.sin x ^ 2 := by
      have hcc : Real.cos x ^ 2 * (1 + c ^ 2) < c ^ 2 := by
        rw [div_pow] at hsq
        rw [lt_div_iff₀ (by positivity)] at hsq
        linarith
      have := Real.sin_sq_add_cos_sq x
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hsin : 0 < Real.sin x := by
      by_contra h
      push Not at h
      have : Real.sin x ^ 2 = 0 := by
        have h0 : Real.sin x = 0 := le_antisymm h (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith))
        rw [h0]; ring
      rw [this] at hsin2
      have : 0 < 1 / (1 + c ^ 2) := by positivity
      linarith
    have hcsc : cscCap x ≤ 1 / Real.sin x := by simp [cscCap, hsin.ne']
    refine (min_le_right _ _).trans (hcsc.trans ?_)
    rw [div_le_iff₀ hsin]
    have h1 : 1 ≤ (Real.sqrt (1 + c ^ 2) * Real.sin x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hsin2
      linarith
    have ht0 : 0 ≤ Real.sqrt (1 + c ^ 2) * Real.sin x := mul_nonneg (Real.sqrt_nonneg _) hsin.le
    by_contra hlt
    push Not at hlt
    nlinarith

/-- `sec a ≥ √(1 + c²)` when `c cos a ≤ sin a` (`a ≥ arctan c`), `0 ≤ a < π/2`. -/
theorem sqrt_le_sec_of_tan {c a : ℝ} (hc : 0 ≤ c) (ha0 : 0 ≤ a) (ha : a < π / 2)
    (hth : c * Real.cos a ≤ Real.sin a) : Real.sqrt (1 + c ^ 2) ≤ 1 / Real.cos a := by
  have hcos : 0 < Real.cos a := cos_pos_of ha0 ha
  rw [le_div_iff₀ hcos]
  have hs : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  have h1 : (Real.sqrt (1 + c ^ 2) * Real.cos a) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := Real.sin_sq_add_cos_sq a
    have hsq := mul_self_le_mul_self (mul_nonneg hc hcos.le) hth
    nlinarith
  have h0 : 0 ≤ Real.sqrt (1 + c ^ 2) * Real.cos a := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith

/-! ### The wall bound -/

private lemma aux_maxCos_nonpos_iff {d : ℕ} (D : Finset (E d)) (u : E d) :
    maxCos D u ≤ 0 ↔ π / 2 ≤ alphaE D u := by
  unfold maxCos alphaE
  split_ifs with hne
  · rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact forall₂_congr fun η _ => inner_nonpos_iff_pi_div_two_le_angle
  · constructor
    · intro _; linarith [Real.pi_pos]
    · intro _; norm_num

/-- The angle from `u` to `b − c` is at least `α_D(u)` when `dir c b ∈ D`. -/
theorem alphaE_le_angle {d : ℕ} {c b : E d} {D : Finset (E d)} (hbc : b ≠ c) (hb : dir c b ∈ D)
    (u : E d) : alphaE D u ≤ angle u (b - c) := by
  have hne : D.Nonempty := ⟨_, hb⟩
  have : alphaE D u ≤ angle u (dir c b) := by
    simp only [alphaE, hne, dite_true]
    exact Finset.inf'_le _ hb
  rwa [dir, angle_smul_right_of_pos u (b - c) (inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hbc)))] at this

/-- **The wall bound.** If every wall term of a point of `Q` with norm `< 2c` is at least `V`
(given its angle), and every other point has norm `≥ 2c`, then
`min{min{V', c sec α}, √2} ≤ wallRad`, in the form used below: for `α = α_E(u) < π/2`, if
`X ≤ c / cos α` and `X ≤ dist b c / 2 / cos θ_b` for every `b` with `dist b c < 2c` and
`cos θ_b > 0`, then `min X √2 ≤ wallRad c Q u`. -/
theorem le_wallRad {d : ℕ} {c : E d} {Q : Finset (E d)} (hQc : ∀ b ∈ Q, b ≠ c) {u : E d} {cc X : ℝ}
    (hcc : 0 ≤ cc) (hα : alphaE (dirs c Q) u < π / 2)
    (hfar : X ≤ cc / Real.cos (alphaE (dirs c Q) u))
    (hnear : ∀ b ∈ Q, dist b c < 2 * cc → 0 < Real.cos (angle u (b - c)) →
      X ≤ dist b c / 2 / Real.cos (angle u (b - c))) :
    min X (Real.sqrt 2) ≤ wallRad c Q u := by
  classical
  unfold wallRad
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro b hb
    split_ifs with hcb
    · apply min_le_of_left_le
      by_cases hnb : dist b c < 2 * cc
      · exact hnear b hb hnb hcb
      · push Not at hnb
        have hx0 := alphaE_nonneg (dirs c Q) u
        have hang := alphaE_le_angle (hQc b hb) (Finset.mem_image_of_mem (dir c) hb) u
        have hcos : 0 < Real.cos (alphaE (dirs c Q) u) := cos_pos_of hx0 hα
        have hcc' : Real.cos (angle u (b - c)) ≤ Real.cos (alphaE (dirs c Q) u) :=
          Real.cos_le_cos_of_nonneg_of_le_pi hx0 (angle_le_pi _ _) hang
        calc X ≤ cc / Real.cos (alphaE (dirs c Q) u) := hfar
          _ ≤ cc / Real.cos (angle u (b - c)) := div_le_div_of_nonneg_left hcc hcb hcc'
          _ ≤ dist b c / 2 / Real.cos (angle u (b - c)) := by
              gcongr; linarith
    · exact min_le_right _ _
  · exact min_le_right _ _

/-! ### The pointwise inequality -/

/-- The near sublist `Q^< = {b ∈ Q : ‖b − c‖ < L₀}`, `L₀ = 2c`. -/
def nearList {d : ℕ} (c : E d) (Q : Finset (E d)) (cc : ℝ) : Finset (E d) :=
  Q.filter fun b => dist b c < 2 * cc

/-- `Kern_μ ≤ φ_L^d`. -/
theorem kern_le_phiL (d : ℕ) (x : ℝ) : P.kern d x ≤ wRad (2 * P.c) x ^ d := by
  unfold kern
  exact (Finset.fold_min_le _).2 (Or.inl le_rfl)

/-- `Kern_μ ≤ K_r^d + μ_r` for a rung `r`. -/
theorem kern_le_Kr (d : ℕ) (x : ℝ) {r : ℕ} (hr : r ∈ P.rungs) : P.kern d x ≤ P.Kr r x ^ d + P.mu r := by
  unfold kern
  exact (Finset.fold_min_le _).2 (Or.inr ⟨r, hr, le_rfl⟩)

/-- Telescoping over the rungs `r, …, R`: `Σ_{s ∈ [r, R]} (μ_s − μ_{s+1}) = μ_r` (`μ_{R+1} = 0`). -/
theorem sum_Icc_dmu (hP : P.Valid) {r : ℕ} (hr : r ≤ P.R + 1) :
    ∑ s ∈ Finset.Icc r P.R, (P.mu s - P.mu (s + 1)) = P.mu r := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr
  induction m generalizing r with
  | zero =>
    have : r = P.R + 1 := by omega
    subst this
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, hP.mu_last]
  | succ m ih =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)]
    have hset : (Finset.Icc r P.R).erase r = Finset.Icc (r + 1) P.R := by
      ext s; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hset, ih (r := r + 1) (by omega) (by omega)]
    ring

/-- **The pointwise inequality of `prop:norm-kernel` (c)**:
`φ(α_E(u)) − Σ_r τ_r (μ_r − μ_{r+1}) 1[α^<(u) < a_r] ≤ w_Q(u)`. -/
theorem wList_ge_phi_sub (hP : P.Valid) {d : ℕ} (hd : 1 ≤ d) (c : E d) (Q : Finset (E d))
    (hQc : ∀ b ∈ Q, b ≠ c) (hL1 : ∀ b ∈ Q, 2 * P.c1 ≤ dist b c) (u : E d) :
    P.phi d (alphaE (dirs c Q) u) -
        ∑ r ∈ P.rungs, P.tau r * (P.mu r - P.mu (r + 1)) *
          (if alphaE (dirs c (nearList c Q P.c)) u < P.a r then 1 else 0) ≤ wList c Q u := by
  classical
  set α := alphaE (dirs c Q) u with hαdef
  set β := alphaE (dirs c (nearList c Q P.c)) u with hβdef
  have hα0 : 0 ≤ α := alphaE_nonneg _ _
  have hc1 : 1 ≤ P.c1 := hP.one_le_c1
  have hc : 1 ≤ P.c := hc1.trans hP.c1_le_c
  have hL2 : 2 ≤ 2 * P.c1 := by linarith
  have hLc : 2 ≤ 2 * P.c := by linarith
  -- the subtracted rung terms are non-negative
  have hsum0 : 0 ≤ ∑ r ∈ P.rungs, P.tau r * (P.mu r - P.mu (r + 1)) *
      (if β < P.a r then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun r hr => mul_nonneg (hP.tau_term_nonneg hr) (by split_ifs <;> norm_num)
  have hnu0 : 0 ≤ P.nu := Finset.sum_nonneg fun r hr => hP.nu_term_nonneg hr
  have hsub0 : 0 ≤ (if α < π / 4 then P.nu else 0) := by split_ifs <;> linarith
  unfold wList
  split_ifs with hA
  swap
  · -- off the served set: `α ≥ π/2`, `w = 1 ≥ Kern(α)`
    have hx : π / 2 ≤ α := (aux_maxCos_nonpos_iff _ _).1 (not_lt.1 hA)
    have hk : P.kern d α ≤ 1 := by
      have := kern_le_phiL (P := P) d α
      rwa [wRad_of_half_pi_le hx, one_pow] at this
    unfold phi
    linarith
  -- on the served set
  have hαlt : α < π / 2 :=
    lt_of_not_ge fun h' => absurd ((aux_maxCos_nonpos_iff _ _).2 h') (not_le.2 hA)
  have hcosα : 0 < Real.cos α := cos_pos_of hα0 hαlt
  have hroute0 : 0 ≤ routeRad c Q u := by
    unfold routeRad
    have h1 : (1 : ℝ) ≤ cscCap α := one_le_cscCap hα0 (by linarith [Real.pi_pos])
    have h2 : 0 ≤ wallRad c Q u := by
      unfold wallRad
      split_ifs with hne
      · refine Finset.le_inf' _ _ fun b hb => ?_
        split_ifs with hcb
        · exact div_nonneg (by positivity) hcb.le
        · exact Real.sqrt_nonneg _
      · exact Real.sqrt_nonneg _
    exact le_min (le_min h2 (Real.sqrt_nonneg _)) (by linarith)
  -- `φ₂(α) ≤ routeRad`: every wall is `≥ (L₁/2) sec α`
  have hphi2 : wRad (2 * P.c1) α ≤ routeRad c Q u := by
    have hw : min (2 * P.c1 / 2 / Real.cos α) (Real.sqrt 2) ≤ wallRad c Q u := by
      refine le_wallRad hQc (cc := P.c) (by linarith) hαlt ?_ ?_
      · exact div_le_div_of_nonneg_right (by linarith [hP.c1_le_c]) hcosα.le
      · intro b hb _ hcb
        have hang := alphaE_le_angle (hQc b hb) (Finset.mem_image_of_mem (dir c) hb) u
        have hcc : Real.cos (angle u (b - c)) ≤ Real.cos α :=
          Real.cos_le_cos_of_nonneg_of_le_pi hα0 (angle_le_pi _ _) hang
        calc 2 * P.c1 / 2 / Real.cos α ≤ 2 * P.c1 / 2 / Real.cos (angle u (b - c)) :=
              div_le_div_of_nonneg_left (by linarith) hcb hcc
          _ ≤ dist b c / 2 / Real.cos (angle u (b - c)) := by gcongr; exact hL1 b hb
    simp only [wRad, hαlt, ite_true, routeRad]
    exact min_le_min (le_min hw (min_le_right _ _)) le_rfl
  have hφ2_0 : 0 ≤ wRad (2 * P.c1) α := by linarith [one_le_wRad hL2 hα0 (by linarith [Real.pi_pos] : α ≤ π)]
  have hφL_0 : 0 ≤ wRad (2 * P.c) α := by linarith [one_le_wRad hLc hα0 (by linarith [Real.pi_pos] : α ≤ π)]
  by_cases hq : π / 4 ≤ α
  · -- `[π/4, π/2)`: `φ_L = φ₂`, so `Kern ≤ φ_L^d = φ₂^d ≤ w_Q`
    have heq : wRad (2 * P.c) α = wRad (2 * P.c1) α := by
      rw [wRad_eq_cscCap_of_quarter hLc hq hαlt, wRad_eq_cscCap_of_quarter hL2 hq hαlt]
    have hk : P.kern d α ≤ routeRad c Q u ^ d := by
      refine (kern_le_phiL d α).trans ?_
      rw [heq]
      exact pow_le_pow_left₀ hφ2_0 hphi2 d
    unfold phi
    linarith
  push Not at hq
  -- `α < π/4`
  have hβα : α ≤ β := by
    -- `Q^< ⊆ Q`, so the nearest point of `E_{Q^<}` is no nearer
    by_cases hne : (dirs c (nearList c Q P.c)).Nonempty
    · simp only [hβdef, alphaE, hne, dite_true]
      refine Finset.le_inf' _ _ fun η hη => ?_
      have hmem : η ∈ dirs c Q := by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hb).1
      have hne' : (dirs c Q).Nonempty := ⟨η, hmem⟩
      simp only [hαdef, alphaE, hne', dite_true]
      exact Finset.inf'_le _ hmem
    · simp only [hβdef, alphaE, hne, dite_false]
      exact alphaE_le_pi _ _
  -- the wall of a near point: `θ_b ≥ β`
  have hnearθ : ∀ b ∈ Q, dist b c < 2 * P.c → β ≤ angle u (b - c) := by
    intro b hb hnb
    exact alphaE_le_angle (hQc b hb)
      (Finset.mem_image_of_mem (dir c) (Finset.mem_filter.2 ⟨hb, hnb⟩)) u
  -- a near wall at angle `≥ a` (with `a < π/2`) is `≥ sec a`
  have hsec : ∀ {a : ℝ}, 0 ≤ a → a < π / 2 → a ≤ β → ∀ b ∈ Q, dist b c < 2 * P.c →
      0 < Real.cos (angle u (b - c)) → 1 / Real.cos a ≤ dist b c / 2 / Real.cos (angle u (b - c)) := by
    intro a ha0 ha hab b hb hnb hcb
    have hθ : a ≤ angle u (b - c) := hab.trans (hnearθ b hb hnb)
    have hcc : Real.cos (angle u (b - c)) ≤ Real.cos a :=
      Real.cos_le_cos_of_nonneg_of_le_pi ha0 (angle_le_pi _ _) hθ
    calc 1 / Real.cos a ≤ 1 / Real.cos (angle u (b - c)) := one_div_le_one_div_of_le hcb hcc
      _ ≤ dist b c / 2 / Real.cos (angle u (b - c)) := by
          gcongr
          have := hL1 b hb
          linarith
  by_cases hR : P.a P.R ≤ β
  · -- off `Σ_R`: every near wall is `≥ sec a_R ≥ √(1 + c²) ≥ min{c sec α, csc α}`, so `φ_L ≤ w`
    have haR0 : 0 ≤ P.a P.R := hP.a_nonneg P.R le_rfl
    have hsq : Real.sqrt (1 + P.c ^ 2) ≤ 1 / Real.cos (P.a P.R) :=
      sqrt_le_sec_of_tan (by linarith) haR0 hP.a_lt hP.a_th
    have hmin := min_sec_csc_le (c := P.c) (by linarith) hα0 hαlt
    have hw : min (min (P.c / Real.cos α) (cscCap α)) (Real.sqrt 2) ≤ wallRad c Q u := by
      refine le_wallRad hQc (cc := P.c) (by linarith) hαlt (min_le_left _ _) ?_
      intro b hb hnb hcb
      exact hmin.trans (hsq.trans (hsec haR0 hP.a_lt hR b hb hnb hcb))
    have hphiL : wRad (2 * P.c) α ≤ routeRad c Q u := by
      simp only [wRad, hαlt, ite_true, routeRad]
      have h2 : 2 * P.c / 2 = P.c := by ring
      rw [h2]
      refine le_min (le_min ?_ ?_) ?_
      · refine le_trans ?_ hw
        refine le_min (le_min ?_ ?_) ?_
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    have hk : P.kern d α ≤ routeRad c Q u ^ d :=
      (kern_le_phiL d α).trans (pow_le_pow_left₀ hφL_0 hphiL d)
    unfold phi
    linarith
  -- in `Σ_R`: the least rung `r` with `β < a_r`
  push Not at hR
  have hex : ∃ r, β < P.a r ∧ r ≤ P.R := ⟨P.R, hR, le_rfl⟩
  classical
  let r := Nat.find hex
  have hr : β < P.a r ∧ r ≤ P.R := Nat.find_spec hex
  have hr1 : 1 ≤ r := by
    by_contra h
    have : r = 0 := by omega
    have h0 : P.a r = 0 := by rw [this, hP.a_zero]
    have hβ0 : 0 ≤ β := alphaE_nonneg _ _
    linarith [hr.1]
  have hrprev : P.a (r - 1) ≤ β := by
    have := Nat.find_min hex (show r - 1 < r by omega)
    push Not at this
    by_contra h
    push Not at h
    exact absurd (this h) (by omega)
  have hrmem : r ∈ P.rungs := Finset.mem_Icc.2 ⟨hr1, hr.2⟩
  have hprev0 : 0 ≤ P.a (r - 1) := hP.a_nonneg (r - 1) (by omega)
  have hprevlt : P.a (r - 1) < π / 2 := hP.a_lt_half_pi (by omega)
  -- `K_r(α) ≤ w`
  have hKr : P.Kr r α ≤ routeRad c Q u := by
    unfold Kr
    refine max_le hphi2 ?_
    have hw : min (min (1 / Real.cos (P.a (r - 1))) (wRad (2 * P.c) α)) (Real.sqrt 2) ≤ wallRad c Q u := by
      refine le_wallRad hQc (cc := P.c) (by linarith) hαlt ?_ ?_
      · refine (min_le_right _ _).trans ?_
        simp only [wRad, hαlt, ite_true]
        have h2 : 2 * P.c / 2 = P.c := by ring
        rw [h2]
        exact (min_le_left _ _).trans (min_le_left _ _)
      · intro b hb hnb hcb
        exact (min_le_left _ _).trans (hsec hprev0 hprevlt hrprev b hb hnb hcb)
    simp only [routeRad]
    refine le_min (le_min ?_ ?_) ?_
    · refine le_trans ?_ hw
      refine le_min le_rfl ?_
      refine (min_le_right _ _).trans ?_
      exact wRad_le_sqrt_two hα0
    · exact (min_le_right _ _).trans (wRad_le_sqrt_two hα0)
    · refine (min_le_right _ _).trans ?_
      simp only [wRad, hαlt, ite_true]
      exact min_le_right _ _
  have hKr0 : 0 ≤ P.Kr r α := le_trans hφ2_0 (le_max_left _ _)
  have hk : P.kern d α ≤ routeRad c Q u ^ d + P.mu r :=
    (kern_le_Kr d α hrmem).trans (by linarith [pow_le_pow_left₀ hKr0 hKr d])
  -- the rung weights cover `μ_r`: `ν + Σ_{s ≥ r} τ_s(μ_s − μ_{s+1}) ≥ μ_r`
  have hcover : P.mu r ≤ P.nu + ∑ s ∈ P.rungs, P.tau s * (P.mu s - P.mu (s + 1)) *
      (if β < P.a s then (1 : ℝ) else 0) := by
    have hsplit : ∀ f : ℕ → ℝ, ∑ s ∈ P.rungs, f s =
        ∑ s ∈ Finset.Ico 1 r, f s + ∑ s ∈ Finset.Icc r P.R, f s := by
      intro f
      rw [← Finset.sum_union]
      · congr 1
        ext s; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hind : ∀ s ∈ Finset.Icc r P.R, (if β < P.a s then (1 : ℝ) else 0) = 1 := by
      intro s hs
      have hs' := Finset.mem_Icc.1 hs
      rw [if_pos (hr.1.trans_le (hP.a_le_of_le hs'.1 hs'.2))]
    have hnu : P.nu = ∑ s ∈ Finset.Ico 1 r, (1 - P.tau s) * (P.mu s - P.mu (s + 1)) +
        ∑ s ∈ Finset.Icc r P.R, (1 - P.tau s) * (P.mu s - P.mu (s + 1)) := hsplit _
    have hlow1 : 0 ≤ ∑ s ∈ Finset.Ico 1 r, (1 - P.tau s) * (P.mu s - P.mu (s + 1)) :=
      Finset.sum_nonneg fun s hs => hP.nu_term_nonneg (Finset.mem_Icc.2
        ⟨(Finset.mem_Ico.1 hs).1, by have := (Finset.mem_Ico.1 hs).2; omega⟩)
    have hlow2 : 0 ≤ ∑ s ∈ Finset.Ico 1 r, P.tau s * (P.mu s - P.mu (s + 1)) *
        (if β < P.a s then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun s hs => mul_nonneg (hP.tau_term_nonneg (Finset.mem_Icc.2
        ⟨(Finset.mem_Ico.1 hs).1, by have := (Finset.mem_Ico.1 hs).2; omega⟩)) (by split_ifs <;> norm_num)
    have htop : ∑ s ∈ Finset.Icc r P.R, P.tau s * (P.mu s - P.mu (s + 1)) *
        (if β < P.a s then (1 : ℝ) else 0) = ∑ s ∈ Finset.Icc r P.R, P.tau s * (P.mu s - P.mu (s + 1)) :=
      Finset.sum_congr rfl fun s hs => by rw [hind s hs, mul_one]
    have htel := sum_Icc_dmu hP (r := r) (by omega)
    have hcomb : ∑ s ∈ Finset.Icc r P.R, (1 - P.tau s) * (P.mu s - P.mu (s + 1)) +
        ∑ s ∈ Finset.Icc r P.R, P.tau s * (P.mu s - P.mu (s + 1)) =
        ∑ s ∈ Finset.Icc r P.R, (P.mu s - P.mu (s + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit (fun s => P.tau s * (P.mu s - P.mu (s + 1)) * (if β < P.a s then (1 : ℝ) else 0)), htop]
    linarith
  unfold phi
  rw [if_pos hq]
  linarith

/-! ### `rem:kern-bands`: band infima at the endpoints

`QC f`: on `[0, π]`, `f` is at least the smaller of its values at the ends of any subinterval
(every superlevel set is an interval). `wRad L` (`L ≥ 2`) has it, it passes to minima, to
`h ∘ f` for `h` non-decreasing on the values, and to `K_r = max{φ₂, min{s, φ_L}}` when
`φ₂ ≤ φ_L`; so `Kern_μ` has it. -/

/-- Quasi-concavity on `[0, π]`. -/
def QC (f : ℝ → ℝ) : Prop :=
  ∀ ⦃A t B : ℝ⦄, 0 ≤ A → A ≤ t → t ≤ B → B ≤ π → min (f A) (f B) ≤ f t

theorem cscCap_anti {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y < π / 2) : cscCap y ≤ cscCap x := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [cscCap, Real.sin_zero, ite_true]
    exact cscCap_le_sqrt_two y
  · have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith [Real.pi_pos])
    have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hle : Real.sin x ≤ Real.sin y :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy.le hxy
    simp only [cscCap, hsx.ne', hsy.ne', ite_false]
    exact min_le_min_right _ (one_div_le_one_div_of_le hsx hle)

theorem qc_wRad {L : ℝ} (hL : 2 ≤ L) : QC (wRad L) := by
  intro A t B hA hAt htB hB
  by_cases ht : π / 2 ≤ t
  · rw [wRad_of_half_pi_le ht, wRad_of_half_pi_le (ht.trans htB)]
    exact min_le_right _ _
  push Not at ht
  have hAh : A < π / 2 := lt_of_le_of_lt hAt ht
  have hcA := cos_pos_of hA hAh
  have hct := cos_pos_of (hA.trans hAt) ht
  have hfA : wRad L A = min (min (L / 2 / Real.cos A) (Real.sqrt 2)) (cscCap A) := by simp [wRad, hAh]
  have hft : wRad L t = min (min (L / 2 / Real.cos t) (Real.sqrt 2)) (cscCap t) := by simp [wRad, ht]
  rw [hft]
  refine le_min (le_min ?_ ?_) ?_
  · refine (min_le_left _ _).trans ?_
    rw [hfA]
    refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    exact div_le_div_of_nonneg_left (by linarith) hct
      (Real.cos_le_cos_of_nonneg_of_le_pi hA (by linarith [Real.pi_pos]) hAt)
  · exact (min_le_left _ _).trans (wRad_le_sqrt_two hA)
  · refine (min_le_right _ _).trans ?_
    by_cases hBh : π / 2 ≤ B
    · rw [wRad_of_half_pi_le hBh]
      exact one_le_cscCap (hA.trans hAt) (by linarith [Real.pi_pos])
    · push Not at hBh
      have hfB : wRad L B = min (min (L / 2 / Real.cos B) (Real.sqrt 2)) (cscCap B) := by simp [wRad, hBh]
      rw [hfB]
      exact (min_le_right _ _).trans (cscCap_anti (hA.trans hAt) htB hBh)

theorem QC.min {f g : ℝ → ℝ} (hf : QC f) (hg : QC g) : QC fun x => min (f x) (g x) := by
  intro A t B hA hAt htB hB
  refine le_min ?_ ?_
  · exact le_trans (min_le_min (min_le_left _ _) (min_le_left _ _)) (hf hA hAt htB hB)
  · exact le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) (hg hA hAt htB hB)

/-- `h ∘ f` for `h` non-decreasing on a set containing the values of `f` on `[0, π]`. -/
theorem QC.comp_mono {f h : ℝ → ℝ} {S : Set ℝ} (hf : QC f) (hS : ∀ x ∈ Icc (0 : ℝ) π, f x ∈ S)
    (hh : MonotoneOn h S) : QC fun x => h (f x) := by
  intro A t B hA hAt htB hB
  have hAm : A ∈ Icc (0 : ℝ) π := ⟨hA, hAt.trans (htB.trans hB)⟩
  have htm : t ∈ Icc (0 : ℝ) π := ⟨hA.trans hAt, htB.trans hB⟩
  have hBm : B ∈ Icc (0 : ℝ) π := ⟨hA.trans (hAt.trans htB), hB⟩
  have key := hf hA hAt htB hB
  rcases le_total (f A) (f B) with hab | hab
  · rw [min_eq_left hab] at key
    exact (min_le_left _ _).trans (hh (hS A hAm) (hS t htm) key)
  · rw [min_eq_right hab] at key
    exact (min_le_right _ _).trans (hh (hS B hBm) (hS t htm) key)

/-- `max{g, min{s, f}}` with `g ≤ f` on `[0, π]`, both quasi-concave. -/
theorem qc_max_min {f g : ℝ → ℝ} (s : ℝ) (hf : QC f) (hg : QC g) (hgf : ∀ x ∈ Icc (0 : ℝ) π, g x ≤ f x) :
    QC fun x => max (g x) (min s (f x)) := by
  intro A t B hA hAt htB hB
  have hAm : A ∈ Icc (0 : ℝ) π := ⟨hA, hAt.trans (htB.trans hB)⟩
  have hBm : B ∈ Icc (0 : ℝ) π := ⟨hA.trans (hAt.trans htB), hB⟩
  set v := min (max (g A) (min s (f A))) (max (g B) (min s (f B))) with hv
  by_cases hvs : v ≤ s
  · -- then `f ≥ v` at both ends, hence at `t`
    have hfA : v ≤ f A := by
      have : v ≤ max (g A) (min s (f A)) := min_le_left _ _
      rcases le_max_iff.1 this with h | h
      · exact h.trans (hgf A hAm)
      · exact h.trans (min_le_right _ _)
    have hfB : v ≤ f B := by
      have : v ≤ max (g B) (min s (f B)) := min_le_right _ _
      rcases le_max_iff.1 this with h | h
      · exact h.trans (hgf B hBm)
      · exact h.trans (min_le_right _ _)
    exact le_max_of_le_right (le_min hvs ((le_min hfA hfB).trans (hf hA hAt htB hB)))
  · push Not at hvs
    -- then `min{s, ·} < v`, so `g ≥ v` at both ends
    have hgA : v ≤ g A := by
      have : v ≤ max (g A) (min s (f A)) := min_le_left _ _
      rcases le_max_iff.1 this with h | h
      · exact h
      · exact absurd (h.trans (min_le_left _ _)) (not_le.2 hvs)
    have hgB : v ≤ g B := by
      have : v ≤ max (g B) (min s (f B)) := min_le_right _ _
      rcases le_max_iff.1 this with h | h
      · exact h
      · exact absurd (h.trans (min_le_left _ _)) (not_le.2 hvs)
    exact le_max_of_le_left ((le_min hgA hgB).trans (hg hA hAt htB hB))

theorem wRad_mono_two {L L' x : ℝ} (hLL : L ≤ L') (hx0 : 0 ≤ x) : wRad L x ≤ wRad L' x :=
  wRad_mono_L hLL hx0

/-- **`Kern_μ` is quasi-concave on `[0, π]`** (`rem:kern-bands`). -/
theorem qc_kern (hP : P.Valid) (d : ℕ) : QC (P.kern d) := by
  have hL1 : 2 ≤ 2 * P.c1 := by linarith [hP.one_le_c1]
  have hL : 2 ≤ 2 * P.c := by linarith [hP.one_le_c1, hP.c1_le_c]
  have hpos : ∀ L, 2 ≤ L → ∀ x ∈ Icc (0 : ℝ) π, 0 ≤ wRad L x := fun L hL x hx =>
    (zero_le_one.trans (one_le_wRad hL hx.1 hx.2))
  have hpow : MonotoneOn (fun y : ℝ => y ^ d) (Ici 0) := fun a ha b _ hab => pow_le_pow_left₀ ha hab d
  have hbase : QC fun x => wRad (2 * P.c) x ^ d :=
    (qc_wRad hL).comp_mono (S := Ici 0) (fun x hx => hpos _ hL x hx) hpow
  have hrung : ∀ r, QC fun x => P.Kr r x ^ d + P.mu r := by
    intro r
    have hK : QC (P.Kr r) := qc_max_min _ (qc_wRad hL) (qc_wRad hL1)
      fun x hx => wRad_mono_L (by linarith [hP.c1_le_c]) hx.1
    have hKpos : ∀ x ∈ Icc (0 : ℝ) π, P.Kr r x ∈ Ici (0 : ℝ) := fun x hx =>
      le_trans (hpos _ hL1 x hx) (le_max_left _ _)
    exact hK.comp_mono hKpos (fun a ha b hb hab => by
      show a ^ d + P.mu r ≤ b ^ d + P.mu r
      linarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ a from ha) hab d])
  intro A t B hA hAt htB hB
  unfold kern
  rw [Finset.le_fold_min]
  refine ⟨?_, fun r hr => ?_⟩
  · exact le_trans (min_le_min (kern_le_phiL d A) (kern_le_phiL d B)) (hbase hA hAt htB hB)
  · exact le_trans (min_le_min (kern_le_Kr d A hr) (kern_le_Kr d B hr)) (hrung r hA hAt htB hB)

/-- **The band rule of `rem:kern-bands`**: on a band `[A, B] ⊆ [0, π]` lying on one side of `π/4`
(`B ≤ π/4` or `π/4 ≤ A`), `φ ≥ min{Kern(A), Kern(B)} − ν 1_{A < π/4}`. A band across `π/4` is
split there by the caller. -/
theorem phi_band_lower (hP : P.Valid) (d : ℕ) {A B t : ℝ} (hA : 0 ≤ A) (hAt : A ≤ t) (htB : t ≤ B)
    (hB : B ≤ π) (hside : B ≤ π / 4 ∨ π / 4 ≤ A) :
    min (P.kern d A) (P.kern d B) - (if A < π / 4 then P.nu else 0) ≤ P.phi d t := by
  have hq := qc_kern hP d hA hAt htB hB
  have hnu0 : 0 ≤ P.nu := Finset.sum_nonneg fun r hr => hP.nu_term_nonneg hr
  unfold phi
  rcases hside with h | h
  · by_cases hA4 : A < π / 4
    · rw [if_pos hA4]
      split_ifs <;> linarith
    · push Not at hA4
      rw [if_neg (not_lt.2 hA4), if_neg (not_lt.2 (hA4.trans hAt))]
      linarith
  · rw [if_neg (not_lt.2 h), if_neg (not_lt.2 (h.trans hAt))]
    linarith

/-! ### The integrated form -/

theorem measurable_fold_min {s : Finset ℕ} {b : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hb : Measurable b)
    (hf : ∀ r, Measurable (f r)) : Measurable fun x => s.fold min (b x) (fun r => f r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    have : (fun x => (insert a s).fold min (b x) (fun r => f r x)) =
        fun x => min (f a x) (s.fold min (b x) (fun r => f r x)) := by
      funext x; rw [Finset.fold_insert ha]
    rw [this]
    exact (hf a).min ih

theorem measurable_kern (d : ℕ) : Measurable (P.kern d) := by
  unfold kern Kr
  exact measurable_fold_min ((measurable_wRad _).pow_const d) fun r =>
    (((measurable_wRad _).max (measurable_const.min (measurable_wRad _))).pow_const d).add_const _

theorem measurable_phi (d : ℕ) : Measurable (P.phi d) := by
  unfold phi
  exact (measurable_kern d).sub (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- `0 ≤ Kern_μ ≤ √2^d` on `[0, π]`. -/
theorem kern_mem (hP : P.Valid) (d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ P.kern d x ∧ P.kern d x ≤ Real.sqrt 2 ^ d := by
  have hL1 : 2 ≤ 2 * P.c1 := by linarith [hP.one_le_c1]
  have hL : 2 ≤ 2 * P.c := by linarith [hP.one_le_c1, hP.c1_le_c]
  have hw0 : 0 ≤ wRad (2 * P.c) x := zero_le_one.trans (one_le_wRad hL hx0 hxπ)
  refine ⟨?_, (kern_le_phiL d x).trans (pow_le_pow_left₀ hw0 (wRad_le_sqrt_two hx0) d)⟩
  unfold kern
  rw [Finset.le_fold_min]
  refine ⟨pow_nonneg hw0 d, fun r hr => ?_⟩
  have hK : 0 ≤ P.Kr r x := le_trans (zero_le_one.trans (one_le_wRad hL1 hx0 hxπ)) (le_max_left _ _)
  exact add_nonneg (pow_nonneg hK d) (hP.mu_nonneg r hr)

/-- `ω{α^< < a} ≤ min{1, k^< C_d(a)}` for `0 ≤ a ≤ π`. -/
theorem measure_near_lt_le {d : ℕ} (hd : 2 ≤ d) (c : E d) (Q : Finset (E d)) (hQc : ∀ b ∈ Q, b ≠ c)
    (cc : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (haπ : a < π) :
    (omega d).real {u : sphere (0 : E d) 1 | alphaE (dirs c (nearList c Q cc)) (u : E d) < a} ≤
      min 1 ((nearList c Q cc).card * capMeasure d a) := by
  classical
  set D := dirs c (nearList c Q cc)
  refine le_min ?_ ?_
  · calc (omega d).real _ ≤ (omega d).real univ := measureReal_mono (subset_univ _)
      _ = 1 := by rw [measureReal_def, omega_univ (by omega), ENNReal.toReal_one]
  · by_cases hne : D.Nonempty
    · have hunit : ∀ η ∈ D, ‖η‖ = 1 := by
        intro η hη
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hη
        exact norm_dir (hQc b (Finset.mem_filter.1 hb).1)
      calc (omega d).real {u : sphere (0 : E d) 1 | alphaE D (u : E d) < a}
          ≤ G D a := measureReal_mono fun u (hu : alphaE D (u : E d) < a) =>
            (le_of_lt hu : alphaE D (u : E d) ≤ a)
        _ ≤ D.card * capMeasure d a := G_le_card_mul_capMeasure hd hne hunit ha0 haπ.le
        _ ≤ (nearList c Q cc).card * capMeasure d a := by
            have hcard : (D.card : ℝ) ≤ (nearList c Q cc).card := by
              exact_mod_cast Finset.card_image_le
            exact mul_le_mul_of_nonneg_right hcard (capMeasure_nonneg' hd ha0 haπ.le)
    · have hempty : {u : sphere (0 : E d) 1 | alphaE D (u : E d) < a} = ∅ := by
        ext u
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
        simp only [alphaE, hne, dite_false]
        exact haπ.le
      rw [hempty, measureReal_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (capMeasure_nonneg' hd ha0 haπ.le)

/-- **`prop:norm-kernel` (c), generalised**: `∫ φ(α_E) dω − charge ≤ ∫ w_Q dω`, with
`charge = Σ_r τ_r (μ_r − μ_{r+1}) min{1, k^< C_d(a_r)}` and `k^< = |Q^<|`. -/
theorem integral_wList_ge (hP : P.Valid) {d : ℕ} (hd : 2 ≤ d) (c : E d) (Q : Finset (E d))
    (hQc : ∀ b ∈ Q, b ≠ c) (hL1 : ∀ b ∈ Q, 2 * P.c1 ≤ dist b c) :
    (∫ u, P.phi d (alphaE (dirs c Q) (u : E d)) ∂(omega d)) - P.charge d (nearList c Q P.c).card ≤
      ∫ u, wList c Q (u : E d) ∂(omega d) := by
  classical
  set β : sphere (0 : E d) 1 → ℝ := fun u => alphaE (dirs c (nearList c Q P.c)) (u : E d)
  have hnu0 : 0 ≤ P.nu := Finset.sum_nonneg fun r hr => hP.nu_term_nonneg hr
  -- integrability
  have hphi_int : Integrable (fun u : sphere (0 : E d) 1 => P.phi d (alphaE (dirs c Q) (u : E d))) (omega d) := by
    refine Integrable.of_bound ((measurable_phi d).comp (measurable_alphaE _)).aestronglyMeasurable
      (Real.sqrt 2 ^ d + P.nu) (Filter.Eventually.of_forall fun u => ?_)
    have hk := kern_mem hP d (alphaE_nonneg (dirs c Q) (u : E d)) (alphaE_le_pi _ _)
    unfold phi
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> split_ifs <;> linarith
  have hind_int : ∀ r, Integrable (fun u : sphere (0 : E d) 1 => if β u < P.a r then (1 : ℝ) else 0) (omega d) := by
    intro r
    refine Integrable.of_bound (Measurable.ite (measurableSet_lt (measurable_alphaE _) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => ?_)
    split_ifs <;> simp
  have hsum_int : Integrable (fun u : sphere (0 : E d) 1 => ∑ r ∈ P.rungs,
      P.tau r * (P.mu r - P.mu (r + 1)) * (if β u < P.a r then (1 : ℝ) else 0)) (omega d) :=
    integrable_finsetSum _ fun r _ => (hind_int r).const_mul _
  -- the pointwise inequality, integrated
  have hmono : ∫ u, (P.phi d (alphaE (dirs c Q) (u : E d)) - ∑ r ∈ P.rungs,
      P.tau r * (P.mu r - P.mu (r + 1)) * (if β u < P.a r then (1 : ℝ) else 0)) ∂(omega d) ≤
      ∫ u, wList c Q (u : E d) ∂(omega d) :=
    integral_mono (hphi_int.sub hsum_int) (integrable_wList c Q)
      fun u => wList_ge_phi_sub hP (by omega) c Q hQc hL1 (u : E d)
  rw [integral_sub hphi_int hsum_int, integral_finset_sum _ fun r _ => (hind_int r).const_mul _] at hmono
  -- each indicator integrates to `ω{β < a_r} ≤ min{1, k^< C_d(a_r)}`
  have hterm : ∀ r ∈ P.rungs, ∫ u, P.tau r * (P.mu r - P.mu (r + 1)) *
      (if β u < P.a r then (1 : ℝ) else 0) ∂(omega d) ≤
      P.tau r * (P.mu r - P.mu (r + 1)) * min 1 ((nearList c Q P.c).card * capMeasure d (P.a r)) := by
    intro r hr
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hP.tau_term_nonneg hr)
    have hset : (fun u : sphere (0 : E d) 1 => if β u < P.a r then (1 : ℝ) else 0) =
        Set.indicator {u | β u < P.a r} 1 := by
      funext u; simp [Set.indicator, β]
    rw [hset, integral_indicator_one (measurableSet_lt (measurable_alphaE _) measurable_const)]
    have hr' := Finset.mem_Icc.1 hr
    exact measure_near_lt_le hd c Q hQc P.c (hP.a_nonneg r hr'.2)
      ((hP.a_lt_half_pi hr'.2).trans (by linarith [Real.pi_pos]))
  have hsum := Finset.sum_le_sum hterm
  unfold charge
  linarith

end KernParams

end Sausage.Census
