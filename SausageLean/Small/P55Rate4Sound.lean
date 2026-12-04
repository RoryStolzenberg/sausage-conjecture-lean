import SausageLean.Small.P55Rate4Corner
import SausageLean.Small.P55PartsX

/-!
# The rate of `Ψ_B` over a parameter box: `rate4Lo` is a lower end of `R^Ψ`

`eq:layer-rate` (pass-7c label) at `d = 5` with `Ψ_B`'s kernel, bounded on a parameter box by
`lem:parts-mono` (pass-7c label) and the bound displayed after it:

* `lam4_cell`: on an open `x`-cell, the kernel `J(x)` lies between the ends of `kern4` (the band
  form, the form elsewhere, or the worse of the two), from the parts over the cell
  (`parts4_sound`, `form3_sound`) at `ρ(x)`, the clamped `t = τ cos x`, `t′ = τ′ cos x`;
* `cell4Lo_le`, `cells4Lo_le`: each cell's term, and their sum, is a lower end of
  `∫ w₂′ J`, the weight `w₂(x_b) − w₂(x_a)` taken against the lower end of `J` where `w₂′ ≥ 0`
  and against its upper end where `w₂′ ≤ 0` (split at `π/4`);
* `rate4Lo_le`: `rate4Lo` is a lower end of `rateParB g τ τ′ cos θ` for every `g` in the box with
  `1 + g > 0`, every `τ`, `τ′` in the enclosures and every `cos θ ∈ [c₁, c₂]`.
-/

open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI

private lemma aux_rs_pt (p : Nat) (x : Int) : Mem p (ptD x) ((x : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

private lemma aux_rs_y {p : Nat} {c : Int} (hc : 0 ≤ c) (hc1 : c ≤ twoPow p) :
    0 ≤ (c : ℝ) / 2 ^ p ∧ (c : ℝ) / 2 ^ p ≤ 1 := by
  have h2p := twoPow_cast_pos p
  refine ⟨div_nonneg (by exact_mod_cast hc) h2p.le, (div_le_one h2p).2 ?_⟩
  rw [← twoPow_cast]; exact_mod_cast hc1

/-! ## The integrand -/

/-- **`Ψ_B`'s kernel on a pair at `x`**, the integrand of `rateParB`. -/
def lam4 (g τk τl cθ x : ℝ) : ℝ :=
  kernPsiB x (vol3 (wallRho g x))
    (cap3 (wallRho g x) (τk * Real.cos x) + cap3 (wallRho g x) (τl * Real.cos x))
    (v2part (wallRho g x) (τk * Real.cos x) (τl * Real.cos x) (Real.arccos cθ))

theorem rateParB_eq (g τk τl cθ : ℝ) :
    rateParB g τk τl cθ = rateOf (lam4 g τk τl cθ (π / 2)) (lam4 g τk τl cθ) := rfl

/-- The kernel as `(aV·vol + aA·A + a₂·v₂)/3`: `(−4, 5, −6)` on the band, `(−4, 6, −9)`
elsewhere. -/
theorem kernPsiB_eq (x V A W : ℝ) :
    kernPsiB x V A W =
      if xMinus 5 < x ∧ x < π / 2 - xMinus 5 then
        (((-4 : Int) : ℝ) * V + ((5 : Int) : ℝ) * A + ((-6 : Int) : ℝ) * W) / 3
      else (((-4 : Int) : ℝ) * V + ((6 : Int) : ℝ) * A + ((-9 : Int) : ℝ) * W) / 3 := by
  unfold kernPsiB; split_ifs <;> push_cast <;> ring

private lemma aux_rs_rho {g x : ℝ} (hg : 0 < 1 + g) : 0 ≤ wallRho g x ∧ wallRho g x ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by
    have : 0 ≤ 2 * Real.cos x ^ 2 / (1 + g) := by positivity
    linarith)⟩

/-- The kernel at `x` in terms of the clamped thresholds `T = clamp(τ cos x)`. -/
private lemma aux_rs_lam4 {g τk τl cθ x : ℝ} (hg : 0 < 1 + g) :
    lam4 g τk τl cθ x =
      kernPsiB x (capF (wallRho g x) (-wallRho g x))
        (capF (wallRho g x) (max (-1) (min (τk * Real.cos x) 1)) +
          capF (wallRho g x) (max (-1) (min (τl * Real.cos x) 1)))
        (v2part (wallRho g x) (max (-1) (min (τk * Real.cos x) 1))
          (max (-1) (min (τl * Real.cos x) 1)) (Real.arccos cθ)) := by
  obtain ⟨h0, h1⟩ := aux_rs_rho (x := x) hg
  unfold lam4
  rw [vol3_eq h0, cap3_eq h0, cap3_eq h0, capF_clampOne h0 h1, capF_clampOne h0 h1,
    v2part_clamp_left h0 h1, v2part_clamp_right h0 h1]

/-- **The kernel on an open cell** lies between the ends of `kern4` computed from the parts over
the cell (`lem:parts-mono` `it:pm-cell`, pass-7c label). -/
theorem lam4_cell {p sl : Nat} {G : DI} {tk tl : TauE} {g τk τl cθ : ℝ} (hg : Mem p G g)
    (hg1 : 0 < 1 + g) (hτk : tk.Mem p τk) (hτl : tl.Mem p τl) {c1 c2 : Int}
    (hc1 : (c1 : ℝ) / 2 ^ p ≤ cθ) (hc2 : cθ ≤ (c2 : ℝ) / 2 ^ p) {ca cb : Int} (hcb : 0 ≤ cb)
    (hcab : cb ≤ ca) (hca : ca ≤ twoPow p) {x : ℝ}
    (hx : x ∈ Ioo (Real.arccos ((ca : ℝ) / 2 ^ p)) (Real.arccos ((cb : ℝ) / 2 ^ p))) :
    let P := parts4 p sl (rhoLo p (add (ofInt p 1) G).lo ca) (rhoHi p (add (ofInt p 1) G).hi cb)
      (tLo p tk ca cb) (tHi p tk ca cb) (tLo p tl ca cb) (tHi p tl ca cb) c1 c2
    ((kern4 p ca cb P).1 : ℝ) / 2 ^ p ≤ lam4 g τk τl cθ x ∧
      lam4 g τk τl cθ x ≤ ((kern4 p ca cb P).2 : ℝ) / 2 ^ p := by
  intro P
  have h2p := twoPow_cast_pos p
  have hca0 : 0 ≤ ca := hcb.trans hcab
  obtain ⟨hya0, hya1⟩ := aux_rs_y hca0 hca
  obtain ⟨hyb0, hyb1⟩ := aux_rs_y hcb (hcab.trans hca)
  have hxa : 0 ≤ x := (Real.arccos_nonneg _).trans hx.1.le
  have hxb : x ≤ π / 2 := hx.2.le.trans (Real.arccos_le_pi_div_two.2 hyb0)
  have hc0 : 0 ≤ Real.cos x := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hxb
  have hcx1 : Real.cos x ≤ (ca : ℝ) / 2 ^ p := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith [pi_pos])
      hx.1.le
    rwa [Real.cos_arccos (by linarith) hya1] at this
  have hcx2 : (cb : ℝ) / 2 ^ p ≤ Real.cos x := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hxa (Real.arccos_le_pi _) hx.2.le
    rwa [Real.cos_arccos (by linarith) hyb1] at this
  have hog : Mem p (add (ofInt p 1) G) (1 + g) := by
    have := mem_add (mem_ofInt p 1) hg; rwa [Int.cast_one] at this
  obtain ⟨hρ0, hρ1⟩ := aux_rs_rho (x := x) hg1
  have hr1 := rhoLo_le (p := p) (ca := ca) hog.1 hc0 hcx1
  have hr2 := le_rhoHi (p := p) hg1 hog.2 hcb hcx2
  have hk1 := tLo_le hτk hcx2 hcx1 hc0
  have hk2 := le_tHi hτk hcx2 hcx1 hc0
  have hl1 := tLo_le hτl hcx2 hcx1 hc0
  have hl2 := le_tHi hτl hcx2 hcx1 hc0
  have hrl0 : 0 ≤ rhoLo p (add (ofInt p 1) G).lo ca := by
    unfold rhoLo sqrtNN; split_ifs <;> simp
  obtain ⟨mV, mA, m2, m0⟩ := parts4_sound (sl := sl) (c1 := c1) (c2 := c2) hrl0 hr1 hr2 hk1 hk2
    hl1 hl2 hc1 hc2
  set ρ := wallRho g x
  set T := max (-1) (min (τk * Real.cos x) 1)
  set T' := max (-1) (min (τl * Real.cos x) 1)
  have he := v0part_eq hρ0 T T' (Real.arccos cθ)
  have hv1 : 0 ≤ capF ρ T + capF ρ T' - 2 * v2part ρ T T' (Real.arccos cθ) := by
    have := v2part_le_left hρ0 T T' (Real.arccos cθ)
    have := v2part_le_right hρ0 T T' (Real.arccos cθ)
    linarith
  have fb := form3_sound (-4) 5 (-6) mV mA m2 m0 (by rw [he]; ring) hv1
  have fs := form3_sound (-4) 6 (-9) mV mA m2 m0 (by rw [he]; ring) hv1
  rw [aux_rs_lam4 hg1, kernPsiB_eq]
  unfold kern4
  dsimp only
  by_cases hB : (!(ltXm p ca) && leXp p cb) = true
  · -- the cell lies in the band
    have hB' := hB
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB'
    have hband : xMinus 5 < x ∧ x < π / 2 - xMinus 5 :=
      ⟨(xm_le_of_not_ltXm hca0 hB'.1).trans_lt hx.1, hx.2.trans_le (le_xp_of_leXp hcb hB'.2)⟩
    rw [if_pos hB, if_pos hband]
    exact fb
  · rw [if_neg hB]
    by_cases hO : (leXm p cb || !(ltXp p ca)) = true
    · -- the cell lies outside the band
      have hO' := hO
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hO'
      have hnb : ¬ (xMinus 5 < x ∧ x < π / 2 - xMinus 5) := by
        rintro ⟨h1, h2⟩
        rcases hO' with hO' | hO'
        · exact absurd h1 (not_lt.2 (hx.2.le.trans (le_xm_of_leXm hcb hO')))
        · exact absurd h2 (not_lt.2 ((xp_le_of_not_ltXp hca0 hO').trans hx.1.le))
      rw [if_pos hO, if_neg hnb]
      exact fs
    · rw [if_neg hO]
      dsimp only
      rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le, imax_eq, Int.cast_max,
        ← max_div_div_right h2p.le]
      split_ifs
      · exact ⟨(min_le_left _ _).trans fb.1, fb.2.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans fs.1, fs.2.trans (le_max_right _ _)⟩

/-! ## Measurability and a bound of the integrand -/

private lemma aux_rs_cap_le_vol {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : capF ρ t ≤ capF ρ (-ρ) := by
  have := capF_add_neg hρ t; have := capF_nonneg hρ (-t); linarith

theorem measurable_lam4 (g τk τl cθ : ℝ) : Measurable (lam4 g τk τl cθ) := by
  have hρ : Continuous fun x => wallRho g x := by unfold wallRho; fun_prop
  have hρ0 : ∀ x, 0 ≤ wallRho g x := fun x => Real.sqrt_nonneg _
  have hcap : ∀ τ : ℝ, Continuous fun x => capF (wallRho g x) (τ * Real.cos x) := fun τ =>
    continuous_capF.comp (hρ.prodMk (by fun_prop))
  have hvol : Continuous fun x => capF (wallRho g x) (-wallRho g x) :=
    continuous_capF.comp (hρ.prodMk hρ.neg)
  have hv2 : Measurable fun x => v2part (wallRho g x) (τk * Real.cos x) (τl * Real.cos x)
      (Real.arccos cθ) :=
    measurable_v2part_comp hρ.measurable (by fun_prop) (by fun_prop) _
  have heq : lam4 g τk τl cθ = fun x =>
      if xMinus 5 < x ∧ x < π / 2 - xMinus 5 then
        (((-4 : Int) : ℝ) * capF (wallRho g x) (-wallRho g x) +
          ((5 : Int) : ℝ) * (capF (wallRho g x) (τk * Real.cos x) +
            capF (wallRho g x) (τl * Real.cos x)) +
          ((-6 : Int) : ℝ) * v2part (wallRho g x) (τk * Real.cos x) (τl * Real.cos x)
            (Real.arccos cθ)) / 3
      else (((-4 : Int) : ℝ) * capF (wallRho g x) (-wallRho g x) +
          ((6 : Int) : ℝ) * (capF (wallRho g x) (τk * Real.cos x) +
            capF (wallRho g x) (τl * Real.cos x)) +
          ((-9 : Int) : ℝ) * v2part (wallRho g x) (τk * Real.cos x) (τl * Real.cos x)
            (Real.arccos cθ)) / 3 := by
    funext x
    unfold lam4
    rw [vol3_eq (hρ0 x), cap3_eq (hρ0 x), cap3_eq (hρ0 x), kernPsiB_eq]
  rw [heq]
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ?_ ?_
  · exact (((measurable_const.mul hvol.measurable).add (measurable_const.mul
      ((hcap τk).measurable.add (hcap τl).measurable))).add (measurable_const.mul hv2)).div_const _
  · exact (((measurable_const.mul hvol.measurable).add (measurable_const.mul
      ((hcap τk).measurable.add (hcap τl).measurable))).add (measurable_const.mul hv2)).div_const _

theorem norm_lam4_le {g : ℝ} (hg : 0 < 1 + g) (τk τl cθ x : ℝ) : ‖lam4 g τk τl cθ x‖ ≤ 40 := by
  rw [aux_rs_lam4 hg, kernPsiB_eq]
  obtain ⟨hρ0, hρ1⟩ := aux_rs_rho (x := x) hg
  set ρ := wallRho g x
  set T := max (-1) (min (τk * Real.cos x) 1)
  set T' := max (-1) (min (τl * Real.cos x) 1)
  have hv := capF_neg_self hρ0
  have hρ3 : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hvol : capF ρ (-ρ) ≤ 4.2 := by rw [hv]; nlinarith [pi_pos, pi_lt_d2]
  have hv0 : 0 ≤ capF ρ (-ρ) := capF_nonneg hρ0 _
  have a1 := capF_nonneg hρ0 T
  have a2 := capF_nonneg hρ0 T'
  have b1 := aux_rs_cap_le_vol hρ0 T
  have b2 := aux_rs_cap_le_vol hρ0 T'
  have w0 := v2part_nonneg ρ T T' (Real.arccos cθ)
  have w1 := v2part_le_left hρ0 T T' (Real.arccos cθ)
  rw [Real.norm_eq_abs, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-! ## A cell, the cells, the end term, the rate -/

private lemma aux_rs_dSec_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) : 0 ≤ dSec x :=
  div_nonneg (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])))
    (by positivity)

private lemma aux_rs_dCsc_nonpos {x : ℝ} (h0 : π / 4 ≤ x) (h1 : x ≤ π / 2) : dCsc x ≤ 0 :=
  neg_nonpos.2 (div_nonneg (mul_nonneg (by norm_num)
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1)) (by positivity))

/-- **One cell** `[arccos c_a, arccos c_b]`: `cell4Lo` is a lower end of `∫ w₂′ J` over it, split
at `π/4` when the cell straddles it. -/
theorem cell4Lo_le {p sl : Nat} {G : DI} {tk tl : TauE} {g τk τl cθ : ℝ} (hg : Mem p G g)
    (hg1 : 0 < 1 + g) (hτk : tk.Mem p τk) (hτl : tl.Mem p τl) {c1 c2 : Int}
    (hc1 : (c1 : ℝ) / 2 ^ p ≤ cθ) (hc2 : cθ ≤ (c2 : ℝ) / 2 ^ p) {ca cb : Int} (hcb : 0 ≤ cb)
    (hcab : cb ≤ ca) (hca : ca ≤ twoPow p)
    {wa wb : DI} (hwa : Mem p wa (wKernel 5 2 (Real.arccos ((ca : ℝ) / 2 ^ p))))
    (hwb : Mem p wb (wKernel 5 2 (Real.arccos ((cb : ℝ) / 2 ^ p)))) :
    IntervalIntegrable (fun x => deriv (wKernel 5 2) x * lam4 g τk τl cθ x) volume
        (Real.arccos ((ca : ℝ) / 2 ^ p)) (Real.arccos ((cb : ℝ) / 2 ^ p)) ∧
      ((cell4Lo p sl G tk tl c1 c2 ca cb wa wb : Int) : ℝ) / 2 ^ p ≤
        ∫ x in Real.arccos ((ca : ℝ) / 2 ^ p)..Real.arccos ((cb : ℝ) / 2 ^ p),
          deriv (wKernel 5 2) x * lam4 g τk τl cθ x := by
  have h2p := twoPow_cast_pos p
  have hca0 : 0 ≤ ca := hcb.trans hcab
  obtain ⟨hyb0, -⟩ := aux_rs_y hcb (hcab.trans hca)
  set xa := Real.arccos ((ca : ℝ) / 2 ^ p)
  set xb := Real.arccos ((cb : ℝ) / 2 ^ p)
  have hxab : xa ≤ xb :=
    Real.arccos_le_arccos (div_le_div_of_nonneg_right (by exact_mod_cast hcab) h2p.le)
  have hxa0 : 0 ≤ xa := Real.arccos_nonneg _
  have hxb2 : xb ≤ π / 2 := Real.arccos_le_pi_div_two.2 hyb0
  have hLU := fun x (hx : x ∈ Ioo xa xb) =>
    lam4_cell (sl := sl) hg hg1 hτk hτl hc1 hc2 hcb hcab hca hx
  have hmeas : AEStronglyMeasurable (lam4 g τk τl cθ) volume :=
    (measurable_lam4 g τk τl cθ).aestronglyMeasurable
  have hbd := norm_lam4_le hg1 τk τl cθ
  set P := parts4 p sl (rhoLo p (add (ofInt p 1) G).lo ca) (rhoHi p (add (ofInt p 1) G).hi cb)
    (tLo p tk ca cb) (tHi p tk ca cb) (tLo p tl ca cb) (tHi p tl ca cb) c1 c2
  set L := (kern4 p ca cb P).1
  set U := (kern4 p ca cb P).2
  have hcell : cell4Lo p sl G tk tl c1 c2 ca cb wa wb =
      if secSide p cb then (mul p (sub wb wa) (ptD L)).lo
      else if secSide p ca then
        (mul p (sub (wQ p) wa) (ptD L)).lo + (mul p (sub wb (wQ p)) (ptD U)).lo
      else (mul p (sub wb wa) (ptD U)).lo := rfl
  rw [hcell]
  split_ifs with hb ha
  · have hxb4 := le_quarter_of_secSide hcb hb
    obtain ⟨i1, i2⟩ := piece_lower (L := (L : ℝ) / 2 ^ p) hxab
      (fun x hx => deriv_wKernel_sec (hxa0.trans_lt hx.1) (hx.2.trans_le hxb4))
      (continuousOn_dSec hxa0 hxb4) (integral_dSec hxa0 hxab hxb4) hmeas hbd
      (Or.inl fun x hx => ⟨aux_rs_dSec_nonneg (hxa0.trans hx.1.le) (hx.2.le.trans hxb4),
        (hLU x hx).1⟩)
    refine ⟨i1, le_trans ?_ i2⟩
    have := (mem_mul (mem_sub hwb hwa) (aux_rs_pt p L)).1
    linarith
  · have hxa4 := le_quarter_of_secSide hca0 ha
    have hxb4 := quarter_lt_of_not_secSide hcb (by simpa using hb)
    obtain ⟨i1, i2⟩ := piece_lower (L := (L : ℝ) / 2 ^ p) hxa4
      (fun x hx => deriv_wKernel_sec (hxa0.trans_lt hx.1) hx.2)
      (continuousOn_dSec hxa0 le_rfl) (integral_dSec hxa0 hxa4 le_rfl) hmeas hbd
      (Or.inl fun x hx => ⟨aux_rs_dSec_nonneg (hxa0.trans hx.1.le) hx.2.le,
        (hLU x ⟨hx.1, hx.2.trans hxb4⟩).1⟩)
    obtain ⟨j1, j2⟩ := piece_lower (L := (U : ℝ) / 2 ^ p) hxb4.le
      (fun x hx => deriv_wKernel_csc hx.1 (hx.2.trans_le hxb2))
      (continuousOn_dCsc le_rfl hxb2) (integral_dCsc le_rfl hxb4.le hxb2) hmeas hbd
      (Or.inr fun x hx => ⟨aux_rs_dCsc_nonpos hx.1.le (hx.2.le.trans hxb2),
        (hLU x ⟨hxa4.trans_lt hx.1, hx.2⟩).2⟩)
    refine ⟨i1.trans j1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 j1]
    have m1 := (mem_mul (mem_sub (mem_wQ p) hwa) (aux_rs_pt p L)).1
    have m2 := (mem_mul (mem_sub hwb (mem_wQ p)) (aux_rs_pt p U)).1
    push_cast
    rw [add_div]
    linarith
  · have hxa4 := quarter_lt_of_not_secSide hca0 (by simpa using ha)
    obtain ⟨i1, i2⟩ := piece_lower (L := (U : ℝ) / 2 ^ p) hxab
      (fun x hx => deriv_wKernel_csc (hxa4.trans hx.1) (hx.2.trans_le hxb2))
      (continuousOn_dCsc hxa4.le hxb2) (integral_dCsc hxa4.le hxab hxb2) hmeas hbd
      (Or.inr fun x hx => ⟨aux_rs_dCsc_nonpos (hxa4.le.trans hx.1.le) (hx.2.le.trans hxb2),
        (hLU x hx).2⟩)
    refine ⟨i1, le_trans ?_ i2⟩
    have := (mem_mul (mem_sub hwb hwa) (aux_rs_pt p U)).1
    linarith

/-- **The cells from `x = arccos(c/2^p)` to `π/2`**: `cells4Lo` is a lower end of the
integral. -/
theorem cells4Lo_le {p sl : Nat} {G : DI} {tk tl : TauE} {g τk τl cθ : ℝ} (hg : Mem p G g)
    (hg1 : 0 < 1 + g) (hτk : tk.Mem p τk) (hτl : tl.Mem p τl) {c1 c2 : Int}
    (hc1 : (c1 : ℝ) / 2 ^ p ≤ cθ) (hc2 : cθ ≤ (c2 : ℝ) / 2 ^ p) :
    ∀ (grid : List Int) (c : Int) (wc : DI) (S : Int), 0 ≤ c → c ≤ twoPow p →
      Mem p wc (wKernel 5 2 (Real.arccos ((c : ℝ) / 2 ^ p))) →
      cells4Lo p sl G tk tl c1 c2 c wc grid = some S →
      IntervalIntegrable (fun x => deriv (wKernel 5 2) x * lam4 g τk τl cθ x) volume
          (Real.arccos ((c : ℝ) / 2 ^ p)) (π / 2) ∧
        (S : ℝ) / 2 ^ p ≤ ∫ x in Real.arccos ((c : ℝ) / 2 ^ p)..π / 2,
          deriv (wKernel 5 2) x * lam4 g τk τl cθ x
  | [], c, wc, S, _, _, _, h => by
    simp only [cells4Lo] at h
    split_ifs at h with hc
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    rw [Option.some.injEq] at h
    subst h
    simp [Real.arccos_zero]
  | c' :: rest, c, wc, S, hc0, hc1', hwc, h => by
    simp only [cells4Lo] at h
    split_ifs at h with hcc
    obtain ⟨h0', h1'⟩ : 0 ≤ c' ∧ c' ≤ c := by
      simp only [Bool.and_eq_true, ile_iff] at hcc; exact hcc
    rcases hw : wAt p c' with _ | wc'
    · simp [hw] at h
    · rcases hs : cells4Lo p sl G tk tl c1 c2 c' wc' rest with _ | s'
      · simp [hw, hs] at h
      · simp only [hw, hs, Option.some.injEq] at h
        subst h
        have hwc' := mem_wAt h0' (h1'.trans hc1') hw
        obtain ⟨ih1, ih2⟩ :=
          cells4Lo_le hg hg1 hτk hτl hc1 hc2 rest c' wc' s' h0' (h1'.trans hc1') hwc' hs
        obtain ⟨c1', c2'⟩ := cell4Lo_le (sl := sl) hg hg1 hτk hτl hc1 hc2 h0' h1' hc1' hwc hwc'
        refine ⟨c1'.trans ih1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals c1' ih1]
        push_cast
        rw [add_div]
        linarith

/-- **The end term**: at `x = π/2`, `ρ = 1` and `t = t′ = 0`, and the kernel is the form
`(−4, 6, −9)/3`. -/
theorem lam4_end {p sl : Nat} {g τk τl cθ : ℝ} (hg1 : 0 < 1 + g) {c1 c2 : Int}
    (hc1 : (c1 : ℝ) / 2 ^ p ≤ cθ) (hc2 : cθ ≤ (c2 : ℝ) / 2 ^ p) :
    ((form3 (-4) 6 (-9) (parts4 p sl (twoPow p) (twoPow p) 0 0 0 0 c1 c2)).1 : ℝ) / 2 ^ p ≤
      lam4 g τk τl cθ (π / 2) := by
  have h2p := twoPow_cast_pos p
  have h1 : ((twoPow p : Int) : ℝ) / 2 ^ p = 1 := by rw [twoPow_cast, div_self h2p.ne']
  have hρ : wallRho g (π / 2) = 1 := by
    unfold wallRho; rw [Real.cos_pi_div_two]; simp
  have hT : ∀ τ : ℝ, max (-1) (min (τ * Real.cos (π / 2)) 1) = 0 := fun τ => by
    rw [Real.cos_pi_div_two, mul_zero]; norm_num
  have hx0 : 0 ≤ xMinus 5 := Real.arccos_nonneg _
  rw [aux_rs_lam4 hg1, kernPsiB_eq, if_neg (fun h => by linarith [h.2]), hρ, hT, hT]
  have z0 : ((0 : Int) : ℝ) / 2 ^ p = 0 := by simp
  obtain ⟨mV, mA, m2, m0⟩ := parts4_sound (p := p) (sl := sl) (r1 := twoPow p) (r2 := twoPow p)
    (k1 := 0) (k2 := 0) (l1 := 0) (l2 := 0) (ρ := 1) (t := 0) (t' := 0) (twoPow_pos p).le
    h1.le h1.ge z0.le z0.ge z0.le z0.ge hc1 hc2
  have he := v0part_eq zero_le_one 0 0 (Real.arccos cθ)
  have hv1 : 0 ≤ capF 1 0 + capF 1 0 - 2 * v2part 1 0 0 (Real.arccos cθ) := by
    have := v2part_le_left zero_le_one 0 0 (Real.arccos cθ); linarith
  exact (form3_sound (-4) 6 (-9) mV mA m2 m0 (by rw [he]; ring) hv1).1

/-- **`rate4Lo` is a lower end of `R^Ψ`** (`eq:layer-rate`, pass-7c label) at every pair cosine
`g ∈ G` with `1 + g > 0`, every `τ ∈ tk`, `τ′ ∈ tl` and every `cos θ ∈ [c₁, c₂]`. -/
theorem rate4Lo_le {p sl : Nat} {G : DI} {tk tl : TauE} {g τk τl cθ : ℝ} (hg : Mem p G g)
    (hg1 : 0 < 1 + g) (hτk : tk.Mem p τk) (hτl : tl.Mem p τl) {c1 c2 : Int}
    (hc1 : (c1 : ℝ) / 2 ^ p ≤ cθ) (hc2 : cθ ≤ (c2 : ℝ) / 2 ^ p) {grid : List Int} {R : Int}
    (h : rate4Lo p sl G tk tl c1 c2 grid = some R) :
    (R : ℝ) / 2 ^ p ≤ rateParB g τk τl cθ := by
  have h2p := twoPow_cast_pos p
  rcases grid with _ | ⟨c, rest⟩
  · simp [rate4Lo] at h
  simp only [rate4Lo] at h
  split_ifs at h with hc
  have hc' : c = twoPow p := by simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.1
  subst hc'
  rcases hw : wAt p (twoPow p) with _ | wc
  · simp [hw] at h
  rcases hs : cells4Lo p sl G tk tl c1 c2 (twoPow p) wc rest with _ | I
  · simp [hw, hs] at h
  simp only [hw, hs] at h
  have hwc := mem_wAt (twoPow_pos p).le le_rfl hw
  obtain ⟨-, hI⟩ := cells4Lo_le hg hg1 hτk hτl hc1 hc2 rest _ wc I (twoPow_pos p).le le_rfl hwc hs
  rw [twoPow_cast, div_self h2p.ne', Real.arccos_one] at hI
  have hE := lam4_end (sl := sl) (τk := τk) (τl := τl) hg1 hc1 hc2
  set Je := (form3 (-4) 6 (-9) (parts4 p sl (twoPow p) (twoPow p) 0 0 0 0 c1 c2)).1
  simp only [rate4FromI] at h
  split_ifs at h with hden
  rw [Option.some.injEq] at h
  subst h
  have hden0 : 0 < (divNat (mul p (ofInt p 8) (mul p (piI p) (piI p))) 3).lo := by
    have := (ile_iff _ _).1 hden; omega
  have mnum := mem_add (mem_mul (mem_ofRat p 14 (by norm_num : 0 < 15)) (aux_rs_pt p Je))
    (mem_mul (mem_ofRat p 16 (by norm_num : 0 < 15)) (aux_rs_pt p I))
  have mden := mem_divNat (n := 3) (by norm_num)
    (mem_mul (mem_ofInt p 8) (mem_mul (mem_piI p) (mem_piI p)))
  have hq := (mem_divPos hden0 mnum mden).1
  refine hq.trans ?_
  rw [rateParB_eq, rateOf, K_five, kappa_five_eq]
  have hpi := pi_pos
  have hd : ((8 : Int) : ℝ) * (π * π) / ((3 : ℕ) : ℝ) = 5 * (8 * π ^ 2 / 15) := by push_cast; ring
  rw [hd]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hK : (0 : ℝ) ≤ 2 - 16 / 15 := by norm_num
  have a := mul_le_mul_of_nonneg_left hE hK
  have b := mul_le_mul_of_nonneg_left hI (by norm_num : (0 : ℝ) ≤ 16 / 15)
  push_cast
  linarith

end Sausage.Small.P55
