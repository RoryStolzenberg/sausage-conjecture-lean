import SausageLean.Trk.Leaf

/-!
# Enclosure, part 1: the checker's radii, caps and `M` enclose the real family
(`lem:d5-cert`; `Cert/TrkLeaf.lean` `aK`, `tStep`, `radii`, `caps`, `capT`,
`mEncl`, `setup`)

For `(ℓ, g)` in the box (`Box.Mem`), `ℓ ≥ 1`, `g ∈ (0, 1]⁶`, with `l2 := DI.mul 48 b.l b.l`:
* `aK 48 l2 k` encloses `aR ℓ k = √(rk2 k − ℓ²)` (`r2` encloses `rk2` by `mem_ofRat`; `mem_sub`,
  `mem_sqrtNN` — the clamp at `0` is harmless since `Real.sqrt` of a negative is `0`);
* `radii 48 b l2 = some ts` encloses `tmin ℓ g`: `lo ≤ tmin`, and `tmin ≤ hi` unless `unb`
  (`tStep` folds `max` over `i < k` of `t_i / g_ik` with `divLo (t_i.lo) (g_ik.hi) ≤ t_i/g_ik ≤
  divHi (t_i.hi) (g_ik.lo)`; `radii = none` iff some `g_ik.hi ≤ 0`, excluded by `g > 0` in the
  box… in fact `radii = some` is an assumption here);
* the caps `capsR (caps 48 route ts)` (vertex `0` never capped; otherwise `3`, or `min 3 lo` on
  the box route for a loose radius) and `capT` enclose the capped radius `tcap τ (tmin ℓ g) k`;
  `capped = false ⟹ tmin k ≤ τ k` wherever a cap is given; a radius that IS capped at `(ℓ, g)`
  (`τ k < tmin k`) is FLAGGED (`unb ∨ hi > τ`);
* `mEncl 48 b l2 ts τs = (Mlo, Mhi, capped)` encloses `Mfam ℓ g τ` entrywise in `quad_coefs`
  order (`midx`): the diagonal `t'_k²`, the off-diagonal `t'_j · min(t_k g_jk, τ_k g_jk)` with
  `t_k g_jk = max(a_k g_jk, t_j, max_{i<k, i≠j} t_i g_jk / g_ik)` (the `i = j` branch is `t_j`
  exactly, no division); every entry of `Mlo` is `≥ 0` (clamped), so `Int.toNat` in `setup` is
  lossless.
The semantics of the copied dyadic operations are `Cert/TrkSound.lean`'s `mem_*` (`DI.Mem 48 I x`
is `I.lo/2⁴⁸ ≤ x ≤ I.hi/2⁴⁸`); for the scalar helpers `mulLo/mulHi/divLo/divHi` on nonnegative
operands prove the one-sided bounds directly from `fdiv_le`/`le_cdiv` (`Cert/Dyadic.lean`, via
`fdiv_eq`/`cdiv_eq`). Lane `leantrk`, 2026-10-07. Helper: `leantrk-encl1`.
-/

open Sausage.Cert.Trk

noncomputable section

namespace Sausage.Trk

private theorem aux_e1_S_pos : (0 : ℝ) < 2 ^ 48 := by positivity

private theorem aux_e1_twoPow : ((twoPow 48 : ℤ) : ℝ) = 2 ^ 48 := by
  unfold twoPow; push_cast; norm_num

private theorem aux_e1_twoPow_pos : (0 : ℤ) < twoPow 48 := by
  unfold twoPow; positivity

private theorem aux_e1_imax (a b : ℤ) : imax a b = max a b := by
  rw [Sausage.Cert.Trk.imax_eq, Sausage.Cert.imax_eq]

private theorem aux_e1_imin (a b : ℤ) : imin a b = min a b := by
  rw [Sausage.Cert.Trk.imin_eq, Sausage.Cert.imin_eq]

private theorem aux_e1_ile (a b : ℤ) : ile a b = true ↔ a ≤ b := by
  rw [Sausage.Cert.Trk.ile_eq, Sausage.Cert.ile_iff]

private theorem aux_e1_ile_false (a b : ℤ) : ile a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, aux_e1_ile, not_le]

private theorem aux_e1_fdiv_le {n d : ℤ} (hd : 0 < d) : ((fdiv n d : ℤ) : ℝ) ≤ (n : ℝ) / d :=
  Sausage.Cert.fdiv_le hd

private theorem aux_e1_le_cdiv {n d : ℤ} (hd : 0 < d) : (n : ℝ) / d ≤ ((cdiv n d : ℤ) : ℝ) :=
  Sausage.Cert.le_cdiv hd

private theorem aux_e1_mulLo (x y : ℤ) :
    ((mulLo 48 x y : ℤ) : ℝ) / 2 ^ 48 ≤ ((x : ℝ) / 2 ^ 48) * ((y : ℝ) / 2 ^ 48) := by
  have h := aux_e1_fdiv_le (n := x * y) aux_e1_twoPow_pos
  rw [aux_e1_twoPow] at h
  unfold mulLo
  have hS := aux_e1_S_pos
  calc ((fdiv (x * y) (twoPow 48) : ℤ) : ℝ) / 2 ^ 48 ≤ ((x * y : ℤ) : ℝ) / 2 ^ 48 / 2 ^ 48 :=
        div_le_div_of_nonneg_right h hS.le
    _ = _ := by push_cast; ring

private theorem aux_e1_mulHi (x y : ℤ) :
    ((x : ℝ) / 2 ^ 48) * ((y : ℝ) / 2 ^ 48) ≤ ((mulHi 48 x y : ℤ) : ℝ) / 2 ^ 48 := by
  have h := aux_e1_le_cdiv (n := x * y) aux_e1_twoPow_pos
  rw [aux_e1_twoPow] at h
  unfold mulHi
  have hS := aux_e1_S_pos
  calc ((x : ℝ) / 2 ^ 48) * ((y : ℝ) / 2 ^ 48) = ((x * y : ℤ) : ℝ) / 2 ^ 48 / 2 ^ 48 := by
        push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right h hS.le

private theorem aux_e1_divLo (x y : ℤ) (hy : 0 < y) :
    ((divLo 48 x y : ℤ) : ℝ) / 2 ^ 48 ≤ ((x : ℝ) / 2 ^ 48) / ((y : ℝ) / 2 ^ 48) := by
  have h := aux_e1_fdiv_le (n := x * twoPow 48) hy
  unfold divLo
  have hS := aux_e1_S_pos
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  calc ((fdiv (x * twoPow 48) y : ℤ) : ℝ) / 2 ^ 48 ≤ ((x * twoPow 48 : ℤ) : ℝ) / y / 2 ^ 48 :=
        div_le_div_of_nonneg_right h hS.le
    _ = _ := by push_cast; rw [aux_e1_twoPow]; field_simp

private theorem aux_e1_divHi (x y : ℤ) (hy : 0 < y) :
    ((x : ℝ) / 2 ^ 48) / ((y : ℝ) / 2 ^ 48) ≤ ((divHi 48 x y : ℤ) : ℝ) / 2 ^ 48 := by
  have h := aux_e1_le_cdiv (n := x * twoPow 48) hy
  unfold divHi
  have hS := aux_e1_S_pos
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  calc ((x : ℝ) / 2 ^ 48) / ((y : ℝ) / 2 ^ 48) = ((x * twoPow 48 : ℤ) : ℝ) / y / 2 ^ 48 := by
        push_cast; rw [aux_e1_twoPow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h hS.le

/-- `a ≤ A`, `b ≤ B` with `0 ≤ a`, `0 ≤ B` give `ab ≤ AB` (no sign condition on `b`). -/
private theorem aux_e1_mul_le {a A b B : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (hbB : b ≤ B) (hB : 0 ≤ B) :
    a * b ≤ A * B := by
  rcases le_or_gt 0 b with hb | hb
  · exact mul_le_mul haA hbB hb (ha.trans haA)
  · have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hb.le
    exact this.trans (mul_nonneg (ha.trans haA) hB)

/-- `x ≤ X`, `0 ≤ X`, `0 < g ≤ H` give `x / H ≤ X / g` (no sign condition on `x`). -/
private theorem aux_e1_div_le {x X g H : ℝ} (hx : x ≤ X) (hX : 0 ≤ X) (hg : 0 < g) (hgH : g ≤ H) :
    x / H ≤ X / g := by
  have hH : 0 < H := hg.trans_le hgH
  rcases le_or_gt 0 x with h0 | h0
  · exact (div_le_div_of_nonneg_left h0 hg hgH).trans (div_le_div_of_nonneg_right hx hg.le)
  · exact (div_nonpos_of_nonpos_of_nonneg h0.le hH.le).trans (div_nonneg hX hg.le)

/-- `0 ≤ X ≤ Y`, `0 < L ≤ g` give `X / g ≤ Y / L`. -/
private theorem aux_e1_le_div {X Y g L : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hL : 0 < L) (hLg : L ≤ g) :
    X / g ≤ Y / L :=
  (div_le_div_of_nonneg_right hXY (hL.trans_le hLg).le).trans
    (div_le_div_of_nonneg_left (hX.trans hXY) hL hLg)


/-- `gOf_mem` is false for `i > k`: `Box.gOf` reads `pidx i k`, which is `5` for every pair outside
`(0,1),(0,2),(0,3),(1,2),(1,3)` (so `b.gOf 1 0` is the `(2,3)` interval), whereas `gOf g 1 0 = g 0`. -/
theorem aux_e1_counterexample_gOf_mem :
    ¬ (∀ {b : Box} {ℓ : ℝ} {g : Fin 6 → ℝ} (_hmem : b.Mem ℓ g) {i k : Fin 4} (_hik : i ≠ k),
      DI.Mem 48 (b.gOf i k) (gOf g i k)) := by
  intro h
  have hm : (⟨⟨0, 0⟩, [⟨0, 2 ^ 48⟩, ⟨0, 2 ^ 48⟩, ⟨0, 2 ^ 48⟩, ⟨0, 2 ^ 48⟩, ⟨0, 2 ^ 48⟩, ⟨0, 0⟩]⟩ :
      Box).Mem 0 ![1, 1, 1, 1, 1, 0] := by
    refine ⟨?_, fun k => ?_⟩
    · unfold DI.Mem Sausage.Cert.DI.Mem DI.toOrig; norm_num
    · fin_cases k <;> (unfold DI.Mem Sausage.Cert.DI.Mem DI.toOrig; norm_num)
  have := (h hm (i := 1) (k := 0) (by decide)).2
  revert this
  unfold DI.toOrig gOf
  norm_num [Box.gOf, pidx, pidxF]

/-- The true form of `gOf_mem`: for `i < k` the checker's Gram interval encloses `gOf g i k`. -/
theorem aux_e1_gOf_mem_lt {b : Box} {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) {i k : Fin 4}
    (hik : i < k) : DI.Mem 48 (b.gOf i k) (gOf g i k) := by
  fin_cases i <;> fin_cases k <;> simp at hik <;>
    first
    | exact hmem.2 0 | exact hmem.2 1 | exact hmem.2 2 | exact hmem.2 3 | exact hmem.2 4
    | exact hmem.2 5

/-- The Gram entry `b.gOf i k` encloses `gOf g i k` for `i < k` (the only order the checker
reads; for `i > k` it is false, `aux_e1_counterexample_gOf_mem`). -/
theorem gOf_mem {b : Box} {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) {i k : Fin 4} (hik : i < k) :
    DI.Mem 48 (b.gOf i k) (gOf g i k) :=
  aux_e1_gOf_mem_lt hmem hik

/-- `r2 48 k` encloses `rk2 k`. -/
theorem r2_mem (k : Fin 4) : DI.Mem 48 (r2 48 k) (rk2 k) := by
  fin_cases k
  · have h : rk2 0 = ((4 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num [rk2]
    change DI.Mem 48 (DI.ofRat 48 4 3) (rk2 0); rw [h]; exact mem_ofRat 48 4 (by norm_num)
  · have h : rk2 1 = ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num [rk2]
    change DI.Mem 48 (DI.ofRat 48 3 2) (rk2 1); rw [h]; exact mem_ofRat 48 3 (by norm_num)
  · have h : rk2 2 = ((8 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num [rk2]
    change DI.Mem 48 (DI.ofRat 48 8 5) (rk2 2); rw [h]; exact mem_ofRat 48 8 (by norm_num)
  · have h : rk2 3 = ((5 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num [rk2]
    change DI.Mem 48 (DI.ofRat 48 5 3) (rk2 3); rw [h]; exact mem_ofRat 48 5 (by norm_num)

theorem aK_mem {l2 : DI} {ℓ : ℝ} (hl2 : DI.Mem 48 l2 (ℓ ^ 2)) (k : Fin 4) :
    DI.Mem 48 (aK 48 l2 k) (aR ℓ k) :=
  mem_sqrtNN (mem_sub (r2_mem k) hl2)

theorem l2_mem {b : Box} {ℓ : ℝ} (h : DI.Mem 48 b.l ℓ) : DI.Mem 48 (DI.mul 48 b.l b.l) (ℓ ^ 2) := by
  rw [sq]; exact mem_mul h h

private theorem aux_e1_aK_lo (l2 : DI) (k : ℕ) : 0 ≤ (aK 48 l2 k).lo := by
  unfold aK DI.sqrtNN; exact Int.natCast_nonneg _


/-! ### Real facts about `tmin` -/

private theorem aux_e1_gOf_pos {g : Fin 6 → ℝ} (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (i k : Fin 4) :
    0 < gOf g i k := by
  unfold gOf; split_ifs
  · norm_num
  · exact (hg _).1

private theorem aux_e1_aR_nn (ℓ : ℝ) (k : Fin 4) : 0 ≤ aR ℓ k := Real.sqrt_nonneg _

private theorem aux_e1_tmin_aR (ℓ : ℝ) (g : Fin 6 → ℝ) (k : Fin 4) : aR ℓ k ≤ tmin ℓ g k := by
  fin_cases k
  · exact le_refl _
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_max_left _ _

private theorem aux_e1_tmin_nn (ℓ : ℝ) (g : Fin 6 → ℝ) (k : Fin 4) : 0 ≤ tmin ℓ g k :=
  (aux_e1_aR_nn ℓ k).trans (aux_e1_tmin_aR ℓ g k)

private theorem aux_e1_tmin_L (ℓ : ℝ) (g : Fin 6 → ℝ) {i k : Fin 4} (hik : i < k) :
    tmin ℓ g i / gOf g i k ≤ tmin ℓ g k := by
  fin_cases i <;> fin_cases k <;> simp at hik
  · exact le_max_right _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

private theorem aux_e1_tmin_U (ℓ : ℝ) (g : Fin 6 → ℝ) (k : Fin 4) {M : ℝ} (hA : aR ℓ k ≤ M)
    (hI : ∀ i : Fin 4, i < k → tmin ℓ g i / gOf g i k ≤ M) : tmin ℓ g k ≤ M := by
  fin_cases k
  · exact hA
  · exact max_le hA (hI 0 (by decide))
  · exact max_le hA (max_le (hI 0 (by decide)) (hI 1 (by decide)))
  · exact max_le hA (max_le (hI 0 (by decide)) (max_le (hI 1 (by decide)) (hI 2 (by decide))))

/-! ### `tStep` -/

private def aux_e1_stepF (b : Box) (ts : List Rad) (k : Nat) : Option Rad → ℕ → Option Rad :=
  fun (o : Option Rad) i => o.bind fun r =>
      let ti := ts.getD i ⟨0, 0, true⟩
      let gik := b.gOf i k
      if ile gik.hi 0 then none else
      let lo' := divLo 48 ti.lo gik.hi
      let unb' := ti.unb || ile gik.lo 0
      let hi' := if unb' then r.hi else divHi 48 ti.hi gik.lo
      some ⟨imax r.lo lo', imax r.hi hi', r.unb || unb'⟩

private theorem aux_e1_tStep_eq (b : Box) (ts : List Rad) (k : Nat) (ak : DI) :
    tStep 48 b ts k ak =
      (List.range k).foldl (aux_e1_stepF b ts k) (some ⟨ak.lo, ak.hi, false⟩) := rfl

private theorem aux_e1_stepFold (b : Box) (ts : List Rad) (k : ℕ) (ak : DI) (A : ℝ)
    (T G : ℕ → ℝ) (hA : DI.Mem 48 ak A) : ∀ n : ℕ,
    (∀ i < n, ((ts.getD i ⟨0, 0, true⟩).lo : ℝ) / 2 ^ 48 ≤ T i ∧
      ((ts.getD i ⟨0, 0, true⟩).unb = false → T i ≤ ((ts.getD i ⟨0, 0, true⟩).hi : ℝ) / 2 ^ 48)
      ∧ 0 ≤ T i) →
    (∀ i < n, DI.Mem 48 (b.gOf i k) (G i) ∧ 0 < G i) →
    ∀ r, (List.range n).foldl (aux_e1_stepF b ts k) (some ⟨ak.lo, ak.hi, false⟩) = some r →
      ak.lo ≤ r.lo ∧
      (∀ X, A ≤ X → (∀ i < n, T i / G i ≤ X) → (r.lo : ℝ) / 2 ^ 48 ≤ X) ∧
      (r.unb = false → A ≤ (r.hi : ℝ) / 2 ^ 48 ∧ ∀ i < n, T i / G i ≤ (r.hi : ℝ) / 2 ^ 48) := by
  intro n
  induction n with
  | zero =>
    intro _ _ r h
    simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at h
    subst h
    exact ⟨le_refl _, fun X hX _ => hA.1.trans hX,
      fun _ => ⟨hA.2, fun i hi => absurd hi (by omega)⟩⟩
  | succ n ih =>
    intro hT hG r h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    have ih' := ih (fun i hi => hT i (by omega)) (fun i hi => hG i (by omega))
    rcases ho : (List.range n).foldl (aux_e1_stepF b ts k) (some ⟨ak.lo, ak.hi, false⟩) with
      _ | r0
    · rw [ho] at h; simp [aux_e1_stepF] at h
    rw [ho] at h
    obtain ⟨ih1, ih2, ih3⟩ := ih' r0 ho
    obtain ⟨hTlo, hThi, hT0⟩ := hT n (by omega)
    obtain ⟨hGm, hG0⟩ := hG n (by omega)
    simp only [aux_e1_stepF, Option.bind_some] at h
    by_cases hgh : ile (b.gOf n k).hi 0 = true
    · simp [hgh] at h
    simp only [hgh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [Bool.not_eq_true, aux_e1_ile_false] at hgh
    have hS := aux_e1_S_pos
    have hghR : (0 : ℝ) < ((b.gOf n k).hi : ℝ) / 2 ^ 48 := hG0.trans_le hGm.2
    have hlo' : ((divLo 48 (ts.getD n ⟨0, 0, true⟩).lo (b.gOf n k).hi : ℤ) : ℝ) / 2 ^ 48 ≤
        T n / G n :=
      (aux_e1_divLo _ _ hgh).trans (aux_e1_div_le hTlo hT0 hG0 hGm.2)
    refine ⟨?_, ?_, ?_⟩
    · simp only [aux_e1_imax]; exact ih1.trans (le_max_left _ _)
    · intro X hX hI
      simp only [aux_e1_imax]
      rw [Int.cast_max, ← max_div_div_right hS.le]
      exact max_le (ih2 X hX fun i hi => hI i (by omega)) (hlo'.trans (hI n (by omega)))
    · intro hu
      simp only [Bool.or_eq_false_iff] at hu
      obtain ⟨hu0, hu1, hu2⟩ := hu
      obtain ⟨ihA, ihI⟩ := ih3 hu0
      simp only [hu1, hu2, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        aux_e1_imax]
      rw [aux_e1_ile_false] at hu2
      have hglR : (0 : ℝ) < ((b.gOf n k).lo : ℝ) / 2 ^ 48 := by
        apply div_pos _ hS; exact_mod_cast hu2
      rw [Int.cast_max, ← max_div_div_right hS.le]
      refine ⟨ihA.trans (le_max_left _ _), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact (ihI i hi).trans (le_max_left _ _)
      · subst hi
        refine le_trans ?_ (le_max_right _ _)
        exact (aux_e1_le_div hT0 (hThi hu1) hglR hGm.1).trans (aux_e1_divHi _ _ hu2)


/-! ### `radii` -/

/-- A radius enclosure of `x`: nonnegative lower end, `lo ≤ x`, and `x ≤ hi` unless `unb`. -/
private def aux_e1_RadOK (r : Rad) (x : ℝ) : Prop :=
  0 ≤ r.lo ∧ (r.lo : ℝ) / 2 ^ 48 ≤ x ∧ (r.unb = false → x ≤ (r.hi : ℝ) / 2 ^ 48)

set_option maxHeartbeats 400000 in
-- the `Fin`/`Nat` index casts in the `stepFold` instantiation exceed the default `whnf` budget
private theorem aux_e1_tStep_ok {b : Box} {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g)
    (hg : ∀ k, 0 < g k ∧ g k ≤ 1) {l2 : DI} (hl2 : DI.Mem 48 l2 (ℓ ^ 2)) (ts : List Rad)
    (k : Fin 4) {r : Rad} (h : tStep 48 b ts k (aK 48 l2 k) = some r)
    (hts : ∀ i : Fin 4, i < k → aux_e1_RadOK (ts.getD i ⟨0, 0, true⟩) (tmin ℓ g i)) :
    aux_e1_RadOK r (tmin ℓ g k) := by
  rw [aux_e1_tStep_eq] at h
  let T : ℕ → ℝ := fun i => if hi : i < 4 then tmin ℓ g ⟨i, hi⟩ else 0
  let G : ℕ → ℝ := fun i => if hi : i < 4 then gOf g ⟨i, hi⟩ k else 1
  have hk4 := k.isLt
  obtain ⟨h1, h2, h3⟩ := aux_e1_stepFold b ts k (aK 48 l2 k) (aR ℓ k) T G (aK_mem hl2 k) k
    (fun i hi => by
      have hi4 : i < 4 := by omega
      obtain ⟨_, a, c⟩ := hts ⟨i, hi4⟩ (Fin.mk_lt_of_lt_val hi)
      simp only [T, hi4, ↓reduceDIte]
      exact ⟨a, c, aux_e1_tmin_nn _ _ _⟩)
    (fun i hi => by
      have hi4 : i < 4 := by omega
      simp only [G, hi4, ↓reduceDIte]
      exact ⟨aux_e1_gOf_mem_lt hmem (Fin.mk_lt_of_lt_val hi), aux_e1_gOf_pos hg _ _⟩)
    r h
  refine ⟨(aux_e1_aK_lo l2 k).trans h1, h2 _ (aux_e1_tmin_aR ℓ g k) (fun i hi => ?_), fun hu => ?_⟩
  · have hi4 : i < 4 := by omega
    simp only [T, G, hi4, ↓reduceDIte]
    exact aux_e1_tmin_L ℓ g (Fin.mk_lt_of_lt_val hi)
  · obtain ⟨hA, hI⟩ := h3 hu
    refine aux_e1_tmin_U ℓ g k hA (fun i hi => ?_)
    have := hI i.val hi
    simp only [T, G, i.isLt, ↓reduceDIte] at this
    exact this

private theorem aux_e1_radii_some {b : Box} {l2 : DI} {ts : List Rad}
    (h : radii 48 b l2 = some ts) : ∃ t1 t2 t3,
      tStep 48 b [⟨(aK 48 l2 0).lo, (aK 48 l2 0).hi, false⟩] 1 (aK 48 l2 1) = some t1 ∧
      tStep 48 b [⟨(aK 48 l2 0).lo, (aK 48 l2 0).hi, false⟩, t1] 2 (aK 48 l2 2) = some t2 ∧
      tStep 48 b [⟨(aK 48 l2 0).lo, (aK 48 l2 0).hi, false⟩, t1, t2] 3 (aK 48 l2 3) = some t3 ∧
      ts = [⟨(aK 48 l2 0).lo, (aK 48 l2 0).hi, false⟩, t1, t2, t3] := by
  unfold radii at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨t1, h1, t2, h2, t3, h3, rfl⟩ := h
  exact ⟨t1, t2, t3, h1, h2, h3, rfl⟩

private theorem aux_e1_radii_ok {b : Box} {ts : List Rad}
    (hts : radii 48 b (DI.mul 48 b.l b.l) = some ts)
    {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) :
    ts.length = 4 ∧ (ts.getD 0 ⟨0, 0, true⟩).unb = false ∧
      ∀ k : Fin 4, aux_e1_RadOK (ts.getD k ⟨0, 0, true⟩) (tmin ℓ g k) := by
  obtain ⟨t1, t2, t3, h1, h2, h3, rfl⟩ := aux_e1_radii_some hts
  have hl2 := l2_mem hmem.1
  have h0 : aux_e1_RadOK ⟨(aK 48 (DI.mul 48 b.l b.l) 0).lo, (aK 48 (DI.mul 48 b.l b.l) 0).hi, false⟩
      (tmin ℓ g 0) :=
    ⟨aux_e1_aK_lo _ _, (aK_mem hl2 0).1, fun _ => (aK_mem hl2 0).2⟩
  have ok1 := aux_e1_tStep_ok hmem hg hl2 _ 1 h1 (fun i hi => by
    fin_cases i <;> simp at hi
    exact h0)
  have ok2 := aux_e1_tStep_ok hmem hg hl2 _ 2 h2 (fun i hi => by
    fin_cases i <;> simp at hi
    · exact h0
    · exact ok1)
  have ok3 := aux_e1_tStep_ok hmem hg hl2 _ 3 h3 (fun i hi => by
    fin_cases i <;> simp at hi
    · exact h0
    · exact ok1
    · exact ok2)
  refine ⟨rfl, rfl, fun k => ?_⟩
  fin_cases k
  · exact h0
  · exact ok1
  · exact ok2
  · exact ok3

/-- **`radii` encloses the sequentially minimal radii.** -/
theorem radii_sound {b : Box} {ts : List Rad} (hts : radii 48 b (DI.mul 48 b.l b.l) = some ts)
    {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) :
    ts.length = 4 ∧ ∀ k : Fin 4,
      ((ts.getD k ⟨0, 0, true⟩).lo : ℝ) / 2 ^ 48 ≤ tmin ℓ g k ∧
      ((ts.getD k ⟨0, 0, true⟩).unb = false →
        tmin ℓ g k ≤ ((ts.getD k ⟨0, 0, true⟩).hi : ℝ) / 2 ^ 48) := by
  obtain ⟨hl, _, hR⟩ := aux_e1_radii_ok hts hmem hg
  exact ⟨hl, fun k => (hR k).2⟩

/-- The caps list has four entries, the first `none`, the others `some` of `3·2⁴⁸` or
`min (3·2⁴⁸) lo`. -/
theorem caps_spec (route : Bool) (ts : List Rad) :
    (caps 48 route ts).length = 4 ∧ (caps 48 route ts).getD 0 none = none ∧
      ∀ k : Fin 4, k ≠ 0 → ∃ c : Int, (caps 48 route ts).getD k none = some c ∧
        (c = Sausage.Cert.Trk.tcap 48 ∨ c = imin (Sausage.Cert.Trk.tcap 48) (ts.getD k ⟨0, 0, true⟩).lo) := by
  refine ⟨by simp [caps], by simp [caps], fun k hk => ?_⟩
  have hk4 : (k : ℕ) < 4 := k.isLt
  have hne : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
  simp only [caps, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk4,
    Option.map_some, Option.getD_some, hne, ↓reduceIte]
  split_ifs
  · exact ⟨_, rfl, Or.inr rfl⟩
  · exact ⟨_, rfl, Or.inl rfl⟩

/-- `setup` unfolded: its fields are the quantities above. -/
theorem setup_eq {verts : List (List ℕ)} {b : Box} {route : Bool} {T : DI} {S : Setup}
    (hS : setup 48 verts b route T = some S) :
    ∃ ts, radii 48 b (DI.mul 48 b.l b.l) = some ts ∧ S.ts = ts ∧
      S.τs = caps 48 route ts ∧
      S.Mlo = (mEncl 48 b (DI.mul 48 b.l b.l) ts (caps 48 route ts)).1.map Int.toNat ∧
      S.Mhi = (mEncl 48 b (DI.mul 48 b.l b.l) ts (caps 48 route ts)).2.1.map Int.toNat ∧
      S.capped = (mEncl 48 b (DI.mul 48 b.l b.l) ts (caps 48 route ts)).2.2 ∧
      S.c = mkHC 48 b.l.lo T := by
  unfold setup at hS
  simp only [Option.map_eq_some_iff] at hS
  obtain ⟨ts, h1, rfl⟩ := hS
  exact ⟨ts, h1, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-! ### `capT`, `mEncl` -/

private theorem aux_e1_tcap_none {τs : List (Option Int)} {k : Fin 4} (h : τs.getD k none = none)
    (X : Fin 4 → ℝ) : tcap (capsR τs) X k = X k := by
  unfold tcap capsR; rw [h]; rfl

private theorem aux_e1_tcap_some {τs : List (Option Int)} {k : Fin 4} {t : ℤ}
    (h : τs.getD k none = some t) (X : Fin 4 → ℝ) :
    tcap (capsR τs) X k = min (X k) ((t : ℝ) / 2 ^ 48) := by
  unfold tcap capsR; rw [h]; rfl

private theorem aux_e1_caps_nn {route : Bool} {ts : List Rad}
    (hlo : ∀ k : Fin 4, 0 ≤ (ts.getD k ⟨0, 0, true⟩).lo)
    {k : Fin 4} (hk : k ≠ 0) :
    ∃ t, (caps 48 route ts).getD k none = some t ∧ 0 ≤ t := by
  obtain ⟨c, hc, hcv⟩ := (caps_spec route ts).2.2 k hk
  refine ⟨c, hc, ?_⟩
  have h3 : 0 ≤ Sausage.Cert.Trk.tcap 48 := by
    unfold Sausage.Cert.Trk.tcap; have := aux_e1_twoPow_pos; omega
  rcases hcv with rfl | rfl
  · exact h3
  · rw [aux_e1_imin]; exact le_min h3 (hlo k)

private def aux_e1_tcL (ts : List Rad) (τs : List (Option Int)) : List ((Int × Int) × Bool) :=
  (List.range 4).map fun k => capT (τs.getD k none) (ts.getD k ⟨0, 0, true⟩)

private def aux_e1_tclo (ts : List Rad) (τs : List (Option Int)) (k : ℕ) : ℤ :=
  (((aux_e1_tcL ts τs).getD k ((0, 0), true)).1).1

private def aux_e1_tchi (ts : List Rad) (τs : List (Option Int)) (k : ℕ) : ℤ :=
  (((aux_e1_tcL ts τs).getD k ((0, 0), true)).1).2

private theorem aux_e1_tcL_getD (ts : List Rad) (τs : List (Option Int)) (k : ℕ) (hk : k < 4) :
    (aux_e1_tcL ts τs).getD k ((0, 0), true) = capT (τs.getD k none) (ts.getD k ⟨0, 0, true⟩) := by
  simp [aux_e1_tcL, List.getD_eq_getElem?_getD, hk]

private def aux_e1_pairs : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def aux_e1_lfold (j : ℕ) (f : ℕ → ℤ) (s0 : ℤ) (n : ℕ) : ℤ :=
  (List.range n).foldl (fun s i => if i = j then s else imax s (f i)) s0

private def aux_e1_hfold (j : ℕ) (B : ℕ → Bool) (f : ℕ → ℤ) (s0 : ℤ × Bool) (n : ℕ) : ℤ × Bool :=
  (List.range n).foldl (fun (s : ℤ × Bool) i => if i = j then s else
    if B i then (s.1, true) else (imax s.1 (f i), s.2)) s0

private def aux_e1_fLo (b : Box) (ts : List Rad) (k : ℕ) (gjklo : ℤ) (i : ℕ) : ℤ :=
  divLo 48 (mulLo 48 (ts.getD i ⟨0, 0, true⟩).lo gjklo) (b.gOf i k).hi

private def aux_e1_BHi (b : Box) (ts : List Rad) (k : ℕ) (i : ℕ) : Bool :=
  (ts.getD i ⟨0, 0, true⟩).unb || ile (b.gOf i k).lo 0

private def aux_e1_fHi (b : Box) (ts : List Rad) (k : ℕ) (gjkhi : ℤ) (i : ℕ) : ℤ :=
  divHi 48 (mulHi 48 (ts.getD i ⟨0, 0, true⟩).hi gjkhi) (b.gOf i k).lo

private def aux_e1_offLo (b : Box) (l2 : DI) (ts : List Rad) (τs : List (Option Int))
    (jk : ℕ × ℕ) : ℤ :=
  imax 0 (mulLo 48 (aux_e1_tclo ts τs jk.1)
    (imin (aux_e1_lfold jk.1 (aux_e1_fLo b ts jk.2 (b.gOf jk.1 jk.2).lo)
        (imax (mulLo 48 (aK 48 l2 jk.2).lo (b.gOf jk.1 jk.2).lo) (ts.getD jk.1 ⟨0, 0, true⟩).lo)
        jk.2)
      (mulLo 48 ((τs.getD jk.2 none).getD (Sausage.Cert.Trk.tcap 48)) (b.gOf jk.1 jk.2).lo)))

private def aux_e1_s1Hi (b : Box) (l2 : DI) (ts : List Rad) (jk : ℕ × ℕ) : ℤ × Bool :=
  aux_e1_hfold jk.1 (aux_e1_BHi b ts jk.2) (aux_e1_fHi b ts jk.2 (b.gOf jk.1 jk.2).hi)
    (imax (mulHi 48 (aK 48 l2 jk.2).hi (b.gOf jk.1 jk.2).hi) (ts.getD jk.1 ⟨0, 0, true⟩).hi,
      (ts.getD jk.1 ⟨0, 0, true⟩).unb) jk.2

private def aux_e1_offHi (b : Box) (l2 : DI) (ts : List Rad) (τs : List (Option Int))
    (jk : ℕ × ℕ) : ℤ :=
  mulHi 48 (aux_e1_tchi ts τs jk.1)
    (if (aux_e1_s1Hi b l2 ts jk).2 then
      mulHi 48 ((τs.getD jk.2 none).getD (Sausage.Cert.Trk.tcap 48)) (b.gOf jk.1 jk.2).hi
    else imin (aux_e1_s1Hi b l2 ts jk).1
      (mulHi 48 ((τs.getD jk.2 none).getD (Sausage.Cert.Trk.tcap 48)) (b.gOf jk.1 jk.2).hi))

private theorem aux_e1_mEncl_eq (b : Box) (l2 : DI) (ts : List Rad) (τs : List (Option Int)) :
    mEncl 48 b l2 ts τs =
      ((List.range 4).map (fun k => imax 0 (mulLo 48 (aux_e1_tclo ts τs k) (aux_e1_tclo ts τs k)))
          ++ aux_e1_pairs.map (aux_e1_offLo b l2 ts τs),
        (List.range 4).map (fun k => mulHi 48 (aux_e1_tchi ts τs k) (aux_e1_tchi ts τs k))
          ++ aux_e1_pairs.map (aux_e1_offHi b l2 ts τs),
        (aux_e1_tcL ts τs).any fun x => x.2) := rfl


private theorem aux_e1_lfold_le (j : ℕ) (f : ℕ → ℤ) (s0 : ℤ) (X : ℝ)
    (h0 : (s0 : ℝ) / 2 ^ 48 ≤ X) : ∀ n, (∀ i < n, i ≠ j → (f i : ℝ) / 2 ^ 48 ≤ X) →
      ((aux_e1_lfold j f s0 n : ℤ) : ℝ) / 2 ^ 48 ≤ X := by
  intro n
  induction n with
  | zero => intro _; simpa [aux_e1_lfold] using h0
  | succ n ih =>
    intro hf
    have ih' := ih (fun i hi hij => hf i (by omega) hij)
    unfold aux_e1_lfold at ih' ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs with hnj
    · exact ih'
    · rw [aux_e1_imax, Int.cast_max, ← max_div_div_right aux_e1_S_pos.le]
      exact max_le ih' (hf n (by omega) hnj)

private theorem aux_e1_hfold_spec (j : ℕ) (B : ℕ → Bool) (f : ℕ → ℤ) (s0 : ℤ × Bool) : ∀ n,
    (aux_e1_hfold j B f s0 n).2 = false →
    s0.2 = false ∧ s0.1 ≤ (aux_e1_hfold j B f s0 n).1 ∧
    ∀ i < n, i ≠ j → B i = false ∧ f i ≤ (aux_e1_hfold j B f s0 n).1 := by
  intro n
  induction n with
  | zero =>
    intro h
    simp only [aux_e1_hfold, List.range_zero, List.foldl_nil] at h ⊢
    exact ⟨h, le_refl _, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    unfold aux_e1_hfold at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    intro h
    split_ifs at h ⊢ with hnj hB
    · obtain ⟨a, b, c⟩ := ih h
      exact ⟨a, b, fun i hi hij => c i (by omega) hij⟩
    · obtain ⟨a, b, c⟩ := ih h
      have hl : ∀ x y : ℤ, x ≤ imax x y := fun x y => by rw [aux_e1_imax]; exact le_max_left _ _
      have hr : ∀ x y : ℤ, y ≤ imax x y := fun x y => by rw [aux_e1_imax]; exact le_max_right _ _
      dsimp only
      refine ⟨a, b.trans (hl _ _), fun i hi hij => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ⟨(c i hi hij).1, (c i hi hij).2.trans (hl _ _)⟩
      · exact ⟨by simpa using hB, hr _ _⟩

private theorem aux_e1_le_imax_left (a b : ℤ) :
    (a : ℝ) / 2 ^ 48 ≤ ((imax a b : ℤ) : ℝ) / 2 ^ 48 := by
  rw [aux_e1_imax, Int.cast_max, ← max_div_div_right aux_e1_S_pos.le]; exact le_max_left _ _

private theorem aux_e1_le_imax_right (a b : ℤ) :
    (b : ℝ) / 2 ^ 48 ≤ ((imax a b : ℤ) : ℝ) / 2 ^ 48 := by
  rw [aux_e1_imax, Int.cast_max, ← max_div_div_right aux_e1_S_pos.le]; exact le_max_right _ _

private theorem aux_e1_div_nn {x : ℤ} (hx : 0 ≤ x) : (0 : ℝ) ≤ (x : ℝ) / 2 ^ 48 :=
  div_nonneg (by exact_mod_cast hx) aux_e1_S_pos.le

private theorem aux_e1_pos_of_div {x : ℤ} {y : ℝ} (hy : 0 < y) (h : y ≤ (x : ℝ) / 2 ^ 48) :
    0 < x := by
  have : (0 : ℝ) < (x : ℝ) / 2 ^ 48 := hy.trans_le h
  have := (div_pos_iff_of_pos_right aux_e1_S_pos).1 this
  exact_mod_cast this

/-- Per-vertex capped-radius facts: `tclo/tchi` enclose `tcap τ (tmin ℓ g) k ≥ 0`. -/
private theorem aux_e1_capk {b : Box} {ts : List Rad}
    (hts : radii 48 b (DI.mul 48 b.l b.l) = some ts) {route : Bool} {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : b.Mem ℓ g) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (k : Fin 4) :
    0 ≤ aux_e1_tclo ts (caps 48 route ts) k ∧
    (aux_e1_tclo ts (caps 48 route ts) k : ℝ) / 2 ^ 48 ≤
      tcap (capsR (caps 48 route ts)) (tmin ℓ g) k ∧
    tcap (capsR (caps 48 route ts)) (tmin ℓ g) k ≤
      (aux_e1_tchi ts (caps 48 route ts) k : ℝ) / 2 ^ 48 ∧
    0 ≤ tcap (capsR (caps 48 route ts)) (tmin ℓ g) k := by
  obtain ⟨_, h0u, hR⟩ := aux_e1_radii_ok hts hmem hg
  have hS := aux_e1_S_pos
  unfold aux_e1_tclo aux_e1_tchi
  rw [aux_e1_tcL_getD _ _ k k.isLt]
  obtain ⟨hlo0, hlo, hhi⟩ := hR k
  have htn := aux_e1_tmin_nn ℓ g k
  by_cases hk : k = 0
  · subst hk
    have hn : (caps 48 route ts).getD ((0 : Fin 4) : ℕ) none = none := (caps_spec route ts).2.1
    rw [aux_e1_tcap_none hn, hn]
    exact ⟨hlo0, hlo, hhi h0u, htn⟩
  · obtain ⟨c, hc, hc0⟩ := aux_e1_caps_nn (route := route) (fun k => (hR k).1) hk
    have hcR : (0 : ℝ) ≤ (c : ℝ) / 2 ^ 48 := aux_e1_div_nn hc0
    rw [aux_e1_tcap_some hc, hc]
    simp only [capT, aux_e1_imin]
    refine ⟨le_min hlo0 hc0, ?_, ?_, le_min htn hcR⟩
    · rw [Int.cast_min, ← min_div_div_right hS.le]; exact min_le_min hlo le_rfl
    · split_ifs with hu
      · exact min_le_right _ _
      · rw [Int.cast_min, ← min_div_div_right hS.le]
        exact min_le_min (hhi (by simpa using hu)) le_rfl

private theorem aux_e1_diag {b : Box} {ts : List Rad}
    (hts : radii 48 b (DI.mul 48 b.l b.l) = some ts) {route : Bool} {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : b.Mem ℓ g) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (k : Fin 4) :
    ((imax 0 (mulLo 48 (aux_e1_tclo ts (caps 48 route ts) k) (aux_e1_tclo ts (caps 48 route ts) k))
      : ℤ) : ℝ) / 2 ^ 48 ≤ Mfam ℓ g (capsR (caps 48 route ts)) k k ∧
    Mfam ℓ g (capsR (caps 48 route ts)) k k ≤
      ((mulHi 48 (aux_e1_tchi ts (caps 48 route ts) k) (aux_e1_tchi ts (caps 48 route ts) k) : ℤ)
        : ℝ) / 2 ^ 48 := by
  obtain ⟨h1, h2, h3, h4⟩ := aux_e1_capk hts (route := route) hmem hg k
  have hS := aux_e1_S_pos
  unfold Mfam; rw [gOf_self, mul_one]
  constructor
  · rw [aux_e1_imax, Int.cast_max, ← max_div_div_right hS.le, Int.cast_zero, zero_div]
    exact max_le (mul_nonneg h4 h4) ((aux_e1_mulLo _ _).trans
      (mul_le_mul h2 h2 (aux_e1_div_nn h1) h4))
  · exact le_trans (mul_le_mul h3 h3 h4 (h4.trans h3)) (aux_e1_mulHi _ _)


/-- The off-diagonal entry `(j, k)`, `j < k`. -/
private theorem aux_e1_off {b : Box} {ts : List Rad}
    (hts : radii 48 b (DI.mul 48 b.l b.l) = some ts) {route : Bool} {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : b.Mem ℓ g) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (j k : Fin 4) (hjk : j < k) :
    ((aux_e1_offLo b (DI.mul 48 b.l b.l) ts (caps 48 route ts) (j, k) : ℤ) : ℝ) / 2 ^ 48 ≤
      Mfam ℓ g (capsR (caps 48 route ts)) j k ∧
    Mfam ℓ g (capsR (caps 48 route ts)) j k ≤
      ((aux_e1_offHi b (DI.mul 48 b.l b.l) ts (caps 48 route ts) (j, k) : ℤ) : ℝ) / 2 ^ 48 := by
  obtain ⟨_, _, hR⟩ := aux_e1_radii_ok hts hmem hg
  have hl2 : DI.Mem 48 (DI.mul 48 b.l b.l) (ℓ ^ 2) := l2_mem hmem.1
  have hS := aux_e1_S_pos
  obtain ⟨cj0, cj1, cj2, cj3⟩ := aux_e1_capk hts (route := route) hmem hg j
  have hk0 : k ≠ 0 := by
    rintro rfl; exact absurd hjk (by simp)
  obtain ⟨t, ht, ht0⟩ := aux_e1_caps_nn (route := route) (fun k => (hR k).1) hk0
  have htR : (0 : ℝ) ≤ (t : ℝ) / 2 ^ 48 := aux_e1_div_nn ht0
  have hck := aux_e1_tcap_some ht (tmin ℓ g)
  have hgjk : 0 < gOf g j k := aux_e1_gOf_pos hg j k
  have hGjk : DI.Mem 48 (b.gOf j k) (gOf g j k) := aux_e1_gOf_mem_lt hmem hjk
  have hτk : ((caps 48 route ts).getD k none).getD (Sausage.Cert.Trk.tcap 48) = t := by
    rw [ht]; rfl
  have htk := aux_e1_tmin_nn ℓ g k
  have hM : Mfam ℓ g (capsR (caps 48 route ts)) j k =
      tcap (capsR (caps 48 route ts)) (tmin ℓ g) j *
        min (tmin ℓ g k * gOf g j k) ((t : ℝ) / 2 ^ 48 * gOf g j k) := by
    unfold Mfam; rw [hck, mul_assoc, min_mul_of_nonneg _ _ hgjk.le]
  have hmin_nn : 0 ≤ min (tmin ℓ g k * gOf g j k) ((t : ℝ) / 2 ^ 48 * gOf g j k) :=
    le_min (mul_nonneg htk hgjk.le) (mul_nonneg htR hgjk.le)
  have hak := aK_mem hl2 k
  have hjk' : tmin ℓ g j ≤ tmin ℓ g k * gOf g j k :=
    (div_le_iff₀ hgjk).1 (aux_e1_tmin_L ℓ g hjk)
  rw [hM]
  constructor
  · -- the lower end
    unfold aux_e1_offLo
    dsimp only
    rw [hτk, aux_e1_imax, Int.cast_max, ← max_div_div_right hS.le, Int.cast_zero, zero_div]
    refine max_le (mul_nonneg cj3 hmin_nn) ((aux_e1_mulLo _ _).trans ?_)
    refine aux_e1_mul_le (aux_e1_div_nn cj0) cj1 ?_ hmin_nn
    rw [aux_e1_imin, Int.cast_min, ← min_div_div_right hS.le]
    refine min_le_min ?_ ((aux_e1_mulLo _ _).trans (mul_le_mul_of_nonneg_left hGjk.1 htR))
    refine aux_e1_lfold_le _ _ _ _ ?_ _ ?_
    · rw [aux_e1_imax, Int.cast_max, ← max_div_div_right hS.le]
      refine max_le ((aux_e1_mulLo _ _).trans ?_) ((hR j).2.1.trans hjk')
      exact (aux_e1_mul_le (aux_e1_div_nn (aux_e1_aK_lo _ _)) hak.1 hGjk.1 hgjk.le).trans
        (mul_le_mul_of_nonneg_right (aux_e1_tmin_aR ℓ g k) hgjk.le)
    · intro i hi _
      have hi4 : i < 4 := by have := k.isLt; omega
      have hik : (⟨i, hi4⟩ : Fin 4) < k := Fin.mk_lt_of_lt_val hi
      have hGik := aux_e1_gOf_mem_lt hmem hik
      have hgik := aux_e1_gOf_pos hg ⟨i, hi4⟩ k
      have hhi : 0 < (b.gOf i k).hi := aux_e1_pos_of_div hgik hGik.2
      unfold aux_e1_fLo
      refine (aux_e1_divLo _ _ hhi).trans ?_
      refine (aux_e1_div_le (X := tmin ℓ g ⟨i, hi4⟩ * gOf g j k) ?_
        (mul_nonneg (aux_e1_tmin_nn _ _ _) hgjk.le) hgik hGik.2).trans ?_
      · exact (aux_e1_mulLo _ _).trans
          (aux_e1_mul_le (aux_e1_div_nn (hR ⟨i, hi4⟩).1) (hR ⟨i, hi4⟩).2.1 hGjk.1 hgjk.le)
      · rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (aux_e1_tmin_L ℓ g hik) hgjk.le
  · -- the upper end
    unfold aux_e1_offHi
    dsimp only
    rw [hτk]
    refine le_trans ?_ (aux_e1_mulHi _ _)
    refine mul_le_mul cj2 ?_ hmin_nn (cj3.trans cj2)
    have hcap : (t : ℝ) / 2 ^ 48 * gOf g j k ≤ ((mulHi 48 t (b.gOf j k).hi : ℤ) : ℝ) / 2 ^ 48 :=
      (mul_le_mul_of_nonneg_left hGjk.2 htR).trans (aux_e1_mulHi _ _)
    split_ifs with hfl
    · exact (min_le_right _ _).trans hcap
    · rw [aux_e1_imin, Int.cast_min, ← min_div_div_right hS.le]
      refine min_le_min ?_ hcap
      unfold aux_e1_s1Hi at hfl ⊢
      obtain ⟨hf0, hf1, hf2⟩ := aux_e1_hfold_spec _ _ _ _ _ (by simpa using hfl)
      have hs0 := div_le_div_of_nonneg_right (c := (2 : ℝ) ^ 48) (Int.cast_le.2 hf1) hS.le
      dsimp only at hf0 hs0
      rw [← le_div_iff₀ hgjk]
      apply aux_e1_tmin_U ℓ g k
      · rw [le_div_iff₀ hgjk]
        refine le_trans ?_ hs0
        refine le_trans ?_ (aux_e1_le_imax_left _ _)
        exact (mul_le_mul hak.2 hGjk.2 hgjk.le ((aux_e1_aR_nn ℓ k).trans hak.2)).trans
          (aux_e1_mulHi _ _)
      · intro i hik
        rw [le_div_iff₀ hgjk]
        by_cases hij : i = j
        · subst hij
          rw [div_mul_cancel₀ _ hgjk.ne']
          exact ((hR i).2.2 hf0).trans ((aux_e1_le_imax_right _ _).trans hs0)
        · have hik' : (i : ℕ) < k := hik
          have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
          obtain ⟨hB, hf⟩ := hf2 i hik' hij'
          unfold aux_e1_BHi at hB
          rw [Bool.or_eq_false_iff, aux_e1_ile_false] at hB
          obtain ⟨hu, hlo⟩ := hB
          have hGik := aux_e1_gOf_mem_lt hmem hik
          have hgik := aux_e1_gOf_pos hg i k
          have hloR : (0 : ℝ) < ((b.gOf i k).lo : ℝ) / 2 ^ 48 :=
            div_pos (by exact_mod_cast hlo) hS
          unfold aux_e1_fHi at hf
          have hf' := div_le_div_of_nonneg_right (c := (2 : ℝ) ^ 48) (Int.cast_le.2 hf) hS.le
          refine le_trans ?_ hf'
          rw [div_mul_eq_mul_div]
          refine (aux_e1_le_div (mul_nonneg (aux_e1_tmin_nn _ _ _) hgjk.le) ?_ hloR hGik.1).trans
            (aux_e1_divHi _ _ hlo)
          exact (mul_le_mul ((hR i).2.2 hu) hGjk.2 hgjk.le
            ((aux_e1_tmin_nn _ _ _).trans ((hR i).2.2 hu))).trans (aux_e1_mulHi _ _)


/-- The capped radii: `mEncl`'s `tclo/tchi` enclose `tcap τ (tmin ℓ g) k`; `capped = false`
means no cap is active; an active cap is flagged. -/
theorem capped_spec {b : Box} {ts : List Rad} (hts : radii 48 b (DI.mul 48 b.l b.l) = some ts)
    {route : Bool} {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) :
    let τs := caps 48 route ts
    let τ := capsR τs
    let me := mEncl 48 b (DI.mul 48 b.l b.l) ts τs
    (me.2.2 = false → ∀ k c, τ k = some c → tmin ℓ g k ≤ c) ∧
    (∀ k c, τ k = some c → c < tmin ℓ g k →
      (ts.getD k ⟨0, 0, true⟩).unb = true ∨
        ¬ ile (ts.getD k ⟨0, 0, true⟩).hi ((τs.getD k none).getD (Sausage.Cert.Trk.tcap 48)) = true) := by
  intro τs τ me
  obtain ⟨_, _, hR⟩ := aux_e1_radii_ok hts hmem hg
  have hS := aux_e1_S_pos
  have hcR : ∀ k c, τ k = some c → ∃ t, τs.getD k none = some t ∧ c = (t : ℝ) / 2 ^ 48 := by
    intro k c hc
    cases h : τs.getD k none with
    | none =>
      have : τ k = none := by
        change capsR τs k = none; unfold capsR; rw [h]; rfl
      rw [this] at hc; exact absurd hc (by simp)
    | some t =>
      have hc' : τ k = some ((t : ℝ) / 2 ^ 48) := by
        change capsR τs k = _; unfold capsR; rw [h]; rfl
      rw [hc'] at hc
      have hc' := Option.some.inj hc
      exact ⟨t, rfl, hc'.symm⟩
  refine ⟨fun hcap k c hc => ?_, fun k c hc hlt => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hcR k c hc
    have hme : me.2.2 = (aux_e1_tcL ts τs).any fun x => x.2 := rfl
    rw [hme, List.any_eq_false] at hcap
    have hx := hcap (capT (τs.getD k none) (ts.getD k ⟨0, 0, true⟩))
      (List.mem_map.2 ⟨k, List.mem_range.2 k.isLt, rfl⟩)
    rw [ht] at hx
    simp only [capT, Bool.or_eq_true, Bool.not_eq_true', not_or] at hx
    obtain ⟨hu, hle⟩ := hx
    have hu' : (ts.getD k ⟨0, 0, true⟩).unb = false := by simpa using hu
    have hle' : (ts.getD k ⟨0, 0, true⟩).hi ≤ t := (aux_e1_ile _ _).1 (by simpa using hle)
    exact ((hR k).2.2 hu').trans (div_le_div_of_nonneg_right (by exact_mod_cast hle') hS.le)
  · obtain ⟨t, ht, rfl⟩ := hcR k c hc
    rw [ht, Option.getD_some]
    by_cases hu : (ts.getD k ⟨0, 0, true⟩).unb = true
    · exact Or.inl hu
    · right
      intro hle
      have hle' := (aux_e1_ile _ _).1 hle
      have h1 := (hR k).2.2 (by simpa using hu)
      have h2 : ((ts.getD k ⟨0, 0, true⟩).hi : ℝ) / 2 ^ 48 ≤ (t : ℝ) / 2 ^ 48 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle') hS.le
      linarith

private theorem aux_e1_Mfam_symm (ℓ : ℝ) (g : Fin 6 → ℝ) (τ : Fin 4 → Option ℝ) (i j : Fin 4) :
    Mfam ℓ g τ i j = Mfam ℓ g τ j i := by
  unfold Mfam; rw [gOf_symm]; ring

private theorem aux_e1_midx_symm (i j : Fin 4) : midx i j = midx j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem aux_e1_getD_diag (fD : ℕ → ℤ) (L : List ℤ) (k : Fin 4) :
    ((List.range 4).map fD ++ L).getD (midx k k) 0 = fD k := by
  fin_cases k <;> rfl

private theorem aux_e1_getD_off (fD : ℕ → ℤ) (fO : ℕ × ℕ → ℤ) (i j : Fin 4) (h : i < j) :
    ((List.range 4).map fD ++ aux_e1_pairs.map fO).getD (midx i j) 0 = fO (i, j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl

/-- **`mEncl` encloses `Mfam` entrywise** (indices by `midx`), and `Mlo ≥ 0`. -/
theorem mEncl_sound {b : Box} {ts : List Rad} (hts : radii 48 b (DI.mul 48 b.l b.l) = some ts)
    {route : Bool} {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) (hℓ : 1 ≤ ℓ)
    (hg : ∀ k, 0 < g k ∧ g k ≤ 1) :
    let τs := caps 48 route ts
    let τ := capsR τs
    let me := mEncl 48 b (DI.mul 48 b.l b.l) ts τs
    me.1.length = 10 ∧ me.2.1.length = 10 ∧ (∀ x ∈ me.1, 0 ≤ x) ∧
    ∀ i j : Fin 4, ((me.1.getD (midx i j) 0 : Int) : ℝ) / 2 ^ 48 ≤ Mfam ℓ g τ i j ∧
      Mfam ℓ g τ i j ≤ ((me.2.1.getD (midx i j) 0 : Int) : ℝ) / 2 ^ 48 := by
  clear hℓ
  dsimp only
  rw [aux_e1_mEncl_eq]
  dsimp only
  have hl : ∀ x y : ℤ, x ≤ imax x y := fun x y => by rw [aux_e1_imax]; exact le_max_left _ _
  refine ⟨by simp [aux_e1_pairs], by simp [aux_e1_pairs], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨k, _, rfl⟩ | ⟨p, _, rfl⟩
    · exact hl _ _
    · exact hl _ _
  · have key : ∀ i j : Fin 4, i ≤ j →
        ((((List.range 4).map (fun k => imax 0 (mulLo 48 (aux_e1_tclo ts (caps 48 route ts) k)
            (aux_e1_tclo ts (caps 48 route ts) k))) ++
          aux_e1_pairs.map (aux_e1_offLo b (DI.mul 48 b.l b.l) ts (caps 48 route ts))).getD
            (midx i j) 0 : ℤ) : ℝ) / 2 ^ 48 ≤ Mfam ℓ g (capsR (caps 48 route ts)) i j ∧
        Mfam ℓ g (capsR (caps 48 route ts)) i j ≤
          ((((List.range 4).map (fun k => mulHi 48 (aux_e1_tchi ts (caps 48 route ts) k)
              (aux_e1_tchi ts (caps 48 route ts) k)) ++
            aux_e1_pairs.map (aux_e1_offHi b (DI.mul 48 b.l b.l) ts (caps 48 route ts))).getD
              (midx i j) 0 : ℤ) : ℝ) / 2 ^ 48 := by
      intro i j hij
      rcases hij.lt_or_eq with hij | rfl
      · rw [aux_e1_getD_off _ _ _ _ hij, aux_e1_getD_off _ _ _ _ hij]
        exact aux_e1_off hts hmem hg i j hij
      · rw [aux_e1_getD_diag, aux_e1_getD_diag]
        exact aux_e1_diag hts hmem hg i
    intro i j
    rcases le_total i j with hij | hij
    · exact key i j hij
    · rw [aux_e1_midx_symm i j, aux_e1_Mfam_symm ℓ g _ i j]
      exact key j i hij

/-- info: 'Sausage.Trk.mEncl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mEncl_sound

/-- info: 'Sausage.Trk.radii_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms radii_sound

end Sausage.Trk
