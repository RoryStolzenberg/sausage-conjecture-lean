import SausageLean.Small.P55PartsX

/-!
# The wall parameter `τ` over a box of Gram cosines, degenerate boxes included

`lem:wall-parts` `it:wp-cut`: for linearly independent unit vectors
`e_i, e_j, e_m` with `g = ⟨e_i, e_j⟩`, `a = ⟨e_i, e_m⟩`, `b = ⟨e_j, e_m⟩`,
`τ_m = n/c` with `n = 1 − (a + b)/(1 + g)` and `c² = (1 − g² − a² − b² + 2gab)/(1 − g²) > 0`
(`wallTau`, `wallC2`). This file proves that `tauSub` (`Small/P55PartsDefs.lean`) encloses `τ_m`
whenever `(g, a, b)` lies in its box (`tauSub_sound`):
* `c² = 1 − (a + b)²/(2(1 + g)) − (a − b)²/(2(1 − g))` (`c2Of_eq`), each of `a + b`, `a − b`
  entering once;
* the sign of `n` fixes one end of `τ` through the upper end of `c` (which is at most `1` and never
  `0`); the other end needs the lower end of `c`, and is infinite when that reaches `0`;
* a box on which the enclosure of `c²` is `≤ 0` holds no triple with `c² > 0`;
* bisection: every point of a box lies in one of its eight halves.

(H3) gives the three positivity facts the enclosure needs (`gp3_facts`).
-/

open Real
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI InnerProductGeometry

/-! ## `c²` and `τ` in the cosines -/

/-- `c² = (1 − g² − a² − b² + 2gab)/(1 − g²)` in the three cosines. -/
def c2Of (g a b : ℝ) : ℝ := (1 - g ^ 2 - a ^ 2 - b ^ 2 + 2 * g * a * b) / (1 - g ^ 2)

/-- `τ = (1 − (a + b)/(1 + g))/c` in the three cosines. -/
def tauOf (g a b : ℝ) : ℝ := (1 - (a + b) / (1 + g)) / √(c2Of g a b)

theorem wallC2_eq_c2Of (x y m : E 5) : wallC2 x y m = c2Of ⟪x, y⟫ ⟪x, m⟫ ⟪y, m⟫ := rfl

theorem wallTau_eq_tauOf (x y m : E 5) : wallTau x y m = tauOf ⟪x, y⟫ ⟪x, m⟫ ⟪y, m⟫ := rfl

/-- **`c²` with each of `a + b`, `a − b` once.** -/
theorem c2Of_eq {g a b : ℝ} (h1 : 0 < 1 + g) (h2 : 0 < 1 - g) :
    c2Of g a b = 1 - (a + b) ^ 2 / (2 * (1 + g)) - (a - b) ^ 2 / (2 * (1 - g)) := by
  have h3 : 1 - g ^ 2 ≠ 0 := by nlinarith
  unfold c2Of
  field_simp
  ring

theorem c2Of_le_one {g a b : ℝ} (h1 : 0 < 1 + g) (h2 : 0 < 1 - g) : c2Of g a b ≤ 1 := by
  rw [c2Of_eq h1 h2]
  have : 0 ≤ (a + b) ^ 2 / (2 * (1 + g)) := by positivity
  have : 0 ≤ (a - b) ^ 2 / (2 * (1 - g)) := by positivity
  linarith

/-! ## (H3) gives `1 + g > 0`, `1 − g > 0`, `c² > 0` -/

private lemma aux_pt_one_sub_pos {x y : E 5} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x - y ≠ 0) :
    0 < 1 - ⟪x, y⟫ := by
  have h : 0 < ‖x - y‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, hx, hy] at h
  linarith

/-- For linearly independent unit `x, y, m`: `1 + g > 0`, `1 − g > 0` and `c² > 0` for the pair
`(x, y)` and the third point `m`. -/
theorem gp3_facts {x y m : E 5} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : ‖m‖ = 1)
    (h : LinearIndependent ℝ ![x, y, m]) :
    0 < 1 + ⟪x, y⟫ ∧ 0 < 1 - ⟪x, y⟫ ∧ 0 < c2Of ⟪x, y⟫ ⟪x, m⟫ ⟪y, m⟫ := by
  have hz := Fintype.linearIndependent_iff.1 h
  have h1 := (one_add_inner_pos_of_li hx hy hm h).1
  have h2 : 0 < 1 - ⟪x, y⟫ := aux_pt_one_sub_pos hx hy fun hs => by
    have := hz ![1, -1, 0] (by simp [Fin.sum_univ_three, ← sub_eq_add_neg, hs]) 0
    simp at this
  refine ⟨h1, h2, ?_⟩
  have hd : 0 < 1 - ⟪x, y⟫ ^ 2 := by nlinarith
  set α := (⟪x, m⟫ - ⟪x, y⟫ * ⟪y, m⟫) / (1 - ⟪x, y⟫ ^ 2) with hα
  set β := (⟪y, m⟫ - ⟪x, y⟫ * ⟪x, m⟫) / (1 - ⟪x, y⟫ ^ 2) with hβ
  set v := m - α • x - β • y
  have hv : v ≠ 0 := by
    intro hv0
    have := hz ![-α, -β, 1] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_smul, one_smul]
      rw [← hv0]; simp only [v]; abel) 2
    simp at this
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hmm : ⟪m, m⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hm]; norm_num
  have hnorm : ⟪v, v⟫ = c2Of ⟪x, y⟫ ⟪x, m⟫ ⟪y, m⟫ := by
    simp only [v, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hxx, hyy, hmm, real_inner_comm x m, real_inner_comm y m, real_inner_comm x y]
    rw [hα, hβ]
    unfold c2Of
    field_simp
    ring
  rw [← hnorm, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 hv) 2

/-! ## One box -/

theorem mem_sqD {p : Nat} {X : DI} {x : ℝ} (hx : Mem p X x) : Mem p (sqD p X) (x ^ 2) := by
  have hm := mem_mul hx hx
  rw [← sq] at hm
  unfold sqD
  split_ifs with h
  · exact hm
  · refine ⟨?_, hm.2⟩
    rw [Int.cast_zero, zero_div]; positivity

private lemma aux_pt_pt (p : Nat) (x : Int) : Mem p (ptD x) ((x : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

private lemma aux_pt_div_nonpos {a b c : ℝ} (ha : a ≤ 0) (hc : 0 < c) (h : c ≤ b) :
    a / c ≤ a / b := by
  have := div_le_div_of_nonneg_left (neg_nonneg.2 ha) hc h
  rw [neg_div, neg_div] at this
  linarith

/-- **`τ` over one box.** -/
theorem tauEncl_sound {p : Nat} {g a b : DI} {gr ar br : ℝ} (hg : Mem p g gr) (ha : Mem p a ar)
    (hb : Mem p b br) (h1 : 0 < 1 + gr) (h2 : 0 < 1 - gr) (hc : 0 < c2Of gr ar br) :
    ∃ e, tauEncl p g a b = some e ∧ e.Mem p (tauOf gr ar br) := by
  have h2p := twoPow_cast_pos p
  have hog : Mem p (add (ofInt p 1) g) (1 + gr) := by
    have := mem_add (mem_ofInt p 1) hg; rwa [Int.cast_one] at this
  have hom : Mem p (sub (ofInt p 1) g) (1 - gr) := by
    have := mem_sub (mem_ofInt p 1) hg; rwa [Int.cast_one] at this
  unfold tauEncl
  simp only
  split
  next hguard =>
    split
    next hc2 =>
      -- the enclosure of `c²` is `≤ 0`: impossible
      exfalso
      simp only [Bool.and_eq_true, ile_iff] at hguard
      have hog0 : 0 < (add (ofInt p 1) g).lo := by omega
      have hom0 : 0 < (sub (ofInt p 1) g).lo := by omega
      have hog2 : 0 < (add (add (ofInt p 1) g) (add (ofInt p 1) g)).lo := by
        show 0 < (add (ofInt p 1) g).lo + (add (ofInt p 1) g).lo; omega
      have hom2 : 0 < (add (sub (ofInt p 1) g) (sub (ofInt p 1) g)).lo := by
        show 0 < (sub (ofInt p 1) g).lo + (sub (ofInt p 1) g).lo; omega
      have hm := mem_sub (mem_sub (mem_ofInt p 1) (mem_divPos hog2 (mem_sqD (mem_add ha hb))
        (mem_add hog hog))) (mem_divPos hom2 (mem_sqD (mem_sub ha hb)) (mem_add hom hom))
      have hle := hm.2
      rw [show (1 + gr + (1 + gr)) = 2 * (1 + gr) by ring,
        show (1 - gr + (1 - gr)) = 2 * (1 - gr) by ring] at hle
      have hc2' := (ile_iff _ _).1 hc2
      rw [c2Of_eq h1 h2] at hc
      have : ((_ : Int) : ℝ) / 2 ^ p ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc2') h2p.le
      push_cast at hle
      linarith
    next hc2 =>
      split
      next hchi =>
        -- the main case
        simp only [Bool.and_eq_true, ile_iff] at hguard
        have hog0 : 0 < (add (ofInt p 1) g).lo := by omega
        have hog2 : 0 < (add (add (ofInt p 1) g) (add (ofInt p 1) g)).lo := by
          show 0 < (add (ofInt p 1) g).lo + (add (ofInt p 1) g).lo; omega
        have hom2 : 0 < (add (sub (ofInt p 1) g) (sub (ofInt p 1) g)).lo := by
          show 0 < (sub (ofInt p 1) g).lo + (sub (ofInt p 1) g).lo; omega
        have hn := mem_sub (mem_ofInt p 1) (mem_divPos hog0 (mem_add ha hb) hog)
        rw [Int.cast_one] at hn
        have hm := mem_sub (mem_sub (mem_ofInt p 1) (mem_divPos hog2 (mem_sqD (mem_add ha hb))
          (mem_add hog hog))) (mem_divPos hom2 (mem_sqD (mem_sub ha hb)) (mem_add hom hom))
        have hcm : Mem p (sqrtNN p (sub (sub (ofInt p 1) (divPos p (sqD p (add a b))
            (add (add (ofInt p 1) g) (add (ofInt p 1) g))))
            (divPos p (sqD p (sub a b)) (add (sub (ofInt p 1) g) (sub (ofInt p 1) g)))))
            (√(c2Of gr ar br)) := by
          rw [c2Of_eq h1 h2]
          have := mem_sqrtNN hm
          convert this using 2
          push_cast; ring
        set cs := sqrtNN p (sub (sub (ofInt p 1) (divPos p (sqD p (add a b))
            (add (add (ofInt p 1) g) (add (ofInt p 1) g))))
            (divPos p (sqD p (sub a b)) (add (sub (ofInt p 1) g) (sub (ofInt p 1) g))))
        set n := sub (ofInt p 1) (divPos p (add a b) (add (ofInt p 1) g))
        set c := √(c2Of gr ar br)
        have hc0 : 0 < c := Real.sqrt_pos.2 hc
        have hc1 : c ≤ 1 := Real.sqrt_le_one.2 (c2Of_le_one h1 h2)
        have hchi' : c ≤ ((imin cs.hi (twoPow p) : Int) : ℝ) / 2 ^ p := by
          rw [imin_eq, Int.cast_min, ← min_div_div_right h2p.le, twoPow_cast, div_self h2p.ne']
          exact le_min hcm.2 hc1
        have hchi0 : 0 < imin cs.hi (twoPow p) := by have := (ile_iff _ _).1 hchi; omega
        have hchiR : (0 : ℝ) < ((imin cs.hi (twoPow p) : Int) : ℝ) / 2 ^ p :=
          div_pos (by exact_mod_cast hchi0) h2p
        set nr := 1 - (ar + br) / (1 + gr)
        have htau : tauOf gr ar br = nr / c := rfl
        refine ⟨_, rfl, ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
        · -- the lower end
          rw [htau]
          dsimp only at hv
          split_ifs at hv with hnl hcl
          · rw [Option.some.injEq] at hv; subst hv
            have hnl' : (0 : ℝ) ≤ (n.lo : ℝ) / 2 ^ p :=
              div_nonneg (by exact_mod_cast (ile_iff _ _).1 hnl) h2p.le
            have hd := (mem_divPos (J := ptD (imin cs.hi (twoPow p))) hchi0 (aux_pt_pt p n.lo) (aux_pt_pt p _)).1
            refine hd.trans ?_
            calc (n.lo : ℝ) / 2 ^ p / (((imin cs.hi (twoPow p) : Int) : ℝ) / 2 ^ p)
                ≤ (n.lo : ℝ) / 2 ^ p / c := div_le_div_of_nonneg_left hnl' hc0 hchi'
              _ ≤ nr / c := div_le_div_of_nonneg_right hn.1 hc0.le
          · rw [Option.some.injEq] at hv; subst hv
            have hcl0 : 0 < cs.lo := by have := (ile_iff _ _).1 hcl; omega
            have hnl' : (n.lo : ℝ) / 2 ^ p ≤ 0 := by
              have : ¬ (0 ≤ n.lo) := fun h => hnl ((ile_iff _ _).2 h)
              exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : n.lo ≤ 0)) h2p.le
            have hd := (mem_divPos (J := ptD cs.lo) hcl0 (aux_pt_pt p n.lo) (aux_pt_pt p cs.lo)).1
            refine hd.trans ?_
            calc (n.lo : ℝ) / 2 ^ p / ((cs.lo : ℝ) / 2 ^ p)
                ≤ (n.lo : ℝ) / 2 ^ p / c :=
                  aux_pt_div_nonpos hnl' (div_pos (by exact_mod_cast hcl0) h2p) hcm.1
              _ ≤ nr / c := div_le_div_of_nonneg_right hn.1 hc0.le
        · -- the upper end
          rw [htau]
          dsimp only at hv
          split_ifs at hv with hnh hcl
          · rw [Option.some.injEq] at hv; subst hv
            have hnh' : (n.hi : ℝ) / 2 ^ p ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (ile_iff _ _).1 hnh) h2p.le
            have hd := (mem_divPos (J := ptD (imin cs.hi (twoPow p))) hchi0 (aux_pt_pt p n.hi) (aux_pt_pt p _)).2
            refine le_trans ?_ hd
            calc nr / c ≤ (n.hi : ℝ) / 2 ^ p / c := div_le_div_of_nonneg_right hn.2 hc0.le
              _ ≤ (n.hi : ℝ) / 2 ^ p / (((imin cs.hi (twoPow p) : Int) : ℝ) / 2 ^ p) :=
                  aux_pt_div_nonpos hnh' hc0 hchi'
          · rw [Option.some.injEq] at hv; subst hv
            have hcl0 : 0 < cs.lo := by have := (ile_iff _ _).1 hcl; omega
            have hnh' : (0 : ℝ) ≤ (n.hi : ℝ) / 2 ^ p := by
              have : ¬ (n.hi ≤ 0) := fun h => hnh ((ile_iff _ _).2 h)
              exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ n.hi)) h2p.le
            have hd := (mem_divPos (J := ptD cs.lo) hcl0 (aux_pt_pt p n.hi) (aux_pt_pt p cs.lo)).2
            refine le_trans ?_ hd
            calc nr / c ≤ (n.hi : ℝ) / 2 ^ p / c := div_le_div_of_nonneg_right hn.2 hc0.le
              _ ≤ (n.hi : ℝ) / 2 ^ p / ((cs.lo : ℝ) / 2 ^ p) :=
                  div_le_div_of_nonneg_left hnh' (div_pos (by exact_mod_cast hcl0) h2p) hcm.1
      next hchi =>
        exact ⟨_, rfl, ⟨fun v hv => absurd hv (by simp [TauE.whole]),
          fun v hv => absurd hv (by simp [TauE.whole])⟩⟩
  next hguard =>
    exact ⟨_, rfl, ⟨fun v hv => absurd hv (by simp [TauE.whole]),
      fun v hv => absurd hv (by simp [TauE.whole])⟩⟩

/-! ## Bisection -/

theorem mem_halfD {p : Nat} {x : DI} {xr : ℝ} (hx : Mem p x xr) :
    ∃ u : Bool, Mem p (halfD x u) xr := by
  rcases le_total xr (((fdiv (x.lo + x.hi) 2 : Int) : ℝ) / 2 ^ p) with h | h
  · exact ⟨false, hx.1, h⟩
  · exact ⟨true, h, hx.2⟩

/-- An enclosure that holds `τ`. -/
def TauGood (p : Nat) (τ : ℝ) (A : Option TauE) : Prop := ∃ e, A = some e ∧ e.Mem p τ

theorem joinT_good_left {p : Nat} {τ : ℝ} {A : Option TauE} (B : Option TauE)
    (h : TauGood p τ A) : TauGood p τ (joinT A B) := by
  obtain ⟨e, rfl, he⟩ := h
  rcases B with _ | f
  · exact ⟨e, rfl, he⟩
  · refine ⟨_, rfl, ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
    · simp only at hv
      rcases hel : e.lo with _ | x <;> rcases hfl : f.lo with _ | y <;>
        simp only [hel, hfl, joinLo, reduceCtorEq, Option.some.injEq] at hv
      subst hv
      rw [imin_eq, Int.cast_min, ← min_div_div_right (twoPow_cast_pos p).le]
      exact (min_le_left _ _).trans (he.1 x hel)
    · simp only at hv
      rcases heh : e.hi with _ | x <;> rcases hfh : f.hi with _ | y <;>
        simp only [heh, hfh, joinHi, reduceCtorEq, Option.some.injEq] at hv
      subst hv
      rw [imax_eq, Int.cast_max, ← max_div_div_right (twoPow_cast_pos p).le]
      exact (he.2 x heh).trans (le_max_left _ _)

theorem joinT_good_right {p : Nat} {τ : ℝ} (A : Option TauE) {B : Option TauE}
    (h : TauGood p τ B) : TauGood p τ (joinT A B) := by
  obtain ⟨f, rfl, hf⟩ := h
  rcases A with _ | e
  · exact ⟨f, rfl, hf⟩
  · refine ⟨_, rfl, ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
    · simp only at hv
      rcases hel : e.lo with _ | x <;> rcases hfl : f.lo with _ | y <;>
        simp only [hel, hfl, joinLo, reduceCtorEq, Option.some.injEq] at hv
      subst hv
      rw [imin_eq, Int.cast_min, ← min_div_div_right (twoPow_cast_pos p).le]
      exact (min_le_right _ _).trans (hf.1 y hfl)
    · simp only at hv
      rcases heh : e.hi with _ | x <;> rcases hfh : f.hi with _ | y <;>
        simp only [heh, hfh, joinHi, reduceCtorEq, Option.some.injEq] at hv
      subst hv
      rw [imax_eq, Int.cast_max, ← max_div_div_right (twoPow_cast_pos p).le]
      exact (hf.2 y hfh).trans (le_max_right _ _)

/-- **`τ` over a box bisected `k` times** (`tauSub`): an enclosure exists and holds `τ`. -/
theorem tauSub_sound {p : Nat} (k : Nat) {g a b : DI} {gr ar br : ℝ} (hg : Mem p g gr)
    (ha : Mem p a ar) (hb : Mem p b br) (h1 : 0 < 1 + gr) (h2 : 0 < 1 - gr)
    (hc : 0 < c2Of gr ar br) : TauGood p (tauOf gr ar br) (tauSub p k g a b) := by
  induction k generalizing g a b with
  | zero => exact tauEncl_sound hg ha hb h1 h2 hc
  | succ k ih =>
    obtain ⟨u, hu⟩ := mem_halfD hg
    obtain ⟨v, hv⟩ := mem_halfD ha
    obtain ⟨w, hw⟩ := mem_halfD hb
    have hf := ih hu hv hw
    simp only [tauSub]
    cases u <;> cases v <;> cases w
    · exact joinT_good_left _ (joinT_good_left _ (joinT_good_left _ hf))
    · exact joinT_good_left _ (joinT_good_left _ (joinT_good_right _ hf))
    · exact joinT_good_left _ (joinT_good_right _ (joinT_good_left _ hf))
    · exact joinT_good_left _ (joinT_good_right _ (joinT_good_right _ hf))
    · exact joinT_good_right _ (joinT_good_left _ (joinT_good_left _ hf))
    · exact joinT_good_right _ (joinT_good_left _ (joinT_good_right _ hf))
    · exact joinT_good_right _ (joinT_good_right _ (joinT_good_left _ hf))
    · exact joinT_good_right _ (joinT_good_right _ (joinT_good_right _ hf))

end Sausage.Small.P55
