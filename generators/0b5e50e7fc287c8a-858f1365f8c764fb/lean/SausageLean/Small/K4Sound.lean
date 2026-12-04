import SausageLean.Small.K4Check
import SausageLean.Small.K4Perm
import SausageLean.Small.K4Rate
import SausageLean.Small.K4Bracket
import SausageLean.Kernel
import SausageLean.Cert1D.Psi1GenDefs

/-!
# The six-angle box tree of a 4-tuple: soundness of the checkers

What each checker of `Small/K4Check.lean` means for real 4-tuples.

* `walk_sound`, `coverOkL_sound`: a passing tree walk covers its root box by the boxes of its
  passing inline leaves and its shipped `ext` boxes (generic in the leaf type and in the
  property `P` proved on the boxes).
* `symmChk_sound`: a SYMM box holds no canonical angle vector (`K4Perm.lean`'s `Canonical`).
* `emptyChk_sound`: no unit 4-tuple, in any real inner product space, has its angles in an EMPTY
  box.
* `k4_cover_sound`, `k4_root_sound`: the k = 4 tree proves a relabelling-invariant property `R`
  of every unit 4-tuple whose relabellings have angles in the root box, given `R` on the `ext`
  boxes.
* `mem_gramOfVecs`, `cornerChk_sound`, `angLBChk_sound`: the corner `F = (x_i / ‖x_i‖)` built from
  the shipped vectors in an orthonormal 4-frame is a unit 4-tuple whose Gram cosines lie in the
  shipped enclosures, dominates the Gram matrix of every tuple of the box, and has angles at least
  the shipped `a_q`.
* `qhat_le_qhatHi`, `lossPair_le`, `lossAll_le`: the charge is an upper end of the integrals of
  the rate `q̂_d` of `lem:box-ineq`.
* `boxChk_sound`: a discharged box gives `floor ≤ 𝔐(E, 2)` for every unit 4-tuple `E` of the box,
  from two HYPOTHESES: `BoxTuple d`, the statement of `lem:box-ineq` `it:box-tuple` for 4-tuples,
  and `PointLower`, a lower end of `𝔐(F, 2)` from the node claims (`lowerOf_le` reduces it to the
  node values and the cell weights).
-/

namespace Sausage.Small.K4

open Sausage.Cert Sausage.Cert.DI Real Set InnerProductGeometry
open scoped RealInnerProductSpace

/-! ## Boxes -/

/-- The angle vector `γ` lies in the box `B` (scale `2^p`). -/
def InBox (p : ℕ) (B : Box) (γ : Fin 6 → ℝ) : Prop :=
  ∀ q, ((B.lo.get q : Int) : ℝ) / 2 ^ p ≤ γ q ∧ γ q ≤ ((B.hi.get q : Int) : ℝ) / 2 ^ p

theorem Six.get_set_self {α : Type} (s : Six α) (q : Fin 6) (x : α) : (s.set q x).get q = x := by
  fin_cases q <;> rfl

theorem Six.get_set_ne {α : Type} (s : Six α) {q q' : Fin 6} (h : q' ≠ q) (x : α) :
    (s.set q x).get q' = s.get q' := by
  fin_cases q <;> fin_cases q' <;> first | rfl | exact absurd rfl h

theorem Six.all2_iff {α β : Type} (s : Six α) (t : Six β) (f : α → β → Bool) :
    Six.all2 s t f = true ↔ ∀ q, f (s.get q) (t.get q) = true := by
  constructor
  · intro h q
    simp only [Six.all2, Bool.and_eq_true] at h
    fin_cases q <;> simp_all [Six.get]
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
    simp only [Six.all2, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩

theorem inBox_split {p : ℕ} {B : Box} {γ : Fin 6 → ℝ} (h : InBox p B γ) (q : Fin 6) (m : Int) :
    InBox p (B.setHi q m) γ ∨ InBox p (B.setLo q m) γ := by
  rcases le_total (γ q) ((m : ℝ) / 2 ^ p) with hm | hm
  · left
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp only [Box.setHi, Six.get_set_self]
      exact ⟨(h q').1, hm⟩
    · simp only [Box.setHi, Six.get_set_ne _ hq]
      exact h q'
  · right
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp only [Box.setLo, Six.get_set_self]
      exact ⟨hm, (h q').2⟩
    · simp only [Box.setLo, Six.get_set_ne _ hq]
      exact h q'

theorem inBox_of_sub {p : ℕ} {B C : Box} (hs : B.sub C = true) {γ : Fin 6 → ℝ}
    (h : InBox p B γ) : InBox p C γ := by
  simp only [Box.sub, Bool.and_eq_true, Six.all2_iff, ile_iff] at hs
  intro q
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨le_trans ?_ (h q).1, (h q).2.trans ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hs.1 q) h2p.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hs.2 q) h2p.le

/-! ## The tree walk -/

theorem walk_suffix {L : Type} {chk : Box → L → Bool} :
    ∀ (t : K4Tree L) (B : Box) (ks r : List (List Int)), walk chk t B ks = some r →
      ∀ k ∈ r, k ∈ ks := by
  intro t
  induction t with
  | leaf l =>
    intro B ks r h k hk
    simp only [walk] at h
    split at h
    · cases h; exact hk
    · cases h
  | ext =>
    intro B ks r h k hk
    cases ks with
    | nil => simp [walk] at h
    | cons k0 ks0 =>
      simp only [walk] at h
      split at h
      · split at h
        · cases h; exact List.mem_cons_of_mem _ hk
        · cases h
      · cases h
  | split q m l r ihl ihr =>
    intro B ks r' h k hk
    simp only [walk] at h
    split at h
    · next ks' hl => exact ihl _ _ _ hl k (ihr _ _ _ h k hk)
    · cases h

/-- **The walk covers its box.** If every passing inline leaf proves `P` on its box and every shipped
box proves `P`, a passing walk proves `P` on the walked box. -/
theorem walk_sound {L : Type} {chk : Box → L → Bool} {p : ℕ} {P : (Fin 6 → ℝ) → Prop}
    (hleaf : ∀ B l, chk B l = true → ∀ γ, InBox p B γ → P γ) :
    ∀ (t : K4Tree L) (B : Box) (ks r : List (List Int)), walk chk t B ks = some r →
      (∀ k ∈ ks, ∀ C, Box.ofList k = some C → ∀ γ, InBox p C γ → P γ) →
      ∀ γ, InBox p B γ → P γ := by
  intro t
  induction t with
  | leaf l =>
    intro B ks r h _ γ hγ
    simp only [walk] at h
    split at h
    · next hc => exact hleaf B l hc γ hγ
    · cases h
  | ext =>
    intro B ks r h hks γ hγ
    cases ks with
    | nil => simp [walk] at h
    | cons k0 ks0 =>
      simp only [walk] at h
      split at h
      · next C hC =>
        split at h
        · next hs => exact hks k0 List.mem_cons_self C hC γ (inBox_of_sub hs hγ)
        · cases h
      · cases h
  | split q m l r ihl ihr =>
    intro B ks r' h hks γ hγ
    simp only [walk] at h
    split at h
    · next ks' hl =>
      rcases inBox_split hγ q m with h1 | h2
      · exact ihl _ _ _ hl hks γ h1
      · exact ihr _ _ _ h (fun k hk => hks k (walk_suffix _ _ _ _ hl k hk)) γ h2
    · cases h

/-- **`cover_sound`**: a passing flat cover check proves `P` on its root box. -/
theorem coverOkL_sound {L : Type} {decLeaf : List Int → Option (L × List Int)}
    {chk : Box → L → Bool} {p : ℕ} {P : (Fin 6 → ℝ) → Prop}
    (hleaf : ∀ B l, chk B l = true → ∀ γ, InBox p B γ → P γ) {tree box : List Int}
    {ks : List (List Int)} (h : coverOkL decLeaf chk tree box ks = true)
    (hks : ∀ k ∈ ks, ∀ C, Box.ofList k = some C → ∀ γ, InBox p C γ → P γ) :
    ∀ B, Box.ofList box = some B → ∀ γ, InBox p B γ → P γ := by
  intro B hB γ hγ
  unfold coverOkL at h
  rw [hB] at h
  rcases hd : decodeTree decLeaf (tree.length + 1) tree with _ | ⟨t, _ | ⟨_, _⟩⟩ <;>
    rw [hd] at h <;> try exact absurd h Bool.false_ne_true
  dsimp only at h
  unfold coverOk at h
  rcases hw : walk chk t B ks with _ | _ | ⟨_, _⟩ <;> rw [hw] at h <;>
    try exact absurd h Bool.false_ne_true
  exact walk_sound hleaf t B ks [] hw hks γ hγ

/-! ## Cosine ranges -/

/-- A point interval. -/
theorem mem_pt (p : ℕ) (v : Int) : Mem p ⟨v, v⟩ ((v : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩

theorem mem_cosPtD (p : ℕ) (g : Int) : Mem p (cosPtD p g) (Real.cos ((g : ℝ) / 2 ^ p)) :=
  (Fast.mem_sinCosPt p g).2

theorem cos_le_cosUp {p : ℕ} {lo : Int} {γ : ℝ} (hlo : (lo : ℝ) / 2 ^ p ≤ γ) (hγ : γ ≤ π) :
    Real.cos γ ≤ (cosUp p lo : ℝ) / 2 ^ p := by
  unfold cosUp
  split_ifs with h
  · rw [ile_iff] at h
    have h0 : (0 : ℝ) ≤ (lo : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast h) (by positivity)
    exact (cos_le_cos_of_nonneg_of_le_pi h0 hγ hlo).trans (mem_cosPtD p lo).2
  · rw [twoPow_cast, div_self (by positivity)]
    exact cos_le_one γ

theorem cosDn_le_cos {p : ℕ} {hi : Int} {γ : ℝ} (h0 : 0 ≤ γ) (hhi : γ ≤ (hi : ℝ) / 2 ^ p) :
    (cosDn p hi : ℝ) / 2 ^ p ≤ Real.cos γ := by
  unfold cosDn
  split_ifs with h
  · rw [ile_iff] at h
    have hpi : (hi : ℝ) / 2 ^ p ≤ π :=
      (div_le_div_of_nonneg_right (show (hi : ℝ) ≤ ((piI p).lo : ℝ) by exact_mod_cast h)
        (by positivity)).trans (mem_piI p).1
    exact (mem_cosPtD p hi).1.trans (cos_le_cos_of_nonneg_of_le_pi h0 hpi hhi)
  · rw [isub_eq, Int.cast_sub, twoPow_cast, Int.cast_zero, zero_sub, neg_div,
      div_self (by positivity)]
    exact neg_one_le_cos γ

theorem mul_cos_le_wCosUp {p : ℕ} {w lo hi : Int} {γ : ℝ} (h0 : 0 ≤ γ) (hπ : γ ≤ π)
    (hlo : (lo : ℝ) / 2 ^ p ≤ γ) (hhi : γ ≤ (hi : ℝ) / 2 ^ p) :
    (w : ℝ) * Real.cos γ ≤ (wCosUp p w lo hi : ℝ) / 2 ^ p := by
  have hA := cosDn_le_cos (p := p) h0 hhi
  have hB := cos_le_cosUp (p := p) hlo hπ
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  unfold wCosUp
  rw [imax_eq, Int.cast_max, Int.cast_mul, Int.cast_mul, le_div_iff₀ h2p]
  rw [div_le_iff₀ h2p] at hA
  rw [le_div_iff₀ h2p] at hB
  rcases le_total 0 (w : ℝ) with hw | hw
  · refine le_trans ?_ (le_max_right _ _)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hw
  · refine le_trans ?_ (le_max_left _ _)
    rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hA hw

/-! ## The inline leaves -/

/-- **A SYMM box holds no canonical angle vector.** -/
theorem symmChk_sound {p : ℕ} {B : Box} (h : symmChk B = true) {γ : Fin 6 → ℝ}
    (hγ : InBox p B γ) : ¬ Canonical γ := by
  rintro ⟨h0, h1, h2, h3⟩
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have key : ∀ (a b : Int) (x y : ℝ), ile a b = false → (a : ℝ) / 2 ^ p ≤ x → y ≤ (b : ℝ) / 2 ^ p →
      x ≤ y → False := by
    intro a b x y hab hx hy hxy
    have : b < a := by
      have := (ile_iff a b).not.1 (by simp [hab]); omega
    have : (b : ℝ) / 2 ^ p < (a : ℝ) / 2 ^ p := div_lt_div_of_pos_right (by exact_mod_cast this) h2p
    linarith
  simp only [symmChk, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact key _ _ _ _ h (hγ 0).1 (hγ 1).2 (h0 1)
  · exact key _ _ _ _ h (hγ 0).1 (hγ 2).2 (h0 2)
  · exact key _ _ _ _ h (hγ 0).1 (hγ 3).2 (h0 3)
  · exact key _ _ _ _ h (hγ 0).1 (hγ 4).2 (h0 4)
  · exact key _ _ _ _ h (hγ 0).1 (hγ 5).2 (h0 5)
  · exact key _ _ _ _ h (hγ 1).1 (hγ 2).2 h1
  · exact key _ _ _ _ h (hγ 1).1 (hγ 3).2 h2
  · exact key _ _ _ _ h (hγ 1).1 (hγ 4).2 h3

section Tuples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_eq_cos_angles {e : Fin 4 → V} (he : ∀ i, ‖e i‖ = 1) (q : Fin 6) :
    ⟪e (pairI q), e (pairJ q)⟫ = Real.cos (angles e q) := by
  rw [angles, cos_angle, he, he, mul_one, div_one]

/-- `‖Σ v_i e_i‖²` for a unit 4-tuple, through its six Gram cosines. -/
theorem norm_sq_comb {e : Fin 4 → V} (he : ∀ i, ‖e i‖ = 1) (a b c d : ℝ) :
    ‖a • e 0 + b • e 1 + c • e 2 + d • e 3‖ ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 +
        2 * (a * b * ⟪e 0, e 1⟫ + a * c * ⟪e 0, e 2⟫ + a * d * ⟪e 0, e 3⟫ +
          b * c * ⟪e 1, e 2⟫ + b * d * ⟪e 1, e 3⟫ + c * d * ⟪e 2, e 3⟫) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  rw [real_inner_comm (e 0) (e 1), real_inner_comm (e 0) (e 2), real_inner_comm (e 0) (e 3),
    real_inner_comm (e 1) (e 2), real_inner_comm (e 1) (e 3), real_inner_comm (e 2) (e 3)]
  ring

/-- **An EMPTY box holds the angles of no unit 4-tuple** (`prop:tree` `it:tree-empty`'s test). -/
theorem emptyChk_sound {p : ℕ} {B : Box} {v : Four Int} (h : emptyChk p B v = true)
    (e : Fin 4 → V) (he : ∀ i, ‖e i‖ = 1) : ¬ InBox p B (angles e) := by
  intro hB
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hq : ∀ (q : Fin 6) (w : Int), (w : ℝ) * ⟪e (pairI q), e (pairJ q)⟫ ≤
      (wCosUp p w (B.lo.get q) (B.hi.get q) : ℝ) / 2 ^ p := by
    intro q w
    rw [inner_eq_cos_angles he]
    exact mul_cos_le_wCosUp (angle_nonneg _ _) (angle_le_pi _ _) (hB q).1 (hB q).2
  have h01 := hq 0 (v.v0 * v.v1)
  have h02 := hq 1 (v.v0 * v.v2)
  have h03 := hq 2 (v.v0 * v.v3)
  have h12 := hq 3 (v.v1 * v.v2)
  have h13 := hq 4 (v.v1 * v.v3)
  have h23 := hq 5 (v.v2 * v.v3)
  change ((v.v0 * v.v1 : Int) : ℝ) * ⟪e 0, e 1⟫ ≤
    ((wCosUp p (v.v0 * v.v1) B.lo.v01 B.hi.v01 : Int) : ℝ) / 2 ^ p at h01
  change ((v.v0 * v.v2 : Int) : ℝ) * ⟪e 0, e 2⟫ ≤
    ((wCosUp p (v.v0 * v.v2) B.lo.v02 B.hi.v02 : Int) : ℝ) / 2 ^ p at h02
  change ((v.v0 * v.v3 : Int) : ℝ) * ⟪e 0, e 3⟫ ≤
    ((wCosUp p (v.v0 * v.v3) B.lo.v03 B.hi.v03 : Int) : ℝ) / 2 ^ p at h03
  change ((v.v1 * v.v2 : Int) : ℝ) * ⟪e 1, e 2⟫ ≤
    ((wCosUp p (v.v1 * v.v2) B.lo.v12 B.hi.v12 : Int) : ℝ) / 2 ^ p at h12
  change ((v.v1 * v.v3 : Int) : ℝ) * ⟪e 1, e 3⟫ ≤
    ((wCosUp p (v.v1 * v.v3) B.lo.v13 B.hi.v13 : Int) : ℝ) / 2 ^ p at h13
  change ((v.v2 * v.v3 : Int) : ℝ) * ⟪e 2, e 3⟫ ≤
    ((wCosUp p (v.v2 * v.v3) B.lo.v23 B.hi.v23 : Int) : ℝ) / 2 ^ p at h23
  rw [le_div_iff₀ h2p] at h01 h02 h03 h12 h13 h23
  have hn := norm_sq_comb he (v.v0 : ℝ) (v.v1 : ℝ) (v.v2 : ℝ) (v.v3 : ℝ)
  have hn0 := mul_nonneg h2p.le (sq_nonneg ‖((v.v0 : Int) : ℝ) • e 0 + ((v.v1 : Int) : ℝ) • e 1 +
      ((v.v2 : Int) : ℝ) • e 2 + ((v.v3 : Int) : ℝ) • e 3‖)
  rw [hn] at hn0
  simp only [emptyChk] at h
  have hlt : (v.v0 * v.v0 + v.v1 * v.v1 + v.v2 * v.v2 + v.v3 * v.v3) * twoPow p +
      2 * (wCosUp p (v.v0 * v.v1) B.lo.v01 B.hi.v01 + wCosUp p (v.v0 * v.v2) B.lo.v02 B.hi.v02 +
        wCosUp p (v.v0 * v.v3) B.lo.v03 B.hi.v03 + wCosUp p (v.v1 * v.v2) B.lo.v12 B.hi.v12 +
        wCosUp p (v.v1 * v.v3) B.lo.v13 B.hi.v13 + wCosUp p (v.v2 * v.v3) B.lo.v23 B.hi.v23) < 0 := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, ile_iff] at h
    exact lt_of_not_ge h
  have hneg : (((v.v0 * v.v0 + v.v1 * v.v1 + v.v2 * v.v2 + v.v3 * v.v3) * twoPow p +
      2 * (wCosUp p (v.v0 * v.v1) B.lo.v01 B.hi.v01 + wCosUp p (v.v0 * v.v2) B.lo.v02 B.hi.v02 +
        wCosUp p (v.v0 * v.v3) B.lo.v03 B.hi.v03 + wCosUp p (v.v1 * v.v2) B.lo.v12 B.hi.v12 +
        wCosUp p (v.v1 * v.v3) B.lo.v13 B.hi.v13 + wCosUp p (v.v2 * v.v3) B.lo.v23 B.hi.v23) : Int) :
      ℝ) < 0 := by exact_mod_cast hlt
  push_cast [twoPow_cast] at hneg h01 h02 h03 h12 h13 h23
  linarith

end Tuples

/-! ## The k = 4 tree -/

theorem k4LeafChk_sound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}
    (R : (Fin 4 → V) → Prop) (B : Box) (l : K4Leaf) (h : k4LeafChk p B l = true) (γ : Fin 6 → ℝ)
    (hγ : InBox p B γ) :
    ∀ e : Fin 4 → V, (∀ i, ‖e i‖ = 1) → angles e = γ → Canonical γ → R e := by
  intro e he hae hc
  cases l with
  | symm => exact absurd hc (symmChk_sound h hγ)
  | empty v => exact absurd (hae ▸ hγ) (emptyChk_sound h e he)

/-- **The k = 4 tree proves `R` on its root box**, for canonically labelled unit 4-tuples, given
`R` on every shipped `ext` box. -/
theorem k4_cover_sound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}
    (R : (Fin 4 → V) → Prop) {tree box : List Int} {ks : List (List Int)}
    (h : k4CoverOkL p tree box ks = true)
    (hks : ∀ k ∈ ks, ∀ C, Box.ofList k = some C → ∀ e : Fin 4 → V, (∀ i, ‖e i‖ = 1) →
      InBox p C (angles e) → Canonical (angles e) → R e) :
    ∀ B, Box.ofList box = some B → ∀ e : Fin 4 → V, (∀ i, ‖e i‖ = 1) →
      InBox p B (angles e) → Canonical (angles e) → R e := by
  intro B hB e he hin hc
  have := coverOkL_sound (P := fun γ => ∀ e : Fin 4 → V, (∀ i, ‖e i‖ = 1) → angles e = γ →
      Canonical γ → R e) (fun B l hl γ hγ => k4LeafChk_sound R B l hl γ hγ) h
    (fun k hk C hC γ hγ e he hae hc => hks k hk C hC e he (hae ▸ hγ) (hae ▸ hc)) B hB
    (angles e) hin
  exact this e he rfl hc

/-- **The root**: a relabelling-invariant `R` holds at every unit 4-tuple all of whose relabellings
have angles in the root box, once it holds at the canonical tuples of the box. -/
theorem k4_root_sound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}
    (R : (Fin 4 → V) → Prop) (hR : ∀ (e : Fin 4 → V) (σ : Equiv.Perm (Fin 4)), R (e ∘ σ) → R e)
    {B : Box} (hgood : ∀ e : Fin 4 → V, (∀ i, ‖e i‖ = 1) → InBox p B (angles e) →
      Canonical (angles e) → R e)
    (e : Fin 4 → V) (he : ∀ i, ‖e i‖ = 1) (hroot : ∀ σ : Equiv.Perm (Fin 4), InBox p B (angles (e ∘ σ))) :
    R e := by
  obtain ⟨σ, hσ⟩ := exists_canonical_perm e
  exact hR e σ (hgood (e ∘ σ) (fun i => he (σ i)) (hroot σ) hσ)

/-- A root box with one interval `[lo, hi]` on every pair holds the angles of every relabelling of a
tuple whose pairwise angles all lie in `[lo, hi] / 2^p`. -/
theorem inBox_uniform {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}
    {lo hi : Int} {e : Fin 4 → V}
    (h : ∀ i j, i ≠ j → (lo : ℝ) / 2 ^ p ≤ angle (e i) (e j) ∧ angle (e i) (e j) ≤ (hi : ℝ) / 2 ^ p)
    (σ : Equiv.Perm (Fin 4)) :
    InBox p ⟨⟨lo, lo, lo, lo, lo, lo⟩, ⟨hi, hi, hi, hi, hi, hi⟩⟩ (angles (e ∘ σ)) := by
  intro q
  have hne : σ (pairI q) ≠ σ (pairJ q) := by
    intro hs
    have := σ.injective hs
    fin_cases q <;> simp_all [pairI, pairJ]
  have := h _ _ hne
  fin_cases q <;> exact this

/-! ## The corner -/

@[simp] theorem Four.get_zero {α : Type} (f : Four α) : f.get 0 = f.v0 := rfl
@[simp] theorem Four.get_one {α : Type} (f : Four α) : f.get 1 = f.v1 := rfl
@[simp] theorem Four.get_two {α : Type} (f : Four α) : f.get 2 = f.v2 := rfl
@[simp] theorem Four.get_three {α : Type} (f : Four α) : f.get 3 = f.v3 := rfl

section Corner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vector `Σ_a (x_a / 2^p) u_a` of the frame `u`. -/
noncomputable def vecOf (p : ℕ) (u : Fin 4 → V) (x : Four Int) : V :=
  ∑ a : Fin 4, (((x.get a : Int) : ℝ) / 2 ^ p) • u a

/-- **The corner** `f_i = x_i / ‖x_i‖` of the shipped vectors, in the frame `u`. -/
noncomputable def cornerOf (p : ℕ) (u : Fin 4 → V) (X : Four (Four Int)) : Fin 4 → V :=
  fun i => ‖vecOf p u (X.get i)‖⁻¹ • vecOf p u (X.get i)

theorem inner_vecOf {u : Fin 4 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x y : Four Int) :
    ⟪vecOf p u x, vecOf p u y⟫ = ∑ a : Fin 4, (((x.get a : Int) : ℝ) / 2 ^ p) *
      (((y.get a : Int) : ℝ) / 2 ^ p) := by
  unfold vecOf
  rw [hu.inner_sum]
  simp

theorem mem_dotX (p : ℕ) (x y : Four Int) :
    Mem p (dotX p x y) (∑ a : Fin 4, (((x.get a : Int) : ℝ) / 2 ^ p) *
      (((y.get a : Int) : ℝ) / 2 ^ p)) := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hT := twoPow_pos p
  set S : Int := x.v0 * y.v0 + x.v1 * y.v1 + x.v2 * y.v2 + x.v3 * y.v3
  have hsum : ∑ a : Fin 4, (((x.get a : Int) : ℝ) / 2 ^ p) * (((y.get a : Int) : ℝ) / 2 ^ p) =
      ((S : Int) : ℝ) / 2 ^ p / 2 ^ p := by
    simp only [Fin.sum_univ_four, Four.get_zero, Four.get_one, Four.get_two, Four.get_three, S]
    push_cast; field_simp
  rw [hsum]
  have h1 := fdiv_le (n := S) hT
  have h2 := le_cdiv (n := S) hT
  rw [twoPow_cast] at h1 h2
  exact ⟨div_le_div_of_nonneg_right h1 h2p.le, div_le_div_of_nonneg_right h2 h2p.le⟩

theorem mem_norm_vecOf {u : Fin 4 → V} (hu : Orthonormal ℝ u) (p : ℕ) (x : Four Int) :
    Mem p (sqrtNN p (dotX p x x)) ‖vecOf p u x‖ := by
  rw [norm_eq_sqrt_real_inner, inner_vecOf hu]
  exact mem_sqrtNN (mem_dotX p x x)

theorem mem_cosOf {u : Fin 4 → V} (hu : Orthonormal ℝ u) {p : ℕ} {x y : Four Int} {c : DI}
    (h : cosOf p x y (sqrtNN p (dotX p x x)) (sqrtNN p (dotX p y y)) = some c) :
    0 < ‖vecOf p u x‖ * ‖vecOf p u y‖ ∧
      Mem p c (⟪vecOf p u x, vecOf p u y⟫ / (‖vecOf p u x‖ * ‖vecOf p u y‖)) := by
  unfold cosOf at h
  dsimp only at h
  split_ifs at h with hd
  cases h
  have hm := mem_mul (mem_norm_vecOf hu p x) (mem_norm_vecOf hu p y)
  have hd' := (ile_iff _ _).1 hd
  have hpos : 0 < ‖vecOf p u x‖ * ‖vecOf p u y‖ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast (show (0 : Int) < _ by omega)) (by positivity))
      hm.1
  refine ⟨hpos, mem_divPos (by omega) ?_ hm⟩
  rw [inner_vecOf hu]
  exact mem_dotX p x y

theorem inner_cornerOf {p : ℕ} (u : Fin 4 → V) (X : Four (Four Int)) (i j : Fin 4) :
    ⟪cornerOf p u X i, cornerOf p u X j⟫ = ⟪vecOf p u (X.get i), vecOf p u (X.get j)⟫ /
      (‖vecOf p u (X.get i)‖ * ‖vecOf p u (X.get j)‖) := by
  unfold cornerOf
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- **`gramOfVecs` encloses the corner's Gram cosines**, and the corner is a unit 4-tuple. -/
theorem mem_gramOfVecs {u : Fin 4 → V} (hu : Orthonormal ℝ u) {p : ℕ} {X : Four (Four Int)}
    {G : Six DI} (h : gramOfVecs p X = some G) :
    (∀ i, ‖cornerOf p u X i‖ = 1) ∧
      ∀ q, Mem p (G.get q) ⟪cornerOf p u X (pairI q), cornerOf p u X (pairJ q)⟫ := by
  unfold gramOfVecs at h
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i c01 c02 c03 c12 c13 c23 h01 h02 h03 h12 h13 h23
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨p01, m01⟩ := mem_cosOf (u := u) hu h01
  obtain ⟨p02, m02⟩ := mem_cosOf (u := u) hu h02
  obtain ⟨p03, m03⟩ := mem_cosOf (u := u) hu h03
  obtain ⟨-, m12⟩ := mem_cosOf (u := u) hu h12
  obtain ⟨-, m13⟩ := mem_cosOf (u := u) hu h13
  obtain ⟨-, m23⟩ := mem_cosOf (u := u) hu h23
  have hne : ∀ i, vecOf p u (X.get i) ≠ 0 := by
    intro i hz
    fin_cases i <;> simp_all
  refine ⟨fun i => norm_smul_inv_norm (hne i), fun q => ?_⟩
  rw [inner_cornerOf]
  fin_cases q <;> assumption

/-- **The corner dominates the box, and its points are distinct.** -/
theorem cornerChk_sound {p : ℕ} {η : Int} {GF : Six DI} {lo : Six Int}
    (h : cornerChk p η GF lo = true) {c : Fin 6 → ℝ} (hc : ∀ q, Mem p (GF.get q) (c q)) :
    (∀ q, c q < 1) ∧ ∀ q (γ : ℝ), ((lo.get q : Int) : ℝ) / 2 ^ p ≤ γ → γ ≤ π →
      Real.cos γ ≤ c q := by
  simp only [cornerChk, Bool.and_eq_true, Six.all2_iff, ile_iff] at h
  obtain ⟨hη, h⟩ := h
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  refine ⟨fun q => ?_, fun q γ hlo hπ => ?_⟩
  · have h1 := (hc q).2
    have h2 : ((GF.get q).hi : ℝ) ≤ ((isub (twoPow p) η : Int) : ℝ) := by exact_mod_cast (h q).2
    rw [isub_eq, Int.cast_sub, twoPow_cast] at h2
    have h3 : (1 : ℝ) ≤ η := by exact_mod_cast hη
    calc c q ≤ ((GF.get q).hi : ℝ) / 2 ^ p := h1
      _ ≤ (2 ^ p - η) / 2 ^ p := div_le_div_of_nonneg_right h2 h2p.le
      _ < 1 := by rw [div_lt_one h2p]; linarith
  · calc Real.cos γ ≤ (cosUp p (lo.get q) : ℝ) / 2 ^ p := cos_le_cosUp hlo hπ
      _ ≤ ((GF.get q).lo : ℝ) / 2 ^ p :=
        div_le_div_of_nonneg_right (by exact_mod_cast (h q).1) h2p.le
      _ ≤ c q := (hc q).1

/-- **The shipped angle lower bounds hold**: `0 ≤ a_q / 2^p ≤ arccos c_q`. -/
theorem angLBChk_sound {p : ℕ} {GF : Six DI} {a : Six Int} (h : angLBChk p GF a = true)
    {c : Fin 6 → ℝ} (hc : ∀ q, Mem p (GF.get q) (c q)) (q : Fin 6) :
    0 ≤ ((a.get q : Int) : ℝ) / 2 ^ p ∧ ((a.get q : Int) : ℝ) / 2 ^ p ≤ Real.arccos (c q) := by
  simp only [angLBChk, Bool.and_eq_true, Six.all2_iff, ile_iff] at h
  obtain ⟨⟨h0, hpi⟩, hcos⟩ := h q
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have ha0 : 0 ≤ ((a.get q : Int) : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast h0) h2p.le
  have hapi : ((a.get q : Int) : ℝ) / 2 ^ p ≤ π :=
    (div_le_div_of_nonneg_right (show ((a.get q : Int) : ℝ) ≤ ((piI p).lo : ℝ) by
      exact_mod_cast hpi) h2p.le).trans (mem_piI p).1
  refine ⟨ha0, ?_⟩
  have hle : c q ≤ Real.cos (((a.get q : Int) : ℝ) / 2 ^ p) :=
    (hc q).2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcos) h2p.le).trans
      (mem_cosPtD p _).1)
  calc ((a.get q : Int) : ℝ) / 2 ^ p = Real.arccos (Real.cos (((a.get q : Int) : ℝ) / 2 ^ p)) :=
        (Real.arccos_cos ha0 hapi).symm
    _ ≤ Real.arccos (c q) := Real.arccos_le_arccos hle

end Corner

/-! ## The charge -/

theorem mem_Kd {p d : ℕ} {K : DI} (h : Kd p d = some K) :
    Mem p K (Sausage.K d) ∧ (d = 5 ∨ d = 6 ∨ d = 7) := by
  unfold Kd at h
  split_ifs at h with h5 h6 h7 <;> cases h
  · have hd : d = 5 := by simpa using h5
    subst hd
    refine ⟨?_, Or.inl rfl⟩
    rw [Sausage.Cert.K_five]
    have := mem_ofRat p 16 (den := 15) (by norm_num)
    simpa using this
  · have hd : d = 6 := by simpa using h6
    subst hd
    refine ⟨?_, Or.inr (Or.inl rfl)⟩
    rw [Sausage.Cert1D.K_six]
    have := mem_mul (mem_piI p) (mem_ofRat p 5 (den := 16) (by norm_num))
    convert this using 1
    push_cast; ring
  · have hd : d = 7 := by simpa using h7
    subst hd
    refine ⟨?_, Or.inr (Or.inr rfl)⟩
    rw [Sausage.Cert1D.K_seven]
    have := mem_ofRat p 32 (den := 35) (by norm_num)
    simpa using this

theorem piI_lo_pos (p : ℕ) : 0 < (piI p).lo := by
  have hT : 1 ≤ twoPow p := twoPow_pos p
  show 0 < 314159265358979323846 * twoPow p / 10 ^ 20
  have : (1 : Int) ≤ 314159265358979323846 * twoPow p / 10 ^ 20 :=
    Int.le_ediv_of_mul_le (by norm_num) (by norm_num; linarith)
  omega

/-- **`qhatHi` is an upper end of `q̂_d`** at every dyadic `g ≥ 0`. -/
theorem qhat_le_qhatHi {p d : ℕ} {K : DI} (hK : Mem p K (Sausage.K d)) (hK0 : 0 ≤ Sausage.K d)
    {g : Int} (hg : 0 ≤ g) : qhat d ((g : ℝ) / 2 ^ p) ≤ (qhatHi p d K g : ℝ) / 2 ^ p := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hc := mem_cosPtD p g
  set c := Real.cos ((g : ℝ) / 2 ^ p)
  set ch : Int := imax (cosPtD p g).hi 0 with hchdef
  have hch0' : (0 : Int) ≤ ch := by rw [hchdef, imax_eq]; exact le_max_right _ _
  have hcch' : (cosPtD p g).hi ≤ ch := by rw [hchdef, imax_eq]; exact le_max_left _ _
  have hch0 : (0 : ℝ) ≤ (ch : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hch0') h2p.le
  have hcch : c ≤ (ch : ℝ) / 2 ^ p :=
    hc.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcch') h2p.le)
  -- `2c/(1 + c)` at the clamped upper end
  have hden : Mem p (add (ofInt p 1) ⟨ch, ch⟩) (1 + (ch : ℝ) / 2 ^ p) := by
    have := mem_add (mem_ofInt p 1) (mem_pt p ch); simpa using this
  have hden0 : 0 < (add (ofInt p 1) ⟨ch, ch⟩).lo := by
    have h1 := twoPow_pos p
    simp only [add, ofInt]; omega
  have hnum : Mem p ⟨2 * ch, 2 * ch⟩ (2 * ((ch : ℝ) / 2 ^ p)) := by
    have := mem_pt p (2 * ch); push_cast at this; rw [mul_div_assoc] at this; exact this
  have hx := mem_divPos hden0 hnum hden
  set x := divPos p ⟨2 * ch, 2 * ch⟩ (add (ofInt p 1) ⟨ch, ch⟩)
  have hX0 : 0 ≤ 2 * ((ch : ℝ) / 2 ^ p) / (1 + (ch : ℝ) / 2 ^ p) :=
    two_mul_div_one_add_nonneg hch0
  set xh : Int := imin x.hi (twoPow p) with hxhdef
  have hxh : ((xh : Int) : ℝ) / 2 ^ p = min ((x.hi : ℝ) / 2 ^ p) 1 := by
    rw [hxhdef, imin_eq, Int.cast_min, twoPow_cast, ← min_div_div_right h2p.le, div_self h2p.ne']
  have hXh0 : 0 ≤ ((xh : Int) : ℝ) / 2 ^ p := by
    rw [hxh]; exact le_min (hX0.trans hx.2) zero_le_one
  -- the power
  have hY : Mem p (powHalf p d ⟨xh, xh⟩) ((((xh : Int) : ℝ) / 2 ^ p) ^ ((d : ℝ) / 2)) := by
    have hp := mem_pow (mem_pt p xh) (d / 2)
    rw [rpow_half_eq hXh0 d]
    by_cases hodd : d % 2 = 1
    · have hb : (d % 2 == 1) = true := by simp [hodd]
      simp only [powHalf, hodd, ↓reduceIte]
      exact mem_mul hp (mem_sqrtNN (mem_pt p xh))
    · have hb : (d % 2 == 1) = false := by simp [hodd]
      simp only [powHalf, hb, hodd, ↓reduceIte, Bool.false_eq_true, mul_one]
      exact hp
  set Y := (((xh : Int) : ℝ) / 2 ^ p) ^ ((d : ℝ) / 2)
  have hY0 : 0 ≤ Y := rpow_nonneg hXh0 _
  have hN := mem_add (mem_sub (mem_ofInt p 2) hK) (mem_mul hK hY)
  have hpi2 : Mem p (add (piI p) (piI p)) (π + π) := mem_add (mem_piI p) (mem_piI p)
  have hpi20 : 0 < (add (piI p) (piI p)).lo := by
    have := piI_lo_pos p; simp only [add]; omega
  have hq := mem_divPos hpi20 hN hpi2
  have hfin : (((2 : Int) : ℝ) - Sausage.K d + Sausage.K d * Y) / (π + π) ≤
      (qhatHi p d K g : ℝ) / 2 ^ p := hq.2
  have hconst : (2 - Sausage.K d) / (2 * π) ≤ (((2 : Int) : ℝ) - Sausage.K d + Sausage.K d * Y) /
      (π + π) := by
    rw [show π + π = 2 * π by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast; nlinarith [mul_nonneg hK0 hY0]
  refine le_trans ?_ hfin
  unfold qhat
  split_ifs with hπ
  · have hc0 : 0 ≤ c := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [pi_pos, div_nonneg (show (0 : ℝ) ≤ g by exact_mod_cast hg) h2p.le]) hπ
    have hc1 : c ≤ 1 := cos_le_one _
    have hxt : 2 * c / (1 + c) ≤ ((xh : Int) : ℝ) / 2 ^ p := by
      rw [hxh]
      refine le_min ?_ (two_mul_div_one_add_le_one hc0 hc1)
      exact (two_mul_div_one_add_le hc0 hcch).trans hx.2
    have hpow := rpow_le_rpow (two_mul_div_one_add_nonneg hc0) hxt
      (show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity)
    rw [show π + π = 2 * π by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hpow hK0]
  · exact hconst

theorem lossPair_ends {p d : ℕ} {K : DI} {hi : Int} :
    ∀ (parts : List Int) (g0 L : Int), lossPair p d K hi g0 parts = some L → g0 ≤ hi := by
  intro parts
  induction parts with
  | nil =>
    intro g0 L h
    unfold lossPair at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, ile_iff] at hc
    exact hc.1
  | cons g gs ih =>
    intro g0 L h
    unfold lossPair at h
    split_ifs at h with hc
    rw [ile_iff] at hc
    rcases hr : lossPair p d K hi g gs with _ | s'
    · rw [hr] at h; cases h
    exact hc.trans (ih g s' hr)

/-- **The charge of one pair** bounds `∫_{g₀}^{hi} q̂_d`. -/
theorem lossPair_le {p d : ℕ} {K : DI} (hK : Mem p K (Sausage.K d)) (hK0 : 0 ≤ Sausage.K d)
    {hi : Int} : ∀ (parts : List Int) (g0 L : Int), lossPair p d K hi g0 parts = some L →
      0 ≤ g0 → ∫ γ in (g0 : ℝ) / 2 ^ p..(hi : ℝ) / 2 ^ p, qhat d γ ≤ (L : ℝ) / 2 ^ p := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  intro parts
  induction parts with
  | nil =>
    intro g0 L h _
    unfold lossPair at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, ile_iff] at hc
    have : g0 = hi := le_antisymm hc.1 hc.2
    rw [this, intervalIntegral.integral_same]
    simp
  | cons g gs ih =>
    intro g0 L h hg0
    unfold lossPair at h
    split_ifs at h with hc
    rw [ile_iff] at hc
    rcases hr : lossPair p d K hi g gs with _ | s'
    · rw [hr] at h; cases h
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hgi : g ≤ hi := lossPair_ends gs g s' hr
    have hg0r : (0 : ℝ) ≤ (g0 : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hg0) h2p.le
    have hgr : (g0 : ℝ) / 2 ^ p ≤ (g : ℝ) / 2 ^ p :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) h2p.le
    have hhr : (g : ℝ) / 2 ^ p ≤ (hi : ℝ) / 2 ^ p :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgi) h2p.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (qhat_intervalIntegrable hK0 hg0r (hg0r.trans hgr))
      (qhat_intervalIntegrable hK0 (hg0r.trans hgr) (hg0r.trans (hgr.trans hhr)))]
    have hrest := ih g s' hr (hg0.trans hc)
    have hpiece : ∫ γ in (g0 : ℝ) / 2 ^ p..(g : ℝ) / 2 ^ p, qhat d γ ≤
        (lossPiece p d K g0 g : ℝ) / 2 ^ p := by
      refine (integral_qhat_le hK0 hg0r hgr).trans ?_
      have hq := qhat_le_qhatHi hK hK0 hg0
      have hm := mem_mul (mem_pt p (isub g g0)) (mem_pt p (qhatHi p d K g0))
      unfold lossPiece
      refine le_trans ?_ hm.2
      rw [isub_eq, Int.cast_sub, sub_div]
      exact mul_le_mul_of_nonneg_left hq (by linarith)
    push_cast
    rw [add_div]
    linarith

/-- **The charge of the six pairs.** -/
theorem lossAll_le {p d : ℕ} {K : DI} (hK : Mem p K (Sausage.K d)) (hK0 : 0 ≤ Sausage.K d)
    {a hi : Six Int} {parts : Six (List Int)} {L : Int} (h : lossAll p d K a hi parts = some L)
    (ha : ∀ q, 0 ≤ a.get q) :
    ∑ q : Fin 6, ∫ γ in ((a.get q : Int) : ℝ) / 2 ^ p..((hi.get q : Int) : ℝ) / 2 ^ p, qhat d γ ≤
      (L : ℝ) / 2 ^ p := by
  unfold lossAll at h
  split at h
  case h_2 => cases h
  rename_i l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
  simp only [Option.some.injEq] at h
  subst h
  have b0 := lossPair_le hK hK0 _ _ _ h0 (ha 0)
  have b1 := lossPair_le hK hK0 _ _ _ h1 (ha 1)
  have b2 := lossPair_le hK hK0 _ _ _ h2 (ha 2)
  have b3 := lossPair_le hK hK0 _ _ _ h3 (ha 3)
  have b4 := lossPair_le hK hK0 _ _ _ h4 (ha 4)
  have b5 := lossPair_le hK hK0 _ _ _ h5 (ha 5)
  rw [Fin.sum_univ_six]
  push_cast
  simp only [add_div]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b0 b1) b2) b3) b4) b5

/-! ## The discharged box -/

/-- **`lem:box-ineq` `it:box-tuple` for 4-tuples**, as a hypothesis: for unit 4-tuples `E`, `F` of
pairwise distinct points with `⟨η_i, η_j⟩ ≤ ⟨f_i, f_j⟩` (`i < j`),
`𝔐(E, 2) ≥ 𝔐(F, 2) − Σ_{i<j} ∫_{∠(f_i, f_j)}^{∠(η_i, η_j)} q̂_d`. -/
def BoxTuple (d : ℕ) : Prop :=
  ∀ (e f : Fin 4 → E d), (∀ i, ‖e i‖ = 1) → (∀ i, ‖f i‖ = 1) → Function.Injective e →
    Function.Injective f → (∀ i j, i < j → ⟪e i, e j⟫ ≤ ⟪f i, f j⟫) →
    Mnear d (Finset.univ.image f) 2 -
        ∑ i, ∑ j, (if i < j then ∫ γ in angle (f i) (f j)..angle (e i) (e j), qhat d γ else 0) ≤
      Mnear d (Finset.univ.image e) 2

/-- **The node-value semantics, as a hypothesis**: `lowerOf` is a lower end of `𝔐(F, 2)`
(`pointLower_of_integral` derives it from the node values and cell weights). -/
def PointLower (p d : ℕ) (F : Fin 4 → E d) (claims : Four (List (Int × Int)))
    (Wp Wm : List (Int × Int)) : Prop :=
  ∀ L, lowerOf p claims Wp Wm = some L → (L : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image F) 2

theorem sum_pairs (g : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i < j then g i j else 0) = ∑ q : Fin 6, g (pairI q) (pairJ q) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six]
  simp [pairI, pairJ]
  ring

theorem pair_exists : ∀ i j : Fin 4, i < j → ∃ q, pairI q = i ∧ pairJ q = j := by decide

theorem injective_of_inner_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x : Fin 4 → V} (hx : ∀ i, ‖x i‖ = 1) (h : ∀ q, ⟪x (pairI q), x (pairJ q)⟫ < 1) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  have hsame : ∀ a b : Fin 4, a < b → x a = x b → False := by
    intro a b hab hxe
    obtain ⟨q, rfl, rfl⟩ := pair_exists a b hab
    have := h q
    rw [hxe, real_inner_self_eq_norm_sq, hx] at this
    norm_num at this
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact hsame i j hl hij
  · exact hsame j i hl hij.symm

/-- **A discharged box**: from `lem:box-ineq` (`BoxTuple d`) and the node-value semantics
(`PointLower`), every unit 4-tuple whose angles lie in the box has `𝔐(E, 2) ≥ floor / 2^p`. -/
theorem boxChk_sound {p d : ℕ} (hA : BoxTuple d) (u : Fin 4 → E d) (hu : Orthonormal ℝ u)
    {η floor : Int} {B : Box} {C : Corner} {parts : Six (List Int)}
    {claims : Four (List (Int × Int))} {Wp Wm : List (Int × Int)}
    (hg : gramInside p C.X C.GF = true) (hb : boxChk p d η B C parts claims Wp Wm floor = true)
    (hpt : PointLower p d (cornerOf p u C.X) claims Wp Wm)
    (e : Fin 4 → E d) (he : ∀ i, ‖e i‖ = 1) (hbox : InBox p B (angles e)) :
    (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image e) 2 := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  set F := cornerOf p u C.X
  -- the corner: unit, Gram cosines inside `GF`
  unfold gramInside at hg
  rcases hG : gramOfVecs p C.X with _ | G
  · rw [hG] at hg; cases hg
  rw [hG, Six.all2_iff] at hg
  obtain ⟨hFu, hFG⟩ := mem_gramOfVecs (u := u) hu hG
  have hcF : ∀ q, Mem p (C.GF.get q) ⟪F (pairI q), F (pairJ q)⟫ := by
    intro q
    have hq := hg q
    simp only [Bool.and_eq_true, ile_iff] at hq
    exact ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hq.1) h2p.le) (hFG q).1,
      (hFG q).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hq.2) h2p.le)⟩
  -- the box check
  unfold boxChk at hb
  rcases hK : Kd p d with _ | K
  · rw [hK] at hb; cases hb
  rw [hK] at hb
  dsimp only at hb
  rcases hL : lossAll p d K C.a B.hi parts with _ | L
  · rw [hL] at hb; cases hb
  rcases hlow : lowerOf p claims Wp Wm with _ | lower
  · rw [hL, hlow] at hb; cases hb
  rw [hL, hlow] at hb
  dsimp only at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hcorner, hang⟩, hfl⟩ := hb
  rw [ile_iff] at hfl
  obtain ⟨hKm, hd⟩ := mem_Kd hK
  obtain ⟨hK0, hK2⟩ := K_mem_Icc (d := d) (by omega)
  obtain ⟨hlt1, hdom⟩ := cornerChk_sound hcorner hcF
  -- domination and distinctness
  have heF : ∀ q, ⟪e (pairI q), e (pairJ q)⟫ ≤ ⟪F (pairI q), F (pairJ q)⟫ := by
    intro q
    rw [inner_eq_cos_angles he]
    exact hdom q _ (hbox q).1 (angle_le_pi _ _)
  have he1 : ∀ q, ⟪e (pairI q), e (pairJ q)⟫ < 1 := fun q => (heF q).trans_lt (hlt1 q)
  have hA' := hA e F he hFu (injective_of_inner_lt he he1) (injective_of_inner_lt hFu hlt1)
    (fun i j hij => by obtain ⟨q, rfl, rfl⟩ := pair_exists i j hij; exact heF q)
  rw [sum_pairs (fun i j => ∫ γ in angle (F i) (F j)..angle (e i) (e j), qhat d γ)] at hA'
  -- the charge
  have hang' := angLBChk_sound hang hcF
  have hcharge : ∑ q : Fin 6, ∫ γ in angle (F (pairI q)) (F (pairJ q))..angle (e (pairI q))
      (e (pairJ q)), qhat d γ ≤ (L : ℝ) / 2 ^ p := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (lossAll_le hKm hK0 hL fun q => ?_)
    · have hFa : angle (F (pairI q)) (F (pairJ q)) = Real.arccos ⟪F (pairI q), F (pairJ q)⟫ := by
        rw [angle, hFu, hFu, mul_one, div_one]
      have hea : angle (e (pairI q)) (e (pairJ q)) = Real.arccos ⟪e (pairI q), e (pairJ q)⟫ := by
        rw [angle, he, he, mul_one, div_one]
      apply integral_qhat_mono hK0 hK2 (hang' q).1
      · rw [hFa]; exact (hang' q).2
      · rw [hFa, hea]; exact Real.arccos_le_arccos (heF q)
      · exact (hbox q).2
    · have := (hang' q).1
      have h' : (0 : ℝ) ≤ ((C.a.get q : Int) : ℝ) := by
        have := mul_nonneg this h2p.le
        rwa [div_mul_cancel₀ _ h2p.ne'] at this
      exact_mod_cast h'
  -- the point value and the comparison
  have hpt' := hpt lower hlow
  have hfl' : (floor : ℝ) / 2 ^ p + (L : ℝ) / 2 ^ p ≤ (lower : ℝ) / 2 ^ p := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hfl) h2p.le
  linarith

/-! ## Interfaces for the generated certificate -/

/-- `PointLower` from the point evaluator's integral form (`lowerOf_le`): the node claims enclose
`S_i(τ_a)`, the weights' lower ends hold, and `Σ_i ∫ w S_i ≤ 𝔐(F, 2)`. -/
theorem pointLower_of_integral {p d : ℕ} {F : Fin 4 → E d} {claims : Four (List (Int × Int))}
    {Wp Wm : List (Int × Int)} (τ : ℕ → ℝ) (hτ : Monotone τ) (w : ℝ → ℝ) (S : Fin 4 → ℝ → ℝ)
    (n : ℕ) (hn : ∀ i, (claims.get i).length = n)
    (hw : IntervalIntegrable w MeasureTheory.volume (τ 0) (τ n))
    (hS : ∀ i, MonotoneOn (S i) (Set.Icc (τ 0) (τ n)))
    (hS0 : ∀ i, ∀ t ∈ Set.Icc (τ 0) (τ n), 0 ≤ S i t)
    (hS1 : ∀ i, ∀ t ∈ Set.Icc (τ 0) (τ n), S i t ≤ 1)
    (hclaim : ∀ (i : Fin 4) (a : ℕ) (c : Int × Int), (claims.get i)[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ S i (τ a) ∧ S i (τ a) ≤ (c.2 : ℝ) / 2 ^ p)
    (hWp : ∀ (a : ℕ) (c : Int × Int), Wp[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), max (w t) 0)
    (hWm : ∀ (a : ℕ) (c : Int × Int), Wm[a]? = some c →
      (c.1 : ℝ) / 2 ^ p ≤ ∫ t in τ a..τ (a + 1), min (w t) 0)
    (hM : ∑ i, ∫ t in τ 0..τ n, w t * S i t ≤ Mnear d (Finset.univ.image F) 2) :
    PointLower p d F claims Wp Wm := fun _ h =>
  (lowerOf_le h τ hτ w S n hn hw hS hS0 hS1 hclaim hWp hWm).trans hM

/-- **`boxChk_sound` on flat data** (the form the generated box theorems state). -/
theorem boxChkL_sound {p d : ℕ} (hA : BoxTuple d) (u : Fin 4 → E d) (hu : Orthonormal ℝ u)
    {η floor : Int} {box geo : List Int} {c0 c1 c2 c3 Wp Wm : List (Int × Int)}
    (hg : gramInsideL p geo = true) (hb : boxChkL p d η box geo c0 c1 c2 c3 Wp Wm floor = true)
    (hpt : ∀ C parts, decodeGeo geo = some (C, parts) →
      PointLower p d (cornerOf p u C.X) ⟨c0, c1, c2, c3⟩ Wp Wm) :
    ∀ B, Box.ofList box = some B → ∀ e : Fin 4 → E d, (∀ i, ‖e i‖ = 1) →
      InBox p B (angles e) → (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image e) 2 := by
  intro B hB e he hbox
  unfold boxChkL at hb
  unfold gramInsideL at hg
  rcases hdg : decodeGeo geo with _ | ⟨C, parts⟩
  · rw [hdg] at hg; cases hg
  rw [hdg] at hg hb
  rw [hB] at hb
  exact boxChk_sound hA u hu hg hb (hpt C parts hdg) e he hbox

/-- An orthonormal 4-frame of `E d`, `d ≥ 4`: the first four coordinate vectors. -/
noncomputable def frame4 {d : ℕ} (hd : 4 ≤ d) : Fin 4 → E d :=
  fun a => EuclideanSpace.single (Fin.castLE hd a) 1

theorem orthonormal_frame4 {d : ℕ} (hd : 4 ≤ d) : Orthonormal ℝ (frame4 hd) :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).comp _ (Fin.castLE_injective hd)

/-- Relabelling a tuple does not change its code. -/
theorem image_comp_perm {α : Type*} [DecidableEq α] (e : Fin 4 → α) (σ : Equiv.Perm (Fin 4)) :
    Finset.univ.image (e ∘ σ) = Finset.univ.image e := by
  rw [← Finset.image_image, Finset.image_univ_equiv]

/-- **The k = 4 floor from a passing tree**: if the tree covers the root box `[lo, hi]^6`
(the inline leaves being SYMM or EMPTY) and every shipped `ext` box gives the floor at its
canonically labelled tuples (a discharged box by `boxChkL_sound`, a subtree checked in its own
declaration by `k4_cover_sound`), then every unit 4-tuple whose pairwise angles all lie in
`[lo, hi] / 2^p` has `𝔐(E, 2) ≥ floor / 2^p`. -/
theorem k4_floor_of_tree {p d : ℕ} {lo hi floor : Int} {tree : List Int} {ks : List (List Int)}
    (hcov : k4CoverOkL p tree [lo, lo, lo, lo, lo, lo, hi, hi, hi, hi, hi, hi] ks = true)
    (hks : ∀ k ∈ ks, ∀ C, Box.ofList k = some C → ∀ e : Fin 4 → E d, (∀ i, ‖e i‖ = 1) →
      InBox p C (angles e) → Canonical (angles e) →
      (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image e) 2)
    (e : Fin 4 → E d) (he : ∀ i, ‖e i‖ = 1)
    (hang : ∀ i j, i ≠ j → (lo : ℝ) / 2 ^ p ≤ angle (e i) (e j) ∧
      angle (e i) (e j) ≤ (hi : ℝ) / 2 ^ p) :
    (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image e) 2 := by
  have hgood := k4_cover_sound (p := p)
    (fun x : Fin 4 → E d => (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image x) 2) hcov hks
    ⟨⟨lo, lo, lo, lo, lo, lo⟩, ⟨hi, hi, hi, hi, hi, hi⟩⟩ rfl
  exact k4_root_sound (fun x : Fin 4 → E d => (floor : ℝ) / 2 ^ p ≤ Mnear d (Finset.univ.image x) 2)
    (fun x σ h => by simpa only [image_comp_perm] using h) hgood e he (inBox_uniform hang)

end Sausage.Small.K4
