import SausageLean.Census.AdmitChk
import SausageLean.Census.BonfLeafSound
import SausageLean.Census.FloorSem
import SausageLean.Census.ChkCoreSound
import SausageLean.Csikos.Union

/-!
# The general-node floor of a census row

A general node of a census row of `lem:five-norms` certifies a floor on `G_E(x)`, `x = mπ/J ≤ π/2`,
for every code `E` of the census class, from three ingredients:

* **the leaf certificate** (`nodeChk_sound`, the structure-free bound of `rem:union-general`):
  `G_lo/2^40 ≤ G_F(x) = ω₅(⋃_i cap(f_i, x))` for a target `F = (f₁, …, f_p)` of rational vectors;
* **the admission of the target** (`admitChk`): with class labels `t_i`, every pair `i < j` has
  `⟨f̂_i, f̂_j⟩ ≥ sepCos(ρ_{t_i}, ρ_{t_j})` and `f̂_i ≠ f̂_j`;
* **`thm:csikos-union`** (Csikós 2006, Theorem 6; Bezdek–Connelly 2004, Theorem 4;
  `Csikos.csikos_union_gram`) for `p ≤ 7 = d + 2` caps of radius `x ≤ π/2`, and
  **`lem:contraction-bound` (b)** (`lam_floor_sound_present`).

Given a code `E` of the class, the labels of `E` contain those of the target (`hsplit`), so a
type-respecting injection `σ` of the target indices into `E` exists. By `lem:ds` (c) and the
admission, `⟨η_{σi}, η_{σj}⟩ ≤ sepCos(ρ_{t_i}, ρ_{t_j}) ≤ ⟨f̂_i, f̂_j⟩`, so `thm:csikos-union` gives
`G_F(x) ≤ ω₅(⋃_{η ∈ σ(F)} cap(η, x))`, and `lem:contraction-bound` (b) with `A = σ(F)` adds the
leftover floor `λ`: `G_lo/2^40 + λ/2^40 ≤ G_E(x)` (`gen_floor_census`).
-/

open MeasureTheory Set Real InnerProductGeometry
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Census

open Sausage.Cert Sausage.Cert.DI BonfLeaf Chk AdmitChk FloorChk

namespace GenFloor

/-! ### The exact rationals of the point data -/

theorem ratVal_ratAdd {a b : Rat'} (ha : 0 < a.2) (hb : 0 < b.2) :
    ratVal (ratAdd a b) = ratVal a + ratVal b := by
  unfold ratVal ratAdd
  have ha' : (a.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp

theorem ratVal_ratMul (a b : Rat') : ratVal (ratMul a b) = ratVal a * ratVal b := by
  unfold ratVal ratMul
  push_cast
  rw [mul_div_mul_comm]

/-- `ratDot` is exact: a positive denominator, and the value is the real dot product of the
common prefix. -/
theorem ratDot_spec : ∀ (f g : List Rat'), (∀ a ∈ f, 0 < a.2) → (∀ b ∈ g, 0 < b.2) →
    0 < (ratDot f g).2 ∧
      ratVal (ratDot f g) = (List.zipWith (fun a b => ratVal a * ratVal b) f g).sum
  | a :: as, b :: bs, hf, hg => by
    have ha : 0 < a.2 := hf a List.mem_cons_self
    have hb : 0 < b.2 := hg b List.mem_cons_self
    obtain ⟨h0, h1⟩ := ratDot_spec as bs (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    have hm : 0 < (ratMul a b).2 := Nat.mul_pos ha hb
    refine ⟨?_, ?_⟩
    · change 0 < (ratAdd (ratMul a b) (ratDot as bs)).2
      exact Nat.mul_pos hm h0
    · change ratVal (ratAdd (ratMul a b) (ratDot as bs)) = _
      rw [ratVal_ratAdd hm h0, ratVal_ratMul, h1, List.zipWith_cons_cons, List.sum_cons]
  | [], _, _, _ => by simp [ratDot, ratZero, ratVal]
  | _ :: _, [], _, _ => by simp [ratDot, ratZero, ratVal]

/-- A parsed point is a list of five rationals with positive denominators. -/
theorem parsePoint_spec {l : List Int} {f : List Rat'} {rest : List Int}
    (h : parsePoint l = some (f, rest)) : f.length = 5 ∧ ∀ a ∈ f, 0 < a.2 := by
  unfold parsePoint at h
  split at h
  · split_ifs at h with hg
    simp only [Bool.and_eq_true, ile_iff] at hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> omega
  · simp at h

theorem parsePoints_spec : ∀ (k : ℕ) (l : List Int) (fs : List (List Rat')),
    parsePoints k l = some fs → ∀ f ∈ fs, f.length = 5 ∧ ∀ a ∈ f, 0 < a.2
  | 0, [], fs, h => by
    simp only [parsePoints, Option.some.injEq] at h
    subst h
    simp
  | 0, _ :: _, fs, h => by simp [parsePoints] at h
  | k + 1, l, fs, h => by
    simp only [parsePoints] at h
    rcases hp : parsePoint l with _ | ⟨f, rest⟩
    · rw [hp] at h; simp at h
    rw [hp] at h
    dsimp only at h
    rcases hq : parsePoints k rest with _ | fs'
    · rw [hq] at h; simp at h
    rw [hq] at h
    simp only [Option.some.injEq] at h
    subst h
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact parsePoint_spec hp
    · exact parsePoints_spec k rest fs' hq g hg

/-- The inner product of two parsed points is the exact rational `ratDot`. -/
theorem inner_ptVec {f g : List Rat'} (hf : f.length = 5) (hg : g.length = 5)
    (hfd : ∀ a ∈ f, 0 < a.2) (hgd : ∀ a ∈ g, 0 < a.2) :
    ⟪ptVec f, ptVec g⟫ = ratVal (ratDot f g) := by
  rw [(ratDot_spec _ _ hfd hgd).2]
  rcases f with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, t⟩⟩⟩⟩⟩⟩ <;> simp at hf
  rcases g with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, t⟩⟩⟩⟩⟩⟩ <;> simp at hg
  simp [ptVec, PiLp.inner_apply, Fin.sum_univ_five]
  ring

theorem norm_ptVec_eq {f : List Rat'} (hf : f.length = 5) (hfd : ∀ a ∈ f, 0 < a.2) :
    ‖ptVec f‖ = √(ratVal (ratDot f f)) := by
  rw [← inner_ptVec hf hf hfd hfd, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem mem_ratDot (p : ℕ) {f g : List Rat'} (hf : f.length = 5) (hg : g.length = 5)
    (hfd : ∀ a ∈ f, 0 < a.2) (hgd : ∀ a ∈ g, 0 < a.2) :
    Mem p (ratToDI p (ratDot f g)) ⟪ptVec f, ptVec g⟫ := by
  rw [inner_ptVec hf hg hfd hgd]
  exact mem_ofRat p _ (ratDot_spec _ _ hfd hgd).1

theorem mem_normI (p : ℕ) {f : List Rat'} (hf : f.length = 5) (hfd : ∀ a ∈ f, 0 < a.2) :
    Mem p (normI p f) ‖ptVec f‖ := by
  unfold normI
  rw [norm_ptVec_eq hf hfd]
  exact mem_sqrtNN (mem_ofRat p _ (ratDot_spec _ _ hfd hfd).1)

/-! ### Soundness of the admission check -/

/-- A passing pair certifies `sepCos(ρ_ti, ρ_tj)‖f_i‖‖f_j‖ ≤ ⟨f_i, f_j⟩ < ‖f_i‖‖f_j‖`. -/
theorem pairOk_sound {p : ℕ} {B : BlockLit} (hB2 : 0 < B.d2) (hB3 : 0 < B.d3) {ti tj : Fin 3}
    {fi fj : List Rat'} (hfi : fi.length = 5 ∧ ∀ a ∈ fi, 0 < a.2)
    (hfj : fj.length = 5 ∧ ∀ a ∈ fj, 0 < a.2) (h : pairOk p B ti.val tj.val fi fj = true) :
    sepCos (B.toBlock.rho ti) (B.toBlock.rho tj) * (‖ptVec fi‖ * ‖ptVec fj‖) ≤
        ⟪ptVec fi, ptVec fj⟫ ∧
      ⟪ptVec fi, ptVec fj⟫ < ‖ptVec fi‖ * ‖ptVec fj‖ := by
  unfold pairOk at h
  simp only [Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨hok, hS⟩, hD⟩ := h
  have hR := mem_radI p (B.rad_ok hB2 hB3 ti.val)
  rw [B.rad_val] at hR
  have hR' := mem_radI p (B.rad_ok hB2 hB3 tj.val)
  rw [B.rad_val] at hR'
  have hI := mem_ratDot p hfi.1 hfj.1 hfi.2 hfj.2
  have hNN := mem_mul (mem_normI p hfi.1 hfi.2) (mem_normI p hfj.1 hfj.2)
  have hSc := mem_sepCosI p hR hR' hok
  exact ⟨(mem_mul hSc hNN).le_of_hi_le hI hS, hI.lt_of_hi_lt hNN (by omega)⟩

/-- **The admission check is sound**: the points parse to `fs` (the same parse as the leaf's),
one label per point, every norm positive, and every pair `i < j` satisfies the two inequalities. -/
theorem admitChk_sound {B : BlockLit} (hB2 : 0 < B.d2) (hB3 : 0 < B.d3) {types : List (Fin 3)}
    {pts : List Int} (h : admitChk B (types.map Fin.val) pts = true) :
    ∃ fs, parsePoints (pts.headD 0).toNat pts.tail = some fs ∧ fs.length = types.length ∧
      (∀ i < fs.length, 0 < ‖ptVec (fs.getD i [])‖) ∧
      ∀ i j, i < j → j < fs.length →
        sepCos (B.toBlock.rho (types.getD i 0)) (B.toBlock.rho (types.getD j 0)) *
            (‖ptVec (fs.getD i [])‖ * ‖ptVec (fs.getD j [])‖) ≤
          ⟪ptVec (fs.getD i []), ptVec (fs.getD j [])⟫ ∧
        ⟪ptVec (fs.getD i []), ptVec (fs.getD j [])⟫ <
          ‖ptVec (fs.getD i [])‖ * ‖ptVec (fs.getD j [])‖ := by
  unfold admitChk admitChkAt at h
  rcases hp : parsePoints (pts.headD 0).toNat pts.tail with _ | fs
  · rw [hp] at h; simp at h
  rw [hp] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', ile_iff, List.length_map] at h
  obtain ⟨⟨hlen, hnorm⟩, hpairs⟩ := h
  have hwf := parsePoints_spec _ _ _ hp
  have hmem : ∀ i < fs.length, fs.getD i [] ∈ fs := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hlab : ∀ k < types.length, (types.map Fin.val).getD k 0 = (types.getD k 0).val :=
    fun k hk => by
      rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
        List.getElem_map]
  refine ⟨fs, rfl, hlen, fun i hi => ?_, fun i j hij hj => ?_⟩
  · have := hnorm _ (hmem i hi)
    exact (mem_normI 64 (hwf _ (hmem i hi)).1 (hwf _ (hmem i hi)).2).pos_of_lo_pos (by omega)
  · rcases hpairs i (hij.trans hj) j hj with h1 | h1
    · have hb : Nat.blt i j = true := by rw [Nat.blt_eq]; exact hij
      rw [hb] at h1
      exact absurd h1 (by decide)
    · rw [hlab i (hlen ▸ hij.trans hj), hlab j (hlen ▸ hj)] at h1
      exact pairOk_sound hB2 hB3 (hwf _ (hmem i (hij.trans hj))) (hwf _ (hmem j hj)) h1

/-! ### A type-respecting injection of the target into the code -/

/-- If a finset has at least `types.count a` points of each label `a`, a list of distinct points of
it realises the label list `types`. -/
theorem exists_typed_list {α : Type*} (τ : α → Fin 3) :
    ∀ (types : List (Fin 3)) (S : Finset α),
      (∀ a, types.count a ≤ (S.filter fun η => τ η = a).card) →
      ∃ l : List α, l.Nodup ∧ l.map τ = types ∧ ∀ η ∈ l, η ∈ S
  | [], S, _ => ⟨[], List.nodup_nil, rfl, by simp⟩
  | a :: rest, S, h => by
    classical
    have h0 : 0 < (S.filter fun η => τ η = a).card := by
      have := h a
      rw [List.count_cons_self] at this
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 h0
    rw [Finset.mem_filter] at hx
    have hrest : ∀ b, rest.count b ≤ ((S.erase x).filter fun η => τ η = b).card := by
      intro b
      have hb := h b
      rw [Finset.filter_erase]
      by_cases hxb : τ x = b
      · subst hxb
        rw [hx.2, List.count_cons_self] at hb
        rw [hx.2, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hx.1, hx.2⟩)]
        omega
      · have hab : a ≠ b := fun e => hxb (hx.2.trans e)
        rw [List.count_cons_of_ne hab] at hb
        rw [Finset.erase_eq_of_notMem (by simp [hxb])]
        exact hb
    obtain ⟨l, hnd, hmap, hsub⟩ := exists_typed_list τ rest (S.erase x) hrest
    refine ⟨x :: l, List.nodup_cons.2 ⟨fun hxl => by simpa using hsub x hxl, hnd⟩,
      by simp [hmap, hx.2], ?_⟩
    intro η hη
    rcases List.mem_cons.1 hη with rfl | hη
    · exact hx.1
    · exact Finset.mem_of_mem_erase (hsub η hη)

/-- The labels of a finset, counted: the multiset of labels has `(S.filter (τ · = a)).card` copies
of `a`. -/
theorem count_map_val {α : Type*} (τ : α → Fin 3) (S : Finset α) (a : Fin 3) :
    (S.val.map τ).count a = (S.filter fun η => τ η = a).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun η _ => eq_comm

/-- The leftover `E ∖ σ(F)` carries the labels `Btypes`. -/
theorem sdiff_labels {Ecode : Finset (E 5)} {τ : E 5 → Fin 3} {cnt : Fin 3 → ℕ}
    (hcnt : ∀ a, (Ecode.filter fun η => τ η = a).card = cnt a) {types Btypes : List (Fin 3)}
    (hsplit : ∀ a, (types ++ Btypes).count a = cnt a) {l : List (E 5)} (hnd : l.Nodup)
    (hmap : l.map τ = types) (hsub : ∀ η ∈ l, η ∈ Ecode) :
    (Ecode \ l.toFinset).val.map τ = (Btypes : Multiset (Fin 3)) := by
  have hA : l.toFinset ⊆ Ecode := fun η hη => hsub η (List.mem_toFinset.1 hη)
  have hAval : l.toFinset.val = (l : Multiset (E 5)) := by
    rw [List.toFinset_val, hnd.dedup]
  have hE : Ecode.val.map τ = ((types ++ Btypes : List (Fin 3)) : Multiset (Fin 3)) := by
    ext a
    rw [count_map_val, hcnt, Multiset.coe_count, hsplit]
  have hsum : Ecode.val = l.toFinset.val + (Ecode \ l.toFinset).val := by
    rw [Finset.sdiff_val, add_tsub_cancel_of_le (Finset.val_le_iff.2 hA)]
  rw [hsum, Multiset.map_add, hAval, Multiset.map_coe, hmap, ← Multiset.coe_add] at hE
  exact (add_right_inj _).1 hE

/-! ### Caps about rescaled centres -/

theorem cap_smul_of_pos {v : E 5} {c : ℝ} (hc : 0 < c) (x : ℝ) : cap (c • v) x = cap v x := by
  ext u
  simp [cap, angle_smul_right_of_pos _ _ hc]

end GenFloor

open GenFloor

/-- **The general-node floor of a census row.** For a block literal `B`, class counts `cnt`, a
target (point data `pts`, labels `types`, `|types| ≤ 7`) admitted by `admitChk`, the leftover
labels `Btypes` (`types ++ Btypes` has the class counts), a passing leaf certificate at the node
`x = mπ/J ≤ π/2` with floor `G_lo`, a lower bound `C̄lo/2^40 ≤ C₅(x)` and upper bounds
`ℓ₅(x, arccos sepCos(ρ_a, ρ_b)) ≤ lh_ab/2^40` at the class pairs present, every code of the census
class has `min(1, (G_lo + λ)/2^40) ≤ G_E(x)`, with `λ = lamInt types Btypes C̄lo lh` the leftover
floor of `lem:contraction-bound` (b). The leaf is `rem:union-general`, the comparison of the
target's union with the code's is `thm:csikos-union` (Csikós 2006, Theorem 6) through the
admission and `lem:ds` (c). -/
theorem gen_floor_census {B : BlockLit} (hB2 : 0 < B.d2) (hB3 : 0 < B.d3) {cnt : Fin 3 → ℕ}
    {types Btypes : List (Fin 3)} (hsplit : ∀ a, (types ++ Btypes).count a = cnt a)
    (hlen : types.length ≤ 7) {pts : List Int}
    (hadm : AdmitChk.admitChk B (types.map Fin.val) pts = true)
    {m J : ℕ} (hJ : 0 < J) (hm : 2 * m ≤ J) {Glo : Int} {chunks : List (BonfLeaf.Box × Int)}
    (hnode : BonfLeaf.nodeChk 64 48 pts m J 40 Glo chunks = true)
    (hchunks : ∀ c ∈ chunks, ∃ n data, BonfLeaf.chunkChk 64 48 pts m J c.1 n data c.2 = true)
    {Clo : Int} (hClo : (Clo : ℝ) / 2 ^ 40 ≤ capMeasure 5 ((m : ℝ) * Real.pi / J))
    {lh : Fin 3 → Fin 3 → Int}
    (hlh : ∀ a b, a ≤ b → 0 < cnt a → 0 < cnt b →
      lens 5 ((m : ℝ) * Real.pi / J) (Real.arccos (sepCos (B.toBlock.rho a) (B.toBlock.rho b))) ≤
        (lh a b : ℝ) / 2 ^ 40) :
    ∀ Ecode ∈ censusClass B.toBlock cnt,
      ((min (2 ^ 40) (Glo + lamInt types Btypes Clo lh) : Int) : ℝ) / 2 ^ 40 ≤
        G Ecode ((m : ℝ) * Real.pi / J) := by
  intro Ecode hE
  obtain ⟨hunit, τ, hcnt, hpair, -⟩ := hE
  set x := (m : ℝ) * Real.pi / J with hxdef
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ π / 2 := by
    rw [hxdef, div_le_iff₀ hJ']
    have : (2 * m : ℝ) ≤ J := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hxπ : x < π := by linarith [Real.pi_pos]
  have hxa : angR m J = x := by rw [angR, hxdef]; ring
  -- the leaf certificate
  obtain ⟨fs, hparse, hne, hleaf⟩ :=
    nodeChk_sound (by norm_num : 48 ≤ 64) (by norm_num : 40 ≤ 48) hJ (by omega) hnode hchunks
  rw [hxa] at hleaf
  -- the admission (same parse)
  obtain ⟨fs', hparse', hlenf, hpos, hadmit⟩ := admitChk_sound hB2 hB3 hadm
  rw [hparse] at hparse'
  obtain rfl := Option.some.inj hparse'
  -- the injection `σ` and the split `E = A ⊔ (E ∖ A)`
  have hcount : ∀ a, types.count a ≤ (Ecode.filter fun η => τ η = a).card := fun a => by
    rw [hcnt a, ← hsplit a, List.count_append]
    omega
  obtain ⟨l, hnd, hmap, hsub⟩ := exists_typed_list τ types Ecode hcount
  have hA : l.toFinset ⊆ Ecode := fun η hη => hsub η (List.mem_toFinset.1 hη)
  have hAt : l.toFinset.val.map τ = (types : Multiset (Fin 3)) := by
    rw [List.toFinset_val, hnd.dedup, Multiset.map_coe, hmap]
  have hBt := sdiff_labels hcnt hsplit hnd hmap hsub
  -- `lem:contraction-bound` (b)
  have hTC : TypedCode Ecode τ cnt fun a b => sepCos (B.toBlock.rho a) (B.toBlock.rho b) :=
    ⟨hunit, hcnt, hpair⟩
  have hlam := lam_floor_sound_present (q := fun a b => sepCos (B.toBlock.rho a) (B.toBlock.rho b))
    hTC (fun a b => by simp only [sepCos]; ring_nf) hx0 hx2 hClo hlh hA hAt hBt
  -- `thm:csikos-union`: the target's union is at most the union about `σ(F)`
  have hll : l.length = fs.length := by rw [hlenf, ← hmap, List.length_map]
  set n := fs.length with hn
  let v : Fin n → E 5 := fun i => ptVec (fs.getD i.val [])
  let f : Fin n → E 5 := fun i => ‖v i‖⁻¹ • v i
  let η : Fin n → E 5 := fun i => l[i.val]'(by rw [hll]; exact i.isLt)
  have hvpos : ∀ i, 0 < ‖v i‖ := fun i => hpos i.val i.isLt
  have hfn : ∀ i, ‖f i‖ = 1 := fun i => by
    simp only [f, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (hvpos i).ne'
  have hfinner : ∀ i j, ⟪f i, f j⟫ = ⟪v i, v j⟫ / (‖v i‖ * ‖v j‖) := fun i j => by
    simp only [f, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hηmem : ∀ i, η i ∈ Ecode := fun i => hsub _ (List.getElem_mem _)
  have hητ : ∀ i, τ (η i) = types.getD i.val 0 := fun i => by
    have hi : i.val < types.length := hlenf ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    simp only [η]
    rw [← List.getElem_map τ (h := by rw [List.length_map, hll]; exact i.isLt),
      List.getElem_of_eq hmap]
  have hηinj : Function.Injective η := fun i j hij => Fin.ext ((hnd.getElem_inj_iff).1 hij)
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    have key : ∀ a b : Fin n, a < b → f a = f b → False := fun a b hab he => by
      have h1 : ⟪f a, f b⟫ = 1 := by rw [he, real_inner_self_eq_norm_sq, hfn]; norm_num
      rw [hfinner] at h1
      have hlt := (hadmit a.val b.val hab b.isLt).2
      have hp := mul_pos (hvpos a) (hvpos b)
      rw [div_eq_one_iff_eq hp.ne'] at h1
      exact absurd h1 hlt.ne
    rcases lt_or_gt_of_ne hne' with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  have hle : ∀ i j, i < j → ⟪η i, η j⟫ ≤ ⟪f i, f j⟫ := fun i j hij => by
    have h1 := hpair (η i) (hηmem i) (η j) (hηmem j) (fun e => (ne_of_lt hij) (hηinj e))
    rw [hητ, hητ] at h1
    rw [hfinner, le_div_iff₀ (mul_pos (hvpos i) (hvpos j))]
    exact (mul_le_mul_of_nonneg_right h1 (mul_pos (hvpos i) (hvpos j)).le).trans
      (hadmit i.val j.val hij j.isLt).1
  have hn1 : 1 ≤ n := List.length_pos_iff.2 hne
  have hn7 : n ≤ 5 + 2 := by rw [hlenf]; exact hlen
  have hcs := Csikos.csikos_union_gram (by norm_num : 3 ≤ 5) hn1 hn7 η f
    (fun i => hunit _ (hηmem i)) hfn hηinj hfinj hle hx0 hx2
  have hT : G (targetFinset fs) x = (omega 5).real (⋃ i, cap (f i) x) := by
    rw [G_eq_measure_biUnion _ hxπ]
    congr 1
    ext u
    simp only [mem_iUnion, targetFinset, List.mem_toFinset, List.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hu⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
      refine ⟨⟨k, hk⟩, ?_⟩
      simp only [f, v]
      rw [cap_smul_of_pos (inv_pos.2 (hvpos ⟨k, hk⟩)), List.getD_eq_getElem _ _ hk]
      exact hu
    · rintro ⟨i, hu⟩
      simp only [f] at hu
      rw [cap_smul_of_pos (inv_pos.2 (hvpos i))] at hu
      refine ⟨v i, ⟨fs.getD i.val [], ?_, rfl⟩, hu⟩
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem _
  have hU : (⋃ i, cap (η i) x) = ⋃ ζ ∈ l.toFinset, cap ζ x := by
    ext u
    simp only [mem_iUnion, List.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨i, hu⟩
      exact ⟨η i, List.getElem_mem _, hu⟩
    · rintro ⟨ζ, hζ, hu⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hζ
      exact ⟨⟨k, by rw [← hll]; exact hk⟩, hu⟩
  rw [hU, ← hT] at hcs
  -- assemble
  have hmin : ((min (2 ^ 40) (Glo + lamInt types Btypes Clo lh) : Int) : ℝ) ≤
      ((Glo + lamInt types Btypes Clo lh : Int) : ℝ) := by exact_mod_cast min_le_right _ _
  calc ((min (2 ^ 40) (Glo + lamInt types Btypes Clo lh) : Int) : ℝ) / 2 ^ 40
      ≤ ((Glo + lamInt types Btypes Clo lh : Int) : ℝ) / 2 ^ 40 :=
        div_le_div_of_nonneg_right hmin (by positivity)
    _ = (Glo : ℝ) / 2 ^ 40 + (lamInt types Btypes Clo lh : ℝ) / 2 ^ 40 := by push_cast; ring
    _ ≤ G Ecode x := by linarith

end Sausage.Census
