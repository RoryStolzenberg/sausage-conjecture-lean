import SausageLean.Trk.Enclosure1
import SausageLean.Trk.Enclosure2
import SausageLean.Trk.Moments
import SausageLean.Trk.Grid

/-!
# Enclosure, part 3: the cell bound and the chunk sums (`lem:d5-cert`;
`Cert/TrkLeaf.lean` `setup`'s `qv`/`corrLo`/`corrHi`, `cellBound`, `chunkSum`, `chunkCheck`)

Setting: `setup 48 (vertsOf n) b route (Tv 48) = some S` with `n ∈ {4, 8, 16}`, a parameter
point `(ℓ, g)` of the box (`ℓ ≥ 1`, `g ∈ (0,1]⁶`), the box's `ℓ_lo := b.l.lo / 2⁴⁸ ≥ 1`
(`leafSane`), and `M' := Mfam ℓ g (capsR S.τs)` with `Mlo/2⁴⁸ ≤ M' ≤ Mhi/2⁴⁸` entrywise
(`mEncl_sound`, `setup_eq`; `S.Mlo`, `S.Mhi` are those lists mapped by `Int.toNat`, lossless as
`Mlo ≥ 0`).

Per cell `cell = [i₀, i₁, i₂, i₃]` (indices into `vertsOf n`; the dereferenced cell
`rc := cell.map (vertsOf n).getD · []` is in `kuhnCells n` by `derefCells_eq`) with
`cellBound … = some (cval, qa)`, `qa ≥ 2²⁴`:
* **`q`-range**: for `x ∈ cellSet n rc`, `bary x = Σ_k λ_k b_k/n` (`bary_mem_cellSet`). Lower:
  `qR M' (bary x) ≥ qR Mlo (bary x)` (`qR_mono_M`, `bary ≥ 0`) `= (Σ_k λ_k q_lo(b_k) − ½Σλλ q_lo(b_k − b_l))/n²`
  (`qR_combo` at the FIXED matrix `Mlo`; `q_lo(b) = dotN (coefN b) Mlo` exactly — the integer
  quadratic form, `coefN` being the coefficient vector of `bᵀMb` in `quad_coefs` order)
  `≥ (min_k q_lo(b_k) − (3/8)·max_{edges} eᵀMlo e)/n²` (`sum_offdiag_le`, `edge_mem_edgeTypes`:
  every edge is `±` an `edgeTypes` entry, and `eᵀMe` is even in `e`: `coefZ`) — the checker's
  `(vmn − corrLo)/n²` with `corrLo = ⌈3 eUp/8⌉`, `eUp = max_e dotZ (coefZ e) MloZ` — and ALSO
  `≥ qR Mlo (bmn/n)` (`qR_mono_β` with `Mlo ≥ 0`, `bmn` the coordinatewise min of the vertices,
  `bary x ≥ bmn/n` coordinatewise), the checker's `hl/n²`; `qa = ⌊max(…)/n²⌋`. Upper: mirror with
  `Mhi` (`wmx + corrHi`, `hh`; `corrHi = ⌈3·max(0, −min_e eᵀMhi e)/8⌉`), `qb = ⌈…/n²⌉`.
* **mean**: `E := (1/vol) ∫_cell qR M' (bary x)` lies in `[Ea, Eb]/2⁴⁸`: `integral_qR_cellSet` at
  `Mlo` and `Mhi` with `qR_mono_M` under the integral (`setIntegral_mono_on`), the exact mean
  `(Σ q(b_k) + q(Σ b_k))/(20 n²)` floored/ceiled (`EaB`, `EbB`), and the clamps `max … qaB`,
  `min … qbB` (the mean is between the min and the max: `integral_qR_cellSet_bounds`).
* **the cell value** (`hK` at `ℓ_lo`; `hK_mono_ell` lifts to `ℓ`): if `qb ≤ 1`: `cval/2⁴⁸ ≤
  chord(E)` where the chord of `h_{ℓ_lo}` over `[qa, qb]` is affine and `h ≥ chord` on `[qa, qb]`
  (`hK_concaveOn`), so `∫_cell h(q) ≥ ∫_cell chord(q) = vol · chord(E)`; the interval `lam`
  encloses `(E − qa)/(qb − qa)` (clipped to `[0,1]`, where the true value lies), `ha`, `hb`
  enclose `h(qa)`, `h(qb)` (`hFun_mem`); `den = 0` means `qa = qb` and `q ≡ qa`. If `qa ≥ 1`:
  `cval/2⁴⁸ ≤ h(Eb) ≤ h(E) ≤ (1/vol)∫ h(q)` (`hK_antitoneOn`, Jensen for `hK_convexOn` —
  `ConvexOn.map_integral_le`-style, or the supporting-line inequality `h(q) ≥ h(E) + h'(E)(q − E)`
  integrated; the tangent-line form avoids measure-theoretic Jensen: for `h(q) = N/q²` on `[1,∞)`
  use `1/q² ≥ 1/E² − 2(q − E)/E³`). Otherwise `cval/2⁴⁸ ≤ min(h(qa), h(qb)) ≤ h(q)` on `[qa, qb]`
  (`min_hK_le`). Every case gives `cval/2⁴⁸ · vol ≤ ∫_cell h_ℓ(qR M' (bary x))`,
  `vol = 1/(6n³)` (`volume_cellSet`).
* **chunks**: `chunkSum` folds `(Σ cval, min qa)` over the chunk's cells; `chunkCheck … Sb Qb = true`
  gives `Sb ≤ Σ cval` and `Qb ≤ min qa`, so `Sb/2⁴⁸ · vol ≤ Σ_{cells} ∫_cell …` and every cell's
  `qa ≥ Qb` (hence `≥ 2²⁴` from `leafSane`, which is what `hFun_mem` needs).

Lane `leantrk`, 2026-10-07. Helper: `leantrk-encl3`.
-/

open Sausage.Cert.Trk MeasureTheory

noncomputable section

namespace Sausage.Trk

/-- The real `M'` of a setup. -/
def MofS (ℓ : ℝ) (g : Fin 6 → ℝ) (S : Setup) : Fin 4 → Fin 4 → ℝ := Mfam ℓ g (capsR S.τs)

/-- The dereferenced cell. -/
def derefCell (n : ℕ) (cell : List ℕ) : List (List ℕ) := cell.map fun i => (vertsOf n).getD i []

theorem derefCell_mem {n : ℕ} (hn : n = 4 ∨ n = 8 ∨ n = 16) {cell : List ℕ}
    (hcell : cell ∈ cellsOf n) : derefCell n cell ∈ kuhnCells n := by
  rw [← derefCells_eq hn]
  exact List.mem_map_of_mem hcell

/-! ### Scalar primitives -/

private theorem aux_e3_ile {a b : ℤ} : Sausage.Cert.Trk.ile a b = true ↔ a ≤ b := by
  rw [ile_eq]; exact Sausage.Cert.ile_iff a b

private theorem aux_e3_imax (a b : ℤ) : Sausage.Cert.Trk.imax a b = max a b := by
  rw [imax_eq]; exact Sausage.Cert.imax_eq a b

private theorem aux_e3_imin (a b : ℤ) : Sausage.Cert.Trk.imin a b = min a b := by
  rw [imin_eq]; exact Sausage.Cert.imin_eq a b

private theorem aux_e3_isub (a b : ℤ) : Sausage.Cert.Trk.isub a b = a - b := by
  rw [isub_eq]; exact Sausage.Cert.isub_eq a b

private theorem aux_e3_twoPow (p : ℕ) : ((Sausage.Cert.Trk.twoPow p : ℤ) : ℝ) = 2 ^ p := by
  rw [twoPow_eq]; exact Sausage.Cert.twoPow_cast p

private theorem aux_e3_le_cdiv (a d : ℤ) (hd : 0 < d) :
    (a : ℝ) / d ≤ ((Sausage.Cert.Trk.cdiv a d : ℤ) : ℝ) := by
  rw [cdiv_eq]; exact Sausage.Cert.le_cdiv hd

private theorem aux_e3_mem_iff {I : DI} {x : ℝ} :
    DI.Mem 48 I x ↔ (I.lo : ℝ) / 2 ^ 48 ≤ x ∧ x ≤ (I.hi : ℝ) / 2 ^ 48 := Iff.rfl

private theorem aux_e3_thin_mem (q : ℤ) : DI.Mem 48 (thin q) ((q : ℝ) / 2 ^ 48) :=
  ⟨le_rfl, le_rfl⟩

/-- `Int` floor division of naturals, as a real lower bound. -/
private theorem aux_e3_ediv_le (a m : ℕ) (hm : 0 < m) :
    ((((a : ℤ) / (m : ℤ) : ℤ)) : ℝ) ≤ (a : ℝ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  have := Int.ediv_mul_le (a : ℤ) (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne')
  exact_mod_cast this

/-- `Int` ceiling division `(a + m − 1)/m` of naturals, as a real upper bound. -/
private theorem aux_e3_le_cdivN (a m : ℕ) (hm : 0 < m) :
    (a : ℝ) / m ≤ (((((a : ℤ) + (m : ℤ) - 1) / (m : ℤ) : ℤ)) : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  have h := Int.lt_ediv_add_one_mul_self ((a : ℤ) + m - 1) (show (0 : ℤ) < m by exact_mod_cast hm)
  have hZ : (a : ℤ) ≤ ((a : ℤ) + m - 1) / m * m := by nlinarith
  exact_mod_cast hZ

/-! ### Quadratic forms -/

private theorem aux_e3_dotN {M : List ℕ} (hM : M.length = 10) (bv : List ℕ) :
    ((dotN (coefN bv) M : ℕ) : ℝ) =
      qR (fun i j => ((M.getD (midx i j) 0 : ℕ) : ℝ)) (fun i => ((bv.getD i 0 : ℕ) : ℝ)) := by
  match M, hM with
  | [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9], _ =>
    simp [dotN, coefN, qR, midx, pidxF, Fin.sum_univ_four]
    ring

private theorem aux_e3_dotZ {M : List ℤ} (hM : M.length = 10) (e : List ℤ) :
    ((dotZ (coefZ e) M : ℤ) : ℝ) =
      qR (fun i j => ((M.getD (midx i j) 0 : ℤ) : ℝ)) (fun i => ((e.getD i 0 : ℤ) : ℝ)) := by
  match M, hM with
  | [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9], _ =>
    simp [dotZ, coefZ, qR, midx, pidxF, Fin.sum_univ_four]
    ring

private theorem aux_e3_midx_symm (i j : Fin 4) : midx i j = midx j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem aux_e3_qR_div (A : Fin 4 → Fin 4 → ℝ) (c : ℝ) (β : Fin 4 → ℝ) :
    qR (fun i j => A i j / c) β = qR A β / c := by
  simp only [qR, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem aux_e3_qR_scale (A : Fin 4 → Fin 4 → ℝ) (c : ℝ) (v : Fin 4 → ℝ) :
    qR A (fun i => v i / c) = qR A v / c ^ 2 := by
  simp only [qR, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem aux_e3_qR_neg (A : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    qR A (fun i => - v i) = qR A v := by
  simp only [qR]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem aux_e3_qR_zero (A : Fin 4 → Fin 4 → ℝ) : qR A (fun _ => 0) = 0 := by
  simp [qR]

/-! ### Length-4 vertex vectors -/

private theorem aux_e3_vadd_getD {a b : List ℕ} (ha : a.length = 4) (hb : b.length = 4) (i : ℕ) :
    (vadd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := List.length_eq_four.1 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := List.length_eq_four.1 hb
  rcases i with _ | _ | _ | _ | i <;> simp [vadd]

private theorem aux_e3_vmin_getD {a b : List ℕ} (ha : a.length = 4) (hb : b.length = 4) (i : ℕ) :
    (vmin a b).getD i 0 = min (a.getD i 0) (b.getD i 0) := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := List.length_eq_four.1 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := List.length_eq_four.1 hb
  rcases i with _ | _ | _ | _ | i <;> simp [vmin, Nat.min_def]

private theorem aux_e3_vmax_getD {a b : List ℕ} (ha : a.length = 4) (hb : b.length = 4) (i : ℕ) :
    (vmax a b).getD i 0 = max (a.getD i 0) (b.getD i 0) := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := List.length_eq_four.1 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := List.length_eq_four.1 hb
  rcases i with _ | _ | _ | _ | i <;> simp [vmax, Nat.max_def]

private theorem aux_e3_vadd_length {a b : List ℕ} (ha : a.length = 4) (hb : b.length = 4) :
    (vadd a b).length = 4 := by simp [vadd, ha, hb]

private theorem aux_e3_vmin_length {a b : List ℕ} (ha : a.length = 4) (hb : b.length = 4) :
    (vmin a b).length = 4 := by simp [vmin, ha, hb]

private theorem aux_e3_vmax_length {a b : List ℕ} (ha : a.length = 4) (hb : b.length = 4) :
    (vmax a b).length = 4 := by simp [vmax, ha, hb]

/-! ### The vertex-interpolation bounds (real) -/

private theorem aux_e3_combo_lower {A : Fin 4 → Fin 4 → ℝ} (hA : ∀ i j, A i j = A j i)
    {lam : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) (w : Fin 4 → Fin 4 → ℝ)
    {m U : ℝ} (hU : 0 ≤ U) (hv : ∀ k, m ≤ qR A (w k)) (he : ∀ k l, qR A (w k - w l) ≤ U) :
    m - 3 / 8 * U ≤ qR A (∑ i, lam i • w i) := by
  rw [qR_combo hA h1]
  have hS : m ≤ ∑ i, lam i * qR A (w i) := by
    calc m = ∑ i, lam i * m := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (h0 i)
  have hT : ∑ i, ∑ j, lam i * lam j * qR A (w i - w j) ≤ 3 / 4 * U := by
    calc _ ≤ ∑ i, ∑ j, (if i = j then 0 else lam i * lam j) * U := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with hij
          · subst hij; simp [qR]
          · exact mul_le_mul_of_nonneg_left (he i j) (mul_nonneg (h0 i) (h0 j))
      _ = (∑ i, ∑ j, (if i = j then 0 else lam i * lam j)) * U := by simp only [Finset.sum_mul]
      _ ≤ 3 / 4 * U := mul_le_mul_of_nonneg_right (sum_offdiag_le h0 h1) hU
  linarith

private theorem aux_e3_combo_upper {A : Fin 4 → Fin 4 → ℝ} (hA : ∀ i j, A i j = A j i)
    {lam : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) (w : Fin 4 → Fin 4 → ℝ)
    {m D : ℝ} (hD : D ≤ 0) (hv : ∀ k, qR A (w k) ≤ m) (he : ∀ k l, D ≤ qR A (w k - w l)) :
    qR A (∑ i, lam i • w i) ≤ m + 3 / 8 * (-D) := by
  rw [qR_combo hA h1]
  have hS : ∑ i, lam i * qR A (w i) ≤ m := by
    calc _ ≤ ∑ i, lam i * m := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (h0 i)
      _ = m := by rw [← Finset.sum_mul, h1, one_mul]
  have hT : 3 / 4 * D ≤ ∑ i, ∑ j, lam i * lam j * qR A (w i - w j) := by
    calc 3 / 4 * D ≤ (∑ i, ∑ j, (if i = j then 0 else lam i * lam j)) * D :=
          mul_le_mul_of_nonpos_right (sum_offdiag_le h0 h1) hD
      _ = ∑ i, ∑ j, (if i = j then 0 else lam i * lam j) * D := by simp only [Finset.sum_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs with hij
          · subst hij; simp [qR]
          · exact mul_le_mul_of_nonneg_left (he i j) (mul_nonneg (h0 i) (h0 j))
  linarith

private theorem aux_e3_comb_apply {lam : Fin 4 → ℝ} (w : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    (∑ k, lam k • w k) i = ∑ k, lam k * w k i := by
  simp [Finset.sum_apply]

private theorem aux_e3_comb_ge {lam : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1)
    (w : Fin 4 → Fin 4 → ℝ) {c : ℝ} {i : Fin 4} (hc : ∀ k, c ≤ w k i) :
    c ≤ (∑ k, lam k • w k) i := by
  rw [aux_e3_comb_apply]
  calc c = ∑ k, lam k * c := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k) (h0 k)

private theorem aux_e3_comb_le {lam : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1)
    (w : Fin 4 → Fin 4 → ℝ) {c : ℝ} {i : Fin 4} (hc : ∀ k, w k i ≤ c) :
    (∑ k, lam k • w k) i ≤ c := by
  rw [aux_e3_comb_apply]
  calc _ ≤ ∑ k, lam k * c := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hc k) (h0 k)
    _ = c := by rw [← Finset.sum_mul, h1, one_mul]

/-! ### The edge folds -/

private theorem aux_e3_foldl_max (f : List ℤ → ℤ) : ∀ (l : List (List ℤ)) (m : ℤ),
    m ≤ l.foldl (fun m e => Sausage.Cert.Trk.imax m (f e)) m ∧
      ∀ e ∈ l, f e ≤ l.foldl (fun m e => Sausage.Cert.Trk.imax m (f e)) m
  | [], m => ⟨le_rfl, by simp⟩
  | e :: l, m => by
    obtain ⟨h1, h2⟩ := aux_e3_foldl_max f l (Sausage.Cert.Trk.imax m (f e))
    simp only [aux_e3_imax] at h1 h2
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, aux_e3_imax]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

private theorem aux_e3_foldl_min (f : List ℤ → ℤ) : ∀ (l : List (List ℤ)) (m : ℤ),
    l.foldl (fun m e => Sausage.Cert.Trk.imin m (f e)) m ≤ m ∧
      ∀ e ∈ l, l.foldl (fun m e => Sausage.Cert.Trk.imin m (f e)) m ≤ f e
  | [], m => ⟨le_rfl, by simp⟩
  | e :: l, m => by
    obtain ⟨h1, h2⟩ := aux_e3_foldl_min f l (Sausage.Cert.Trk.imin m (f e))
    simp only [aux_e3_imin] at h1 h2
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, aux_e3_imin]
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _), h2⟩

/-! ### `setup` unfolded -/

private theorem aux_e3_setup {verts : List (List ℕ)} {b : Box} {route : Bool} {T : DI} {S : Setup}
    (hS : setup 48 verts b route T = some S) :
    ∃ ts MloZ MhiZ, radii 48 b (DI.mul 48 b.l b.l) = some ts ∧
      MloZ = (mEncl 48 b (DI.mul 48 b.l b.l) ts (caps 48 route ts)).1 ∧
      MhiZ = (mEncl 48 b (DI.mul 48 b.l b.l) ts (caps 48 route ts)).2.1 ∧
      S.τs = caps 48 route ts ∧ S.Mlo = MloZ.map Int.toNat ∧ S.Mhi = MhiZ.map Int.toNat ∧
      S.c = mkHC 48 b.l.lo T ∧
      S.qv = verts.map (fun bv => (dotN (coefN bv) S.Mlo, dotN (coefN bv) S.Mhi)) ∧
      S.corrLo = (cdiv (3 * edgeTypes.foldl (fun m e => imax m (dotZ (coefZ e) MloZ)) 0) 8).toNat ∧
      S.corrHi =
        (cdiv (3 * isub 0 (edgeTypes.foldl (fun m e => imin m (dotZ (coefZ e) MhiZ)) 0)) 8).toNat := by
  unfold setup at hS
  simp only [Option.map_eq_some_iff] at hS
  obtain ⟨ts, h, rfl⟩ := hS
  exact ⟨ts, _, _, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem aux_e3_min4 (a b c d : ℕ) :
    min (min a b) (min c d) ≤ a ∧ min (min a b) (min c d) ≤ b ∧
      min (min a b) (min c d) ≤ c ∧ min (min a b) (min c d) ≤ d := by omega

private theorem aux_e3_max4 (a b c d : ℕ) :
    a ≤ max (max a b) (max c d) ∧ b ≤ max (max a b) (max c d) ∧
      c ≤ max (max a b) (max c d) ∧ d ≤ max (max a b) (max c d) := by omega

private theorem aux_e3_div20 (s : ℕ) : s ≤ 20 * ((s + 19) / 20) := by omega

/-! ### The value of a cell: chord, tangent, or the minimum -/

/-- The three cell-value arguments, on any compact measurable set `C` of volume `v`, for a
continuous `q` with values in `[a, b]`, `a > 0`, against `h_{ℓ₀}`, `ℓ₀ ≥ 1`: (chord) `b ≤ 1` and `c`
below the chord of `h` over `[a, b]` at the mean `E`; (tangent) `a ≥ 1` and `c ≤ h(E)`; (min)
`c ≤ min (h a) (h b)`. Each gives `c · v ≤ ∫_C h(q)`. -/
private theorem aux_e3_value {C : Set (Fin 3 → ℝ)} (hCc : IsCompact C) (hCm : MeasurableSet C)
    {v : ℝ} (hv : 0 < v) (hvol : volume.real C = v) {q : (Fin 3 → ℝ) → ℝ} (hq : Continuous q)
    {ℓ₀ : ℝ} (hℓ₀ : 1 ≤ ℓ₀) {a b : ℝ} (ha : 0 < a) (hab : ∀ x ∈ C, a ≤ q x ∧ q x ≤ b) {c : ℝ}
    (hc : (b ≤ 1 ∧ a < b ∧
            c ≤ hK ℓ₀ a + ((∫ x in C, q x) / v - a) / (b - a) * (hK ℓ₀ b - hK ℓ₀ a)) ∨
          (1 ≤ a ∧ c ≤ hK ℓ₀ ((∫ x in C, q x) / v)) ∨
          c ≤ min (hK ℓ₀ a) (hK ℓ₀ b)) :
    c * v ≤ ∫ x in C, hK ℓ₀ (q x) := by
  have hℓ0 : 0 < ℓ₀ := by linarith
  have hconst : ∀ c : ℝ, ∫ _ in C, c = c * v := fun c => by
    rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
  have hIc : ∀ c : ℝ, IntegrableOn (fun _ : Fin 3 → ℝ => c) C :=
    fun c => continuous_const.continuousOn.integrableOn_compact hCc
  have hIq : IntegrableOn q C := hq.continuousOn.integrableOn_compact hCc
  have hcont : ContinuousOn (fun x => hK ℓ₀ (q x)) C :=
    (continuousOn_hK hℓ0).comp hq.continuousOn fun x hx =>
      show 0 < q x from ha.trans_le (hab x hx).1
  have hIh : IntegrableOn (fun x => hK ℓ₀ (q x)) C := hcont.integrableOn_compact hCc
  have hpt : ∀ {f : (Fin 3 → ℝ) → ℝ}, IntegrableOn f C → (∀ x ∈ C, f x ≤ hK ℓ₀ (q x)) →
      ∫ x in C, f x ≤ ∫ x in C, hK ℓ₀ (q x) := fun hf h => setIntegral_mono_on hf hIh hCm h
  set E := (∫ x in C, q x) / v with hE
  have hIqE : ∫ x in C, q x = E * v := by rw [hE]; field_simp
  rcases hc with ⟨hb1, hab', hc⟩ | ⟨ha1, hc⟩ | hc
  · -- the chord of the concave `h` over `[a, b] ⊆ (0, 1]`
    set s := (hK ℓ₀ b - hK ℓ₀ a) / (b - a) with hs
    have hba : 0 < b - a := by linarith
    have hchord : ∀ x ∈ C, hK ℓ₀ a + (q x - a) * s ≤ hK ℓ₀ (q x) := by
      intro x hx
      obtain ⟨h1, h2⟩ := hab x hx
      set t := (q x - a) / (b - a) with ht
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hba.le
      have ht1 : t ≤ 1 := (div_le_one hba).2 (by linarith)
      have hconc := (hK_concaveOn hℓ0).2 (show a ∈ Set.Ioc (0 : ℝ) 1 from ⟨ha, by linarith⟩)
        (show b ∈ Set.Ioc (0 : ℝ) 1 from ⟨by linarith, hb1⟩) (show 0 ≤ 1 - t by linarith) ht0
        (by ring)
      have hqx : (1 - t) • a + t • b = q x := by
        simp only [smul_eq_mul, ht]; field_simp; ring
      rw [hqx] at hconc
      simp only [smul_eq_mul] at hconc
      have : hK ℓ₀ a + (q x - a) * s = (1 - t) * hK ℓ₀ a + t * hK ℓ₀ b := by
        simp only [hs, ht]; field_simp; ring
      linarith
    have hI1 : IntegrableOn (fun x => q x - a) C := Integrable.sub hIq (hIc a)
    have hI2 : IntegrableOn (fun x => (q x - a) * s) C := Integrable.mul_const hI1 s
    have hIaff : IntegrableOn (fun x => hK ℓ₀ a + (q x - a) * s) C := Integrable.add (hIc _) hI2
    calc c * v ≤ (hK ℓ₀ a + (E - a) * s) * v := by
          apply mul_le_mul_of_nonneg_right _ hv.le
          calc c ≤ _ := hc
            _ = _ := by simp only [hs]; ring
      _ = ∫ x in C, (hK ℓ₀ a + (q x - a) * s) := by
          rw [integral_add (hIc _) hI2, integral_mul_const, integral_sub hIq (hIc a), hconst,
            hconst, hIqE]; ring
      _ ≤ _ := hpt hIaff hchord
  · -- the tangent of the convex `h = N/q²` at the mean `E ≥ 1`
    have hEa : a ≤ E := by
      have : a * v ≤ ∫ x in C, q x := by
        rw [← hconst a]; exact setIntegral_mono_on (hIc a) hIq hCm fun x hx => (hab x hx).1
      rw [hIqE] at this; exact le_of_mul_le_mul_right this hv
    have hE1 : 1 ≤ E := ha1.trans hEa
    have hE0 : 0 < E := by linarith
    set N := Nprofile 5 ℓ₀ 1 with hNdef
    have hN : 0 ≤ N := (Nprofile_five_one_pos hℓ₀).le
    have htan : ∀ x ∈ C, N / E ^ 2 - 2 * N / E ^ 3 * (q x - E) ≤ hK ℓ₀ (q x) := by
      intro x hx
      have h1 : 1 ≤ q x := ha1.trans (hab x hx).1
      have hq0 : 0 < q x := by linarith
      rw [hK_eq_of_one_le h1]
      have key : N / q x ^ 2 - (N / E ^ 2 - 2 * N / E ^ 3 * (q x - E)) =
          N * (q x - E) ^ 2 * (2 * q x + E) / (q x ^ 2 * E ^ 3) := by
        field_simp; ring
      have : 0 ≤ N * (q x - E) ^ 2 * (2 * q x + E) / (q x ^ 2 * E ^ 3) :=
        div_nonneg (mul_nonneg (mul_nonneg hN (sq_nonneg _)) (by linarith)) (by positivity)
      linarith
    have hI1 : IntegrableOn (fun x => q x - E) C := Integrable.sub hIq (hIc E)
    have hI2 : IntegrableOn (fun x => 2 * N / E ^ 3 * (q x - E)) C := Integrable.const_mul hI1 _
    have hIaff : IntegrableOn (fun x => N / E ^ 2 - 2 * N / E ^ 3 * (q x - E)) C :=
      Integrable.sub (hIc _) hI2
    calc c * v ≤ hK ℓ₀ E * v := mul_le_mul_of_nonneg_right hc hv.le
      _ = ∫ x in C, (N / E ^ 2 - 2 * N / E ^ 3 * (q x - E)) := by
          rw [integral_sub (hIc _) hI2, integral_const_mul, integral_sub hIq (hIc E), hconst,
            hconst, hIqE,
            hK_eq_of_one_le hE1]
          ring
      _ ≤ _ := hpt hIaff htan
  · -- unimodality
    calc c * v = ∫ _ in C, c := (hconst c).symm
      _ ≤ _ := hpt (hIc c) fun x hx => hc.trans (min_hK_le hℓ₀ ha (hab x hx).1 (hab x hx).2)

/-! ### Cell facts -/

private theorem aux_e3_continuous_qR (M : Fin 4 → Fin 4 → ℝ) :
    Continuous fun x : Fin 3 → ℝ => qR M (bary x) := by
  have hb : ∀ i, Continuous fun x : Fin 3 → ℝ => bary x i := by
    intro i
    fin_cases i
    · exact continuous_const.sub (continuous_apply 0)
    · exact (continuous_apply 0).sub (continuous_apply 1)
    · exact (continuous_apply 1).sub (continuous_apply 2)
    · exact continuous_apply 2
  unfold qR
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hb i).mul (hb j)).mul continuous_const

/-- The exact cell mean of a quadratic form, at the four explicit vertices. -/
private theorem aux_e3_mean {n : ℕ} (hn : 0 < n) {b0 b1 b2 b3 : List ℕ}
    (h : [b0, b1, b2, b3] ∈ kuhnCells n) (A : Fin 4 → Fin 4 → ℝ) :
    ∫ x in cellSet n [b0, b1, b2, b3], qR A (bary x) =
      (1 / (6 * (n : ℝ) ^ 3)) *
        ((qR A (fun i => ((b0.getD i 0 : ℕ) : ℝ) / n) +
          qR A (fun i => ((b1.getD i 0 : ℕ) : ℝ) / n) +
          qR A (fun i => ((b2.getD i 0 : ℕ) : ℝ) / n) +
          qR A (fun i => ((b3.getD i 0 : ℕ) : ℝ) / n) +
          qR A (fun i =>
            ((b0.getD i 0 + b1.getD i 0 + b2.getD i 0 + b3.getD i 0 : ℕ) : ℝ) / n)) / 20) := by
  obtain ⟨-, hsh⟩ := mem_kuhnCells_shape h
  have e0 := bary_xOf hn (hsh b0 (by simp)).1 (hsh b0 (by simp)).2
  have e1 := bary_xOf hn (hsh b1 (by simp)).1 (hsh b1 (by simp)).2
  have e2 := bary_xOf hn (hsh b2 (by simp)).1 (hsh b2 (by simp)).2
  have e3 := bary_xOf hn (hsh b3 (by simp)).1 (hsh b3 (by simp)).2
  rw [integral_qR_cellSet hn h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e0, e1, e2, e3, add_zero]
  congr 3
  · ring
  · congr 1; funext i; simp only [Pi.add_apply]; push_cast; ring

private theorem aux_e3_clip {I : DI} {x : ℝ} (hx : DI.Mem 48 I x) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    DI.Mem 48 ⟨imax 0 I.lo, imin (twoPow 48) I.hi⟩ x := by
  rw [aux_e3_mem_iff] at hx ⊢
  have h48 : (0 : ℝ) < 2 ^ 48 := by positivity
  simp only [aux_e3_imax, aux_e3_imin, Int.cast_max, Int.cast_min, aux_e3_twoPow, Int.cast_zero]
  constructor
  · rw [← max_div_div_right h48.le, zero_div]; exact max_le h0 hx.1
  · rw [← min_div_div_right h48.le, div_self h48.ne']; exact le_min h1 hx.2

/-! ### Glue -/

private theorem aux_e3_getD_map {α β : Type*} {l : List α} {f : α → β} {i : ℕ} {d : α} {e : β}
    (h : l.getD i d ≠ d) : (l.map f).getD i e = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
  cases h' : l[i]? with
  | none => simp [h'] at h
  | some x => simp

private theorem aux_e3_getD_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (k : ℕ) : 0 ≤ l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h' : l[k]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? h')

private theorem aux_e3_toNat_cast {l : List ℤ} {k : ℕ} (h : 0 ≤ l.getD k 0) :
    (((l.map Int.toNat).getD k 0 : ℕ) : ℝ) = ((l.getD k 0 : ℤ) : ℝ) := by
  have := List.getD_map l 0 (n := k) Int.toNat
  simp only [Int.toNat_zero] at this
  rw [this]
  exact_mod_cast Int.toNat_of_nonneg h

/-- **The cell bound is sound.** -/
theorem cellBound_sound {n : ℕ} (hn : n = 4 ∨ n = 8 ∨ n = 16) {b : Box} {route : Bool}
    {S : Setup} (hS : setup 48 (vertsOf n) b route (Tv 48) = some S) (hlo : twoPow 48 ≤ b.l.lo)
    {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) (hℓ : 1 ≤ ℓ) (hg : ∀ k, 0 < g k ∧ g k ≤ 1)
    {cell : List ℕ} (hcell : cell ∈ cellsOf n) {cval qa : Int}
    (hcb : cellBound 48 n S.c (vertsOf n) S.Mlo S.Mhi S.qv S.corrLo S.corrHi cell = some (cval, qa))
    (hqa : twoPow 24 ≤ qa) :
    (∀ x ∈ cellSet n (derefCell n cell), (qa : ℝ) / 2 ^ 48 ≤ qR (MofS ℓ g S) (bary x)) ∧
    (cval : ℝ) / 2 ^ 48 * (1 / (6 * (n : ℝ) ^ 3)) ≤
      ∫ x in cellSet n (derefCell n cell), hK ℓ (qR (MofS ℓ g S) (bary x)) := by
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl <;> norm_num
  have hrc := derefCell_mem hn hcell
  obtain ⟨hlen, hshape⟩ := mem_kuhnCells_shape hrc
  have hcl : cell.length = 4 := by simpa [derefCell] using hlen
  obtain ⟨i0, i1, i2, i3, rfl⟩ := List.length_eq_four.1 hcl
  have hrc_eq : derefCell n [i0, i1, i2, i3] = [(vertsOf n).getD i0 [], (vertsOf n).getD i1 [],
      (vertsOf n).getD i2 [], (vertsOf n).getD i3 []] := rfl
  rw [hrc_eq] at hrc hshape ⊢
  have hs0 := hshape ((vertsOf n).getD i0 []) (by simp)
  have hs1 := hshape ((vertsOf n).getD i1 []) (by simp)
  have hs2 := hshape ((vertsOf n).getD i2 []) (by simp)
  have hs3 := hshape ((vertsOf n).getD i3 []) (by simp)
  obtain ⟨ts, MloZ, MhiZ, hts, hMloZ, hMhiZ, hτ, hMlo, hMhi, hc, hqv, hcorrLo, hcorrHi⟩ :=
    aux_e3_setup hS
  have hne : ∀ bv : List ℕ, bv.length = 4 → bv ≠ [] := fun bv h h' => by simp [h'] at h
  have hq : ∀ i, (vertsOf n).getD i [] ≠ [] → S.qv.getD i (0, 0) =
      (dotN (coefN ((vertsOf n).getD i [])) S.Mlo, dotN (coefN ((vertsOf n).getD i [])) S.Mhi) :=
    fun i h => by rw [hqv]; exact aux_e3_getD_map h
  have hq0 := hq i0 (hne _ hs0.1)
  have hq1 := hq i1 (hne _ hs1.1)
  have hq2 := hq i2 (hne _ hs2.1)
  have hq3 := hq i3 (hne _ hs3.1)
  simp only [cellBound, List.getD_cons_zero, List.getD_cons_succ, hq0, hq1, hq2, hq3] at hcb
  set b0 := (vertsOf n).getD i0 [] with hb0
  set b1 := (vertsOf n).getD i1 [] with hb1
  set b2 := (vertsOf n).getD i2 [] with hb2
  set b3 := (vertsOf n).getD i3 [] with hb3
  set ql0 := dotN (coefN b0) S.Mlo with hql0
  set ql1 := dotN (coefN b1) S.Mlo with hql1
  set ql2 := dotN (coefN b2) S.Mlo with hql2
  set ql3 := dotN (coefN b3) S.Mlo with hql3
  set qh0 := dotN (coefN b0) S.Mhi with hqh0
  set qh1 := dotN (coefN b1) S.Mhi with hqh1
  set qh2 := dotN (coefN b2) S.Mhi with hqh2
  set qh3 := dotN (coefN b3) S.Mhi with hqh3
  set vmn := Nat.min (Nat.min ql0 ql1) (Nat.min ql2 ql3) with hvmn
  set wmx := Nat.max (Nat.max qh0 qh1) (Nat.max qh2 qh3) with hwmx
  set bsum := vadd (vadd b0 b1) (vadd b2 b3) with hbsum
  set bmn := vmin (vmin b0 b1) (vmin b2 b3) with hbmn
  set bmx := vmax (vmax b0 b1) (vmax b2 b3) with hbmx
  set sl := dotN (coefN bsum) S.Mlo with hsl
  set sh := dotN (coefN bsum) S.Mhi with hsh
  set hl := dotN (coefN bmn) S.Mlo with hhl
  set hh := dotN (coefN bmx) S.Mhi with hhh
  set n2 := n * n with hn2
  set qaB := Nat.max (vmn - S.corrLo) hl with hqaB
  set qbB := Nat.min (wmx + S.corrHi) hh with hqbB
  set EaB := Nat.max ((ql0 + ql1 + ql2 + ql3 + sl) / 20) qaB with hEaB
  set EbB := Nat.min ((qh0 + qh1 + qh2 + qh3 + sh + 19) / 20) qbB with hEbB
  set qa' : ℤ := (qaB : ℤ) / (n2 : ℤ) with hqa'
  set qb' : ℤ := ((qbB : ℤ) + (n2 : ℤ) - 1) / (n2 : ℤ) with hqb'
  set Ea' : ℤ := (EaB : ℤ) / (n2 : ℤ) with hEa'
  set Eb' : ℤ := ((EbB : ℤ) + (n2 : ℤ) - 1) / (n2 : ℤ) with hEb'
  clear_value b0 b1 b2 b3 ql0 ql1 ql2 ql3 qh0 qh1 qh2 qh3 vmn wmx bsum bmn bmx sl sh hl hh n2
    qaB qbB EaB EbB qa' qb' Ea' Eb'
  by_cases h0 : ile qa' 0 = true
  · simp only [h0, ↓reduceIte] at hcb; exact absurd hcb (by simp)
  simp only [Bool.not_eq_true] at h0
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcb
  simp only [Option.some.injEq, Prod.mk.injEq] at hcb
  obtain ⟨hcv, hqaq⟩ := hcb
  subst hqaq
  have hmin : ∀ a b : ℕ, Nat.min a b = min a b := fun _ _ => rfl
  have hmax : ∀ a b : ℕ, Nat.max a b = max a b := fun _ _ => rfl
  rw [hmin, hmin, hmin] at hvmn
  rw [hmax, hmax, hmax] at hwmx
  rw [hmax] at hqaB hEaB
  rw [hmin] at hqbB hEbB
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn2R : (n2 : ℝ) = (n : ℝ) ^ 2 := by rw [hn2]; push_cast; ring
  have hn2pos : 0 < n2 := by rw [hn2]; positivity
  have h48 : (0 : ℝ) < 2 ^ 48 := by positivity
  -- the matrices
  have hme := mEncl_sound (route := route) hts hmem hℓ hg
  simp only [← hMloZ, ← hMhiZ] at hme
  obtain ⟨hlenlo, hlenhi, hnonneg, hencl⟩ := hme
  have hMofS : MofS ℓ g S = Mfam ℓ g (capsR (caps 48 route ts)) := by simp only [MofS, hτ]
  set A : Fin 4 → Fin 4 → ℝ := fun i j => ((S.Mlo.getD (midx i j) 0 : ℕ) : ℝ) with hA
  set B : Fin 4 → Fin 4 → ℝ := fun i j => ((S.Mhi.getD (midx i j) 0 : ℕ) : ℝ) with hB
  have hloZ0 : ∀ k, 0 ≤ MloZ.getD k 0 := aux_e3_getD_nonneg hnonneg
  have hAZ : ∀ i j, A i j = ((MloZ.getD (midx i j) 0 : ℤ) : ℝ) := fun i j => by
    simp only [hA, hMlo]; exact aux_e3_toNat_cast (hloZ0 _)
  have hhiZ0 : ∀ i j, 0 ≤ MhiZ.getD (midx i j) 0 := fun i j => by
    have h3 : ((MloZ.getD (midx i j) 0 : ℤ) : ℝ) ≤ (MhiZ.getD (midx i j) 0 : ℝ) := by
      have := (hencl i j).1.trans (hencl i j).2
      rwa [div_le_div_iff_of_pos_right h48] at this
    have h4 : (0 : ℝ) ≤ (MloZ.getD (midx i j) 0 : ℝ) := by exact_mod_cast hloZ0 _
    exact_mod_cast h4.trans h3
  have hBZ : ∀ i j, B i j = ((MhiZ.getD (midx i j) 0 : ℤ) : ℝ) := fun i j => by
    simp only [hB, hMhi]; exact aux_e3_toNat_cast (hhiZ0 i j)
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => Nat.cast_nonneg _
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j => Nat.cast_nonneg _
  have hAs : ∀ i j, A i j = A j i := fun i j => by simp only [hA, aux_e3_midx_symm i j]
  have hBs : ∀ i j, B i j = B j i := fun i j => by simp only [hB, aux_e3_midx_symm i j]
  have hAM : ∀ i j, A i j / 2 ^ 48 ≤ MofS ℓ g S i j := fun i j => by
    rw [hAZ, hMofS]; exact (hencl i j).1
  have hMB : ∀ i j, MofS ℓ g S i j ≤ B i j / 2 ^ 48 := fun i j => by
    rw [hBZ, hMofS]; exact (hencl i j).2
  have hdN : ∀ bv, ((dotN (coefN bv) S.Mlo : ℕ) : ℝ) = qR A (fun i => ((bv.getD i 0 : ℕ) : ℝ)) :=
    fun bv => aux_e3_dotN (by rw [hMlo, List.length_map, hlenlo]) bv
  have hdNh : ∀ bv, ((dotN (coefN bv) S.Mhi : ℕ) : ℝ) = qR B (fun i => ((bv.getD i 0 : ℕ) : ℝ)) :=
    fun bv => aux_e3_dotN (by rw [hMhi, List.length_map, hlenhi]) bv
  have hlowM : ∀ β : Fin 4 → ℝ, (∀ i, 0 ≤ β i) → qR A β / 2 ^ 48 ≤ qR (MofS ℓ g S) β :=
    fun β hβ => by rw [← aux_e3_qR_div]; exact qR_mono_M hAM hβ
  have hhighM : ∀ β : Fin 4 → ℝ, (∀ i, 0 ≤ β i) → qR (MofS ℓ g S) β ≤ qR B β / 2 ^ 48 :=
    fun β hβ => by rw [← aux_e3_qR_div]; exact qR_mono_M hMB hβ
  -- the edge corrections
  set eUp := List.foldl (fun m e => imax m (dotZ (coefZ e) MloZ)) 0 edgeTypes with heUp
  set eDn := List.foldl (fun m e => imin m (dotZ (coefZ e) MhiZ)) 0 edgeTypes with heDn
  obtain ⟨heUp0, heUpe⟩ := aux_e3_foldl_max (fun e => dotZ (coefZ e) MloZ) edgeTypes 0
  obtain ⟨heDn0, heDne⟩ := aux_e3_foldl_min (fun e => dotZ (coefZ e) MhiZ) edgeTypes 0
  have hcLo : 3 * (eUp : ℝ) / 8 ≤ S.corrLo := by
    rw [hcorrLo]
    have h1 := aux_e3_le_cdiv (3 * eUp) 8 (by norm_num)
    have h2 : ((cdiv (3 * eUp) 8 : ℤ) : ℝ) ≤ (((cdiv (3 * eUp) 8).toNat : ℕ) : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    push_cast at h1; linarith
  have hcHi : 3 * (-(eDn : ℝ)) / 8 ≤ S.corrHi := by
    rw [hcorrHi]
    have h1 := aux_e3_le_cdiv (3 * isub 0 eDn) 8 (by norm_num)
    have h2 : ((cdiv (3 * isub 0 eDn) 8 : ℤ) : ℝ) ≤
        (((cdiv (3 * isub 0 eDn) 8).toNat : ℕ) : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    have h3 : ((3 * isub 0 eDn : ℤ) : ℝ) = 3 * -(eDn : ℝ) := by
      rw [aux_e3_isub]; push_cast; ring
    rw [h3] at h1; linarith
  have heUpR : (0 : ℝ) ≤ eUp := by exact_mod_cast heUp0
  have heDnR : (eDn : ℝ) ≤ 0 := by exact_mod_cast heDn0
  have hedge : ∀ bb ∈ [b0, b1, b2, b3], ∀ bb' ∈ [b0, b1, b2, b3],
      qR A (fun i => ((bb.getD i 0 : ℕ) : ℝ) - (bb'.getD i 0 : ℕ)) ≤ eUp ∧
      (eDn : ℝ) ≤ qR B (fun i => ((bb.getD i 0 : ℕ) : ℝ) - (bb'.getD i 0 : ℕ)) := by
    intro bb hbb bb' hbb'
    by_cases hbe : bb = bb'
    · subst hbe
      simp only [sub_self]
      rw [aux_e3_qR_zero, aux_e3_qR_zero]
      exact ⟨heUpR, heDnR⟩
    obtain ⟨e, he, hsgn⟩ := edge_mem_edgeTypes hrc hbb hbb' hbe
    have hqA : qR A (fun i : Fin 4 => ((e.getD i 0 : ℤ) : ℝ)) = (dotZ (coefZ e) MloZ : ℝ) := by
      rw [aux_e3_dotZ hlenlo]; congr 1; funext i j; exact hAZ i j
    have hqB : qR B (fun i : Fin 4 => ((e.getD i 0 : ℤ) : ℝ)) = (dotZ (coefZ e) MhiZ : ℝ) := by
      rw [aux_e3_dotZ hlenhi]; congr 1; funext i j; exact hBZ i j
    have h1 : ((dotZ (coefZ e) MloZ : ℤ) : ℝ) ≤ eUp := by exact_mod_cast heUpe e he
    have h2 : (eDn : ℝ) ≤ ((dotZ (coefZ e) MhiZ : ℤ) : ℝ) := by exact_mod_cast heDne e he
    rcases hsgn with h | h
    · have hv : (fun i : Fin 4 => ((bb.getD i 0 : ℕ) : ℝ) - (bb'.getD i 0 : ℕ)) =
          fun i : Fin 4 => ((e.getD i 0 : ℤ) : ℝ) := by
        funext i; have := congrArg (Int.cast : ℤ → ℝ) (h i); push_cast at this; exact this
      rw [hv, hqA, hqB]; exact ⟨h1, h2⟩
    · have hv : (fun i : Fin 4 => ((bb.getD i 0 : ℕ) : ℝ) - (bb'.getD i 0 : ℕ)) =
          fun i : Fin 4 => -((e.getD i 0 : ℤ) : ℝ) := by
        funext i; have := congrArg (Int.cast : ℤ → ℝ) (h i); push_cast at this; exact this
      rw [hv, aux_e3_qR_neg A (fun i : Fin 4 => ((e.getD i 0 : ℤ) : ℝ)),
        aux_e3_qR_neg B (fun i : Fin 4 => ((e.getD i 0 : ℤ) : ℝ)), hqA, hqB]
      exact ⟨h1, h2⟩
  -- the vertices
  have hVmem : ∀ k : Fin 4, [b0, b1, b2, b3].getD k [] ∈ [b0, b1, b2, b3] := by
    intro k; fin_cases k <;> simp
  have hVlo : ∀ bb ∈ [b0, b1, b2, b3], vmn ≤ dotN (coefN bb) S.Mlo := by
    have h4 := aux_e3_min4 ql0 ql1 ql2 ql3
    rw [← hvmn, hql0, hql1, hql2, hql3] at h4
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro bb (rfl | rfl | rfl | rfl)
    exacts [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
  have hVhi : ∀ bb ∈ [b0, b1, b2, b3], dotN (coefN bb) S.Mhi ≤ wmx := by
    have h4 := aux_e3_max4 qh0 qh1 qh2 qh3
    rw [← hwmx, hqh0, hqh1, hqh2, hqh3] at h4
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro bb (rfl | rfl | rfl | rfl)
    exacts [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
  have hbmn_get : ∀ i, bmn.getD i 0 =
      min (min (b0.getD i 0) (b1.getD i 0)) (min (b2.getD i 0) (b3.getD i 0)) := fun i => by
    rw [hbmn, aux_e3_vmin_getD (aux_e3_vmin_length hs0.1 hs1.1) (aux_e3_vmin_length hs2.1 hs3.1),
      aux_e3_vmin_getD hs0.1 hs1.1, aux_e3_vmin_getD hs2.1 hs3.1]
  have hbmx_get : ∀ i, bmx.getD i 0 =
      max (max (b0.getD i 0) (b1.getD i 0)) (max (b2.getD i 0) (b3.getD i 0)) := fun i => by
    rw [hbmx, aux_e3_vmax_getD (aux_e3_vmax_length hs0.1 hs1.1) (aux_e3_vmax_length hs2.1 hs3.1),
      aux_e3_vmax_getD hs0.1 hs1.1, aux_e3_vmax_getD hs2.1 hs3.1]
  have hbsum_get : ∀ i, bsum.getD i 0 = b0.getD i 0 + b1.getD i 0 + b2.getD i 0 + b3.getD i 0 :=
    fun i => by
      rw [hbsum, aux_e3_vadd_getD (aux_e3_vadd_length hs0.1 hs1.1) (aux_e3_vadd_length hs2.1 hs3.1),
        aux_e3_vadd_getD hs0.1 hs1.1, aux_e3_vadd_getD hs2.1 hs3.1]
      ring
  have hVmn : ∀ bb ∈ [b0, b1, b2, b3], ∀ i, bmn.getD i 0 ≤ bb.getD i 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro bb (rfl | rfl | rfl | rfl) i <;> rw [hbmn_get]
    exacts [(aux_e3_min4 _ _ _ _).1, (aux_e3_min4 _ _ _ _).2.1, (aux_e3_min4 _ _ _ _).2.2.1,
      (aux_e3_min4 _ _ _ _).2.2.2]
  have hVmx : ∀ bb ∈ [b0, b1, b2, b3], ∀ i, bb.getD i 0 ≤ bmx.getD i 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro bb (rfl | rfl | rfl | rfl) i <;> rw [hbmx_get]
    exacts [(aux_e3_max4 _ _ _ _).1, (aux_e3_max4 _ _ _ _).2.1, (aux_e3_max4 _ _ _ _).2.2.1,
      (aux_e3_max4 _ _ _ _).2.2.2]
  -- the `q`-range on the cell, at the integer matrices
  have hβ : ∀ x ∈ cellSet n [b0, b1, b2, b3], ∀ i, 0 ≤ bary x i :=
    fun x hx => (bary_mem_Δ4 (cellSet_subset_T3 hn0 hrc hx)).1
  have hn2p : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hrange : ∀ x ∈ cellSet n [b0, b1, b2, b3],
      (qaB : ℝ) / n ^ 2 ≤ qR A (bary x) ∧ qR B (bary x) ≤ (qbB : ℝ) / n ^ 2 := by
    intro x hx
    obtain ⟨lam, hl0, hl1, hbx⟩ := bary_mem_cellSet hn0 hrc hx
    have hβx := hβ x hx
    have hwd : ∀ (M : Fin 4 → Fin 4 → ℝ) (k l : Fin 4),
        qR M ((fun i : Fin 4 => ((([b0, b1, b2, b3].getD k []).getD i 0 : ℕ) : ℝ) / n) -
          (fun i : Fin 4 => ((([b0, b1, b2, b3].getD l []).getD i 0 : ℕ) : ℝ) / n)) =
        qR M (fun i => ((([b0, b1, b2, b3].getD k []).getD i 0 : ℕ) : ℝ) -
          ((([b0, b1, b2, b3].getD l []).getD i 0 : ℕ) : ℝ)) / (n : ℝ) ^ 2 := by
      intro M k l; rw [← aux_e3_qR_scale]; congr 1; funext i; simp only [Pi.sub_apply]; ring
    refine ⟨?_, ?_⟩
    · have hL1 : (vmn : ℝ) / n ^ 2 - 3 / 8 * ((eUp : ℝ) / n ^ 2) ≤ qR A (bary x) := by
        rw [hbx]
        refine aux_e3_combo_lower hAs hl0 hl1 _ (by positivity) (fun k => ?_) (fun k l => ?_)
        · rw [aux_e3_qR_scale, ← hdN]; gcongr; exact_mod_cast hVlo _ (hVmem k)
        · rw [hwd]; gcongr; exact (hedge _ (hVmem k) _ (hVmem l)).1
      have hL2 : (hl : ℝ) / n ^ 2 ≤ qR A (bary x) := by
        rw [hhl, hdN, ← aux_e3_qR_scale]
        refine qR_mono_β hA0 (fun i => by positivity) fun i => ?_
        rw [hbx]
        refine aux_e3_comb_ge hl0 hl1 _ fun k => ?_
        gcongr; exact_mod_cast hVmn _ (hVmem k) i
      have hL3 : ((vmn - S.corrLo : ℕ) : ℝ) / n ^ 2 ≤ qR A (bary x) := by
        rcases le_or_gt S.corrLo vmn with hle | hlt
        · rw [Nat.cast_sub hle]
          have h3 : 0 ≤ ((S.corrLo : ℝ) - 3 * eUp / 8) / n ^ 2 :=
            div_nonneg (by linarith) hn2p.le
          have h4 : ((vmn : ℝ) - S.corrLo) / n ^ 2 = (vmn : ℝ) / n ^ 2 - 3 / 8 * ((eUp : ℝ) / n ^ 2)
              - ((S.corrLo : ℝ) - 3 * eUp / 8) / n ^ 2 := by ring
          linarith
        · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, zero_div]; exact qR_nonneg hA0 hβx
      rw [hqaB, Nat.cast_max, ← max_div_div_right hn2p.le]; exact max_le hL3 hL2
    · have hU1 : qR B (bary x) ≤ (wmx : ℝ) / n ^ 2 + 3 / 8 * (-((eDn : ℝ) / n ^ 2)) := by
        rw [hbx]
        refine aux_e3_combo_upper hBs hl0 hl1 _ (div_nonpos_of_nonpos_of_nonneg heDnR hn2p.le)
          (fun k => ?_) (fun k l => ?_)
        · rw [aux_e3_qR_scale, ← hdNh]; gcongr; exact_mod_cast hVhi _ (hVmem k)
        · rw [hwd]; gcongr; exact (hedge _ (hVmem k) _ (hVmem l)).2
      have hU2 : qR B (bary x) ≤ (hh : ℝ) / n ^ 2 := by
        rw [hhh, hdNh, ← aux_e3_qR_scale]
        refine qR_mono_β hB0 hβx fun i => ?_
        rw [hbx]
        refine aux_e3_comb_le hl0 hl1 _ fun k => ?_
        gcongr; exact_mod_cast hVmx _ (hVmem k) i
      have hU3 : qR B (bary x) ≤ ((wmx + S.corrHi : ℕ) : ℝ) / n ^ 2 := by
        push_cast
        have h3 : 0 ≤ ((S.corrHi : ℝ) - 3 * (-(eDn : ℝ)) / 8) / n ^ 2 :=
          div_nonneg (by linarith) hn2p.le
        have h4 : ((wmx : ℝ) + S.corrHi) / n ^ 2 =
            (wmx : ℝ) / n ^ 2 + 3 / 8 * (-((eDn : ℝ) / n ^ 2))
            + ((S.corrHi : ℝ) - 3 * (-(eDn : ℝ)) / 8) / n ^ 2 := by ring
        linarith
      rw [hqbB, Nat.cast_min, ← min_div_div_right hn2p.le]; exact le_min hU3 hU2
  -- the roundings to `qa`, `qb`, `Ea`, `Eb`
  have hqaR : (qa' : ℝ) ≤ (qaB : ℝ) / n ^ 2 := by
    rw [← hn2R, hqa']; exact aux_e3_ediv_le qaB n2 hn2pos
  have hqbR : (qbB : ℝ) / n ^ 2 ≤ qb' := by
    rw [← hn2R, hqb']; exact aux_e3_le_cdivN qbB n2 hn2pos
  have hEaR : (Ea' : ℝ) ≤ (EaB : ℝ) / n ^ 2 := by
    rw [← hn2R, hEa']; exact aux_e3_ediv_le EaB n2 hn2pos
  have hEbR : (EbB : ℝ) / n ^ 2 ≤ Eb' := by
    rw [← hn2R, hEb']; exact aux_e3_le_cdivN EbB n2 hn2pos
  have hR0 : ∀ x ∈ cellSet n [b0, b1, b2, b3],
      (qaB : ℝ) / n ^ 2 / 2 ^ 48 ≤ qR (MofS ℓ g S) (bary x) ∧
        qR (MofS ℓ g S) (bary x) ≤ (qbB : ℝ) / n ^ 2 / 2 ^ 48 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrange x hx
    exact ⟨(div_le_div_of_nonneg_right h1 h48.le).trans (hlowM _ (hβ x hx)),
      (hhighM _ (hβ x hx)).trans (div_le_div_of_nonneg_right h2 h48.le)⟩
  have hR1 : ∀ x ∈ cellSet n [b0, b1, b2, b3],
      (qa' : ℝ) / 2 ^ 48 ≤ qR (MofS ℓ g S) (bary x) ∧
        qR (MofS ℓ g S) (bary x) ≤ (qb' : ℝ) / 2 ^ 48 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hR0 x hx
    exact ⟨(div_le_div_of_nonneg_right hqaR h48.le).trans h1,
      h2.trans (div_le_div_of_nonneg_right hqbR h48.le)⟩
  -- the cell mean
  set v : ℝ := 1 / (6 * (n : ℝ) ^ 3) with hv
  have hvpos : 0 < v := by positivity
  have hvdiv : ∀ {r t : ℝ}, r * v ≤ t ↔ r ≤ t / v := fun {r t} => (le_div_iff₀ hvpos).symm
  have hdivv : ∀ {r t : ℝ}, t ≤ r * v ↔ t / v ≤ r := fun {r t} => (div_le_iff₀ hvpos).symm
  have hmean := aux_e3_mean hn0 hrc (MofS ℓ g S)
  have hwnn : ∀ bb : List ℕ, ∀ i : Fin 4, 0 ≤ ((bb.getD i 0 : ℕ) : ℝ) / n :=
    fun _ _ => by positivity
  have eA : ∀ bb : List ℕ, qR A (fun i => ((bb.getD i 0 : ℕ) : ℝ) / n) =
      ((dotN (coefN bb) S.Mlo : ℕ) : ℝ) / n ^ 2 := fun bb => by rw [aux_e3_qR_scale, ← hdN]
  have eB : ∀ bb : List ℕ, qR B (fun i => ((bb.getD i 0 : ℕ) : ℝ) / n) =
      ((dotN (coefN bb) S.Mhi : ℕ) : ℝ) / n ^ 2 := fun bb => by rw [aux_e3_qR_scale, ← hdNh]
  have hsumv :
      (fun i : Fin 4 => ((b0.getD i 0 + b1.getD i 0 + b2.getD i 0 + b3.getD i 0 : ℕ) : ℝ) / n)
      = fun i : Fin 4 => ((bsum.getD i 0 : ℕ) : ℝ) / n := by
    funext i; rw [hbsum_get]
  have hIlo1 : ((ql0 + ql1 + ql2 + ql3 + sl : ℕ) : ℝ) / 20 / n ^ 2 / 2 ^ 48 * v ≤
      ∫ x in cellSet n [b0, b1, b2, b3], qR (MofS ℓ g S) (bary x) := by
    rw [hmean, hsumv]
    have m0 := hlowM _ (hwnn b0)
    have m1 := hlowM _ (hwnn b1)
    have m2 := hlowM _ (hwnn b2)
    have m3 := hlowM _ (hwnn b3)
    have ms := hlowM _ (hwnn bsum)
    rw [eA, ← hql0] at m0
    rw [eA, ← hql1] at m1
    rw [eA, ← hql2] at m2
    rw [eA, ← hql3] at m3
    rw [eA, ← hsl] at ms
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hvpos.le
    push_cast
    have : ((ql0 : ℝ) + ql1 + ql2 + ql3 + sl) / 20 / n ^ 2 / 2 ^ 48 =
        ((ql0 : ℝ) / n ^ 2 / 2 ^ 48 + (ql1 : ℝ) / n ^ 2 / 2 ^ 48 + (ql2 : ℝ) / n ^ 2 / 2 ^ 48 +
          (ql3 : ℝ) / n ^ 2 / 2 ^ 48 + (sl : ℝ) / n ^ 2 / 2 ^ 48) / 20 := by ring
    rw [this]; gcongr
  have hIhi1 : ∫ x in cellSet n [b0, b1, b2, b3], qR (MofS ℓ g S) (bary x) ≤
      ((qh0 + qh1 + qh2 + qh3 + sh : ℕ) : ℝ) / 20 / n ^ 2 / 2 ^ 48 * v := by
    rw [hmean, hsumv]
    have m0 := hhighM _ (hwnn b0)
    have m1 := hhighM _ (hwnn b1)
    have m2 := hhighM _ (hwnn b2)
    have m3 := hhighM _ (hwnn b3)
    have ms := hhighM _ (hwnn bsum)
    rw [eB, ← hqh0] at m0
    rw [eB, ← hqh1] at m1
    rw [eB, ← hqh2] at m2
    rw [eB, ← hqh3] at m3
    rw [eB, ← hsh] at ms
    rw [mul_comm _ v]
    apply mul_le_mul_of_nonneg_left _ hvpos.le
    push_cast
    have : ((qh0 : ℝ) + qh1 + qh2 + qh3 + sh) / 20 / n ^ 2 / 2 ^ 48 =
        ((qh0 : ℝ) / n ^ 2 / 2 ^ 48 + (qh1 : ℝ) / n ^ 2 / 2 ^ 48 + (qh2 : ℝ) / n ^ 2 / 2 ^ 48 +
          (qh3 : ℝ) / n ^ 2 / 2 ^ 48 + (sh : ℝ) / n ^ 2 / 2 ^ 48) / 20 := by ring
    rw [this]; gcongr
  have hIab0 := integral_qR_cellSet_bounds hn0 hrc (MofS ℓ g S) (fun x hx => (hR0 x hx).1)
    (fun x hx => (hR0 x hx).2)
  have hIab := integral_qR_cellSet_bounds hn0 hrc (MofS ℓ g S) (fun x hx => (hR1 x hx).1)
    (fun x hx => (hR1 x hx).2)
  set E := (∫ x in cellSet n [b0, b1, b2, b3], qR (MofS ℓ g S) (bary x)) / v with hE
  have hEa : (Ea' : ℝ) / 2 ^ 48 ≤ E := by
    rw [hE, ← hvdiv]
    refine le_trans ?_ (show (EaB : ℝ) / n ^ 2 / 2 ^ 48 * v ≤ _ from ?_)
    · gcongr
    · rw [hEaB, Nat.cast_max]
      rcases le_total ((ql0 + ql1 + ql2 + ql3 + sl) / 20 : ℕ) qaB with hle | hle
      · rw [max_eq_right (by exact_mod_cast hle)]; exact hIab0.1
      · rw [max_eq_left (by exact_mod_cast hle)]
        refine le_trans ?_ hIlo1
        gcongr
        exact Nat.cast_div_le
  have hEb : E ≤ (Eb' : ℝ) / 2 ^ 48 := by
    rw [hE, ← hdivv]
    refine le_trans (show _ ≤ (EbB : ℝ) / n ^ 2 / 2 ^ 48 * v from ?_) ?_
    · rw [hEbB, Nat.cast_min]
      rcases le_total ((qh0 + qh1 + qh2 + qh3 + sh + 19) / 20 : ℕ) qbB with hle | hle
      · rw [min_eq_left (by exact_mod_cast hle)]
        refine hIhi1.trans ?_
        gcongr
        have h20 := aux_e3_div20 (qh0 + qh1 + qh2 + qh3 + sh)
        have h20' : ((qh0 + qh1 + qh2 + qh3 + sh : ℕ) : ℝ) ≤
            20 * (((qh0 + qh1 + qh2 + qh3 + sh + 19) / 20 : ℕ) : ℝ) := by exact_mod_cast h20
        rw [div_le_iff₀ (by norm_num)]; linarith
      · rw [min_eq_right (by exact_mod_cast hle)]; exact hIab0.2
    · gcongr
  have hEqa : (qa' : ℝ) / 2 ^ 48 ≤ E := by rw [hE, ← hvdiv]; exact hIab.1
  have hEqb : E ≤ (qb' : ℝ) / 2 ^ 48 := by rw [hE, ← hdivv]; exact hIab.2
  -- the cell value
  have hlo48 : (2 : ℝ) ^ 48 ≤ b.l.lo := by
    have := (Int.cast_le (R := ℝ)).2 hlo; rwa [aux_e3_twoPow] at this
  have hℓ₀ : 1 ≤ (b.l.lo : ℝ) / 2 ^ 48 := by rw [le_div_iff₀ h48, one_mul]; exact hlo48
  have hℓ₀ℓ : (b.l.lo : ℝ) / 2 ^ 48 ≤ ℓ := (aux_e3_mem_iff.1 hmem.1).1
  have hqa24 : (2 : ℝ) ^ 24 ≤ qa' := by
    have := (Int.cast_le (R := ℝ)).2 hqa; rwa [aux_e3_twoPow] at this
  have ha0 : 0 < (qa' : ℝ) / 2 ^ 48 := by
    apply div_pos _ h48; linarith [show (0 : ℝ) < 2 ^ 24 by positivity]
  have hqaqb : qa' ≤ qb' := by
    have h := hEqa.trans hEqb
    rw [div_le_div_iff_of_pos_right h48] at h
    exact_mod_cast h
  have hqb24 : twoPow 24 ≤ qb' := hqa.trans hqaqb
  have hEb24 : twoPow 24 ≤ Eb' := by
    have h := hEqa.trans hEb
    rw [div_le_div_iff_of_pos_right h48] at h
    exact hqa.trans (by exact_mod_cast h)
  have hone : (mkHC 48 b.l.lo (Tv 48)).one.lo = twoPow 48 := by
    simp [mkHC, DI.ofInt]
  have hha := hFun_mem hlo hqa
  have hhb := hFun_mem hlo hqb24
  rw [hc, hone] at hcv
  have hCc : IsCompact (cellSet n [b0, b1, b2, b3]) :=
    (([b0, b1, b2, b3] : List (List ℕ)).finite_toSet.image (xOf n)).isCompact_convexHull ℝ
  have hCm := measurableSet_cellSet n [b0, b1, b2, b3]
  have hvol : volume.real (cellSet n [b0, b1, b2, b3]) = v := by
    rw [Measure.real, volume_cellSet hn0 hrc, ENNReal.toReal_ofReal (by positivity)]
  have hmin : ((imin (hFun 48 (mkHC 48 b.l.lo (Tv 48)) (thin qa')).lo
      (hFun 48 (mkHC 48 b.l.lo (Tv 48)) (thin qb')).lo : ℤ) : ℝ) / 2 ^ 48 ≤
        min (hK ((b.l.lo : ℝ) / 2 ^ 48) ((qa' : ℝ) / 2 ^ 48))
          (hK ((b.l.lo : ℝ) / 2 ^ 48) ((qb' : ℝ) / 2 ^ 48)) := by
    rw [aux_e3_imin, Int.cast_min, ← min_div_div_right h48.le]
    exact min_le_min (aux_e3_mem_iff.1 hha).1 (aux_e3_mem_iff.1 hhb).1
  have hval : (cval : ℝ) / 2 ^ 48 * v ≤
      ∫ x in cellSet n [b0, b1, b2, b3], hK ((b.l.lo : ℝ) / 2 ^ 48) (qR (MofS ℓ g S) (bary x)) := by
    refine aux_e3_value hCc hCm hvpos hvol (aux_e3_continuous_qR _) hℓ₀ ha0 hR1 ?_
    rw [← hE]
    split_ifs at hcv with hc1 hden hqa1
    · -- the chord
      left
      have hb1' : qb' ≤ twoPow 48 := aux_e3_ile.1 hc1
      have hden' : 0 < isub qb' qa' := by
        by_contra hneg
        have h' := aux_e3_ile.2 (not_lt.1 hneg)
        rw [h'] at hden
        exact absurd hden (by decide)
      have hden2 : qa' < qb' := by
        have h2 := hden'; rw [aux_e3_isub] at h2; exact sub_pos.1 h2
      have hb1R : (qb' : ℝ) / 2 ^ 48 ≤ 1 := by
        rw [div_le_one h48]
        have := (Int.cast_le (R := ℝ)).2 hb1'; rwa [aux_e3_twoPow] at this
      have hlt : (qa' : ℝ) / 2 ^ 48 < (qb' : ℝ) / 2 ^ 48 := by
        apply div_lt_div_of_pos_right _ h48; exact_mod_cast hden2
      refine ⟨hb1R, hlt, ?_⟩
      have hdenR : ((isub qb' qa' : ℤ) : ℝ) / 2 ^ 48 = (qb' : ℝ) / 2 ^ 48 - (qa' : ℝ) / 2 ^ 48 := by
        rw [aux_e3_isub]; push_cast; ring
      have hEmem : DI.Mem 48 ⟨Ea', Eb'⟩ E := aux_e3_mem_iff.2 ⟨hEa, hEb⟩
      have hlamI := mem_divPos (p := 48) (show 0 < (thin (isub qb' qa')).lo from hden')
        (mem_sub hEmem (aux_e3_thin_mem qa')) (aux_e3_thin_mem (isub qb' qa'))
      rw [hdenR] at hlamI
      have hba : 0 < (qb' : ℝ) / 2 ^ 48 - (qa' : ℝ) / 2 ^ 48 := by linarith
      have hlam := aux_e3_clip hlamI (div_nonneg (by linarith) hba.le)
        ((div_le_one hba).2 (by linarith))
      have hchord := mem_add hha (mem_mul hlam (mem_sub hhb hha))
      rw [← hcv]
      exact (aux_e3_mem_iff.1 hchord).1
    · -- `qa = qb`: the minimum
      right; right; rw [← hcv]; exact hmin
    · -- `q ≥ 1` on the cell: the tangent at the mean
      right; left
      have hqa1' : twoPow 48 ≤ qa' := aux_e3_ile.1 hqa1
      have h1 : (1 : ℝ) ≤ (qa' : ℝ) / 2 ^ 48 := by
        rw [le_div_iff₀ h48, one_mul]
        have := (Int.cast_le (R := ℝ)).2 hqa1'; rwa [aux_e3_twoPow] at this
      refine ⟨h1, ?_⟩
      have hhE := hFun_mem hlo hEb24
      rw [← hcv]
      refine (aux_e3_mem_iff.1 hhE).1.trans ?_
      exact hK_antitoneOn hℓ₀ (show (1 : ℝ) ≤ E from h1.trans hEqa)
        (show (1 : ℝ) ≤ (Eb' : ℝ) / 2 ^ 48 from (h1.trans hEqa).trans hEb) hEb
    · -- otherwise: the minimum
      right; right; rw [← hcv]; exact hmin
  -- `h_{ℓ_lo} ≤ h_ℓ`
  have hqpos : ∀ x ∈ cellSet n [b0, b1, b2, b3], 0 < qR (MofS ℓ g S) (bary x) :=
    fun x hx => ha0.trans_le (hR1 x hx).1
  have hint : ∀ {l : ℝ}, 0 < l →
      IntegrableOn (fun x => hK l (qR (MofS ℓ g S) (bary x))) (cellSet n [b0, b1, b2, b3]) :=
    fun {l} hl => ((continuousOn_hK hl).comp (aux_e3_continuous_qR _).continuousOn
      fun x hx => show 0 < qR (MofS ℓ g S) (bary x) from hqpos x hx).integrableOn_compact hCc
  refine ⟨fun x hx => (hR1 x hx).1, hval.trans ?_⟩
  exact setIntegral_mono_on (hint (lt_of_lt_of_le one_pos hℓ₀)) (hint (lt_of_lt_of_le one_pos hℓ))
    hCm fun x hx => hK_mono_ell hℓ₀ hℓ₀ℓ (hqpos x hx)

/-! ### Chunks -/

private theorem aux_e3_foldl_none (F : Option (Int × Int) → List ℕ → Option (Int × Int))
    (hF : ∀ c, F none c = none) : ∀ l : List (List ℕ), l.foldl F none = none
  | [] => rfl
  | c :: l => by rw [List.foldl_cons, hF]; exact aux_e3_foldl_none F hF l

private theorem aux_e3_fold {n : ℕ} (hn : n = 4 ∨ n = 8 ∨ n = 16) {b : Box} {route : Bool}
    {S : Setup} (hS : setup 48 (vertsOf n) b route (Tv 48) = some S) (hlo : twoPow 48 ≤ b.l.lo)
    {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) (hℓ : 1 ≤ ℓ) (hg : ∀ k, 0 < g k ∧ g k ≤ 1) :
    ∀ (chunk : List (List ℕ)), (∀ cell ∈ chunk, cell ∈ cellsOf n) → ∀ (s1 s2 r1 r2 : ℤ),
      chunk.foldl (fun (o : Option (Int × Int)) cell => o.bind fun s =>
        (cellBound 48 n S.c (vertsOf n) S.Mlo S.Mhi S.qv S.corrLo S.corrHi cell).map fun r =>
          (s.1 + r.1, imin s.2 r.2)) (some (s1, s2)) = some (r1, r2) →
      twoPow 24 ≤ r2 →
      r2 ≤ s2 ∧
      (∀ cell ∈ chunk, ∀ x ∈ cellSet n (derefCell n cell),
        (r2 : ℝ) / 2 ^ 48 ≤ qR (MofS ℓ g S) (bary x)) ∧
      ((r1 : ℝ) - s1) / 2 ^ 48 * (1 / (6 * (n : ℝ) ^ 3)) ≤
        (chunk.map fun cell => ∫ x in cellSet n (derefCell n cell),
          hK ℓ (qR (MofS ℓ g S) (bary x))).sum
  | [], _, s1, s2, r1, r2, h, _ => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cell :: rest, hc, s1, s2, r1, r2, h, h24 => by
    rw [List.foldl_cons] at h
    cases hcb : cellBound 48 n S.c (vertsOf n) S.Mlo S.Mhi S.qv S.corrLo S.corrHi cell with
    | none =>
      simp only [hcb, Option.bind_some, Option.map_none] at h
      rw [aux_e3_foldl_none _ (fun c => rfl)] at h
      exact absurd h (by simp)
    | some r =>
      obtain ⟨cv, q⟩ := r
      simp only [hcb, Option.bind_some, Option.map_some] at h
      obtain ⟨h1, h2, h3⟩ := aux_e3_fold hn hS hlo hmem hℓ hg rest
        (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) _ _ r1 r2 h h24
      rw [aux_e3_imin] at h1
      have hq : r2 ≤ q := h1.trans (min_le_right _ _)
      obtain ⟨k1, k2⟩ := cellBound_sound hn hS hlo hmem hℓ hg (hc cell List.mem_cons_self) hcb
        (h24.trans hq)
      refine ⟨h1.trans (min_le_left _ _), ?_, ?_⟩
      · intro c hc' x hx
        rcases List.mem_cons.1 hc' with rfl | hc''
        · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hq) (by positivity))
            (k1 x hx)
        · exact h2 c hc'' x hx
      · rw [List.map_cons, List.sum_cons]
        push_cast at h3
        have : ((r1 : ℝ) - s1) / 2 ^ 48 * (1 / (6 * (n : ℝ) ^ 3)) =
            (cv : ℝ) / 2 ^ 48 * (1 / (6 * (n : ℝ) ^ 3)) +
              ((r1 : ℝ) - (s1 + cv)) / 2 ^ 48 * (1 / (6 * (n : ℝ) ^ 3)) := by ring
        linarith

/-- **The chunk check is sound.** -/
theorem chunkCheck_sound {n : ℕ} (hn : n = 4 ∨ n = 8 ∨ n = 16) {b : Box} {route : Bool}
    {S : Setup} (hS : setup 48 (vertsOf n) b route (Tv 48) = some S) (hlo : twoPow 48 ≤ b.l.lo)
    {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : b.Mem ℓ g) (hℓ : 1 ≤ ℓ) (hg : ∀ k, 0 < g k ∧ g k ≤ 1)
    {chunk : List (List ℕ)} (hchunk : ∀ cell ∈ chunk, cell ∈ cellsOf n) {Sb Qb : Int}
    (hQb : twoPow 24 ≤ Qb)
    (hcc : chunkCheck 48 n (vertsOf n) chunk b route (Tv 48) Sb Qb = true) :
    (∀ cell ∈ chunk, ∀ x ∈ cellSet n (derefCell n cell),
      (Qb : ℝ) / 2 ^ 48 ≤ qR (MofS ℓ g S) (bary x)) ∧
    (Sb : ℝ) / 2 ^ 48 * (1 / (6 * (n : ℝ) ^ 3)) ≤
      (chunk.map fun cell => ∫ x in cellSet n (derefCell n cell),
        hK ℓ (qR (MofS ℓ g S) (bary x))).sum := by
  unfold chunkCheck chunkSum at hcc
  rw [hS, Option.bind_some] at hcc
  split at hcc
  · rename_i S' Q heq
    simp only [Bool.and_eq_true, aux_e3_ile] at hcc
    obtain ⟨hSb, hQ⟩ := hcc
    obtain ⟨-, h2, h3⟩ := aux_e3_fold hn hS hlo hmem hℓ hg chunk hchunk _ _ S' Q heq
      (hQb.trans hQ)
    refine ⟨fun cell hc x hx =>
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hQ) (by positivity))
        (h2 cell hc x hx), le_trans ?_ h3⟩
    push_cast
    gcongr
    simpa using (show (Sb : ℝ) ≤ S' by exact_mod_cast hSb)
  · exact absurd hcc (by simp)

/-! ### Axiom audit -/

/--
info: 'Sausage.Trk.chunkCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms chunkCheck_sound

end Sausage.Trk
