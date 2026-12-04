import SausageLean.Trk.Leaf
import SausageLean.Trk.CoverDef
import SausageLean.Trk.PartDef

/-!
# Coverage: the leaf boxes cover the parameter domain (`lem:d5-cert`, `ssec:bnb`)

`coverCheck fuel X S` decides (soundly, in the kernel) that the box `X` is covered by the boxes
of the list `S`: either some box of `S` contains `X`, or for some coordinate `d` (`0` = `ℓ`,
`1..6` = the Gram entries) the midpoint `m` of `X`'s `d`-interval classifies the boxes of `S`
into LEFT (`hi ≤ m + 2`) and RIGHT (`lo ≥ m − 2`) with none straddling (the slack `2` absorbs
the `toScale` rounding of the float midpoints the branch-and-bound used), and the two children
`[lo, hs]`, `[ls, hi]` — with `hs` the largest `hi` of the left boxes and `ls` the smallest `lo`
of the right boxes, `ls ≤ hs` CHECKED, so the children cover `X` — are covered recursively by
their boxes. Snapping the children's new endpoints to the leaves' own endpoints reproduces the
branch-and-bound's rounded nodes exactly, so the midpoint never drifts (a widened-halves variant
drifted and failed at depth 20 on the real leaves); the no-straddling condition keeps the
recursion on the branch-and-bound's own tree. Soundness (`coverCheck_sound`) is an induction on
`fuel`; completeness on the run's leaves is TESTED (a Python mirror
of the checker: all `545 027` leaves, `True`, `1 090 053` nodes = the binary tree,
depth `27`), not proved. The domain `domainBox` is `ℓ ∈ [1, 1.134] × g ∈ [0, 1]⁶` at scale `2⁴⁸`
(`1.134 · 2⁴⁸` rounded up). Lane `leantrk`, 2026-10-07. Helper: `leantrk-coversound`.
-/

open Sausage.Cert.Trk

namespace Sausage.Trk

/-- Every point of the domain is in `domainBox`. -/
theorem domainBox_mem {ℓ : ℝ} {g : Fin 6 → ℝ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 1134 / 1000)
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1) : domainBox.Mem ℓ g := by
  have hp : (0 : ℝ) < 2 ^ 48 := by positivity
  unfold Box.Mem domainBox
  refine ⟨?_, fun k => ?_⟩
  · simp only [DI.Mem, Sausage.Cert.DI.Mem, DI.toOrig, Sausage.Cert.Trk.twoPow_eq,
      Sausage.Cert.Trk.cdiv_eq, Sausage.Cert.twoPow_cast]
    have hc := Sausage.Cert.le_cdiv (n := 1134 * Sausage.Cert.twoPow 48) (d := 1000) (by norm_num)
    push_cast at hc
    simp only [Sausage.Cert.twoPow_cast] at hc
    refine ⟨?_, ?_⟩
    · rw [div_self hp.ne']; exact h1
    · rw [le_div_iff₀ hp]
      have : ℓ * 2 ^ 48 ≤ 1134 / 1000 * 2 ^ 48 := mul_le_mul_of_nonneg_right h2 hp.le
      linarith
  · have hk : (List.replicate 6 (⟨0, twoPow 48⟩ : DI)).getD k ⟨0, 0⟩ = ⟨0, twoPow 48⟩ := by
      fin_cases k <;> rfl
    rw [hk]
    simp only [DI.Mem, Sausage.Cert.DI.Mem, DI.toOrig, Sausage.Cert.Trk.twoPow_eq,
      Sausage.Cert.twoPow_cast, Int.cast_zero, zero_div]
    rw [div_self hp.ne']
    exact hg k

/-- Membership in a box with seven coordinates: `coord` form. -/
theorem mem_iff_coord {b : Box} (hlen : b.g.length = 6) {ℓ : ℝ} {g : Fin 6 → ℝ} :
    b.Mem ℓ g ↔ ∀ d : Fin 7, DI.Mem 48 (b.coord d)
      (if (d : ℕ) = 0 then ℓ else g ⟨(d : ℕ) - 1, by omega⟩) := by
  constructor
  · rintro ⟨hl, hg⟩ ⟨d, hd⟩
    cases d with
    | zero => simpa [Box.coord] using hl
    | succ d => simpa [Box.coord] using hg ⟨d, by omega⟩
  · intro h
    refine ⟨by simpa [Box.coord] using h 0, fun k => ?_⟩
    simpa [Box.coord] using h ⟨k + 1, by omega⟩

theorem aux_cv_ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  rw [Sausage.Cert.Trk.ile_eq]; exact Sausage.Cert.ile_iff a b

theorem aux_cv_mem_mono {I J : DI} {x : ℝ} (h1 : J.lo ≤ I.lo) (h2 : I.hi ≤ J.hi)
    (h : DI.Mem 48 I x) : DI.Mem 48 J x := by
  simp only [DI.Mem, Sausage.Cert.DI.Mem, DI.toOrig] at *
  have hp : (0 : ℝ) ≤ 2 ^ 48 := by positivity
  have h1' : (J.lo : ℝ) ≤ I.lo := by exact_mod_cast h1
  have h2' : (I.hi : ℝ) ≤ J.hi := by exact_mod_cast h2
  exact ⟨le_trans (div_le_div_of_nonneg_right h1' hp) h.1,
    le_trans h.2 (div_le_div_of_nonneg_right h2' hp)⟩

theorem aux_cv_subset_mem {X L : Box} (hX : X.g.length = 6) (hL : L.g.length = 6)
    (hs : X.subset L = true) {ℓ : ℝ} {g : Fin 6 → ℝ} (hm : X.Mem ℓ g) : L.Mem ℓ g := by
  rw [mem_iff_coord hX] at hm
  rw [mem_iff_coord hL]
  intro d
  unfold Box.subset at hs
  rw [List.all_eq_true] at hs
  have := hs d (List.mem_range.2 d.2)
  rw [Bool.and_eq_true, aux_cv_ile_iff, aux_cv_ile_iff] at this
  exact aux_cv_mem_mono this.1 this.2 (hm d)

theorem aux_cv_setCoord_length (X : Box) (d : ℕ) (I : DI) :
    (X.setCoord d I).g.length = X.g.length := by
  unfold Box.setCoord
  split <;> simp

theorem aux_cv_setCoord_coord_self {X : Box} (hX : X.g.length = 6) {d : ℕ} (hd : d < 7)
    (I : DI) : (X.setCoord d I).coord d = I := by
  unfold Box.setCoord Box.coord
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    have h6 : d - 1 < X.g.length := by omega
    simp [h6]

theorem aux_cv_setCoord_coord_ne (X : Box) {d d' : ℕ} (hne : d' ≠ d) (I : DI) :
    (X.setCoord d I).coord d' = X.coord d' := by
  unfold Box.setCoord Box.coord
  by_cases h0 : d = 0
  · subst h0; simp [hne]
  · by_cases h0' : d' = 0
    · subst h0'; simp [h0]
    · simp only [h0, h0', ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
      have : d - 1 ≠ d' - 1 := by omega
      simp [this]

/-- A point of `X` whose `d`-th coordinate lies in `J` lies in `X.setCoord d J`. -/
theorem aux_cv_mem_setCoord {X : Box} (hX : X.g.length = 6) {d : ℕ} (hd : d < 7) (J : DI)
    {ℓ : ℝ} {g : Fin 6 → ℝ} (hm : X.Mem ℓ g)
    (hJ : DI.Mem 48 J (if d = 0 then ℓ else g ⟨d - 1, by omega⟩)) :
    (X.setCoord d J).Mem ℓ g := by
  rw [mem_iff_coord hX] at hm
  rw [mem_iff_coord ((aux_cv_setCoord_length X d J).trans hX)]
  intro d'
  by_cases h : (d' : ℕ) = d
  · obtain ⟨d', hd''⟩ := d'
    simp only at h
    subst h
    rw [aux_cv_setCoord_coord_self hX hd]
    exact hJ
  · rw [aux_cv_setCoord_coord_ne X h]
    exact hm d'

/-- **Soundness of the coverage checker**: `true` means every point of `X` is in some box of
`S` (for boxes with six Gram intervals). -/
theorem coverCheck_sound {fuel : ℕ} {X : Box} {S : List Box} (hX : X.g.length = 6)
    (hS : ∀ L ∈ S, L.g.length = 6) (h : coverCheck fuel X S = true) {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : X.Mem ℓ g) : ∃ L ∈ S, L.Mem ℓ g := by
  induction fuel generalizing X S with
  | zero => simp [coverCheck] at h
  | succ n ih =>
    rw [coverCheck] at h
    by_cases hany : (S.any fun L => X.subset L) = true
    · obtain ⟨L, hL, hsub⟩ := List.any_eq_true.1 hany
      exact ⟨L, hL, aux_cv_subset_mem hX (hS L hL) hsub hmem⟩
    · simp only [hany] at h
      obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 h
      rw [List.mem_range] at hd
      have hv : DI.Mem 48 (X.coord d) (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) :=
        (mem_iff_coord hX).1 hmem ⟨d, hd⟩
      generalize hm : ((X.coord d).lo + (X.coord d).hi) / 2 = m at hd'
      generalize hSl : List.filter (fun L => ile (L.coord d).hi (m + 2)) S = Sl at hd'
      generalize hSr : List.filter (fun L => ile (m - 2) (L.coord d).lo) S = Sr at hd'
      have hSlS : ∀ L ∈ Sl, L ∈ S := fun L hL => by rw [← hSl] at hL; exact (List.mem_filter.1 hL).1
      have hSrS : ∀ L ∈ Sr, L ∈ S := fun L hL => by rw [← hSr] at hL; exact (List.mem_filter.1 hL).1
      split at hd'
      · simp at hd'
      rcases Sl with _ | ⟨L0, Sl'⟩
      · simp at hd'
      rcases Sr with _ | ⟨R0, Sr'⟩
      · simp at hd'
      simp only at hd'
      split at hd'
      · simp at hd'
      rename_i hc
      generalize List.foldl (fun a L => imax a (L.coord d).hi) (L0.coord d).hi Sl' = hs at hd' hc
      generalize List.foldl (fun a L => imin a (L.coord d).lo) (R0.coord d).lo Sr' = ls at hd' hc
      have hls : ls ≤ hs := by
        rw [← aux_cv_ile_iff]; revert hc; cases ile ls hs <;> simp
      rw [Bool.and_eq_true] at hd'
      obtain ⟨hl, hr⟩ := hd'
      have hp : (0 : ℝ) < 2 ^ 48 := by positivity
      have hv' := hv
      simp only [DI.Mem, Sausage.Cert.DI.Mem, DI.toOrig] at hv'
      by_cases hcase : (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) ≤ (hs : ℝ) / 2 ^ 48
      · have hJ : DI.Mem 48 ⟨(X.coord d).lo, hs⟩ (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) :=
          ⟨hv'.1, hcase⟩
        obtain ⟨L, hL, hLm⟩ := ih ((aux_cv_setCoord_length X d _).trans hX)
          (fun L hL => hS L (hSlS L hL)) hl (aux_cv_mem_setCoord hX hd _ hmem hJ)
        exact ⟨L, hSlS L hL, hLm⟩
      · have hls' : (ls : ℝ) / 2 ^ 48 ≤ (hs : ℝ) / 2 ^ 48 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hls) hp.le
        have hJ : DI.Mem 48 ⟨ls, (X.coord d).hi⟩ (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) :=
          ⟨le_trans hls' (le_of_lt (not_le.1 hcase)), hv'.2⟩
        obtain ⟨L, hL, hLm⟩ := ih ((aux_cv_setCoord_length X d _).trans hX)
          (fun L hL => hS L (hSrS L hL)) hr (aux_cv_mem_setCoord hX hd _ hmem hJ)
        exact ⟨L, hSrS L hL, hLm⟩

/-- **Soundness of the non-backtracking checker** (the proof of `coverCheck_sound`, with `d` the
first admissible split). -/
theorem coverCheckNB_sound {fuel : ℕ} {X : Box} {S : List Box} (hX : X.g.length = 6)
    (hS : ∀ L ∈ S, L.g.length = 6) (h : coverCheckNB fuel X S = true) {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : X.Mem ℓ g) : ∃ L ∈ S, L.Mem ℓ g := by
  induction fuel generalizing X S with
  | zero => simp [coverCheckNB] at h
  | succ n ih =>
    rw [coverCheckNB] at h
    by_cases hany : (S.any fun L => X.subset L) = true
    · obtain ⟨L, hL, hsub⟩ := List.any_eq_true.1 hany
      exact ⟨L, hL, aux_cv_subset_mem hX (hS L hL) hsub hmem⟩
    · simp only [hany] at h
      rw [if_neg (by simp)] at h
      rcases hfind : (List.range 7).find? (splitOK X S) with _ | d
      · simp [hfind] at h
      rw [hfind] at h
      have hd : d < 7 := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
      have hd' := h
      dsimp only at hd'
      have hv : DI.Mem 48 (X.coord d) (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) :=
        (mem_iff_coord hX).1 hmem ⟨d, hd⟩
      generalize hm : ((X.coord d).lo + (X.coord d).hi) / 2 = m at hd'
      generalize hSl : List.filter (fun L => ile (L.coord d).hi (m + 2)) S = Sl at hd'
      generalize hSr : List.filter (fun L => ile (m - 2) (L.coord d).lo) S = Sr at hd'
      have hSlS : ∀ L ∈ Sl, L ∈ S := fun L hL => by rw [← hSl] at hL; exact (List.mem_filter.1 hL).1
      have hSrS : ∀ L ∈ Sr, L ∈ S := fun L hL => by rw [← hSr] at hL; exact (List.mem_filter.1 hL).1
      split at hd'
      · simp at hd'
      rcases Sl with _ | ⟨L0, Sl'⟩
      · simp at hd'
      rcases Sr with _ | ⟨R0, Sr'⟩
      · simp at hd'
      simp only at hd'
      split at hd'
      · simp at hd'
      rename_i hc
      generalize List.foldl (fun a L => imax a (L.coord d).hi) (L0.coord d).hi Sl' = hs at hd' hc
      generalize List.foldl (fun a L => imin a (L.coord d).lo) (R0.coord d).lo Sr' = ls at hd' hc
      have hls : ls ≤ hs := by
        rw [← aux_cv_ile_iff]; revert hc; cases ile ls hs <;> simp
      rw [Bool.and_eq_true] at hd'
      obtain ⟨hl, hr⟩ := hd'
      have hp : (0 : ℝ) < 2 ^ 48 := by positivity
      have hv' := hv
      simp only [DI.Mem, Sausage.Cert.DI.Mem, DI.toOrig] at hv'
      by_cases hcase : (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) ≤ (hs : ℝ) / 2 ^ 48
      · have hJ : DI.Mem 48 ⟨(X.coord d).lo, hs⟩ (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) :=
          ⟨hv'.1, hcase⟩
        obtain ⟨L, hL, hLm⟩ := ih ((aux_cv_setCoord_length X d _).trans hX)
          (fun L hL => hS L (hSlS L hL)) hl (aux_cv_mem_setCoord hX hd _ hmem hJ)
        exact ⟨L, hSlS L hL, hLm⟩
      · have hls' : (ls : ℝ) / 2 ^ 48 ≤ (hs : ℝ) / 2 ^ 48 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hls) hp.le
        have hJ : DI.Mem 48 ⟨ls, (X.coord d).hi⟩ (if d = 0 then ℓ else g ⟨d - 1, by omega⟩) :=
          ⟨le_trans hls' (le_of_lt (not_le.1 hcase)), hv'.2⟩
        obtain ⟨L, hL, hLm⟩ := ih ((aux_cv_setCoord_length X d _).trans hX)
          (fun L hL => hS L (hSrS L hL)) hr (aux_cv_mem_setCoord hX hd _ hmem hJ)
        exact ⟨L, hSrS L hL, hLm⟩

theorem coverCheckL_sound {fuel : ℕ} {X : Box} {S : List Box} (h : coverCheckL fuel X S = true)
    {ℓ : ℝ} {g : Fin 6 → ℝ} (hmem : X.Mem ℓ g) : ∃ L ∈ S, L.Mem ℓ g := by
  simp only [coverCheckL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact coverCheckNB_sound h.1.1 h.1.2 h.2 hmem

/-- **Two-level coverage.** The parts' boxes `p.1` cover `X`, and each part's leaves `p.2` cover
its box; then the leaves of all parts cover `X`. This is how the cover pass is split into
kernel-sized files (`lean/cert-gen-trk2/`: one top file over the part boxes, one file per part). -/
theorem coverCheckL_two_level {fuel fuel' : ℕ} {X : Box} {rp : List (Box × List Box)}
    (htop : coverCheckL fuel X (rp.map Prod.fst) = true)
    (hpart : ∀ p ∈ rp, coverCheckL fuel' p.1 p.2 = true) {ℓ : ℝ} {g : Fin 6 → ℝ}
    (hmem : X.Mem ℓ g) : ∃ L ∈ rp.flatMap Prod.snd, L.Mem ℓ g := by
  obtain ⟨H, hH, hHm⟩ := coverCheckL_sound htop hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hH
  obtain ⟨L, hL, hLm⟩ := coverCheckL_sound (hpart p hp) hHm
  exact ⟨L, List.mem_flatMap.2 ⟨p, hp, hL⟩, hLm⟩

/-- The domain form `near_part_nonneg_five_of_certs`'s `hcover` takes, from the two-level cover of
`domainBox` and the inclusion of the parts' leaves in the leaf list. -/
theorem hcover_of_two_level {fuel fuel' : ℕ} {rp : List (Box × List Box)} {leaves : List LeafCert}
    (htop : coverCheckL fuel domainBox (rp.map Prod.fst) = true)
    (hpart : ∀ p ∈ rp, coverCheckL fuel' p.1 p.2 = true)
    (hsub : ∀ b ∈ rp.flatMap Prod.snd, ∃ L ∈ leaves, L.box = b) :
    ∀ (ℓ : ℝ) (g : Fin 6 → ℝ), 1 ≤ ℓ → ℓ ≤ 1134 / 1000 → (∀ k, 0 ≤ g k ∧ g k ≤ 1) →
      ∃ L ∈ leaves, L.box.Mem ℓ g := by
  intro ℓ g h1 h2 hg
  obtain ⟨b, hb, hbm⟩ := coverCheckL_two_level htop hpart (domainBox_mem h1 h2 hg)
  obtain ⟨L, hL, rfl⟩ := hsub b hb
  exact ⟨L, hL, hbm⟩

/-- Module mode, `hall`: every leaf of every part holds. -/
theorem hall_of_parts {parts : List (Box × List LeafCert)} (hp : ∀ p ∈ parts, PartOK p.1 p.2) :
    ∀ L ∈ (parts.map Prod.snd).flatten, L.Holds := by
  intro L hL
  obtain ⟨l, hl, hLl⟩ := List.mem_flatten.1 hL
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hl
  exact (hp p hpm).1 L hLl

/-- Module mode, `hcover`: the part boxes cover `domainBox`, and each part's leaves cover its box. -/
theorem hcover_of_parts {fuel : ℕ} {parts : List (Box × List LeafCert)}
    (htop : coverCheckL fuel domainBox (parts.map Prod.fst) = true)
    (hp : ∀ p ∈ parts, PartOK p.1 p.2) :
    ∀ (ℓ : ℝ) (g : Fin 6 → ℝ), 1 ≤ ℓ → ℓ ≤ 1134 / 1000 → (∀ k, 0 ≤ g k ∧ g k ≤ 1) →
      ∃ L ∈ (parts.map Prod.snd).flatten, L.box.Mem ℓ g := by
  intro ℓ g h1 h2 hg
  obtain ⟨X, hX, hXm⟩ := coverCheckL_sound htop (domainBox_mem h1 h2 hg)
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hX
  obtain ⟨B, hB, hBm⟩ := coverCheckL_sound (hp p hpm).2 hXm
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hB).1
  exact ⟨L, List.mem_flatten.2 ⟨p.2, List.mem_map.2 ⟨p, hpm, rfl⟩, hL⟩, hBm⟩

/-- info: 'Sausage.Trk.coverCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coverCheck_sound

/-- info: 'Sausage.Trk.hcover_of_two_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hcover_of_two_level

/-- info: 'Sausage.Trk.hcover_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hcover_of_parts

end Sausage.Trk
