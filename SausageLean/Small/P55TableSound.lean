import SausageLean.Small.P55TableDefs
import SausageLean.Small.P55Rate4Sound
import SausageLean.Small.K4Sound

/-!
# The universal rate table of `Ψ_B`: the table certificate is sound

* `tauFloor_real`, `tauFloorPiece_sound`, `tauFloorCover_sound`: `lem:tau-floor` (pass-7c
  label). For a pair of cosine `g` in a cell and a third point at cosines `x, y ≤ C` from the
  pair (`C = gramCap`), `τ = (1 − (x + y)/(1 + g))/c ≥ f` whenever the exact integer check passes:
  `τ ≥ ν = 1 − 2C/(1 + a)` if `ν ≥ 0`; otherwise `τ < 0` only when `(x, y)` lies in the triangle
  `{x, y ≤ C, x + y ≥ 1 + a}`, where the Gram determinant `D(x, y, g)` is at least its least value
  over the triangle's two kinds of vertices and the piece's ends (it is concave in `x + y` along
  `|x − y| ≤ 2C − (x + y)`, and in `g`), so `c² = D/(1 − g²) ≥ D_min/Δ`.
* `coverMatch_sound`: every parameter tuple of the root box lies in a shipped leaf.
* `cellValid_of_cert`: a cell whose floor and cover check, and whose leaves all check, is a valid
  rate floor on its angles (`CellValid`).
* `tableValid_of_cells`, **`tableValid_of_cert`**: a table covering `[gminP55, π]` whose cells are
  all valid is `TableValid gminP55 (tableFun p tab)`, the hypothesis of the `(5,5)` root assembly.
-/

open MeasureTheory Metric Set Real InnerProductGeometry
open scoped RealInnerProductSpace

noncomputable section

namespace Sausage.Small.P55

open Sausage Sausage.Cert Sausage.Cert.DI Sausage.Small.K4

/-! ## The τ-floor over reals -/

/-- The Gram determinant `D(x, y, g) = 1 − g² − x² − y² + 2gxy` of a pair at cosine `g` and a third
point at cosines `x, y` from it. -/
def det3R (x y g : ℝ) : ℝ := 1 - g ^ 2 - x ^ 2 - y ^ 2 + 2 * g * x * y

/-- **The vertex bound**: on the triangle `{x, y ≤ C, x + y ≥ s}` (`s ≤ 2C`) and for `g` in
`[α, β]` with `1 + g > 0`, `D(x, y, g)` is at least its least value at `(C, C)` and
`(C, s − C)` and `g ∈ {α, β}`. -/
theorem det3R_vertex {C s α β g x y : ℝ} (hg : 0 < 1 + g) (hαg : α ≤ g) (hgβ : g ≤ β)
    (hx : x ≤ C) (hy : y ≤ C) (hs : s ≤ x + y) :
    min (min (det3R C C α) (det3R C C β)) (min (det3R C (s - C) α) (det3R C (s - C) β)) ≤
      det3R x y g := by
  -- concavity in `u = x + y` along `|x − y| ≤ 2C − u`
  set u := x + y
  have hu : u ≤ 2 * C := by simp only [u]; linarith
  have hv : (x - y) ^ 2 ≤ (2 * C - u) ^ 2 := by
    have h1 : x - y ≤ 2 * C - u := by simp only [u]; linarith
    have h2 : -(2 * C - u) ≤ x - y := by simp only [u]; linarith
    nlinarith
  have hD : det3R x y g = 1 - g ^ 2 - u ^ 2 * (1 - g) / 2 - (x - y) ^ 2 * (1 + g) / 2 := by
    unfold det3R; simp only [u]; ring
  set φ : ℝ → ℝ := fun w => 1 - g ^ 2 - w ^ 2 * (1 - g) / 2 - (2 * C - w) ^ 2 * (1 + g) / 2
  have hφu : φ u ≤ det3R x y g := by
    rw [hD]; simp only [φ]; nlinarith
  have hφ2C : φ (2 * C) = det3R C C g := by simp only [φ]; unfold det3R; ring
  have hφs : φ s = det3R C (s - C) g := by simp only [φ]; unfold det3R; ring
  have hmin : min (φ s) (φ (2 * C)) ≤ φ u := by
    have hK : ∀ w, φ w = (1 - g ^ 2 - 2 * C ^ 2 * (1 + g)) + 2 * C * (1 + g) * w - w ^ 2 := by
      intro w; simp only [φ]; ring
    rcases le_total u (C * (1 + g)) with h | h
    · refine (min_le_left _ _).trans ?_
      rw [hK, hK]; nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [hK, hK]; nlinarith
  -- concavity in `g` at a fixed vertex
  have hg_conc : ∀ X Y : ℝ, min (det3R X Y α) (det3R X Y β) ≤ det3R X Y g := by
    intro X Y
    rcases le_total g (X * Y) with h | h
    · refine (min_le_left _ _).trans ?_
      unfold det3R; nlinarith
    · refine (min_le_right _ _).trans ?_
      unfold det3R; nlinarith
  have e1 := hg_conc C C
  have e2 := hg_conc C (s - C)
  rw [hφ2C, hφs] at hmin
  refine le_trans ?_ (hmin.trans hφu)
  rcases le_total (det3R C (s - C) g) (det3R C C g) with h | h
  · rw [min_eq_left h]
    exact (min_le_right _ _).trans e2
  · rw [min_eq_right h]
    exact (min_le_left _ _).trans e1

/-- **`lem:tau-floor` (pass-7c label) on one piece, over reals.** For a pair of cosine
`g ∈ [α, β]` (`1 + α > 0`, `g < 1`) and a third point at cosines `x, y ≤ C` (`C ≥ 0`) with
`c² > 0`, put `ν = 1 − 2C/(1 + α)`. If `ν ≥ 0` and `f ≤ ν`, or `ν < 0`, `f ≤ 0`, `0 < Dm` and
`ν²Δ ≤ f²Dm` with `Dm` below the determinant at the vertices and `Δ ≥ 1 − g²`, then
`f ≤ τ = (1 − (x + y)/(1 + g))/c`. -/
theorem tauFloor_real {C α β g x y f Dm Δ : ℝ} (hC : 0 ≤ C) (hα1 : 0 < 1 + α) (hαg : α ≤ g)
    (hgβ : g ≤ β) (hg1 : g < 1) (hx : x ≤ C) (hy : y ≤ C) (hc : 0 < c2Of g x y)
    (hDm : Dm ≤ min (min (det3R C C α) (det3R C C β))
      (min (det3R C (1 + α - C) α) (det3R C (1 + α - C) β)))
    (hΔ : 1 - g ^ 2 ≤ Δ)
    (hcond : (0 ≤ 1 - 2 * C / (1 + α) ∧ f ≤ 1 - 2 * C / (1 + α)) ∨
      (1 - 2 * C / (1 + α) < 0 ∧ f ≤ 0 ∧ 0 < Dm ∧
        (1 - 2 * C / (1 + α)) ^ 2 * Δ ≤ f ^ 2 * Dm)) :
    f ≤ tauOf g x y := by
  set ν := 1 - 2 * C / (1 + α)
  have hg0 : 0 < 1 + g := by linarith
  have hg2 : 0 < 1 - g := by linarith
  set c := √(c2Of g x y)
  have hcpos : 0 < c := Real.sqrt_pos.2 hc
  have hc1 : c ≤ 1 := Real.sqrt_le_one.2 (c2Of_le_one hg0 hg2)
  set num := 1 - (x + y) / (1 + g)
  have hτ : tauOf g x y = num / c := rfl
  have hnum : ν ≤ num := by
    have h2C : 2 * C / (1 + g) ≤ 2 * C / (1 + α) :=
      div_le_div_of_nonneg_left (by linarith) hα1 (by linarith)
    have hxy : (x + y) / (1 + g) ≤ 2 * C / (1 + g) :=
      div_le_div_of_nonneg_right (by linarith) hg0.le
    simp only [ν, num]; linarith
  rw [hτ]
  rcases hcond with ⟨hν0, hf⟩ | ⟨hν0, hf0, hDm0, hineq⟩
  · -- `ν ≥ 0`: `τ ≥ num ≥ ν ≥ f`
    have : num ≤ num / c := by rw [le_div_iff₀ hcpos]; nlinarith
    linarith
  · rcases le_total 0 num with hn | hn
    · exact hf0.trans (div_nonneg hn hcpos.le)
    -- `num < 0`: the third point lies in the triangle, and `c² ≥ Dm/Δ`
    have hsum : 1 + α ≤ x + y := by
      have : 1 ≤ (x + y) / (1 + g) := by simp only [num] at hn; linarith
      rw [le_div_iff₀ hg0] at this; linarith
    have hdet := det3R_vertex (C := C) (s := 1 + α) hg0 hαg hgβ hx hy hsum
    have hdet' : Dm ≤ det3R x y g := hDm.trans hdet
    have hgg : 0 < 1 - g ^ 2 := by nlinarith
    have hc2 : c2Of g x y = det3R x y g / (1 - g ^ 2) := by unfold c2Of det3R; ring_nf
    have hΔ0 : 0 < Δ := hgg.trans_le hΔ
    have hcc : Dm ≤ c ^ 2 * Δ := by
      rw [Real.sq_sqrt hc.le, hc2]
      calc Dm ≤ det3R x y g := hdet'
        _ = det3R x y g / (1 - g ^ 2) * (1 - g ^ 2) := by field_simp
        _ ≤ det3R x y g / (1 - g ^ 2) * Δ := by
          apply mul_le_mul_of_nonneg_left hΔ
          exact div_nonneg (hDm0.le.trans hdet') hgg.le
    -- `f² c² ≥ ν²`, so `(−f) c ≥ −ν`, so `f ≤ ν/c ≤ num/c`
    have hsq : ν ^ 2 ≤ (f * c) ^ 2 := by
      have h1 : ν ^ 2 * Δ ≤ f ^ 2 * (c ^ 2 * Δ) :=
        hineq.trans (mul_le_mul_of_nonneg_left hcc (sq_nonneg f))
      have h2 : ν ^ 2 * Δ ≤ (f * c) ^ 2 * Δ := by nlinarith
      exact le_of_mul_le_mul_right h2 hΔ0
    have hfc : f * c ≤ ν := by
      have hfc0 : f * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hf0 hcpos.le
      nlinarith [sq_nonneg (f * c - ν), sq_nonneg (f * c + ν)]
    have : f ≤ ν / c := by rw [le_div_iff₀ hcpos]; linarith
    exact this.trans (div_le_div_of_nonneg_right hnum hcpos.le)

/-! ## The τ-floor check over integers -/

private lemma aux_ts_cap : ((gramCap : ℚ) : ℝ) = ((gramCapNum : Int) : ℝ) / (2 : ℝ) ^ 22 := by
  unfold gramCap gramCapNum; push_cast; norm_num

/-- `dqI` is `Q³ D` at `(X/Q, Y/Q, G/Q)`. -/
theorem dqI_real {Q G X Y : Int} (hQ : (Q : ℝ) ≠ 0) :
    ((dqI Q G X Y : Int) : ℝ) / (Q : ℝ) ^ 3 = det3R ((X : ℝ) / Q) ((Y : ℝ) / Q) ((G : ℝ) / Q) := by
  unfold dqI det3R; push_cast; field_simp; ring

/-- **One piece of the τ-floor check is sound** (`lem:tau-floor`, pass-7c label): for a pair
cosine `g ∈ [a, b]/2^p` (`a ≥ 1 − 2^p`, `g < 1`) and a third point at cosines `x, y ≤ gramCap`
with `c² > 0`, `f/2^p ≤ τ`. -/
theorem tauFloorPiece_sound {p : Nat} {f a b : Int} (h : tauFloorPiece p f a b = true)
    (ha : 1 - twoPow p ≤ a) {g x y : ℝ} (hag : (a : ℝ) / 2 ^ p ≤ g) (hgb : g ≤ (b : ℝ) / 2 ^ p)
    (hg1 : g < 1) (hx : x ≤ (gramCap : ℝ)) (hy : y ≤ (gramCap : ℝ)) (hc : 0 < c2Of g x y) :
    (f : ℝ) / 2 ^ p ≤ tauOf g x y := by
  have hT : (0 : ℝ) < 2 ^ p := twoPow_cast_pos p
  set T : ℝ := (2 : ℝ) ^ p with hTdef
  set Cd : ℝ := (2 : ℝ) ^ 22 with hCddef
  have hCd : (0 : ℝ) < Cd := by positivity
  set Cn : ℝ := ((gramCapNum : Int) : ℝ) with hCndef
  have hCn : Cn = 3145729 := by simp [Cn, gramCapNum]
  set C : ℝ := (gramCap : ℝ)
  have hCC : C = Cn / Cd := aux_ts_cap
  have hC0 : 0 ≤ C := by rw [hCC, hCn]; positivity
  have haT : (1 : ℝ) ≤ T + a := by
    have : ((1 - twoPow p : Int) : ℝ) ≤ a := by exact_mod_cast ha
    push_cast at this; rw [twoPow_cast] at this; linarith
  set α : ℝ := (a : ℝ) / T
  set β : ℝ := (b : ℝ) / T
  have hα1 : 0 < 1 + α := by
    have : 1 + α = (T + a) / T := by simp only [α]; field_simp
    rw [this]; exact div_pos (by linarith) hT
  set Nr : ℝ := Cd * (T + a) - 2 * Cn * T
  set Dnr : ℝ := Cd * (T + a)
  have hDn : 0 < Dnr := by simp only [Dnr]; nlinarith
  have hν : 1 - 2 * C / (1 + α) = Nr / Dnr := by
    rw [hCC]; simp only [α, Nr, Dnr]; field_simp
  set Q : ℝ := Cd * T
  have hQ : 0 < Q := by positivity
  have hcastQ : (((twoPow 22 * twoPow p : Int)) : ℝ) = Q := by
    simp only [Int.cast_mul, twoPow_cast, Q, Cd, T]
  -- the vertices, read through `dqI_real`
  have e1 : ((gramCapNum * twoPow p : Int) : ℝ) / Q = C := by
    rw [hCC]; push_cast; simp only [Q, hTdef, hCddef, hCndef, twoPow_cast]; field_simp
  have e2 : ((twoPow 22 * (twoPow p + a) - gramCapNum * twoPow p : Int) : ℝ) / Q = 1 + α - C := by
    rw [hCC]; push_cast; simp only [Q, α, hTdef, hCddef, hCndef, twoPow_cast]; field_simp
  have ga : ((a * twoPow 22 : Int) : ℝ) / Q = α := by
    push_cast; simp only [Q, α, hTdef, hCddef, twoPow_cast]; field_simp
  have gb : ((b * twoPow 22 : Int) : ℝ) / Q = β := by
    push_cast; simp only [Q, β, hTdef, hCddef, twoPow_cast]; field_simp
  have hQ0 : ((twoPow 22 * twoPow p : Int) : ℝ) ≠ 0 := by rw [hcastQ]; exact hQ.ne'
  set Dm : ℝ := ((tfDmin p a b : Int) : ℝ) / Q ^ 3
  have hDm : Dm ≤ min (min (det3R C C α) (det3R C C β))
      (min (det3R C (1 + α - C) α) (det3R C (1 + α - C) β)) := by
    have hQ3 : (0 : ℝ) < Q ^ 3 := by positivity
    have key : ∀ G X Y : Int, tfDmin p a b ≤ dqI (twoPow 22 * twoPow p) G X Y →
        Dm ≤ det3R ((X : ℝ) / ((twoPow 22 * twoPow p : Int) : ℝ))
          ((Y : ℝ) / ((twoPow 22 * twoPow p : Int) : ℝ))
          ((G : ℝ) / ((twoPow 22 * twoPow p : Int) : ℝ)) := by
      intro G X Y hle
      rw [← dqI_real hQ0, hcastQ]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hQ3.le
    have hm : tfDmin p a b = min (min (min (dqI (twoPow 22 * twoPow p) (a * twoPow 22)
        (gramCapNum * twoPow p) (gramCapNum * twoPow p)) (dqI (twoPow 22 * twoPow p)
        (b * twoPow 22) (gramCapNum * twoPow p) (gramCapNum * twoPow p)))
        (min (dqI (twoPow 22 * twoPow p) (a * twoPow 22) (gramCapNum * twoPow p)
          (twoPow 22 * (twoPow p + a) - gramCapNum * twoPow p))
          (dqI (twoPow 22 * twoPow p) (b * twoPow 22) (gramCapNum * twoPow p)
          (twoPow 22 * (twoPow p + a) - gramCapNum * twoPow p))))
        (min (dqI (twoPow 22 * twoPow p) (a * twoPow 22)
          (twoPow 22 * (twoPow p + a) - gramCapNum * twoPow p) (gramCapNum * twoPow p))
          (dqI (twoPow 22 * twoPow p) (b * twoPow 22)
          (twoPow 22 * (twoPow p + a) - gramCapNum * twoPow p) (gramCapNum * twoPow p))) := by
      unfold tfDmin; simp only [imin_eq]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · have := key _ _ _ (hm ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      rwa [hcastQ, e1, ga] at this
    · have := key _ _ _ (hm ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      rwa [hcastQ, e1, gb] at this
    · have := key _ _ _ (hm ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rwa [hcastQ, e1, e2, ga] at this
    · have := key _ _ _ (hm ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      rwa [hcastQ, e1, e2, gb] at this
  set Δ : ℝ := ((tfDelta p a b : Int) : ℝ) / T ^ 2
  have hΔ : 1 - g ^ 2 ≤ Δ := by
    simp only [Δ]
    unfold tfDelta
    split_ifs with hz
    · push_cast; rw [twoPow_cast]; field_simp; nlinarith
    · rw [isub_eq, imin_eq]; push_cast; rw [twoPow_cast]
      simp only [Bool.and_eq_true, ile_iff, not_and_or, not_le] at hz
      have hgm : min ((a : ℝ) * a) (b * b) ≤ g ^ 2 * T ^ 2 := by
        rcases hz with hz | hz
        · have h0 : (0 : ℝ) < a := by exact_mod_cast hz
          have : (a : ℝ) ≤ g * T := by rw [← div_le_iff₀ hT]; exact hag
          exact (min_le_left _ _).trans (by nlinarith)
        · have h0 : (b : ℝ) < 0 := by exact_mod_cast hz
          have : g * T ≤ (b : ℝ) := by rw [← le_div_iff₀ hT]; exact hgb
          exact (min_le_right _ _).trans (by nlinarith)
      rw [le_div_iff₀ (by positivity)]; nlinarith
  refine tauFloor_real hC0 hα1 hag hgb hg1 hx hy hc hDm hΔ ?_
  rw [hν]
  unfold tauFloorPiece at h
  simp only at h
  split_ifs at h with hN
  · left
    rw [ile_iff] at hN h
    have hN' : (0 : ℝ) ≤ Nr := by
      have : ((0 : Int) : ℝ) ≤
          ((twoPow 22 * (twoPow p + a) - 2 * gramCapNum * twoPow p : Int) : ℝ) := by
        exact_mod_cast hN
      push_cast at this; rw [twoPow_cast, twoPow_cast] at this; simpa [Nr, Cd, Cn, T] using this
    have h' : ((f * (twoPow 22 * (twoPow p + a)) : Int) : ℝ) ≤
        (((twoPow 22 * (twoPow p + a) - 2 * gramCapNum * twoPow p) * twoPow p : Int) : ℝ) := by
      exact_mod_cast h
    push_cast at h'; rw [twoPow_cast, twoPow_cast] at h'
    refine ⟨div_nonneg hN' hDn.le, ?_⟩
    rw [div_le_div_iff₀ hT hDn]
    simp only [Nr, Dnr, Cd, Cn, T]; linarith
  · right
    simp only [Bool.and_eq_true, ile_iff] at h hN
    obtain ⟨⟨hf0, hd1⟩, hbig⟩ := h
    have hNr : Nr < 0 := by
      have : ((twoPow 22 * (twoPow p + a) - 2 * gramCapNum * twoPow p : Int) : ℝ) < 0 := by
        exact_mod_cast (by omega : twoPow 22 * (twoPow p + a) - 2 * gramCapNum * twoPow p < 0)
      push_cast at this; rw [twoPow_cast, twoPow_cast] at this; simpa [Nr, Cd, Cn, T] using this
    refine ⟨div_neg_of_neg_of_pos hNr hDn, div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hf0)
      hT.le, div_pos (by exact_mod_cast (by omega : (0 : Int) < tfDmin p a b)) (by positivity), ?_⟩
    have hb' : (((twoPow 22 * (twoPow p + a) - 2 * gramCapNum * twoPow p) *
        (twoPow 22 * (twoPow p + a) - 2 * gramCapNum * twoPow p) * tfDelta p a b *
        (twoPow 22 * twoPow p * (twoPow 22 * twoPow p) * (twoPow 22 * twoPow p)) : Int) : ℝ) ≤
        ((f * f * tfDmin p a b * (twoPow 22 * (twoPow p + a) * (twoPow 22 * (twoPow p + a))) :
          Int) : ℝ) := by exact_mod_cast hbig
    push_cast at hb'; rw [twoPow_cast, twoPow_cast] at hb'
    simp only [Δ, Dm]
    rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity)
      (by positivity)]
    simp only [Nr, Dnr, Q, Cd, Cn, T] at hb' ⊢
    nlinarith [hb', pow_pos hT 2, pow_pos hCd 3]

/-- **The τ-floor over a run of pieces** (`lem:tau-floor`, pass-7c label). -/
theorem tauFloorOk_sound {p : Nat} {f : Int} {g x y : ℝ} (hg1 : g < 1) (hx : x ≤ (gramCap : ℝ))
    (hy : y ≤ (gramCap : ℝ)) (hc : 0 < c2Of g x y) :
    ∀ (rest : List Int) (a b : Int), tauFloorOk p f (a :: b :: rest) = true →
      1 - twoPow p ≤ a → (a : ℝ) / 2 ^ p ≤ g → g ≤ (lastI (a :: b :: rest) : ℝ) / 2 ^ p →
      (f : ℝ) / 2 ^ p ≤ tauOf g x y
  | [], a, b, h, ha, hag, hgl => by
    simp only [tauFloorOk, Bool.and_eq_true] at h
    exact tauFloorPiece_sound h.2 ha hag hgl hg1 hx hy hc
  | c :: rest, a, b, h, ha, hag, hgl => by
    simp only [tauFloorOk, Bool.and_eq_true] at h
    obtain ⟨⟨hab, hp⟩, hr⟩ := h
    rw [ile_iff] at hab
    rcases le_total g ((b : ℝ) / 2 ^ p) with hgb | hgb
    · exact tauFloorPiece_sound hp ha hag hgb hg1 hx hy hc
    · exact tauFloorOk_sound hg1 hx hy hc rest b c hr (ha.trans hab) hgb hgl

/-- **The τ-floor over a cell of pair cosines `G`** (`lem:tau-floor`, pass-7c label): every pair
cosine `g ∈ G` with `g < 1` and third point at cosines `x, y ≤ gramCap` with `c² > 0` has
`τ ≥ f/2^p`. -/
theorem tauFloorCover_sound {p : Nat} {f : Int} {G : DI} {bps : List Int}
    (h : tauFloorCover p f G bps = true) {g x y : ℝ} (hg : Mem p G g) (hg1 : g < 1)
    (hx : x ≤ (gramCap : ℝ)) (hy : y ≤ (gramCap : ℝ)) (hc : 0 < c2Of g x y) :
    (f : ℝ) / 2 ^ p ≤ tauOf g x y := by
  have h2p := twoPow_cast_pos p
  rcases bps with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [tauFloorCover] at h
  · simp [tauFloorCover, tauFloorOk] at h
  simp only [tauFloorCover, Bool.and_eq_true, ile_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩ := h
  rw [isub_eq] at h2
  exact tauFloorOk_sound hg1 hx hy hc rest a b h5 (by omega)
    (((div_le_div_iff_of_pos_right h2p).2 (by exact_mod_cast h1)).trans hg.1)
    (hg.2.trans ((div_le_div_iff_of_pos_right h2p).2 (by exact_mod_cast h3)))

/-! ## The parameter cover -/

/-- A parameter tuple `(τ, τ′, cos θ)` in a box. -/
def Box4.Mem (p : Nat) (B : Box4) (τk τl z : ℝ) : Prop :=
  B.tk.Mem p τk ∧ B.tl.Mem p τl ∧ (B.cLo : ℝ) / 2 ^ p ≤ z ∧ z ≤ (B.cHi : ℝ) / 2 ^ p

theorem optEq_eq {a b : Option Int} (h : optEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [optEq]

theorem Box4.eq_of_beq {A B : Box4} (h : A.beq B = true) : A = B := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := A
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := B
  simp only [Box4.beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [optEq_eq h1, optEq_eq h2, optEq_eq h3, optEq_eq h4, h5, h6]

/-- A tuple of a box lies in one of its two halves. -/
theorem Box4.mem_split {p : Nat} {B : Box4} {τk τl z : ℝ} (k v : Int) (h : B.Mem p τk τl z) :
    (B.split k v).1.Mem p τk τl z ∨ (B.split k v).2.Mem p τk τl z := by
  obtain ⟨⟨k1, k2⟩, ⟨l1, l2⟩, hc1, hc2⟩ := h
  unfold Box4.split
  split_ifs
  · rcases le_total τk ((v : ℝ) / 2 ^ p) with hv | hv
    · exact Or.inl ⟨⟨k1, fun w hw => by cases hw; exact hv⟩, ⟨l1, l2⟩, hc1, hc2⟩
    · exact Or.inr ⟨⟨fun w hw => by cases hw; exact hv, k2⟩, ⟨l1, l2⟩, hc1, hc2⟩
  · rcases le_total τl ((v : ℝ) / 2 ^ p) with hv | hv
    · exact Or.inl ⟨⟨k1, k2⟩, ⟨l1, fun w hw => by cases hw; exact hv⟩, hc1, hc2⟩
    · exact Or.inr ⟨⟨k1, k2⟩, ⟨fun w hw => by cases hw; exact hv, l2⟩, hc1, hc2⟩
  · rcases le_total z ((v : ℝ) / 2 ^ p) with hv | hv
    · exact Or.inl ⟨⟨k1, k2⟩, ⟨l1, l2⟩, hc1, hv⟩
    · exact Or.inr ⟨⟨k1, k2⟩, ⟨l1, l2⟩, hv, hc2⟩

/-- **The split tree covers**: every tuple of a box of the stack lies in a shipped leaf. -/
theorem coverMatch_sound {p : Nat} (xs : List Int) (S Ls : List Box4)
    (h : coverMatch xs S Ls = true) :
    ∀ B ∈ S, ∀ τk τl z, B.Mem p τk τl z → ∃ L ∈ Ls, L.Mem p τk τl z := by
  induction xs, S, Ls using coverMatch.induct with
  | case1 => intro B hB; simp at hB
  | case2 rest B S L Ls ih =>
    simp only [coverMatch, Bool.and_eq_true] at h
    obtain ⟨hBL, hr⟩ := h
    intro B' hB' τk τl z hm
    rcases List.mem_cons.1 hB' with rfl | hB'
    · exact ⟨L, List.mem_cons_self .., Box4.eq_of_beq hBL ▸ hm⟩
    · obtain ⟨L', hL', hm'⟩ := ih hr B' hB' τk τl z hm
      exact ⟨L', List.mem_cons_of_mem _ hL', hm'⟩
  | case3 k v rest B S Ls ih =>
    simp only [coverMatch] at h
    intro B' hB' τk τl z hm
    rcases List.mem_cons.1 hB' with rfl | hB'
    · rcases Box4.mem_split k v hm with hm | hm
      · exact ih h _ (List.mem_cons_self ..) τk τl z hm
      · exact ih h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) τk τl z hm
    · exact ih h B' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB')) τk τl z hm
  | case4 => simp_all [coverMatch]

/-! ## A cell -/

/-- **One table cell `[l, h)` with value `v` is a valid rate floor on its angles**: `v/2^p ≤ R^Ψ_q`
on every pair `q` with angle in `[l, h)/2^p` of every unit (H3) 4-code of `E 5` whose angles are
all at least `gminP55`. -/
def CellValid (p : ℕ) (l h v : Int) : Prop :=
  ∀ X : Fin 4 → E 5, (∀ i, ‖X i‖ = 1) → GP3 X → (∀ i j, i ≠ j → gminP55 ≤ angle (X i) (X j)) →
    ∀ q, (l : ℝ) / 2 ^ p ≤ angle (X (pairI q)) (X (pairJ q)) →
      angle (X (pairI q)) (X (pairJ q)) < (h : ℝ) / 2 ^ p → (v : ℝ) / 2 ^ p ≤ rateB X q

private lemma aux_ts_arccos_clamp (c : ℝ) : Real.arccos (max (-1) (min c 1)) = Real.arccos c := by
  rcases le_total c (-1) with h | h
  · rw [show max (-1) (min c 1) = -1 by
      rw [min_eq_left (by linarith)]; exact max_eq_left h, Real.arccos_of_le_neg_one h,
      Real.arccos_neg_one]
  rcases le_total 1 c with h' | h'
  · rw [show max (-1) (min c 1) = 1 by rw [min_eq_right h']; exact max_eq_right (by norm_num),
      Real.arccos_of_one_le h', Real.arccos_one]
  · rw [min_eq_left h', max_eq_right h]

/-- `rateParB` reads `cos θ` only through `arccos`, so clamping it to `[−1, 1]` changes nothing. -/
theorem rateParB_clamp (g a b c : ℝ) : rateParB g a b (max (-1) (min c 1)) = rateParB g a b c := by
  rw [rateParB_eq, rateParB_eq]
  have : lam4 g a b (max (-1) (min c 1)) = lam4 g a b c := by
    funext x; unfold lam4; rw [aux_ts_arccos_clamp]
  rw [this]

private lemma aux_ts_inner_le {a b : E 5} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : gminP55 ≤ angle a b) :
    ⟪a, b⟫ ≤ (gramCap : ℝ) := by
  have hc := InnerProductGeometry.cos_angle a b
  rw [ha, hb, mul_one, div_one] at hc
  rw [← hc]
  have hq : ((gramCap : ℚ) : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    unfold gramCap; push_cast; constructor <;> norm_num
  calc Real.cos (angle a b) ≤ Real.cos gminP55 :=
        Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (angle_le_pi a b) h
    _ = (gramCap : ℝ) := Real.cos_arccos hq.1 hq.2

private lemma aux_ts_pair_ne (q : Fin 6) : pairI q ≠ pairK q ∧ pairJ q ≠ pairK q ∧
    pairI q ≠ pairL q ∧ pairJ q ≠ pairL q := by
  fin_cases q <;> decide

/-- (H3) read on the two triples of pair `q`. -/
theorem gp3_pair4 {X : Fin 4 → E 5} (h : GP3 X) (q : Fin 6) :
    LinearIndependent ℝ ![X (pairI q), X (pairJ q), X (pairK q)] ∧
      LinearIndependent ℝ ![X (pairI q), X (pairJ q), X (pairL q)] := by
  have h012 := h 0 1 2 (by decide) (by decide)
  have h013 := h 0 1 3 (by decide) (by decide)
  have h023 := h 0 2 3 (by decide) (by decide)
  have h123 := h 1 2 3 (by decide) (by decide)
  have sw : ∀ {a b c : E 5}, LinearIndependent ℝ ![a, b, c] → LinearIndependent ℝ ![a, c, b] :=
    fun {a b c} hl => by
      have := hl.comp ![0, 2, 1] (by decide)
      convert this using 1; funext i; fin_cases i <;> rfl
  have rot : ∀ {a b c : E 5}, LinearIndependent ℝ ![a, b, c] → LinearIndependent ℝ ![b, c, a] :=
    fun {a b c} hl => by
      have := hl.comp ![1, 2, 0] (by decide)
      convert this using 1; funext i; fin_cases i <;> rfl
  fin_cases q
  · exact ⟨h012, h013⟩
  · exact ⟨sw h012, h023⟩
  · exact ⟨sw h013, sw h023⟩
  · exact ⟨rot h012, h123⟩
  · exact ⟨rot h013, sw h123⟩
  · exact ⟨rot h023, rot h123⟩

/-- **A cell whose τ-floor and cover check, and whose leaves all check, is valid.** -/
theorem cellValid_of_cert {p sl : ℕ} {l h v : Int} {f : Option Int} {bps tree grid : List Int}
    {leaves : List Box4} (hc : tableCellOk p l h f bps tree leaves = true)
    (hleaf : ∀ B ∈ leaves, leaf4Chk p sl (cellG p l h) grid v B = true) : CellValid p l h v := by
  intro X hX hGP hang q hl hh
  have h2p := twoPow_cast_pos p
  simp only [tableCellOk, Bool.and_eq_true, ile_iff] at hc
  obtain ⟨⟨hl0, hfl⟩, hcov⟩ := hc
  obtain ⟨n1, n2, n3, n4⟩ := aux_ts_pair_ne q
  set i := pairI q
  set j := pairJ q
  set γ := angle (X i) (X j)
  set g := ⟪X i, X j⟫
  have hgγ : Real.cos γ = g := by
    have hc := InnerProductGeometry.cos_angle (X i) (X j)
    rwa [hX i, hX j, mul_one, div_one] at hc
  have hγ0 : 0 ≤ γ := angle_nonneg _ _
  have hγπ : γ ≤ π := angle_le_pi _ _
  have hG : Mem p (cellG p l h) g := by
    rw [← hgγ]
    exact ⟨cosDn_le_cos hγ0 hh.le, cos_le_cosUp hl hγπ⟩
  obtain ⟨hk, hl'⟩ := gp3_pair4 hGP q
  obtain ⟨hg1, hg2, hck⟩ := gp3_facts (hX _) (hX _) (hX _) hk
  obtain ⟨-, -, hcl⟩ := gp3_facts (hX _) (hX _) (hX _) hl'
  have hgl1 : g < 1 := by linarith
  have xk := aux_ts_inner_le (hX i) (hX (pairK q)) (hang _ _ n1)
  have yk := aux_ts_inner_le (hX j) (hX (pairK q)) (hang _ _ n2)
  have xl := aux_ts_inner_le (hX i) (hX (pairL q)) (hang _ _ n3)
  have yl := aux_ts_inner_le (hX j) (hX (pairL q)) (hang _ _ n4)
  set τk := wallTau (X i) (X j) (X (pairK q))
  set τl := wallTau (X i) (X j) (X (pairL q))
  set z := max (-1) (min (wallCos (X i) (X j) (X (pairK q)) (X (pairL q))) 1)
  have hroot : (cellRoot p f).Mem p τk τl z := by
    have hfloor : ∀ fv, f = some fv → (fv : ℝ) / 2 ^ p ≤ τk ∧ (fv : ℝ) / 2 ^ p ≤ τl := by
      rintro fv rfl
      simp only at hfl
      exact ⟨tauFloorCover_sound hfl hG hgl1 xk yk hck, tauFloorCover_sound hfl hG hgl1 xl yl hcl⟩
    refine ⟨⟨fun w hw => (hfloor w hw).1, fun w hw => by cases hw⟩,
      ⟨fun w hw => (hfloor w hw).2, fun w hw => by cases hw⟩, ?_, ?_⟩
    · show ((isub 0 (twoPow p) : Int) : ℝ) / 2 ^ p ≤ z
      rw [isub_eq]; push_cast; rw [twoPow_cast, zero_sub, neg_div, div_self h2p.ne']
      exact le_max_left _ _
    · show z ≤ ((twoPow p : Int) : ℝ) / 2 ^ p
      rw [twoPow_cast, div_self h2p.ne']
      exact max_le (by norm_num) (min_le_right _ _)
  obtain ⟨L, hL, hm⟩ := coverMatch_sound _ _ _ hcov _ (List.mem_singleton_self _) τk τl z hroot
  have hlc := hleaf L hL
  unfold leaf4Chk at hlc
  rcases hr : rate4Lo p sl (cellG p l h) L.tk L.tl L.cLo L.cHi grid with _ | R
  · rw [hr] at hlc; simp at hlc
  rw [hr, ile_iff] at hlc
  have hR := rate4Lo_le hG hg1 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 hr
  have : rateB X q = rateParB g τk τl z := by rw [rateParB_clamp]; rfl
  rw [this]
  exact ((div_le_div_iff_of_pos_right h2p).2 (by exact_mod_cast hlc)).trans hR

/-! ## The table -/

/-- On consecutive cells starting at `e₀`, every angle before the last end lies in a cell, and
`tableFun` takes that cell's value there. -/
theorem tableFun_cell {p : ℕ} (tab : List Int) (e0 e : Int) (h : tabEndFrom e0 tab = some e)
    (γ : ℝ) (h0 : (e0 : ℝ) / 2 ^ p ≤ γ) (h1 : γ < (e : ℝ) / 2 ^ p) :
    ∃ c ∈ tabCells tab, (c.1 : ℝ) / 2 ^ p ≤ γ ∧ γ < (c.2.1 : ℝ) / 2 ^ p ∧
      tableFun p tab γ = (c.2.2 : ℝ) / 2 ^ p := by
  induction e0, tab using tabEndFrom.induct generalizing γ with
  | case1 e0 =>
    simp only [tabEndFrom, Option.some.injEq] at h
    subst h; exact absurd h1 (not_lt.2 h0)
  | case2 e0 l hh v rest hc ih =>
    simp only [tabEndFrom, if_pos hc] at h
    simp only [Bool.and_eq_true, ile_iff] at hc
    have hl : e0 = l := le_antisymm hc.1.1 hc.1.2
    subst hl
    rcases lt_or_ge γ ((hh : ℝ) / 2 ^ p) with hγ | hγ
    · refine ⟨(e0, hh, v), List.mem_cons_self .., h0, hγ, ?_⟩
      simp only [tableFun, if_pos (And.intro h0 hγ)]
    · obtain ⟨c, hc', a1, a2, a3⟩ := ih h γ hγ h1
      refine ⟨c, List.mem_cons_of_mem _ hc', a1, a2, ?_⟩
      have hn : ¬((e0 : ℝ) / 2 ^ p ≤ γ ∧ γ < (hh : ℝ) / 2 ^ p) := fun hh' => not_lt.2 hγ hh'.2
      simp only [tableFun, if_neg hn]
      exact a3
  | case3 e0 l hh v rest hc =>
    simp only [tabEndFrom, if_neg hc] at h; exact absurd h (by simp)
  | case4 => simp [tabEndFrom] at h

/-- **`TableValid` from valid cells** (`lem:layer-box` `it:lb-table`'s hypothesis, pass-7c
label): a table whose consecutive cells run from at most `gminP55` to beyond `π`, every cell
valid, is a universal rate floor at the angle floor `gminP55`. -/
theorem tableValid_of_cert {p : ℕ} {tab : List Int} (hcov : tableCoverOk p tab = true)
    (hcells : ∀ c ∈ tabCells tab, CellValid p c.1 c.2.1 c.2.2) :
    TableValid gminP55 (tableFun p tab) := by
  intro X hX hGP hang q
  have h2p := twoPow_cast_pos p
  rcases tab with _ | ⟨l, rest⟩
  · simp [tableCoverOk] at hcov
  rcases he : tabEnd (l :: rest) with _ | e
  · simp [tableCoverOk, he] at hcov
  simp only [tableCoverOk, he, Bool.and_eq_true, ile_iff] at hcov
  obtain ⟨⟨hl0, hcap⟩, hpi⟩ := hcov
  -- the table starts at or below `gminP55`
  have hlpi : l ≤ (piI p).lo := by
    by_contra hn
    have hn' : ¬ (ile l (piI p).lo = true) := by rw [ile_iff]; exact hn
    have : cosDn p l = isub 0 (twoPow p) := by rw [cosDn, if_neg hn']
    rw [this, isub_eq] at hcap
    have h1 : (0 : Int) < gramCapNum := by unfold gramCapNum; norm_num
    have hA := twoPow_pos 22
    have hT := twoPow_pos p
    generalize twoPow 22 = A at hcap hA
    generalize twoPow p = B at hcap hT
    generalize gramCapNum = G at hcap h1
    linarith only [hcap, mul_pos h1 hT, mul_pos hT hA]
  have hl0' : (0 : ℝ) ≤ (l : ℝ) / 2 ^ p := div_nonneg (by exact_mod_cast hl0) h2p.le
  have hlπ : (l : ℝ) / 2 ^ p ≤ π :=
    ((div_le_div_iff_of_pos_right h2p).2 (by exact_mod_cast hlpi)).trans (mem_piI p).1
  have hcosl : (gramCap : ℝ) ≤ Real.cos ((l : ℝ) / 2 ^ p) := by
    refine le_trans ?_ (cosDn_le_cos hl0' le_rfl)
    have hc : ((gramCapNum * twoPow p : Int) : ℝ) ≤ ((cosDn p l * twoPow 22 : Int) : ℝ) := by
      exact_mod_cast hcap
    push_cast at hc
    rw [twoPow_cast, twoPow_cast] at hc
    rw [aux_ts_cap, div_le_div_iff₀ (by positivity) h2p]
    linarith
  have hlg : (l : ℝ) / 2 ^ p ≤ gminP55 := by
    have := Real.arccos_le_arccos hcosl
    rwa [Real.arccos_cos hl0' hlπ] at this
  have hpq : pairI q ≠ pairJ q := (pair_complement q).2.1.ne
  set γ := angle (X (pairI q)) (X (pairJ q))
  have hγ1 : (l : ℝ) / 2 ^ p ≤ γ := hlg.trans (hang _ _ hpq)
  have hγ2 : γ < (e : ℝ) / 2 ^ p := by
    refine (angle_le_pi _ _).trans_lt (lt_of_lt_of_le ((mem_piI p).2.trans_lt ?_) le_rfl)
    rw [div_lt_div_iff_of_pos_right h2p]; exact_mod_cast (by omega : (piI p).hi < e)
  have hend : tabEndFrom l (l :: rest) = some e := by
    have hll : ile l l = true := (ile_iff _ _).2 le_rfl
    rcases rest with _ | ⟨hh, _ | ⟨v, rest'⟩⟩
    · simp [tabEnd] at he
    · simp [tabEnd] at he
    · simp only [tabEnd] at he
      simp only [tabEndFrom, hll, Bool.true_and]
      exact he
  obtain ⟨c, hc, a1, a2, a3⟩ := tableFun_cell _ _ _ hend γ hγ1 hγ2
  rw [a3]
  exact hcells c hc X hX hGP hang q a1 a2

end Sausage.Small.P55
