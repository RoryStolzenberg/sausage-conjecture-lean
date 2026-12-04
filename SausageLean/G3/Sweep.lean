import SausageLean.G3.Bridge
import SausageLean.G3.Stage1

/-!
# The sweep: stage 1 on the corner cube, stage 2 where it fails, and the assembly of `lem:gamma3-cert`
(lane `leang3`)

STATUS: LIVE — lane `leang3`, 2026-10-07.

The certificate's pieces, each a separate `decide +kernel` declaration in the generated files:

* `walkV … Ls` — `Gamma3Gen.lean`'s acute walk, VERIFYING the claimed per-panel lower bounds
  `Ls : List Int` of `4π F` (`Ls.getD k 0 ≤ fLoAcute` at the `k`-th panel start); so the list,
  a literal of the generated file, may be used by every other declaration.
* `obtCheck … ObtL` — the obtuse range: `ObtL ≤ obtMin` and its guards.
* `chunkOK … (a, b, c) j S` — on the stage-2 box triple `(a, b, c)` (box `a` is the union of
  `Q` consecutive acute panels), rows `[j rc, (j + 1) rc)` of the cell grid sum to at least `S`.
* `finalOK …` — the cheap bookkeeping: the outside condition `2 L_min + M > 0`, and for every
  sorted box triple `a ≤ b ≤ c < nc` either `Σ L_box > 0` or the triple is in `Done` with
  `Σ L_box + K.lo (Σ_j S_j)⁺ / 2^p > 0`.

TESTED INEQUALITIES, IN WORDS: every triple of pairwise angles in `[γ₀, π]`, sorted, either has
its largest angle at or beyond `γ_c` and then `twice the smallest panel bound plus the smallest
bound beyond γ_c is GREATER THAN ZERO`, or lies in a box triple of the corner cube where `the sum
of the three box bounds` — plus, for a `Done` triple, `K times the certified cell sum` — `is
GREATER THAN ZERO`. Both say `4π 𝔐(E, 2) > 0`.

`Mnear_pos_of_cert` assembles: `𝔐 = Σ F + K (R − θ₃)` with `R − θ₃ ≥ 0` (stage 1) or
`R − θ₃ = (∫∫ Ψ̃_d sin x) / 4π ≥ (chunk sums) / (4π · 2^p)` (stage 2, `G3/Bridge.lean`,
`G3/CellSound.lean`).
-/

open Real Sausage.Cert Sausage.Cert.DI MeasureTheory InnerProductGeometry Sausage
open scoped RealInnerProductSpace Real

namespace Sausage.G3

open Sausage.Cert1D

/-! ### The verifying walk and the obtuse check -/

/-- `walk3` verifying the claimed panel bounds `Ls` (`Ls.getD k 0 ≤ fLoAcute` at panel `k`). -/
def walkV (p m d : Nat) (K : DI) (h : Int) (n₀ P : Nat) (Ls : List Int) :
    Nat → Nat → Nat → Int → Int × Bool
  | 0, _, _, T => (T, false)
  | fuel + 1, lo, hi, T =>
    if hi ≤ lo then (T, true)
    else if hi = lo + 1 then
      let ok := if n₀ ≤ lo ∧ (lo - n₀) % P = 0 then
        ile (Ls.getD ((lo - n₀) / P) 0) (fLoAcute p K h lo P T) else true
      (T + boxLo2 p m d h lo, ok)
    else
      let r1 := walkV p m d K h n₀ P Ls fuel lo ((lo + hi) / 2) T
      let r2 := walkV p m d K h n₀ P Ls fuel ((lo + hi) / 2) hi r1.1
      (r2.1, r1.2 && r2.2)

theorem walkV_sound {p m d : Nat} (hd : 3 ≤ d) {K : DI} (hK : Mem p K (Sausage.K d))
    {h : Int} (hh : 0 < h) (n₀ P M : Nat) (hP : 0 < P) (Ls : List Int)
    (hend : ∀ i, n₀ ≤ i → (i - n₀) % P = 0 → i < M → 2 * ((i : ℝ) + P) * h / 2 ^ p ≤ π)
    (fuel : Nat) :
    ∀ (lo hi : Nat) (T : Int), lo ≤ hi → hi ≤ M → ((hi : ℝ) * h / 2 ^ p ≤ π / 4) →
      invT p d h lo T →
      (walkV p m d K h n₀ P Ls fuel lo hi T).2 = true →
      invT p d h hi (walkV p m d K h n₀ P Ls fuel lo hi T).1 ∧
        ∀ k, lo ≤ n₀ + k * P → n₀ + k * P < hi → PanelLB p d h (n₀ + k * P) P (Ls.getD k 0) := by
  induction fuel with
  | zero => intro lo hi T _ _ _ _ hw; simp [walkV] at hw
  | succ fuel ih =>
    intro lo hi T hlh hM hbox hT hw
    have h2p := twoPow_cast_pos p
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    by_cases hle : hi ≤ lo
    · have : hi = lo := le_antisymm hle hlh
      subst this
      rw [walkV, if_pos le_rfl]
      exact ⟨hT, fun k h1 h2 => by omega⟩
    · by_cases heq : hi = lo + 1
      · subst heq
        rw [walkV, if_neg hle, if_pos rfl] at hw ⊢
        have hbox' : ((lo : ℝ) + 1) * h / 2 ^ p ≤ π / 4 := by push_cast at hbox; exact hbox
        refine ⟨invT_step2 hd hh hbox' hT, fun k h1 h2 => ?_⟩
        have hk : n₀ + k * P = lo := by omega
        have hs : n₀ ≤ lo ∧ (lo - n₀) % P = 0 := by
          refine ⟨by omega, ?_⟩
          rw [← hk, Nat.add_sub_cancel_left, Nat.mul_mod_left]
        rw [if_pos hs] at hw
        have hkk : (lo - n₀) / P = k := by
          rw [← hk, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hP]
        rw [hkk] at hw
        have hle' := (ile_iff _ _).1 hw
        have hbox0 : (lo : ℝ) * h / 2 ^ p ≤ π / 4 := by
          refine le_trans ?_ hbox'
          apply div_le_div_of_nonneg_right _ h2p.le
          nlinarith
        have hpl := fLoAcute_sound hd hK hh hT hbox0 (hend lo hs.1 hs.2 (by omega))
        rw [hk]
        intro γ hγa hγb
        refine le_trans ?_ (hpl γ hγa hγb)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle') h2p.le
      · rw [walkV, if_neg hle, if_neg heq] at hw ⊢
        simp only [Bool.and_eq_true] at hw
        have hmid1 : lo ≤ (lo + hi) / 2 := by omega
        have hmid2 : (lo + hi) / 2 ≤ hi := by omega
        have hmid : (((lo + hi) / 2 : Nat) : ℝ) * h / 2 ^ p ≤ π / 4 := by
          refine le_trans ?_ hbox
          apply div_le_div_of_nonneg_right _ h2p.le
          apply mul_le_mul_of_nonneg_right _ hhr.le
          exact_mod_cast hmid2
        obtain ⟨hT1, hP1⟩ := ih lo ((lo + hi) / 2) T hmid1 (by omega) hmid hT hw.1
        obtain ⟨hT2, hP2⟩ := ih ((lo + hi) / 2) hi _ hmid2 hM hbox hT1 hw.2
        refine ⟨hT2, fun k h1 h2 => ?_⟩
        by_cases hk' : n₀ + k * P < (lo + hi) / 2
        · exact hP1 k h1 hk'
        · exact hP2 k (by omega) h2

/-- The obtuse check: `ObtL ≤ obtMin` and the guards. -/
def obtCheck (p m : Nat) (K : DI) (W : Int) (lo hi : Nat) (ObtL : Int) : Bool :=
  let r := obtMin p m K W 64 lo hi
  r.2 && ile ObtL r.1

/-! ### Panel and box bookkeeping -/

/-- `min_{q ≤ n} f (start + q · step)`. -/
def minIdx (f : Nat → Int) (start step : Nat) : Nat → Int
  | 0 => f start
  | n + 1 => imin (minIdx f start step n) (f (start + (n + 1) * step))

theorem minIdx_le (f : Nat → Int) (start step : Nat) :
    ∀ n q, q ≤ n → minIdx f start step n ≤ f (start + q * step) := by
  intro n
  induction n with
  | zero => intro q hq; interval_cases q; simp [minIdx]
  | succ n ih =>
    intro q hq
    rw [minIdx, imin_eq]
    rcases Nat.lt_or_ge q (n + 1) with h | h
    · exact (min_le_left _ _).trans (ih q (by omega))
    · have : q = n + 1 := by omega
      subst this
      exact min_le_right _ _

/-- The bound of box `a` (panels `aQ, …, aQ + Q − 1`), `Q ≥ 1`. -/
def boxL (Ls : List Int) (Q a : Nat) : Int := minIdx (fun k => Ls.getD k 0) (a * Q) 1 (Q - 1)

/-- The `γ`-interval of box `a` (at scale `p`). -/
def boxG (h : Int) (n₀ P Q a : Nat) : DI :=
  ⟨2 * ((n₀ + a * Q * P : Nat) : Int) * h, 2 * ((n₀ + (a + 1) * Q * P : Nat) : Int) * h⟩

/-- `Σ_{j < n} S j`. -/
def sumIdx (S : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumIdx S n + S n

/-! ### The stage-2 chunks -/

/-- Rows `[j rc, (j + 1) rc)` of the cell grid of the box triple `(a, b, c)` sum to at least `S`
(with the frame guard). -/
def chunkOK (p m d : Nat) (h : Int) (n₀ P Q : Nat) (hx hθ : Int) (nθ rc : Nat)
    (t : Nat × Nat × Nat) (j : Nat) (S : Int) : Bool :=
  let fr := frameOf p m (boxG h n₀ P Q t.1) (boxG h n₀ P Q t.2.1) (boxG h n₀ P Q t.2.2)
  let r := boxSum p m d fr.1 hx hθ nθ 64 (j * rc) ((j + 1) * rc)
  fr.2 && r.2 && ile S r.1

/-- All `nchunk` chunks of a box triple certified with the sums `S`. -/
def ChunkAll (p m d : Nat) (h : Int) (n₀ P Q : Nat) (hx hθ : Int) (nθ rc : Nat)
    (t : Nat × Nat × Nat) (S : Nat → Int) (nchunk : Nat) : Prop :=
  ∀ j, j < nchunk → chunkOK p m d h n₀ P Q hx hθ nθ rc t j (S j) = true

theorem chunkAll_zero (p m d : Nat) (h : Int) (n₀ P Q : Nat) (hx hθ : Int) (nθ rc : Nat)
    (t : Nat × Nat × Nat) (S : Nat → Int) :
    ChunkAll p m d h n₀ P Q hx hθ nθ rc t S 0 := fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem chunkAll_succ {p m d : Nat} {h : Int} {n₀ P Q : Nat} {hx hθ : Int} {nθ rc : Nat}
    {t : Nat × Nat × Nat} {S : Nat → Int} {n : Nat}
    (hn : ChunkAll p m d h n₀ P Q hx hθ nθ rc t S n)
    (hc : chunkOK p m d h n₀ P Q hx hθ nθ rc t n (S n) = true) :
    ChunkAll p m d h n₀ P Q hx hθ nθ rc t S (n + 1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
  · exact hn j hlt
  · exact hc

/-- The sums of a chunked box, as `List Int`. -/
def listS (l : List Int) : Nat → Int := fun j => l.getD j 0

/-! ### The final bookkeeping -/

/-- The final check: the outside condition and the sorted box triples (stage 1, or stage 2
through `Done`). -/
def finalOK (p : Nat) (K : DI) (N Q nc : Nat) (Ls : List Int) (ObtL : Int)
    (Done : List ((Nat × Nat × Nat) × List Int)) (nchunk : Nat) : Bool :=
  let f : Nat → Int := fun k => Ls.getD k 0
  let Lmin := imin (minIdx f 0 1 (N - 1)) ObtL
  let Mc := imin (minIdx f (nc * Q) 1 (N - nc * Q - 1)) ObtL
  ile 1 (2 * Lmin + Mc) &&
  (List.range nc).all fun a => (List.range nc).all fun b => (List.range nc).all fun c =>
    !(decide (a ≤ b) && decide (b ≤ c)) ||
    (let S := boxL Ls Q a + boxL Ls Q b + boxL Ls Q c
     ile 1 S ||
     (match Done.find? (fun e => decide (e.1 = (a, b, c))) with
      | some e => ile 1 (S + fdiv (K.lo * imax (sumIdx (listS e.2) nchunk) 0) (twoPow p))
      | none => false))

/-- The guards of the whole certificate: `gamma3Guards` (coverage of `[γ₀, π]` by the acute
walk and the obtuse range) plus the box, chunk and cell-grid guards. -/
def g3Guards (p m : Nat) (K : DI) (h : Int) (n₀ P N : Nat) (W : Int) (lo hi Q nc : Nat)
    (hx hθ : Int) (nθ rc nchunk : Nat) : Bool :=
  gamma3Guards p m K h n₀ P N W lo hi && ile 1 Q && ile 1 nc && decide (nc * Q ≤ N) &&
    ile (2 * ((n₀ + nc * Q * P : Nat) : Int) * h) (piI p).lo &&
    ile 1 hx && ile 1 hθ && ile 2 rc && ile 1 nchunk &&
    ile (2 * ((nchunk * rc : Nat) : Int) * hx) (piI p).lo && ile ((nθ : Int) * hθ) (twoPiI p).lo

/-! ### Soundness of the pieces -/

/-- End guard (copy of `Gamma3Gen.lean`'s private lemma): `π.hi ≤ 4 M h` ⟹ `π/2 ≤ 2 M h / 2^p`. -/
private lemma aux_sw_end {p : Nat} {h : Int} {M : Nat}
    (hend : ile (piI p).hi (4 * (M : Int) * h) = true) :
    π / 2 ≤ 2 * (M : ℝ) * h / 2 ^ p := by
  have h2p := twoPow_cast_pos p
  have h' : ((piI p).hi : ℝ) ≤ ((4 * (M : Int) * h : Int) : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hend)
  push_cast at h'
  have := (mem_piI p).2
  rw [le_div_iff₀ h2p] at this
  rw [le_div_iff₀ h2p]
  linarith

/-- Box guard (copy): `4 M h ≤ π.lo` ⟹ `M h / 2^p ≤ π/4`. -/
private lemma aux_sw_box {p : Nat} {h : Int} {M : Nat}
    (hbox : ile (4 * (M : Int) * h) (piI p).lo = true) :
    (M : ℝ) * h / 2 ^ p ≤ π / 4 := by
  have h2p := twoPow_cast_pos p
  have h' : ((4 * (M : Int) * h : Int) : ℝ) ≤ ((piI p).lo : ℝ) := Int.cast_le.2 ((ile_iff _ _).1 hbox)
  push_cast at h'
  have := (mem_piI p).1
  rw [div_le_iff₀ h2p] at this
  rw [div_le_iff₀ h2p]
  linarith

/-- Start guard (copy): `cos(2 n₀ h / 2^p) ≥ 3/4` ⟹ `2 n₀ h / 2^p ≤ γ₀`. -/
private lemma aux_sw_start {p m : Nat} {h : Int} {n₀ : Nat}
    (hg0 : ile (3 * twoPow p) (4 * (cosC p m ⟨2 * n₀ * h, 2 * n₀ * h⟩).lo) = true)
    (hπ : 2 * (n₀ : ℝ) * h / 2 ^ p ≤ π) (h0 : 0 ≤ 2 * (n₀ : ℝ) * h / 2 ^ p) :
    2 * (n₀ : ℝ) * h / 2 ^ p ≤ gamma0 := by
  have h2p := twoPow_cast_pos p
  have hc := mem_cosC (p := p) (m := m) (X := ⟨2 * n₀ * h, 2 * n₀ * h⟩)
    (x := 2 * (n₀ : ℝ) * h / 2 ^ p) (by constructor <;> push_cast <;> exact le_rfl)
  have h34 : (3 : ℝ) / 4 ≤ Real.cos (2 * (n₀ : ℝ) * h / 2 ^ p) := by
    refine le_trans ?_ hc.1
    have h' : ((3 * twoPow p : Int) : ℝ) ≤ ((4 * (cosC p m ⟨2 * n₀ * h, 2 * n₀ * h⟩).lo : Int) : ℝ) :=
      Int.cast_le.2 ((ile_iff _ _).1 hg0)
    push_cast [twoPow_cast] at h'
    rw [le_div_iff₀ h2p]; linarith
  have := Real.arccos_le_arccos h34
  rwa [Real.arccos_cos h0 hπ] at this

/-- A dyadic `≤` as a real inequality at scale `p`. -/
private lemma aux_sw_ile {p : Nat} {a b : Int} (h : ile a b = true) :
    (a : ℝ) / 2 ^ p ≤ (b : ℝ) / 2 ^ p :=
  div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 h) (twoPow_cast_pos p).le

/-- The chunk sums are below the double integral over `[0, nchunk · rc · h_x]`. -/
private lemma aux_sw_chunks {p m d : Nat} (hd : d = 5 ∨ d = 6) {h : Int} {n₀ P Q : Nat}
    {hx hθ : Int} (hhx : 0 < hx) (hhθ : 0 < hθ) {nθ rc : Nat}
    (hnθ : (nθ : ℝ) * hθ / 2 ^ p ≤ 2 * π) {t : Nat × Nat × Nat} {γ₁₂ γ₁₃ γ₂₃ : ℝ}
    (h12 : Mem p (boxG h n₀ P Q t.1) γ₁₂) (h13 : Mem p (boxG h n₀ P Q t.2.1) γ₁₃)
    (h23 : Mem p (boxG h n₀ P Q t.2.2) γ₂₃) (hcd : |cosDelta γ₁₂ γ₁₃ γ₂₃| ≤ 1) {S : Nat → Int} :
    ∀ n, ((n * rc : Nat) : ℝ) * hx / 2 ^ p ≤ π →
      ChunkAll p m d h n₀ P Q hx hθ nθ rc t S n →
      ((sumIdx S n : Int) : ℝ) / 2 ^ p ≤
        ∫ x in (0 : ℝ)..(((n * rc : Nat) : ℝ) * hx / 2 ^ p),
          (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
            PsiT d (muF (cos γ₁₂) (sin γ₁₂) (cos γ₁₃) (sin γ₁₃ * cosDelta γ₁₂ γ₁₃ γ₂₃)
              (sin γ₁₃ * sinDelta γ₁₂ γ₁₃ γ₂₃) x θ)) * sin x := by
  intro n
  induction n with
  | zero => intro _ _; simp [sumIdx]
  | succ n ih =>
    intro hn hall
    have h2p := twoPow_cast_pos p
    have hhxr : (0 : ℝ) < hx := by exact_mod_cast hhx
    have hn' : ((n * rc : Nat) : ℝ) * hx / 2 ^ p ≤ π := by
      refine le_trans ?_ hn
      apply div_le_div_of_nonneg_right _ h2p.le
      apply mul_le_mul_of_nonneg_right _ hhxr.le
      exact_mod_cast Nat.mul_le_mul_right rc (Nat.le_succ n)
    have hprev := ih hn' (fun j hj => hall j (by omega))
    have hc := hall n (Nat.lt_succ_self n)
    unfold chunkOK at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hfr, hbs⟩, hS⟩ := hc
    have hfrm := frameOf_sound (m := m) h12 h13 h23 hcd hfr
    have hbox := boxSum_sound hd hfrm hhx hhθ hnθ 64 (n * rc) ((n + 1) * rc)
      (Nat.mul_le_mul_right rc (Nat.le_succ n)) (by push_cast at hn ⊢; exact hn) hbs
    have hSle : ((S n : Int) : ℝ) / 2 ^ p ≤
        ((boxSum p m d (frameOf p m (boxG h n₀ P Q t.1) (boxG h n₀ P Q t.2.1)
          (boxG h n₀ P Q t.2.2)).1 hx hθ nθ 64 (n * rc) ((n + 1) * rc)).1 : ℝ) / 2 ^ p :=
      aux_sw_ile hS
    have hcont : Continuous fun x => (∫ θ in (0 : ℝ)..((nθ : ℝ) * hθ / 2 ^ p),
        PsiT d (muF (cos γ₁₂) (sin γ₁₂) (cos γ₁₃) (sin γ₁₃ * cosDelta γ₁₂ γ₁₃ γ₂₃)
          (sin γ₁₃ * sinDelta γ₁₂ γ₁₃ γ₂₃) x θ)) * sin x := by
      refine Continuous.mul ?_ continuous_sin
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      exact (continuous_PsiT d).comp (by unfold muF; fun_prop)
    rw [sumIdx, Int.cast_add, add_div,
      ← intervalIntegral.integral_add_adjacent_intervals (b := ((n * rc : Nat) : ℝ) * hx / 2 ^ p)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    exact add_le_add hprev (hSle.trans hbox)

/-- The double integral over a sub-rectangle `[0, A] × [0, B]` is below the full one over
`[0, π] × [0, 2π]` (non-negative integrand, `sin ≥ 0` on `[0, π]`). -/
private lemma aux_sw_subrect {d : Nat} {c12 s12 c13 u3 w3 : ℝ} {A B : ℝ} (hA0 : 0 ≤ A) (hAπ : A ≤ π)
    (hB0 : 0 ≤ B) (hB2 : B ≤ 2 * π) :
    ∫ x in (0 : ℝ)..A, (∫ θ in (0 : ℝ)..B, PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x ≤
      ∫ x in (0 : ℝ)..π, (∫ θ in (0 : ℝ)..(2 * π), PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x := by
  have hμ : Continuous (Function.uncurry fun x θ => PsiT d (muF c12 s12 c13 u3 w3 x θ)) :=
    (continuous_PsiT d).comp (by unfold muF; fun_prop)
  have hcB : Continuous fun x => (∫ θ in (0 : ℝ)..B, PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hμ _ _).mul
      continuous_sin
  have hc2 : Continuous fun x =>
      (∫ θ in (0 : ℝ)..(2 * π), PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hμ _ _).mul
      continuous_sin
  have hinner : ∀ x, 0 ≤ x → x ≤ π →
      (∫ θ in (0 : ℝ)..B, PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x ≤
      (∫ θ in (0 : ℝ)..(2 * π), PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x := by
    intro x hx0 hxπ
    refine mul_le_mul_of_nonneg_right ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ)
    refine intervalIntegral.integral_mono_interval le_rfl hB0 hB2
      (Filter.Eventually.of_forall fun θ => PsiT_nonneg d _) ?_
    exact ((continuous_PsiT d).comp (by unfold muF; fun_prop)).intervalIntegrable _ _
  calc ∫ x in (0 : ℝ)..A, (∫ θ in (0 : ℝ)..B, PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x
      ≤ ∫ x in (0 : ℝ)..A, (∫ θ in (0 : ℝ)..(2 * π), PsiT d (muF c12 s12 c13 u3 w3 x θ)) * sin x := by
        refine intervalIntegral.integral_mono_on hA0 (hcB.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _) fun x hx => hinner x hx.1 (hx.2.trans hAπ)
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_interval le_rfl hA0 hAπ
          ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_))
          (hc2.intervalIntegrable _ _)
        refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2)
        exact intervalIntegral.integral_nonneg (by positivity) fun θ _ => PsiT_nonneg d _

/-- The panel index of `γ` by the floor, and its two bounds. -/
private lemma aux_sw_floor {γs Wp γ : ℝ} (hW : 0 < Wp) (hγ : γs ≤ γ) :
    γs + (⌊(γ - γs) / Wp⌋₊ : ℝ) * Wp ≤ γ ∧ γ < γs + ((⌊(γ - γs) / Wp⌋₊ : ℝ) + 1) * Wp := by
  have hnn : 0 ≤ (γ - γs) / Wp := div_nonneg (by linarith) hW.le
  constructor
  · have := Nat.floor_le hnn
    rw [le_div_iff₀ hW] at this
    linarith
  · have := Nat.lt_floor_add_one ((γ - γs) / Wp)
    rw [div_lt_iff₀ hW] at this
    linarith

/-! ### The assembly -/

/-- **The sorted core**: a triple of distinct unit vectors with `γ₁₂ ≤ γ₁₃ ≤ γ₂₃`, all `≥ γ₀`,
has `0 < 𝔐({η₁, η₂, η₃}, 2)` under the certificate. -/
theorem core_sorted {p m d : Nat} (hd : d = 5 ∨ d = 6) {K : DI} (hK : Mem p K (Sausage.K d))
    {h : Int} {n₀ P N : Nat} {W : Int} {lo hi Q nc : Nat} {hx hθ : Int} {nθ rc nchunk : Nat}
    {Ls : List Int} {ObtL : Int} {Done : List ((Nat × Nat × Nat) × List Int)}
    (hg : g3Guards p m K h n₀ P N W lo hi Q nc hx hθ nθ rc nchunk = true)
    (hw : (walkV p m d K h n₀ P Ls 64 0 (n₀ + (N - 1) * P + 1) 0).2 = true)
    (ho : obtCheck p m K W lo hi ObtL = true)
    (hf : finalOK p K N Q nc Ls ObtL Done nchunk = true)
    (hdone : ∀ e ∈ Done, ChunkAll p m d h n₀ P Q hx hθ nθ rc e.1 (listS e.2) nchunk)
    {η₁ η₂ η₃ : E d} (h₁ : ‖η₁‖ = 1) (h₂ : ‖η₂‖ = 1) (h₃ : ‖η₃‖ = 1) (h₁₂ : η₁ ≠ η₂)
    (h₁₃ : η₁ ≠ η₃) (h₂₃ : η₂ ≠ η₃) (hs12 : gamma0 ≤ angle η₁ η₂) (hs13 : gamma0 ≤ angle η₁ η₃)
    (hs23 : gamma0 ≤ angle η₂ η₃) (hab : angle η₁ η₂ ≤ angle η₁ η₃)
    (hbc : angle η₁ η₃ ≤ angle η₂ η₃) :
    0 < Mnear d {η₁, η₂, η₃} 2 := by
  have hd3 : 3 ≤ d := by rcases hd with rfl | rfl <;> norm_num
  have hd5 : 5 ≤ d := by rcases hd with rfl | rfl <;> norm_num
  have hp := Real.pi_pos
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  have hKpos := K_pos d
  -- the guards
  unfold g3Guards at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg3, hQ⟩, hnc⟩, hncQ⟩, hγc⟩, hhx⟩, hhθ⟩, hrc⟩, hnch⟩, hnx⟩, hnθ⟩ := hg
  have hg3' := hg3
  unfold gamma3Guards at hg3'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg3'
  obtain ⟨⟨⟨⟨⟨hg2, hAe⟩, hW⟩, hlh⟩, hOs⟩, hOe⟩ := hg3'
  have hg2' := hg2
  unfold gamma2Guards at hg2'
  simp only [Bool.and_eq_true] at hg2'
  obtain ⟨⟨⟨⟨⟨⟨hh, hKlo⟩, hP⟩, hN⟩, hg0⟩, hend⟩, hbox⟩ := hg2'
  have hh' : 0 < h := by have := (ile_iff _ _).1 hh; omega
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh'
  have hKlo' : 0 ≤ K.lo := (ile_iff _ _).1 hKlo
  have hP' : 0 < P := by have := (ile_iff _ _).1 hP; omega
  have hN' : 0 < N := by have := (ile_iff _ _).1 hN; omega
  have hW' : 0 < W := by have := (ile_iff _ _).1 hW; omega
  have hQ' : 0 < Q := by have := (ile_iff _ _).1 hQ; omega
  have hhx' : 0 < hx := by have := (ile_iff _ _).1 hhx; omega
  have hhθ' : 0 < hθ := by have := (ile_iff _ _).1 hhθ; omega
  have hhxr : (0 : ℝ) < hx := by exact_mod_cast hhx'
  have hhθr : (0 : ℝ) < hθ := by exact_mod_cast hhθ'
  -- the real landmarks
  set γs : ℝ := 2 * (n₀ : ℝ) * h / 2 ^ p with hγs
  set Wp : ℝ := 2 * (P : ℝ) * h / 2 ^ p with hWp
  set Ea : ℝ := 2 * ((n₀ : ℝ) + N * P) * h / 2 ^ p with hEa
  set γc : ℝ := 2 * ((n₀ + nc * Q * P : ℕ) : ℝ) * h / 2 ^ p with hγcdef
  have hWp0 : 0 < Wp := by positivity
  have hγs0 : 0 ≤ γs := by positivity
  have hEa1 : π / 2 ≤ Ea := by
    have := aux_sw_end hend; push_cast at this; exact this
  have hEa2 : Ea ≤ π := by
    have h' := aux_sw_ile (p := p) hAe
    push_cast at h'
    exact h'.trans hpi.1
  have hγcπ : γc ≤ π := by
    have h' := aux_sw_ile (p := p) hγc
    push_cast at h'
    rw [hγcdef]; push_cast
    linarith [hpi.1]
  have hγcEa : γc ≤ Ea := by
    rw [hγcdef, hEa]
    apply div_le_div_of_nonneg_right _ h2p.le
    apply mul_le_mul_of_nonneg_right _ hhr.le
    have : (nc * Q * P : ℕ) ≤ N * P := Nat.mul_le_mul_right P hncQ
    push_cast
    have : ((nc * Q * P : ℕ) : ℝ) ≤ (N : ℝ) * P := by exact_mod_cast this
    push_cast at this
    linarith
  have hγsEa : γs ≤ Ea := by
    rw [hγs, hEa]
    apply div_le_div_of_nonneg_right _ h2p.le
    apply mul_le_mul_of_nonneg_right _ hhr.le
    have : (0 : ℝ) ≤ (N : ℝ) * P := by positivity
    linarith
  have hstart : γs ≤ gamma0 := aux_sw_start hg0 (hγsEa.trans hEa2) hγs0
  have hEaWp : Ea = γs + N * Wp := by rw [hEa, hγs, hWp]; ring
  have hγcWp : γc = γs + (nc * Q : ℕ) * Wp := by rw [hγcdef, hγs, hWp]; push_cast; ring
  -- the acute walk
  set M := n₀ + (N - 1) * P + 1 with hM
  have hboxM : (M : ℝ) * h / 2 ^ p ≤ π / 4 := by
    have := aux_sw_box hbox; push_cast at this ⊢; exact this
  have hendP : ∀ i, n₀ ≤ i → (i - n₀) % P = 0 → i < M → 2 * ((i : ℝ) + P) * h / 2 ^ p ≤ π := by
    intro i hi1 _ hi3
    refine le_trans ?_ hEa2
    rw [hEa]
    apply div_le_div_of_nonneg_right _ h2p.le
    apply mul_le_mul_of_nonneg_right _ hhr.le
    have hk : i + P ≤ n₀ + N * P := by
      have : (N - 1) * P + P = N * P := by
        rw [Nat.sub_mul, Nat.one_mul]
        have : P ≤ N * P := Nat.le_mul_of_pos_left P hN'
        omega
      omega
    have : (i : ℝ) + P ≤ (n₀ : ℝ) + N * P := by exact_mod_cast hk
    linarith
  obtain ⟨-, hpan⟩ := walkV_sound hd3 hK hh' n₀ P M hP' Ls hendP 64 0 M 0 (Nat.zero_le _) le_rfl
    hboxM (invT_zero p d h) hw
  -- the obtuse range
  unfold obtCheck at ho
  simp only [Bool.and_eq_true] at ho
  obtain ⟨ho1, ho2⟩ := ho
  have hobt : ∀ γ : ℝ, Ea ≤ γ → γ ≤ π → ((ObtL : Int) : ℝ) / 2 ^ p ≤ 4 * π * Fgam d γ := by
    intro γ hγ1 hγ2
    have hlo' : (lo : ℝ) * W / 2 ^ p ≤ Ea := by
      have h' := aux_sw_ile (p := p) hOs
      push_cast at h'
      rw [hEa]; exact h'
    have hhi' : π ≤ (hi : ℝ) * W / 2 ^ p := by
      have h' := aux_sw_ile (p := p) hOe
      push_cast at h'
      exact hpi.2.trans h'
    obtain ⟨k, hk, hklo, hkhi⟩ := exists_panel (p := p) hW' (hi - lo)
      (x₁ := γ - (lo : ℝ) * W / 2 ^ p) (by linarith) (by
        have e : (((hi - lo : ℕ) : ℝ)) * W / 2 ^ p =
            (hi : ℝ) * W / 2 ^ p - (lo : ℝ) * W / 2 ^ p := by
          rw [Nat.cast_sub hlh.le]; ring
        rw [e]; linarith) (by omega)
    obtain ⟨hgk, hmin⟩ := obtMin_sound 64 lo hi hlh ho1 (lo + k) (Nat.le_add_right _ _) (by omega)
    have hF := fLoObt_sound hd3 hK hgk γ (by
        push_cast
        have e : ((lo : ℝ) + k) * W / 2 ^ p = (lo : ℝ) * W / 2 ^ p + (k : ℝ) * W / 2 ^ p := by ring
        rw [e]; linarith) (by
        push_cast
        have e : ((lo : ℝ) + k + 1) * W / 2 ^ p =
            (lo : ℝ) * W / 2 ^ p + ((k : ℝ) + 1) * W / 2 ^ p := by ring
        rw [e]; linarith) hγ2
    refine le_trans (aux_sw_ile ho2) (le_trans ?_ hF)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin) h2p.le
  -- the panel of `γ` below the acute end
  have hpanel : ∀ γ : ℝ, γs ≤ γ → γ < Ea →
      ⌊(γ - γs) / Wp⌋₊ < N ∧ γs + (⌊(γ - γs) / Wp⌋₊ : ℝ) * Wp ≤ γ ∧
        γ < γs + ((⌊(γ - γs) / Wp⌋₊ : ℝ) + 1) * Wp ∧
        ((Ls.getD ⌊(γ - γs) / Wp⌋₊ 0 : Int) : ℝ) / 2 ^ p ≤ 4 * π * Fgam d γ := by
    intro γ hγ1 hγ2
    obtain ⟨hk1, hk2⟩ := aux_sw_floor hWp0 hγ1
    have hkN : ⌊(γ - γs) / Wp⌋₊ < N := by
      rw [Nat.floor_lt (div_nonneg (by linarith) hWp0.le), div_lt_iff₀ hWp0]
      rw [hEaWp] at hγ2; linarith
    refine ⟨hkN, hk1, hk2, ?_⟩
    set k := ⌊(γ - γs) / Wp⌋₊
    have hpl := hpan k (Nat.zero_le _) (by
      have : k ≤ N - 1 := by omega
      have : k * P ≤ (N - 1) * P := Nat.mul_le_mul_right P this
      omega)
    have e1 : 2 * ((n₀ + k * P : ℕ) : ℝ) * h / 2 ^ p = γs + k * Wp := by
      rw [hγs, hWp]; push_cast; ring
    have e2 : 2 * (((n₀ + k * P : ℕ) : ℝ) + P) * h / 2 ^ p = γs + (k + 1) * Wp := by
      rw [hγs, hWp]; push_cast; ring
    exact hpl γ (by rw [e1]; exact hk1) (by rw [e2]; exact hk2.le)
  -- the final check
  unfold finalOK at hf
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hf
  obtain ⟨hout, hsweep⟩ := hf
  set f : Nat → Int := fun k => Ls.getD k 0 with hfdef
  have hLmin : ∀ γ : ℝ, gamma0 ≤ γ → γ ≤ π →
      ((imin (minIdx f 0 1 (N - 1)) ObtL : Int) : ℝ) / 2 ^ p ≤ 4 * π * Fgam d γ := by
    intro γ hγ0 hγπ
    rw [imin_eq]
    rcases lt_or_ge γ Ea with hlt | hge
    · obtain ⟨hkN, -, -, hF⟩ := hpanel γ (hstart.trans hγ0) hlt
      have hm := minIdx_le f 0 1 (N - 1) ⌊(γ - γs) / Wp⌋₊ (by omega)
      simp only [zero_add, mul_one] at hm
      refine le_trans ?_ hF
      exact div_le_div_of_nonneg_right (by exact_mod_cast (min_le_left _ _).trans hm) h2p.le
    · refine le_trans ?_ (hobt γ hge hγπ)
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) h2p.le
  have hMc : ∀ γ : ℝ, γc ≤ γ → γ ≤ π →
      ((imin (minIdx f (nc * Q) 1 (N - nc * Q - 1)) ObtL : Int) : ℝ) / 2 ^ p ≤
        4 * π * Fgam d γ := by
    intro γ hγc' hγπ
    rw [imin_eq]
    rcases lt_or_ge γ Ea with hlt | hge
    · have hγ1 : γs ≤ γ := by
        rw [hγcWp] at hγc'
        have : (0 : ℝ) ≤ ((nc * Q : ℕ) : ℝ) * Wp := by positivity
        linarith
      obtain ⟨hkN, -, -, hF⟩ := hpanel γ hγ1 hlt
      have hkge : nc * Q ≤ ⌊(γ - γs) / Wp⌋₊ := by
        rw [Nat.le_floor_iff (div_nonneg (by linarith) hWp0.le), le_div_iff₀ hWp0]
        rw [hγcWp] at hγc'; linarith
      have hm := minIdx_le f (nc * Q) 1 (N - nc * Q - 1) (⌊(γ - γs) / Wp⌋₊ - nc * Q) (by omega)
      rw [mul_one, Nat.add_sub_cancel' hkge] at hm
      refine le_trans ?_ hF
      exact div_le_div_of_nonneg_right (by exact_mod_cast (min_le_left _ _).trans hm) h2p.le
    · refine le_trans ?_ (hobt γ hge hγπ)
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) h2p.le
  -- the angles
  have hπ12 := angle_le_pi η₁ η₂
  have hπ13 := angle_le_pi η₁ η₃
  have hπ23 := angle_le_pi η₂ η₃
  have hMge := Mnear_triple_ge hd3 h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  rcases le_or_gt γc (angle η₂ η₃) with hout23 | hin
  · -- outside the corner cube: stage 1
    set A := imin (minIdx f 0 1 (N - 1)) ObtL with hA
    set C := imin (minIdx f (nc * Q) 1 (N - nc * Q - 1)) ObtL with hC
    have f1 := hLmin _ hs12 hπ12
    have f2 := hLmin _ hs13 hπ13
    have f3 := hMc _ hout23 hπ23
    have h1 := aux_sw_ile (p := p) hout
    have e : ((2 * A + C : Int) : ℝ) / 2 ^ p = 2 * ((A : Int) : ℝ) / 2 ^ p + ((C : Int) : ℝ) / 2 ^ p := by
      push_cast; ring
    rw [e] at h1
    have hpos : 0 < 4 * π * (Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃)) := by
      have h0 : (0 : ℝ) < ((1 : Int) : ℝ) / 2 ^ p := by positivity
      refine lt_of_lt_of_le h0 (h1.trans ?_)
      calc 2 * ((A : Int) : ℝ) / 2 ^ p + ((C : Int) : ℝ) / 2 ^ p
          ≤ 4 * π * Fgam d (angle η₁ η₂) + 4 * π * Fgam d (angle η₁ η₃) +
            4 * π * Fgam d (angle η₂ η₃) := by rw [mul_div_assoc]; linarith
        _ = _ := by ring
    have := pos_of_mul_pos_right hpos (by positivity : (0 : ℝ) ≤ 4 * π)
    linarith
  · -- inside the corner cube: the boxes
    have hlt13 : angle η₁ η₃ < γc := lt_of_le_of_lt hbc hin
    have hlt12 : angle η₁ η₂ < γc := lt_of_le_of_lt hab hlt13
    have hπ12' : angle η₁ η₂ < π := hlt12.trans_le hγcπ
    have hπ13' : angle η₁ η₃ < π := hlt13.trans_le hγcπ
    obtain ⟨hk1N, hk1lo, hk1hi, hF1⟩ := hpanel _ (hstart.trans hs12) (hlt12.trans_le hγcEa)
    obtain ⟨hk2N, hk2lo, hk2hi, hF2⟩ := hpanel _ (hstart.trans hs13) (hlt13.trans_le hγcEa)
    obtain ⟨hk3N, hk3lo, hk3hi, hF3⟩ := hpanel _ (hstart.trans hs23) (hin.trans_le hγcEa)
    have hk12 : ⌊(angle η₁ η₂ - γs) / Wp⌋₊ ≤ ⌊(angle η₁ η₃ - γs) / Wp⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hWp0.le)
    have hk23 : ⌊(angle η₁ η₃ - γs) / Wp⌋₊ ≤ ⌊(angle η₂ η₃ - γs) / Wp⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hWp0.le)
    have hk3nc : ⌊(angle η₂ η₃ - γs) / Wp⌋₊ < nc * Q := by
      rw [Nat.floor_lt (div_nonneg (by linarith) hWp0.le), div_lt_iff₀ hWp0]
      rw [hγcWp] at hin; push_cast at hin ⊢; linarith
    generalize hk₁ : ⌊(angle η₁ η₂ - γs) / Wp⌋₊ = k₁ at hk1N hk1lo hk1hi hF1 hk12
    generalize hk₂ : ⌊(angle η₁ η₃ - γs) / Wp⌋₊ = k₂ at hk2N hk2lo hk2hi hF2 hk12 hk23
    generalize hk₃ : ⌊(angle η₂ η₃ - γs) / Wp⌋₊ = k₃ at hk3N hk3lo hk3hi hF3 hk23 hk3nc
    obtain ⟨a, ha⟩ : ∃ a, a = k₁ / Q := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = k₂ / Q := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = k₃ / Q := ⟨_, rfl⟩
    have hab' : a ≤ b := by rw [ha, hb]; exact Nat.div_le_div_right hk12
    have hbc' : b ≤ c := by rw [hb, hc]; exact Nat.div_le_div_right hk23
    have hcnc : c < nc := by rw [hc, Nat.div_lt_iff_lt_mul hQ']; exact hk3nc
    have hanc : a < nc := lt_of_le_of_lt (hab'.trans hbc') hcnc
    have hbnc : b < nc := lt_of_le_of_lt hbc' hcnc
    -- membership of the angles in the boxes
    have hmemB : ∀ (γ : ℝ) (k a : ℕ), a * Q ≤ k → k + 1 ≤ (a + 1) * Q →
        γs + (k : ℝ) * Wp ≤ γ → γ < γs + ((k : ℝ) + 1) * Wp → Mem p (boxG h n₀ P Q a) γ := by
      intro γ k a hak hak' hk1 hk2
      have e1 : (((boxG h n₀ P Q a).lo : Int) : ℝ) / 2 ^ p = γs + ((a : ℝ) * Q) * Wp := by
        unfold boxG; simp only; rw [hγs, hWp]; push_cast; ring
      have e2 : (((boxG h n₀ P Q a).hi : Int) : ℝ) / 2 ^ p = γs + (((a : ℝ) + 1) * Q) * Wp := by
        unfold boxG; simp only; rw [hγs, hWp]; push_cast; ring
      have hl : (a : ℝ) * Q ≤ k := by exact_mod_cast hak
      have hu : (k : ℝ) + 1 ≤ ((a : ℝ) + 1) * Q := by exact_mod_cast hak'
      have hl' := mul_le_mul_of_nonneg_right hl hWp0.le
      have hu' := mul_le_mul_of_nonneg_right hu hWp0.le
      constructor
      · rw [e1]; linarith
      · rw [e2]; linarith
    have hdiv : ∀ k : ℕ, k / Q * Q ≤ k ∧ k + 1 ≤ (k / Q + 1) * Q := by
      intro k
      refine ⟨Nat.div_mul_le_self k Q, ?_⟩
      have := Nat.lt_div_mul_add (a := k) hQ'
      rw [Nat.add_mul, one_mul]; omega
    have hdA : a * Q ≤ k₁ ∧ k₁ + 1 ≤ (a + 1) * Q := by
      obtain ⟨u, v⟩ := hdiv k₁; rw [← ha] at u v; exact ⟨u, v⟩
    have hdB : b * Q ≤ k₂ ∧ k₂ + 1 ≤ (b + 1) * Q := by
      obtain ⟨u, v⟩ := hdiv k₂; rw [← hb] at u v; exact ⟨u, v⟩
    have hdC : c * Q ≤ k₃ ∧ k₃ + 1 ≤ (c + 1) * Q := by
      obtain ⟨u, v⟩ := hdiv k₃; rw [← hc] at u v; exact ⟨u, v⟩
    have hm1 := hmemB _ k₁ a hdA.1 hdA.2 hk1lo hk1hi
    have hm2 := hmemB _ k₂ b hdB.1 hdB.2 hk2lo hk2hi
    have hm3 := hmemB _ k₃ c hdC.1 hdC.2 hk3lo hk3hi
    -- the box bounds
    have hbL : ∀ (γ : ℝ) (k a : ℕ), a * Q ≤ k → k + 1 ≤ (a + 1) * Q →
        ((Ls.getD k 0 : Int) : ℝ) / 2 ^ p ≤ 4 * π * Fgam d γ →
        ((boxL Ls Q a : Int) : ℝ) / 2 ^ p ≤ 4 * π * Fgam d γ := by
      intro γ k a hak hak' hF
      have hq : k - a * Q ≤ Q - 1 := by rw [Nat.add_mul, one_mul] at hak'; omega
      have hm := minIdx_le (fun k => Ls.getD k 0) (a * Q) 1 (Q - 1) (k - a * Q) hq
      rw [mul_one, Nat.add_sub_cancel' hak] at hm
      refine le_trans ?_ hF
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm) h2p.le
    have hS1 := hbL _ k₁ a hdA.1 hdA.2 hF1
    have hS2 := hbL _ k₂ b hdB.1 hdB.2 hF2
    have hS3 := hbL _ k₃ c hdC.1 hdC.2 hF3
    have hv := hsweep a hanc b hbnc c hcnc
    simp only [hab', hbc', decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.or_eq_true] at hv
    set S := boxL Ls Q a + boxL Ls Q b + boxL Ls Q c with hSdef
    have hSle : ((S : Int) : ℝ) / 2 ^ p ≤
        4 * π * (Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃)) := by
      rw [hSdef]; push_cast; rw [add_div, add_div]
      calc ((boxL Ls Q a : Int) : ℝ) / 2 ^ p + ((boxL Ls Q b : Int) : ℝ) / 2 ^ p +
            ((boxL Ls Q c : Int) : ℝ) / 2 ^ p
          ≤ 4 * π * Fgam d (angle η₁ η₂) + 4 * π * Fgam d (angle η₁ η₃) +
            4 * π * Fgam d (angle η₂ η₃) := by linarith
        _ = _ := by ring
    rcases hv with hv1 | hv2
    · -- stage 1 at the box
      have h1 := aux_sw_ile (p := p) hv1
      have h0 : (0 : ℝ) < ((1 : Int) : ℝ) / 2 ^ p := by positivity
      have hpos : 0 < 4 * π * (Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃)) :=
        lt_of_lt_of_le h0 (h1.trans hSle)
      have := pos_of_mul_pos_right hpos (by positivity : (0 : ℝ) ≤ 4 * π)
      linarith
    · -- stage 2 at the box
      cases hfind : Done.find? (fun e => decide (e.1 = (a, b, c))) with
      | none => rw [hfind] at hv2; exact absurd hv2 (by simp)
      | some e =>
        rw [hfind] at hv2
        have hmem_e := List.mem_of_find?_eq_some hfind
        have he1 : e.1 = (a, b, c) := by
          have := List.find?_some hfind
          simpa using this
        have hall := hdone e hmem_e
        rw [he1] at hall
        have hcd := abs_cosDelta_le_one hd3 h₁ h₂ h₃ (angle_pos_of_unit_ne h₁ h₂ h₁₂) hπ12'
          (angle_pos_of_unit_ne h₁ h₃ h₁₃) hπ13'
        have hnθr : (nθ : ℝ) * hθ / 2 ^ p ≤ 2 * π := by
          have h' := aux_sw_ile (p := p) hnθ
          push_cast at h'
          exact h'.trans (mem_twoPiI p).1
        have hnxπ : ((nchunk * rc : ℕ) : ℝ) * hx / 2 ^ p ≤ π := by
          have h' := aux_sw_ile (p := p) hnx
          push_cast at h' ⊢
          have e : 2 * ((nchunk : ℝ) * rc) * hx / 2 ^ p =
              2 * ((nchunk : ℝ) * rc * hx / 2 ^ p) := by ring
          rw [e] at h'
          linarith [hpi.1]
        have hsum := aux_sw_chunks hd hhx' hhθ' hnθr (t := (a, b, c)) hm1 hm2 hm3 hcd nchunk hnxπ hall
        have hsub := aux_sw_subrect (d := d) (c12 := cos (angle η₁ η₂)) (s12 := sin (angle η₁ η₂))
          (c13 := cos (angle η₁ η₃))
          (u3 := sin (angle η₁ η₃) * cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃))
          (w3 := sin (angle η₁ η₃) * sinDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃))
          (A := ((nchunk * rc : ℕ) : ℝ) * hx / 2 ^ p) (B := (nθ : ℝ) * hθ / 2 ^ p) (by positivity)
          hnxπ (by positivity) hnθr
        set I := ∫ x in (0 : ℝ)..π, (∫ θ in (0 : ℝ)..(2 * π),
          PsiT d (muF (cos (angle η₁ η₂)) (sin (angle η₁ η₂)) (cos (angle η₁ η₃))
            (sin (angle η₁ η₃) * cosDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃))
            (sin (angle η₁ η₃) * sinDelta (angle η₁ η₂) (angle η₁ η₃) (angle η₂ η₃)) x θ)) *
          sin x with hI
        have hI0 : 0 ≤ I := by
          rw [hI]
          refine intervalIntegral.integral_nonneg hp.le fun x hx => ?_
          refine mul_nonneg ?_ (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
          exact intervalIntegral.integral_nonneg (by positivity) fun θ _ => PsiT_nonneg d _
        have hsumI : ((sumIdx (listS e.2) nchunk : Int) : ℝ) / 2 ^ p ≤ I := hsum.trans hsub
        have hKle : (K.lo : ℝ) / 2 ^ p ≤ Sausage.K d := hK.1
        have hKlo0 : (0 : ℝ) ≤ (K.lo : ℝ) / 2 ^ p := by
          apply div_nonneg _ h2p.le; exact_mod_cast hKlo'
        have hfd : ((fdiv (K.lo * imax (sumIdx (listS e.2) nchunk) 0) (twoPow p) : Int) : ℝ) /
            2 ^ p ≤ Sausage.K d * I := by
          rw [imax_eq]
          have h1 := fdiv_le (n := K.lo * max (sumIdx (listS e.2) nchunk) 0) (twoPow_pos p)
          push_cast [twoPow_cast] at h1
          have hmx : (max ((sumIdx (listS e.2) nchunk : Int) : ℝ) 0) / 2 ^ p ≤ I := by
            rw [div_le_iff₀ h2p]
            refine max_le ?_ (by positivity)
            rwa [div_le_iff₀ h2p] at hsumI
          calc ((fdiv (K.lo * max (sumIdx (listS e.2) nchunk) 0) (twoPow p) : Int) : ℝ) / 2 ^ p
              ≤ ((K.lo : ℝ) * max ((sumIdx (listS e.2) nchunk : Int) : ℝ) 0 / 2 ^ p) / 2 ^ p :=
                div_le_div_of_nonneg_right h1 h2p.le
            _ = ((K.lo : ℝ) / 2 ^ p) * (max ((sumIdx (listS e.2) nchunk : Int) : ℝ) 0 / 2 ^ p) := by
                ring
            _ ≤ Sausage.K d * I := mul_le_mul hKle hmx (by positivity) hKpos.le
        have h1 := aux_sw_ile (p := p) hv2
        rw [Int.cast_add, add_div] at h1
        have hM := Mnear_eq_chart hd5 h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hπ12' hπ13'
        rw [← hI] at hM
        rw [hM]
        have e : 4 * π * (Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃) +
            Sausage.K d * (I / (4 * π))) =
            4 * π * (Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) + Fgam d (angle η₂ η₃)) +
              Sausage.K d * I := by
          field_simp
          try ring
        have hpos : 0 < 4 * π * (Fgam d (angle η₁ η₂) + Fgam d (angle η₁ η₃) +
            Fgam d (angle η₂ η₃) + Sausage.K d * (I / (4 * π))) := by
          rw [e]
          have h0 : (0 : ℝ) < ((1 : Int) : ℝ) / 2 ^ p := by positivity
          refine lt_of_lt_of_le h0 (h1.trans ?_)
          exact add_le_add hSle hfd
        exact pos_of_mul_pos_right hpos (by positivity : (0 : ℝ) ≤ 4 * π)

/-- **`lem:gamma3-cert` from the certificate** (consumed form `0 < 𝔐(E, 2)`), for every 3-point
code (the labelling sorted by the pairwise angles). -/
theorem Mnear_pos_of_cert {p m d : Nat} (hd : d = 5 ∨ d = 6) {K : DI} (hK : Mem p K (Sausage.K d))
    {h : Int} {n₀ P N : Nat} {W : Int} {lo hi Q nc : Nat} {hx hθ : Int} {nθ rc nchunk : Nat}
    {Ls : List Int} {ObtL : Int} {Done : List ((Nat × Nat × Nat) × List Int)}
    (hg : g3Guards p m K h n₀ P N W lo hi Q nc hx hθ nθ rc nchunk = true)
    (hw : (walkV p m d K h n₀ P Ls 64 0 (n₀ + (N - 1) * P + 1) 0).2 = true)
    (ho : obtCheck p m K W lo hi ObtL = true)
    (hf : finalOK p K N Q nc Ls ObtL Done nchunk = true)
    (hdone : ∀ e ∈ Done, ChunkAll p m d h n₀ P Q hx hθ nθ rc e.1 (listS e.2) nchunk)
    (Ecode : Finset (E d)) (hcard : Ecode.card = 3) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)
    (hsep : Separated Ecode gamma0) : 0 < Mnear d Ecode 2 := by
  obtain ⟨η₁, η₂, η₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 hcard
  have m₁ : η₁ ∈ ({η₁, η₂, η₃} : Finset (E d)) := by simp
  have m₂ : η₂ ∈ ({η₁, η₂, η₃} : Finset (E d)) := by simp
  have m₃ : η₃ ∈ ({η₁, η₂, η₃} : Finset (E d)) := by simp
  have h₁ := hE η₁ m₁
  have h₂ := hE η₂ m₂
  have h₃ := hE η₃ m₃
  have s12 := hsep η₁ m₁ η₂ m₂ h₁₂
  have s13 := hsep η₁ m₁ η₃ m₃ h₁₃
  have s23 := hsep η₂ m₂ η₃ m₃ h₂₃
  have c12 : angle η₂ η₁ = angle η₁ η₂ := angle_comm _ _
  have c13 : angle η₃ η₁ = angle η₁ η₃ := angle_comm _ _
  have c23 : angle η₃ η₂ = angle η₂ η₃ := angle_comm _ _
  -- the six orderings
  have e213 : ({η₂, η₁, η₃} : Finset (E d)) = {η₁, η₂, η₃} := Finset.insert_comm _ _ _
  have e132 : ({η₁, η₃, η₂} : Finset (E d)) = {η₁, η₂, η₃} := by rw [Finset.pair_comm]
  have e312 : ({η₃, η₁, η₂} : Finset (E d)) = {η₁, η₂, η₃} := by
    rw [Finset.insert_comm, Finset.pair_comm]
  have e231 : ({η₂, η₃, η₁} : Finset (E d)) = {η₁, η₂, η₃} := by
    rw [Finset.pair_comm, Finset.insert_comm]
  have e321 : ({η₃, η₂, η₁} : Finset (E d)) = {η₁, η₂, η₃} := by
    rw [Finset.pair_comm, Finset.insert_comm, Finset.pair_comm]
  have s21 : gamma0 ≤ angle η₂ η₁ := by rw [c12]; exact s12
  have s31 : gamma0 ≤ angle η₃ η₁ := by rw [c13]; exact s13
  have s32 : gamma0 ≤ angle η₃ η₂ := by rw [c23]; exact s23
  rcases le_total (angle η₁ η₂) (angle η₁ η₃) with hab | hab <;>
  rcases le_total (angle η₁ η₃) (angle η₂ η₃) with hbc | hbc <;>
  rcases le_total (angle η₁ η₂) (angle η₂ η₃) with hac | hac
  -- 12 ≤ 13 ≤ 23
  · exact core_sorted hd hK hg hw ho hf hdone h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ s12 s13 s23 hab hbc
  · exact core_sorted hd hK hg hw ho hf hdone h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ s12 s13 s23 hab hbc
  -- 12 ≤ 23 ≤ 13 : (η₂, η₁, η₃)
  · rw [← e213]
    exact core_sorted hd hK hg hw ho hf hdone h₂ h₁ h₃ (Ne.symm h₁₂) h₂₃ h₁₃ s21 s23 s13
      (by rw [c12]; exact hac) hbc
  -- 23 ≤ 12 ≤ 13 : (η₂, η₃, η₁)
  · rw [← e231]
    exact core_sorted hd hK hg hw ho hf hdone h₂ h₃ h₁ h₂₃ (Ne.symm h₁₂) (Ne.symm h₁₃) s23 s21 s31
      (by rw [c12]; exact hac) (by rw [c12, c13]; exact hab)
  -- 13 ≤ 12 ≤ 23 : (η₁, η₃, η₂)
  · rw [← e132]
    exact core_sorted hd hK hg hw ho hf hdone h₁ h₃ h₂ h₁₃ h₁₂ (Ne.symm h₂₃) s13 s12 s32 hab
      (by rw [c23]; exact hac)
  -- 13 ≤ 23 ≤ 12 : (η₃, η₁, η₂)
  · rw [← e312]
    exact core_sorted hd hK hg hw ho hf hdone h₃ h₁ h₂ (Ne.symm h₁₃) (Ne.symm h₂₃) h₁₂ s31 s32 s12
      (by rw [c13, c23]; exact hbc) (by rw [c23]; exact hac)
  -- 23 ≤ 13 ≤ 12 ≤ 23 (all equal) : (η₃, η₁, η₂)
  · rw [← e312]
    exact core_sorted hd hK hg hw ho hf hdone h₃ h₁ h₂ (Ne.symm h₁₃) (Ne.symm h₂₃) h₁₂ s31 s32 s12
      (by rw [c13, c23]; exact hab.trans hac) (by rw [c23]; exact hbc.trans hab)
  -- 23 ≤ 13 ≤ 12 : (η₃, η₂, η₁)
  · rw [← e321]
    exact core_sorted hd hK hg hw ho hf hdone h₃ h₂ h₁ (Ne.symm h₂₃) (Ne.symm h₁₃) (Ne.symm h₁₂)
      s32 s31 s21 (by rw [c23, c13]; exact hbc) (by rw [c13, c12]; exact hab)

#print axioms Mnear_pos_of_cert

end Sausage.G3
