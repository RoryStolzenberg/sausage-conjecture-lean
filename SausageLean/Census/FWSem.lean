import SausageLean.Census.FWChk
import SausageLean.Census.ChkCoreSound
import SausageLean.Small.DPRowFW

/-!
# The Theorem FW floor of a census row: soundness

`fw_floor_census`: if a family table passes `fwFamCheck` and a row's floor list passes
`fwRowCheck` at `k`, then every entry of the floor list, divided by `2^40`, is a lower bound for
`G_E` at its grid node, for every unit `k`-code `E ⊂ ℝ⁵` at the family's class separation
`γ = arccos (sepCos ρ_a ρ_b)` (`lem:ds` (c)). This is the `f_fw` ingredient of the floors (D5) of
`lem:dp-sound` for the census rows of `lem:five-norms`.

The route is `fw_floor` (`lem:constraints` (i) and `eq:fw-pointwise`):
* node `0`: `x₀ ≤ γ/2`, so `G(x₀) = k C₅(x₀) ≥ k·c0`;
* a piece `[P_a, P_b]` (`pieceOk_sound`): the integrand is at least
  `k C₅′(P_a) [1 − (k−1) C₄(β(P_b))]₊` there (`wFW_piece_lower`), and the shipped integers bound
  that constant from below;
* a band (`bandOk_sound`): its pieces tile `[L, H]`, with `γ/2 ≤ L`, `H ≤ x_{i+1} ≤ π/2`, and
  `H < π/2` because `H` is dyadic and `π` is irrational;
* the row (`rowGo_sound`): the accumulator stays below `k C₅(γ/2) + ∫_{γ/2}^T w_FW` at the right end
  `T` of the last band, which is at most `G(T)` by `fw_floor`, and `G` is monotone.
-/

open Real Set MeasureTheory
open Sausage.Cert Sausage.Cert.DI

noncomputable section

namespace Sausage.Census

open Chk Small.DP

/-- The class separation `γ = arccos (sepCos ρ_a ρ_b)` of a family. -/
def FwFam.gamma (F : FwFam) : ℝ := Real.arccos (sepCos F.ra.val F.rb.val)

/-! ### Scales -/

theorem scale24_le {a b : Int} (h : a * twoPow 24 ≤ b) : (a : ℝ) / 2 ^ 40 ≤ (b : ℝ) / 2 ^ 64 := by
  have h' : ((a * twoPow 24 : Int) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  rw [Int.cast_mul, twoPow_cast] at h'
  have e : (a : ℝ) / 2 ^ 40 = (a : ℝ) * 2 ^ 24 / 2 ^ 64 := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h' (by positivity)

theorem le_scale24 {a b : Int} (h : b ≤ a * twoPow 24) : (b : ℝ) / 2 ^ 64 ≤ (a : ℝ) / 2 ^ 40 := by
  have h' : (b : ℝ) ≤ ((a * twoPow 24 : Int) : ℝ) := by exact_mod_cast h
  rw [Int.cast_mul, twoPow_cast] at h'
  have e : (a : ℝ) / 2 ^ 40 = (a : ℝ) * 2 ^ 24 / 2 ^ 64 := by field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h' (by positivity)

theorem div64_le {a b : Int} (h : a ≤ b) : (a : ℝ) / 2 ^ 64 ≤ (b : ℝ) / 2 ^ 64 :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- A dyadic number is never `π/2`. -/
theorem dyadic_ne_half_pi (y : Int) : (y : ℝ) / 2 ^ 64 ≠ π / 2 := by
  intro h
  have hq : π = (((2 * y : Int) : ℚ) / 2 ^ 64 : ℚ) := by
    push_cast
    linarith
  exact irrational_pi.ne_rat _ hq

theorem piI64_lo_pos : 0 < (piI 64).lo := by decide

/-! ### The family head -/

theorem radOk_of {r : RadLit} (h : radOkB r = true) : r.ok := by
  cases r <;> simp_all [radOkB, RadLit.ok]

theorem natStrictMono_tail {a : Nat} {l : List Nat} (h : natStrictMono (a :: l) = true) :
    natStrictMono l = true := by
  rcases l with _ | ⟨b, l⟩
  · rfl
  · simp only [natStrictMono, Bool.and_eq_true] at h
    exact h.2

theorem natStrictMono_head {a b : Nat} {l : List Nat} (h : natStrictMono (a :: b :: l) = true) :
    a < b := by
  simp only [natStrictMono, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- What a passing head certifies. -/
structure HeadFacts (F : FwFam) : Prop where
  J_pos : 0 < F.J
  mono : natStrictMono F.nodes = true
  gamma_pos : 0 < F.gamma
  gamma_lt : F.gamma < π
  tg : Mem 64 F.TGI (tan (F.gamma / 2))
  le_g2hi : F.gamma / 2 ≤ (F.g2hi : ℝ) / 2 ^ 64
  x0_le : (F.nodes.headD 0 : ℝ) * π / F.J ≤ F.gamma / 2
  c0 : (F.c0 : ℝ) / 2 ^ 40 ≤ capMeasure 5 ((F.nodes.headD 0 : ℝ) * π / F.J)
  cg2 : (F.cg2 : ℝ) / 2 ^ 40 ≤ capMeasure 5 (F.gamma / 2)

theorem head_facts {F : FwFam} (h : F.head = true) : HeadFacts F := by
  unfold FwFam.head at h
  simp only [Bool.and_eq_true, ile_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hra, hrb⟩, hsep⟩, hq⟩, hJ⟩, hmono⟩, htg1⟩, htg2⟩, hg0⟩, hg01⟩, hgpi⟩,
    hclo⟩, hchi⟩, hx0⟩, hc0⟩, hcg2⟩ := h
  have hQ : Mem 64 F.Q (sepCos F.ra.val F.rb.val) :=
    mem_sepCosI 64 (mem_radI 64 (radOk_of hra)) (mem_radI 64 (radOk_of hrb)) hsep
  obtain ⟨hq1, hq2⟩ := qOk_bounds hQ hq
  have hπ := Real.pi_pos
  have hγ0 : 0 < F.gamma := Real.arccos_pos.2 hq2
  have hγπ : F.gamma < π := Real.arccos_lt_pi.2 hq1
  have hCH : Mem 64 (cosHalfI 64 F.Q) (cos (F.gamma / 2)) := mem_cosHalfI 64 hQ hq1.le hq2.le
  have hπlo := (mem_piI 64).lo_le
  have hg2hiπ : (F.g2hi : ℝ) / 2 ^ 64 ≤ π / 2 := by
    have : ((2 * F.g2hi : Int) : ℝ) / 2 ^ 64 ≤ π := (div64_le hgpi).trans hπlo
    push_cast at this
    linarith
  have hg2lo0 : (0 : ℝ) ≤ (F.g2lo : ℝ) / 2 ^ 64 :=
    div_nonneg (by exact_mod_cast hg0) (by positivity)
  have hg2lohi := div64_le hg01
  have hlo := (Fast.mem_sinCosPt 64 F.g2lo).2
  have hhi := (Fast.mem_sinCosPt 64 F.g2hi).2
  -- `g2lo ≤ γ/2 ≤ g2hi`, by `cos` strictly decreasing on `[0, π]`
  have hg2lo : (F.g2lo : ℝ) / 2 ^ 64 ≤ F.gamma / 2 := by
    refine le_of_not_gt fun hc => ?_
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hc
    have h1 := hCH.le_hi
    have h2 := (div64_le hclo).trans hlo.lo_le
    linarith
  have hg2hi : F.gamma / 2 ≤ (F.g2hi : ℝ) / 2 ^ 64 := by
    refine le_of_not_gt fun hc => ?_
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hc
    have h1 := hCH.lo_le
    have h2 := hhi.le_hi.trans (div64_le hchi)
    linarith
  have hx0m := mem_gridXc 64 hJ (F.nodes.headD 0)
  refine ⟨hJ, hmono, hγ0, hγπ, ?_, hg2hi, ?_, ?_, ?_⟩
  · exact Fast.mem_widen (mem_tanHalfI 64 hQ hq) htg1 htg2
  · exact hx0m.le_hi.trans ((div64_le hx0).trans hg2lo)
  · exact (scale24_le hc0).trans (mem_cap5Encl 64 (Fast.mem_sinCosTab hx0m 2).2).lo_le
  · exact (scale24_le hcg2).trans (mem_cap5Encl 64 hCH).lo_le

/-! ### Piece points -/

theorem piecePt_zero (L H : Int) : piecePt L H 0 = L := by simp [piecePt, fdiv]

theorem piecePt_64 (L H : Int) : piecePt L H 64 = H := by
  unfold piecePt fdiv
  rw [show ((64 : Nat) : Int) * (H - L) = 64 * (H - L) by norm_num,
    Int.mul_ediv_cancel_left _ (by norm_num : (64 : Int) ≠ 0)]
  ring

theorem piecePt_mono {L H : Int} (hLH : L ≤ H) {l l' : Nat} (h : l ≤ l') :
    piecePt L H l ≤ piecePt L H l' := by
  unfold piecePt fdiv
  have : (l : Int) * (H - L) ≤ (l' : Int) * (H - L) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by omega)
  have := Int.ediv_le_ediv (by norm_num : (0 : Int) < 64) this
  omega

theorem le_piecePt {L H : Int} (hLH : L ≤ H) (l : Nat) : L ≤ piecePt L H l := by
  have := piecePt_mono hLH (Nat.zero_le l)
  rwa [piecePt_zero] at this

theorem piecePt_le {L H : Int} (hLH : L ≤ H) {l : Nat} (hl : l ≤ 64) : piecePt L H l ≤ H := by
  have := piecePt_mono hLH hl
  rwa [piecePt_64] at this

/-! ### One piece -/

theorem capDensity_five (t : ℝ) : capDensity 5 t = 3 * sin t ^ 3 / 4 := by
  unfold capDensity
  rw [Z_five]
  norm_num
  ring

theorem mem_dens5I {S : DI} {t : ℝ} (hS : Mem 64 S (sin t)) :
    Mem 64 (dens5I S) (capDensity 5 t) := by
  rw [capDensity_five]
  unfold dens5I
  have := mem_divNat (p := 64) (n := 4) (by norm_num) (mem_mul (mem_ofNat 64 3) (mem_pow hS 3))
  push_cast at this
  exact this

theorem mem_cap4At (T : Int) : Mem 64 (cap4At T) (capMeasure 4 ((T : ℝ) / 2 ^ 64)) := by
  rw [capMeasure_four]
  unfold cap4At
  have hSC := Fast.mem_sinCosPt 64 T
  exact mem_divPos piI64_lo_pos (mem_sub (mem_point T) (mem_mul hSC.1 hSC.2)) (mem_piI 64)

/-- **One piece is sound**: on `[P_a, P_b] ⊂ [γ/2, π/2)`, the exact integer term is at most the
integral of the FW integrand. -/
theorem pieceOk_sound {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) {TG : DI}
    (hTG : Mem 64 TG (tan (γ / 2))) {k : ℕ} (hk : 1 ≤ k) {w Pa Pb A B T : Int} (hw : 0 ≤ w)
    (hga : γ / 2 ≤ (Pa : ℝ) / 2 ^ 64) (hab : (Pa : ℝ) / 2 ^ 64 ≤ (Pb : ℝ) / 2 ^ 64)
    (hb2 : (Pb : ℝ) / 2 ^ 64 < π / 2)
    (hp : pieceOk TG w Pa Pb (Fast.sinCosPt 64 Pa) (Fast.sinCosPt 64 Pb) A B T = true) :
    (termG k w A B : ℝ) / 2 ^ 40 ≤
      ∫ t in ((Pa : ℝ) / 2 ^ 64)..((Pb : ℝ) / 2 ^ 64), wFW 5 k γ t := by
  set ta := (Pa : ℝ) / 2 ^ 64 with hta
  set tb := (Pb : ℝ) / 2 ^ 64 with htb
  have hπ := Real.pi_pos
  unfold pieceOk at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, ile_iff] at hp
  obtain ⟨⟨⟨⟨⟨⟨hwl, hA0⟩, hA⟩, hT0⟩, hTπ⟩, hbr⟩, hB⟩ := hp
  have hSCa := Fast.mem_sinCosPt 64 Pa
  have hSCb := Fast.mem_sinCosPt 64 Pb
  -- `A/2^40 ≤ C₅′(t_a)`
  have hAR : (A : ℝ) / 2 ^ 40 ≤ capDensity 5 ta := (scale24_le hA).trans (mem_dens5I hSCa.1).lo_le
  -- the witness `θ = T/2^64 ∈ [0, π]` and `θ ≥ β(t_b)`
  set θ := (T : ℝ) / 2 ^ 64 with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by exact_mod_cast hT0) (by positivity)
  have hθπ : θ ≤ π := (div64_le hTπ).trans (mem_piI 64).lo_le
  set z : ℝ := tan (γ / 2) / tan tb with hzdef
  have htg0 : 0 < tan (γ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have htb0 : 0 < tan tb := tan_pos_of_pos_of_lt_pi_div_two (by linarith) hb2
  have hz0 : 0 ≤ z := (div_pos htg0 htb0).le
  have hSCT := Fast.mem_sinCosPt 64 T
  have harc : Real.arccos z ≤ θ := by
    rcases hbr with hneg | hzb
    · have hcos : cos θ ≤ 0 :=
        hSCT.2.le_hi.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) (by positivity))
      have hθ2 : π / 2 ≤ θ := by
        refine le_of_not_gt fun hc => ?_
        have := cos_pos_of_mem_Ioo ⟨by linarith, hc⟩
        linarith
      exact (Real.arccos_le_pi_div_two.2 hz0).trans hθ2
    · unfold zBranch at hzb
      simp only [Bool.and_eq_true, ile_iff] at hzb
      obtain ⟨⟨⟨hc1, hs1⟩, ht1⟩, hzz⟩ := hzb
      have htanb := mem_divPos (by omega) hSCb.1 hSCb.2
      rw [← tan_eq_sin_div_cos] at htanb
      have hzI := mem_divPos (by omega) hTG htanb
      rw [← hzdef] at hzI
      have hcz : cos θ ≤ z := hSCT.2.le_hi.trans ((div64_le hzz).trans hzI.lo_le)
      rw [← Real.arccos_cos hθ0 hθπ]
      exact Real.arccos_le_arccos hcz
  have hBR : capMeasure (5 - 1) (Real.arccos z) ≤ (B : ℝ) / 2 ^ 40 := by
    rw [show (5 - 1 : ℕ) = 4 from rfl]
    refine (capMeasure_mono (by norm_num) ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨hθ0, hθπ⟩ harc).trans ?_
    exact (mem_cap4At T).le_hi.trans (le_scale24 hB)
  -- the term against the constant lower bound of the integrand
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hwR : (w : ℝ) / 2 ^ 40 ≤ tb - ta := by
    have := scale24_le hwl
    push_cast at this
    rw [sub_div] at this
    exact this
  set lowr : ℝ :=
    k * capDensity 5 ta * max 0 (1 - ((k : ℝ) - 1) * capMeasure (5 - 1) (Real.arccos z))
    with hlowr
  have h40 : (0 : ℝ) < 2 ^ 40 := by positivity
  have hterm : (termG k w A B : ℝ) / 2 ^ 40 ≤ (tb - ta) * lowr := by
    unfold termG
    rw [imax_eq]
    have hpp : (0 : Int) < twoPow 40 * twoPow 40 := by
      have := twoPow_pos 40; positivity
    have hdiv := int_div_le (w * k * A * max 0 (twoPow 40 - ((k : Int) - 1) * B)) hpp
    have hmax : max 0 (2 ^ 40 - ((k : ℝ) - 1) * (B : ℝ)) / 2 ^ 40 ≤
        max 0 (1 - ((k : ℝ) - 1) * capMeasure (5 - 1) (Real.arccos z)) := by
      rw [div_le_iff₀ h40]
      have := mul_le_mul_of_nonneg_left hBR hk1
      rcases le_or_gt (2 ^ 40 - ((k : ℝ) - 1) * (B : ℝ)) 0 with h0 | h0
      · rw [max_eq_left h0]; exact mul_nonneg (le_max_left _ _) h40.le
      · rw [max_eq_right h0.le]
        calc 2 ^ 40 - ((k : ℝ) - 1) * (B : ℝ)
            = (1 - ((k : ℝ) - 1) * ((B : ℝ) / 2 ^ 40)) * 2 ^ 40 := by field_simp
          _ ≤ max 0 (1 - ((k : ℝ) - 1) * capMeasure (5 - 1) (Real.arccos z)) * 2 ^ 40 := by
              apply mul_le_mul_of_nonneg_right _ h40.le
              exact le_trans (by linarith) (le_max_right _ _)
    have hw' : (0 : ℝ) ≤ (w : ℝ) / 2 ^ 40 := div_nonneg (by exact_mod_cast hw) h40.le
    have hA' : (0 : ℝ) ≤ (A : ℝ) / 2 ^ 40 := div_nonneg (by exact_mod_cast hA0) h40.le
    have hdens0 : 0 ≤ capDensity 5 ta := capDensity_nonneg (by linarith) (by linarith)
    calc ((w * k * A * max 0 (twoPow 40 - ((k : Int) - 1) * B) / (twoPow 40 * twoPow 40) : Int) : ℝ)
          / 2 ^ 40
        ≤ ((w * k * A * max 0 (twoPow 40 - ((k : Int) - 1) * B) : Int) : ℝ) /
            ((twoPow 40 * twoPow 40 : Int) : ℝ) / 2 ^ 40 := div_le_div_of_nonneg_right hdiv h40.le
      _ = ((w : ℝ) / 2 ^ 40) * k * ((A : ℝ) / 2 ^ 40) *
            (max 0 (2 ^ 40 - ((k : ℝ) - 1) * (B : ℝ)) / 2 ^ 40) := by
          push_cast
          simp only [twoPow_cast]
          field_simp
      _ ≤ (tb - ta) * k * capDensity 5 ta *
            max 0 (1 - ((k : ℝ) - 1) * capMeasure (5 - 1) (Real.arccos z)) := by
          apply mul_le_mul _ hmax (by positivity)
          · exact mul_nonneg (mul_nonneg (by linarith) hk0) hdens0
          · exact mul_le_mul (mul_le_mul_of_nonneg_right hwR hk0) hAR hA'
              (mul_nonneg (by linarith) hk0)
      _ = (tb - ta) * lowr := by rw [hlowr]; ring
  have hint := wFW_intervalIntegrable (k := k) (γ := γ) (by norm_num : 3 ≤ 5)
    (by linarith : 0 < ta) hab hb2
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
    (fun t ht => wFW_piece_lower (by norm_num : 3 ≤ 5) hk hγ0 hga hab hb2 ht)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-! ### One band -/

theorem pieceWalk_len {TG : DI} {w L H : Int} :
    ∀ (As Bs Ts : List Int) (l : Nat) (SC : DI × DI),
      pieceWalk TG w L H l SC As Bs Ts = true → l + As.length = 64 := by
  intro As
  induction As with
  | nil =>
    intro Bs Ts l SC h
    rcases Bs with _ | _ <;> rcases Ts with _ | _ <;> simp [pieceWalk] at h
    simpa using h
  | cons a As ih =>
    intro Bs Ts l SC h
    rcases Bs with _ | ⟨b, Bs⟩ <;> rcases Ts with _ | ⟨t, Ts⟩ <;>
      simp only [pieceWalk, Bool.and_eq_true, Bool.false_eq_true] at h
    have := ih Bs Ts (l + 1) _ h.2
    simp only [List.length_cons]
    omega

/-- The pieces of a band from piece `l` on bound the integral from `P_l` to `H`. -/
theorem pieceWalk_sound {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) {TG : DI}
    (hTG : Mem 64 TG (tan (γ / 2))) {k : ℕ} (hk : 1 ≤ k) {w L H : Int} (hw : 0 ≤ w)
    (hLH : L ≤ H) (hgL : γ / 2 ≤ (L : ℝ) / 2 ^ 64) (hH : (H : ℝ) / 2 ^ 64 < π / 2) :
    ∀ (As Bs Ts : List Int) (l : Nat),
      pieceWalk TG w L H l (Fast.sinCosPt 64 (piecePt L H l)) As Bs Ts = true →
      (bandSum k w As Bs : ℝ) / 2 ^ 40 ≤
        ∫ t in ((piecePt L H l : ℝ) / 2 ^ 64)..((H : ℝ) / 2 ^ 64), wFW 5 k γ t := by
  intro As
  induction As with
  | nil =>
    intro Bs Ts l h
    rcases Bs with _ | _ <;> rcases Ts with _ | _ <;>
      simp only [pieceWalk, decide_eq_true_eq, Bool.false_eq_true] at h
    subst h
    simp [bandSum, piecePt_64]
  | cons a As ih =>
    intro Bs Ts l h
    have hlen := pieceWalk_len _ _ _ _ _ h
    rcases Bs with _ | ⟨b, Bs⟩ <;> rcases Ts with _ | ⟨t, Ts⟩ <;>
      simp only [pieceWalk, Bool.and_eq_true, Bool.false_eq_true] at h
    obtain ⟨hp, hrest⟩ := h
    simp only [List.length_cons] at hlen
    have hl1 : l + 1 ≤ 64 := by omega
    have hPa := div64_le (le_piecePt hLH l)
    have hab := div64_le (piecePt_mono hLH (Nat.le_succ l))
    have hPbH := div64_le (piecePt_le hLH hl1)
    have hpiece := pieceOk_sound hγ0 hγπ hTG hk hw (hgL.trans hPa) hab (lt_of_le_of_lt hPbH hH) hp
    have hrest' := ih Bs Ts (l + 1) hrest
    have hπ := Real.pi_pos
    have hint : ∀ a b : ℝ, γ / 2 ≤ a → a ≤ b → b < π / 2 →
        IntervalIntegrable (wFW 5 k γ) volume a b := fun a b ha hab hb =>
      wFW_intervalIntegrable (by norm_num) (by linarith) hab hb
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint _ _ (hgL.trans hPa) hab (lt_of_le_of_lt hPbH hH))
      (hint _ _ ((hgL.trans hPa).trans hab) hPbH hH)]
    simp only [bandSum]
    push_cast
    rw [add_div]
    linarith

/-- What a passing band certifies, with `L = bandLo`, `H = bandHi` at scale `2^64`. -/
theorem bandOk_sound {F : FwFam} (hH : HeadFacts F) {i mi mj : ℕ} {w : Int}
    {As Bs Ts : List Int} (h : bandOk F i mi mj w As Bs Ts = true) :
    F.gamma / 2 ≤ (F.bandLo i mi : ℝ) / 2 ^ 64 ∧
      (F.bandLo i mi : ℝ) / 2 ^ 64 ≤ (F.bandHi mj : ℝ) / 2 ^ 64 ∧
      (F.bandHi mj : ℝ) / 2 ^ 64 ≤ (mj : ℝ) * π / F.J ∧ (F.bandHi mj : ℝ) / 2 ^ 64 < π / 2 ∧
      (i ≠ 0 → (mi : ℝ) * π / F.J ≤ (F.bandLo i mi : ℝ) / 2 ^ 64) ∧
      ∀ k, 1 ≤ k → (bandSum k w As Bs : ℝ) / 2 ^ 40 ≤
        ∫ t in ((F.bandLo i mi : ℝ) / 2 ^ 64)..((F.bandHi mj : ℝ) / 2 ^ 64), wFW 5 k F.gamma t := by
  unfold bandOk at h
  simp only [Bool.and_eq_true, ile_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hmj, hgL⟩, hLH⟩, hw⟩, hwalk⟩ := h
  have hπ := Real.pi_pos
  have hJ : (0 : ℝ) < F.J := by exact_mod_cast hH.J_pos
  have hγL : F.gamma / 2 ≤ (F.bandLo i mi : ℝ) / 2 ^ 64 := hH.le_g2hi.trans (div64_le hgL)
  have hHx : (F.bandHi mj : ℝ) / 2 ^ 64 ≤ (mj : ℝ) * π / F.J :=
    (mem_gridXc 64 hH.J_pos mj).lo_le
  have hxπ : (mj : ℝ) * π / F.J ≤ π / 2 := by
    rw [div_le_div_iff₀ hJ (by norm_num)]
    have : (2 * mj : ℝ) ≤ F.J := by exact_mod_cast hmj
    nlinarith
  have hH2 : (F.bandHi mj : ℝ) / 2 ^ 64 < π / 2 :=
    lt_of_le_of_ne (hHx.trans hxπ) (dyadic_ne_half_pi _)
  refine ⟨hγL, div64_le hLH, hHx, hH2, fun hi => ?_, fun k hk => ?_⟩
  · unfold FwFam.bandLo
    simp only [hi, ↓reduceIte]
    exact (mem_gridXc 64 hH.J_pos mi).le_hi
  · have := pieceWalk_sound hH.gamma_pos hH.gamma_lt hH.tg hk hw hLH hγL hH2 As Bs Ts 0
      (by rwa [piecePt_zero])
    rwa [piecePt_zero] at this

/-! ### The row -/

/-- The FW floor at `T`: `k C₅(γ/2) + ∫_{γ/2}^T w_FW`. -/
def Ifw (k : ℕ) (γ T : ℝ) : ℝ := k * capMeasure 5 (γ / 2) + ∫ t in (γ / 2)..T, wFW 5 k γ t

theorem Ifw_add {k : ℕ} {γ T L H : ℝ} (hγ0 : 0 < γ) (hT : γ / 2 ≤ T) (hTL : T ≤ L) (hLH : L ≤ H)
    (hH : H < π / 2) : Ifw k γ T + ∫ t in L..H, wFW 5 k γ t ≤ Ifw k γ H := by
  have hπ := Real.pi_pos
  have hint : ∀ a b : ℝ, γ / 2 ≤ a → a ≤ b → b < π / 2 →
      IntervalIntegrable (wFW 5 k γ) volume a b := fun a b ha hab hb =>
    wFW_intervalIntegrable (by norm_num) (by linarith) hab hb
  unfold Ifw
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ le_rfl hT (by linarith))
    (hint _ _ hT (hTL.trans hLH) hH),
    ← intervalIntegral.integral_add_adjacent_intervals (hint _ _ hT hTL (by linarith))
    (hint _ _ (hT.trans hTL) hLH hH)]
  have hnn : 0 ≤ ∫ t in T..L, wFW 5 k γ t :=
    intervalIntegral.integral_nonneg hTL fun t ht =>
      wFW_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  linarith

/-- The row walk is sound: every floor after node `x_0` is at most `G_E` at its node. Invariant:
the accumulator is below `Ifw` at `T`, the right end of the last band (or `γ/2`), which is at most
the left end of the next band; `prev` is below `G_E` at the current node `m_i`. -/
theorem rowGo_sound {F : FwFam} (hH : HeadFacts F) {k : ℕ} (hk : 1 ≤ k) {Ecode : Finset (E 5)}
    (hcard : Ecode.card = k) (hunit : ∀ η ∈ Ecode, ‖η‖ = 1) (hsep : Separated Ecode F.gamma) :
    ∀ (ms : List ℕ) (ws : List Int) (as bs ts : List (List Int)) (i mi : ℕ) (fs : List Int)
      (acc prev : Int) (T : ℝ),
      bandsOk F i (mi :: ms) ws as bs ts = true → rowGo k acc prev ms fs ws as bs = true →
      natStrictMono (mi :: ms) = true →
      (acc : ℝ) / 2 ^ 40 ≤ Ifw k F.gamma T → F.gamma / 2 ≤ T → T < π / 2 →
      (i = 0 → T ≤ (F.g2hi : ℝ) / 2 ^ 64) → (i ≠ 0 → T ≤ (mi : ℝ) * π / F.J) →
      (prev : ℝ) / 2 ^ 40 ≤ G Ecode ((mi : ℝ) * π / F.J) →
      ∀ (j : ℕ) (f : Int) (m : ℕ), fs[j]? = some f → ms[j]? = some m →
        (f : ℝ) / 2 ^ 40 ≤ G Ecode ((m : ℝ) * π / F.J) := by
  have hπ := Real.pi_pos
  have hJ : (0 : ℝ) < F.J := by exact_mod_cast hH.J_pos
  have hγ0 := hH.gamma_pos
  have hfw := fw_floor (by norm_num : 3 ≤ 5) Ecode hunit hγ0 hH.gamma_lt.le hsep
  rw [hcard] at hfw
  intro ms
  induction ms with
  | nil =>
    intro ws as bs ts i mi fs acc prev T _ hrow _ _ _ _ _ _ _ j f m _ hm
    simp at hm
  | cons mj ms ih =>
    intro ws as bs ts i mi fs acc prev T hb hrow hmono hacc hT hT2 hT0 hT1 hprev j f m hf hm
    have hmimj : (mi : ℝ) * π / F.J ≤ (mj : ℝ) * π / F.J := by
      have : (mi : ℝ) ≤ mj := by exact_mod_cast (natStrictMono_head hmono).le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hπ.le) hJ.le
    rcases fs with _ | ⟨f0, fs⟩
    · simp at hf
    rcases ws with _ | ⟨w, ws⟩
    · -- no band left: the floor carries the previous node's value
      rcases as with _ | ⟨a, as⟩ <;> rcases bs with _ | ⟨b, bs⟩ <;>
        simp only [rowGo, Bool.false_eq_true] at hrow
      obtain ⟨-, -, rfl⟩ := bandsOk_nil_inv hb
      simp only [Bool.and_eq_true, ile_iff] at hrow
      obtain ⟨hf0, hrest⟩ := hrow
      have hcur : (f0 : ℝ) / 2 ^ 40 ≤ G Ecode ((mj : ℝ) * π / F.J) :=
        ((div_le_div_of_nonneg_right (by exact_mod_cast hf0) (by positivity)).trans hprev).trans
          (G_mono Ecode hmimj)
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hf hm
        subst hf hm
        exact hcur
      · simp only [List.getElem?_cons_succ] at hf hm
        exact ih [] [] [] [] i mj fs acc prev T (bandsOk_nil F i _) hrest
          (natStrictMono_tail hmono) hacc hT hT2 hT0 (fun hi => (hT1 hi).trans hmimj)
          (hprev.trans (G_mono Ecode hmimj)) j f m hf hm
    · -- a band: the accumulator grows by the band's sum
      rcases as with _ | ⟨a, as⟩ <;> rcases bs with _ | ⟨b, bs⟩ <;>
        simp only [rowGo, Bool.false_eq_true] at hrow
      rcases ts with _ | ⟨t, ts⟩
      · simp [bandsOk] at hb
      simp only [bandsOk, Bool.and_eq_true] at hb
      obtain ⟨hband, hbs⟩ := hb
      simp only [Bool.and_eq_true, ile_iff] at hrow
      obtain ⟨hfv, hrest⟩ := hrow
      obtain ⟨hγL, hLH, hHx, hH2, hLx, hsum⟩ := bandOk_sound hH hband
      have hTL : T ≤ (F.bandLo i mi : ℝ) / 2 ^ 64 := by
        by_cases hi : i = 0
        · unfold FwFam.bandLo; simp only [hi, ↓reduceIte]; exact hT0 hi
        · exact (hT1 hi).trans (hLx hi)
      have hacc' : ((acc + bandSum k w a b : Int) : ℝ) / 2 ^ 40 ≤
          Ifw k F.gamma ((F.bandHi mj : ℝ) / 2 ^ 64) := by
        push_cast
        rw [add_div]
        have := Ifw_add (k := k) hγ0 hT hTL hLH hH2
        linarith [hsum k hk]
      have hv : (imin (acc + bandSum k w a b) (twoPow 40) : ℝ) / 2 ^ 40 ≤
          G Ecode ((mj : ℝ) * π / F.J) := by
        rw [imin_eq]
        refine le_trans ?_ (hacc'.trans ((hfw.2 _ (hγL.trans hLH) hH2).trans (G_mono Ecode hHx)))
        exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by positivity)
      have hcur : (f0 : ℝ) / 2 ^ 40 ≤ G Ecode ((mj : ℝ) * π / F.J) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hfv) (by positivity)).trans hv
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hf hm
        subst hf hm
        exact hcur
      · simp only [List.getElem?_cons_succ] at hf hm
        exact ih ws as bs ts (i + 1) mj fs _ _ _ hbs hrest (natStrictMono_tail hmono) hacc'
          (hγL.trans hLH) hH2 (fun h => absurd h (Nat.succ_ne_zero i)) (fun _ => hHx) hv j f m hf hm

/-- **The Theorem FW floor of a census row** (`lem:constraints` (i), `eq:fw-pointwise`): a
checked family table and a checked floor list bound `G_E` at every grid node, for every unit
`k`-code at the class separation. -/
theorem fw_floor_census {F : FwFam} (hF : fwFamCheck F = true) {k : ℕ} (hk : 1 ≤ k)
    {fL : List Int} (hrow : fwRowCheck F k fL = true) :
    ∀ Ecode : Finset (E 5), Ecode.card = k → (∀ η ∈ Ecode, ‖η‖ = 1) →
      Separated Ecode (Real.arccos (sepCos F.ra.val F.rb.val)) →
      ∀ i < F.nodes.length, ((fL.getD i 0 : Int) : ℝ) / 2 ^ 40 ≤
        G Ecode ((F.nodes.getD i 0 : ℝ) * Real.pi / F.J) := by
  intro Ecode hcard hunit hsep i hi
  unfold fwFamCheck at hF
  rw [Bool.and_eq_true] at hF
  obtain ⟨hhead, hbands⟩ := hF
  have hH := head_facts hhead
  have hπ := Real.pi_pos
  have hγ0 := hH.gamma_pos
  have hfw := fw_floor (by norm_num : 3 ≤ 5) Ecode hunit hγ0 hH.gamma_lt.le hsep
  rw [hcard] at hfw
  unfold fwRowCheck at hrow
  rcases hn : F.nodes with _ | ⟨m0, ms⟩
  · rw [hn] at hi; simp at hi
  rw [hn] at hrow hbands
  have hx0 : (m0 : ℝ) * π / F.J ≤ F.gamma / 2 := by simpa [hn] using hH.x0_le
  have hc0 : (F.c0 : ℝ) / 2 ^ 40 ≤ capMeasure 5 ((m0 : ℝ) * π / F.J) := by simpa [hn] using hH.c0
  have hmono : natStrictMono (m0 :: ms) = true := by simpa [hn] using hH.mono
  rcases fL with _ | ⟨f0, fs⟩
  · simp at hrow
  simp only [Bool.and_eq_true, ile_iff] at hrow
  obtain ⟨hf0, hgo⟩ := hrow
  have hJ : (0 : ℝ) < F.J := by exact_mod_cast hH.J_pos
  have hx00 : 0 ≤ (m0 : ℝ) * π / F.J := by positivity
  have hG0 : G Ecode ((m0 : ℝ) * π / F.J) = k * capMeasure 5 ((m0 : ℝ) * π / F.J) :=
    hfw.1 _ hx00 hx0
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hprev : (((k : Int) * F.c0 : Int) : ℝ) / 2 ^ 40 ≤ G Ecode ((m0 : ℝ) * π / F.J) := by
    rw [hG0]
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hc0 hk0
  rcases i with _ | j
  · simp only [List.getD_cons_zero]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hf0) (by positivity)).trans hprev
  · simp only [List.getD_cons_succ]
    have hjm : j < ms.length := by simp [hn] at hi; omega
    rcases hfj : fs[j]? with _ | f
    · rw [List.getD_eq_getElem?_getD, hfj]
      simpa using G_nonneg Ecode _
    rw [List.getD_eq_getElem?_getD, hfj, Option.getD_some]
    have hmj : ms[j]? = some (ms.getD j 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm]; rfl
    have hacc : (((k : Int) * F.cg2 : Int) : ℝ) / 2 ^ 40 ≤ Ifw k F.gamma (F.gamma / 2) := by
      unfold Ifw
      rw [intervalIntegral.integral_same, add_zero]
      push_cast
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hH.cg2 hk0
    exact rowGo_sound hH hk hcard hunit hsep ms F.W F.A F.B F.TH 0 m0 fs _ _ (F.gamma / 2)
      hbands hgo hmono hacc le_rfl (by linarith [hH.gamma_lt]) (fun _ => hH.le_g2hi)
      (fun h => absurd rfl h) hprev j f _ hfj hmj

end Sausage.Census
