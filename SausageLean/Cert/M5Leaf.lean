import SausageLean.Cert.Trig

/-!
# The d ≤ 7 calibration: ONE m5pass-style leaf in the kernel (lane `leanm3`, CERT-PLAN §4)

`SCOPE.md` §3.1: the per-leaf kernel cost of the R1 interval pass (`chain/m5pass_ivk.py`,
140 M leaves, 1.72 G kernel evaluations) is the one number that decides whether the d ≤ 7
families are kernel-feasible. This file implements the ARITHMETIC of one leaf's kernel
evaluation in the certified dyadic intervals of `Dyadic.lean`/`Trig.lean` and times it:

* `tri_area_iv` (Gauss–Bonnet area of the intersection of three equal caps, intrinsic): the
  three `r_p = √(1 − g_p²)`, `s = √(1 − c²)`, the three dihedral angles
  `D_i = arccos((g_o − g_a g_b)/(r_a r_b))`, the three `κ_p = c(1 − g_p)/(s r_p)` and
  `β_p = arccos κ_p`, the three `ext_q = arccos((g_q − c²)/(1 − c²))`, and the arc bookkeeping
  of the generic two-arc branch, `area = 2π − Σ pieces · c − ½ Σ ext`;
* the PD test as an EXACT integer Sylvester criterion on the scaled corner `⌊2^PDY cos⌋` (five
  leading principal minors by Laplace expansion), the kernel's replacement for m5pass's float
  Cholesky + Rump residual (B §2.7).

What IS certified here: the `arccos` enclosure (`acosV`, compute-then-verify against the
interval `cos`, `mem_acosV`) and every arithmetic enclosure. What is NOT: the geometric meaning
of the formula (that is the leaf's soundness lemma, a d ≤ 7 project of its own). The timing is
the deliverable; the branch bookkeeping is evaluated unconditionally (no `if` on margins), so a
timed leaf does at least the work of a real one.
-/

namespace Sausage.Cert.M5

open DI

/-! ### `arccos`: Newton for a candidate, then verified by the interval `cos` -/

/-- Newton iterations for `cos y = z` (`y ← y + (cos y − z)/sin y`) at a dyadic point, using
the lower ends of the `sin`/`cos` enclosures; `fuel` steps. Not trusted. -/
def acosNewton (p m : Nat) (z : Int) : Nat → Int → Int
  | 0, y => y
  | f + 1, y =>
    let sc := sinCos p ⟨y, y⟩ 2 m
    if sc.1.lo ≤ 0 then y
    else acosNewton p m z f (y + fdiv ((sc.2.lo - z) * twoPow p) sc.1.lo)

/-- A verified enclosure of `arccos z` for `z ∈ Z`: Newton candidates from BOTH ends (`arccos`
is decreasing: `arccos Z.hi` is the lower end, `arccos Z.lo` the upper), slack `2^(p−slackBits)`
outward, then CHECK `cos yhi ≤ Z.lo` and `Z.hi ≤ cos ylo` with the interval `cos` (decreasing
on `[0, π]`), and `0 ≤ ylo`, `yhi ≤ π`. Returns the enclosure and the verdict of the check. -/
def acosV (p m : Nat) (slackBits : Nat) (Z : DI) : DI × Bool :=
  let pi2 := (pi2DIp p).lo
  let y1 := acosNewton p m Z.hi 5 (pi2 - Z.hi)
  let y2 := acosNewton p m Z.lo 5 (pi2 - Z.lo)
  let sl := twoPow (p - slackBits)
  let ylo := y1 - sl
  let yhi := y2 + sl
  let clo := cosAnti p ⟨yhi, yhi⟩ 2 m
  let chi := cosAnti p ⟨ylo, ylo⟩ 2 m
  (⟨ylo, yhi⟩, ile 0 ylo && ile ylo (piI p).lo && ile 0 yhi && ile yhi (piI p).lo &&
    ile clo.hi Z.lo && ile Z.hi chi.lo)
where
  /-- `π/2` at scale `p`. -/
  pi2DIp (p : Nat) : DI := halve (piI p) 1

theorem mem_acosV {p m s : Nat} {Z : DI} {z : ℝ} (hZ : Mem p Z z)
    (hg : (acosV p m s Z).2 = true) : Mem p (acosV p m s Z).1 (Real.arccos z) := by
  unfold acosV at hg ⊢
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨h0, hloπ⟩, hhi0⟩, hπ⟩, hclo⟩, hchi⟩ := hg
  have h2p := twoPow_cast_pos p
  have hpi := mem_piI p
  -- names for the two dyadic ends
  set y1 := acosNewton p m Z.hi 5 ((halve (piI p) 1).lo - Z.hi)
  set y2 := acosNewton p m Z.lo 5 ((halve (piI p) 1).lo - Z.lo)
  set sl := twoPow (p - s)
  have hylo : Mem p ⟨y1 - sl, y1 - sl⟩ (((y1 - sl : Int) : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hyhi : Mem p ⟨y2 + sl, y2 + sl⟩ (((y2 + sl : Int) : ℝ) / 2 ^ p) := ⟨le_rfl, le_rfl⟩
  have hc1 := mem_cosAnti (m := m) hyhi 2
  have hc2 := mem_cosAnti (m := m) hylo 2
  have hylo0 : (0 : ℝ) ≤ ((y1 - sl : Int) : ℝ) / 2 ^ p :=
    div_nonneg (by exact_mod_cast (ile_iff _ _).1 h0) h2p.le
  have hyhiπ : ((y2 + sl : Int) : ℝ) / 2 ^ p ≤ Real.pi := by
    have : ((y2 + sl : Int) : ℝ) / 2 ^ p ≤ ((piI p).lo : ℝ) / 2 ^ p :=
      div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hπ) h2p.le
    exact this.trans hpi.1
  -- cos yhi ≤ z: arccos z ≤ yhi
  have hA : Real.cos (((y2 + sl : Int) : ℝ) / 2 ^ p) ≤ z :=
    hc1.le_of_hi_le hZ ((ile_iff _ _).1 hclo)
  -- z ≤ cos ylo: ylo ≤ arccos z
  have hB : z ≤ Real.cos (((y1 - sl : Int) : ℝ) / 2 ^ p) :=
    hZ.le_of_hi_le hc2 ((ile_iff _ _).1 hchi)
  have hylo_π : ((y1 - sl : Int) : ℝ) / 2 ^ p ≤ Real.pi := by
    have : ((y1 - sl : Int) : ℝ) / 2 ^ p ≤ ((piI p).lo : ℝ) / 2 ^ p :=
      div_le_div_of_nonneg_right (by exact_mod_cast (ile_iff _ _).1 hloπ) h2p.le
    exact this.trans hpi.1
  have hyhi_0 : (0 : ℝ) ≤ ((y2 + sl : Int) : ℝ) / 2 ^ p :=
    div_nonneg (by exact_mod_cast (ile_iff _ _).1 hhi0) h2p.le
  constructor
  · calc ((y1 - sl : Int) : ℝ) / 2 ^ p
        = Real.arccos (Real.cos (((y1 - sl : Int) : ℝ) / 2 ^ p)) :=
          (Real.arccos_cos hylo0 hylo_π).symm
      _ ≤ Real.arccos z := Real.arccos_le_arccos hB
  · calc Real.arccos z
        ≤ Real.arccos (Real.cos (((y2 + sl : Int) : ℝ) / 2 ^ p)) := Real.arccos_le_arccos hA
      _ = ((y2 + sl : Int) : ℝ) / 2 ^ p := Real.arccos_cos hyhi_0 hyhiπ

/-! ### The triple-cap area arithmetic (one `tri_area_iv` kernel evaluation) -/

/-- Inputs of one evaluation: the three Gram cosines of a triple and the cap cosine. -/
structure TriIn where
  g01 : DI
  g02 : DI
  g12 : DI
  c : DI

/-- One kernel evaluation: `(area, ok)`. Every `arccos` carries its verification bit; `ok` is
their conjunction with the positive-divisor guards. `sl` is the `arccos` slack in bits
(`acosV`'s `slackBits`: the enclosure is widened by `2^(p - s)` at each end before verification;
the calibration used `s = 30` at `p = 48`). -/
def triArea (p m sl : Nat) (t : TriIn) : DI × Bool :=
  let one := ofInt p 1
  let two := ofInt p 2
  -- r_p = √(1 − g_p²), s = √(1 − c²)
  let r0 := sqrtNN p (sub one (mul p t.g01 t.g01))
  let r1 := sqrtNN p (sub one (mul p t.g02 t.g02))
  let r2 := sqrtNN p (sub one (mul p t.g12 t.g12))
  let s := sqrtNN p (sub one (mul p t.c t.c))
  -- dihedral angles D_i = arccos((g_o − g_a g_b)/(r_a r_b))
  let d0 := divPos p (sub t.g12 (mul p t.g01 t.g02)) (mul p r0 r1)
  let d1 := divPos p (sub t.g02 (mul p t.g01 t.g12)) (mul p r0 r2)
  let d2 := divPos p (sub t.g01 (mul p t.g02 t.g12)) (mul p r1 r2)
  let D0 := acosV p m sl d0
  let D1 := acosV p m sl d1
  let D2 := acosV p m sl d2
  -- κ_p = c(1 − g_p)/(s r_p), β_p = arccos κ_p
  let k0 := divPos p (mul p t.c (sub one t.g01)) (mul p s r0)
  let k1 := divPos p (mul p t.c (sub one t.g02)) (mul p s r1)
  let k2 := divPos p (mul p t.c (sub one t.g12)) (mul p s r2)
  let B0 := acosV p m sl k0
  let B1 := acosV p m sl k1
  let B2 := acosV p m sl k2
  -- ext_q = arccos((g_q − c²)/(1 − c²))
  let c2 := mul p t.c t.c
  let e0 := divPos p (sub t.g01 c2) (sub one c2)
  let e1 := divPos p (sub t.g02 c2) (sub one c2)
  let e2 := divPos p (sub t.g12 c2) (sub one c2)
  let E0 := acosV p m sl e0
  let E1 := acosV p m sl e1
  let E2 := acosV p m sl e2
  -- generic two-arc branch on each circle: la = 2β_a, lb = 2β_b, rr = D − β_b + β_a,
  -- piece = la − rr (B starts inside A and runs past it), curv += piece · c, ex += ext_a + ext_b
  let circle (D Ba Bb Ea Eb : DI) : DI × DI :=
    let la := mul p two Ba
    let lb := mul p two Bb
    let rr := add (sub D Bb) Ba
    let _e := add rr lb
    let piece := sub la rr
    (mul p piece t.c, add Ea Eb)
  let c0 := circle D0.1 B0.1 B1.1 E0.1 E1.1
  let c1 := circle D1.1 B0.1 B2.1 E0.1 E2.1
  let c2' := circle D2.1 B1.1 B2.1 E1.1 E2.1
  let curv := add (add c0.1 c1.1) c2'.1
  let ex := add (add c0.2 c1.2) c2'.2
  let area := sub (sub (mul p two (piI p)) curv) (halve ex 1)
  (area, D0.2 && D1.2 && D2.2 && B0.2 && B1.2 && B2.2 && E0.2 && E1.2 && E2.2 &&
    ile 1 (mul p r0 r1).lo && ile 1 (mul p r0 r2).lo && ile 1 (mul p r1 r2).lo &&
    ile 1 (mul p s r0).lo && ile 1 (mul p s r1).lo && ile 1 (mul p s r2).lo &&
    ile 1 (sub one c2).lo)

/-! ### The exact integer PD test on the scaled corner (Sylvester's criterion) -/

/-- Laplace expansion along the first row, for a square matrix as a list of rows; structural
recursion on the size `n` (the kernel does not evaluate well-founded recursion). -/
def detN : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, row :: rest =>
    (List.range (n + 1)).foldl (fun acc j =>
      let minor := rest.map fun r => (r.take j) ++ (r.drop (j + 1))
      let sgn : Int := if j % 2 = 0 then 1 else -1
      acc + sgn * (row.getD j 0) * detN n minor) 0

def det (A : List (List Int)) : Int := detN A.length A

/-- The leading principal `k × k` submatrix. -/
def leading (A : List (List Int)) (k : Nat) : List (List Int) :=
  (A.take k).map fun r => r.take k

/-- Sylvester: every leading principal minor positive. -/
def sylvesterPD (A : List (List Int)) : Bool :=
  (List.range A.length).all fun k => decide (0 < det (leading A (k + 1)))

/-- The scaled integer corner of a 5-point Gram box from its ten lower cosine bounds (at
scale `2^pdy`): `2^pdy` on the diagonal, `⌊2^pdy · cd_k⌋` off it. -/
def corner5 (pdy : Nat) (cd : List Int) : List (List Int) :=
  let one : Int := twoPow pdy
  let g (i j : Nat) : Int :=
    if i = j then one else
    let k := if i < j then (i, j) else (j, i)
    let idx := match k with
      | (0, 1) => 0 | (0, 2) => 1 | (0, 3) => 2 | (0, 4) => 3 | (1, 2) => 4
      | (1, 3) => 5 | (1, 4) => 6 | (2, 3) => 7 | (2, 4) => 8 | _ => 9
    cd.getD idx 0
  (List.range 5).map fun i => (List.range 5).map fun j => g i j

/-! ### One leaf, for timing -/

/-- One leaf: one triple-cap evaluation (the kernel call) and one PD test on the corner. -/
def leaf (p m sl : Nat) (t : TriIn) (pdy : Nat) (cd : List Int) : Bool :=
  (triArea p m sl t).2 && sylvesterPD (corner5 pdy cd)

end Sausage.Cert.M5
