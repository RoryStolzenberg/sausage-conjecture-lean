import SausageLean.Cert.Fast

/-!
# The S² union of three caps with UNEQUAL radii, in the kernel's interval arithmetic

STATUS: LIVE — `leand7-union3` (Opus helper of lane `leand7`), 2026-10-07. Brief:
`chain/mailbox/briefs/20261007-0025-leand7-union3-brief.md`. Consumer: `lean/D7-PLAN.md` §9
(the kernel checker for lane `d7red`'s Lemma D, `chain/d7red_REPORT.md` §6), whose per-box
profile needs `U_i(s)`, the normalised area of a union of three caps on an S² tangent sphere with
three DIFFERENT cosine radii. `M5.triArea`/`M5.triAreaF` do equal radii only.

## What is computed

`union3 p sl g01 g02 g12 c0 c1 c2 : DI × Bool`: an enclosure (scale `p`) of the fraction of `4π`
covered by `cap(v₀, ρ₀) ∪ cap(v₁, ρ₁) ∪ cap(v₂, ρ₂)`, for unit vectors with Gram cosines
`g01, g02, g12` and cosine radii `cᵢ = cos ρᵢ ∈ (0, 1)` (all intervals), by inclusion–exclusion
`union = Σ caps − Σ lenses + triple` (steradians), divided by `4π`. `.2` is the conjunction of
every divisor guard and of the verification bit of every `arccos` whose value enters the result.

* **cap**: `2π(1 − cᵢ)`.
* **per ordered pair** (circle `a`, cap `b`; Gram `g`, `s = √(1 − c²)`, `r = √(1 − g²)`):
  `κ_ab = (c_b − c_a g)/(s_a r)`, the cosine of the half-angle `β_ab` (seen from `v_a` along
  circle `a`, centred on the direction of `v_b`) of the arc of circle `a` inside cap `b`
  (a point `x = c_a v_a + s_a(cos φ u + sin φ w)` of circle `a` has `x·v_b = c_a g + s_a r cos φ`).
  This generalises `triAreaF`'s `κ_p = c(1 − g)/(s r)`. **Decision** (margin `η = ⌊2^p/10⁴⌋`,
  i.e. `m5pass_ivk.ETA_A = 1e−4`, on the cosine `κ` exactly as `m5pass_ivk.tri_area_iv` does):
  `miss` (circle `a` outside cap `b`) iff `κ.lo ≥ 1 + η`; `inside` (circle `a` ⊂ cap `b`) iff
  `κ.hi ≤ −1 − η`; `arc` iff `−1 + η ≤ κ.lo` and `κ.hi ≤ 1 − η`; otherwise `undec`.
* **per unordered pair**: `e_ab = (g − c_a c_b)/(s_a s_b) = cos E_ab`, `E_ab` the exterior angle at
  a crossing of circles `a`, `b` (the angle between the inward normals `(v − c x)/s` there);
  certified usable iff `−1 + η ≤ e.lo`, `e.hi ≤ 1 − η` (`m5pass_ivk`'s `eok`).
* **lens** (`lens2`): `miss/miss` ⟹ disjoint, `0`; `miss/inside` ⟹ cap `b` ⊂ cap `a`, `cap_b`;
  `inside/miss` ⟹ `cap_a`; `arc/arc` with `e` usable ⟹ Gauss–Bonnet on the two-gon (two arcs of
  geodesic curvature `cot ρ`, lengths `2β sin ρ`, two corners of exterior angle `E`):
  `lens = 2π − 2(c_a β_ab + c_b β_ba + E_ab)`. Derived here (the S² analogue of the arc
  bookkeeping of `chain/m5pass_ivk.py` `tri_area_iv`; checked against Monte Carlo, below).
  ANY other combination: the sound fallback `[0, min(cap_a, cap_b)]`.
* **triple** (`triple3`), in this order:
  1. some pair `miss/miss` (certified disjoint) ⟹ `[0, 0]`;
  2. some pair certified nested (cap `b` ⊂ cap `a`) ⟹ triple `= cap_b ∩ cap_k`, i.e. the lens
     enclosure of `(b, k)` (`k` the third index);
  3. otherwise `m5pass_ivk.tri_area_iv`'s per-circle Gauss–Bonnet bookkeeping, generalised to
     per-circle curvature `cᵢ` and per-(circle, neighbour) half-arcs `β_ij`: dihedral angles
     `D_i = arccos((g_jk − g_ij g_ik)/(r_ij r_ik))` (as `triAreaF`); on circle `i` the arc in
     cap `j` is `A = [−β_ij, β_ij]`, the arc in cap `k` is `B = [D_i − β_ik, D_i + β_ik]`; branches
     (each taken only when certified): a neighbour `undec` ⟹ FAIL; a neighbour `miss` ⟹ circle
     contributes nothing; both `inside` ⟹ the full circle, `2π cᵢ`; one `inside` ⟹ one arc
     `2β` (needs `2β.lo ≥ η`), corners `2E`; both `arc` ⟹ `rr = D − β_ik + β_ij` (start of `B`
     after start of `A`, sign certified with margin `η`, `+2π` if negative), `e = rr + 2β_ik`, the
     six margins of `tri_area_iv` (`rr` vs `2π`, `la`; `e` vs `la`, `2π`; `e − 2π` vs `la`), then
     piece 1 if `rr < la` (`B ⊂ A`: `2β_ik`, corners `2E_ik`; else `la − rr`, corners
     `E_ik + E_ij`), piece 2 if `e > 2π` (wrap: `e − 2π`, corners `E_ij + E_ik`; or `A ⊂ B`: `la`,
     corners `2E_ij`), each piece needing `.lo ≥ η` and its corners' `e` usable. Area
     `= 2π − Σᵢ cᵢ·pieces − ½ Σ corners` (lower end clamped at `0`, as `tri_area_iv`), or `[0, 0]`
     when no circle contributes an arc (the region has no boundary, so it is empty).
  4. ANY failed decision in 3: the sound fallback `[0, min of the three lens upper ends]`
     (the triple lies in every lens; this is ≤ the brief's `[0, min cap]`).

## What is and is not certified

Every arithmetic enclosure is sound by construction: only `Dyadic` operations (`add`, `sub`,
`mul`, `divPos` behind a `.lo ≥ 1` guard in `.2`, `sqrtNN`, `piI`) and `Fast.acosFastPt`
(`mem_acosFastPt`, its bit in `.2` wherever its value is used). NOT certified here: that the
formulas and branch decisions ARE the areas (the leaf's geometry lemma, a project of its own).

## Rulers and plants (rules 7, 19, 23) — results at the foot of the file and in the commit

1. equal radii: `triple3`'s value against `M5.triAreaF 48 24` (overlap of enclosures) at leanm3's
   calibration triple `(0.70, 0.62, 0.55, c = 0.819)` and five further points;
2. Monte Carlo (scratch `leand7-union3/mc_ruler.py`, numpy, `N = 10⁶`, six UNEQUAL-radius
   configurations incl. a disjoint pair, a nested pair, all three meeting): the MC fraction inside
   `union3`'s enclosure;
3. plant: `− triple` in place of `+ triple` (`union3Plant`) must leave the MC bracket on the
   all-three-meet configuration;
4. timing under `decide +kernel` (scratch `leand7-union3/bench/`).
-/

namespace Sausage.Cert.Union3

open Sausage.Cert Sausage.Cert.DI

/-- The decision for circle `a` against cap `b`. -/
inductive St where
  /-- circle `a` crosses cap `b`'s boundary: an arc of half-angle `β_ab` lies inside -/
  | arc
  /-- circle `a` lies outside cap `b` -/
  | miss
  /-- circle `a` lies inside cap `b` -/
  | inside
  /-- not certified at margin `η` -/
  | undec

/-- One ordered pair's data: the decision and `arccos κ_ab` (a lazily evaluated term: the kernel
only reduces it where a taken branch uses it). -/
structure Dir where
  st : St
  B : DI × Bool

/-- One unordered pair's data. -/
structure PairD where
  ab : Dir
  ba : Dir
  /-- `e = cos E` certified in `[−1 + η, 1 − η]` -/
  eok : Bool
  E : DI × Bool
  /-- the divisor guards of `κ_ab`, `κ_ba`, `e` -/
  guard : Bool

/-- The margin `η = ⌊2^p / 10⁴⌋` (`m5pass_ivk.ETA_A = 1e−4`) at scale `p`. -/
def eta (p : Nat) : Int := fdiv (twoPow p) 10000

/-- `|I − T| ≥ η` certified (the two intervals separated by at least `η`). -/
def far (I T : DI) (η : Int) : Bool := ile (I.hi + η) T.lo || ile (T.hi + η) I.lo

/-- `x ∈ [−1 + η, 1 − η]` certified. -/
def inner (p : Nat) (η : Int) (K : DI) : Bool :=
  ile (K.hi + η) (twoPow p) && ile (isub η (twoPow p)) K.lo

def dirOf (p sl : Nat) (η : Int) (K : DI) : Dir :=
  let st := if ile (twoPow p + η) K.lo then St.miss
    else if ile (K.hi + η + twoPow p) 0 then St.inside
    else if inner p η K then St.arc else St.undec
  ⟨st, Fast.acosFastPt p sl K⟩

/-- Pair `(a, b)`: Gram `g`, cosines `ca, cb`, sines `sa, sb`, `r = √(1 − g²)`. -/
def pairOf (p sl : Nat) (η : Int) (g ca cb sa sb r : DI) : PairD :=
  let da := mul p sa r
  let db := mul p sb r
  let de := mul p sa sb
  let e := divPos p (sub g (mul p ca cb)) de
  ⟨dirOf p sl η (divPos p (sub cb (mul p ca g)) da),
   dirOf p sl η (divPos p (sub ca (mul p cb g)) db),
   inner p η e, Fast.acosFastPt p sl e,
   ile 1 da.lo && ile 1 db.lo && ile 1 de.lo⟩

/-- The lens `cap_a ∩ cap_b` (steradians) and its bit. `capA`, `capB` are the cap areas. -/
def lens2 (p : Nat) (twoPi ca cb capA capB : DI) (P : PairD) : DI × Bool :=
  let fb : DI × Bool := (⟨0, imin capA.hi capB.hi⟩, true)
  match P.ab.st, P.ba.st with
  | .miss, .miss => (⟨0, 0⟩, true)
  | .miss, .inside => (capB, true)
  | .inside, .miss => (capA, true)
  | .arc, .arc =>
    if P.eok then
      let t := add (add (mul p ca P.ab.B.1) (mul p cb P.ba.B.1)) P.E.1
      (sub twoPi (add t t), P.ab.B.2 && P.ba.B.2 && P.E.2)
    else fb
  | _, _ => fb

/-- One circle's contribution to the triple's Gauss–Bonnet sum. -/
structure CC where
  /-- every decision certified -/
  dec : Bool
  /-- at least one arc -/
  arc : Bool
  /-- `Σ pieces · c` -/
  curv : DI
  /-- `Σ` exterior angles at the pieces' endpoints (each corner is seen from both circles) -/
  ext : DI
  /-- verification bits of the `arccos` values used -/
  ok : Bool

def zI : DI := ⟨0, 0⟩

def ccNone : CC := ⟨true, false, zI, zI, true⟩
def ccFail : CC := ⟨false, false, zI, zI, true⟩

/-- One arc `[−β, β]` (the other neighbour's cap contains the whole circle). -/
def oneArc (p : Nat) (η : Int) (c : DI) (B E : DI × Bool) (eok : Bool) : CC :=
  let l := add B.1 B.1
  ⟨ile η l.lo && eok, true, mul p l c, add E.1 E.1, B.2 && E.2⟩

/-- Two arcs on one circle: `A = [−β_j, β_j]`, `B = [D − β_k, D + β_k]`; the generic bookkeeping
of `m5pass_ivk.tri_area_iv` (branches `BINA`, `PART`, `WRAP`, `AINB`, `DISJ`). -/
def twoArc (p : Nat) (η : Int) (twoPi c D bj bk : DI) (Ej Ek : DI × Bool) (ej ek : Bool) : CC :=
  let la := add bj bj
  let lb := add bk bk
  let rr0 := add (sub D bk) bj
  let pos := ile η rr0.lo
  let neg := ile (rr0.hi + η) 0
  let rr := if pos then rr0 else add rr0 twoPi
  let e := add rr lb
  let ew := sub e twoPi
  let m := (pos || neg) && far rr twoPi η && far rr la η && far e la η && far e twoPi η &&
    far ew la η
  -- piece 1: `B` starts inside `A`
  let has1 := ile rr.hi la.lo
  let inA := ile e.hi la.lo
  let pc1 := if inA then lb else sub la rr
  let ex1 := if inA then add Ek.1 Ek.1 else add Ek.1 Ej.1
  let d1 := ile η pc1.lo && (if inA then ek else ek && ej)
  let b1 := if inA then Ek.2 else Ek.2 && Ej.2
  -- piece 2: `B` wraps past `2π` into `A`
  let has2 := ile twoPi.hi e.lo
  let wIn := ile ew.hi la.lo
  let pc2 := if wIn then ew else la
  let ex2 := if wIn then add Ej.1 Ek.1 else add Ej.1 Ej.1
  let d2 := ile η pc2.lo && (if wIn then ej && ek else ej)
  let b2 := if wIn then Ej.2 && Ek.2 else Ej.2
  let curv := add (if has1 then mul p pc1 c else zI) (if has2 then mul p pc2 c else zI)
  let ext := add (if has1 then ex1 else zI) (if has2 then ex2 else zI)
  ⟨m && (!has1 || d1) && (!has2 || d2), has1 || has2, curv, ext,
    (!has1 || b1) && (!has2 || b2)⟩

/-- Circle `i` with curvature cosine `c`, dihedral angle `D` (with its bit), neighbours `j`, `k`
(`dj`: circle `i` against cap `j`), their exterior angles and usability flags. -/
def circleC (p : Nat) (η : Int) (twoPi c : DI) (D : DI × Bool) (dj dk : Dir)
    (Ej Ek : DI × Bool) (ej ek : Bool) : CC :=
  match dj.st, dk.st with
  | .undec, _ => ccFail
  | _, .undec => ccFail
  | .miss, _ => ccNone
  | _, .miss => ccNone
  | .inside, .inside => ⟨true, true, mul p twoPi c, zI, true⟩
  | .inside, .arc => oneArc p η c dk.B Ek ek
  | .arc, .inside => oneArc p η c dj.B Ej ej
  | .arc, .arc =>
    let r := twoArc p η twoPi c D.1 dj.B.1 dk.B.1 Ej Ek ej ek
    ⟨r.dec, r.arc, r.curv, r.ext, r.ok && D.2 && dj.B.2 && dk.B.2⟩

def isMissMiss (P : PairD) : Bool :=
  match P.ab.st, P.ba.st with
  | .miss, .miss => true
  | _, _ => false

/-- `0`: not nested; `1`: cap `b` ⊂ cap `a`; `2`: cap `a` ⊂ cap `b`. -/
def nest (P : PairD) : Nat :=
  match P.ab.st, P.ba.st with
  | .miss, .inside => 1
  | .inside, .miss => 2
  | _, _ => 0

/-- The shared precomputation of one union. -/
structure Pre where
  twoPi : DI
  c0 : DI
  c1 : DI
  c2 : DI
  cap0 : DI
  cap1 : DI
  cap2 : DI
  r01 : DI
  r02 : DI
  r12 : DI
  P01 : PairD
  P02 : PairD
  P12 : PairD
  guard : Bool

def pre (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : Pre :=
  let one := ofInt p 1
  let η := eta p
  let twoPi := add (piI p) (piI p)
  let s0 := sqrtNN p (sub one (mul p c0 c0))
  let s1 := sqrtNN p (sub one (mul p c1 c1))
  let s2 := sqrtNN p (sub one (mul p c2 c2))
  let r01 := sqrtNN p (sub one (mul p g01 g01))
  let r02 := sqrtNN p (sub one (mul p g02 g02))
  let r12 := sqrtNN p (sub one (mul p g12 g12))
  let P01 := pairOf p sl η g01 c0 c1 s0 s1 r01
  let P02 := pairOf p sl η g02 c0 c2 s0 s2 r02
  let P12 := pairOf p sl η g12 c1 c2 s1 s2 r12
  ⟨twoPi, c0, c1, c2,
   mul p twoPi (sub one c0), mul p twoPi (sub one c1), mul p twoPi (sub one c2),
   r01, r02, r12, P01, P02, P12, P01.guard && P02.guard && P12.guard⟩

def lenses (p : Nat) (q : Pre) : (DI × Bool) × (DI × Bool) × (DI × Bool) :=
  (lens2 p q.twoPi q.c0 q.c1 q.cap0 q.cap1 q.P01,
   lens2 p q.twoPi q.c0 q.c2 q.cap0 q.cap2 q.P02,
   lens2 p q.twoPi q.c1 q.c2 q.cap1 q.cap2 q.P12)

/-- The triple intersection (steradians) and its bit, given the three lens enclosures. -/
def triple3 (p sl : Nat) (g01 g02 g12 : DI) (q : Pre)
    (L01 L02 L12 : DI × Bool) : DI × Bool :=
  let η := eta p
  if isMissMiss q.P01 || isMissMiss q.P02 || isMissMiss q.P12 then (zI, true) else
  -- nested pair (a, b): cap b ⊂ cap a ⟹ triple = lens(b, k); cap a ⊂ cap b ⟹ lens(a, k)
  match nest q.P01, nest q.P02, nest q.P12 with
  | 1, _, _ => L12
  | 2, _, _ => L02
  | _, 1, _ => L12
  | _, 2, _ => L01
  | _, _, 1 => L02
  | _, _, 2 => L01
  | _, _, _ =>
    let dang (num : DI) (ra rb : DI) : DI × Bool :=
      let den := mul p ra rb
      let a := Fast.acosFastPt p sl (divPos p num den)
      (a.1, a.2 && ile 1 den.lo)
    let D0 := dang (sub g12 (mul p g01 g02)) q.r01 q.r02
    let D1 := dang (sub g02 (mul p g01 g12)) q.r01 q.r12
    let D2 := dang (sub g01 (mul p g02 g12)) q.r02 q.r12
    let C0 := circleC p η q.twoPi q.c0 D0 q.P01.ab q.P02.ab q.P01.E q.P02.E q.P01.eok q.P02.eok
    let C1 := circleC p η q.twoPi q.c1 D1 q.P01.ba q.P12.ab q.P01.E q.P12.E q.P01.eok q.P12.eok
    let C2 := circleC p η q.twoPi q.c2 D2 q.P02.ba q.P12.ba q.P02.E q.P12.E q.P02.eok q.P12.eok
    if C0.dec && C1.dec && C2.dec then
      if C0.arc || C1.arc || C2.arc then
        let curv := add (add C0.curv C1.curv) C2.curv
        let ext := add (add C0.ext C1.ext) C2.ext
        let a := sub (sub q.twoPi curv) (halve ext 1)
        (⟨imax a.lo 0, a.hi⟩, C0.ok && C1.ok && C2.ok)
      else (zI, true)
    else (⟨0, imin (imin L01.1.hi L02.1.hi) L12.1.hi⟩, true)

/-- All the pieces of one union (for the rulers). `frac` is the normalised union. -/
structure Parts where
  capSum : DI
  L01 : DI × Bool
  L02 : DI × Bool
  L12 : DI × Bool
  T : DI × Bool
  frac : DI
  ok : Bool

def parts (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) (tripleSign : Bool := true) : Parts :=
  let q := pre p sl g01 g02 g12 c0 c1 c2
  let L := lenses p q
  let T := triple3 p sl g01 g02 g12 q L.1 L.2.1 L.2.2
  let capSum := add (add q.cap0 q.cap1) q.cap2
  let lsum := add (add L.1.1 L.2.1.1) L.2.2.1
  let u := if tripleSign then add (sub capSum lsum) T.1 else sub (sub capSum lsum) T.1
  let fourPi := add q.twoPi q.twoPi
  ⟨capSum, L.1, L.2.1, L.2.2, T, divPos p u fourPi,
   q.guard && L.1.2 && L.2.1.2 && L.2.2.2 && T.2 && ile 1 fourPi.lo⟩

/-- **The deliverable**: the normalised area of the union of the three caps, and its bit. -/
def union3 (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : DI × Bool :=
  let r := parts p sl g01 g02 g12 c0 c1 c2
  (r.frac, r.ok)

/-- PLANT (ruler 3, never a deliverable): the triple term with the wrong sign. -/
def union3Plant (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : DI × Bool :=
  let r := parts p sl g01 g02 g12 c0 c1 c2 false
  (r.frac, r.ok)

/-- Timing helper: one pair's lens alone (pair `(0, 1)`). -/
def lensOnly (p sl : Nat) (g c0 c1 : DI) : DI × Bool :=
  let one := ofInt p 1
  let twoPi := add (piI p) (piI p)
  let s0 := sqrtNN p (sub one (mul p c0 c0))
  let s1 := sqrtNN p (sub one (mul p c1 c1))
  let r := sqrtNN p (sub one (mul p g g))
  let P := pairOf p sl (eta p) g c0 c1 s0 s1 r
  let l := lens2 p twoPi c0 c1 (mul p twoPi (sub one c0)) (mul p twoPi (sub one c1)) P
  (l.1, l.2 && P.guard)

/-- Timing helper: the triple term alone (it forces the three pairs' data and lenses it uses). -/
def tripleOnly (p sl : Nat) (g01 g02 g12 c0 c1 c2 : DI) : DI × Bool :=
  let q := pre p sl g01 g02 g12 c0 c1 c2
  let L := lenses p q
  triple3 p sl g01 g02 g12 q L.1 L.2.1 L.2.2

/-! ## Ruler record (2026-10-07; scratch `leand7-union3/`: `Rulers.lean` → `rulers_out.txt`,
`mc_ruler.py` → `mc_ruler_out.txt`; all at `p = 48`, `sl = 24`, POINT inputs at scale `2^48`)

1. Equal radii, `triple3` vs `M5.triAreaF 48 24`, steradians, six points `(g01, g02, g12, c)`:
   `(0.70, 0.62, 0.55, 0.819)` [leanm3's calibration] `[0.033244778, 0.033246600]` both;
   `(0.65, 0.60, 0.58, 0.80)` `[0.053581954, 0.053583742]`; `(0.75, 0.70, 0.72, 0.85)`
   `[0.054906362, 0.054908240]`; `(0.50, 0.55, 0.60, 0.70)` `[0.200540649, 0.200542258]`;
   `(0.80, 0.78, 0.76, 0.90)` `[0.015623110, 0.015625077]`; `(0.60, 0.60, 0.60, 0.75)`
   `[0.141645258, 0.141646957]` — the two enclosures agree to the printed 1e−12 digits at all six
   (widths differ by ≤ 6 ulp), every bit `true`. This ruler is NOT kind-different: at equal radii
   the arithmetic is the same formula (it checks the generalisation reduces correctly, no more).
2. Monte Carlo (kind-different: sampling of the indicator on explicit vectors, no Gauss–Bonnet),
   six unequal-radius configurations; `|MC − enclosure| / sd` at `N = 10⁶` / `N = 10⁸`; enclosure
   widths (fraction of `4π`) `0.6–2.4·10⁻⁷`; all bits `true`:
   `meet3` (PART/PART/PART) 1.25 / 0.68; `nest` (cap 1 ⊂ cap 0) 0.07 / 0.58; `lensin`
   (BinA/DISJ/AinB: lens(0,2) ⊂ cap 1) 1.29 / 1.30; `disj` (caps 0, 1 disjoint) 0.03 / 0.50;
   `empty3` (three lenses, empty triple) 0.49 / 1.59; `wrap` (BinA/BinA/PART+WRAP) 1.01 / 0.77.
   Acceptance `≤ 4`: PASS at both N.
3. Plant `union3Plant` (`− triple`) on `meet3`: moved `0.5870643 → 0.4143556` (by `0.172709` in
   fraction units), `352 sd` (N = 10⁶) / `3507 sd` (N = 10⁸) outside the MC value: DETECTED. On
   `disj`, `empty3` the plant moves the result by `0` (triple `= [0, 0]` there): non-discriminating
   at those two, by construction.
Held parameters: `p = 48`, `sl = 24`, `η = ⌊2^48/10⁴⌋`, point (zero-width) inputs; the branches
`one`/`full` of `circleC` are not reached by these six (the nested shortcut pre-empts them); they
were exercised only in the float mirror with the shortcuts disabled (`mirror_noshort.py`, 600
random configurations, MC agreement within 5 sd, 0 failures).
-/

/-! ## Timing record (ruler 4; 2026-10-07, toolchain v4.35.0-rc3, `nice -n 10`; scratch
`leand7-union3/bench/`: `gen.py` → `b_*.lean`, `cpu.sh` → `cpu.txt`, `run.sh` → `timing.txt`)

20 theorems `(f 48 24 …).2 = true := by decide +kernel` per file, inputs `+N·1000` ulp (all six),
three runs. The machine was at load1 **68–75 on 32 cores** throughout (no quiet window), so wall
clock moved by up to 2× between runs; user CPU seconds (`/usr/bin/time`, minus the import-only
file's 3.6 s) were stable to ±10 % and are the primary number. ms per call, CPU median (wall
minus the same run's import-only wall, range over the three runs — the brief's metric, too noisy
here to quote as a point):

| what | CPU ms | wall ms |
|---|---|---|
| `Fast.acosFastPt 48 24` alone (reference, same window) | 33 | — |
| `M5.triAreaF 48 24` (reference, equal radii, 9 arccos) | 316 | 400–890 |
| `lensOnly`, genuine lens (3 arccos) | 127 | 36–818 |
| `tripleOnly`, all-meet (forces 3 lenses + 3 dihedral arccos) | 466 | 838–1466 |
| `union3`, all-meet (`meet3`, 12 arccos) | **468** | 656–1220 |
| `union3`, one disjoint pair (`disj`, 6 arccos) | 270 | 304–751 |
| lens / triple with a certified-disjoint pair (no arccos) | 34 / 25 | — |

So the triple's own increment is ≈ 90 ms CPU (3 dihedral `arccos` + bookkeeping) on top of the
three lenses' ≈ 380. In units of the same-window `acosFastPt` a union costs ≈ 14 `arccos`;
`acosFastPt`'s quiet-machine figure (`Fast.lean` table: 10 ms, load ≈ 4) puts a quiet union at
≈ 140 ms — an INFERENCE by that ratio, not a quiet-machine measurement.
-/

end Sausage.Cert.Union3
