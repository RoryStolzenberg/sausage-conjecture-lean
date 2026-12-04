#!/usr/bin/env python3
r"""dispatch_mid.py -- emit the dispatch of `Sausage.AllD.dp_bounds_mid` from the kernel-checked DP rows
at 8 <= d <= 41 (lane leandpmid, 2026-10-09; lean/plans/dpmid.md).

Each row module `MidRow.R_D<d>_J<J>_K<k>` proves `dp_row`, `lem:dp-bounds` (a) at (d, k) against the
uniform floor 2.6e-4. This script writes, under rows/MidRow/:

  DispD<d>.lean -- imports the built rows of d; `ks` (the cleared arities) and `cleared`, by cases;
  Dispatch.lean -- imports every DispD<d>; `midCleared d k`, `dp_bounds_mid_cleared`, and
      * when every pair of `dpPairMid` outside the 11 SUB-m pairs is cleared: `subM d k` (the 11
        pairs), `cover` (`dpPairMid d k -> midCleared d k \/ subM d k`, by `decide`), the NARROWED
        sorry `dp_bounds_mid_subm` (on `subM` only), and `dp_bounds_mid_proof`;
      * otherwise: the narrowed sorry `dp_bounds_mid_open` under `not midCleared d k`, and
        `dp_bounds_mid_proof`.
  `dp_bounds_mid_proof` restates `Sausage.AllD.dp_bounds_mid` (`AllD/Statements.lean`) verbatim, against
  the definitions module `AllD/DPDefs.lean` only (no import of the statements file, so the swap can import
  this module and statement edits invalidate no row); it is for the swap of `AllD.dp_bounds_mid`.

A row counts when its olean exists and is newer than its source (`--all`: every row present).
Deterministic; prints the cleared and open pairs.
"""
import argparse, glob, hashlib, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROWS = os.path.join(HERE, "rows")
BUILD = os.path.join(HERE, "..", ".lake", "build", "lib", "lean", "MidRow")
sys.path.insert(0, HERE)
from dpmid import mstar, SUBM  # noqa: E402


def content_hash():
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def built(name):
    ol = os.path.join(BUILD, name + ".olean")
    src = os.path.join(ROWS, "MidRow", name + ".lean")
    return os.path.exists(ol) and os.path.getmtime(ol) >= os.path.getmtime(src)


STMT = ("(Ecode : Finset (E {d})) (hcard : Ecode.card = k) (hE : ∀ η ∈ Ecode, ‖η‖ = 1)\n"
        "    (hsep : Separated Ecode gamma0) (hζ : zeta Ecode ≤ tHole 2) :\n"
        "    (1 + AllD.epsDPfloor) * T {d} ≤ ∫ u, wKernel {d} 2 (alphaE Ecode (u : E {d})) ∂(omega {d})")


def dispatch_lines(ds, cleared, open_, full, hdr):
    """The lines of Dispatch.lean, given the d's with a DispD<d> module, the cleared pairs, the open pairs
    and whether every open pair is a SUB-m pair. (Separate from `main` so that a probe can elaborate each
    of the three forms against stub DispD namespaces.)"""
    # `midCleared d k := k ∈ ksOf d`, `ksOf` a `match` on `d`: `Decidable` is then one `List` membership
    # instance. (A 34-fold `Or` of `d = _ ∧ k ∈ D_.ks` does not synthesize `Decidable` by
    # `infer_instance`.)
    g = ["".join("import MidRow.DispD%d\n" % d for d in ds) + "import SausageLean.AllD.DPDefs\n",
         hdr % (content_hash(), "`dp_bounds_mid` from the kernel-checked rows. Cleared: %d pairs. OPEN: %s."
                % (len(cleared), open_ or "none")),
         "namespace Sausage.AllD.DPMid.Disp\n\nopen Sausage\n",
         "/-- The cleared arities at each `d` (`[]` where no row is imported). -/",
         "def ksOf : ℕ → List ℕ"]
    g += ["  | %d => D%d.ks" % (d, d) for d in ds]
    g += ["  | _ => []\n",
          "/-- The pairs whose row is kernel-checked in this module. -/",
          "def midCleared (d k : ℕ) : Prop := k ∈ ksOf d\n",
          "instance (d k : ℕ) : Decidable (midCleared d k) := by unfold midCleared; infer_instance\n",
          "theorem dp_bounds_mid_cleared {d k : ℕ} (h : midCleared d k) " + STMT.format(d="d") + " := by",
          "  unfold midCleared at h"]
    if ds:
        g += ["  have hd : %d ≤ d ∧ d ≤ %d := by" % (ds[0], ds[-1]),
              "    by_contra hc",
              "    have : ksOf d = [] := by",
              "      unfold ksOf; split <;> first | rfl | omega",
              "    simp [this] at h",
              "  obtain ⟨h1, h2⟩ := hd",
              "  interval_cases d"]
        for d in range(ds[0], ds[-1] + 1):
            if d in ds:
                g.append("  · exact D%d.cleared h Ecode hcard hE hsep hζ" % d)
            else:
                g.append("  · simp [ksOf] at h")
    else:
        g.append("  simp [ksOf] at h")
    g.append("")
    # `dp_bounds_mid_proof` restates `Sausage.AllD.dp_bounds_mid` (`AllD/Statements.lean`) verbatim
    # rather than `type_of% @…`, so that this module imports only the definitions (`AllD/DPDefs.lean`):
    # the statements file can then import this module for the swap, and its edits invalidate no row.
    PROOF = ("/-- **`lem:dp-bounds` (a) at `8 ≤ d ≤ 41`**, the statement of `Sausage.AllD.dp_bounds_mid`. -/\n"
             "theorem dp_bounds_mid_proof {d k : ℕ} (hdk : AllD.dpPairMid d k) " + STMT.format(d="d") + " := by")
    BOUND = ["  have hd : d < 42 := by have := hdk.2.1; omega",
             "  have hk : k < 42 := by",
             "    have h1 := hdk.1",
             "    have h2 := hdk.2.1",
             "    have h3 := hdk.2.2.2",
             "    have : mstar d ≤ 42 := by interval_cases d <;> decide",
             "    omega"]
    if not open_:
        g += ["/-- Every pair of `dpPairMid` is cleared here. -/",
              "theorem cover : ∀ d < 42, ∀ k < 42, AllD.dpPairMid d k → midCleared d k := by",
              "  unfold AllD.dpPairMid; decide\n",
              PROOF] + BOUND + [
              "  exact dp_bounds_mid_cleared (cover d hd k hk hdk) Ecode hcard hE hsep hζ\n"]
    elif full:
        g += ["/-- The 11 SUB-m pairs of `tab:dp-bounds` (`lem:sub` with the `lem:simplex-rec` floor). -/",
              "def subMList : List (ℕ × ℕ) := [%s]\n" % ", ".join("(%d, %d)" % p for p in sorted(SUBM)),
              "def subM (d k : ℕ) : Prop := (d, k) ∈ subMList\n",
              "instance (d k : ℕ) : Decidable (subM d k) := by unfold subM; infer_instance\n",
              "/-- Every pair of `dpPairMid` is cleared here or is one of the 11 SUB-m pairs. -/",
              "theorem cover : ∀ d < 42, ∀ k < 42, AllD.dpPairMid d k → midCleared d k ∨ subM d k := by",
              "  unfold AllD.dpPairMid; decide\n",
              "/-- **NARROWED sorry**: `lem:dp-bounds` (a) at the 11 SUB-m pairs only. -/",
              "theorem dp_bounds_mid_subm {d k : ℕ} (hs : subM d k) " + STMT.format(d="d") + " := by",
              "  sorry\n",
              PROOF] + BOUND + [
              "  rcases cover d hd k hk hdk with h | h",
              "  · exact dp_bounds_mid_cleared h Ecode hcard hE hsep hζ",
              "  · exact dp_bounds_mid_subm h Ecode hcard hE hsep hζ\n"]
    else:
        g += ["/-- **NARROWED sorry**: `lem:dp-bounds` (a) on the pairs NOT cleared above. -/",
              "theorem dp_bounds_mid_open {d k : ℕ} (hdk : AllD.dpPairMid d k) (hn : ¬ midCleared d k) "
              + STMT.format(d="d") + " := by",
              "  sorry\n",
              PROOF,
              "  by_cases h : midCleared d k",
              "  · exact dp_bounds_mid_cleared h Ecode hcard hE hsep hζ",
              "  · exact dp_bounds_mid_open hdk h Ecode hcard hE hsep hζ\n"]
    g.append("end Sausage.AllD.DPMid.Disp\n")
    return g


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true", help="count every row present, built or not")
    a = ap.parse_args()
    rows = {}
    for p in sorted(glob.glob(os.path.join(ROWS, "MidRow", "R_D*_J*_K*.lean"))):
        name = os.path.basename(p)[:-len(".lean")]
        m = re.match(r"R_D(\d+)_J(\d+)_K(\d+)$", name)
        if not m:
            continue
        d, J, k = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if not (a.all or built(name)):
            continue
        if (d, k) not in rows or J < rows[(d, k)][1]:
            rows[(d, k)] = (name, J)
    pairs = [(d, k) for d in range(8, 42) for k in range(4, mstar(d))]
    cleared = sorted(rows)
    open_ = [p for p in pairs if p not in rows]
    full = all(p in SUBM for p in open_)
    hdr = "/-! GENERATED by the dispatch generator dispatch_mid (CONTENT-HASH %s): %s Do not edit; regenerate. -/\n"
    ds = sorted(set(d for d, _ in cleared))
    for d in ds:
        ks = sorted(k for (dd, k) in cleared if dd == d)
        s = ["".join("import MidRow.%s\n" % rows[(d, k)][0] for k in ks),
             hdr % (content_hash(), "the cleared rows of `dp_bounds_mid` at d = %d: k = %s." % (d, ks)),
             "namespace Sausage.AllD.DPMid.Disp.D%d\n\nopen Sausage\n" % d,
             "/-- The arities at `d = %d` whose row is kernel-checked and imported here. -/" % d,
             "def ks : List ℕ := [%s]\n" % ", ".join(str(k) for k in ks),
             "theorem cleared {k : ℕ} (hk : k ∈ ks) " + STMT.format(d=d) + " := by",
             "  simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hk",
             "  rcases hk with %s" % " | ".join(["rfl"] * len(ks))]
        for k in ks:
            s.append("  · exact Row.%s.dp_row Ecode hcard hE hsep hζ" % rows[(d, k)][0])
        s.append("\nend Sausage.AllD.DPMid.Disp.D%d\n" % d)
        with open(os.path.join(ROWS, "MidRow", "DispD%d.lean" % d), "w") as f:
            f.write("\n".join(s))
    g = dispatch_lines(ds, cleared, open_, full, hdr)
    path = os.path.join(ROWS, "MidRow", "Dispatch.lean")
    with open(path, "w") as f:
        f.write("\n".join(g))
    print("dispatch:", path, "(form: %s)" % ("SORRY-FREE" if not open_ else ("SUB-m narrowed" if full else "not-cleared narrowed")))
    print("cleared:", len(cleared))
    print("open:", len(open_), open_)


if __name__ == "__main__":
    main()
