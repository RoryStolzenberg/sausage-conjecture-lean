#!/usr/bin/env python3
"""STATUS: LIVE -- lane leang3, 2026-10-07.

Generator of the kernel certificates for lem:gamma3-cert at d = 5 and d = 6, in the consumed form
M(E, 2) > 0 (Gamma3All.triple_rung_cert, the proof of AllD.triple_rung_cert, applies
G3.Mnear_pos_of_cert to them at d = 5, 6), through the stage-2 bridge of lean/SausageLean/G3/
(plan: lean/plans/g3.md):

  M(E, 2) = sum_{i<j} F(gamma_ij) + K (R - theta3),
  4 pi (R - theta3) = int_0^pi int_0^{2 pi} PsiT_d(mu(x, theta)) dtheta sin x dx   (G3/Bridge.lean),

certified by the per-panel bounds of 4 pi F (G3/Stage1.lean, the Gamma3Gen walk re-exported as
numbers) and, on the sorted box triples of the corner cube that stage 1 leaves open, by the 2-D
cell sum of G3/Cell.lean in chunks of RC rows (G3/Sweep.lean: chunkOK, finalOK, Mnear_pos_of_cert).

INPUT: the native pre-check output of g3_native_template.lean instantiated at d (run through
`lake env lean`, NOT a kernel check), which prints the claimed per-panel bounds Ls, the obtuse
bound ObtL, the stage-1-failing sorted box triples and their chunk sums. The kernel VERIFIES every
claimed number (walkV: Ls.getD k 0 <= fLoAcute; obtCheck: ObtL <= obtMin; chunkOK: S <= boxSum)
and the bookkeeping (finalOK); nothing printed here is trusted.

OUTPUT (lean/SausageLean/G3/):
  Cert{d}Data.lean            the literals (Ls, ObtL, Done)
  Cert{d}Walk.lean            guards_ok, walk_ok, obt_ok, final_ok  (four decide +kernel)
  Cert{d}Box_{a}_{b}_{c}.lean one file per Done triple: NCH chunk theorems + box_all
  Cert{d}.lean                done_all (the box certificates assembled over Done)

TESTED INEQUALITIES, IN WORDS (G3/Sweep.lean): every sorted box triple of the corner cube has
`the sum of its three box bounds of 4 pi F` GREATER THAN ZERO, or is in Done with `that sum plus
K times the certified cell sum` GREATER THAN ZERO; and outside the cube `twice the smallest panel
bound plus the smallest bound beyond gamma_c` is GREATER THAN ZERO.

Every emitted header names this file and its CONTENT HASH (sha256 of this file, 16-hex prefix;
it imports no project module), computed at run time (rule 15). The native output is not kept:
lean/cert-gen-g3/g3_repro.py reads the generator's inputs back from Cert{d}Data.lean, calls gen()
and compares every emitted file with the tree byte for byte (--write re-emits it).

Usage: python3 -u lean/cert-gen-g3/gen_g3_cert.py <d> <native-output-file>
"""
import ast
import hashlib
import os
import sys
from math import pi

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "SausageLean", "G3")

P = 48
M = 2
H = 2 ** 39
N0, PP, NN = 185, 2, 109
WO, OLO, OHI = 2 ** 40, 403, 805
Q, NC = 4, 19
HX = HT = 3 * 2 ** 42
NTH = 133
RC, NCH = 3, 11
MM = N0 + (NN - 1) * PP + 1

DS = {5: dict(KDI="KfiveDI 48", Kval=16 / 15),
      6: dict(KDI="KsixDI 48", Kval=5 * pi / 16)}

HEADER = """import {imports}

/-!
# The kernel-checked certificate: `Γ₃ > 0` at `d = {d}` — {what} (lane `leang3`)

STATUS: GENERATED-ARTIFACT (regenerate with `python3 -u lean/cert-gen-g3/gen_g3_cert.py {d}
<native-output>`, do not edit) — lane `leang3`, 2026-10-07. Generator content hash `{hsh}`
(sha256 of `gen_g3_cert.py`, 16-hex prefix; it imports no project module); `cert-gen-g3/g3_repro.py`
re-emits the tree from the literals of `Cert{d}Data.lean`. `lem:gamma3-cert` at `d = {d}`, in the
consumed form `𝔐(E, 2) > 0` (`Gamma3All.triple_rung_cert`, the proof of `AllD.triple_rung_cert`,
applies `Mnear_pos_of_cert` to these facts), through the stage-2 bridge `G3/Bridge.lean` and the sweep `G3/Sweep.lean`.

Grid: scale `2^48`, `m = 2`; the `Ĝ` walk on boxes of `2^-9` rad, `109` panels of `2^-7` rad from
`2·185/512 ≤ γ₀` to `≥ π/2`, obtuse panels of `2^-8` rad on `[403, 805]/256`; boxes of `Q = 4`
panels (`2^-5` rad = `1.79°`), `nc = 19` boxes to `γ_c = 674/512 = 75.4°`; cells of `3·2^-6` rad
(`2.69°`), `33` rows on `[0, 1.547]` in `11` chunks of `3`, `133` columns on `[0, 6.234]`.
-/
"""


def code_hash():
    """sha256 of this file, 16-hex prefix: the generator content hash every header carries."""
    with open(os.path.abspath(__file__), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()[:16]


def flat(t):
    """Lean prints `Nat × Nat × Nat` right-nested, `(a, (b, c))`; flatten to `(a, b, c)`."""
    if isinstance(t, tuple) and len(t) == 2 and isinstance(t[1], tuple):
        return (t[0],) + flat(t[1])
    return t


def parse(path):
    data = {}
    chunks = {}
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            key, _, rest = line.partition(" ")
            if key == "CHUNKS":
                # CHUNKS (a, b, c) [s0, ...]
                tri, _, lst = rest.partition(") ")
                tri = flat(ast.literal_eval(tri + ")"))
                chunks[tri] = ast.literal_eval(lst)
            else:
                data[key] = rest
    for k in ("GUARDS", "WALKOK", "LS", "OBTOK", "OBTL", "NFAIL", "FAILING"):
        if k not in data:
            raise SystemExit(f"REFUSED: the native output has no {k} line")
    if data["GUARDS"] != "true" or data["WALKOK"] != "true" or data["OBTOK"] != "true":
        raise SystemExit(f"REFUSED: native guards/walk/obtuse not all true: "
                         f"{data['GUARDS']} {data['WALKOK']} {data['OBTOK']}")
    Ls = ast.literal_eval(data["LS"])
    ObtL = int(data["OBTL"])
    failing = [flat(t) for t in ast.literal_eval(data["FAILING"])]
    if len(failing) != int(data["NFAIL"]):
        raise SystemExit("REFUSED: NFAIL does not match the FAILING list")
    for t in failing:
        if t not in chunks:
            raise SystemExit(f"REFUSED: no CHUNKS line for the failing triple {t} -- absent is a "
                             f"FAIL, not a skipped row")
        if len(chunks[t]) != NCH:
            raise SystemExit(f"REFUSED: {t} has {len(chunks[t])} chunk sums, expected {NCH}")
        if any(s <= -(2 ** 59) for s in chunks[t]):
            raise SystemExit(f"REFUSED: a chunk guard failed natively at {t}")
    return Ls, ObtL, failing, chunks


def box_l(Ls, a):
    return min(Ls[a * Q + q] if a * Q + q < len(Ls) else 0 for q in range(Q))


def margins(d, Ls, ObtL, failing, chunks):
    """The same bookkeeping as finalOK, in floats, with the tested inequalities printed."""
    K = DS[d]["Kval"]
    Klo = int(K * 2 ** P)  # a lower rounding of K, as KfiveDI/KsixDI's .lo is (printed only)
    scale = 2 ** P
    lmin = min(min(Ls[: NN]), ObtL)
    mc = min(min(Ls[NC * Q: NN]), ObtL)
    out = 2 * lmin + mc
    print(f"OUTSIDE  2 Lmin + Mc = {out / scale / (4 * pi):+.5f}  (in F units; must be > 0: "
          f"{'PASS' if out >= 1 else 'FAIL'})")
    worst = None
    nstage1 = 0
    for a in range(NC):
        for b in range(a, NC):
            for c in range(b, NC):
                S = box_l(Ls, a) + box_l(Ls, b) + box_l(Ls, c)
                if S >= 1:
                    nstage1 += 1
                    continue
                t = (a, b, c)
                if t not in failing:
                    raise SystemExit(f"REFUSED: {t} fails stage 1 here but the native run did "
                                     f"not list it")
                tot = sum(chunks[t])
                rho = (Klo * max(tot, 0)) // scale
                m = (S + rho) / scale / (4 * pi)
                print(f"BOX {t}  sumL = {S / scale / (4 * pi):+.5f}  K*S/4pi = "
                      f"{rho / scale / (4 * pi):+.5f}  margin = {m:+.5f}  "
                      f"{'PASS' if S + rho >= 1 else 'FAIL'}")
                if worst is None or m < worst[0]:
                    worst = (m, t)
    print(f"SWEEP  {nstage1} sorted box triples by stage 1, {len(failing)} by stage 2; "
          f"worst stage-2 margin {worst[0]:+.5f} at {worst[1]}" if worst else
          f"SWEEP  {nstage1} by stage 1, none by stage 2")


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def gen(d, Ls, ObtL, failing, chunks):
    c = DS[d]
    hsh = code_hash()
    files = {}
    # ---- Data
    done = ", ".join(f"(({a}, {b}, {c_}), {lean_list(chunks[(a, b, c_)])})" for (a, b, c_) in failing)
    files[f"Cert{d}Data.lean"] = HEADER.format(
        hsh=hsh, imports="SausageLean.G3.Sweep\nimport SausageLean.Cert1D.KConst", d=d,
        what="the literals") + f'''
open Sausage.Cert Sausage.Cert.DI Sausage.G3 Sausage.Cert1D

namespace Sausage.G3.Cert{d}

/-- The claimed per-panel lower bounds of `4π F` (scale `2^48`), verified by `walkV`. -/
def Ls : List Int := {lean_list(Ls)}

/-- The claimed obtuse bound, verified by `obtCheck`. -/
def ObtL : Int := {ObtL}

/-- The stage-2 box triples with their claimed chunk sums, verified by `chunkOK`. -/
def Done : List ((Nat × Nat × Nat) × List Int) := [{done}]

end Sausage.G3.Cert{d}
'''
    # ---- Walk
    files[f"Cert{d}Walk.lean"] = HEADER.format(
        hsh=hsh, imports=f"SausageLean.G3.Cert{d}Data", d=d,
        what="the guards, the walk, the obtuse range and the final bookkeeping") + f'''
open Sausage.Cert Sausage.Cert.DI Sausage.G3 Sausage.Cert1D

namespace Sausage.G3.Cert{d}

-- `decide +kernel` on the walk, the obtuse range and the sweep's bookkeeping runs past the default
-- heartbeat budget; the option is scoped to each such declaration.
set_option maxHeartbeats 0 in
theorem guards_ok : g3Guards {P} {M} ({c["KDI"]}) {H} {N0} {PP} {NN} {WO} {OLO} {OHI} {Q} {NC} {HX} {HT}
    {NTH} {RC} {NCH} = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem walk_ok : (walkV {P} {M} {d} ({c["KDI"]}) {H} {N0} {PP} Ls 64 0 ({N0} + ({NN} - 1) * {PP} + 1) 0).2 =
    true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem obt_ok : obtCheck {P} {M} ({c["KDI"]}) {WO} {OLO} {OHI} ObtL = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem final_ok : finalOK {P} ({c["KDI"]}) {NN} {Q} {NC} Ls ObtL Done {NCH} = true := by
  decide +kernel

end Sausage.G3.Cert{d}
'''
    # ---- Boxes
    box_names = []
    for (a, b, c_) in failing:
        name = f"Cert{d}Box_{a}_{b}_{c_}"
        box_names.append(name)
        S = chunks[(a, b, c_)]
        thms = "\n".join(
            f"set_option maxHeartbeats 0 in\n"
            f"theorem c{j} : chunkOK {P} {M} {d} {H} {N0} {PP} {Q} {HX} {HT} {NTH} {RC} ({a}, {b}, {c_}) {j} "
            f"({S[j]}) = true := by\n  decide +kernel\n" for j in range(NCH))
        term = "chunkAll_zero _ _ _ _ _ _ _ _ _ _ _ _ _"
        for j in range(NCH):
            term = f"chunkAll_succ ({term}) c{j}"
        files[f"{name}.lean"] = HEADER.format(
            hsh=hsh, imports=f"SausageLean.G3.Cert{d}Data", d=d,
            what=f"the stage-2 box triple `({a}, {b}, {c_})`, {NCH} chunks") + f'''
open Sausage.Cert Sausage.Cert.DI Sausage.G3 Sausage.Cert1D

namespace Sausage.G3.{name}

-- each chunk is `399` cells of interval arithmetic under `decide +kernel`, past the default
-- heartbeat budget; the option is scoped to each such declaration.
{thms}
/-- All `{NCH}` chunks of the box triple `({a}, {b}, {c_})`. -/
theorem box_all : ChunkAll {P} {M} {d} {H} {N0} {PP} {Q} {HX} {HT} {NTH} {RC} ({a}, {b}, {c_})
    (listS {lean_list(S)}) {NCH} :=
  {term}

end Sausage.G3.{name}
'''
    # ---- Final
    imports = "\n".join(f"import SausageLean.G3.{n}" for n in box_names)
    term = "List.forall_mem_nil _"
    for n in reversed(box_names):
        term = f"List.forall_mem_cons.2 ⟨{n}.box_all, {term}⟩"
    files[f"Cert{d}.lean"] = f"import SausageLean.G3.Cert{d}Walk\n{imports}\n" + HEADER.format(
        hsh=hsh, imports=f"SausageLean.G3.Cert{d}Walk", d=d, what="the assembly of the box certificates").split("\n", 1)[1] + f'''
open Sausage.Cert Sausage.Cert.DI Sausage.G3 Sausage.Cert1D InnerProductGeometry Sausage

namespace Sausage.G3.Cert{d}

/-- Every `Done` triple's chunks are certified (`Cert{d}Box_*`). -/
theorem done_all : ∀ e ∈ Done, ChunkAll {P} {M} {d} {H} {N0} {PP} {Q} {HX} {HT} {NTH} {RC} e.1
    (listS e.2) {NCH} := by
  unfold Done
  exact {term}

end Sausage.G3.Cert{d}
'''
    return files, box_names


def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    d = int(sys.argv[1])
    Ls, ObtL, failing, chunks = parse(sys.argv[2])
    print(f"d = {d}: {len(Ls)} panel bounds, ObtL = {ObtL}, {len(failing)} stage-2 box triples")
    margins(d, Ls, ObtL, failing, chunks)
    files, box_names = gen(d, Ls, ObtL, failing, chunks)
    for name, text in files.items():
        path = os.path.join(OUT, name)
        with open(path, "w") as f:
            f.write(text)
    print(f"wrote {len(files)} files to {OUT}: Cert{d}Data, Cert{d}Walk, {len(box_names)} boxes, Cert{d}")
    with open(os.path.join(HERE, f"boxes_d{d}.txt"), "w") as f:
        f.write("\n".join(f"SausageLean.G3.{n}" for n in box_names) + "\n")


if __name__ == "__main__":
    main()
