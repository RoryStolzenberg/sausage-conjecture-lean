# The sausage conjecture for d ≥ 5, formalized in Lean 4

This repository holds a Lean 4 formalization, over Mathlib, of L. Fejes Tóth's sausage conjecture in
every dimension `d ≥ 5`: for a packing of `n` unit balls in `ℝ^d` with center set `C`,

    vol(conv C + B^d) ≥ 2(n − 1) κ_{d−1} + κ_d,

with equality exactly when the centers lie on a line at consecutive distance 2. It also proves a
local inequality for each center, between the volume of its Voronoi cell within `conv C + B^d` and
the solid angle of its normal cone.

`REVIEWING.md` explains how to check it: which file states the theorems, how to obtain the
certificate data and the prebuilt build outputs, and which commands confirm that Lean's kernel
accepts the proof.

## Status

The mathematics, its computations, the formal proof in Lean and the text were produced by AI models, Anthropic's Claude, working under the direction of Rory Stolzenberg, who is not a mathematician and has not verified the mathematics. The proof has been checked by Lean's kernel; no human mathematician has checked the arguments written in the accompanying paper. What the formal proof cannot establish is that its statements say what the sausage conjecture and the local inequality say. Granted Lean's kernel and the three axioms of Lean's logic that the proof uses, that comparison is the one judgment a person must still make. The statements, with all the definitions they use, are in the short file `Statement/Standalone.lean`, which depends only on Mathlib. Responsibility for this work rests with Rory Stolzenberg.

## Layout

| path | contents |
|---|---|
| `Statement/Standalone.lean` | the four theorems, stated from Mathlib alone, with `sorry` proofs |
| `Statement/Identity.lean` | proof that those statements are the formalization's own |
| `Statement/Solution.lean` | the four statements, proved |
| `Statement/Check.lean` | a script comparing the statements with the compiled theorems |
| `Statement/AxiomWalk.lean` | a script listing the axioms of the four theorems from the compiled files |
| `SausageLean.lean`, `SausageLean/` | the hand-written library |
| `generators/` | the programs that wrote the generated modules, at the versions their headers record |
| `CERTS.lock`, `certs-manifests/` | the pin of the certificate data repository and its file checksums |
| `release/` | checksums of the prebuilt build outputs attached to the release |
| `scripts/fetch_certs.sh` | fetches the certificate modules into `certs/` and verifies them |
| `scripts/restore_build.sh` | unpacks the prebuilt build outputs into `.lake/build` and verifies them |
| `supplement/` | the Supplement of the write-up: programs and records of items S.1–S.12 (Table 4) |

The generated certificate modules (about 21 GB of Lean source) are kept in a separate data
repository, `RoryStolzenberg/sausage-conjecture-certs`, which `scripts/fetch_certs.sh` clones at
the pinned commit and checks against the checksums committed here. With `--inputs` it also writes
the generators' input files.

## Supplement

The formal proof in this repository is complete: it proves the theorems from Lean's three standard
axioms and uses nothing in `supplement/`. The Supplement holds the programs and records of the
twelve items S.1–S.12 that the paper certifies by computer (Table 4): S.1–S.6 and S.9–S.12, which
its written proof uses, and S.7 and S.8, which carry out its second proof of Lemma 6.15
(Appendix C). For S.11 and S.12, which the formal proof checks on its certificate data, it holds a
second program, written independently. These programs are a separate check of the written
argument. `supplement/README.md` describes the Supplement. Its 335 files larger than 1 MiB are not
stored in the repository but in the release attachment `supplement-large-files.tar.xz`, unpacked with
`tar -xJf supplement-large-files.tar.xz -C supplement/` (see `supplement/README.md`).

## License

Apache License 2.0; see `LICENSE`.
