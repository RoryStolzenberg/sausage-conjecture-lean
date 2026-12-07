# Reviewing the formalization

This repository contains a Lean 4 proof, built on the Mathlib library, of L. Fejes Tóth's sausage
conjecture in every dimension `d ≥ 5`, with its equality case, and of a local inequality for the
cells of a packing. This guide assumes no prior experience with Lean.

## Overview

Lean is a proof assistant. A Lean file states definitions and theorems, and gives each theorem a
proof, which Lean translates ("elaborates") into a term of a small formal logic. Every such term is
then passed to the kernel, a short type checker that accepts the term only if it is a correct
proof of the stated proposition. Everything else in Lean, including the tactics and the
automation, exists to produce terms for the kernel; none of it has to be trusted. A Lean proof is
checked when the kernel accepts it.

Three escape hatches are visible to the kernel and must be ruled out. The keyword `sorry` closes any
goal without proof: it adds the axiom `sorryAx`. The tactic `native_decide` trusts compiled code
instead of the kernel: it adds an axiom such as `Lean.ofReduceBool`. A file may also declare new
axioms of its own. Lean records which axioms each theorem depends on, and the command
`#print axioms` lists them. A proof in classical mathematics uses at most three: `propext`
(propositional extensionality), `Classical.choice` (the axiom of choice) and `Quot.sound`
(quotients). Any other name in that list means the theorem is not proved. This formalization
depends on exactly those three; section (c) shows how to confirm it.

No machine can check whether the formal statement says what the mathematician means. That is the
only judgment this review needs from a person, and the repository is arranged so that it concerns
a single short file.

- `Statement/Standalone.lean` (148 lines) depends only on Mathlib. It is the file to read. It
  states four theorems, each with the proof `sorry`, together with all the definitions they use.
  Two of them, `sausage_inequality` and `sausage_equality_iff`, are the sausage conjecture itself,
  with its case of equality. The other two, `mu_nonneg` and `local_inequality`, state the paper's
  local inequality (Theorem 1.2), the per-cell result through which the conjecture is proved. To
  confirm that the conjecture is proved, only the first two and the definitions they use need
  checking.
- `Statement/Identity.lean` imports that file together with the formalization's own definition
  modules (not the proof), and proves that each definition and each statement in it agrees with
  the formalization's.
- `Statement/Solution.lean` proves the four statements. Each of its theorems is declared with the
  type `type_of% @Standalone.Challenge.<name>`. `type_of%` inserts the type of the named constant,
  so each theorem's statement is, by construction, the same expression as the corresponding
  statement in `Standalone.lean`, and nothing in `Solution.lean` restates it. The proof term
  converts the formalization's theorem along the equality proved in `Identity.lean`. `Solution.lean`
  uses the type of each standalone theorem and never its `sorry` proof.

If `Solution.lean` compiles and `#print axioms` lists only those three axioms for its four
theorems, then Lean's kernel has accepted proofs of exactly the propositions written in
`Standalone.lean`: of the sausage conjecture, `sausage_inequality` and `sausage_equality_iff`, and
of the paper's local inequality, `mu_nonneg` and `local_inequality`.

## 0. Setting up

**Resource needs.** Steps (b) and (c) load the whole proof into one Lean process. Without a memory
limit that process peaked at 66 GB of resident memory, much of it the compiled files mapped from
disk, and the command of (b) took about 20 minutes. Limited to 32 GB, it still completed, in about
95 minutes, reading the mapped files from disk repeatedly; limited to 16 GB, it ran out of memory.
So (b) and (c) need at least 32 GB of memory and run comfortably with 64 GB.

The disk needs about 226 GB for the clone with everything restored (183 GB of build outputs, 21 GB
of certificate sources, 5 GB for the clone of the certificate repository and 7 GB for Mathlib),
plus 36 GB for the downloaded release attachments, which can be deleted once unpacked.

With less memory or disk, step (a) and the first check in (d) need only a few GB of memory and
little disk, and the separate single-dimension repository described at the end needs up to about
25 GB of memory and 10–13 GB of disk. All times below were measured on a machine with 32 hardware
threads and 96 GB of memory.

**Installation.** Install `elan`, Lean's version manager, which installs the Lean version this repository names in
`lean-toolchain` on first use:

    curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

For reading the files, install Visual Studio Code and its extension "Lean 4"
(`leanprover.lean4`), or use your preferred code viewer. In Visual Studio Code, opening a `.lean`
file shows, beside each line, the goals and messages
Lean produces there; hovering over a name shows its definition and type.

Clone the repository and download Mathlib's prebuilt files:

    git clone https://github.com/RoryStolzenberg/sausage-conjecture-lean.git
    cd sausage-conjecture-lean
    lake exe cache get

`lake` is Lean's build tool. The last command fetches Mathlib at the version this repository pins,
together with its compiled files (about 7 GB); building Mathlib from source instead takes hours.

## (a) Read the statement

Read `Statement/Standalone.lean`.

### Definitions

Its first section defines, in order:

- Euclidean space `E d`;
- the ball volume `kappa`, and the ratio `K d = κ_d / κ_{d−1}`;
- packings (`IsPacking`);
- the body `conv C + B^d` (`hullBody`);
- the sausage volume (`sausageBound`) and sausages (`IsSausage`);
- the normalized surface measure on the sphere (`omega`);
- Voronoi cells and their pieces (`voronoiCell`, `cellPiece`);
- bisectors and facet neighbors (`bisector`, `IsFacetNeighbour`, `numFacetNeighbours`);
- the normal cone (`normalCone`) and its solid angle (`theta`);
- the margin `mu`;
- vertices of `conv C` (`IsVertex`).

Each docstring states the definition in ordinary notation.
Lines 20–25 explain the Mathlib vocabulary the definitions use. Labels such as `def:cell` and
`thm:local` in the docstrings refer to sections and statements of a write-up of the proof.

### Theorems

Its second section states the four theorems:

- `sausage_inequality` (line 121): for `d ≥ 5` and a nonempty finite packing `C` of unit balls,
  `vol(conv C + B^d) ≥ 2(|C| − 1)κ_{d−1} + κ_d`;
- `sausage_equality_iff` (line 128): under the same hypotheses, equality holds if and only if `C`
  is a sausage;
- `mu_nonneg` (line 135): `μ ≥ 0` at every center;
- `local_inequality` (line 141): `μ ≥ 0` at every center, and `μ > 0` at a center that is a vertex
  of `conv C` and has at least two facet neighbors. Its first half is `mu_nonneg`, which the
  formalization also states on its own.

The question for the reader is whether these statements, over these definitions, say L. Fejes
Tóth's sausage conjecture (the first two) and the local inequality (the last two). The rest of the
review is mechanical.

`Statement/Identity.lean` is also short and worth reading. Its first section proves each definition above
equal to the formalization's, most of them by `rfl` (the two are literally the same term). The
exception is `IsVertex`. It appears only in the statement file, so that the second statement of
`local_inequality` reads as in the paper ("a vertex of `conv C`"). The formalization states that
condition as `θ > 0`, and `Identity.lean` proves the two equivalent for a center, and both
equivalent to being an extreme point of `conv C` in Mathlib's sense. Its second section proves each statement equal, as
a proposition, to the formalization's.

## (b) Obtain the certificates and the build outputs, and compile the solution

**Certificates.** Parts of the proof are finite computations: tables of integers, emitted by
programs as Lean source, together with theorems that check each table by evaluation inside the
kernel. The hand-written library states what each table must satisfy and uses the checked facts in
the proof. The tables, about 21 GB of Lean source, are kept in a separate repository,
`RoryStolzenberg/sausage-conjecture-certs`. The script below clones the data repository into
`certs.git`, writes the pinned commit's `.lean` files under `certs/`, and checks every file against
the SHA-256 checksums committed here (`CERTS.lock`, `certs-manifests/`):

    scripts/fetch_certs.sh

Its last line is `FETCH-CERTS OK ...`. Writing and checking the 149 509 files under `certs/` took about
five minutes here, including the clone from GitHub, which is about 5 GB.

**Build outputs.** Compiling the whole proof from source took several thousand core-hours (see
(d)), so the compiled files are supplied as attachments of this repository's release: 59 files,
about 36 GB in all. The release's one other attachment, `supplement-large-files.tar.xz`, belongs to
`supplement/` and is not needed here. Download the attachments into one directory, for example with
the GitHub command-line tool,

    gh release download --repo RoryStolzenberg/sausage-conjecture-lean --dir ../release

and unpack them into `.lake/build`:

    scripts/restore_build.sh --jobs 4 --verify-files ../release

The script checks each attachment against `release/ASSETS.sha256`, unpacks it, checks the number of
files and bytes written, and, with `--verify-files`, compares every file with a per-file checksum
list. Each of the `--jobs` needs about 2.5 GB of memory. Its last line is `RESTORE OK ...`. It took
14 minutes here.

Lake records, for each compiled module, a hash of its source, of its options and of everything it
imports. The following commands recompute these hashes from the sources and compare them with the
records restored with the compiled files, without compiling anything:

    lake build --no-build
    lake build --no-build Statement

Both must end with `All targets up-to-date` (here after about two minutes each). This confirms that
the restored files are recorded as built from exactly these sources. The replays in (d) check the
proofs inside them.

**Compile the solution, and check the axioms.** The following command compiles
`Statement/Solution.lean` from its source and then prints the axioms of the theorems it has just
compiled:

    { cat Statement/Solution.lean
      printf '#print axioms StatementSolution.%s\n' sausage_inequality sausage_equality_iff mu_nonneg local_inequality
      echo '#print axioms Standalone.Challenge.sausage_inequality'
    } | lake env lean --stdin; echo "exit $?"

It took about 20 minutes here; see the hardware note in 0 for its memory.

## (c) Read the axioms

The output of that command must be

    'StatementSolution.sausage_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
    'StatementSolution.sausage_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
    'StatementSolution.mu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
    'StatementSolution.local_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Standalone.Challenge.sausage_inequality' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
    exit 0

The first four lines say that Lean's kernel accepted the four theorems and that their proofs use
the three standard axioms only. The fifth line is a control. It concerns the standalone statement
itself, whose proof is `sorry`, and shows what an unproved theorem looks like: had any step of the
proof used `sorry`, `sorryAx` would appear in the first four lines too. The same `#print axioms`
lines can be typed into a file opened in VS Code, below `import Statement.Solution`, where their
output appears beside them.

## (d) Deeper checks

Loading a compiled module does not re-run the kernel on it. Steps (b) and (c) therefore show that
the kernel accepts the four final proofs given the compiled files of everything they import. Those
files were checked by the kernel when they were compiled, on the machine that built them. The
following checks repeat that work independently, at increasing cost. The proof consists of about
150 000 modules, almost all of them generated certificate tables.

**A check that does not load the proof.** `Statement/Check.lean` reads the compiled files of the two
modules that hold the four main theorems without loading anything they import, and confirms that
each theorem's stored type is, symbol for symbol, the right-hand side proved in `Identity.lean`,
and that the kernel accepts the equality of each standalone statement with it. It also runs a
negative control: the statements paired with the wrong theorems must be rejected. It needs only the
`core` and `manifests.tar` attachments (about 200 MB) and a few GB of memory; the certificates are
not needed:

    scripts/restore_build.sh ../release core
    lake build --no-build Statement.Identity
    lake env lean Statement/Identity.lean
    lake env lean --run Statement/Check.lean

The second command ties the restored `Statement.Identity`, which `Check.lean` loads, to its source;
the third re-checks the proofs of `Identity.lean` from source. The last line of output is
`VERDICT ALL-MATCH`. Here the four commands took about 70 seconds together.

**The axioms, read from the compiled files.** `Statement/AxiomWalk.lean` reads the compiled files
of the whole proof directly, without loading them into Lean, follows every constant used in the
statements and proofs of the four theorems through all modules, and lists the axioms it reaches.
It also walks from the standalone `sorry` statement as a control, which must reach `sorryAx`:

    lake env lean --run Statement/AxiomWalk.lean

The last line is `VERDICT AXIOMS-OK`. It needs about 32 GB, like (b), but less time: under a 32 GB
limit it took 26 minutes here, against 95 minutes for (b), and under 16 GB it ran out of memory.
Like (b) and (c), it trusts the compiled files; it re-checks no proof.

**Replaying modules through the kernel.** `leanchecker`, shipped with Lean, reads the declarations of
a compiled module and passes each of them through the kernel again. For example,

    lake env leanchecker Statement.Solution

replays the four final theorems; it prints nothing and exits with status 0 when the kernel accepts
them. It loads the whole proof, so it needs the same memory as (b); here it took 37 minutes. Name
the modules explicitly: `leanchecker` with no module replays everything it can find. After the
build, `leanchecker` was run on the 723 modules at the top of the formal proof, among them every
module written by hand and the roots of the certificate trees, one module per process, with at
most 70 GB of memory for one process. All 723 were accepted. A last edit then changed the
compiled files of two hand-written modules and of no others; the check was run again on 541 of the
723, among them these two and all but one of the modules that depend on them, and all 541 were
accepted.

**A second, independent kernel.** `nanoda` is a type checker for Lean's logic written independently
of Lean, in Rust; the toolchain ships it as `nanoda_bin`. `leanexport` writes the declarations a
theorem depends on, its whole closure, in a text format that `nanoda` reads. For example, for the
certificate of dimension 42 (module `FWCert.D42`):

    printf '%s\n' '{"use_stdin": true, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "print_success_message": true}' > nanoda.json
    ulimit -s unlimited
    lake env leanexport FWCert.D42 -- Sausage.AllD.FWCert.T.D42.fw_cert_D42 | lake env nanoda_bin nanoda.json

Here it took 37 minutes and 7 GB of memory, and printed `Checked 51036 declarations with no
typechecker errors`, followed by a note that it could not print the list of axioms. A seeded random
sample of 180 modules, drawn across all families of certificate tables, was replayed through both
kernels, and both accepted all 180 (about 9 core-hours for Lean's kernel and 14 for `nanoda`). A
sample can detect a systematic failure, whether in the kernel's arithmetic or in a whole family of
tables, but it cannot rule out a single bad module.

**A full replay** of every module through the kernel has not been run. Its cost is estimated from
the measured ratio of replay time to build time, 1.0 to 1.6, applied to the build time below: from
about that time to about 1.6 times it. It parallelizes over modules, but a process that replays one
of the top modules needs about 70 GB of memory.

**A full rebuild from source** compiles every module and so re-runs the kernel on every proof.
Compiling the formal proof, which includes the kernel's check of every declaration, took more than
5 800 core-hours, and the build directory, with the files Lake writes along the way, takes about
670 GB of disk. To rebuild, delete `.lake/build` and run `lake build Statement`.

**Regenerating the certificates.** Of the 149 671 generated files, 142 979 name in their header the
program that wrote them and a hash of that program's version. `generators/` holds every such
version, so that each of these files can be generated again by the version of its generator that
its header records. Before publication all 142 979 were generated again in this way and agreed
byte for byte with the files used, 9 877 of them after a recorded editing step that changes only
comments or headers. The other 6 692 record no generator version; 6 691 of them, the modules under
`certs/lean/cert-gen-trk/run/`, agree with an archived list of SHA-256 checksums, which
`generators/trk-run/` holds together with the programs that wrote and edited them.
`generators/README.md` describes the generators and their inputs.

## An independent check of one dimension

A separate public repository, https://github.com/RoryStolzenberg/sausage-conjecture-palomar, proves
the conjecture in any single dimension `d` with `8 ≤ d ≤ 41`. It contains only the certificates that
dimension needs, takes its hand-written modules from this repository's library, and compiles from
source without prebuilt files of the proof. `python3 tools/set_dim.py --dim <d>` sets the dimension
and regenerates its certificates in under a minute; `lake build` then compiles them and checks them
with Lean's kernel. One dimension takes between about one and six hours, depending on `d`, with up
to about 25 GB of memory and about 10–13 GB of disk. It has been built and checked end to end, with
Lean's kernel and with `nanoda`, at `d = 8`, `9` and `24`; the `d = 24` version is registered in the
Palomar registry as PALOMAR-2026-12-03-000076.

## Precedent

The formal proof of the Kepler conjecture has the same structure, a short final step over a long
verified computation. Hales et al. (*A formal proof of the Kepler conjecture*, Forum Math. Pi 5
(2017) e2) write that "[t]he main statement in the Kepler conjecture can be formally verified in
about five hours on a 2 GHz CPU directly from the proof scripts" (p. 3), and that "[t]he verification
of all nonlinear inequalities in HOL Light on the Microsoft Azure cloud took approximately 5000
processor hours" (p. 15).

## What you do not need to read

The certificate modules, under `certs/`, consist of integer tables and of theorems
that check them by evaluation. The kernel checks their correctness, and the hand-written theorems
in `SausageLean/` that use them fix their meaning. The same holds for the rest of the generated
code. A reader who wants to follow the mathematics of the proof should
read `SausageLean/`, starting from `SausageLean/Statement.lean` and
`SausageLean/LocalInequality.lean`.

## The comments in the code

The comments were written during the development and have not been revised for publication; the
source files are kept exactly as they were compiled. The comments refer to internal working
records, which are not included in this repository, and to files of the development repository by
their paths there (`lean/…`, `chain/…`). Some describe the state of the development when they were
written: they call a lemma "OWED", say that a proof still rests on a `sorry` or is "NOT written
yet", or call a statement false that was later corrected. These markers are historical.
`#print axioms` in (c) is the authoritative report of what the compiled proof depends on. The
generator scripts that comments name by a `python3 -u lean/…` command are in `generators/`, at the
versions the modules' headers record.

The comments cite the paper by the labels of its LaTeX source (`lem:small`, `ssec:four-point`, …),
and some quote its statements as they stood during the development. The paper has changed since,
and the following comments no longer describe it.

- `SausageLean/Trk/Main.lean` lines 10–13, `SausageLean/DeepHull.lean` lines 82–91,
  `SausageLean/Trk/LemmaC.lean` lines 5 and 167–168, and `SausageLean/Trk/Kernel.lean` lines 38–39
  cite `lem:innermost`, `lem:cap` and `lem:boxcap`, which the paper no longer contains, and say that
  the paper does not label the case `d = 5` of the near part and proves it by another route. The
  paper now proves that case as Lemma 4.9 (`lem:facet-d5`), by the route of the formal proof:
  Rogers' flags, Lemma 4.7 (`lem:shrink`, which is `Sausage.Trk.lemmaC`) and the certificate of
  Lemma 4.8 (`lem:d5-cert`, S.1). The clearance `ρ₀` of `Kernel.lean` is that of Lemma 4.7 and of
  Lemma 4.8(a).
- `SausageLean/LocalInequality.lean` lines 19–21 say that the paper's proof does not treat
  collinear packings separately. It now does, by Lemma 2.7 (`lem:collinear`; Section 8.1), as the
  formal proof does.
- `SausageLean/Small/SmallCells.lean` lines 12–19, 148, 178, 186, 196 and 209,
  `SausageLean/Small/P55Glue.lean` lines 115 and 124, and `SausageLean/Small/ListKey.lean` line 75
  quote Lemma 6.15 (`lem:small`) with two items, (a) for lists that are not pointed and (b) for
  pointed lists. The lemma now has the single conclusion `𝔐(Q) > 0`. The two cases are cases (a)
  and (b) of Appendix C (`it:small-flat`, `it:small-pointed`), and the formal proof states the
  lemma as these two theorems. Lines 40–43 of `SmallCells.lean` call `lem:R1`, `prop:tree`,
  `lem:coupled` and `lem:cubic` the paper's means for Lemma 6.15, which the formal proof replaces by
  the argument of `app:five-from-four`. The paper's proof of Lemma 6.15 is now that of Appendix B,
  which the formal proof follows; those lemmas belong to the second proof, in Appendix C. The same
  lines say that `lem:R1-lift` is not used. It is now Lemma A.3, and the formal proof uses it
  (`SausageLean/Small/K4PointLift.lean`, `SausageLean/Small/P55Lift.lean`).
- `SausageLean/AllD/Statements.lean` lines 98–108, 165–173 and 184–187, and lines 10–11 of
  `SausageLean/Cert1D/Gamma2Cert5.lean`, `Gamma2Cert6.lean`, `Gamma2Cert7.lean`, `PhiCert5.lean`,
  `PhiCert6.lean` and `PhiCert7.lean`, quote Lemmas 6.3, 6.6 and 7.6 (`lem:gamma2-cert`,
  `lem:gamma3-cert`, `lem:phi-cert`) with numerical lower bounds, and call the positivity statement
  that the formal proof proves their "consumed form"; many certificate modules under
  `SausageLean/Gamma3All/` and `SausageLean/G3/` use the same phrase. These lemmas now state
  positivity, so the formal proof proves them as stated; the numerical bounds are reported in
  Table 4 as further output of S.2, S.3 and S.10. The route differences that `Statements.lean`
  describes at lines 104–106 and 171–173 are now described in the paper (Section 9.3).
