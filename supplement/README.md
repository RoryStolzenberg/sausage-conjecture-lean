# Supplement: items S.1–S.12

Nothing in this directory is used by the formal proof, which is complete without it.

This directory is the Supplement of *The sausage conjecture in dimensions five and higher* for
items S.1–S.10 (Section 9, Table 4) of the paper's written proof, which were certified by computer
in rigorous interval arithmetic, and for items S.11 and S.12. It contains the programs for each item,
with their output. `check.py` checks that the output files are the listed ones and that each prints
the source hash of the program here that is listed as its writer. `rerun.py` runs a selection of the
programs again and compares the output with the shipped files.

<!-- TODO(references): the S.11/S.12 text names the paper's results by their content only; their
numbers are to be added in the final reference pass. -->
Items S.11 and S.12 are the box trees of the paper's proof of the small-list lemma by codes of four
points (the proof the formal proof also uses), whose inequalities are checked by the formal proof
(Section 10), the Lean development in this repository; see the repository's top-level `README.md` and `REVIEWING.md`. The Supplement adds, for both,
a second check that is independent of the Lean evaluator: programs that read the published trees from the
certificate data repository and certify every leaf again in interval arithmetic (python-flint balls),
with records of the same kind as those of S.1–S.10.

## Contents

| path | content |
|---|---|
| `files/` | the programs and their output, in the layout in which they ran: a program reads its inputs from, and writes its output to, its own directory. `files/versions/<rev>/` holds earlier versions of programs, under the revision of the development at which they ran: for S.9, the versions that wrote the class records (and, in `34601d9da` and `361087647`, two versions whose runs appear only in the logs `gen5_out/logs/`; `66101631f` is the `uni5_engine.py` the gen5 records name by hash); for S.8, the versions that wrote the level-9 box lists (`48323852a`, `a153941c9`) and the version `gamfl_mbreplay.py` replays (`7eb1a3504`). `files/census/` holds the S.9 census table and the programs that generated it. The programs of S.11 and S.12 are `files/s1112py_*`, and their records are in `files/s1112py_records/` |
| `MANIFEST.tsv` | every file of `files/`: SHA-256, size, items, role (program, record, log, input, input-table, closure), and place (`tree` = stored here, `attachment` = in the release attachment) |
| `TIES.tsv` | for each set of records, the content hash the records print and the files the program hashes to obtain it |
| `UNTIED.tsv` | the few records no row of `TIES.tsv` covers, each with the reason |
| `UNITS.tsv` | the re-run units of `rerun.py` |
| `check.py`, `rerun.py`, `check_all.sh` | the checks |
| `requirements.txt` | the library versions for `rerun.py` |

The programs and records are byte-identical to those of the development, because the checksums depend on
every byte. They were written in a development worked by AI agents (see the paper's statement on the use of
AI), and their comments and headers use its working vocabulary: the names of agents and models, internal
notes, rule numbers and item labels that are not those of the paper (an "S.9" inside an S.8 record is not
the paper's S.9). None of that is part of the Supplement; the mathematics is stated in the paper.

Ten of the hashed programs contain an absolute path of the development machine as a string: a default
cache directory, or a directory put at the head of the import path. They are kept because the checksums
cover them. Elsewhere such a path does not exist and has no effect; set `DP2_CACHE` and `CERTDP2_CACHE`
to choose the cache. Absolute paths in logs, and in modules no checksum covers, are replaced by
placeholders (`<work>`, `<repo>`, `<home>`, `<scratch>`, `<tmp>`, `<python>`); `MANIFEST.tsv` gives the
checksum of the shipped file and, for such a file, also that of the file as written.

Some files are earlier outputs kept because a later record or a tie refers to them: the logs
`gen5_out/logs/test_*.txt`, `test2_*.txt` and `*_v0.txt`, and `s8cov_logs/root60_d5m4_L200.try1-died.log`,
which, despite its name, is a second complete run of the same certificate.

### The release attachment

The 335 files larger than 1 MiB (3.5 GB; records, and some input tables, of S.7, S.8 and S.9) are not stored in the
repository. They are in the release attachment `supplement-large-files.tar.xz` (793 364 900 bytes, SHA-256
`266d05f79abfe840c69d8c4075a817e7e6144ef1cddb321af3aad4c0ed6563f9`). To add them:

    sha256sum supplement-large-files.tar.xz     # compare with the value above
    tar -xJf supplement-large-files.tar.xz -C supplement/

Without the attachment, `python3 check.py --tree-only` checks every file stored here and states how many it
did not check; a full `check.py` reports the missing files as ABSENT and fails.

## Requirements

- `check.py`: Python 3.8 or later, standard library only.
- `rerun.py`: CPython 3.13 (the runs used 3.13.9 on x86_64 Linux) and the versions in `requirements.txt`,
  installed with `pip install -r requirements.txt` in a fresh virtual environment. gmpy2 must not be
  installed: mpmath then uses its pure-Python backend, as in every recorded run.

## The fast check (about 10 seconds)

    python3 check.py              # or: bash check_all.sh

For each item, `check.py` makes three checks.

- **files**: the SHA-256 of every file listed for the item equals the value in `MANIFEST.tsv`.
- **ties**: each program, when it starts, computes the SHA-256 of its own source and of the modules it lists,
  and prints the first 16 hexadecimal digits in every record it writes. (The programs of S.11 and S.12 hash their files
  sorted by name, each as its name, a NUL byte and its bytes; their rows of `TIES.tsv` say so with `named:`.) For each row of `TIES.tsv`,
  `check.py` recomputes that value from the files here, in the program's order. It requires the value to
  equal the one in `TIES.tsv`, and every record of the row to print it.
- **cover**: every record of the item is covered by a row of `TIES.tsv`, or listed in `UNTIED.tsv` with a
  reason.

Together these show that each record is the listed file and prints the source hash of the program listed as
its writer. They would not detect a file replaced together with its checksum; for the re-run units, `rerun.py`
shows that the program writes the record.

Each comparison is first run on a deliberately wrong value, and the check stops unless that value is
rejected. A missing file is a failure. Expected output, ending:

    S.12 files: 17 listed, 17 match, 0 mismatch, 0 absent
    S.12 ties: 11, ok 11, fail 0
    S.12 cover: 3 records, 3 tied, 0 untied with a reason in UNTIED.tsv, 0 untied without one
    RESULT (all files, 12 items): PASS

## Re-running programs

    python3 rerun.py --list       # the units and their cost
    python3 rerun.py S.1          # the units of one item
    python3 rerun.py --all        # every unit, about 1.7 core-hours
    bash check_all.sh --rerun     # the fast check, then every unit

A unit is one command line of a program, chosen to run in at most half an hour on an ordinary computer.
S.11 and S.12 have no units yet: their records summarise shard outputs that are not stored here (see the
entries below). Each unit runs in
a fresh directory `rerun-work/<unit>/`, in which the programs are copied and every other file of `files/` is
linked. The unit's output files are left out, so the program writes them anew. Every file of `files/` is made
read-only first. The new output is then compared line by line with the shipped record. The comparison masks
only run times and, in one log, the command line; every number the paper uses is compared. The units cover every
item from S.1 to S.10:

| item | units | what they re-run | core-min |
|---|---|---|---|
| S.1 | 2 | a branch-and-bound shard, and the aggregate over all eight shards | 4 |
| S.2 | 1 | the certificate for d = 5 on [60°, 180°] | 6 |
| S.3 | 2 | d = 5, both programs | 13 |
| S.4 | 3 | the second program at d = 45; the aggregate of the first; their comparison | 15 |
| S.5 | 1 | the whole item | 1 |
| S.6 | 1 | the G23 rows at d = 8 | 3 |
| S.7 | 3 | one y-slab of Lemma A.18(i) in both arithmetics; Lemma A.18(iii) | 4 |
| S.8 | 3 | a k = 4 subtree at (7,4); the root B₂ at (5,4); the cells 𝒵 | 16 |
| S.9 | 3 | two classes of the first program, one of the second | 10 |
| S.10 | 5 | d = 5 and 29 ≤ d ≤ 41 with both programs; 6 ≤ d ≤ 29 with Arb | 29 |

Re-computing every record of S.1–S.10 costs about 550–600 core-hours, most of it in S.8's box trees for (d,k) = (5,5) and
S.7's five-point pass. The per-item costs and the form of the commands are under each item below. The
commands of the units, and the command line recorded at the head of each S.8 tree log, are exact. The other
command lines below were reconstructed from the programs' argument parsers and from the parameters each
record states; they have not been run in this form.

## The items

Lemma and table numbers are those of the paper. "Records" are the output files the statement rests on.

**S.1 — Lemma 4.9** (the simplices Δ′ for d = 5). Program `trkcert_cert.py`. Records `trkcert_bnb_0.txt` …
`trkcert_bnb_7.txt` (the branch-and-bound, one shard per eighth of the root boxes), the aggregate
`trkcert_bnb.txt`, and `trkcert_stage1.txt`, `trkcert_stage2.txt`. Commands: `trkcert_cert.py bnb i 8
trkcert_bnb_i.txt noU` for i = 0, …, 7, then `trkcert_cert.py agg trkcert_bnb.txt trkcert_bnb_?.txt`.
Full cost under 1 core-hour.

**S.2 — Lemma 6.3** (Γ₂ for two directions, 5 ≤ d ≤ 7). Programs `wrest_pair_eval.py` (γ from 41.4096° to
61.4096°) and `clb1_reenc.py` (γ from 60° to 180°). Records `wrest_pair_eval.txt`, section E, and
`clb1_reenc_d05.txt`, `clb1_reenc_d06.txt`, `clb1_reenc_d07.txt`. Commands: `wrest_pair_eval.py`;
`clb1_reenc.py shard --d D` for D = 5, 6, 7. Full cost about 2 core-hours.

**S.3 — Lemma 6.6** (three directions, 5 ≤ d ≤ 41). For d ≤ 11, `n3r1_n3r.py` (records `n3r1_n3r_d5.txt` …
`_d11.txt`); the second bound, on part of the family, is `n3corner1_n3.py` (records `n3corner1_n3_d5.txt` …
`_d11.txt`). For d ≥ 12, `mcleanh5_n3min.py` (records `mcleanh5_n3min_d12.txt` … `_d41.txt`). Commands:
`n3r1_n3r.py --d D --panel 2.0 --na 2000 --rna 800 --rns 800 --out n3r1_n3r_dD.txt`; `n3corner1_n3.py --d D
--panel 2.0 --na 2000 --theta_max 0.05 --out n3corner1_n3_dD.txt`; `mcleanh5_n3min.py --d D --panel 2.0 --na
2000 --theta_max 0.05 --out mcleanh5_n3min_dD.txt`. Full cost about 17 core-hours (about 0.5 per d for d ≥ 12).

**S.4 — Lemma 6.10** (B(d,k), 42 ≤ d ≤ 99). Program `alldh1_fwrow_cert.py`. Records
`alldh1_FWROW_shard00of12.txt` … `shard11of12.txt` and the aggregate `alldh1_FWROW_AGG.txt`. The second
program, for 45 ≤ d ≤ 99, is `r4599_Bcert.py`, with records `r4599_out/r4599_Bcert_dD.txt`; its comparison
with the first is `r4599_Bagg.py`, record `r4599_out/r4599_BAGG.txt`. Commands: `alldh1_fwrow_cert.py --mode
main --ds <the shard's dimensions, as its record states> --M1 24000 --M2 8000 --out <shard record>`, then
`--mode agg`; `r4599_Bcert.py --d D --N 100000 --out r4599_out/r4599_Bcert_dD.txt`. Full cost at most 4
core-hours for the first program, and at most 40 for the second.

**S.5 — Lemma 6.11** (the sums S_k(100), Λ(100) and 1 − 99 ŝ₁₀₀(3/4)). Program `alld_stair.py`, record
`alld_stair.txt`. Command: `alld_stair.py`. Cost: seconds.

**S.6 — Lemma 6.14** (the shortest-path bounds of Table 5). The numbers of Table 5 come from `dp2_engine.py`,
run through the drivers `dp2_drive.py`, `mcleanh3_drive.py`, `draft3_drive.py`, `left3041h3_drive.py` and
`pc30h2_dp2ruler.py`. Their records are `dp2_rows_d*.txt`, `mcleanh3_rows_*.txt`, `draft3_rows_G23_d*.txt`,
`left3041h3_rows_d*.txt`, `pc30h2_dp2ruler_d*.txt` and `pc30rdh3_dp2ruler_d*.txt`. The floors at the nodes
of d = 5, 6, 7 come from `mcleanh4_floors.py` and `subcert1_qdcert.py` (records `mcleanh4_floors.txt` and
`subcert1_qdcert.txt`), and the rows for (5, k), 6 ≤ k ≤ 11, from `mcleanh4_dp2rows.py` (record
`mcleanh4_dp2rows.txt`). Commands: `mcleanh3_drive.py --fam F [--d D] [--gshift]`, where `--gshift` is
present exactly when the record's rows print a numerical `gshift`; `dp2_drive.py --d D`; `draft3_drive.py --fam
G23 --d D`; `left3041h3_drive.py --d D`; `mcleanh4_dp2rows.py`. Set `DP2_CACHE` and `CERTDP2_CACHE` to a
writable directory: the programs cache tables there. `mcleanh4_dp2rows.py` sets `DP2_CACHE` itself, to a
fixed path of the development machine, and must be edited to run elsewhere (which changes its hash). Full cost about 25 core-hours.

**S.7 — Lemma 6.15(a) and Lemma A.18** (non-pointed lists, (d,k) ∈ {(5,4), (5,5), (6,4), (7,4)}).
- The shortest-path rows: `mcleanh4_rows.py` and `mcleanh4_dp2rows.py`, records `mcleanh4_rows.txt` and
  `mcleanh4_dp2rows.txt`.
- Lemma A.18(i): `r1m4_bnb.py` in floating point with directed rounding, records `r1m4_logs/bnb_y*.txt` and
  the aggregate `r1m4_agg.txt`; and `r1m4read_bnb.py` in interval arithmetic, records
  `r1m4read_logs/bnb_y*.txt` and `r1m4read_agg.txt`. Commands: `r1m4_bnb.py Y0 Y1 0 180 60 3e9` and
  `r1m4read_bnb.py Y0 Y1 80`, for the slabs [Y0, Y1] that the record names give.
- Lemma A.18(ii), the five-point pass at d = 5: `m5pass_eng.py` (four rows by `m5pass_eng2.py`), with the
  slab records `m5pass_logs/slab/`, the row records `m5pass_logs/rows/`, the tables `m5pass_tables/` and the
  check `m5pass_logs/check.txt`. The commands are `m5pass_eng.py slab job d=5 x1=X`, then `m5pass_eng.py row
  d=5 x1=X seed N start S count C`, as at the head of each record, and then `m5pass_check.py check`. The
  pass is checked against the rows of `r1m5b_rows.py`, records `r1m5b_rows3_logs/`. `check.txt` also reports
  slabs at d = 6 and 7, which the paper does not use and whose slab and row records are not included, so it
  cannot be regenerated from the Supplement as it stands; its d = 5 part can.
- Lemma A.18(iii): `r1m5b_tree.py 400 0.05`, record `r1m5b_logs/tree.txt`.

  Full cost about 125 core-hours: about 45 for the five-point pass at d = 5 (the cpu times its logs record),
  about 40 for the rows it is checked against, and about 40 for Lemma A.18(i).

**S.8 — Lemma 6.15(b)** (pointed lists, (d,k) as for S.7).
- k = 4: the box trees `mcleanh2_*tree_slack2.py`, one log per subtree in `mcleanh2_logs/`, collected by
  `mcleanh2_collect.py` into `mcleanh2_slack.txt`.
- (d,k) = (5,5):
  - the trees `eqclose_t6tree_slack.py` and `eqclose_t6tree_slack2.py`, logs `eqclose_logs/eqclose_d5m5_*.log`
    and `eqclose_logs/pool_*.log`;
  - the coupled chain `eqclose_cplbox_slack2.py`, logs `eqclose_logs/eqclose_chain_*.log`, which reads the
    table `cplbox_lam3_N256.npz`;
  - the collectors `eqclose_collect.py` and `eqclose_fanout_collect.py`, records `eqclose_slack.txt` and
    `coordK_eqclose_fanout.txt`.
- The root B₂ at (5,4): `s8cov_root60.py`, log `s8cov_logs/root60_d5m4_L200.log`.
- The angle reduction: `pointfix2_gdrive.py`, records `hygart1_dec_d*.txt`. These re-issue the records
  `pointfix2_dec_d*.txt`, whose header printed a hash no version of the program gives, with the hash of
  the program as shipped; the bodies are byte-identical (`hygart1_DECREPUB.txt`).
- The cells 𝒵: `gamfl_zcells.py`, record `gamfl_zcells.txt`.
- The level-9 box lists: `pointfix2_manifest_*.txt` and `hygeng1_t6tree_v2_manifest_d5m4_L200_k9.txt`,
  written by the versions in `files/versions/48323852a/` and `a153941c9/`. `gamfl_mbreplay.py` rebuilds the
  lists for (5,5), (6,4) and (7,4) with the first of these and the list for (5,4) with the version in
  `files/versions/7eb1a3504/`, and compares each with its manifest (record `gamfl_mbreplay.txt`); the (5,4)
  manifest is `pointfix3_manifest_d5m4_L200_k9.txt`, whose own header hash no version gives.

Every tree log begins with the exact command line that wrote it (absolute paths replaced). Full cost about
330 core-hours, of which about 280 is the (5,5) pools.

**S.9 — Lemma 6.16** (lists of 6 to 11 vectors in R⁵ with small least norm; 402 classes). The 345 classes
whose set A is empty were written by `files/versions/b912d6a33/uni5_engine.py`, one record per class in
`uni5_out/emit/UniRow/`, with the shard records `uni5_out/sweep_*of24.txt`. The other 57 were written by
`gen5_census.py` with `gen5_slice.py`, `gen5h1_simplex.py` and `uni5_engine.py`, at the five revisions under
`files/versions/` named in `TIES.tsv`; their records are in `gen5_out/rows/` and `gen5_out/logs/`. To re-run
a revision, copy its modules over those in the work directory (the units do this). `census/MANIFEST.tsv`
lists every class with its record and that record's SHA-256; it was written by the programs in `census/`.
Commands: `uni5_engine.py class --block B --m M --counts a,b,c --fine --emit uni5_out/emit`; `gen5_census.py list --only <class> --out gen5_out/logs/<class>.txt`. Full cost about
40 core-hours.

**S.10 — Lemma 7.6** (Φ_d).
- (a) 5 ≤ d ≤ 41: two programs at each d, and the bound used is the larger of their two lower bounds.
  - d = 5: `phicert_phi.py 5` (mpmath intervals; record `phicert_phi_d5.txt`) and `d5close_phi_arb.py`
    (Arb; record `d5close_phi_arb.txt`).
  - 6 ≤ d ≤ 29: `gradelift_phiwide.py iv 6 29 P` and `gradelift_phiwide.py arb 6 29 P`, records
    `gradelift_phiwide_iv.txt` and `gradelift_phiwide_arb.txt`.
  - 29 ≤ d ≤ 41: `pc30h1_phiwide.py`, in the same two forms.

  P is a process count. It does not affect the output.
- (b) 42 ≤ d ≤ 199: `alldh3_phicf.py cf 41 200 P` (closed form), record `alldh3_phicf_cf.txt`
  (d = 41 to 200); `alldh3_phicf.py arb 41 200 P` (Arb), record `alldh3_phicf_arb.txt`; and
  `alldh3_phicf.py arb 171 200 P`, record `alldh3_phicf_arb_hi.txt`. The run writing `alldh3_phicf_arb.txt`
  was stopped after d = 171, so that record has no closing line. Every d up to 171 in it is complete, and
  `alldh3_phicf_arb_hi.txt` covers d = 171 to 200.

Full cost about 2 core-hours for (a); not recorded for (b).

**S.11 — the four-point box tree for k = 4** (the proof of the small-list lemma by codes of four points,
at (d,k) = (5,4), (6,4), (7,4), by the box inequality for 𝔐(·,2); the records here are an independent
second check of the item). <!-- TODO(references): the paper's lemma and
remark numbers for the small-list lemma, the box inequality and its remark, and the section describing the
four-point box trees. --> The statement checked: for d = 5, 6, 7, every 4-tuple of S^{d−1} whose six angles
lie in [a₀, b₀]⁶ (a₀ = 203431605571274·2⁻⁴⁸, b₀ = 884279719003556·2⁻⁴⁸) has 𝔐(E,2) ≥ 2⁻⁴⁸. The published
tree (the unit files `lean/cert-gen-k4/work/units/U*.json` of the certificate data repository at the
commit `CERTS.lock` pins) is walked from its root: every split, every symmetric leaf and every empty-box
witness is checked, and at every discharged leaf the corner tuple is checked and a lower bound of
𝔐(F,2), minus upper bounds of the integrals of q̂_d, is certified at each d.
- Programs: `s1112py_core.py` (the evaluator: 𝔐 and the layer functionals reduced to S³, Stieltjes
  brackets against non-decreasing cap-intersection areas on S² by Gauss–Bonnet), `s1112py_weights.py`
  (the cell weights, by rigorous `acb.integral`), `s1112py_s11.py` (walk and leaves), `s1112py_collect.py`
  (the record), `s1112py_mc.py` (a Monte Carlo comparison, not a certificate), `s1112py_run_s11.sh`.
- Records: `s1112py_records/S11_record_v2.txt` (coverage counts, gates, minimum margins, cross-checks with
  the generator's numbers, verdict) and `S11_mc_ruler.txt`.
- Commands, in `files/` (the certificate data placed by `scripts/fetch_certs.sh --inputs`, which writes
  `certs/` at the top of the repository):

      python3 -u s1112py_weights.py --nmax 4096 --out .
      python3 -u s1112py_s11.py walk --units ../../certs/lean/cert-gen-k4/work/units --out s11_leaves.json
      bash s1112py_run_s11.sh s11_leaves.json weights_psi_N4096.json s11_out 300 P
      python3 -u s1112py_collect.py --leaves s11_leaves.json --shards s11_out --walk-record s11_leaves.json --out s1112py_records/S11_record_v2.txt

  where P is a process count. Full cost about 4 core-hours.

**S.12 — the four-point box tree for (d,k) = (5,5)** (the proof of the small-list lemma by codes of four
points, at (5,5), by the five-from-four corollary: 𝔑 ≥ 2⁻⁴⁸ on every 4-code at separation γ₀ in S⁴
gives 𝔐(Q) ≥ (5/4)·2⁻⁴⁸; the records here are an independent second check of the item). <!-- TODO(references): the numbers of the five-from-four corollary, the layer-box lemma,
the three-point region lemma, the volumes-of-parts lemma and the tau-floor lemma. --> The tree (unit files
`lean/cert-gen-p55/work/units/U*.json`) is read from the data repository at the pinned commit with
`git cat-file`, without unpacking. Point-value leaves: a lower bound of 𝔑 at the corner tuple, minus the
integrals of max(0, −c) for the published 22-step function c. Region leaves: lower bounds of Ξ at the four
triple corners, rate lower bounds from the volumes-of-parts lemma on partitions chosen here, and upper bounds
of λ. The step function's hypothesis (c ≤ R^𝔑 for every 4-tuple with all angles at least
arccos(3/4 + 2⁻²²)) is checked on the published parameter cover of each step (`table/out/P55Tab/C<n>D.lean`),
which is re-walked, with the tau-floor computed here and every leaf bounded by the volumes computed here.
- Programs: `s1112py_core.py`, `s1112py_weights.py` and `s1112py_wk.py` (weights), `s1112py_s12.py` (walk and
  point values), `s1112py_rl.py` (region leaves), `s1112py_tab.py` (the step function's hypothesis),
  `s1112py_split12.py` (prepares the shard inputs), `s1112py_collect12.py` (the record),
  `s1112py_run_s12.sh`; comparisons that are not certificates: `s1112py_mc12.py`, `s1112py_lamref.py`,
  `s1112py_rateref.py`, `s1112py_rate4ref.py`, `s1112py_rate4corner.py`.
- Records: `s1112py_records/S12_record_v2.txt` (coverage, point-value, region and table verdicts, minimum
  margins, cross-checks), `S12_rulers.txt` and `S12_table_rulers.txt` (the comparisons).
- Commands, in `files/` (`CERTS` = the bare data repository `certs.git` that `scripts/fetch_certs.sh` makes):

      python3 -u s1112py_wk.py --nmax 4096 --psi weights_psi_N4096.json --out .
      python3 -u s1112py_s12.py walk --repo CERTS --out s12_leaves.json
      python3 -u s1112py_split12.py --walk s12_leaves.json --pv-out s12_pv_in --rl-out s12_rl_in
      bash s1112py_run_s12.sh pv s12_pv_in 203857 500 weights_psi_N4096.json wk_N4096.json s12_pv_out P
      bash s1112py_run_s12.sh rl s12_rl_in 43335 500 weights_psi_N4096.json wk_N4096.json s12_rl_out P
      mkdir -p s12_tab_out; python3 -u s1112py_tab.py --repo CERTS --out s12_tab_out/tab.jsonl
      python3 -u s1112py_collect12.py --walk s12_leaves.json --pv s12_pv_out --rl s12_rl_out --tab s12_tab_out/tab.jsonl --out s1112py_records/S12_record_v2.txt

  Full cost about 35 core-hours (point values about 23, region leaves about 8, the walk and the step
  function under 1).

The shard outputs from which the two records were collected (per-leaf lines, about 60 MB) are not stored here.
The records' first lines name the development paths of the programs (`chain/s1112py/…`); here the programs
are in `files/`.

## Exclusions

The Supplement contains no code derived from other authors' programs and no third-party documents.
