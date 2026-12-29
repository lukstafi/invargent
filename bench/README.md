# Evaluation against CHC solvers and Liquid types

This directory holds the evaluation of #17: InvarGenT's results on its examples, set beside CHC solvers run on the same problems and beside DSolve's published results.

```bash
python3 bench/evaluate.py
```

Whenever you update `results/results.csv`, [regenerate `results/invariant_retries.csv`](#datatype-invariants) before generating the paper's numbers. The replay records the SHA-256 of the entire results file, so even an edit to an annotation count changes the digest.

The script builds InvarGenT, runs every program in `programs.tsv`, and writes [`results/results.csv`](results/results.csv), [`results/results.md`](results/results.md) and `results/toolchain.txt`. Every result CSV records its run provenance in leading `# key: value` lines (`date`, `invargent`, `compiler_sha256`, `profile`, `ocaml`, `z3`, `box`, `machine`, solver versions where applicable, and limits) and per-row `flags` and `fixture_sha256`. The `invargent` line reads `unknown` when the script runs outside a Git checkout of this repository, as in the unpacked artifact. A solver provenance line records `not run` when the solver is on `PATH` but omitted via `--solvers`, and `not installed` when it is absent (older files use `not installed` for both). Unknown names in `--solvers`, or a non-empty list with no installed solver on `PATH`, fail before any run. Pass `--solvers ''` to run InvarGenT without CHC solvers in the default evaluation; `--entry any` requires at least one installed solver from the list. It needs Python 3 and z3. It also runs Eldarica (`eld`) and Golem (`golem`) when they are on `PATH`. `python3 bench/evaluate.py --ablation` writes the ablation instead. `python3 bench/evaluate.py --round-trip` [checks each inferred interface against its program](#the-interface-round-trip) and writes `round_trip.csv`. `python3 bench/evaluate.py --reached-only` runs only the default ablation pass and writes `reached.csv`.

`bench/setup.sh` installs the tools at the versions the results were produced with, and skips what is already there. It puts the native build of Eldarica 2.3, which needs no Java, and the static build of Golem 0.9.0 in `~/.local/bin` (or `$PREFIX`), after checking each archive's SHA-256. On x86_64 Linux it puts z3 5.4.1 there too, the release build CI uses; elsewhere z3 comes from the package manager. `bench/setup.sh --solvers` stops there. `bench/setup.sh --eldarica` and `bench/setup.sh --golem` run only that solver's step, exiting with an error instead of skipping when the requested version is missing from `PATH` and the platform has no release build. With ghcup present (`brew install ghcup`), the default mode also installs GHC 9.14.1 and cabal 3.16.1.0 for the LiquidHaskell ports in `liquid/`. `bench/setup.sh --liquid` also builds LiquidHaskell and checks the ports; the versions are those of `liquid/cabal.project.freeze`. Any other or extra argument is an error. `--jobs` sets the number of programs run in parallel (default 4). The checker's limits are partly wall-clock, so a loaded machine can turn a verdict into "undecided". `python3 bench/evaluate.py liquid_bsearch filter` runs a selection, and `--tier dsolve` runs one tier.

### The measured build

The tables measure a compiler built with Dune's `release` profile. The default
`dev` profile also checks the order of every numeric row, which adds up to 25%
to the instructions of a run (#1139). The scripts build the release compiler
themselves, as these commands do:

```bash
mkdir -p _build   # dune does not create the parent of a --build-dir
dune build --profile release --build-dir "$PWD/_build/release" src/Main.exe
```

It has its own directory, so a plain `dune build`, which writes
`_build/default`, cannot replace it between two steps of a run.
`invargent -build_profile` prints the profile a compiler was built with, and
each table records the answer as `# profile:`.

- `evaluate.py` and `floor_division.py` refuse a compiler in `_build/release`
  that is not a release build. `--no-build` skips the build, not this check.
  The compiler may then come from another revision, so `# invargent:` ends in
  `(compiler not verified: --no-build)`. `compare.py` prints that line and does
  not judge by it. `regenerate.py` and the paper's `gen_numbers.py` refuse any
  such table. `--recheck` accepts one, since it runs only the binary whose SHA-256
  the table records.
  A compiler older than `-build_profile`, as in the artifact of the current
  tables, runs only when the script has just built it.
- `evaluate.py --compiler` accepts any binary and records its profile, or
  `unknown` for one older than `-build_profile`.
- `checker_solvers.py` and `mutation_study.py --run` build and run the release
  compiler too, so that they cover the searches of `results.csv`.
- `pre_witness.py` and `invariant_replay.py` build older revisions in a scratch
  directory, also with the release profile.
- `parity_tally.py`, `search_faults.py`, `guard_holes.py` and the other probes
  use the dev build, where the check can catch a fault.

A table without a `# profile:` line predates this rule, and its times are not
comparable with new ones. `compare.py` says so and compares the other fields as
usual. `evaluate.py --recheck` refuses such an `ablation.csv`, and
`regenerate.py compare` refuses a half that has such a table. Only the table
given as `--baseline` may lack the line. The renderers and the paper's generator
still read the older tables.

## Regenerating the evaluation on two hosts

Use the same clean commit on macbook-pro and minix-amd-linux. Check the
retry line in `Checker.check_retrying` against [the replay](invariant_replay.py)
before measuring a new revision. Each host needs Python 3.9 or later,
GNU `timeout`, the build tools, OCaml 5.5.1, Z3 5.4.1, Eldarica 2.3 and
Golem 0.9.0 on `PATH`. Reserve each machine for the run if you will cite
times. Choose an existing private scratch parent outside the checkout.
Each destination must be absent.

Run the following from the repository root on each host. For a smoke test
add `--subset` to both runs. It takes `liquid_bsearch` through every stage
with one repeat, and the `-auto` row `non_pointwise_leq` through every stage
but floor division, which covers only the `dsolve` tier. Use fresh paths for
the full run.

```bash
# macbook-pro
python3 -B bench/regenerate.py run "$scratch/mac"

# minix-amd-linux
python3 -B bench/regenerate.py run "$scratch/linux"
```

The run first builds the [release compiler](#the-measured-build) that every
table measures.
Each host runs the manifest and the ablation with four jobs and the
[paper limits](#limits), which give floor division 600 s for each compiler run
and the other steps 180 s. It stops after the manifest
if an `-auto` row won with other settings than
[`auto_settings.tsv`](auto_settings.tsv) records. Correct the table on the
branch and start again. The run then rechecks the ablation
serially on its original host. The unconstrained entry and floor division
follow, again with four jobs. It then takes the
[interface round trip](#the-interface-round-trip).
Three serial rounds repeat
`binary_plus_harder`, `interior_result_key` and `switched_result_band`
in export-only mode. The invariant replay builds the measured revision
and binds its counts to that host's new `results.csv`.
Once before submission, add `--mutation` to the Mac run to generate the plan,
primary study and annotation replay in `mutation/` from the same cohort.
The study runs right after the serial ablation recheck. Of the run's tables
it reads only `results.csv`. A refusal there stops the run before the
search-fault study and the remaining tables.
The study compiles and executes generated code from trusted fixtures.
The run fails if [`--report`](#what-ran) or `gen_numbers.py` would refuse
the three CSVs. With `--subset` only `--report` checks them, because the
paper's counts need the match failures of `only_guarded_arm`.

Add `--search-faults` to the same Mac run whenever you will publish its
tables. The [search-fault study](#faults-in-the-search) records the SHA-256
of the ablation table it rechecks, so `gen_numbers.py` refuses a new
`ablation.csv` beside the CSVs of an earlier study. The step takes about
70 minutes on `mac-studio`. It runs the baseline, the ablation recheck, the
twelve faults and the export retry, and writes four CSVs to
`search_faults/`, beside a copy of the fault catalogue. It follows the serial
ablation recheck, or the mutation study when you ask for both. The run fails
if a step fails, if the intact compiler crashes on a program, or if
`gen_numbers.py` would refuse the CSVs. With `--subset` it takes one program
through all twelve faults, and measures a small ablation of its own to recheck.

Before measuring anything, the run checks that every fault patch applies at
HEAD. `dune test` makes the same check on `master`, so a patch is
[ported](#faults-in-the-search) with the change that displaces it.

Only a successful run writes `run.json` with the measured SHA and file
digests. After a failure, keep the partial directory for diagnosis and
start with a new one. Copy the Linux directory to the Mac under
`$scratch/linux`. You can omit the replay build tree `invariants-*/`.
For example, with the same scratch path on both machines, run on the Mac

```bash
rsync -a --exclude='invariants-*/' "minix-amd-linux:$scratch/linux" "$scratch/"
python3 -B bench/regenerate.py compare "$scratch/mac" "$scratch/linux" \
  --baseline 499e1b93 > "$scratch/summary.json"
```

Choose the previous **publication** commit for `--baseline` (omit it for
a subset). The `invargent` header names the **measured** compiler revision.
The commit publishing those results can come later. For example,
`499e1b93` published measurements of `3f70a1c6`. Reading the tables from
`3f70a1c6` itself would pick up the previous run.

The command reports baseline changes on stderr. It refuses a half that
holds a study's files without their digests in `run.json`. It checks the four CSV
revisions against `toolchain.txt`, including the floor-division check from
the paper, then uses [compare.py](compare.py) with ablation semantics
for the ablation table. Each replay must give one nonnegative retry
count per accepted program. The round-trip table must have the programs of
`results.csv`. A difference in the retry counts, in the round trip or in any
non-timing table field stops the comparison. Use the JSON only on
exit zero. It gives the SHA-256 digests of the four Mac CSV tables
(`table_sha256`), paired counts by
table and in total, serial repeat times in seconds, and the count,
median and range of Linux/Mac time ratios for completed manifest and
floor runs taking at least one second on the Mac. An empty group has
null statistics. The paired total covers the four tables alone.

The command leaves publication to the author. After reviewing the full
comparison, publish the Mac CSV and Markdown files for the four tables,
`toolchain.txt`, `invariant_retries.csv` and `round_trip.csv` together under `bench/results/`.
Publish the four CSVs and `manifest.tsv` of `search_faults/`, and the three
CSVs of `mutation/`, with them when the run made them.
Rerun the comparison with `--published REV` to verify all these files
byte for byte and fill in `publication_revision` (initially null), and
publish the resulting summary as [`results/cross_host.json`](results/cross_host.json)
so `doc/icfp27/gen_numbers.py` generates the paper's cross-host statistics
from it and refuses a stale summary. (The initial `results/cross_host.json`
for `3f70a1c6` was reconstructed from the two-decimal ratios and repeat times
recorded in #870 and verified against the archived runs in #940; later runs
overwrite it with the unrounded JSON emitted by `bench/regenerate.py compare`.)
`regenerate.py` does not make `checker_solvers.csv`: measure
[the solver comparison](#comparing-the-checkers-smt-solvers) at the same
commit on minix-amd-linux, the only host with cvc5, and publish it too.
Keep the full run records beside the archive. The optional mutation study has its own
[publication procedure](#mutation-study-with-the-checker-on).

### Packaging smoke step

Refresh the paper's generated TeX files with `dune build @paper` while
`src/Checker.ml` and `src/Smt.ml` still match the measured revision, and
commit the published tables together with the regenerated
`doc/icfp27/checker-lines.tex`, `doc/icfp27/numbers.tex` and
`doc/icfp27/tables.tex` (`package_artifact.py` reads every published file
from `HEAD`, not the working tree). Then build the anonymized archive and
run its enclosed README checks in a fresh directory outside the checkout.
Choose absent `artifact` and `unpacked` directories under `$scratch`.

```bash
(
  set -eu
  mkdir "$scratch/artifact"
  python3 -B doc/icfp27/package_artifact.py "$scratch/artifact"
  mkdir "$scratch/unpacked"
  unzip -q "$scratch/artifact/artifact.zip" -d "$scratch/unpacked"
  cd "$scratch/unpacked"
  dune build
  mkdir replay
  ocaml doc/icfp27/count_checker.ml . > replay/checker-lines.tex
  python3 -B doc/icfp27/gen_numbers.py --out replay
  for name in checker-lines numbers tables; do
    cmp "doc/icfp27/$name.tex" "replay/$name.tex"
  done
)
```

After any failure, start again with fresh `artifact` and `unpacked`
directories. `package_artifact.py` refuses an archive whose
`checker-lines.tex`, `numbers.tex` or `tables.tex` differs from the
measured compiler and anonymized tables. It also refuses fault patches
other than those of the published study. Unpacking into a fresh directory and running `dune build`
with the three `cmp` checks additionally verifies that the zipped compiler
builds from the trimmed Dune rules and that the archive's `README.md`
commands reproduce all three TeX outputs byte for byte. To also check the
upstream LiquidHaskell counts from the unpacked archive, run the
`bench/liquid/check_upstream.py` commands in its `README.md`. On a host with
Lean 4.19.0, run `cd "$scratch/unpacked/proofs" && lake build`.

## Exporting Horn headers

```bash
python3 -B bench/evaluate.py --export-only --compiler /path/to/invargent \
  --out /path/to/scratch/run broader_guard liquid_bcopy
```

Export-only mode runs the compiler once per selected manifest row, with the usual typing checker and Horn export. It writes `export_only.csv` with the compiler and checker verdicts, the elapsed time, `horn_export` (`yes` or `missing` on a successful run), and the printed counts for predicates, rules, queries, existential heads and quantified bodies. A successful compiler run with a missing export records `horn_export=missing` and leaves the count cells empty. Any `.smt2` file on disk that fails the leading-header and `(check-sat)` content check is a tool error, regardless of exit status. Older checkers supply a verdict when their headline explicitly reports a refutation or says the solver could not decide. The runner skips CHC solvers and answer and model checks. Without `--compiler` it builds the checkout's compiler as usual. A supplied executable skips the build, and the header records its SHA-256 with an unknown source revision. If a supplied compiler refuses an option, as one older than `-horn` does, the run stops: the script names the program and the option error, exits 1 and writes no `export_only.csv`. It reads an unknown option, a missing argument or a wrong argument on stderr as an option error only while stdout is empty, because a compiler past option parsing can print a lookalike line beside a genuine rejection.

`--infer-timeout SECONDS` caps the main compiler run. `--answer-timeout SECONDS` caps each `-horn_check_answer` or `-horn_model` invocation in the default and `--entry any` evaluations. `--check-timeout MS` sets the compiler's `-check_timeout MS` option across the modes that run the checker (default 60000 ms, matching CI's `INVARGENT_CHECK_TIMEOUT_MS`). A value of 0 uses the resource limit alone. See [Limits](#limits) for the defaults. To compare two compilers, run each into its own output directory with the same selection and limits, then pass the CSVs to `bench/compare.py`. For two `ablation.csv` tables whose strategy sets differ, pass `--ablation` (and optionally `--ignore-strategies a,b` to set aside added or removed strategies); see [Comparing benchmark runs](#comparing-benchmark-runs).

## The problems without the root preconditions

```bash
python3 bench/evaluate.py --entry any
```

With `--entry any` the script also exports each ordinary CHC problem with `-horn_entry any`, which asks that every root be safe on every input, and runs the same solvers on it with the same limits. It writes [`results/entry_any.csv`](results/entry_any.csv) and [`results/entry_any.md`](results/entry_any.md), and leaves the files of the default run alone. The report counts, per tier, the problems each solver finds sat, unsat and undecided under both entries. When the inferred-entry clauses have a checked solution on the same arithmetic reading, an unsat verdict under `any` shows that some root needs a precondition.

Each `answer_solves*` or `any_answer_solves*` verdict in the CSV has a companion `_time` column in seconds. It measures the whole InvarGenT invocation, including runs that time out or leave no export. If the exporter retries, the column records the last attempt. A skipped check has a blank time. The near-cap list in `entry_any.md` names each answer-check cell that took at least 95% of the recorded `--answer-timeout`, with its elapsed time and cap. That cutoff covers a completed run as close to its cap as the 174.63 s run at the 180 s limit in #279. Older CSVs can still render without these columns.

The report compares each definite verdict with the prediction for its arithmetic reading. A passing `-horn_check_answer -horn_entry any` predicts sat. When the default answer check passes and the `any` check reports failures only at entries, the report expects unsat if the inferred root preconditions are weakest. The report lists definite verdicts without predictions alongside disagreements and failed checks. Sat where unsat was expected, with a checked model, means some root is safe on more inputs than its inferred precondition admits. Unsat where sat was expected points at the export or the solver. Choose at least one installed solver for this mode. `python3 bench/evaluate.py --entry-any-render` rebuilds `entry_any.md` from `entry_any.csv` without running InvarGenT or any solver, keeping the recorded solver provenance and recomputing predictions from the structured diagnostics (`any_answer_stops_at_json`, `any_answer_stops_at_int_json`) for each arithmetic reading.

### What the next regeneration changes

The committed tables measure `3f70a1c6`, where fourteen programs ran with a
search option chosen by hand. #982 changed thirteen of those rows: ten run with
`-auto`, and `limit_result_keys`, `moving_native_menu` and `liquid_gauss2` run
with defaults. `liquid_simplex_step_6a_2` keeps `-prefer_bound_to_local`,
because `-auto` accepts it at the first attempt with a narrower type than its
target. The next run on two hosts will therefore change the following.

- **`results.csv`.** Thirteen `flags` cells change, and the columns
  `auto_attempt`, `auto_settings` and `auto_failed_time` appear. Outcomes and
  types stay the same.
- **Times.** `infer_time` on the ten rows includes the failed attempts. In both
  `liquid_fft_*` rows the first attempt runs to the 60 s limit of
  `-auto_timeout`. Those two rows, `liquid_tower_harder`, `limit_result_keys`
  and `moving_native_menu` move above ten seconds.
- **`ablation.csv`.** The limit stays at 180 s. In trial runs, every cell
  either finished well below it or ran far past it, so none should time out on
  one host only (#982). The twelve timeouts of the committed table all recur.
  Four rows run with other settings: the three without a flag, and
  `liquid_tower_harder`, which wins with
  `-prefer_bound_to_local -only_off_by_1` instead of `-prefer_bound_to_local`.
  Four programs change which strategies they reach, or what happens when a
  strategy is disabled:
  - `limit_result_keys` is now also refused with `fixed_for_retry` or
    `unsplit_retry` off. Both refusals come from the `-guard_abduction_work`
    limit, and `budget_hints` names it (#1109). The `exclude_bands` cell stays
    `rejects`, and its hint changes from `-num_abduction_timeout` to
    `-guard_abduction_work`.
  - `state_coordinate` now reaches `name_consumed_matches` and is refused
    without it.
  - `state_coordinate`, `observed_coordinate` and `translated_coordinate` no
    longer reach `branch_packages` and `guard_erasure`, so these cells
    disappear. `translated_coordinate` also loses its `affine_retry` cell, which
    had another type.

  `tied_result_keys` and `separated_result_keys` run faster with the same
  outcomes. Many refusals have another message or hint.
- **The strategies.** At `b0a45bb9`, `invargent -list_strategies` names 29. No
  program of the manifest reaches the two new ones, `linked_packages` (#1355)
  and `plain_lets` (#1395). Each of the other 27 is reached and changes at least
  one program, as in the committed table. So `\NAblationStrategies{}` rises to
  29 and `\NAblationStrategiesUnreached{}` to 2. `\NAblationOnlyAllOff{}` falls
  from 2 to 1, because `state_coordinate` now changes under a single strategy.
  In `sec-eval.tex`, the sentence that counts the strategies becomes:

  ```tex
  Of the \NAblationStrategies{} strategies, \NAblationStrategiesReached{} are reached (\NAblationStrategiesUnreached{} unreached) and \NAblationStrategiesChanged{} change at least one program (\NAblationStrategiesUnneeded{} reached but unneeded).
  The two unreached ones, \texttt{linked\_\allowbreak packages} and \texttt{plain\_\allowbreak lets}, retry a failed definition with another reading of its existential packages. Only programs in the test suite need them.
  One manifest program (\NAblationOnlyAllOffList) changes only under \texttt{-disable all}, where strategies cover for one another.
  ```
- **`round_trip.csv` and `entry_any.csv`.** Only `flags` cells and times
  change. All fourteen programs still pass the round trip.
- **`search_faults/` and `checker_solvers.csv`.** Measure both again. The first
  is bound to the new `ablation.csv`. The second must cover the
  searches of `results.csv`, or `test_gen_numbers.py` fails.
- **`floor_division.csv` and `floor_division.md`.** An inferred bound on an
  integer index is now whole (#1292). This changes one signature: the universal
  variant of `liquid_bsearch_simpler` has `n ≤ 3` for `n ≤ (7/2)`.
  The checker now accepts the exact-division control `liquid_heapsort_exact`
  (#1246), so the `original` row of `liquid_heapsort` changes to `accepts`. The
  program's other three rows then have a baseline to compare with, and their
  `original_types` cells change from `unavailable` to `no`. The five `fft`
  controls are still refuted, with new messages.
  Each compiler run now gets 600 s, which the `limits` line records. Since
  #1290, the search works longer before it refuses
  `liquid_fft.existential.hoisted.gadt`, close to the old limit of 180 s. The
  row stays `rejects`, with a new message.
- **The paper.** `\NSteeredPrograms` falls from 14 to 1 and `\NAutoPrograms`
  rises from 0 to 10. C2 covers two tiers and has its own counts:
  `\NClaimSteeredPrograms` falls from 11 to 1 and `\NClaimAutoPrograms` rises
  from 0 to 9. Before then, add the `-auto` programs to the sentences on
  options in the introduction, the evaluation setup and the conclusion. #982
  has the wording. The table of formerly undecided programs marks a change of
  flags on `limit_result_keys`.
  After the sentence on `unsplit_retry` and `keep_discarded_retry` in
  `sec-eval.tex`, explain the two new cells:

  ```tex
  \texttt{limit\_\allowbreak result\_\allowbreak keys} changes under \texttt{fixed\_\allowbreak for\_\allowbreak retry} and \texttt{unsplit\_\allowbreak retry} because of a limit: its answer needs neither.
  With either retry off, most failed attempts search about three times as far, and the attempts together exhaust the numeric work limit they share before the one that succeeds.
  With \texttt{-num\_abduction\_timeout 40}, the search accepts the program at the same type with either retry off.
  ```
  `\NFloorRefuted` falls from 15 to 14, because of `liquid_heapsort_exact`. In
  §7.4 of the same file, after the sentence that quotes this count, explain the
  exception:

  ```tex
  The exception is \texttt{heapsort}: it halves only its size argument, and its inferred type asks for an even size, $\Integer(2j)$.
  ```
  §7.4 also quotes the row of `liquid_bsearch_simpler`. With the new table, its
  sentence on `bsearch` becomes:

  ```tex
  The accepted \texttt{bsearch} variants narrow their domains to small inputs (\texttt{liquid\_\allowbreak bsearch\_\allowbreak simpler} to $n \le 3$, \texttt{liquid\_\allowbreak bsearch2\_\allowbreak simpler} to $n \le 0$, and \texttt{liquid\_\allowbreak bsearch\_\allowbreak harder} to arrays of length~$1$).
  ```
  `\NInferLimit{}` comes from `results.csv` and stays at 180 s, so the limit of
  the floor-division runs needs words of its own. In "Limits and machines" of
  the same file, the sentence on limits becomes:

  ```tex
  We allow \NChcLimit{} per CHC solver run and \NInferLimit{} per compiler run, except that each floor-division run~(\S\ref{sec:eval-liquid}) gets 600\,s.
  ```
- **The artifact.** `package_artifact.py` packs `auto_settings.tsv` once
  `results.csv` has `-auto` rows.

Delete this section when you publish the new tables.

## The interface round trip

`invargent -verify` reads a program's `.gadti` back as rigid contracts. A
program can fail against the interface inferred for it, because a contract
takes away choices the search made. This measurement counts the programs that
pass:

```bash
python3 -B bench/evaluate.py --round-trip --jobs 4
```

For each program of the manifest, the script infers the interface in a fresh
directory with the row's flags and the checker on. If the program is accepted,
a second process runs `-verify` with the same flags. The first run gets the
180 s of the main table. A run near that limit can still end differently in the
two tables, and `bench/regenerate.py` reports each program that only one of them
accepts. The second run gets
360 s (`--verify-timeout`), because the search under a contract can take much
longer than the inference did. When the limit was chosen, the slowest program
to verify was `avl_tree`, within 240 s, and the next run to end took over 570 s.
Check `time` for runs near the limit before publishing a new table. On an `-auto` row, the second run takes
the settings that won the first, since the compiler refuses `-auto` beside
`-verify`.

The outcomes go to [`results/round_trip.csv`](results/round_trip.csv).
`invargent` and `infer_time` describe the first run, `round_trip` and `time` the
second. On an accepted program `round_trip` is one of these:

| `round_trip` | The `-verify` run |
|---|---|
| `verified` | succeeds |
| `no_convergence` | stops with `Answers do not converge` |
| `no_answer` | stops with another `No answer in ...` |
| `contradiction` | stops with `Contradiction in ...` |
| `less_general` | infers a type less general than the interface |
| `contract_undecided` | cannot decide that comparison |
| `refuted`, `undecided` | infers an answer that the checker refuses |
| `timeout` | exceeds the limit |
| `killed` | ends on a signal |
| `other` | fails in a way not listed here |

`gen_numbers.py` turns the table into the counts and the classes of failure in
the paper's Limitations. It refuses a table that does not cover the manifest,
one measured on uncommitted changes, and one with a `killed` or `other` row,
for which the paper has no words. For an `other` row, read `detail`, name the
class in `ROUND_TRIP_LINES` of `evaluate.py` and in `ROUND_TRIP_CLASSES` of
`gen_numbers.py`, and measure again.

The table records its own revision, which the paper prints.
[`bench/regenerate.py run`](#regenerating-the-evaluation-on-two-hosts) produces
it with the other tables. To replace the table alone, commit first, run the
command above, and then run `dune build @paper`.

## The benchmark set

The constraint-shape and certificate-search artifacts pin the raw bytes of [the snapshot at `0014e1ea`](programs_0014e1ea.tsv), including comments. Edit the live `programs.tsv` when the suite changes.

`programs.tsv` lists the selected benchmark examples. Sixteen of them have no expected signature (`.gadti.target`) of their own, as its header describes. For each example it gives the tier, its compiler flags, its tags, and a note. The `tags` column uses a closed comma-separated allowlist; `cyclic` marks programs with a direct constructor cycle handled by the `Cycles` plugin (written direct cycles also reach `cycle_written` in `-reached`).

Ten rows have `-auto`, which retries a failed inference over a fixed schedule of settings. The main table, its entry and export modes, and the round trip run these rows with `-auto`, as a user would. Every other study needs one search per program, because an edit to the program or a disabled strategy could move the answer to another attempt. Those studies, `src/FixtureRegistry.ml` and the test suite replace `-auto` by the winning settings in [`auto_settings.tsv`](auto_settings.tsv), which also records the number of the winning attempt. The suite runs each of the ten programs with `-auto` once and fails if another attempt wins. It sets a time limit only for attempt 1 of `liquid_fft_full_asserted` and `liquid_fft_simpler`, which stalls.

`dune test` compares the flags, with `-auto` so replaced, with the literal fixture entries in `src/FixtureRegistry.ml`, including cases marked `todo`, and checks each row's `cyclic` tag against its parsed `.gadt` fixture (`CheckCyclicTags`). If a fixture also has a separate fully annotated run, the table follows the unannotated run. A fixture run only with full annotations gets `-full_annot`.

- `dsolve`: the translations of the DSolve benchmarks and their variants.
- `gadt`: the other examples written before the November 2026 sprint, among them the AVL trees, the red-black rotation, the evaluators and `equational_reas`.
- `sprint`: the examples added during the November sprint or alongside a later compiler change.

`dsolve.tsv` holds Table 1 of the Liquid Types paper (Rondon, Kawaguchi, Jhala, PLDI 2008): program size, the manual annotation of the DML version, and the manual annotation DSolve needs. Its last column gives separate counts for upstream LiquidHaskell examples.

`liquid/` contains two LiquidHaskell ports of each of the eleven examples. `liquid/check.py` checks both by deleting each refinement line in turn and reports the smaller count per example. It writes `liquidhaskell.tsv`, the source of the LiquidHaskell column. `liquid/README.md` gives the counting rules and the places where a port departs from its example.

## Comparing the checker's SMT solvers

[The comparison](results/checker_solvers.csv) covers every row of
`programs.tsv` at `9bd893fe`. All 251 program names, fixture hashes and
flags match the evaluation at `3f70a1c6`. To reproduce the comparison,
use `9bd893fe` with OCaml 5.5.1, Z3 5.4.1 and cvc5 1.5.0 on `PATH`. Set
`scratch` to an existing directory outside the checkout. The script needs
Python 3.10 or later.

```sh
dune build src/Main.exe
python3 -B bench/checker_solvers.py "$scratch" > "$scratch/checker_solvers.csv"
```

At a revision with [`-build_profile`](#the-measured-build), leave out the first
command: the script builds the release compiler itself.

To try the script on a few programs, name them after the scratch directory:

```sh
python3 -B bench/checker_solvers.py "$scratch" liquid_bsearch capped_pair
```

The header of such a table counts its programs as `2 of 251`, and
`gen_numbers.py` refuses to read it as the full comparison.

Two workers each run one program at a time, first with `z3 -in` and then
with `cvc5 --incremental`. Both runs use the manifest flags, with `-auto`
replaced by the [winning settings](#the-benchmark-set), the default
resource limits and `-check_timeout 60000`. The driver keeps the two
`-check_log` transcripts under a fresh directory for each program. A
portfolio contributes its final answer.

A program fails if a compiler run exceeds 600 s, a solver fails, a session
is interrupted or the two streams of SMT commands differ. The comparison of
streams ignores solver options for time and resources and counts each
portfolio as one check. At `9bd893fe`, the first failure stops the script,
and the finished rows are lost. In the current checkout, the script still
runs the remaining programs. It reports every failed program on stderr,
exits with status 1 and prints no table, so the redirected
`checker_solvers.csv` is empty. The finished rows are in
`$scratch/INCOMPLETE-checker_solvers-*.csv`, whose header counts them as,
say, `249 of 251`. `gen_numbers.py` refuses that file too.

The `z3` and `cvc5` columns give the compiler outcome. Both accepted 238
programs and rejected 13 before a final answer. Four accepted programs
sent no queries. Two rejected programs checked earlier definitions,
issuing 2 queries in `erased_interval` and 18 in `liquid_gauss_harder`.

The remaining counts concern solver calls, including invariant checks
and retries. The two solvers returned the same answer on all 2,383 queries
(308 `sat`, 2,075 `unsat`). Only opposite definite answers count as
`disagree`. When the streams match, `z3_only` and `cvc5_only` count
queries the other solver timed out on or answered `unknown`. If both
failed to decide, the query counts under `neither`. For each of these
four columns, `exceptions` lists the one-based query number within the
program and both replies in Z3 / cvc5 order.

A one-sided decision can trigger an invariant retry in just one run.
If the streams diverge, the driver prints the first differing command
from each normalized stream to stderr and writes no table. It gives
both final answers to the last query in the common prefix, or reports
that no query matched. Command and query numbers start at one per program.
Only a matched query with one definite answer and one timeout or
`unknown` warrants `z3_only` or `cvc5_only`.
An expired cvc5 diagnosis deadline also interrupts the session.
The zeros in all four columns here therefore cover both complete streams.

## Mutation study with the checker on

Build the probe with `dune build`. The script builds the
[release compiler](#the-measured-build) itself, except at the two revisions
below, where `dune build` makes both. From the repository root, use
OCaml 5.5.1, Z3 5.4.1 and GNU `timeout`. Choose an empty scratch directory for
the CSVs and set `scratch` to its absolute path. The run executes code from
the trusted examples. Use revision `b49d8bb8` for the [primary
run](results/mutation/results.csv) and `ae97bf4a` for the [annotation
replay](results/mutation/annotated.csv). Rebuild at each revision.
Both runs used the same compiler binary. The study revisions matter even
for `--plan`. The live examples `equal1_wrong` and `equal_assert` have
since lost their `Zero : Int` declarations, and the current parser
rejects the old declarations. Neither fixture had an eligible edit.
Use a checkout with the study revisions in its Git history.

```sh
python3 -B bench/mutation_study.py --plan > "$scratch/plan.csv"
cmp "$scratch/plan.csv" bench/results/mutation/plan.csv
python3 -B bench/mutation_study.py --run > "$scratch/results.csv"
# At ae97bf4a, replay the compile failures in the committed primary run.
python3 -B bench/mutation_study.py --retry-exports > "$scratch/annotated.csv"
```

The [plan](results/mutation/plan.csv) covers the 250 programs evaluated at
`33ce3607`, before the unannotated binomial heap merge joined the manifest.
An `original` row gives the flags, source hash, number of explicit tests
and candidate counts for an acceptance in that run. Each row below it
up to the next program replaces the half-open byte range `[start,end)`
of that original by `replacement`. An `excluded` row records a program
that run did not accept.

GuardProbe reads parsed definitions and constructor declarations. A guard
edit adds one to the left side of a single numeric comparison in `if`,
`eif` or `when`. A literal edit adds one to an integer in executable code,
including a guard operand or a coefficient. At the largest OCaml integer
it subtracts one. An edit to a constructor replaces one explicit premise
by `0 = 0` or changes one integer in its result indices by the literal
rule. The parser turns result indices into constraints. The edits leave
tests, static assertion predicates, schemes and external declarations intact.

For each program take the first two available edits in each of the three
families, ranked by SHA-256 of the compact ASCII JSON array
`["mutation-v1",program,edit,start,end,replacement]` with Python's default
Unicode escaping. Break ties by the last four fields in order. The constructor
family pools `premise` and `index`. Each edit stands alone. A refusal or
timeout uses up its place in the sample. GuardProbe parses every selected
edit before inference. A malformed edit invalidates the plan.

A compiler error on a mutant before the checker summary gets its own
`tool_error` row. It uses up the draw and supplies no verdict on the
program. A tool error on an original or an error after the checker
summary stops the study. The driver cancels queued jobs on a stop and
waits for the active jobs to finish.

`--run` regenerates the plan and checks it byte for byte. It checks all
originals first and stops on a new acceptance outside the sample. Two
workers run independent jobs, each in a fresh directory. The compiler gets
the fixture flags, `-check_timeout 60000` and `-keep_assert_false` so a
reachable assertion cannot silently fall through to a later arm.
`-time` supplies evidence that the checker ran. With `-no_verif` the
driver can count acceptance before it invokes `ocamlc` to compile and link
the export. Running the executable evaluates the top-level bindings and
the original tests. Each compiler run gets 180 s, with a 600 s outer
bound. Compilation, linking and execution each get 30 s.

Only a complete run with exit zero supplies results. Discard partial
output before restarting. A blank stage was never reached. A runtime
`ok` with zero explicit tests means that initialization completed.
An uncaught `Assert_failure` counts even if a Boolean test simply returned
false. The type checker checks the type of the test, not its truth.
Review failures against the source, the original run and the contracts
of the external implementations. Static assertions erased on export
cannot fail directly in this experiment.

### What ran

The checker accepted 401 of the 614 mutants. Search refused 192, the
checker refuted 6 and 15 timed out. No compiler error interrupted a
mutant. One of the 237 original acceptances, `guard_kills_sibling_arm`,
failed inference with `-keep_assert_false`. Removing that flag restored
acceptance. In `SearchWiring.ml` the flag also delays sorting negative
constraints by one iteration. We retained every planned edit.

The primary run executed 318 mutants. Four accepted mutants of
`local_guard_helper` and `opaque_guard` failed OCaml compilation, as did
their originals. After seeing those errors we replayed all failed
compilations with `-full_annot`. All four mutants and nine originals then
compiled and ran. The replay leaves the primary verdicts intact.
The remaining 79 accepted mutants had no explicit tests and lacked
implementations of external functions at link time.

The [original evaluation](https://github.com/lukstafi/invargent/blob/1fff7276/bench/results/results.csv)
gives the tier of each accepted program in the plan. Of the 55 programs
with no eligible edit, 44 were in the GADT tier. Of the 79 accepted
mutants that failed to link, 66 came from DSolve.

| Tier | Originals | No eligible edit | Mutants | Accepted | Failed to link |
|---|---:|---:|---:|---:|---:|
| DSolve | 68 | 1 | 250 | 213 | 66 |
| GADT | 60 | 44 | 45 | 26 | 1 |
| Sprint | 109 | 10 | 319 | 162 | 12 |
| Total | 237 | 55 | 614 | 401 | 79 |

The 182 originals with eligible edits can appear in several families.
Each mutant belongs to one family.

| Edit family | Eligible originals | Mutants | Accepted | Failed to link |
|---|---:|---:|---:|---:|
| Guard | 107 | 176 | 139 | 29 |
| Literal | 147 | 275 | 181 | 44 |
| Constructor | 88 | 163 | 81 | 6 |

To reproduce both tables from the archived cohort, extract that evaluation
and run `--report`:

```sh
git show 1fff7276:bench/results/results.csv > "$scratch/evaluation.csv"
python3 -B bench/mutation_study.py --report \
  --evaluation "$scratch/evaluation.csv" \
  --mutation-dir bench/results/mutation
```

`--report` checks that the evaluation table and `plan.csv` agree on every
program's presence, acceptance, flags and source hash, and that `results.csv`
and `annotated.csv` match `plan.csv` and share one compiler binary. Every
accepted mutant must run or fail to link in its last table, as in the paper's
counts. A retry that ended before the link step finished stops the report,
whether it timed out, was refused or failed to compile again. The report
accepts a program that started and then timed out or crashed, but
`gen_numbers.py` refuses it. `--report` exits nonzero with no output when it refuses the files.

Of the 322 executions, 72 ran explicit tests. No assertion failed.
Three edits of `only_guarded_arm` reproduced the original's match failure
on `Pick 0`. See the [guard](https://github.com/lukstafi/invargent/issues/837),
[literal](https://github.com/lukstafi/invargent/issues/838) and
[premise](https://github.com/lukstafi/invargent/issues/839) reproducers.

## Faults in the search

[The fault catalogue](search_faults/manifest.tsv) holds twelve single-site
unified patches against the search (`bench/search_faults/*.patch`), covering
Review 41's denominator clearing in `src/NumQuery.ml`, the four historical
checker-found repairs, and seven deletions in numeric abduction, disjunction
elimination and pruning. No patch touches `src/Checker.ml`, `src/Smt.ml` or
`src/SmtDecls.ml`.

The patches follow the current sources. When a change stops one from applying,
the test suite names it. Port it with that change: rewrite the patch so that it
injects the same fault, and update its `patch_sha256` in the catalogue. The
suite checks that each patch applies, not that the patched compiler builds, so
commit the port and rehearse the study, with an absent destination outside the
checkout:

```sh
python3 -B bench/regenerate.py run --subset --search-faults "$scratch/rehearsal"
```

The published counts are unaffected, because
`results/search_faults/manifest.tsv` keeps the catalogue they were measured
with. To replay the published study, check out the revision its headers name,
which holds its patches and fixtures. That revision can predate the ablation
table published with the counts. Copy the published table to a scratch directory and pass it to the recheck as
`--ablation-csv`. (`f5916c7c` lacks the option, but already holds the table.)
The script at that revision does not build the two executables it runs, so build
them there first. The current script builds them itself.

```sh
dune build --root "$PWD" --build-dir "$PWD/_build" src/FaultProbe.exe src/Main.exe
```

`bench/search_faults.py` drives the study using `src/FaultProbe.ml`, which
runs inference without checker-guided `Proposer` backtracking, writes the
unchecked interface and OCaml export (setting `OCaml.drop_assert_false := false`
after inference so `assert false` arms remain executable without altering
`SearchWiring.sort_negatives_after`), and checks that exact in-memory
annotation directly with `Checker.check_program`. On every changed proposal,
the runner also invokes the patched `Main.exe` with checking enabled to record
whether `Proposer` backtracking recovers a checked-valid alternative.

```sh
python3 -B bench/search_faults.py --ablation-other-type --out "$scratch/ablation_other_type.csv"
python3 -B bench/search_faults.py --baseline --jobs 4 --out "$scratch/baseline.csv"
python3 -B bench/search_faults.py --faults all --baseline-csv "$scratch/baseline.csv" --jobs 4 --out "$scratch/results.csv"
python3 -B bench/search_faults.py --retry-exports --results-csv "$scratch/results.csv" --baseline-csv "$scratch/baseline.csv" --out "$scratch/annotated.csv"
```

For the paper's tables, [`bench/regenerate.py run --search-faults`](#regenerating-the-evaluation-on-two-hosts)
runs these steps against the ablation table of the same run.

`doc/icfp27/gen_numbers.py` counts the committed CSVs of
`bench/results/search_faults/`, whose headers name the study commit and the
SHA-256 of the catalogue. It writes
the results as `\SearchFaultsTable` in [`tables.tex`](../doc/icfp27/tables.tex):
for the ablation's `other type` cells and for each fault over the whole
manifest, the table gives the changed proposals, how many of them the checker
refused and accepted, how many accepted exports ran, their assertion failures,
and the intact acceptances lost. The `\NSearchFault...` macros in
[`numbers.tex`](../doc/icfp27/numbers.tex) break these totals down.

## Guard holes

`python3 -B bench/guard_holes.py` prints a tab-separated row for each original program and each eligible guard, then the totals. Pass fixture names to select programs, or `--slice K/N` to run one part of the manifest. The driver uses two workers by default (`--jobs`). Each compiler process has a 600 s limit. Each checker query gets the evaluation limit of 60 s.

An original program qualifies when inference and `Checker.check_program` both accept it under its manifest flags, with `-auto` replaced by the [winning settings](#the-benchmark-set). `GuardProbe` calls the inference and the checker without the compiler's driver, so it refuses an option that only the driver reads, such as `-no_check` or `-horn`. It also refuses one that prints to standard output. `honoured` in `src/GuardProbe.ml` lists the options it takes. Each numeric `if`, `eif` or `when` in a definition or test counts once. A conjunction occupies one source range. The parser copies operands to express the complement of a comparison, so the driver visits only the original operands. It skips Boolean conditions.

Each site row gives the fixture name (`program`), the start and exclusive end byte offsets in the original source (`start`, `end`), the guard `kind`, its `outcome`, the proposed replacement text (`edit`), and `unavailable_reason`. An original-program row has `kind` set to `baseline`, the original verdict in `outcome`, and empty offsets, edit, and reason.

The driver replaces one guard at a time with `?`. It splices the report's single-comparison edit at the reported byte offsets and checks the whole program again. Acceptance means the edited program typechecks. A report that offers an edit and also says that no guard is needed gets the verdict on its edit. An unwritten scheme may change, and the edit may change what the program computes.

An index-only report gives a condition without a source edit. A failed `else` check has its own row outcome. An undecided guard, `else` check or edited program counts as undecided, as does a process timeout at a site. The totals list unreached holes, unsolved definitions and unavailable reports separately. A solver startup or communication error stops the run.

An `unavailable` site's `unavailable_reason` column carries the hole report's explanation as a JSON string. The field is empty on other rows. The `# unavailable reasons` line counts sites by exact explanation.

`--charges` also prints what it cost to test each report. Before the compiler offers an edit, or says that no guard is needed, it infers the definition again to confirm that. Each site with such tests gets a line after the rows, which lists the numeric charges of each test and their limit. A charge is mostly an inequality that a projection derives, the unit of `-num_search_rows`:

```
# charges binomial_heap [1760,1766) when accepted edit: 6796/none
# charges binomial_heap [1860,1866) when undecided: 41455/100000
```

The test of an edit has the limit `none`, and so has the test of a guard that a branch proposes for an undecided report. The word `edit` marks a site whose report offers one. The totals add up the tests under each limit. A test that a timeout cut short prints no charges. The rows keep their form, so `--charges` works together with `--baseline`, and `--record` and `--compare` read the saved run.

Save two runs as TSV and pass them to `python3 -B bench/guard_holes.py --compare base.tsv head.tsv`. The comparison pairs rows by program and byte offsets, using empty offsets for baseline rows. It reports changes in baseline verdicts, edit text and site outcomes, as well as rows unique to either report. Exit 0 means agreement, exit 1 means a difference, and exit 2 means invalid input such as a duplicate key or conflicting guard kinds.

For fresh captures, add `--strict` before `--compare`. The reports come directly after `--compare`:

```bash
python3 -B bench/guard_holes.py --strict --compare base.tsv head.tsv
```

If either report lacks the driver's final `# eligible=…` line with all five counts and a terminating newline, the comparison exits 2. The line shows that the driver reached the end of its selection. The comparison does not verify the selection or recount the rows. Omit `--strict` to compare archived excerpts. Both modes reject a recorded nonzero exit.

`--slice K/N` takes every N-th program from the K-th, in the order of their names, so the N slices cover the manifest without overlap. Each run first builds the probe, and dune refuses a second build in a checkout while one is running, so start two slices there a few seconds apart. To compare runs saved in parts, list the base's parts after `--compare` and the head's after `--head`:

```bash
python3 -B bench/guard_holes.py --strict --compare base-1.tsv base-2.tsv --head head-1.tsv head-2.tsv
```

The two sides may be split differently, and either may be a single report. Two parts of one side that share a program are invalid input. A part missing from one side shows as rows unique to the other, but the comparison cannot notice a part missing from both.

### The committed baseline

`results/guard_holes.tsv` holds the expected row of every original program and guard. Compare this checkout with it, from the repository root:

```bash
python3 -B bench/guard_holes.py --baseline > /path/to/scratch/run.tsv
```

The command builds `GuardProbe`, runs the whole manifest and lists the differences after the totals. Exit 0 means that every row agrees, exit 1 that some row moved, and exit 2 that the run or its input failed. Unlike `--compare`, it also reports a changed `unavailable_reason`. Fixture names restrict both sides to those programs. `--slice` restricts them to its programs too, but also reports the rows of programs that have left the manifest, as a whole run does.

When the moves are intended, record them from the saved run, without running the compiler again:

```bash
python3 -B bench/guard_holes.py --record /path/to/scratch/run.tsv
```

The command replaces the rows of the programs the run covered, drops programs that have left the manifest and regenerates the totals below. A change that adds a fixture to `programs.tsv` or edits one's source records it the same way, from a run on that fixture's name. Record a run split into slices one report at a time.

The lines at the head of the baseline name the revision, z3 version and machine that first captured the whole corpus. `--record` leaves them alone; `git blame` gives the commit that recorded a later row. To start afresh, delete the file and record a run of the whole manifest on a committed revision.

Branches that record different programs usually merge line by line in the baseline. Their totals conflict on purpose, since two counts merged as text can both be wrong. Resolve the baseline first, keep either side of the README's totals, and regenerate them:

```bash
python3 -B bench/guard_holes.py --readme
```

`bench/test_guard_holes.py`, which `dune test` runs, fails when the totals and the baseline disagree, or when the baseline and the manifest name different programs. It does not notice an edited fixture or a compiler change that moves a row; only a run does. It takes its binary as `--probe-bin` and hands every other argument to unittest, so `python3 -B bench/test_guard_holes.py --probe-bin _build/default/src/GuardProbe.exe GuardHoles.test_source_ranges` runs just that test. `bench/test_mutation_study.py` reads `--probe-bin` and `--main-bin` the same way.

### Totals

The tables count raw outcomes. A `timeout` therefore has a row of its own here, while the driver's `# eligible` line adds it to `undecided`.

<!-- guard-hole totals: generated by guard_holes.py --readme -->

These totals count the rows of [the baseline](results/guard_holes.tsv) (SHA-256 `4eb7cc9de824a7a8…`).

Original programs: 251, of which 238 `accepted`, 12 `inference_failed`, 1 `untranslated`.

| Sites | `if` | `eif` | `when` | Total |
|---|---:|---:|---:|---:|
| Eligible | 170 | 57 | 67 | 294 |
| Edits offered | 4 | 4 | 8 | 16 |
| `accepted` | 4 | 4 | 8 | 16 |
| `else_failed` | 8 | 2 | 0 | 10 |
| `index_only` | 66 | 5 | 3 | 74 |
| `no_guard_needed` | 5 | 0 | 10 | 15 |
| `unavailable` | 19 | 2 | 1 | 22 |
| `undecided` | 68 | 8 | 41 | 117 |
| `unsolved` | 0 | 36 | 4 | 40 |

| Explanation of an `unavailable` site | `if` | `eif` | `when` | Total |
|---|---:|---:|---:|---:|
| `hole requirement depends on a later use of its result` | 0 | 2 | 0 | 2 |
| `hole requirement depends on a use of a recursive call's result` | 3 | 0 | 1 | 4 |
| `hole requirement depends on an invoked local closure` | 15 | 0 | 0 | 15 |
| `hole requirement depends on an unresolved branch` | 1 | 0 | 0 | 1 |

<!-- end of guard-hole totals -->

An accepted edit need not restore the original guard. In `avl_tree_merge3_annotated`, the checker accepted `ht1 <= ht2' + 2` in place of `ht1 <= ht2'+2 && ht2' <= ht1+2`.

## Constraint shapes (FSCD E1)

To reproduce the published results, run these commands in a checkout of extractor revision `727dad90`. Its compiler accepts the pinned fixtures. The current compiler rejects the old `Zero : Int` declarations in `equal1_wrong` and `equal_assert`. The artifact check reads those two sources from [the pinned copies](examples_0014e1ea/).

```bash
dune build src/Main.exe src/ShapeProbe.exe
python3 bench/constraint_shapes.py --parity --jobs 2 --timeout 180 --check-timeout 60000
```

`bench/constraint_shapes.py` runs `ShapeProbe.exe` (with optional `Main.exe` parity checks) across the 250 programs in [the manifest at `0014e1ea`](programs_0014e1ea.tsv) under `-no_verif -no_ml -check_timeout 60000` and each row's manifest flags. It measures constructor index-term depth and cross-index variable sharing from `Infer.program_declarations`, observes each definition's first ordinary solver attempt between `Infer.normalize_with_arms` and `Infer.simplify`, reconciles the manifest against the 244-file `decaa1eb` snapshot from Git, and writes the committed tables and E2 one-implication JSONL export to [`results/constraint_shapes/`](results/constraint_shapes/README.md). `bench/test_constraint_shapes.py` checks hand calculations, fail-closed negative controls, compiler parity, and artifact consistency under `dune test`. It takes the two binaries as `--probe-bin` and `--main-bin`, and hands every other argument to unittest, so `python3 -B bench/test_constraint_shapes.py --probe-bin _build/default/src/ShapeProbe.exe HandCalculationTests.test_pointwise_refine_hand_calculation NegativeControlsTests.test_connected_component_does_not_split_joined_degree_one_var` runs just those two tests.

New runs write the same provenance to `provenance.json` and `summary.json`. Run the recorded shell command from the extractor root. The script builds only default executables, and the command preserves supplied paths, the selected rows, pin checks, limits and parallelism. SHA-256 identifies the extractor script and each executable used. A binary's `checkout_rev` names its enclosing checkout at extraction time, or is null for a standalone copy. The path alone cannot tell us which revision built the executable. Keep the inputs stable for the run.

The published E1 files predate the executable digests. E2 still reads them. To reproduce those outcomes, follow the archived README at extractor revision `727dad90`, whose compiler accepts the two original equality fixtures.

## Certificate search (FSCD E2)

New E1 exports use schema 2. Each row lists its `omitted_stubs`, including
the original branch index, predicate ID, argument kind and variable ID.
E2 checks each variable's existential binder in the full prefix and its
absence from the projected variables. E1 computes `fresh_outside_stubs`
over all non-stub branches of the parent, even for a component.
For each qualified anchor, E2 requires the stub predicate to match the
premise predicate. An excluded component can omit that premise.

E2 pins both the published schema 1 JSONL and its schema 2 regeneration.
To replay the 18 saved witnesses against a fresh export without a second
compiler run, pass the directory written by E1 with `--out-dir` to
`python3 -B bench/certificate_search.py --e1-dir DIR --replay-only`.
Schema 2 always checks the summaries. `--allow-unpinned` relaxes the digest
check only for schema 2. It still checks consistency within each record.

The published schema 1 rows give only the stub count. E2 reports them as
unchecked unless `--verify-stubs` regenerates the qualified anchors with
`ShapeProbe.exe`. To reproduce that check and the Lean replay, run

```bash
cd lean && lake build && cd ..
python3 bench/certificate_search.py --verify-stubs --lean-replay --instance-timeout 30
```

`bench/certificate_search.py` consumes E1's pinned 189-record export (`results/constraint_shapes/e2_one_implication.jsonl`), reconciles it against the same [pinned manifest](programs_0014e1ea.tsv) and E1's `programs.csv` / `summary.json`, verifies omitted instantiation stubs via `ShapeProbe.exe`, proposes certificates by unify-and-ground, validates every witness against the original equations, and replays Lean's `JCA.Decision.Syntax.Problem.solve` together with `JCA.DAG.check` (on the 12 one-implication rows) and `JCA.DAG.Family.verify` (on the 6 pure type-only two-row single-case matches). Committed results, controls, and provenance live in [`results/certificate_search/`](results/certificate_search/README.md). `bench/test_certificate_search.py` runs artifact reconciliation, stub verification, original-equation validation, and negative controls under `dune test` without requiring Lean; from the source tree on a host with Lean 4.19, `E2_LEAN_REPLAY=1 python3 -B bench/test_certificate_search.py --probe-bin _build/default/src/ShapeProbe.exe` runs live Lean replay as well.

## What the CHC solvers are asked

`invargent -horn` writes the problem InvarGenT solves, as constrained Horn clauses in SMT-LIB 2. It starts from the answer the checker of #16 has accepted.

- **The type shapes are given.** They are InvarGenT's answer, including which index positions share a variable. A Liquid-types tool also starts from a shape, the Hindley–Milner type, so this is the same split of work.
- **The numeric constraints are unknown.** Each inferred precondition and each constraint of an existential type becomes an uninterpreted predicate over the indices of its type. An index position that holds a term, such as `Num (n + 1)`, gets a fresh variable, so the predicate also has to say what the term was. A nested definition's predicate ranges over the indices of the definitions around it, whether or not InvarGenT's answer mentions them.
- **The parameters of an existential type** are the variables they mention: `∃j[4 i + 1 ≤ j]. Num j` becomes a predicate over `j` and `i`. A fresh variable for `4 i + 1` would be undetermined at every call.
- **The package of a local `let … in`** can take its parameters from the enclosing scheme and from the payloads of earlier openings. The export uses the search's witnesses, which identify earlier openings by their patterns and indices by their paths in the payload types. If a witness is absent, or abstraction changes the package's parameters or drops a variable the witness needs, the parameters stay existential.
- **Datatype invariants** are derived by the checker's solver from the original constructor guards. As in the checker, they supply premises for arguments received at a scheme's type and for the variables bound by matching those arguments. The export derives these bounds even with `-no_check` and uses the same bounds for `-horn_int`.
- **A type scheme the source gives** stays as written. Inference marks each definition and existential type with whether the source wrote it, so a later definition that reuses a name is abstracted on its own.
- **A toplevel pattern binding** (`let f, g = …`) publishes a scheme for each variable. Each gets a predicate and, when no later item uses it, an entry; the binding's own scheme gets a predicate too.
- **Index sorts.** The default export declares integer indices as `Int` and rational indices as `Real`. One-point elimination keeps an equation such as `2 k = n` when solving it would lose the requirement that an integer witness exists.
- **The integer reading** (`-horn_int`) is for solvers without reliable rational arithmetic. It treats rational indices as integers and clears denominators in linear atoms. Restricting a universal clause to integers weakens it. An existential head can be harder to prove because it needs an integer witness.
- **Where the search starts.** A CHC solver finds some solution, not the weakest one, and a predicate that occurs only in premises can be false. So each definition that no later definition uses starts from the precondition InvarGenT inferred for it (`-horn_entry inferred`). The solver has to find the other predicates, so that these definitions are safe on all of that domain. `-horn_entry any` asks for safety on every input instead, and `-horn_entry none` leaves only the tests.

The export reuses the checker's generator and its one-point elimination. It leaves out the checker's requirement that each scheme have some instance (`∃vs. P(vs)` over an unknown predicate), as it does wherever that requirement shows up; the entries are what keep a predicate from being vacuously false. It then substitutes the equations of a premise at every level, and chooses a type witness when only one is possible. Both steps preserve equivalence. An obligation still left with an existential around a predicate is an **existential head**. Ordinary CHC solvers do not accept one, so these programs get "not CHC" in the solver columns. CoAR's PCSat reads the same SMT-LIB with `exists` in a head. It is not run here yet, and it prints no model to check.

Two checks guard the export:

- **InvarGenT's answer solves the clauses** (`invargent -horn_check_answer`). Each predicate is defined as the constraint it replaced, and the clauses are checked with the checker's solver. The pinned parameters of local packages are a choice of witness, and this check shows the choice asks no more than InvarGenT solved.
- **A solver's solution passes InvarGenT's check** (`invargent -horn_model`). The solver's `define-fun`s and the exported clauses go to a new solver process.

## Columns

A tool error during inference, a Horn export content check, a Horn answer check or a model check
ends evaluation with exit 1 before it writes any tables.

- `InvarGenT`: accepts, rejects, checker rejects (a tagged or legacy checker rejection), timeout, or killed (terminated by a signal).
- `checker_verdict`: accepted, refuted or undecided. The cell is blank when the run produces no checker verdict.
- In `results.csv`, `checker_time` gives the checker's wall time in seconds to three decimal places. The whole run (`infer_time`) includes that time.
- `auto_attempt`, `auto_settings`, `auto_failed_time`: in `results.csv`, for an accepted program run with `-auto`, the number of the winning attempt, the settings it added (`initial` for the first attempt), and the seconds the earlier attempts took. `infer_time` covers all the attempts, while `checker_time` and `obligations` describe the winning one. The cells are blank for other programs.
- `obligations` counts the obligations the checker generated. Both figures cover every candidate checked during the run, including those the search later discarded. They also include invariant retries and optional guard proofs. The compiler reports both fields with `-time` on checked successes. Other rows leave both blank.
- The `-time` summary also gives the solver query count and, in parentheses, how many of those queries retain a quantifier in the goal. Older compilers omit the parentheses. The `queries` and `quantified` columns in `results.csv` count Horn queries and quantified Horn bodies.
- `rejection_kind`: `value_restriction`, `parse_error` or `search_failure` for `rejects` rows, classified on the full compiler output before `detail` is truncated to 160 characters. The cell is blank for other outcomes.
- `detail`: for `checker rejects`, the checker headline; for `rejects`, the last non-empty diagnostic line before trailing hints (`Perhaps`, `To allow`, `To skip`), capped at 160 characters; for `killed`, `signal N`. Blank for other outcomes.
- `budget_hints`: in `results.csv`, `export_only.csv`, and `ablation.csv`, the `-…` budget parameters a non-checker rejecting run asked to raise, comma-separated in emission order (deduplicated). Blank for other outcomes or when no budget hint was printed.
- `expected type`: the signature matches the reference `.gadti.target` in printed tokens. For `liquid_simplex_step_3` and `non_pointwise_fd_comp_harder`, the reference is the `_annotated` sibling's target. Every other program uses its own target.
- `reference_target`: the basename of the `.gadti.target` read for the `expected_type` verdict in new `results.csv` rows. The cell is blank when evaluation reads no target, including for rejected runs and accepted runs with no target file.
- `reference_sha256` records the SHA-256 of the exact target bytes used for that verdict. The cell is blank when evaluation reads no target.
- `signature_sha256`: the SHA-256 of the run's completed `.gadti` after whitespace normalization, using the same hash as `--reached-only`. The cell is blank when there is no completed signature. The digest can be present on a rejected row if OCaml verification fails after signature export.
- `annotations`: type annotations on definitions in the source. The claim is none.
- `source_lines`, `existential_markers`, `assertion_hints`: nonblank lines, uses of `efunction`, `ematch` and `eif`, and uses of `assert num` and `assert type` in the evaluated source. The keyword counts skip comments and strings.
- `definitions`, `existential_signature`: the number of top-level `val` bindings and whether any of those signatures contains an existential type (1 or 0). The cells come from the run's `.gadti` and are blank if it produced none.
- `predicates`, `existential heads`: from the header of the exported file.
- `answer solves clauses`: the result of `-horn_check_answer` on the default export. `answer solves clauses (Int)` gives the result on the integer reading (`answer_solves_int` in the CSV). The CSV's `answer_solves_time` and `answer_solves_int_time` give the elapsed seconds for these runs.
- `spacer`, `spacer_int`, `eldarica`, `golem`: Spacer on the default export, then Spacer, Eldarica and Golem on the integer reading.
- per solver: `sat` (solved), `unsat`, `unknown`, `timeout`, `not CHC`, `nothing to infer` (the source gives every numeric constraint), or `no numeric constraint`. Then the solver's time, and whether its solution passes InvarGenT's check.

`bench/evaluate.py` decodes tool output as UTF-8 regardless of the locale,
escaping non-UTF-8 bytes as `\xNN`, and writes UTF-8 files.
Run `python3 -m doctest bench/evaluate.py` to check the verdict reader,
decoder and metric scanner.

## Checking generated CSV diffs

Run `git -c core.whitespace=cr-at-eol diff --check -- 'bench/results/*.csv'` to check generated CSV diffs. The setting recognizes CRLF record endings and leaves the recorded file digests intact.

## Comparing benchmark runs

```bash
python3 -B bench/compare.py bench/results/pre_witness.csv bench/results/results.csv
```

The comparison pairs rows by `program` and, where present, by the recorded `variant` or ablation `strategy`. A named variant has its own row key. The report shows unpaired rows and columns unique to each file, then compares the shared columns. It marks differences in recorded limits, search mode and ablation mode, and flags pairs whose `fixture_sha256`, normalized `flags` or ablation-wide flags differ or are unavailable. For ablation's `all` variant, it also compares the recorded set of disabled strategies. Changed verdicts and other non-timing fields show both values. If the schemas, row keys and recorded non-timing inputs and values agree, the report says whether only timings changed. By default a completed comparison exits 0 even when it finds differences. Pass `--fail-on-diff` to exit 1 when any non-timing field, recorded or unavailable input (`input unknown`), row membership, column schema or compared metadata differs; runs whose recorded inputs and non-timing fields agree (including timing-only runs) still exit 0. Malformed CSV and ambiguous keys cause an error (exit 2).

`signature_sha256` lets the comparison report different inferred types even when both rows miss their target. Where both CSVs record `reference_target` or `reference_sha256`, the comparison reports a changed basename or digest as an input change, even when `expected_type` agrees. A column present in only one CSV appears in that file's unique column list.

For two `ablation.csv` tables, `--ablation` makes the diff strategy-aware:

```bash
python3 -B bench/compare.py --ablation --ignore-strategies cycle_written,hidden_witness_bounds \
  old/ablation.csv new/ablation.csv
```

In `--ablation` mode, changes in the `# strategies:` header appear once as strategies added and removed instead of on every `all` row. Each `none` row's `reached:` cell is compared as a set, reporting strategies gained and lost without flagging reach-order changes (`reached: unknown` and non-`reached:` cells stay raw strings). Passing `--ignore-strategies a,b` (repeatable; `none` and `all` cannot be set aside) drops those strategies' rows from both sides, reports the dropped row count once, warns on any name absent from both tables, and removes the named strategies from both `# strategies:` sets and every `none` row's `reached:` list before comparing. Verdict changes on remaining rows (`outcome`, `baseline`, `first_outcome`) continue to be reported as before. Without `--ablation`, the output is unchanged.

To compare the strategies reached by default across `ablation.csv` and `reached.csv`, see the [`--reached-sets` example](#default-run-reached-counts---reached-only).

## Corpus tally

```bash
python3 -B bench/parity_tally.py --out /path/to/scratch/parity.csv
```

`bench/parity_tally.py` runs each fixture through the CLI (`-no_verif -no_ml`) under the fixture's flags and per-run timeout (`--infer-timeout`, default 180 s). To see the listing it uses, pass the fixture registry first and the benchmark manifest second.

```bash
dune exec src/CheckProgramFlags.exe -- --list src/FixtureRegistry.ml bench/programs.tsv
```

The registry supplies suite status, `expected_rejections` and `must_decide`. The listing gives the winning settings in place of `-auto`. The manifest supplies benchmark membership. The exporter refuses malformed registry entries, flag mismatches and unknown manifest tags. Inline tests and fixture source bodies are outside the listing.

`--scope` selects the fixture set. `all` (default) takes the union of the registry and manifest. `suite` selects active registry fixtures, and `manifest` selects manifest entries. `examples` selects every `examples/*.gadt` file and supplies default empty flags for unlisted examples. Positional names narrow the chosen scope. Most fixtures receive `--check-timeout MS` (default 60000 ms). Fixtures in `must_decide` receive `-check_timeout 0`, matching the suite.

The CSV header records the registry path and `fixture_listing_sha256`, the SHA-256 of the full `--list` output before scope selection. An inline test edit leaves the listing digest unchanged. When carrying results forward, check the recorded revision, compiler digest, limits, and each row's fixture and reference target digests as well. The listing digest covers the exported metadata.

Each fixture is classified by its own outcome (`accepts`, `rejects`, `timeout`, `killed`, `checker_refuted`, `checker_undecided`, or `checker_other`), with `error` reported as `tool_error`. For each accepted signature, the tally records both the normalized digest (`new_signature_sha256`) and the raw `.gadti` byte digest (`new_exact_signature_sha256`), and checks whether it matches `examples/<name>.gadti.target` under `evaluate.signature_tokens`. This is the same token comparison used for `results.csv`'s `expected_type`. It reads tokens as the lexer does, so layout, plain comments and alias spellings do not count; doc comments and strings do. Whenever a `.gadti.target` file is read for that verdict, the row also records its basename in `reference_target` and exact byte digest in `reference_sha256`. When the checker refutes a fixture listed in `expected_rejections`, the tally runs the compiler again with `-no_check` and records whether the unchecked signature matches the target, along with its normalized and exact byte digests in `new_unchecked_signature_sha256` and `new_unchecked_exact_signature_sha256` (leaving `new_signature_sha256` and `new_exact_signature_sha256` blank for the checked rejection). The `new_target_match` cell then reads `yes`, `no`, `no target`, or `no answer: <outcome>` when the unchecked run does not accept. A tool error in the unchecked run makes the row a `tool_error`, so the tally exits non-zero. The summary counts these matches separately from those of accepted signatures.

To compare every example's verdict and exact interface against the branch's merge base in one run:

```bash
python3 -B bench/parity_tally.py --compare-base "$(git merge-base HEAD origin/master)" \
  --scope examples --out /path/to/scratch
```

`--compare-base REV` extracts `REV` with `git archive` into a temporary directory, builds its `src/Main.exe` and `src/CheckProgramFlags.exe` there without touching the worktree's `_build/`, runs the selected scope on both `REV` and the worktree, writes `base.csv` and `head.csv` into `--out` (or a temporary directory when `--out` is omitted), and runs `bench/compare.py --fail-on-diff`. It exits non-zero, naming each changed or unpaired row, when any verdict, normalized or exact interface, unchecked interface, recorded input, row set, or compared metadata differs, or when either side hits a tool error. When a run times out on one side of a pair only, the tally runs both sides of that pair once more with four times `--infer-timeout` and compares the new rows. If a run times out again, the tally reports the pair as undecided. It exits 3 when undecided pairs are its only finding, and 1 when anything differs. The `# timeout_reruns:` and `# undecided:` lines of both CSVs name these pairs. For revisions before the registry extraction, the archived exporter reads `src/InvarGenTTest.ml` and the base header records that path. To compare a prebuilt baseline binary against the worktree compiler on the worktree's corpus without extracting a git revision, pass `--base-compiler /path/to/invargent` in place of `--compare-base`.

To divide a tally between workers, give each one `--slice K/N`. It runs every N-th fixture of the scope from the K-th, in the order of their names. This slice is unrelated to the test suite's `INVARGENT_TEST_SLICE`. The first worker runs:

```bash
python3 -B bench/parity_tally.py --compare-base "$(git merge-base HEAD origin/master)" \
  --scope examples --slice 1/2 --out /path/to/scratch/slice-1
```

The second passes `--slice 2/2` with a directory of its own. A comparison divides the names of both revisions together, so both halves of a pair run in one slice. The `# tally_slice:` line of each CSV records the slice, with the number and SHA-256 of the fixture names that all the slices hold together. `check-slices` checks from the CSVs alone that nothing is missing. Check each side separately:

```bash
python3 -B bench/parity_tally.py check-slices /path/to/scratch/slice-{1,2}/base.csv &&
  python3 -B bench/parity_tally.py check-slices /path/to/scratch/slice-{1,2}/head.csv
```

It exits 1 and names each missing or repeated slice, a lost or repeated row, and any difference in the revision, compiler digest, OCaml or z3 version, listing, scope, flags or limits. The slices therefore ran one compiler, and boxes that build different binaries cannot share a run. The check does not prove that this compiler was built from the recorded revision. `--no-build` can run an older one, and marks the revision as not verified, which the check accepts when every slice carries the mark. Nor does it read the outcomes, so each slice's comparison must also have exited 0.

To try one compiler option across the corpus, run the tally with and without it and compare the two CSVs:

```bash
python3 -B bench/parity_tally.py --scope manifest --out /path/to/scratch/plain.csv
python3 -B bench/parity_tally.py --scope manifest --add-flag -keep_assert_false \
  --out /path/to/scratch/keep.csv
python3 -B bench/compare.py /path/to/scratch/plain.csv /path/to/scratch/keep.csv
```

`compare.py` reports the changed `flags` cell of every row the option reached, along with any verdict or interface that moved.

`--add-flag FLAG` adds an option to every selected fixture's flags. Quote an option together with its value: `--add-flag '-iterations_timeout 24'`. `--drop-flag NAME` removes an option and its value, whatever the value is. Both are repeatable. Drops apply before adds, so giving both replaces a value: `--drop-flag -num_abduction_timeout --add-flag '-num_abduction_timeout 60'`. With `--compare-base` or `--base-compiler`, the overrides apply to both sides. Fixtures in `must_decide` keep `-check_timeout 0`. The CSV header records the overrides as `drop_flags` and `add_flags`, and each row's `flags` cell holds the flags that ran.

Dropping an option leaves the fixtures without it alone, and adding one leaves alone the fixtures that already have it with the same value. In the cases below, the tally refuses before it runs a fixture.

- `--drop-flag` names an option that no selected fixture has.
- `--add-flag` gives an option that some fixture has with another value. The message names the fixtures.
- A compiler under test rejects the added option or its value. An option that only the new compiler knows cannot be added to a comparison with the old one. Compare two single runs instead.
- The added option is one the tally sets itself, such as `-check_timeout` or `-no_check`, one that replaces the solver the header records (`-check_solver`), or one that changes what the compiler reads or reports, such as `-verify` or `-horn`.
- Suite pass counts are given too. The suite ran without the overrides, so use `--cli-pass-counts` alone.

The CSV keeps the historical parity schema with `# search: new` and empty `old_*` columns so `bench/compare.py` can pair new tallies against both current runs and the archived `bench/results/parity.csv`. When `compare.py` reads two tables with different recorded search modes (`both`, `old`, `new`), it reports the mode change once and compares fixture inputs, mode-independent columns, and any search both runs performed, skipping `outcome` and unselected search columns.

Passing `--out PATH` writes one row per fixture keyed by `program` with `flags`, `fixture_sha256`, `# search:`, and `# limits:` provenance so two runs can be diffed directly with `bench/compare.py`. Build, listing, input, CLI option, solver infrastructure, or missing-`.gadti` errors exit non-zero.

To collect suite pass counts, set `INVARGENT_PASS_COUNTS` to a fresh absolute path in a writable scratch directory. Start from a clean revision of the build files, compiler, tests, manifest and fixtures. The suite checks that the sibling CLI matches the digest embedded at build time. It creates the file exclusively before the workers start. The first line records the revision, SHA-256 digests of `Tests.exe` and its sibling `Main.exe`, the checker timeout, the effective slice and the suite arguments. Keep the checkout and executables fixed during the run.

The suite appends a record for each golden example or registered `bench/floor` fixture it infers, even if inference raises. A record names the search (`new`), the fixture, the suite case's label, the iteration budget that case set, and the count. The count is the maximum number of loop entries in one search attempt, including retries charged to the iteration budget.

Pass the count file to `parity_tally.py` with `--suite-pass-counts PATH` (repeatable). The CSV's `new_suite_max_pass_count` column takes the maximum over records for each example. The `_max_pass_case` and `_max_pass_budget` columns name the case that produced that maximum and the budget it ran under. When two cases reach the same maximum, the one with the smaller budget is kept. `new_suite_pass_headroom` subtracts executed loop entries from that case's initial budget. An entry at zero credit or an earned widening refill can make headroom negative. Skipped strengthening rounds spend budget without adding entries, so headroom does not measure remaining credit. An empty cell means the supplied files had no record for that example. Regenerate older TSVs. The tally refuses files without the `suite-v1` header, including three-field records that lack a case and budget. The `bench/floor` counts stay in the count files, since the CLI tally's fixture list comes from `examples/`.

Add `--cli-pass-counts` to cover examples without a suite record. The tally adds `-trace` to those examples' checked runs, keeping each row's flags and checker timeout. The optional CSV columns identify the evidence for each row.

| `new_pass_count_source` | `new_max_pass_count` |
| --- | --- |
| `suite` | The suite maximum, including a recorded zero. |
| `cli` | The largest `pass_count` on a `TRACE pass` line, even if a later definition failed. |
| `refused_before_search` | Blank. A parse or value-restriction error stopped the program before its first pass. |
| `unavailable` | Blank. The run timed out, was killed, had a tool error or lacked usable trace evidence. |

The summary counts each source. Only suite records fill `new_suite_*`. The unchecked rerun contributes no pass counts.

For a comparison, give each side its own count files. The tally checks each file against that side's source revision, exact CLI digest and `--check-timeout` before running either tally. Set `INVARGENT_CHECK_TIMEOUT_MS` to the same limit when collecting counts. Slices and case selections may differ. The test executable digest identifies the producer for inspection. With `--compare-base`, the base revision is the resolved commit and its CLI is the archive build. Both external compiler options use the worktree's corpus revision and the supplied binary's digest. If the archive rebuild has a different digest, omit the count files on both sides to compare CLI traces. To compare suite counts instead, run a separate tally in each original checkout with its own compiler and count file. Compare those CSVs with `bench/compare.py --fail-on-diff`.

With `--cli-pass-counts`, an omitted file set means the tally traces every selected example on that side. Both `--compare-base` and `--base-compiler` compare the sources and counts along with the other CSV fields.

```bash
python3 -B bench/parity_tally.py --scope all --cli-pass-counts \
  --compare-base "$(git merge-base HEAD origin/master)" \
  --base-suite-pass-counts /path/to/scratch/base.tsv \
  --suite-pass-counts /path/to/scratch/head.tsv --out /path/to/scratch/comparison
```

To compare the work of the search's linear programming on two compilers, add `--reducer-counts`. It runs every selected fixture with `-reducer_counts` (see the main `README.md`) and records the checked run's report in four columns, `new_reducer_regions`, `new_reducer_infeasible_stops`, `new_reducer_work` and `new_reducer_out_of_fuel`. The cells are empty for a run that was stopped before it could print. `compare.py` reports a changed count as it does any other cell. Both compilers must have the option, or the tally stops before it runs any fixture.

```bash
python3 -B bench/parity_tally.py --compare-base "$(git merge-base HEAD origin/master)" \
  --scope examples --reducer-counts --out /path/to/scratch
```

From the repository root with the build tools and z3 on `PATH`, collect counts for `broader_guard` and compare against the archived parity baseline:

```bash
scratch=$(mktemp -d) &&
  env -u INVARGENT_TEST_SLICE OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 \
    INVARGENT_PASS_COUNTS="$scratch/new.tsv" \
    dune exec src/Tests.exe -- -only-name 'InvarGenT:broader_guard:' &&
  python3 -B bench/parity_tally.py --scope manifest \
    --suite-pass-counts "$scratch/new.tsv" \
    --out "$scratch/parity.csv" broader_guard &&
  python3 -B bench/compare.py bench/results/parity.csv "$scratch/parity.csv"
```

Compare a fresh tally against `bench/results/parity.csv` to check for regressions against the archived baseline. A single-fixture run like `broader_guard` reports the remaining committed rows as unpaired. A full `--scope all` rerun covers the current union of suite and manifest fixtures, so it pairs the rows that the union shares with the archive. The CSV's `flags` column describes the tally's separate CLI run, so read the headroom from the `_pass_headroom` column.

From the repository root, list the `examples/*.gadt` files outside that union without running inference.

```bash
dune build src/CheckProgramFlags.exe && python3 -B - <<'PY'
from pathlib import Path
import sys

sys.path.insert(0, "bench")
from parity_tally import load_fixtures

covered = {row["program"] for row in load_fixtures()}
for path in sorted(Path("examples").glob("*.gadt")):
    if path.stem not in covered:
        print(path)
PY
```

To run inference on all examples, including those outside the union, use

```bash
python3 -B bench/parity_tally.py --scope examples --out /path/to/scratch/examples.csv
```

### Archived parity table (`0fbaf58c`)

[The corpus parity table](results/parity.csv) records both searches over all 285 fixtures at `0fbaf58c76774f5af755d8ae8abd9f60d001ca86` (after [PR #531](https://github.com/lukstafi/invargent/pull/531), [PR #533](https://github.com/lukstafi/invargent/pull/533), [PR #535](https://github.com/lukstafi/invargent/pull/535), and [PR #537](https://github.com/lukstafi/invargent/pull/537) ported the numeric sort into `invargent_search` and installed `Native_num_sort` in `-new_search`), run on `minix-amd-linux` under OCaml 5.5.1 and Z3 5.4.1 (`--scope all --search both --jobs 4 --infer-timeout 180 --check-timeout 60000`). Both searches agree with identical normalized signatures on 253 fixtures (`same_type`, with all three sorts in `-new_search` running native `invargent_search` modules) and disagree on zero accepted types (`different_type`) and zero rejections (`new_rejects` and `old_rejects` are both zero). Both refute all 14 listed expected rejections, with all 14 unchecked signatures matching their targets under both searches. Both reject 17 (`todo` and manifest-only) fixtures and time out on one (`binomial_heap_merge_unannotated`). Among accepted fixtures, both searches match `.gadti.target` on 250 fixtures, disagree with a target on zero, and have three accepted `todo` fixtures without a target.

Five-field pass counts came from both full OUnit suite runs at the same revision (`OUNIT_SHARDS=2`, `INVARGENT_CHECK_TIMEOUT_MS=60000`, unsliced). Both the default run and the `INVARGENT_SEARCH=new` run passed all 1,321 active cases of 1,332 (0 failures, 0 errors, 11 skipped). The delta from `11e4a602` is posted in [the #350 rerun comment](https://github.com/lukstafi/invargent/issues/350#issuecomment-7630809356). Every active example (263 rows) carries both searches' maximum pass count, producing case, budget, and headroom in the CSV. Across all 263 active examples and all nine `bench/floor/` fixtures in the suite count files, both searches reached identical `(count, budget, case)` triples (`pass_count_diffs=0`). Under both searches, `capped_pair` reached 22 of 24 (headroom 2), `crossing_caps` and `shared_result_allowance_2` entered 12 passes under budget 11 (headroom -1), and `double_rate_supplier` and `equal_assert` reached 11 of 11 (headroom 0).

### Suite failures at `18e1ab6`

[The suite classification](results/parity_suite_18e1ab6.csv) covers the 38
new-only failures reported in [PR #430](https://github.com/lukstafi/invargent/pull/430).
The old run passed 1,110 cases. The new run passed 1,072, with 21 assertion
failures and 17 errors. Both skipped 11. The evidence includes ten golden
examples and 28 other OUnit cases. The tested source is
`18e1ab666b53b5a8e4cf4911624dc480ab67c3a3`, whose tree is identical to
PR #430's tested head `7180e89dfc75bf7dd2d211c83a1fe320a7c2626d`.

The missing proposer replays account for all 38 cases. Twenty-one need
`export_precondition`, ten need `call_inputs`, two need `guardless_callers`,
and five need both caller strategies. The #244 cross-sort case needs the
`call_inputs` replay to reach candidate-limit recovery. The new search
reaches pass 1 and gives the expected term-abduction refusal before the test
can check the flags. [Proposer decision](https://github.com/lukstafi/invargent/issues/349#issuecomment-7551761824)

Each row identifies its evidence. A strategy-disable probe exercises the
named example or the failing input of a compound case. Rows marked
`Source and suite log` use the OUnit failure and the code that produced it.

To regenerate the table, run both searches from that source revision on the
same toolchain (OCaml 5.5.1 and Z3 5.4.1 for the recorded run on minix-amd-linux).
Set `scratch` to an existing absolute directory outside the checkout. Use the
full, unsliced suite and save the OUnit coordinator log immediately after
each run. Dune overwrites the log on the next run. Expect exit 0 for the old
run and exit 1 for the new run. Rerun either command if it stops before
OUnit writes its summary.

```bash
env -u INVARGENT_SEARCH -u INVARGENT_TEST_SLICE \
  OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 dune test --force
cp _build/default/src/oUnit-InvarGenT-*#00.log "$scratch/old.ounit.log"
env -u INVARGENT_TEST_SLICE INVARGENT_SEARCH=new \
  OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 dune test --force
cp _build/default/src/oUnit-InvarGenT-*#00.log "$scratch/new.ounit.log"
```

From a checkout containing this table and `classify-suite`, run the command
below with those two logs. The tally compares OUnit case paths and checks
that each old-pass/new-failure or old-pass/new-error pair has exactly one
reviewed annotation. New or missing failures require a fresh examination
of their evidence. The join verifies case coverage and result kinds.
Compare the failing assertions and exceptions with the evidence column
before reusing a classification. An unchanged result kind can come from a
different assertion. The case paths include the suite's indices at the
pinned revision.

```bash
python3 -B bench/parity_tally.py classify-suite \
  "$scratch/old.ounit.log" "$scratch/new.ounit.log" \
  bench/parity_suite_18e1ab6.tsv --out "$scratch/parity_suite_18e1ab6.csv" &&
  cmp "$scratch/parity_suite_18e1ab6.csv" bench/results/parity_suite_18e1ab6.csv
```

## Datatype invariants

[`results/invariant_retries.csv`](results/invariant_retries.csv) records how many definitions the checker retried with datatype invariants in each accepted program. A retry follows a failed first check and adds premises from a datatype invariant. Deriving a bound alone does not count. The paper counts each program with a retry once.

Run the replay from a checkout with the revision in `results.csv` available to Git, using the recorded OCaml and Z3 versions. On Linux, Z3 adds a build hash to its version line, which the replay ignores. The replay builds that revision under an existing scratch directory, checks the fixture and normalized signature hashes, and reads the retry lines from `-check_verbose`. A row with `-auto` runs under the `auto_settings` that `results.csv` records, so the count comes from one search. Each compiler process has a 600 s safety limit. The checker keeps the evaluation's 60 s limit per query.

```bash
python3 -B bench/invariant_replay.py "$scratch" > "$scratch/invariant_retries.csv"
```

After a successful replay, place the CSV beside `results.csv`. The paper leaves the count open if the replay is absent or its SHA-256 digest names a different results file. When updating the pinned revision in the script, check the retry line in `Checker.check_retrying` first.

## The pre-witness verdict baseline

[`results/pre_witness.csv`](results/pre_witness.csv) records 194 accepted, 6 refuted and 14 undecided programs from `facc6d2`. Six compiler failures and one compiler timeout supply no checker verdict. The comparison above displays the archived source and identifies which pairs use the same recorded fixture and options.

The `invargent` and `detail` columns preserve the outcomes and diagnostics recorded in the archived CSV. A successful run passed the checker. For checker rejections, the archive gives a verdict when the first line explicitly says the solver could not decide, that conclusions cannot hold together, or that an `assert false` branch is reachable. A line that gives only the number of failing obligations can describe refutations, undecided obligations, or both. The issues that recorded similar rejections refer to separate runs.

For those grouped rows, the replay builds the archived revision and prints the checker's existing `refuted` Boolean at the command-line exception handler. A matching headline confirms the number of failures. The recorded verdict comes from the replay's solver answers. The checker stops after reporting four failures, so a grouped verdict covers the failures it reports.

The input comes from the archived revision, with the row's original flags and the benchmark's `-no_verif -no_ml -horn <program>.smt2` options. The header identifies the archive and the replay's compiler and toolchain. Each row hashes the fixture bytes. In all three undecided replays, the checker reported that the solver ran out of its limit. That message covers both resource and wall-clock limits. The replay records no per-program times.

To reproduce the table, use a checkout with the archive commits available, OCaml 5.5.1, Dune, `num` and Z3 5.4.1. Pass a scratch directory to keep the replay build and diagnostics there. The script writes `pre_witness.csv` after reading the archive and attempting the grouped rows. A timed-out replay or a changed rejection headline leaves a reason in the row. A build failure, a version mismatch other than Z3's build hash, or a matching rejection without the instrumentation tag stops generation.

```bash
python3 -B bench/pre_witness.py --out /path/to/scratch
```

## Limits

The main InvarGenT run gets 180 s per program, the limit of the review drivers of #10. The exception is the floor-division step of `bench/regenerate.py`, which gives each run 600 s ([why](#halving-as-floor-division)). The evaluation passes `-check_timeout 60000` (60 s, matching CI's `INVARGENT_CHECK_TIMEOUT_MS`) to give z3's resource limit time to decide each query across machines. Each Horn answer or model check gets the inference limit plus 12 times the checker limit in seconds, or 900 s with the defaults. Four reported failures can each run three z3 tactics. When `--check-timeout 0` selects the resource limit alone, the answer and model check budget still uses 60 s for each of the 12 tactics. Each CHC solver gets 60 s. The reports, `results/toolchain.txt`, and the checker-running CSVs record the machine, the versions, and the applicable limits.

### Portability across machines

The search counts steps and the checker limits Z3 by resources (`-check_rlimit`) backed by `-check_timeout 60000`. The runs on `macbook-pro` (Apple M4 Pro, 14 cores, macOS arm64) and `minix-amd-linux` (AMD Ryzen AI Max+ 395, 32 cores, Ubuntu x86_64) both measured commit `3f70a1c6c5550113b561bb15df7126f96a259957` (#827). Both used four jobs, 180 s per program, 900 s per Horn answer or model check, 60 s per CHC solver, and serial ablation rechecks. Both used Z3 5.4.1, Eldarica 2.3 and Golem 0.9.0.

- All paired rows agree on every non-timing field. In [`results/cross_host.json`](results/cross_host.json), `paired_rows` counts them and `paired_by_table` divides them among the manifest, unconstrained-entry, floor-division and ablation tables. In [`numbers.tex`](../doc/icfp27/numbers.tex), `\NAllAccepted` counts the manifest rows with a checked answer, and `\NAblationRecordedNondefaultCells` counts the ablation rows other than default runs.
- The answer checks for `weighted_prefix_cycle` return `undecided` on both hosts. Under `-horn_entry any`, the check with declared index sorts stops at `node`. The integer reading also stops at `ray` (198.33 s on `macbook-pro`, 179.39 s on `minix-amd-linux`).
- All 12 ablation timeouts recur on serial recheck on both hosts. The two `liquid_bsearch_harder` cells that timed out in the parallel pass of #405 finish below the 180 s cap. Disabling `hidden_witness_bounds` rejects in 60.94 s on `macbook-pro` and 69.89 s on `minix-amd-linux`. Disabling all strategies rejects in 25.68 s and 28.78 s, respectively.
- In `cross_host.json`, `linux_over_mac` gives the time on `minix-amd-linux` divided by the time on `macbook-pro`, over the completed pairs that took at least 1 s on `macbook-pro`. Its `results` entry covers the manifest runs and its `floor_division` entry the floor-division runs. Each has the number of pairs and the median, least and greatest ratio. The universal variants of `liquid_bsearch2_harder2`, `liquid_bsearch2_harder3` and `liquid_bsearch2_harder4` timed out on both hosts. The same nine accepted manifest programs took more than 10 s on both hosts.

Outputs therefore split as follows:

- **Either box (`macbook-pro` or `minix-amd-linux`).** Verdict-only runs may use whichever box is free for InvarGenT verdicts, checker verdicts, inferred types, Horn export counts, CHC solver verdicts and model checks, and ablation reached counts and non-timeout strategy verdicts.
- **The box named in the task.** Timings, timing-threshold counts (such as programs over 10 s or under 1 s), before-and-after timing comparisons (both halves on one box), and cells near a wall-clock cap must come from the box named in the task. The defaults are 180 s for the main InvarGenT run, 900 s for each Horn answer or model check, and 60 s per CHC solver.
- **`--recheck`.** `bench/evaluate.py --recheck` always runs on the box that wrote `ablation.csv`, because it verifies the recorded `box` and `compiler_sha256`.

## The ablation

The search falls back on proposal strategies when its first attempt fails. `invargent -list_strategies` names them, and `-disable` switches them off (see the main `README.md`). `python3 bench/evaluate.py --ablation` measures which results rest on which strategy. It writes [`results/ablation.csv`](results/ablation.csv) and [`results/ablation.md`](results/ablation.md), and leaves the solver table alone.

- **What runs.** InvarGenT alone, with `-no_check`, on every program of `programs.tsv` with its flags there. Where the row has `-auto`, the runs use the [winning settings](#the-benchmark-set) and the `flags` column holds them. The question is what the search infers, and the checker's verdicts depend on the machine's load.
- **What is compared.** First the default run of each program. Then each strategy off in turn, `-no_cycles` on programs tagged `cyclic` or reaching a cyclic strategy (`no_cycles` in the CSV and report; all programs under `--ablation-full`), and every strategy off at once. A run is compared with the default run of the same program, not with the `.gadti.target`: the verdict (accepts, rejects or timeout), and for an accepted program its signature. In `ablation.csv`, `budget_hints` lists the `-…` budget parameters a rejecting run asked to raise, in emission order; it is blank when no budget hint was printed.
- **Which runs are needed.** The driver of `Proposer` consults item-level switches when a strategy applies. At solver sites, `Strategy.on` records reach and queries selection in one call. Sites that query selection with `Strategy.is_enabled` record reach separately with `Strategy.mark` when the strategy has work to do. The search is deterministic for a given program and flags, with budgets counted in steps. The per-strategy runs use the default run's reach marks (`invargent -reached`) to select which strategies to disable. A program whose default run times out has no verdict to compare with, so the table lists it apart. `--ablation-full` runs every strategy on every program. On the `dsolve` tier it gives the same table.
- **Load.** The search counts steps, so a verdict reached before the limit does not depend on the machine. The time limit is wall-clock, so a `timeout` does. A run that differs from the default is run a second time, alone, and a cell whose two runs disagree is marked unstable. `python3 bench/evaluate.py --recheck` runs every cell that timed out again, one at a time. Across rechecks, `first_outcome` keeps the initial result and `outcome` gives the latest. The paper generator requires the `[preserves first_outcome]` marker on every recheck header after the first. If an older run lost the initial results, regenerate the table with `--ablation`. The header gives the load average at the start and the end of the run. Only verdicts and types are claimed; the times are not comparable across rows, nor with `results.md`.
- **For a decision**, regenerate the table on a quiet machine: `python3 bench/evaluate.py --ablation --jobs 4 && python3 bench/evaluate.py --recheck`. `--recheck` verifies the recorded compiler revision, binary hash (`compiler_sha256`), `box` (stripping any trailing `.local`), strategy registry, `ablation_flags`, `ablation_mode`, timeout limit, and every recorded program's `flags`, `tags` and `fixture_sha256` against the live checkout before running any program or writing any file, and refuses on a mismatch, missing provenance or an `unknown` revision. `python3 bench/evaluate.py --ablation-render` rebuilds `ablation.md` from `ablation.csv`.

The table lists, per strategy, the programs that reach it and the programs that change without it. It lists per program the strategies it needs. A strategy that some program reaches and no program needs is named as such. The rows that change are what a rewrite of the search (#18, #24) must reproduce, and the strategies no row needs are what it may drop.

Two limits of reading the table:

- **Strategies can cover for each other.** When two strategies give the same answer, each is "not needed" alone. The row with every strategy off bounds this from the other side.
- **Switches nest.** `guard_erasure` gates the comparison strategies (`complement_proofs`, `boundary_probes`) and the call proposals they lead to, so a program that needs one of those also changes without `guard_erasure`. `complement_proofs` is the pass that collects the guard bands and the ambiguous comparisons, so without it `boundary_probes` and the call proposals have nothing to work on. Inside numeric abduction, `fixed_for_retry` re-runs abduction with fixed constants, and that retry can itself use `unsplit_retry` and `keep_discarded_retry`. A program that needs either of those only inside the `fixed_for` retry also changes in the `fixed_for_retry` row.

The five switches of the second round (`unsplit_retry`, `fixed_for_retry`, `keep_discarded_retry`, `supplier_pass`, `recover_caller`) share the `-disable` registry and `-disable all`. Run `invargent -list_strategies` for the full registry. The registry excludes the widening window of `Invariants.solve` (`disj_step.(5)`), the call openings at two endpoints, at the hull and at the components (removed by #38), and the erased-arm routes removed by #6.

To compare two built compilers on the same fixtures, run `--ablation-single-pass` or `--reached-only` twice, each time with its own `--compiler PATH` and `--out DIR`. The script skips the build and uses that executable to list strategies and run every pass. As in export-only mode, the CSV records the executable’s SHA-256 and marks its source revision and OCaml version as unknown. The retrying `--ablation` and `--recheck` require the checkout’s compiler.

### Single-pass ablation verdicts (`--ablation-single-pass`)

```bash
python3 -B bench/evaluate.py --ablation-single-pass --out /path/to/scratch/run \
  --jobs 4
```

`--ablation-single-pass` runs the same default pass and per-strategy, `-no_cycles`, and `-disable all` passes as `--ablation` (or `--ablation --ablation-full` when combined with `--ablation-full`), once in parallel, without the serial retry pass on differing cells. It writes `ablation_single_pass.csv` (carrying `signature_sha256` and `# ablation_mode: single-pass` or `single-pass-full`) and writes no `ablation.md`. Both `--recheck` and `--ablation-render` refuse single-pass provenance headers so its output cannot pass for a rechecked evaluation. `ablation_single_pass.csv` is not one of the committed tables under `bench/results/`, so pass `--out` to a scratch directory. Compare two single-pass runs with `bench/compare.py --ablation --fail-on-diff`.

### Default-run reached counts (`--reached-only`)

```bash
python3 -B bench/evaluate.py --reached-only --out /path/to/scratch/run \
  --tier sprint --jobs 4 fixed_orbit broader_guard
```

`--reached-only` runs only the default pass of `--ablation` (`-no_check -no_verif -no_ml -reached`) over the selected programs, honouring positional program names, `--tier`, `--jobs`, and `--infer-timeout`. It prints per-strategy reached counts to stderr and writes `reached.csv` to `--out` with each program's tier, verdict, elapsed time, comma-separated reached strategies, normalized signature SHA-256, rejection detail, normalized flags, `fixture_sha256`, and tags. It skips the per-strategy, `-no_cycles`, and `-disable all` runs and leaves `ablation.{csv,md}` alone. `reached.csv` is not one of the committed tables under `bench/results/`, so pass `--out` to a scratch directory when running it in a checkout. To compare verdicts, reached sets, and signature hashes across two revisions, write each run to its own `--out` directory and pass both `reached.csv` files to `bench/compare.py`.

`reached.csv` writes strategy names in alphabetical order. The `none` rows in `ablation.csv` keep the compiler's registry order in their `reached: ` detail cells. Compare the two formats by program with the same fixture selection:

```bash
python3 -B bench/compare.py --reached-sets --fail-on-diff old/ablation.csv new/reached.csv
```

The command reports gained and lost strategies, transitions to or from `unknown`, and programs present on only one side. An empty list records that the run reached no strategies. The value `unknown` means the compiler emitted no reach report. This mode compares reach and program membership. Use the full benchmark comparison to check verdicts and recorded inputs.

From the repository root, select `cyclic` as a whole tag in the fourth, comma-separated column of each non-comment manifest row. Run `--reached-only` only after the selector succeeds and finds at least one program.

```bash
cyclic=$(awk -F '\t' '!/^#/ && $4 ~ /(^|,)cyclic(,|$)/ { print $1 }' bench/programs.tsv) &&
  [[ -n "$cyclic" ]] &&
  scratch=$(mktemp -d) &&
  {
    cyclic_programs=()
    while IFS= read -r program; do
      cyclic_programs+=("$program")
    done <<< "$cyclic"
    python3 -B bench/evaluate.py --reached-only --out "$scratch" --jobs 2 \
      "${cyclic_programs[@]}"
  }
```

### Focused 600 s check of `binary_plus_harder`

In the 180 s ablation tables of #173 (`cd6c6e7`) and #175 (`1dbc1d1`), `binary_plus_harder` accepted near the cap (169.04 s and 169.67 s) while its `fixed_for_retry`-off and `all`-off cells timed out. To separate rejections from timeouts without changing the 180 s cap of the full tables, those three cells ran serially (`jobs=1`) with a 600 s per-cell cap and the standard ablation flags (`-no_check -no_verif -no_ml -reached`) in an exclusive window on `Lukaszs-MacBook-Pro` (Mac16,7, Apple M4 Pro, 14 logical cores, 48 GiB unified memory, macOS 27.2.1 arm64, OCaml 5.5.1, Z3 5.4.1; 1-minute load 2.9 at start and 3.4 at end). All three cells used clean revision `02c736939ed94043f81020ddd07a48f008d54b12` (`compiler_sha256` `9e4e6d68214800221447a49166d03a4e8a5254d23577b3b871962f88a5b42a74`, `fixture_sha256` `21676909e31740af43fa70b1e98c34e6832267b82fe0a2a0b9de917f3934002d`, `.gadti.target` SHA-256 `29f86d0ed57d3107a6e3acbdcef63cc1607a0f35850a4f846d7cf3079d582465`).

| cell | verdict | time (s) | signature == default | signature == target | reached strategies | diagnostic |
|---|---|---:|---|---|---|---|
| default (`none`) | accepts | 255.75 | yes | yes | `guard_erasure`, `fixed_for_retry` | |
| `-disable fixed_for_retry` | timeout | 600.00 | n/a | n/a | unknown (killed at cap) | |
| `-disable all` | rejects | 252.23 | n/a | n/a | `affine_retry`, `branch_packages`, `name_consumed_matches`, `guard_erasure`, `fixed_for_retry` | `No answer in num: numerical abduction failed` |

A second exclusive serial window on the same machine (1-minute load 4.1 at start, 2.9 at end, same flags and 600 s cap) paired `1dbc1d1ebf93d8d039df0229cf8ceb8ac90d0713` (rebuilt with exact #175 `compiler_sha256` `e0afd4baf5f35f2ad14a2dfdcf8c4db46722bf3c820f707023b417338a96067d`) against `02c7369` (`9e4e6d68…`) and checked `-disable guard_erasure` at `02c7369`:

| run | revision | verdict | time (s) | outcome vs `02c7369` default | signature == target | reached strategies |
|---|---|---|---:|---|---|---|
| default (`none`) | `1dbc1d1` | accepts | 169.86 | accepts | yes | `guard_erasure`, `fixed_for_retry` |
| default (`none`) | `02c7369` | accepts | 252.43 | accepts | yes | `guard_erasure`, `fixed_for_retry` |
| `-disable guard_erasure` | `02c7369` | accepts | 251.66 | same | yes | `guard_erasure`, `fixed_for_retry` |

- **Resolved (`all` off and initial pass).** With every strategy disabled, inference rejects in 252.23 s with `No answer in num: numerical abduction failed`. The default run accepts on the first pass with the target signature (normalized SHA-256 `927a9789a4c8548b24cf1a5134467f9aa90357a0032b4eb8c5ec8ec5b034127a`), reaching only `guard_erasure` and `fixed_for_retry`. Because `binary_plus_harder.gadt` has no `assert false` arm, `guard_erasure` has no guarded `assert false` assertion goal to certify, and `-disable guard_erasure` at `02c7369` in the paired window accepts in 251.66 s with the identical signature (`same`, matching the earlier `1dbc1d1` cell in #175). The initial search pass therefore requires `fixed_for_retry`, and the `all`-off failure is not a timeout artifact.
- **Runtime regression (`1dbc1d1..02c7369`, #237).** The paired window confirmed a +48.6% slowdown (+82.57 s, from 169.86 s at `1dbc1d1` to 252.43 s at `02c7369`), pushing the default cell past the 180 s cap of the full tables. A third exclusive serial bisect over the first-parent merges of `1dbc1d1..02c7369` (1-minute load 4.3 at start, 2.8 at end) isolated PR #218 (`2ccf539`, *Check premise-only dead code in `NumS.abd_branches validate`*) as the first slow merge: 216.25 s vs 169.58 s at its first parent `e96da8b` (PR #214) and 169.14 s at `b6eac32` (PR #212). Deterministic counters on `e96da8b` and `2ccf539` showed identical `validate` call counts (1,065,981) and dead-code raises (113,908), while PR #218's premise-only guard added 2,000,053 premise solves (+1,997,748 `abd_branches.validate` `solve` calls and +68,542 projection rows). A further ~33 s entered between `88567b3` (PR #220, 219.78 s) and `02c7369` (252.43 s). PR #240 later resolved #237.

After PR #240, the three cells ran again serially (`jobs=1`) with the same 600 s per-cell cap and ablation flags in an exclusive window on `Lukaszs-MacBook-Pro` (1-minute load 2.3 at start, 1.4 after default, 1.8 after `fixed_for_retry`, 1.5 at end) at clean revision `11843a9629ce43a43a43180872bb9fc150e8f63b` (`compiler_sha256` `6391bc6937d96f55f34dd41355f3e09933be530b63c13b3ca8223602104e83b1`, unchanged `fixture_sha256` and `.gadti.target` digest):

| cell | verdict | time (s) | signature == default | signature == target | reached strategies | diagnostic |
|---|---|---:|---|---|---|---|
| default (`none`) | accepts | 114.21 | yes | yes | `guard_erasure`, `fixed_for_retry` | |
| `-disable fixed_for_retry` | rejects | 346.78 | n/a | n/a | `affine_retry`, `joint_retry`, `branch_packages`, `name_consumed_matches`, `guard_erasure`, `fixed_for_retry` | `No answer in num: numerical abduction failed` |
| `-disable all` | rejects | 114.58 | n/a | n/a | `affine_retry`, `branch_packages`, `name_consumed_matches`, `guard_erasure`, `fixed_for_retry` | `No answer in num: numerical abduction failed` |

- **Resolved (`fixed_for_retry` off alone, #195).** At `11843a9`, `-disable fixed_for_retry` finishes inside the 600 s wall-clock cap and rejects in 346.78 s with `No answer in num: numerical abduction failed` (with all three `-num_abduction_*` limit hints printed in the compiler output, just as in `-disable all`). The run's reached list (`affine_retry`, `joint_retry`, `branch_packages`, `name_consumed_matches`, `guard_erasure`, `fixed_for_retry`) and its 3.03× runtime relative to the 114.58 s `-disable all` failure match the three-pass fallback sequence in `src/Infer.ml` and `src/NumS.ml` (verified by code reading): the initial pass fails and marks `affine_retry`, the `affine_retry` replay (`NumS.Recover`) fails and marks `joint_retry`, and the `joint_retry` replay fails in turn. Under the default search limits at `11843a9`, neither `affine_retry` nor `joint_retry` covers for `fixed_for_retry`, so `binary_plus_harder` requires `fixed_for_retry` in the ablation. The 600 s check resolves #195 while remaining apart from the 180 s tables in `bench/results/ablation.{csv,md}`.

## Golem

The current column is in [the results](results/results.md). The earlier Golem 0.9.0 run used the integer reading with a 60 s limit at `f059705`, on an Apple M4 Pro (14 cores) shared with other batches. Golem was installed by hand from the archive `bench/setup.sh` pins, after its SHA-256 matched.

- Golem solves 110 of the 114 accepted programs whose clauses are ordinary CHC with a numeric constraint, and each of its 110 solutions passes InvarGenT's check (`-horn_model`).
- It solves the eleven programs that Spacer and Eldarica left unsolved at `facc6d2`, including `liquid_fft` and `liquid_fft_simpler`. [Archived solver table](https://github.com/lukstafi/invargent/blob/3b05d8c2f8d054110a8f3f285979f6ce838dffd0/bench/results/results.md)
- It runs out of time on `caller_cyclic_value`, `inferred_folded_cycle`, `unit_floor_shift` and `weighted_prefix_cycle`.

InvarGenT accepted 204 of 221 programs in that run, up from 194 of 221 at `facc6d2`.

## An existential-head solver: PCSat

The solver columns skip exports with existential heads. CoAR's PCSat reads them ([hiroshi-unno/coar](https://github.com/hiroshi-unno/coar), read at its state of 23 November 2026). PCSat was outside the run and prints no model for the checker. Running it would require its own switch or a container.

- **Input.** PCSat reads SMT-LIB with `exists` in a head (`-p chc`, or any other name of its (D)QpCSP class). It skolemizes the witness into a functional predicate. The exported `.smt2` should need no change; whether it reads `is_int` and rational constants, or needs the integer reading (`-horn_int`), is to be tried.
- **Build.** From source: an opam switch with OCaml 5.4.0, then `opam install . --deps-only` and `dune build main.exe`. The dependencies include `core`, `core_unix`, `domainslib`, the `z3` OCaml bindings (5.1.0 or later, which need a C++ compiler with `<format>`), a modified `libsvm-ocaml`, `camlzip`, `apronext`, and the system libraries BLAS, LAPACK, MPFR, GMP, GLPK and libffi. It cannot share the switch InvarGenT builds in. Alternatively, the published image `ghcr.io/hiroshi-unno/coar:main` packages the executable with its configurations, and needs only Docker.
- **Command.** `main.exe -c config/solver/pcsat.json -p chc file.smt2`. The answer goes to standard output as `sat,N`, `unsat,N`, `unknown` or `timeout`, where `N` counts CEGIS iterations.
- **No model to check.** PCSat prints no solution. The `dbg_pcsat.json` configuration checks its own solution against the clauses and prints a `(sat-check …)` report, but that is the solver checking itself, not the independent check the other columns get (`-horn_model`). A `sat` can still be set against InvarGenT's own answer, which solves the same clauses (`answer solves clauses`), so the problem is known to be satisfiable. An `unsat` against a passing `answer solves clauses` would be a disagreement to report.

`evaluate.py` is ready for such a solver. An entry of `SOLVERS` with `"existential": True` runs on clauses with an existential head, `"model": False` skips the check of a model, and the verdict reader takes PCSat's `sat,N`.

## Halving as floor division

The fifteen DSolve fixtures that call halving (`liquid_heapsort`, the nine `liquid_bsearch*` fixtures, and the five `liquid_fft*` fixtures) now declare floor division, matching the LiquidHaskell ports. Each exact-division original stays beside its floor version as `<name>_exact.gadt` outside `programs.tsv`, preserving its exact baseline for `floor_division.py`. The checker refutes fourteen of the originals, and that stays tested without counting against the `dsolve` tier. It accepts `liquid_heapsort_exact`, whose inferred type asks for an even size argument (#1246).

`liquid_heapsort` and the nine `liquid_bsearch*` fixtures state the contract existentially, `div2 : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k`. An existential result is opened only by `let`, so `liquid_heapsort` let-binds its inline `div2` call, as in `floor/liquid_heapsort.existential.letbound.gadt`.

The five `liquid_fft*` fixtures state the contract universally, `div2 : ∀n, k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer n → Integer k`, and otherwise keep the source of the exact version. The checker reads `k` as an integer, so the band admits one `k`, the floor. The search reads `k` as a rational and may choose any `k` in the band, so for these rows the integer argument is the checker's alone ([notes](floor/NOTES.md)). Their existential versions stay as `<name>_existential_floor.gadt`, also outside `programs.tsv`, with the inline `div2` and `div4` calls let-bound as in `floor/liquid_fft.existential.letbound.gadt`.

`floor_division.py` compares inference under the two contracts.

```bash
python3 bench/floor_division.py
```

The script takes each program of the `dsolve` tier — reading `<name>_exact.gadt` as the exact baseline when present — replaces exact `div2`/`div4` declarations with floor-division types, and runs InvarGenT with the program's flags and the checker. It writes [`results/floor_division.md`](results/floor_division.md) and [`results/floor_division.csv`](results/floor_division.csv). The generated variants go to a scratch directory, and `--emit DIR` keeps a copy. `--check-timeout MS` sets `-check_timeout MS` for the compiler (default 60000 ms), recorded in the `limits` provenance line.

`--infer-timeout SECONDS` limits each compiler run, 180 s by default. `bench/regenerate.py` passes 600, because the search needs minutes to refuse `floor/liquid_fft.existential.hoisted.gadt`. Near the default limit, that run could time out on one host and end with a refusal on the other, and the comparison of the two hosts would fail. Pass `--infer-timeout 600` to match the next regeneration. The published table used the default of 180 s.

`floor/` holds the variants edited by hand: a let-binding, a type annotation, a run-time test. Each file is named `PROGRAM.FORM.EDIT.gadt` and starts with a comment `(* floor: … *)` that says what it adds. The script runs them with the generated variants. In the CSV, `original_types` is `unavailable` when the baseline has no accepted signature. [The experiment notes](floor/NOTES.md) record the original run at `72d7d32` and the run with integer elimination.
