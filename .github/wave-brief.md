## This project: InvarGenT

InvarGenT infers GADT types with numeric invariants and existential postconditions: the
maintainer's 2015 thesis tool, revived in November 2026 for an ICFP 2027 submission (deadline 25
Feb, go/no-go about 20 Jan). The paper's claim is a *checked* search. By default, an independent
checker (`src/Checker.ml`) regenerates typing obligations from the inferred program and sends
them to z3 before the compiler writes the answer. The evaluation tables (`bench/`) and the
programs the checker still refuses are what stand between the tool and that claim. Say what you
verified by running and what you verified by reading.

## Project conventions (read before editing)

- `README.md` in the worktree: the build, the tests, the checker's options. `AGENTS.md`: the prose
  style (Pinker's classic style), which governs every PR body, issue comment, doc and note you
  write, and every comment in code.
- `@@CHECKOUT@@` is the main checkout at `@@MAIN@@`. Other sessions read it; you never move it.
- The manual is `doc/invargent-manual.tex`. `dune build @pdf` builds it. The design document
  `doc/invargent.tex` is frozen at the 2015 design with December 2026 amendments.
- In `src/`, the front end spans `Lexer.mll`, `Parser.mly` and `Terms.ml`. Constraint
  generation and the per-item driver are in `Infer.ml`. The phase-driven search in
  `src/search/` (`invargent_search`, entered through `SearchWiring.ml` and `SearchReplays.ml`)
  runs with native numeric, order, and lattice sorts. The driver
  (`InvarGenT.ml`, called by `Main.ml`) invokes the checker (`Checker.ml`, `Smt.ml`) and the Horn
  export (`Horn.ml`). Preserve the `(*[* ... *]*)` convention for disabled trace blocks in modules
  that use it, and use an argument where one can replace a new global reference.
- Fixture programs live in `examples/<name>.gadt`. Golden tests compare the inferred interface
  to `<name>.gadti.target` and compare generated OCaml text to `<name>.ml.target` where the test
  pins that text. See `src/InvarGenTTest.ml` and `src/CheckerTest.ml`. Add each new case next to
  the cases it extends and expect to rebase.
  `src/FixtureRegistry.ml` holds the checker's **expected-rejection list**. Each entry records the
  issue for a fixture the checker has refuted. A fix that makes the checker accept one removes
  its entry in the same PR.
- A soundness fix is shown by the issue's reproduction: the program is now rejected for the
  stated reason (assert the error, not just a failure), and a neighbouring program that must stay
  accepted still is, with the generated OCaml running (`ocaml <file>.ml`). An inferred type that
  changes in any `*.gadti.target` is named in the PR body with the reason it is still right.
- This repository merges PRs with a merge commit, so every commit message reaches `@@MAIN@@`: no
  closing keyword with an issue number in a commit message. There is no formatter gate; match the
  surrounding code. The compiler's warnings are not fatal, but add none.

## Project tests and traps

- The toolchain is OCaml 5.5.1 with `ounit2` and z3 5.4.1 (the version CI pins): on the Macs,
  opam switch `5.5.1` (`~/.opam/5.5.1/bin/dune`) and z3 at `/opt/homebrew/bin/z3`; on the Linux
  boxes, `minix-amd-linux`, `rog-nv-linux` and `elite-nv-wsl` (Ubuntu x86_64; 32, 24 and 24
  threads), opam switch `fleet-5.5.1` (`~/.opam/fleet-5.5.1/bin/dune`) and z3 in `~/.local/bin`. Rerun `moving_interval_guard` and
  `moving_native_menu` before changing the pin or the default `-check_rlimit`. Both use z3's
  resource limit alone. See `must_decide` and `expected_rejections` in `src/FixtureRegistry.ml` for
  the required verdicts. Install nothing into the switch; a missing tool is a report to the
  coordinator.
- **Put the switch's `bin` first on `PATH` for every `dune` command.** `dune` takes `ocamlc` from
  `PATH`, even when you call `dune` itself by its absolute path. Without the switch there, it stops
  with `Program ocamlc not found`, or builds with the system's older OCaml and stops on a type
  error. The commands here show the prefix for the Linux boxes; on the Macs, write `5.5.1` for
  `fleet-5.5.1`.

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" dune build
- `dune build` compiles both `_build/install/default/bin/invargent` and the test executables
  (`src/Tests.exe`, `src/CheckProgramFlags.exe`). It takes seconds and needs no slot. It writes
  `_build/` in your worktree, and two `dune` processes that share a build directory block each other
  on its lock, so never start a build while a batch of yours runs.
- **Every test batch is slot-wrapped, `--cpu`, with two shards (eight on two boxes, below) and CI's
  checker time limit.** The
  box is shared with other workers and another wave, and the checker's verdicts on some fixtures
  depend on z3's time limit (#39): under load a short limit turns a proof into `Undecided`. The
  suite's default is one worker per processor. Use the slot wrapper and wait procedure in
  *Running tests* with this batch command.

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 dune test --force

- **On `rog-nv-linux` and `elite-nv-wsl`, run the suite with eight processes**, as one batch
  instead of two slices:

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" OUNIT_SHARDS=8 INVARGENT_CHECK_TIMEOUT_MS=60000 dune test --force -j 8

  It takes about 15 minutes. With one process per thread, ten tests with time limits failed on
  `elite-nv-wsl`. That box carries one long batch at a time, whichever worker it belongs to.
- **Iterate on targeted batches.** A targeted batch replaces `dune test --force` with `dune exec src/Tests.exe -- -only-name
  <substring> [-only-name <substring>...]` (`dune exec src/Tests.exe -- -only-name <substring>
  -list-test` previews matching cases and needs no slot). OUnit2's positional `-only-test` paths
  (`InvarGenT:7:InvarGenT:N`) shift when a sibling adds a case, so prefer `-only-name`. Where a
  case's name is a substring of a sibling's, `-only-exact <full name>` runs that case alone; `-list-names`
  prints the full names. A slot refusal leaves the
  suite unrun. Use the test batch's own exit status when recording a result.
- **The full suite runs under your standing reservation. It needs no `EXECUTION_REQUEST`.**
  This is InvarGenT's exception to the full-suite rule in *Requests*. The separate request
  rules for measurements, cross-box runs and batches expected to hold a slot past about
  20 minutes still apply. `dune exec src/Tests.exe -- -list-test` lists the suite's cases.
  It takes about 19 minutes at two shards on `mac-studio`, and longer under load. Run it once
  before you open the PR and once on the final head before you merge. After a rebase, a `dune test`
  without `--force` does not replace that run. A limit on the time that new tests add counts
  processor time, added up by case. CI runs it on every PR push for OCaml 5.5.1 on Ubuntu, split across two jobs.
- **On the Macs and `minix-amd-linux`, you may run the full suite as two slices at once.** Start two batches, each with its own slot
  wrapper, and give the second its own build directory so that they do not share a lock. Dune does
  not create the parent of that directory, so make `_build` first in a worktree that was never built.

      mkdir -p @@WT@@/_build
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 INVARGENT_TEST_SLICE=1/2 dune test --force
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 INVARGENT_TEST_SLICE=2/2 DUNE_BUILD_DIR=@@WT@@/_build/slice2 dune test --force

  The suite is green when both slices exit 0 at the same SHA, so report both run directories. Never
  run more than two slices: each takes one of the slots that all workers share. Slices divide only
  the cases of `src/Tests.exe`; the other tests run in both.
- **CI also runs seven scripts that `dune test` does not.** Run them, slot-wrapped, along
  with the full suite:

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" PYTHONWARNINGS=error::ResourceWarning python3 -B bench/test_evaluate.py
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" PYTHONWARNINGS=error::ResourceWarning python3 -B bench/test_regenerate.py
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" PYTHONWARNINGS=error::ResourceWarning python3 -B tools/test_diff_check_logs.py
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" PYTHONWARNINGS=error::ResourceWarning python3 -B tools/test_diff_hole_reports.py
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" PYTHONWARNINGS=error::ResourceWarning python3 -B tools/test_compare_hole_sweeps.py
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" PYTHONWARNINGS=error::ResourceWarning python3 -B tools/test_compare_generated.py
      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" PYTHONWARNINGS=error::ResourceWarning python3 -B tools/test_compare_exports.py

  CI sets the same `PYTHONWARNINGS`, which turns a file or process left open into an error.
  The scripts can run `dune build` in `_build`, so never start one while a suite slice runs there.
- **A PR that changes only files in `tools/` runs these seven scripts and leaves the full suite to
  CI.** The suite reads one file there, `tools/diff_check_logs.py`, so a change to that file still owes
  it.
- **A change to the hole reports shows that it adds no wrong report to the wide sweeps.** Commit
  it, then compare it with its merge base, slot-wrapped. The command builds both commits in the
  new directory it is given, judges both with the test of the second, and exits 1 only on a
  disagreement that the base lacks. It also lists the right reports that the change withholds. Exit 3
  means that nothing is wrong but that the second pass, `--again`, left some programs undecided. Its
  last lines give the `tools/diff_hole_reports.py` command for the same two builds. Exit 4 means that
  some family did not finish, so the comparison is not complete evidence: the last line names it, and
  a line above gives the command that sweeps it alone and takes the others from the directory of this
  run. `--family '<full name>' --reuse <the earlier directory>` sweeps a family again on both sides,
  as when other work on the box left its programs undecided. The two sweeps take most of an hour, and a
  box runs one such comparison at a time, whichever worker it belongs to. When the task part names a
  PR that merges before yours, wait for it before the final run.
  A repeat with `--reuse <the earlier directory>` sweeps only the side that changed. When it reuses
  nothing, it names the inputs that differ. To compare your branch as merged with a master that has
  moved, give `origin/master` as the base and add `--merge origin/master`. If the base does
  not build because your `src/HoleFillTest.ml` names something new, such as a message's constant, add
  `--judge base`. The base's test then judges both, so your change to the test is not exercised, and
  the suite has to show that it works.

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" python3 -B tools/compare_hole_sweeps.py "$(git merge-base HEAD origin/master)" HEAD @@SCR@@/sweeps-1 7/80 4242/80
- **A change to inference shows that generated programs keep their types.** Commit it, then compare
  it with its merge base, slot-wrapped. The command below draws 300 chains of packages.
  `--generator <file>` draws other programs: the tool's header lists the generators in
  `tools/generators/`. When none of them reaches the construct that you change, write one of your
  own: a Python file with a function `program(rnd)` that returns a program. Commit it to
  `tools/generators/` in the same PR, listed and pinned as the others are. Exit 1 means that a
  program is lost or has another type. A type marked `REORDERED` differs only in the order of its
  bounds: it has a count of its own, but still gives 1. Exit 3 means that nothing is lost or has
  another type, but that some programs reached
  the time limit. The lines below the counts name them, with the side. If one side alone did, repeat with `--reuse <the earlier directory>` and a longer
  `--timeout`, which runs only the undecided programs again. A program that neither side decides
  shows nothing about your change: count it in the PR, name #1430, and do not repeat it. Explain
  each difference in the PR. `--relate` says for each changed type whether it is wider or narrower
  than the base's, and the exit status stays 1. A change to refusals or their messages adds
  `--refusals`, which lists the refusals that differ and gives 4 when nothing else does.

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" python3 -B tools/compare_generated.py "$(git merge-base HEAD origin/master)" HEAD @@SCR@@/generated-1 3/300
- **A change to the OCaml export (`src/OCaml.ml`) shows which exports of `examples/` it changes.**
  Commit it, then compare it with its merge base, slot-wrapped. The command below exports every
  program with both compilers, with and without `-full_annot`, and with the options of
  `src/FixtureRegistry.ml`. Its exit statuses are those of `compare_generated.py`. All the programs
  took 20 minutes on a busy box, so name the ones that matter with `--only <name>` while you
  iterate, and repeat a full run with `--reuse <the earlier directory>`. `--slice 1/2` and
  `--slice 2/2`, each with a directory of its own, divide a full run between two batches, and both
  have to exit 0. `--ocamlc` also compiles the exports: `attempts.tsv` in that directory says
  which attempt of `ocamlc` accepts each one on each side. An export that no attempt accepts counts
  as lost if the base's was accepted. An attempt that changes alone leaves the exit status at 0.

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" python3 -B tools/compare_exports.py "$(git merge-base HEAD origin/master)" HEAD @@SCR@@/exports-1

  That command sees only the first text of each export. Where the change can reach the texts that
  the compiler tries after it, run the comparison also with `--texts 1/100`, which compares them
  all, with generated programs beside the examples. Both commits need the option `-ml_texts` (#1483).
- **These comparisons outlast a sibling's merge.** When another PR of the wave merges after your
  comparison, the comparison still counts. Right before you merge, repeat the suite, the examples and
  the programs that you generated for your own change, on the merged tree. Repeat the sweep or the
  other generators only if one of those shows a new difference, or if the sibling changed the code
  that you measured. An edit to the manual alone voids no comparison. An edit to a compiled file
  does, even if it changes only a comment: finish the comments before you compare.

  For the suite on the merged tree, make a worktree of the merge, run the suite there, and remove it:

      git fetch origin
      git worktree add --detach @@SCR@@/merged HEAD
      git -C @@SCR@@/merged merge --no-edit "$(git rev-parse origin/master)"
- **Name the base of a long run by its SHA.** All worktrees share `origin/master`, so a sibling's
  fetch can move it while your run is under way.
- **The comparisons leave two source trees with their builds, several gigabytes each time.** Add
  `--drop-builds` to any of the three commands, and it deletes them at its end. It keeps the logs,
  the rows and the programs, and `--reuse` works from what is left. The sweep then does not print the
  `tools/diff_hole_reports.py` command, which runs the builds. After an exit 2, or an interruption
  before the tool starts to delete them, the trees are still there: delete them once you have read why.
- **All three comparisons take `--merge COMMIT`**, which compares your branch as merged with that
  commit, without a push.
- **A rule that runs tests has a sandbox: `(sandbox always preserve_file_kind)`.** Without it, a file that
  the rule does not declare is read all the same, and the test stays green when that file changes.
- **Have a run record for every result that the PR body cites when you open the PR**, not only before
  a `CONFIRM_REQUEST`. Start `merge-build --recheck-only` with `--repo lukstafi/invargent`, under `bg-run.sh spawn` too, so that it
  leaves a run directory to cite.
- **An edit to `src/Checker.ml` or `src/Smt.ml` can change the checker's line count in the paper.**
  The full suite fails while `doc/icfp27/checker-lines.tex` has the old one. Regenerate it with the
  edit, before you run the suite, and commit it if it changed.

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" ocaml doc/icfp27/count_checker.ml . > doc/icfp27/checker-lines.tex
- **Never start two runs of `bench/test_evaluate.py` in one checkout.** Both build and use the
  compiler in `_build/release`.
- **Any commit invalidates a green of `jca/agent-collab/replay_instrumented_test.py`.** The test
  archives all of `HEAD`.
- For a mutant spec whose tests are OUnit cases, name the red lines of OUnit's report. Without this
  setting, `run-against-base.sh --mutants` reports every killed mutant as `MISSED`.

      export RUN_AGAINST_BASE_RED='^Error: [A-Za-z]+:[0-9]+:'

  Set `export OUNIT_SHARDS=2` for it too. Otherwise each mutant starts one process for each thread of
  the box, and `--jobs 4` starts four times as many: one such batch brought a box to a load of 117.
  With two shards the same 30 mutants took 6 minutes instead of 35.
- **Before each push, run the two checks that CI runs and `dune test` leaves out.** The first
  compares the output that the manual quotes with what the tool prints, so a changed message turns it
  red. The second needs odoc and fails when `doc/index.mld` misses a module. When it names a stale
  page, run `dune clean` and repeat it.

      env PATH="$HOME/.opam/fleet-5.5.1/bin:$PATH" dune build @manual-check @api-index-check
- **`README.md` is an input of the full suite.** A test in `doc/icfp27/dune` reads it, so a README
  edit invalidates an earlier green, as an edit to the code does. So does an edit to
  `bench/README.md`, which a test in `src/dune` reads.
- The fixture suite treats `Undecided, passing (#39): <fixture>` as a pass, including for fixtures
  listed as refuted. Fixtures marked quantifier-free must still pass the checker without any
  quantified queries. If an untouched case fails because the checker timed out or inference reached
  its limit of processor time, rerun the case alone under the slot before investigating and record
  the result in the PR. A hole test needs no rerun: it gives such a program a second attempt.
- **Timings taken while siblings run are not measurements.** The 11-30 wave's box reached a load
  average of 67. A fixture's time goes in a `todo`, a table or an issue only when measured alone,
  and then it names the box (`macbook-pro` or `minix-amd-linux`). A before-and-after timing keeps
  both halves on one box. If your task has no measurement reservation, report counts such as
  passes, rows or candidates when your change affects cost.
- To try a program by hand, write it under `@@SCR@@/` and run
  `"@@WT@@/_build/install/default/bin/invargent" <file>.gadt` from that directory: the tool writes
  `<file>.gadti` and `<file>.ml` beside its input, so never run it on a path inside the worktree
  except through the test suite (CI fails a PR whose tests leave untracked files). `-no_check`
  turns the checker off, `-check_log <file>` writes the solver session.
- **Every direct `invargent` run has a time bound.** The search need not terminate, and a worker
  waiting on it looks the same as a worker at work: in the 12-07 wave one run held its worker for
  seven hours before anyone looked. Prefix the command with `timeout -k 5 600`
  (`/usr/bin/timeout` on every box), in a script or loop of yours as much
  as at the prompt. An
  exit status of 124 means the bound ended the run. A status of 137 means the run outlived that
  signal and was killed five seconds later, which a profiled run (`INVARGENT_PROFILE`) can do
  while it writes its report. Either way, record "did not finish in 600 s" as the result, naming
  the bound you passed, and go on. Use a longer bound only when the task part names one.
  `bench/evaluate.py` caps its compiler runs with `--infer-timeout` and `--answer-timeout`.
- Every box here has z3 5.4.1, Eldarica 2.3 (`eld`) and Golem 0.9.0 (`golem`). On the Linux boxes
  they are in `~/.local/bin`, with cvc5 1.5.0, and `ghcup` is there on `minix-amd-linux`; on the
  Macs, Golem is in `~/.local/bin`. Lean 4.19 is on `mac-studio` only (see the task part for the environment
  Mathlib needs there); no other box has Lean. For paper tasks
  (`@paper`, `@paper-check`), `README.md` lists the required TeX Live / Debian packages and notes
  how `doc/icfp27/build-paper.sh` reports missing ones.
  The boxes have different TeX installations, which give different bytes for the same paper, so
  only `mac-studio` commits `doc/icfp27/paper.pdf`. After `dune build @paper` on another box, run
  `git restore doc/icfp27/paper.pdf doc/icfp27/paper.pdf.sha256`, commit the other outputs that
  changed, and say in the hand-back that `mac-studio` must rebuild the PDF. Until it does, CI
  warns that the PDF may lag its sources.
- For the JCA replay (`jca/agent-collab/replay-all.py`), its failure-injection controls
  (`jca/agent-collab/replay_controls.py`), and its z3 drivers, use the Python
  environment at `~/.venvs/invargent-jca/bin/python3`, built from
  `jca/agent-collab/requirements.txt`. Use `replay_controls.py` for driver control runs instead of
  writing ad-hoc scratch wrappers. The venv is provisioned on both Macs and the three Linux
  boxes. On a box without it, create it with `python3 -m venv ~/.venvs/invargent-jca &&
  ~/.venvs/invargent-jca/bin/pip install -r jca/agent-collab/requirements.txt`. `replay-all.py`
  checks these imports up front and refuses with the missing module names when run under an
  interpreter that lacks them.
  Under the 60 s `-check_timeout` evaluation limit (#279), verdicts, inferred types, Horn export
  counts and ablation reached counts transfer between `macbook-pro` and `minix-amd-linux`, so a
  verdict-only regeneration may run on whichever of the two is free. `rog-nv-linux` and
  `elite-nv-wsl` have not been compared with them: take no published number there until one table
  has been repeated on the box and matches, and take no timing there. Times (including timing-threshold
  counts), before-and-after timings and cells near a wall-clock cap must come from the box named
  in the task part. By default `bench/evaluate.py` gives the main run 180 s, each Horn answer or
  model check 900 s, and each CHC solver 60 s. Its `--recheck` mode always runs on the box that
  wrote `ablation.csv`.
  Run `which z3 golem eld` to check `PATH` before regenerating a solver table, then use
  `bench/evaluate.py --solvers` to select the columns the task calls for. The script skips
  solvers it cannot find. See `bench/README.md` for the pinned versions and setup.
- The pre-sprint compiler some issues compare against is `3804807~1`; it predates Dune and OCaml
  5. #21's last comment gives the recipe for building an old revision, should you need one. Build
  it under `@@SCR@@/`, never in the worktree.
