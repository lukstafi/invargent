---
title: "Reproducing the instrumented runs of thesis reviews 34, 35, 39, and 40"
date: 2026-12-14
---

`jca/agent-collab/replay-all.py` skips every check that needs a patched compiler, an older revision, a code mutant, or a standalone OCaml numeric driver.
This companion note inventories the drivers, patches, mutations, and pinned revisions for thesis reviews 34, 35, 39, and 40, records exact patch applicability and build controls, reports every reproduced run—including review 35's budgets of 40 and 10,000—and separates the current compiler (`00fcde94`) into its own column.
The historical review files (`thesis-review-34.*`, `35.*`, `39.*`, `40.*`), their patches, and their `.gadt` fixtures remain untouched.
`jca/agent-collab/replay_instrumented.py` implements the repeatable recipe, and `jca/agent-collab/replay_instrumented_test.py` tests its guards and rewriter under `replay-all.py`.

## Inventory of drivers, revisions, patches, and mutations

| Review | Driver | Pinned revision | Comparison revisions | Diagnostic patches (in order) | Experimental mutants / OCaml driver |
| --- | --- | --- | --- | --- | --- |
| 34 | `thesis-review-34.py` | `72c1ec3c` | `--original` `772b9b45`, `--before` `4fd76e54` | `22-trace`, `23-interface`, `24-feedback`, `26-guard`, `34-keys` | `--unchecked`: replace `admits_key_query query sig_cn t scheme loc` with `true` in `src/Infer.ml` |
| 35 | `thesis-review-35.py` | `b56ec02e` | `--before` `72c1ec3c` | `22-trace`, `23-interface`, `24-feedback`, `26-guard`, `35-admission` | `--circular`: add every other pending probe's `extend` facts to each `certify` check in `src/Infer.ml` |
| 39 | `thesis-review-39.py` | `ea0cf2ca` | `--before` `e3b13486` (and `4785b905` in §supplier) | `22-trace`, `39-trace` | `--input-mutant`: set `keys = vars_of_list slots`, omit `same_inputs`; `--witness-mutant`: pass `~witnesses:VarSet.empty`; `--numeric-driver`: `thesis-review-39-numeric.ml` as `src/JointOracle.native` |
| 40 | `thesis-review-40.py` | `f11480e4` | `--before` `ea0cf2ca`, `--unconditional` `de5fd6ad` | `--rows`: `40-rows` on `ea0cf2ca`; `--old-trace`: `22-trace` + `39-trace` on `ea0cf2ca`; `--trace`: `22-trace` + `39-trace` on `f11480e4` | `--numeric-driver`: `thesis-review-39-numeric.ml` as `src/JointOracle.native` (built on `f11480e4` and `ea0cf2ca`) |

Full 40-character commit SHAs are pinned in `PINNED_REVISIONS` inside `jca/agent-collab/replay_instrumented.py`.
Every build exports its revision with `git archive` into a fresh scratch directory outside the repository worktree, applies any patches to the raw historical source, applies any code mutation, applies the mechanical OCaml 5 compatibility edits from `ae3b6fd` (`Pervasives.` $\to$ `Stdlib.`, `Array.create` $\to$ `Array.make`, `String.capitalize` / `String.uncapitalize` $\to$ `_ascii`, and identifier `nonrec` $\to$ `nonrecursive_branch` outside comments, strings, and character literals), and compiles with `ocamlbuild -r -use-ocamlfind -pkg num`.

## Patch applicability, build boundary, and fixture-syntax boundary

Three distinct failure classes separate historical reproduction from current-tree drift:

1. **Exact patch applicability (strict zero-fuzz `git apply` and `patch -p1 --fuzz=0`).**
   Every patch applies with zero fuzz at its pinned revision, and every patch is inapplicable against current `HEAD` (`00fcde94`):

   | Target build | Revision | Patches applied | Strict `git apply` outcome | Exact hunk offsets |
   | --- | --- | --- | --- | --- |
   | `72c1ec3-trace` | `72c1ec3c` | `22`, `23`, `24`, `26`, `34-keys` | `reproduced_with_offset` | `22`: +26/+39/+39/+39; `23`: +38; `24`: +28/+46; `26`: +22; `34-keys`: 0 |
   | `b56ec02-trace` | `b56ec02e` | `22`, `23`, `24`, `26`, `35-admission` | `reproduced_with_offset` | `22`–`26`: same offsets; `35-admission`: 0 |
   | `ea0cf2c-trace` | `ea0cf2ca` | `22`, `39-trace` | `reproduced_with_offset` | `22`: +26/+39/+39/+39; `39-trace`: 0 (`Infer.ml` and `NumS.ml`) |
   | `ea0cf2c-rows` | `ea0cf2ca` | `40-rows` | `reproduced` | `40-rows`: 0 |
   | `f11480e-trace` | `f11480e4` | `22`, `39-trace` | `reproduced_with_offset` | `22`: +26/+39/+39/+39; `39-trace`: 0 (`Infer.ml`), +48 (`NumS.ml`) |
   | `HEAD` (all 8 patches individually) | `00fcde94` | each of the 8 patches | `inapplicable_patch` | `src/Invariants.ml` and `src/NumS.ml` no longer exist; `src/Infer.ml` hunks do not match |

2. **OCaml 5.5.1 build boundary (`build_failure` control).**
   All ten pinned revisions predate `ae3b6fd`.
   Compiling an unmodified export of `72c1ec3c` on OCaml 5.5.1 without the compatibility rewrite fails immediately (`build_failure`, exit 2):
   `File "src/Aux.ml", line 33, characters 51-61: Error: Unbound module Pervasives`.
   With the lexical OCaml 5 compatibility rewrite applied after patching, all 18 historical controls, patched builds, mutants, and `JointOracle.native` drivers compile with exit 0.

3. **Post-#158 fixture-syntax drift (`input_syntax_drift`).**
   Commit `c1a1ce11` (*Audit numeric fixtures and exercise mixed checker obligations*, 2026-12-04) migrated 9 of the 13 `.gadt` files read by reviews 34, 35, 39, and 40 from `Num`/`num` syntax to `Integer`/`int` syntax (`capped_climb`, `staged_result_keys`, `separated_result_keys`, `tied_result_keys`, `scaled_result_key`, `fixed_result_input`, `fractional_guard_result`, `switched_result_band`, and `interior_result_key`, also renaming `k` to `x` in `scaled_result_key` and `interior_result_key`).
   Passing the current worktree's `jca/agent-collab/` directly to the pre-#158 historical compilers triggers an immediate type mismatch (`Integer nXX` vs `Num c`) on every migrated file—not a changed compiler verdict.
   Staging the pre-migration `.gadt` snapshot from `d2300500` (`c1a1ce11~1`) alongside the drivers in an isolated scratch directory restores the exact inputs the four reviews describe.

## Review 35 budgets 2, 40, and 10,000 on `separated_result_keys.gadt`

`thesis-review-35.py` checks `separated_result_keys.gadt` only at `-iterations_timeout 2`, whereas `thesis-review-35.md` §conditional states that budgets 2, 40, and 10,000 all fail with no proposal licensed in the final two-key trial.
To verify that claim directly, only `-iterations_timeout` was varied across `{2, 40, 10000}` while every other flag remained fixed (`-no_sig -no_ml -no_verif`, both plain and with `-full_annot`, environment `JCA_TRACE_DEMAND=1 JCA_TRACE_LIVE_GUARD=1`, timeout 180 s per run, pre-migration fixture `d2300500`).

| Build (`b56ec02e`) | Annotation flag | Budgets tested | Exit codes | Error | `KEY_COUNT` sequence | `ADMISSION_ROUND` sequence | True `JUMP`s | Trace events (`b=2 / 40 / 10000`) | Diff `2` vs `40` | Diff `40` vs `10000` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `b56ec02-control` | plain | 2, 40, 10000 | 2, 2, 2 | `Type mismatch` (`Num 0` vs `Bool`) | none (unpatched) | none (unpatched) | 0 | 0 / 0 / 0 | 0 lines | 0 lines |
| `b56ec02-control` | `-full_annot` | 2, 40, 10000 | 2, 2, 2 | `Type mismatch` (`Num 0` vs `Bool`) | none (unpatched) | none (unpatched) | 0 | 0 / 0 / 0 | 0 lines | 0 lines |
| `b56ec02-trace` | plain | 2, 40, 10000 | 2, 2, 2 | `Type mismatch` (`Num 0` vs `Bool`) | `0`×8, `1`×4, `2`×2 | `0 1`, `0 1`, `0 2` | 0 | 50 / 54 / 54 | 89 diff lines (`n=3`) | **0 lines (byte-identical)** |
| `b56ec02-trace` | `-full_annot` | 2, 40, 10000 | 2, 2, 2 | `Type mismatch` (`Num 0` vs `Bool`) | `0`×8, `1`×4, `2`×2 | `0 1`, `0 1`, `0 2` | 0 | 50 / 54 / 54 | 89 diff lines (`n=3`) | **0 lines (byte-identical)** |

Raising `-iterations_timeout` from 2 to 40 lets the first two unkeyed trials (both before the first `KEY_COUNT` trial) each advance one extra pass (`TRACE enter 3`, `DEMAND 3 ...`, `TRACE update 3`, `LIVE_GUARD ...`).
Those two extra passes add 4 `TRACE enter/update` lines (`50` $\to$ `54`), 2 `DEMAND 3` lines, and 2 `LIVE_GUARD` blocks (89 unified-diff lines at default 3-line context), and both unkeyed trials still fail their guard checks.
Every keyed trial is unchanged across budgets 2, 40, and 10,000, and the final two-key trial ends on pass 2 with `ADMISSION_ROUND 0 2` (zero proposals licensed, two pending) and zero induction jumps.
From budget 40 to budget 10,000 the complete diagnostic streams are byte-identical in both annotation modes.
Meanwhile, `bands_exact` (`l = 0` written in the package) and `bands_live` (numeric arm body `0`) both compile, match their Z3 signatures, and pass at budget 40 inside `thesis-review-35.py`.

## Captured traces and counts backing each review's claims

- **Review 34 (`72c1ec3-trace`, `-full_annot`, budget 2 unless noted):**
  - `plain`, `reflected`, `doubled`: exit 0, `RESULT_KEY run ...`, `TRACE update 2` followed by `KEY_ADMISSION true`, zero true `JUMP`s.
  - `missing` (`| Z -> 2`): exit 2 (`Type mismatch`), `RESULT_KEY run n1268`, `KEY_ADMISSION false`, zero true `JUMP`s.
  - `signed` (`signed_result_key.gadt`): exit 2 at budgets 2, 40, and 10,000; traces across all three budgets are **byte-identical** (`byte_identical_2_40 = true`, `byte_identical_2_10000 = true`), emitting both `RESULT_KEY run -n2270` (×6) and `RESULT_KEY run n2270` (×6), zero `KEY_ADMISSION`, zero true `JUMP`s.
  - `capped_climb.gadt` at budget 9: `JUMP 8 true` with `+ 20 STORED`, followed by `JUMP 9 true` with empty `DEMAND 9  STORED`.
  - `--original` (`772b9b4-control`) on `capped_climb.gadt`: default and `-iterations_timeout 40` fail with `Answers do not converge`; `-iterations_timeout 35 -convergence_step 24` exits 0.
  - `--before` (`4fd76e5-control`) on `punctured_key.gadt`: rejects with `Type mismatch`.
  - `--unchecked` (`72c1ec3-unchecked`) on `missing`: accepts with narrowed domain (`live`) and raises an OCaml `Assert_failure` at runtime.

- **Review 35 (`b56ec02-trace`, `-full_annot`, budget 2):**
  - `signed`: exit 0, `KEY_COUNT` ends in `2, 2`, `ADMISSION_ROUND 2 0`.
  - `stage`: exit 0, `ADMISSION_ROUND` sequence `0 1`, `1 1`, `1 0` (two productive rounds licensing the second key on the first's facts).
  - `extra`: exit 0, `KEY_COUNT` tries `3, 3` then retries with `2, 2`; `ADMISSION_ROUND` sequence `2 1`, `0 1`, `2 0`.
  - `circle`: exit 2, `ADMISSION_ROUND` sequence `0 1`, `0 1`, `0 2`.
  - `--before` (`72c1ec3-control`) on `signed`: rejects with `Type mismatch`.
  - `--circular` (`b56ec02-circular`) on `circle`: accepts with `circle`'s signature and raises an OCaml `Assert_failure` at runtime.

- **Review 39 (`ea0cf2c-trace`, `ea0cf2c-control`, `JointOracle.native`):**
  - `JointOracle.native` (`ea0cf2c-control` and `ea0cf2c-trace`): all **780** quantified arithmetic problems agreed—**768** randomly generated problems compared against Z3 plus **12** hand-specified boundary cases (**384** satisfiable across the combined set)—and all 4 hinge dimensions (`d = 1..4`) retained `0` (`sat`) and excluded `1` (`unsat`).
  - `--problem 548` on `ea0cf2c-trace/JointOracle.native`: prints `refuting cases projected 1` and agrees `unsat` (confirming review 39 §elimination's single-projection shortcut).
  - `ea0cf2c-trace` on programs (budget 2): `tied` (`TUPLE 4 true`, projected `1`), `scaled` (`TUPLE 3 true`, projected `1`), `hinged` (`TUPLE 4 true`, projected `1`) all exit 0 with `max(TRACE enter) = 2`; `fixed` (`TUPLE 1 false`, projected `0`), `private` (`TUPLE 2 false`, projected `0`), `fractional` (`TUPLE 1 false`, projected `0`) all exit 2 with `max(TRACE enter) = 2`; `interior` exits 2 with `TRACE fail 1` and no `TUPLE` line; `interior_exact` exits 0 at pass 2.
  - `double_hinged_result_keys.gadt` (`--double-hinge`): compiles at budget 2, matches Z3 contract over `Int` and `Real`, and passes all 121 native OCaml executions at width 5.
  - `--before` (`e3b1348-control`) at budget **10,000** on `tied` and `scaled`: both reject with `Type mismatch` (`Num 0` vs `Bool`).
  - `4785b90-control` on `interior_exact` (review 39 §supplier): rejects at budget 2 (`Type mismatch`, `Num 0` vs `Bool`), before `a810765` added opposing-arm simplification.
  - `--input-mutant` on `fixed` and `--witness-mutant` on `private`: both accept and hit the compiler-generated `-> assert false` line at runtime.

- **Review 40 (`ea0cf2c-rows`, `ea0cf2c-trace`, `f11480e-trace`, `de5fd6a-control`, `JointOracle.native`):**
  - `--rows` (`ea0cf2c-rows`): both client orders (`01` and `10`) emit an 8-row `NUMROWS` block on pass 1; the first client's admission has **0** premise atoms (unconditional) and the second client's has **6** premise atoms, strictly contained in a deeper guard row's premise.
  - `--old-trace` (`ea0cf2c-trace`) on `interior_result_key.gadt` at budgets **2** and **10,000**: both exit 2 with the exact 14-attempt event sequence `[("enter","0"), ("update","0"), ("enter","1"), ("fail","1")] * 14` and no `TUPLE` line.
  - `--trace` (`f11480e-trace`) on `interior_result_key.gadt` and its flag-swapped order at budget 2: both exit 0 with `("update", "2")` and `TUPLE <n> true`.
  - `--unconditional` (`de5fd6a-control`) on `reverse_constant`: rejects with `numerical abduction failed`.
  - `--before` (`ea0cf2c-control`, budget 2): `old_definition`, `old_separate`, `old_one` exit 0; `old_constant` rejects with `numerical abduction failed`; `old_attached` and `old_zero` reject with `Type mismatch`.
  - `--numeric-driver` (`f11480e-control`, `f11480e-trace`, and `ea0cf2c-control` `JointOracle.native`): all **55** numeric checks pass (6 rational grids at width 2, 7 closed guard widths).

## Negative controls and stale-output isolation

To ensure a missing patch or stale output cannot masquerade as a completed run:

| Control | Setup | Observed result | Outcome |
| --- | --- | --- | --- |
| Missing `40-rows` patch | `thesis-review-40.py --rows ea0cf2c-control` | Exit 1 (`AssertionError: ('01', '')`) | `negative_control_passed` |
| Missing `22`+`39` patches (`--trace`) | `thesis-review-40.py --trace f11480e-control` | Exit 1 (`AssertionError` on `("update", "2")`) | `negative_control_passed` |
| Missing `22`+`39` patches (`--old-trace`) | `thesis-review-40.py --old-trace ea0cf2c-control` | Exit 1 (`AssertionError` on 14-attempt sequence) | `negative_control_passed` |
| Missing `22`–`26`+`34` patches | `72c1ec3-control` on `punctured_key.gadt` (and `--trace` driver check) | 0 `RESULT_KEY` / `KEY_ADMISSION` lines; driver exits 1 | `negative_control_passed` |
| Missing `22`–`26`+`35` patches | `b56ec02-control` on `staged_result_keys.gadt` | 0 `ADMISSION_ROUND` / `KEY_COUNT` lines | `negative_control_passed` |
| Missing `22`+`39` patches | `ea0cf2c-control` on `tied_result_keys.gadt` and `JointOracle` on problem 548 | 0 `TUPLE` lines; 0 `refuting cases projected` lines | `negative_control_passed` |
| Unmutated controls for mutants | `72c1ec3-control` on `missing`; `b56ec02-control` on `circle`; `ea0cf2c-control` on `fixed`, `private` | All reject with `Type mismatch` (exit 2); driver mutant checks fail | `negative_control_passed` |
| Raw OCaml 5.5.1 build without compat | `72c1ec3c` without `ae3b6fd` rewrite | Exit 2 (`Error: Unbound module Pervasives` in `src/Aux.ml`) | `build_failure` (expected) |
| Stale `.ml` without `-overwrite_ml` | Pre-populate `plain.ml` with sentinel, run `72c1ec3-control -iterations_timeout 2 -no_verif plain.gadt` | Compiler exits 0 with `File ... not generated, use option -overwrite_ml`; sentinel `.ml` stays intact | `negative_control_passed` |

The stale-output control confirms why every run in `replay_instrumented.py` uses a fresh per-case `TemporaryDirectory` verified by `assert_fresh_output_dir`: without `-overwrite_ml`, a pre-existing `.ml` file survives silently across a successful compilation.

## Outcome matrix

Historical runs use pre-migration fixtures (`d2300500`) under explicit wall-clock caps on `macbook-pro` (OCaml 5.5.1, Z3 5.4.1; shared host, so timings are omitted as non-measurements).
The rightmost column reports the current compiler at `00fcde94` (`-check_timeout 60000`) separately.

| Review | Historical revision & variant | Patches / mutation | Input / driver leg | Budget (`-iterations_timeout`) | Historical outcome | Current compiler (`00fcde94`) comparison |
| --- | --- | --- | --- | --- | --- | --- |
| 34 | `72c1ec3-control` + `--original 772b9b4` + `--before 4fd76e5` + `72c1ec3-trace` + `72c1ec3-unchecked` | `22`–`26`+`34-keys`; `unchecked` mutant | `thesis-review-34.py` (all flags) | 2 (`signed` trace: 2, 40, 10000; `capped_climb`: default, 40, 35+step 24, 9) | `reproduced` (exit 0) | Patches: `inapplicable_patch`. `replay-all.py`: 18 programs, 14 differ (`punctured_key`/`signed_result_key` unmigrated `Num` vs `Integer`). `examples/capped_climb.gadt` at budget 9: exits 0. |
| 35 | `b56ec02-control` + `--before 72c1ec3` + `b56ec02-trace` + `b56ec02-circular` | `22`–`26`+`35-admission`; `circular` mutant | `thesis-review-35.py` (all flags) | 2 (`bands_exact`, `bands_live`: 40) | `reproduced` (exit 0) | Patches: `inapplicable_patch`. `replay-all.py`: 16 programs, 12 differ (post-#74 `-> True` type mismatch + `Integer` signatures). `examples/staged_result_keys.gadt`: rejects (`Unavailable_key`). |
| 35 | `b56ec02-control` & `b56ec02-trace` | none / `22`–`26`+`35-admission` | `separated_result_keys.gadt` (plain & `-full_annot`, fixed `-no_sig -no_ml -no_verif`) | **2, 40, 10000** | `reproduced` (all exit 2, `ADMISSION_ROUND 0 2`, 0 jumps; `40` and `10000` byte-identical) | `jca/agent-collab/separated_result_keys.gadt` (b=2,40,10000): rejects immediately (`Integer` vs `Bool`, #74). `examples/separated_result_keys.gadt` (`assert false`, b=2,40,10000): rejects (`Unavailable_key`). |
| 39 | `ea0cf2c-control` & `ea0cf2c-trace` (`JointOracle.native`) | none / `39-trace` | `thesis-review-39.py --numeric-driver` (768 Z3-checked + 12 boundary = 780 problems + `d=1..4`, plus `--problem 548`) | n/a | `reproduced` (780/780 agreed, 384 sat; problem 548: `refuting cases projected 1`) | `39-trace`: `inapplicable_patch` (`NumS.ml` split into `NumLogic`/`NumQuery`). |
| 39 | `ea0cf2c-control` + `ea0cf2c-trace` + `ea0cf2c-input-mutant` + `ea0cf2c-witness-mutant` | `22`+`39-trace`; input & witness mutants | `thesis-review-39.py` base + `--trace` + mutants + `--double-hinge` | 2 | `reproduced` (exit 0; 121-point grid passed) | `replay-all.py`: 10 programs, 5 differ (`-> True` under #74; `hinged`/`double_hinged` unmigrated `Num`). `examples/tied_result_keys`, `scaled_result_key`, `fractional_guard_result`: accept (exit 0; `fractional` changed from `ea0cf2c` rejection after review 41). `examples/fixed_result_input`: rejects (`Unavailable_key`). |
| 39 | `e3b1348-control` (`--before`), `ea0cf2c-control`/`trace` (`--interior`), `4785b90-control` | none / `22`+`39-trace` | `old_tied`, `old_scaled`; `interior_exact`, `interior` | 10000 (`--before`); 2 (`--interior`, `4785b90`) | `reproduced` (combining all flags under one 600 s cap hit `timeout` because `interior` runs ~99 s per invocation; each leg passes cleanly under its own cap) | `examples/switched_result_band.gadt`: accepts (`InvarGenTTest.ml`). |
| 40 | `ea0cf2c-rows`, `f11480e-trace`, `ea0cf2c-trace`, `f11480e-control` (`JointOracle.native`) | `40-rows`; `22`+`39-trace` | `thesis-review-40.py` `--rows`, `--trace`, `--old-trace`, `--numeric-driver` | 2 (`--old-trace`: 2 and 10000) | `reproduced` (exit 0 on every leg; 55/55 numeric checks; 14-attempt sequence on `ea0cf2c-trace`) | Patches: `inapplicable_patch`. `replay-all.py`: 8 programs, 6 differ (`-> True` under #74; `constant` signatures use `Integer`). |
| 40 | `f11480e-control` + `--chains` + `de5fd6a-control` (`--unconditional`) + `ea0cf2c-control` (`--before`) | none | `thesis-review-40.py --compiler` + `--chains` + `--unconditional` + `--before` (each `--before` case checked individually) | 2 | `reproduced` (combining `--compiler --chains --unconditional --before` under one 300 s cap hit `timeout` after `first_repair_reverse_constant` because `old_attached` and `old_zero` take ~100 s each; splitting `--before` passes every case) | `examples/interior_result_key.gadt` and `examples/guarded_client_key.gadt` (`assert false` + `Integer`/`x`): both accept and check at budget 2 (exit 0). |
| 34–40 | Historical compilers on `HEAD` `jca/agent-collab/*.gadt` | none / patched | `staged_result_keys`, `separated_result_keys`, `tied_result_keys`, `capped_climb`, etc. | 2, 40, 10000 | `input_syntax_drift` (`Type mismatch: Integer nXX vs Num c` from `c1a1ce11`) | Current compiler expects `Integer` syntax on those 9 migrated fixtures. |

## Repeatable recipe

Run the recipe against an isolated scratch directory outside the worktree (using the JCA Python environment):

```sh
SCRATCH=/tmp/invargent-r34-40-replay

# 1. Check strict zero-fuzz patch applicability on pinned revisions and HEAD
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay_instrumented.py \
  --check-patches

# 2. Build all 18 historical controls, patched builds, mutants, and JointOracle drivers
#    (add --raw-nocompat to include the expected OCaml 5.5.1 build-failure control)
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay_instrumented.py \
  --work-dir "$SCRATCH" --build --raw-nocompat

# 3. Run any review (34, 35, 39, 40, or all) with explicit time bounds,
#    including review 35's budgets 2, 40, and 10,000, negative controls,
#    and the separate current-compiler comparison column
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay_instrumented.py \
  --work-dir "$SCRATCH" --run --review 35 --negative-controls \
  --current-compiler _build/install/default/bin/invargent \
  --timeout 300 --json "$SCRATCH/report.json"

# 4. Run the fast unit tests (also executed automatically by replay-all.py)
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay_instrumented_test.py
```

On a shared host, wrap steps 2 and 3 in the host's CPU slot lock and run one review per invocation (`--review 34`, `--review 35`, `--review 39`, `--review 40`) so each batch finishes well within a short-batch slot.

### Failure-injection controls on a historical build

`replay_controls.py` injects a failure into one compile of a driver and prints the driver's report beside the injection. To aim it at a historical compiler, build one control with `build_spec`, stage the drivers beside the pre-migration fixtures with `stage_collab_dir`, and pass the staged driver by path. The driver then reads the fixtures its revision accepted, and `replay_controls.py` runs it from the staging directory.

```sh
SCRATCH=/tmp/invargent-r39-controls
~/.venvs/invargent-jca/bin/python3 - "$SCRATCH" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, "jca/agent-collab")
import replay_instrumented as ri
scratch = Path(sys.argv[1])
spec = next(s for s in ri.BUILD_SPECS if s["name"] == "ea0cf2c-control")
record = ri.build_spec(spec, scratch / "builds")
if record["status"] not in ("reproduced", "reproduced_with_offset"):
    sys.exit(f"build failed: {record}")
ri.stage_collab_dir(scratch / "stage")
PY
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay_controls.py \
  --compiler "$SCRATCH/builds/ea0cf2c-control/_build/src/InvarGenT.native" \
  --mode tamper --tamper-on always --program double --expect-differs \
  --no-contract-options --driver-arg=--double-hinge --timeout 600 \
  "$SCRATCH/stage/thesis-review-39.py"
```

Run it from the repository root. The first command replaces any earlier build of the control and any earlier staging directory. Choose the build in `BUILD_SPECS` whose revision the driver's `replay_support.guard` names. Here the tampered compile of `double` exits 3 when OCaml runs its output. `--expect-differs` makes `replay_controls.py` exit 1 unless the report lists that compile among the programs whose behaviour differs; without it, the exit status says only that the injection took effect. The option does not read the reason, so check it in the report: `double` should be the one program that differs from `ea0cf2c`, with `ocaml exited with 3`. `--no-contract-options` stops `replay_controls.py` from appending the options the guard lists (`--interior` and `--double-hinge`), so `--driver-arg` passes `--double-hinge` alone.
