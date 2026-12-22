---
title: "Detecting missing denominator clearing in review 41's native-payload check"
date: 2026-12-14
---

Review 41 checks whether an uncovered guard region still contains an integer value of a designated observed payload (`jca/agent-collab/thesis-review-41.md#native`).
In the compiler at revision `581f479fcb63301ed47bd89a109b259359c9ed83` (`src/NumS.ml`, `integer_observation_possible`), and in the current compiler at `d0cacd65efc5f1abc2b37908990a14a32b23cfaa` (`src/NumQuery.ml:156-179`), each projected strict inequality has the form $a p + b d + c \le 0$ with $b > 0$ at infinitesimal positive slack $d = 0^+$, meaning $a p + c < 0$ for an integer $p$.
Before subtracting $1$ to round a strict inequality to a weak one, `tighten` clears the rational denominators of $(a, c)$ by a positive integer multiple via `norm_by_lcd`:

```ocaml
let vs,c,_ = if strict then norm_by_lcd row else row in
let a = try List.assoc (Coord.of_var result) vs with Not_found -> !/0 in
let upper = if strict then minus_num c -/ !/1 else minus_num c in
```

Review 41 noted that its 244 boundary cases never exercised `norm_by_lcd`, because every projected strict row in those boundary cases already arrived with integer coefficients (`jca/agent-collab/thesis-review-41.md:59`).
Removing `norm_by_lcd` (`let vs,c,_ = row in`) leaves all 244 boundary cases and all 44 compact-family checks producing the same printed `(rational, integer)` verdicts, on both `581f479` and `d0cacd65`.
Unlike the 244 boundary cases, the compact family can still send fractional strict rows into `integer_observation_possible`—for example, at `den = 3` with `midpoints[:-1]` ($i = 1/3$, $k = 1/4$), the refutation cell gives $-1/12 < p < 7/12$, and on `d0cacd65` after $p = 1$ escapes, `check_common_result` invokes `realized` on that refutation cell while computing `none_covered` (`src/NumQuery.ml:304-309`).
Because the two-column driver prints only `Covered` versus `Uncovered` and discards `none_covered`, its printed verdicts on all 44 compact-family checks still agree even when a fractional strict row enters that calculation.
This companion note characterizes when omitting `norm_by_lcd` loses integer witnesses and when it flips the overall verdict, isolates the variable-row failure from slack-only constant rows, and documents the extended replay in `jca/agent-collab/thesis-review-41.py`, the current-revision driver `jca/agent-collab/thesis-review-41-numeric-current.ml`, and the unit tests in `src/NumLogicTest.ml`.
The historical review files (`thesis-review-41.md`, `thesis-review-41.html`, `thesis-review-41.lean`, and `thesis-review-41-numeric.ml`) remain untouched.

## Exact effect of omitting denominator clearing

Let a projected strict row after dropping the slack variable $d$ be $a p + c < 0$, with $a, c \in \mathbb{Q}$ and $p \in \mathbb{Z}$.
Write $D = \operatorname{lcm}(\operatorname{den}(a), \operatorname{den}(c)) \in \mathbb{Z}_{>0}$, where $\operatorname{den}(q)$ is the positive denominator of $q$ in lowest terms.
Then $D a, D c \in \mathbb{Z}$.

1. **With `norm_by_lcd` (reference).**
   Multiplying by $D > 0$ turns $a p + c < 0$ into $(D a) p + (D c) < 0$.
   Because $D a$, $D c$, and $p$ are integers, the strict inequality holds if and only if $(D a) p + (D c) \le -1$, equivalently
   $$a p + c \le -\frac{1}{D}.$$
   Passing $(D a, -D c - 1)$ to `intersect_integer_bound` (`src/NumLogic.ml:2469-2473`) gives the exact integer constraint:
   - for $a > 0$, $p \le \lfloor (-D c - 1)/(D a) \rfloor = \lceil -c/a \rceil - 1$;
   - for $a < 0$, $p \ge \lceil (-D c - 1)/(D a) \rceil = \lfloor -c/a \rfloor + 1$;
   - for $a = 0$, feasible if and only if $D c \le -1$, i.e., $c < 0$.

2. **Without `norm_by_lcd` (mutant).**
   Subtracting $1$ directly from $-c$ passes $(a, -c - 1)$ to `intersect_integer_bound`, enforcing
   $$a p + c \le -1.$$
   Because $D \ge 1$, we always have $-1 \le -1/D < 0$.
   Every integer $p$ satisfying the mutant's bound therefore satisfies the exact bound; the mutant can never return `sat` on an `unsat` guard.
   Instead, omitting `norm_by_lcd` over-tightens the row whenever $D > 1$, so that single row loses every integer $p$ in the strip
   $$-1 < a p + c < 0.$$
   Losing an integer in that strip flips the overall integer verdict from `sat` (`Uncovered`) to `unsat` (`Covered`) if and only if the reference has at least one feasible integer and **every** uncovered cell loses all of its integer witnesses under the over-tightened rows.
   When another integer survives outside the strip—as in the distance-2 controls `[-2, 0)` (losing $p = -1$ while retaining $p = -2$) and `(0, 2]` (losing $p = 1$ while retaining $p = 2$)—the overall verdict stays `sat`.
   In the numeric queries (`NumS.common_result_possible ~integer_result` at `581f479`, and `NumQuery.common_result_check` at `d0cacd65`; `NumQuery.common_result_possible` at `src/NumQuery.ml:321-325` is rational-only), flipping `sat` to `unsat` establishes false coverage of an inhabited integer guard.
   Concluding that a compiled program reaches and unsafely erases a guarded arm requires the additional soundness premises stated in `jca/agent-collab/thesis-review-41.md:53` (a terminating execution satisfying the package at every admitted rational key, with a runtime integer payload).

### Integer open endpoints and the threshold $|a| < 1$

Suppose $a \ne 0$ and the open endpoint $p_0 = -c/a$ is an integer.
Write $|a| = u/v$ with $u, v \in \mathbb{Z}_{>0}$ and $\gcd(u, v) = 1$, so $c = -a p_0$.

- **Upper orientation ($a = u/v > 0$, constraint $p < p_0$).**
  The reference bound is $p \le p_0 - 1$.
  The mutant enforces $(u/v)(p - p_0) \le -1$, i.e.,
  $$p \le \left\lfloor p_0 - \frac{v}{u} \right\rfloor = p_0 - \left\lceil \frac{v}{u} \right\rceil.$$
  If $u \ge v$ (so $a \ge 1$), then $\lceil v/u \rceil = 1$ and the mutant agrees with the reference.
  If $v > u$ (so $0 < a < 1$), then $\lceil v/u \rceil \ge 2$ and the mutant falsely excludes every integer $p \in \{p_0 - \lceil v/u \rceil + 1, \dots, p_0 - 1\}$.
- **Lower orientation ($a = -u/v < 0$, constraint $p > p_0$).**
  The reference bound is $p \ge p_0 + 1$.
  The mutant enforces $-(u/v)(p - p_0) \le -1$, i.e.,
  $$p \ge \left\lceil p_0 + \frac{v}{u} \right\rceil = p_0 + \left\lceil \frac{v}{u} \right\rceil.$$
  For $0 < |a| < 1$, the mutant falsely excludes every integer $p \in \{p_0 + 1, \dots, p_0 + \lceil v/u \rceil - 1\}$.

### Separating the variable row from slack-only constant rows

In an uncovered region of `NumS.common_result_possible ~integer_result` (`581f479`) or `NumQuery.common_result_check` (`d0cacd65`), each strict inequality enters from `escape` with slack coefficient $1$, and `solve` stores bounds solved for their leading variable (`unsolve`, `src/NumLogic.ml:647-657`).
Because `norm_by_gcd` (`src/NumLogic.ml:554-569`) returns a row unchanged whenever its leading coefficient is $\pm 1$, any row whose leading variable is the slack $d$ keeps its fractional payload coefficient $a$ and constant $c$ intact into `tighten`.

Why review 41's 244 boundary cases missed the mutation follows directly.
Each boundary case wrote `k = 0 ∧ 2 i = a` (or `b`) with `i = l`, so `escape` produced $2 l + d \le a$ or $a + d \le 2 l$.
Eliminating $l$ against `value = l` yielded $d + 2 p - a \le 0$ ($a_{\text{coeff}} = 2$), and eliminating against `value = 2 l` yielded $d + p - a \le 0$ ($a_{\text{coeff}} = 1$).
In every case both coefficients were already integers, so `norm_by_lcd` was a no-op.

When a strict row $a p + d + c \le 0$ ($a > 0$, open endpoint $p_0 = -c/a$) is paired with a closed lower bound $L \le p$, Fourier–Motzkin elimination on the hidden coordinates also produces the slack-only constant row $0 \cdot p + d - d_{\max} \le 0$ with
$$d_{\max} = a (p_0 - L).$$
Without `norm_by_lcd`, `tighten` rejects that constant row on its own whenever $d_{\max} < 1$ (since `upper = d_max - 1 < 0`).
In particular, on $[-1, 0)$ with $a = 1/2$, we have $d_{\max} = 1/2 < 1$, so the mutant fails on both the constant row $0 \cdot p - 1/2 < 0$ and the variable row $(1/2) p < 0$.

To isolate the variable row so that every constant slack row passes the mutant unchanged, we need $d_{\max} \ge 1$ while keeping the unique feasible integer at $p_0 - 1$ (requiring $p_0 - 2 < L \le p_0 - 1$) and $a < 1$.
Together these inequalities force $a > 1/2$, whose simplest rational (smallest positive denominator) is $a = 2/3$, paired with $p_0 - L = 3/2$.
Taking $p_0 = 0$ and $L = -3/2$ gives
$$d_{\max} = \frac{2}{3} \cdot \frac{3}{2} = 1,$$
so the eliminated slack-only row is $0 \cdot p + d - 1 \le 0$ (integer constant $-1$, unaffected by `norm_by_lcd`).
Direct instrumentation of `tighten` on both `581f479` and `d0cacd65` confirmed that the only non-integer strict row reaching `tighten` on this input is `(a = 2/3, c = 0)` (upper) and `(a = -2/3, c = 0)` (lower).

The same construction isolates a fractional constant alone ($a = \pm 1, c = -1/2$, catching a partial mutant that clears only $a$): on $[-1/2, 1/2)$ with $p < 1/2$, the unique integer is $p = 0$ and $d_{\max} = 1 \cdot (1/2 - (-1/2)) = 1$.

## Extended replay and independent derivations

`jca/agent-collab/thesis-review-41.py` now defines `denominator_clearing_cases()`, verified independently in Z3 (`verify_denominator_clearing_spec()`, which runs even without `--driver`) via quantifier elimination of $k$ on the original admission and postcondition formulas.
All 31 cases share postcondition `k ≤ -1` and baseline admission `k = -1`, organized into four two-orientation families:

| Family | Strict row (both orientations) | Targeted strict cases (ref $\to$ mut) | Controls (ref $=$ mut) |
| --- | --- | --- | --- |
| 1. Isolated variable row ($d_{\max} = 1$, $p_0 = 0$) | $\pm\frac{2}{3} p < 0$ (`value = 3 l`, refute `2 i = 0`) | $[-3/2, 0)$ and $(0, 3/2]$ (`sat sat` $\to$ `sat unsat`) | Closed $[-3/2, 0]$, $[0, 3/2]$, $\{0\}$ (`sat sat`); strict $\{0\}$ (`unsat unsat`); open-both $(-1, 0)$, $(0, 1)$ (`sat unsat`); distance-2 $[-2, 0)$, $(0, 2]$ (`sat sat`) |
| 2. Minimal denominator 2 (integer-only input, $p_0 = 0$) | $\pm\frac{1}{2} p < 0$ (`value = 2 l`, refute `i = 0`) | $[-1, 0)$ and $(0, 1]$ (`sat sat` $\to$ `sat unsat`) | Closed $[-1, 0]$, $[0, 1]$ (`sat sat`); open-both $(-1, 0)$, $(0, 1)$ (`sat unsat`); distance-2 $[-2, 0)$, $(0, 2]$ (`sat sat`) |
| 3. Nonzero integer endpoint ($p_0 = 1$, both $a, c$ fractional) | $\frac{1}{2} p - \frac{1}{2} < 0$ and $-\frac{1}{2} p + \frac{1}{2} < 0$ (`value = 2 l`, refute `i = 1/2`) | $[0, 1)$ and $(1, 2]$ (`sat sat` $\to$ `sat unsat`) | Strict $\{1\}$ (`unsat unsat`); closed $\{1\}$ (`sat sat`); distance-2 $[-1, 1)$, $(1, 3]$ (`sat sat`) |
| 4. Isolated constant denominator ($d_{\max} = 1$, $p_0 = \pm\frac{1}{2}$) | $p - \frac{1}{2} < 0$ and $-p - \frac{1}{2} < 0$ (`value = l`, refute `i = ±1/2`) | $[-1/2, 1/2)$ and $(-1/2, 1/2]$ (`sat sat` $\to$ `sat unsat`) | Closed $[-1/2, 1/2]$ (`sat sat`); strict $\{1/2\}$ (`unsat unsat`); closed $\{1/2\}$ (`sat unsat`); distance-2 $[-3/2, 1/2)$, $(-1/2, 3/2]$ (`sat sat`) |

Each distance-2 control keeps the open endpoint inside `pre` so `escape` still generates the exact same fractional strict row, while widening the opposite bound so a feasible integer ($p = -2, 2, -1, 3, -1, 1$) survives even the mutant's shifted bound.

### Current-revision driver and unit tests

`jca/agent-collab/thesis-review-41-numeric.ml` targets `581f479`'s `NumS.common_result_possible ~integer_result` API and remains intact for historical replays of reviews 41, 43, and 44.
On current `master`, `NumS` has been split into `NumLogic` and `NumQuery`, and single-integer observation checking lives in `NumQuery.common_result_check` (`src/NumQuery.ml:156-179`, reached through `sorted_point_possible`).
`jca/agent-collab/thesis-review-41-numeric-current.ml` implements the same tab-separated wire protocol against `invargent_shared`: it casts all parsed variables to `Num_sort` for the rational query, then equates one named `Int_sort` coordinate (`VNam (Int_sort, "_obs")`, matching the `VNam (Int_sort, _)` sort of source-program `Integer` indices) to the observed term for `NumQuery.common_result_check`.

A note on variable ordering in `src/NumQuery.ml`: `state_cmp_v` (`src/NumLogic.ml:2398`) reverses `compare`, and `Defs.sort` orders `Int_sort < Num_sort` (`src/Defs.ml:134`).
With a named `Int_sort` coordinate (`VNam (Int_sort, _)`), `state_cmp_v` places the fresh slack `VId (Num_sort, _)` before all named `Num_sort` coordinates and before the named `Int_sort` observation, so `state` eliminates rational intermediaries in terms of the observation and sends the `d`-leading fractional strict row straight into `project_exists`'s `shared` list, matching `581f479` (where both `d` and `result` were `VId (Num_sort, _)` with `d < result`).
With an unnamed `VId (Int_sort, _)` coordinate, `project_exists` solves the projected variable row for `result` (unit coefficient $\pm 1$), turning an integer-endpoint variable row into integer coefficients while leaving non-integer endpoint rows (Family 4) and sub-unit slack bounds ($d_{\max} < 1$) fractional.

`src/NumLogicTest.ml` now also pins these four families directly on `NumQuery.common_result_check` (`integer_observation_possible clears positive denominators before rounding (#696)`).
Separately, the pre-existing test `observations and witnesses keep their numeric sorts` (`src/NumLogicTest.ml:1411`, `doubling the rational observation retains the midpoint`, added with #147) also fails when `norm_by_lcd` is removed from `src/NumQuery.ml:162`, though it couples both endpoints of $(0, 1)$ and the slack bound $d \le 1/2$ in a single case rather than isolating each orientation and $d_{\max} = 1$.

## Revisions and reproduction commands

Every scratch mutant is built outside the repository (kept out of shipped code) by replacing the single line

```ocaml
let vs,c,_ = if strict then norm_by_lcd row else row in
```

with `let vs,c,_ = row in` (in `src/NumS.ml` at `581f479`, and in `src/NumQuery.ml:162` at `d0cacd65`).

### 1. Historical revision `581f479fcb63301ed47bd89a109b259359c9ed83`

Export `581f479` into a scratch directory, apply the mechanical OCaml 5 compatibility substitutions documented in `README.md` (`Pervasives.` $\to$ `Stdlib.`, `Array.create` $\to$ `Array.make`, `String.capitalize`/`uncapitalize` $\to$ `_ascii`, `nonrec` $\to$ `nonrecursive_branch`), copy `jca/agent-collab/thesis-review-41-numeric.ml` to `src/NativeOracle.ml`, and build reference and mutant copies:

```sh
ocamlbuild -r -use-ocamlfind -pkg num src/NativeOracle.native
```

Run the extended replay with both drivers:

```sh
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-41.py \
  --driver "$SCRATCH/rev-581f479/NativeOracle.native" \
  --mutant-driver "$SCRATCH/rev-581f479-mutant/NativeOracle.native"
```

Observed results on `minix-amd-linux` (exit 0):

- 9 finite covers constructed and rechecked;
- 31 denominator-clearing cases verified independently in Z3 (8 mutant-sensitive, 23 controls);
- 244 boundary problems and 44 compact-family checks passed on reference `581f479`;
- mutant `581f479` also passed all 244 boundary problems and all 44 compact-family checks;
- 31 denominator-clearing checks passed on reference `581f479`;
- mutant `581f479` disagreed on all 8 targeted strict rows (`sat unsat` instead of `sat sat`) and passed all 23 controls.

Passing the mutant alone as `--driver` passed all 244 boundary problems and all 44 compact-family checks, then failed on the first denominator-clearing case (`3 l`, `i=l ∧ -1≤2 l ∧ l≤0`, `k≤ -1`, `k= -1`, `k=0 ∧ 2 i=0`: got `sat unsat`, expected `sat sat`, exit 1).

### 2. Current checkout

From the repository root, build the numeric oracle and replay Review 41.
Dune copies the current driver into the build directory.

```sh
dune build src/NativeOracle.exe
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay-all.py \
  --numeric-driver _build/default/src/NativeOracle.exe --only '^thesis-review-41[.]py$'
```

Run `dune exec src/NativeOracle.exe -- --test-fractional-cell` to check the field the two columns omit.
For `den = 3` and `midpoints[:-1]`, the interval $-1/12 < p < 7/12$ contains $0$ while $1$ escapes.
The result is `Uncovered { exact = true; none_covered = false }`.
Removing `norm_by_lcd` changes `none_covered` to `true` and leaves `exact` true.

### Recorded comparison at `d0cacd65efc5f1abc2b37908990a14a32b23cfaa`

Export `d0cacd65` into reference and mutant scratch directories, copy `jca/agent-collab/thesis-review-41-numeric-current.ml` to `src/NativeOracle.ml`, append the executable stanza `(executable (name NativeOracle) (modules NativeOracle) (libraries invargent_shared num))` to `src/dune`, remove `norm_by_lcd` in the mutant's `src/NumQuery.ml:162`, build `dune build src/NativeOracle.exe` in both, and run:

```sh
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-41.py \
  --driver "$SCRATCH/rev-head-ref/_build/default/src/NativeOracle.exe" \
  --mutant-driver "$SCRATCH/rev-head-mutant/_build/default/src/NativeOracle.exe"
```

Observed results on `minix-amd-linux` (exit 0): identical to `581f479` across all 244 boundary problems (both ref and mutant), all 44 compact-family checks (both ref and mutant), and all 31 denominator-clearing checks (8 disagreements on targeted strict rows, 23 passing controls).
Passing the mutant alone as `--driver` likewise passed all 244 boundary problems and all 44 compact-family checks, then failed on the first denominator-clearing case (exit 1).
The same reference executable also passed `thesis-review-43.py --driver` (92 finite-menu and 80 guard checks) and `thesis-review-44.py --driver` (48 guards).

To run the unit test directly in the repository:

```sh
env OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 \
  dune exec src/Tests.exe -- -only-name 'clears positive denominators'
```

On the reference tree the test passes (exit 0); on the scratch mutant with `norm_by_lcd` removed from `src/NumQuery.ml:162`, it fails on `isolated upper strict [-3/2, 0)` (exit 1).
