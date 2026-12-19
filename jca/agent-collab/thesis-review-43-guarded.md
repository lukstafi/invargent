---
title: "Isolating review 43’s guarded non-inductive package and its inductive controls"
date: 2026-12-14
---

In the referee pass for issue `#20` (carried into `#360`), three guarded non-inductive variants of review 43’s `limit_result_keys.gadt` gave no verdict within 540 seconds.
This companion note separates the mathematical refutation, independent checker verification of a supplied candidate, and end-to-end inference phase diagnosis at base revision `3afa055216ce8dee71181400658a1f4a25edcfe4` on `macbook-pro` (OCaml 5.5.1, Z3 5.4.1).
The historical review files ([thesis-review-43.md](thesis-review-43.md), `thesis-review-43.html`, [thesis-review-43.py](thesis-review-43.py), [thesis-review-43.lean](thesis-review-43.lean), [limit_result_keys.gadt](limit_result_keys.gadt), and [thesis-review-43-trace.patch](thesis-review-43-trace.patch)) remain untouched.

**Main finding at `3afa055`.**
Separating candidate checking from proposal search gives a definite verdict on every non-inductive variant.
With the explicit `WIfLt` conditional key witness, `Checker.check_program` refutes the minimal non-inductive reconstruction $B$ and every contrast variant with zero quantified queries (`refuted = true`), naming only the failing successor package obligation (`0 ≤ 2 l + -i`, `-1 ≤ 2 l + -i`, or `2 l + -i + 1 ≤ 1`) while accepting every inductive neighbour with zero quantified queries.
Even without a supplied key witness, quantified checking in `Checker` still refutes $B$ on the same obligation (`q = 7`).
End-to-end inference (`invargent` / `ShapeProbe.exe`), by contrast, never reaches `Checker` and never produces a semantic contradiction on these non-inductive packages.
Instead, it stops by search-budget exhaustion: `No answer in num: numerical abduction failed` across 28–30 rigid and 17–30 flexible diagnostic attempts at review 43’s `-num_abduction_timeout 40`, or `No answer in num: guarded numeric abduction exhausted its work limit` (`-guard_abduction_work 8000000`) during the rigid pass at default bounds (`-num_abduction_timeout 1000`) on all six tested test-bearing full- and triangle-admission non-inductive variants.
In a test-free contrast (`notest_B`), dropping `test (...)` removes test constraints, disables `GuardBudget`, and disables the written-key refutation path (`src/Infer.ml:7419,7450-7456`), and that run hits the 60 s process cap at rigid attempt 19; because those three mechanisms change together and the historical `#20` annotation is unrecorded, this contrast records where the test-free run stops rather than proving the cause of the historical 540-second stall.

## Problem, candidate reconstruction, and universal counterexample {#derivation}

Start from the sanctioned fixture `examples/limit_result_keys.gadt`.
Write $i \in \mathbb{Z}$ for the runtime integer input (`Integer i`), $k \in \mathbb{Q}$ for the rational phantom key (`x` in the signature), and $r \in \mathbb{Z}$ for the integer payload (`Integer l`).
The function takes `x : Integer i`, `lo : Integer (i + 1)`, and `Nat`, with admission
$$
A(i,k)\ \equiv\ 0\le i\le 1 \ \land\ 0\le k\le 1 \ \land\ (i+k\le 1\ \lor\ (i=1\land k=1)).
$$
Over integer inputs $i \in \{0, 1\}$, the admitted key sets are $A_0 = [0, 1]$ and $A_1 = \{0, 1\}$.
The recursive branch opens `prior = run x lo d`, guards `r when lo <= r -> assert false` (guard fact $i + 1 \le r$), and runs `next x r` returning $2r - i$ in the fallthrough arm under the integer guard complement $r \le i$.

The inductive reference package in `examples/limit_result_keys.gadt` is
$$
C(k,r)\ \equiv\ r\le 1 \ \land\ (k+r\le 1\ \lor\ k=1).
$$
Because `#20` and `#360` did not preserve the exact timed-out non-inductive annotation text, we take the minimal reconstruction differing from $C$ by one lower-bound conjunct:
$$
B(k,r)\ \equiv\ 0\le r \ \land\ C(k,r).
$$
Over integer payloads $r \in \mathbb{Z}$, $B$ coincides with review 43’s round-0 finite stage $R_0$.

Three independent obligations govern a package $P(k, r)$ for `run`:

1. **Base (`| Z -> x`, returning $r = i$).**
   Both $C$ and $B$ hold for all $(i, k)$ with $A(i, k)$, since $0 \le i \le 1$ and $A(i, k)$ implies $k + i \le 1 \lor k = 1$.
2. **Guard exclusion (`| r when lo <= r -> assert false`).**
   For every $i \in \{0, 1\}$, the key $k = (1 - i)/2 \in A_i$ satisfies $k < 1$, so $C(k, r)$ forces $r \le 1 - k = (1 + i)/2 < i + 1$.
   More specifically, the compiler’s `WIfLt` conditional key witness
   $$
   u(i,k) = \begin{cases}
     (1 - i + k)/2 & \text{if } k < 1,\\
     (1 - i)/2 & \text{if } k = 1
   \end{cases}
   $$
   is admitted ($A(i, u(i, k))$) for every legal $(i, k)$, including the boundary $k = 1$, and excludes $i + 1 \le r$ from that single key under $C$ and hence also under $B$.
3. **Successor induction (`| r -> next x r`, under $r \le i$).**
   - For $C$: the fallthrough complement $r \le i$ gives $2r - i \le i \le 1$ and $k + (2r - i) \le k + i \le 1$ whenever $i + k \le 1$, so $C$ is inductive.
   - For $B$: **the counterexample is $i = 1,\ r = 0$.**
     Both admitted keys of $i = 1$, namely $k = 0$ and $k = 1$, permit $r = 0$ under $B$.
     The guard $2 \le 0$ is false, so execution enters the fallthrough arm and computes $2 \cdot 0 - 1 = -1$, violating $0 \le r$ at both keys.
     Because $(i = 1, r = 0)$ satisfies $B$ at **every** admitted key simultaneously, no legal choice of recursive opening key can make $B$ inductive.
   - Note on concrete execution: starting from `| Z -> x`, concrete calls return $i$ at every depth (`0` and `1`), so executing the compiled program cannot expose this induction counterexample.

**Scope of earlier Lean theorems.**
In [thesis-review-43.lean](thesis-review-43.lean), `cap_base`, `cap_safe`, and `cap_producers` establish base, caller safety, and inductiveness of `Cap` for simultaneous openings over rational inputs and results ($x, k, r \in \mathbb{Q}$), and `finite_bounds`, `minus_one_all`, `finite_strict`, `after_strict`, `second_fixed`, and `second_least` likewise range over $\mathbb{Q}$.
The current source program uses integer inputs and payloads (`Integer i`, `Integer l`) with a rational phantom key (`x : num`).
The companion script [thesis-review-43-guarded.py](thesis-review-43-guarded.py) checks all mixed-sort obligations ($i, r \in \mathbb{Z}$, $k \in \mathbb{Q}$), both `WIfLt` witness branches, the guard-complement negative control, and every contrast variant directly in Z3.

### Contrast variants and minimized reproducers

Because $2r - i \le i$ whenever $r \le i$, any downward-closed package containing the base is automatically inductive under the guard complement.
To isolate distinct failure modes and admission shapes, we pair $(C, B)$ with five contrast groups (all constructed by checked single-occurrence edits from `examples/limit_result_keys.gadt`):

- **Domain-narrowing contrast (`B_ge_neg1`, `B_stage1`).**
  Restricting $B$ to $i = 0$ makes it inductive ($H_B(0) = \{0\}$ and $2 \cdot 0 - 0 = 0$).
  Adding `-1 ≤ l` instead (`B_ge_neg1`) fails at *both* $i = 0$ ($r = -1 \mapsto -2$) and $i = 1$ ($r = -1 \mapsto -3$), so no nonempty subdomain of $\{0, 1\}$ rescues it.
  The round-1 finite stage `B_stage1` (`-1 ≤ l ∧ l ≤ 1 ∧ min(x+l + -1, 1 + -x) ≤ 0 ∧ min(x + -l + -1, 1 + -x) ≤ 0`) absorbs one step from $r = 0$ at $i = 1$ ($0 \mapsto -1$) and fails from $r = -1$ ($-1 \mapsto -3$).
- **Upper-bound induction failure (`U_shift`).**
  Keeping $A$, $C$, and the guard intact while shifting `next` to $2r - i + 1$ satisfies the base and excludes the guard, yet violates $C$ at $i = 0, r = 0 \mapsto 1$ (violating $k + 1 \le 1$ on $k \in (0, 1)$) and at $i = 1, r = 1 \mapsto 2$ (violating $r \le 1$).
- **Inductive positive controls (`B_ge0_const_succ`, `B_ge0_captured`).**
  Replacing `next x r` by `x` in $B$ (`B_ge0_const_succ`) keeps the guard and lower bound while restoring induction.
  Adding `l = i` to $B$ (`B_ge0_captured`, matching `remembered` in review 43) keeps `next x r`, the guard, and the lower bound while restoring induction via $2i - i = i$.
- **Historical and reachable-guard controls (`hist_bool`, `neighbor_reachable_assert`, `neighbor_reachable_num`).**
  The historical `jca/agent-collab/limit_result_keys.gadt` (`hist_bool`) puts `True` in the guarded arm and is rejected at type unification (`Type_mismatch`) since `#74`, before any induction check.
  For the reachable-guard control (`neighbor`), `thesis-review-43.py:266` replaced `k+l + -1` instead of `x+l + -1`, leaving the package unchanged.
  Replacing `x+l + -1` by `x+l + -2` (with `l = 1` and base/successor returning `1`) genuinely permits $r = 1$ at every admitted key of $i = 0$, making `lo <= r -> assert false` reachable (`neighbor_reachable_assert`), while `lo <= r -> r` (`neighbor_reachable_num`) accepts and prints `1`.
- **Minimized guard-preserving reproducers (`min_full`, `min_tri`, `min_single`, `notest`).**
  `min_full_C` / `min_full_B` keep review 43’s full admission, guard, and `next`, trimming the client tests to a single depth-1 call `test (let p = run 1 2 (S Z) in observe p)` so `GuardBudget` and written-key refutation stay active in `src/Infer.ml`.
  `min_tri_C` / `min_tri_B` drop the isolated point $(1, 1)$ to pure triangle admission $0 \le i, k \le 1 \land i + k \le 1$ with package `x + l ≤ 1` vs. `0 ≤ l ∧ x + l ≤ 1` (witness key $u = 1 - i$).
  `min_single_C` / `min_single_B` collapse admission to a single key $0 \le i \le 1 \land k = i$ with package `l ≤ x` vs. `0 ≤ l ∧ l ≤ x` (witness key $u = i$).
  `notest_C` / `notest_B` drop `test (...)` from the full pair to disable `GuardBudget` (`tests = []`).

## Separating candidate checking from proposal search {#checker}

`src/CheckerTest.ml` (`review 43 guarded non-inductive packages are refuted by the checker (#698)`) bypasses `Infer` and `Proposer`, normalizing each written scheme via `annotated ~normalize:true`, attaching the supplied opening key at `prior`, and calling `Checker.check_program` directly under deterministic resource bounds (`-check_timeout 0`, `-check_rlimit 1000000`).

| Candidate | Supplied key witness | Quantified queries | Checker verdict | Exact failing obligation |
| --- | --- | ---: | --- | --- |
| `C_ind` | `WIfLt(x < 1, (1-i+x)/2, (1-i)/2)` | 0 | Accepted | — |
| `B_ge0_const_succ` | `WIfLt(...)` | 0 | Accepted | — |
| `B_ge0_captured` | `WParams [i; x]` | 0 | Accepted | — |
| `min_tri_C` | `WParams [1 - i]` | 0 | Accepted | — |
| `min_single_C` | `WParams [i]` | 0 | Accepted | — |
| `B_ge0` | `WIfLt(...)` | 0 | **Refuted** | `line 15, col 12: 0 ≤ 2 l + -i does not follow (requirement of Ex1)` |
| `B_ge_neg1` | `WIfLt(...)` | 0 | **Refuted** | `line 15, col 12: -1 ≤ 2 l + -i does not follow (requirement of Ex1)` |
| `B_stage1` | `WIfLt(...)` | 0 | **Refuted** | `line 15, col 12: -1 ≤ 2 l + -i does not follow (requirement of Ex1)` |
| `U_shift` | `WIfLt(...)` | 0 | **Refuted** | `line 15, col 12: 2 l + -i + 1 ≤ 1 does not follow (requirement of Ex1)` |
| `min_tri_B` | `WParams [1 - i]` | 0 | **Refuted** | `line 15, col 12: 0 ≤ 2 l + -i does not follow (requirement of Ex1)` |
| `min_single_B` | `WParams [i]` | 0 | **Refuted** | `line 15, col 12: 0 ≤ 2 l + -i does not follow (requirement of Ex1)` |
| `B_ge0` (unguided) | none (`packages = []`) | 7 | **Refuted** | `line 15, col 12: 0 ≤ 2 l + -i does not follow (requirement of Ex1)` |
| `C_ind` + invalid key `2` | `WParams [2]` | 0 | **Refuted** | 3 obligations fail (`requirement of run`, `requirement of Ex1`, reachable `assert false`) |
| `B_ge0` at `rlimit = 1` | `WIfLt(...)` | 0 | Undecided | `the solver could not decide` (negative control) |

Every non-inductive variant fails on a **single** obligation at the successor package introduction (`line 15, column 12`, inside the `S d` arm at `line 14, column 4`): the base case, admission, and `assert false` exclusion all pass.
That cleanly separates successor non-inductiveness from an invalid key (which fails three obligations, including `requirement of run` and reachable `assert false`) and from solver exhaustion (`rlimit = 1`, which returns `Undecided`).

## End-to-end inference phase diagnosis {#inference}

**Since [#788](https://github.com/lukstafi/invargent/issues/788).**
Inference now refutes the seven guarded non-inductive packages with tests before the first search attempt.
At input $i=1$, every admitted recursive key permits the same bad payload in each variant.
The payload is $0$ for `B_ge0`, `min_full_B`, `min_tri_B` and `min_single_B`, $-1$ for `B_ge_neg1` and `B_stage1`, and $1$ for `U_shift`.
The compiler reports `Contradiction in num: The recursive step violates the written result bound` and names the bound and payload.

**Since [#879](https://github.com/lukstafi/invargent/issues/879).**
For the test-free `notest_B`, inference finds the arguments $1$ and $2$ together with payload $0$ under the written admission.
The value `S Z` reaches the recursive arm.
Every key admitted at that input allows $0$, yet `next 1 0` gives $-1$.
Inference refutes the lower bound before search.
The inductive `notest_C` omits that bound and passes the checker.

The tables below record the earlier behaviour at `3afa055`.

The full 32-entry phase matrix (18 review-43 cases and 14 default-bound cases) was run through `_build/default/src/ShapeProbe.exe` (`-shape_out`, `-check_log`, `-trace -trace_answers -reached`, `-check_timeout 0 -check_rlimit 1000000 -full_annot -no_ml`) with explicit 90 s (review-43) and 60 s (default) process caps at revision `3afa055216ce8dee71181400658a1f4a25edcfe4` (re-verified on the rebased branch head) on `macbook-pro`.
Separately, the ordinary compiler replay (`thesis-review-43-guarded.py --compiler _build/install/default/bin/invargent`) runs 19 cases against `Main.exe` (`-check_verbose -trace -trace_answers -reached`, omitting transient `-check_log` paths so `--save-programs` stays self-contained): 14 review-43 cases (`hist_bool`, 7 accepted OCaml-executed controls, `neighbor_reachable_assert`, `B_ge0`, `B_ge_neg1`, `min_full_B`, `min_tri_B`, `min_single_B`) and 5 default-bound cases (`C_ind`, `B_ge0`, `B_ge_neg1`, `min_full_B`, `min_tri_B`), where `replay_support.compiler_timeout` computes `max(base_timeout, 60 + 300)` whenever `-check_timeout 0` is active (an effective cap of 360 s for both the 90 s review-43 and 60 s default base caps in direct pinned runs; under `replay-all.py --check-timeout 60000`, `JCA_CHECK_TIMEOUT_MS` overrides `-check_timeout`).
The remaining 13 entries (`B_stage1`, `U_shift`, `notest_C/B` in both regimes, plus default-bound `B_ge0_const_succ`, `min_full_C`, `min_tri_C`, `min_single_C`, `min_single_B`) are verified directly by `--shape-probe`.

### Regime 1: review-43 bounds (`-iterations_timeout 4 -num_abduction_timeout 40`, process cap 90 s)

| Variant | Exit / status | Ordinary / diagnostic attempts | Guard work (rigid / diag) | Checker queries | Deciding phase and verdict |
| --- | --- | :---: | :---: | ---: | --- |
| `hist_bool` | 2 / `infer_failed` | 2 / 2 | — | 0 | Type unification: `Contradiction in type: Type mismatch` at `True` arm |
| `C_ind` | 0 / `accepted` | 17 / 0 | 845,157 / — | 7 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts (0 quant); OCaml prints `0`, `1` |
| `B_ge0` | 2 / `infer_failed` | 28 / 30 | 3,026,538 / 4,421,628 | 0 | Rigid pass + `diagnostic_retry=flexible` exhaust abduction retries (`fails=21/20`, `unsplit-fallback 40/40`): `No answer in num: numerical abduction failed` |
| `B_ge_neg1` | 2 / `infer_failed` | 30 / 30 | 2,497,642 / 5,097,476 | 0 | Rigid + `diagnostic_retry=flexible` exhaust abduction retries: `No answer in num: numerical abduction failed` |
| `B_stage1` | 2 / `infer_failed` | 28 / 18 | 3,837,200 / 7,999,996 | 0 | Rigid pass fails (`NoAnswer`); `diagnostic_retry=flexible` hits `guarded_abduction.work` (8M) at diag attempt 18; re-raises `No answer in num: numerical abduction failed` |
| `U_shift` | 2 / `infer_failed` | 30 / 17 | 6,142,620 / 8,000,000 | 0 | Rigid pass fails (`NoAnswer`); `diagnostic_retry=flexible` hits `guarded_abduction.work` (8M) at diag attempt 17; re-raises `No answer in num: numerical abduction failed` |
| `B_ge0_const_succ` | 0 / `accepted` | 13 / 0 | 608,265 / — | 6 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts; OCaml prints `0`, `1` |
| `B_ge0_captured` | 0 / `accepted` | 1 / 0 | 6,119 / — | 6 | Attempt 1 converges directly; `Checker` accepts; OCaml prints `0`, `1` |
| `neighbor_reachable_assert` | 2 / `infer_failed` | 2 / 0 | 5,410 / — | 0 | `check_key_admission` refutes definitely (`Contradiction in num: No admitted call key avoids every guarded band`); `skip_diag_resolve` skips flexible retry |
| `neighbor_reachable_num` | 0 / `accepted` | 1 / 0 | — | 6 | Attempt 1 converges directly; `Checker` accepts; OCaml prints `1` |
| `min_full_C` | 0 / `accepted` | 17 / 0 | 595,725 / — | 6 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts; OCaml prints `1` |
| `min_full_B` | 2 / `infer_failed` | 30 / 30 | 3,233,762 / 3,781,916 | 0 | Rigid + `diagnostic_retry=flexible` exhaust abduction retries: `No answer in num: numerical abduction failed` |
| `min_tri_C` | 0 / `accepted` | 1 / 0 | 17,739 / — | 6 | Attempt 1 converges directly; `Checker` accepts; OCaml prints `1` |
| `min_tri_B` | 2 / `infer_failed` | 30 / 30 | 912,334 / 413,366 | 0 | Rigid + `diagnostic_retry=flexible` fail numeric abduction (`No answer in num: numerical abduction failed`; initial attempt leaves budget flags unset, so `InvarGenTTest` classifies it as `Num_abduction`) |
| `min_single_C` | 0 / `accepted` | 1 / 0 | 189 / — | 6 | Attempt 1 converges directly; `Checker` accepts; OCaml prints `1` |
| `min_single_B` | 2 / `infer_failed` | 30 / 30 | 327,062 / 358,144 | 0 | Rigid + `diagnostic_retry=flexible` exhaust abduction retries: `No answer in num: numerical abduction failed` |
| `notest_C` | 0 / `accepted` | 17 / 0 | off (`tests=[]`) | 5 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts |
| `notest_B` | 2 / `infer_failed` | 30 / 30 | off (`tests=[]`) | 0 | Rigid + `diagnostic_retry=flexible` exhaust abduction retries: `No answer in num: numerical abduction failed` |

**Why inference does not produce a semantic contradiction.**
On `C_ind` and `B_ge0`, attempts 1–16 follow the same strategy cascade (`guard_erasure`, `complement_proofs`, `boundary_probes`, `affine_retry`, `branch_packages`) until Layer 4 reaches `Strategy.exclude_bands` at attempt 17.
On `C_ind`, attempt 17 converges on pass 2 and passes `check_key_admission` and `Checker`.
On `B_ge0`, attempt 17 opens the guard cleanly, faces the unsolvable induction obligation (`0 ≤ 2r - i` at $i = 1, r = 0$), and exhausts numeric abduction retries (`TRACE joint sort=num fails=21 limit=20 probe=inconclusive`, `TRACE num_retry kind=unsplit-fallback used=40 limit=40 exhausted=true`), raising `NoAnswer (Num_sort, "numerical abduction failed", ...)` instead of a `Contradiction`.
Because `NoAnswer` is retryable in `Proposer` and is not skipped by `skip_diag_resolve` (`src/Infer.ml:8007-8013`), inference finishes Layer 5 (`joint_retry`) and then runs a full `diagnostic_retry=flexible` pass (30 more attempts, never narrowing `B_ge0` to `i = 0`), terminating without ever invoking `Checker`.

### Regime 2: default bounds (`-iterations_timeout 10 -num_abduction_timeout 1000`, process cap 60 s)

| Variant | Exit / status | Ordinary / diagnostic attempts | Guard work (rigid) | Checker queries | Deciding phase and verdict |
| --- | --- | :---: | :---: | ---: | --- |
| `C_ind` | 0 / `accepted` | 17 / 0 | 6,435,069 / 8,000,000 | 7 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts |
| `B_ge0_const_succ` | 0 / `accepted` | 17 / 0 | 4,006,529 / 8,000,000 | 6 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts |
| `min_full_C` | 0 / `accepted` | 17 / 0 | 4,984,481 / 8,000,000 | 6 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts |
| `min_tri_C` | 0 / `accepted` | 1 / 0 | 221,827 / 8,000,000 | 6 | Attempt 1 converges; `Checker` accepts |
| `min_single_C` | 0 / `accepted` | 1 / 0 | 189 / 8,000,000 | 6 | Attempt 1 converges; `Checker` accepts |
| `notest_C` | 0 / `accepted` | 17 / 0 | off (`tests=[]`) | 5 | Layer 4 `exclude_bands` converges on pass 2; `Checker` accepts |
| `B_ge0` | 2 / `infer_failed` | 17 / 0 | 7,999,999 / 8,000,000 | 0 | Rigid pass hits `abd_simple.candidates` (100k) and `guarded_abduction.work` (8M) at attempt 17 (`exclude_bands`): `guarded numeric abduction exhausted its work limit`; `skip_diag_resolve` skips flexible retry |
| `B_ge_neg1` | 2 / `infer_failed` | 16 / 0 | 7,999,999 / 8,000,000 | 0 | Rigid pass hits `guarded_abduction.work` (8M) at attempt 16 before reaching `exclude_bands`: `guarded numeric abduction exhausted its work limit` |
| `B_stage1` | 2 / `infer_failed` | 15 / 0 | 8,000,000 / 8,000,000 | 0 | Rigid pass hits `guarded_abduction.work` (8M) at attempt 15 before reaching `exclude_bands`: `guarded numeric abduction exhausted its work limit` |
| `U_shift` | 2 / `infer_failed` | 17 / 0 | 8,000,000 / 8,000,000 | 0 | Rigid pass hits `guarded_abduction.work` (8M) at attempt 17 (`exclude_bands`): `guarded numeric abduction exhausted its work limit` |
| `min_full_B` | 2 / `infer_failed` | 17 / 0 | 7,999,998 / 8,000,000 | 0 | Rigid pass hits `abd_simple.candidates` (100k) 5× then `guarded_abduction.work` (8M) at attempt 17: `guarded numeric abduction exhausted its work limit` |
| `min_tri_B` | 2 / `infer_failed` | 18 / 0 | 8,000,000 / 8,000,000 | 0 | Rigid pass hits `guarded_abduction.work` (8M) at attempt 18: `guarded numeric abduction exhausted its work limit` |
| `min_single_B` | -15 / `signal_terminated` | 30 / 18 | 5,775,764 / 8,000,000 | 0 | Rigid pass finishes under 8M cap (`NoAnswer`); active phase at 60 s `SIGTERM` is `diagnostic_retry=flexible` attempt 18 hitting repeated `abd_simple.candidates` (100k) caps |
| `notest_B` | -15 / `signal_terminated` | 19 / 0 | off (`tests=[]`) | 0 | Test-free contrast (`tests = []` removes test constraints, `GuardBudget`, and written-key refutation); active phase at 60 s `SIGTERM` is rigid attempt 19 hitting repeated `abd_simple.candidates` (100k) caps |

At default bounds (`-num_abduction_timeout 1000`), `C_ind` already spends 6.44M of its 8.00M `guarded_abduction.work` budget before attempt 17 converges.
All six tested test-bearing full- and triangle-admission non-inductive variants (`B_ge0`, `B_ge_neg1`, `B_stage1`, `U_shift`, `min_full_B`, `min_tri_B`) hit the 8.00M work cap around attempts 15–18 and stop immediately with `Guard_budget` (skipping `diagnostic_retry=flexible`).
In the single-key variant (`min_single_B`), the rigid pass finishes below 8M (`5,775,764` work, `ord = 30`) and `diagnostic_retry=flexible` then exceeds 60 s at attempt 18; in the test-free contrast (`notest_B`), rigid attempt 19 exceeds 60 s.
Because dropping `test (...)` changes test constraints, `GuardBudget`, and written-key refutation together (and the historical `#20` annotation is unrecorded), `notest_B` documents where the test-free run stops under a 60 s bound without making a causal claim about the historical 540-second stall.
Because inference stops on budget exhaustion or interruption rather than a semantic contradiction or a `Checker` refutation, the definite refutation of the guarded non-inductive package rests on the independent `Checker` check (Section [Separating candidate checking from proposal search](#checker)) and the Z3 proof (Section [Problem, candidate reconstruction, and universal counterexample](#derivation)), not on inference failure alone.

## Reproducing the checks {#reproduce}

```sh
# 1. Independent Z3 symbolic checks (no compiler required; refuses -O)
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-43-guarded.py

# 2. Supplied-candidate Checker tests and fast end-to-end InvarGenT tests
dune build && dune build src/ShapeProbe.exe
env OUNIT_SHARDS=2 INVARGENT_CHECK_TIMEOUT_MS=60000 \
  dune exec src/Tests.exe -- -runner sequential \
  -only-name 'limit_result_keys' \
  -only-name 'hand-written conditional key' \
  -only-name 'recursive opening needs' \
  -only-name 'review 43 guarded non-inductive'

# 3. Current compiler and ShapeProbe (#788, #879)
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-43-guarded.py \
  --refute-successors \
  --compiler _build/install/default/bin/invargent \
  --shape-probe _build/default/src/ShapeProbe.exe
```

To reproduce the historical tables, replace step 3 with these commands using the binaries built at `3afa055`.

```sh
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-43-guarded.py \
  --compiler _build/install/default/bin/invargent
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-43-guarded.py \
  --shape-probe _build/default/src/ShapeProbe.exe
```

```sh
# 4. Replay-all integration and failure-injection negative control
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay-all.py \
  --only 'thesis-review-43' \
  --compiler _build/install/default/bin/invargent \
  --check-timeout 60000
```
