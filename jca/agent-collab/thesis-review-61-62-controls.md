---
title: "Reviews 61 and 62: separating coefficient limits, undecided checks, and refutations"
date: 2026-12-14
---

InvarGenT rejects a program for several distinct reasons, and a negative test that accepts any `"No answer"` diagnostic conflates them. Earlier replays of [review 61](thesis-review-61.html) and [review 62](thesis-review-62.html) hid two range overflows behind that check: review 61's `scale 1` and `Scaled One` hit OCaml's 63-bit literal bound, and review 62's third-guard negative caller hit the same bound inside fallback iteration. A later replay of review 61 against the independent SMT checker also turned the deeper folded-cycle benchmarks into `Checker: [undecided]` verdicts.

This companion note leaves the historical reviews intact, pins the stage each affected case reaches at revision `0af1b2d3` (OCaml 5.5.1, Z3 5.4.1), and supplies in-range positive and negative controls for every affected claim. All experiments run through [thesis-review-61-62-controls.py](thesis-review-61-62-controls.py), which compares exact rational analysis, inference (`-no_check`), and independent checking (`-check_timeout 60000`, default `-check_rlimit 1000000`) under the same base flags. No wall-clock timings are cited as measurements.

## Closed classification boundary {#boundary}

`thesis-review-61-62-controls.py` classifies every compiler exit through a closed, fail-closed allowlist. Unrecognised diagnostics raise `AssertionError` instead of falling into a generic rejection bucket, and range failures never count as evidence against existence.

| Outcome class | Compiler exit and diagnostic matched | Meaning |
| --- | --- | --- |
| `accepted` | Exit `0` with a generated `.gadti` file | Inference and (unless `-no_check`) the independent checker accepted the program. |
| `budget_exhausted` | Non-zero exit containing any `Perhaps increase the <flag> parameter` hint from `bench/evaluate.py`'s closed `BUDGET_HINT_FLAGS` allowlist (an unrecognised `Perhaps increase` line raises `AssertionError`) | Numeric step, candidate, row, backtracking, or iteration budget exhaustion; checked before `refuted` so search exhaustion never passes as a refutation. |
| `dead_code` | Non-zero exit containing `To allow unreachable branches, try -allow_dead_code.` | Dead-arm rejection; checked before `refuted`. |
| `refuted` | Non-zero exit containing `No answer in num: numerical abduction failed`, `is a contract, and the inferred type needs more:`, or `Contradiction in `, with none of `out_of_range`, `Checker: [undecided]`, `budget_exhausted`, or `dead_code` present | Compiler search or rigid-contract rejection without hitting a range, budget, dead-code, or checker-undecided limit. Mathematical impossibility itself is established separately by exact arithmetic, `decide`, Z3, or a linear witness. |
| `undecided` | Non-zero exit containing `Checker: [undecided]` without `[the solver timed out:` | The independent SMT checker reached its resource limit (`rlimit`) or stopped inconclusively without refuting the obligation. |
| `out_of_range` | Non-zero exit containing `Numeric inference exceeded the source coefficient range` | Exact `Big_int`/`Num` arithmetic produced a rational whose numerator or denominator overflowed OCaml's signed 63-bit `int` during source export or iteration. |
| `timed_out` | Non-zero exit containing both `Checker: [undecided]` and `[the solver timed out:` | The independent solver query ended on its wall-clock `-check_timeout` cap. |
| `subprocess_timed_out` | Bounded subprocess expiration (allowed only under `--include-inference-timeout`; fails loudly elsewhere) | A wall-clock subprocess cap ended an inference search; kept distinct from `timed_out` so a stalled compiler never passes a solver-timeout control. |
| `value_restriction` | Non-zero exit containing `is not a value, so its type cannot be generalized over` | An unexportable constant left an uneliminated index variable on a non-value binding at the exact `2^62` cliff. |

Two discriminating controls verify the separation inside `classify`: a compatible GADT compiled with `-num_abduction_candidates 0` emits `No answer in num: numerical abduction failed` alongside `Perhaps increase the -num_abduction_candidates parameter.` and classifies as `budget_exhausted`; an unreachable match arm without `-allow_dead_code` emits `To allow unreachable branches, try -allow_dead_code.` and classifies as `dead_code`.

## Claim 1: Review 61 arithmetic overflow (`scale` and `Scaled`) {#overflow}

Review 61 introduced two tests for signed-integer wraparound with $M = 2^{62} - 1 = 4611686018427387903$ (OCaml's 64-bit `max_int`): an external function `scale : ∀i. Integer i → Integer (M i + M i)` and a constructor `Scaled : ∀x. Input x ⟶ Output (M x + M x)`. On an older build, `M + M` wrapped to `-2`. On revision `836ea83`, both `let wrong : Num (-2) = scale 1` and the unannotated control `let plain = scale 1` failed with `Numeric inference exceeded the source coefficient range`, leaving no positive witness at $i = 1$.

### Stage reached today at $M = 2^{62} - 1$

Today, the two declarations diverge:

- **`scale` (`Integer`, `int` sort).** `let wrong : Integer (-2) = scale 1` now fails cleanly with `No answer in num: numerical abduction failed` (`refuted`) because abduction solves $2M = -2$ in exact arbitrary-precision arithmetic. Keeping the unevaluated sum in the annotation, `let ok : Integer (M + M) = scale 1`, is `accepted` by both inference and the independent Z3 checker, giving a compatible control at $i = 1$ on $M$ itself. The unannotated binding `let plain = scale 1` still fails as `out_of_range` because exporting `Integer 9223372036854775806` overflows `int_of_big_int`.
- **`Scaled` (`Output`, `num` sort).** All three calls at `One` — unannotated `let plain = Scaled One`, sum-annotated `let ok : Output (M + M) = Scaled One`, and negative `let wrong : Output (-2) = Scaled One` — still fail as `out_of_range` (`Numeric inference exceeded the source coefficient range`). Only `Scaled Origin` at $x = 0$ succeeds. On the original `M`, `Scaled` still cannot separate a refutation from a coefficient overflow.

### Exact in-range rescaling ($M' = 2^{61} - 1$) and the one-unit cliff ($M_{\text{cross}} = 2^{61}$)

Replace $M = 2^{62} - 1$ by $M' = \lfloor M / 2 \rfloor = 2^{61} - 1 = 2305843009213693951$. The linear map $x \mapsto M'x + M'x = 2M'x$ is the exact scaling of $x \mapsto Mx + Mx = 2Mx$ by the positive rational $M'/M$. That scaling preserves linearity, injectivity, positivity, and non-equality with $-2$ at $x = 1$, while making $2M' = 2^{62} - 2 = M - 1$ the largest even integer inside OCaml's signed 63-bit literal range $[-2^{62}, 2^{62} - 1]$.

Stepping up by one to $M_{\text{cross}} = 2^{61} = 2305843009213693952$ pins the exact overflow boundary. Here $2M_{\text{cross}} = 2^{62} = M + 1 = -\mathrm{min\_int}$: the negative coefficient $-2^{62} = \mathrm{min\_int}$ fits in a signed 63-bit `int`, whereas $+2^{62}$ and $-2^{62} - 2$ do not. Consequently, on `Scaled One` at $M_{\text{cross}}$, `let plain = Scaled One` exports `∀x[x + -4611686018427387904 = 0]. Output x` and passes, while `let wrong : Output (-2) = Scaled One` overflows on $-2^{62} - 2 < \mathrm{min\_int}$ and fails as `out_of_range`. On `scale 1` at $M_{\text{cross}}$, `let plain = scale 1` cannot normalize $+2^{62}$ to an `int` literal, leaves an uneliminated variable, and hits the value restriction, while `ok_sum` is `accepted` and `wrong (-2)` is `refuted`.

| Case | Analysis | `-no_check` | `-check_timeout 60000` | Role |
| --- | --- | --- | --- | --- |
| `scale` at $M'$: `plain` / `ok (2M')` | valid ($2M' = M - 1$) | `accepted` | `accepted` | In-range positive controls (`plain` uses faithful OCaml `M'*x + M'*x` and asserts `4611686018427387902`) |
| `scale` at $M'$: `wrong (-2)` | invalid ($2M' \neq -2$) | `refuted` | `refuted` | In-range genuine refutation |
| `Scaled` at $M'$: `plain` / `ok (2M')` | valid ($2M' = M - 1$) | `accepted` | `accepted` | In-range positive controls (OCaml runs) |
| `Scaled` at $M'$: `wrong (-2)` | invalid ($2M' \neq -2$) | `refuted` | `refuted` | In-range genuine refutation |
| `scale` at $M_{\text{cross}}$: `plain` | valid ($2^{62} > M$) | `value_restriction` | `value_restriction` | Exact cliff ($+2^{62}$ unexportable) |
| `scale` at $M_{\text{cross}}$: `ok (M_c+M_c)` / `wrong (-2)` | valid / invalid | `accepted` / `refuted` | `accepted` / `refuted` | Exact cliff sum control and refutation |
| `Scaled` at $M_{\text{cross}}$: `plain` / `ok (M_c+M_c)` | valid ($-2^{62} = \mathrm{min\_int}$) | `accepted` | `accepted` | Exact cliff: `-2^62` fits in `min_int` |
| `Scaled` at $M_{\text{cross}}$: `wrong (-2)` | invalid ($2^{62} \neq -2$) | `out_of_range` | `out_of_range` | Exact cliff: $-2^{62} - 2 < \mathrm{min\_int}$ |
| `scale` at $M$ (stress): `plain` | valid ($2M > M$) | `out_of_range` | `out_of_range` | Original stress overflow |
| `scale` at $M$ (stress): `ok (M+M)` / `scale 0` | valid | `accepted` | `accepted` | Compatible controls on $M$ |
| `scale` at $M$ (stress): `wrong (-2)` | invalid ($2M \neq -2$) | `refuted` | `refuted` | Original stress (refuted today) |
| `Scaled` at $M$ (stress): `plain` / `ok (M+M)` / `wrong (-2)` | valid / valid / invalid | `out_of_range` | `out_of_range` | Original stress: blind range failure |
| `Scaled` at $M$ (stress): `Scaled Origin` | valid ($0$) | `accepted` | `accepted` | Original stress control at $x = 0$ |

## Claim 2: Review 62 third-guard failure under an infinite-order non-Euclidean isometry {#third-guard}

Review 62 tested the weighted rotation
$$
O_9 = \begin{pmatrix} 7/9 & -8/9 \\ 4/9 & 7/9 \end{pmatrix}, \qquad r = \frac{65}{64},
$$
preserving $Q = \operatorname{diag}(1, 2)$ (that is, $x^2 + 2y^2$), with guard $x \le 1 + z$. For the safe caller $(-51/25, 0, 1)$ and ray $(-26s/25, 0, s + 1)$, InvarGenT synthesizes three explicit word guards and four private folds. For the unsafe ground caller $(289/675, -952/675, 1) = (O_9^{-2}(51/25, 0), 1)$, the first two guards hold and the third fails ($51/25 = 2.04 > 1 + (65/64)^2 = 8321/4096 \approx 2.0315$).

### Why the original unannotated rejection is an overflow, not a refutation

Running the unannotated program with `wrong : Node (289/675, -952/675, 1) = alias` fails on line 3 (`let rec node = Step node`) with `No answer in num: Numeric inference exceeded the source coefficient range`. Tracing inference (`-trace`) reveals why:

1. Because `O_9` has infinite order, `exact_planar_cycle_guard` cannot emit a finite-facet greatest domain independently of callers.
2. `folded_caller_guard` checks the caller family, sees `wrong` violate the depth-2 pulled-back guard, and declines to propose a folded scheme (`None`).
3. Ordinary fixed-point iteration then unfolds `Step` on `node`. Normalizing each pulled-back guard to keep the slack coefficient of $z$ equal to $1$ multiplies the $(x, y)$ row by $O_9^T / r$ at each pass, where $O_9$ has denominator $9$ and $r = 65/64$ has numerator $65$. Thus pass $k$ produces an $x$-coefficient with exact denominator $(9 \cdot 65)^{k-1} = 585^{k-1}$. Under `-trace -trace_answers`, pass 7 prints `(8320004487380992/8016138130528125) y ≤ (21643817673293824/40080690652640625) x + z + (68719476736/75418890625)`, whose $x$-denominator is $585^6 = 40{,}080{,}690{,}652{,}640{,}625 \le 2^{62} - 1$. At pass 8, the next normalized $x$-denominator reaches $585^7 = 23{,}447{,}204{,}031{,}794{,}765{,}625 > 2^{62} - 1$ (the first crossing), raising `int_of_big_int` and failing on line 3.

A direct control confirms this mechanism: running the **safe** caller `(-51/25, 0, 1)` on the exact same `O_9` program with `-no_cycles` produces the identical line-3 diagnostic `Numeric inference exceeded the source coefficient range`. The line-3 range failure proves only that fallback iteration overflowed when `Cycles` did not propose a scheme; it does not prove that the caller has no typing.

By contrast, Review 62's other two negative controls — `Square (2, 0)` outside the annotated unit square and `Node (2, 2, 1)` on the order-6 hexagonal field — already refute cleanly in range (`numerical abduction failed`). On the hexagonal field, `exact_planar_cycle_guard` succeeds on `node` without consulting callers, so `wrong` is rejected directly against the exact seven-inequality domain.

### Smaller-denominator group generator $O_3$ preserving the exact geometry

Replace $(O_9, 65/64, 51/25)$ with
$$
O_3 = \begin{pmatrix} 1/3 & -4/3 \\ 2/3 & 1/3 \end{pmatrix}, \qquad r = \frac{5}{4}, \qquad a = \frac{21}{8}.
$$
This transformation preserves every geometric property of Review 62's example:

1. **Same non-Euclidean rational metric.** Direct multiplication gives $O_3^T Q O_3 = Q$ for $Q = \operatorname{diag}(1, 2)$, which is not rationally isometric to $U^2 + V^2$ because $\sqrt{2} \notin \mathbb{Q}$. Moreover, $-O_3^2 = O_9^{-1}$, so $O_3$ is a smaller-denominator generator in the exact same rational orthogonal group $\mathrm{SO}(Q, \mathbb{Q})$.
2. **Same infinite-order class.** $\det O_3 = 1$ and $\operatorname{tr} O_3 = 2/3 \notin \mathbb{Z}$. Any finite-order matrix in $\mathrm{GL}_2(\mathbb{Q})$ has eigenvalues that are roots of unity and therefore integer trace in $\{-2, -1, 0, 1, 2\}$, so $O_3$ has infinite order and admits no finite-facet public greatest inductive domain.
3. **Same three-guard prefix regime ($N = 3$).** $1 + r^2 = 41/16 < 21/8 < 189/64 = 1 + r^3$. Every point of radius $a = 21/8$ at $z = 1$ lies strictly outside both the one-step cap $1 + r$ and the two-step cap $1 + r^2$, and strictly inside the three-step cap $1 + r^3$.
4. **Same third-guard failure at the same radius.** Set $p_{\text{bad}} = (O_3^{-2}(21/8, 0), 1) = (-49/24, -7/6, 1)$ and $p_{\text{ok}} = (-21/8, 0, 1)$. Both have $Q$-radius $21/8$. At $p_{\text{bad}}$:
   - depth 0: $x_0 = -49/24 \le 2$ (guard 0 passes);
   - depth 1: $O_3(p_{\text{bad}}) = (7/8, -7/4, 5/4)$, $x_1 = 7/8 \le 9/4$ (guard 1 passes);
   - depth 2: $O_3^2(p_{\text{bad}}) = (21/8, 0, 25/16)$, $x_2 = 21/8 = 42/16 > 41/16 = 1 + r^2$ (guard 2 fails).
   Both `plan_folds` and Review 62's `decide` confirm `('guard failure', (0, 0))` for $p_{\text{bad}}$ and `('typable', None)` for $p_{\text{ok}}$, for the symbolic ray `(-13/8 x, 0, x + 1)` ($r^2 = 25/16 < 13/8 < 125/64 = r^3$, horizon $N = 3$), and for the near-miss caller $p_{\text{near}} = (O_3^{-2}(81/32, 0), 1) = (-63/32, -9/8, 1)$ along $p_{\text{bad}}$'s exact direction (radius $81/32 \in (1+r, 1+r^2)$, horizon $N = 2$).
5. **In-range fallback arithmetic and observed trace.** Under exact guard pullback normalized to $z$-coefficient $1$, $O_3$ (denominator $3$) and $r = 5/4$ (numerator $5$) produce $(x, y)$ denominators dividing $(3 \cdot 5)^{k-1} = 15^{k-1}$ ($15^8 = 2{,}562{,}890{,}625 \ll 2^{62} - 1$), keeping exact pullback arithmetic well inside signed 63-bit range. That bound alone does not force convergence to a smaller domain. Inspecting `-trace -trace_answers` on unannotated `O3` with `wrong` (`o3_trace.log`) shows what the compiler actually does once `folded_caller_guard` declines: pass 1 abduces `x167 ≤ x169 + 1`, pass 2 drops the constant intercept to the homogeneous bound `0 ≤ (8/3) x167 + (16/3) x168 + x169`, passes 3–7 tighten the homogeneous cone with small denominators (`3` through `3905`), pass 8 collapses to `∃x169. δ = (Node (0, 0, x169)) ∧ 0 ≤ x169`, and pass 9 repeats it (`TRACE solve converged pass=9`). Next, `alias` converges at pass 2 to the same `Node (0, 0, x214) ∧ 0 ≤ x214`, and `TRACE item wrong` fails at pass 1 with `No answer in num: numerical abduction failed` (classified as `refuted`, with no budget or dead-code hint).

| Case | Analysis | `-no_check` | `-check_timeout 60000` | Role |
| --- | --- | --- | --- | --- |
| `O3` ($r = 5/4$) unannot safe `(-21/8, 0, 1)` + ray `(-13/8 x, 0, x+1)` | `typable` ($N = 3$) | `accepted` | `accepted` | In-range safe control (3 guards, 2 folds; Z3 + OCaml verified) |
| `O3` ($r = 5/4$) unannot near-miss `(-63/32, -9/8, 1)` | `typable` ($N = 2$) | `accepted` | `accepted` | In-range safe control on `wrong`'s exact ray |
| `O3` ($r = 5/4$) unannot `wrong` `(-49/24, -7/6, 1)` | guard failure at depth 2 | `refuted` | `refuted` | In-range unannotated refutation (no overflow) |
| `O3` ($r = 5/4$) annotated safe `(-21/8, 0, 1)` + ray `(-13/8 x, 0, x+1)` | `typable` ($N = 3$) | `accepted` | `accepted` | In-range annotated compatible control |
| `O3` ($r = 5/4$) annotated `wrong` `(-49/24, -7/6, 1)` | guard failure at depth 2 | `refuted` | `refuted` | In-range annotated refutation against the 3-guard, 2-fold scheme |
| `O9` ($r = 65/64$, stress) unannot safe `(-51/25, 0, 1)` | `typable` ($N = 3$) | `accepted` | `accepted` | Original stress safe control (3 guards, 4 folds) |
| `O9` ($r = 65/64$, stress) unannot safe + `-no_cycles` | `typable` ($N = 3$) | `out_of_range` | `out_of_range` | Smoking-gun control: safe caller overflows fallback |
| `O9` ($r = 65/64$, stress) unannot `wrong` `(289/675, -952/675, 1)` | guard failure at depth 2 | `out_of_range` | `out_of_range` | Original stress: fallback overflows at pass 8 |
| `O9` ($r = 65/64$, stress) annotated safe `(-51/25, 0, 1)` | `typable` ($N = 3$) | `accepted` | `accepted` | Original stress annotated compatible control |
| `O9` ($r = 65/64$, stress) annotated `wrong` `(289/675, -952/675, 1)` | guard failure at depth 2 | `refuted` | `refuted` | Original stress annotated refutation |
| `Square` box / `outside (2, 0)` | `typable` / outside $[0,1]^2$ | `accepted` / `refuted` | `accepted` / `refuted` | Existing Review 62 in-range control pair |
| `Hexagon` `edge (1, 0, 0)` / `wrong (2, 2, 1)` | `typable` / depth-5 failure | `accepted` / `refuted` | `accepted` / `refuted` | Existing Review 62 exact-domain control pair |

Note one nuance on the unannotated `O3` refutation: as the `-trace -trace_answers` excerpt above shows, once `folded_caller_guard` declines on `wrong`, ordinary numeric abduction widens/tightens `node` homogeneously from pass 2 onward and converges at pass 9 to `∀x[0 ≤ x]. Node (0, 0, x)`, which excludes `(-21/8, 0, 1)` as well as `wrong`. The annotated `O3` and annotated `O9` pairs close that gap by fixing the inferred folded scheme and confirming that it accepts the safe caller while refuting `wrong`, and Z3 independently proves that `wrong` has no private witness in the exported `O3` scheme.

## Claim 3: Review 61 slowly rotating fold family and undecided checks {#folds}

Review 61's slowly rotating family `family(n)` uses $h = 2^{-n}$, rotation $(c, s) = ((1-h^2)/(1+h^2), 2h/(1+h^2))$, slack gain $r = 1 + h^3/16$, and boundary caller $(2, 0, 1)$ at $n \in \{2, 3, 4, 8, 12, 18\}$. At revision `50b2a4e`, the compiler had no independent SMT checker; inference verified its own folded schemes via `Cycles.ml`'s $O(m)$ rational algebra check. Today, `Checker.ml` translates each tight piecewise-linear child witness (`|cY - sX| = Y'`) into a binary disjunction `(or ...)` inside a quantifier-free `Real` query (`QF_LRA`). A depth-$m$ fold chain introduces $m + 2$ absolute-value disjunctions, giving $2^{m+2}$ syntactic sign assignments as a candidate structural explanation for the growing SMT cost.

### Stage reached today and isolation of the smallest remaining obstacle

- **Inference (`-no_check`) and algebraic verification.** Every member $n \in \{2, 3, 4, 8, 12, 18\}$ — written, unannotated, and re-entry annotated from the `-no_check` export — is `accepted` by `-no_check`. Moreover, `verify_exported_folded_scheme` in [thesis-review-61-62-controls.py](thesis-review-61-62-controls.py) verifies the actual exported `.gadti` of all three variants (the written single-cap `1 ≤ z` form with rotated initial bounds, and the unannotated and re-entry two-cap `0 ≤ z` forms with unrotated bounds), matching every inequality and equality row with zero unaccounted rows and checking all rational hypotheses of `FoldedCycle` (`c_j^2 + s_j^2 = 1`, wedge propagation, terminal cap bound, and child/caller cap inequalities).
- **Independent checking (`-check_timeout 60000`, default `-check_rlimit 1000000`).**
  - At $n = 2$ (written depth 5, inferred depth 6, re-entry depth 6) and $n = 3$ written (depth 7, single cap), Z3 discharges the obligation inside the default `10,000,000` solver rlimit (`10 × -check_rlimit`) and returns `accepted`.
  - At $n = 3$ unannotated and its re-entry annotated check (inferred depth 7, two terminal caps), Z3 stops with `(:reason-unknown "canceled")` well before 60 s (`Checker: [undecided]`). **Raising `-check_rlimit` from `1000000` to `5000000` flips both `n = 3` unannotated and `n = 3` re-entry from `undecided` to `accepted`.** That directly isolates the resource-limit cutoff on $n = 3$ without attributing it to an unmeasured Z3 search trace; the $m + 2$ absolute-value disjunctions remain a candidate explanation for why larger depths exhaust the limit.
  - At $n \in \{4, 8, 12, 18\}$ (depths 8–30), both written and unannotated checks return `undecided` at `-check_timeout 60000` under `--full-stress`.
- **In-range positive, refuted, out-of-range, and timed-out controls.**
  - At $n = 2$, written depth 5 accepts `(2, 0, 1)` and genuinely refutes both an uncovered caller `(3, 0, 1)` and a non-closing field `(10, 0, 1)`. On unannotated $n = 2$, `(3, 0, 1)` hits `out_of_range` during fallback iteration. The smaller-denominator Euclidean rotation $((3/5, -4/5), (4/5, 3/5))$ with $r = 2$ (denominator 5) keeps fallback iteration in range: unannotated `(2, 0, 1)` is `accepted` and unannotated `(3, 0, 1)` is `refuted`.
  - On Review 61's partial caller (`Probe (10, 0, z)` with `[1/7 ≤ z]`), the rigid contract is `refuted` (`needs more: 9 ≤ z`), whereas adding `_` (`[1/7 ≤ z ∧ _]`) is `accepted` with `9 ≤ x ∧ (1/7) ≤ x`.
  - Running $n = 12$ written with `-check_timeout 2000 -check_rlimit 0` gives a clean solver `timed_out` verdict (`[the solver timed out: canceled; see -check_timeout]`).
  - For $n = 2$ written at depth 4, failure of the sufficient bound $\delta \le r - 1$ alone does not prove invalidity, so `verify_n2_depth4_infeasible` establishes infeasibility directly by an exact nonnegative linear combination: at caller `(2, 0, 1)`, combining the initial lower bounds $X_0 \ge 30/17$ and $Y_0 \ge 16/17$ with $Y_j \ge s_j X_{j-1} - c_j Y_{j-1}$ for $j = 1, 2, 3$ and $Y_4 \ge c_4 Y_3 - s_4 X_3$ yields $X_4 + Y_4/16 \ge 3869581/1931098 > 2049/1024 = 1 + 1025/1024$ with strictly positive multipliers on every lower-bound slack (excluding relaxed openings as well as tight ones). Running that infeasible written certificate under a 15 s cap (`--include-inference-timeout`) yields `subprocess_timed_out` while rigid fallback searches over its 10 private variables.

| Case | Analysis | `-no_check` | Checked (flags) | Role |
| --- | --- | --- | --- | --- |
| Euclidean $(3/5, r=2)$ unannot safe `(2, 0, 1)` / bad `(3, 0, 1)` | `typable` / depth-0 failure | `accepted` / `refuted` | `accepted` / `refuted` (`-check_timeout 60000`) | In-range unannotated control pair |
| `family(2)` written (d=5) / unannot (d=6) / re-entry (d=6) | valid (`FoldedCycle`, all 3 exports verified) | `accepted` | `accepted` (`-check_timeout 60000`) | In-range accepted controls |
| `family(2)` written bad caller `(3, 0, 1)` / bad field `(10, 0, 1)` | invalid | `refuted` | `refuted` (`-check_timeout 60000`) | In-range written refutations |
| `family(2)` unannot bad caller `(3, 0, 1)` | depth-0 failure | `out_of_range` | `out_of_range` (`-check_timeout 60000`) | Fallback overflow |
| `family(3)` written (d=7, 1 cap) | valid (`FoldedCycle`, export verified) | `accepted` | `accepted` (`-check_timeout 60000`) | Largest case accepted at default 1M rlimit |
| `family(3)` unannot & re-entry (d=7, 2 caps) | valid (`FoldedCycle`, exports verified) | `accepted` | `undecided` (`-check_timeout 60000`, 1M rlimit) | Threshold `undecided` case |
| `family(3)` unannot & re-entry (d=7, 2 caps) | valid (`FoldedCycle`, exports verified) | `accepted` | `accepted` (`-check_timeout 60000 -check_rlimit 5000000`) | Obstacle isolation: 5M rlimit decides `unsat` |
| `family(4, 8, 12, 18)` written & unannot (stress) | valid (`FoldedCycle`, exports verified) | `accepted` | `undecided` (`-check_timeout 60000`, `--full-stress`) | Original stress cases |
| `family(4, 8, 12, 18)` re-entry from `-no_check` (stress) | valid (export verified) | `accepted` | not run (same depth as unannot) | Re-entry verified algebraically |
| `family(12)` written | valid (`FoldedCycle`) | `accepted` | `timed_out` (`-check_timeout 2000 -check_rlimit 0`) | Pure solver timeout control |
| `family(2)` written depth 4 | infeasible (exact nonnegative combination: $3869581/1931098 > 2049/1024$) | `subprocess_timed_out` (15 s cap) | `subprocess_timed_out` (15 s cap, `--include-inference-timeout`) | Inference wall-clock timeout control |
| Partial caller `(10, 0, z)` rigid / flexible `_` | needs `9 ≤ z` / valid | `refuted` / `accepted` | `refuted` / `accepted` (`-check_timeout 60000`) | Rigid contract refusal vs flexible strengthening |

## Formal-result audit of the Lean files {#lean}

The Lean files of the historical reviews were inspected by reading (`minix-amd-linux` has no Lean toolchain; no Lean file was modified). Every citation above matches their exact statements and records their hypotheses and scope boundaries:

- **`jca/agent-collab/thesis-review-61.lean` (`namespace FoldedCycle`, over `ℝ`).**
  - `tight_length`: given `c^2 + D*s^2 = 1`, proves `(c*x + D*s*y)^2 + D*|c*y - s*x|^2 = x^2 + D*y^2`. `relaxed_length`: given `0 ≤ D`, `c^2 + D*s^2 = 1`, `-(c*y - s*x) ≤ z`, and `c*y - s*x ≤ z`, proves `x^2 + D*y^2 ≤ (c*x + D*s*y)^2 + D*z^2`.
  - `tight_wedge`: requires `0 ≤ c`, `0 ≤ b`, `0 ≤ s`, `0 ≤ y`, and `(c*c - b*s)*y ≤ 2*c*s*x` (with `b = D*s`) to prove `c*|c*y - s*x| ≤ s*(c*x + b*y)`. `propagate_wedge`: requires `0 ≤ c`, `0 ≤ s`, `0 ≤ x`, `0 ≤ y`, `y ≤ k*x`, and `k*(c*c - b*s) ≤ 2*c*s` to prove `(c*c - b*s)*y ≤ 2*c*s*x`. In our examples, every stage uses `a_j = 2^{-j}`, `D > 0`, and `c_j, s_j > 0`, while the initial absolute-value bounds enforce `x_0, y_0 ≥ 0`, preserving `x_j, y_j ≥ 0` inductively.
  - `cap_bounds`: requires `0 ≤ y` and `(D - a^2)*y ≤ 2*a*x` to prove `x^2 + D*y^2 ≤ (x + a*y)^2 ∧ D*(x + a*y)^2 ≤ (D + a^2)*(x^2 + D*y^2)`.
  - `child_caps`: requires `0 ≤ d`, `0 ≤ t`, `0 ≤ R`, `R ≤ H*t`, `R ≤ 1 + L*t`, `d ≤ r - 1`, and `d*H ≤ L*(r - 1)` to prove `(1 + d)*R ≤ H*(r*t) ∧ (1 + d)*R ≤ 1 + L*(r*t)` for arbitrary `L`.
  - `caller_caps` (`0 ≤ d`, `0 ≤ t`, `R ≤ h*t`, `R ≤ 1 + t`, `(1 + d)*h ≤ H`, `d*h ≤ r - 1`) and `finite_precision` (`0 < D`, `0 < h`, `h < H`, `1 < r`) are stated for the one-step horizon $L = r$; general horizon $L = r^N$ combines `child_caps` with `child_prefix` (given `earlier : ∀ w, w.length < N → guard (follow field w p)` and `frontier : ∀ w, w.length = N → guard (follow field w p)`) and the separate caller bound `(1 + d)*R ≤ 1 + r^N*t`.
  - **Bridging steps outside Lean:** `FoldedCycle` works over `ℝ` rather than `ℚ` (rational inequalities embed into `ℝ`), and passing from `D*(x + a*y)^2 ≤ (D + a^2)*R^2` to `x + a*y ≤ (1 + a^2/(2*D))*R` uses `(1 + δ)^2 = 1 + 2δ + δ^2 ≥ 1 + 2δ` for `δ = a^2/(2*D) ≥ 0`.
- **`jca/agent-collab/thesis-review-62.lean` (`namespace RequiredFields`, over `ℚ`-modules).**
  - `hull_safe` (`∀ x ∈ seeds, guard x ≤ 0`) and `hull_inductive` (`∀ e x, x ∈ seeds → Generated seeds (field e x)`) lift safety and field closure to the rational conic hull `Generated seeds`.
  - `caller_certificate` requires all seven hypotheses: `0 < N`, seed closure (`∀ e x, x ∈ seed → field e x ∈ seed`), orbit closure (`∀ e x, x ∈ orbit → field e x ∈ orbit`), horizon entry (`∀ v ∈ positive, ∀ w, w.length = N → follow field v w ∈ seed`), seed safety (`∀ x ∈ seed, guard x ≤ 0`), orbit safety (`∀ x ∈ orbit, guard x ≤ 0`), and early-prefix safety (`∀ v ∈ positive, ∀ w, w.length < N → guard (follow field v w) ≤ 0`). Following [thesis-review-62.md](thesis-review-62.html#witnesses), `seed` is instantiated not as the finite set of inner-box corner images itself — since every field multiplies slack by $r_e > 1$, a corner image of maximal slack maps outside any finite positive-slack set — but as the **rational cone generated by those finitely many corner images** under words of length $< m$ (where $r_{\min}^m \ge K$ maps the inner box into itself). That infinite cone satisfies `seed_step`: any corner image of depth $< m - 1$ maps to a corner image of depth $< m$, any corner image of depth $m - 1$ maps into the inner box and thus into the nonnegative span of the depth-$0$ box corners, and linearity closes the entire cone under every `field e`. For each positive-slack caller generator `v`, repeated fields keep measured norm bounded while multiplying slack by at least $r_{\min}^N$, so for sufficiently large $N$ every length-$N$ word enters the inner box and therefore `seed`, discharging `horizon`. Polyhedrality of the resulting certificate is external to the Lean theorem: because `seed` is finitely generated (by the depth-$< m$ corner images), `orbit` is empty (at positive slack) or finite (from the finite residue graph), and the depth-$< N$ prefix of the finite caller generator list `positive` is finite, the conic hull `Generated` of their union is generated by a finite set of rational vectors.
  - `follow_representative` requires both the base-case identity `rep root v = v` and all edge equations `∀ e s, field e (rep s v) = rep (next e s) v` to conclude `∀ w, ∃ s, follow field v w = rep s v`. Finiteness of the residue state type `S` is external to the Lean theorem (from the finiteness of $\mathrm{GL}_k(\mathbb{F}_\ell)$); in our examples, `rep root = I`, discharging `rep root v = v` identically.
  - **Unformalized steps in Review 62:** the necessity direction (compact closure of the isometry semigroup, centroid argument on the moving subspace, bounded zero-slack slice implying a finite vertex permutation), Minkowski's torsion-free congruence kernel lemma at an odd prime $\ell$ (citing Serre), and affine frame recovery / Cholesky positive-definiteness remain prose and Python checks in [thesis-review-62.md](thesis-review-62.html) and [thesis-review-62.py](thesis-review-62.py).

## Running the replay {#replay}

```sh
# Standalone exact arithmetic, O3/O9 geometry, and FoldedCycle algebraic checks:
python3 jca/agent-collab/thesis-review-61-62-controls.py

# Default compiler suite (in-range pairs, M_cross cliff, O9 controls, n=2/n=3 threshold, solver timeout):
python3 jca/agent-collab/thesis-review-61-62-controls.py --compiler _build/install/default/bin/invargent

# Full stress suite (adds 60s checked runs for n=4, 8, 12, 18 and the 15s n=2 depth-4 inference timeout):
python3 jca/agent-collab/thesis-review-61-62-controls.py --compiler _build/install/default/bin/invargent --full-stress --include-inference-timeout
```
