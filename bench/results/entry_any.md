# The CHC problems without the root preconditions

The verdicts come from `bench/evaluate.py --entry any`. This report was rendered again from the recorded `entry_any.csv` at `bf0f5556`.

Toolchain and machine for the solver run:

- date: 2026-11-30T23:44:41
- invargent: 2b7ffa1b5a2ae5f93a4cb86ade12561f4d056794
- ocaml: 5.5.1
- machine: macOS-27.2.1-arm64-arm-64bit-Mach-O, Apple M4 Pro, 14 cores
- spacer: Z3 version 5.4.1 - 64 bit
- spacer_int: Z3 version 5.4.1 - 64 bit
- eldarica: Eldarica v2.3
- golem: not installed
- limits: InvarGenT 180 s per program, each CHC solver 60 s

By default the export starts each root, a definition that no later definition uses, from the precondition InvarGenT inferred for it (`-horn_entry inferred`). With `-horn_entry any` the root starts from every input, so a solution has to make it safe everywhere. This run exports each problem both ways and gives both to the same solvers. The problems are those of the accepted programs whose clauses are ordinary CHC with at least one predicate.

## Summary

**Of the 114 problems, 70 received an unsat verdict under `-horn_entry any`.** Every solver answered unsat on 70.
For 70 of these problems, a checked solution satisfies the default clauses on a reading where a solver reported unsat under `any`.
42 have a solution from some solver that passes InvarGenT's check. Every solver left 2 undecided.

Over the reals, InvarGenT's answer solves the `any` clauses for 42 problems. It solves the default clauses and reports failures only at entries under `any` for 69. If the inferred root preconditions are the weakest ones, those problems have no solution. The answer gives no sat or unsat prediction for `constructor_value_bounds`, `inferred_folded_cycle`, `weighted_prefix_cycle`.

An unsat verdict comes with no certificate that InvarGenT checks. The integer reading weakens the clauses, so unsat on it implies unsat over the reals, and not the reverse.

| tier | problems | entry clauses change | answer stops at an entry | unsat by some solver | unsat by every solver | spacer, inferred | spacer, any | spacer_int, inferred | spacer_int, any | eldarica, inferred | eldarica, any |
|---|---|---|---|---|---|---|---|---|---|---|---|
| dsolve | 61 | 60 | 60 | 60 | 60 | 57 / 0 / 4 | 1 / 60 / 0 | 59 / 0 / 2 | 1 / 60 / 0 | 59 / 0 / 2 | 1 / 60 / 0 |
| gadt | 15 | 1 | 1 | 1 | 1 | 10 / 0 / 5 | 9 / 1 / 5 | 11 / 0 / 4 | 10 / 1 / 4 | 15 / 0 / 0 | 14 / 1 / 0 |
| sprint | 38 | 9 | 8 | 9 | 9 | 25 / 0 / 13 | 24 / 9 / 5 | 25 / 0 / 13 | 24 / 9 / 5 | 27 / 0 / 11 | 26 / 9 / 3 |
| all | 114 | 70 | 69 | 70 | 70 | 92 / 0 / 22 | 34 / 70 / 10 | 95 / 0 / 19 | 35 / 70 / 9 | 101 / 0 / 13 | 41 / 70 / 3 |

A solver's cell counts sat / unsat / undecided, where undecided is unknown, a timeout or an error. "Entry clauses change" counts the problems whose two exports differ, which happens when a root's inferred scheme has a numeric constraint. "Answer stops at an entry" counts those where InvarGenT's answer solves the default clauses and no longer solves the `any` clauses, over the reals.

## Cross-check against InvarGenT's answer

The table lists mismatches, definite verdicts without a prediction for the solver's reading, and failed answer or model checks. A problem expected unsat and found sat, with a solution that passes InvarGenT's check, has a root that is safe on more inputs than its inferred precondition admits. A problem expected sat and found unsat points at the export or at the solver.

| program | solver | expected | verdict | detail |
|---|---|---|---|---|
| constructor_value_bounds | spacer | no prediction | unsat | InvarGenT's answer check fails at the arm at line 7, column 4 of the definition of append; the definition of unpack; the entry of use |
| constructor_value_bounds | spacer_int | no prediction | unsat | InvarGenT's answer check fails at the arm at line 7, column 4 of the definition of append; the definition of unpack; the entry of use |
| constructor_value_bounds | eldarica | no prediction | unsat | InvarGenT's answer check fails at the arm at line 7, column 4 of the definition of append; the definition of unpack; the entry of use |
| inferred_folded_cycle | eldarica | no prediction | sat | InvarGenT's answer supplies no prediction for this reading (model check: passes) |

Undecided under `-horn_entry any`:

| program | solver | expected | any | inferred |
|---|---|---|---|---|
| avl_tree | spacer | sat | timeout | timeout |
| binary_plus | spacer | sat | timeout | timeout |
| binary_plus | spacer_int | sat | timeout | timeout |
| caller_cyclic_value | spacer | sat | timeout | timeout |
| caller_cyclic_value | spacer_int | sat | timeout | timeout |
| flatten_pairs | spacer | sat | timeout | timeout |
| flatten_pairs | spacer_int | sat | timeout | timeout |
| flatten_quadrs | spacer | sat | timeout | timeout |
| flatten_quadrs | spacer_int | sat | timeout | timeout |
| flatten_septs | spacer | sat | timeout | timeout |
| flatten_septs | spacer_int | sat | timeout | timeout |
| inferred_folded_cycle | spacer |  | timeout | timeout |
| inferred_folded_cycle | spacer_int |  | timeout | timeout |
| moving_cap_interval | spacer_int | sat | timeout | timeout |
| signed_tag | spacer | sat | timeout | timeout |
| signed_tag | eldarica | sat | unknown | unknown |
| weighted_prefix_cycle | spacer |  | timeout | timeout |
| weighted_prefix_cycle | spacer_int |  | timeout | timeout |
| weighted_prefix_cycle | eldarica |  | unknown | unknown |
| word_guard_cycle | spacer | sat | timeout | timeout |
| word_guard_cycle | spacer_int | sat | timeout | timeout |
| word_guard_cycle | eldarica | sat | unknown | unknown |

## Programs

"Root preconditions" shows the constraints of roots that have one signature each. "Answer" is InvarGenT's answer checked against the `any` clauses over the reals, and "answer, Int" against the integer reading. Each solver has its verdict on the default export, then its verdict, time and checked solution under `any`.

| program | tier | root preconditions | answer | answer, Int | spacer, inferred | spacer, any | (s) | solution | spacer_int, inferred | spacer_int, any | (s) | solution | eldarica, inferred | eldarica, any | (s) | solution |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| affine_cyclic_values | sprint |  | passes | passes | sat | sat | 0.03 | passes | sat | sat | 0.02 | passes | sat | sat | 0.03 | passes |
| affine_tag | sprint |  | passes | passes | sat | sat | 0.02 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| avl_tree | gadt |  | passes | passes | timeout | timeout | 60.01 |  | sat | sat | 0.35 | passes | sat | sat | 0.66 | passes |
| binary_plus | gadt |  | passes | passes | timeout | timeout | 60.02 |  | timeout | timeout | 60.03 |  | sat | sat | 0.06 | passes |
| binary_upper_bound | gadt |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.03 | passes |
| binomial_heap_nonrec | gadt |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| broader_guard | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| caller_cyclic_value | sprint |  | passes | passes | timeout | timeout | 60.02 |  | timeout | timeout | 60.02 |  | sat | sat | 0.57 | passes |
| capped_climb | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| capped_pair | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes | sat | sat | 0.02 | passes |
| choice_arms | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| concat_strings | gadt |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| constructor_value_bounds | sprint | use: 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| constructor_value_view | sprint |  | passes | passes | sat | sat | 0.02 | passes | sat | sat | 0.02 | passes | sat | sat | 0.02 | passes |
| crossing_caps | sprint | climb: j ≤ 0 ∧ i≤max (1, -2 j + -2) ∧ min (0, -i)≤j ∧ min (-n + k + -20, 0)≤j | fails | fails | timeout | unsat | 0.02 |  | timeout | unsat | 0.01 |  | unknown | unsat | 0.05 |  |
| double_rate_supplier | sprint | climb: i + 2 j ≤ 1 ∧ j ≤ 0 ∧ min (-n + k + -20, 0)≤j ∧ min (0, -i)≤j | fails | fails | timeout | unsat | 0.01 |  | timeout | unsat | 0.02 |  | unknown | unsat | 0.03 |  |
| equal_triple | sprint |  | passes | passes | sat | sat | 0.03 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| filter | gadt |  | passes | passes | sat | sat | 0.02 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| filter_map | gadt |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| flatten_pairs | gadt |  | passes | passes | timeout | timeout | 60.02 |  | timeout | timeout | 60.02 |  | sat | sat | 0.04 | passes |
| flatten_quadrs | gadt |  | passes | passes | timeout | timeout | 60.02 |  | timeout | timeout | 60.02 |  | sat | sat | 0.04 | passes |
| flatten_septs | gadt |  | passes | passes | timeout | timeout | 60.02 |  | timeout | timeout | 60.02 |  | sat | sat | 0.04 | passes |
| guard_contract | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.03 | passes |
| inferred_folded_cycle | sprint |  | undecided | undecided | timeout | timeout | 60.01 |  | timeout | timeout | 60.02 |  | sat | sat | 5.91 | passes |
| liquid_bcopy | dsolve | bcopy: k ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bcopy_simpler | dsolve | bcopy: k ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bsearch | dsolve | bsearch: 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bsearch2 | dsolve | bsearch: 0 ≤ n + 1 | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  |
| liquid_bsearch2_harder1 | dsolve | bsearch: 0 ≤ n + 1 | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bsearch2_harder2 | dsolve | bsearch: 0 ≤ n + 1 | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bsearch2_harder3 | dsolve | bsearch: 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_bsearch2_simpler | dsolve | look: n + 1 ≤ i ∧ k ≤ n + 1 ∧ 0 ≤ k | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bsearch2_simpler2 | dsolve | bsearch: 0 ≤ n + 1 | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bsearch_harder | dsolve | bsearch: 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_bsearch_simpler | dsolve |  | passes | passes | sat | sat | 0.02 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| liquid_dotprod | dsolve | dotprod: k ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_dotprod_simpler | dsolve | dotprod: k ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_fft | dsolve | fft: n + 1 ≤ k ∧ 1 ≤ n | fails | fails | timeout | unsat | 0.02 |  | timeout | unsat | 0.01 |  | unknown | unsat | 0.06 |  |
| liquid_fft_ffor | dsolve | ffor: k ≤ n ∧ j ≤ i | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_fft_simpler | dsolve | fft: 1 ≤ n | fails | fails | timeout | unsat | 0.01 |  | timeout | unsat | 0.01 |  | unknown | unsat | 0.05 |  |
| liquid_gauss | dsolve | gauss: n ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.07 |  |
| liquid_gauss2 | dsolve | gauss: n + 1 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.06 |  |
| liquid_gauss_asserted | dsolve | gauss: 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.07 |  |
| liquid_gauss_harder_asserted | dsolve | gauss: n + 1 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.07 |  |
| liquid_gauss_rowElim | dsolve | rowElim: k ≤ j ∧ n + 1 ≤ i ∧ k ≤ i ∧ 0 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_gauss_rowMax_2 | dsolve | rowMax: 0 ≤ n ∧ 0 ≤ k ∧ i + 1 ≤ m ∧ i + 1 ≤ j ∧ 0 ≤ i | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  | sat | unsat | 0.04 |  |
| liquid_gauss_rowSwap | dsolve | rowSwap: 0 ≤ j ∧ n + 1 ≤ i ∧ k + 1 ≤ i ∧ 0 ≤ k ∧ 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_gauss_simpler | dsolve | gauss: n + 1 ≤ k ∧ 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.04 |  |
| liquid_gauss_simpler_asserted | dsolve | gauss: 0 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.07 |  |
| liquid_heapsort | dsolve | heapsort: i ≤ k ∧ k ≤ n; print_array: 0 ≤ n ∧ k ≤ i | fails | fails | timeout | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.04 |  |
| liquid_heapsort_heapify | dsolve | heapify: i ≤ k ∧ 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_heapsort_heapsort | dsolve | heapsort: i ≤ n ∧ k ≤ n ∧ 0 ≤ k | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_heapsort_heapsort_simpler | dsolve | heapsort: k ≤ n ∧ 0 ≤ k | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_isort | dsolve | insertSort: n + 1 ≤ i ∧ 0 ≤ k ∧ 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  | sat | unsat | 0.03 |  |
| liquid_isort_full | dsolve | sortRange: k + n ≤ i ∧ 0 ≤ n ∧ 1 ≤ i | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.04 |  |
| liquid_isort_harder | dsolve | insertSort: 1 ≤ i ∧ k + n ≤ i ∧ 0 ≤ k | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.03 |  |
| liquid_isort_simpler | dsolve | insertSort: k + n ≤ i ∧ 0 ≤ k | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_isort_simpler1 | dsolve | insertSort: 0 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_isort_simpler2 | dsolve | insertSort: 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.12 |  |
| liquid_isort_simpler3 | dsolve | insertSort: n + 1 ≤ i ∧ 0 ≤ k | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  | sat | unsat | 0.03 |  |
| liquid_matmult | dsolve | matmul: j ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.04 |  |
| liquid_queen | dsolve | queens: 1 ≤ n | fails | fails | sat | unsat | 0.03 |  | sat | unsat | 0.02 |  | sat | unsat | 0.03 |  |
| liquid_queen_simpler | dsolve | queens: 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_simplex | dsolve | simplex: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.07 |  |
| liquid_simplex_harder | dsolve | main_test: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.07 |  |
| liquid_simplex_step_2 | dsolve | is_neg: n ≤ i + 1 ∧ 1 ≤ k; unb1: 0 ≤ j ∧ 1 ≤ i ∧ 0 ≤ k + 1 ∧ 0 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.02 |  | sat | unsat | 0.03 |  |
| liquid_simplex_step_2a | dsolve | is_neg: n ≤ i + 1 ∧ 1 ≤ k; main_step6_test: 1 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.02 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_simplex_step_3 | dsolve | enter_var: i ≤ m + 1 ∧ 1 ≤ j ∧ 0 ≤ k | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_simplex_step_3a | dsolve | main_step3_test: 3 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_simplex_step_4a | dsolve | main_step3_test: 4 ≤ k ∧ 2 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_simplex_step_5a | dsolve | main_step3_test: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.04 |  |
| liquid_simplex_step_6_2 | dsolve | row_op_aux2: n + 1 ≤ m ∧ k + 1 ≤ j ∧ i + 1 ≤ j ∧ 0 ≤ i ∧ 0 ≤ k ∧ 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_simplex_step_6_3 | dsolve | row_op_aux3: k + 1 ≤ m ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_simplex_step_6a | dsolve | main_step6_test: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_simplex_step_6a_1 | dsolve | main_step6_test: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_simplex_step_6a_2 | dsolve | main_step6_test: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_simplex_step_6a_3 | dsolve | main_step6_test: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_simplex_step_7a | dsolve | main_step6_test: 2 ≤ k ∧ 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_tower | dsolve | play: 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_tower_asserted | dsolve | play: 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.03 |  |
| liquid_tower_harder | dsolve | initialize: n ≤ k + 1; move: m ≤ n + 1 ∧ m ≤ i ∧ j + m ≤ k ∧ 0 ≤ m ∧ j + 1 ≤ k ∧ 0 ≤ j ∧ i ≤ k ∧ 1 ≤ i ∧ n ≤ k | fails | fails | timeout | unsat | 0.01 |  | sat | unsat | 0.02 |  | sat | unsat | 0.03 |  |
| liquid_tower_showposts | dsolve | showposts: i ≤ n + 1 ∧ i ≤ k + 1 ∧ 0 ≤ i | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_tower_simpler | dsolve | move: m ≤ n + 1 ∧ m ≤ i ∧ j + m ≤ k ∧ j + 1 ≤ k ∧ 0 ≤ j ∧ i ≤ k ∧ 1 ≤ i ∧ n ≤ k | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_vecswap | dsolve | swap_interval: i + n ≤ j ∧ i + k ≤ j ∧ 0 ≤ k ∧ 0 ≤ n ∧ 1 ≤ j | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| liquid_vecswap_simpler | dsolve | swap_interval: i + k ≤ j ∧ i + n ≤ k ∧ 0 ≤ n ∧ 1 ≤ j | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| list_head | gadt | head: 1 ≤ n | fails | fails | sat | unsat | 0.01 |  | sat | unsat | 0.01 |  | sat | unsat | 0.02 |  |
| local_guard_helper | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| local_guard_pair | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes | sat | sat | 0.02 | passes |
| local_packed_guards | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| max_capped_climb | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.03 | passes |
| moving_cap_interval | sprint |  | passes | passes | sat | sat | 0.34 | passes | timeout | timeout | 60.02 |  | sat | sat | 0.05 | passes |
| moving_floor | sprint |  | passes | passes | sat | sat | 0.02 | passes | sat | sat | 0.02 | passes | sat | sat | 0.03 | passes |
| moving_floor_calls | sprint | climb: i ≤ 1 ∧ 0 ≤ j ∧ j≤max (0, i) ∧ j≤max (n + -k + 20, 0) | fails | fails | timeout | unsat | 0.03 |  | timeout | unsat | 0.02 |  | unknown | unsat | 0.05 |  |
| mutual_recursion_eval | gadt |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| mutual_recursion_eval_docs | gadt |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| mutual_simple_recursion_eval | gadt |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| observed_coordinate | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| opaque_guard | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| redundant_supplier | sprint | climb: i ≤ 1 ∧ j ≤ 0 ∧ min (0, -i)≤j ∧ min (-n + k + -20, 0)≤j | fails | fails | timeout | unsat | 0.01 |  | timeout | unsat | 0.01 |  | unknown | unsat | 0.03 |  |
| reflected_floor | sprint | climb: i ≤ 1 ∧ j ≤ 0 ∧ min (0, -i)≤j ∧ min (-n + k + -20, 0)≤j | fails | fails | timeout | unsat | 0.02 |  | timeout | unsat | 0.02 |  | unknown | unsat | 0.04 |  |
| separating_pair | sprint |  | passes | passes | sat | sat | 0.02 | passes | sat | sat | 0.02 | passes | sat | sat | 0.03 | passes |
| shared_result_allowance | sprint |  | passes | passes | sat | sat | 0.02 | passes | sat | sat | 0.03 | passes | sat | sat | 0.04 | passes |
| shifted_capped_climb | sprint |  | passes | passes | sat | sat | 0.03 | passes | sat | sat | 0.03 | passes | sat | sat | 0.04 | passes |
| signed_tag | sprint |  | passes | passes | timeout | timeout | 60.03 |  | sat | sat | 15.89 | passes | unknown | unknown | 60.02 |  |
| simple_when | gadt |  | passes | passes | sat | sat | 0.04 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| skew_floor | sprint | climb: i ≤ 1 ∧ 0 ≤ j ∧ j≤max (0, i) ∧ j≤max (-k + 20, 0) | fails | fails | timeout | unsat | 0.01 |  | timeout | unsat | 0.01 |  | unknown | unsat | 0.03 |  |
| split_shifted_climb | sprint |  | passes | passes | sat | sat | 0.03 | passes | sat | sat | 0.02 | passes | sat | sat | 0.03 | passes |
| state_coordinate | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| tagged_floor | sprint | climb: i ≤ 1 ∧ 0 ≤ j ∧ j≤max (0, i) ∧ j≤max (n + -k + 20, 0) | fails | fails | timeout | unsat | 0.01 |  | timeout | unsat | 0.01 |  | unknown | unsat | 0.02 |  |
| tighter_supplier | sprint | climb: i + j ≤ 1 ∧ j ≤ 0 ∧ min (0, -i)≤j ∧ min (-n + k + -20, 0)≤j | fails | fails | timeout | unsat | 0.01 |  | timeout | unsat | 0.01 |  | unknown | unsat | 0.02 |  |
| unit_floor_shift | sprint |  | passes | passes | sat | sat | 0.48 | passes | sat | sat | 0.65 | passes | sat | sat | 0.03 | passes |
| unreachable_payload | sprint |  | passes | passes | sat | sat | 0.01 | passes | sat | sat | 0.01 | passes | sat | sat | 0.02 | passes |
| weighted_prefix_cycle | sprint |  | undecided | undecided | timeout | timeout | 60.02 |  | timeout | timeout | 60.02 |  | unknown | unknown | 60.02 |  |
| word_guard_cycle | sprint |  | passes | passes | timeout | timeout | 60.02 |  | timeout | timeout | 60.02 |  | unknown | unknown | 60.01 |  |
