# Justifying review 40's guard cut under disjunction

[Thesis review 40](../../../jca/agent-collab/thesis-review-40.md#cut) strengthens a guarded numeric implication $D_i \Rightarrow C_i$ to $(D_i \land H_i) \Rightarrow C_i$ whenever the full premise $P$ (or $P$, $D_i$, and strictly shorter active providers) entails $H_i$. The review states that InvarGenT solves $P$, reads constant bindings from the equation part of its solved form, and uses a disjunction only when one arm is refuted or implies the other. This companion note supplies the derivation between the numeric solver and the cut, traces every variable and quantifier along the path into a guard, and pins the disjunction boundaries with Lean proofs, independent Z3 checks, and OCaml solver tests.

The historical review, its [Lean file](../../../jca/agent-collab/thesis-review-40.lean), and its [replay script](../../../jca/agent-collab/thesis-review-40.py) stay intact.

## 1. The entailment obligation

Fix one pass of the numeric abduction problem. Its active rows are quantifier-free implications $D_i \Rightarrow C_i$ under one shared quantifier prefix $Q$ (`src/search/NumSort.ml:44-45, 217-222`). Write $P$ for the conjunction of the conclusions of the active rows with empty numeric premise (`given`, including the live negative proposal `(true, [], [], neg_atoms)` prepended at `src/search/NumSort.ml:617`).

For a fixed valuation $\rho$ of all variables in $Q$ (including the witnesses chosen by a candidate answer $A$):

- **Unconditional cut.** If $P \models H_i$ at every valuation for each row $i$, then
  $$P \land \bigwedge_i (D_i \Rightarrow C_i) \quad\longleftrightarrow\quad P \land \bigwedge_i ((D_i \land H_i) \Rightarrow C_i).$$
- **Ranked conditional cut.** Give each row $i$ the natural-number rank $|D_i|$ (its atom count). Write $S_i$ for the conclusions $C_j$ of active nonempty-premise, nonempty-conclusion rows with $|D_j| < |D_i|$ and syntactic containment $D_j \subseteq D_i$ (`NumDefs.subformula`, which implies $D_i \Rightarrow D_j$). If $P \land D_i \land \bigwedge S_i \models H_i$ at every valuation for each $i$, then the same equivalence holds.
- **Preservation of live witnesses.** Among valuations satisfying any candidate answer $A$ that solves the original pass, every guard $D_i$ keeps the exact same live witnesses after importing $H_i$.

In [Cut.lean](Cut.lean), `ranked_cut_supplied` bridges `S_i` directly to `GroundedClients.ranked_cut` from [thesis-review-40.lean](../../../jca/agent-collab/thesis-review-40.lean#L23-L25). `guarded_cut_indexed` specializes `ranked_cut` to the unconditional case with indexed $H_i$ (whereas `GroundedClients.guarded_cut` takes one common $H$). `live_witnesses_supplied` composes `ranked_cut_supplied` with `GroundedClients.same_live_witnesses`. `Prefix.equiv` lifts pointwise equivalence through any alternating quantifier prefix $Q$.

## 2. Conjunctions: why the solved equation map is entailed

When the direct numeric abduction pass fails, `NumSort.run_abd_core` (`src/search/NumSort.ml:232-242`; historically `NumS.abd` at `f11480e`) extracts constant bindings through `constants vars cnj`. That helper calls `NumLogic.satisfiable_case_charged` (`src/NumLogic.ml:2436-2450`; historically `satisfiable_exn`) with `uni_v = fun _ -> false`, `cmp_v = state_cmp_v`, `round_int = false`, and `strict = false`, and then filters the returned map `eqs` to degree-1 variables whose right-hand side has no variables (`Coord.as_var m = Some v`, `vs = []`, `v ∈ vars`).

The outer solver `NumLogic.solve_get_eqn` (`src/NumLogic.ml:1889-1925`) iterates `solve_aux` (`:1635-1886`) until no new implicit equalities appear. Over any valuation $\rho$ into the rationals (and hence into $\mathbb{Z} \subset \mathbb{Q}$), each step preserves semantic consequences of `cnj`:

1. **Pivoting and substitution (`elim`, `apply_sb_to_eqs`, `apply_sb_to_ineqs`, `subst_w`).** Solving $k \cdot m + r = 0$ with $k \neq 0$ for $m = (-1/k)\,r$ yields an equivalent equation. Substituting that right-hand side into another equation or inequality preserves truth at $\rho$ while leaving the pivot equation stored in `eqs`.
2. **Fourier–Motzkin projection and monotonic closure (`proj`, `trans_affine`, `src/NumLogic.ml:1614-1630, 1775-1827`).** Combining $L \le m$ and $m \le R$ yields $L \le R$ (`fm_trans` in [Propagate.lean](Propagate.lean)). Replacing a coordinate by a smaller or larger bound according to coefficient sign preserves $\le$.
3. **Antisymmetry implicit equalities (`apply_sb_to_ineqs` at `:1687-1689`, `project` at `:1775-1781`).** Whenever opposing bounds coincide ($L \le m$ and $m \le L$), the solver emits $m = L$ (`antisymm_implicit_eq`). `solve_get_eqn` feeds every implicit equality back into `solve_aux` as `~eqn:implicits`.
4. **Recovering equations from `eqs`.** `equation_of_binding` and `unsubst` (`src/NumLogic.ml:641-644`) turn a map entry $m \mapsto (r, c)$ back into $-m + r + c = 0$. When $r$ is empty, the entry asserts $m = c$.

## 3. Extrema and disjunctions

Numeric disjunctions enter `cnj` as two atom forms (`src/Smt.ml:263-270`, formalized by `InvarGenT.Rational.Atom.holds` in [Atoms.lean](../Rational/Atoms.lean#L63-L98)):

- `Opti (s, t)` asserts $\max(s, t) = 0$, i.e., $s \le 0 \land t \le 0 \land (s = 0 \lor t = 0)$ (`Axis.max_iff`).
- `Subopti (s, t)` asserts $\min(s, t) \le 0$, i.e., $s \le 0 \lor t \le 0$ (`Axis.min_iff`).

Under a common context $B$, a binding $H$ survives a disjunction $A_1 \lor A_2$ if and only if both disjuncts entail it (`disj_entails_iff` in [Cut.lean](Cut.lean)):
$$B \land (A_1 \lor A_2) \models H \quad\Longleftrightarrow\quad (B \land A_1 \models H) \;\land\; (B \land A_2 \models H).$$

Three cases arise:

- **Shared by both live disjuncts.** Both $B \land A_1$ and $B \land A_2$ are satisfiable and both entail $H$. Then $H$ holds globally (`disj_entails_shared`).
- **One live branch only.** $B \land A_1$ entails $H$, while $B \land A_2$ has a model violating $H$. Then $B \land (A_1 \lor A_2) \not\models H$, and importing $H$ into a global guard is unsound. The binding stays valid locally inside $A_1$ via `branch_local_cut`:
  $$((P_1 \lor P_2) \land (D \Rightarrow C)) \;\longleftrightarrow\; ((P_1 \land ((D \land H) \Rightarrow C)) \lor (P_2 \land (D \Rightarrow C))).$$
- **Inconsistent branch.** $B \land A_2$ is unsatisfiable, so $B \land A_2 \models H$ holds vacuously (`disj_entails_inconsistent_right`). Every consequence of the surviving live branch holds globally. When the solver detects that the entire premise is unsatisfiable over $\mathbb{Q}$, `satisfiable_case_charged` raises `Contradiction` and `constants` returns `None`. Because `constants` runs the rational relaxation (`round_int = false`), it can miss integer-only contradictions such as $2i = 1$ (which admits $i = 1/2$ over $\mathbb{Q}$; even with `round_int = true`, `src/NumLogicTest.ml:2257-2258` notes that the linear relaxation misses the parity contradiction $2k = 2m + 1$) and can miss nonlinear contradictions (though polynomial cancellation inside `satisfiable_case_charged` does reject direct ones such as $n \cdot m = k \land k = n \cdot m + 1$, `src/NumLogicTest.ml:4236-4240`). Even on a missed integer-only or nonlinear contradiction, every binding returned by `constants` remains entailed over $\mathbb{Q}$ and hence vacuously over $\mathbb{Z}$.

`solve_aux` resolves extrema only through `propagate` (`src/NumLogic.ml:1858-1878`), after substituting `solved_eqs` into both arms:

- **For `Opti (s, t)`.** `optis1` (`:1724-1725`) first adds $s \le 0$ and $t \le 0$ (`opti_bounds`), alongside the zero-arm disjunction $s = 0 \lor t = 0$. If either arm reduces to $0$, the disjunction is tautological and dropped. If one arm reduces to a nonzero constant, `propagate` emits the other arm as an implicit equality (`propagate_opti_const_left`, `propagate_opti_const_right`). If $s - t = d$ is constant, then the constant difference selects the larger arm and the full `Opti` hypothesis ($s \le 0 \land t \le 0$ together with $s = 0 \lor t = 0$) forces that arm to zero: when $d \ge 0$, $t \le s \le 0$ forces $s = 0$ even if $t = 0$ (`propagate_opti_diff_nonneg`); when $d < 0$, $s < t \le 0$ rules out $s = 0$ so $s = 0 \lor t = 0$ forces $t = 0$ (`propagate_opti_diff_neg`).
- **For `Subopti (s, t)`.** If either arm reduces to a nonpositive constant, the disjunction is dropped. If one arm reduces to a strictly positive constant, `propagate` emits the other arm as an inequality (`propagate_subopti_const_left`, `propagate_subopti_const_right`). If $s - t = d$ is constant, the weaker arm is entailed: $s \le 0$ when $d \le 0$ and $t \le 0$ when $d > 0$ (`propagate_subopti_diff_nonpos`, `propagate_subopti_diff_pos`). A `Subopti` whose arms have opposite leading signs and a nonpositive positive combination is a tautology and dropped (`subopti_pos_comb_taut`, `:1875-1878`).
- **Residual extrema stay unsplit.** Any other extremum remains as `Left (s, t)`.

After `solve` finishes, `satisfiable_case_charged` (`src/NumLogic.ml:2446-2450`) calls `state_has_case` (`exists_linear_case` over `choice_arms`) strictly as a Boolean feasibility guard. It discards every arm-local `eqs` produced inside `exists_linear_case` and returns the outer `(eqs, ineqs, optis, suboptis)` obtained before splitting. Consequently, `constants` never leaks a one-branch binding into a guard, while remaining safely incomplete on cases that require cross-arm reasoning (such as disjoint live arms that both force $k = 0$, or an arm refuted only by inequalities without pinning the flag to a constant).

## 4. Passage into the guard, quantifiers, and scope

In `src/search/NumSort.ml:243-264`, Stage 1 (`Const_global`) passes `fun _ -> global` to `NumAbdBranches.abd_branches`. When Stage 1 fails or finds no constants, Stage 2 (`Const_local`) computes a local map for each distinct guard `d` from `given @ d @ supplied` whenever `local` adds at least one binding absent from `global`. `fixed_for d` then looks up `List.assoc d local` (falling back to `global` at `:263`). Although `local` replaces `global` for that guard rather than merging with it, `given @ d @ supplied` already includes `given`, so both maps are entailed by $P \land D_i \land \bigwedge S_i$.

In `src/search/NumAbdBranches.ml:294-339`, each row filters `fixed = fixed_for prem` to variables occurring in `prem`, prepends `unsubst` to `d_eqn`, solves the guard with `solve_get_eqn`, and splits any remaining guard extrema with `choices`. Each split arm keeps its own `o_eqn` and `o_ineqn` local to that arm. A guard whose strengthened premise contradicts `fixed` is dropped, or raises under `nodeadcode` (`:326-338`); `live_witnesses_supplied` guarantees that no live guard of a valid answer can be dropped this way. All provider rows remain in `brs` with their conclusions intact.

The variable roles come from constraint generation in `src/Infer.ml` (`freshen_val_scheme` at `:498`, `constr_gen_expr_with_arities` at `:1073`, `constr_gen_tests` at `:2079`, and `prenexize_with_prefix` at `:8163`):

| Name | Scope and permitted use |
| --- | --- |
| Written flag, width, and key (`i`, `n`, `k`/`x`) | Universally quantified in the exported scheme. |
| Fresh call-site instance | Existential instantiation of that scheme at each call, ordered inside the shared prefix `q`. |
| Package payload index (`l`/`r`) | Existential at package introduction; universal in the consumer's continuation under the opening premise ($O_1$, $O_2$). |
| Arithmetic pivot (`elim`) | Existing coordinate in `q` whose equation stays in `eqs`. Eliminating it from other rows changes no binder. |
| Private auxiliary or branch witness | Local to its defining formula or arm. Projection exports only consequences on retained coordinates ($F(X, Y) \models H(X) \iff (\exists Y.\, F(X, Y)) \models H(X)$ when $Y \notin \mathrm{fv}(H)$). |

Because `constants` imports only unary constant bindings (`vs = []`) for variables already free in $D_i$, no eliminated coordinate can appear in $H_i$. Calling `solve` with `Ignore_viol` (`uni_v = fun _ -> false`) is an arithmetic entailment calculation at a fixed valuation, not permission to alter `q`.

## 5. Control family and the two-client example

Fix $B \equiv (0 \le i \le 1 \land 0 \le k \le 4)$ and $H \equiv (k = 0)$. Both the standalone Z3 script [thesis-review-40-cut.py](../../../jca/agent-collab/thesis-review-40-cut.py) (over `Real` and `Int`, testing both arm orders and treating `unknown` as failure) and the OCaml solver test `#694` in [NumLogicTest.ml](../../../src/NumLogicTest.ml#L1791) verify the five cases:

| Case | Additional premise | Semantic $P \models H$ | Outer `eqs` in `NumLogic` |
| --- | --- | --- | --- |
| Conjunction | $k \le 0$ | Yes | `k = 0` |
| Shared live disjuncts | $k + i \le 0 \lor k + 1 - i \le 0$ (witnesses $(0, 0)$ and $(1, 0)$) | Yes | Empty (safely incomplete); both arms of `state_has_case` bind `k = 0` |
| Shared identical arms | $k \le 0 \lor k \le 0$ | Yes | `k = 0` (resolved by `propagate`) |
| One arm only | $k \le 0 \lor 1 \le i$ (fails at $(1, 1)$) | No | Empty; `state_has_case` yields one arm binding `k = 0` and one binding `i = 1` |
| Inconsistent arm (constant-refuted) | $i = 0 \land (k \le 0 \lor 1 \le i)$ (or $i \le 0$ under $B$, two passes) | Yes | `k = 0` |
| Inconsistent arm (unpinned flag) | $2i \le 1 \land (k \le 0 \lor 1 \le i)$ (or $i \le 0$ without $0 \le i$) | Yes | Empty (safely incomplete) |
| Entire premise inconsistent (over $\mathbb{Q}$) | $i = 0 \land (k \le 0 \lor 1 \le i) \land 1 \le k$ | Vacuous | Raises `Contradiction` (`constants` returns `None`) |

**Runnable negative control.** On the one-arm premise $P \equiv B \land (k \le 0 \lor 1 \le i)$, take $D \equiv (k \le 1)$ and $C \equiv (2k \le 1)$. The valuation $(i = 1, k = 1)$ satisfies $P \land ((D \land H) \Rightarrow C)$ and violates $P \land (D \Rightarrow C)$, while $(i = 1, k = 0)$ keeps the strengthened guard live (`one_arm_cut_fails` in [Cut.lean](Cut.lean), also checked over `Real` and `Int` in [thesis-review-40-cut.py](../../../jca/agent-collab/thesis-review-40-cut.py)). Keeping $k = 0$ local to the $k \le 0$ branch preserves equivalence (`one_arm_branch_local`). In [NumLogicTest.ml](../../../src/NumLogicTest.ml#L1791), enumerating every feasible arm of `state_has_case` with a collector returning `false` (as in `src/search/NumNeg.ml:67-73`) shows that one arm binds `k = 0` while the returned outer `eqs` leaves `k` unbound.

**Two-client example.** [thesis-review-40-cut.py](../../../jca/agent-collab/thesis-review-40-cut.py) reads `jca/agent-collab/interior_result_key.gadt` through `thesis-review-40.py` (`SOURCE` and `swap_flags`) and checks both client orders at width 4 with separate payload variables over `Real` and `Int`; [Propagate.lean](Propagate.lean) proves the matching rational theorems over any `InvarGenT.Rational.Numbers` model:

- **Order `0, 1`.** Only the first client's flag-0 admission is unconditional (`P`); the second client's flag-1 admission `A₂` is guarded by `O₁` in both orders (`thesis-review-40.md:73, 87`). `P` entails $k_1 = 0$ over rationals (`flag_zero_key_rational`, replacing the `Int`-only `GroundedClients.flag_zero_key`), licensing `k₁ = 0` in `O₁ → A₂` and `O₁ ∧ O₂ → C₂` (`two_client_order_01`) and refuting $n_1 \le k_1$, while flag 1 permits $k_2 = 1 \neq 0$ (`flag_one_admits_nonzero`) and outside `O₁` keeps `A₂` vacuous.
- **Order `1, 0`.** The flag-1 admission leaves $k_1$ unfixed. The flag-0 admission $A_2$ holds only under $O_1$ (rank 1), so `ranked_cut_supplied` licenses importing $k_2 = 0$ into $O_1 \land O_2$ (rank 2, `two_client_order_10`). Outside $O_1$ (for instance at $k_1 = 2, r_1 = 3, k_2 = 1$), $O_1 \Rightarrow A_2$ holds vacuously while $k_2 \neq 0$ (`two_client_order_10_outside_O1`), so the guarded provider alone cannot justify an unconditional import.

In the current compiler, the rigid fixtures `examples/interior_result_key.gadt` (whose guarded arm uses `assert false` rather than `True`) and `examples/guarded_client_key.gadt` (whose successor returns `0`) are tested by `src/InvarGenTTest.ml:11585-11590`; rigid `guarded_client_key` reaches no strategy (`bench/results/ablation.csv:168`), and rigid `interior_result_key` keeps the same verdict when `fixed_for_retry` is disabled (`:198`). The flexible twin in both client orders directly exercises `const-retry-local` and `const-retry-global` in `src/TraceTest.ml:37-61, 170-194`, and serves as the ablation witness for `fixed_for_retry` in `src/StrategyTest.ml:61-103`. Historical `ea0cf2c`/`de5fd6a`/`f11480e` row traces are reproduced separately under #697, and the shared-opening premise across admitted keys is established under #691 (`InvarGenT/Shared/`).

## 6. Formal statements and model boundaries

| Result | Location | Scope and hypotheses |
| --- | --- | --- |
| `GroundedClients.guarded_cut`, `same_live_witnesses`, `ranked_cut` | [thesis-review-40.lean](../../../jca/agent-collab/thesis-review-40.lean) | Propositional matrix cut (`guarded_cut` takes one common $H$; `ranked_cut` takes indexed $H_i$); `flag_zero_key` is over `Int`. |
| `ranked_cut_supplied`, `guarded_cut_indexed`, `live_witnesses_supplied` | [Cut.lean](Cut.lean) | Bridges `NumSort`'s `supplied` condition ($|D_j| < |D_i|$ and $D_i \Rightarrow D_j$) to `ranked_cut` and `same_live_witnesses`. |
| `disj_entails_iff`, `branch_local_cut`, `Prefix.equiv`, `one_arm_cut_fails`, `one_arm_branch_local` | [Cut.lean](Cut.lean) | Disjunction survival, branch-local cut, alternating quantifier-prefix congruence, and one-arm countermodel over `Int`. |
| `antisymm_implicit_eq`, `fm_trans`, `opti_bounds`, `propagate_*`, `subopti_pos_comb_taut` | [Propagate.lean](Propagate.lean) | Rule-level soundness over `InvarGenT.Rational.Atom.holds` and `Numbers` (covers $\mathbb{Q}$ and $\mathbb{Z}$ via `cast`). |
| `flag_zero_key_rational`, `two_client_order_01`, `flag_one_admits_nonzero`, `two_client_order_10`, `two_client_order_10_outside_O1` | [Propagate.lean](Propagate.lean) | Rational flag-zero lemma and both two-client orders over any `Numbers` model. |

**Unproved implementation boundaries.** None of the Lean theorems proves that the OCaml functions `solve_aux`, `solve_get_eqn`, `satisfiable_case_charged`, or `run_abd_core` faithfully execute these rules, or models `MonMap`, `max_poly_monomials`, `int_of_big_int` overflow, or `Projection_limit` exits (all of which abort `constants` safely via `attempt`). The cut equivalence governs one numeric abduction pass after `TermHost.ml` projects branches to their numeric atoms; the independent checker `src/Checker.ml` re-verifies every inferred program against the full multi-sort typing rules. This note makes no claim of complete constant discovery, general nonlinear elimination, or outer-loop convergence.

## 7. Replay

From the repository root:

```sh
(export PATH="$HOME/.elan/bin:$PATH" && cd lean && lake build)
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay-all.py --only 'thesis-review-40-cut\.py$'
dune exec src/Tests.exe -- -only-name '#694' -only-name 'constant retry attempt is recorded'
```
