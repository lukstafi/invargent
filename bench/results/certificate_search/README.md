# Certificate search over the E1 one-implication export (FSCD E2)

This directory holds the committed results, controls, and provenance for FSCD E2 (#689), run over E1's 189 exported records in [`../constraint_shapes/e2_one_implication.jsonl`](../constraint_shapes/e2_one_implication.jsonl) at corpus revision `0014e1ea1de61a409e738308fa549aa640d03e7c`.

## Regeneration and provenance

```sh
dune build src/ShapeProbe.exe && (cd lean && lake build) && python3 bench/certificate_search.py --verify-pin --verify-stubs --lean-replay --instance-timeout 30
python3 -B bench/test_certificate_search.py --probe-bin _build/default/src/ShapeProbe.exe
```

- **Corpus revision**: `0014e1ea1de61a409e738308fa549aa640d03e7c`
- **Manifest**: `bench/programs_0014e1ea.tsv` (Git blob `0f955283812cc1c72067a1a6f2e664537963f3d8`, SHA-256 `e68b34b27203e323d57f711642f371bae0eb7a4000e1e3e21b1fff4408a90114`)
- **E1 JSONL**: `bench/results/constraint_shapes/e2_one_implication.jsonl` (SHA-256 `5d1b64087c70fa21d08a552aefdc1222eef6d5033d204e8de12edd348f79be08`)
- **Lean toolchain**: `Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)`
- **Python**: `3.15.2`
- **Per-instance Lean timeout**: `30.0 s` (shared across solve and replay; a budget stop yields `limit`, never `negative`).

## Comparison of `one.tex` with `lean/JCA/Decision/` and `lean/JCA/DAG/`

- **Same semantic predicate (`JCA.HasPrefixAnswer`):** `lem:strategy`, `prop:certificate`, and `prop:three-block` in `jca/paper/sections/one.tex` match `JCA.Decision.Syntax.Problem.solve_correct` / `answer_iff` (`lean/JCA/Decision/Interface.lean`), `JCA.Decision.run_iff` (`Inputs.lean`), `JCA.Decision.one_iff` (`One.lean`), and `JCA.DAG.certificate` (`lean/JCA/DAG/Certificate.lean`).
- **Representation:** `JCA.Decision` operates on unfolded `Expr` terms with pivot-based tree unification (`JCA.Decision.unify`, `JCA.Decision.identities`, `JCA.Decision.verify_iff`). `prop:certificate` and `JCA.DAG.check` (`lean/JCA/DAG/Check.lean`) operate directly on shared pointer DAGs (`JCA.DAG.Problem`, `JCA.DAG.Plan`) via $N^2$-pair saturation without unfolding.
- **Dispatch and certificate bound:** `JCA.Decision.run` dispatches on `JCA.Decision.Active.inputTest U D` to `JCA.Decision.Active.solve` (`JCA.Decision.Active.attempt`, complete for three-block $\exists^*\forall^*\exists^*$ via `JCA.Decision.Active.blocks_iff` and monadic signatures via `JCA.Decision.Active.monadic_iff`, then `JCA.Decision.Active.guess`), and otherwise to height-bounded search `JCA.Decision.one` up to `depthBound n m = (2n + m)(n + 1)`. Every one-implication witness is verified against #683's exact bound `K = M + n + (Mr + n)(M + n + 1)` (`L = (2n + m)(n + 1)`, `M = 2nL + m`) with `m = len(term_graph)` matching `JCA.DAG.certificate` (`lean/JCA/DAG/Certificate.lean:30-33`) and `r` the maximum arity of the full signature.
- **Two-row common-witness verification:** For the pure type-only single-case matches, E1 exports one shared `term_graph` of `m` nodes covering both `⊤ ⇒ C₀` and `D ⇒ C₁`, yielding a `JCA.DAG.Family rank n m 2` representing the two-row family (`F.Represents D C`) over a nontrivial finite signature (`Alphabet rank`) with full-signature arity bound `∀ g, rank g ≤ r`. Accepting `JCA.DAG.Family.verify u F B = true` (`lean/JCA/DAG/Common.lean:57`) for a plan of `k` nodes satisfies the reverse implication of `JCA.DAG.Family.certificate` (`Common.lean:78-80`) with bound `K' = max k (n * volume r (jointDepth n m 2))`, establishing `JCA.Common (universal u) D C` and hence `JCA.HasPrefixAnswer (universal u) D C` via `JCA.Common.ordinary` (`lean/JCA/Certificate/Common.lean:26`), with no new Lean proof and no one-implication `prop:certificate` size claim.
- **Semantic bridge for anchor-stripped positive witnesses:** On an unannotated non-recursive item (`src/Infer.ml` `constr_gen_letrec`), stripping the single outermost bare-variable predicate anchor $\chi(t_0)$ moves $t_0$ into the leading existential block as a datum. Given a checked term strategy $(d, B)$ whose ground value for $t_0$ is $d_0$, interpreting the non-recursive predicate $\chi$ as the singleton $\{d_0\}$ (equivalently the scheme constraint $t_0 \doteq d_0$) satisfies the omitted existential instantiation stub $\exists a.\ \chi(a)$ at $a := d_0$. On each guarded branch $\forall t_0.\ \chi(t_0) \Rightarrow Q_{\mathrm{rest}}.(D_i \Rightarrow C_i)$, $\chi(t_0)$ fixes $t_0 = d_0$: the strategy's consistency witness activates $\chi(t_0)$ and $D_i[d, B]$ together, and every assignment satisfying $\chi(t_0) \land D_i[d, B]$ satisfies $C_i[d, B]$ by relevance of $(d, B)$.

## Reconciliation to E1 (189 records)

| E1 eligibility | E1 count | E2 qualification | Checked witness | Justified negative | Limit (undecided) | Excluded |
|---|---:|---|---:|---:|---:|---:|
| `eligible_direct_strict` | 1 | `direct_strict` (`prop:certificate`) | 1 | 0 | 0 | 0 |
| `eligible_after_anchor_strip` | 11 | `anchor_stripped` (`prop:certificate`) | 11 | 0 | 0 | 0 |
| `requires_translation` | 177 | `two_row_data_shape` (`Family.verify`) | 6 | 0 | 0 | 0 |
| `requires_translation` (other) | (incl. above) | `excluded` | 0 | 0 | 0 | 171 |
| **Total** | **189** | | **18** | **0** | **0** | **171** |

### Key findings

- **One-implication rows (`direct_strict`: 1, `anchor_stripped`: 11):** 12 checked witnesses (63 coordinates, 54 conclusion equations across 10 programs), all empty-premise $\exists^*$ instances solved by unifying the conclusion equations and grounding residuals, confirmed by both `JCA.Decision.Syntax.Problem.solve` and `JCA.DAG.check` on E1's original `term_graph`, with shared strategy DAG sizes `k` in `1..6` versus `prop:certificate` bounds `K` in `15929..344885694` (`all_within_K = True`).
- **Two-row data-shape single-case matches (`two_row_data_shape`: 6):** 6 checked witnesses across 6 programs (five copies of `snd` plus `non_outsidein_rx::item3:rx::cond2`, the only qualifying corpus rows with non-empty pattern-match premises and universal variables in the $\exists^*\forall^*$ fragment of `JCA.Decision.Active.blocks_iff`), verified by `JCA.DAG.Family.verify` directly on E1's shared two-row graph and confirmed by `JCA.Decision.Syntax.Problem.solve` on the folded problem (`k` in `5..5`).
- **Anchor-strip semantics and omitted stubs:** `ShapeProbe.exe` confirmed all 17 omitted instantiation stubs use the exact same `pred_u` ID applied to a fresh existential variable (`src/Infer.ml` `constr_gen_letrec`, corroborated by `revert_uni` in `src/search/TermAbd.ml`). Note that `diverging_result::item1:diverge::def` has a checked finite-tree JCAQP certificate even though InvarGenT rejects the program post-solve by the ML value restriction, which lies outside the first-order constraint language.
- **Excluded rows (171):** 163 multi-sort/alien records (157 `alien_atom`/`non_type_sort_vars`, 6 `alien_subterm` without `alien_atom`, 2 `non_type_equality`, including both `component` records) plus 8 pure-type records with non-JCAQP obligations (2 recursive `PredVarU` conclusions, 2 negative `CFalse` + empty-conclusion branches, 4 `Extype` existential packages).

## Controls (separate from corpus totals)

Executed 17 of 17 controls in [`controls.json`](controls.json): 17 passed, 0 failed, 0 skipped (covering positive, residual-grounding corruption, non-identity binder permutation, impossible projection `Demo.early` vs `Demo.late`, generator expansion `Demo.proper`, output-testing `Demo.testsOutput`, occurs-check and premise clashes, free-input exposure / unentailed candidate rejection, `Controls.borrow` two-row pooling vs `Family.verify`, real-corpus unsupported inputs, malformed `.invalid` input, and output-testing subprocess budget-stop `limit`).
