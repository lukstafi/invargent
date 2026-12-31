# Constraint shapes over the pinned corpus (FSCD E1)

This directory holds the committed measurements and E2 exports for FSCD E1 (#688), generated from the 250-row manifest in [`bench/programs_0014e1ea.tsv`](../../programs_0014e1ea.tsv), the copy of `bench/programs.tsv` at corpus revision `0014e1ea1de61a409e738308fa549aa640d03e7c`.

## Regeneration and provenance

Run these commands at extractor revision `727dad90`. Its compiler accepts the original `Zero : Int` declarations in the two equality examples, and the type `Ref` that five FFT programs used without a declaration.

```sh
dune build src/Main.exe src/ShapeProbe.exe
python3 bench/constraint_shapes.py --parity --jobs 2 --timeout 180 --check-timeout 60000
python3 -B bench/test_constraint_shapes.py
```

- **Corpus revision**: `0014e1ea1de61a409e738308fa549aa640d03e7c`
- **Extractor revision**: `727dad90ff3cd6040cac371d079e6b748d4002fc` (see `provenance.json`)
- **Manifest**: `bench/programs_0014e1ea.tsv` (Git blob `0f955283812cc1c72067a1a6f2e664537963f3d8`, SHA-256 `e68b34b27203e323d57f711642f371bae0eb7a4000e1e3e21b1fff4408a90114`). The extractor revision predates this copy, so a run there reads the same bytes from `bench/programs.tsv` and records that name.
- **Common flags**: `-no_verif -no_ml -check_timeout 60000` plus each row's manifest flags in column order, with a 180 s per-program timeout (matching `bench/evaluate.py`).
- **Compiler parity**: all 250 manifest rows ran under both `Main.exe` and `ShapeProbe.exe` on identical fixture bytes and flags; all 250 achieved `exact_match` (exit status, outcome category, checker verdict, and `.gadti` contents).

## Compiler stage and representation

1. **Constructor declarations**: read from `Infer.program_declarations` (`IValConstr`, reconstructed by `Infer.convert_val_constr` through `constructor_subst`). Named source constructors (`CNam _`, 778 across 503 datatypes) are counted separately from parser-synthesized existential packages (`Extype _`, 103). Residual guard atoms in `phi` remain attached (110 constructors carry residual alien guards; 0 carry residual `Type_sort` equalities).
2. **Typing constraints**: observed inside `InvarGenT.solve_checked_with` immediately after `Infer.prenexize_with_prefix` and `Infer.normalize_with_arms`, **before** `Infer.simplify`. Pre-simplify capture prevents equivalent-premise branch merging from hiding distinct implications (post-simplify counts are recorded alongside: `Infer.simplify` removes 1,781 branches across 292 definitions).
3. **Attempt rule**: each source definition contributes its **first ordinary solver attempt**; ordinary retries (41 items), diagnostic flexible retries (0 items), direct-proposer bypasses (20 items), and skipped items after earlier failures (4 items) are recorded explicitly in metadata.

## Historical reconciliation (244 vs 250)

When `decaa1eb21e2e58736cba3973faf25fd3ffe192c` drafted the E1 placeholder in `jca/paper/sections/source.tex`, `examples/*.gadt` contained 244 files while `bench/programs.tsv` contained 221 four-column rows. `historical_comparison.json` records the full Git-object diff against the pinned base:

| Comparison | Count |
|---|---:|
| Historical `examples/*.gadt` files (`decaa1eb`) | 244 |
| Historical manifest entries (`decaa1eb`, 4 columns) | 221 |
| Current manifest entries (`0014e1ea`, 5 columns) | 250 |
| Current `examples/*.gadt` files (`0014e1ea`) | 307 |
| Names in both historical `examples/` and current manifest | 225 |
| Historical `examples/` files outside current manifest | 19 |
| Current manifest names absent from historical `examples/` | 25 |
| Historical `examples/` promoted into current manifest | 4 |
| Historical `examples/` with no historical manifest flags | 23 |
| Overlapping names with changed source blobs | 172 |
| Historical manifest rows with changed flags | 22 |

Because 23 of the 244 historical files have no documented historical manifest flags, 172 of the 225 overlapping files changed in content, and the extractor is not back-ported onto `decaa1eb`'s compiler, a cross-revision metric delta against all 244 files cannot be measured. E1 measures the pinned 250-row manifest and publishes the exact membership, blob, and flag differences.

## Headline totals

- **Programs (250)**: 237 accepted (`complete`), 1 untranslated parse error (`liquid_quicksort`), 3 value-restriction rejections (2 `pre_inference_value_restriction`: `pointwise_zip2_harder`, `unconstrained_result`; 1 `post_solve_value_restriction`: `diverging_result`), 9 search failures (`partial_infer_failed`), 0 timeouts, 250/250 `exact_match` parity.
- **Definitions (531)**: 517 committed (20 via direct proposers without calling the solver), 10 failed, 4 skipped; 507 reached the solver (0 normalization failures), producing 5,498 pre-simplify branches (4,170 counted positive, 83 `CFalse`, 377 `[] => [PredVarU]` instantiation stubs, 868 empty-conclusion branches).
- **Implications per unknown**:
  - Per definition / `PredVarU` unknown (723 unknowns): 1–82 counted positive branches (154 with 1 branch, 37 with 2, 134 with 3, 398 with $\ge 4$); excluding unconditional shape branches, 0–81 conditional branches (144 with 0, 62 with 1, 71 with 2, 446 with $\ge 3$).
  - Per `PredVarB` postcondition unknown (117 unknowns): 1–9 defining branches.
  - Per existentially bound first-order variable (29,080 binders over non-empty-conclusion branches): 2,531 at degree 0, 21,946 at degree 1, 4,603 at degree $\ge 2$ (max 82). Universal binders: 12,270 (max 82).
- **Constructor index depth and cross-index sharing (778 named constructors, 278 multi-index, 601 `Type_sort` index positions)**:
  - Reconstructed `Type_sort` index depth (excluding the outer datatype head): 497 at depth 0, 78 at depth 1, 26 at depth 2 (max **2**).
  - Cross-index variable sharing: 46 constructors share a variable across distinct result positions (42 sharing a `Type_sort` variable across 93 positions), and **27** (all in the `gadt` tier) share a `Type_sort` variable involving a compound index of depth $\ge 1$ (compound sharing required by the construction of Lemma `lem:slots`).
- **Premise index-term depth**:
  - Raw `Type_sort` premise equation endpoints (3,069 branches): 1,096 at depth 0, 1,804 at depth 1, 169 at depth 2 (max **2**).
  - Under the premise's `Type_sort` MGU (3,066 unifiable branches): max term depth **4** (1,096 at 0, 1,612 at 1, 253 at 2, 102 at 3, 3 at 4); max datatype-index argument depth **3** across 1,518 branches with a datatype head (1,330 at 0, 100 at 1, 85 at 2, 3 at 3 in `non_pointwise_avl`).
- **Prefix alternation depth (507 observed definitions)**:
  - Raw compiler prefix (`prenexize_with_prefix`): 0–66 alternations (1–67 blocks).
  - Effective `JCAQP` prefix (moving outermost `bvs` anchors to leading `∃` and projecting onto counted positive branches): 0–64 alternations (284 definitions at $\le 2$ alternations, 223 at $\ge 3$; max 10 in `gadt`, 11 in `sprint`, 64 in `dsolve` from sequential `let`/loop existential openings in `liquid_fft*`).
- **E2 one-implication export (`e2_one_implication.jsonl`, 189 records)**:
  - By scope: 140 whole single-branch definitions (`definition`), 2 single-branch connected components (`component`, `standalone_typability_not_implied = true`), and 47 single-conditional-branch definitions carrying individually preserved unconditional shape branches (`one_conditional_with_shape`).
  - By eligibility against `def:jcaqp` / `prop:certificate` / `lean/JCA/Decision/`: 1 `eligible_direct_strict` (`toplevel_pattern_hidden::item10:y::def`), 11 `eligible_after_anchor_strip`, and 177 `requires_translation` (163 records with at least one alien/non-type reason: 157 `alien_atom` / `non_type_sort_vars`, 104 `alien_subterm`, 2 `non_type_equality`; plus 47 `unconditional_shape_branch` including 6 pure type-only single-case matches, 31 `empty_conclusion_branch`, 30 `package_or_extype_obligation`, 20 `recursive_or_so_pred_concl`, 6 `negative_cfalse_branch`, 2 `postcond_predvarb`, 2 `rettype_atom`).

## Hand-checked examples

All four examples are pinned by automated assertions in `bench/test_constraint_shapes.py`:

- `examples/pointwise_refine.gadt`: `D1 : D (Int, Bool, a)` has index depth 0 and 0 shared variables; `D2 : D (Option b, Option c, b)` shares `b` across positions 1 and 3 with compound index depth 1.
- `examples/pointwise_zip2_simpler1.gadt`: `Zero2 : Zip2 (a, List a)` shares `a` at depth 1; `Succ2 : Zip2 (c -> a, List c -> b)` shares `c` across depths 1 and 2 (max constructor index depth 2).
- `examples/equational_reas.gadt`: both `Here : Nearby (a, a)` and `Same : ∀a,b[a=b]. Meet (a, b)` reconstruct via `constructor_subst` to two bare variable positions with depth 0, 1 shared `Type_sort` variable, `compound_shared_type_var = false`, and 0 residual `phi` atoms; `walk` has 7 pre-simplify branches merged to 6 by `Infer.simplify`.
- `jca/paper/programs/example43.gadt` (external control): `K1` and `K2` share `a` across positions 1 and 2 at depth 1; `pick` has 4 normalized branches (1 `[] => [PredVarU]` stub, 1 unconditional shape branch, 2 crossing case branches), raw prefix `EAEAE` (4 alternations), effective `JCAQP` prefix `EAE` (2 alternations), and unified premise datatype-index depth 1.

## Files and field dictionary

- `programs.csv`: 250 rows in manifest order with compiler outcome, parity status, extraction status, static constructor counts, per-item solver counts, per-program maxima, E2 export counts, and `fixture_sha256`.
- `summary.json`: corpus-wide totals, exact distributions, E2 eligibility breakdown, and provenance.
- `historical_comparison.json`: exact Git-object comparison between `decaa1eb` and `0014e1ea`, including full sorted name lists and changed flag pairs.
- `provenance.json`: pinned revisions, manifest blob and SHA-256, flags, toolchain versions, parity mismatch list (empty), and regeneration command.
- `e2_one_implication.jsonl`: one JSON object per exported instance (`e2_schema_version = 1`) with deterministic `id`, `scope`, `item_has_written`, `item_has_rigid_written`, `solver_has_written_arg`, `vars` (preserving `VNam`/`VId`, sort, quantifier, and outer-anchor flag), `full_prefix_blocks`, `instance_prefix_raw`, `instance_prefix_effective`, ranked `signature` (built-ins, `->/2`, declared datatypes, arity-indexed `Tuple/k`, `Extype`), bottom-up `term_graph`, `premise_equations`, `conclusion_equations`, `non_equation_atoms`, individually preserved `unconditional_shape_branches`, `negative_branches`, and `empty_conclusion_branches` (each carrying its own `branch_index`, equations, and remapped `non_equation_atoms`), `eligibility`, `unsupported_reasons_strict`, and `unsupported_reasons_after_anchor_strip`.
