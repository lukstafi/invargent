# Lower bounds for saturation traces and flat affine menus

[Thesis review 35](../../../jca/agent-collab/thesis-review-35.md#saturation) exhibits a chain of $m$ probes that takes $m$ admission rounds along its canonical order.
[Thesis review 39](../../../jca/agent-collab/thesis-review-39.md#exponential) exhibits a $d$-offset hinged package covered by $2^d$ flat affine tuple expressions.
Both historical Lean files left the necessity argument incomplete: [thesis-review-35.lean](../../../jca/agent-collab/thesis-review-35.lean) analyzed only the canonical list `List.range j`, and [thesis-review-39.lean](../../../jca/agent-collab/thesis-review-39.lean) proved the one-dimensional case (`two_hinge_probes`, `no_single_affine_probe`, lines 99–113) while leaving the general multidimensional argument with only the one-dimensional root bound `affine_fibre` and the pigeonhole lemma `heavy_proposal`.

[Chain.lean](Chain.lean) and [AffineMenu.lean](AffineMenu.lean) prove both lower bounds for every admissible competitor against the unmodified historical definitions.
Run `cd lean && lake build` to compile both modules and check their axiom dependencies through [Audit.lean](../../Audit.lean).

## Counted representations and hypotheses

| Result | Representation counted | Sharp bound | Required hypotheses |
| --- | --- | --- | --- |
| Review 35 saturation | Number of `Trace.step` rounds `n` reaching `Closed` | $m$ | `OpeningClosure.chain m`, pool containing `{0, ..., m - 1}` (exact set for attainment), initial state `Trace.start` (`seen = []`), admission checked against prior `seen` |
| Review 39 flat menu | Number of `max`-free rational-affine tuple expressions (`menu.length`) | $2^d$ | Written $d$-offset hinge admission and package, $d \ge 1$, integer witness width $n \ge 2^d + 1$, offsets $s_i \in [-2n, 0]$ on names `0..d-1`, fixed non-offset observations `ρ0` on names `≥ d`, cleared positive common denominator $D > 0$ per proposal |
| Review 39 shared graph | Single tuple with `d` `max` nodes and `1 + d` coordinates | $1$ tuple ($O(d)$ size) | Same written hinge admission and package, all rational widths $n = N/q \ge 2$ and rational offsets $s_i = s(i)/q \in [-2n, 0]$ |

## Review 35: every legal trace to closure on `chain m`

In [thesis-review-35.lean](../../../jca/agent-collab/thesis-review-35.lean#L21-L28), `Trace a pool n seen` starts from `Trace.start : Trace a pool 0 []`, representing the unconditional initial opening `a.base`.
Each `Trace.step` appends a nonempty `batch` whose entries all lie in `pool` and satisfy `a.enabled seen i` against the prior list `seen`.
`Closed a pool seen` requires every enabled entry of `pool` to belong to `seen`.

The step index `n` counts every `Trace.step` round.
Because `Trace.step` permits batches containing already-seen probes, an arbitrary legal trace can stutter for arbitrarily many rounds.
The historical theorem `finite_admission` is existential: some closed trace finishes in at most `pool.length` rounds.
Because its greedy procedure adds only fresh enabled probes, our lower bound `m ≤ n` on *every* closed `Trace` makes the review's "at most $m$ productive rounds" sharp.

[Chain.lean](Chain.lean) proves the bound in five steps:

1. **`chain_enabled_iff`.** For every list `seen` and every `0 < i ≤ m`, `(chain m).enabled seen i ↔ i - 1 ∈ seen`. Without `i - 1 ∈ seen`, payload `i` remains possible and violates `admits i i`.
2. **`chain_trace_bound`.** Induction on `Trace (chain m) pool n seen` shows that every `i ∈ seen` with `i ≤ m` satisfies `i < n`. The proof holds for any `pool : List Nat`, regardless of pool order, duplicates in `pool`, extra elements `≥ m`, simultaneous multi-probe batches, in-batch duplicates, or stuttering rounds.
3. **`chain_closed_contains` and `chain_closed_possible`.** Whenever `∀ i < m, i ∈ pool` and `Closed (chain m) pool seen`, induction on `i < m` puts every `i < m` in `seen`, leaving zero as the sole remaining possible payload.
4. **`chain_trace_lower_bound`.** For `m = 0`, `0 ≤ n` is immediate. For `m = k + 1`, closure puts `k ∈ seen`, so `chain_trace_bound` gives `k < n` and therefore `m ≤ n`.
5. **Pool transport and `chain_sharp`.** Because `Trace` and `Closed` inspect `pool` only through membership `i ∈ pool`, `trace_pool_equiv` and `closed_pool_equiv` transport the existential `finite_admission` trace on `List.range m` to any pool whose elements are `{0, ..., m - 1}`. Combining that upper bound with `chain_trace_lower_bound` yields a closed trace of length `m` and rules out any shorter one.

### Controls in `Chain.lean`

- `zero_closed_at_start`, `one_open_at_start`, and `one_closed_with_duplicate` check the base cases `m = 0` and `m = 1` (with repeated zeros in one batch).
- `three_noncanonical_trace` constructs a 4-round closed trace on `chain 3` with batches `[0, 0]`, `[0]`, `[1, 0, 1]`, and `[2, 0, 1]`, combining simultaneous entries, duplicates, and a stuttering round.
- `three_padded_pool` checks a reordered pool `[5, 2, 0, 1]` containing an extra probe `5 > 3`: `5` and `0` fire together in round 1, closure still requires at least 3 rounds, and a 3-round closed trace exists.
- `two_rejects_simultaneous_01`, `proper_prefix_not_closed`, `preloaded_zero_enables_one`, `missing_seed_closed_at_zero`, and `circular_closes_in_one` test the boundary hypotheses. In particular, relaxing `Trace.step` so a batch checks admission against `batch ++ seen` (`SelfLicensed`) closes `chain m` in a single round for every `m ≥ 1`.

## Review 39: every flat rational-affine menu on the $d$-offset hinge

The $d$-offset hinge scheme generalizes [hinged_result_keys.gadt](../../../jca/agent-collab/hinged_result_keys.gadt) and [double_hinged_result_keys.gadt](../../../jca/agent-collab/double_hinged_result_keys.gadt).
Inputs are the flag $f \in [0, 1]$, width $n \ge 2$, and $d$ independent offsets $s_i \in [-2n, 0]$ for $0 \le i < d$.
An admitted tuple $(k, j_0, \dots, j_{d-1})$ satisfies $0 \le k \le n$, $k \le 0 \lor 1 \le f$, and $j_i = \max(0, k + s_i)$.
The package promises $0 \le r \le f$, $k + r \le n \lor n + 2 \le k + r$, and $r \le j_i + 2$.

At the guarded observation $f = r = 1$ with width $n \ge 2$:

- **`initial_permits_guard`.** The ordinary opening $(k, j) = (0, \mathbf{0})$ is admitted and satisfies the package at every offset tuple $s \in [-2n, 0]^d$.
- **`refutes_iff`.** Because $j_i = \max(0, k + s_i) \ge 0$ guarantees $1 \le j_i + 2$ and $k \le n$ rules out $n + 2 \le k + 1$, an admitted tuple refutes $r = 1$ if and only if
  $$n - 1 < k \le n \qquad \text{and} \qquad \forall i < d,\ j_i = \max(0, k + s_i).$$

### From rational-affine menus to cleared integer rows

In a flat rational-affine menu, each entry $p$ specifies rational-affine expressions $k^{(p)}$ and $j_0^{(p)}, \dots, j_{d-1}^{(p)}$ over all original observations—flag $f$, width $n$, payload $r$, the ordinary opening coordinates $(k_0, j_0)$, and the $d$ offsets $s_0, \dots, s_{d-1}$.
Fix any integer width $n \ge 2^d + 1$, together with integer values for all non-offset observations (`f = 1`, `r = 1`, `k_0 = 0`, `j_0 = 0`, or any further fixed integer coordinates) stored in an arbitrary base valuation `ρ0` on variable names `x ≥ d`.
Each proposal $p$ has finitely many rational coefficients across its $1 + d$ expressions.
Multiplying those expressions by one positive common integer denominator $D > 0$ produces an integer key function `K` (in fact `AffineMenu.Proposal` allows an *arbitrary* function `K : Val → Int`, not necessarily affine) and $d$ integer rows `J : Fin d → InvarGenT.Linear.Row` such that rational refutation at any integer valuation `ρ` agreeing with `ρ0` on `≥ d` is equivalent to
$$D(n - 1) < K(\rho) \le Dn \qquad \text{and} \qquad \forall i < d,\ J_i(\rho) = \max(0, K(\rho) + D\rho(i)).$$

This representation allows arbitrary coefficient sizes and signs, zero and nonzero constant rows, unnormalized duplicate or cancelling terms, arbitrary cross-coordinate affine dependencies, repeated proposals, and overlapping coverage.

### Coordinate-choice proof in `AffineMenu.lean`

Set $L = 2^d$ and fix any integer width $n \ge L + 1$ (instantiating Review 39's $n = 2^d + 1$, giving $n = 3, 5, 9$ for $d = 1, 2, 3$).
For each coordinate define the $L$-element cold and hot integer axes:
$$C(t) = -n - 1 - t \in [-2n, -n - 1], \qquad H(t) = -t \in [2 - n, 0] \qquad (0 \le t < L).$$
Every refuting tuple has $k \le n$ and $k > n - 1$, so $j_i = 0$ on every cold coordinate and $j_i > 0$ on every hot coordinate.

1. **Zero rows on offsets (`row_zero_on_offsets_iff`).** With `baseVal d ρ0` zeroing names `< d` and keeping `ρ0` on `≥ d`, a row `r` evaluates to zero at every valuation agreeing with `ρ0` on `≥ d` if and only if `r.eval (baseVal d ρ0) = 0` and `Presburger.slope i r = 0` for all `i < d`. Using `Presburger.slope` sums all occurrences of each coordinate, handling cancelling terms without normalization.
2. **Coordinate-choice grid lemma (`avoid_nonzero_rows`, `avoid_nonzero_rows_full`).** Given fewer than $L$ rows and duplicate-free $L$-element axes $A_0, \dots, A_{d-1}$, induction on `k ≤ d` constructs a valuation `ρ` agreeing with `baseVal d ρ0` on `≥ k` (and thus with `ρ0` on `≥ d`) and choosing `ρ i ∈ A_i` for `i < k`, with the invariant that every row in the list whose value at `baseVal d ρ0` is nonzero or that has a nonzero `Presburger.slope` in some coordinate below `k` evaluates to a nonzero integer at `ρ`. At `k = 0`, `baseVal d ρ0` satisfies this directly because no coordinate lies below `0`. At step `k → k + 1`, rows with `slope k r = 0` keep their evaluation by `Presburger.diff` and therefore preserve the invariant (a row with base value `0` and `slope k r = 0`, such as `J₀ = s₁` at `k = 0`, is not required to be nonzero until a later coordinate with nonzero slope is reached); each row with `slope k r ≠ 0` has at most one root in $A_k$ by `Presburger.separate` and `AllRecursiveTypings.affine_fibre`, so collecting those at most `rows.length < L` roots and applying `InvarGenT.Lattice.Multi.nodup_size` selects `z ∈ A_k` avoiding all of them. At `k = d`, every selected row is not identically zero on `0..d-1` at `ρ0` (nonzero base value or some nonzero slope below `d`), so every selected row evaluates to a nonzero integer at `ρ`.
3. **Missing-mask lower bound (`missing_mask_uncovered`, `lower_bound_menu`).** Assign each proposal $p$ its `BitVec d` mask via `InvarGenT.Lattice.bits`, recording which `J_i` are not identically zero on `0..d-1` at `ρ0`. By `vectors_length`, `vectors_nodup`, and `nodup_size`, any menu with fewer than $2^d$ entries misses some mask `b : BitVec d`. On grid $G_b$:
   - any proposal with `J_i` identically zero on a hot axis (`b_i = true`) fails at every point of $G_b$;
   - every other proposal disagrees with `b` on at least one cold axis (`b_i = false`) where its `J_i` is not identically zero.
   Selecting one such cold row per remaining proposal gives fewer than $L$ nonzero rows, so `avoid_nonzero_rows_full` constructs one grid point `ρ ∈ G_b` defeating every proposal in the menu simultaneously.
4. **Explicit instantiations.** `lower_bound_d1` ($d = 1, n = 3$, at least 2 entries), `lower_bound_d2` ($d = 2, n = 5$, at least 4 entries), and `lower_bound_d3` ($d = 3, n = 9$, at least 8 entries) specialize `lower_bound_menu`.

### Correspondence with the historical counting proof

Review 39's prose sketches the same bound by double counting.
Because proposals may overlap on a grid $G_b$ of $L^d$ points, covering every point implies that the *sum* of per-proposal covered counts is at least $L^d = L \cdot L^{d-1}$.
With fewer than $L$ proposals, `AllRecursiveTypings.heavy_proposal` yields one proposal $p_b$ covering strictly more than $L^{d-1}$ points of $G_b$.
On each cold coordinate of $G_b$, $p_b$'s hinge row vanishes at all covered points; a nonzero constant row has no zeros and a nonconstant row vanishes at most once on each of the $L^{d-1}$ lines parallel to a nonzero coordinate (`affine_fibre`), so that row must be identically zero.
On each hot coordinate, at least one covered point forces a positive value, so the row is not identically zero.
Hence $p_b$'s zero-row mask equals $b$, forcing at least $2^d$ distinct proposals.
The coordinate-choice proof avoids multidimensional Cartesian-product cardinalities while directly producing a single counterexample point in $G_b$.

### Flat menu vs. shared graph of maxima

- **`upper_bound_menu`.** Enumerating `vectors d` with $k = n$ and $j_i \in \{0, n + s_i\}$ gives a flat affine menu `upperMenu d N` of length $2^d$ that covers every rational width $n = N/q \ge 2$ and every rational offset tuple $s_i = s(i)/q \in [-2n, 0]$ (via `Lattice.covered` on the active-hinge mask).
- **`shared_graph_covers`.** Allowing `max` in the representation reduces the certificate from $2^d$ flat affine tuples to **one** tuple `(N, fun i => max 0 (N + s i))` with $1 + d$ coordinates and $d$ `max` nodes, covering the same rational domain. Flattening the $d$ binary `max` nodes into `max`-free affine tuples causes the $2^d$ blowup.

### Controls in `AffineMenu.lean` and `check_lower_bounds.py`

In [AffineMenu.lean](AffineMenu.lean):

- `fractional_control`: at $d = 1, n = 3$, the cleared fractional proposal `D = 8, K = 20, J = 5s + 20` ($k = 5/2,\ j = 5(s + 4)/8$) covers both `s = -4` ($C(0)$) and `s = 0` ($H(0)$) while failing at `s = -5` ($C(1)$). One sample point per pattern does not suffice.
- `deleted_mask_uncovered` and `duplicate_mask_uncovered`: at $d = 2, n = 5$, deleting mask `(true, false)` from `upperMenu 2 5`, or replacing it with a duplicate of `(false, false)` (restoring length 4), leaves the grid point `(s_0 = 0, s_1 = -6)` uncovered.
- `special_rows_controls`: checks zero constant, nonzero constant, cancelling duplicate terms `[(0, 1), (0, -1)]`, and multi-offset rows directly against `rowZeroOn`.

[check_lower_bounds.py](check_lower_bounds.py) runs independent Z3 QF_LRA checks under `~/.venvs/invargent-jca/bin/python3`:

| Check | Parameters | Z3 verdict |
| --- | --- | --- |
| Classifier self-test | `unsat` / `sat` / `unknown` | `unsat` / `sat` / `unresolved` |
| Historical `check_hinge_cover` | $d = 1..4$, rational offsets | passed (`unsat` for uncovered point) |
| Direct lower bound ($d = 1$) | $n = 3$, $M = 1$ (4 points) | `unsat` |
| Positive control ($d = 1$) | $n = 3$, $M = 2$ (4 points) | `sat` |
| Direct lower bound ($d = 2$) | $n = 5$, $M = 3$ (64 points) | `unsat` |
| Positive control ($d = 2$) | $n = 5$, $M = 4$ (64 points) | `sat` |
| Bounded direct probe ($d = 3$) | $n = 9$, $M = 7$ (4,096 points, 10 s cap) | `unresolved` (`timeout`) |

Z3 timeouts and `unknown` answers are always classified as `unresolved`.
Dimension 3 is established unconditionally by Lean's kernel-checked theorem `AffineMenu.lower_bound_d3`.

## Scope and conditional premises

Both results characterize fixed mathematical models of admission saturation and written hinge refutation.
Applying them to actual OCaml executions requires the shared-opening soundness premise—that every admitted recursive typing holds of the actual returned value—which is formalized separately in `InvarGenT.Runtime.Shared.Returns` (see [Shared/README.md](README.md) and issue #691).
Reproducing the historical instrumented compiler runs cited in reviews 35 and 39 is tracked separately in issue #697.
The historical notes [thesis-review-35.md](../../../jca/agent-collab/thesis-review-35.md), [thesis-review-35.lean](../../../jca/agent-collab/thesis-review-35.lean), [thesis-review-39.md](../../../jca/agent-collab/thesis-review-39.md), and [thesis-review-39.lean](../../../jca/agent-collab/thesis-review-39.lean) remain unchanged.
