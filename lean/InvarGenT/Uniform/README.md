# Uniform selection on open boxes and the direct arithmetic check

Review 41 ([thesis-review-41.md](../../../jca/agent-collab/thesis-review-41.md)) proves that a compact guard excluded by lower hemicontinuous admission admits a finite uniform bound on the number of simultaneous keys per input.
Two steps in `§uniform` remained prose sketches: reconstructing a piecewise rational-affine key on each rational open box $A_x \cap W \neq \varnothing$, and running the direct arithmetic criterion for a prescribed bound $t$.
This companion note completes the selection proof in Lean 4 ([Select.lean](Select.lean), [Cover.lean](Cover.lean)), maps each topological and counting step to [thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean), isolates rational-to-real transfer and external real-topology steps, and documents the executable Z3 check ([thesis-review-41-uniform.py](../../../jca/agent-collab/thesis-review-41-uniform.py)).

The shared-runtime-result premise connecting one terminating execution to all admitted keys is proved separately in [Shared/README.md](../Shared/README.md) (#691).
The compiler mutation test for denominator clearing belongs to #696.
Every historical file in `jca/agent-collab/` remains untouched.

## Piecewise rational-affine selection on the exact projection

Let $D(k, x)$ be a finite union of cells (a DNF), where each cell is a finite conjunction of mixed weak ($\le$) and strict ($<$) rational-linear inequalities in eliminated coordinates $k \in \mathbb{F}^d$ and input coordinates $x \in \mathbb{F}^m$.
In Lean, $\mathbb{F}$ is any `A : InvarGenT.Rational.Axis` ([Axis.lean](../Rational/Axis.lean))—a divisible linearly ordered abelian group with an order-preserving integer embedding and an integer ceiling (`ceil : V → Int`, `ceil_le : le x (cast i) ↔ ceil x ≤ i`, matching [Rational/README.md](../Rational/README.md#L17-L21)).
This covers both the rationals `A.Q` ([Subsort.lean](../Rational/Subsort.lean)) and the reals; when Archimedean density is needed, `Axis.arch_subsort` ([Sharp.lean](../Rational/Sharp.lean#L8)) transports it from `A` to `A.Q`.

### One-coordinate elimination and midpoint reconstruction

[Select.lean](Select.lean) reuses `InvarGenT.Rational.Linear`'s one-step Fourier–Motzkin normal form (`separate`, `denominator`, `positive`, `endpoint`, `positive_test`, `negative_test`, `crossing`, `compare_endpoints` in [Linear.lean](../Rational/Linear.lean#L40-L110)).
Each rational-affine expression `Affine` has the form $(\text{lin}(\rho) + c) / d$ with integer constant $c$ and positive integer denominator $d$, so `Linear.endpoint` embeds verbatim as `Affine.ofEndpoint` ([Select.lean](Select.lean#L72)).
An equality $y = E(u)$ enters as the weak pair $E(u) \le y \land y \le E(u)$, giving the same projection and reconstructed value $(E + E)/2 = E$ as pivot substitution.

To eliminate variable `0` ($y$) from one mixed cell $C(y, u)$:

1. **Partition rows by the coefficient of $y$.**
   Rows with zero coefficient become side constraints (`sides`); rows with negative coefficient normalize to lower bounds $L_i(u) \triangleleft y$ (`lowers`, `atom_negative_test`); rows with positive coefficient normalize to upper bounds $y \triangleleft U_j(u)$ (`uppers`, `atom_positive_test`).
   Each bound retains its strictness flag (`strict : Bool`).
2. **Project via pairwise crossings (`project1`, [Select.lean](Select.lean#L487)).**
   Retain all side constraints together with every lower–upper pair $L_i(u) \triangleleft U_j(u)$, marked strict whenever **either** $L_i$ or $U_j$ is strict (`pairAtom`).
   [project1_iff](Select.lean#L953) proves `(∃ y, Cell.holds A (push y ρ) cell) ↔ Cell.holds A ρ (project1 cell)`.
   When every atom in $C$ is weak (`strict = false`), [project1_weak_only](Select.lean#L491) and [projectMany_weak_only](Select.lean#L512) prove that no strict atom is generated: projecting private witnesses $w$ out of a finite union of closed rational polyhedra always yields a finite union of closed rational polyhedra.
3. **Partition the projection by active bounds and reconstruct (`pieces1`, [Select.lean](Select.lean#L748)).**
   Break ties by original list order: `firstMaxGuard ls i` ([Select.lean](Select.lean#L525)) requires $L_j < L_i$ for $j < i$ and $L_j \le L_i$ for $j > i$, and `firstMinGuard us j` ([Select.lean](Select.lean#L535)) requires $U_j < U_k$ for $k < j$ and $U_j \le U_k$ for $k > j$.
   On each active region, choose:
   - $(L_i + U_j)/2$ when both `lowers` and `uppers` are nonempty (always true on a rational open box $a_c < k_c < b_c$),
   - $L_i + 1$ when only `lowers` is nonempty,
   - $U_j - 1$ when only `uppers` is nonempty,
   - $0$ when both are empty.

   **Why the midpoint clears strict faces and coinciding weak endpoints.**
   Suppose $u$ satisfies `project1 cell`, $L^*$ maximizes `lowers`, and $U^*$ minimizes `uppers`.
   Every weak bound holds because $L_i \le L^* \le (L^* + U^*)/2 \le U^* \le U_j$.
   For any strict lower bound $L'$, we have $L' \le L^*$ by maximality and $L' < U^*$ from `project1 cell`; adding these gives $2 L' < L^* + U^*$, so $L' < (L^* + U^*)/2$ ([midpoint_gt_left_of_lt](Select.lean#L198)).
   Symmetrically, any strict upper bound satisfies $(L^* + U^*)/2 < U'$ ([midpoint_lt_right_of_lt](Select.lean#L208)).
   When weak bounds coincide ($L^* = U^*$), every bound attaining that value must be weak by `project1`, so the midpoint hits the forced singleton while remaining strictly inside every strict bound.
   [pieces1_sound](Select.lean#L870), [pieces1_complete](Select.lean#L898), and [pieces1_disjoint](Select.lean#L948) establish soundness, exact coverage of `project1 cell`, and pairwise disjointness.

Previous notes provided two special cases: `RecursiveAdmission.project_pivot` ([thesis-review-38.lean](../../../jca/agent-collab/thesis-review-38.lean#L50-L68)) handles weak bounds only, and `Cuts.strictly_between` ([Cuts.lean](../Rational/Cuts.lean#L35-L58)) places a witness non-constructively without emitting rational-affine expressions or piece domains.

### Multi-coordinate back-substitution and unions of cells

For $d$ eliminated coordinates at slots $0, \dots, d - 1$, [selectCell](Select.lean#L993) eliminates slot `0` with `project1`, recursively builds pieces `(domRest, valsRest)` for the remaining $d - 1$ coordinates in terms of $x$, and back-substitutes `valsRest` simultaneously (`Affine.substMany`, `Cell.substMany`) into each one-step piece `(dom1, expr1)` of `pieces1 cell`.
Substitution preserves linearity, strictness, affinity, and pairwise disjointness ([selectCell_sound](Select.lean#L1003), [selectCell_complete](Select.lean#L1026), [selectCell_disjoint](Select.lean#L1046)).

For a supplied DNF $D(k, x) = \bigvee_c C_c(k, x)$, `selectDNF` flattens `selectCell d` across all cells, and `evalPieces` picks the first piece whose guard holds at $x$ (equivalently subtracting earlier projected cell domains).
[selectDNF_eval_sound](Select.lean#L1138), [selectDNF_eval_some_iff](Select.lean#L1145), and [evalPieces_embed](Select.lean#L1154) prove that `evalPieces` is sound, defined on the exact existential projection $\exists k.\, D(k, x)$, and maps embedded rational inputs `A.embed ∘ ρ` to embedded rational outputs via the identical piece.

### Two applications

1. **Open-box admission selection (`selectOpenBox`, [Select.lean](Select.lean#L1255)).**
   Intersecting a DNF admission relation $A(k, x)$ with the $2d$ strict inequalities of a rational open box $W = \prod_{c < d} (a_c, b_c)$ (`intersectBox`) yields a single-valued piecewise rational-affine selector defined on $H_W = \{x \mid A_x \cap W \neq \varnothing\}$ ([selectOpenBox_sound](Select.lean#L1258), [selectOpenBox_some_iff](Select.lean#L1263), [selectOpenBox_rational](Select.lean#L1269)).
2. **Policy extraction from the direct arithmetic check (`select_from_certificate_dnf`, [Cover.lean](Cover.lean#L221)).**
   For a prescribed bound $t \ge 1$, the $t$-key certificate relation
   $$C_t(x, k_1, \dots, k_t) \;:\equiv\; \Bigl(\bigwedge_{j=1}^t A(x, k_j)\Bigr) \;\land\; \neg \exists r.\,\Bigl(G(x, r) \land \bigwedge_{j=1}^t B(x, k_j, r)\Bigr)$$
   reduces by rational-linear quantifier elimination of $r$ to a finite DNF of mixed weak/strict cells (performed by Z3's `qe` tactic in the executable script; `lean/` takes the resulting DNF as input rather than implementing DNF negation).
   Applying `selectDNF` to that DNF extracts a single-valued piecewise rational-affine $t$-tuple policy defined on every live input $\{x \in X \mid \exists r.\, G(x, r)\}$ whenever $\mathrm{Bad}_t = \varnothing$.

## Compactness, rational transfer, and formal evidence map

Write $\Psi(x)$ for the per-input pointwise exclusion premise:
$$\Psi(x) \;:\equiv\; \forall r.\; G(x, r) \;\Longrightarrow\; \exists k.\; A(x, k) \land \neg B(x, k, r),$$
where $B(x, k, r) :\equiv \exists w.\, P(x, k, r, w)$.
Every step in Review 41's fixed-input and uniform-certificate arguments separates cleanly into algebraic Lean proofs in `lean/InvarGenT/`, topological/combinatorial Lean proofs in `jca/agent-collab/thesis-review-41.lean`, and explicitly isolated real-topology steps.

| Step in Review 41 | Formal or external justification | Exact statement and remaining hypothesis |
| --- | --- | --- |
| Per-input transfer ($\Psi(x)$, $\mathrm{Bad}_t(x)$, rational key in $A_x \cap W$) | `Formula.rational_iff` ([Transfer.lean](../Rational/Transfer.lean#L86-L91)), corollaries [fixedInput_transfer](Cover.lean#L90), [openBox_rational_key](Cover.lean#L106) | Keeps $x$ as a coordinate; equates `A.Q` and `A` at any rational assignment `ρ : Nat → A.Q.V`. Never fixes an irrational observation $r$ as a rational coefficient. |
| Closed-sentence transfer ($\forall x.\,\Psi(x)$ and $\Phi_t$) | `Formula.valid_iff` / `sat_iff` ([Free.lean](../Rational/Free.lean#L82-L98)), corollaries [closed_valid_transfer](Cover.lean#L96), [closed_sat_transfer](Cover.lean#L100) | Equates validity and satisfiability over `A.Q` and `A` for closed rational-linear formulas. |
| Closedness of projected package $B = \exists w.\, P$ | [projectMany_weak_only](Select.lean#L512) + finite unions of closed half-spaces in $\mathbb{R}^{m+d+s}$ | Requires $P$ to be a finite union of weak-only rational polyhedra; strict inequalities inside $P$ do not automatically preserve closedness. |
| Fixed-input finite rational certificate (`§fixed`) | `CompactGuards.finite_fixed` ([thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean#L14-L22)) + `openBox_rational_key` | Transfer $\Psi(x)$ to $\mathbb{R}$; for each real $r \in G_x(\mathbb{R})$ and real refuting $k \in A_x(\mathbb{R})$, shrink the open refutation neighborhood of $k$ to a rational open box $W$ and apply `openBox_rational_key` to get a rational key; then `finite_fixed` applies over compact $G_x(\mathbb{R})$ (Heine–Borel: Mathlib `Metric.isCompact_of_isClosed_isBounded`). |
| Varying-input finite rational box cover (`§uniform`) | `CompactGuards.finite_fixed` ([thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean#L14-L22)) indexed by rational box pairs $(U, W)$ | Set $F = B^\complement$. At each $(x, r) \in G(\mathbb{R})$, shrink an open product neighborhood in $F$ to rational open boxes $U$ (relative to $X \times \mathbb{R}^s$) and $W$ (in $\mathbb{R}^d$), using density of $\mathbb{Q}$ in $\mathbb{R}$. Lower hemicontinuity makes $V_{U,W} = U \cap \pi_X^{-1}(H_W)$ open. Instantiate `finite_fixed` with `allowed := {(U, W) | U × W ⊆ F}` and `package (U, W) := V_{U,W}ᶜ` on compact $G(\mathbb{R})$ to obtain finitely many pairs $(U_1, W_1), \dots, (U_N, W_N)$. |
| Non-constructive policies comparison (`§uniform`) | `CompactGuards.Legal`, `finite_policies` ([thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean#L24-L64)) | Proves existence of finitely many legal partial policies `X → Option K`, but selects values with `h.choose` and supplies no rational-affine form. The box-indexed `finite_fixed` route avoids extracting affine structure from `h.choose`. |
| From finite box cover to piecewise-affine policies and $\Phi_N$ | [finite_box_cover_to_uniform](Cover.lean#L169), [uniformBound_mono](Cover.lean#L137) | Applies `selectOpenBox` to each $W_j$, proving legality, joint guard coverage, rationality preservation, and `UniformBound` at $t = N$ via repetition padding. |
| Lower hemicontinuity of convex polyhedra | Prose proof in [thesis-review-41.md](../../../jca/agent-collab/thesis-review-41.md#L32) + Z3 symbolic openness check in [thesis-review-41-uniform.py](../../../jca/agent-collab/thesis-review-41-uniform.py) | Holds for a single convex polyhedron on its input projection $X$, and for a finite union of convex polyhedra sharing the same input projection $X$. |
| Finite native observations (`Integer r`) | `CompactGuards.finite_observations` ([thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean#L68-L88)) + `Family.terminating` ([Shared/README.md](../Shared/README.md)) | Requires both `bounded` (at most `results.card` possible observations in $G_x$) **and** `excludes` ($\Psi(x)$: every guarded observation $r \in G_x$ has an admitted refuting key). `Family.terminating` supplies `Common` for an actual returned integer and cannot supply `excludes` (for instance, with one observation, unrestricted admission, and $P(k, w) \equiv w = k$, every key permits the observation). Under both premises, at most `results.card` keys suffice at each input with no compactness or continuity hypothesis. |
| Reciprocal-input obstruction (`§jump`) | `CompactGuards.missed_mark`, `bounded_width_misses` ([thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean#L92-L136)) | Proves at $x = 1/(2t)$ that any $t$ rational keys miss at least one of the $t + 1$ marks $j/t \in [0, 1]$. Monotonicity in $x$ extends failure to all $0 < x \le 1/(2t)$; equal-cell midpoints $(2u+1)/(2t)$ cover $[0, 1]$ for all $x > 1/(2t)$. |

`jca/agent-collab/thesis-review-41.lean` was verified by reading against these exact line ranges (not recompiled with Mathlib in this worktree); all declarations in `lean/InvarGenT/Uniform/{Select,Cover}.lean` are checked by `cd lean && lake build` and `lean/Audit.lean`.

### Necessary restrictions

1. **Strict faces cannot be eliminated.**
   [strict_face_necessary](Cover.lean#L238) proves over any Archimedean `Axis` (including `A.Q` by `Axis.arch_subsort`) that no weak-only closed cell equals $(0, 1]$, the open-box projection of the 1D shrinking triangle $0 \le k \le x \le 1$ on $W = (0, 1)$.
   Selection domains must allow strict inequalities and are in general neither open nor closed.
2. **Multiple pieces are necessary even on one convex cell and one box.**
   On the unit square $[0, 1]^2$, the single convex cell $\max(0, x + y - 1) \le k \le \min(x, y)$ intersected with $W = (-1, 2)$ has projection $[0, 1]^2$ and forces $k(0,0) = k(1,0) = k(0,1) = 0$ and $k(1,1) = 1$.
   [single_affine_insufficient](Cover.lean#L368) proves that no single affine function $f(x, y) = ax + by + c$ satisfies these four corners, whereas two disjoint rational-affine pieces ($x + y \le 1 \mapsto 0$ and $1 < x + y \mapsto x + y - 1$) cover $[0, 1]^2$.
   A uniform bound $t$ bounds simultaneous keys per input, not the number of affine pieces describing those keys.
3. **Rational (or real) key coordinates are required.**
   [odd_width_no_int_midpoint](Cover.lean#L307) proves that `selectOpenBox` over `A.Q` on $(2, 3)$ returns the exact rational midpoint `ks 0 = 5/2` inside $(2, 3)$, whereas no integer satisfies $4 < 2k < 6$.
4. **Lower hemicontinuity is sufficient, not necessary.**
   Adding a redundant isolated key at $x = 0$ to an already uniformly covered family breaks lower hemicontinuity without destroying uniformity.
   Conversely, a finite union of convex polyhedra whose input projections differ can break lower hemicontinuity on an essential key, as in `§jump`.

## Why the finite subcover applies or fails

### Endpoints

- **Strict-endpoint line** ($A_x = \{x\}$ on $0 \le x \le 1$): with $W = (0, 1)$, `project1` produces $0 < x < 1$ and selects $k(x) = (x + x)/2 = x$, excluding both endpoints $x = 0, 1$; with $W' = (-1, 2)$, both weak endpoints are restored and $H_{W'} = [0, 1]$.
- **Open-interval endpoint obstruction**: for refutation $(k - 1/2, k + 1/2)$ on closed guard $[0, 1]$, one open interval of width $1$ cannot contain both $0$ and $1$ simultaneously ($\mathrm{Bad}_1$ holds; $t = 2$ succeeds), whereas on the open guard $(0, 1)$, $k = 1/2$ alone suffices ($t = 1$).

### Shrinking fibres (finite subcover applies)

- **2D shrinking fibre and uniform shrinking family**: let $X = [0, 1]$ and $A_x = \{(u, v) : 0 \le u \le x,\ v = 2u\}$.
  On $W = (-1, 2) \times (0, 1)$, $H_W = (0, 1]$ splits into two disjoint half-open pieces matching `Select.lean`'s upper-bound tie-break: $(0, 1/2] \mapsto (x/2, x)$ and $(1/2, 1] \mapsto (1/4, 1/2)$, excluding $x = 0$.
  Widening the second interval to $(-1, 1)$ restores the weak singleton $(0, 0)$ at $x = 0$ with $H_W = [0, 1]$.
  Although $A_x$ collapses to a single point at $x = 0$, $A$ is a single convex polyhedron with input projection $X = [0, 1]$, so $H_W$ is relatively open in $X$ for every open box $W$ (verified symbolically in Z3 for arbitrary $a_1 < b_1, a_2 < b_2$).
  Every open neighborhood $V_{U,W} = U \cap \pi_X^{-1}(H_W)$ is therefore open in $X \times \mathbb{R}$, and compactness of the joint guard $G = \{(x, r) : 0 \le r \le x \le 1\}$ extracts a finite subcover.
  With refutation $|r - u| < 1/2$, $\mathrm{Bad}_1(x) \iff (x = 1)$ and $\mathrm{Bad}_2 = \varnothing$ ($u = x/4, 3x/4$).
- **1D radius-$1/4$ shrinking triangle**: with $A_x = [0, x]$, $G = \{0 \le r \le x \le 1\}$, and $|r - k| < 1/4$, $\mathrm{Bad}_1(x) \iff 1/2 \le x \le 1$, $\mathrm{Bad}_2(x) \iff (x = 1)$, and $\mathrm{Bad}_3 = \varnothing$.
- **1D moving cone**: $A_x = [x, 2x]$ on $W = (1/2, 3/2)$ admits no constant key across $[0, 1]$ (though a single tilted affine map $(2x + 1)/3$ exists on $(1/4, 1]$).
  It illustrates how `Select.lean`'s midpoint algorithm partitions $H_W = (1/4, 1]$ according to `firstMaxGuard` ($x$ before $1/2$) and `firstMinGuard` ($2x$ before $3/2$): $(1/4, 1/2) \mapsto x + 1/4$, $[1/2, 3/4] \mapsto \frac{3}{2}x$, and $(3/4, 1] \mapsto \frac{x}{2} + \frac{3}{4}$, while passing the symbolic relative-openness check in Z3.

### Reciprocal-input jump (finite subcover fails)

In Review 41 `§jump`, $X = [0, 1]$, $G = [0, 1] \times [0, 1]$, $A = ([0, 1] \times [0, 1]) \cup \{(0, 3)\}$, and ordinary keys $k \in [0, 1]$ refute $(k - x, k + x)$ while $k = 3$ refutes all of $[0, 1]$ at $x = 0$.
At $x = 0$, no ordinary key refutes any guarded result, so every refutation of $(0, r)$ must use $k = 3$.
For an open box $W = (2, 4)$ around $3$, $H_W = \{0\}$, which is **not** relatively open in $X = [0, 1]$ (confirmed by Z3's symbolic openness check returning counterexample $x_0 = 0$).
Hence the candidate sets $V_{U,W} = U \cap (\{0\} \times \mathbb{R})$ covering $\{0\} \times [0, 1]$ fail openness in $X \times \mathbb{R}$, so `CompactGuards.finite_fixed` cannot extract a finite subcover even though $G = [0, 1]^2$ is compact.

For every positive integer $t$, the exact failure region is
$$\mathrm{Bad}_t(x) \;\Longleftrightarrow\; 0 < x \le \frac{1}{2t}.$$
Proof: at $x = 0$, $k = 3$ certifies the guard.
At $0 < x \le 1/(2t)$, `CompactGuards.bounded_width_misses` ([thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean#L116-L136)) yields $r \in [0, 1] \cap \mathbb{Q}$ with $|r - k_j| \ge 1/(2t) \ge x$ for all $j$, so $x \in \mathrm{Bad}_t$.
At $x > 1/(2t)$, the $t$ equal-cell midpoints $k_j = (2j - 1)/(2t) \in [0, 1]$ cover every $r \in [0, 1]$ with $|r - k_j| \le 1/(2t) < x$, so $x \notin \mathrm{Bad}_t$.

Two controlled restrictions restore uniformity:

- **Isolating zero ($X = \{0\} \cup [1/3, 1]$):** $0$ is now relatively isolated in $X$, so $H_{(2,4)} = \{0\}$ **is** relatively open in $X$ (verified symbolically in Z3 for all open boxes $W$), the finite subcover applies, $\mathrm{Bad}_1 = [1/3, 1/2]$, and $\mathrm{Bad}_2 = \varnothing$.
  Similarly, on $[1/n, 1]$ for $n \in \{1, 2, 3, 4\}$, `find_uniform_bound` returns the exact sharp threshold $\lfloor n/2 \rfloor + 1$.
- **Finite native observations ($r \in \{0, 1\}$):** `CompactGuards.finite_observations` bounds every input by at most $2$ keys with no continuity assumption; Z3 confirms $\mathrm{Bad}_1(x) \iff 0 < x \le 1/2$ and $\mathrm{Bad}_2 = \varnothing$.

## Executable direct arithmetic check

For any prescribed integer $t \ge 1$, the direct arithmetic criterion checks emptiness of
$$\mathrm{Bad}_t(x) \;:\equiv\; X(x) \;\land\; (\exists r.\, G(x, r)) \;\land\; \neg \exists k_1, \dots, k_t.\; C_t(x, k_1, \dots, k_t),$$
eliminating private witnesses $w$ separately inside each $B(x, k_j, r) = \exists w.\, P(x, k_j, r, w)$, then eliminating $\exists r$ and $\exists k_1, \dots, k_t$ from the inside out.
Under the uniform-certificate hypotheses, incrementing $t$ from `1` terminates at the exact minimum uniform bound; outside those hypotheses, each fixed $t$ terminates in linear arithmetic, without promising termination of the unbounded search over $t$.

Run the standalone check and its `replay-all.py` integration with the JCA Python environment:

```sh
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-41-uniform.py
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay-all.py --only '^thesis-review-41(-uniform)?\.py$'
```

[thesis-review-41-uniform.py](../../../jca/agent-collab/thesis-review-41-uniform.py) checks:
- `verify_pieces` (input-only variable check, rational-affine AST check, exact projection equivalence, per-piece admission and strict box membership, and pairwise disjointness on half-open domains matching `Select.lean`'s tie-break) on strict/weak endpoints, tied bounds, one-sided/unbounded cases, the 2D shrinking fibre, the 1D moving cone, the 4-corner single-affine obstruction, and the jump extra-key box;
- symbolic relative openness of $H_W$ in $X$ (passing on the 2D shrinking fibre, the 1D moving cone, and the isolated-zero jump $\{0\} \cup [1/3, 1]$; failing at $x_0 = 0$ on the unrestricted jump with $W = (2, 4)$);
- exact symbolic $\mathrm{Bad}_t(x)$ equivalence (via symmetric-difference `unsat`) on the uniform shrinking family, 1D radius-$1/4$ triangle, unrestricted jump ($t = 1, 2, 3$, plus fixed-input $x = 1/(2t)$ mark-obstruction and $(t+1)$-midpoint checks at $t = 4, 5, 6$), isolated-zero jump, $[1/n, 1]$ thresholds, and finite observations $r \in \{0, 1\}$;
- positive multi-key private-witness projection (`witness_dim = 1` on the 1D shrinking triangle);
- negative controls: witness sharing on $P(k, w) \equiv (w = k)$, omitting the live-guard premise $(\exists r.\, G(x, r))$, allowing result-dependent keys at $x = 1/2$, weakening strict face $x > 0$ to $x \ge 0$, overlapping closed endpoints at $x = 1/2$, non-input domain variables and nonlinear selectors (`x*x`) rejected by `verify_pieces`, input name collision (`__k_0_0`) prevented by `z3.FreshReal`, forcing integer keys on $4 < 2k < 6$, rejecting $t \le 0$, and the base-vs-direct check at $x = 1/4$ where `thesis-review-41.py`'s `finite_cover` returns `4` keys while the direct check proves `3` suffice and `2` fail.

## Second-reader checklist

When auditing this argument against its hypotheses, verify six items:

1. **Midpoint clearance on strict ties:** in [pieces1_sound](Select.lean#L870), verify that both weak coincidence ($L^* = U^*$) and tied weak/strict bounds are handled without division-by-zero or strict-bound violations via `midpoint_gt_left_of_lt` and `midpoint_lt_right_of_lt`.
2. **Simultaneous back-substitution and disjointness:** in [selectCell](Select.lean#L993), verify that `Affine.substMany` shifts de Bruijn indices past `0 .. d - 1` cleanly (`pushMany_lt` / `pushMany_ge`) and that index-ordered tie-breaking preserves `PairwiseDisjoint`.
3. **Transfer scope:** confirm fixed rational inputs use `Formula.rational_iff` ([fixedInput_transfer](Cover.lean#L90), [openBox_rational_key](Cover.lean#L106)) while closed sentences use `Formula.valid_iff` ([closed_valid_transfer](Cover.lean#L96)), and that irrational observations $r$ never appear as coefficients in rational-linear elimination.
4. **Topological boundary:** confirm the exact instantiation of `CompactGuards.finite_fixed` ([thesis-review-41.lean](../../../jca/agent-collab/thesis-review-41.lean#L14-L22)) with rational open-box pairs $(U, W)$ and closed packages $V_{U,W}^\complement$, and that Heine–Borel, rational-box basis shrinking, and polyhedral lower hemicontinuity are explicitly separated from what `lean/Audit.lean` certifies.
5. **Quantifier order in $\mathrm{Bad}_t(x)$:** confirm private witnesses $w$ are eliminated separately per key $k_j$, keys depend only on $x$ (not $r$), and empty-guard inputs are guarded by $\exists r.\, G(x, r)$.
6. **Restriction controls:** confirm [strict_face_necessary](Cover.lean#L238), [odd_width_no_int_midpoint](Cover.lean#L307), [single_affine_insufficient](Cover.lean#L368), and all negative controls in [thesis-review-41-uniform.py](../../../jca/agent-collab/thesis-review-41-uniform.py) reject the broken variants for the stated reasons.
