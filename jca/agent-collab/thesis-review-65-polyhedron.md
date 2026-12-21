---
title: "Constructing and independently checking Review 65 polyhedra"
date: 2026-12-14
---

[Review 65](thesis-review-65.html) reduces single-field rational polyhedral caller coverage to the existence of a nonnegative rational realization for each guard–generator slack sequence $s^{ij}_n = b_i F^n v_j$.
Its replay ([thesis-review-65.py](thesis-review-65.py)) runs the scalar spectral and tail test alone, so a positive verdict never produces a polyhedron or checks caller inclusion, field closure, or guards.
This companion note and its standalone script ([thesis-review-65-polyhedron.py](thesis-review-65-polyhedron.py)) keep the historical review files (`thesis-review-65.md`, `thesis-review-65.html`, `thesis-review-65.py`) untouched, construct explicit rational polyhedra and lifted witness systems, verify every certificate with a separate exact `QF_LRA` and rational-arithmetic checker, and test isolated perturbations on both public faces and lifted witnesses.

## 1. Homogenization, rays, and lineality {#homogenization}

Fix public dimension $d \ge 1$ and homogenized coordinates $\tilde{x} = (x, \lambda) \in \mathbb{Q}^{d+1}$ ($D = d + 1$).
Each affine recursive field $f_\ell(x) = L_\ell x + c_\ell$ ($\ell = 0, \dots, k - 1$) homogenizes to a rational $D \times D$ matrix $F_\ell$ whose last row is $(0, \dots, 0, 1)$, so $F_\ell(x, 1) = (f_\ell(x), 1)$ and $F_\ell(w, 0) = (L_\ell w, 0)$.
Each closed rational affine guard $a_i x + \beta_i \ge 0$ ($i = 0, \dots, I - 1$) becomes a homogeneous row $b_i = (a_i, \beta_i) \in \mathbb{Q}^{1 \times D}$.

A nonempty closed rational polyhedral caller family $C \subseteq \mathbb{Q}^d$ admits a finite Minkowski–Weyl representation
$$
C = \operatorname{conv}\{p_0, \dots, p_{r-1}\} + \operatorname{cone}\{w_0, \dots, w_{s-1}\}, \qquad r \ge 1,
$$
where each free lineality direction $l$ of $C$ appears with both signs $+l$ and $-l$ among the $w_m$ and base points $p_j$ are chosen modulo the lineality space.
Its homogenization cone is $K(C) = \operatorname{cone}(V) \subseteq \mathbb{Q}^D$, where the columns of $V$ are the bases $(p_j, 1)$ at height $\lambda = 1$ and the directions $(w_m, 0)$ at height $\lambda = 0$.
Because $r \ge 1$, the affine slice recovers $C$ exactly: $K(C) \cap \{\lambda = 1\} = C \times \{1\}$, and $K(C) \cap \{\lambda = 0\} = \operatorname{rec}(C) \times \{0\}$.

**Proposition 1 (Cone-to-affine transfer).** Let $\tilde{P} \subseteq \mathbb{Q}^D$ be a closed rational polyhedral cone satisfying $V \subseteq \tilde{P}$, $F_\ell(\tilde{P}) \subseteq \tilde{P}$ for every $\ell$, and $b_i \tilde{x} \ge 0$ for every $\tilde{x} \in \tilde{P}$ and every $i$. Set $P := \{x \in \mathbb{Q}^d : (x, 1) \in \tilde{P}\}$. Then:

1. $C \subseteq P$ (so $P$ is nonempty) and $\operatorname{rec}(C) \subseteq \operatorname{rec}(P)$.
2. $f_\ell(P) \subseteq P$ and $L_\ell(\operatorname{rec}(P)) \subseteq \operatorname{rec}(P)$ for every $\ell$.
3. $b_i(x, 1) \ge 0$ for every $x \in P$, and $b_i(w, 0) \ge 0$ for every $w \in \operatorname{rec}(P)$ and every $i$.
4. $\operatorname{rec}(P) = \{w \in \mathbb{Q}^d : (w, 0) \in \tilde{P}\}$.

*Proof.* Every $x \in C$ writes as $\sum_j \lambda_j p_j + \sum_m \mu_m w_m$ with $\lambda_j, \mu_m \ge 0$ and $\sum_j \lambda_j = 1$. Then $(x, 1) = \sum_j \lambda_j (p_j, 1) + \sum_m \mu_m (w_m, 0) \in \tilde{P}$, giving $x \in P$. For (4), if $(w, 0) \in \tilde{P}$ and $x_0 \in P$, then $(x_0 + t w, 1) = (x_0, 1) + t(w, 0) \in \tilde{P}$ for every $t \ge 0$, so $w \in \operatorname{rec}(P)$. Conversely, if $w \in \operatorname{rec}(P)$ and $x_0 \in P$, then $(w + x_0/t, 1/t) = t^{-1}(x_0 + t w, 1) \in \tilde{P}$ for every $t > 0$; because $\tilde{P}$ is closed, taking $t \to \infty$ yields $(w, 0) \in \tilde{P}$. Now (2) and (3) follow immediately from $F_\ell(x, 1) = (f_\ell(x), 1)$, $F_\ell(w, 0) = (L_\ell w, 0)$, and $b_i \tilde{x} \ge 0$ on $\tilde{P}$. $\square$

In pure-cone problems from `thesis-review-65.py` (such as `flip`, where the last coordinate is a changing public variable rather than an invariant constant $1$), no height-1 slice is imposed; the checker verifies cone inclusions directly on $\mathbb{Q}^D$.

## 2. Two certificate forms and their proofs {#certificates}

### 2.1 Shared-slack public polyhedra (graph specialization)

Let $B \in \mathbb{Q}^{I \times D}$ have rows $b_i$ and $V \in \mathbb{Q}^{D \times J}$ have columns $v_j$ (bases and rays).
A **shared-slack public certificate** consists of a rational matrix $H \in \mathbb{Q}^{m \times D}$ (possibly signed) together with entrywise nonnegative rational matrices $A_\ell \in \mathbb{Q}_{\ge 0}^{m \times m}$ (one per field $F_\ell$), $D \in \mathbb{Q}_{\ge 0}^{I \times m}$, and $U \in \mathbb{Q}_{\ge 0}^{m \times J}$ satisfying
$$
H F_\ell = A_\ell H \quad (\text{for each } \ell), \qquad B = D H, \qquad U = H V.
$$
Set $\tilde{P} := \{\tilde{x} \in \mathbb{Q}^D : H \tilde{x} \ge 0\}$.

**Proposition 2 (Graph certificate soundness).** Under the identities and sign conditions above:

1. $\tilde{P}$ contains $K(C)$, satisfies $F_\ell(\tilde{P}) \subseteq \tilde{P}$ for every $\ell$, and satisfies $b_i \tilde{x} \ge 0$ on $\tilde{P}$ for every $i$.
2. For every word $w = \ell_1 \cdots \ell_t$, guard $i$, and caller generator $j$, $b_i F_w v_j = D_i A_w U_j$, where $A_w = A_{\ell_1} \cdots A_{\ell_t}$.

*Proof.* Every generator satisfies $H v_j = U_j \ge 0$, so $V \subseteq \tilde{P}$. If $H \tilde{x} \ge 0$, then $H(F_\ell \tilde{x}) = A_\ell(H \tilde{x}) \ge 0$ because $A_\ell \ge 0$, and $B \tilde{x} = D(H \tilde{x}) \ge 0$ because $D \ge 0$. For (2), induction on word length gives $H F_w = A_w H$, hence $B F_w V = D H F_w V = D A_w H V = D A_w U$. $\square$

Notice how this specializes Review 65's realization subspace $S_{ij} = \operatorname{span}\{(F_w v_j, A_w u_{ij})\}$.
The graph $\Gamma_H = \{(\tilde{x}, H\tilde{x}) : \tilde{x} \in \mathbb{Q}^D\}$ is $(F_\ell \oplus A_\ell)$-invariant and contains every synchronized span $S_{ij}$.
Containment of $S_{ij}$ alone would not transfer $b_i \tilde{x} = D_i h$ to points outside $S_{ij}$; here $B = D H$ and $H F_\ell = A_\ell H$ hold identically on the entire graph $\Gamma_H$, so intersecting $\Gamma_H$ with $h \ge 0$ projects directly to $H \tilde{x} \ge 0$ with no elimination step.

### 2.2 General Tier 0–3 scalar realization and synchronized-span lift

For arbitrary single-field instances without a hand-supplied $H$, `thesis-review-65-polyhedron.py` synthesizes a nonnegative rational realization $(a_{ij}, A_{ij}, u_{ij})$ of each $s^{ij}_n = b_i F^n v_j$ and builds Review 65's lifted cone $\mathcal{L}$ directly.

**Step 1: Residue interleaving.** If `period(poly)` returns $p > 1$, split $s_n$ into $p$ subsequences $s^{(r)}_k = s_{p k + r}$ ($0 \le r < p$) generated by $(F^p, b_i, F^r v_j)$.
Given a nonnegative realization $(a^{(r)}, A^{(r)}, u^{(r)})$ of dimension $m_r$ for each nonzero residue, form a $p$-block ring of dimension $p m_r$ that maps block $t \to t + 1$ by $I_{m_r}$ for $0 \le t < p - 1$ and block $p - 1 \to 0$ by $A^{(r)}$, initialized with $u^{(r)}$ in block $0$ and read by $a^{(r)}$ in block $r$.
At step $n = p k + q$ ($0 \le q < p$), only block $q$ is nonzero and holds $(A^{(r)})^k u^{(r)}$, so the block outputs $s_{p k + r}$ when $q = r$ and $0$ otherwise.
Summing these rings directly across $r$ gives an exact nonnegative rational realization of $s_n$.

**Step 2: Delay chain.** Given a nonnegative prefix $t_0, \dots, t_{N-1} \ge 0$ and a nonnegative realization $(a_{\text{tail}}, A_{\text{tail}}, u_{\text{tail}})$ of $t_{N+k}$, prepend $N$ shift states $e_0 \to e_1 \to \dots \to e_{N-1} \to u_{\text{tail}}$ with initial vector $e_0$ and output row $(t_0, \dots, t_{N-1}, a_{\text{tail}})$.

**Step 3: Non-splitting residue tiers (closed scope).** Let $p(X)$ be the reduced minimal polynomial of $t_k$ from the Hankel matrix, with initial terms $t_0, \dots, t_{d-1} \ge 0$.

- *Tier 0 (zero sequence)*: $d = 0$ or all $t_k = 0$ yields dimension $0$.
- *Tier 1 (finite support)*: $p(X) = X^d$ yields the $d$-state nilpotent shift matrix with output row $(t_0, \dots, t_{d-1})$.
- *Tier 3a (nonnegative companion recurrence)*: when $p(X) = X^d - \sum_{j=0}^{d-1} c_j X^j$ has all $c_j \ge 0$, its $d \times d$ companion matrix $A \ge 0$ with $u = (t_0, \dots, t_{d-1})^T$ and $a = e_0^T$ realizes $t_k$ directly. This covers irrational dominant roots such as Fibonacci regardless of coordinate basis.
- *Tier 2 (unique rational positive dominant root $\rho \in \mathbb{Q}_{>0}$)*: let $\rho$ have multiplicity $h \ge 1$ and monic Schur-stable cofactor $q(X)$ of degree $d_e$. Write $t_k / \rho^k = P(k) + e_k$ with $P(k) = \sum_{j=0}^{h-1} c_j \binom{k}{j}$, $c_{h-1} > 0$, and $q(E) e_k = 0$.
  - When $d_e = 0$, advance $N$ until $P(N + m)$ has nonnegative binomial coefficients $(d_0, \dots, d_{h-1})$ (guaranteed since $c_{h-1} > 0$). The $h \times h$ Pascal/Jordan matrix $J_h$ (1s on diagonal and superdiagonal) maps $e_{h-1}$ to $(\binom{m}{h-1}, \dots, \binom{m}{0})^T$, so $(\,(d_{h-1}, \dots, d_0),\; \rho J_h,\; \rho^N e_{h-1}\,)$ realizes $t_{N+m}$.
  - When $d_e > 0$, let $T \in \mathbb{Q}^{d_e \times d_e}$ be the companion matrix of $q$. Because $q$ is Schur-stable, its spectral radius satisfies $\sigma(T) < 1$, so there exists a smallest $M \ge 1$ with $\|T^M\|_\infty \le 1$. Split $T^M = T^+ - T^-$ into entrywise nonnegative matrices and set $r := \mathbf{1} - (T^+ + T^-)\mathbf{1} \ge 0$. For any vector $z \in \mathbb{Q}^{d_e}$ with $\|z\|_\infty \le 1$, define $z^+ := \mathbf{1} + z \ge 0$ and $z^- := \mathbf{1} - z \ge 0$. Direct expansion gives
    $$
    r + T^+ z^+ + T^- z^- = \mathbf{1} + (T^+ - T^-) z = \mathbf{1} + T^M z,
    $$
    $$
    r + T^- z^+ + T^+ z^- = \mathbf{1} - (T^+ - T^-) z = \mathbf{1} - T^M z.
    $$
    Advance $N$ until, for every sub-residue $q_0 \in \{0, \dots, M - 1\}$, the window bound $\varepsilon_{q_0} = \|(e_{N+q_0}, \dots, e_{N+q_0+d_e-1})\|_\infty$ satisfies $d_0 \ge \varepsilon_{q_0}$ and $d_1, \dots, d_{h-1} \ge 0$, where $(d_0, \dots, d_{h-1})$ are the exact binomial coefficients of $m \mapsto P(N + q_0 + M m)$. Termination is guaranteed because $c_{h-1} > 0$ implies $d_j \to +\infty$ for $j < h - 1$ (and $d_0 = c_0 > 0$ when $h = 1$) while $\varepsilon_{q_0} \to 0$. Whenever $\varepsilon_{q_0} > 0$, the nonnegative block matrix
    $$
    B_{q_0} = \begin{pmatrix} J_h & 0 & 0 \\ r e_{h-1}^T & T^+ & T^- \\ r e_{h-1}^T & T^- & T^+ \end{pmatrix} \ge 0, \qquad
    u_{q_0} = \rho^{N+q_0} \begin{pmatrix} e_{h-1} \\ \mathbf{1} + z_0 \\ \mathbf{1} - z_0 \end{pmatrix} \ge 0
    $$
    with $z_0 = e_{\text{win}}(N+q_0) / \varepsilon_{q_0}$, scaled by $\rho^M$, and output row $(d_{h-1}, \dots, d_1, d_0 - \varepsilon_{q_0}, \varepsilon_{q_0}, 0, \dots, 0) \ge 0$ outputs $\rho^{N+q_0+Mm}((P(N+q_0+Mm) - \varepsilon_{q_0}) + \varepsilon_{q_0}(1 + (T^{Mm} z_0)_0)) = t_{N+q_0+Mm}$ for every $m \ge 0$. Interleaving the $M$ sub-residues and prepending the $N$-step delay chain gives a nonnegative rational realization of $t_k$.
- *Tier 3b (entrywise nonnegative input)*: if an irrational-dominant residue fails Tier 3a but $(b, F, v)$ is already entrywise nonnegative, return $(b, F, v)$ directly.
- *Out of scope (`UncertifiedPositive`)*: if a sequence has an irrational dominant root $\rho \notin \mathbb{Q}$, its reduced recurrence has a negative coefficient, and $(b, F, v)$ is not entrywise nonnegative, `synthesize_scalar_realization` still checks the `period(poly)` residue split whenever `period(poly) > 1` (since a power $F^p$ and its shifted generators $F^r v$ can become entrywise nonnegative, as in `split_nonneg_square_tier3b` below). Only if a surviving residue remains outside Tiers 0–3 does the constructor decline and report `Uncertified`, after scanning all remaining residues and guard–generator pairs so any negative verdict takes precedence.

**Step 4: Algebraic sequence-equality check and lifted cone $\mathcal{L}$.** Before accepting any synthesized $(a_{ij}, A_{ij}, u_{ij})$, the script computes a rational basis of the finite-dimensional synchronized Krylov span $S_{ij} = \operatorname{span}\{(F^n v_j, A_{ij}^n u_{ij}) : n \ge 0\}$ and verifies $b_i \tilde{x} = a_{ij} h$ on every basis vector, proving $a_{ij} A_{ij}^n u_{ij} = b_i F^n v_j$ for all $n \ge 0$.
Computing the exact left nullspace $N_{ij}(\tilde{x}_j, h_{ij}) = 0$ of each $S_{ij}$, the script assembles Review 65's lifted cone
$$
\mathcal{L} = \Big\{(\tilde{x}, \tilde{x}_0, \dots, \tilde{x}_{J-1}, (h_{ij})_{i,j}) : \tilde{x} = \sum_{j=0}^{J-1} \tilde{x}_j,\; \forall i,j.\; N_{ij}(\tilde{x}_j, h_{ij}) = 0 \land h_{ij} \ge 0\Big\},
$$
omitting the $\tilde{x}_0$ copy when $J = 1$.
Caller generator $v_k$ opens to $\tilde{x}_k = v_k$, $\tilde{x}_{j \ne k} = 0$, $h_{ik} = u_{ik}$, $h_{i, j \ne k} = 0$; each field updates $(\tilde{x}_j, h_{ij}) \mapsto (F \tilde{x}_j, A_{ij} h_{ij})$.
By linearity and nonnegativity of $a_{ij}, A_{ij}, u_{ij}$, $\pi_{\tilde{x}}(\mathcal{L})$ satisfies Proposition 1.

**External theorem boundary.** Propositions 1 and 2 and Steps 1–4 rely only on elementary rational linear algebra and finite-dimensional Krylov subspaces. The external theorem of Soittola (cited in Review 65 §decision) enters only to interpret the historical scalar test's *negative* verdicts (ruling out any rational polyhedral typing) and to guarantee that an *uncertified positive* scalar instance still possesses some rational polyhedral typing outside Tiers 0–3.

## 3. Independent exact checker {#checker}

`check_public_certificate` and `check_lifted_certificate` in `thesis-review-65-polyhedron.py` depend only on `fractions.Fraction` and `z3.SolverFor("QF_LRA")` (plus exact `z3.SolverFor("LRA")` quantifier elimination when checking exact $H(C) = V(C)$ caller equivalence).
They never import or call `covers`, `recurrence`, `analyse`, or any constructor.
Both checkers normalize every problem and certificate coefficient through `to_fraction` at entry, rejecting `float` and `bool` with `TypeError`.
Every Z3 query treats `unknown` as a runtime failure.

For a public certificate $H \tilde{x} \ge 0$:

1. **Nonemptiness**: `sat` of $H \tilde{x} \ge 0$ at $\lambda = 1$ (affine) or unconstrained (cone).
2. **Caller inclusion and H/V equivalence**: `unsat` of a convex combination of bases plus a nonnegative combination of rays violating any row of $H$ (plus direct `unsat` against `caller_hrep` when supplied). Whenever `caller_hrep` is supplied, `_check_caller_hv_equivalence` also verifies $V(C) \subseteq H(C)$ in exact `Fraction` arithmetic and $H(C) \subseteq V(C)$ at both $\lambda = 1$ and $\lambda = 0$ via exact `LRA` quantifier elimination.
3. **Recession inclusion** (when rays or $\pm$lineality directions are present): `unsat` of a nonnegative combination of rays at $\lambda = 0$ violating any row of $H$ (plus `caller_hrep` at $\lambda = 0$ when supplied).
4. **Field closure (per field $F_\ell$)**: child coordinates are formed directly as $F_\ell \tilde{x}$, never from $A_\ell$; checks `unsat` of $H \tilde{x} \ge 0 \land \neg(H F_\ell \tilde{x} \ge 0)$ separately at $\lambda = 1$ and $\lambda = 0$ (affine) or on the cone.
5. **Guards (per guard $b_i$)**: `unsat` of $H \tilde{x} \ge 0 \land b_i \tilde{x} < 0$ separately at $\lambda = 1$ and $\lambda = 0$ (affine) or on the cone.
6. **Witness identities** (optional): pure-`Fraction` check of $A_\ell, D, U \ge 0$, $H F_\ell = A_\ell H$, $B = D H$, and $U = H V$.

For a lifted certificate $\mathcal{L}$, `check_lifted_certificate` verifies every generator witness $(v_j, w^{(j)}) \in \mathcal{L}$ in exact `Fraction` arithmetic (separating bases and rays), checks exact $V(C) = H(C)$ equivalence whenever `caller_hrep` is supplied (so generator inclusion plus convexity of $\mathcal{L}$ covers every point and direction in `caller_hrep`), checks nonemptiness in `QF_LRA`, and verifies field closure $(\tilde{x}, w) \in \mathcal{L} \Rightarrow (F_\ell \tilde{x}, M_\ell w) \in \mathcal{L}$ and every guard $(\tilde{x}, w) \in \mathcal{L} \Rightarrow b_i \tilde{x} \ge 0$ in `QF_LRA` at both $\lambda = 1$ and $\lambda = 0$.
Both checkers evaluate every obligation even when one fails so isolated mutations display both the failed obligation and the intact ones.

## 4. Published concrete families and certificates {#families}

### 4.1 Flagship unbounded damped-rotation family and two-field extension

In homogeneous coordinates $(x, y, t, \lambda)^T$, take Review 65's damped rotation with drift and its opposite orientation:
$$
F_0 = \begin{pmatrix}
3/10 & -2/5 & 0 & 0 \\
2/5 & 3/10 & 0 & 0 \\
0 & 0 & 1 & 1 \\
0 & 0 & 0 & 1
\end{pmatrix}, \qquad
F_1 = \begin{pmatrix}
3/10 & 2/5 & 0 & 0 \\
-2/5 & 3/10 & 0 & 0 \\
0 & 0 & 1 & 1 \\
0 & 0 & 0 & 1
\end{pmatrix}.
$$
Impose the two closed guards $t - x \ge 0$ and $t + x \ge 0$, i.e., $B = \begin{pmatrix} -1 & 0 & 1 & 0 \\ 1 & 0 & 1 & 0 \end{pmatrix}$, and specify the unbounded ray family
$$
C = \{(1, 0, 2) + s(1, 0, 1) : s \ge 0\} = \{(x, y, t) : y = 0,\; t - x = 1,\; x \ge 1\},
$$
with homogeneous generators $v = (1, 0, 2, 1)^T$ and $r = (1, 0, 1, 0)^T$.
Note that the recession ray $r$ has **zero initial slack** on guard $t - x \ge 0$ ($s_0 = 0$) and positive damped-oscillating slack $s_n = 1 - (1/2)^n \cos(n\theta) \ge 1/2$ for $n \ge 1$.

The 5-row public box $H \tilde{x} \ge 0$ with slacks $(p_+, p_-, q_+, q_-, \lambda)^T = (t + x, t - x, t + y, t - y, \lambda)^T$ satisfies $H F_0 = A_0 H$, $H F_1 = A_1 H$, $B = D H$, and $U = H V$ with
$$
H = \begin{pmatrix}
1 & 0 & 1 & 0 \\
-1 & 0 & 1 & 0 \\
0 & 1 & 1 & 0 \\
0 & -1 & 1 & 0 \\
0 & 0 & 0 & 1
\end{pmatrix}, \qquad
D = \begin{pmatrix}
0 & 1 & 0 & 0 & 0 \\
1 & 0 & 0 & 0 & 0
\end{pmatrix}, \qquad
U = \begin{pmatrix}
3 & 2 \\
1 & 0 \\
2 & 1 \\
2 & 1 \\
1 & 0
\end{pmatrix},
$$
$$
A_0 = \begin{pmatrix}
9/20 & 3/20 & 0 & 2/5 & 1 \\
3/20 & 9/20 & 2/5 & 0 & 1 \\
11/20 & 3/20 & 3/10 & 0 & 1 \\
3/20 & 11/20 & 0 & 3/10 & 1 \\
0 & 0 & 0 & 0 & 1
\end{pmatrix}, \qquad
A_1 = \begin{pmatrix}
9/20 & 3/20 & 2/5 & 0 & 1 \\
3/20 & 9/20 & 0 & 2/5 & 1 \\
3/20 & 11/20 & 3/10 & 0 & 1 \\
11/20 & 3/20 & 0 & 3/10 & 1 \\
0 & 0 & 0 & 0 & 1
\end{pmatrix}.
$$
Each row of $A_0$ splits the unused $t$ weight $1 - 3/10 - 2/5 = 3/10$ equally as $\frac{3}{20}(p_+ + p_-)$, so $p'_+ = \frac{3}{10} p_+ + \frac{2}{5} q_- + \frac{3}{20}(p_+ + p_-) + \lambda = \frac{9}{20} p_+ + \frac{3}{20} p_- + \frac{2}{5} q_- + \lambda$, and analogously for the remaining rows.

On the single-field instance $(F_0, B, V)$, the scalar test `covers` returns `True`, the 5-row public box passes all `QF_LRA` and pure-`Fraction` checks, and the general Tier 2 synthesizer independently constructs a 30-auxiliary lifted cone (28 linear equalities; realization dimensions $6, 6, 5, 5$ for the four guard–generator pairs) that also passes `check_lifted_certificate`.
The two certificates represent **distinct valid typings**: `check_projection_inclusion` finds $(x, y, t, \lambda) = (1, 5/2, 2, 1)$ in the synthesized lifted cone and outside the 5-row box ($t - y = -1/2 < 0$). That point is still safe under $F_0$ because no guard constrains $y$ directly ($x' = (3 - 10)/10 = -7/10 \in [-3, 3]$).

On the two-field instance $((F_0, F_1), B, V)$, separate single-field `covers` calls return `[True, True]` (necessary, not sufficient for a common typing), and `check_public_certificate` independently verifies joint closure under both $F_0$ and $F_1$ with the same 5-row box.

### 4.2 Lineality family without vertices

Take the undamped rotation with drift $F = \operatorname{diag}(\mathrm{rot}, \mathrm{drift})$, guard $t \ge 0$ ($b = (0, 0, 1, 0)$), and caller half-space $C = \{(x, y, t) : t \ge 2\}$ with free rotating plane $(x, y) \in \mathbb{Q}^2$.
Here $C$ has no vertices; we supply base $(1, 0, 2, 1)^T$ modulo the lineality space, both signs of the two lineality basis vectors $\pm(1, 0, 0, 0)^T$ and $\pm(0, 1, 0, 0)^T$, and the recession ray $(0, 0, 1, 0)^T$.
Both the 2-row public certificate $H = \begin{pmatrix} 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix}$ ($A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $D = (1, 0)$, $U = \begin{pmatrix} 2 & 0 & 0 & 0 & 0 & 1 \\ 1 & 0 & 0 & 0 & 0 & 0 \end{pmatrix}$) and the automatically synthesized 27-auxiliary lifted cone (18 equalities; four `tier0-zero` lineality realizations, one `tier2-rational-poly` base, one `tier3-nonneg-companion` ray) pass the independent checker, and the lifted cone projects inside $t \ge 0$.

### 4.3 Late quadratic contact (`square_99`) and Review 66

For `square_99` ($F = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}$, $b = (1, 0, 0)$, $v = (99^2, 1 - 2\cdot 99, 2)^T$, slack $(n - 99)^2$), our Tier 2 synthesizer builds a 102-state nonnegative realization (99-step delay chain into the 3-state Pascal/Jordan block) whose lifted cone passes `check_lifted_certificate`.
We also cross-check the 102-row public shared-slack certificate $L_k = x + k y + \binom{k}{2} z$ ($0 \le k \le 99$) together with $y + 99 z$ and $z$, where $L_k \mapsto L_{k+1}$ ($k < 99$), $L_{99} \mapsto L_{99} + (y + 99 z)$, $(y + 99 z) \mapsto (y + 99 z) + z$, and $z \mapsto z$.
This exhibits an explicit linear-in-$N$ single-affine-update realization at $N = 99$, consistent with [Review 66](thesis-review-66.html#size) (§size and §affine), where a single affine update requires dimension $> \sqrt{N/2}$ and public facets require $\ge \lceil (N + 1) / 2 \rceil = 50$ facets.

## 5. Comparison with `thesis-review-65.py`, uncertified positives, and the increasing-margin obstruction {#ledger}

Loading `thesis-review-65.py` unchanged and executing `examples()` under a temporary wrapper around `covers` records all 16 historical calls verbatim (requiring Python assertions to be enabled).
Every one of the 9 historical positives falls inside Tiers 0–3 and passes the independent exact checker.

| Case | Source | Mode | `covers` | Classification | Constructor tier / detail | Independent check |
|---|---|---|---|---|---|---|
| `increasing_margin` | historical | affine | `False` | safe, untypable | $s_n = n + 2 - \cos(n\theta) \ge n + 1$; peripheral roots of infinite order | n/a |
| `halved_rotation` | historical | affine | `True` | certified positive | `tier2-signed-doubling(d=6)`; lifted aux 6, eqs 6 | pass |
| `caller_cancellation` | historical | affine | `True` | certified positive | `tier2-rational-poly(d=2)`; lifted aux 2, eqs 4 | pass |
| `guard_cancellation` | historical | affine | `True` | certified positive | `tier2-rational-poly(d=2)`; lifted aux 2, eqs 2 | pass |
| `unhalved_ray_failure` | historical | affine | `False` | safe, untypable | ray $(1,0,1,0)$ has $s_n = 1 - \cos(n\theta) \ge 0$; peripheral roots of infinite order | n/a |
| `negative_ray_guard_failure` | historical | affine | `False` | unsafe negative | guard 1 on ray $(-1,0,0,0) = -1$ at $n = 0$ | n/a |
| `flip_positive` | historical | cone | `True` | certified positive | `split(p=4):tier2-signed-doubling+tier3-nonneg-companion(d=32)`; lifted aux 32, eqs 27 | pass |
| `flip_negative` | historical | cone | `False` | unsafe negative | guard 0 $= -1/2$ at $n = 1$ | n/a |
| `masked_buried_poles` | historical | cone | `False` | safe, untypable | $s_n \ge 1$ for all $n$; odd residue exposes $1, e^{\pm i\theta}$ | n/a |
| `third_periodic` | historical | cone | `True` | certified positive | `tier3-nonneg-companion(d=3)`; lifted aux 3, eqs 3 | pass |
| `shift_positive` | historical | cone | `True` | certified positive | `tier1-finite-support(d=3)`; lifted aux 3, eqs 3 | pass |
| `shift_negative` | historical | cone | `False` | unsafe negative | guard 0 $= -2$ at $n = 2$ | n/a |
| `square_99_minus_1` | historical | cone | `False` | unsafe negative | guard 0 $= -1$ at $n = 99$ | n/a |
| `square_99` | historical | cone | `True` | certified positive | `tier2-rational-poly(d=102)`; lifted aux 102, eqs 3 (+ 102-row public box) | pass |
| `fibonacci` | historical | cone | `True` | certified positive | `tier3-nonneg-companion(d=2)`; lifted aux 2, eqs 2 | pass |
| `complex_repeated_transient` | historical | cone | `True` | certified positive | `tier2-signed-doubling(d=360)`; lifted aux 360, eqs 330 | pass |
| `flagship_damped_rotation_ray` | new family | affine | `True` | certified positive | 5-row public box + lifted aux 30, eqs 28 (`tier2` dims 6, 6, 5, 5) | pass |
| `two_field_damped_rotations` | new family | affine | `[True, True]` per field | certified positive (2-field) | 5-row shared-slack public box ($A_0, A_1 \ge 0$) | pass |
| `lineality_free_rotation_plane` | new family | affine | `True` | certified positive | 2-row public + lifted aux 27, eqs 18 (`tier0`, `tier2`, `tier3`) | pass |
| `split_nonneg_square_tier3b` | new family | cone | `True` | certified positive | `split(p=2):tier3-nonneg-input(d=12)`; lifted aux 12, eqs 9 | pass |
| `irrational_dominant_negative_recurrence` | scope boundary | cone | `True` | **uncertified positive** | minimal poly $X^3 - \frac{5}{2}X^2 + \frac{1}{2}$, $\rho = 1+\sqrt{2}$, negative coeff $-1/2$ | uncertified |

The `split_nonneg_square_tier3b` control takes $F = \begin{pmatrix} 2 & 1 & 1 \\ 1 & 2 & 1 \\ 1 & 1 & -1 \end{pmatrix}$, $b = e_1^T$, and $v = e_1$, whose direct minimal polynomial $(X - 1)(X^2 - 2X - 5)$ has irrational dominant root $1 + \sqrt{6}$, a negative recurrence coefficient, and a negative entry in $F$. Splitting at `period(poly) = 2` gives $F^2 = \begin{pmatrix} 6 & 5 & 2 \\ 5 & 6 & 2 \\ 2 & 2 & 3 \end{pmatrix} \ge 0$ and $F v = (2, 1, 1)^T \ge 0$, so both period-2 residues certify via Tier 3b and interleave into a 12-auxiliary lifted cone that passes `check_lifted_certificate`.

### Separating the increasing-margin obstruction from uncertified positives

Four outcomes must stay distinct:

1. **Certified positive** (13 cases above: all 9 historical positives plus the 4 new families): an explicit rational polyhedron or lifted cone passes the independent exact checker. `run_all` asserts the exact set of 9 certified historical positives and the single expected uncertified case as a regression check.
2. **Uncertified positive** (`irrational_dominant_negative_recurrence`): take the companion system of $p(X) = (X^2 - 2X - 1)(X - 1/2) = X^3 - \frac{5}{2} X^2 + \frac{1}{2}$ with $b = (1, 0, 0)$ and $v = (5, 5, 8)^T$. Its sequence is $s_n = \mathrm{Pell}_n + 4 \cdot (1/2)^n > 0$ (starting $5, 5, 8, 35/2, \dots$), where all three roots $1 + \sqrt{2}$, $1 - \sqrt{2}$, and $1/2$ are active. Because $\rho = 1 + \sqrt{2}$ is the unique dominant root and $s_n > 0$ for all $n$, `covers` returns `True` and Soittola's theorem guarantees a rational polyhedral typing exists. Our constructor reports `Uncertified` solely because $\rho \notin \mathbb{Q}$ and the reduced recurrence $s_{n+3} = \frac{5}{2} s_{n+2} - \frac{1}{2} s_n$ has a negative coefficient $-1/2$, placing it outside Tiers 0–3.
3. **Unsafe negative** (`negative_ray_guard_failure`, `flip_negative`, `shift_negative`, `square_99_minus_1`): some finite unfolding directly violates a guard ($s_{n^*} < 0$), so no safe typing of any kind exists.
4. **Safe-but-untypable negative** (`increasing_margin`, `unhalved_ray_failure`, `masked_buried_poles`): every unfolding satisfies the guards (for `increasing_margin`, $s_n = n + 2 - \cos(n\theta) \ge n + 1 \ge 1$ for all $n \ge 0$, also verified directly through $n = 50$ in the script), yet **no** rational polyhedral typing exists at all. As Review 65 §margin proves, $e^{\pm i\theta}$ share the dominant modulus $1$ with $1$ and have infinite phase order because $2 \cos\theta = 6/5 \in \mathbb{Q} \setminus \mathbb{Z}$ is not an algebraic integer; no residue split can remove them. This obstruction is a theorem about nonexistence, not an inability of a witness constructor.

## 6. Isolated perturbations and negative controls {#perturbations}

We apply 8 perturbations to the certified flagship and two-field certificates (4 on public faces, 1 on shared-slack witness algebra alone, and 3 on the Review 65 lifted certificate).
On every public-face mutation, the public `QF_LRA` checker runs without witness matrices, proving genuine mathematical implication failure.
Every mutation fails **only** on its intended obligation(s), leaves every remaining obligation passing, and returns an exact rational counterexample:

| Perturbation | Target | Exact change | Failed obligation(s) | Exact rational counterexample |
|---|---|---|---|---|
| `public_delete_t_minus_y` | public face | Drop $t - y \ge 0$ from flagship 5-row box | `field_closure[0]` | $(0, 5, 0, 1) \mapsto (-2, 3/2, 1, 1)$; row 0 ($t' + x'$) $= -1$ |
| `public_add_4t_minus_5x` | public face (ray) | Add $4t - 5x \ge 0$ (base $(1,0,2,1)$ passes; ray fails) | `caller_inclusion`, `recession_inclusion` | point $(9/2, 0, 11/2, 1)$ ($v + \frac{7}{2} r$) and ray $(1/2, 0, 1/2, 0)$ give slack $-1/2$ |
| `public_replace_guard_5t_plus_4x` | public face | Replace $t + x \ge 0$ by $5t + 4x \ge 0$ | `guard[1]` | $(-5, 0, 4, 1)$ satisfies the widened box; guard $t + x = -1$ |
| `public_two_field_asymmetric_box` | public face (2nd field) | Replace $t + x, t + y \ge 0$ by $3t + 5x, 2t + 5y \ge 0$ | `field_closure[1]` ($F_0$ closure holds) | $(5, -2, 5, 1) \xrightarrow{F_1} (7/10, -13/5, 6, 1)$; row 2 ($2t' + 5y'$) $= -1$ |
| `public_corrupt_shared_slack_A_only` | witness algebra | Add $1$ to $A_0[0, 0]$ with $H$ unchanged | `witness_identities` (all `QF_LRA` checks pass) | `H * F[0] != A[0] * H` |
| `lifted_perturb_caller_witness` | lifted witness | Subtract $1$ from coordinate 8 of base witness $w^{(0)}$ | `caller_inclusion` | generator $(1, 0, 2, 1)$ violates equality 4 and $w_8 = -1 < 0$ |
| `lifted_perturb_child_update` | lifted witness | Add $1$ to diagonal entry $M_0[8, 8]$ | `field_closure[0]` | $(1, 13/4, 9/4, 1) \mapsto (-1, 11/8, 13/4, 1)$ with base-only opening ($\tilde{x}_0 = (1, 13/4, 9/4, 1)$, $\tilde{x}_1 = 0$, active $w_8 = 1/4$, nonzero $w_{9,11,12,14,15,16,19}$); mutated $w'_8 = 3/2 \ne 5/4$ violates equality 4 |
| `lifted_drop_subspace_equalities` | lifted subspace | Drop synchronized-span equalities $N_{ij}$ (keep sum + $h \ge 0$) | `guard[0]`, `guard[1]` | $(1/2, 0, 0, 1)$ gives $t - x = -1/2$; $(-1, 0, 0, 1)$ gives $t + x = -1$ |

For `lifted_perturb_child_update`, the public point alone does not pin down the failure: $(1, 13/4, 9/4, 1)$ also admits an alternative split with $\tilde{x}_0 = (1, 13/4, 2, 1)$ and ray part $\tilde{x}_1 = (0, 0, 1/4, 0)$, which sets $w_8 = t_0 - 2\lambda_0 = 0$ and leaves the mutated entry $M_0[8, 8]$ inert.
`check_lifted_certificate` therefore records the full `parent_witness` and `child_witness` vectors (as well as `nonzero_parent_witness_coords`) on every lifted closure counterexample, and `run_perturbations` verifies in exact `Fraction` arithmetic that the reported `(point, parent_witness)` satisfies all parent equalities and nonnegativity constraints with $w_8 > 0$ while its mutated child violates the reported child equality.

In addition, `run_all` enforces four boundary controls: (i) `to_fraction`, `check_public_certificate`, and `check_lifted_certificate` all reject floating-point inputs (and `to_fraction` rejects `bool`) with `TypeError`; (ii) appending a negative guard $(-1, 0, 0)$ after the out-of-scope guard returns `None` rather than `UncertifiedPositive`, ensuring negative verdicts take precedence across all pairs and split residues; (iii) `check_lifted_certificate` rejects a mismatched `caller_hrep` (`x >= -1` with base `x = 0` and lift `x = 0`) on `caller_hv_consistent`; and (iv) flagship public and lifted certificates round-trip through JSON serialization and pass the independent checkers on the deserialized payloads.

## 7. Rerunning the checks {#rerun}

Using the JCA Python environment pinned by `jca/agent-collab/requirements.txt` (`z3-solver`, `sympy`, `mpmath`):

```sh
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-65-polyhedron.py
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-65-polyhedron.py --dump
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay-all.py \
  --only '^thesis-review-65(-polyhedron)?\.py$'
```

`--dump` emits a deterministic JSON document containing the complete serialized `problem` and `certificate` payloads for every certified public polyhedron (`public_certificates`: flagship, two-field, lineality, `square_99`) and every synthesized lifted cone (`lifted_certificates`: all 9 historical positives plus flagship, lineality, and `split_nonneg_square_tier3b`), together with the 21-case comparison ledger, uncertified positive cases, and every perturbation counterexample (including full parent and child witnesses for lifted counterexamples).

To check a saved dump without synthesizing its certificates again, write it to a file and pass that file to `--verify-dump`:

```sh
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-65-polyhedron.py --dump >review-65.json
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-65-polyhedron.py --verify-dump review-65.json
```

The second command decodes each entry of `public_certificates` and `lifted_certificates` and runs the [exact checkers](#checker) on its problem and certificate. It prints `Verified 4 public and 12 lifted certificates.` and exits 0, or lists every certificate that fails or cannot be decoded and exits 1. A duplicate JSON key is an error. The replay reads only those two sections: it does not check the comparison ledger, the uncertified positives or the perturbations.
