---
title: "Completing Reviews 63–64: Gain Classification, Neutral Saturation, and Certified Greatest-Type Tests"
date: 2026-12-14
---

Reviews 63 and 64 classify whole-family polyhedral typability and greatest-type existence for isometric recursive fields with rational scalar slack multipliers (`thesis-review-63.md`, `thesis-review-64.md`).
An earlier referee audit (`#20`, `#360`, `#700`) identified four gaps in those notes:

1. Review 63's gain table leaves two transitions unstated: exhaustiveness beyond $r_e \ge 1$ (including the transition from $t = 0$ to finite orbit in the mixed-sign expanding regime) and positive-word reachability of every group element after contracting powers or resets.
2. Review 64's greatest-type criterion is a compressed sketch, and the transport of greatestness through Review 63's admissible subspace and neutral saturation needs both directions spelled out.
3. Review 64's 45-system replay tests 16 layers of unfolding and cannot confirm a negative answer; unresolved finite searches need an explicit `undecided` verdict unless backed by an independent obstruction that survives every finite bound.
4. The companion notes should state which steps use exact rational arithmetic, which invoke external mathematical lemmas, and where the existing Lean lemmas stop.

This companion note closes those gaps as one theorem about **greatest closed rational polyhedral typings**, followed by a separate corollary on raw guard unfolding.
The historical files `thesis-review-62.*`, `thesis-review-63.*`, and `thesis-review-64.*` remain untouched.
Every exact identity, certificate, gain-regime check, and negative control below is verified independently in [`thesis-review-63-64-completion.py`](thesis-review-63-64-completion.py).

## 1. Setup, notation, and observable-quotient transfer {#setup}

Fix a nonempty finite set of required fields $E$ and a nonempty finite set of guards $I$ on public rational indices $(p, t) \in \mathbb{Q}^d \times \mathbb{Q}$.
Each field $e \in E$ acts by $(p, t) \mapsto (O_e p, r_e t)$, where every $O_e \in \mathbb{Q}^{d \times d}$ preserves a common symmetric positive-definite rational form $Q$ ($O_e^T Q O_e = Q$) and $r_e \in \mathbb{Q}$ is an arbitrary rational scalar (positive, zero, or negative).
Each guard $i \in I$ has the form $a_i \cdot p \le c_i + t$ with $a_i \in \mathbb{Q}^d$ and $c_i \in \mathbb{Q}$ (any strictly positive slack coefficient is normalized to $1$).

A **polyhedral typing** is a closed rational polyhedron $T \subseteq \mathbb{R}^d \times \mathbb{R}$ satisfying all written guards ($a_i \cdot p \le c_i + t$ for every $(p, t) \in T$ and $i \in I$) and closed under every field ($(O_e p, r_e t) \in T$ for every $(p, t) \in T$ and $e \in E$).
We order typings by inclusion of public domains.
Finite unions of closed rational polyhedra and finitely many private rational linear indices yield the same greatest-typing question: projecting out private indices preserves rational polyhedrality, and taking the closed convex hull of finitely many nonempty closed rational polyhedra is the $\lambda = 1$ section of the sum of their homogenized rational cones, which remains a closed rational polyhedron satisfying the closed convex guards and preserved by the continuous linear fields (`thesis-review-62.md#criterion`).
The empty domain $\emptyset$ is a closed rational polyhedron and serves as the greatest typing when no caller is typable.

To avoid symbol collisions across Reviews 63 and 64, we keep the following names distinct throughout:

| Symbol | Meaning |
|---|---|
| $B \in \mathbb{Q}^{k \times d}$ | Row basis of $\operatorname{span}\{a_i O_w : i \in I, w \in E^*\}$; observable coordinates $y = B p \in \mathbb{Q}^k$ ($k \ge 0$). |
| $M_e, P$ | Induced observable field matrices ($B O_e = M_e B$) and primal invariant metric $P = (B Q^{-1} B^T)^{-1}$. |
| $L_H, L$ | Finite-orbit subspaces under the neutral group $H = \langle M_e : r_e = 1 \rangle$ and under the full group $\langle M_e : e \in E \rangle$. |
| $U$ | Largest subspace of $L_H$ invariant under all $M_e$ ($U = \bigcap_{w \in E^*} M_w^{-1}(L_H)$). |
| $H_{\mathrm{fin}}, J_{\mathrm{full}}$ | Finite matrix groups $H|_U \le \mathrm{GL}(U)$ and $\langle M_e|_L : e \in E \rangle \le \mathrm{GL}(L)$. |
| $C_F, J_{\mathrm{lin}}, W$ | Fixed-projection cone $\operatorname{cone}\{f_a\}$, its lineality $J_{\mathrm{lin}} = C_F \cap (-C_F)$, and $W = \operatorname{span}\{D_w a : f_a \in J_{\mathrm{lin}}\}$. |
| $S_{\mathrm{safe}}, \mathcal{T}_{\mathrm{pt}}, T^*$ | Semantic safe domain, union of individually polyhedrally typable callers, and greatest closed rational polyhedral typing. |
| $\mathcal{R}_N$ | $N$-layer raw guard unfolding without $t \ge 0$ (depths $0, \dots, N - 1$ for $N \ge 1$). |
| $V_{p^*}$ | Observable cyclic span $\operatorname{span}\{M_w (B p^*) : w \in E^*\}$ of an obstruction point $p^*$. |

Because $O_e$ preserves $Q \succ 0$, the dual metric $D_Q = B Q^{-1} B^T$ is symmetric positive-definite and satisfies $M_e D_Q M_e^T = B O_e Q^{-1} O_e^T B^T = D_Q$.
Its inverse $P = D_Q^{-1}$ is therefore symmetric positive-definite and preserved by every $M_e$ ($M_e^T P M_e = P$).
In particular, every $M_e$ is invertible on $\mathbb{Q}^k$ even when $r_e = 0$ makes $(p, t) \mapsto (O_e p, 0)$ singular.
When $k = 0$ (all $a_i = 0$), the observable coordinates vanish, every guard is $0 \le c_i + t$, and every subspace/group on $\mathbb{Q}^0$ is trivial.

**Lemma 1 (Observable-quotient transfer).**
Let $\Pi(p, t) = (B p, t)$.
The original system on $\mathbb{Q}^d \times \mathbb{Q}$ admits a greatest closed rational polyhedral typing if and only if the induced observable system on $\mathbb{Q}^k \times \mathbb{Q}$ does; when they exist, they satisfy $T^*_{\mathrm{orig}} = \Pi^{-1}(T^*_{\mathrm{obs}})$ and $T^*_{\mathrm{obs}} = \Pi(T^*_{\mathrm{orig}})$.

*Proof.*
Write each guard as $b_i (B p) \le c_i + t$.
For any typing $T$ of the original system, $\Pi(T)$ is a closed rational polyhedron (Fourier–Motzkin projection of a rational polyhedron), satisfies every guard $b_i y \le c_i + t$, and is preserved by $(M_e, r_e)$ because $B O_e = M_e B$.
Conversely, for any typing $T'$ of the observable system, $\Pi^{-1}(T')$ is a closed rational polyhedron satisfying the original guards and preserved by $(O_e, r_e)$, with $\Pi(\Pi^{-1}(T')) = T'$ because $B$ has full row rank.
Moreover, every original typing $T$ satisfies $T \subseteq \Pi^{-1}(\Pi(T))$.

If $T^*_{\mathrm{obs}}$ is greatest on $\mathbb{Q}^k \times \mathbb{Q}$, then $\Pi^{-1}(T^*_{\mathrm{obs}})$ is an original typing, and every original typing $T$ satisfies $\Pi(T) \subseteq T^*_{\mathrm{obs}}$, hence $T \subseteq \Pi^{-1}(\Pi(T)) \subseteq \Pi^{-1}(T^*_{\mathrm{obs}})$.
Conversely, if $T^*_{\mathrm{orig}}$ is greatest on $\mathbb{Q}^d \times \mathbb{Q}$, then $\Pi(T^*_{\mathrm{orig}})$ is an observable typing; for any observable typing $T'$, $\Pi^{-1}(T') \subseteq T^*_{\mathrm{orig}}$ implies $T' = \Pi(\Pi^{-1}(T')) \subseteq \Pi(T^*_{\mathrm{orig}})$, and $\Pi^{-1}(\Pi(T^*_{\mathrm{orig}})) \subseteq T^*_{\mathrm{orig}}$ forces $T^*_{\mathrm{orig}} = \Pi^{-1}(\Pi(T^*_{\mathrm{orig}}))$. $\square$

We therefore work in observable coordinates $(y, t) \in \mathbb{Q}^k \times \mathbb{Q}$ unless stated otherwise.
For any nonempty closed rational polyhedron $T$, its closed homogenization is the rational polyhedral cone $K_T = \overline{\operatorname{cone}}(T \times \{1\}) \subseteq \mathbb{R}^k \times \mathbb{R} \times \mathbb{R}_{\ge 0}$, whose $\lambda = 1$ section is $T$ and whose $\lambda = 0$ section is the recession cone $\operatorname{rec}(T)$.
Inductiveness of $T$ implies that $(y, t, \lambda) \mapsto (M_e y, r_e t, \lambda)$ preserves $K_T$ and that every $(y, t, \lambda) \in K_T$ satisfies the homogeneous guards $b_i y \le c_i \lambda + t$.

## 2. Bounded-Slice Lemma and Review 63's six gain regimes {#gains}

A single geometric lemma drives the finite-orbit restriction in neutral fields, zero-slack slices, and non-expanding slabs.

**Lemma 2 (Bounded-Slice Lemma).**
Let $K \subseteq \mathbb{R}^k \times \mathbb{R} \times \mathbb{R}_{\ge 0}$ be a closed polyhedral cone satisfying $b_i y \le c_i \lambda + t$ for all $i \in I$ and preserved by $(M_e, r_e, 1)$ for all $e \in E$.
Let $E_0 \subseteq E$ be a nonempty subset, let $H_0 = \langle M_e : e \in E_0 \rangle \le O(P)$, and let $[a, b] \subset \mathbb{R}$ be a nonempty bounded interval preserved by $t \mapsto r_e t$ for every $e \in E_0$.
Then for every $(y_0, t_0, \lambda_0) \in K$ with $t_0 \in [a, b]$, the $H_0$-orbit of $y_0$ is finite.

*Proof.*
If $k = 0$, the claim is trivial.
Assume $k \ge 1$.
Intersect $K$ with the closed slab $\{\lambda = \lambda_0,\ a \le t \le b\}$ to obtain a closed polyhedron $K_{a,b}$ containing $(y_0, t_0, \lambda_0)$ and preserved by every $e \in E_0$.
Let $P_y = \{y \in \mathbb{R}^k : \exists t \in [a, b],\ (y, t, \lambda_0) \in K_{a,b}\}$ be its projection onto $y$.
By Fourier–Motzkin elimination, $P_y$ is a closed polyhedron, and $M_e(P_y) \subseteq P_y$ for every $e \in E_0$ because $t \in [a, b]$ implies $r_e t \in [a, b]$.

Let $G_0 = \overline{\{M_w : w \in E_0^*\}} \subseteq O(P)$ be the closure of the semigroup generated by $\{M_e : e \in E_0\}$.
Because $O(P)$ is a compact metric group, every positive power sequence $\{M_e^m\}_{m \ge 1}$ has a convergent subsequence $M_e^{m_j}$ with $m_{j+1} - m_j \ge 2$, whence $M_e^{m_{j+1} - m_j - 1} \to M_e^{-1} \in G_0$.
Thus $G_0$ is a compact subgroup of $O(P)$ containing $H_0$, and since $P_y$ is closed, $g(P_y) = P_y$ for every $g \in G_0$.

Decompose $\mathbb{R}^k = F_0 \oplus_P F_0^\perp$, where $F_0 = \{v : \forall g \in G_0,\ g v = v\}$.
Fix $f_0 = \operatorname{proj}_{F_0}(y_0)$ and form the closed polyhedral slice $S = \{y \in P_y : \operatorname{proj}_{F_0}(y) = f_0\}$, which contains $y_0$ and satisfies $g(S) = S$ for all $g \in G_0$.
By observability, finitely many descendant row vectors $u_1 = b_{i_1} M_{w_1}, \dots, u_m = b_{i_m} M_{w_m}$ ($w_j \in E^*$, possibly using fields outside $E_0$) span $(\mathbb{R}^k)^*$.
For any $y \in S$ (witnessed by $t \in [a, b]$ with $(y, t, \lambda_0) \in K_{a,b}$), any $g \in G_0$, and each $j \in \{1, \dots, m\}$, applying a word approximating $g$ (staying in $K_{a,b}$) followed by $w_j$ yields
$$
u_j (g y) \le c_{i_j} \lambda_0 + \max(r_{w_j} a,\ r_{w_j} b) =: \beta_j.
$$
Identify each row $u_j$ with a vector $\hat{u}_j = P^{-1} u_j^T \in \mathbb{R}^k$ so $u_j (g y) = \langle g^{-1} \hat{u}_j, y \rangle_P$.
Write $\hat{u}_j = \hat{u}_{j,F} + \hat{u}_{j,\perp} \in F_0 \oplus_P F_0^\perp$.
Then for every $y = f_0 + z \in S$ ($z \in F_0^\perp$) and every $g \in G_0$,
$$
\langle g^{-1} \hat{u}_{j,\perp}, z \rangle_P \le \beta_j - \langle \hat{u}_{j,F}, f_0 \rangle_P =: \gamma_j.
$$
By normalized Haar integration over the compact group $G_0$ (detailed in Lemma 6 below), $\int_{G_0} g^{-1} \hat{u}_{j,\perp}\,d\mu(g) = 0$ lies in the relative interior of $\operatorname{conv}(G_0 \cdot \hat{u}_{j,\perp})$.
Since $\hat{u}_{1,\perp}, \dots, \hat{u}_{m,\perp}$ span $F_0^\perp$, the convex hull of $\bigcup_{j=1}^m G_0 \cdot \hat{u}_{j,\perp}$ contains a $P$-ball of some radius $\rho > 0$ about $0$ in $F_0^\perp$.
Every $z$ with $f_0 + z \in S$ therefore satisfies $\rho \|z\|_P \le \max_j \gamma_j$, so $S$ is a nonempty bounded polyhedron.

Because every $g \in G_0$ is an invertible affine map with $g(S) = S$, $G_0$ permutes the finitely many vertices of $S$.
A map on the vertices determines its action on their convex hull $S$, so the orbit $G_0 \cdot y_0$—and hence $H_0 \cdot y_0$—is finite. $\square$

### Complete six-regime partition (Missing Transition 1)

Every nonempty finite tuple of rational gains $\{r_e\}_{e \in E} \subset \mathbb{Q}$ falls into **exactly one** of the following six regimes (cross-checked over all 399 length 1–3 tuples from $\{-2, -1, -1/2, 0, 1/2, 1, 2\}$ against `thesis-review-63.py:decide` in `thesis-review-63-64-completion.py`):

| Regime | Defining condition on $\{r_e\}_{e \in E}$ | Forced subspace & slack | Greatest polyhedral typing |
|---|---|---|---|
| 1. Strictly expanding | $\min_e r_e > 1$ | $t \ge 0$ | Criterion of Theorem 3 (§4) |
| 2. All neutral | $\min_e r_e = \max_e r_e = 1$ | $y \in L_H$, any $t \in \mathbb{R}$ | $\{y \in L_H : \forall i, h \in H_{\mathrm{fin}},\, b_i h y \le c_i \lambda + t\}$ |
| 3. Mixed neutral + expanding | $\min_e r_e = 1 < \max_e r_e$ | $y \in U$, $t \ge 0$ | Reduced Regime 1 on $U$ (Theorem 2, §3) |
| 4. Mixed-sign expanding | $\min_e r_e < 0$ and $\max_e |r_e| > 1$ | $y \in L$, $t = 0$ | $\{y \in L,\, t = 0 : \forall i, g \in J_{\mathrm{full}},\, b_i g y \le c_i \lambda\}$ |
| 5. Nonnegative expanding + sub-unit | $0 \le \min_e r_e < 1 < \max_e r_e$ | $y \in L$, $t \ge 0$ | $\{y \in L,\, t \ge 0 : \forall i, g \in J_{\mathrm{full}},\, b_i g y \le c_i \lambda\}$ |
| 6. All non-expanding with a gain $< 1$ | $\min_e r_e < 1$ and $\max_e |r_e| \le 1$ | $y \in L$, any $t \in \mathbb{R}$ | Signed-maxima rows on $L$ (+ zero-slope rows if $\min_e |r_e| < 1$) |

To see that the six conditions are mutually exclusive and exhaustive:

- If $\min_e r_e > 1$, Regime 1 holds.
- If $\min_e r_e = 1$, then $\max_e r_e \ge 1$, giving Regime 2 ($\max_e r_e = 1$) or Regime 3 ($\max_e r_e > 1$).
- If $\min_e r_e < 1$, split by $\max_e |r_e|$: if $\max_e |r_e| \le 1$, Regime 6 holds; if $\max_e |r_e| > 1$, split by $\min_e r_e < 0$ (Regime 4) vs. $\min_e r_e \ge 0$ (Regime 5, where $0 \le \min_e r_e < 1$ and $\max_e |r_e| = \max_e r_e > 1$).

Let us verify the necessity of the subspace and slack constraints in Regimes 2–6 for any point or recession ray $(y_0, t_0, \lambda_0) \in K_T$ of a closed rational polyhedral typing $T$:

- **Regimes 2 and 3 ($\min_e r_e = 1$):** Set $E_0 = \{e : r_e = 1\}$.
  In Regime 2, every word keeps slack at $t_0$; applying Lemma 2 on $[t_0, t_0]$ forces $y_0 \in L_H$, and $t_0$ may have either sign.
  In Regime 3, for each word $w \in E^*$, the descendant $(M_w y_0, r_w t_0, \lambda_0)$ lies in $K_T$ with slack $r_w t_0$.
  Applying Lemma 2 separately at the singleton interval $[r_w t_0, r_w t_0]$ (preserved by every neutral field $e \in E_0$, since $1 \cdot r_w t_0 = r_w t_0$) gives $M_w y_0 \in L_H$ for every $w \in E^*$, and hence $y_0 \in U = \bigcap_{w \in E^*} M_w^{-1}(L_H)$; moreover, repeating an expanding field $r_e > 1$ rules out $t_0 < 0$ because $|b_i M_e^m y_0| \le \|b_i\|_{P^{-1}} \|y_0\|_P$ stays constant while $r_e^m t_0 \to -\infty$ violates any guard $i \in I$ ($I \ne \emptyset$).
- **Regime 4 ($\min_e r_e < 0$ and $\max_e |r_e| > 1$):** First prove $t_0 = 0$:
  - *Subcase 4a ($\exists e, r_e < -1$):* if $t_0 < 0$, even powers $r_e^{2m} t_0 \to -\infty$; if $t_0 > 0$, odd powers $r_e^{2m+1} t_0 \to -\infty$.
  - *Subcase 4b ($\forall e, r_e \ge -1$, so $\exists e_1, r_{e_1} > 1$ and $\exists e_2, -1 \le r_{e_2} < 0$, including negative contractions):* if $t_0 < 0$, repeat $e_1$ so $r_{e_1}^m t_0 \to -\infty$; if $t_0 > 0$, apply $e_2$ once to obtain $r_{e_2} t_0 < 0$ and then repeat $e_1$ so $r_{e_1}^m r_{e_2} t_0 \to -\infty$.
  In every subcase $\|M_w y_0\|_P = \|y_0\|_P$ stays bounded, contradicting $I \ne \emptyset$ whenever $t_0 \ne 0$.
  Hence $t_0 = 0$ on all of $K_T$.
  **Missing transition from $t = 0$ to $y \in L$:** Because $r_e \cdot 0 = 0$ for every $e \in E$ (regardless of sign or zero gain) and every $M_e \in O(P)$ is invertible, apply Lemma 2 with $E_0 = E$ and $[a, b] = [0, 0]$ to obtain $y_0 \in L$.
- **Regime 5 ($0 \le \min_e r_e < 1 < \max_e r_e$):** Repeating an expanding field $r_{e_1} > 1$ forces $t_0 \ge 0$.
  Pick $e_2$ with $0 \le r_{e_2} < 1$.
  By compactness of $O(P)$, there is a strictly increasing sequence $k_j \ge 1$ with $M_{e_2}^{k_j} \to I$.
  Meanwhile $r_{e_2}^{k_j} t_0 \to 0$ (identically $0$ for every $k_j \ge 1$ when $r_{e_2} = 0$, showing why a reset still recovers the exact measured point $y_0$ at zero slack).
  Since $K_T$ is closed and $e_2$-invariant, $(y_0, 0, \lambda_0) = \lim_j (M_{e_2}^{k_j} y_0, r_{e_2}^{k_j} t_0, \lambda_0) \in K_T$.
  Applying Lemma 2 with $E_0 = E$ and $[a, b] = [0, 0]$ now forces $y_0 \in L$.
- **Regime 6 ($\min_e r_e < 1$ and $\max_e |r_e| \le 1$):** Every field $e \in E$ satisfies $|r_e| \le 1$ (including contractions and resets $r_e = 0$), so $t \mapsto r_e t$ preserves the bounded symmetric strip $[-|t_0|, |t_0|]$.
  **One** application of Lemma 2 to the closed cone $K_T$ with $E_0 = E$ and $[a, b] = [-|t_0|, |t_0|]$ forces $y_0 \in L$ across all of Regime 6—requiring no case split on $\min_e |r_e| < 1$ and no separate zero-slack limit $(y_0, 0, \lambda_0) \in K_T$ (unlike Regime 5).
  (Closedness of the polyhedron $T$, and hence of $K_T$, is still used inside Lemma 2; taking the closure of an arbitrary safe inductive cone would likewise preserve the closed guard half-spaces and continuous linear field invariance.)

### Positive-word reachability and inductiveness (Missing Transition 2)

**Lemma 3 (Positive-word reachability in finite groups).**
On $L$, the matrices $\{M_e|_L : e \in E\}$ generate a finite subgroup $J_{\mathrm{full}} \le \mathrm{GL}(L)$.
Every element $g \in J_{\mathrm{full}}$ is realized by a positive word $w_g \in E^*$ ($M_{w_g}|_L = g$).
Moreover, if some $e_0 \in E$ has $|r_{e_0}| < 1$, then for every $g \in J_{\mathrm{full}}$:

1. if $r_{e_0} = 0$ (reset), there is a positive word $w$ ending in $e_0$ (applied first) with $M_w|_L = g$ and slack product $0$;
2. if $0 < |r_{e_0}| < 1$ (strict contraction), there are positive words $w_k$ ($k \ge 1$) with $M_{w_k}|_L = g$ and slack product tending to $0$ as $k \to \infty$.

*Proof.*
Every basis vector of $L$ has a finite orbit under $\{M_e\}$, and a linear map on $L$ is determined by its values on a basis, so the semigroup $S_L$ generated by $\{M_e|_L\}$ is finite.
Every $M_e|_L$ is invertible, so its powers in the finite set $S_L$ repeat; thus $(M_e|_L)^{m_e} = I$ for some integer $m_e = \operatorname{ord}(M_e|_L) \ge 1$, giving $(M_e|_L)^{-1} = (M_e|_L)^{m_e - 1} \in S_L$.
Hence $S_L = J_{\mathrm{full}}$, so every $g \in J_{\mathrm{full}}$ is realized by a positive word $w_g \in E^*$.

Now let $|r_{e_0}| < 1$ and $m_0 = \operatorname{ord}(M_{e_0}|_L) \ge 1$.

1. If $r_{e_0} = 0$: choose a positive word $u$ with $M_u|_L = g (M_{e_0}|_L)^{m_0 - 1}$. Applying $e_0$ first and then $u$ gives measured action $M_u M_{e_0}|_L = g$ and slack product $r_u \cdot 0 = 0$.
2. If $0 < |r_{e_0}| < 1$: choose a positive word $w_g$ with $M_{w_g}|_L = g$. For every $k \ge 1$, applying $e_0$ a total of $k m_0$ times and then $w_g$ gives measured action $M_{w_g} (M_{e_0}|_L)^{k m_0} = g$ and slack product $r_{w_g} r_{e_0}^{k m_0} \to 0$ as $k \to \infty$. $\square$

**Theorem 1 (Necessity and inductiveness of the finite-domain regimes).**
In Regimes 2, 4, 5, and 6, the polyhedron defined by the table above is the greatest closed rational polyhedral typing (possibly $\emptyset$).

*Proof.*
*Necessity:*

- In Regime 2, every $h \in H_{\mathrm{fin}}$ is a positive word by Lemma 3 (applied to $L_H$), forcing $b_i h y \le c_i \lambda + t$.
- In Regimes 4 and 5, $(y, 0, \lambda) \in K_T$ and every $g \in J_{\mathrm{full}}$ is a positive word $w_g$, so $(g y, 0, \lambda) \in K_T$, forcing $b_i g y \le c_i \lambda$ (plus $t = 0$ in Regime 4 and $t \ge 0$ in Regime 5).
- In Regime 6, consider the finite directed graph on $J_{\mathrm{full}} \times \{+1, -1\}$ rooted at $(I, +1)$ with edges $(g, s) \xrightarrow{e} (M_e|_L g,\, s \operatorname{sgn}(r_e))$ for every $e$ with $r_e \ne 0$, carrying multiplicative cost $1/|r_e| \ge 1$.
  Every nonzero-gain word $w$ defines a walk to $(M_w|_L, \operatorname{sgn}(r_w))$ of product $|r_w| \le 1$.
  Deleting any directed cycle removes a factor in $(0, 1]$ and weakly increases the product, so for every reachable pair $(g, s)$, a simple path attains the maximum magnitude $q_{\max}(g, s) \in (0, 1]$ (found exactly by Dijkstra's algorithm on costs $1/|r_e| \ge 1$).
  Thus $b_i g y \le c_i \lambda + s q_{\max}(g, s) t$ is an actual word guard.
  Whenever $\min_e |r_e| < 1$, Lemma 3 yields for every $g \in J_{\mathrm{full}}$ either an actual word with product $0$ (reset) or words with products tending to $0$ (strict contraction); taking the scalar limit of $b_i g y \le c_i \lambda + r_{w_k} t$ forces $b_i g y \le c_i \lambda$ (without even needing closedness of $K_T$).

*Sufficiency (inductiveness and guard satisfaction):*
In each of Regimes 2, 4, 5, and 6, the finite-orbit subspaces $L$ and $L_H$ are computed by rational defining equations from an odd-prime residue-graph BFS whose completeness rests on Minkowski's torsion-free odd-prime congruence-kernel lemma (`thesis-review-62.md#finite`, lines 66–74).
The domain $D^*$ is a finite intersection of those rational equations and the finitely many inequalities above on the $M_e$-invariant subspace $L$ (or $L_H$), hence a closed rational polyhedron.

- Written guards hold because $(I, +1)$ is the empty-word root (giving $b_i y \le c_i \lambda + t$ directly in Regimes 2 and 6; in Regimes 4 and 5, $t \ge 0$ and $b_i y \le c_i \lambda$ imply $b_i y \le c_i \lambda + t$).
  In particular, when **all** $r_e = 0$ (all-reset subcase of Regime 6), the nonzero-edge graph has no edges, so its root $(I, +1)$ still retains the empty-word guard $b_i y \le c_i \lambda + t$ alongside the zero-slope rows $b_i g y \le c_i \lambda$—which is essential to reject unsafe negative-slack callers at depth 0.
- For one-step inductiveness under field $e$: $M_e$ preserves $L$ (and $L_H$).
  - Regimes 2, 4, 5: $h M_e \in H_{\mathrm{fin}}$ (or $g M_e \in J_{\mathrm{full}}$), $t = 0 \implies r_e t = 0$, and $t \ge 0, r_e \ge 0 \implies r_e t \ge 0$, so every defining row at $(M_e y, r_e t, \lambda)$ is already a defining row at $(y, t, \lambda)$.
  - Regime 6: for any zero-slope row $(g, 0)$, $g M_e \in J_{\mathrm{full}}$ is already a zero-slope row.
    For any reachable $(g, s)$ with bound $q = q_{\max}(g, s)$: if $r_e = 0$, then $\min |r| = 0 < 1$, so the zero-slope row for $g M_e$ is present and gives $b_i g (M_e y) \le c_i \lambda + 0$.
    If $r_e \ne 0$, concatenating $e$ before a realizing word for $(g, s)$ shows $(g M_e, s \operatorname{sgn}(r_e))$ is reachable with $0 < q |r_e| \le q_{\max}(g M_e, s \operatorname{sgn}(r_e))$.
    When $\min |r| < 1$, the slope $s \operatorname{sgn}(r_e) q |r_e|$ lies between $0$ and $s \operatorname{sgn}(r_e) q_{\max}$, so `NeutralFields.slope_interval` (`thesis-review-63.lean`) proves the inequality for both signs of $t$.
    When all $|r_e| = 1$, $q |r_e| = 1 = q_{\max}$, so the exact row is already present.

  Hence $D^*$ is inductive (and when $D^* \cap \{\lambda = 1\} = \emptyset$, no caller has a polyhedral typing and $\emptyset$ is greatest). $\square$

## 3. Admissible subspace and neutral saturation into Review 64 {#neutral}

Now consider Regime 3 ($\min_e r_e = 1 < \max_e r_e$), with nonempty neutral set $E_{=1} = \{e : r_e = 1\}$ and nonempty expanding set $E_{>1} = \{e : r_e > 1\}$.

First, why does closing the defining row equations of $L_H$ under right multiplication by every $M_e$ compute $U = \bigcap_{w \in E^*} M_w^{-1}(L_H)$?
By Review 62's odd-prime residue-graph construction (`thesis-review-62.md#finite`, lines 66–74, using Minkowski's torsion-free congruence-kernel lemma), $L_H = \{y \in \mathbb{Q}^k : R y = 0\}$ for a computable rational row basis $R$.
Then $y \in U \iff \forall w \in E^*,\, R M_w y = 0$.
Closing the row span of $R$ under $v \mapsto v M_e$ (equivalently $v^T \mapsto M_e^T v^T$) terminates after at most $k$ independent rows because dimension is finite, and its common kernel is precisely $U$.
Restricting to $L_H$ alone is unsound: in `thesis-review-63.py:neutral_examples`, a neutral $(3/5, 4/5)$ rotation on $(x, y)$ fixing $z$ paired with an expanding swap $x \leftrightarrow z$ ($r = 2$) and guard $x \le 1 + t$ has $(0, 0, 1) \in L_H$, yet one expanding step sends $(0, 0, 1, 20) \mapsto (1, 0, 0, 40) \notin L_H$, so $U = \{0\}$.

On $U$, the neutral group $H_{\mathrm{fin}} = H|_U$ is finite (Lemma 3 on $L_H$ restricted to $U$).
Define the **reduced strictly expanding system** on $U \times \mathbb{Q}$ with metric $P|_U$, saturated guards $I_{\mathrm{red}} = \{(b_i h|_U, c_i) : i \in I, h \in H_{\mathrm{fin}}\}$, and macro-fields $E_{\mathrm{red}} = \{(M_e h|_U, r_e) : e \in E_{>1}, h \in H_{\mathrm{fin}}\}$.
Every original word $w \in E^*$ factors uniquely into neutral blocks separated by expanding letters,
$$
w = h_m e_m h_{m-1} \cdots e_1 h_0 \qquad (h_j \in H_{\mathrm{fin}},\ e_j \in E_{>1}),
$$
including the final neutral block $h_m$ after the last expanding step.
Applying $w$ to $(y, t)$ gives guard $b_i (h_m (M_{e_m} h_{m-1}) \cdots (M_{e_1} h_0) y) \le c_i + (r_{e_m} \cdots r_{e_1}) t$, which is literally a guard of $I_{\mathrm{red}}$ (namely $b_i h_m$) applied after a word of macro-fields in $E_{\mathrm{red}}$.
Omitting the final neutral suffix $h_m$ misses failures: for `flip` ($r = 1$) and $(3/5, 4/5)$ rotation ($r = 2$) with $x \le 1 + t$, the caller $(-2, 3, 1)$ passes both depth-0 neutral guards ($-2 \le 2, 2 \le 2$) and passes one turn ($-18/5 \le 3$), yet fails the neutral suffix after the turn ($18/5 > 3$).

**Theorem 2 (Neutral-saturation transfer of greatest-type existence).**
Let $\mathcal{P}_{\mathrm{orig}}$ be the set of closed rational polyhedral typings of a Regime 3 system on $\mathbb{Q}^k \times \mathbb{Q}$, and let $\mathcal{P}_{\mathrm{red}}$ be the set of closed rational polyhedral typings of the reduced strictly expanding system on $U \times \mathbb{Q}$.
Then:

1. $\mathcal{P}_{\mathrm{orig}} \subseteq \mathcal{P}_{\mathrm{red}}$.
2. For every $P \in \mathcal{P}_{\mathrm{red}}$, the neutral saturation $S(P) := \overline{\operatorname{conv}}\big(\bigcup_{h \in H_{\mathrm{fin}}} h \cdot P\big)$ (with $h \cdot (y, t) = (h y, t)$) belongs to $\mathcal{P}_{\mathrm{orig}}$ and satisfies $P \subseteq S(P)$.
3. $\mathcal{P}_{\mathrm{orig}}$ has a greatest element if and only if $\mathcal{P}_{\mathrm{red}}$ does; when it exists, the greatest elements coincide ($T^*_{\mathrm{orig}} = T^*_{\mathrm{red}} = S(T^*_{\mathrm{red}})$), and by Lemma 1 this holds if and only if the observable quotient of the reduced system on $U$ has a greatest typing.

*Proof.*

1. Take $T \in \mathcal{P}_{\mathrm{orig}}$.
   By Section 2, $T \subseteq U \times \mathbb{Q}$.
   Every $h \in H_{\mathrm{fin}}$ is a positive word in $E_{=1}$ (Lemma 3), so for every $(y, t) \in T$ we have $(h y, t) \in T$, whence $b_i h y \le c_i + t$ and $(M_e h y, r_e t) \in T$ for all $e \in E_{>1}$.
   Thus $T \in \mathcal{P}_{\mathrm{red}}$.
2. If $P = \emptyset$, then $S(\emptyset) = \emptyset \in \mathcal{P}_{\mathrm{orig}}$.
   Assume $P \ne \emptyset$ and let $K_P \subseteq U \times \mathbb{R} \times \mathbb{R}_{\ge 0}$ be its closed homogenized rational polyhedral cone.
   Then $K_S := \sum_{h \in H_{\mathrm{fin}}} h \cdot K_P$ is a finite sum of finitely generated rational cones, hence itself a finitely generated (therefore closed) rational polyhedral cone.
   Its $\lambda = 1$ section is $S(P) = \overline{\operatorname{conv}}(\bigcup_{h \in H_{\mathrm{fin}}} h \cdot P)$, so $S(P)$ is a closed rational polyhedron containing $P = I \cdot P$ (even when $U = \{0\}$, where $H_{\mathrm{fin}} = \{I\}$ and $S(P) = P$).
   Each original guard half-space $H_i = \{(y, t) : b_i y \le c_i + t\}$ is closed and convex and contains every $h \cdot P$ (by the saturated guards of $I_{\mathrm{red}}$), so $S(P) \subseteq H_i$.
   Each neutral map $n \in E_{=1}$ is continuous and linear and permutes $\{h \cdot P : h \in H_{\mathrm{fin}}\}$, so $n(S(P)) \subseteq S(P)$.
   Each expanding map $e \in E_{>1}$ is continuous and linear and sends every $h \cdot P$ into $P \subseteq S(P)$ (by the macro-fields $E_{\mathrm{red}}$), so $e(S(P)) \subseteq \overline{\operatorname{conv}}(P) = P \subseteq S(P)$.
   Hence $S(P) \in \mathcal{P}_{\mathrm{orig}}$.
3. If $P^*$ is greatest in $\mathcal{P}_{\mathrm{red}}$, then $S(P^*) \in \mathcal{P}_{\mathrm{orig}} \subseteq \mathcal{P}_{\mathrm{red}}$, so $P^* \subseteq S(P^*) \subseteq P^*$, giving $P^* = S(P^*) \in \mathcal{P}_{\mathrm{orig}}$; for any $T \in \mathcal{P}_{\mathrm{orig}} \subseteq \mathcal{P}_{\mathrm{red}}$, $T \subseteq P^*$, so $P^*$ is greatest in $\mathcal{P}_{\mathrm{orig}}$.
   Conversely, if $T^*$ is greatest in $\mathcal{P}_{\mathrm{orig}}$, then $T^* \in \mathcal{P}_{\mathrm{red}}$ and every $P \in \mathcal{P}_{\mathrm{red}}$ satisfies $P \subseteq S(P) \subseteq T^*$, so $T^*$ is greatest in $\mathcal{P}_{\mathrm{red}}$.
   Applying Lemma 1 to the observable projection of the reduced system on $U$ completes the proof. $\square$

Neutral saturation can flip greatest-type existence from false to true even when $U = \mathbb{Q}^k$ and $H_{\mathrm{fin}}$ is finite.
Take the block $(3/5, 4/5)$ rotation on $(x, y)$ fixing $z$ with gain $2$ and guard $x + z \le t$: alone, it has no greatest polyhedral typing.
Adjoining the order-2 neutral reflection $(x, y, z, t) \mapsto (x, y, -z, t)$ ($r = 1$) keeps $U = \mathbb{Q}^3$, saturates the guard to $\{x + z \le t,\ x - z \le t\}$, and flips greatest-type existence to true; `thesis-review-63-64-completion.py` reconstructs $T^*_{\mathrm{red}}$ in raw coordinates and verifies in Z3 that $T^*_{\mathrm{red}}$ is directly inductive under both original fields, confirming $T^*_{\mathrm{red}} = S(T^*_{\mathrm{red}})$.

## 4. Bidirectional proof of Review 64's finite-orbit criterion {#criterion}

We now work in Regime 1 (strictly expanding observable system: $r_e > 1$ for all $e \in E$, $P \succ 0$, $E \ne \emptyset$, $I \ne \emptyset$).
Set $S_{\mathrm{safe}} = \{(p, t) \in \mathbb{R}^k \times \mathbb{R} : \forall i \in I,\, \forall w \in E^*,\, b_i M_w p \le c_i + r_w t\}$ and let $\mathcal{T}_{\mathrm{pt}}$ be the union of all closed rational polyhedral typings.

**Lemma 4 (Density and $T^* = S_{\mathrm{safe}}$).**
In Regime 1, $\overline{\mathcal{T}_{\mathrm{pt}}} = S_{\mathrm{safe}}$.
Consequently, a greatest closed rational polyhedral typing $T^*$ exists if and only if $S_{\mathrm{safe}}$ is a rational polyhedron, in which case $T^* = S_{\mathrm{safe}}$.

*Proof.*
Every typing $T$ satisfies $T \subseteq S_{\mathrm{safe}}$ by induction on word length, so $\mathcal{T}_{\mathrm{pt}} \subseteq S_{\mathrm{safe}}$ and $\overline{\mathcal{T}_{\mathrm{pt}}} \subseteq S_{\mathrm{safe}}$.
Set $t_0 = 1 + \max(0, \max_i(-c_i)) > 0$.
Because $r_w \ge 1$ for every $w \in E^*$, the rational point $(0, t_0)$ satisfies $b_i M_w(0) = 0 \le c_i + r_w t_0 - 1$, giving a uniform margin of at least $1$ on every word guard.
Because $\|b_i M_w\|_{P^{-1}} = \|b_i\|_{P^{-1}} \le M_{\max}$ is bounded, $(0, t_0)$ lies in the interior of $S_{\mathrm{safe}}$ with uniform strict margin on a fixed open ball.

For any $(p, t) \in S_{\mathrm{safe}}$ and any $\alpha \in (0, 1)$, the convex combination $(p_\alpha, t_\alpha) = (1 - \alpha)(p, t) + \alpha (0, t_0)$ has $t_\alpha \ge \alpha t_0 > 0$ (since $S_{\mathrm{safe}} \subseteq \{t \ge 0\}$ by repeating any expanding field) and has uniform strict margin at least $\alpha$ on every word guard.
Perturbing $(p_\alpha, t_\alpha)$ inside that margin ball yields a rational point $(p'_\alpha, t'_\alpha) \in S_{\mathrm{safe}} \cap (\mathbb{Q}^k \times \mathbb{Q}_{>0})$ arbitrarily close to $(p_\alpha, t_\alpha)$.
By Review 62's caller theorem (`thesis-review-62.md#criterion`), every safe rational point with $t > 0$ admits a closed rational polyhedral typing, so $(p'_\alpha, t'_\alpha) \in \mathcal{T}_{\mathrm{pt}}$.
Letting $\alpha \to 0$ gives $(p, t) \in \overline{\mathcal{T}_{\mathrm{pt}}}$, hence $\overline{\mathcal{T}_{\mathrm{pt}}} = S_{\mathrm{safe}}$.

If a greatest closed rational polyhedral typing $T^*$ exists, then $\mathcal{T}_{\mathrm{pt}} \subseteq T^* \subseteq S_{\mathrm{safe}}$ and closedness of $T^*$ force $T^* = S_{\mathrm{safe}}$.
Conversely, if $S_{\mathrm{safe}}$ is a closed rational polyhedron, it satisfies all guards (empty word) and is inductive (for any $(p, t) \in S_{\mathrm{safe}}$ and $e \in E$, $b_i M_w (M_e p) = b_i M_{we} p \le c_i + r_{we} t = c_i + r_w(r_e t)$), so $S_{\mathrm{safe}}$ is the greatest closed rational polyhedral typing. $\square$

*(Contrast with Regimes 2–6: in Regime 3, safe callers outside $U$ can have no polyhedral typing, so $\overline{\mathcal{T}_{\mathrm{pt}}} \subsetneq S_{\mathrm{safe}}$ and Lemma 4 applies only after restricting to $U$ and saturating.)*

Homogenize $S_{\mathrm{safe}}$ in $(p, \lambda, t)$ with augmented normals $a_i = (b_i^T, -c_i) \in \mathbb{Q}^{k+1}$, $d = (0, -1) \in \mathbb{Q}^{k+1}$, $\mathcal{A} = \{a_i : i \in I\} \cup \{d\}$, and dual actions $D_e = \operatorname{diag}(M_e^T, 1)$ preserving $\widetilde{Q} = \operatorname{diag}(P^{-1}, 1)$ (since $M_e P^{-1} M_e^T = P^{-1}$).
Set
$$
K_{\mathrm{safe}} = \{(p, \lambda, t) \in \mathbb{R}^{k+1} \times \mathbb{R} : t \ge 0,\ d \cdot (p, \lambda) \le 0,\ \forall i, w,\, (D_w a_i) \cdot (p, \lambda) \le r_w t\},
$$
and let $C = \overline{\operatorname{cone}}\big(\{D_w a_i : i \in I, w \in E^*\} \cup \{d\}\big) \subseteq \mathbb{R}^{k+1}$.
(Reversing a word when taking transposes gives the same set of words and products because rational multiplication commutes.)

**Lemma 5 (Homogenization and zero-slack face duality).**

1. In $(p, \lambda, t)$ coordinates, $K_{\mathrm{safe}} = \overline{\operatorname{cone}}\{(p, 1, t) : (p, t) \in S_{\mathrm{safe}}\}$: its $\lambda = 1$ section is $S_{\mathrm{safe}}$ and its $\lambda = 0$ section is $\operatorname{rec}(S_{\mathrm{safe}})$.
2. Its zero-slack face $K_0 := \{(p, \lambda) : (p, \lambda, 0) \in K_{\mathrm{safe}}\}$ equals the negative dual cone $C^\circ_{\mathrm{cone}} = \{x \in \mathbb{R}^{k+1} : \forall u \in C,\, u \cdot x \le 0\}$.
3. If $S_{\mathrm{safe}}$ is a polyhedron (even over $\mathbb{R}$), then $C$ is a polyhedral cone.

*Proof.*

1. For $\lambda > 0$, $(p, \lambda, t) \in K_{\mathrm{safe}} \iff (p/\lambda, t/\lambda) \in S_{\mathrm{safe}}$.
   For $\lambda = 0$, if $(p, 0, t) \in K_{\mathrm{safe}}$ then for every $s \ge 0$, $b_i M_w(0 + s p) \le s r_w t \le c_i + r_w(t_0 + s t)$ (using $c_i + r_w t_0 \ge 1$), so $(p, t) \in \operatorname{rec}(S_{\mathrm{safe}})$; conversely, if $(0, t_0) + s(p, t) \in S_{\mathrm{safe}}$ for all $s > 0$, dividing by $s$ and letting $s \to \infty$ gives $b_i M_w p \le r_w t$ and $t \ge 0$.
2. Setting $t = 0$ in the definition of $K_{\mathrm{safe}}$ yields $K_0 = \{x : d \cdot x \le 0,\ \forall i, w,\, (D_w a_i) \cdot x \le 0\} = C^\circ_{\mathrm{cone}}$ by linearity and continuity of the dot product.
3. If $S_{\mathrm{safe}}$ is polyhedral, then its homogenization $K_{\mathrm{safe}}$ is a polyhedral cone, so its face $K_0 = K_{\mathrm{safe}} \cap \{t = 0\}$ is a polyhedral cone.
   By the cone bipolar theorem and Minkowski–Weyl duality, $C = (C^\circ_{\mathrm{cone}})^\circ_{\mathrm{cone}} = K_0^\circ$ is a polyhedral cone. $\square$

Let $G = \overline{\{D_w : w \in E^*\}} \le O(\widetilde{Q})$ be the compact closure of the dual semigroup (a compact subgroup by the same compactness argument as Lemma 2).
Define the fixed space $F = \bigcap_{e \in E} \ker(D_e - I)$ and the moving space $M = \sum_{e \in E} \operatorname{im}(D_e - I)$.

**Lemma 6 (Metric-free orthogonal decomposition and Haar relative-interior approximation).**

1. $\mathbb{R}^{k+1} = F \oplus_{\widetilde{Q}} M$, so both $F$ and $M$ are rational subspaces and the $\widetilde{Q}$-orthogonal projection $f_a = \operatorname{proj}_F(a)$ is computed by rational linear equations without knowing $\widetilde{Q}$.
2. For every $a \in \mathcal{A}$, $f_a$ lies in the relative interior of $K_a := \operatorname{conv}(G \cdot a)$.
3. For every $a \in \mathcal{A}$, there is a finite word set $F_a \subset E^*$ such that $f_a$ is a rational convex combination of $\{D_w a : w \in F_a\}$ and $\operatorname{cone}\{D_w a - f_a : w \in F_a\} = V_a := \operatorname{span}\{D_w a - f_a : w \in E^*\}$.

*Proof.*

1. The $\widetilde{Q}$-adjoint of $D_e \in O(\widetilde{Q})$ is $D_e^* = D_e^{-1}$.
   Thus $u \perp_{\widetilde{Q}} M \iff \forall e, v,\, \langle (D_e^{-1} - I) u, v \rangle_{\widetilde{Q}} = 0 \iff \forall e,\, D_e u = u \iff u \in F$.
   Hence $M = F^\perp$ and $\mathbb{R}^{k+1} = F \oplus_{\widetilde{Q}} M$.
2. Because $G$ is compact, $G \cdot a$ is compact, so $K_a = \operatorname{conv}(G \cdot a)$ is compact by Carathéodory's theorem.
   Let $\mu$ be the normalized Haar measure on $G$ and set $\bar{a} = \int_G g a\,d\mu(g) \in K_a$.
   Left-invariance of $\mu$ gives $\bar{a} \in F$, while $g a - f_a \in M$ for all $g \in G$ gives $\bar{a} - f_a \in M$; hence $\bar{a} = f_a$.
   Suppose $f_a \notin \operatorname{relint}(K_a)$.
   By the supporting hyperplane theorem in $\operatorname{aff}(K_a) = f_a + V_a$, there is a linear functional $\ell$ on $V_a$, not identically zero on $K_a - f_a$, with $\ell(x - f_a) \le 0$ for all $x \in K_a$.
   Then $g \mapsto \ell(g a - f_a)$ is continuous and nonpositive on $G$, yet $\int_G \ell(g a - f_a)\,d\mu(g) = \ell(0) = 0$.
   Since Haar measure is strictly positive on every nonempty open subset of $G$, $\ell(g a - f_a) = 0$ for all $g \in G$, contradicting $\ell \not\equiv 0$ on $K_a - f_a$.
3. If $r = \dim V_a = 0$, then $G \cdot a = \{a\} = \{f_a\}$ and $F_a = \{\varepsilon\}$ suffices.
   If $r \ge 1$, pick a basis $e_1, \dots, e_r$ of $V_a$.
   Since $f_a \in \operatorname{relint}(K_a)$, there is $\delta > 0$ such that $f_a + \delta \operatorname{conv}\{\pm e_1, \dots, \pm e_r\} \subseteq K_a$.
   Because $\{D_w a : w \in E^*\}$ is dense in $G \cdot a$, $\operatorname{conv}\{D_w a\}$ is dense in $K_a$, so we can choose $p_j^+, p_j^- \in \operatorname{conv}\{D_w a : w \in E^*\} \subseteq f_a + V_a$ with $\|(p_j^\pm - f_a)/\delta \mp e_j\|_1 < 1/2$ in the basis $e_1, \dots, e_r$.
   For any nonzero linear functional $c \in \mathbb{R}^r$, choosing $j$ maximizing $|c_j| > 0$ and matching sign $\sigma$ gives $c \cdot ((p_j^\sigma - f_a)/\delta) \ge |c_j| - \frac{1}{2}|c_j| > 0$ and $c \cdot ((p_j^{-\sigma} - f_a)/\delta) < 0$.
   Thus $0$ lies in the interior (in $V_a$) of $\operatorname{conv}\{p_j^\pm - f_a\}$, so $f_a \in \operatorname{conv}\{p_j^\pm\}$ and $\operatorname{cone}\{p_j^\pm - f_a\} = V_a$.
   Collecting the finitely many words appearing in $p_1^\pm, \dots, p_r^\pm$ gives $F_a$.
   Since $f_a$ and all $D_w a$ are rational, real feasibility of $\sum_{w \in F_a} \alpha_w D_w a = f_a,\ \sum \alpha_w = 1,\ \alpha_w \ge 0$ implies rational feasibility. $\square$

Form $C_F = \operatorname{cone}\{f_a : a \in \mathcal{A}\}$, its lineality $J_{\mathrm{lin}} = C_F \cap (-C_F)$, and the $G$-invariant rational subspace $W = \operatorname{span}\{D_w a : a \in \mathcal{A},\, f_a \in J_{\mathrm{lin}},\, w \in E^*\}$.

**Lemma 7 (Lineality-face lemma and $W = \operatorname{lin}(C)$).**

1. Whenever $f_a \in J_{\mathrm{lin}}$ and $-f_a = \sum_{b \in \mathcal{A}} \lambda_b f_b$ with $\lambda_b \ge 0$, every $b \in \mathcal{A}$ with $\lambda_b > 0$ also satisfies $f_b \in J_{\mathrm{lin}}$.
2. There is a finite subset $S_W \subseteq (\{D_w a_i\} \cup \{d\}) \cap W$ such that $\operatorname{cone}(S_W) = W$.
3. $C \cap (-C) = W$, and the quotient cone $C / W \subseteq \mathbb{R}^{k+1} / W$ is closed and pointed.

*Proof.*

1. For any $b$ with $\lambda_b > 0$, $-f_b = \lambda_b^{-1}(f_a + \sum_{b' \ne b} \lambda_{b'} f_{b'}) \in C_F$, so $f_b \in C_F \cap (-C_F) = J_{\mathrm{lin}}$.
2. For each $a \in \mathcal{A}$ with $f_a \in J_{\mathrm{lin}}$, express $-f_a = \sum_{b : f_b \in J_{\mathrm{lin}}} \lambda_b f_b$ ($\lambda_b \ge 0$) by part 1.
   Substitute Lemma 6(3) for each $f_b$ (using $f_d = d$ directly if $b = d$); every word image $D_w b$ used belongs to $W$, so $-f_a$ lies in the cone of finitely many elements of $(\{D_w a_i\} \cup \{d\}) \cap W$.
   Adding $\{D_w a : w \in F_a\} \subseteq W$ yields $f_a$, $-f_a$, and every $D_w a - f_a = D_w a + (-f_a)$ ($w \in F_a$), whose cone contains $\mathbb{R} f_a + V_a = \operatorname{span}\{D_w a : w \in E^*\}$.
   Taking the union over all $a$ with $f_a \in J_{\mathrm{lin}}$ gives a finite set $S_W \subseteq (\{D_w a_i\} \cup \{d\}) \cap W$ with $W \subseteq \operatorname{cone}(S_W) \subseteq W$.
3. Set $\mathcal{A}_+ = \{a \in \mathcal{A} : f_a \notin J_{\mathrm{lin}}\}$.
   If $\mathcal{A}_+ = \emptyset$, then every $D_w a \in W$, so $C = W$ and $C/W = \{0\}$.
   Otherwise, $0 \notin \operatorname{conv}\{f_a + J_{\mathrm{lin}} : a \in \mathcal{A}_+\}$ (else part 1 would put some $f_a$ into $J_{\mathrm{lin}}$).
   Strict hyperplane separation on $F / J_{\mathrm{lin}}$ yields a linear functional $\varphi_F : F \to \mathbb{R}$ vanishing on $J_{\mathrm{lin}}$ with $\delta_0 := \min_{a \in \mathcal{A}_+} \varphi_F(f_a) > 0$.
   Extend $\varphi(v) := \varphi_F(\operatorname{proj}_F(v))$ (vanishing on $M$).
   Then $\varphi$ is $G$-invariant, vanishes on $W$, and satisfies $\varphi(D_w a) = \varphi_F(f_a) \ge \delta_0$ for all $a \in \mathcal{A}_+$ and $w \in E^*$.

   Take any $v \in C$ with $\varphi(v) = 0$, and write $v = \lim_{n \to \infty} (w^{(n)} + \sum_{a \in \mathcal{A}_+, j} \alpha^{(n)}_{a,j} D_{w_{a,j}} a)$ with $w^{(n)} \in W$ and $\alpha^{(n)}_{a,j} \ge 0$.
   Applying $\varphi$ gives $\delta_0 \sum_{a,j} \alpha^{(n)}_{a,j} \le \varphi(v^{(n)}) \to 0$, so the total weight $\sum_{a,j} \alpha^{(n)}_{a,j} \to 0$.
   Because $\|D_w a\|_{\widetilde{Q}} = \|a\|_{\widetilde{Q}} \le M_{\max}$ is uniformly bounded, the $\mathcal{A}_+$-sum tends to $0$, leaving $v = \lim_n w^{(n)} \in W$ (as $W$ is closed).
   Thus $\varphi \ge 0$ on $C$ with $\varphi(v) = 0 \iff v \in W$, proving $C \cap (-C) = W$.
   Because $C$ is closed and $W$-saturated ($C + W = C$), $C / W$ is closed and pointed. $\square$

**Theorem 3 (Finite-orbit criterion for greatest-type existence).**
In Regime 1 (strictly expanding observable system), the following are equivalent:

1. A greatest closed rational polyhedral typing $T^*$ exists.
2. $S_{\mathrm{safe}}$ is a real polyhedron.
3. Every initial normal $a \in \mathcal{A}$ has a finite orbit modulo $W$ under $\{D_e : e \in E\}$.
4. $S_{\mathrm{safe}}$ is defined by $t \ge 0$ together with finitely many actual word guards $b_i M_w p \le c_i + r_w t$.

*Proof.*
(4) $\implies$ (1) $\implies$ (2) holds by Lemma 4.

(2) $\implies$ (3): By Lemma 5(3), $C$ is a polyhedral cone, so by Lemma 7(3), $\overline{C} := C / W$ is a pointed polyhedral cone.
By Minkowski–Weyl, $\overline{C}$ is generated by finitely many extreme rays $R_1, \dots, R_m$, which span $\operatorname{span}(\overline{C})$.
Identify $\mathbb{R}^{k+1} / W$ with $W^{\perp_{\widetilde{Q}}}$; because $W$ is $G$-invariant, $G$ acts by $\widetilde{Q}$-isometries on $\mathbb{R}^{k+1} / W$ preserving $\overline{C}$.
Every $g \in G$ therefore permutes $\{R_1, \dots, R_m\}$, hence permutes their unique $\widetilde{Q}$-unit generators $\{u_1, \dots, u_m\}$.
Since $\{u_1, \dots, u_m\}$ spans $\operatorname{span}(\overline{C})$, the image of $G$ in $\mathrm{GL}(\operatorname{span}(\overline{C}))$ is finite (order dividing $m!$).
Every $\bar{a} = a + W$ ($a \in \mathcal{A}$) lies in $\overline{C} \subseteq \operatorname{span}(\overline{C})$, so its orbit modulo $W$ is finite.

(3) $\implies$ (4): For each $a \in \mathcal{A}$ and each element of its finite quotient orbit $\{D_w a + W : w \in E^*\}$, pick one realizing word $w$, forming a finite set $S_{\mathrm{rep}} \subseteq \{D_w a_i\} \cup \{d\}$.
With $S_W$ from Lemma 7(2), set $C' = \operatorname{cone}(S_W \cup S_{\mathrm{rep}}) \subseteq C$.
Every $D_w a$ differs from its representative in $S_{\mathrm{rep}}$ by an element of $W = \operatorname{cone}(S_W)$, so $\{D_w a : a \in \mathcal{A}, w \in E^*\} \subseteq C'$.
Because $C'$ is finitely generated, $C'$ is closed, so $C = C' = \operatorname{cone}(S_W \cup S_{\mathrm{rep}})$ is generated by finitely many actual word normals $u_1 = D_{w_1} a_{i_1}, \dots, u_m = D_{w_m} a_{i_m}$ and $d$.

Now consider the unit-slack slice $K_1 = \{(p, \lambda) : (p, \lambda, 1) \in K_{\mathrm{safe}}\}$.
Its polar is $K_1^\circ = \overline{\operatorname{conv}}(\{0\} \cup \{D_w a_i / r_w\} \cup \operatorname{cone}(d))$ by the bipolar theorem.
Because $\|D_w a_i / r_w\|_{\widetilde{Q}} \le M_{\max} / r_{\min}^{|w|} \to 0$, the set $\{0\} \cup \{D_w a_i / r_w\}$ is compact; its convex hull $B_1$ is compact by Carathéodory's theorem, and $D := B_1 + \operatorname{cone}(d)$ is closed (compact plus closed), so $D = K_1^\circ$.
Let $v_j = u_j / r_{w_j} \in D$ ($1 \le j \le m$) and set $P_0 = \operatorname{conv}(\{0, v_1, \dots, v_m\}) + \operatorname{cone}(d) \subseteq D$.
For any $x \in C = \operatorname{cone}(\{v_1, \dots, v_m, d\})$, Carathéodory's theorem for cones writes $x = \sum_{j \in S} \lambda_j v_j + \mu d$ with $\lambda_j, \mu \ge 0$ and $\{v_j : j \in S\} \cup (\{d\} \text{ if } \mu > 0)$ linearly independent.
On each of the finitely many linearly independent subsets $T \subseteq \{v_1, \dots, v_m, d\}$, the coordinate map $\operatorname{span}(T) \to \mathbb{R}^{|T|}$ is linear and injective, giving a constant $M_T$ with $\sum_{j \in S} \lambda_j \le M_T \|x\|_{\widetilde{Q}}$.
Taking $M = \max_T M_T$ and $\varepsilon = 1 / (M + 1) > 0$, every $x \in C$ with $\|x\|_{\widetilde{Q}} \le \varepsilon$ satisfies $\sum_{j \in S} \lambda_j \le 1$, hence $x \in P_0$.

Choose $N_0$ so that $M_{\max} / r_{\min}^{N_0} \le \varepsilon$.
Then every word of length $|w| \ge N_0$ satisfies $D_w a_i / r_w \in C \cap B_{\widetilde{Q}}(0, \varepsilon) \subseteq P_0$.
Adjoining the finitely many words with $|w| < N_0$ to $\{v_1, \dots, v_m\}$ yields a finite set $F_{\mathrm{fin}}$ of scaled actual word normals with $D = \operatorname{conv}(\{0\} \cup F_{\mathrm{fin}}) + \operatorname{cone}(d)$.
Taking polars shows $K_1 = D^\circ$ is defined by $d \cdot (p, \lambda) \le 0$ and the finitely many inequalities $(D_w a_i / r_w) \cdot (p, \lambda) \le 1$ in $F_{\mathrm{fin}}$.
Finally, because $0 \in K_1$, $(p, \lambda) \in \operatorname{rec}(K_1) \iff \forall s \ge 0,\, s (D_w a_i / r_w) \cdot (p, \lambda) \le 1 \text{ and } d \cdot (p, \lambda) \le 0 \iff (p, \lambda, 0) \in K_{\mathrm{safe}}$, so $K_{\mathrm{safe}}$ is the exact $t$-homogenization of $K_1$ on $t \ge 0$.
Setting $\lambda = 1$ proves (4). $\square$

Combined with Lemma 1 and Theorems 1–2, **greatest-type existence is decidable across all six rational gain regimes without narrowing the stated domain** ($E \ne \emptyset$, $I \ne \emptyset$, $Q \succ 0$): it always holds in Regimes 2, 4, 5, and 6 (Theorem 1), reduces to Regime 1 on $U$ in Regime 3 (Theorem 2), and is decided by rational linear algebra and odd-prime congruence collision in Regime 1 (Theorem 3).

## 5. Corollary: raw guard unfolding vs. greatest-type existence {#unfolding}

Let $\mathcal{R}_N = \{(p, t) : \forall i \in I,\, \forall |w| < N,\, b_i M_w p \le c_i + r_w t\}$ be the $N$-layer raw unfolding without $t \ge 0$ adjoined (depths $0, \dots, N - 1$ for $N \ge 1$).

**Corollary 1 (Raw guard unfolding on strictly expanding fields).**
In Regime 1, raw guard unfolding stabilizes at a finite layer count ($\mathcal{R}_N = S_{\mathrm{safe}}$ for some $N \ge 1$) if and only if (a) every $a \in \mathcal{A}$ has finite orbit modulo $W$, and (b) at least one **written guard** $a_i$ ($i \in I$) satisfies $f_{a_i} \in J_{\mathrm{lin}}$.
The artificial normal $d = (0, -1)$ alone does not satisfy condition (b).

*Proof.*
($\Rightarrow$) If $\mathcal{R}_N = S_{\mathrm{safe}}$, then $S_{\mathrm{safe}}$ is polyhedral, giving (a) by Theorem 3.
Since $\mathcal{R}_N = S_{\mathrm{safe}} \subseteq \{t \ge 0\}$ and $\mathcal{R}_N$ is feasible (containing $(0, t_0)$), the affine Farkas lemma yields nonnegative weights $\alpha_{i,w} \ge 0$ ($|w| < N$) with $\sum \alpha_{i,w} b_i M_w = 0$, $\sum \alpha_{i,w} (-r_w) = -1$, and $\sum \alpha_{i,w} c_i \le 0$.
Because $\sum \alpha_{i,w} r_w = 1 > 0$ and all $r_w > 0$, some weight $\alpha_{i_0, w_0} > 0$.
Setting $\beta = -\sum \alpha_{i,w} c_i \ge 0$ gives $\sum \alpha_{i,w} D_w a_i + \beta d = 0$; projecting onto $F$ gives $\sum \alpha_{i,w} f_{a_i} + \beta f_d = 0$, so $-f_{a_{i_0}} \in C_F$ and hence $f_{a_{i_0}} \in J_{\mathrm{lin}}$.

($\Leftarrow$) If $f_{a_{i_0}} \in J_{\mathrm{lin}}$, then $-a_{i_0} \in W = \operatorname{cone}(S_W)$ by Lemma 7(2), giving a finite relation $a_{i_0} + \sum \alpha_{i,w} D_w a_i + \beta d = 0$ with $\alpha_{i,w}, \beta \ge 0$.
Collecting $a_{i_0} = D_\varepsilon a_{i_0}$ gives positive weight $\ge 1$ on an actual guard, vanishing measured sum, nonpositive intercept sum $-\beta \le 0$, and strictly positive gain sum $\ge 1$.
By `LiteralUnfolding.derive_sign` (`thesis-review-64.lean`), those finitely many word guards (say $|w| < N_1$) imply $t \ge 0$.
Condition (a) and Theorem 3 supply $N_2 \ge 1$ such that $t \ge 0$ and depths $< N_2$ equal $S_{\mathrm{safe}}$; hence $\mathcal{R}_{\max(N_1, N_2)} = S_{\mathrm{safe}}$. $\square$

**Proposition 1 (Primal fixed-point characterization of `sign == False`).**
In Regime 1, no written guard $a_i$ ($i \in I$) has $f_{a_i} \in J_{\mathrm{lin}}$ if and only if there exists a rational fixed point $p_0 \in \mathbb{Q}^k$ satisfying $M_e p_0 = p_0$ for all $e \in E$ and $b_i p_0 < c_i$ strictly for all $i \in I$.
When such $p_0$ exists, setting $\varepsilon = \min_i(c_i - b_i p_0) > 0$ and $t_N = -\varepsilon / r_{\max}^{N-1} < 0$ ($r_{\max} = \max_e r_e$) satisfies every raw guard in $\mathcal{R}_N$ (depths $0, \dots, N - 1$) for every $N \ge 1$.

*Proof.*
($\Leftarrow$) For any $i \in I$ and $|w| < N$, $b_i M_w p_0 = b_i p_0 \le c_i - \varepsilon \le c_i + r_w t_N$ because $r_w t_N = -(r_w / r_{\max}^{N-1})\varepsilon \ge -\varepsilon$.
Thus $(p_0, t_N) \in \mathcal{R}_N$ has $t_N < 0$ for every $N \ge 1$, so raw unfolding never derives $t \ge 0$.

($\Rightarrow$) If no $f_{a_i} \in J_{\mathrm{lin}}$, then $f_d = (0, -1) \notin J_{\mathrm{lin}}$ as well (any $-f_d = \sum \alpha_i f_{a_i} + \beta f_d$ forces some $\alpha_i > 0$ and hence $f_{a_i} \in J_{\mathrm{lin}}$ by Lemma 7(1)).
Thus $C_F$ is a pointed rational cone with $0 \notin \{f_a : a \in \mathcal{A}\}$.
By strict hyperplane separation over $\mathbb{Q}$, there is $(q, \lambda_0) \in \mathbb{Q}^{k+1}$ fixed by $D_e^T = \operatorname{diag}(M_e, 1)$ (so $M_e q = q$) with $(q, \lambda_0) \cdot f_a < 0$ for all $a \in \mathcal{A}$.
For $f_d = (0, -1)$, $-\lambda_0 < 0$ gives $\lambda_0 > 0$; setting $p_0 = q / \lambda_0$ gives $M_e p_0 = p_0$ and $b_i p_0 - c_i = (p_0, 1) \cdot f_{a_i} < 0$ for all $i \in I$. $\square$

This separates greatest-type existence from raw unfolding in five ways (all verified in `thesis-review-63-64-completion.py`):

| Case | System | Greatest type $T^*$ | Raw derives $t \ge 0$ | Raw unfolding stabilizes |
|---|---|---|---|---|
| Quadrant (T, T) | 5-layer pair $\{g_1, g_2\}$ (§6) | Yes (5 layers) | Yes (3 layers) | Yes (5 layers) |
| Quadrant (T, F) | $(x, t) \mapsto (x, 2t)$, $x \le 1 + t$ | Yes ($\{t \ge 0,\, x \le 1 + t\}$) | No ($p_0 = 0$) | No ($t_N = -2^{-N}$ fails at $N + 1$) |
| Quadrant (F, T) | 4D two-plane $\{x_1 \le t,\, x_3 \le 1 + t\}$ | No ($\lambda = 1$ obstruction) | Yes | No |
| Quadrant (F, F) | 2D $(3/5, 4/5)$ turn ($r = 2$), $x \le 1 + t$ | No ($\lambda = 1$ obstruction) | No ($p_0 = 0$) | No |
| Regime 3 ($U = \{0\}$) | Neutral $(3/5, 4/5)$ turn ($r = 1$) + $I$ ($r = 2$), $x \le 1 + t$ | Yes ($x = y = 0, t \ge 0$) | Outside Regime 1 scope | No ($(1/4, 0, 20)$ passes every layer) |

*(Note on `thesis-review-64.md#unfolding` vs. `thesis-review-64.lean`: on the scalar (T, F) example, `LiteralUnfolding.no_finite_prefix` sets $t_N = -2^{-N}$, which satisfies depths $0 \dots N$ and violates depth $N + 1$ with value $-1$; the prose in review 64 writes $-2^{-(N+1)}$, which passes depth $N + 1$ as well and fails at $N + 2$.)*

## 6. The five-layer example and the effect of a positive floor {#five-layer}

Take the strictly expanding field $M = \operatorname{diag}(R, 1)$ with $R = \frac{1}{5}\begin{pmatrix} 3 & -4 \\ 4 & 3 \end{pmatrix}$ and gain $r = 2$, and the pair of guards
$$
g_1:\ x + z \le 1 + t, \qquad g_2:\ y - z \le -1 + t.
$$
In dual coordinates $(x, y, z, \lambda)$, $F = \{(0, 0, z, \lambda)\}$, $M_{\mathrm{mov}} = \{(x, y, 0, 0)\}$, and the fixed projections (in $(z, \lambda)$) are $f_{a_1} = (1, -1)$, $f_{a_2} = (-1, 1) = -f_{a_1}$, and $f_d = (0, -1)$.
Thus $J_{\mathrm{lin}} = \mathbb{R}(1, -1)$ contains both $f_{a_1}$ and $f_{a_2}$, giving the three-dimensional lineality space $W = \{z + \lambda = 0\}$.
Both $a_1$ and $a_2$ lie in $W$ (zero quotient orbit), and $d$ is fixed (singleton quotient orbit), so both Theorem 3 and Corollary 1 succeed.

Write $u = z - 1$ and let $A_k, B_k \le 0$ be the depth-$k$ inequalities obtained from $g_1$ and $g_2$ after moving $2^k t$ to the left:
$$
A_k = ((R^T)^k (1, 0)) \cdot (x, y) + u - 2^k t \le 0, \qquad B_k = ((R^T)^k (0, 1)) \cdot (x, y) - u - 2^k t \le 0.
$$
Three exact rational Farkas identities (verified in pure `Fraction` arithmetic in `thesis-review-63-64-completion.py`) certify both sign derivation and five-layer closure without any SMT solver:
$$
\begin{aligned}
5 B_0 + A_1 + B_1 + 5 A_2 &= -29 t, \\
140 A_5 &= 75 A_1 + 135 B_1 + 43 B_2 + 243 A_4, \\
820 B_5 &= 3300 B_0 + 2931 A_2 + 768 B_3 + 317 A_4.
\end{aligned}
$$
The first identity proves $t \ge 0$ already at 3 layers (depths $0, 1, 2$); setting $t = 0$ forces $B_0 = A_1 = B_1 = A_2 = 0$, whose unique solution is the zero-slack section $x = y = u = 0$, i.e., $(x, y, z) = (0, 0, 1)$.
The second and third identities express layer 5 as nonnegative rational combinations of layers $0 \dots 4$, proving one-step inductiveness of the ten-row domain.
Conversely, four layers do not suffice: $(-11, -5, -5, 1)$ (i.e. $u = -6, t = 1$) satisfies $A_0, \dots, A_3$ and $B_0, \dots, B_3$ and violates $B_4$ by $81/625$ ($9456/625 > 15$).

### Effect of a positive written floor $t \ge \tau > 0$

Adjoining a positive floor $t \ge \tau > 0$ adds the written guard $0 \cdot p \le -\tau + t$, with augmented normal $a_{\mathrm{floor}} = (0, \tau) = -\tau d \in F$.
Together with $d = (0, -1)$, this puts the entire intercept axis $\mathbb{R} d$ into $J_{\mathrm{lin}} \subseteq W$, so greatest-type existence depends solely on the measured projections modulo $\mathbb{R} d$.
In contrast, a zero floor $t \ge 0$ adds $a_{\mathrm{zero}} = (0, 0)$ (which supplies the sign for raw unfolding without adding $\mathbb{R} d$ to $J_{\mathrm{lin}}$).

Four systems on the same $(3/5, 4/5)$ rotation expose the full range of floor behaviors:

1. **Five-layer pair $\{g_1, g_2\}$ ($c_1 + c_2 = 0$): unchanged depth 5 for every $\tau > 0$.**
   Adding $t \ge \tau$ enlarges $W$ from $\{z + \lambda = 0\}$ to $\mathbb{R}^4$, yet in shifted coordinates $(x, y, u, t)$ both guards are homogeneous ($c_1' = c_2' = 0$).
   Scaling $(-11, -5, -6, 1)$ by $\tau$ gives $(-11\tau, -5\tau, 1 - 6\tau, \tau)$ in original coordinates, which satisfies $t \ge \tau$ and depths $0 \dots 3$ and violates $B_4$ by $(81/625)\tau$ for every $\tau > 0$.
2. **Intercept-widened pair $\{g_1, g_2'\}$ ($x + z \le 1 + t$, $y - z \le 2 + t$, $c_1 + c_2' = 3 > 0$): flipped from negative to positive, with depth growing as $\tau \to 0^+$.**
   Without a floor, $f_{a_1} = (1, -1)$ and $f_{a_2'} = (-1, -2)$ leave $C_F$ pointed ($J_{\mathrm{lin}} = \{0\}$, $W = \{0\}$), and no greatest typing exists (the zero-slack slice at $z = -1/2$ contains a disk of radius $3/2$).
   With any floor $t \ge \tau > 0$, $\mathbb{R} d \subseteq J_{\mathrm{lin}}$ makes $f_{a_1} + f_{a_2'} = (0, -3) \in J_{\mathrm{lin}}$, pulling both guards into $J_{\mathrm{lin}}$ and enlarging $W$ to $\mathbb{R}^4$.
   Exact layer counts $N$ (each verified both by Z3 closure showing depths $0 \dots N - 1$ imply depth $N$, and by an exact `Fraction`-checked lower-bound witness passing depths $0 \dots N - 2$ while violating depth $N - 1$) are: $\tau = 1 \mapsto 5$ layers, $\tau = 1/2 \mapsto 5$ layers, $\tau = 1/10 \mapsto 6$ layers, and $\tau = 1/100 \mapsto 7$ layers.
3. **Single guard $g_1$ alone ($x + z \le 1 + t$): negative both without and with any floor $t \ge \tau > 0$.**
   Adding $t \ge \tau$ enlarges $W$ only from $\{0\}$ to $\mathbb{R} d$; the fixed $z$-component $+1$ of $f_{a_1} = (1, -1)$ stays outside $J_{\mathrm{lin}}$, and the recession obstruction at $z = -2, \lambda = 0$ (§7) survives every $\tau > 0$.
4. **Plane-only guard $x \le 1 + t$: flipped from negative (zero floor) to exact 6-layer positive (floor $t \ge 1$).**
   With no $z$-axis, $f_a = (0, 0, -1) \in \mathbb{R} d$, so any positive floor enlarges $W$ to $\mathbb{R}^3$.
   Write $n_k = (R^T)^k (1, 0)$.
   Exact `Fraction` verification confirms the normal identity and floor-dependent RHS bound
   $$
   n_6 = \frac{25}{14} n_0 + \frac{429}{350} n_4, \qquad \frac{25}{14}(1 + t) + \frac{429}{350}(1 + 16t) = \frac{527}{175} + \frac{7489}{350} t \le 1 + 64 t \quad \text{for all } t \ge \frac{704}{14911}.
   $$
   At $\tau = 1 \ge 704/14911$, six layers (depths $0 \dots 5$) therefore suffice; conversely, $(2, 34, 1)$ satisfies depths $0 \dots 4$ and violates depth $5$ by $469/625$, proving six layers are exact.

Across all **45 two-guard systems** of `thesis-review-64.py:differential` (all pairs from $(a, b) \in \{(1, 0), (0, -1)\}$ and $(z, c) \in \{(0, 0), (1, -1), (-1, -1), (1, 1), (-1, 1)\}$):

- **With floor $t \ge 1$**: 33 positive, **12 certified negative**—in closed form, exactly the 12 pairs whose $z$-coefficients are nonzero and have the same sign ($z_1 z_2 > 0$).
- **Without floor ($t \ge 0$)**: 29 positive, **16 certified negative**—in closed form, those 12 same-sign pairs plus the 4 opposite-$z$ pairs with $c_1 + c_2 > 0$ (all 4 have $c_1 = c_2 = 1$ and flip to positive under any floor $t \ge \tau > 0$).

## 7. Independently checkable negative obstructions and three-valued certification {#obstructions}

Finite unfolding alone can certify positive closure, never nonexistence.
We state one unified negative-obstruction certificate that refutes every closed rational polyhedral typing and survives every finite enumeration bound, then route both the featured negative instance and all 16 + 12 negative systems of the 45-system suite through the same independent verifier.

**Proposition 2 (Zero-slack observable infinite-orbit obstruction certificate).**
Let `(metric, fields, guards)` be a **strictly expanding** system ($\forall e \in E,\, r_e > 1$, $Q \succ 0$, $E \ne \emptyset$, $I \ne \emptyset$), with observable projection $B$ ($k \ge 1$), induced matrices $M_e$, factored guards $(b_i, c_i)$, and primal/dual metrics $P, P^{-1}$.
Suppose a rational tuple $(q, v, \delta, \lambda, \ell, w_1, w_2)$ satisfies (writing $q_{\mathrm{obs}} = B q$, $v_{\mathrm{obs}} = B v$, $p^*_{\mathrm{obs}} = q_{\mathrm{obs}} + \delta v_{\mathrm{obs}}$):

1. $\lambda \in \{0, 1\}$, $\delta > 0$, and $M_e q_{\mathrm{obs}} = q_{\mathrm{obs}}$ for every $e \in E$.
2. For every guard $i \in I$, $\eta_i := c_i \lambda - b_i q_{\mathrm{obs}} \ge 0$; if $\eta_i = 0$ (tight guard), $v_{\mathrm{obs}}$ is orthogonal to the entire cyclic span $\operatorname{span}\{b_i M_w : w \in E^*\}$; if $\eta_i > 0$ (strict guard), $\delta^2 (b_i P^{-1} b_i^T)(v_{\mathrm{obs}}^T P v_{\mathrm{obs}}) \le \eta_i^2$.
3. $\ell \ge 3$ is an **odd prime** coprime to every denominator of the restricted matrices $M_e|_{V_{p^*}}$ and their inverses on the observable cyclic span $V_{p^*} = \operatorname{span}\{M_w p^*_{\mathrm{obs}}\}$, and the generator words $w_1, w_2 \in E^*$ satisfy $M_{w_1}|_{V_{p^*}} \ne M_{w_2}|_{V_{p^*}}$ while $M_{w_1}|_{V_{p^*}} \equiv M_{w_2}|_{V_{p^*}} \pmod{\ell}$.

Then **no closed rational polyhedral typing covers all individually typable callers**, and no finite guard unfolding stabilizes at any horizon $N \in \mathbb{N}$.

*Proof.*
By (1) and (2), for every word $w \in E^*$ and every $i \in I$: if $\eta_i = 0$, then $b_i M_w p^*_{\mathrm{obs}} = b_i q_{\mathrm{obs}} + \delta \cdot 0 = c_i \lambda$; if $\eta_i > 0$, Cauchy–Schwarz in $P$ gives $|b_i M_w v_{\mathrm{obs}}| \le \|b_i\|_{P^{-1}} \|v_{\mathrm{obs}}\|_P \le \eta_i / \delta$, so $b_i M_w p^*_{\mathrm{obs}} \le c_i \lambda - \eta_i + \eta_i = c_i \lambda$.
Hence $(p^*_{\mathrm{obs}}, \lambda, 0) \in K_{\mathrm{safe}}$ (using $(p, \lambda, t)$ coordinates for $K_{\mathrm{safe}}$, which corresponds to $(p^*_{\mathrm{obs}}, 0, \lambda) \in K_{T^*}$ in the $(y, t, \lambda)$ coordinates of Section 2):

- if $\lambda = 1$, every $(p^*_{\mathrm{obs}}, \varepsilon)$ ($\varepsilon > 0$) is strictly safe with positive slack, hence in $\mathcal{T}_{\mathrm{pt}}$ (Review 62), so $(p^*_{\mathrm{obs}}, 0, 1) \in K_{T^*}$ for any greatest typing $T^*$;
- if $\lambda = 0$, taking $(0, t_0) \in S_{\mathrm{safe}}$ with $t_0 > 0$ (Lemma 4), every $(s p^*_{\mathrm{obs}}, t_0)$ ($s \ge 0$) is safe with positive slack, hence in $\mathcal{T}_{\mathrm{pt}}$, so the recession direction $(p^*_{\mathrm{obs}}, 0, 0)$ lies in $K_{T^*}$.

By (3), $h = (M_{w_2}|_{V_{p^*}})^{-1} (M_{w_1}|_{V_{p^*}}) \in \mathrm{GL}(V_{p^*})$ lies in the congruence kernel modulo the odd prime $\ell$ and $h \ne I$.
By Minkowski's odd-prime lemma (`thesis-review-62.md#finite`), that congruence kernel is torsion-free, so $h$ has infinite order on $V_{p^*}$ and the observable orbit $\{M_w p^*_{\mathrm{obs}}\}$ is infinite.
By Lemma 2 applied to $K_{T^*}$ on $[0, 0]$ (Review 62's zero-slack necessity theorem), no closed polyhedral typing $T^*$ can contain $(p^*_{\mathrm{obs}}, 0, \lambda) \in K_{T^*}$. $\square$

For a Regime 3 system (mixed neutral + expanding), the same verifier applies after `neutral_reduction` (`verify_mixed_negative_certificate`), transferring the obstruction back to the original system by Theorem 2.
Notice why both preconditions in `verify_negative_certificate` are mandatory:

- **Observable orbit**: the block rotation with gain $2$ and single guard $z \le 1 + t$ has greatest typing $\{t \ge 0, z \le 1 + t\}$, yet raw $(q, v, \delta, \lambda) = (0, (1, 0, 0), 1/2, 1)$ has an unobservable infinite rotation; computing $B$ inside the verifier rejects it because $V_{p^*}$ is trivial.
- **Strictly expanding gains**: in Regime 3, safe infinite-orbit callers exist alongside a greatest typing on $U$, so the verifier rejects non-expanding inputs directly.

### Featured negative instance and all-horizons depth-$m$ breaker

Take $g_1: x + z \le 1 + t$ under $M = \operatorname{diag}(R, 1)$ ($r = 2$), with or without floor $t \ge 1$.
The single tuple
$$
q = (0, 0, -2),\quad v = (1, 0, 0),\quad \delta = 1,\quad \lambda = 0,\quad \ell = 3,\quad w_1 = (),\quad w_2 = (0, 0, 0, 0)
$$
passes `verify_negative_certificate` directly (with $R^4 \equiv I \pmod 3$ and $R^4 \ne I$ over $\mathbb{Q}$).
As an independent hand check of infinite order (`thesis-review-60.md#coverage`), $(3 + 4i)^k \equiv 3 + 4i \pmod{5}$ in $\mathbb{Z}[i]$ for every $k \ge 1$, so $((3 + 4i)/5)^k \ne 1$.

To exhibit a literal late failure surviving **every** finite enumeration bound $N$, set $m = N + 1$ and $n_k = (R^T)^k(1, 0)$.
Because $n_k \cdot n_m = n_0 \cdot n_{m-k}$ has denominator dividing $5^{m-k} \mid 5^m$ and is strictly less than $1$ for $0 \le k < m$, we have $n_k \cdot n_m \le 1 - 5^{-m}$.
At $t = 1$ (passing even the floor $t \ge 1$), set $s = 5^m(2^m + 1)$, $(x, y) = s n_m$, and $z = 2 + 2^m - s$.
Then for every $0 \le k < m$,
$$
n_k \cdot (x, y) + z - (1 + 2^k) = s(n_k \cdot n_m - 1) + 1 + 2^m - 2^k \le -(2^m + 1) + 1 + 2^m - 2^k = -2^k < 0,
$$
while at depth $m$, $n_m \cdot (x, y) + z - (1 + 2^m) = 1 > 0$.
`thesis-review-63-64-completion.py` verifies this closed-form breaker in exact `Fraction` arithmetic through $m = 25$ (well past Review 64's 16-layer horizon).

### Per-question three-valued driver contract

To keep bounded observations distinct from theorem- or certificate-backed verdicts, `certify_system` reports a closed verdict in `{"certified_positive", "certified_negative", "undecided"}` for each of the three questions separately:

| Question | `certified_positive` backing | `certified_negative` backing | `undecided` condition |
|---|---|---|---|
| `existence` | Z3/Farkas inductive closure with $t \ge 0$ (Regimes 1, 3), or *by theorem; finite-domain rows checked inductive* (Regimes 2, 4, 5, 6) | `verify_negative_certificate` (Regime 1) or `verify_mixed_negative_certificate` (Regime 3) | Bounded unfolding unresolved within `max_layers` with no verified obstruction, or input outside isometric class |
| `sign` | Raw unfolding without $t \ge 0$ derives $t \ge 0$ within `max_layers` (Regime 1) | `verify_no_sign_certificate` verifying fixed $p_0$ with $b_i p_0 < c_i$ (Regime 1) | Unresolved within `max_layers` with no verified $p_0$, or system outside Regime 1 |
| `raw_stabilization` | Both `existence` and `sign` certified positive (Regime 1) | Either `existence` or `sign` certified negative (Regime 1) | Otherwise (or system outside Regime 1) |

Running `bounded_unfolding_check` alone on the 45 no-floor systems labels all 16 unresolved rows `undecided` (zero false `certified_negative` verdicts); running the full `certify_system` upgrades all 16 no-floor and all 12 floor-1 negatives to `certified_negative` via independent verification.
When deduplicating literal word guards by `(normal, intercept)` key at each depth, `bounded_unfolding_check` keeps the minimum gain for the $t \ge 0$ solver and **both** minimum and maximum gains `(r_lo, r_hi)` for the raw solver: by `slope_interval`, the endpoint pair is exact across all signs of $t$, whereas minimum-gain-only deduplication can falsely report raw closure on unequal-gain multi-field systems (tested by the 5D cyclic-permutation regression control with gains $(16, 2, 2, 16, 16)$).
Capping `certify_system` at `max_layers = 3` or `4` on the five-layer positive example returns `existence = undecided`, `sign = certified_positive` (derived at 3 layers), and `raw_stabilization = undecided`, while `max_layers = 5` certifies exact 5-layer closure.

## 8. Exact arithmetic vs. external lemmas, Lean scope, and checkpoint checklist {#dependencies}

### Proof dependency audit

| Step | Exact arithmetic / finite computation | External mathematical lemma required |
|---|---|---|
| Observable basis $B$, matrices $M_e$, metric $P$ | Exact `Fraction` row-span closure, Gaussian elimination, matrix inverse | None |
| Six-regime rate dispatch & signed-maxima Dijkstra | Exact `Fraction` comparisons and shortest paths on $1/|r_e| \ge 1$ | None |
| Defining equations for $L$ and $L_H$ (residue-graph BFS) | Exact `Fraction` matrix products, odd-prime residue BFS, linear elimination | Minkowski's theorem: $\ker(\mathrm{GL}_r(\mathbb{Z}_{(\ell)}) \to \mathrm{GL}_r(\mathbb{F}_\ell))$ is torsion-free for odd prime $\ell$ (`thesis-review-62.md#finite`, lines 66–74; Serre, arXiv:1011.0346) |
| Positive-word reachability in $J_{\mathrm{full}}$ / $H_{\mathrm{fin}}$ (Lemma 3) | Exact finite BFS & matrix powers | Finite subsemigroup of a group is a subgroup (elementary) |
| Bounded-Slice Lemma (Lemma 2) & Regime 5 zero-slack limit | Finite row-span closure for $L_H, U, L$ | Compactness of $O(P)$ in $\mathrm{GL}_k(\mathbb{R})$; Fourier–Motzkin closedness of polyhedral projection; normalized Haar measure on compact group; vertex permutation of bounded polytope |
| Neutral saturation $S(P)$ closed rational polyhedrality (Theorem 2) | Exact enumeration of $H_{\mathrm{fin}}$, $I_{\mathrm{red}}$, $E_{\mathrm{red}}$ | Minkowski–Weyl theorem (finite sum of finitely generated rational cones is closed and polyhedral) |
| Density $T^* = S_{\mathrm{safe}}$ (Lemma 4) | Rational $(0, t_0)$ margin calculation | Review 62 caller theorem (`thesis-review-62.md#criterion`) |
| Zero-slack face duality (Lemma 5) | None | Cone bipolar theorem and Minkowski–Weyl duality |
| Orthogonal decomposition & Haar relative interior (Lemma 6) | Exact rational linear equations for $F, M, f_a$; rational LP feasibility | Normalized Haar measure on compact group $G$; Carathéodory compactness of convex hull; supporting hyperplane theorem |
| Lineality $W = \operatorname{lin}(C)$ and finite horizon (Lemma 7, Theorem 3) | Exact rational conic membership (`in_cone`) and row closure for $W$ | Strict hyperplane separation on pointed finite cone; extreme rays of pointed polyhedral cone; bipolar theorem for $K_1^\circ$; Carathéodory's theorem for cones |
| Raw unfolding & primal `sign == False` (Corollary 1, Prop. 1) | Exact `Fraction` / `QF_LRA` check of $M_e p_0 = p_0, b_i p_0 < c_i$ | Affine Farkas' lemma; strict hyperplane separation over $\mathbb{Q}$ |
| Infinite-orbit collision verification (Prop. 2) | Exact `Fraction` matrix products, odd-prime test, coprimality, mod-$\ell$ residue, squared Cauchy–Schwarz check | Minkowski's theorem: $\ker(\mathrm{GL}_r(\mathbb{Z}_{(\ell)}) \to \mathrm{GL}_r(\mathbb{F}_\ell))$ is torsion-free for odd prime $\ell$ (Serre, arXiv:1011.0346); Review 62 zero-slack necessity |
| Five-layer & 2D floor-1 identities, depth-$m$ breaker | 100% exact `Fraction` arithmetic (no Z3 needed) | None (beyond Gaussian-integer UFD / mod-5 check for hand proof) |

### Exact scope of existing Lean files (none modified)

- **`thesis-review-62.lean`**: `RequiredFields.caller_certificate` (`thesis-review-62.lean:42–51`) proves conic-hull inductiveness and guard safety for an *arbitrary* `orbit : Set V` given successor closure (`orbit_step`) and guard safety (`safe_orbit`) of that set, seed closure (`seed_step`) and safety (`safe_seed`), a positive horizon (`0 < N`), arrival in the seed (`horizon`), and safety of earlier images (`safe_early`). Finiteness of the zero-slack orbit—and hence rational polyhedrality of the generated cone—enters outside Lean. `RequiredFields.follow_representative` proves word-representative tracking *given* the edge equations as hypotheses. Neither proves the zero-slack necessity theorem or Minkowski's lemma.
- **`thesis-review-63.lean`**: `NeutralFields.saturate` and `NeutralFields.macro_closed` prove the set-level orbit-union action obligations (not closed convex hull polyhedrality); `NeutralFields.slope_interval` proves linear endpoint implication for both signs of $t$. Neither proves the six-regime partition or positive-word reachability.
- **`thesis-review-64.lean`**: `LiteralUnfolding.derive_sign` proves a supplied positive linear dependence implies $0 \le t$ (not the Farkas converse); `LiteralUnfolding.no_finite_prefix` proves the scalar non-convergence witness $t = -2^{-N}$ for $(x, t) \mapsto (x, 2t)$ with $x \le 1 + t$. Neither formalizes the finite-orbit criterion or neutral transfer.

### Second-reader verification checklist

An independent mathematical review should verify each of the following eight steps directly against its stated hypotheses:

1. **Observable-quotient transfer (Lemma 1)** including $k = 0$ and $\emptyset$.
2. **Bounded-Slice Lemma (Lemma 2)** and its single-step application to Regimes 2, 3, 4 (after $t = 0$), 5 (after compact subsequence to $t = 0$), and 6 (directly on $[-|t_0|, |t_0|]$ without a split).
3. **Positive-word reachability (Lemma 3)** and inductiveness of all finite-domain regimes (Theorem 1), including the all-reset empty-word row.
4. **Neutral-saturation transfer (Theorem 2)** in both directions, including closed rational polyhedrality of $S(P)$ and $P^* = S(P^*)$.
5. **Density step $\overline{\mathcal{T}_{\mathrm{pt}}} = S_{\mathrm{safe}}$ (Lemma 4)** and zero-slack face duality (Lemma 5).
6. **Haar relative-interior + cross-polytope approximation (Lemma 6)**, **lineality-face lemma keeping $S_W \subseteq W$**, and **reverse inclusion $C \cap (-C) = W$ (Lemma 7)**.
7. **Extreme-ray permutation ($\Rightarrow$) and Carathéodory neighborhood-of-$0$ finite horizon ($\Leftarrow$) (Theorem 3)** plus raw-unfolding Farkas equivalence and primal $p_0$ characterization (Corollary 1, Proposition 1).
8. **Unified negative obstruction certificate (Proposition 2)** (observable projection, strictly expanding precondition, odd-prime collision) and the all-horizons depth-$m$ breaker.

## Reproduction

```sh
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/thesis-review-63-64-completion.py
~/.venvs/invargent-jca/bin/python3 jca/agent-collab/replay-all.py --only 'thesis-review-(62|63|64|63-64-completion)\.py$'
```
